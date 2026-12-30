#!/usr/bin/env python3
"""
verification/verify_cuts_arb768.py

Standalone 768-bit flint.arb verifier for the M* = 192 / 193 / 196 Collatz
m-cycle exclusion certificates:
  1. Unimodular q_43 continued-fraction basis (P, Q, W) and 200-bit lambda floor.
  2. Elementary Incoming-Run Determinant Lemma (paper/INCOMING.md) parameters,
     both exact (log2(3) * val_lb -> 0.84663439) and elementary ((3/2) * val_lb
     -> 0.89458918) ratios, plus small fmpz_mat rank & 3-adic valuation controls.
  3. Salikhov Pade 49 subintervals, global cutoff, refined K ceiling, and auxiliary
     rational approximations.
  4. 24-block prefix ladder (92/85/78, cost <= 77,252,990) and 14 high windows
     (up to height 7,944,440,513).
  5. Re-integration of all 158 finite crossing rows (32,833,964 visited boxes,
     plus 32,761 asymptotic = 32,866,725 total) reproducing per_rise and U[0..120].
  6. Exact cut-table checks for Pure M*=192, Tier 1 M*=193, Tier 2 M*=196
     (both elementary and BBM Theorem 6 charges), next-trial failures at M=197
     (C(97) > W and C(101) > Q), exact alignment with lean/CollatzCycle/TerminalReduction.lean,
     and complete 6-branch gate schedule & partition verification.
"""

from __future__ import annotations

import json
import math
import re
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb
from pathlib import Path

from flint import arb as R, ctx, fmpz_mat

ctx.prec = 768
ctx.threads = 1

REPO = Path(__file__).resolve().parent.parent
SUMMARY_PATH = REPO / "certificates" / "certified_summary_m196.json"
LEAN_TERM_PATH = REPO / "lean" / "CollatzCycle" / "TerminalReduction.lean"


def exact(a: R) -> int:
    return int(a.floor().unique_fmpz())


def ceil_arb(x: R) -> int:
    return -int((-x).floor().unique_fmpz())


def rational(v: F) -> R:
    return R(v.numerator) / v.denominator


def main() -> None:
    L = R(2).log()
    T = R(3).log()
    X = 2 ** 71
    delta = T / L
    alpha = delta - 1
    beta = R(23079) / 100000
    H = 9283000

    data = json.loads(SUMMARY_PATH.read_text())

    # 1. Convergents of log_2(3) through q_43
    x = delta
    p0, q0 = 0, 1
    p1, q1 = 1, 0
    cf = []
    for i in range(45):
        n = exact(x)
        p0, p1 = p1, p0 + n * p1
        q0, q1 = q1, q0 + n * q1
        assert abs(p1 * q0 - p0 * q1) == 1
        assert (-1) ** (i + 1) * (p1 * L - q1 * T) > 0
        x = 1 / (x - n)
        cf.append((p1, q1))

    P, Q = cf[43]
    W = cf[41][1]
    lam = P * L - Q * T
    assert (P, Q, W) == (data["P"], data["Q"], data["W"])
    assert cf[41][0] * Q - P * W == 1 and (-P * W) % Q == 1 and 2 * W < Q
    assert exact(lam * 2 ** 200) == data["analytic"]["lambda_floor_200"]
    print(f"[PASS] Unimodular q_43 basis: P={P}, Q={Q}, W={W}")

    # 2. Elementary Incoming-Run Determinant Lemma (paper/INCOMING.md)
    A, B, R0, S = 2 * 10 ** 9, 1000, 80_000_000, 400_000
    N = A * B
    grid = R0 * S
    margin = (grid - A - B) ** 2 - 8 * grid * N
    assert margin > 0 and grid > A + B and R0 + 12 * 10 ** 40 * S < 2 ** 156 and 2 * R0 + 494 < N < 2 ** 41
    bits = N * (41 + 156 * A + (2 * R0 + 494 * S) * B)
    val = N * (N - 2 * A + 1) // 4
    assert 2 * bits < 3 * val
    assert bits == data["elementary"]["det_bits_lt"]
    assert 4 * val == data["elementary"]["det_v3_times4_ge"]
    ratio_exact = bits / (delta * val)
    ratio_elem = R(2) * bits / (3 * val)
    print(f"[PASS] Incoming determinant: exact ratio bits/(log2(3)*val_lb) = {ratio_exact.str(10)}, "
          f"elementary ratio 2*bits/(3*val_lb) = {ratio_elem.str(10)} (< 1)")

    # Small concrete fmpz_mat rank and 3-adic valuation controls (N = 6, 12, 20)
    for a0, b0, r0, s0 in [(2, 3, 12, 9), (3, 4, 15, 12), (4, 5, 20, 16)]:
        n0 = a0 * b0
        mod = 3 ** n0
        l0 = r0 + 9
        z0 = -pow(2, -l0, mod) % mod
        y0 = z0 if z0 % 2 else z0 + mod
        assert y0 % 2 == 1 and y0 > 1 and (2 ** l0 * y0 + 1) % mod == 0
        mat = []
        for i in range(a0):
            for j in range(b0):
                row = []
                for u in range(r0):
                    for v in range(s0):
                        xv = u + l0 * v
                        entry = (xv ** i) * (4 ** (j * u)) * (y0 ** (2 * v * (b0 - j - 1)))
                        row.append(entry)
                        assert (entry - (y0 ** (2 * v * (b0 - 1))) * (xv ** i) *
                                sum(3 ** h * comb(j * xv, h) for h in range(n0))) % mod == 0
                mat.append(row)
        assert fmpz_mat(mat).rank() == n0
        det_val = int(fmpz_mat([row[:n0] for row in mat]).det())
        assert det_val != 0
        v3 = 0
        while det_val % 3 == 0:
            v3 += 1
            det_val //= 3
        assert 4 * v3 >= n0 * (n0 - 2 * a0 + 1)
    print("[PASS] Concrete fmpz_mat incoming-determinant controls (N = 6, 12, 20)")

    # 3. Salikhov Pade 49 subintervals, global cutoff, refined K ceiling, and auxiliary pairs
    assert all((u + 1) * (49 - u) * max(abs(u - 25), abs(u - 24)) * 128 < 1176 ** 2 for u in range(49))
    assert 43 ** 6 < 2 ** 21 * 69 ** 2 and 4 * 16 * 40 * 1024 > 1225 ** 2
    for m in [193, 196]:
        def h_fn(k: int) -> R:
            return 621 + (R(m).log() + 50 * R(k).log()) / L

        def gap_fn(k: int) -> R:
            return k - delta ** m / alpha * h_fn(k)

        lo, hi = 10, 10 ** 45
        assert gap_fn(lo) < 0 < gap_fn(hi)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if gap_fn(mid) > 0:
                hi = mid
            else:
                assert gap_fn(mid) < 0
                lo = mid
        cap = ceil_arb(R(m * H) * (R(348508) * (m - 1) / 1_000_000).exp())
        assert cap < 6 * 10 ** 40 and ceil_arb(h_fn(hi)) <= 8103
        rec = data["analytic" if m == 196 else "tier1_analytic"]
        assert (hi, ceil_arb(h_fn(hi)), cap) == (rec["pade_cutoff"], rec["pade_height_upper"], rec["refined_K_upper"])
    assert delta + 1 / (X * L) < 2 and 2 * delta > 3
    for u, v in [
        (7354673373747273033, 4640282259296926456),
        (3024080518587943907662978975235597217368769, 1907982376372936661174533424217656928480502),
        (54844755627853548987519429956992030212501, 34603188152968443072312089205701737714106),
    ]:
        err = v * delta - u
        assert math.gcd(u, v) == 1
        if v < 10 ** 19:
            assert 4 * 10 ** 18 < v and 4 * 10 ** 18 * abs(err) + 200 * v / (X * L) < 1
        elif v > 10 ** 42:
            assert 0 < err * 10 ** 43 < R(".4") and 200 * v / (R(".6") * L) < 2 ** 160
        else:
            assert 0 < err * 6 * 10 ** 40 < R(".42") and 200 * v / (R(".58") * L) < 2 ** 144
    assert X * L / Q > R("7.95") and R(200) / 2 ** 86 < lam < L / Q
    assert 23 * 32768 + 200 < 3 * 795 * 32768 // 100 and 7 * 32768 + 200 < 795 * 32768 // 100
    bbm = ceil_arb(R("36.1") * 988 * ((R(12) * 10 ** 40 / 494 + R(".5")).log() + T.log() + R(".4")) ** 2 / T ** 4)
    assert bbm == data["analytic"]["bbm_upper"] == 193416133
    print(f"[PASS] Salikhov Pade cutoff (m=196): {data['analytic']['pade_cutoff']}, h_min <= {data['analytic']['pade_height_upper']}, "
          f"refined K <= {data['analytic']['refined_K_upper']}")

    # 4. Prefix ladder (24 blocks -> 9,282,976) & 14 high windows -> 7,944,440,513
    blocks = data["prefix"]["blocks"]
    cost = R(10000)
    n_cur = 86
    for b in blocks:
        assert n_cur == b["N"]
        if "d" in b:
            d0 = b["d"]
            small = n_cur + (585 * d0 + 999) // 1000
            assert small == b["small"] and b["W"] == small + (small + b["G"] - 1) // b["G"] and d0 + b["W"] <= n_cur + 2 * d0 + 63
            add = 2 * d0 + 64
        else:
            add = b["t"]
        cost += n_cur * (delta ** b["r"] - 1) / alpha
        verify_out = ceil_arb(n_cur + alpha * (n_cur + add - 1) - 1 + R(2) ** -65)
        assert b["out"] >= verify_out
        n_cur = b["out"]
    assert n_cur == 9282976 and ceil_arb(cost) == 77252990
    assert [sum(b["r"] for b in blocks[i:]) for i in range(3)] == [92, 85, 78]

    lad = [H]
    for b in data["high_windows"]:
        n_cur = lad[-1]
        t0 = (n_cur + b["G"] - 1) // b["G"]
        assert b["W"] == n_cur + t0 and n_cur == b["N"]
        lad.append(ceil_arb(n_cur + alpha * (n_cur + t0)))
        assert b["out"] == lad[-1]
    assert lad == data["high_ladder"] and len(lad) == 15 and lad[-1] == 7944440513
    print(f"[PASS] Prefix ladder (24 blocks, 92/85/78, cost <= 77,252,990) & 14 high windows to {lad[-1]:,}")

    # 5. Crossing ledger integration (158 finite rows + 1 asymptotic row = 32,866,725 visited boxes)
    rows = data["crossings"]
    assert len(rows) == 159 and sum(q["boxes"] for q in rows) == 32866725 and rows[-1]["boxes"] == 32761
    assert sum(q["boxes"] for q in rows[:-1]) == 32833964
    reg = defaultdict(dict)
    for z in rows[:-1]:
        slopes = reg[z["k"], F(z["b"])]
        tv = F(z["t"])
        slopes[tv] = min(slopes.get(tv, 20000), z["R10000"])
    V = (R(500) / 3 + 6) / H
    assert (1 + (2 * beta - 8).exp() + (2 * V).sqrt() + 3 * V + R(1) / H) ** 2 / R(".997") < R("1.02")
    assert 151 * beta < 100 * R(".348508")

    caps = [10 ** 100] * 120
    for idx, n_val in enumerate(lad):
        offset = (R(n_val) / H).log()
        choices = []
        for (k, b_val), rates in reg.items():
            old = F(0)
            rate = None
            parts = []
            for t_val, r_val in sorted(rates.items()):
                if rate and r_val >= rate:
                    continue
                parts.append((rate, (rational(t_val) - offset.max(rational(old))).max(R(0))))
                rate = r_val
                old = t_val
                charge = k * sum(length * (1 - R(r_val) / v if v else 1) for v, length in parts)
                choices.append((rational(b_val), beta * r_val / 10000, charge))
        for i in range(idx * 2, 120):
            j = i - 2 * idx
            options = [R(n_val) * delta ** j, n_val * (R(".348508") * j).max(R(16)).exp()]
            options.extend(n_val * b_v.max(r_v * j + c_v).exp() for b_v, r_v, c_v in choices)
            for val_opt in options:
                fl_val = int(val_opt.upper().floor().unique_fmpz())
                if fl_val < caps[i]:
                    caps[i] = fl_val
    assert caps == data["per_rise"]
    U = [0]
    for c in caps:
        U.append(c + U[-1])
    assert U == data["U"]
    print(f"[PASS] Re-integrated 158 finite crossing rows (32,833,964 boxes + 32,761 asym = 32,866,725); U[0..120] exact match")

    # 6. Cut tables, M* = 192 / 193 / 196, M = 197 fail, and Lean table match
    lean_src = LEAN_TERM_PATH.read_text()
    for name, M, o, charge in [
        ("tier1_pure", 192, 92, 1020000000),
        ("tier1", 193, 93, 2000100000000),
        ("tier2_local", 196, 93, 2000100000000),
        ("tier2", 196, 93, 1020000000),
    ]:
        C = [2 * charge + U[25] + v for v in U]
        assert C == data[name]["C"] and M == data[name]["Mstar"]
        label = "pure" if charge == 1020000000 else "elem"
        raw = lean_src.split(f"def C_r4_{label}_table_54_to_110 : List Nat := [")[1].split("]")[0]
        table = list(map(int, re.findall(r"^\s*(\d+)", raw, re.M)))
        assert table == C[54:111]
        for m_test in [M, M + 1]:
            assert m_test // 2 - (o - 14) <= 25
            z = m_test - o
            conds = [(z + 7, exact(L / lam)), (140 - o + 7, 4 * 10 ** 18), (z - 23, 4 * 10 ** 18), (z - 7, W)]
            conds += [(z - 3, Q), (z - 2, 2 * Q), (z, 3 * Q)] if M == 196 else [(z, Q)]
            fails = [i for i, cap_val in conds if C[i] >= cap_val]
            assert (not fails) == (m_test == M)
            if m_test == 197:
                assert fails == [97, 101]
        print(f"[PASS] {name:11s}: M* = {M} PASS, M = {M + 1} FAIL (Lean C_r4_{label} table exact match)")

    # 7. Six-branch terminal gate schedule & partition
    for a0 in [1, 2]:
        for m0 in range(193 + a0, 197):
            for span in range(4 - a0):
                hard = 11 - a0 - span
                for gate_b, p_off in [(158, 86), (96, 89), (92, 90), (86, 93)]:
                    start = 196 - p_off - 99 - a0
                    end = m0 - 4 + a0
                    for t0 in range(start - span, end + 1):
                        assert any((t0 + sh) % m0 < 93 + 100 + a0 and m0 - ((t0 + sh) % m0) < p_off + 100 + a0 for sh in [0, span])
                for high_flag in [True, False]:
                    e0 = span + int(span == 1 and a0 == 1 and not high_flag)
                    match = [v for v in data["terminals"] if (v["a"], v["rho"], v["e"]) == (a0, span, e0)]
                    assert len(match) == 1
                    row = match[0]
                    assert row["hard"] == hard and row["tail_count"] == 3 - a0 - e0
                    gates = [144 if i >= hard else 96 if i >= hard - 3 else 92 if i == hard - 4 else 86 for i in range(1, 13)]
                    assert gates == row["gates"] and 12 <= end
                    b_gate = 92 if (a0, span, e0) == (1, 1, 1) else 86
                    assert a0 * lam > R(200) / 2 ** 144 + R(3 - a0 - e0) / 2 ** b_gate + sum(R(2) ** -g for g in gates[: hard - 1])
    assert 196 < 6 * 2 ** 14 and 3 ** 92 < 2 ** 149 and 3 ** 86 < 2 ** 137
    for key, val_tot in data["terminal_totals"].items():
        assert sum(row[key] for row in data["terminals"]) == val_tot
    print("[PASS] Six-branch gate schedule, middle budget (196/2^158 < 6/2^144), and terminal totals verified")
    print("\nALL 768-BIT ARB CUT & CERTIFICATE CHECKS PASSED.")


if __name__ == "__main__":
    main()
