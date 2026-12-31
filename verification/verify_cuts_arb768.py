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
  7. Post-semantic repository integrity verification (.zenodo.json, receipts,
     unified recursive inventory scan, SHA256SUMS, and pinned immutable digests).
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import copy
import hashlib
import math
import os
import re
import shutil
import subprocess
import tempfile
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from pathlib import Path
from typing import Any, Dict

from flint import arb as R, ctx, fmpz_mat

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verifier_patched as vp

ctx.prec = 768
ctx.threads = 1

REPO_DEFAULT = SCRIPT_DIR.parent


def exact(a: R) -> int:
    return int(a.floor().unique_fmpz())


def ceil_arb(x: R) -> int:
    return -int((-x).floor().unique_fmpz())


def rational(v: F) -> R:
    return R(v.numerator) / v.denominator


def _extract_lean_table(lean_src: str, label: str) -> list[int]:
    marker = f"def C_r4_{label}_table_54_to_110 : List Nat := ["
    parts = lean_src.split(marker)
    vp._require(len(parts) == 2, f"Missing or duplicate Lean table definition for {label}")
    body_parts = parts[1].split("]")
    vp._require(len(body_parts) >= 2, f"Unterminated Lean table definition for {label}")
    return [int(tok) for tok in re.findall(r"^\s*([0-9]+)", body_parts[0], re.M | re.ASCII)]


def verify_cuts_semantics(data: Dict[str, Any], lean_src: str, *, quiet: bool = False) -> None:
    """Run all 768-bit Arb cut, determinant, Pade, prefix, crossing, and terminal checks."""
    ctx.prec = 768
    ctx.threads = 1

    vp._require_dict(data, "certified_summary_m196.json")
    vp._require_str(lean_src, "TerminalReduction.lean")

    L = R(2).log()
    T = R(3).log()
    X = 2 ** 71
    delta = T / L
    alpha = delta - 1
    beta = R(23079) / 100000
    H = 9283000

    # 1. Convergents of log_2(3) through q_43
    x = delta
    p0, q0 = 0, 1
    p1, q1 = 1, 0
    cf = []
    for i in range(45):
        n = exact(x)
        p0, p1 = p1, p0 + n * p1
        q0, q1 = q1, q0 + n * q1
        vp._require(abs(p1 * q0 - p0 * q1) == 1, f"Unimodular determinant failed at CF index {i}")
        vp._require(bool((-1) ** (i + 1) * (p1 * L - q1 * T) > 0), f"CF sign check failed at index {i}")
        x = 1 / (x - n)
        cf.append((p1, q1))

    P, Q = cf[43]
    W = cf[41][1]
    lam = P * L - Q * T
    data_P = vp._require_int(data.get("P"), "summary.P")
    data_Q = vp._require_int(data.get("Q"), "summary.Q")
    data_W = vp._require_int(data.get("W"), "summary.W")
    vp._require((P, Q, W) == (data_P, data_Q, data_W), f"(P, Q, W) mismatch: {(P, Q, W)} != {(data_P, data_Q, data_W)}")
    vp._require(
        cf[41][0] * Q - P * W == 1 and (-P * W) % Q == 1 and 2 * W < Q,
        "Unimodular q_43/q_41 lattice identity failed",
    )
    analytic = vp._require_dict(data.get("analytic"), "summary.analytic")
    lam_floor_200 = vp._require_int(analytic.get("lambda_floor_200"), "analytic.lambda_floor_200")
    vp._require(exact(lam * 2 ** 200) == lam_floor_200, "200-bit lambda floor mismatch")
    if not quiet:
        print(f"[PASS] Unimodular q_43 basis: P={P}, Q={Q}, W={W}")

    # 2. Elementary Incoming-Run Determinant Lemma (paper/INCOMING.md)
    A, B, R0, S = 2 * 10 ** 9, 1000, 80_000_000, 400_000
    N = A * B
    grid = R0 * S
    margin = (grid - A - B) ** 2 - 8 * grid * N
    vp._require(
        margin > 0 and grid > A + B and R0 + 12 * 10 ** 40 * S < 2 ** 156 and 2 * R0 + 494 < N < 2 ** 41,
        "Elementary incoming determinant parameter bounds failed",
    )
    bits = N * (41 + 156 * A + (2 * R0 + 494 * S) * B)
    val = N * (N - 2 * A + 1) // 4
    vp._require(2 * bits < 3 * val, "Elementary incoming determinant 2*bits < 3*val failed")
    elem_rec = vp._require_dict(data.get("elementary"), "summary.elementary")
    vp._require(bits == vp._require_int(elem_rec.get("det_bits_lt"), "elementary.det_bits_lt"), "det_bits_lt mismatch")
    vp._require(
        4 * val == vp._require_int(elem_rec.get("det_v3_times4_ge"), "elementary.det_v3_times4_ge"),
        "det_v3_times4_ge mismatch",
    )
    ratio_exact = bits / (delta * val)
    ratio_elem = R(2) * bits / (3 * val)
    if not quiet:
        print(
            f"[PASS] Incoming determinant: exact ratio bits/(log2(3)*val_lb) = {ratio_exact.str(10)}, "
            f"elementary ratio 2*bits/(3*val_lb) = {ratio_elem.str(10)} (< 1)"
        )

    # Small concrete fmpz_mat rank and 3-adic valuation controls (N = 6, 12, 20)
    for a0, b0, r0, s0 in [(2, 3, 12, 9), (3, 4, 15, 12), (4, 5, 20, 16)]:
        n0 = a0 * b0
        mod = 3 ** n0
        l0 = r0 + 9
        z0 = -pow(2, -l0, mod) % mod
        y0 = z0 if z0 % 2 else z0 + mod
        vp._require(
            y0 % 2 == 1 and y0 > 1 and (2 ** l0 * y0 + 1) % mod == 0,
            f"3-adic lift witness check failed for n0={n0}",
        )
        mat = []
        for i in range(a0):
            for j in range(b0):
                row = []
                for u in range(r0):
                    for v in range(s0):
                        xv = u + l0 * v
                        entry = (xv ** i) * (4 ** (j * u)) * (y0 ** (2 * v * (b0 - j - 1)))
                        row.append(entry)
                        vp._require(
                            (
                                entry
                                - (y0 ** (2 * v * (b0 - 1)))
                                * (xv ** i)
                                * sum(3 ** h * comb(j * xv, h) for h in range(n0))
                            )
                            % mod
                            == 0,
                            f"3-adic binomial congruence failed at n0={n0}",
                        )
                mat.append(row)
        vp._require(fmpz_mat(mat).rank() == n0, f"fmpz_mat full rank check failed for n0={n0}")
        det_val = int(fmpz_mat([row[:n0] for row in mat]).det())
        vp._require(det_val != 0, f"Zero minor determinant at n0={n0}")
        v3 = 0
        while det_val % 3 == 0:
            v3 += 1
            det_val //= 3
        vp._require(4 * v3 >= n0 * (n0 - 2 * a0 + 1), f"3-adic valuation lower bound failed at n0={n0}")
    if not quiet:
        print("[PASS] Concrete fmpz_mat incoming-determinant controls (N = 6, 12, 20)")

    # 3. Salikhov Pade 49 subintervals, global cutoff, refined K ceiling, and auxiliary pairs
    vp._require(
        all((u + 1) * (49 - u) * max(abs(u - 25), abs(u - 24)) * 128 < 1176 ** 2 for u in range(49)),
        "Salikhov Pade 49-subinterval bound failed",
    )
    vp._require(43 ** 6 < 2 ** 21 * 69 ** 2 and 4 * 16 * 40 * 1024 > 1225 ** 2, "Salikhov auxiliary integer bounds failed")
    for m in [193, 196]:
        def h_fn(k: int, m_val: int = m) -> R:
            return 621 + (R(m_val).log() + 50 * R(k).log()) / L

        def gap_fn(k: int, m_val: int = m) -> R:
            return k - delta ** m_val / alpha * h_fn(k, m_val)

        lo, hi = 10, 10 ** 45
        vp._require(bool(gap_fn(lo) < 0 < gap_fn(hi)), f"Salikhov Pade bracket failed for m={m}")
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if gap_fn(mid) > 0:
                hi = mid
            else:
                vp._require(bool(gap_fn(mid) < 0), f"Salikhov Pade sign undecided at mid={mid}")
                lo = mid
        cap = ceil_arb(R(m * H) * (R(348508) * (m - 1) / 1_000_000).exp())
        vp._require(cap < 6 * 10 ** 40 and ceil_arb(h_fn(hi)) <= 8103, f"Refined K or h_min bound failed for m={m}")
        rec = vp._require_dict(data.get("analytic" if m == 196 else "tier1_analytic"), f"analytic(m={m})")
        vp._require(
            (hi, ceil_arb(h_fn(hi)), cap)
            == (
                vp._require_int(rec.get("pade_cutoff"), "rec.pade_cutoff"),
                vp._require_int(rec.get("pade_height_upper"), "rec.pade_height_upper"),
                vp._require_int(rec.get("refined_K_upper"), "rec.refined_K_upper"),
            ),
            f"Salikhov analytic triple mismatch for m={m}",
        )
    vp._require(bool(delta + 1 / (X * L) < 2 and 2 * delta > 3), "Basic delta range check failed")
    for u, v in [
        (7354673373747273033, 4640282259296926456),
        (3024080518587943907662978975235597217368769, 1907982376372936661174533424217656928480502),
        (54844755627853548987519429956992030212501, 34603188152968443072312089205701737714106),
    ]:
        err = v * delta - u
        vp._require(math.gcd(u, v) == 1, f"Auxiliary pair ({u}, {v}) not coprime")
        if v < 10 ** 19:
            vp._require(
                bool(4 * 10 ** 18 < v and 4 * 10 ** 18 * abs(err) + 200 * v / (X * L) < 1),
                "Small auxiliary pair bound failed",
            )
        elif v > 10 ** 42:
            vp._require(
                bool(0 < err * 10 ** 43 < R(".4") and 200 * v / (R(".6") * L) < 2 ** 160),
                "Large auxiliary pair bound failed",
            )
        else:
            vp._require(
                bool(0 < err * 6 * 10 ** 40 < R(".42") and 200 * v / (R(".58") * L) < 2 ** 144),
                "Medium auxiliary pair bound failed",
            )
    vp._require(bool(X * L / Q > R("7.95") and R(200) / 2 ** 86 < lam < L / Q), "Lambda/Q threshold bounds failed")
    vp._require(
        23 * 32768 + 200 < 3 * 795 * 32768 // 100 and 7 * 32768 + 200 < 795 * 32768 // 100,
        "Gate residue margin bounds failed",
    )
    bbm = ceil_arb(R("36.1") * 988 * ((R(12) * 10 ** 40 / 494 + R(".5")).log() + T.log() + R(".4")) ** 2 / T ** 4)
    vp._require(
        bbm == vp._require_int(analytic.get("bbm_upper"), "analytic.bbm_upper") == 193416133,
        f"BBM reference upper bound mismatch: {bbm}",
    )
    if not quiet:
        print(
            f"[PASS] Salikhov Pade cutoff (m=196): {analytic['pade_cutoff']}, "
            f"h_min <= {analytic['pade_height_upper']}, refined K <= {analytic['refined_K_upper']}"
        )

    # 4. Prefix ladder (24 blocks -> 9,282,976) & 14 high windows -> 7,944,440,513
    prefix_obj = vp._require_dict(data.get("prefix"), "summary.prefix")
    blocks = vp._require_list(prefix_obj.get("blocks"), "prefix.blocks")
    cost = R(10000)
    n_cur = 86
    for idx, b in enumerate(blocks):
        b_dict = vp._require_dict(b, f"prefix.blocks[{idx}]")
        b_N = vp._require_int(b_dict.get("N"), f"prefix.blocks[{idx}].N")
        b_r = vp._require_int(b_dict.get("r"), f"prefix.blocks[{idx}].r", min_val=1)
        b_out = vp._require_int(b_dict.get("out"), f"prefix.blocks[{idx}].out")
        vp._require(n_cur == b_N, f"Prefix block {idx} chain break: {n_cur} != {b_N}")
        if "d" in b_dict:
            d0 = vp._require_int(b_dict.get("d"), f"prefix.blocks[{idx}].d")
            b_small = vp._require_int(b_dict.get("small"), f"prefix.blocks[{idx}].small")
            b_W = vp._require_int(b_dict.get("W"), f"prefix.blocks[{idx}].W")
            b_G = vp._require_int(b_dict.get("G"), f"prefix.blocks[{idx}].G", min_val=1)
            small = n_cur + (585 * d0 + 999) // 1000
            vp._require(
                small == b_small and b_W == small + (small + b_G - 1) // b_G and d0 + b_W <= n_cur + 2 * d0 + 63,
                f"CRT prefix block {idx} inequality failed",
            )
            add = 2 * d0 + 64
        else:
            add = vp._require_int(b_dict.get("t"), f"prefix.blocks[{idx}].t")
        cost += n_cur * (delta ** b_r - 1) / alpha
        verify_out = ceil_arb(n_cur + alpha * (n_cur + add - 1) - 1 + R(2) ** -65)
        vp._require(b_out >= verify_out, f"Prefix block {idx} output cap {b_out} < verified {verify_out}")
        n_cur = b_out
    vp._require(n_cur == 9282976 and ceil_arb(cost) == 77252990, f"Prefix terminal cap/cost mismatch: {n_cur}, {ceil_arb(cost)}")
    vp._require(
        [sum(b["r"] for b in blocks[i:]) for i in range(3)] == [92, 85, 78],
        "Prefix segment totals [92, 85, 78] mismatch",
    )

    lad = [H]
    high_windows = vp._require_list(data.get("high_windows"), "summary.high_windows")
    for idx, b in enumerate(high_windows):
        b_dict = vp._require_dict(b, f"high_windows[{idx}]")
        n_cur = lad[-1]
        b_G = vp._require_int(b_dict.get("G"), f"high_windows[{idx}].G", min_val=1)
        b_W = vp._require_int(b_dict.get("W"), f"high_windows[{idx}].W")
        b_N = vp._require_int(b_dict.get("N"), f"high_windows[{idx}].N")
        b_out = vp._require_int(b_dict.get("out"), f"high_windows[{idx}].out")
        t0 = (n_cur + b_G - 1) // b_G
        vp._require(b_W == n_cur + t0 and n_cur == b_N, f"High window {idx} anchor/W mismatch")
        lad.append(ceil_arb(n_cur + alpha * (n_cur + t0)))
        vp._require(b_out == lad[-1], f"High window {idx} out mismatch: {b_out} != {lad[-1]}")
    high_ladder = [vp._require_int(v, f"high_ladder[{i}]") for i, v in enumerate(vp._require_list(data.get("high_ladder"), "summary.high_ladder"))]
    vp._require(lad == high_ladder and len(lad) == 15 and lad[-1] == 7944440513, "High ladder mismatch")
    if not quiet:
        print(f"[PASS] Prefix ladder (24 blocks, 92/85/78, cost <= 77,252,990) & 14 high windows to {lad[-1]:,}")

    # 5. Crossing ledger integration (158 finite rows + 1 asymptotic row = 32,866,725 visited boxes)
    rows = vp._require_list(data.get("crossings"), "summary.crossings")
    vp._require(
        len(rows) == 159
        and sum(vp._require_int(q["boxes"], "crossings.boxes") for q in rows) == 32866725
        and vp._require_int(rows[-1]["boxes"], "crossings[-1].boxes") == 32761,
        "Crossing row count or total box count mismatch",
    )
    vp._require(sum(q["boxes"] for q in rows[:-1]) == 32833964, "Finite crossing box total mismatch")
    reg: Dict[tuple[int, F], Dict[F, int]] = defaultdict(dict)
    for idx, z in enumerate(rows[:-1]):
        z_dict = vp._require_dict(z, f"crossings[{idx}]")
        z_k = vp._require_int(z_dict.get("k"), f"crossings[{idx}].k")
        z_r10k = vp._require_int(z_dict.get("R10000"), f"crossings[{idx}].R10000")
        slopes = reg[z_k, F(vp._require_str(z_dict.get("b"), f"crossings[{idx}].b"))]
        tv = F(vp._require_str(z_dict.get("t"), f"crossings[{idx}].t"))
        slopes[tv] = min(slopes.get(tv, 20000), z_r10k)
    V = (R(500) / 3 + 6) / H
    vp._require(
        bool((1 + (2 * beta - 8).exp() + (2 * V).sqrt() + 3 * V + R(1) / H) ** 2 / R(".997") < R("1.02")),
        "Wronskian V factor upper bound failed",
    )
    vp._require(bool(151 * beta < 100 * R(".348508")), "Beta/growth slope consistency failed")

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
    per_rise = [vp._require_int(v, f"per_rise[{i}]") for i, v in enumerate(vp._require_list(data.get("per_rise"), "summary.per_rise", length=120))]
    vp._require(caps == per_rise, "Re-integrated per_rise array does not match certified summary")
    U = [0]
    for c in caps:
        U.append(c + U[-1])
    data_U = [vp._require_int(v, f"U[{i}]") for i, v in enumerate(vp._require_list(data.get("U"), "summary.U", length=121))]
    vp._require(U == data_U, "Cumulative U[0..120] array does not match certified summary")
    if not quiet:
        print("[PASS] Re-integrated 158 finite crossing rows (32,833,964 boxes + 32,761 asym = 32,866,725); U[0..120] exact match")

    # 6. Cut tables, M* = 192 / 193 / 196, M = 197 fail, and Lean table match
    for name, M, o, charge in [
        ("tier1_pure", 192, 92, 1020000000),
        ("tier1", 193, 93, 2000100000000),
        ("tier2_local", 196, 93, 2000100000000),
        ("tier2", 196, 93, 1020000000),
    ]:
        tier_obj = vp._require_dict(data.get(name), f"summary.{name}")
        C = [2 * charge + U[25] + v for v in U]
        data_C = [vp._require_int(v, f"{name}.C[{i}]") for i, v in enumerate(vp._require_list(tier_obj.get("C"), f"{name}.C", length=121))]
        data_Mstar = vp._require_int(tier_obj.get("Mstar"), f"{name}.Mstar")
        vp._require(C == data_C and M == data_Mstar, f"Cut table or Mstar mismatch for {name}")
        label = "pure" if charge == 1020000000 else "elem"
        table = _extract_lean_table(lean_src, label)
        vp._require(table == C[54:111], f"Lean C_r4_{label}_table_54_to_110 mismatch for {name}")
        for m_test in [M, M + 1]:
            vp._require(m_test // 2 - (o - 14) <= 25, f"Index bound failed for {name} m={m_test}")
            z = m_test - o
            conds = [(z + 7, exact(L / lam)), (140 - o + 7, 4 * 10 ** 18), (z - 23, 4 * 10 ** 18), (z - 7, W)]
            conds += [(z - 3, Q), (z - 2, 2 * Q), (z, 3 * Q)] if M == 196 else [(z, Q)]
            fails = [i for i, cap_val in conds if C[i] >= cap_val]
            vp._require((not fails) == (m_test == M), f"Expected pass={m_test == M} for {name} m={m_test}, got fails={fails}")
            if m_test == 197:
                vp._require(fails == [97, 101], f"Expected M=197 failure indices [97, 101], got {fails}")
        if not quiet:
            print(f"[PASS] {name:11s}: M* = {M} PASS, M = {M + 1} FAIL (Lean C_r4_{label} table exact match)")

    # 7. Six-branch terminal gate schedule & partition
    terminals = vp._require_list(data.get("terminals"), "summary.terminals", length=6)
    for t_idx, trow in enumerate(terminals):
        td = vp._require_dict(trow, f"terminals[{t_idx}]")
        for k in ("a", "rho", "e", "hard", "tail_count", "classes", "nodes", "direct", "survivors", "ns"):
            vp._require_int(td.get(k), f"terminals[{t_idx}].{k}")
        vp._require(td["survivors"] == 0, f"terminals[{t_idx}] has nonzero survivors")

    for a0 in [1, 2]:
        for m0 in range(193 + a0, 197):
            for span in range(4 - a0):
                hard = 11 - a0 - span
                end = m0 - 4 + a0
                for gate_b, p_off in [(158, 86), (96, 89), (92, 90), (86, 93)]:
                    start = 196 - p_off - 99 - a0
                    for t0 in range(start - span, end + 1):
                        vp._require(
                            any(
                                (t0 + sh) % m0 < 93 + 100 + a0 and m0 - ((t0 + sh) % m0) < p_off + 100 + a0
                                for sh in [0, span]
                            ),
                            f"Terminal cover gap at a={a0}, m={m0}, span={span}, gate_b={gate_b}, t0={t0}",
                        )
                for high_flag in [True, False]:
                    e0 = span + int(span == 1 and a0 == 1 and not high_flag)
                    match = [v for v in terminals if (v["a"], v["rho"], v["e"]) == (a0, span, e0)]
                    vp._require(len(match) == 1, f"Missing unique terminal branch for (a={a0}, rho={span}, e={e0})")
                    row = match[0]
                    vp._require(
                        row["hard"] == hard and row["tail_count"] == 3 - a0 - e0,
                        f"Terminal branch hard/tail_count mismatch for {(a0, span, e0)}",
                    )
                    gates = [144 if i >= hard else 96 if i >= hard - 3 else 92 if i == hard - 4 else 86 for i in range(1, 13)]
                    row_gates = [vp._require_int(g, "terminal.gate") for g in vp._require_list(row.get("gates"), "terminal.gates", length=12)]
                    vp._require(gates == row_gates and 12 <= end, f"Terminal gates mismatch for {(a0, span, e0)}")
                    b_gate = 92 if (a0, span, e0) == (1, 1, 1) else 86
                    vp._require(
                        bool(
                            a0 * lam
                            > R(200) / 2 ** 144 + R(3 - a0 - e0) / 2 ** b_gate + sum(R(2) ** -g for g in gates[: hard - 1])
                        ),
                        f"Terminal gate budget inequality failed for {(a0, span, e0)}",
                    )
    vp._require(196 < 6 * 2 ** 14 and 3 ** 92 < 2 ** 149 and 3 ** 86 < 2 ** 137, "Middle budget integer bounds failed")
    term_totals = vp._require_dict(data.get("terminal_totals"), "summary.terminal_totals")
    for key, val_tot in term_totals.items():
        vp._require_int(val_tot, f"terminal_totals.{key}")
        vp._require(sum(row[key] for row in terminals) == val_tot, f"terminal_totals.{key} sum mismatch")
    if not quiet:
        print("[PASS] Six-branch gate schedule, middle budget (196/2^158 < 6/2^144), and terminal totals verified")


def verify_repo(repo_root: Path, *, quiet: bool = False) -> None:
    session = vp.RepoSession(repo_root)
    data = session.read_json("certificates/certified_summary_m196.json")
    lean_src = session.read_text("lean/CollatzCycle/TerminalReduction.lean")
    # Run ALL mathematical/semantic checks FIRST so math corruption emits math diagnostics.
    verify_cuts_semantics(data, lean_src, quiet=quiet)
    # Enforce repository integrity AFTER semantic checks using the same single-read bytes_cache.
    session.verify_release_integrity()
    if not quiet:
        print("[PASS] Repository integrity (.zenodo.json, inventory, SHA256SUMS, pinned digests) verified")
        print("\nALL 768-BIT ARB CUT & CERTIFICATE CHECKS PASSED.")


def run_selftest(repo_root: Path) -> None:
    # 1. Pre-validate clean baseline first.
    session = vp.RepoSession(repo_root)
    base_data = session.read_json("certificates/certified_summary_m196.json")
    base_lean = session.read_text("lean/CollatzCycle/TerminalReduction.lean")
    verify_cuts_semantics(base_data, base_lean, quiet=True)
    session.verify_release_integrity()

    # 2. In-memory math mutation controls on deep-copied baselines.
    mut_c = copy.deepcopy(base_data)
    mut_c["tier2_local"]["C"][100] += 1
    vp._expect_rejected(lambda: verify_cuts_semantics(mut_c, base_lean, quiet=True), "mutated C[100]")

    mut_bool = copy.deepcopy(base_data)
    mut_bool["P"] = True
    vp._expect_rejected(lambda: verify_cuts_semantics(mut_bool, base_lean, quiet=True), "bool as P")

    mut_lean = base_lean.replace(str(base_data["tier2_local"]["C"][100]), str(base_data["tier2_local"]["C"][100] + 1), 1)
    vp._expect_rejected(lambda: verify_cuts_semantics(base_data, mut_lean, quiet=True), "mutated Lean table")

    # 3. Subprocess check with flag propagation (-B, -O/-OO) against a mutated temp repo copy.
    with tempfile.TemporaryDirectory() as td:
        tmp_repo = Path(td) / "repo_copy"
        shutil.copytree(repo_root, tmp_repo, ignore=shutil.ignore_patterns(".git", "__pycache__"))
        # Mutate README.md AND refresh SHA256SUMS so only pinned immutable digests catch it.
        readme = tmp_repo / "README.md"
        readme.write_bytes(readme.read_bytes() + b"tampered\n")
        new_lines = []
        for rel in vp.EXPECTED_MANIFEST_FILES:
            h = hashlib.sha256((tmp_repo / rel).read_bytes()).hexdigest()
            new_lines.append(f"{h}  {rel}")
        (tmp_repo / "SHA256SUMS").write_text("\n".join(new_lines) + "\n", encoding="utf-8")

        proc = subprocess.run(
            vp.python_cmd(str(Path(__file__).resolve()), "--repo-root", str(tmp_repo)),
            capture_output=True,
            text=True,
            check=False,
        )
        vp._require(proc.returncode != 0, "Selftest failed: mutated README.md + refreshed SHA256SUMS was not rejected")

        # Also test hidden .lean inside .git/ is rejected.
        readme.write_bytes(session.read_bytes("README.md"))
        (tmp_repo / "SHA256SUMS").write_bytes(session.read_bytes("SHA256SUMS"))
        (tmp_repo / ".git").mkdir()
        (tmp_repo / ".git" / "hidden.LEAN").write_bytes(b"-- sneaky\n")
        proc2 = subprocess.run(
            vp.python_cmd(str(Path(__file__).resolve()), "--repo-root", str(tmp_repo)),
            capture_output=True,
            text=True,
            check=False,
        )
        vp._require(proc2.returncode != 0, "Selftest failed: .git/hidden.LEAN was not rejected")

    print("[PASS] verify_cuts_arb768.py --selftest passed (baseline + math + pinned-digest + .git/.lean controls)")


def main() -> int:
    parser = argparse.ArgumentParser(description="768-bit Arb cut, determinant, crossing, and certificate verifier")
    parser.add_argument("positional_repo_root", nargs="?", type=Path, default=None, help="Optional repository root")
    parser.add_argument("--repo-root", type=Path, default=None, help="Repository root path")
    parser.add_argument("--selftest", action="store_true", help="Run baseline and negative self-tests")
    args = parser.parse_args()

    repo_root = vp.resolve_cli_repo_root(args.positional_repo_root, args.repo_root, REPO_DEFAULT)

    if args.selftest:
        run_selftest(repo_root)
    else:
        verify_repo(repo_root)
    return 0


if __name__ == "__main__":
    sys.exit(main())
