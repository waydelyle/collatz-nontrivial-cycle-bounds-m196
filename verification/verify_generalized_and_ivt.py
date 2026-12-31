#!/usr/bin/env python3
"""
verification/verify_generalized_and_ivt.py

Standalone 768-bit flint.arb verifier for:
  1. Parameterized hypothetical-floor single-step screens (at assumed n_min > 2^71;
     note that 2^71 is computationally verified ONLY for 3n + 1, NOT for 3n - 1 or 5n + 1):
       - 3n - 1: M* = 96 (226 records to 10^30, tail ratio 3.874e-6, first survivor m=97)
       - 5n + 1: M* = 52 under floor log2(3t+1) >= 72 (122 records, tail ratio 1.668e-6,
                 first survivor m=53, j=2); AND under the sharper valid floor
                 log2(3*2^71 + 1) ~ 72.585, the m=53 survivor is excluded (tail < 3.874e-6)
                 and the first survivor shifts to m=54, j=3.
  2. Sharp continuous-run-length relaxation for 3n + 1 (real k_j, integral K, S, m):
       - Excludes m <= 91 (163 records to 10^30, tail ratio 3.873e-7).
       - Encloses an exact IVT closure witness at m = 92, (K, S) = (Q_43, P_43)
         to width < 2.83e-73 (< 10^-65) via 240 rigorous bisections.
  3. Positive falsification controls: all 4 explicit nontrivial cycles for 3n - 1 and 5n + 1
     survive their respective screens strictly.
  4. Post-semantic repository integrity verification (.zenodo.json, receipts,
     unified recursive inventory scan, SHA256SUMS, and pinned immutable digests).
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import copy
import os
from pathlib import Path
from typing import Iterator, List, Optional, Tuple

from flint import arb as R, ctx

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verifier_patched as vp

ctx.prec = 768
ctx.threads = 1

REPO_DEFAULT = SCRIPT_DIR.parent
L = R(2).log()
T = R(3).log()
X = 2 ** 71


def exact(a: R) -> int:
    return int(a.floor().unique_fmpz())


def convergents() -> Iterator[Tuple[int, int]]:
    ctx.prec = 768
    ctx.threads = 1
    x = T / L
    p0, q0 = 0, 1
    p1, q1 = 1, 0
    for i in range(46):
        n = exact(x)
        p0, p1 = p1, p0 + n * p1
        q0, q1 = q1, q0 + n * q1
        vp._require(abs(p1 * q0 - p0 * q1) == 1, f"Unimodular determinant failed at convergent {i}")
        vp._require(bool((-1) ** (i + 1) * (p1 * L - q1 * T) > 0), f"Convergent sign check failed at {i}")
        x = 1 / (x - n)
        yield p1, q1


def records(p: int, sign: int, cut: int) -> Iterator[Tuple[int, int, R]]:
    vp._require_int(p, "p", min_val=3)
    vp._require(sign in (-1, 1), f"sign must be -1 or 1, got {sign!r}")
    vp._require_int(cut, "cut", min_val=1)
    u, v, w, z = 0, 1, 1, 0
    logp = R(p).log()
    while v + z <= cut:
        vp._require(w * v - z * u == 1, "Stern-Brocot determinant identity failed")
        a, b = u + w, v + z
        gap = a * L - b * logp
        if gap < 0:
            u, v = a, b
        else:
            vp._require(bool(gap > 0), "Arb precision insufficient to decide sign of gap")
            w, z = a, b
        if sign * gap > 0:
            yield a, b, abs(gap)


def verify_screen(
    p: int,
    sgn: int,
    m_excl: int,
    expected_records: int,
    expected_K: int,
    floor_val: R,
    *,
    quiet: bool = False,
) -> None:
    ctx.prec = 768
    ctx.threads = 1
    vp._require_int(p, "p", min_val=3)
    vp._require(sgn in (-1, 1), "sgn must be -1 or 1")
    vp._require_int(m_excl, "m_excl", min_val=1)
    vp._require_int(expected_records, "expected_records", min_val=1)
    vp._require_int(expected_K, "expected_K", min_val=1)

    lp = R(p).log()
    d = lp / L
    cut = 10 ** 30
    adj = 1 + R(2) ** -70
    vp._require(bool((d + 1) / lp + 1 < 4), f"Height parameter inequality failed for p={p}")
    log_u = (4 * R(cut)).log() + R(".38")
    vp._require(bool(log_u > 30), "log_u lower bound failed")
    ratios = {}
    for r in (m_excl, m_excl + 1):
        ratio = (d ** r - 1) / (d - 1) * (R(2 * r).log() + R("17.9") * lp * log_u ** 2) / (cut * L)
        vp._require(bool(ratio < 1), f"Infinite tail ratio >= 1 for p={p}, r={r}")
        ratios[r] = ratio
    rec = list(records(p, sgn, cut))
    vp._require(len(rec) == expected_records, f"Record count mismatch for p={p}: {len(rec)} != {expected_records}")

    def test_m(r: int) -> Optional[Tuple[int, int, int, str, str]]:
        geom = [R(0)]
        for _ in range(r):
            geom.append(1 + geom[-1] * d)
        for a, b, g in rec:
            for j in range(1, r + 1):
                H = (adj * (1023 * j + r) / (1024 * g)).log() / L
                if H < floor_val:
                    continue
                vp._require(bool(H > floor_val), "Ball overlap at floor_val")
                maxK = (geom[r - j + 1] + j - 1) * (H + 10 * (j > 1))
                if maxK > b:
                    return (a, b, j, H.str(12), maxK.str(12))
                vp._require(bool(maxK < b), "Ball overlap at maxK == b")
        return None

    vp._require(test_m(m_excl) is None, f"Unexpected survivor at m={m_excl} for {p}n{'+' if sgn > 0 else '-'}1")
    hit = test_m(m_excl + 1)
    vp._require(hit is not None and hit[1] == expected_K, f"First survivor mismatch at m={m_excl + 1}: {hit}")
    if not quiet:
        print(
            f"[PASS] {p}n{'+' if sgn > 0 else '-'}1 (floor={floor_val.str(8)}): "
            f"M*={m_excl}, records={len(rec)}, tail={ratios[m_excl].str(8)}, "
            f"first survivor m={m_excl + 1}, K={hit[1]}, j={hit[2]}"
        )


def verify_witness(p: int, sgn: int, seq: List[int]) -> bool:
    ctx.prec = 768
    ctx.threads = 1
    vp._require_int(p, "p", min_val=3)
    vp._require(sgn in (-1, 1), "sgn must be -1 or 1")
    vp._require(type(seq) is list and len(seq) > 0, "seq must be a non-empty list")
    for idx, elem in enumerate(seq):
        vp._require_int(elem, f"seq[{idx}]")
    if len(set(seq)) != len(seq):
        return False
    vals = []
    for x, y in zip(seq, seq[1:] + seq[:1]):
        z = x * p + sgn
        if z <= 0:
            return False
        v = (z & -z).bit_length() - 1
        if not (x > 0 and x % 2 == 1 and z == (y << v) and v >= 1):
            return False
        vals.append(v)
    S = sum(vals)
    K = len(seq)
    m = sum(v >= 2 for v in vals)
    g = sgn * (S * L - K * R(p).log())
    vp._require(bool(0 < g < R(m) / ((p - 2) * min(seq) - (sgn < 0))), "Cycle gap inequality failed")
    h = [(p - 2) * x + sgn for x in seq]
    small = [x for x, e in zip(h, vals[-1:] + vals[:-1]) if e > 1]
    j = sum(x <= 1024 * min(h) for x in small)
    d = R(p).log() / L
    H = ((1 + R(2) / min(h)) * (1023 * j + m) / (1024 * g)).log() / L
    vp._require(
        bool(H > R(min(h)).log() / L and K < (H + 10 * (j > 1)) * ((d ** (m - j + 1) - 1) / (d - 1) + j - 1)),
        "Positive control screen survival inequality failed",
    )
    return True


def closure_residual(h: R, P: int, Q: int) -> R:
    first = h * L
    v = first
    remain = R(Q)
    for _ in range(91):
        vp._require(bool(v > 72 * L), "IVT orbit dropped below 72*ln(2)")
        remain -= v / L
        v *= T / L
        v += (-v).exp().log1p() - L
    vp._require(bool(v > 72 * L and 1 < remain < v / L and P - Q > 91), "IVT terminal step bounds failed")
    peak = v + (T - L) * remain
    return (peak + (-(-peak).exp()).log1p() - (P - Q - 91) * L) - (first + (-(-first).exp()).log1p())


def verify_generalized_and_ivt(*, quiet: bool = False) -> Tuple[int, int, R]:
    ctx.prec = 768
    ctx.threads = 1
    cf = list(convergents())
    P, Q = cf[43]

    # 1. Positive controls
    controls = [
        (3, -1, [5, 7]),
        (3, -1, [17, 25, 37, 55, 41, 61, 91]),
        (5, 1, [13, 33, 83]),
        (5, 1, [17, 43, 27]),
    ]
    for p, sgn, seq in controls:
        vp._require(verify_witness(p, sgn, copy.deepcopy(seq)), f"Positive control failed for {p}n{'+' if sgn > 0 else '-'}1 {seq}")
    if not quiet:
        print("[PASS] All 4 explicit nontrivial cycle positive controls (3n-1 and 5n+1) verified")

    # 2. IVT continuous-run-length relaxation witness at m = 92, (K, S) = (Q_43, P_43)
    for m in range(32):
        closure_residual(R(73) + R(2 * m + 1) / 128 + R(0, "0.0078125"), P, Q)
    low, high = R(73), R(147) / 2
    vp._require(bool(closure_residual(low, P, Q) > 0 and closure_residual(high, P, Q) < 0), "IVT sign change bracket failed")
    for _ in range(240):
        mid = (low + high) / 2
        val = closure_residual(mid, P, Q)
        if val > 0:
            low = mid
        else:
            vp._require(bool(val < 0), "IVT bisection sign undecided")
            high = mid
    vp._require(
        bool(closure_residual(low, P, Q) > 0 and closure_residual(high, P, Q) < 0 and (high - low) < R("1e-65")),
        "IVT final enclosure width check failed",
    )
    if not quiet:
        print(f"[PASS] IVT m=92 closure witness enclosed to width {(high - low).str(8)} < 1e-65:")
        print(f"       h_0* = {low.str(74)}")

    # 3. Parameterized screens at assumed floor n_min > 2^71
    verify_screen(3, -1, 96, 226, 127940101513462006853, R(71), quiet=quiet)
    verify_screen(5, 1, 52, 122, 427478890695834754646, R(72), quiet=quiet)
    sharper_floor_5 = (3 * R(X) + 1).log() / L
    verify_screen(5, 1, 53, 122, 427478890695834754646, sharper_floor_5, quiet=quiet)
    verify_screen(3, 1, 91, 163, Q, R(71), quiet=quiet)
    return P, Q, low


def run_selftest(repo_root: Path) -> None:
    # Pre-validate clean baseline first.
    P, Q, _ = verify_generalized_and_ivt(quiet=True)
    vp.RepoSession(repo_root).verify_release_integrity()

    # Negative controls: false cycle witnesses rejected, bool element rejected, truncated IVT residual nonzero.
    vp._require(not verify_witness(3, -1, [5, 9]), "False 3n-1 witness [5, 9] was not rejected")
    vp._require(not verify_witness(5, 1, [13, 33, 85]), "False 5n+1 witness [13, 33, 85] was not rejected")
    vp._expect_rejected(lambda: verify_witness(3, -1, [True, 7]), "bool accepted in cycle witness")  # type: ignore[list-item]
    res_trunc = closure_residual(R("73.2504"), P, Q)
    vp._require(bool(res_trunc > R("1e-27")), "Truncated IVT witness residual check failed")
    print("[PASS] verify_generalized_and_ivt.py --selftest passed")


def main() -> int:
    parser = argparse.ArgumentParser(description="768-bit Arb generalized Collatz screens and IVT verifier")
    parser.add_argument("positional_repo_root", nargs="?", type=Path, default=None, help="Optional repository root")
    parser.add_argument("--repo-root", type=Path, default=None, help="Repository root path")
    parser.add_argument("--selftest", action="store_true", help="Run baseline and negative self-tests")
    args = parser.parse_args()

    repo_root = vp.resolve_cli_repo_root(args.positional_repo_root, args.repo_root, REPO_DEFAULT)

    if args.selftest:
        run_selftest(repo_root)
    else:
        verify_generalized_and_ivt(quiet=False)
        vp.RepoSession(repo_root).verify_release_integrity()
        print("[PASS] Repository integrity (.zenodo.json, inventory, SHA256SUMS, pinned digests) verified")
        print("\nALL GENERALIZED MAP & IVT RELAXATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
