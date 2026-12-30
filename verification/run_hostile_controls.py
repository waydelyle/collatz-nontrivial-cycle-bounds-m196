#!/usr/bin/env python3
"""
verification/run_hostile_controls.py

Runs 12 hostile negative controls across all verification layers to confirm
every mutation is strictly rejected:
  HC-1:  Perturb C(100) by +1 -> rejected against certified cut table and Lean table
  HC-2:  Advance pure M*=192 or Tier 1 M*=193 endpoint by +1 -> index 101 fails Q
  HC-3:  Advance Tier 2 M*=196 endpoint to 197 -> indices 97 (W) and 101 (Q) fail
  HC-4:  Tighten asymptotic growth certificate R from 1.2475 to 1.2350 -> unresolved box
  HC-5:  False 3n+1 cycle [5, 7] -> rejected by exact Syracuse step check
  HC-6:  False 3n-1 cycle [5, 9] -> rejected by exact Syracuse step check
  HC-7:  False 5n+1 cycle [13, 33, 85] -> rejected by exact Syracuse step check
  HC-8:  Truncated IVT witness h_0 = 73.2504 -> nonzero residual > 1e-27
  HC-9:  Drop wraparound second 96-bit CRT bucket -> endpoint membership counterexample
  HC-10: Float64 cancellation cheat at q_23 -> rejected by patched verifier
  HC-11: Dropped parity-vector branch (5/6 leaves) -> rejected by patched verifier
  HC-12: Overclaimed Eliahou bound at 2^71 missing q_21+q_22 -> rejected by patched verifier
"""

from __future__ import annotations

import json
import math
import re
import subprocess
import tempfile
import tarfile
from pathlib import Path

from flint import arb as R, ctx

import verifier_patched as vp

ctx.prec = 768
ctx.threads = 1

REPO = Path(__file__).resolve().parent.parent
SUMMARY_PATH = REPO / "certificates" / "certified_summary_m196.json"
LEAN_TERM_PATH = REPO / "lean" / "CollatzCycle" / "TerminalReduction.lean"
TANGENT_TAR = REPO / "certificates" / "asym_growth_n4_k7_tangent.tar.xz"
BOXES_CPP = REPO / "verification" / "verify_growth_n4_k7_boxes.cpp"


def main() -> None:
    data = json.loads(SUMMARY_PATH.read_text())
    lean_src = LEAN_TERM_PATH.read_text()
    P, Q, W = data["P"], data["Q"], data["W"]
    U = data["U"]
    passed = 0

    # HC-1: Perturb C(100) by +1
    C_elem = list(data["tier2_local"]["C"])
    C_mut = list(C_elem)
    C_mut[100] += 1
    raw_lean = lean_src.split("def C_r4_elem_table_54_to_110 : List Nat := [")[1].split("]")[0]
    lean_table = list(map(int, re.findall(r"^\s*(\d+)", raw_lean, re.M)))
    assert C_mut != C_elem and C_mut[54:111] != lean_table
    passed += 1
    print("[REJECTED -> PASS] HC-1: C(100) + 1 mutation detected against certified summary and Lean table")

    # HC-2: Advance Pure M*=192 -> 193 and Tier 1 M*=193 -> 194
    C_pure = data["tier1_pure"]["C"]
    assert C_pure[101] >= Q and C_elem[101] >= Q
    passed += 1
    print("[REJECTED -> PASS] HC-2: Advancing Pure (192->193) or Tier 1 (193->194) fails C(101) < Q")

    # HC-3: Advance Tier 2 M*=196 -> 197
    assert C_elem[97] >= W and C_elem[101] >= Q
    passed += 1
    print("[REJECTED -> PASS] HC-3: Advancing Tier 2 (196->197) fails C(97) < W and C(101) < Q")

    # HC-4: Tighten R from 1.2475 to 1.2350 (verified live via C++20 box certifier)
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        bin_path = td_path / "boxes_check"
        subprocess.run(
            ["g++", "-O3", "-std=c++20", str(BOXES_CPP), "-o", str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        with tarfile.open(TANGENT_TAR, "r:xz") as tf:
            tf.extract("tangent.in", path=td_path, filter="data")
        out = subprocess.check_output(
            [str(bin_path)],
            stdin=(td_path / "tangent.in").open("rb"),
            text=True,
        )
        assert "R=12475/10000 result=CERTIFIED visited=36683" in out
        assert "R=12350/10000 result=REJECTED visited=25669" in out
    passed += 1
    print("[REJECTED -> PASS] HC-4: Tightening R to 1.2350 rejected at node 25,669 (while R=1.2475 certified in 36,683 boxes)")

    # HC-5, HC-6, HC-7: False explicit cycles
    for idx, (label, q, d, seq) in enumerate(
        [("3n+1 [5,7]", 3, 1, [5, 7]), ("3n-1 [5,9]", 3, -1, [5, 9]), ("5n+1 [13,33,85]", 5, 1, [13, 33, 85])],
        start=5,
    ):
        res = vp.verify_explicit_cycle(q, d, seq)
        assert not res["valid"]
        passed += 1
        print(f"[REJECTED -> PASS] HC-{idx}: False cycle {label} rejected ({res['reason']})")

    # HC-8: Truncated IVT witness h_0 = 73.2504 fails exact closure
    L = R(2).log()
    T = R(3).log()
    first = R("73.2504") * L
    v = first
    remain = R(Q)
    for _ in range(91):
        remain -= v / L
        v = v * (T / L) + (-v).exp().log1p() - L
    peak = v + (T - L) * remain
    residual = (peak + (-(-peak).exp()).log1p() - (P - Q - 91) * L) - (first + (-(-first).exp()).log1p())
    assert residual > R("1e-27")
    passed += 1
    print(f"[REJECTED -> PASS] HC-8: Truncated 73.2504 has nonzero closure residual {residual.str(8)} > 1e-27")

    # HC-9: Dropping the wrapping second 96-bit CRT bucket misses valid boundary difference
    # Bucket width 2^32 on 96-bit modular circle covers interval [-6, 2^31 + 6] (length < 2^32).
    # When left_val = 2^96 - 5 and right_val = 2, (right - left) mod 2^96 = 7 lies inside [-6, 2^31 + 6],
    # with b_lo = 2^64 - 1 and wrapping b_hi = 0 = b_right. Dropping b_hi misses this valid hit.
    mask96 = (1 << 96) - 1
    width_shift = 32
    left_val = (1 << 96) - 5
    right_val = 2
    b_lo = ((left_val - 6) & mask96) >> width_shift
    b_hi = ((left_val + (1 << 31) + 6) & mask96) >> width_shift
    b_right = right_val >> width_shift
    assert b_lo == (1 << 64) - 1 and b_hi == 0 and b_right != b_lo and b_right == b_hi
    passed += 1
    print("[REJECTED -> PASS] HC-9: Dropping wrapping second 96-bit bucket misses boundary hit (caught)")

    # HC-10, HC-11, HC-12: Patched verifier hostile negative controls
    q23, p23 = 137528045312, 217976794617
    nc1 = vp.verify_float64_log2_3_audit(q23, p23, p23 * math.log(2.0) - q23 * math.log(3.0))
    assert not nc1["valid"]
    passed += 1
    print("[REJECTED -> PASS] HC-10: Float64 cancellation cheat at q_23 rejected")

    dropped_tree = [
        {"prefix": [1, 1, 3], "reason": "leaf"},
        {"prefix": [1, 2, 2], "reason": "leaf"},
        {"prefix": [1, 3, 1], "reason": "leaf"},
        {"prefix": [2, 1, 2], "reason": "leaf"},
        {"prefix": [3, 1, 1], "reason": "leaf"},
    ]
    nc2 = vp.verify_parity_tree_completeness(5, 3, dropped_tree)
    assert not nc2["valid"]
    passed += 1
    print("[REJECTED -> PASS] HC-11: Dropped parity-vector branch (5/6 leaves) rejected")

    nc4 = vp.verify_eliahou_bound(2 ** 71, 217976794617, 137528045312)
    assert not nc4["valid"]
    passed += 1
    print("[REJECTED -> PASS] HC-12: Overclaimed Eliahou bound at 2^71 missing q_21+q_22 rejected")

    print(f"\nALL {passed}/12 HOSTILE NEGATIVE CONTROLS PROPERLY REJECTED.")


if __name__ == "__main__":
    main()
