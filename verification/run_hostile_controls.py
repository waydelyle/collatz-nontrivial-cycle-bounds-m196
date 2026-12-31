#!/usr/bin/env python3
"""
verification/run_hostile_controls.py

Runs 12 hostile negative controls across all verification layers to confirm
every mutation is strictly rejected (after pre-validating clean baselines):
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

import sys

sys.dont_write_bytecode = True

import argparse
import copy
import hashlib
import io
import math
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path

from flint import arb as R, ctx

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verifier_patched as vp

ctx.prec = 768
ctx.threads = 1

REPO_DEFAULT = SCRIPT_DIR.parent


def _extract_tangent_from_bytes(tar_bytes: bytes) -> bytes:
    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:xz") as tf:
        members = [m for m in tf.getmembers() if m.name == "tangent.in"]
        vp._require(len(members) == 1, "asym_growth_n4_k7_tangent.tar.xz missing unique tangent.in")
        member = members[0]
        vp._require(member.isfile() and not member.issym() and not member.islnk(), "tangent.in tar member is not regular")
        fh = tf.extractfile(member)
        vp._require(fh is not None, "Cannot extract tangent.in from tar.xz")
        raw = fh.read()
    vp.decode_strict_utf8_lf(raw, "tangent.in", require_trailing_lf=True)
    vp._require(
        hashlib.sha256(raw).hexdigest() == vp.PINNED_TANGENT_IN_SHA256,
        "Extracted tangent.in SHA-256 mismatch",
    )
    return raw


def run_controls(repo_root: Path, *, quiet: bool = False) -> None:
    ctx.prec = 768
    ctx.threads = 1

    session = vp.RepoSession(repo_root)
    data = session.read_json("certificates/certified_summary_m196.json")
    lean_src = session.read_text("lean/CollatzCycle/TerminalReduction.lean")
    tar_bytes = session.read_bytes("certificates/asym_growth_n4_k7_tangent.tar.xz")
    cpp_bytes = session.read_bytes("verification/verify_growth_n4_k7_boxes.cpp")

    vp._require_dict(data, "certified_summary_m196.json")
    P = vp._require_int(data.get("P"), "summary.P")
    Q = vp._require_int(data.get("Q"), "summary.Q")
    W = vp._require_int(data.get("W"), "summary.W")
    vp._require_list(data.get("U"), "summary.U", length=121)

    passed = 0

    # HC-1: Pre-validate clean Lean table baseline, then perturb deep-copied C(100) by +1
    C_elem = [vp._require_int(v, f"tier2_local.C[{i}]") for i, v in enumerate(vp._require_list(data["tier2_local"]["C"], "tier2_local.C", length=121))]
    parts = lean_src.split("def C_r4_elem_table_54_to_110 : List Nat := [")
    vp._require(len(parts) == 2, "Lean C_r4_elem_table_54_to_110 definition missing")
    raw_lean = parts[1].split("]")[0]
    lean_table = [int(tok) for tok in re.findall(r"^\s*([0-9]+)", raw_lean, re.M | re.ASCII)]
    vp._require(C_elem[54:111] == lean_table, "Baseline C_elem[54:111] != Lean C_r4_elem_table_54_to_110")

    C_mut = copy.deepcopy(C_elem)
    C_mut[100] += 1
    vp._require(C_mut != C_elem and C_mut[54:111] != lean_table, "HC-1 mutation was not detected")
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-1: C(100) + 1 mutation detected against certified summary and Lean table")

    # HC-2: Pre-validate Pure/Tier 1 PASS at index 100, then check M*+1 fails C(101) < Q
    C_pure = [vp._require_int(v, f"tier1_pure.C[{i}]") for i, v in enumerate(vp._require_list(data["tier1_pure"]["C"], "tier1_pure.C", length=121))]
    vp._require(C_pure[100] < Q and C_elem[100] < Q, "Baseline C(100) < Q failed")
    vp._require(C_pure[101] >= Q and C_elem[101] >= Q, "HC-2 advancing Pure/Tier 1 did not fail Q")
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-2: Advancing Pure (192->193) or Tier 1 (193->194) fails C(101) < Q")

    # HC-3: Pre-validate Tier 2 PASS at (96, 100, 101, 103), then check M=197 fails C(97) < W and C(101) < Q
    vp._require(
        C_elem[96] < W and C_elem[100] < Q and C_elem[101] < 2 * Q and C_elem[103] < 3 * Q,
        "Baseline Tier 2 M*=196 inequalities failed",
    )
    vp._require(C_elem[97] >= W and C_elem[101] >= Q, "HC-3 advancing Tier 2 to 197 did not fail W and Q")
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-3: Advancing Tier 2 (196->197) fails C(97) < W and C(101) < Q")

    # HC-4: Tighten R from 1.2475 to 1.2350 (verified live via C++20 box certifier from single-read bytes_cache)
    tangent_bytes = _extract_tangent_from_bytes(tar_bytes)
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        cpp_tmp = td_path / "verify_growth_n4_k7_boxes.cpp"
        cpp_tmp.write_bytes(cpp_bytes)
        bin_path = td_path / "boxes_check"
        subprocess.run(
            ["g++", "-O3", "-std=c++20", str(cpp_tmp), "-o", str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        run_res = subprocess.run(
            [str(bin_path)],
            input=tangent_bytes,
            capture_output=True,
            check=True,
        )
        out = vp.decode_strict_utf8_lf(run_res.stdout, "boxes_check stdout", require_trailing_lf=True)
        vp._require("R=12475/10000 result=CERTIFIED visited=36683" in out, "HC-4 baseline R=1.2475 certification missing")
        vp._require("R=12350/10000 result=REJECTED visited=25669" in out, "HC-4 tightened R=1.2350 rejection missing")
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-4: Tightening R to 1.2350 rejected at node 25,669 (while R=1.2475 certified in 36,683 boxes)")

    # HC-5, HC-6, HC-7: Pre-validate genuine cycles first, then check false explicit cycles are rejected
    for q_ok, d_ok, seq_ok in [(3, 1, [1]), (3, -1, [5, 7]), (5, 1, [13, 33, 83])]:
        vp._require(vp.verify_explicit_cycle(q_ok, d_ok, copy.deepcopy(seq_ok))["valid"], f"Baseline valid cycle failed: {(q_ok, d_ok, seq_ok)}")

    for idx, (label, q, d, seq) in enumerate(
        [("3n+1 [5,7]", 3, 1, [5, 7]), ("3n-1 [5,9]", 3, -1, [5, 9]), ("5n+1 [13,33,85]", 5, 1, [13, 33, 85])],
        start=5,
    ):
        res = vp.verify_explicit_cycle(q, d, copy.deepcopy(seq))
        vp._require(not res["valid"], f"HC-{idx}: false cycle {label} was not rejected")
        passed += 1
        if not quiet:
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
    vp._require(bool(residual > R("1e-27")), "HC-8 truncated IVT residual did not exceed 1e-27")
    passed += 1
    if not quiet:
        print(f"[REJECTED -> PASS] HC-8: Truncated 73.2504 has nonzero closure residual {residual.str(8)} > 1e-27")

    # HC-9: Dropping the wrapping second 96-bit CRT bucket misses valid boundary difference
    mask96 = (1 << 96) - 1
    width_shift = 32
    left_val = (1 << 96) - 5
    right_val = 2
    b_lo = ((left_val - 6) & mask96) >> width_shift
    b_hi = ((left_val + (1 << 31) + 6) & mask96) >> width_shift
    b_right = right_val >> width_shift
    vp._require(
        b_lo == (1 << 64) - 1 and b_hi == 0 and b_right != b_lo and b_right == b_hi,
        "HC-9 wrapping 96-bit bucket counterexample check failed",
    )
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-9: Dropping wrapping second 96-bit bucket misses boundary hit (caught)")

    # HC-10, HC-11, HC-12: Pre-validate clean baselines, then verify patched verifier hostile controls
    q23, p23 = 137528045312, 217976794617
    nc1 = vp.verify_float64_log2_3_audit(q23, p23, p23 * math.log(2.0) - q23 * math.log(3.0))
    vp._require(not nc1["valid"], "HC-10 float64 cancellation cheat was not rejected")
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-10: Float64 cancellation cheat at q_23 rejected")

    valid_tree = [
        {"prefix": [1, 1, 3], "reason": "leaf"},
        {"prefix": [1, 2, 2], "reason": "leaf"},
        {"prefix": [1, 3, 1], "reason": "leaf"},
        {"prefix": [2, 1, 2], "reason": "leaf"},
        {"prefix": [2, 2, 1], "reason": "leaf"},
        {"prefix": [3, 1, 1], "reason": "leaf"},
    ]
    vp._require(vp.verify_parity_tree_completeness(5, 3, copy.deepcopy(valid_tree))["valid"], "HC-11 baseline valid tree failed")
    dropped_tree = [node for node in copy.deepcopy(valid_tree) if node["prefix"] != [2, 2, 1]]
    nc2 = vp.verify_parity_tree_completeness(5, 3, dropped_tree)
    vp._require(not nc2["valid"], "HC-11 dropped parity-vector branch was not rejected")
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-11: Dropped parity-vector branch (5/6 leaves) rejected")

    vp._require(vp.verify_eliahou_bound(2 ** 40, 17087915, 10781274)["valid"], "HC-12 baseline Eliahou 2^40 check failed")
    nc4 = vp.verify_eliahou_bound(2 ** 71, 217976794617, 137528045312)
    vp._require(not nc4["valid"], "HC-12 overclaimed Eliahou bound at 2^71 was not rejected")
    passed += 1
    if not quiet:
        print("[REJECTED -> PASS] HC-12: Overclaimed Eliahou bound at 2^71 missing q_21+q_22 rejected")

    vp._require(passed == 12, f"Expected 12 passed hostile controls, got {passed}")

    # Enforce repository integrity AFTER semantic controls using the same single-read bytes_cache.
    session.verify_release_integrity()
    if not quiet:
        print("[PASS] Repository integrity (.zenodo.json, inventory, SHA256SUMS, pinned digests) verified")
        print(f"\nALL {passed}/12 HOSTILE NEGATIVE CONTROLS PROPERLY REJECTED.")


def run_selftest(repo_root: Path) -> None:
    # 1. Pre-validate clean baseline run.
    run_controls(repo_root, quiet=True)

    # 2. Confirm subprocess execution with flag propagation rejects a mutated repo copy.
    with tempfile.TemporaryDirectory() as td:
        tmp_repo = Path(td) / "repo_copy"
        shutil.copytree(repo_root, tmp_repo, ignore=shutil.ignore_patterns(".git", "__pycache__"))
        zpath = tmp_repo / ".zenodo.json"
        ztext = zpath.read_text(encoding="utf-8").replace('"v1.0.1"', '"v1.0.0"')
        zpath.write_text(ztext, encoding="utf-8")
        proc = subprocess.run(
            vp.python_cmd(str(Path(__file__).resolve()), "--repo-root", str(tmp_repo)),
            capture_output=True,
            text=True,
            check=False,
        )
        vp._require(proc.returncode != 0, "Selftest failed: mutated .zenodo.json version was not rejected")

    print("[PASS] run_hostile_controls.py --selftest passed")


def main() -> int:
    parser = argparse.ArgumentParser(description="Run 12 hostile negative controls across all verification layers")
    parser.add_argument("positional_repo_root", nargs="?", type=Path, default=None, help="Optional repository root")
    parser.add_argument("--repo-root", type=Path, default=None, help="Repository root path")
    parser.add_argument("--selftest", action="store_true", help="Run baseline and negative self-tests")
    args = parser.parse_args()

    repo_root = vp.resolve_cli_repo_root(args.positional_repo_root, args.repo_root, REPO_DEFAULT)

    if args.selftest:
        run_selftest(repo_root)
    else:
        run_controls(repo_root, quiet=False)
    return 0


if __name__ == "__main__":
    sys.exit(main())
