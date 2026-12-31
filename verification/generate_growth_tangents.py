#!/usr/bin/env python3
"""
verification/generate_growth_tangents.py

Computes rigorous 768-bit flint.arb tangent-envelope constants for the
inductive n = 4, k = 7 asymptotic growth base certificate (beta = 0.230789,
R = 1.2475 => g = exp(0.230789 * 1.2475) = 1.3336363078... < 1.33363631)
and outputs the exact integer input table for verify_growth_n4_k7_boxes.cpp.

Also reports:
  - Ideal n = 3 pair/triple barrier: exp(0.230789 * 2^(1/3)) = 1.337464850154...
  - Local n = 5 central u = 0 point reference: 1.32813520059... (not a global box bound).
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import hashlib
import io
import os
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


def down(x: R) -> int:
    return int(x.lower().floor().unique_fmpz())


def up(x: R) -> int:
    return -down(-x)


def compute_tangent_bytes(*, quiet: bool = False) -> bytes:
    """Compute the complete 768-bit Arb tangent table in memory as ASCII LF-only bytes."""
    ctx.prec = 768
    ctx.threads = 1

    b = R(230789) / 1000000
    D = R(3).log() / R(2).log()
    a = D - 1
    root = (a + (a * a - 4 * b * b * D).sqrt()) / (2 * b)
    vp._require(bool(1 < root < D), "Quadratic tangent root out of (1, log2(3)) interval")
    for x in [root, D]:
        vp._require(bool(b * (x - 1) * (x + D) > a * x * x.log()), "Tangent convexity check failed")
    E = (2 * b).exp()
    vp._require(bool(E < R("1.588")), "E = exp(2*beta) < 1.588 check failed")

    g_cert = (b * 12475 / 10000).exp()
    g_n3_barrier = (b * R(2).root(3)).exp()
    vp._require(bool(g_cert < R("1.33363631")), "Certified growth base bound g < 1.33363631 failed")
    if not quiet:
        print(f"Certified n=4, k=7 growth base:  {g_cert.str(22)} < 1.33363631")
        print(f"Ideal n=3 pair/triple barrier:   {g_n3_barrier.str(22)}")

    def bound(n: int) -> R:
        T = 9283000 * R(80 if n < 5 else 120).exp()
        r = E * R(-60 if n < 5 else -100).exp()
        V = (50000 + [0, 0, 6, 8, 12, 14][n]) / T
        B = E * (r + (2 * V).sqrt() + 2 * V)
        for _ in range(3, n + 1):
            vp._require(bool(B + E * V < R("0.025")), f"Wronskian error B + E*V >= 0.025 at n={n}")
            B = E * r + (2 * E * (B + E * V)).sqrt()
        if not quiet:
            print(f"  n={n} Wronskian error B_{n} = {B.str(12)}")
        if n == 2:
            return (1 + r + (2 * V).sqrt() + 3 * V + 1 / T) ** 2 * 100000 / 99999
        return 2 * (1 + B + V + 1 / T) ** n * 100000 / 99999

    def maximum(c: R, k: R, s: R) -> R:
        vp._require(bool(c > 2 and 2 * b * c / (c - 1) < 2), "Tangent envelope parameter condition failed")
        l = 1 / s
        u = R(3)
        v = l.max(1 / k)
        left = v.log() - k * v

        def fp(val: R) -> R:
            return b * (c * (b * (s - 1 / val)).exp() - 1) - k * val * val

        vp._require(bool(fp(u) < 0), "Upper derivative endpoint fp(u) >= 0")
        if fp(l) > 0:
            for _ in range(55):
                m = (l + u) / 2
                if fp(m) > 0:
                    l = m
                else:
                    vp._require(bool(fp(m) < 0), "Bisection derivative sign undecided")
                    u = m
        else:
            vp._require(bool(fp(l) < 0), "Lower derivative endpoint sign undecided")
            u = l
        z = b * (s - 1 / u)
        return left.max(c * (z.exp() - 1) - b * (s - 1 / l) - k * l - s.log())

    S = 10 ** 9
    N = 1024
    buf = io.StringIO()
    print(up(S * bound(2)), file=buf)
    for n, aa, kk in [(3, [96], [112, 130]), (4, [84, 92], [108, 122, 138]), (5, [68], [120])]:
        z = bound(n)
        for x in aa:
            for y in kk:
                t = R(x) / 100
                k = R(y) / 100
                Z = z.log() + n * (t - 1 - t.log())
                if n == 5:
                    ref = (-5 * k * b / (Z + 5 * maximum(n * t, k, R(2)))).exp()
                    if not quiet:
                        print(f"Local n=5 central u=0 reference: {ref.str(16)} (point reference, not global box bound)")
                    continue
                print(
                    n,
                    y,
                    up(S * Z),
                    *(up(S * maximum(n * t, k, R(2 * N) / (N + j))) for j in range(N + 1)),
                    file=buf,
                )
    for j in range(1, 200001):
        print(down(S * (R(j) / 100000).log()), file=buf)

    raw = buf.getvalue().encode("ascii")
    vp.decode_strict_utf8_lf(raw, "generated tangent.in", require_trailing_lf=True)
    return raw


def extract_shipped_tangent_bytes(tar_bytes: bytes) -> bytes:
    """Safely extract tangent.in in memory from cached tar.xz bytes."""
    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:xz") as tf:
        members = [m for m in tf.getmembers() if m.name == "tangent.in"]
        vp._require(len(members) == 1, "asym_growth_n4_k7_tangent.tar.xz missing unique tangent.in member")
        member = members[0]
        vp._require(member.isfile() and not member.issym() and not member.islnk(), "tangent.in tar member is not a regular file")
        fh = tf.extractfile(member)
        vp._require(fh is not None, "Unable to read tangent.in from tar.xz")
        raw = fh.read()
    vp.decode_strict_utf8_lf(raw, "shipped tangent.in", require_trailing_lf=True)
    return raw


def generate(out_path: Path, repo_root: Path, *, check_only: bool = False, quiet: bool = False) -> bytes:
    # Bind and validate output directory/ancestor and target BEFORE any preflight or computation when writing.
    binding = None
    target_name = ""
    session = vp.RepoSession(repo_root)
    protected = session.protected_paths(out_dir=None, allow_canonical_figures=False)

    if not check_only:
        abs_out = vp.validate_no_symlink_parents(out_path, "tangent_out")
        vp.reject_git_output_path(abs_out, session.repo_root, "tangent_out")
        target_name = abs_out.name
        vp._require(target_name not in ("", ".", ".."), f"Invalid output filename: {out_path}")
        binding = vp.prepare_bound_output_dir(abs_out.parent, "tangent_out_dir")
        if binding["mode"] == "existing":
            vp.validate_output_target_in_dirfd(binding["dir_fd"], binding["abs_out"], target_name, protected, "tangent_out")

    try:
        # 1. Semantic computation and comparison with shipped archive tangent.in
        generated_bytes = compute_tangent_bytes(quiet=quiet)
        gen_sha = hashlib.sha256(generated_bytes).hexdigest()
        vp._require(
            gen_sha == vp.PINNED_TANGENT_IN_SHA256,
            f"Generated tangent.in SHA-256 {gen_sha} != pinned {vp.PINNED_TANGENT_IN_SHA256}",
        )
        shipped_tar = session.read_bytes("certificates/asym_growth_n4_k7_tangent.tar.xz")
        shipped_bytes = extract_shipped_tangent_bytes(shipped_tar)
        vp._require(
            generated_bytes == shipped_bytes,
            "Generated tangent.in does not match shipped certificates/asym_growth_n4_k7_tangent.tar.xz",
        )

        # 2. Full repository integrity check AFTER semantic math checks (and BEFORE any output write!)
        session.verify_release_integrity()

        if check_only:
            if not quiet:
                print(f"[PASS] Verified tangent.in ({len(generated_bytes)} bytes, sha256={gen_sha}) and repository integrity")
            return generated_bytes

        vp._require(binding is not None, "Missing bound output directory state")
        dir_fd, dev_ino, abs_parent = vp.finalize_bound_output_dir(binding, "tangent_out_dir")
        vp.validate_output_target_in_dirfd(dir_fd, abs_parent, target_name, protected, "tangent_out")

        vp.atomic_publish_files_in_dirfd(
            dir_fd,
            dev_ino,
            abs_parent,
            {target_name: generated_bytes},
            protected,
            "generate_growth_tangents",
        )
        if not quiet:
            print(f"Wrote tangent table to {abs_parent / target_name} ({len(generated_bytes)} bytes)")
        return generated_bytes
    finally:
        vp.close_bound_output_dir(binding)


def run_selftest(repo_root: Path) -> None:
    # 1. Pre-validate baseline with --check-only.
    expected_bytes = generate(Path("tangent.in"), repo_root, check_only=True, quiet=True)

    # 2. Test clean atomic write and unsafe destination rejections in an isolated temp dir.
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        clean_out = td_path / "out" / "tangent.in"
        generate(clean_out, repo_root, check_only=False, quiet=True)
        vp._require(clean_out.read_bytes() == expected_bytes, "Written tangent.in bytes mismatch")

        # Symlink target, dangling symlink, directory, FIFO, symlink parent, protected repo file
        victim = td_path / "victim.txt"
        victim.write_bytes(b"keep\n")
        sym_live = td_path / "live.in"
        sym_live.symlink_to(victim)
        sym_dead = td_path / "dead.in"
        sym_dead.symlink_to(td_path / "missing.in")
        as_dir = td_path / "dir.in"
        as_dir.mkdir()
        as_fifo = td_path / "fifo.in"
        os.mkfifo(as_fifo)
        sym_parent = td_path / "sym_parent"
        sym_parent.symlink_to(td_path / "out")

        for bad_target in (
            sym_live,
            sym_dead,
            as_dir,
            as_fifo,
            sym_parent / "t.in",
            repo_root / "README.md",
        ):
            vp._expect_rejected(
                lambda p=bad_target: generate(p, repo_root, check_only=False, quiet=True),
                f"unsafe target {bad_target}",
            )
        vp._require(victim.read_bytes() == b"keep\n", "Victim file modified despite rejection")

    print("[PASS] generate_growth_tangents.py --selftest passed")


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate 768-bit Arb tangent table for n=4, k=7 box certification")
    parser.add_argument("--out", type=Path, default=Path("tangent.in"), help="Output tangent table path")
    parser.add_argument("--repo-root", type=Path, default=REPO_DEFAULT, help="Repository root path")
    parser.add_argument("--check-only", action="store_true", help="Verify tangent table and repo integrity without writing")
    parser.add_argument("--selftest", action="store_true", help="Run baseline and output-safety self-tests")
    args = parser.parse_args()

    if args.selftest:
        run_selftest(args.repo_root)
    else:
        generate(args.out, args.repo_root, check_only=args.check_only)
    return 0


if __name__ == "__main__":
    sys.exit(main())
