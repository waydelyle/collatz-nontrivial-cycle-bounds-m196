#!/usr/bin/env python3
"""
verification/verifier_patched.py

Patched companion verifier and shared repository integrity module extending
the immutable baseline verifier
(baseline SHA-256: 9fe0cfbde747d6524d3cc84d6af004c211cde4363aaa5488158ea071f810d431).

Corrections applied over the baseline verifier:
  1. PC-2 (Steiner m=1 tail, k >= 5001): In Laurent (2008, Cor. 2, Table 1, p. 328),
     the rational case requires both logarithmic height parameters a_1, a_2 >= 1.
     Replaced a_1 = ln 2 with a_1 = 1:
       25.2 * max(10, ln(3k) + 0.38)^2 * 1 * ln 3 < (k - 1) * ln 2
     (2768.503 < 3465.735 at k = 5001, with smaller derivative thereafter).
     Aligned the PC-2 docstring with the exact loop 1..5000.
  2. PC-3 (Simons m=2 tail, K >= 20000): Replaced a_1 = ln 2 with a_1 = 1:
       25.2 * max(10, ln(3K) + 0.38)^2 * 1 * ln 3 < (K / log2(6)) * ln 2 - ln 4
     (3586.657 < 5361.532 at K = 20000, with smaller derivative thereafter).
     Replaced Python built-in max() on arb objects with strict interval arb.max().
  3. Always-on verification guards (zero assert statements), strict raw-byte
     UTF-8 LF-only decoding, single hooked JSON parsing/serialization, closed-schema
     .zenodo.json and ORCID ISO 7064 MOD 11-2 validation, unified recursive inventory
     scanning, SHA256SUMS + pinned immutable digest checks, PNG structure validation,
     and atomic dir_fd-bound output publication.
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import ast
import copy
import hashlib
import json
import math
import os
import re
import secrets
import stat
import struct
import tempfile
import zlib
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

from flint import arb, ctx

DEFAULT_PREC = 512

REPO_ROOT_DEFAULT = Path(__file__).resolve().parent.parent

FORBIDDEN_TEXT_CHARS = frozenset(
    {
        "\x00",
        "\r",
        "\x0b",
        "\x0c",
        "\x1c",
        "\x1d",
        "\x1e",
        "\x85",
        "\u2028",
        "\u2029",
    }
)

ORCID_ASCII_RE = re.compile(r"\A[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]\Z", re.ASCII)
SHA256SUMS_LINE_RE = re.compile(r"\A([0-9a-f]{64})  ([^\x00\r\n]+)\Z", re.ASCII)
PYCACHE_ALLOWED_RE = re.compile(
    r"\A(?:verifier_patched|verify_cuts_arb768|verify_generalized_and_ivt"
    r"|generate_growth_tangents|run_hostile_controls|generate_figures)"
    r"\.cpython-[0-9]+(?:\.opt-[12])?\.pyc\Z",
    re.ASCII,
)

EXPECTED_ZENODO: Dict[str, Any] = {
    "title": (
        "Rigorous Nontrivial Cycle Bounds for the 3n + 1 Problem up to m <= 196, "
        "Certified n = 4 Asymptotic Growth Base g < 1.33363631, and Elementary "
        "Incoming-Run Determinant Lemma"
    ),
    "upload_type": "dataset",
    "description": (
        "Self-contained computer-assisted exclusion of nontrivial positive primitive "
        "m-cycles of the shortcut Collatz (3n + 1) map for all m <= 196 (conditional "
        "only on Barina's 2^71 convergence floor), extending the multi-peak, q_43 "
        "lattice, and 6-branch terminal architecture of Gu (2026) and Reichelt (2026). "
        "Includes an elementary 3-adic interpolation-determinant incoming-run bound "
        "(k < 2 * 10^12, in the Laurent 1991 / Bugeaud-Laurent 1996 lineage) eliminating "
        "Bennett-Bugeaud-Mignotte Theorem 6, an inductive n = 4, k = 7 certified "
        "asymptotic growth base g < 1.33363631 verified across 36,683 boxes (and "
        "independently 32,761 boxes in 768-bit Arb), 768-bit Arb cut-ladder certificates "
        "(M* = 192 pure, 193 Tier 1, 196 Tier 2), C++20/GMP 6-branch terminal "
        "verification code and receipts (zero survivors across 11,285,555,068 candidates "
        "/ 10,071,037,453 serial reference tests), pure Init-only Lean 4.37.1 algebraic "
        "core and conditional abstract-record reductions (230 theorems, zero Mathlib, "
        "standard axioms only), parameterized hypothetical-floor screens for 3n - 1 and "
        "5n + 1 with positive controls, a 65-digit IVT continuous-relaxation sharpness "
        "witness at m = 92, and 12 hostile negative controls."
    ),
    "creators": [
        {
            "name": "Lyle, Wayde",
            "affiliation": "Independent (Isle of Man)",
            "orcid": "0009-0002-3379-4540",
        }
    ],
    "license": "MIT",
    "version": "v1.0.1",
    "keywords": [
        "Collatz conjecture",
        "3n+1 problem",
        "nontrivial cycles",
        "continued fractions",
        "interval arithmetic",
        "computer-assisted proof",
        "Lean 4",
    ],
}

EXPECTED_PYTHON_SCRIPTS: Tuple[str, ...] = (
    "figures/generate_figures.py",
    "verification/generate_growth_tangents.py",
    "verification/run_hostile_controls.py",
    "verification/verifier_patched.py",
    "verification/verify_cuts_arb768.py",
    "verification/verify_generalized_and_ivt.py",
)

FIGURE_PNG_FILES: Tuple[str, ...] = (
    "figures/fig1_historical_mcycle_frontier.png",
    "figures/fig2_asymptotic_growth_base.png",
    "figures/fig3_prefix_and_cut_ladder.png",
    "figures/fig4_generalized_and_controls.png",
)

EXPECTED_LEAN_FILES: Tuple[str, ...] = (
    "lean/CollatzCycle.lean",
    "lean/CollatzCycle/AxiomAudit.lean",
    "lean/CollatzCycle/Basic.lean",
    "lean/CollatzCycle/CertEngine.lean",
    "lean/CollatzCycle/GeneralizedCycles.lean",
    "lean/CollatzCycle/IncomingDeterminant.lean",
    "lean/CollatzCycle/LatticeExclusion.lean",
    "lean/CollatzCycle/MBlock.lean",
    "lean/CollatzCycle/PrefixRecurrence.lean",
    "lean/CollatzCycle/TerminalReduction.lean",
)

PINNED_TANGENT_IN_SHA256 = (
    "903926b8fce4975caadaef10850b875a981eb7aae1e4fc87034484e2dad2d710"
)

PINNED_IMMUTABLE_SHA256: Dict[str, str] = {
    ".gitignore": "5be8ce1b6330a8ac2248c05f859741cdc153499d262ce4f31311c63176d3974a",
    ".zenodo.json": "1bec438d36d5673673f89900b478e975ae2131fb837e637763627171cd80a672",
    "LICENSE": "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b",
    "README.md": "4f9eab2a965a41ab4867d540779725c7ebd333944b55e921448ef7a755a4a800",
    "certificates/asym_growth_n4_k7_tangent.tar.xz": "eec20917142b491ad694bfd887bbf285dcdca62efe5bf7484f02c9a739a41acf",
    "certificates/asym_growth_verified.json": "a613e968d4d8029bc325803f305d67639c1e0a1f5050eb48cff3e7181e481410",
    "certificates/certified_summary_m196.json": "6a734c4da39b5d4a94580ff4d05c484c3c09d057f8e6b04feaf359cf4d44c858",
    "certificates/crossing_rows_verified.json": "766990ab48b3ae8cad41fe3ae7305fc648a9f9247cafbf34b14b418df6557e22",
    "certificates/terminal_6branch_receipts.json": "198607513da0f1a8e70436dd5c99e9c7bce53893569774442700a3b5164f3764",
    "figures/fig1_historical_mcycle_frontier.png": "131704d994f4b548097bcb17ab14ea20d67ff0e9cccdf9cb8fb459b0309c0478",
    "figures/fig2_asymptotic_growth_base.png": "8b2bd5e27da934899a1cfaa568e3338b1bfd7d1f942e462b548dc211df87403a",
    "figures/fig3_prefix_and_cut_ladder.png": "23ad526447729b5fb7b816f3f83251681af82d05a5a5cbffca22776e0d388c1a",
    "figures/fig4_generalized_and_controls.png": "e80469ea79ef2bd9f92926a8035d57ffc62586af71ad49076fc30cd76d2c0a35",
    "lean/CollatzCycle.lean": "fbecda1e15b95278b7a0765cf0c8829e1c2c71c4e8205e9cd33f65b60463405a",
    "lean/CollatzCycle/AxiomAudit.lean": "15616f361f626a26f4af65b927163cba11f05e9ceaa2a6114c95c56c3302dabc",
    "lean/CollatzCycle/Basic.lean": "12fd13bdca69316fcb0c4f98c0bad653858f26c4060987f3d5f2e367a1d7ab42",
    "lean/CollatzCycle/CertEngine.lean": "f3b55ec452a73563db0c24d99cc96d571741d20f6a4b72a7bdf1c41d406d4913",
    "lean/CollatzCycle/GeneralizedCycles.lean": "35d26f6084719ef305ea4b65eb6b82e4eda21dc733542934ffdd2c2ef8685a67",
    "lean/CollatzCycle/IncomingDeterminant.lean": "2902820198ce58e93f6e74be946aacf43048ce0d1719e32b89054818a4e957c5",
    "lean/CollatzCycle/LatticeExclusion.lean": "63523f59978502e0358d5c3eff587d95e4f0b932785a70336f966a5f01ad8237",
    "lean/CollatzCycle/MBlock.lean": "678bdf32f31a37dc064d8ada467a4b7f9c671da8176b098f85eb4e21cd888239",
    "lean/CollatzCycle/PrefixRecurrence.lean": "d34b5fec237fd024dc9c294d177bce0aa1c3f9d14d7248e9e257e5dd23260e35",
    "lean/CollatzCycle/TerminalReduction.lean": "2002e0847245039eb16cd4d7cfb409e1a6c42212148598c67c417c0cf9ecde5e",
    "lean/lake-manifest.json": "584a10076b0526544b18368927aa355f28e8a811b64406b750acdfa862956411",
    "lean/lakefile.toml": "dc8e92c3719f4f851f7ff2a8f58bdaa80a77f89d9f99918c66be0f5cbeaf5c70",
    "lean/lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "paper/INCOMING.md": "3883c3e187283ac99875b9f668f0641a69ce0ff0593a37d7bf0cda52b6f2705d",
    "paper/MANUSCRIPT.md": "9dc21019d905fccc832715159e805bedec055c59126358f95fe853f93bb57262",
    "paper/PRIOR_ART_CENSUS.md": "78bd65bfbc6c84a3a2e66bd1fedc0f9aa40b736c599e963e68ad32b39b95b899",
    "verification/terminal_serial_ref.cpp": "b1a25d1ec6eea277a827597a23f08acd8da69b0b08d2501fb8b6a5cb050f36eb",
    "verification/verify_growth_n4_k7_boxes.cpp": "c4196b540c878ae31f04bf54f20cb79e4b2ea1cf568cc907410639ce5f035ffa",
    "verification/verify_terminal_branches.cpp": "9baf733abd126fc85ec4680e15d5060a35aef15a7d4f8eb54ca0e9c1ea1222bd",
}

EXPECTED_MANIFEST_FILES: Tuple[str, ...] = tuple(
    sorted(set(PINNED_IMMUTABLE_SHA256.keys()) | set(EXPECTED_PYTHON_SCRIPTS))
)
EXPECTED_REPO_FILES: frozenset[str] = frozenset(EXPECTED_MANIFEST_FILES) | {"SHA256SUMS"}
PROTECTED_INPUT_FILES: frozenset[str] = EXPECTED_REPO_FILES - frozenset(FIGURE_PNG_FILES)
EXPECTED_REPO_DIRS: frozenset[str] = frozenset(
    {
        "certificates",
        "figures",
        "lean",
        "lean/CollatzCycle",
        "paper",
        "verification",
    }
)


def _require(cond: bool, msg: str) -> None:
    """Always-on verification check immune to -O / -OO bytecode optimization."""
    if not cond:
        raise ValueError(msg)


def _require_int(
    val: Any,
    label: str,
    *,
    min_val: Optional[int] = None,
    max_val: Optional[int] = None,
) -> int:
    _require(type(val) is int, f"{label}: expected exact int, got {type(val).__name__}")
    if min_val is not None:
        _require(val >= min_val, f"{label}: {val} < {min_val}")
    if max_val is not None:
        _require(val <= max_val, f"{label}: {val} > {max_val}")
    return val


def _require_str(val: Any, label: str) -> str:
    _require(type(val) is str, f"{label}: expected str, got {type(val).__name__}")
    return val


def _require_bool(val: Any, label: str) -> bool:
    _require(type(val) is bool, f"{label}: expected bool, got {type(val).__name__}")
    return val


def _require_list(val: Any, label: str, *, length: Optional[int] = None) -> List[Any]:
    _require(type(val) is list, f"{label}: expected list, got {type(val).__name__}")
    if length is not None:
        _require(len(val) == length, f"{label}: expected length {length}, got {len(val)}")
    return val


def _require_dict(val: Any, label: str) -> Dict[str, Any]:
    _require(type(val) is dict, f"{label}: expected dict, got {type(val).__name__}")
    return val


def _require_exact_keys(obj: Dict[str, Any], expected: Iterable[str], label: str) -> None:
    exp_set = set(expected)
    got_set = set(obj.keys())
    _require(
        got_set == exp_set,
        f"{label}: key mismatch (missing={sorted(exp_set - got_set)}, extra={sorted(got_set - exp_set)})",
    )


def python_cmd(*args: str) -> List[str]:
    """Construct a child Python command propagating -B and -O/-OO flags."""
    cmd = [sys.executable, "-B"]
    if sys.flags.optimize >= 2:
        cmd.append("-OO")
    elif sys.flags.optimize == 1:
        cmd.append("-O")
    cmd.extend(args)
    return cmd


def validate_no_symlink_parents(path: Path, label: str) -> Path:
    """
    Walk original path components in POSIX order BEFORE any lexical normalization
    so symlink/../foo is caught at the symlink component. Ignores only macOS
    OS-level /tmp -> private/tmp, /var -> private/var, /etc -> private/etc.
    """
    raw_str = os.fspath(path)
    _require(len(raw_str) > 0 and "\x00" not in raw_str, f"{label}: empty or invalid path")
    mac_os_links = {
        "/tmp": "private/tmp",
        "/var": "private/var",
        "/etc": "private/etc",
    }

    def _check_existing_component(cur_path: Path, depth: int) -> bool:
        try:
            st = os.lstat(cur_path)
        except FileNotFoundError:
            return False
        if stat.S_ISLNK(st.st_mode):
            cur_str = os.fspath(cur_path)
            if sys.platform == "darwin" and depth == 1 and cur_str in mac_os_links:
                link_target = os.readlink(cur_str).lstrip("/")
                if link_target == mac_os_links[cur_str]:
                    return True
            raise ValueError(f"{label}: symlink component forbidden: {cur_str}")
        return True

    if os.path.isabs(raw_str):
        cur = Path(os.sep)
        raw_parts = [p for p in raw_str.split(os.sep) if p and p != "."]
    else:
        cwd_str = os.getcwd()
        cur = Path(os.sep)
        for idx, cpart in enumerate([p for p in cwd_str.split(os.sep) if p and p != "."], start=1):
            cur = cur / cpart
            _check_existing_component(cur, idx)
        raw_parts = [p for p in raw_str.split(os.sep) if p and p != "."]

    missing_seen = False
    for idx_part, part in enumerate(raw_parts):
        is_last = idx_part == len(raw_parts) - 1
        if part == "..":
            _require(not missing_seen, f"{label}: parent traversal after missing component forbidden: {raw_str}")
            try:
                st_cur = os.lstat(cur)
            except OSError as exc:
                raise ValueError(f"{label}: parent traversal through inaccessible path {cur}: {exc}") from exc
            _require(
                not stat.S_ISLNK(st_cur.st_mode) and stat.S_ISDIR(st_cur.st_mode),
                f"{label}: parent traversal through non-directory forbidden: {cur}",
            )
            cur = cur.parent
            continue
        cur = cur / part
        if not missing_seen:
            depth = len(cur.parts) - 1
            exists = _check_existing_component(cur, depth)
            if not exists:
                missing_seen = True
            elif not is_last:
                try:
                    st_mid = os.stat(cur)
                except OSError as exc:
                    raise ValueError(f"{label}: inaccessible intermediate component {cur}: {exc}") from exc
                _require(stat.S_ISDIR(st_mid.st_mode), f"{label}: non-directory intermediate component forbidden: {cur}")
    return cur


def resolve_cli_repo_root(
    pos_root: Optional[Path],
    opt_root: Optional[Path],
    default_root: Path = REPO_ROOT_DEFAULT,
) -> Path:
    """Validate both CLI repo root arguments without lexical collapsing and ensure no conflict."""
    if pos_root is not None and opt_root is not None:
        p1 = validate_no_symlink_parents(pos_root, "positional_repo_root")
        p2 = validate_no_symlink_parents(opt_root, "repo_root")
        _require(
            os.fspath(p1).lower() == os.fspath(p2).lower(),
            "Conflicting positional repo_root and --repo-root arguments",
        )
        return p2
    chosen = opt_root if opt_root is not None else (pos_root if pos_root is not None else default_root)
    return validate_no_symlink_parents(chosen, "repo_root")


def reject_git_output_path(abs_path: Path, repo_root: Path, label: str) -> None:
    """Reject any output path inside the repository's .git directory (including case and Unicode aliases)."""
    git_dir = repo_root / ".git"
    git_real = os.path.realpath(os.fspath(git_dir)).lower()
    out_real = os.path.realpath(os.fspath(abs_path)).lower()
    _require(
        out_real != git_real and not out_real.startswith(git_real + os.sep),
        f"{label}: output path inside .git is forbidden: {abs_path}",
    )
    if git_dir.exists():
        probe = abs_path
        while True:
            if probe.exists():
                try:
                    if os.path.samefile(probe, git_dir):
                        raise ValueError(f"{label}: output path inside .git is forbidden: {abs_path}")
                except OSError:
                    pass
            if probe.parent == probe:
                break
            probe = probe.parent


def read_regular_file_bytes(path: Path, label: Optional[str] = None) -> bytes:
    """Read raw bytes of a regular non-symlink file using O_NOFOLLOW + fstat."""
    desc = label or os.fspath(path)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(os.fspath(path), flags)
    except OSError as exc:
        raise ValueError(f"{desc}: cannot open regular file without following symlinks: {exc}") from exc
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"{desc}: not a regular file")
        with os.fdopen(fd, "rb", closefd=False) as fh:
            return fh.read()
    finally:
        os.close(fd)


def _check_str_no_nul_or_surrogates(val: str, label: str) -> None:
    _require("\x00" not in val, f"{label}: NUL character forbidden")
    for ch in val:
        cp = ord(ch)
        _require(not (0xD800 <= cp <= 0xDFFF), f"{label}: unpaired UTF-16 surrogate U+{cp:04X} forbidden")


def decode_strict_utf8_lf(
    raw: bytes,
    label: str,
    *,
    require_trailing_lf: bool = True,
) -> str:
    """Strictly decode raw UTF-8 LF-only text rejecting BOM, CR, NUL, separators, and surrogates."""
    _require(not raw.startswith(b"\xef\xbb\xbf"), f"{label}: UTF-8 BOM forbidden")
    _require(b"\x00" not in raw, f"{label}: NUL byte forbidden")
    _require(b"\r" not in raw, f"{label}: CR byte forbidden (LF-only required)")
    if require_trailing_lf:
        _require(len(raw) > 0 and raw.endswith(b"\n"), f"{label}: missing trailing LF")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{label}: invalid UTF-8: {exc}") from exc
    for ch in text:
        cp = ord(ch)
        _require(ch not in FORBIDDEN_TEXT_CHARS, f"{label}: forbidden character U+{cp:04X}")
        _require(not (0xD800 <= cp <= 0xDFFF), f"{label}: unpaired UTF-16 surrogate U+{cp:04X}")
    return text


def _validate_json_tree(obj: Any, label: str) -> Any:
    if obj is None or type(obj) is bool or type(obj) is int:
        return obj
    if type(obj) is float:
        _require(math.isfinite(obj), f"{label}: non-finite float {obj!r} forbidden")
        _require(not (obj == 0.0 and math.copysign(1.0, obj) < 0.0), f"{label}: negative zero float forbidden")
        return obj
    if type(obj) is str:
        _check_str_no_nul_or_surrogates(obj, label)
        return obj
    if type(obj) is list:
        for idx, item in enumerate(obj):
            _validate_json_tree(item, f"{label}[{idx}]")
        return obj
    if type(obj) is dict:
        for k, v in obj.items():
            _require(type(k) is str, f"{label}: non-string JSON key {type(k).__name__}")
            _check_str_no_nul_or_surrogates(k, f"{label}.key")
            _validate_json_tree(v, f"{label}.{k}")
        return obj
    raise ValueError(f"{label}: unsupported JSON value type {type(obj).__name__}")


def parse_strict_json(text: str, label: str) -> Any:
    """Single strict JSON loader rejecting constants, -0, float overflow/underflow/-0.0, duplicate keys, NUL/surrogates."""

    def _reject_constant(token: str) -> Any:
        raise ValueError(f"{label}: forbidden JSON constant {token!r}")

    def _strict_int(token: str) -> int:
        _require(token != "-0", f"{label}: negative zero integer -0 forbidden")
        return int(token)

    def _strict_float(token: str) -> float:
        val = float(token)
        _require(math.isfinite(val), f"{label}: float overflow or non-finite literal {token!r}")
        if val == 0.0:
            _require(
                not token.startswith("-") and math.copysign(1.0, val) >= 0.0,
                f"{label}: negative zero float {token!r} forbidden",
            )
            mantissa = token.split("e")[0].split("E")[0]
            _require(
                not any(c in "123456789" for c in mantissa),
                f"{label}: float underflow to zero {token!r} forbidden",
            )
        return val

    def _strict_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            _check_str_no_nul_or_surrogates(k, f"{label}.key")
            _require(k not in out, f"{label}: duplicate JSON key {k!r}")
            out[k] = v
        return out

    try:
        parsed = json.loads(
            text,
            parse_constant=_reject_constant,
            parse_float=_strict_float,
            parse_int=_strict_int,
            object_pairs_hook=_strict_object_pairs,
        )
    except ValueError:
        raise
    except Exception as exc:
        raise ValueError(f"{label}: JSON parse failed: {exc}") from exc
    return _validate_json_tree(parsed, label)


def load_strict_json_bytes(raw: bytes, label: str) -> Any:
    text = decode_strict_utf8_lf(raw, label, require_trailing_lf=True)
    return parse_strict_json(text, label)


def dump_strict_json(obj: Any, *, indent: Optional[int] = 2) -> str:
    _validate_json_tree(obj, "json_dump")
    return json.dumps(obj, indent=indent, allow_nan=False)


def validate_orcid(orcid: Any, label: str = "orcid") -> str:
    """Validate ASCII ORCID format and ISO 7064 MOD 11-2 checksum."""
    val = _require_str(orcid, label)
    _require(ORCID_ASCII_RE.fullmatch(val) is not None, f"{label}: invalid ORCID format {val!r}")
    digits = val.replace("-", "")
    total = 0
    for ch in digits[:-1]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected_check = "X" if result == 10 else str(result)
    _require(
        digits[-1] == expected_check,
        f"{label}: invalid ISO 7064 MOD 11-2 checksum for {val!r} (expected {expected_check})",
    )
    return val


def validate_zenodo_metadata(meta: Any, label: str = ".zenodo.json") -> None:
    """Exact closed-schema validation of .zenodo.json including ORCID ISO 7064 MOD 11-2 checksum."""
    obj = _require_dict(meta, label)
    _require_exact_keys(obj, EXPECTED_ZENODO.keys(), label)
    for field in ("title", "upload_type", "description", "license", "version"):
        got = _require_str(obj[field], f"{label}.{field}")
        _require(got == EXPECTED_ZENODO[field], f"{label}.{field}: mismatch (got {got!r})")

    keywords = _require_list(obj["keywords"], f"{label}.keywords", length=len(EXPECTED_ZENODO["keywords"]))
    for idx, (got_kw, exp_kw) in enumerate(zip(keywords, EXPECTED_ZENODO["keywords"])):
        _require(_require_str(got_kw, f"{label}.keywords[{idx}]") == exp_kw, f"{label}.keywords[{idx}]: mismatch")

    creators = _require_list(obj["creators"], f"{label}.creators", length=1)
    creator = _require_dict(creators[0], f"{label}.creators[0]")
    exp_creator = EXPECTED_ZENODO["creators"][0]
    _require_exact_keys(creator, exp_creator.keys(), f"{label}.creators[0]")
    orcid = validate_orcid(creator["orcid"], f"{label}.creators[0].orcid")
    _require(orcid == exp_creator["orcid"], f"{label}.creators[0].orcid: mismatch (got {orcid!r})")
    _require(
        _require_str(creator["name"], f"{label}.creators[0].name") == exp_creator["name"],
        f"{label}.creators[0].name: mismatch",
    )
    _require(
        _require_str(creator["affiliation"], f"{label}.creators[0].affiliation") == exp_creator["affiliation"],
        f"{label}.creators[0].affiliation: mismatch",
    )


def validate_png_bytes(
    raw: bytes,
    label: str,
    *,
    max_bytes: int = 150_000,
) -> Dict[str, int]:
    """Validate full PNG structure: magic, CRCs, IHDR, PLTE, IDAT zlib + scanline filters, IEND, zero trailing bytes."""
    _require(type(raw) is bytes, f"{label}: expected bytes")
    _require(len(raw) <= max_bytes, f"{label}: size {len(raw)} exceeds cap {max_bytes}")
    _require(len(raw) >= 33, f"{label}: truncated PNG ({len(raw)} bytes)")
    _require(raw[:8] == b"\x89PNG\r\n\x1a\n", f"{label}: invalid PNG signature")

    pos = 8
    ihdr_seen = False
    plte_seen = False
    idat_seen = False
    idat_closed = False
    iend_seen = False
    idat_parts: List[bytes] = []
    width = height = bit_depth = color_type = 0
    samples_per_pixel = 0

    while pos < len(raw):
        _require(not iend_seen, f"{label}: trailing bytes after IEND")
        _require(pos + 12 <= len(raw), f"{label}: truncated chunk header at offset {pos}")
        chunk_len, ctype = struct.unpack(">I4s", raw[pos : pos + 8])
        _require(
            all((65 <= b <= 90) or (97 <= b <= 122) for b in ctype),
            f"{label}: invalid PNG chunk type {ctype!r}",
        )
        data_start = pos + 8
        data_end = data_start + chunk_len
        crc_end = data_end + 4
        _require(crc_end <= len(raw), f"{label}: truncated chunk {ctype!r} at offset {pos}")
        chunk_data = raw[data_start:data_end]
        expected_crc = struct.unpack(">I", raw[data_end:crc_end])[0]
        actual_crc = zlib.crc32(ctype + chunk_data) & 0xFFFFFFFF
        _require(
            actual_crc == expected_crc,
            f"{label}: CRC mismatch in chunk {ctype.decode('ascii')} ({actual_crc:#x} != {expected_crc:#x})",
        )

        if not ihdr_seen:
            _require(ctype == b"IHDR", f"{label}: first chunk must be IHDR, got {ctype!r}")
            _require(chunk_len == 13, f"{label}: invalid IHDR length {chunk_len}")
            width, height, bit_depth, color_type, comp, flt, inter = struct.unpack(">IIBBBBB", chunk_data)
            _require(width > 0 and height > 0, f"{label}: non-positive dimensions {width}x{height}")
            _require(comp == 0, f"{label}: unsupported compression method {comp}")
            _require(flt == 0, f"{label}: unsupported filter method {flt}")
            _require(inter == 0, f"{label}: interlaced PNG unsupported ({inter})")
            if color_type == 0:
                _require(bit_depth in (1, 2, 4, 8, 16), f"{label}: invalid bit depth {bit_depth} for grayscale")
                samples_per_pixel = 1
            elif color_type == 2:
                _require(bit_depth in (8, 16), f"{label}: invalid bit depth {bit_depth} for RGB")
                samples_per_pixel = 3
            elif color_type == 3:
                _require(bit_depth in (1, 2, 4, 8), f"{label}: invalid bit depth {bit_depth} for indexed")
                samples_per_pixel = 1
            elif color_type == 4:
                _require(bit_depth in (8, 16), f"{label}: invalid bit depth {bit_depth} for gray+alpha")
                samples_per_pixel = 2
            elif color_type == 6:
                _require(bit_depth in (8, 16), f"{label}: invalid bit depth {bit_depth} for RGBA")
                samples_per_pixel = 4
            else:
                raise ValueError(f"{label}: invalid PNG color type {color_type}")
            ihdr_seen = True
        else:
            _require(ctype != b"IHDR", f"{label}: duplicate IHDR chunk")
            if ctype == b"PLTE":
                _require(not plte_seen, f"{label}: duplicate PLTE chunk")
                _require(not idat_seen, f"{label}: PLTE after IDAT")
                _require(color_type in (2, 3, 6), f"{label}: PLTE forbidden for color type {color_type}")
                _require(chunk_len >= 3 and chunk_len <= 768 and chunk_len % 3 == 0, f"{label}: invalid PLTE length {chunk_len}")
                if color_type == 3:
                    max_plte_bytes = 3 * (1 << bit_depth)
                    _require(
                        chunk_len <= max_plte_bytes,
                        f"{label}: PLTE length {chunk_len} exceeds max {max_plte_bytes} for {bit_depth}-bit indexed PNG",
                    )
                plte_seen = True
            elif ctype == b"IDAT":
                _require(not idat_closed, f"{label}: non-contiguous IDAT chunk")
                idat_seen = True
                idat_parts.append(chunk_data)
            elif ctype == b"IEND":
                _require(chunk_len == 0, f"{label}: non-empty IEND chunk ({chunk_len})")
                iend_seen = True
            else:
                _require((ctype[0] & 0x20) != 0, f"{label}: unrecognized critical PNG chunk {ctype!r}")
                if idat_seen:
                    idat_closed = True

        pos = crc_end

    _require(ihdr_seen and idat_seen and iend_seen, f"{label}: missing required IHDR/IDAT/IEND chunk")
    _require(pos == len(raw), f"{label}: trailing bytes after IEND")
    if color_type == 3:
        _require(plte_seen, f"{label}: indexed PNG missing PLTE chunk")

    idat_blob = b"".join(idat_parts)
    _require(len(idat_blob) > 0, f"{label}: empty IDAT stream")
    try:
        decomp_obj = zlib.decompressobj()
        decomp = decomp_obj.decompress(idat_blob) + decomp_obj.flush()
    except zlib.error as exc:
        raise ValueError(f"{label}: corrupt IDAT zlib stream: {exc}") from exc
    _require(decomp_obj.eof, f"{label}: incomplete IDAT zlib stream")
    _require(decomp_obj.unused_data == b"", f"{label}: trailing bytes in IDAT zlib stream")

    row_bytes = (width * samples_per_pixel * bit_depth + 7) // 8
    stride = 1 + row_bytes
    expected_decomp_len = height * stride
    _require(
        len(decomp) == expected_decomp_len,
        f"{label}: decompressed image length {len(decomp)} != expected {expected_decomp_len}",
    )
    for row_idx in range(height):
        flt_byte = decomp[row_idx * stride]
        _require(0 <= flt_byte <= 4, f"{label}: invalid scanline filter byte {flt_byte} on row {row_idx}")

    return {
        "bytes": len(raw),
        "width": width,
        "height": height,
        "bit_depth": bit_depth,
        "color_type": color_type,
    }


def open_bound_output_dir(
    out_dir: Path,
    label: str,
    *,
    create_if_missing: bool = False,
) -> Tuple[int, Tuple[int, int], Path]:
    """
    Validate no symlink parents (ignoring macOS /tmp, /var, /etc) and bind out_dir
    with O_RDONLY | O_DIRECTORY | O_NOFOLLOW returning (dir_fd, (st_dev, st_ino), abs_out_dir).
    """
    abs_out = validate_no_symlink_parents(out_dir, label)
    if create_if_missing and not abs_out.exists():
        # Create only missing leaf chain component by component after verifying parents.
        missing_parts: List[Path] = []
        probe = abs_out
        while not probe.exists():
            try:
                st_probe = os.lstat(probe)
            except FileNotFoundError:
                missing_parts.append(probe)
                parent = probe.parent
                _require(parent != probe, f"{label}: cannot resolve existing ancestor for {abs_out}")
                probe = parent
                continue
            if stat.S_ISLNK(st_probe.st_mode):
                raise ValueError(f"{label}: dangling symlink at {probe}")
            break
        for part_dir in reversed(missing_parts):
            validate_no_symlink_parents(part_dir, label)
            os.mkdir(part_dir, 0o755)

    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        dir_fd = os.open(os.fspath(abs_out), flags)
    except OSError as exc:
        raise ValueError(f"{label}: cannot bind output directory {abs_out}: {exc}") from exc
    try:
        st_fd = os.fstat(dir_fd)
        _require(stat.S_ISDIR(st_fd.st_mode), f"{label}: target is not a directory")
        st_path = os.lstat(abs_out)
        _require(not stat.S_ISLNK(st_path.st_mode), f"{label}: output directory is a symlink")
        _require(
            (st_fd.st_dev, st_fd.st_ino) == (st_path.st_dev, st_path.st_ino),
            f"{label}: output directory identity mismatch during bind",
        )
        return dir_fd, (st_fd.st_dev, st_fd.st_ino), abs_out
    except Exception:
        os.close(dir_fd)
        raise


def validate_output_target_in_dirfd(
    dir_fd: int,
    abs_out_dir: Path,
    filename: str,
    protected_paths: Sequence[Path],
    label: str,
) -> None:
    """Validate an output filename inside a bound dir_fd against symlinks, dirs, special files, and protected inputs."""
    _require(
        "/" not in filename and "\\" not in filename and filename not in ("", ".", ".."),
        f"{label}: invalid output filename {filename!r}",
    )
    target_path = abs_out_dir / filename
    target_real_lower = os.path.realpath(os.fspath(target_path)).lower()

    protected_dev_inos: List[Tuple[Tuple[int, int], Path]] = []
    for prot in protected_paths:
        prot_real_lower = os.path.realpath(os.fspath(prot)).lower()
        _require(
            target_real_lower != prot_real_lower,
            f"{label}: output target {target_path} collides with protected input {prot}",
        )
        try:
            pst = os.stat(prot)
            protected_dev_inos.append(((pst.st_dev, pst.st_ino), prot))
        except FileNotFoundError:
            continue

    try:
        st = os.lstat(filename, dir_fd=dir_fd)
    except FileNotFoundError:
        return

    _require(not stat.S_ISLNK(st.st_mode), f"{label}: output target {target_path} is a symlink")
    _require(not stat.S_ISDIR(st.st_mode), f"{label}: output target {target_path} is a directory")
    _require(stat.S_ISREG(st.st_mode), f"{label}: output target {target_path} is a special file")
    t_id = (st.st_dev, st.st_ino)
    for p_id, prot in protected_dev_inos:
        _require(
            t_id != p_id,
            f"{label}: output target {target_path} is samefile/hardlink to protected input {prot}",
        )


def atomic_publish_files_in_dirfd(
    dir_fd: int,
    expected_dev_ino: Tuple[int, int],
    abs_out_dir: Path,
    payload_map: Dict[str, bytes],
    protected_paths: Sequence[Path],
    label: str,
) -> None:
    """
    Re-verify bound output directory identity, stage all payloads exclusively in dir_fd,
    fsync, re-check targets, and atomically replace via dir_fd-relative os.replace.
    """
    validate_no_symlink_parents(abs_out_dir, label)
    st_fd = os.fstat(dir_fd)
    st_path = os.lstat(abs_out_dir)
    _require(not stat.S_ISLNK(st_path.st_mode), f"{label}: output directory became a symlink")
    _require(
        (st_fd.st_dev, st_fd.st_ino) == expected_dev_ino
        and (st_path.st_dev, st_path.st_ino) == expected_dev_ino,
        f"{label}: output directory (st_dev, st_ino) changed before publish",
    )

    for fname in payload_map:
        validate_output_target_in_dirfd(dir_fd, abs_out_dir, fname, protected_paths, label)

    staged: List[Tuple[str, str]] = []
    open_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    try:
        for fname, data in payload_map.items():
            tmp_name = f".tmp_stage_{os.getpid()}_{secrets.token_hex(8)}_{fname}"
            tfd = os.open(tmp_name, open_flags, 0o644, dir_fd=dir_fd)
            try:
                view = memoryview(data)
                written = 0
                while written < len(view):
                    n = os.write(tfd, view[written:])
                    _require(n > 0, f"{label}: short write staging {fname}")
                    written += n
                os.fsync(tfd)
            finally:
                os.close(tfd)
            staged.append((tmp_name, fname))

        # Final parent identity + target check immediately before atomic rename batch.
        st_path2 = os.lstat(abs_out_dir)
        _require(
            not stat.S_ISLNK(st_path2.st_mode)
            and (st_path2.st_dev, st_path2.st_ino) == expected_dev_ino,
            f"{label}: output directory replaced prior to atomic commit",
        )
        for _, fname in staged:
            validate_output_target_in_dirfd(dir_fd, abs_out_dir, fname, protected_paths, label)

        for tmp_name, fname in staged:
            os.replace(tmp_name, fname, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        staged.clear()
    finally:
        for tmp_name, _ in staged:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass


def prepare_bound_output_dir(out_dir: Path, label: str) -> Dict[str, Any]:
    """
    Bind out_dir if it exists, or bind its nearest existing ancestor via O_NOFOLLOW
    BEFORE preflight so a concurrent directory swap cannot redirect creation.
    """
    abs_out = validate_no_symlink_parents(out_dir, label)
    try:
        st_out = os.lstat(abs_out)
    except FileNotFoundError:
        st_out = None

    if st_out is not None:
        _require(not stat.S_ISLNK(st_out.st_mode), f"{label}: output directory is a symlink: {abs_out}")
        _require(stat.S_ISDIR(st_out.st_mode), f"{label}: output directory path is not a directory: {abs_out}")
        dir_fd, dev_ino, bound_path = open_bound_output_dir(abs_out, label, create_if_missing=False)
        return {
            "mode": "existing",
            "dir_fd": dir_fd,
            "dev_ino": dev_ino,
            "abs_out": bound_path,
        }

    missing_names: List[str] = []
    probe = abs_out
    while True:
        try:
            st_p = os.lstat(probe)
        except FileNotFoundError:
            missing_names.append(probe.name)
            parent = probe.parent
            _require(parent != probe, f"{label}: cannot find existing ancestor for {abs_out}")
            probe = parent
            continue
        _require(not stat.S_ISLNK(st_p.st_mode), f"{label}: symlink ancestor forbidden: {probe}")
        _require(stat.S_ISDIR(st_p.st_mode), f"{label}: non-directory ancestor: {probe}")
        break

    missing_names.reverse()
    _require(len(missing_names) >= 1, f"{label}: missing component resolution error")
    anc_fd, anc_dev_ino, anc_path = open_bound_output_dir(probe, f"{label}:ancestor", create_if_missing=False)
    try:
        # Confirm first missing component is absent inside the bound ancestor fd
        try:
            os.lstat(missing_names[0], dir_fd=anc_fd)
        except FileNotFoundError:
            pass
        else:
            raise ValueError(f"{label}: unexpected entry {missing_names[0]!r} already exists in {anc_path}")
        return {
            "mode": "ancestor",
            "anc_fd": anc_fd,
            "anc_dev_ino": anc_dev_ino,
            "anc_path": anc_path,
            "missing_names": missing_names,
            "abs_out": abs_out,
            "dir_fd": -1,
        }
    except Exception:
        os.close(anc_fd)
        raise


def finalize_bound_output_dir(binding: Dict[str, Any], label: str) -> Tuple[int, Tuple[int, int], Path]:
    """
    Re-verify the preflight binding; if mode=='ancestor', create missing leaf directories
    strictly relative to the bound ancestor dir_fd (rejecting unexpected entries).
    """
    if binding["mode"] == "existing":
        abs_out = binding["abs_out"]
        dev_ino = binding["dev_ino"]
        validate_no_symlink_parents(abs_out, label)
        st_path = os.lstat(abs_out)
        _require(
            not stat.S_ISLNK(st_path.st_mode) and (st_path.st_dev, st_path.st_ino) == dev_ino,
            f"{label}: bound output directory changed during preflight",
        )
        return binding["dir_fd"], dev_ino, abs_out

    anc_fd = binding["anc_fd"]
    anc_dev_ino = binding["anc_dev_ino"]
    anc_path = binding["anc_path"]
    validate_no_symlink_parents(anc_path, label)
    st_anc_fd = os.fstat(anc_fd)
    st_anc_path = os.lstat(anc_path)
    _require(
        not stat.S_ISLNK(st_anc_path.st_mode)
        and (st_anc_fd.st_dev, st_anc_fd.st_ino) == anc_dev_ino
        and (st_anc_path.st_dev, st_anc_path.st_ino) == anc_dev_ino,
        f"{label}: bound output ancestor directory changed during preflight",
    )

    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    cur_fd = anc_fd
    cur_path = anc_path
    owned_fds: List[int] = []
    try:
        for comp in binding["missing_names"]:
            try:
                os.mkdir(comp, 0o755, dir_fd=cur_fd)
            except OSError as exc:
                raise ValueError(f"{label}: cannot create missing directory {cur_path / comp}: {exc}") from exc
            try:
                next_fd = os.open(comp, flags, dir_fd=cur_fd)
            except OSError as exc:
                raise ValueError(f"{label}: cannot bind newly created directory {cur_path / comp}: {exc}") from exc
            owned_fds.append(next_fd)
            cur_path = cur_path / comp
            st_fd = os.fstat(next_fd)
            st_p = os.lstat(cur_path)
            _require(
                not stat.S_ISLNK(st_p.st_mode)
                and stat.S_ISDIR(st_fd.st_mode)
                and (st_fd.st_dev, st_fd.st_ino) == (st_p.st_dev, st_p.st_ino),
                f"{label}: created directory identity mismatch at {cur_path}",
            )
            cur_fd = next_fd

        leaf_fd = owned_fds.pop()
        st_leaf = os.fstat(leaf_fd)
        binding["dir_fd"] = leaf_fd
        binding["dev_ino"] = (st_leaf.st_dev, st_leaf.st_ino)
        binding["mode"] = "existing"
        return leaf_fd, (st_leaf.st_dev, st_leaf.st_ino), cur_path
    finally:
        for fd in owned_fds:
            try:
                os.close(fd)
            except OSError:
                pass


def close_bound_output_dir(binding: Optional[Dict[str, Any]]) -> None:
    if not binding:
        return
    closed: set[int] = set()
    for key in ("dir_fd", "anc_fd"):
        fd = binding.get(key, -1)
        if isinstance(fd, int) and fd >= 0 and fd not in closed:
            closed.add(fd)
            try:
                os.close(fd)
            except OSError:
                pass
            binding[key] = -1


def _raise_walk_error(err: OSError) -> None:
    raise ValueError(f"Unreadable directory during repository inventory scan: {err}") from err


class RepoSession:
    """Single-read immutable bytes_cache and unified repository integrity validator."""

    def __init__(self, repo_root: Path) -> None:
        abs_root = validate_no_symlink_parents(repo_root, "repo_root")
        try:
            st = os.lstat(abs_root)
        except OSError as exc:
            raise ValueError(f"repo_root {abs_root} not accessible: {exc}") from exc
        _require(not stat.S_ISLNK(st.st_mode), f"repo_root {abs_root} must not be a symlink")
        _require(stat.S_ISDIR(st.st_mode), f"repo_root {abs_root} is not a directory")
        self.repo_root = abs_root
        self.bytes_cache: Dict[str, bytes] = {}

    def _safe_rel_path(self, rel: str) -> Path:
        _require(type(rel) is str and len(rel) > 0, f"Invalid relative path: {rel!r}")
        _require(
            not rel.startswith("/") and "\\" not in rel and "\x00" not in rel,
            f"Non-POSIX or unsafe relative path: {rel!r}",
        )
        parts = rel.split("/")
        _require(all(p not in ("", ".", "..") for p in parts), f"Invalid path components in {rel!r}")
        cur = self.repo_root
        for part in parts[:-1]:
            cur = cur / part
            try:
                st = os.lstat(cur)
            except OSError as exc:
                raise ValueError(f"Missing or unreadable directory {cur}: {exc}") from exc
            _require(not stat.S_ISLNK(st.st_mode), f"Symlink directory forbidden inside repository: {cur}")
            _require(stat.S_ISDIR(st.st_mode), f"Non-directory component inside repository: {cur}")
        return cur / parts[-1]

    def read_bytes(self, rel: str) -> bytes:
        if rel in self.bytes_cache:
            return self.bytes_cache[rel]
        full_path = self._safe_rel_path(rel)
        raw = read_regular_file_bytes(full_path, label=rel)
        self.bytes_cache[rel] = raw
        return raw

    def read_text(self, rel: str, *, require_trailing_lf: bool = True) -> str:
        raw = self.read_bytes(rel)
        return decode_strict_utf8_lf(raw, rel, require_trailing_lf=require_trailing_lf)

    def read_json(self, rel: str) -> Any:
        raw = self.read_bytes(rel)
        return load_strict_json_bytes(raw, rel)

    def protected_paths(
        self,
        *,
        out_dir: Optional[Path] = None,
        allow_canonical_figures: bool = False,
    ) -> List[Path]:
        """Return all repository paths (and .git metadata files) protected from output overwrites."""
        protect_rels = set(EXPECTED_REPO_FILES)
        if allow_canonical_figures and out_dir is not None:
            figures_dir = self.repo_root / "figures"
            same_as_figures = False
            try:
                if out_dir.exists() and figures_dir.exists():
                    same_as_figures = os.path.samefile(out_dir, figures_dir)
            except OSError:
                same_as_figures = False
            if same_as_figures:
                protect_rels -= set(FIGURE_PNG_FILES)
        paths = [self.repo_root / rel for rel in sorted(protect_rels)]
        git_dir = self.repo_root / ".git"
        if git_dir.is_dir() and not os.path.islink(git_dir):
            for dp, _, fns in os.walk(os.fspath(git_dir), followlinks=False):
                for fn in fns:
                    paths.append(Path(dp) / fn)
        return paths

    def validate_semantic_metadata_and_receipts(self) -> None:
        """Semantic validation of .zenodo.json, certificate receipts, lake-manifest, and shipped PNGs."""
        zenodo = self.read_json(".zenodo.json")
        validate_zenodo_metadata(zenodo, ".zenodo.json")

        asym = _require_dict(self.read_json("certificates/asym_growth_verified.json"), "asym_growth_verified.json")
        _require_int(asym.get("n_variables"), "asym.n_variables", min_val=4, max_val=4)
        _require_int(asym.get("k_crossings"), "asym.k_crossings", min_val=7, max_val=7)
        _require(asym.get("R_certified") == "1.2475", "asym.R_certified mismatch")
        _require(asym.get("strict_upper_bound") == "1.33363631", "asym.strict_upper_bound mismatch")
        certs = _require_list(asym.get("certifiers"), "asym.certifiers", length=2)
        _require(certs[0].get("result") == "CERTIFIED" and _require_int(certs[0].get("visited_boxes"), "asym.cert0") == 32761, "asym cert0 mismatch")
        _require(certs[1].get("result") == "CERTIFIED" and _require_int(certs[1].get("visited_boxes"), "asym.cert1") == 36683, "asym cert1 mismatch")

        crossings = _require_dict(self.read_json("certificates/crossing_rows_verified.json"), "crossing_rows_verified.json")
        _require(_require_int(crossings.get("finite_rows"), "crossings.finite_rows") == 158, "crossings.finite_rows mismatch")
        _require(_require_int(crossings.get("asymptotic_rows"), "crossings.asymptotic_rows") == 1, "crossings.asymptotic_rows mismatch")
        _require(_require_int(crossings.get("finite_visited_boxes"), "crossings.finite_boxes") == 32833964, "crossings.finite_visited_boxes mismatch")
        _require(_require_int(crossings.get("asymptotic_visited_boxes"), "crossings.asym_boxes") == 32761, "crossings.asymptotic_visited_boxes mismatch")
        _require(_require_int(crossings.get("total_visited_boxes"), "crossings.total_boxes") == 32866725, "crossings.total_visited_boxes mismatch")
        c_rows = _require_list(crossings.get("rows"), "crossings.rows", length=159)
        _require(sum(_require_int(r["boxes"], "crossings.row.boxes") for r in c_rows) == 32866725, "crossings row box sum mismatch")

        receipts = _require_dict(self.read_json("certificates/terminal_6branch_receipts.json"), "terminal_6branch_receipts.json")
        for section, expected_src, expected_direct_key in (
            ("reference_52bit_serial", "verification/terminal_serial_ref.cpp", "direct_tests"),
            ("independent_53bit_checker", "verification/verify_terminal_branches.cpp", "direct_candidates"),
        ):
            sec = _require_dict(receipts.get(section), f"receipts.{section}")
            _require(sec.get("source") == expected_src, f"receipts.{section}.source mismatch")
            src_sha = hashlib.sha256(self.read_bytes(expected_src)).hexdigest()
            _require(sec.get("source_sha256") == src_sha, f"receipts.{section}.source_sha256 does not match {expected_src}")
            totals = _require_dict(sec.get("totals"), f"receipts.{section}.totals")
            branches = _require_list(sec.get("branches"), f"receipts.{section}.branches", length=6)
            _require(_require_int(totals.get("survivors"), f"receipts.{section}.survivors") == 0, f"receipts.{section} nonzero survivors")
            _require(
                sum(_require_int(b["survivors"], "branch.survivors") for b in branches) == 0,
                f"receipts.{section} branch nonzero survivors",
            )
            _require(
                sum(_require_int(b["classes"], "branch.classes") for b in branches)
                == _require_int(totals.get("classes"), f"receipts.{section}.classes"),
                f"receipts.{section} class sum mismatch",
            )
            _require(
                sum(_require_int(b["nodes"], "branch.nodes") for b in branches)
                == _require_int(totals.get("nodes"), f"receipts.{section}.nodes"),
                f"receipts.{section} node sum mismatch",
            )
            _require(
                sum(_require_int(b["direct"], "branch.direct") for b in branches)
                == _require_int(totals.get(expected_direct_key), f"receipts.{section}.{expected_direct_key}"),
                f"receipts.{section} direct sum mismatch",
            )

        lake_manifest = _require_dict(self.read_json("lean/lake-manifest.json"), "lean/lake-manifest.json")
        _require(_require_list(lake_manifest.get("packages"), "lake-manifest.packages") == [], "lean/lake-manifest.json must have zero external packages")
        _require_bool(lake_manifest.get("fixedToolchain"), "lake-manifest.fixedToolchain")

        for png_rel in FIGURE_PNG_FILES:
            validate_png_bytes(self.read_bytes(png_rel), png_rel, max_bytes=150_000)

    @staticmethod
    def _is_valid_git_ref_name(ref_name: str) -> bool:
        if not ref_name.startswith("refs/") or ref_name.endswith("/") or ref_name.endswith("."):
            return False
        parts = ref_name.split("/")
        if len(parts) < 3:
            return False
        for seg in parts[1:]:
            if (
                not seg
                or seg in (".", "..")
                or ".." in seg
                or seg.startswith(".")
                or seg.endswith(".")
                or seg.endswith(".lock")
            ):
                return False
            if not re.fullmatch(r"[A-Za-z0-9._-]+", seg):
                return False
        return True

    def _validate_genuine_root_git_dir(self, git_dir: Path) -> None:
        """Require genuine local Git metadata (non-symlink valid HEAD, config, objects, refs, no alien entries)."""
        _require(not os.path.islink(git_dir) and git_dir.is_dir(), "Invalid or symlinked .git directory")
        head_p = git_dir / "HEAD"
        cfg_p = git_dir / "config"
        _require(not os.path.islink(head_p) and head_p.is_file(), ".git/HEAD missing, non-regular, or symlinked")
        _require(not os.path.islink(cfg_p) and cfg_p.is_file(), ".git/config missing, non-regular, or symlinked")
        for sub in ("objects", "refs"):
            sp = git_dir / sub
            _require(not os.path.islink(sp) and sp.is_dir(), f".git/{sub} missing or invalid")
        try:
            head_txt = head_p.read_bytes().decode("ascii")
            cfg_txt = cfg_p.read_bytes().decode("utf-8", errors="strict")
        except Exception as exc:
            raise ValueError(f"Malformed .git/HEAD or .git/config encoding: {exc}") from exc
        _require("[core]" in cfg_txt, ".git/config missing [core] section")
        if head_txt.startswith("ref: ") and head_txt.endswith("\n"):
            _require(self._is_valid_git_ref_name(head_txt[5:-1]), f"Invalid .git/HEAD symbolic ref: {head_txt!r}")
        else:
            _require(re.fullmatch(r"[0-9a-f]{40}\n", head_txt) is not None, f"Invalid .git/HEAD content: {head_txt!r}")

        allowed_git_entries = frozenset({
            "HEAD", "config", "description", "index", "packed-refs", "FETCH_HEAD",
            "ORIG_HEAD", "COMMIT_EDITMSG", "MERGE_HEAD", "MERGE_MSG", "shallow",
            "objects", "refs", "logs", "info", "hooks", "branches", "rr-cache",
        })
        for entry in os.listdir(git_dir):
            ep = git_dir / entry
            _require(not os.path.islink(ep), f"Symlink forbidden inside .git: {entry}")
            _require(entry in allowed_git_entries, f"Unexpected entry inside .git: {entry}")

        obj_dir = git_dir / "objects"
        for oe in os.listdir(obj_dir):
            op = obj_dir / oe
            _require(not os.path.islink(op) and op.is_dir(), f"Unexpected entry inside .git/objects: {oe}")
            if oe in ("info", "pack"):
                for sub_e in os.listdir(op):
                    sp = op / sub_e
                    _require(not os.path.islink(sp) and sp.is_file(), f"Invalid entry inside .git/objects/{oe}: {sub_e}")
                    if oe == "pack":
                        _require(
                            re.fullmatch(
                                r"(?:pack-[0-9a-f]{40}\.(?:pack|idx|rev|bitmap|mtimes)|multi-pack-index)",
                                sub_e,
                            ) is not None,
                            f"Unexpected file inside .git/objects/pack: {sub_e}",
                        )
                    else:
                        _require(
                            sub_e in ("packs", "alternates", "commit-graph", "commit-graphs"),
                            f"Unexpected file inside .git/objects/info: {sub_e}",
                        )
            else:
                _require(re.fullmatch(r"[0-9a-f]{2}", oe) is not None, f"Unexpected dir inside .git/objects: {oe}")
                for sub_e in os.listdir(op):
                    sp = op / sub_e
                    _require(
                        not os.path.islink(sp) and sp.is_file() and re.fullmatch(r"[0-9a-f]{38}", sub_e) is not None,
                        f"Unexpected loose object inside .git/objects/{oe}: {sub_e}",
                    )

        refs_dir = git_dir / "refs"
        for re_entry in os.listdir(refs_dir):
            rp = refs_dir / re_entry
            _require(
                not os.path.islink(rp) and rp.is_dir() and re_entry in ("heads", "tags", "remotes"),
                f"Unexpected entry inside .git/refs: {re_entry}",
            )
            for rdp, rdns, rfns in os.walk(rp, followlinks=False, onerror=_raise_walk_error):
                rcp = Path(rdp)
                for rdn in rdns:
                    _require(not os.path.islink(rcp / rdn), f"Symlink dir inside .git/refs: {rdn}")
                for rfn in rfns:
                    rfp = rcp / rfn
                    _require(not os.path.islink(rfp) and rfp.is_file(), f"Invalid ref file inside .git/refs: {rfn}")
                    try:
                        rtxt = rfp.read_bytes().decode("ascii")
                    except Exception as exc:
                        raise ValueError(f"Non-ASCII ref file {rfp}: {exc}") from exc
                    _require(
                        re.fullmatch(r"[0-9a-f]{40}\n", rtxt) is not None
                        or (rtxt.startswith("ref: ") and rtxt.endswith("\n") and self._is_valid_git_ref_name(rtxt[5:-1])),
                        f"Malformed Git ref content in {rfp}",
                    )

    def scan_repository_inventory(self) -> set[str]:
        """
        Single unified os.walk(followlinks=False, onerror=_raise_walk_error) scan:
        - ZERO directory exclusions for .lean discovery and symlink rejection (even .git, __pycache__, lean/.lake).
        - Validates any top-level .git directory strictly as genuine Git metadata.
        - Rejects unreadable dirs, symlink files/dirs, special files, surplus .lean files (case-insensitive),
          and surplus/unlisted files outside genuine .git.
        """
        git_root = self.repo_root / ".git"
        try:
            st_git = os.lstat(git_root)
        except FileNotFoundError:
            st_git = None
        if st_git is not None:
            self._validate_genuine_root_git_dir(git_root)

        discovered_lean: set[str] = set()
        discovered_repo_files: set[str] = set()

        for dirpath, dirnames, filenames in os.walk(
            os.fspath(self.repo_root),
            topdown=True,
            onerror=_raise_walk_error,
            followlinks=False,
        ):
            rel_dir = os.path.relpath(dirpath, os.fspath(self.repo_root))
            rel_dir_posix = "" if rel_dir == "." else rel_dir.replace(os.sep, "/")
            in_git = rel_dir_posix == ".git" or rel_dir_posix.startswith(".git/")

            for dname in dirnames:
                full_d = os.path.join(dirpath, dname)
                rel_d = dname if not rel_dir_posix else f"{rel_dir_posix}/{dname}"
                try:
                    st_d = os.lstat(full_d)
                except OSError as exc:
                    raise ValueError(f"Unreadable directory entry {rel_d}: {exc}") from exc
                _require(not stat.S_ISLNK(st_d.st_mode), f"Symlink directory forbidden inside repository: {rel_d}")
                _require(stat.S_ISDIR(st_d.st_mode), f"Non-directory entry in dirnames: {rel_d}")
                _require(not dname.lower().endswith(".lean"), f"Directory ending with .lean forbidden: {rel_d}")

            for fname in filenames:
                full_f = os.path.join(dirpath, fname)
                rel_f = fname if not rel_dir_posix else f"{rel_dir_posix}/{fname}"
                try:
                    st_f = os.lstat(full_f)
                except OSError as exc:
                    raise ValueError(f"Unreadable file entry {rel_f}: {exc}") from exc
                _require(not stat.S_ISLNK(st_f.st_mode), f"Symlink file forbidden inside repository: {rel_f}")
                _require(stat.S_ISREG(st_f.st_mode), f"Special non-regular file forbidden inside repository: {rel_f}")

                if fname.lower().endswith(".lean"):
                    discovered_lean.add(rel_f)

                if in_git:
                    continue

                if rel_dir_posix in ("verification/__pycache__", "figures/__pycache__"):
                    _require(
                        PYCACHE_ALLOWED_RE.fullmatch(fname) is not None,
                        f"Surplus file inside __pycache__: {rel_f}",
                    )
                    continue

                _require(
                    rel_f in EXPECTED_REPO_FILES,
                    f"Surplus or unlisted file in repository: {rel_f}",
                )
                discovered_repo_files.add(rel_f)

            if not in_git and rel_dir_posix != "":
                allowed_dir = (
                    rel_dir_posix in EXPECTED_REPO_DIRS
                    or rel_dir_posix in ("verification/__pycache__", "figures/__pycache__")
                )
                _require(allowed_dir, f"Surplus or unlisted directory in repository: {rel_dir_posix}")

        expected_lean_set = set(EXPECTED_LEAN_FILES)
        _require(
            discovered_lean == expected_lean_set,
            f"Lean file inventory mismatch (missing={sorted(expected_lean_set - discovered_lean)}, "
            f"surplus={sorted(discovered_lean - expected_lean_set)})",
        )
        _require(
            discovered_repo_files == EXPECTED_REPO_FILES,
            f"Repository file inventory mismatch (missing={sorted(EXPECTED_REPO_FILES - discovered_repo_files)}, "
            f"surplus={sorted(discovered_repo_files - EXPECTED_REPO_FILES)})",
        )
        return discovered_repo_files

    def verify_sha256sums_and_pinned(self) -> None:
        """Strictly validate SHA256SUMS format/order/completeness and check all files against manifest + pinned digests."""
        manifest_text = self.read_text("SHA256SUMS", require_trailing_lf=True)
        lines = manifest_text.split("\n")
        _require(lines[-1] == "", "SHA256SUMS: missing trailing LF")
        entries = lines[:-1]
        _require(
            len(entries) == len(EXPECTED_MANIFEST_FILES),
            f"SHA256SUMS: expected {len(EXPECTED_MANIFEST_FILES)} entries, got {len(entries)}",
        )

        parsed_names: List[str] = []
        manifest_map: Dict[str, str] = {}
        for idx, line in enumerate(entries, start=1):
            m = SHA256SUMS_LINE_RE.fullmatch(line)
            _require(m is not None, f"SHA256SUMS line {idx}: malformed entry {line!r}")
            digest, rel = m.group(1), m.group(2)
            _require(rel not in manifest_map, f"SHA256SUMS line {idx}: duplicate entry {rel!r}")
            parsed_names.append(rel)
            manifest_map[rel] = digest

        _require(parsed_names == sorted(parsed_names), "SHA256SUMS: entries are not in strictly sorted order")
        _require(
            tuple(parsed_names) == EXPECTED_MANIFEST_FILES,
            f"SHA256SUMS: filename inventory mismatch (missing={sorted(set(EXPECTED_MANIFEST_FILES) - set(parsed_names))}, "
            f"extra={sorted(set(parsed_names) - set(EXPECTED_MANIFEST_FILES))})",
        )

        for rel in EXPECTED_MANIFEST_FILES:
            raw = self.read_bytes(rel)
            if rel in EXPECTED_PYTHON_SCRIPTS:
                py_text = decode_strict_utf8_lf(raw, rel, require_trailing_lf=True)
                try:
                    ast.parse(py_text, filename=rel)
                except SyntaxError as exc:
                    raise ValueError(f"{rel}: invalid Python syntax: {exc}") from exc
            actual = hashlib.sha256(raw).hexdigest()
            expected_manifest = manifest_map[rel]
            _require(
                actual == expected_manifest,
                f"SHA256SUMS mismatch for {rel}: actual={actual} != manifest={expected_manifest}",
            )
            if rel in PINNED_IMMUTABLE_SHA256:
                pinned = PINNED_IMMUTABLE_SHA256[rel]
                _require(
                    expected_manifest == pinned,
                    f"Pinned immutable digest mismatch in SHA256SUMS for {rel}: manifest={expected_manifest} != pinned={pinned}",
                )
                _require(
                    actual == pinned,
                    f"Pinned immutable digest mismatch on disk for {rel}: actual={actual} != pinned={pinned}",
                )

    def verify_release_integrity(self) -> None:
        """Enforce semantic checks, unified recursive inventory scan, SHA256SUMS, and pinned immutable digests."""
        self.validate_semantic_metadata_and_receipts()
        self.scan_repository_inventory()
        self.verify_sha256sums_and_pinned()


# ---------------------------------------------------------------------------
# Mathematical Verification Functions
# ---------------------------------------------------------------------------
def set_prec(prec: int = DEFAULT_PREC) -> None:
    _require_int(prec, "prec", min_val=256)
    ctx.prec = prec


def exact_log2_q(q: int, prec: int = DEFAULT_PREC) -> Tuple[arb, arb, arb]:
    """Return rigorous arb balls for (ln(2), ln(q), log_2(q))."""
    _require_int(q, "q", min_val=2)
    set_prec(prec)
    ln2 = arb(2).log()
    lnq = arb(q).log()
    return ln2, lnq, lnq / ln2


def certified_cf_log2_q(q: int, num_terms: int, prec: int = DEFAULT_PREC) -> List[Dict[str, Any]]:
    """Compute exact continued-fraction convergents of log_2(q) via flint.arb."""
    _require_int(q, "q", min_val=2)
    _require_int(num_terms, "num_terms", min_val=1)
    set_prec(prec)
    ln2, lnq, x = exact_log2_q(q, prec)
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    rows = []
    for n in range(num_terms):
        a_n = int(x.floor().unique_fmpz())
        frac = x - arb(a_n)
        if not (frac > arb(0) and frac < arb(1)):
            raise RuntimeError(f"Insufficient arb precision at CF step {n}; increase prec.")
        p_n = a_n * p_m1 + p_m2
        q_n = a_n * q_m1 + q_m2
        lam = arb(p_n) * ln2 - arb(q_n) * lnq
        sign = 1 if lam > arb(0) else (-1 if lam < arb(0) else 0)
        if sign == 0:
            raise RuntimeError(f"Ball contains 0 at step {n}; increase prec.")
        rows.append(
            {
                "n": n,
                "a_n": a_n,
                "p_n": p_n,
                "q_n": q_n,
                "sign": sign,
                "lam_lower": float(lam.lower()) if sign > 0 else float((-lam).lower()),
                "lam_upper": float(lam.upper()) if sign > 0 else float((-lam).upper()),
                "lam_arb": lam,
            }
        )
        x = arb(1) / frac
        p_m2, p_m1 = p_m1, p_n
        q_m2, q_m1 = q_m1, q_n
    return rows


def verify_explicit_cycle(q: int, d: int, odd_seq: List[int]) -> Dict[str, Any]:
    """Verify an explicit cycle of T_{q,d}(x) = (q*x + d) / 2^{v_2(q*x + d)}."""
    _require_int(q, "q", min_val=3)
    _require_int(d, "d")
    _require(type(odd_seq) is list, "odd_seq must be a list")
    if not odd_seq:
        return {"valid": False, "reason": "Empty sequence"}
    for idx, elem in enumerate(odd_seq):
        _require_int(elem, f"odd_seq[{idx}]")
    K = len(odd_seq)
    if len(set(odd_seq)) != K:
        return {"valid": False, "reason": "Non-primitive or duplicate odd elements"}
    exps = []
    for i, x in enumerate(odd_seq):
        if x % 2 == 0:
            return {"valid": False, "reason": f"Element {x} is not odd"}
        val = q * x + d
        if val == 0:
            return {"valid": False, "reason": f"q*x+d = 0 at {x}"}
        a = 0
        tmp = abs(val)
        while tmp % 2 == 0:
            tmp //= 2
            a += 1
        nxt = val // (2 ** a)
        expected_nxt = odd_seq[(i + 1) % K]
        if nxt != expected_nxt:
            return {
                "valid": False,
                "reason": f"Transition mismatch at idx {i}: ({q}*{x}+{d})/2^{a} = {nxt} != {expected_nxt}",
            }
        exps.append(a)

    S = sum(exps)
    A = 0
    rhs = 0
    for j in range(K):
        rhs += (q ** (K - 1 - j)) * (2 ** A)
        A += exps[j]
    rhs *= d
    lhs = odd_seq[0] * (2 ** S - q ** K)
    if lhs != rhs:
        return {"valid": False, "reason": f"Exact cycle equation failed: {lhs} != {rhs}"}

    m_minima = sum(1 for a in exps if a >= 2)
    return {
        "valid": True,
        "q": q,
        "d": d,
        "K": K,
        "S": S,
        "exps": exps,
        "m_minima": m_minima,
        "min_elem": min(odd_seq),
        "max_elem": max(odd_seq),
        "x0_exact_match": True,
    }


def verify_eliahou_bound(
    n_min_int: int,
    claimed_min_S: int,
    claimed_min_K: int,
    prec: int = DEFAULT_PREC,
) -> Dict[str, Any]:
    """Verify Eliahou's (1993) lower bound for nontrivial positive 3n+1 cycles with min >= n_min_int."""
    _require_int(n_min_int, "n_min_int", min_val=1)
    _require_int(claimed_min_S, "claimed_min_S", min_val=1)
    _require_int(claimed_min_K, "claimed_min_K", min_val=1)
    set_prec(prec)
    ln2, ln3, log2_3 = exact_log2_q(3, prec)
    rhs_per_q = (arb(1) + arb(1) / (arb(3) * arb(n_min_int))).log()
    rows = certified_cf_log2_q(3, 80, prec)
    threshold_slope = rhs_per_q / ln2

    best_violators = []
    min_surviving_q = None
    min_surviving_p = None

    candidates = [(rows[1]["p_n"], rows[1]["q_n"], "conv_1")]
    for idx in range(3, len(rows), 2):
        p_prev_odd = rows[idx - 2]["p_n"]
        q_prev_odd = rows[idx - 2]["q_n"]
        p_even = rows[idx - 1]["p_n"]
        q_even = rows[idx - 1]["q_n"]
        a_odd = rows[idx]["a_n"]
        for t in range(1, a_odd + 1):
            p = p_prev_odd + t * p_even
            q = q_prev_odd + t * q_even
            tag = f"conv_{idx}" if t == a_odd else f"semiconv_{idx}_t{t}"
            candidates.append((p, q, tag))
        if rows[idx]["q_n"] > claimed_min_K * 10:
            break

    for p, q, tag in candidates:
        slope = arb(p) / arb(q) - log2_3
        if not (slope > arb(0)):
            raise RuntimeError(f"Upper candidate {p}/{q} ({tag}) not strictly > log_2(3)")
        if slope > threshold_slope:
            continue
        elif slope < threshold_slope:
            if min_surviving_q is None:
                min_surviving_q = q
                min_surviving_p = p
            if q < claimed_min_K or p < claimed_min_S:
                best_violators.append({"p": p, "q": q, "tag": tag})
        else:
            raise RuntimeError(f"Ball overlap at {p}/{q}; increase arb precision")

    ok = (
        len(best_violators) == 0
        and min_surviving_q is not None
        and min_surviving_q >= claimed_min_K
        and min_surviving_p >= claimed_min_S
    )
    return {
        "valid": ok,
        "n_min": n_min_int,
        "claimed_min_K": claimed_min_K,
        "claimed_min_S": claimed_min_S,
        "certified_min_K": min_surviving_q,
        "certified_min_S": min_surviving_p,
        "violators": best_violators,
    }


def verify_steiner_m1(prec: int = DEFAULT_PREC) -> Dict[str, Any]:
    """
    Independently verify Steiner's (1977) theorem: no nontrivial positive 1-cycle (m=1) exists.
    Checks ALL k from 1 to 5000 via exact integer arithmetic and certifies the tail k >= 5001
    via Laurent (2008, Cor. 2, Table 1, p. 328) with valid rational height parameters
    a_1 = max(1, ln 2) = 1, a_2 = ln 3 > 1, m = 10, C = 25.2, and b' = S/ln 3 + k/1 < 3k
    (since S < 2k):
      25.2 * max(10, ln(3k) + 0.38)^2 * 1 * ln 3 < (k - 1) * ln 2.
    """
    set_prec(prec)
    ln2, ln3, log2_3 = exact_log2_q(3, prec)
    solutions = []
    for k in range(1, 5001):
        S_est = int((arb(k) * log2_3).ceil().unique_fmpz())
        l = S_est - k
        p2S = 1 << S_est
        p3k = 3 ** k
        _require(p2S > p3k and (p2S >> 1) < p3k, f"Exact bracket failed at k={k}")
        denom = p2S - p3k
        num = (1 << l) - 1
        if denom <= num and num % denom == 0:
            c = num // denom
            t0 = c * (1 << k) - 1
            solutions.append({"k": k, "l": l, "c": c, "t0": t0})

    # Corrected Laurent (2008, Cor. 2) tail for k >= 5001 using a_1 = 1 >= ln 2, a_2 = ln 3 > 1.
    _require(bool(arb(2) / ln3 + arb(1) < arb(3)), "Laurent height parameter bound 2/ln(3) + 1 < 3 failed")
    k0 = 5001
    h_prime = (arb(3 * k0).log() + arb("0.38")).max(arb(10))
    laurent_exp = arb("25.2") * h_prime * h_prime * arb(1) * ln3
    steiner_exp = arb(k0 - 1) * ln2
    tail_certified = bool(laurent_exp < steiner_exp)
    deriv_ok = bool(arb("50.4") * h_prime * ln3 / arb(k0) < ln2)

    only_trivial = solutions == [{"k": 1, "l": 1, "c": 1, "t0": 1}]
    return {
        "valid": bool(only_trivial and tail_certified and deriv_ok),
        "solutions_up_to_5000": solutions,
        "laurent_exp_at_5001": float(laurent_exp.upper()),
        "steiner_exp_at_5001": float(steiner_exp.lower()),
        "tail_certified": tail_certified and deriv_ok,
    }


def verify_simons_m2(prec: int = DEFAULT_PREC) -> Dict[str, Any]:
    """
    Independently verify Simons's (2005) theorem: no nontrivial positive 2-cycle (m=2) exists.
    Certifies the tail K >= 20000 via Laurent (2008, Cor. 2, Table 1, p. 328) with valid
    rational height parameters a_1 = 1, a_2 = ln 3, m = 10, C = 25.2, b' = S/ln 3 + K < 3K:
      25.2 * max(10, ln(3K) + 0.38)^2 * 1 * ln 3 < (K / log2(6)) * ln 2 - ln 4,
    and exhausts all surviving (K, S) pairs for 2 <= K <= 20000 in exact integer arithmetic.
    """
    set_prec(prec)
    ln2, ln3, log2_3 = exact_log2_q(3, prec)
    log2_6 = arb(6).log() / ln2  # 1 + log_2(3)

    _require(bool(arb(2) / ln3 + arb(1) < arb(3)), "Laurent height parameter bound 2/ln(3) + 1 < 3 failed")
    K_tail = 20000
    h_prime = (arb(3 * K_tail).log() + arb("0.38")).max(arb(10))
    lhs_laurent = arb("25.2") * h_prime * h_prime * arb(1) * ln3
    rhs_m2 = (arb(K_tail) / log2_6) * ln2 - arb(4).log()
    deriv_ok = bool(arb("50.4") * h_prime * ln3 / arb(K_tail) < ln2 / log2_6)
    tail_ok = bool(lhs_laurent < rhs_m2 and deriv_ok)

    surviving_KS = []
    for K in range(2, K_tail + 1):
        S_min = int((arb(K) * log2_3).ceil().unique_fmpz())
        t0_lb = arb(3).max(arb(2) ** (arb(K) / log2_6) - arb(1))
        lam_ub = arb(2) / t0_lb
        S = S_min
        while True:
            lam = arb(S) * ln2 - arb(K) * ln3
            if lam > lam_ub:
                break
            surviving_KS.append((K, S))
            S += 1

    nontrivial_found = []
    for K, S in surviving_KS:
        L = S - K
        if L < 2:
            continue
        denom = (1 << S) - (3 ** K)
        if denom <= 0:
            continue
        for k0 in range(1, K):
            k1 = K - k0
            term1 = (3 ** k1) * ((3 ** k0) - (1 << k0))
            diff1 = (3 ** k1) - (1 << k1)
            for l0 in range(1, L):
                num = term1 + (1 << (k0 + l0)) * diff1
                if num % denom == 0:
                    t0 = num // denom
                    if t0 >= 1 and t0 % 2 == 1 and ((t0 + 1) % (1 << k0) == 0):
                        s0 = ((t0 + 1) // (1 << k0)) * (3 ** k0) - 1
                        if s0 % (1 << l0) == 0:
                            t1 = s0 // (1 << l0)
                            if t1 > t0 and t1 % 2 == 1 and ((t1 + 1) % (1 << k1) == 0):
                                nontrivial_found.append({"K": K, "S": S, "k0": k0, "l0": l0, "t0": t0, "t1": t1})

    return {
        "valid": bool(tail_ok and len(nontrivial_found) == 0),
        "K_tail": K_tail,
        "laurent_exp_at_20000": float(lhs_laurent.upper()),
        "simons_exp_at_20000": float(rhs_m2.lower()),
        "tail_ok": tail_ok,
        "num_surviving_KS": len(surviving_KS),
        "max_surviving_K": max((k for k, _ in surviving_KS), default=0),
        "nontrivial_2cycles_found": nontrivial_found,
    }


def verify_parity_tree_completeness(S: int, K: int, pruned_prefixes: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Verify completeness and soundness of a parity-vector elimination tree for (K, S)."""
    _require_int(S, "S", min_val=1)
    _require_int(K, "K", min_val=1, max_val=S)
    _require(type(pruned_prefixes) is list, "pruned_prefixes must be a list")
    total_compositions = math.comb(S - 1, K - 1)
    seen_prefixes = set()
    covered = 0
    errors = []

    sorted_nodes = sorted(pruned_prefixes, key=lambda x: len(x["prefix"]))
    for node in sorted_nodes:
        _require(type(node) is dict, "pruned prefix node must be a dict")
        raw_pref = node["prefix"]
        _require(type(raw_pref) is list, "node.prefix must be a list")
        for elem in raw_pref:
            _require_int(elem, "node.prefix element")
        pref = tuple(raw_pref)
        for r in range(1, len(pref)):
            if pref[:r] in seen_prefixes:
                errors.append(f"Overlapping prefix {pref} subsumed by {pref[:r]}")
        if pref in seen_prefixes:
            errors.append(f"Duplicate prefix {pref}")
        seen_prefixes.add(pref)

        r = len(pref)
        s_used = sum(pref)
        if r > K or s_used > S or any(a < 1 for a in pref):
            errors.append(f"Invalid prefix {pref} for (K={K}, S={S})")
            continue
        rem_k = K - r
        rem_s = S - s_used
        if rem_k == 0:
            if rem_s != 0:
                errors.append(f"Full-length prefix {pref} has sum {s_used} != {S}")
                continue
            weight = 1
            A = 0
            C_val = 0
            for j, a in enumerate(pref):
                C_val += (3 ** (K - 1 - j)) * (2 ** A)
                A += a
            D = (1 << S) - (3 ** K)
            if D > 0 and C_val % D == 0:
                n0 = C_val // D
                if n0 > 1 and n0 % 2 == 1:
                    errors.append(f"SOUNDNESS VIOLATION: full leaf {pref} yields nontrivial cycle n0={n0}")
        else:
            if rem_s < rem_k:
                continue
            weight = math.comb(rem_s - 1, rem_k - 1)
            reason = node.get("reason", "")
            if reason == "2adic_impossible":
                A = 0
                C_pref = 0
                for j, a in enumerate(pref):
                    C_pref += (3 ** (K - 1 - j)) * (1 << A)
                    A += a
                mod = 1 << s_used
                D_mod = ((1 << S) - (3 ** K)) % mod
                inv_D = pow(D_mod, -1, mod)
                n0_mod = (C_pref * inv_D) % mod
                cur = n0_mod
                actual_ok = (cur % 2 == 1)
                rem_bits = s_used
                if actual_ok:
                    for a in pref:
                        val = 3 * cur + 1
                        if a > rem_bits:
                            break
                        if val % (1 << a) != 0:
                            actual_ok = False
                            break
                        if a < rem_bits and (val // (1 << a)) % 2 == 0:
                            actual_ok = False
                            break
                        cur = (val // (1 << a)) % (1 << (rem_bits - a))
                        rem_bits -= a
                if actual_ok:
                    errors.append(f"SOUNDNESS VIOLATION: prefix {pref} valid mod 2^{s_used} at n0={n0_mod}")
            elif reason == "exact_divisibility_mod_p":
                p_mod = _require_int(node["prime"], "node.prime", min_val=2)
                D = (1 << S) - (3 ** K)
                if D % p_mod != 0:
                    errors.append(f"Invalid prime {p_mod}: does not divide 2^{S}-3^{K}")
            elif reason == "n_min_ub_contradiction":
                n_min_req = _require_int(node["n_min_req"], "node.n_min_req", min_val=1)
                comp = list(pref) + [rem_s - rem_k + 1] + [1] * (rem_k - 1)
                A = 0
                C_max = 0
                for j, a in enumerate(comp):
                    C_max += (3 ** (K - 1 - j)) * (2 ** A)
                    A += a
                D = (1 << S) - (3 ** K)
                if D <= 0 or C_max >= n_min_req * D:
                    errors.append(f"SOUNDNESS VIOLATION: prefix {pref} has C_max/D >= {n_min_req}")
            else:
                errors.append(f"Unrecognized pruning reason '{reason}' at prefix {pref}")

        covered += weight

    if covered != total_compositions:
        errors.append(f"INCOMPLETE TREE: covered {covered} of {total_compositions} compositions")

    return {
        "valid": len(errors) == 0,
        "S": S,
        "K": K,
        "total_compositions": total_compositions,
        "covered": covered,
        "errors": errors,
    }


def verify_claimed_m_cycle_bound_against_witnesses(
    q: int,
    d: int,
    claimed_max_m: int,
    n_min: int,
    witnesses: List[List[int]],
) -> Dict[str, Any]:
    """Check that no explicit cycle witness contradicts the claimed bound."""
    _require_int(q, "q", min_val=3)
    _require_int(d, "d")
    _require_int(claimed_max_m, "claimed_max_m", min_val=0)
    _require_int(n_min, "n_min", min_val=1)
    contradictions = []
    for seq in witnesses:
        res = verify_explicit_cycle(q, d, seq)
        if not res["valid"]:
            continue
        if res["min_elem"] >= n_min and res["m_minima"] <= claimed_max_m:
            contradictions.append(res)
    return {
        "valid": len(contradictions) == 0,
        "q": q,
        "d": d,
        "claimed_max_m": claimed_max_m,
        "n_min": n_min,
        "contradictions": contradictions,
    }


def verify_float64_log2_3_audit(
    claimed_K: int,
    claimed_S: int,
    claimed_lam_f64: float,
    prec: int = DEFAULT_PREC,
) -> Dict[str, Any]:
    """Reject float64 catastrophic cancellation errors on Lambda = S*ln(2) - K*ln(3)."""
    _require_int(claimed_K, "claimed_K", min_val=1)
    _require_int(claimed_S, "claimed_S", min_val=1)
    _require(
        type(claimed_lam_f64) in (int, float),
        f"claimed_lam_f64: expected int or float, got {type(claimed_lam_f64).__name__}",
    )
    _require(math.isfinite(float(claimed_lam_f64)), "claimed_lam_f64 must be finite")
    set_prec(prec)
    ln2, ln3, _ = exact_log2_q(3, prec)
    true_lam = arb(claimed_S) * ln2 - arb(claimed_K) * ln3
    if not (true_lam > arb(0)):
        return {"valid": False, "reason": "True Lambda <= 0 (sign error or invalid pair)"}
    err = abs(arb(claimed_lam_f64) - true_lam) / true_lam
    if not (err < arb("1e-6")):
        return {
            "valid": False,
            "reason": (
                f"Catastrophic float64 error: claimed={claimed_lam_f64}, "
                f"true={true_lam.str(12)}, rel_err={float(err.upper()):.3e}"
            ),
        }
    return {"valid": True, "true_lam": true_lam.str(15)}


def _expect_rejected(fn: Any, label: str) -> None:
    try:
        fn()
    except ValueError:
        return
    raise ValueError(f"Self-test negative control NOT rejected: {label}")


def _run_integrity_unit_selftests() -> None:
    """Exercise strict raw-byte, JSON, ORCID, .zenodo.json, PNG, walk, and dir_fd negative controls."""
    # Pre-validate clean baselines first.
    clean_meta = copy.deepcopy(EXPECTED_ZENODO)
    validate_zenodo_metadata(clean_meta)
    validate_orcid("0009-0002-3379-4540")
    clean_json = dump_strict_json(clean_meta) + "\n"
    _require(parse_strict_json(clean_json, "clean") == clean_meta, "JSON round-trip mismatch")

    # Raw-byte text controls
    for bad_raw, desc in [
        (b"\xef\xbb\xbf{}\n", "UTF-8 BOM"),
        (b"{}\r\n", "CRLF"),
        (b"{}\x00\n", "NUL byte"),
        (b"{}", "missing trailing LF"),
        (b"{\"a\":\"\x0b\"}\n", "VT"),
        (b"{\"a\":\"\x0c\"}\n", "FF"),
        (b"{\"a\":\"\x1c\"}\n", "FS"),
        (b"{\"a\":\"\x1d\"}\n", "GS"),
        (b"{\"a\":\"\x1e\"}\n", "RS"),
        ("{\"a\":\"\x85\"}\n".encode("utf-8"), "NEL"),
        ("{\"a\":\"\u2028\"}\n".encode("utf-8"), "LS"),
        ("{\"a\":\"\u2029\"}\n".encode("utf-8"), "PS"),
    ]:
        _expect_rejected(lambda b=bad_raw: decode_strict_utf8_lf(b, desc), desc)

    # Strict JSON controls
    for bad_js, desc in [
        ('{"a": 1, "a": 2}', "duplicate key"),
        ('{"a": NaN}', "NaN"),
        ('{"a": Infinity}', "Infinity"),
        ('{"a": -Infinity}', "-Infinity"),
        ('{"a": -0}', "negative zero int"),
        ('{"a": -0.0}', "negative zero float"),
        ('{"a": 1e400}', "float overflow"),
        ('{"a": 1e-400}', "float underflow"),
        ('{"a": "\\u0000"}', "escaped NUL"),
        ('{"a": "\\uD800"}', "escaped surrogate"),
    ]:
        _expect_rejected(lambda s=bad_js: parse_strict_json(s, desc), desc)

    # ORCID & .zenodo.json controls (using deepcopy of pre-validated baseline)
    for bad_orcid in [
        "0009-0002-3379-4541",
        "0009-0002-3379-454X",
        "0009-0002-3379-4540\n",
        "\u0660009-0002-3379-4540",
        "0009000233794540",
    ]:
        _expect_rejected(lambda o=bad_orcid: validate_orcid(o), f"ORCID {bad_orcid!r}")

    mut_ver = copy.deepcopy(clean_meta)
    mut_ver["version"] = "v1.0.0"
    _expect_rejected(lambda: validate_zenodo_metadata(mut_ver), "zenodo version v1.0.0")

    mut_extra = copy.deepcopy(clean_meta)
    mut_extra["extra"] = 1
    _expect_rejected(lambda: validate_zenodo_metadata(mut_extra), "zenodo extra key")

    # Non-bool int check
    _expect_rejected(lambda: _require_int(True, "bool_as_int"), "bool accepted as int")

    # PNG structure controls
    def _make_png(ihdr: bytes, idat_raw: bytes, *, trailing: bytes = b"", bad_crc: bool = False) -> bytes:
        def _chunk(ctype: bytes, data: bytes, flip: bool = False) -> bytes:
            crc = zlib.crc32(ctype + data) & 0xFFFFFFFF
            if flip:
                crc ^= 1
            return struct.pack(">I4s", len(data), ctype) + data + struct.pack(">I", crc)

        return (
            b"\x89PNG\r\n\x1a\n"
            + _chunk(b"IHDR", ihdr)
            + _chunk(b"IDAT", idat_raw, flip=bad_crc)
            + _chunk(b"IEND", b"")
            + trailing
        )

    valid_ihdr = struct.pack(">IIBBBBB", 1, 1, 8, 2, 0, 0, 0)
    valid_idat = zlib.compress(b"\x00\xff\xff\xff")
    good_png = _make_png(valid_ihdr, valid_idat)
    validate_png_bytes(good_png, "selftest_good.png")

    _expect_rejected(lambda: validate_png_bytes(b"NOTAPNG" + good_png[7:], "bad_magic"), "PNG magic")
    _expect_rejected(lambda: validate_png_bytes(_make_png(valid_ihdr, valid_idat, bad_crc=True), "bad_crc"), "PNG CRC")
    _expect_rejected(lambda: validate_png_bytes(_make_png(valid_ihdr, valid_idat, trailing=b"\x00"), "trailing"), "PNG trailing")
    _expect_rejected(lambda: validate_png_bytes(_make_png(valid_ihdr, zlib.compress(b"\x05\xff\xff\xff")), "bad_filter"), "PNG filter")
    _expect_rejected(lambda: validate_png_bytes(_make_png(valid_ihdr, b"corrupt_zlib"), "bad_zlib"), "PNG zlib")
    _expect_rejected(lambda: validate_png_bytes(good_png, "oversized", max_bytes=len(good_png) - 1), "PNG max_bytes")

    # Output dir_fd safety controls in isolated temp dir
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        out_dir = td_path / "out"
        out_dir.mkdir()
        victim = td_path / "victim.txt"
        victim.write_bytes(b"protected\n")

        # Symlink target (live & dangling), directory target, FIFO target, protected hardlink
        live_link = out_dir / "live.png"
        live_link.symlink_to(victim)
        dangling_link = out_dir / "dangling.png"
        dangling_link.symlink_to(td_path / "does_not_exist.png")
        sub_dir = out_dir / "as_dir.png"
        sub_dir.mkdir()
        fifo_path = out_dir / "as_fifo.png"
        os.mkfifo(fifo_path)
        hard_path = out_dir / "as_hardlink.png"
        os.link(victim, hard_path)
        link_parent = td_path / "sym_parent"
        link_parent.symlink_to(out_dir)

        _expect_rejected(lambda: open_bound_output_dir(link_parent, "sym_parent"), "symlink output dir")
        _expect_rejected(lambda: open_bound_output_dir(link_parent / "sub", "sym_ancestor"), "symlink parent dir")

        dir_fd, dev_ino, abs_out = open_bound_output_dir(out_dir, "clean_out")
        try:
            for bad_name in ("live.png", "dangling.png", "as_dir.png", "as_fifo.png", "as_hardlink.png"):
                _expect_rejected(
                    lambda n=bad_name: validate_output_target_in_dirfd(dir_fd, abs_out, n, [victim], bad_name),
                    f"unsafe target {bad_name}",
                )
            atomic_publish_files_in_dirfd(dir_fd, dev_ino, abs_out, {"ok.png": good_png}, [victim], "ok_publish")
            _require((out_dir / "ok.png").read_bytes() == good_png, "atomic publish content mismatch")
        finally:
            os.close(dir_fd)


def run_self_test(repo_root: Optional[Path] = None) -> int:
    print("=" * 72)
    print("PATCHED RIGOROUS VERIFIER SELF-TEST (POSITIVE & HOSTILE CONTROLS)")
    print("=" * 72)
    all_ok = True

    print("\n[POSITIVE CONTROLS]")
    pc1 = verify_eliahou_bound(2 ** 40, 17087915, 10781274)
    print(
        f"PC-1 Eliahou (1993, n_min=2^40): {'PASS' if pc1['valid'] else 'FAIL'} "
        f"(certified K>={pc1['certified_min_K']}, S>={pc1['certified_min_S']})"
    )
    all_ok &= pc1["valid"]

    pc2 = verify_steiner_m1()
    print(
        f"PC-2 Steiner (1977, m=1, corrected Laurent a1=1): {'PASS' if pc2['valid'] else 'FAIL'} "
        f"(at k=5001: {pc2['laurent_exp_at_5001']:.3f} < {pc2['steiner_exp_at_5001']:.3f})"
    )
    all_ok &= pc2["valid"]

    pc3 = verify_simons_m2()
    print(
        f"PC-3 Simons (2005, m=2, corrected Laurent a1=1): {'PASS' if pc3['valid'] else 'FAIL'} "
        f"(at K=20000: {pc3['laurent_exp_at_20000']:.3f} < {pc3['simons_exp_at_20000']:.3f}, "
        f"checked {pc3['num_surviving_KS']} surviving pairs)"
    )
    all_ok &= pc3["valid"]

    witness_tests = [
        ("3n+1 trivial {1}", 3, 1, [1], 1, 1, 2),
        ("3n-1 cycle {1}", 3, -1, [1], 1, 1, 1),
        ("3n-1 cycle {5,7}", 3, -1, [5, 7], 2, 1, 3),
        ("3n-1 cycle {17,...}", 3, -1, [17, 25, 37, 55, 41, 61, 91], 7, 2, 11),
        ("5n+1 cycle {13,33,83}", 5, 1, [13, 33, 83], 3, 1, 7),
        ("5n+1 cycle {17,43,27}", 5, 1, [17, 43, 27], 3, 2, 7),
    ]
    pc4_ok = True
    for label, q, d, seq, exp_K, exp_m, exp_S in witness_tests:
        r = verify_explicit_cycle(q, d, copy.deepcopy(seq))
        ok = r["valid"] and r["K"] == exp_K and r["S"] == exp_S
        pc4_ok &= ok
        print(f"  PC-4 {label}: {'PASS' if ok else 'FAIL'} (K={r.get('K')}, S={r.get('S')}, m={r.get('m_minima')})")
    all_ok &= pc4_ok

    valid_tree = [
        {"prefix": [1, 1, 3], "reason": "leaf"},
        {"prefix": [1, 2, 2], "reason": "leaf"},
        {"prefix": [1, 3, 1], "reason": "leaf"},
        {"prefix": [2, 1, 2], "reason": "leaf"},
        {"prefix": [2, 2, 1], "reason": "leaf"},
        {"prefix": [3, 1, 1], "reason": "leaf"},
    ]
    pc5 = verify_parity_tree_completeness(5, 3, copy.deepcopy(valid_tree))
    print(
        f"PC-5 Complete parity tree (K=3, S=5): {'PASS' if pc5['valid'] else 'FAIL'} "
        f"(covered {pc5['covered']}/{pc5['total_compositions']})"
    )
    all_ok &= pc5["valid"]

    print("\n[HOSTILE NEGATIVE CONTROLS -- MUST ALL BE REJECTED]")
    q23, p23 = 137528045312, 217976794617
    f64_lam = p23 * math.log(2.0) - q23 * math.log(3.0)
    nc1 = verify_float64_log2_3_audit(q23, p23, f64_lam)
    nc1_rejected = not nc1["valid"]
    print(f"NC-1 Float64 cancellation cheat at q_23: {'REJECTED (PASS)' if nc1_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc1_rejected

    dropped_tree = [node for node in copy.deepcopy(valid_tree) if node["prefix"] != [2, 2, 1]]
    nc2 = verify_parity_tree_completeness(5, 3, dropped_tree)
    nc2_rejected = not nc2["valid"]
    print(f"NC-2 Dropped parity-vector branch (5/6 leaves): {'REJECTED (PASS)' if nc2_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc2_rejected

    nc3 = verify_claimed_m_cycle_bound_against_witnesses(
        q=3,
        d=-1,
        claimed_max_m=2,
        n_min=10,
        witnesses=[[1], [5, 7], [17, 25, 37, 55, 41, 61, 91]],
    )
    nc3_rejected = not nc3["valid"]
    print(f"NC-3 Overclaimed 3n-1 bound vs -17 cycle: {'REJECTED (PASS)' if nc3_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc3_rejected

    nc4 = verify_eliahou_bound(2 ** 71, 217976794617, 137528045312)
    nc4_rejected = not nc4["valid"]
    print(f"NC-4 Overclaimed Eliahou bound at 2^71: {'REJECTED (PASS)' if nc4_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc4_rejected

    _require(all_ok, "One or more mathematical controls failed")

    print("\n[INTEGRITY & PARSER HARDENING SELF-TESTS]")
    _run_integrity_unit_selftests()
    print("[PASS] Strict raw-byte, hooked JSON, ORCID, .zenodo.json, PNG, and dir_fd controls passed")

    target_repo = repo_root if repo_root is not None else REPO_ROOT_DEFAULT
    RepoSession(target_repo).verify_release_integrity()
    print("[PASS] Release inventory, .zenodo.json, SHA256SUMS, and pinned immutable digests verified")

    print("\n" + "=" * 72)
    print("OVERALL SELF-TEST VERDICT: PASS")
    print("=" * 72)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Patched Rigorous Collatz Cycle Verifier")
    parser.add_argument(
        "positional_repo_root",
        nargs="?",
        type=Path,
        default=None,
        help="Optional repository root path",
    )
    parser.add_argument("--repo-root", type=Path, default=None, help="Repository root path")
    parser.add_argument(
        "--selftest",
        "--self-test",
        dest="selftest",
        action="store_true",
        help="Run positive, hostile, and integrity self-tests",
    )
    parser.add_argument("--verify-eliahou", nargs=3, type=int, metavar=("N_MIN_POW2", "MIN_S", "MIN_K"))
    parser.add_argument("--prec", type=int, default=DEFAULT_PREC)
    args = parser.parse_args()

    repo_root = resolve_cli_repo_root(args.positional_repo_root, args.repo_root, REPO_ROOT_DEFAULT)

    if args.verify_eliahou:
        pow2, min_s, min_k = args.verify_eliahou
        _require_int(pow2, "N_MIN_POW2", min_val=1, max_val=4096)
        res = verify_eliahou_bound(1 << pow2, min_s, min_k, args.prec)
        print(dump_strict_json(res, indent=2))
        return 0 if res["valid"] else 1

    return run_self_test(repo_root)


if __name__ == "__main__":
    sys.exit(main())
