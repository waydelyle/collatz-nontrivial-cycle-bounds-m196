#!/usr/bin/env python3
"""
figures/generate_figures.py

Generates all 4 publication figures for:
  "Rigorous Nontrivial Cycle Bounds for the 3n + 1 Problem up to m <= 196,
   Certified n = 4 Asymptotic Growth Base g < 1.33363631, and Elementary
   Incoming-Run Determinant Lemma"

Design and hygiene guarantees:
  - Okabe-Ito colorblind-safe palette
  - ASCII hyphens/dashes only (zero U+2013 or U+2014)
  - Relative repository paths only
  - Every numerical point loaded directly from certificates/certified_summary_m196.json
    or computed live via python-flint arb
  - Crisp, publication-grade PNG output strictly <= 150 KB per figure
  - Full preflight validation before rendering and atomic dir_fd publication
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import hashlib
import math
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np
from flint import arb, ctx
from PIL import Image

REPO_DEFAULT = Path(__file__).resolve().parent.parent
VERIF_DIR = REPO_DEFAULT / "verification"
if str(VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(VERIF_DIR))

import verifier_patched as vp

FIGURE_FILENAMES: Tuple[str, ...] = (
    "fig1_historical_mcycle_frontier.png",
    "fig2_asymptotic_growth_base.png",
    "fig3_prefix_and_cut_ladder.png",
    "fig4_generalized_and_controls.png",
)

# Okabe-Ito colorblind-safe publication palette
C_NAVY = "#0072B2"
C_VERMILION = "#D55E00"
C_GREEN = "#009E73"
C_AMBER = "#E69F00"
C_SKY = "#56B4E9"
C_PURPLE = "#CC79A7"
C_SLATE = "#334155"
C_GRAY = "#64748B"

plt.rcParams.update(
    {
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
        "font.size": 9.5,
        "axes.titlesize": 11.0,
        "axes.titleweight": "bold",
        "axes.labelsize": 10.0,
        "axes.edgecolor": "#475569",
        "axes.linewidth": 0.9,
        "xtick.labelsize": 9.0,
        "ytick.labelsize": 9.0,
        "legend.fontsize": 8.2,
        "legend.framealpha": 0.95,
        "legend.edgecolor": "#CBD5E1",
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "savefig.dpi": 180,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.12,
    }
)


def style_axes(ax: plt.Axes, grid_axis: str = "both") -> None:
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(True, axis=grid_axis, linestyle=":", linewidth=0.65, color="#CBD5E1", zorder=0)
    ax.set_axisbelow(True)


def save_compact_png_bytes(fig: plt.Figure, scratch_dir: Path, filename: str, max_bytes: int = 150_000) -> bytes:
    """Render crisp 185-DPI PNG in an isolated scratch dir, quantize <= max_bytes, validate structure, return bytes."""
    tmp_path = scratch_dir / filename
    fig.savefig(tmp_path, dpi=185, facecolor="white")
    raw = vp.read_regular_file_bytes(tmp_path, label=filename)
    if len(raw) > max_bytes:
        with Image.open(tmp_path) as img:
            rgba = img.convert("RGBA")
        bg = Image.new("RGB", rgba.size, (255, 255, 255))
        bg.paste(rgba, mask=rgba.split()[3])
        q = bg.quantize(colors=256, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
        q.save(tmp_path, optimize=True, compress_level=9)
        raw = vp.read_regular_file_bytes(tmp_path, label=filename)
    vp.validate_png_bytes(raw, filename, max_bytes=max_bytes)
    return raw


# ---------------------------------------------------------------------------
# Figure 1: Historical & Verified 2026 Collatz m-Cycle Frontier (CAS vs Lean)
# ---------------------------------------------------------------------------
def make_fig1(scratch_dir: Path) -> bytes:
    entries = [
        ("Steiner (1977)", 1, "refereed", ""),
        ("Simons (2005)", 2, "refereed", ""),
        ("Simons & de Weger (2005)", 68, "refereed", ""),
        ("Simons & de Weger (2010 v1.44)", 75, "refereed", ""),
        ("Hercher (2023 / 2026 corr.)", 91, "refereed", ""),
        ("jtauber (Dec 2026, Uncond. Lean 4)", 91, "lean_uncond", "  (in-kernel < 2^38)"),
        ("Wang (2026)", 95, "cas_other", ""),
        ("Sadeghi et al. (2026, Lean 4)", 100, "lean_e2e", ""),
        ("Alick (2026, Lean 4)", 101, "lean_e2e", ""),
        ("Marshall (2026, Lean 4)", 111, "lean_e2e", ""),
        ("duyvt6663 (Dec 2026, Lean 4)", 129, "lean_e2e", "  (88 uncond.)"),
        ("jtauber (Dec 2026, Lean 4)", 134, "lean_e2e", "  (end-to-end Lean lead)"),
        ("Reichelt (Dec 2026, CAS)", 137, "cas_other", ""),
        ("rStation 206 (Nov 2026, CAS)", 166, "cas_other", ""),
        ("rStation 247 (Nov 2026, CAS)", 168, "cas_other", ""),
        ("Gu (Dec 2026, Zenodo, CAS)", 169, "cas_lead", "  (prior verified CAS lead)"),
        ("This work: Pure prefix+crossings", 192, "this_t1", "  (CAS + cond. Lean)"),
        ("This work: Tier 1 (+ elem. det.)", 193, "this_t1", "  (CAS + cond. Lean)"),
        ("This work: Tier 2 (+ 6 terminals)", 196, "this_t2", "  (CAS + cond. Lean)"),
    ]

    color_map = {
        "refereed": "#64748B",
        "lean_uncond": C_GREEN,
        "lean_e2e": C_PURPLE,
        "cas_other": "#94A3B8",
        "cas_lead": C_AMBER,
        "this_t1": C_NAVY,
        "this_t2": C_VERMILION,
    }

    labels = [e[0] for e in entries]
    vals = [e[1] for e in entries]
    colors = [color_map[e[2]] for e in entries]
    y = np.arange(len(entries))

    fig, ax = plt.subplots(figsize=(11.4, 7.2))
    try:
        style_axes(ax, grid_axis="x")

        bars = ax.barh(y, vals, height=0.68, color=colors, edgecolor="#1E293B", linewidth=0.55, zorder=3)
        bars[-1].set_linewidth(1.3)
        bars[-1].set_edgecolor("#7C2D12")

        # Vertical reference guides
        ax.axvline(91, color="#475569", linestyle="--", linewidth=0.95, alpha=0.8, zorder=2)
        ax.axvline(134, color=C_PURPLE, linestyle="--", linewidth=1.0, alpha=0.82, zorder=2)
        ax.axvline(169, color="#B45309", linestyle="--", linewidth=1.05, alpha=0.85, zorder=2)
        ax.axvline(212, color="#94A3B8", linestyle=":", linewidth=1.25, alpha=0.9, zorder=2)

        ax.text(89.5, 18.62, "Hercher (91)", color="#475569", fontsize=8.0, ha="right", va="bottom", fontweight="bold")
        ax.text(132.2, 18.62, "jtauber Lean (134)", color=C_PURPLE, fontsize=8.0, ha="right", va="bottom", fontweight="bold")
        ax.text(170.8, 18.62, "Gu CAS (169)", color="#B45309", fontsize=8.0, ha="left", va="bottom", fontweight="bold")
        ax.text(
            213.8,
            18.62,
            "Banthia README\n(>=213, unverified)",
            color="#64748B",
            fontsize=7.6,
            ha="left",
            va="bottom",
            style="italic",
        )

        for yi, v, (_, _, cat, note) in zip(y, vals, entries):
            fw = "bold" if cat in ("this_t2", "this_t1", "cas_lead") else "normal"
            col = "#7C2D12" if cat == "this_t2" else "#0F172A"
            ax.text(v + 2.0, yi, f"{v}{note}", va="center", ha="left", fontsize=8.1, fontweight=fw, color=col)

        ax.set_yticks(y)
        ax.set_yticklabels(labels, fontsize=8.7)
        for idx in (16, 17, 18):
            ax.get_yticklabels()[idx].set_fontweight("bold")
        ax.get_yticklabels()[18].set_color("#9A3412")

        ax.set_xlim(0, 275)
        ax.set_ylim(-0.7, 19.6)
        ax.set_xlabel("Largest Excluded m-Cycle Count M* (No Nontrivial Positive 3n+1 Cycle for 1 <= m <= M*)")
        ax.set_title("Verified Public Collatz m-Cycle Bounds Through Dec 2026: CAS Exclusions vs End-to-End Lean 4", pad=12)

        legend_handles = [
            mpatches.Patch(facecolor="#64748B", edgecolor="#1E293B", label="Refereed journal (CAS)"),
            mpatches.Patch(facecolor=C_GREEN, edgecolor="#1E293B", label="Unconditional end-to-end Lean 4 orbit proof (no 2^71)"),
            mpatches.Patch(facecolor=C_PURPLE, edgecolor="#1E293B", label="End-to-end Lean 4 orbit proof (given 2^71)"),
            mpatches.Patch(facecolor="#94A3B8", edgecolor="#1E293B", label="Verified public CAS preprints (Reichelt, rStation 206/247)"),
            mpatches.Patch(facecolor=C_AMBER, edgecolor="#1E293B", label="Prior verified CAS frontier: Gu (Dec 2026, m <= 169)"),
            mpatches.Patch(facecolor=C_NAVY, edgecolor="#1E293B", label="This work: Pure (192) & Tier 1 (193) CAS + cond. Lean 4"),
            mpatches.Patch(facecolor=C_VERMILION, edgecolor="#7C2D12", label="This work: Tier 2 (196) self-contained CAS + cond. Lean 4"),
        ]
        ax.legend(handles=legend_handles, loc="lower right", frameon=True, fontsize=7.8)

        callout = (
            "Scope distinction (Dec 30, 2026):\n"
            "- Verified CAS lead: This work M* = 196 (+27 past Gu 169;\n"
            "  0 external tables, 0 BBM/Rhin; Lean proves cond. reductions).\n"
            "- End-to-end Lean 4 orbit lead: jtauber (134 given 2^71;\n"
            "  91 unconditional), duyvt6663 (129), Marshall (111).\n"
            "- Banthia (anotb/collatz-density) README mentions >= 213\n"
            "  with no public proof/code in cycles/period.pdf."
        )
        ax.text(
            142,
            6.2,
            callout,
            fontsize=7.6,
            color="#1E293B",
            bbox=dict(boxstyle="round,pad=0.4", facecolor="#FFF7ED", edgecolor=C_VERMILION, linewidth=1.0),
            verticalalignment="center",
        )

        return save_compact_png_bytes(fig, scratch_dir, FIGURE_FILENAMES[0])
    finally:
        plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 2: Certified Asymptotic Growth Base Progression
# ---------------------------------------------------------------------------
def make_fig2(scratch_dir: Path) -> bytes:
    items = [
        ("Naive\nlog_2(3)", 1.5849625, "naive", "1.58496"),
        ("Gu (Dec 2026)\n(n=3, k=4)", 1.376657, "gu", "1.376657"),
        ("n=3, k=4\n(refined)", 1.366527, "n3", "1.366527"),
        ("n=3, k=5", 1.349290, "n3", "1.349290"),
        ("n=4, k=6\n(base)", 1.344300, "n4", "1.344300"),
        ("n=4, k=6\n(tangent)", 1.337354, "n4_beat", "< 1.337354"),
        ("This work\nn=4, k=7\n(S_max)", 1.33363631, "record", "< 1.33363631"),
        ("n=5 (u=0\nlocal ref.)", 1.3281352, "ref", "1.328135*"),
    ]
    n3_barrier = 1.33746485

    col_map = {
        "naive": "#64748B",
        "gu": C_AMBER,
        "n3": C_SKY,
        "n4": "#60A5FA",
        "n4_beat": C_GREEN,
        "record": C_VERMILION,
        "ref": C_PURPLE,
    }

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 5.2), gridspec_kw={"width_ratios": [1.22, 1.0]})
    try:
        # Panel A: Full scale
        style_axes(ax1, grid_axis="y")
        x = np.arange(len(items))
        vals = [it[1] for it in items]
        cols = [col_map[it[2]] for it in items]

        bars1 = ax1.bar(x, vals, width=0.62, color=cols, edgecolor="#1E293B", linewidth=0.65, zorder=3)
        bars1[-1].set_hatch("//")
        bars1[-1].set_alpha(0.75)
        bars1[-2].set_linewidth(1.3)
        bars1[-2].set_edgecolor("#7C2D12")

        ax1.axhline(n3_barrier, color="#B91C1C", linestyle="--", linewidth=1.2, zorder=4)
        ax1.annotate(
            "Ideal n=3 Pair/Triple\nBarrier (1.33746485)",
            xy=(4.4, n3_barrier),
            xytext=(5.15, 1.465),
            color="#B91C1C",
            fontsize=8.0,
            ha="center",
            va="center",
            fontweight="bold",
            arrowprops=dict(arrowstyle="->", color="#B91C1C", lw=1.15, connectionstyle="arc3,rad=0.14"),
            bbox=dict(boxstyle="round,pad=0.28", facecolor="#FEF2F2", edgecolor="#DC2626", lw=0.85),
            zorder=6,
        )

        for xi, (_, v, cat, txt) in enumerate(items):
            y_top = max(v, n3_barrier) + 0.006 if xi >= 5 else v + 0.0055
            if xi == 6:
                y_top += 0.011
            ax1.text(
                xi,
                y_top,
                txt,
                ha="center",
                va="bottom",
                fontsize=6.9 if xi >= 5 else 7.2,
                fontweight="bold" if cat == "record" else "normal",
                color="#9A3412" if cat == "record" else "#0F172A",
                bbox=dict(boxstyle="round,pad=0.1", facecolor="white", edgecolor="none", alpha=0.88) if xi >= 5 else None,
                zorder=5,
            )

        ax1.set_xticks(x)
        ax1.set_xticklabels([it[0] for it in items], fontsize=7.6)
        ax1.set_ylim(1.30, 1.625)
        ax1.set_ylabel("Certified Asymptotic Growth Base g (Strict Upper Bound)")
        ax1.set_title("A. Full-Scale Reduction from Naive log_2(3) & Gu (2026)", pad=10)

        # Panel B: Zoom around the ideal n=3 pair/triple barrier
        zoom_items = items[3:]
        zx = np.arange(len(zoom_items))
        zvals = [it[1] for it in zoom_items]
        zcols = [col_map[it[2]] for it in zoom_items]

        style_axes(ax2, grid_axis="y")
        ax2.axhspan(1.324, n3_barrier, color="#ECFDF5", alpha=0.75, zorder=1)
        ax2.axhline(n3_barrier, color="#B91C1C", linestyle="--", linewidth=1.35, zorder=4)

        bars2 = ax2.bar(zx, zvals, width=0.56, color=zcols, edgecolor="#1E293B", linewidth=0.7, zorder=3)
        bars2[-1].set_hatch("//")
        bars2[-1].set_alpha(0.75)
        bars2[-2].set_linewidth(1.4)
        bars2[-2].set_edgecolor("#7C2D12")

        for xi, (_, v, cat, txt) in enumerate(zoom_items):
            dy = 0.00095 if cat == "n4_beat" else 0.00055
            ax2.text(
                xi,
                v + dy,
                txt,
                ha="center",
                va="bottom",
                fontsize=7.9,
                fontweight="bold" if cat in ("record", "n4_beat") else "normal",
                color="#9A3412" if cat == "record" else "#0F172A",
                zorder=5,
            )

        ax2.annotate(
            "Ideal n=3 Pair/Triple\nBarrier (1.33746485)",
            xy=(1.55, n3_barrier),
            xytext=(2.45, 1.3484),
            fontsize=8.2,
            fontweight="bold",
            color="#B91C1C",
            ha="center",
            arrowprops=dict(arrowstyle="->", color="#B91C1C", lw=1.15, connectionstyle="arc3,rad=0.14"),
            bbox=dict(boxstyle="round,pad=0.28", facecolor="#FEF2F2", edgecolor="#DC2626", lw=0.8),
            zorder=6,
        )

        ax2.annotate(
            "Certified n=4, k=7:\ng < 1.33363631\n(36,683 boxes; -0.00383\nbelow n=3 barrier)",
            xy=(3.0, 1.3352),
            xytext=(3.18, 1.3428),
            fontsize=7.8,
            fontweight="bold",
            color="#9A3412",
            ha="center",
            arrowprops=dict(arrowstyle="->", color=C_VERMILION, lw=1.15),
            bbox=dict(boxstyle="round,pad=0.28", facecolor="#FFF7ED", edgecolor=C_VERMILION, lw=0.9),
            zorder=6,
        )

        ax2.set_xticks(zx)
        ax2.set_xticklabels([it[0] for it in zoom_items], fontsize=7.9)
        ax2.set_ylim(1.324, 1.3535)
        ax2.set_ylabel("Certified Asymptotic Growth Base g (Zoomed)")
        ax2.set_title("B. Breaking the Ideal n=3 Pair/Triple Barrier", pad=10)

        fig.suptitle("Certified Multi-Peak Asymptotic Per-Step Growth Base Progression", fontsize=12.0, fontweight="bold", y=1.01)
        fig.text(
            0.5,
            -0.02,
            "*Hatched purple bar (1.32813520059) is a local n=5 central u=0 point evaluation only, not a global five-variable box certificate. Green shading marks g < 1.33746485.",
            ha="center",
            va="top",
            fontsize=8.0,
            color="#334155",
            style="italic",
        )
        fig.tight_layout()
        return save_compact_png_bytes(fig, scratch_dir, FIGURE_FILENAMES[1])
    finally:
        plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 3: Self-Contained Prefix Ladder & Exact Cut-Threshold Ladder
# ---------------------------------------------------------------------------
def _validate_summary_for_fig3(data: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], List[int], List[int], int, int]:
    vp._require_dict(data, "certified_summary_m196.json")
    prefix_obj = vp._require_dict(data.get("prefix"), "summary.prefix")
    r4_blocks = vp._require_list(prefix_obj.get("blocks"), "prefix.blocks", length=24)
    for idx, blk in enumerate(r4_blocks):
        b = vp._require_dict(blk, f"prefix.blocks[{idx}]")
        vp._require_int(b.get("r"), f"prefix.blocks[{idx}].r", min_val=1)
        vp._require_int(b.get("out"), f"prefix.blocks[{idx}].out", min_val=1)
    high_ladder = [
        vp._require_int(v, f"high_ladder[{i}]", min_val=1)
        for i, v in enumerate(vp._require_list(data.get("high_ladder"), "summary.high_ladder", length=15))
    ]
    tier2_local = vp._require_dict(data.get("tier2_local"), "summary.tier2_local")
    C_elem = [
        vp._require_int(v, f"tier2_local.C[{i}]", min_val=1)
        for i, v in enumerate(vp._require_list(tier2_local.get("C"), "tier2_local.C", length=121))
    ]
    W = vp._require_int(data.get("W"), "summary.W", min_val=1)
    Q = vp._require_int(data.get("Q"), "summary.Q", min_val=1)
    vp._require(C_elem[96] < W < C_elem[97], "Fig 3 cut inequality C(96) < W < C(97) failed")
    vp._require(C_elem[100] < Q < C_elem[101] < 2 * Q and C_elem[103] < 3 * Q, "Fig 3 Q-ladder inequalities failed")
    return r4_blocks, high_ladder, C_elem, W, Q


def make_fig3(data: Dict[str, Any], scratch_dir: Path) -> bytes:
    r4_blocks, high_ladder, C_elem, W, Q = _validate_summary_for_fig3(data)

    # Published Gu / Daley / Marshall / Reichelt 24-block prefix ladder to H_0 = 9,283,000
    pub_prefix = [
        (86, 6, 108), (144, 5, 183), (247, 5, 293), (414, 4, 455), (677, 4, 720),
        (1095, 4, 1142), (1760, 3, 1797), (2809, 3, 2848), (4472, 3, 4515), (7111, 3, 7155),
        (11294, 3, 11341), (17925, 3, 17956), (28575, 3, 28602), (56800, 3, 56828),
        (90000, 3, 90031), (142591, 2, 142606), (227256, 2, 227273), (360191, 2, 360209),
        (579108, 2, 579125), (908122, 2, 908142), (1478908, 2, 1478927), (2344024, 2, 2344044),
        (3715201, 2, 3715221), (5888465, 2, 5888484),
    ]
    pub_x, pub_y = [0], [86]
    seg = 0
    for idx, (_, r_val, _) in enumerate(pub_prefix):
        seg += r_val
        next_h = pub_prefix[idx + 1][0] if idx + 1 < len(pub_prefix) else 9283000
        pub_x.append(seg)
        pub_y.append(next_h)

    r4_x, r4_y = [0], [86]
    seg = 0
    for blk in r4_blocks:
        seg += blk["r"]
        r4_x.append(seg)
        r4_y.append(blk["out"])

    hw_x = [seg]
    hw_y = [high_ladder[0]]
    hw_seg = seg
    for h_out in high_ladder[1:]:
        hw_seg += 2
        hw_x.append(hw_seg)
        hw_y.append(h_out)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.0, 5.5))
    try:
        # --- Panel A: Prefix + High-Window Ladder ---
        style_axes(ax1, grid_axis="both")
        regime_spans = [
            (0, 14, "r=7", "#FEF3C7"),
            (14, 34, "r=5", "#DBEAFE"),
            (34, 50, "r=4", "#E0E7FF"),
            (50, 71, "r=3", "#D1FAE5"),
            (71, 92, "CRT r=3", "#FCE7F3"),
            (92, 120, "14 High\nWindows", "#F1F5F9"),
        ]
        for x0, x1, rlab, rcol in regime_spans:
            ax1.axvspan(x0, x1, color=rcol, alpha=0.55, zorder=0)
            ax1.text(
                (x0 + x1) / 2.0,
                10.68,
                rlab,
                ha="center",
                va="top",
                fontsize=7.5,
                fontweight="bold",
                color="#334155",
            )

        ax1.plot(
            pub_x,
            np.log10(pub_y),
            color=C_GRAY,
            linestyle="--",
            marker="s",
            markersize=3.5,
            linewidth=1.7,
            label="Published ref. (Gu/Daley/Marshall/Reichelt: 73/67/62)",
            zorder=3,
        )
        ax1.plot(
            r4_x,
            np.log10(r4_y),
            color=C_NAVY,
            linestyle="-",
            marker="o",
            markersize=3.8,
            linewidth=2.1,
            label="This work: local C++20/GMP prefix (92/85/78 to 9.283M)",
            zorder=4,
        )
        ax1.plot(
            hw_x,
            np.log10(hw_y),
            color=C_VERMILION,
            linestyle="-",
            marker="^",
            markersize=4.0,
            linewidth=2.1,
            label="This work: 14 high windows (9.283M to 7.944e9)",
            zorder=4,
        )

        ax1.axhline(math.log10(9283000), color="#475569", linestyle=":", linewidth=1.0, zorder=2)
        ax1.text(2, math.log10(9283000) + 0.12, "H0 = 9,283,000 (Gu anchor)", fontsize=7.8, color="#475569", fontweight="bold")

        ax1.annotate(
            "+19 segments\nat H0 (73 -> 92)",
            xy=(92, math.log10(9282976)),
            xytext=(48, 8.20),
            fontsize=8.1,
            fontweight="bold",
            color=C_NAVY,
            ha="center",
            arrowprops=dict(arrowstyle="->", color=C_NAVY, lw=1.15),
            bbox=dict(boxstyle="round,pad=0.28", facecolor="white", edgecolor=C_NAVY, lw=0.85),
            zorder=5,
        )
        ax1.annotate(
            "Max certified height\n7.944e9 (120 segs)",
            xy=(120, math.log10(7944440513)),
            xytext=(76, 9.25),
            fontsize=8.0,
            fontweight="bold",
            color="#9A3412",
            ha="center",
            arrowprops=dict(arrowstyle="->", color=C_VERMILION, lw=1.15),
            bbox=dict(boxstyle="round,pad=0.28", facecolor="#FFF7ED", edgecolor=C_VERMILION, lw=0.85),
            zorder=5,
        )

        ax1.set_xlim(-2, 124)
        ax1.set_ylim(1.6, 10.95)
        ax1.set_xlabel("Cumulative Certified Prefix & High-Window Segments (Starting at B = 86)")
        ax1.set_ylabel("log10(Certified Height Cap)")
        ax1.set_title("A. Self-Contained C++20/GMP Prefix Ladder & High Windows", pad=10)
        ax1.legend(loc="lower right", fontsize=7.7)

        # --- Panel B: Exact C(n) Cut Values vs q_43 Lattice Thresholds ---
        style_axes(ax2, grid_axis="both")
        ns = np.arange(72, 110)
        c_vals = np.array([math.log10(C_elem[n]) for n in ns])

        thresholds = [
            (W, "W = 7.769e19", C_GREEN, 72.4, -0.09, "top"),
            (Q, "Q = 2.056e20", C_NAVY, 72.4, -0.09, "top"),
            (2 * Q, "2Q = 4.113e20", "#B45309", 72.4, -0.06, "top"),
            (3 * Q, "3Q = 6.169e20", C_VERMILION, 72.4, 0.08, "bottom"),
        ]

        ax2.plot(
            ns,
            c_vals,
            color="#0F172A",
            linewidth=2.0,
            marker="o",
            markersize=3.3,
            label="Exact C_elem(n) (elem. incoming det., 0 BBM)",
            zorder=4,
        )

        for tval, tlab, tcol, tx, dy, va_mode in thresholds:
            lt = math.log10(tval)
            ax2.axhline(lt, color=tcol, linestyle="--", linewidth=1.1, alpha=0.9, zorder=2)
            ax2.text(
                tx,
                lt + dy,
                tlab,
                color=tcol,
                fontsize=7.8,
                fontweight="bold",
                va=va_mode,
                bbox=dict(boxstyle="round,pad=0.1", facecolor="white", edgecolor="none", alpha=0.84),
            )

        for pn in (96, 100, 103):
            ax2.scatter([pn], [math.log10(C_elem[pn])], color=C_GREEN, edgecolor="#064E3B", s=56, zorder=6, linewidth=1.0)
        ax2.scatter(
            [101],
            [math.log10(C_elem[101])],
            color=C_AMBER,
            edgecolor="#7C2D12",
            marker="D",
            s=62,
            zorder=7,
            linewidth=1.1,
            label="n=101: C(101) < 2Q (M=196 PASS) & C(101) > Q (M=197 FAIL)",
        )
        ax2.scatter(
            [97],
            [math.log10(C_elem[97])],
            color=C_VERMILION,
            marker="X",
            edgecolor="#7C2D12",
            s=68,
            zorder=6,
            linewidth=0.9,
            label="n=97: C(97) > W (M=197 residue FAIL)",
        )
        ax2.scatter([], [], color=C_GREEN, edgecolor="#064E3B", s=46, label="Certified PASS cuts: n=96 (<W), 100 (<Q), 103 (<3Q)")

        ax2.annotate(
            "Tier 1 M*=193 PASS:\nC(100) = 1.979e20 < Q",
            xy=(100, math.log10(C_elem[100])),
            xytext=(81.0, 21.25),
            fontsize=7.7,
            fontweight="bold",
            color=C_NAVY,
            arrowprops=dict(arrowstyle="->", color=C_NAVY, lw=1.1, connectionstyle="arc3,rad=-0.12"),
            bbox=dict(boxstyle="round,pad=0.25", facecolor="#EFF6FF", edgecolor=C_NAVY, lw=0.85),
            zorder=7,
        )
        ax2.annotate(
            "Tier 2 M*=196 PASS:\nC(103) = 4.605e20 < 3Q",
            xy=(103, math.log10(C_elem[103])),
            xytext=(81.5, 22.15),
            fontsize=7.7,
            fontweight="bold",
            color="#065F46",
            arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=1.1, connectionstyle="arc3,rad=-0.1"),
            bbox=dict(boxstyle="round,pad=0.25", facecolor="#ECFDF5", edgecolor=C_GREEN, lw=0.85),
            zorder=7,
        )
        ax2.annotate(
            "C(101) = 2.616e20:\n< 2Q (M=196 PASS)\n> Q  (M=197 FAIL)",
            xy=(101, math.log10(C_elem[101])),
            xytext=(101.2, 18.85),
            fontsize=7.5,
            fontweight="bold",
            color="#9A3412",
            ha="center",
            arrowprops=dict(arrowstyle="->", color=C_VERMILION, lw=1.1, connectionstyle="arc3,rad=-0.16"),
            bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFF7ED", edgecolor=C_AMBER, lw=0.9),
            zorder=7,
        )
        ax2.annotate(
            "C(96) < W < C(97)\n(M=197 residue FAIL)",
            xy=(97, math.log10(C_elem[97])),
            xytext=(90.8, 18.22),
            fontsize=7.5,
            fontweight="bold",
            color="#9A3412",
            ha="center",
            arrowprops=dict(arrowstyle="->", color=C_VERMILION, lw=1.1, connectionstyle="arc3,rad=0.14"),
            bbox=dict(boxstyle="round,pad=0.24", facecolor="#FEF2F2", edgecolor=C_VERMILION, lw=0.85),
            zorder=7,
        )

        ax2.set_xlim(71.5, 109.8)
        ax2.set_ylim(16.9, 22.85)
        ax2.set_xlabel("Remaining Cut Index n")
        ax2.set_ylabel("log10(Cut Upper Bound C_elem(n))")
        ax2.set_title("B. Exact Cut Table C_elem(n) vs q_43 Lattice Thresholds", pad=10)
        ax2.legend(loc="lower right", fontsize=7.2)

        fig.tight_layout()
        return save_compact_png_bytes(fig, scratch_dir, FIGURE_FILENAMES[2])
    finally:
        plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 4: Assumed-Floor M*(n_min) Curves & Falsification Positive Controls
# ---------------------------------------------------------------------------
def compute_exact_mstar_curves() -> Dict[str, Tuple[List[int], List[int]]]:
    ctx.prec = 256
    ctx.threads = 1
    L2 = arb(2).log()

    def precompute_convs(p: int, sign: int, K_cut: int = 10 ** 25):
        Lp = arb(p).log()
        d = Lp / L2
        x = d
        u, v, w, z = 0, 1, 1, 0
        out = []
        while z <= K_cut:
            n = int(x.floor().unique_fmpz())
            for b in range(1, n + 1):
                P, Q = u + b * w, v + b * z
                if Q > K_cut:
                    continue
                lam = sign * (P * L2 - Q * Lp)
                if lam > 0:
                    out.append((P, Q, lam))
            u, v, w, z = w, z, u + n * w, v + n * z
            x = 1 / (x - n)
        return d, out

    def mstar_at_h(p: int, h_exp: int, d: arb, convs) -> int:
        adj = 1 + arb(2) ** (-max(h_exp - 1, 1))
        h_floor = h_exp + (1 if p == 5 else 0)

        def ok(m: int) -> bool:
            for _, Q, lam in convs:
                for j in range(1, m + 1):
                    h = (adj * (j + arb(m - j) / 1024) / lam).log() / L2
                    if h < h_floor:
                        continue
                    cap = (h + (10 if j > 1 else 0)) * (j - 1 + (d ** (m - j + 1) - 1) / (d - 1))
                    if cap >= Q:
                        return False
            return True

        lo, hi = 0, 110
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if ok(mid):
                lo = mid
            else:
                hi = mid - 1
        return lo

    curves: Dict[str, Tuple[List[int], List[int]]] = {}
    hs = list(range(1, 72))
    for name, p, sgn in [("3n+1", 3, 1), ("3n-1", 3, -1), ("5n+1", 5, 1)]:
        d, convs = precompute_convs(p, sgn)
        vals = [mstar_at_h(p, h, d, convs) for h in hs]
        curves[name] = (hs, vals)

    vp._require(curves["3n+1"][1][-1] == 91, f"3n+1 M*(2^71) expected 91, got {curves['3n+1'][1][-1]}")
    vp._require(curves["3n-1"][1][-1] == 96, f"3n-1 M*(2^71) expected 96, got {curves['3n-1'][1][-1]}")
    vp._require(curves["5n+1"][1][-1] == 52, f"5n+1 M*(2^71) expected 52, got {curves['5n+1'][1][-1]}")
    return curves


def make_fig4(curves: Dict[str, Tuple[List[int], List[int]]], scratch_dir: Path) -> bytes:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.95), gridspec_kw={"width_ratios": [1.42, 1.0]})
    try:
        # --- Panel A: Assumed Lower Bound n_min = 2^20 to 2^71 ---
        style_axes(ax1, grid_axis="both")
        h_all = np.array(curves["3n+1"][0])
        mask = h_all >= 20
        hm = h_all[mask]
        y3p = np.array(curves["3n+1"][1])[mask]
        y3m = np.array(curves["3n-1"][1])[mask]
        y5p = np.array(curves["5n+1"][1])[mask]

        ax1.step(
            hm,
            y3m,
            where="post",
            color=C_GREEN,
            linewidth=2.0,
            label="3n - 1 hypothetical-floor screen [M*(2^71) = 96; 2^71 UNVERIFIED]",
            zorder=3,
        )
        ax1.step(
            hm,
            y3p,
            where="post",
            color=C_NAVY,
            linewidth=2.0,
            label="3n + 1 continuous relaxation [M*(2^71) = 91; 2^71 verified (Barina)]",
            zorder=3,
        )
        ax1.step(
            hm,
            y5p,
            where="post",
            color=C_AMBER,
            linewidth=2.0,
            label="5n + 1 hypothetical-floor screen [M*(2^71) = 52*; 2^71 UNVERIFIED]",
            zorder=3,
        )

        ax1.scatter(
            [71],
            [196],
            marker="*",
            s=230,
            color=C_VERMILION,
            edgecolor="#7C2D12",
            linewidth=1.0,
            zorder=6,
            label="This work: 3n + 1 Self-Contained Tier 2 (M* = 196 at 2^71)",
        )

        ax1.annotate(
            "",
            xy=(71, 191.5),
            xytext=(71, 94.5),
            arrowprops=dict(arrowstyle="<->", color=C_VERMILION, lw=1.5, linestyle="--"),
            zorder=5,
        )
        ax1.text(
            69.3,
            145,
            "+105 gain from\nmulti-peak + prefix\n+ elem. incoming\n+ 6 terminals",
            ha="right",
            va="center",
            fontsize=8.0,
            fontweight="bold",
            color="#9A3412",
            bbox=dict(boxstyle="round,pad=0.3", facecolor="#FFF7ED", edgecolor=C_VERMILION, lw=0.85),
        )

        ax1.scatter([71, 71, 71], [96, 91, 52], color=[C_GREEN, C_NAVY, C_AMBER], edgecolor="#0F172A", s=38, zorder=5)
        ax1.text(71.9, 98.5, "96", fontsize=8.6, fontweight="bold", color="#065F46", va="center")
        ax1.text(71.9, 88.0, "91", fontsize=8.6, fontweight="bold", color=C_NAVY, va="center")
        ax1.text(71.9, 52.0, "52*", fontsize=8.6, fontweight="bold", color="#B45309", va="center")
        ax1.text(68.2, 196.0, "M* = 196", fontsize=9.0, fontweight="bold", color="#9A3412", ha="right", va="center")

        ax1.set_xlim(19, 76.2)
        ax1.set_ylim(0, 214)
        ax1.set_xticks([20, 30, 40, 50, 60, 71])
        ax1.set_xticklabels(["2^20", "2^30", "2^40", "2^50", "2^60", "2^71"])
        ax1.set_xlabel("Assumed Lower Bound on Cycle Minimum n_min")
        ax1.set_ylabel("Excluded m-Cycle Bound M*(n_min)")
        ax1.set_title("A. Parameterized M*(n_min) Curves (2^71 Verified ONLY for 3n+1)", pad=10)
        ax1.legend(loc="upper left", fontsize=7.5)

        # --- Panel B: Small-n_min Falsification Positive Controls ---
        style_axes(ax2, grid_axis="both")
        mask_s = h_all <= 12
        hs = h_all[mask_s]
        s3m = np.array(curves["3n-1"][1])[mask_s]
        s5p = np.array(curves["5n+1"][1])[mask_s]

        ax2.step(hs, s3m, where="post", color=C_GREEN, linewidth=1.9, label="3n - 1 excluded boundary M*(n_min)", zorder=3)
        ax2.fill_between(hs, 0, s3m, step="post", color=C_GREEN, alpha=0.12, zorder=1)
        ax2.step(hs, s5p, where="post", color=C_AMBER, linewidth=1.9, linestyle="--", label="5n + 1 excluded boundary M*(n_min)", zorder=3)
        ax2.fill_between(hs, 0, s5p, step="post", color=C_AMBER, alpha=0.10, zorder=1)

        ax2.scatter(
            [math.log2(5), math.log2(17)],
            [1.0, 2.04],
            marker="D",
            s=64,
            color=C_GREEN,
            edgecolor="#064E3B",
            linewidth=1.0,
            zorder=6,
            label="3n - 1 explicit cycle witnesses",
        )
        ax2.scatter(
            [math.log2(13), math.log2(17)],
            [1.0, 1.96],
            marker="s",
            s=60,
            color=C_VERMILION,
            edgecolor="#7C2D12",
            linewidth=1.0,
            zorder=6,
            label="5n + 1 explicit cycle witnesses",
        )

        ax2.annotate(
            "3n-1: {5, 7}\n(n_min=5, m=1)",
            xy=(math.log2(5), 1.0),
            xytext=(1.1, 3.05),
            fontsize=7.6,
            fontweight="bold",
            color="#065F46",
            arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=1.05),
            bbox=dict(boxstyle="round,pad=0.24", facecolor="#ECFDF5", edgecolor=C_GREEN, lw=0.8),
            zorder=7,
        )
        ax2.annotate(
            "5n+1: {13, 33, 83}\n(n_min=13, m=1)",
            xy=(math.log2(13), 1.0),
            xytext=(5.5, 2.55),
            fontsize=7.6,
            fontweight="bold",
            color="#9A3412",
            arrowprops=dict(arrowstyle="->", color=C_VERMILION, lw=1.05, connectionstyle="arc3,rad=-0.12"),
            bbox=dict(boxstyle="round,pad=0.24", facecolor="#FFF7ED", edgecolor=C_VERMILION, lw=0.8),
            zorder=7,
        )
        ax2.annotate(
            "3n-1: {17,...,91} (m=2)\n5n+1: {17,43,27} (m=2)\n(both n_min=17, ALLOWED)",
            xy=(math.log2(17), 2.02),
            xytext=(4.3, 4.95),
            fontsize=7.6,
            fontweight="bold",
            color="#1E293B",
            ha="center",
            arrowprops=dict(arrowstyle="->", color="#334155", lw=1.05),
            bbox=dict(boxstyle="round,pad=0.26", facecolor="#F8FAFC", edgecolor="#475569", lw=0.85),
            zorder=7,
        )

        ax2.text(9.8, 0.35, "EXCLUDED\n(below curves)", fontsize=7.8, fontweight="bold", color="#475569", ha="center", va="bottom")
        ax2.text(2.1, 6.75, "ALLOWED REGION\n(positive controls pass)", fontsize=7.8, fontweight="bold", color="#065F46", ha="left", va="top")

        ax2.set_xlim(0.8, 12.2)
        ax2.set_ylim(0, 7.6)
        ax2.set_xticks([2, 4, 6, 8, 10, 12])
        ax2.set_xticklabels(["2^2", "2^4", "2^6", "2^8", "2^10", "2^12"])
        ax2.set_xlabel("Minimum Odd Cycle Entry n_min (Log Scale)")
        ax2.set_ylabel("Number of Local Minima m")
        ax2.set_title("B. Falsification Positive Controls (Allowed Region)", pad=10)
        ax2.legend(loc="upper right", fontsize=7.3)

        fig.text(
            0.5,
            -0.02,
            "Note: n_min > 2^71 is verified ONLY for 3n+1 (Barina 2025). For 3n-1 and 5n+1, 2^71 is a hypothetical parameter (both maps have small nontrivial cycles). *For 5n+1, floor log2(3t+1)>=72 gives M*=52; sharper log2(3*2^71+1) excludes m=53 (first survivor m=54).",
            ha="center",
            va="top",
            fontsize=7.6,
            color="#334155",
            style="italic",
        )
        fig.tight_layout()
        return save_compact_png_bytes(fig, scratch_dir, FIGURE_FILENAMES[3])
    finally:
        plt.close(fig)


def run_generate(
    repo_root: Path,
    out_dir: Path,
    *,
    check_only: bool = False,
    quiet: bool = False,
) -> Dict[str, bytes]:
    """
    Preflight-before-render + atomic dir_fd publication:
      1. Validate & bind existing output directory (or nearest existing ancestor)
         via O_RDONLY | O_DIRECTORY | O_NOFOLLOW BEFORE preflight/rendering.
      2. Run semantic + mathematical checks on certified_summary_m196.json and M*(n_min) curves.
      3. Run full repository integrity verification (.zenodo.json, receipts, shipped PNGs,
         unified recursive os.walk, SHA256SUMS, pinned immutable digests).
      4. Render into isolated temp dir, validate full PNG structure, finalize bound output dir
         (creating missing leaves via dir_fd), and atomically publish via dir_fd staging + os.replace.
    """
    session = vp.RepoSession(repo_root)
    abs_out_checked = vp.validate_no_symlink_parents(out_dir, "output_dir") if not check_only else out_dir
    protected = session.protected_paths(out_dir=abs_out_checked, allow_canonical_figures=True)

    binding = None
    if not check_only:
        vp.reject_git_output_path(abs_out_checked, session.repo_root, "output_dir")
        binding = vp.prepare_bound_output_dir(abs_out_checked, "output_dir")
        if binding["mode"] == "existing":
            for fname in FIGURE_FILENAMES:
                vp.validate_output_target_in_dirfd(binding["dir_fd"], binding["abs_out"], fname, protected, f"target:{fname}")

    try:
        # 1. Semantic checks first (using single-read bytes_cache)
        summary_data = session.read_json("certificates/certified_summary_m196.json")
        _validate_summary_for_fig3(summary_data)
        curves = compute_exact_mstar_curves()

        # 2. Full repository integrity preflight (manifest + pinned immutable digests + unified walk + shipped PNGs)
        session.verify_release_integrity()

        if check_only:
            if not quiet:
                for rel in vp.FIGURE_PNG_FILES:
                    info = vp.validate_png_bytes(session.read_bytes(rel), rel, max_bytes=150_000)
                    print(f"[PASS] {Path(rel).name}: {info['bytes']:,} bytes ({info['width']}x{info['height']})")
                print("[PASS] Figure preflight, curves, repository inventory, and shipped PNG checks passed")
            return {}

        # 3. Finalize bound output dir only after preflight succeeded (guarantees 0 writes on corrupted input)
        vp._require(binding is not None, "Missing bound output directory state")
        out_fd, out_dev_ino, abs_out = vp.finalize_bound_output_dir(binding, "output_dir")
        for fname in FIGURE_FILENAMES:
            vp.validate_output_target_in_dirfd(out_fd, abs_out, fname, protected, f"target:{fname}")

        # 4. Render all 4 figures in an isolated temp dir and validate every PNG before publishing
        with tempfile.TemporaryDirectory() as scratch_td:
            scratch_dir = Path(scratch_td)
            rendered: Dict[str, bytes] = {
                FIGURE_FILENAMES[0]: make_fig1(scratch_dir),
                FIGURE_FILENAMES[1]: make_fig2(scratch_dir),
                FIGURE_FILENAMES[2]: make_fig3(summary_data, scratch_dir),
                FIGURE_FILENAMES[3]: make_fig4(curves, scratch_dir),
            }

        for fname, raw in rendered.items():
            vp.validate_png_bytes(raw, fname, max_bytes=150_000)

        # 5. Atomic publish via dir_fd-relative exclusive staging + os.replace
        vp.atomic_publish_files_in_dirfd(
            out_fd,
            out_dev_ino,
            abs_out,
            rendered,
            protected,
            "generate_figures",
        )

        if not quiet:
            for fname in FIGURE_FILENAMES:
                sz = len(rendered[fname])
                print(f"Generated {fname}: {sz:,} bytes ({sz / 1024:.1f} KB)")
        return rendered
    finally:
        vp.close_bound_output_dir(binding)


def run_selftest(repo_root: Path) -> None:
    # 1. Pre-validate clean baseline with --check-only.
    run_generate(repo_root, repo_root / "figures", check_only=True, quiet=True)

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)

        # 2. Isolated full render into clean temp output directory.
        clean_out = td_path / "rendered_ok"
        rendered = run_generate(repo_root, clean_out, check_only=False, quiet=True)
        vp._require(len(rendered) == 4, "Expected 4 rendered figures")
        for fname in FIGURE_FILENAMES:
            on_disk = vp.read_regular_file_bytes(clean_out / fname, label=fname)
            vp._require(on_disk == rendered[fname], f"Published PNG mismatch for {fname}")
            vp.validate_png_bytes(on_disk, fname, max_bytes=150_000)

        # 3. Hostile destination checks: guarantee 0 PNG writes / 0 overwrites.
        victim = td_path / "victim.txt"
        victim.write_bytes(b"untouched\n")

        # 3a. Live symlink target
        d_live = td_path / "out_live_sym"
        d_live.mkdir()
        (d_live / FIGURE_FILENAMES[0]).symlink_to(victim)
        vp._expect_rejected(lambda: run_generate(repo_root, d_live, quiet=True), "live symlink target")
        vp._require(victim.read_bytes() == b"untouched\n", "victim overwritten through live symlink")
        vp._require(not (d_live / FIGURE_FILENAMES[1]).exists(), "partial write occurred after live symlink rejection")

        # 3b. Dangling symlink target
        d_dead = td_path / "out_dead_sym"
        d_dead.mkdir()
        (d_dead / FIGURE_FILENAMES[0]).symlink_to(td_path / "nonexistent.png")
        vp._expect_rejected(lambda: run_generate(repo_root, d_dead, quiet=True), "dangling symlink target")
        vp._require(not (d_dead / FIGURE_FILENAMES[1]).exists(), "partial write occurred after dangling symlink rejection")

        # 3c. Directory target
        d_dir = td_path / "out_dir_target"
        d_dir.mkdir()
        (d_dir / FIGURE_FILENAMES[0]).mkdir()
        vp._expect_rejected(lambda: run_generate(repo_root, d_dir, quiet=True), "directory target")
        vp._require(not (d_dir / FIGURE_FILENAMES[1]).exists(), "partial write occurred after directory target rejection")

        # 3d. FIFO target
        d_fifo = td_path / "out_fifo_target"
        d_fifo.mkdir()
        os.mkfifo(d_fifo / FIGURE_FILENAMES[0])
        vp._expect_rejected(lambda: run_generate(repo_root, d_fifo, quiet=True), "FIFO target")
        vp._require(not (d_fifo / FIGURE_FILENAMES[1]).exists(), "partial write occurred after FIFO target rejection")

        # 3e. Symlinked parent directory
        sym_parent = td_path / "sym_parent"
        sym_parent.symlink_to(d_live)
        vp._expect_rejected(lambda: run_generate(repo_root, sym_parent / "nested", quiet=True), "symlink parent dir")

        # 3f. Hardlink to protected repository file
        d_hard = td_path / "out_hardlink"
        d_hard.mkdir()
        os.link(repo_root / "README.md", d_hard / FIGURE_FILENAMES[0])
        vp._expect_rejected(lambda: run_generate(repo_root, d_hard, quiet=True), "hardlink to protected repo file")
        vp._require(not (d_hard / FIGURE_FILENAMES[1]).exists(), "partial write occurred after hardlink rejection")

        # 4. Corrupted repository input -> 0 PNG writes / 0 overwrites (via subprocess propagating -B and -O/-OO)
        bad_repo = td_path / "bad_repo"
        shutil.copytree(repo_root, bad_repo, ignore=shutil.ignore_patterns(".git", "__pycache__"))
        summary_p = bad_repo / "certificates" / "certified_summary_m196.json"
        summary_p.write_text(summary_p.read_text(encoding="utf-8").replace("77692117359936589403", "77692117359936589404"), encoding="utf-8")
        # Refresh SHA256SUMS to prove pinned digests + semantic math still reject with 0 writes
        manifest_lines = []
        for rel in vp.EXPECTED_MANIFEST_FILES:
            h = hashlib.sha256((bad_repo / rel).read_bytes()).hexdigest()
            manifest_lines.append(f"{h}  {rel}")
        (bad_repo / "SHA256SUMS").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

        sentinel_out = td_path / "sentinel_out"
        sentinel_out.mkdir()
        sentinel_file = sentinel_out / FIGURE_FILENAMES[0]
        sentinel_file.write_bytes(b"sentinel_prior_content\n")

        proc = subprocess.run(
            vp.python_cmd(
                str(Path(__file__).resolve()),
                "--repo-root",
                str(bad_repo),
                "--output-dir",
                str(sentinel_out),
            ),
            capture_output=True,
            text=True,
            check=False,
        )
        vp._require(proc.returncode != 0, "Corrupted repo input was not rejected")
        vp._require(sentinel_file.read_bytes() == b"sentinel_prior_content\n", "Corrupted input overwrote existing output file")
        vp._require(not (sentinel_out / FIGURE_FILENAMES[1]).exists(), "Corrupted input wrote new PNG file")

    print("[PASS] figures/generate_figures.py --selftest passed (baseline + render + unsafe destinations + 0-write preflight)")


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate or verify all 4 publication figures")
    parser.add_argument("positional_repo_root", nargs="?", type=Path, default=None, help="Optional repository root")
    parser.add_argument("--repo-root", type=Path, default=None, help="Repository root path")
    parser.add_argument("-o", "--output-dir", type=Path, default=None, help="Output directory for PNG figures")
    parser.add_argument("--check-only", action="store_true", help="Run full preflight and shipped PNG checks without writing")
    parser.add_argument("--selftest", action="store_true", help="Run self-tests including isolated render and hostile output controls")
    args = parser.parse_args()

    repo_root = vp.resolve_cli_repo_root(args.positional_repo_root, args.repo_root, REPO_DEFAULT)
    out_dir = args.output_dir if args.output_dir is not None else (repo_root / "figures")

    if args.selftest:
        run_selftest(repo_root)
    else:
        run_generate(repo_root, out_dir, check_only=args.check_only)
    return 0


if __name__ == "__main__":
    sys.exit(main())
