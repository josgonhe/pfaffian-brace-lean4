#!/usr/bin/env python3
"""
Generate three publication-grade vector PDF figures for
rst_mccuaig_pfaffian_lean4.tex.

All line counts are computed directly from /workspace/math-lean/MathLean/**/*.lean
so every number matches the verified Lean 4 artifact verbatim.
"""

import glob
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Circle, Rectangle
import numpy as np

# Global typography & vector PDF settings
plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans"],
    "mathtext.fontset": "dejavusans",
    "axes.edgecolor": "#CBD5E1",
    "axes.linewidth": 0.7,
})

# Restrained academic palette
NAVY = "#1E3A5F"
NAVY_MID = "#335C81"
NAVY_LIGHT = "#EBF1F6"
TEAL = "#2A6F77"
TEAL_LIGHT = "#E8F4F5"
AMBER = "#B45309"
AMBER_LIGHT = "#FEF3E6"
GRAY_BG = "#F4F6F8"
GRAY_BORDER = "#CBD5E1"
CHARCOAL = "#1F2937"
MUTED = "#4B5563"
WHITE = "#FFFFFF"

OUT_DIR = "/workspace/math-lean/paper/figures"
REPO_ROOT = "/workspace/math-lean"


def compute_counts():
    files = sorted(glob.glob(os.path.join(REPO_ROOT, "MathLean/**/*.lean"), recursive=True))
    counts = {}
    for f in files:
        rel = os.path.relpath(f, REPO_ROOT)
        with open(f, "r", encoding="utf-8") as fh:
            counts[rel] = sum(1 for _ in fh)
    assert len(counts) == 32, f"Expected 32 modules, got {len(counts)}"
    total = sum(counts.values())
    assert total == 128489, f"Expected 128489 lines, got {total}"
    return counts, total


def draw_box(ax, x, y, w, h, facecolor=WHITE, edgecolor=NAVY, lw=1.05,
             rounding=0.07, linestyle="-", zorder=2):
    patch = FancyBboxPatch(
        (x, y), w, h,
        boxstyle=f"round,pad=0.0,rounding_size={rounding}",
        facecolor=facecolor, edgecolor=edgecolor,
        linewidth=lw, linestyle=linestyle, zorder=zorder
    )
    ax.add_patch(patch)
    return patch


def draw_arrow(ax, p1, p2, color=NAVY, lw=1.15, rad=0.0, style="-|>",
               mutation_scale=10, zorder=4, linestyle="-"):
    arr = FancyArrowPatch(
        p1, p2,
        arrowstyle=style,
        connectionstyle=f"arc3,rad={rad}",
        color=color, linewidth=lw,
        mutation_scale=mutation_scale,
        linestyle=linestyle,
        shrinkA=1.5, shrinkB=1.5,
        zorder=zorder
    )
    ax.add_patch(arr)
    return arr


# ==============================================================================
# FIGURE 1: End-to-End Proof Architecture and Dependency DAG
# Designed at 8.4 x 6.5 in -> scales cleanly (~0.75x) to \textwidth = 6.27 in
# ==============================================================================
def make_fig1(counts, total):
    c_c1 = counts["MathLean/Erdos151/C1_Seymour.lean"]
    c_c2 = counts["MathLean/Erdos151/C2_KruskalKatona.lean"]
    c_c3 = counts["MathLean/Erdos151/C3a_Digraph.lean"] + counts["MathLean/Erdos151/C3b_NoEvenCycle.lean"]
    c_c4ad = sum(counts[f"MathLean/Erdos151/{m}.lean"] for m in
                 ["C4a_LeafContradiction", "C4b_BipartiteCuts", "C4c_SumTree", "C4d_HeawoodBrace"])
    c_c4e = sum(counts[f"MathLean/Erdos151/{m}.lean"] for m in
                ["C4e1_PfaffianMinor", "C4e2_PlanarC4Count", "C4e3_SmallBraces", "C4e4_RSTReduction"])
    c_base_e = counts["MathLean/Basic.lean"] + counts["MathLean/Erdos151.lean"]
    c_track_right = c_base_e + c_c1 + c_c2 + c_c3 + c_c4ad + c_c4e

    c_d1 = counts["MathLean/Erdos151/D1_GeneralBraces.lean"]
    c_d2 = counts["MathLean/Erdos151/D2_FourSums.lean"]
    c_d3 = counts["MathLean/Erdos151/D3_BraceGeneration.lean"]
    c_d4 = counts["MathLean/Erdos151/D4_HeawoodSplitter.lean"]
    c_d5_base = counts["MathLean/Erdos151/D5/Base.lean"]
    c_d5_bicw = sum(v for k, v in counts.items() if "/D5/BicW" in k)
    c_d5_bicb = sum(v for k, v in counts.items() if "/D5/BicBoth" in k)
    c_d5_top = counts["MathLean/Erdos151/D5_PfaffianStructure.lean"]
    c_d5 = c_d5_base + c_d5_bicw + c_d5_bicb + c_d5_top
    c_track_left = c_d1 + c_d2 + c_d3 + c_d4 + c_d5

    fig, ax = plt.subplots(figsize=(8.4, 6.45))
    ax.set_xlim(0, 8.4)
    ax.set_ylim(0, 6.45)
    ax.axis("off")

    # Left Track: Core Pfaffian Structure (x=0.06..4.94, w=4.88)
    draw_box(ax, 0.06, 0.08, 4.88, 6.28, facecolor=GRAY_BG, edgecolor=GRAY_BORDER, lw=0.9, rounding=0.09, zorder=0)
    ax.text(0.22, 6.13, "Core Pfaffian Structure Track  (Phases D1–D5)",
            fontsize=9.5, fontweight="bold", color=NAVY, va="center", ha="left")
    ax.text(0.22, 5.93, f"18 modules · {c_track_left:,} lines",
            fontsize=7.6, color=MUTED, va="center", ha="left")

    # Right Track: Erdos #151 Application (x=5.12..8.34, w=3.22)
    draw_box(ax, 5.12, 0.08, 3.22, 6.28, facecolor="#F3F8F8", edgecolor="#BDD7DA", lw=0.9, rounding=0.09, zorder=0)
    ax.text(5.28, 6.13, "Erdős #151 Track  (C1–C4e4)",
            fontsize=9.5, fontweight="bold", color=TEAL, va="center", ha="left")
    ax.text(5.28, 5.93, f"14 modules · {c_track_right:,} lines",
            fontsize=7.6, color=MUTED, va="center", ha="left")

    # --- LEFT TRACK BOXES ---
    # Row 1: D1 (x=0.20..2.42, w=2.22) and D2 (x=2.62..4.80, w=2.18)
    draw_box(ax, 0.20, 4.84, 2.22, 0.90, facecolor=WHITE, edgecolor=NAVY, lw=1.05)
    ax.text(1.31, 5.56, "D1_GeneralBraces", fontsize=8.4, fontweight="bold", color=NAVY, ha="center", va="center", family="monospace")
    ax.text(1.31, 5.33, "BipGraph, IsBrace, Pfaffian,", fontsize=7.5, color=CHARCOAL, ha="center", va="center")
    ax.text(1.31, 5.15, "HasMatchingMinor, K₃,₃ obs.", fontsize=7.5, color=CHARCOAL, ha="center", va="center")
    ax.text(1.31, 4.96, f"{c_d1:,} lines", fontsize=7.1, color=MUTED, ha="center", va="center")

    draw_box(ax, 2.62, 4.84, 2.18, 0.90, facecolor=WHITE, edgecolor=NAVY, lw=1.05)
    ax.text(3.71, 5.56, "D2_FourSums", fontsize=8.4, fontweight="bold", color=NAVY, ha="center", va="center", family="monospace")
    ax.text(3.71, 5.33, "PlanarBipMap, FourSumDecomp", fontsize=7.1, color=CHARCOAL, ha="center", va="center")
    ax.text(3.71, 5.15, "disjoint C₄ inheritance", fontsize=7.5, color=CHARCOAL, ha="center", va="center")
    ax.text(3.71, 4.96, f"{c_d2:,} lines", fontsize=7.1, color=MUTED, ha="center", va="center")

    draw_arrow(ax, (2.42, 5.29), (2.62, 5.29), color=NAVY, lw=1.15)

    # Row 2: D3 and D4 (y=3.58..4.56, h=0.98)
    draw_box(ax, 0.20, 3.58, 2.22, 0.98, facecolor=WHITE, edgecolor=NAVY, lw=1.05)
    ax.text(1.31, 4.39, "D3_BraceGeneration", fontsize=8.2, fontweight="bold", color=NAVY, ha="center", va="center", family="monospace")
    ax.text(1.31, 4.16, "Prisms, biwheels, odd Möbius", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(1.31, 3.98, "ladders; tight-set uncrossing", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(1.31, 3.81, "& retraction generation", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(1.31, 3.67, f"{c_d3:,} lines", fontsize=7.0, color=MUTED, ha="center", va="center")

    draw_box(ax, 2.62, 3.58, 2.18, 0.98, facecolor=WHITE, edgecolor=NAVY, lw=1.05)
    ax.text(3.71, 4.39, "D4_HeawoodSplitter", fontsize=8.2, fontweight="bold", color=NAVY, ha="center", va="center", family="monospace")
    ax.text(3.71, 4.16, "Heawood edge-transitivity &", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(3.71, 3.98, "conformal bisubdivision:", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(3.71, 3.81, "Heawood minor ⇒ ≅ Heawood", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(3.71, 3.67, f"{c_d4:,} lines", fontsize=7.0, color=MUTED, ha="center", va="center")

    draw_arrow(ax, (1.31, 4.84), (1.31, 4.56), color=NAVY, lw=1.15)
    draw_arrow(ax, (1.85, 4.84), (3.15, 4.56), color=NAVY, lw=1.0)
    draw_arrow(ax, (3.71, 4.84), (3.71, 4.56), color=NAVY, lw=1.15)

    # Row 3: Phase D5 container (y=1.78..3.30, h=1.52)
    draw_box(ax, 0.20, 1.78, 4.60, 1.52, facecolor=NAVY_LIGHT, edgecolor=NAVY, lw=1.4, rounding=0.08)
    ax.text(0.34, 3.12, "Phase D5: Retract Lifting", fontsize=8.8, fontweight="bold", color=NAVY, ha="left", va="center")
    ax.text(4.66, 3.12, f"14 files · {c_d5:,} L (72.4%)", fontsize=7.6, fontweight="bold", color=AMBER, ha="right", va="center")

    # 3 sub-boxes inside D5 (y=2.36..2.97, h=0.61)
    sub_y, sub_h = 2.36, 0.61
    draw_box(ax, 0.32, sub_y, 1.38, sub_h, facecolor=WHITE, edgecolor=NAVY_MID, lw=0.9, rounding=0.05)
    ax.text(1.01, sub_y + 0.47, "Base", fontsize=8.0, fontweight="bold", color=NAVY, ha="center", va="center", family="monospace")
    ax.text(1.01, sub_y + 0.29, "SphereBipMap, hdel", fontsize=7.0, color=CHARCOAL, ha="center", va="center")
    ax.text(1.01, sub_y + 0.12, f"{c_d5_base:,} lines", fontsize=6.9, color=MUTED, ha="center", va="center")

    draw_box(ax, 1.80, sub_y, 1.40, sub_h, facecolor=WHITE, edgecolor=NAVY_MID, lw=0.9, rounding=0.05)
    ax.text(2.50, sub_y + 0.47, "BicW (4 files)", fontsize=7.9, fontweight="bold", color=NAVY, ha="center", va="center", family="monospace")
    ax.text(2.50, sub_y + 0.29, "hbicW_strong", fontsize=7.0, color=CHARCOAL, ha="center", va="center", family="monospace")
    ax.text(2.50, sub_y + 0.12, f"{c_d5_bicw:,} lines", fontsize=6.9, color=MUTED, ha="center", va="center")

    draw_box(ax, 3.30, sub_y, 1.38, sub_h, facecolor=WHITE, edgecolor=NAVY_MID, lw=0.9, rounding=0.05)
    ax.text(3.99, sub_y + 0.47, "BicBoth (8 files)", fontsize=7.7, fontweight="bold", color=NAVY, ha="center", va="center", family="monospace")
    ax.text(3.99, sub_y + 0.29, "Case A, 5, 6, 7", fontsize=7.0, color=CHARCOAL, ha="center", va="center")
    ax.text(3.99, sub_y + 0.12, f"{c_d5_bicb:,} lines", fontsize=6.9, color=MUTED, ha="center", va="center")

    # Bottom bar inside D5 (2 clean lines)
    draw_box(ax, 0.32, 1.86, 4.36, 0.42, facecolor=NAVY, edgecolor=NAVY, lw=0.8, rounding=0.05)
    ax.text(2.50, 2.15, f"D5_PfaffianStructure.lean ({c_d5_top} lines)",
            fontsize=7.2, fontweight="bold", color=WHITE, ha="center", va="center", family="monospace")
    ax.text(2.50, 1.97, "→ strongPfaffianRetractLiftingStep",
            fontsize=7.0, color="#DCE7F3", ha="center", va="center", family="monospace")

    draw_arrow(ax, (1.31, 3.58), (1.31, 3.30), color=NAVY, lw=1.15)
    draw_arrow(ax, (3.71, 3.58), (3.71, 3.30), color=NAVY, lw=1.15)

    # Row 4 (Left): Headline Pfaffian Theorems (y=0.22..1.50, h=1.28)
    draw_box(ax, 0.20, 0.22, 4.60, 1.28, facecolor=AMBER_LIGHT, edgecolor=AMBER, lw=1.25, rounding=0.07)
    ax.text(2.50, 1.32, "Headline Pfaffian Structure Theorems (Unconditional)", fontsize=8.4, fontweight="bold", color=AMBER, ha="center", va="center")
    ax.text(2.50, 1.03, "•  pfaffianBraceStructuralDichotomy", fontsize=8.0, fontweight="bold", color=CHARCOAL, ha="center", va="center", family="monospace")
    ax.text(2.50, 0.75, "•  mcCuaigGeneralPfaffianDecomposition", fontsize=8.0, fontweight="bold", color=CHARCOAL, ha="center", va="center", family="monospace")
    ax.text(2.50, 0.47, "•  rstCubicPfaffianBraceDichotomy", fontsize=8.0, fontweight="bold", color=CHARCOAL, ha="center", va="center", family="monospace")

    draw_arrow(ax, (2.50, 1.78), (2.50, 1.50), color=NAVY, lw=1.3)

    # --- RIGHT TRACK BOXES (x=5.26..8.20, w=2.94) ---
    draw_box(ax, 5.26, 4.84, 2.94, 0.90, facecolor=WHITE, edgecolor=TEAL, lw=1.05)
    ax.text(6.73, 5.56, "Basic, Erdos151, C1, C2", fontsize=8.3, fontweight="bold", color=TEAL, ha="center", va="center", family="monospace")
    ax.text(6.73, 5.33, "Seymour 3-regular core,", fontsize=7.5, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 5.15, "Kruskal–Katona & Fano excl.", fontsize=7.5, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 4.96, f"4 files · {c_base_e + c_c1 + c_c2:,} lines", fontsize=7.1, color=MUTED, ha="center", va="center")

    draw_box(ax, 5.26, 3.58, 2.94, 0.98, facecolor=WHITE, edgecolor=TEAL, lw=1.05)
    ax.text(6.73, 4.39, "C3a–C3b & C4a–C4d", fontsize=8.3, fontweight="bold", color=TEAL, ha="center", va="center", family="monospace")
    ax.text(6.73, 4.16, "NoEvenCycle (Hall + Thomassen),", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 3.98, "SumTree tight 3-cut induction,", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 3.81, "HeawoodBrace (|U| = 7)", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 3.67, f"6 files · {c_c3 + c_c4ad:,} lines", fontsize=7.0, color=MUTED, ha="center", va="center")

    draw_arrow(ax, (6.73, 4.84), (6.73, 4.56), color=TEAL, lw=1.15)

    draw_box(ax, 5.26, 2.16, 2.94, 1.12, facecolor=WHITE, edgecolor=TEAL, lw=1.05)
    ax.text(6.73, 3.10, "C4e1–C4e4_RSTReduction", fontsize=8.1, fontweight="bold", color=TEAL, ha="center", va="center", family="monospace")
    ax.text(6.73, 2.86, "PfaffianMinor, PlanarC4Count,", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 2.67, "SmallBraces; reduces ≤ 3 tri/edge", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 2.48, "to cubic Pfaffian brace dichotomy", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(6.73, 2.29, f"4 files · {c_c4e:,} lines", fontsize=7.0, color=MUTED, ha="center", va="center")

    draw_arrow(ax, (6.73, 3.58), (6.73, 3.28), color=TEAL, lw=1.15)

    draw_box(ax, 5.26, 0.22, 2.94, 1.28, facecolor=TEAL_LIGHT, edgecolor=TEAL, lw=1.25, rounding=0.07)
    ax.text(6.73, 1.32, "Erdős #151 Corollaries", fontsize=8.5, fontweight="bold", color=TEAL, ha="center", va="center")
    ax.text(6.73, 1.03, "triangleTwoColorableLe3", fontsize=7.8, fontweight="bold", color=CHARCOAL, ha="center", va="center", family="monospace")
    ax.text(6.73, 0.85, "(unconditional, ≤ 3 tri/edge)", fontsize=7.1, color=MUTED, ha="center", va="center")
    ax.text(6.73, 0.56, "erdos_151_n40_or_n41_of_ramsey", fontsize=7.0, fontweight="bold", color=CHARCOAL, ha="center", va="center", family="monospace")
    ax.text(6.73, 0.37, "(conditional on Ramsey bounds)", fontsize=7.1, color=MUTED, ha="center", va="center")

    # Converging arrows into Erdős #151 Corollaries
    draw_arrow(ax, (6.73, 2.16), (6.73, 1.50), color=TEAL, lw=1.3)
    draw_arrow(ax, (4.80, 0.86), (5.26, 0.86), color=AMBER, lw=1.5)

    out_path = os.path.join(OUT_DIR, "fig1_architecture.pdf")
    fig.savefig(out_path, bbox_inches="tight", pad_inches=0.04)
    plt.close(fig)
    print(f"Saved {out_path}")


# ==============================================================================
# FIGURE 2: Brace Retraction Operations & D5 Strong Lifting Case Tree
# Designed at 8.4 x 6.75 in -> scales cleanly (~0.75x) to \textwidth = 6.27 in
# ==============================================================================
def draw_u_node(ax, x, y, label=None, dx=0, dy=0, color=NAVY, r=0.070, fontsize=7.5):
    c = Circle((x, y), r, facecolor=color, edgecolor=WHITE, linewidth=0.8, zorder=6)
    ax.add_patch(c)
    if label:
        ax.text(x + dx, y + dy, label, fontsize=fontsize, color=CHARCOAL,
                ha="center", va="center", fontweight="bold", zorder=7)


def draw_w_node(ax, x, y, label=None, dx=0, dy=0, edgecolor=TEAL, facecolor=WHITE, s=0.125, fontsize=7.5):
    rect = Rectangle((x - s/2, y - s/2), s, s, facecolor=facecolor, edgecolor=edgecolor,
                     linewidth=1.3, zorder=6)
    ax.add_patch(rect)
    if label:
        ax.text(x + dx, y + dy, label, fontsize=fontsize, color=CHARCOAL,
                ha="center", va="center", fontweight="bold", zorder=7)


def make_fig2(counts):
    c_caseA = counts["MathLean/Erdos151/D5/BicBoth_CaseA.lean"]
    c_case5 = sum(counts[f"MathLean/Erdos151/D5/BicBoth_Case5_Part{i}.lean"] for i in (1, 2, 3))
    c_case6 = sum(counts[f"MathLean/Erdos151/D5/BicBoth_Case6_Part{i}.lean"] for i in (1, 2))
    c_case7 = sum(counts[f"MathLean/Erdos151/D5/BicBoth_Case7_Part{i}.lean"] for i in (1, 2))

    fig, ax = plt.subplots(figsize=(8.4, 6.75))
    ax.set_xlim(0, 8.4)
    ax.set_ylim(0, 6.75)
    ax.axis("off")

    # ==========================================================================
    # PANEL (a): Three Retraction Moves (y = 4.22 .. 6.68)
    # ==========================================================================
    draw_box(ax, 0.06, 4.22, 8.28, 2.46, facecolor=GRAY_BG, edgecolor=GRAY_BORDER, lw=0.9, rounding=0.09, zorder=0)
    ax.text(0.22, 6.46, "(a) Brace Retraction Operations  G → H", fontsize=9.6, fontweight="bold", color=NAVY, ha="left", va="center")

    # Legend in top-right
    draw_u_node(ax, 6.08, 6.46, color=NAVY, r=0.060)
    ax.text(6.21, 6.46, "U-vertex", fontsize=7.8, color=CHARCOAL, ha="left", va="center")
    draw_w_node(ax, 7.22, 6.46, edgecolor=TEAL, facecolor=WHITE, s=0.110)
    ax.text(7.36, 6.46, "W-vertex", fontsize=7.8, color=CHARCOAL, ha="left", va="center")

    sub_specs = [
        (0.18, 2.58, "(i) Edge deletion", "deleteEdge"),
        (2.91, 2.58, "(ii) Single bicontraction", "bicontractW"),
        (5.64, 2.58, "(iii) Double bicontraction", "bicBothGraph"),
    ]
    for sx, sw, t1, t2 in sub_specs:
        draw_box(ax, sx, 4.36, sw, 1.92, facecolor=WHITE, edgecolor=GRAY_BORDER, lw=0.85, rounding=0.06, zorder=1)
        ax.text(sx + sw/2, 6.13, t1, fontsize=8.0, fontweight="bold", color=NAVY, ha="center", va="center")
        ax.text(sx + sw/2, 5.95, t2, fontsize=7.3, fontweight="bold", color=TEAL, ha="center", va="center", family="monospace")

    # --- (i) deleteEdge (x in 0.18..2.76) ---
    u0_l, w0_l = (0.54, 5.44), (1.14, 5.44)
    u1_l, w1_l = (0.54, 4.86), (1.14, 4.86)
    for p, q in [(u0_l, w1_l), (u1_l, w0_l), (u1_l, w1_l)]:
        ax.plot([p[0], q[0]], [p[1], q[1]], color=NAVY_MID, lw=1.15, zorder=3)
    ax.plot([u0_l[0], w0_l[0]], [u0_l[1], w0_l[1]], color=AMBER, lw=2.0, ls="--", zorder=4)
    draw_u_node(ax, *u0_l, label=r"$u_0$", dy=0.18)
    draw_w_node(ax, *w0_l, label=r"$w_0$", dy=0.18)
    draw_u_node(ax, *u1_l)
    draw_w_node(ax, *w1_l)
    ax.text(0.84, 4.53, "G", fontsize=7.6, color=MUTED, ha="center", va="center", fontstyle="italic")

    draw_arrow(ax, (1.30, 5.15), (1.62, 5.15), color=AMBER, lw=1.3, mutation_scale=9)

    u0_r, w0_r = (1.82, 5.44), (2.42, 5.44)
    u1_r, w1_r = (1.82, 4.86), (2.42, 4.86)
    for p, q in [(u0_r, w1_r), (u1_r, w0_r), (u1_r, w1_r)]:
        ax.plot([p[0], q[0]], [p[1], q[1]], color=NAVY_MID, lw=1.15, zorder=3)
    draw_u_node(ax, *u0_r, label=r"$u_0$", dy=0.18)
    draw_w_node(ax, *w0_r, label=r"$w_0$", dy=0.18)
    draw_u_node(ax, *u1_r)
    draw_w_node(ax, *w1_r)
    ax.text(2.12, 4.53, r"$H = G - u_0 w_0$", fontsize=7.4, color=MUTED, ha="center", va="center")

    # --- (ii) bicontractW (x in 2.91..5.49) ---
    w0_2 = (3.58, 5.16)
    u1_2, u2_2 = (3.24, 5.52), (3.24, 4.80)
    wA_2, wB_2 = (3.88, 5.58), (3.88, 4.74)
    ax.plot([u1_2[0], w0_2[0]], [u1_2[1], w0_2[1]], color=AMBER, lw=1.8, zorder=4)
    ax.plot([u2_2[0], w0_2[0]], [u2_2[1], w0_2[1]], color=AMBER, lw=1.8, zorder=4)
    ax.plot([u1_2[0], wA_2[0]], [u1_2[1], wA_2[1]], color=NAVY_MID, lw=1.15, zorder=3)
    ax.plot([u2_2[0], wB_2[0]], [u2_2[1], wB_2[1]], color=NAVY_MID, lw=1.15, zorder=3)
    draw_w_node(ax, *w0_2, label=r"$w_0$", dx=0.22, edgecolor=AMBER, facecolor=AMBER_LIGHT)
    draw_u_node(ax, *u1_2, label=r"$u_1$", dx=-0.18)
    draw_u_node(ax, *u2_2, label=r"$u_2$", dx=-0.18)
    draw_w_node(ax, *wA_2)
    draw_w_node(ax, *wB_2)
    ax.text(3.52, 4.53, r"$\deg(w_0)=2$", fontsize=7.3, color=MUTED, ha="center", va="center")

    draw_arrow(ax, (4.06, 5.16), (4.38, 5.16), color=AMBER, lw=1.3, mutation_scale=9)

    x_2 = (4.62, 5.16)
    wA_2r, wB_2r = (5.20, 5.52), (5.20, 4.80)
    ax.plot([x_2[0], wA_2r[0]], [x_2[1], wA_2r[1]], color=NAVY_MID, lw=1.15, zorder=3)
    ax.plot([x_2[0], wB_2r[0]], [x_2[1], wB_2r[1]], color=NAVY_MID, lw=1.15, zorder=3)
    draw_u_node(ax, *x_2, label=r"$x$", dy=0.19, color=AMBER)
    draw_w_node(ax, *wA_2r)
    draw_w_node(ax, *wB_2r)
    ax.text(4.92, 4.53, r"$u_1,u_2 \mapsto x \in U_H$", fontsize=7.3, color=MUTED, ha="center", va="center")

    # --- (iii) bicBothGraph (x in 5.64..8.22) ---
    u0_3, w0_3 = (6.16, 5.18), (6.52, 5.18)
    w1_3, w2_3 = (5.92, 5.54), (5.92, 4.82)
    u1_3, u2_3 = (6.76, 5.54), (6.76, 4.82)
    ax.plot([u0_3[0], w0_3[0]], [u0_3[1], w0_3[1]], color=AMBER, lw=1.9, ls="--", zorder=4)
    for p, q in [(u0_3, w1_3), (u0_3, w2_3), (w0_3, u1_3), (w0_3, u2_3)]:
        ax.plot([p[0], q[0]], [p[1], q[1]], color=AMBER, lw=1.3, zorder=3)
    draw_u_node(ax, *u0_3, label=r"$u_0$", dy=-0.20, color=AMBER)
    draw_w_node(ax, *w0_3, label=r"$w_0$", dy=0.20, edgecolor=AMBER, facecolor=AMBER_LIGHT)
    draw_w_node(ax, *w1_3, label=r"$w_1$", dx=-0.18)
    draw_w_node(ax, *w2_3, label=r"$w_2$", dx=-0.18)
    draw_u_node(ax, *u1_3, label=r"$u_1$", dx=0.18)
    draw_u_node(ax, *u2_3, label=r"$u_2$", dx=0.18)
    ax.text(6.34, 4.53, r"del $u_0 w_0$ + both bic.", fontsize=7.1, color=MUTED, ha="center", va="center")

    draw_arrow(ax, (6.98, 5.18), (7.26, 5.18), color=AMBER, lw=1.3, mutation_scale=9)

    x_3, y_3 = (7.52, 5.40), (7.96, 4.96)
    for ex, ey in [(7.36, 5.64), (7.74, 5.64)]:
        ax.plot([x_3[0], ex], [x_3[1], ey], color=NAVY_MID, lw=1.05, zorder=3)
    for ex, ey in [(7.74, 4.74), (8.10, 4.74)]:
        ax.plot([y_3[0], ex], [y_3[1], ey], color=NAVY_MID, lw=1.05, zorder=3)
    ax.plot([x_3[0], y_3[0]], [x_3[1], y_3[1]], color=GRAY_BORDER, lw=1.15, ls=":", zorder=3)
    draw_u_node(ax, *x_3, label=r"$x$", dx=-0.18, color=AMBER)
    draw_w_node(ax, *y_3, label=r"$y$", dx=0.18, edgecolor=AMBER, facecolor=AMBER_LIGHT)
    ax.text(7.74, 4.53, r"$x \in U_H,\; y \in W_H$", fontsize=7.3, color=MUTED, ha="center", va="center")

    # ==========================================================================
    # PANEL (b): Decision Tree of hbicBoth_strong (y = 0.06 .. 4.02)
    # ==========================================================================
    draw_box(ax, 0.06, 0.06, 8.28, 3.96, facecolor=GRAY_BG, edgecolor=GRAY_BORDER, lw=0.9, rounding=0.09, zorder=0)
    ax.text(0.22, 3.82, "(b) Double-Bicontraction Lifting Tree  (hbicBoth_strong : H → G)",
            fontsize=9.3, fontweight="bold", color=NAVY, ha="left", va="center")

    # Root node (wider for generous padding)
    draw_box(ax, 1.75, 3.04, 4.90, 0.56, facecolor=NAVY, edgecolor=NAVY, lw=1.0, rounding=0.06)
    ax.text(4.20, 3.40, "StrongPfaffianDichotomyAt H", fontsize=8.8, fontweight="bold", color=WHITE, ha="center", va="center", family="monospace")
    ax.text(4.20, 3.18, "H = bicBothGraph G   with contracted vertices   x ∈ U_H,  y ∈ W_H", fontsize=7.5, color="#DCE7F3", ha="center", va="center")

    # Level 1 Left: Case A (x=0.20..2.32, w=2.12)
    draw_box(ax, 0.20, 1.84, 2.12, 0.86, facecolor=TEAL_LIGHT, edgecolor=TEAL, lw=1.15, rounding=0.06)
    ax.text(1.26, 2.52, "Case A: Trisector T", fontsize=8.4, fontweight="bold", color=TEAL, ha="center", va="center")
    ax.text(1.26, 2.31, "BicBoth_CaseA.lean", fontsize=7.4, color=CHARCOAL, ha="center", va="center", family="monospace")
    ax.text(1.26, 2.13, f"({c_caseA:,} lines)", fontsize=7.1, color=MUTED, ha="center", va="center")
    ax.text(1.26, 1.96, "4-sum / trisector lifting", fontsize=7.4, color=CHARCOAL, ha="center", va="center")

    # Level 1 Right: Case B (x=3.30..7.40, w=4.10)
    draw_box(ax, 3.30, 2.06, 4.10, 0.58, facecolor=NAVY_LIGHT, edgecolor=NAVY, lw=1.15, rounding=0.06)
    ax.text(5.35, 2.45, "Case B: SphereBipMap M on H", fontsize=8.6, fontweight="bold", color=NAVY, ha="center", va="center")
    ax.text(5.35, 2.22, "Branch on adjacency and shared face of x, y in M", fontsize=7.5, color=CHARCOAL, ha="center", va="center")

    # Arrows Root -> Case A, Case B
    draw_arrow(ax, (3.10, 3.04), (1.26, 2.70), color=TEAL, lw=1.25)
    draw_arrow(ax, (4.90, 3.04), (5.35, 2.64), color=NAVY, lw=1.25)

    # Outcome for Case A (y=0.22..1.46, h=1.24)
    draw_box(ax, 0.20, 0.22, 2.12, 1.24, facecolor=WHITE, edgecolor=TEAL, lw=1.05, rounding=0.06)
    ax.text(1.26, 1.28, "Lifted Outcome (G)", fontsize=8.0, fontweight="bold", color=TEAL, ha="center", va="center")
    ax.text(1.26, 1.03, "hcontra_bothCut_m3:", fontsize=7.3, color=CHARCOAL, ha="center", va="center", family="monospace")
    ax.text(1.26, 0.82, "Trisector G (3 matching-", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(1.26, 0.64, "minor pieces)   or", fontsize=7.4, color=CHARCOAL, ha="center", va="center")
    ax.text(1.26, 0.40, "K₃,₃ minor ⊥", fontsize=7.8, fontweight="bold", color=AMBER, ha="center", va="center")
    draw_arrow(ax, (1.26, 1.84), (1.26, 1.46), color=TEAL, lw=1.2)

    # Level 2 Right: Case 7, Case 6, Case 5 (3 columns across x=2.52..8.20)
    # Width each = 1.80, gap = 0.14 -> 2.52..4.32, 4.46..6.26, 6.40..8.20
    c_boxes = [
        (2.52, 1.80, "Case 7: H.adj x y", f"{c_case7:,} lines (2 files)",
         "Cyclic-interval split\non σ around x, y", "SphereBipMap G\n∨  Trisector G", NAVY, WHITE),
        (4.46, 1.80, "Case 6: ¬adj, cofacing", f"{c_case6:,} lines (2 files)",
         "Simultaneous split +\ncofacing edge insert", "SphereBipMap G", NAVY, WHITE),
        (6.40, 1.80, "Case 5: ¬adj, ¬cofac.", f"{c_case5:,} lines (3 files)",
         "No shared face ⇒\nHeawoodGraph minor", "Contradicts hnoH ⊥", AMBER, AMBER_LIGHT),
    ]
    for bx, bw, head, lines_s, mid, out_s, ec, fc in c_boxes:
        cx = bx + bw / 2
        draw_box(ax, bx, 0.22, bw, 1.44, facecolor=fc, edgecolor=ec, lw=1.15, rounding=0.06)
        ax.text(cx, 1.48, head, fontsize=7.9, fontweight="bold", color=ec, ha="center", va="center")
        ax.text(cx, 1.29, lines_s, fontsize=7.0, color=MUTED, ha="center", va="center")
        ax.text(cx, 0.96, mid, fontsize=7.2, color=CHARCOAL, ha="center", va="center", linespacing=1.28)
        ax.plot([bx + 0.12, bx + bw - 0.12], [0.66, 0.66], color=GRAY_BORDER, lw=0.7, zorder=3)
        ax.text(cx, 0.44, out_s, fontsize=7.5, fontweight="bold", color=ec, ha="center", va="center", linespacing=1.25)
        draw_arrow(ax, (5.35, 2.06), (cx, 1.66), color=ec, lw=1.2)

    out_path = os.path.join(OUT_DIR, "fig2_d5_lifting.pdf")
    fig.savefig(out_path, bbox_inches="tight", pad_inches=0.04)
    plt.close(fig)
    print(f"Saved {out_path}")


# ==============================================================================
# FIGURE 3: Verified Lean 4 Codebase Breakdown (Horizontal Bar Chart)
# ==============================================================================
def make_fig3(counts, total):
    groups = [
        ("Basic + Erdos151 + C1–C4e4 (14 files)",
         sum(v for k, v in counts.items()
             if k in ("MathLean/Basic.lean", "MathLean/Erdos151.lean") or "/C" in k),
         TEAL),
        ("D1  GeneralBraces (1 file)",
         counts["MathLean/Erdos151/D1_GeneralBraces.lean"],
         NAVY_MID),
        ("D2  FourSums (1 file)",
         counts["MathLean/Erdos151/D2_FourSums.lean"],
         NAVY_MID),
        ("D3  BraceGeneration (1 file)",
         counts["MathLean/Erdos151/D3_BraceGeneration.lean"],
         NAVY_MID),
        ("D4  HeawoodSplitter (1 file)",
         counts["MathLean/Erdos151/D4_HeawoodSplitter.lean"],
         NAVY_MID),
        ("D5  Base (1 file)",
         counts["MathLean/Erdos151/D5/Base.lean"],
         NAVY),
        ("D5  BicW (4 files)",
         sum(v for k, v in counts.items() if "/D5/BicW" in k),
         NAVY),
        ("D5  BicBoth (8 files) + D5 top-level",
         sum(v for k, v in counts.items() if "/D5/BicBoth" in k or k.endswith("D5_PfaffianStructure.lean")),
         AMBER),
    ]

    d5_total = sum(v for k, v in counts.items() if "/D5" in k)
    assert sum(g[1] for g in groups) == total

    labels = [g[0] for g in groups]
    values = [g[1] for g in groups]
    colors = [g[2] for g in groups]

    fig, ax = plt.subplots(figsize=(6.3, 3.35))
    y_pos = np.arange(len(groups))

    # Subtle shaded band behind the three D5 bars (indices 5, 6, 7)
    ax.axhspan(4.52, 7.48, facecolor=NAVY_LIGHT, alpha=0.55, zorder=0)

    bars = ax.barh(y_pos, values, height=0.62, color=colors, edgecolor="none", zorder=3)

    ax.invert_yaxis()
    ax.set_yticks(y_pos)
    ax.set_yticklabels(labels, fontsize=7.6, color=CHARCOAL)

    for idx, tick in enumerate(ax.get_yticklabels()):
        if idx >= 5:
            tick.set_fontweight("bold")
            tick.set_color(NAVY if idx < 7 else AMBER)

    ax.set_xlim(0, 62000)
    ax.set_xticks([0, 10000, 20000, 30000, 40000, 50000, 60000])
    ax.set_xticklabels(["0", "10k", "20k", "30k", "40k", "50k", "60k"], fontsize=7.3, color=MUTED)
    ax.set_xlabel("Verified Lean 4 Lines of Code (zero sorry, standard axioms only)", fontsize=7.8, color=CHARCOAL, labelpad=5)

    ax.xaxis.grid(True, linestyle="--", linewidth=0.55, color="#CBD5E1", alpha=0.8, zorder=1)
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color("#94A3B8")
    ax.spines["bottom"].set_color("#94A3B8")

    for idx, (bar, val) in enumerate(zip(bars, values)):
        pct = 100.0 * val / total
        weight = "bold" if idx >= 5 else "normal"
        col = CHARCOAL if idx < 7 else AMBER
        ax.text(val + 800, bar.get_y() + bar.get_height()/2,
                f"{val:,}  ({pct:.1f}%)",
                va="center", ha="left", fontsize=7.2, fontweight=weight, color=col, zorder=4)

    callout = (
        f"Total: {total:,} lines (32 modules)\n"
        f"Phase D5: {d5_total:,} lines ({100.0*d5_total/total:.1f}%)\n"
        f"Pre-D5 (Basic–D4): {total - d5_total:,} ({100.0*(total-d5_total)/total:.1f}%)"
    )
    ax.text(
        0.985, 0.94, callout,
        transform=ax.transAxes,
        va="top", ha="right", fontsize=7.0, color=CHARCOAL,
        linespacing=1.4,
        bbox=dict(boxstyle="round,pad=0.45,rounding_size=0.08",
                  facecolor=WHITE, edgecolor=NAVY, linewidth=0.9),
        zorder=5
    )

    plt.tight_layout(pad=0.35)
    out_path = os.path.join(OUT_DIR, "fig3_codebase_breakdown.pdf")
    fig.savefig(out_path, bbox_inches="tight", pad_inches=0.04)
    plt.close(fig)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    counts, total = compute_counts()
    make_fig1(counts, total)
    make_fig2(counts)
    make_fig3(counts, total)
    print("All 3 figures regenerated successfully.")
