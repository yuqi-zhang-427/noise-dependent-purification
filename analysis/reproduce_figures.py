#!/usr/bin/env python3
"""Reproduce all 7 publication figures (4 Main Figures and 3 Appendix Figures) for
'Noise-Dependent Purification in Projected Quantum Ensembles' directly from the raw
count datasets in ``data/`` and exact analytical / local-noise simulations.

Outputs (written to ``figures/``):
  - fig1_fluctuation_purification_theory.pdf
  - fig2_hardware_self_purification.pdf
  - fig3_noise_location_mechanisms.pdf
  - fig4_lightcone_scaling.pdf
  - fig5_overlap_packing_depth.pdf
  - fig6_replication_diagnostics.pdf
  - fig7_microscopic_local_noise.pdf
"""
from __future__ import annotations

import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Arc, Patch, Rectangle
import numpy as np
from scipy import stats
from scipy.stats import unitary_group

sys.path.insert(0, str(Path(__file__).resolve().parent))
from loaders import (
    REPO_ROOT,
    analyze_branch_filtering_and_scaling,
    analyze_controlled_noise,
    analyze_replication_and_packing,
    load_datasets,
    mean_se,
)

PALETTE = {
    "blue_main": "#0F4D92",
    "blue_sec": "#3775BA",
    "blue_light": "#DCE8F7",
    "green_1": "#DDF3DE",
    "green_2": "#AADCA9",
    "green_3": "#4E9A51",
    "red_1": "#F6CFCB",
    "red_2": "#E9A6A1",
    "red_strong": "#B64342",
    "teal": "#42949E",
    "violet": "#9A4D8E",
    "gold": "#D49B00",
    "gray_dark": "#272727",
    "gray_mid": "#666666",
    "gray_light": "#D4D4D4",
}

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Helvetica", "Arial", "DejaVu Sans"],
    "font.size": 11.0,
    "axes.titlesize": 11.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 11.0,
    "xtick.labelsize": 10.0,
    "ytick.labelsize": 10.0,
    "legend.fontsize": 9.4,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 1.25,
    "xtick.major.width": 1.1,
    "ytick.major.width": 1.1,
    "legend.frameon": False,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "mathtext.fontset": "dejavusans",
})

FIG_DIR = REPO_ROOT / "figures"


def add_panel_label(ax, label: str, x: float = -0.15, y: float = 1.08) -> None:
    ax.text(
        x, y, label, transform=ax.transAxes,
        fontsize=14.5, fontweight="bold", va="top", ha="left",
        color=PALETTE["gray_dark"],
    )


# ---------------------------------------------------------------------------
# Figure 1: Fluctuation-Induced Purification Theory & Two-Copy Phase Map
# ---------------------------------------------------------------------------

def make_fig1(b_res: dict) -> None:
    fig, axes = plt.subplots(1, 3, figsize=(9.4, 3.45), gridspec_kw={"width_ratios": [1.18, 1.02, 1.08]})
    plt.subplots_adjust(wspace=0.40, left=0.03, right=0.945, top=0.86, bottom=0.18)

    # --- Panel a: Quantum Circuit & Branch Signal-Noise Schematic ---
    ax = axes[0]
    ax.set_xlim(-0.2, 10.2)
    ax.set_ylim(0, 10)
    ax.axis("off")
    add_panel_label(ax, "a", x=-0.09, y=1.10)
    ax.set_title("Branch-resolved noise redistribution", pad=10, x=0.54, fontsize=11.0, color=PALETTE["gray_dark"])

    yA, yP = 8.95, 7.35
    ink = PALETTE["gray_dark"]
    ax.text(0.10, yA, r"$A$", ha="left", va="center", fontsize=11.2, fontweight="bold", color=ink)
    ax.text(0.10, yP, r"$P$", ha="left", va="center", fontsize=11.2, fontweight="bold", color=ink)
    ax.plot([0.85, 8.75], [yA, yA], color=ink, lw=1.35, zorder=1)
    ax.plot([0.85, 6.65], [yP, yP], color=ink, lw=1.35, zorder=1)

    ax.add_patch(Rectangle((1.55, 6.75), 1.65, 2.80, facecolor="#EAF2FB", edgecolor=PALETTE["blue_main"], lw=1.35, zorder=2))
    ax.text(2.375, 8.15, r"$U$", ha="center", va="center", fontsize=12.2, fontweight="bold", color=PALETTE["blue_main"], zorder=3)

    ax.add_patch(Rectangle((3.90, 6.75), 2.15, 2.80, facecolor="#FBEAE8", edgecolor=PALETTE["red_strong"], lw=1.3, ls="--", zorder=2))
    ax.text(4.975, 8.15, r"$\mathcal{E}_{AP}(\epsilon)$", ha="center", va="center", fontsize=10.6, fontweight="bold", color=PALETTE["red_strong"], zorder=3)

    mx, my, mw, mh = 6.65, 6.75, 1.15, 1.15
    ax.add_patch(Rectangle((mx, my), mw, mh, facecolor="white", edgecolor=ink, lw=1.3, zorder=3))
    ax.add_patch(Arc((mx + mw / 2, my + 0.25), 0.74, 0.74, angle=0, theta1=0, theta2=180, color=ink, lw=1.15, zorder=4))
    ax.annotate("", xy=(mx + mw / 2 + 0.30, my + 0.90), xytext=(mx + mw / 2, my + 0.25),
                arrowprops=dict(arrowstyle="-|>", color=ink, lw=1.1, shrinkA=0, shrinkB=0, mutation_scale=8.0), zorder=5)
    ax.plot([mx + mw, 8.75], [yP + 0.06, yP + 0.06], color=ink, lw=1.0, zorder=1)
    ax.plot([mx + mw, 8.75], [yP - 0.06, yP - 0.06], color=ink, lw=1.0, zorder=1)
    ax.text(8.95, yA, r"$\rho_s$", ha="left", va="center", fontsize=11.6, fontweight="bold", color=PALETTE["blue_main"])
    ax.text(8.95, yP, r"$s$", ha="left", va="center", fontsize=11.4, fontweight="bold", color=ink)

    y0, h_noise, bw = 1.72, 0.68, 0.62
    ax.plot([0.30, 4.45], [y0, y0], color=ink, lw=1.25, zorder=3)
    ax.plot([5.30, 9.65], [y0, y0], color=ink, lw=1.25, zorder=3)
    ax.plot([0.30, 9.65], [y0 + h_noise, y0 + h_noise], color=PALETTE["red_strong"], lw=0.95, ls=":", alpha=0.75, zorder=1)

    ax.text(2.35, 6.02, r"Flat ($V = 0$)", ha="center", va="center", fontsize=10.5, fontweight="bold", color=PALETTE["gray_dark"])
    for xb in [0.78, 1.80, 2.82, 3.84]:
        ax.add_patch(Rectangle((xb - bw / 2, y0), bw, h_noise, facecolor=PALETTE["red_2"], edgecolor=PALETTE["red_strong"], lw=0.8, zorder=2))
        ax.add_patch(Rectangle((xb - bw / 2, y0 + h_noise), bw, 1.58, facecolor=PALETTE["blue_sec"], edgecolor=ink, lw=0.8, alpha=0.85, zorder=2))
    ax.text(2.15, 1.15, r"$g_s = 1,\; w_s = 1 - \epsilon$", ha="center", va="center", fontsize=9.1, color=PALETTE["gray_mid"])

    ax.text(7.52, 6.02, r"Fluctuating ($V > 0$)", ha="center", va="center", fontsize=10.5, fontweight="bold", color=PALETTE["blue_main"])
    for xb, sh in zip([5.88, 6.98, 8.08, 9.18], [0.22, 0.85, 1.58, 2.42]):
        ax.add_patch(Rectangle((xb - bw / 2, y0), bw, h_noise, facecolor=PALETTE["red_2"], edgecolor=PALETTE["red_strong"], lw=0.8, zorder=2))
        col_sig = PALETTE["green_3"] if sh > 1.75 else (PALETTE["red_strong"] if sh < 0.45 else PALETTE["blue_main"])
        ax.add_patch(Rectangle((xb - bw / 2, y0 + h_noise), bw, sh, facecolor=col_sig, edgecolor=ink, lw=0.8, alpha=0.88, zorder=2))
    ax.text(5.88, y0 + h_noise + 0.34, r"$g < 1$", ha="center", va="bottom", fontsize=9.8, fontweight="bold", color=PALETTE["red_strong"])
    ax.text(9.18, y0 + h_noise + 2.52, r"$g > 1$", ha="center", va="bottom", fontsize=9.8, fontweight="bold", color="#1F5E24")
    ax.text(7.72, 1.15, r"Noise $\epsilon/D_P$, uneven $g_s$", ha="center", va="center", fontsize=9.1, color=PALETTE["gray_mid"])

    ax.add_patch(Rectangle((0.30, 4.78), 0.38, 0.32, facecolor=PALETTE["blue_sec"], edgecolor=ink, lw=0.75))
    ax.text(0.80, 4.94, "Signal", ha="left", va="center", fontsize=9.8, color=ink)
    ax.add_patch(Rectangle((2.50, 4.78), 0.38, 0.32, facecolor=PALETTE["red_2"], edgecolor=PALETTE["red_strong"], lw=0.75))
    ax.text(3.00, 4.94, "Noise", ha="left", va="center", fontsize=9.8, color=ink)
    ax.text(5.0, 0.25, r"$\mathbb{E}[w] = 1 - \epsilon$ (fixed),  $\Delta\overline{\psi}_\epsilon = \mathrm{Var}(w) > 0$",
            ha="center", va="center", fontsize=10.1, fontweight="bold", color=ink)

    # --- Panel b: Gain-Dependent Conditional Purity ---
    ax = axes[1]
    add_panel_label(ax, "b", x=-0.20, y=1.10)
    ax.set_title("Gain-dependent conditional purity", pad=10, fontsize=11.0, color=PALETTE["gray_dark"])

    ax.axvspan(0.0, 1.0, color=PALETTE["red_1"], alpha=0.24, zorder=0)
    ax.axvspan(1.0, 3.0, color=PALETTE["green_1"], alpha=0.26, zorder=0)
    ax.axvline(1.0, color=PALETTE["gray_mid"], lw=1.1, ls="--", zorder=1)

    g_grid = np.linspace(0.0, 3.0, 300)
    d_a = 8.0
    for eps, col in [(0.05, PALETTE["teal"]), (0.15, PALETTE["blue_main"]), (0.30, PALETTE["violet"])]:
        w = ((1.0 - eps) * g_grid) / ((1.0 - eps) * g_grid + eps)
        pur = w**2 + (1.0 - w**2) / d_a
        ax.plot(g_grid, pur, color=col, lw=2.2, label=rf"$\epsilon = {eps:.2f}$", zorder=3)
        p1 = (1.0 - eps) ** 2 + (1.0 - (1.0 - eps) ** 2) / d_a
        ax.scatter([1.0], [p1], s=40, color="white", edgecolor=col, lw=1.6, zorder=4)

    ax.axhline(1.0 / d_a, color=PALETTE["gray_mid"], lw=1.0, ls=":")
    ax.text(0.56, 0.145, "Noise-dom.\n" + r"($g < 1$)", ha="center", va="bottom",
            fontsize=8.6, color=PALETTE["red_strong"], fontweight="bold", linespacing=1.12)
    ax.text(2.02, 0.17, "Purified ($g > 1$)\n" + r"$\mathrm{SNR}(g) = g\,\mathrm{SNR}(1)$",
            ha="center", va="bottom", fontsize=9.2, color="#1F5E24", fontweight="bold")

    ax.set_xlim(0.0, 3.0)
    ax.set_ylim(0.08, 1.05)
    ax.set_xlabel(r"Ideal branch gain $g_s = D_P p_s$", fontsize=10.8)
    ax.set_ylabel(r"Conditional purity $q(g_s)$ ($D_A = 8$)", fontsize=10.8)
    ax.tick_params(labelsize=9.8)
    ax.legend(loc="lower right", bbox_to_anchor=(0.99, 0.31), handlelength=1.45, fontsize=9.6)

    # --- Panel c: Two-Copy Matched Boost Phase Map ---
    ax = axes[2]
    add_panel_label(ax, "c", x=-0.20, y=1.10)
    ax.set_title(r"Two-copy boost $\Delta W_{\mathrm{match}}^2(\epsilon, V)$", pad=10, fontsize=11.0, color=PALETTE["gray_dark"])

    eps_g = np.linspace(0.005, 0.65, 200)
    v_g = np.linspace(0.0, 1.0, 200)
    ee, vv = np.meshgrid(eps_g, v_g)
    w0_sq = (1.0 - ee) ** 2
    w2 = (w0_sq * (1.0 + vv)) / (1.0 + w0_sq * vv)
    dw2 = w2 - w0_sq

    im = ax.contourf(ee, vv, dw2, levels=20, cmap="YlGnBu")
    cs = ax.contour(ee, vv, dw2, levels=[0.03, 0.08, 0.14], colors=["white", "white", "#FFE066"],
                    linewidths=[1.0, 1.15, 1.35], linestyles=["--", "-", "-"])
    ax.clabel(cs, fmt="%.2f", fontsize=9.4, inline=True, manual=[(0.22, 0.14), (0.43, 0.44), (0.35, 0.77)])

    eps_hw = b_res["calibration"]["eps_pre"]
    v_unb = float(np.mean([r["V"] for r in b_res["compressed"]["magic_unbiased"]]))
    v_hiv = float(np.mean([r["V"] for r in b_res["compressed"]["magic_high_variance"]]))
    ax.axvline(eps_hw, color="#FFE066", lw=1.4, ls=":", zorder=3)
    ax.scatter([eps_hw], [0.02], s=52, marker="s", color=PALETTE["red_strong"], edgecolor="white", lw=0.85, zorder=5, label="Clifford ($V=0$)")
    ax.scatter([eps_hw], [v_unb], s=54, marker="o", color=PALETTE["teal"], edgecolor="white", lw=0.85, zorder=5, label="Unbiased magic")
    ax.scatter([eps_hw], [v_hiv], s=60, marker="D", color="#FFE066", edgecolor=PALETTE["gray_dark"], lw=0.85, zorder=5, label="High-$V$ magic")
    ax.text(eps_hw + 0.02, 0.89, r"$\epsilon_{\mathrm{pre}}=0.145$", color="#272727", fontsize=9.3, fontweight="bold",
            bbox=dict(boxstyle="square,pad=0.16", facecolor="white", edgecolor="none", alpha=0.88))

    cbar = fig.colorbar(im, ax=ax, fraction=0.052, pad=0.035)
    cbar.set_label(r"$W_{\mathrm{match}}^2 - (1-\epsilon)^2$", fontsize=10.4)
    cbar.ax.tick_params(labelsize=9.5)
    ax.set_xlabel(r"Depolarizing strength $\epsilon$", fontsize=10.8)
    ax.set_ylabel(r"Branch-gain variance $V$", fontsize=10.8)
    ax.tick_params(labelsize=9.8)
    ax.set_xlim(0.0, 0.65)
    ax.set_ylim(0.0, 1.0)
    ax.legend(loc="lower right", fontsize=8.9, handletextpad=0.25, markerscale=0.88,
              frameon=True, facecolor="white", edgecolor="none", framealpha=0.88)

    fig.savefig(FIG_DIR / "fig1_fluctuation_purification_theory.pdf", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 2: Pauli-Twirled Hardware Measurements (Branch, Within-Circuit, C(V), Aggregate)
# ---------------------------------------------------------------------------

def make_fig2(b_res: dict) -> None:
    fig, axes = plt.subplots(2, 2, figsize=(9.6, 6.95))
    plt.subplots_adjust(wspace=0.31, hspace=0.41, left=0.078, right=0.985, top=0.935, bottom=0.09)

    iso = b_res["isometric"]
    cal = b_res["calibration"]
    cmp = b_res["compressed"]
    p_post, se_p = cal["P_post"], cal["se_P_post"]
    eps_pre, cl_m2, se_cl = cal["eps_pre"], cal["cl_Q_match"], cal["se_cl_Q_match"]
    d_a, d_p = 8.0, 4.0

    cl_recs = cmp["clifford"]
    unb_recs = cmp["magic_unbiased"]
    hiv_recs = cmp["magic_high_variance"]
    eff_slope = (cmp["g_slope_32"] ** 2) / d_p

    # --- Panel a: 32 Magic Branches ---
    ax = axes[0, 0]
    add_panel_label(ax, "a", x=-0.13, y=1.08)
    ax.set_title("Gain-dependent branch overlap (32 branches)", pad=9, color=PALETTE["gray_dark"])
    ax.axvspan(0.0, 1.0, color=PALETTE["red_1"], alpha=0.25, zorder=0)
    ax.axvspan(1.0, 2.52, color=PALETTE["green_1"], alpha=0.28, zorder=0)
    ax.axvline(1.0, color=PALETTE["gray_mid"], lw=1.0, ls="--", zorder=1)

    def eval_curve(g_arr, pv, cv):
        ep = 1.0 - math.sqrt((cv / pv - 1.0 / d_a) / (1.0 - 1.0 / d_a))
        w = ((1.0 - ep) * g_arr) / ((1.0 - ep) * g_arr + ep)
        return pv * (w**2 + (1.0 - w**2) / d_a)

    g_curve = np.linspace(0.01, 2.50, 300)
    q_curve = eval_curve(g_curve, p_post, cl_m2)
    dp_der = (eval_curve(g_curve, p_post + 1e-5, cl_m2) - q_curve) / 1e-5
    dc_der = (eval_curve(g_curve, p_post, cl_m2 + 1e-5) - q_curve) / 1e-5
    se_curve = np.sqrt((dp_der * se_p) ** 2 + (dc_der * se_cl) ** 2)

    ax.fill_between(g_curve, q_curve - se_curve, q_curve + se_curve, color=PALETTE["blue_sec"], alpha=0.20, zorder=2)
    ax.plot(g_curve, q_curve, color=PALETTE["blue_main"], lw=2.1, label="Calibrated global depol.", zorder=3)
    ax.axhspan(cl_m2 - se_cl, cl_m2 + se_cl, color=PALETTE["red_strong"], alpha=0.14, zorder=1)
    ax.axhline(cl_m2, color=PALETTE["red_strong"], lw=1.3, ls="-.", label=r"Entangled Clifford ($g=1$)", zorder=2)

    gx = np.array([b["g_exact"] for b in cmp["branches_32"]])
    qy = np.array([b["q_obs"] for b in cmp["branches_32"]])
    se = np.array([b["se"] for b in cmp["branches_32"]])
    ax.errorbar(gx, qy, yerr=se, fmt="o", color=PALETTE["blue_main"], markerfacecolor="white",
                markeredgewidth=1.4, markersize=5.2, ecolor=PALETTE["blue_sec"], elinewidth=1.0,
                capsize=2, alpha=0.93, label="32 magic branches (exp.)", zorder=4)

    ax.annotate(r"Top-3 excess $+0.047$" + "\n(structured device noise)", xy=(2.20, 0.785), xytext=(1.42, 0.858),
                ha="center", va="center", fontsize=8.8, color="#1F5E24", fontweight="bold",
                arrowprops=dict(arrowstyle="-|>", color="#1F5E24", lw=1.05))
    ax.text(0.50, 0.162, "Noise domination\n" + r"($g < 1$)", ha="center", va="bottom",
            fontsize=8.6, color=PALETTE["red_strong"], fontweight="bold")
    ax.text(0.04, 0.95, f"Pearson $r = {cmp['branch_pearson_r']:.3f}$\nwRMSE $= {cmp['branch_wrmse']:.3f}$",
            transform=ax.transAxes, va="top", ha="left", fontsize=9.2, color=PALETTE["gray_dark"])
    ax.set_xlim(0.0, 2.52)
    ax.set_ylim(0.14, 0.93)
    ax.set_xlabel(r"Ideal branch gain $g_{s,x} = 2^m p_{s,x}$")
    ax.set_ylabel(r"Bell-SWAP overlap $Q_{\mathrm{obs}}(x, s)$")
    ax.legend(loc="lower right", handlelength=1.5, fontsize=8.9)

    # --- Panel b: Within-Circuit Branch Differentiation ---
    ax = axes[0, 1]
    add_panel_label(ax, "b", x=-0.13, y=1.08)
    ax.set_title("Within-circuit branch differentiation", pad=9, color=PALETTE["gray_dark"])

    def lo_hi(rec):
        if rec["mode"] == "magic":
            return float(rec["q_br"][int(np.argmin(rec["g_exact"]))]), float(rec["q_br"][int(np.argmax(rec["g_exact"]))])
        return float(np.min(rec["q_br"])), float(np.max(rec["q_br"]))

    for r in unb_recs:
        lo, hi = lo_hi(r)
        ax.plot([0.0, 1.0], [lo, hi], "-", color=PALETTE["teal"], lw=1.6, alpha=0.82, zorder=2)
    for r in hiv_recs:
        lo, hi = lo_hi(r)
        ax.plot([0.0, 1.0], [lo, hi], "-", color=PALETTE["blue_main"], lw=1.9, alpha=0.88, zorder=3)

    ax.scatter([0.0] * len(unb_recs), [lo_hi(r)[0] for r in unb_recs], s=42, color="white", edgecolor=PALETTE["teal"], lw=1.5, zorder=4)
    ax.scatter([1.0] * len(unb_recs), [lo_hi(r)[1] for r in unb_recs], s=42, color=PALETTE["teal"], edgecolor="white", lw=0.7, zorder=4, label="Unbiased magic (4 inst.)")
    ax.scatter([0.0] * len(hiv_recs), [lo_hi(r)[0] for r in hiv_recs], s=48, marker="D", color="white", edgecolor=PALETTE["blue_main"], lw=1.5, zorder=5)
    ax.scatter([1.0] * len(hiv_recs), [lo_hi(r)[1] for r in hiv_recs], s=48, marker="D", color=PALETTE["blue_main"], edgecolor="white", lw=0.7, zorder=5, label="High-$V$ magic (4 inst.)")

    ax.axvline(1.5, color=PALETTE["gray_light"], lw=1.1, ls="--", zorder=1)
    for r in cl_recs:
        lo, hi = lo_hi(r)
        ax.plot([2.0, 3.0], [lo, hi], "-", color=PALETTE["red_2"], lw=1.5, alpha=0.90, zorder=2)
    ax.scatter([2.0] * len(cl_recs), [lo_hi(r)[0] for r in cl_recs], s=38, marker="s", color="white", edgecolor=PALETTE["red_strong"], lw=1.4, zorder=4)
    ax.scatter([3.0] * len(cl_recs), [lo_hi(r)[1] for r in cl_recs], s=38, marker="s", color=PALETTE["red_strong"], edgecolor="white", lw=0.7, zorder=4, label="Clifford control (6 inst.)")

    ax.text(0.50, 0.905, "8/8 magic circuits rising\n" + r"mean $\Delta Q = +0.274 \pm 0.042$",
            ha="center", va="top", fontsize=9.1, fontweight="bold", color=PALETTE["blue_main"])
    ax.text(2.50, 0.905, "Clifford ($V=0$) spread\n" + r"$0.043 \pm 0.015$ (noise floor)",
            ha="center", va="top", fontsize=9.1, color=PALETTE["red_strong"])
    ax.set_xlim(-0.32, 3.32)
    ax.set_ylim(0.28, 0.935)
    ax.set_xticks([0.0, 1.0, 2.0, 3.0])
    ax.set_xticklabels(["Lowest-$g$\nbranch", "Highest-$g$\nbranch", "Min\nbranch", "Max\nbranch"], fontsize=9.6)
    ax.set_ylabel(r"Branch overlap $Q_{\mathrm{obs}}(s)$")
    ax.legend(loc="lower right", handletextpad=0.35, fontsize=8.8)

    # --- Panel c: Matching Probability Scaling ---
    ax = axes[1, 0]
    add_panel_label(ax, "c", x=-0.13, y=1.08)
    ax.set_title("Matching probability scaling & gain contraction", pad=9, color=PALETTE["gray_dark"])

    lr = cmp["c_vs_v_reg"]
    v_line = np.linspace(-0.02, 0.74, 100)
    ax.plot(v_line, (1.0 + (1.0 - eps_pre) ** 2 * v_line) / d_p, color=PALETTE["blue_sec"], lw=1.8, ls="--",
            label=r"Global depol. (slope $0.1827$)", zorder=2)
    ax.plot(v_line, 0.25 + eff_slope * v_line, color=PALETTE["teal"], lw=1.8, ls=":",
            label=rf"Eff. contraction ($\alpha^2/4 = {eff_slope:.4f}$)", zorder=2)
    ax.plot(v_line, lr.intercept + lr.slope * v_line, color=PALETTE["gray_dark"], lw=1.45, alpha=0.82,
            label=rf"Linear fit ($r = {lr.rvalue:.4f}$)", zorder=2)

    ax.scatter([r["V"] for r in cl_recs], [r["C"] for r in cl_recs], s=44, marker="s", color=PALETTE["red_strong"], edgecolor="white", lw=0.6, label="Clifford ($V=0$)", zorder=4)
    ax.scatter([r["V"] for r in unb_recs], [r["C"] for r in unb_recs], s=46, marker="o", color=PALETTE["teal"], edgecolor="white", lw=0.6, label="Unbiased magic", zorder=4)
    ax.scatter([r["V"] for r in hiv_recs], [r["C"] for r in hiv_recs], s=52, marker="D", color=PALETTE["blue_main"], edgecolor="white", lw=0.6, label="High-$V$ magic", zorder=5)

    ax.text(0.04, 0.94, f"Intercept $= {lr.intercept:.4f} \\pm {lr.intercept_stderr:.4f}$\n"
                        f"Slope $= {lr.slope:.4f} \\pm {lr.stderr:.4f}$ ($-8.6\\%$)",
            transform=ax.transAxes, va="top", ha="left", fontsize=9.0, color=PALETTE["gray_dark"])
    ax.set_xlim(-0.04, 0.75)
    ax.set_ylim(0.232, 0.388)
    ax.set_xlabel(r"Ideal gain variance $V = \mathrm{Var}_s(g_s)$")
    ax.set_ylabel(r"Matching probability $C$")
    ax.legend(loc="lower right", handletextpad=0.35, markerscale=0.92, fontsize=8.5, labelspacing=0.25)

    # --- Panel d: Isometric Control + Born vs. Matched Overlap ---
    ax = axes[1, 1]
    add_panel_label(ax, "d", x=-0.13, y=1.08)
    ax.set_title("Isometric control, Born, & matched overlap", pad=9, color=PALETTE["gray_dark"])

    m0_x = [0.0, 0.72]
    m0_means = [iso["cliff_mean"], iso["magic_mean"]]
    m0_ses = [iso["cliff_se"], iso["magic_se"]]
    ax.bar(m0_x, m0_means, width=0.56, color=[PALETTE["red_2"], PALETTE["blue_sec"]], edgecolor=PALETTE["gray_dark"], lw=0.9, alpha=0.88, zorder=2)
    ax.errorbar(m0_x, m0_means, yerr=m0_ses, fmt="none", ecolor=PALETTE["gray_dark"], elinewidth=1.2, capsize=3, zorder=4)
    for px, vals in zip(m0_x, [[r["overlap"] for r in iso["clifford"]], [r["overlap"] for r in iso["magic"]]]):
        ax.scatter(px + np.linspace(-0.14, 0.14, len(vals)), vals, s=14, color="white", edgecolor=PALETTE["gray_dark"], lw=0.7, zorder=5)

    ax.axvline(1.30, color=PALETTE["gray_light"], lw=1.1, ls="--")

    centers = np.array([2.05, 3.15, 4.25])
    w_bar = 0.36
    groups = [cl_recs, unb_recs, hiv_recs]
    born_m = [mean_se([r["Q_born"] for r in g])[0] for g in groups]
    born_se = [mean_se([r["Q_born"] for r in g])[1] for g in groups]
    born_pr = [float(np.mean([r["Q_born_pred"] for r in g])) for g in groups]
    mat_m = [mean_se([r["Q_match"] for r in g])[0] for g in groups]
    mat_se = [mean_se([r["Q_match"] for r in g])[1] for g in groups]
    mat_pr = [float(np.mean([r["Q_match_pred"] for r in g])) for g in groups]

    ax.bar(centers - w_bar / 2, born_m, width=w_bar, color=[PALETTE["red_1"], "#A5D6DA", "#8AB4E1"], edgecolor=PALETTE["gray_dark"], lw=0.9, hatch="///", alpha=0.92, zorder=2)
    ax.bar(centers + w_bar / 2, mat_m, width=w_bar, color=[PALETTE["red_strong"], PALETTE["teal"], PALETTE["blue_main"]], edgecolor=PALETTE["gray_dark"], lw=0.9, alpha=0.90, zorder=2)
    ax.errorbar(centers - w_bar / 2, born_m, yerr=born_se, fmt="none", ecolor=PALETTE["gray_dark"], elinewidth=1.15, capsize=2.8, zorder=4)
    ax.errorbar(centers + w_bar / 2, mat_m, yerr=mat_se, fmt="none", ecolor=PALETTE["gray_dark"], elinewidth=1.15, capsize=2.8, zorder=4)
    ax.scatter(centers[1:] - w_bar / 2, born_pr[1:], s=34, marker="D", color="#FFE066", edgecolor=PALETTE["gray_dark"], lw=0.85, zorder=6)
    ax.scatter(centers[1:] + w_bar / 2, mat_pr[1:], s=34, marker="D", color="#FFE066", edgecolor=PALETTE["gray_dark"], lw=0.85, zorder=6)

    ax.text(0.36, 0.952, r"$m=0$ (6 qubits)" + "\n" + r"$\Delta = -0.005$", ha="center", va="top", fontsize=8.8, color=PALETTE["gray_dark"])
    ax.text(3.15, 0.952, r"$m=2$ (10 qubits, locked)", ha="center", va="top", fontsize=9.2, fontweight="bold", color=PALETTE["gray_dark"])
    ax.annotate(r"Matched $+0.075$" + "\n" + r"Born $+0.018$ (pred. $+0.006$)", xy=(4.25 + w_bar / 2, 0.735), xytext=(3.05, 0.858),
                ha="center", va="center", fontsize=8.8, fontweight="bold", color=PALETTE["blue_main"],
                arrowprops=dict(arrowstyle="-|>", color=PALETTE["blue_main"], lw=1.05))

    ax.set_xticks([0.0, 0.72, 2.05, 3.15, 4.25])
    ax.set_xticklabels(["Cliff.", "Magic", "Cliff.\n($V=0$)", "Magic\n(unb.)", "Magic\n(high $V$)"], fontsize=9.3)
    ax.set_ylabel(r"Aggregate Bell-SWAP overlap $Q_{\mathrm{obs}}$")
    ax.set_ylim(0.54, 0.975)
    leg_handles = [
        Patch(facecolor="#D0D0D0", edgecolor=PALETTE["gray_dark"], hatch="///", label="Born-weighted overlap"),
        Patch(facecolor="#555555", edgecolor=PALETTE["gray_dark"], label="Matched overlap"),
        Line2D([0], [0], marker="D", color="none", markerfacecolor="#FFE066", markeredgecolor=PALETTE["gray_dark"], markersize=6.0, label="Calibrated prediction"),
    ]
    ax.legend(handles=leg_handles, loc="lower left", bbox_to_anchor=(0.01, 0.01), fontsize=8.4, handlelength=1.4,
              frameon=True, facecolor="white", edgecolor="none", framealpha=0.90)

    fig.savefig(FIG_DIR / "fig2_hardware_self_purification.pdf", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 3: 8-Qubit Controlled-Noise Mechanisms & Single-Copy Tomography
# ---------------------------------------------------------------------------

def make_fig3(c_res: dict) -> None:
    cfgs = c_res["configs"]
    tomo = c_res["tomography"]

    fig, axes = plt.subplots(2, 2, figsize=(9.6, 6.85))
    plt.subplots_adjust(wspace=0.31, hspace=0.41, left=0.078, right=0.985, top=0.935, bottom=0.095)

    # --- Panel a: Noise-Location Switch ---
    ax = axes[0, 0]
    add_panel_label(ax, "a", x=-0.13, y=1.08)
    ax.set_title(r"Noise-location switch ($V = 1$, $\epsilon = 1/3$)", pad=10, color=PALETTE["gray_dark"])

    keys_a = ["profile_B_native", "profile_B_joint", "profile_B_data_only", "profile_B_ancilla_only"]
    labels_a = ["Native\n($\\epsilon = 0$)", "Joint\n($A \\cup P$)", "Data-only\n($A$ only)", "Ancilla-only\n($P$ only)"]
    cols_a = [PALETTE["gray_mid"], PALETTE["blue_main"], PALETTE["red_strong"], PALETTE["teal"]]
    cols_lt = ["#DCDCDC", "#90B4DF", "#E9A6A1", "#9FD0D5"]

    born_a = [cfgs[k]["Q_born_mean"] for k in keys_a]
    born_se = [cfgs[k]["Q_born_se"] for k in keys_a]
    mat_a = [cfgs[k]["Q_match_mean"] for k in keys_a]
    mat_se = [cfgs[k]["Q_match_se"] for k in keys_a]
    d_a = [cfgs[k]["D_mean"] for k in keys_a]

    xs = np.arange(len(keys_a))
    w = 0.35
    for i in range(len(keys_a)):
        ax.bar(xs[i] - w / 2, born_a[i], width=w, color=cols_lt[i], edgecolor=PALETTE["gray_dark"], lw=0.95, hatch="///", zorder=3)
        ax.bar(xs[i] + w / 2, mat_a[i], width=w, color=cols_a[i], edgecolor=PALETTE["gray_dark"], lw=0.95, zorder=3)
        ax.errorbar(xs[i] - w / 2, born_a[i], yerr=born_se[i], fmt="none", ecolor=PALETTE["gray_dark"], elinewidth=1.1, capsize=2.8, zorder=5)
        ax.errorbar(xs[i] + w / 2, mat_a[i], yerr=mat_se[i], fmt="none", ecolor=PALETTE["gray_dark"], elinewidth=1.1, capsize=2.8, zorder=5)
        top_y = max(born_a[i] + born_se[i], mat_a[i] + mat_se[i]) + 0.018
        ax.text(xs[i], top_y, f"$D={d_a[i]:+.3f}$", ha="center", va="bottom", fontsize=8.9, fontweight="bold",
                color=cols_a[i] if i > 0 else PALETTE["gray_dark"])

    dj_m = mat_a[1] - mat_a[2]
    y_br = max(mat_a[1], mat_a[2]) + 0.125
    ax.plot([1 + w / 2, 1 + w / 2, 2 + w / 2, 2 + w / 2],
            [mat_a[1] + mat_se[1] + 0.072, y_br, y_br, mat_a[2] + mat_se[2] + 0.072],
            color=PALETTE["blue_main"], lw=1.15)
    ax.text(1.5 + w / 2, y_br + 0.014, f"Joint > Data: ${dj_m:+.3f}$\n" + r"$K_{\mathrm{Joint}} \approx K_{\mathrm{Data}}$ ($0.7\%$ diff.)",
            ha="center", va="bottom", fontsize=8.8, fontweight="bold", color=PALETTE["blue_main"])

    ax.set_xticks(xs)
    ax.set_xticklabels(labels_a, fontsize=9.6)
    ax.set_ylim(0.32, 1.06)
    ax.set_ylabel(r"Bell-SWAP overlap $Q_{\mathrm{obs}}$")
    h_leg = [
        Patch(facecolor="#D0D0D0", edgecolor=PALETTE["gray_dark"], hatch="///", label="Born-weighted overlap"),
        Patch(facecolor=PALETTE["blue_main"], edgecolor=PALETTE["gray_dark"], label="Matched overlap"),
    ]
    ax.legend(handles=h_leg, loc="lower left", fontsize=8.9, handlelength=1.45, frameon=True, facecolor="white", edgecolor="none", framealpha=0.90)

    # --- Panel b: Paired (C, Q) Trade-Off ---
    ax = axes[0, 1]
    add_panel_label(ax, "b", x=-0.13, y=1.08)
    ax.set_title(r"Paired $(C, Q)$ trade-off (Profile $B$, $\epsilon = 1/3$)", pad=10, color=PALETTE["gray_dark"])

    joint_s = cfgs["profile_B_joint"]["instances"]
    data_s = cfgs["profile_B_data_only"]["instances"]
    k0_mean, k0_se = cfgs["profile_B_native"]["K_mean"], cfgs["profile_B_native"]["K_se"]
    kj_mean, kj_se = cfgs["profile_B_joint"]["K_mean"], cfgs["profile_B_joint"]["K_se"]
    kd_mean, kd_se = cfgs["profile_B_data_only"]["K_mean"], cfgs["profile_B_data_only"]["K_se"]

    c_grid = np.linspace(0.315, 0.505, 200)
    k_pred, k_pred_se = (4.0 / 9.0) * k0_mean, (4.0 / 9.0) * k0_se
    ax.fill_between(c_grid, 0.25 + (k_pred - k_pred_se) / c_grid, 0.25 + (k_pred + k_pred_se) / c_grid, color=PALETTE["gray_mid"], alpha=0.18, zorder=1)
    ax.plot(c_grid, 0.25 + k_pred / c_grid, ls="--", lw=1.7, color=PALETTE["gray_dark"], zorder=2, label=r"Disjoint native baseline: $1/4 + (4/9)K_0 / C$")

    for rj, rd in zip(joint_s, data_s):
        ax.plot([rj["C"], rd["C"]], [rj["Q_match"], rd["Q_match"]], ls=":", lw=1.15, color=PALETTE["gray_mid"], alpha=0.85, zorder=2)

    ax.errorbar([r["C"] for r in joint_s], [r["Q_match"] for r in joint_s],
                xerr=[r["C_shot_se"] for r in joint_s], yerr=[r["Q_match_shot_se"] for r in joint_s],
                fmt="o", color=PALETTE["blue_main"], markerfacecolor=PALETTE["blue_main"], markeredgecolor="white",
                markeredgewidth=0.9, markersize=6.6, ecolor=PALETTE["blue_sec"], elinewidth=1.15, capsize=2.4,
                label=r"Joint ($A \cup P$, 3 instances)", zorder=5)
    ax.errorbar([r["C"] for r in data_s], [r["Q_match"] for r in data_s],
                xerr=[r["C_shot_se"] for r in data_s], yerr=[r["Q_match_shot_se"] for r in data_s],
                fmt="s", color=PALETTE["red_strong"], markerfacecolor=PALETTE["red_strong"], markeredgecolor="white",
                markeredgewidth=0.9, markersize=6.2, ecolor=PALETTE["red_strong"], elinewidth=1.15, capsize=2.4,
                label=r"Data-only ($A$ only, 3 instances)", zorder=5)

    ax.text(0.412, 0.594, "paired instances", ha="center", va="center", rotation=-26, fontsize=8.8, color=PALETTE["gray_mid"], style="italic")
    ax.text(0.96, 0.95, f"$K_{{\\mathrm{{Joint}}}} = {kj_mean:.4f} \\pm {kj_se:.4f}$\n"
                        f"$K_{{\\mathrm{{Data}}}} = {kd_mean:.4f} \\pm {kd_se:.4f}$\n"
                        f"$(4/9)K_0 = {k_pred:.4f} \\pm {k_pred_se:.4f}$",
            transform=ax.transAxes, ha="right", va="top", fontsize=9.0, color=PALETTE["gray_dark"],
            bbox=dict(boxstyle="round,pad=0.26", facecolor="white", edgecolor=PALETTE["gray_light"], alpha=0.93))

    ax.set_xlim(0.312, 0.508)
    ax.set_ylim(0.495, 0.702)
    ax.set_xlabel(r"Matching probability $C$")
    ax.set_ylabel(r"Matched Bell-SWAP overlap $Q_{\mathrm{obs}}$")
    ax.legend(loc="lower left", fontsize=8.7, handlelength=1.55, frameon=True, facecolor="white", edgecolor="none", framealpha=0.92)

    # --- Panel c: Equal-Variance Comparison ---
    ax = axes[1, 0]
    add_panel_label(ax, "c", x=-0.13, y=1.08)
    ax.set_title(r"Equal-variance comparison ($V = 1$, Joint $\epsilon = 1/3$)", pad=10, color=PALETTE["gray_dark"])

    keys_c = ["clifford_joint", "profile_A_joint", "profile_B_joint"]
    labels_c = ["Flat Cliff.\n($V = 0$)", "Profile A\n($V=1, g_{\\min}\\!\\approx\\!0$)", "Profile B\n($V=1, g_{\\min}>0$)"]
    cols_c = [PALETTE["red_strong"], PALETTE["teal"], PALETTE["blue_main"]]
    cols_c_lt = ["#E9A6A1", "#9FD0D5", "#90B4DF"]

    xb = np.arange(len(keys_c))
    for i, k in enumerate(keys_c):
        ax.bar(xb[i] - w / 2, cfgs[k]["Q_born_mean"], width=w, color=cols_c_lt[i], edgecolor=PALETTE["gray_dark"], lw=0.95, hatch="///", zorder=3)
        ax.bar(xb[i] + w / 2, cfgs[k]["Q_match_mean"], width=w, color=cols_c[i], edgecolor=PALETTE["gray_dark"], lw=0.95, zorder=3)
        ax.errorbar(xb[i] - w / 2, cfgs[k]["Q_born_mean"], yerr=cfgs[k]["Q_born_se"], fmt="none", ecolor=PALETTE["gray_dark"], elinewidth=1.1, capsize=2.8, zorder=5)
        ax.errorbar(xb[i] + w / 2, cfgs[k]["Q_match_mean"], yerr=cfgs[k]["Q_match_se"], fmt="none", ecolor=PALETTE["gray_dark"], elinewidth=1.1, capsize=2.8, zorder=5)
        for inst in cfgs[k]["instances"]:
            ax.scatter([xb[i] - w / 2], [inst["Q_born"]], s=15, color="white", edgecolor=PALETTE["gray_dark"], lw=0.75, zorder=6)
            ax.scatter([xb[i] + w / 2], [inst["Q_match"]], s=15, color="white", edgecolor=PALETTE["gray_dark"], lw=0.75, zorder=6)
        ax.text(xb[i], 0.345, f"$C = {cfgs[k]['C_mean']:.3f}$", ha="center", va="bottom", fontsize=8.8, fontweight="semibold",
                color=PALETTE["gray_dark"], zorder=8,
                bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor=PALETTE["gray_light"], lw=0.65, alpha=0.96))

    avg_ab = 0.5 * (cfgs["profile_A_joint"]["Q_match_mean"] + cfgs["profile_B_joint"]["Q_match_mean"])
    diff_m = cfgs["profile_A_joint"]["Q_match_mean"] - cfgs["profile_B_joint"]["Q_match_mean"]
    diff_b = cfgs["profile_A_joint"]["Q_born_mean"] - cfgs["profile_B_joint"]["Q_born_mean"]
    ax.plot([0.75, 2.42], [avg_ab, avg_ab], ls="--", lw=1.2, color=PALETTE["gray_dark"], zorder=4)
    ax.text(1.48, avg_ab + 0.038, f"Matched diff. (A $-$ B): ${diff_m:+.3f}$\nBorn split (A > B): ${diff_b:+.3f}$",
            ha="center", va="bottom", fontsize=9.0, fontweight="bold", color=PALETTE["blue_main"],
            bbox=dict(boxstyle="round,pad=0.24", facecolor="white", edgecolor=PALETTE["gray_light"], alpha=0.93))
    ax.set_xticks(xb)
    ax.set_xticklabels(labels_c, fontsize=9.5)
    ax.set_ylim(0.32, 0.87)
    ax.set_ylabel(r"Bell-SWAP overlap $Q_{\mathrm{obs}}$")

    # --- Panel d: Single-Copy Pauli Tomography vs. Bell-SWAP ---
    ax = axes[1, 1]
    add_panel_label(ax, "d", x=-0.13, y=1.08)
    ax.set_title(r"Single-copy tomography vs. Bell-SWAP ($\epsilon = 0$)", pad=10, fontsize=10.6, color=PALETTE["gray_dark"])

    t_keys = ["profile_A_native_tomography", "profile_B_native_tomography", "clifford_native_tomography"]
    t_labels = ["Profile A", "Profile B", "Flat Cliff."]
    xc = np.arange(len(t_keys))
    w3 = 0.34
    t_avg = [tomo[k]["avg_born"] for k in t_keys]
    t_c1 = [tomo[k]["copy1_born"] for k in t_keys]
    t_c2 = [tomo[k]["copy2_born"] for k in t_keys]
    t_sw = [tomo[k]["bell_swap_born"] for k in t_keys]

    ax.bar(xc - w3 / 2, t_avg, width=w3, color=PALETTE["teal"], edgecolor=PALETTE["gray_dark"], lw=0.95, alpha=0.85, label=r"Mean $(\mathcal{P}_1 + \mathcal{P}_2)/2$", zorder=3)
    ax.bar(xc + w3 / 2, t_sw, width=w3, color=PALETTE["blue_main"], edgecolor=PALETTE["gray_dark"], lw=0.95, alpha=0.92, label=r"Bell-SWAP $\mathrm{Tr}(\rho^{(1)}\rho^{(2)})$", zorder=3)
    ax.scatter(xc - w3 / 2 - 0.06, t_c1, s=32, color="white", edgecolor=PALETTE["gray_dark"], lw=1.15, marker="o", label="Copy 1 (tomography)", zorder=5)
    ax.scatter(xc - w3 / 2 + 0.06, t_c2, s=32, color=PALETTE["gold"], edgecolor=PALETTE["gray_dark"], lw=1.05, marker="s", label="Copy 2 (tomography)", zorder=5)

    for i in range(len(t_keys)):
        gap_i = t_avg[i] - t_sw[i]
        ax.text(xc[i], max(t_c1[i], t_c2[i], t_sw[i]) + 0.018, f"$\\Delta={gap_i:+.3f}$",
                ha="center", va="bottom", fontsize=9.1, fontweight="bold", color=PALETTE["gray_dark"])

    ax.set_xticks(xc)
    ax.set_xticklabels(t_labels, fontsize=9.8)
    ax.set_ylim(0.50, 1.05)
    ax.set_ylabel("Born-weighted purity / overlap")
    ax.legend(loc="lower left", fontsize=8.8, handlelength=1.45, frameon=True, facecolor="white", edgecolor="none", framealpha=0.92)

    fig.savefig(FIG_DIR / "fig3_noise_location_mechanisms.pdf", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 4: Large-n Ancilla Lightcone Non-Concentration (4--14 Qubits)
# ---------------------------------------------------------------------------

def make_fig4(b_res: dict) -> None:
    fig, axes = plt.subplots(1, 3, figsize=(10.2, 3.70), gridspec_kw={"width_ratios": [1.18, 1.0, 1.06]})
    plt.subplots_adjust(wspace=0.38, left=0.072, right=0.985, top=0.83, bottom=0.18)

    ws = b_res["lightcone"]["width_summary"]
    ds = b_res["lightcone"]["depth_summary"]

    # --- Panel a: Width Scaling ---
    ax = axes[0]
    add_panel_label(ax, "a", x=-0.20, y=1.22)
    ns = np.array([2, 4, 6, 8, 10, 12], dtype=float)
    v_haar = np.array([ws[int(n)]["V_Haar"] for n in ns])
    sh_m = np.array([ws[int(n)]["shallow_mean"] for n in ns])
    sh_se = np.array([ws[int(n)]["shallow_se"] for n in ns])
    dp_m = np.array([ws[int(n)]["deep_mean"] for n in ns])
    dp_se = np.array([ws[int(n)]["deep_se"] for n in ns])
    cl_m = np.array([max(ws[int(n)]["cliff_mean"], 1e-4) for n in ns])

    n_dense = np.linspace(2.0, 12.2, 120)
    ax.plot(n_dense, 3.0 / (2.0 ** (n_dense + 2.0) + 1.0), "--", color=PALETTE["gray_dark"], lw=1.6, label=r"Global Haar $V_{\mathrm{Haar}}(n,2)$", zorder=2)
    ax.errorbar(ns, sh_m, yerr=sh_se, fmt="o-", color=PALETTE["blue_main"], ecolor=PALETTE["blue_sec"], elinewidth=1.3, capsize=3, markersize=5.8, lw=2.1, label=r"Shallow magic ($d=3$, exp.)", zorder=5)
    ax.errorbar(ns, dp_m, yerr=dp_se, fmt="s-", color=PALETTE["teal"], ecolor=PALETTE["teal"], elinewidth=1.2, capsize=2.8, markersize=5.0, lw=1.7, label=r"Deep magic ($d=12$, exp.)", zorder=4)
    ax.plot(ns, cl_m, "^:", color=PALETTE["red_strong"], markersize=5.0, lw=1.4, label=r"Clifford ($d=3$, exp.)", zorder=3)

    ax.annotate("", xy=(12.0, sh_m[-1] * 0.88), xytext=(12.0, v_haar[-1] * 1.25), arrowprops=dict(arrowstyle="<->", color=PALETTE["blue_main"], lw=1.3))
    ax.text(11.65, 0.0082, r"$1{,}633\times$" + "\nHaar", ha="right", va="center", fontsize=9.6, fontweight="bold", color=PALETTE["blue_main"])

    ax.set_yscale("log")
    ax.set_xticks(ns)
    ax.set_xlim(1.5, 12.6)
    ax.set_ylim(5.5e-6, 1.5)
    ax.set_xlabel(r"Physical qubits $n$ (chain $N = n + 2$)")
    ax.set_ylabel(r"Unbiased gain variance $\widehat{V}$")
    ax.legend(loc="lower left", handlelength=1.4, fontsize=8.4, labelspacing=0.22, frameon=True, facecolor="white", edgecolor="none", framealpha=0.88)

    ax_top = ax.twiny()
    ax_top.spines["top"].set_visible(True)
    ax_top.spines["top"].set_linewidth(1.0)
    ax_top.spines["top"].set_color(PALETTE["gray_mid"])
    ax_top.spines["right"].set_visible(False)
    ax_top.set_xlim(ax.get_xlim())
    ax_top.set_xticks(ns)
    ax_top.set_xticklabels([f"{1 << int(n)}" for n in ns], fontsize=9.0, color=PALETTE["gray_mid"])
    ax_top.set_xlabel(r"Physical Hilbert dimension $D_A = 2^n$", fontsize=9.6, color=PALETTE["gray_mid"], labelpad=3)
    ax.text(0.5, 1.28, "Branch fluctuations at finite depth (4–14 qubits)", transform=ax.transAxes, ha="center", va="bottom", fontsize=10.6, fontweight="bold", color=PALETTE["gray_dark"])

    # --- Panel b: Depth Decay (n=6) ---
    ax = axes[1]
    add_panel_label(ax, "b", x=-0.18, y=1.22)
    ax.text(0.5, 1.28, r"Decay with circuit depth ($n=6$, 8 qubits)", transform=ax.transAxes, ha="center", va="bottom", fontsize=10.6, fontweight="bold", color=PALETTE["gray_dark"])
    depths = np.array([2, 3, 4, 6, 8, 12, 16], dtype=float)
    vm = np.array([ds[int(d)]["mean_V_meas"] for d in depths])
    vse = np.array([ds[int(d)]["se_V_meas"] for d in depths])
    ve = np.array([ds[int(d)]["mean_V_exact"] for d in depths])

    ax.axhline(3.0 / 257.0, color=PALETTE["gray_dark"], lw=1.3, ls="--", label=r"$V_{\mathrm{Haar}}(6,2) = 0.0117$", zorder=2)
    ax.plot(depths, ve, "s--", color=PALETTE["violet"], markersize=4.8, lw=1.5, alpha=0.85, label=r"Exact noiseless $V_{\mathrm{exact}}$", zorder=3)
    ax.errorbar(depths, vm, yerr=vse, fmt="o-", color=PALETTE["blue_main"], ecolor=PALETTE["blue_sec"], elinewidth=1.3, capsize=3, markersize=5.6, lw=2.0, label=r"Hardware $\widehat{V}_{\mathrm{meas}}$", zorder=4)
    ax.annotate(r"$50\times$ decay", xy=(16, vm[-1] + 0.008), xytext=(9.6, 0.145), fontsize=9.6, fontweight="bold", color=PALETTE["blue_main"],
                arrowprops=dict(arrowstyle="-|>", color=PALETTE["blue_main"], lw=1.15))
    ax.set_xlim(1.2, 17.0)
    ax.set_ylim(-0.01, 0.43)
    ax.set_xticks([2, 4, 6, 8, 12, 16])
    ax.set_xlabel(r"Circuit depth $d$ (layers)")
    ax.set_ylabel(r"Gain variance $V(d)$")
    ax.legend(loc="upper right", handlelength=1.45, fontsize=9.0)

    # --- Panel c: All 69 Magic Instances Hardware vs. Exact ---
    ax = axes[2]
    add_panel_label(ax, "c", x=-0.18, y=1.22)
    ax.text(0.5, 1.28, "Ancilla marginal fidelity across size", transform=ax.transAxes, ha="center", va="bottom", fontsize=11.0, fontweight="bold", color=PALETTE["gray_dark"])

    cmap_n = {2: "#9A4D8E", 4: "#42949E", 6: "#4E9A51", 8: "#3775BA", 10: "#0F4D92", 12: "#B64342"}
    v_ex_all, v_me_all = [], []
    sh_ratios: dict[int, list[float]] = {int(n): [] for n in ns}
    for n in [2, 4, 6, 8, 10, 12]:
        ex_s = [r["V_exact"] for r in ws[n]["shallow_instances"]]
        me_s = [r["V_meas"] for r in ws[n]["shallow_instances"]]
        ax.scatter(ex_s, me_s, s=34, color=cmap_n[n], edgecolor="white", lw=0.5, label=f"$n={n}$", zorder=4)
        for e, m in zip(ex_s, me_s):
            sh_ratios[n].append(m / e)
            v_ex_all.append(e); v_me_all.append(m)
        for r in ws[n]["deep_instances"]:
            ax.scatter([r["V_exact"]], [r["V_meas"]], s=26, marker="s", facecolors="none", edgecolors=cmap_n[n], lw=1.1, alpha=0.85, zorder=3)
            v_ex_all.append(r["V_exact"]); v_me_all.append(r["V_meas"])
    for d in [2, 4, 6, 8, 16]:
        for r in ds[d]["instances"]:
            ax.scatter([r["V_exact"]], [r["V_meas"]], s=24, marker="^", facecolors="none", edgecolors=PALETTE["gray_mid"], lw=0.9, alpha=0.75, zorder=3)
            v_ex_all.append(r["V_exact"]); v_me_all.append(r["V_meas"])

    r_all = b_res["lightcone"]["r_69"]
    lim_max = max(v_ex_all) * 1.07
    ax.plot([0, lim_max], [0, lim_max], "--", color=PALETTE["gray_mid"], lw=1.1, zorder=1)
    ax.text(0.04, 0.94, f"69 circuits\n$r = {r_all:.4f}$", transform=ax.transAxes, va="top", ha="left", fontsize=9.4, fontweight="bold", color=PALETTE["gray_dark"])
    ax.set_xlim(-0.02, lim_max)
    ax.set_ylim(-0.02, lim_max)
    ax.set_xlabel(r"Ideal gain variance $V_{\mathrm{exact}}$")
    ax.set_ylabel(r"Hardware $\widehat{V}_{\mathrm{meas}}$")
    ax.legend(loc="upper left", bbox_to_anchor=(0.01, 0.76), ncol=2, fontsize=8.3, handletextpad=0.1, columnspacing=0.45, markerscale=0.90)

    ax_ins = ax.inset_axes([0.58, 0.12, 0.40, 0.31])
    ax_ins.set_facecolor("white")
    rat_means = [mean_se(sh_ratios[int(n)])[0] for n in ns]
    rat_ses = [mean_se(sh_ratios[int(n)])[1] for n in ns]
    ax_ins.axhline(1.0, color=PALETTE["gray_light"], lw=0.95, ls="--")
    ax_ins.errorbar(ns, rat_means, yerr=rat_ses, fmt="o-", color=PALETTE["blue_main"], markersize=3.8, lw=1.3, capsize=2.0)
    ax_ins.set_ylim(0.75, 1.08)
    ax_ins.set_xticks([2, 6, 12])
    ax_ins.tick_params(labelsize=8.0, length=2.4)
    ax_ins.set_xlabel(r"$n$", fontsize=8.4, labelpad=1)
    ax_ins.set_ylabel(r"$\widehat{V}/V_{\mathrm{ex}}$", fontsize=8.4, labelpad=1)
    ax_ins.set_title(r"$d=3$ ratio", fontsize=8.2, fontweight="bold", pad=2)

    fig.savefig(FIG_DIR / "fig4_lightcone_scaling.pdf", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 5 (Appendix): Targeted Pairwise Overlap Delocalization & Depth Sweep
# ---------------------------------------------------------------------------

def make_fig5(r_res: dict) -> None:
    fig, axes = plt.subplots(1, 3, figsize=(10.4, 3.70), gridspec_kw={"width_ratios": [1.12, 1.08, 1.04]})
    plt.subplots_adjust(wspace=0.38, left=0.068, right=0.985, top=0.87, bottom=0.18)

    # --- Panel a: Virtual-T Transition ---
    ax = axes[0]
    add_panel_label(ax, "a", x=-0.18, y=1.10)
    ax.set_title("Targeted worst-pair transition (8 qubits)", pad=10, fontsize=10.6, color=PALETTE["gray_dark"])
    settings = ["NT_0", "NT_1", "NT_2", "NT_3", "NT_4", "NT_8", "full_continuous"]
    x_labels = ["0", "1", "2", "3", "4", "8", "Full"]
    xs = np.arange(len(settings))
    vt = r_res["virtual_T"]

    hs_m = np.array([vt[s]["mean"] for s in settings])
    hs_se = np.array([vt[s]["se"] for s in settings])
    ex_v = np.array([vt[s]["ideal_worst_overlap"] for s in settings])
    cos_v = np.array([vt[s]["cos2_worst_obs"] for s in settings])

    ax.axhline(0.0, color=PALETTE["gray_light"], lw=1.0, ls="--", zorder=1)
    for xi, st in zip(xs, settings):
        ax.scatter(xi + np.array([-0.14, 0.0, 0.14]), vt[st]["instances"], s=18, color="white", edgecolor=PALETTE["blue_sec"], lw=0.9, zorder=3)
    ax.errorbar(xs, hs_m, yerr=hs_se, fmt="o-", color=PALETTE["blue_main"], ecolor=PALETTE["blue_main"], elinewidth=1.4, capsize=3, markersize=5.4, lw=2.0, label=r"$M_{\mathrm{HS}}^{\mathrm{obs}}$ (mean $\pm$ SE)", zorder=4)
    ax.plot(xs, 1.0 - ex_v, "s--", color=PALETTE["teal"], markersize=4.4, lw=1.35, alpha=0.85, label=r"Ideal gap $1 - \cos^2\theta_{\mathrm{w}}^{\mathrm{id}}$", zorder=3)
    ax.plot(xs, cos_v, "^:", color=PALETTE["red_strong"], markersize=4.6, lw=1.45, alpha=0.88, label=r"Targeted $\cos^2\theta_{\mathrm{w}}^{\mathrm{obs}}$", zorder=3)
    ax.annotate(r"$N_T=8$: $+0.46 \pm 0.08$", xy=(5.0, hs_m[5] + hs_se[5] + 0.02), xytext=(4.85, 0.72),
                ha="center", fontsize=8.3, fontweight="bold", color=PALETTE["blue_main"],
                arrowprops=dict(arrowstyle="-|>", color=PALETTE["blue_main"], lw=1.1))
    ax.set_xticks(xs)
    ax.set_xticklabels(x_labels)
    ax.set_xlabel(r"Non-Clifford $T$-gate count $N_T$")
    ax.set_ylabel("Targeted pair margin / overlap")
    ax.set_ylim(-0.08, 1.29)
    ax.legend(loc="upper right", bbox_to_anchor=(0.99, 0.99), handlelength=1.4, fontsize=8.3, frameon=True, facecolor="white", edgecolor="none", framealpha=0.88)

    # --- Panel b & c: Depth Sweep (12q) ---
    ds = r_res["depth_sweep"]
    depths = np.array([1, 2, 4, 6, 8, 12, 16, 20, 28, 36], dtype=float)
    purs = np.array([ds["magic"][int(d)]["pur"] for d in depths])
    pur_ses = np.array([ds["magic"][int(d)]["pur_se"] for d in depths])
    hs_vals = np.array([ds["magic"][int(d)]["hs_margin"] for d in depths])
    hs_ses = np.array([ds["magic"][int(d)]["hs_se"] for d in depths])
    cos2_hw = np.array([ds["magic"][int(d)]["cos2_worst"] for d in depths])
    w_ex = np.array([ds["magic"][int(d)]["worst_exact"] for d in depths])

    p0_f, g_f, gi_f, lam_f, d_star = ds["P0_fit"], ds["Gamma_fit"], ds["Ginf_fit"], ds["lambda_fit"], ds["d_star"]
    d_dense = np.linspace(1.0, 36.5, 300)
    scr_dense = gi_f + (1.0 - gi_f) * np.exp(-lam_f * (d_dense - 1.0))
    hs_pred = p0_f * np.exp(-g_f * d_dense) * (1.0 - scr_dense)

    ax = axes[1]
    add_panel_label(ax, "b", x=-0.18, y=1.10)
    ax.set_title(r"Optimal depth model (12 qubits, $64\to 16$)", pad=10, fontsize=10.6, color=PALETTE["gray_dark"])
    ax.axhline(0.0, color=PALETTE["gray_light"], lw=1.0, ls="--")
    ax.axvline(d_star, color=PALETTE["teal"], lw=1.35, ls=":")
    ax.plot(d_dense, hs_pred, color=PALETTE["blue_sec"], lw=2.0, ls="--", label=f"Eff. model ($d^*={d_star:.1f}$, $r={ds['r_hs']:.3f}$)", zorder=2)
    ax.errorbar(depths, hs_vals, yerr=hs_ses, fmt="o-", color=PALETTE["blue_main"], ecolor=PALETTE["blue_sec"], elinewidth=1.25, capsize=2.8, markersize=5.4, lw=1.85, label="Magic (hardware)", zorder=4)
    cl_d = np.array([6.0, 12.0])
    ax.errorbar(cl_d, [ds["clifford"][6]["hs_margin"], ds["clifford"][12]["hs_margin"]],
                yerr=[ds["clifford"][6]["hs_se"], ds["clifford"][12]["hs_se"]],
                fmt="s", color=PALETTE["red_strong"], ecolor=PALETTE["red_2"], elinewidth=1.25, capsize=3, markersize=6.0, label="Clifford (hardware)", zorder=5)
    ax.annotate(r"Peak $d=12$" + "\n" + r"$+0.350 \pm 0.020$", xy=(12, hs_vals[5]), xytext=(21.2, 0.355),
                fontsize=9.1, fontweight="bold", color=PALETTE["blue_main"],
                arrowprops=dict(arrowstyle="-|>", color=PALETTE["blue_main"], lw=1.15))
    ax.set_xlim(0, 38)
    ax.set_ylim(-0.06, 0.455)
    ax.set_xlabel(r"Circuit depth $d$ (layers)")
    ax.set_ylabel(r"Targeted pair margin $M_{\mathrm{HS}}^{\mathrm{obs}}(d)$")
    ax.legend(loc="lower right", bbox_to_anchor=(1.0, 0.01), handlelength=1.35, fontsize=7.9, frameon=True, facecolor="white", edgecolor="none", framealpha=0.90)

    ax = axes[2]
    add_panel_label(ax, "c", x=-0.18, y=1.10)
    ax.set_title("Noise decay vs. delocalization", pad=10, color=PALETTE["gray_dark"])
    ax.axvline(d_star, color=PALETTE["teal"], lw=1.35, ls=":")
    ax.plot(d_dense, p0_f * (np.exp(-g_f * d_dense) + (1.0 - np.exp(-g_f * d_dense)) / 16.0), color=PALETTE["blue_main"], lw=1.85, ls="--", alpha=0.75)
    ax.errorbar(depths, purs, yerr=pur_ses, fmt="o", color=PALETTE["blue_main"], markersize=5.2, capsize=2.5, elinewidth=1.15, label=r"Matched overlap $Q(d)$")
    ax.plot(d_dense, scr_dense, color=PALETTE["red_strong"], lw=1.85, ls="--", alpha=0.75)
    ax.plot(depths, cos2_hw, "^", color=PALETTE["red_strong"], markersize=5.4, label=r"Targeted $\cos^2\theta_{\mathrm{w}}^{\mathrm{obs}}(d)$")
    ax.plot(depths, w_ex, "s", color=PALETTE["violet"], markersize=4.0, alpha=0.78, label="Ideal worst overlap")
    ax.text(d_star - 1.0, 0.94, r"$d^*$", ha="right", color=PALETTE["teal"], fontsize=10.5, fontweight="bold")
    ax.set_xlim(0, 38)
    ax.set_ylim(0.08, 1.09)
    ax.set_xlabel(r"Circuit depth $d$ (layers)")
    ax.set_ylabel("Overlap / targeted pair overlap")
    ax.legend(loc="upper right", handlelength=1.35, fontsize=8.7)

    fig.savefig(FIG_DIR / "fig5_overlap_packing_depth.pdf", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 6 (Appendix): Independent Untwirled Replication & Compression Scaling
# ---------------------------------------------------------------------------

def make_fig6(r_res: dict) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(8.4, 3.65))
    plt.subplots_adjust(wspace=0.35, left=0.088, right=0.98, top=0.87, bottom=0.18)

    ur = r_res["untwirled_replication"]
    ax = axes[0]
    add_panel_label(ax, "a", x=-0.16, y=1.09)
    ax.set_title("Independent 39-branch replication (10 qubits)", pad=10, fontsize=10.6, color=PALETTE["gray_dark"])

    gx = np.array([b["g_exact"] for b in ur["branches_39"]])
    gm = np.array([b["g_meas"] for b in ur["branches_39"]])
    qy = np.array([b["q_obs"] for b in ur["branches_39"]])
    se = np.array([b["se"] for b in ur["branches_39"]])
    p_post, cl_pur, eps_pre = ur["P_post"], ur["cliff_pur"], ur["eps_pre"]

    g_line = np.linspace(0.02, 2.9, 250)
    w_line = ((1.0 - eps_pre) * g_line) / ((1.0 - eps_pre) * g_line + eps_pre)
    p_line = p_post * (w_line**2 + (1.0 - w_line**2) / 8.0)

    ax.axvspan(0.0, 1.0, color=PALETTE["red_1"], alpha=0.22, zorder=0)
    ax.axvspan(1.0, 2.9, color=PALETTE["green_1"], alpha=0.26, zorder=0)
    ax.plot(g_line, p_line, color=PALETTE["blue_main"], lw=2.0, label="Calibrated Eq. (7) model", zorder=3)
    ax.axhline(cl_pur, color=PALETTE["red_strong"], lw=1.3, ls="-.", label=r"Flat Clifford ($g=1$)", zorder=2)
    ax.errorbar(gx, qy, yerr=se, fmt="o", color=PALETTE["blue_main"], markerfacecolor="white",
                markeredgewidth=1.2, markersize=4.6, ecolor=PALETTE["blue_sec"], elinewidth=0.9, capsize=2,
                label="39 magic branches (exp.)", zorder=4)
    ax.text(0.04, 0.94, f"Spearman $\\rho = {ur['spearman_39']:.3f}$\nPearson $r = {ur['pearson_39']:.3f}$",
            transform=ax.transAxes, va="top", ha="left", fontsize=9.0)

    ax_i = ax.inset_axes([0.55, 0.14, 0.41, 0.36])
    ax_i.set_facecolor("white")
    sl_g, ic_g, r_g, _, _ = stats.linregress(gx, gm)
    ax_i.plot([0, 2.8], [0, 2.8], ":", color=PALETTE["gray_mid"], lw=0.95)
    ax_i.plot([0, 2.8], [ic_g, ic_g + sl_g * 2.8], "-", color=PALETTE["teal"], lw=1.25)
    ax_i.scatter(gx, gm, s=14, color=PALETTE["blue_main"], alpha=0.8)
    ax_i.tick_params(labelsize=7.6, length=2.2, pad=1.5)
    ax_i.set_xticks([0, 1, 2])
    ax_i.set_yticks([0, 1, 2])
    ax_i.set_xlabel(r"$g_{\mathrm{ex}}$", fontsize=8.2, labelpad=1)
    ax_i.set_ylabel(r"$g_{\mathrm{meas}}$", fontsize=8.2, labelpad=2)
    ax_i.set_title(f"slope={sl_g:.2f}, r={r_g:.3f}", fontsize=7.9, pad=2)

    ax.set_xlim(0.0, 2.9)
    ax.set_ylim(0.18, 1.08)
    ax.set_xlabel(r"Ideal branch gain $g_{s,x}$")
    ax.set_ylabel(r"Bell-SWAP overlap $Q_{\mathrm{obs}}(x, s)$")
    ax.legend(loc="upper right", fontsize=8.3, handlelength=1.4, labelspacing=0.22, frameon=True, facecolor="white", edgecolor="none", framealpha=0.88)

    # --- Panel b: Compression Scaling ---
    ax = axes[1]
    add_panel_label(ax, "b", x=-0.16, y=1.09)
    ax.set_title(r"Compression scaling ($n=3$, $m=0\text{–}3$)", pad=10, color=PALETTE["gray_dark"])
    cs = r_res["compression_scaling"]
    ms = np.array([0, 1, 2, 3])
    w = 0.34
    ax.bar(ms - w / 2, [cs[m]["clifford"]["hs_margin"] for m in ms], width=w, color=PALETTE["red_strong"], edgecolor=PALETTE["gray_dark"], lw=0.9, label="Clifford (locked)")
    ax.bar(ms + w / 2, [cs[m]["magic"]["hs_margin"] for m in ms], width=w, color=PALETTE["blue_main"], edgecolor=PALETTE["gray_dark"], lw=0.9, label="Magic (locked)")
    ax.axhline(0.0, color=PALETTE["gray_mid"], lw=0.9, ls="--")
    p_post_rep = cs[0]["magic"]["pur"]
    c_m2_obs = cs[2]["magic"]["match_rate"]
    eps_m2 = 1.0 - math.sqrt((cs[2]["clifford"]["pur"] / p_post_rep - 0.125) / 0.875)
    c_m2_pred = (1.0 + (1.0 - eps_m2) ** 2 * cs[2]["magic"]["ideal_V"]) / 4.0
    c_m3_obs = cs[3]["magic"]["match_rate"]
    eps_m3 = 1.0 - math.sqrt((cs[3]["clifford"]["pur"] / p_post_rep - 0.125) / 0.875)
    c_m3_pred = (1.0 + (1.0 - eps_m3) ** 2 * cs[3]["magic"]["ideal_V"]) / 8.0
    ax.text(1.78, 0.40, rf"$m=2$: $C = {c_m2_obs:.3f}$" + f"\n(Thm. A.4: {c_m2_pred:.3f})", ha="center", fontsize=8.5, color=PALETTE["blue_main"])
    ax.text(2.88, 0.21, rf"$m=3$: $C = {c_m3_obs:.4f}$" + f"\n(Thm. A.4: {c_m3_pred:.4f})", ha="center", fontsize=8.5, color=PALETTE["blue_main"])
    ax.set_xticks(ms)
    ax.set_xticklabels([f"$m={m}$\n(${2**(3+m)}\\to 8$)" for m in ms], fontsize=9.2)
    ax.set_ylabel(r"Targeted pair HS margin $M_{\mathrm{HS}}^{\mathrm{obs}}$")
    ax.set_ylim(-0.04, 0.95)
    ax.legend(loc="upper right", fontsize=9.0)

    fig.savefig(FIG_DIR / "fig6_replication_diagnostics.pdf", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 7 (Appendix): Microscopic Local-Noise Theory Simulations
# ---------------------------------------------------------------------------

def make_fig7() -> None:
    fig, axes = plt.subplots(1, 2, figsize=(8.4, 3.60))
    plt.subplots_adjust(wspace=0.36, left=0.095, right=0.98, top=0.87, bottom=0.18)

    rng = np.random.default_rng(202612)

    # --- Panel a: Theorem B.2 2-Design Fault Bias ---
    ax = axes[0]
    add_panel_label(ax, "a", x=-0.18, y=1.09)
    ax.set_title("2-design fault-bias double suppression", pad=10, color=PALETTE["gray_dark"])

    d_a, d_p = 8, 4
    d_l = d_a * d_p
    ranks = np.array([1, 2, 4, 8, 16, 24])
    exact_vals, bound_vals, mc_means, mc_ses = [], [], [], []
    for k in ranks:
        gamma = 1.0 / k
        exact_vals.append((d_p - 1) * (d_l * gamma - 1.0) / (d_l**2 - 1))
        bound_vals.append(gamma / d_a)
        draws = []
        for _ in range(250):
            u = unitary_group.rvs(d_l, random_state=rng)
            u_sub = u[:, :k].reshape(d_a, d_p, k)
            ps = np.sum(np.abs(u_sub) ** 2, axis=(0, 2)) / k
            draws.append(float(np.mean((d_p * ps - 1.0) ** 2)))
        m_v, se_v = mean_se(draws)
        mc_means.append(m_v); mc_ses.append(se_v)

    ax.plot(ranks, bound_vals, "--", color=PALETTE["red_strong"], lw=1.6, label=r"Upper bound $\gamma / 2^n$")
    ax.plot(ranks, exact_vals, "-", color=PALETTE["blue_main"], lw=2.0, label="Exact Thm. B.2 formula")
    ax.errorbar(ranks, mc_means, yerr=mc_ses, fmt="o", color=PALETTE["teal"], markersize=5.2, capsize=2.8, elinewidth=1.2, label="Haar Monte Carlo")
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_xticks([1, 2, 4, 8, 16])
    ax.set_xticklabels(["1", "2", "4", "8", "16"])
    ax.set_xlabel(r"Fault-ensemble rank $r_{\mathrm{f}} = 1/\gamma$")
    ax.set_ylabel(r"Fault branch-bias variance $\mathbb{E}[V(\sigma)]$")
    ax.legend(loc="lower left", fontsize=9.0)

    # --- Panel b: Local Gate-by-Gate Depolarizing Simulation ---
    ax = axes[1]
    add_panel_label(ax, "b", x=-0.18, y=1.09)
    ax.set_title("Two-copy dominance over single-copy", pad=10, color=PALETTE["gray_dark"])

    n_tot, d_tot = 5, 32
    sx = np.array([[1 + 1j, 1 - 1j], [1 - 1j, 1 + 1j]], dtype=complex) / 2.0
    cz = np.diag([1, 1, 1, -1]).astype(complex)

    def rz(th):
        return np.diag([np.exp(-0.5j * th), np.exp(0.5j * th)])

    def ap1(rho, u, q):
        t = rho.reshape([2] * n_tot + [2] * n_tot)
        t = np.moveaxis(np.tensordot(u, t, axes=([1], [q])), 0, q)
        t = np.moveaxis(np.tensordot(u.conj(), t, axes=([1], [n_tot + q])), 0, n_tot + q)
        return t.reshape(d_tot, d_tot)

    def ap2(rho, q1, q2):
        u4 = cz.reshape(2, 2, 2, 2)
        t = rho.reshape([2] * n_tot + [2] * n_tot)
        t = np.moveaxis(np.tensordot(u4, t, axes=([2, 3], [q1, q2])), [0, 1], [q1, q2])
        t = np.moveaxis(np.tensordot(u4.conj(), t, axes=([2, 3], [n_tot + q1, n_tot + q2])), [0, 1], [n_tot + q1, n_tot + q2])
        return t.reshape(d_tot, d_tot)

    def dep1(rho, lam, q):
        t = rho.reshape([2] * n_tot + [2] * n_tot)
        tr_q = np.trace(t, axis1=q, axis2=n_tot + q)
        out = np.moveaxis(np.tensordot(np.eye(2, dtype=complex) / 2.0, tr_q, axes=0), [0, 1], [q, n_tot + q])
        return (1.0 - lam) * rho + lam * out.reshape(d_tot, d_tot)

    def dep2(rho, lam, q1, q2):
        hi, lo = max(q1, q2), min(q1, q2)
        t = rho.reshape([2] * n_tot + [2] * n_tot)
        t2 = np.trace(np.trace(t, axis1=hi, axis2=n_tot + hi), axis1=lo, axis2=(n_tot - 1) + lo)
        out = np.moveaxis(np.tensordot((np.eye(4, dtype=complex) / 4.0).reshape(2, 2, 2, 2), t2, axes=0), [0, 1, 2, 3], [lo, hi, n_tot + lo, n_tot + hi])
        return (1.0 - lam) * rho + lam * out.reshape(d_tot, d_tot)

    p2_grid = [0.01, 0.02, 0.035, 0.05, 0.07]
    rng_s = np.random.default_rng(777)
    depth = 6
    c_bank, m_bank = [], []
    psi0 = np.zeros(d_tot, dtype=complex)
    psi0[0] = 1.0
    rho0 = np.outer(psi0, psi0.conj())
    while len(c_bank) < 16:
        angs = rng_s.integers(0, 4, size=(depth, n_tot, 2)) * (np.pi / 2)
        rho_id = rho0.copy()
        for l in range(depth):
            for q1, q2 in ([(0, 1), (2, 3)] if l % 2 == 0 else [(1, 2), (3, 4)]):
                rho_id = ap2(rho_id, q1, q2)
            for q in range(n_tot):
                rho_id = ap1(rho_id, rz(angs[l, q, 1]) @ sx @ rz(angs[l, q, 0]) @ sx, q)
        ps = np.array([np.real(np.trace(rho_id.reshape(8, 4, 8, 4)[:, s, :, s])) for s in range(4)])
        if np.max(np.abs(ps - 0.25)) < 1e-6:
            c_bank.append(angs)
    for _ in range(16):
        m_bank.append(rng_s.uniform(0, 2 * np.pi, size=(depth, n_tot, 2)))

    lin_boosts, quad_boosts = [], []
    for p2 in p2_grid:
        p1 = 0.1 * p2
        res_lin = {"c": [], "m": []}
        res_quad = {"c": [], "m": []}
        for lbl, bank in [("c", c_bank), ("m", m_bank)]:
            for angs in bank:
                rho = rho0.copy()
                for l in range(depth):
                    for q1, q2 in ([(0, 1), (2, 3)] if l % 2 == 0 else [(1, 2), (3, 4)]):
                        rho = dep2(ap2(rho, q1, q2), p2, q1, q2)
                    for q in range(n_tot):
                        rho = dep1(ap1(rho, rz(angs[l, q, 1]) @ sx @ rz(angs[l, q, 0]) @ sx, q), p1, q)
                r4 = rho.reshape(8, 4, 8, 4)
                ps = np.array([float(np.real(np.trace(r4[:, s, :, s]))) for s in range(4)])
                purs = np.array([float(np.real(np.trace((r4[:, s, :, s] / ps[s]) @ (r4[:, s, :, s] / ps[s])))) for s in range(4)])
                res_lin[lbl].append(float(np.sum(ps * purs)))
                res_quad[lbl].append(float(np.sum(ps**2 * purs) / np.sum(ps**2)))
        lin_boosts.append(float(np.mean(res_lin["m"]) - np.mean(res_lin["c"])))
        quad_boosts.append(float(np.mean(res_quad["m"]) - np.mean(res_quad["c"])))

    ax.axhline(0.0, color=PALETTE["gray_mid"], lw=1.0, ls="--")
    ax.plot(p2_grid, quad_boosts, "o-", color=PALETTE["blue_main"], lw=2.0, markersize=5.5, label=r"Two-copy matched $\Delta_{\mathrm{match}}$")
    ax.plot(p2_grid, lin_boosts, "s--", color=PALETTE["teal"], lw=1.8, markersize=5.0, label=r"Single-copy Born $\Delta_{\mathrm{lin}}$")
    ax.set_xlabel(r"Local two-qubit gate error rate $p_2$")
    ax.set_ylabel(r"Purification boost (Magic $-$ Clifford)")
    ax.set_ylim(-0.003, 0.052)
    ax.legend(loc="upper left", fontsize=9.0)

    fig.savefig(FIG_DIR / "fig7_microscopic_local_noise.pdf", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


def main() -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    d_branch, d_ctrl, d_rep = load_datasets()
    b_res = analyze_branch_filtering_and_scaling(d_branch)
    c_res = analyze_controlled_noise(d_ctrl)
    r_res = analyze_replication_and_packing(d_rep)

    make_fig1(b_res)
    make_fig2(b_res)
    make_fig3(c_res)
    make_fig4(b_res)
    make_fig5(r_res)
    make_fig6(r_res)
    make_fig7()
    print(f"Generated 7 publication figures in {FIG_DIR}")


if __name__ == "__main__":
    main()
