#!/usr/bin/env python3
"""End-to-end numerical and statistical verification for
'Noise-Dependent Purification in Projected Quantum Ensembles'.

Verifies:
  1. Analytical theorems, exact channel reductions (Appendix A, B, D.1, D.3),
     four-qubit three-sign switch (Corollary A.5), equal-variance split and
     asymptotic dichotomy (Theorems A.7 and B.3), and 2-design fault bias (Theorem B.2).
  2. All hardware tables (Tables II--VIII) and statistical tests directly from the
     raw count JSON datasets in ``data/`` (3,522 circuits, 6,979,584 shots).
"""
from __future__ import annotations

import math
import sys
from pathlib import Path

import numpy as np
from scipy import stats
from scipy.stats import unitary_group

sys.path.insert(0, str(Path(__file__).resolve().parent))
from loaders import (
    analyze_branch_filtering_and_scaling,
    analyze_controlled_noise,
    analyze_replication_and_packing,
    load_datasets,
    mean_se,
    welch_tost,
)


def verify_analytical_identities() -> None:
    print("=" * 78)
    print("1. ANALYTICAL IDENTITIES, EXACT CHANNEL REDUCTIONS & 2-DESIGN CHECKS")
    print("=" * 78)

    # --- Corollary A.5: Single 4-qubit three-sign noise-location switch ---
    psi = np.zeros(16, dtype=complex)
    psi[0] = math.sqrt(1.0 / 3.0)
    for s in (1, 2, 3):
        psi[4 * 3 + s] = math.sqrt(2.0 / 9.0)
    rho = np.outer(psi, psi.conj())
    rho4 = rho.reshape(4, 4, 4, 4)
    rho_a = np.einsum("asbs->ab", rho4)
    rho_p = np.einsum("asat->st", rho4)
    eps = 1.0 / 3.0
    i4, i16 = np.eye(4, dtype=complex), np.eye(16, dtype=complex)

    r_joint = (1.0 - eps) * rho + eps * i16 / 16.0
    r_data = (1.0 - eps) * rho + eps * np.kron(i4 / 4.0, rho_p)
    r_anc = (1.0 - eps) * rho + eps * np.kron(rho_a, i4 / 4.0)

    # Identical unconditional output marginal for Joint and Data-only
    assert np.linalg.norm(
        np.einsum("asbs->ab", r_joint.reshape(4, 4, 4, 4))
        - np.einsum("asbs->ab", r_data.reshape(4, 4, 4, 4))
    ) < 1e-14
    # Identical ancilla outcome marginal for Joint and Ancilla-only
    p_j = np.array([np.real(np.trace(r_joint.reshape(4, 4, 4, 4)[:, s, :, s])) for s in range(4)])
    p_a = np.array([np.real(np.trace(r_anc.reshape(4, 4, 4, 4)[:, s, :, s])) for s in range(4)])
    assert np.linalg.norm(p_j - p_a) < 1e-14

    def branch_stats(state_mat: np.ndarray) -> tuple[float, float, float, float]:
        r4 = state_mat.reshape(4, 4, 4, 4)
        ps = np.array([np.real(np.trace(r4[:, s, :, s])) for s in range(4)])
        qs = np.array([np.real(np.trace((r4[:, s, :, s] / ps[s]) @ (r4[:, s, :, s] / ps[s]))) for s in range(4)])
        c_val = float(np.sum(ps**2))
        q_born = float(np.sum(ps * qs))
        q_match = float(np.sum(ps**2 * qs) / c_val)
        return c_val, q_born, q_match, q_match - q_born

    c_0, qb_0, qm_0, d_0 = branch_stats(rho)
    c_j, qb_j, qm_j, d_j = branch_stats(r_joint)
    c_d, qb_d, qm_d, d_d = branch_stats(r_data)
    c_a, qb_a, qm_a, d_a = branch_stats(r_anc)
    assert abs(d_d) < 1e-15
    assert abs(d_j - 376.0 / 67925.0) < 1e-14
    assert abs(d_a + 1088.0 / 203775.0) < 1e-14
    assert abs(c_j * (qm_j - 0.25) - c_d * (qm_d - 0.25)) < 1e-14
    assert abs(c_j * (qm_j - 0.25) - (1.0 - eps) ** 2 * c_0 * (qm_0 - 0.25)) < 1e-14
    print(f"[Cor. A.5] Three-sign switch verified: D_Anc={d_a:+.6f} < D_Data={d_d:+.6f} < D_Joint={d_j:+.6f}")

    # --- Theorem A.6 & Proposition D.1: Arbitrary mixed state & noisy Bell-SWAP invariance ---
    rng = np.random.default_rng(2026)
    g_rand = rng.normal(size=(16, 4)) + 1j * rng.normal(size=(16, 4))
    rho_mix = g_rand @ g_rand.conj().T
    rho_mix /= np.trace(rho_mix)
    rm4 = rho_mix.reshape(4, 4, 4, 4)
    rm_p = np.einsum("asat->st", rm4)
    rm_joint = (1.0 - eps) * rho_mix + eps * i16 / 16.0
    rm_data = (1.0 - eps) * rho_mix + eps * np.kron(i4 / 4.0, rm_p)
    c0m, _, q0m, d0m = branch_stats(rho_mix)
    cjm, _, qjm, _ = branch_stats(rm_joint)
    cdm, _, qdm, ddm = branch_stats(rm_data)
    k0m = c0m * (q0m - 0.25)
    kjm = cjm * (qjm - 0.25)
    kdm = cdm * (qdm - 0.25)
    assert abs(kjm - kdm) < 1e-14 and abs(kjm - (1.0 - eps) ** 2 * k0m) < 1e-14
    assert abs(ddm - (1.0 - eps) ** 2 * d0m) < 1e-14

    # Proposition D.1: Symmetric per-pair Bell-SWAP readout error preserves K_obs
    eta = [0.07, 0.11]
    paulis_1 = [
        np.eye(2, dtype=complex),
        np.array([[0, 1], [1, 0]], dtype=complex),
        np.array([[0, -1j], [1j, 0]], dtype=complex),
        np.array([[1, 0], [0, -1]], dtype=complex),
    ]
    swaps_1 = []
    for ek in eta:
        s1 = 0.5 * (
            np.kron(paulis_1[0], paulis_1[0])
            + (1.0 - ek)
            * (np.kron(paulis_1[1], paulis_1[1]) + np.kron(paulis_1[2], paulis_1[2]) + np.kron(paulis_1[3], paulis_1[3]))
        )
        swaps_1.append(s1)
    # Build 2-qubit noisy SWAP on (q0_c1, q1_c1, q0_c2, q1_c2)
    swap_noisy = np.zeros((16, 16), dtype=complex)
    for i0 in range(2):
        for i1 in range(2):
            for j0 in range(2):
                for j1 in range(2):
                    for k0 in range(2):
                        for k1 in range(2):
                            for l0 in range(2):
                                for l1 in range(2):
                                    row = ((i0 * 2 + i1) * 4) + (j0 * 2 + j1)
                                    col = ((k0 * 2 + k1) * 4) + (l0 * 2 + l1)
                                    swap_noisy[row, col] = swaps_1[0][i0 * 2 + j0, k0 * 2 + l0] * swaps_1[1][i1 * 2 + j1, k1 * 2 + l1]

    def k_obs_noisy(state_mat: np.ndarray) -> float:
        r4 = state_mat.reshape(4, 4, 4, 4)
        c_val, num_val = 0.0, 0.0
        for s in range(4):
            xs = r4[:, s, :, s]
            ps = float(np.real(np.trace(xs)))
            c_val += ps**2
            num_val += float(np.real(np.einsum("ij,ji->", swap_noisy, np.kron(xs, xs))))
        return num_val - c_val / 4.0

    kobs_0, kobs_j, kobs_d = k_obs_noisy(rho_mix), k_obs_noisy(rm_joint), k_obs_noisy(rm_data)
    assert abs(kobs_j - kobs_d) < 1e-14 and abs(kobs_j - (1.0 - eps) ** 2 * kobs_0) < 1e-14
    print("[Thm. A.6 / Prop. D.1] Mixed-state K invariance, D_Data=(1-eps)^2 D_0, and noisy Bell-SWAP K_obs verified (<1e-14)")

    # --- Appendix D.3: Compressed 16-pair Data-only & Ancilla-only channel exactness ---
    paulis_2 = [np.kron(p0, p1) for p0 in paulis_1 for p1 in paulis_1]
    # Check relative-Pauli double-fault exactness for Data-only on every branch s
    for s in range(4):
        xs = rm4[:, s, :, s]
        ps = float(np.real(np.trace(xs)))
        lhs = sum(float(np.real(np.trace(xs @ tau @ xs @ tau))) for tau in paulis_2) / 16.0
        assert abs(lhs - (ps**2) / 4.0) < 1e-14
    # Check 16 bit-flip pair double-fault exactness for Ancilla-only on every branch s
    rho_a_mix = np.einsum("asbs->ab", rm4)
    tr_ra2 = float(np.real(np.trace(rho_a_mix @ rho_a_mix)))
    for s in range(4):
        lhs_p = sum(float(np.real(np.trace(rm4[:, s ^ f1, :, s ^ f1]))) * float(np.real(np.trace(rm4[:, s ^ f2, :, s ^ f2]))) for f1 in range(4) for f2 in range(4)) / 16.0
        lhs_ov = sum(float(np.real(np.trace(rm4[:, s ^ f1, :, s ^ f1] @ rm4[:, s ^ f2, :, s ^ f2]))) for f1 in range(4) for f2 in range(4)) / 16.0
        assert abs(lhs_p - 1.0 / 16.0) < 1e-14 and abs(lhs_ov - tr_ra2 / 16.0) < 1e-14
    print("[Appendix D.3] Compressed 16-pair Data-only & Ancilla-only product-channel exactness verified (<1e-14)")

    # --- Theorem A.7 & B.3: Equal-variance separation & small-noise asymptotic dichotomy ---
    g_a = np.array([0.0, 0.0, 2.0, 2.0])
    r3 = math.sqrt(3.0)
    g_b = np.array([1.0 + r3, 1.0 - 1.0 / r3, 1.0 - 1.0 / r3, 1.0 - 1.0 / r3])
    assert abs(np.var(g_a) - 1.0) < 1e-15 and abs(np.var(g_b) - 1.0) < 1e-15

    def ideal_profile_metrics(g_arr: np.ndarray, e: float, d_a: float = 4.0) -> tuple[float, float, float]:
        p_obs = ((1.0 - e) * g_arr + e) / len(g_arr)
        w = ((1.0 - e) * g_arr) / ((1.0 - e) * g_arr + e)
        q_s = 1.0 / d_a + (1.0 - 1.0 / d_a) * w**2
        c_val = float(np.sum(p_obs**2))
        q_b = float(np.sum(p_obs * q_s))
        q_m = float(np.sum(p_obs**2 * q_s) / c_val)
        return c_val, q_b, q_m

    c_pa, qb_pa, qm_pa = ideal_profile_metrics(g_a, 1.0 / 3.0)
    c_pb, qb_pb, qm_pb = ideal_profile_metrics(g_b, 1.0 / 3.0)
    assert abs(c_pa - 13.0 / 36.0) < 1e-15 and abs(c_pb - 13.0 / 36.0) < 1e-15
    assert abs(qm_pa - 37.0 / 52.0) < 1e-15 and abs(qm_pb - 37.0 / 52.0) < 1e-15
    e1 = 1.0 / 3.0
    exact_split = 0.75 * (e1**2 * (1.0 - e1) ** 2) * (
        1.0 / (1.0 - (1.0 - e1) ** 2) - r3 / (r3 * (1.0 - (1.0 - e1) ** 2) + 2.0 * (1.0 - e1))
    )
    assert abs(qb_pa - 0.65) < 1e-14 and abs((qb_pa - qb_pb) - exact_split) < 1e-14

    # Small-noise ratio limit for Profile A (|Z|=2, D_P=4, V=1 -> limit = 2*4*1/(2*2) = 2)
    e_tiny = 1e-6
    _, qb_a0, qm_a0 = ideal_profile_metrics(g_a, e_tiny)
    q_flat0 = 0.25 + 0.75 * (1.0 - e_tiny) ** 2
    ratio_a = (qm_a0 - q_flat0) / (qb_a0 - q_flat0)
    assert abs(ratio_a - 2.0) < 1e-4
    print(f"[Thm. A.7 / B.3] Equal-V collapse C={c_pa:.5f}, Q_m={qm_pa:.5f}, Born split={qb_pa - qb_pb:+.5f}; "
          f"eps->0 ratio(A)={ratio_a:.5f} (exact 2)")

    # --- Theorem B.2: Unitary 2-design fault bias double suppression ---
    d_a2, d_p2 = 8, 4
    d_l2 = d_a2 * d_p2
    for rank in (1, 4, 16):
        gamma = 1.0 / rank
        exact = (d_p2 - 1) * (d_l2 * gamma - 1.0) / (d_l2**2 - 1)
        assert exact <= gamma / d_a2 + 1e-15
        draws = []
        for _ in range(150):
            u = unitary_group.rvs(d_l2, random_state=rng)
            u_sub = u[:, :rank].reshape(d_a2, d_p2, rank)
            ps = np.sum(np.abs(u_sub) ** 2, axis=(0, 2)) / rank
            draws.append(float(np.mean((d_p2 * ps - 1.0) ** 2)))
        assert abs(np.mean(draws) - exact) < 3.5 * np.std(draws, ddof=1) / math.sqrt(len(draws))
    print("[Thm. B.2] Unitary 2-design fault-bias exact formula and gamma/D_A bound verified")


def verify_dataset_1(d_branch: dict) -> None:
    print("\n" + "=" * 78)
    print("2. DATASET 1: BRANCH FILTERING & 14-QUBIT SCALING (290 CIRCUITS, 2,375,680 SHOTS)")
    print("=" * 78)
    assert d_branch["metadata"]["num_circuits"] == 290
    assert d_branch["metadata"]["total_shots"] == 2375680
    res = analyze_branch_filtering_and_scaling(d_branch)

    iso = res["isometric"]
    cal = res["calibration"]
    cmp = res["compressed"]

    # Table II & Table VII isometric checks
    assert abs(iso["cliff_mean"] - 0.8357) < 1e-4 and abs(iso["cliff_se"] - 0.0053) < 1e-4
    assert abs(iso["magic_mean"] - 0.8309) < 1e-4 and abs(iso["magic_se"] - 0.0020) < 1e-4
    assert abs(cal["P_post"] - 0.8333) < 1e-4 and abs(cal["se_P_post"] - 0.0028) < 1e-4
    assert abs(cal["eps_pre"] - 0.1451) < 1e-4 and abs(cal["se_eps_pre"] - 0.0112) < 1e-4
    print(f"[Isometric m=0] Cliff={iso['cliff_mean']:.4f}+/-{iso['cliff_se']:.4f}, "
          f"Magic={iso['magic_mean']:.4f}+/-{iso['magic_se']:.4f}, Welch p={iso['welch_p']:.3f}; "
          f"P_post={cal['P_post']:.4f}+/-{cal['se_P_post']:.4f}, eps_pre={cal['eps_pre']:.4f}+/-{cal['se_eps_pre']:.4f}")

    # 32-branch checks
    assert len(cmp["branches_32"]) == 32
    assert abs(cmp["branch_spearman_rho"] - 0.9424) < 1e-4
    assert abs(cmp["branch_pearson_r"] - 0.9428) < 1e-4
    assert abs(cmp["branch_wrmse"] - 0.0447) < 1e-4
    assert abs(cmp["top3_obs"] - cmp["top3_pred"] - 0.0471) < 2e-4
    print(f"[Fig. 2a 32 Branches] Spearman={cmp['branch_spearman_rho']:.4f}, Pearson={cmp['branch_pearson_r']:.4f}, "
          f"wRMSE={cmp['branch_wrmse']:.4f}, bot3={cmp['bot3_obs']:.4f} (pred {cmp['bot3_pred']:.4f}), "
          f"top3={cmp['top3_obs']:.4f} (pred {cmp['top3_pred']:.4f}, +{cmp['top3_obs']-cmp['top3_pred']:.4f})")

    # Within-circuit 8/8 branch contrast & paired D_i
    mag_within = [r["within_delta"] for r in cmp["magic_all"]]
    cl_within = [r["within_delta"] for r in cmp["clifford"]]
    mag_d = [r["D"] for r in cmp["magic_all"]]
    cl_d = [r["D"] for r in cmp["clifford"]]
    assert len(mag_within) == 8 and all(x > 0 for x in mag_within)
    assert len(mag_d) == 8 and all(x > 0 for x in mag_d)
    mw_m, mw_se = mean_se(mag_within)
    cw_m, cw_se = mean_se(cl_within)
    md_m, md_se = mean_se(mag_d)
    t_w, p_w = stats.ttest_1samp(mag_within, 0.0)
    t_mc, p_mc = stats.ttest_ind(mag_within, cl_within, equal_var=False)
    t_d, p_d = stats.ttest_1samp(mag_d, 0.0)
    r_dv, _ = stats.pearsonr([r["V"] for r in cmp["magic_all"]], mag_d)
    assert abs(mw_m - 0.2739) < 1e-4 and abs(mw_se - 0.0418) < 1e-4
    assert abs(cw_m - 0.0432) < 1e-4 and abs(cw_se - 0.0146) < 2e-4
    assert abs(md_m - 0.0415) < 1e-4 and abs(md_se - 0.0085) < 1e-4
    print(f"[Fig. 2b Within-Circuit] 8/8 rising: {mw_m:+.4f}+/-{mw_se:.4f} (t={t_w:.2f}, p={p_w:.2e}) "
          f"vs Clifford {cw_m:.4f}+/-{cw_se:.4f} (Welch t={t_mc:.2f}, p={p_mc:.2e})")
    print(f"[Fig. 2d Paired D_i] 8/8 positive: {md_m:+.4f}+/-{md_se:.4f} (t={t_d:.2f}, p={p_d:.5f}, r(D,V)={r_dv:.4f}); "
          f"Clifford mean D={np.mean(cl_d):+.5f}")

    # Fig. 2c C(V) regression & High-V vs Clifford comparisons
    lr = cmp["c_vs_v_reg"]
    assert abs(lr.intercept - 0.2501) < 1e-4 and abs(lr.slope - 0.1670) < 1e-4 and abs(lr.rvalue - 0.9949) < 1e-4
    hiv_qm = [r["Q_match"] for r in cmp["magic_high_variance"]]
    hiv_qb = [r["Q_born"] for r in cmp["magic_high_variance"]]
    cl_qm = [r["Q_match"] for r in cmp["clifford"]]
    cl_qb = [r["Q_born"] for r in cmp["clifford"]]
    _, p_hiv_m = stats.ttest_ind(hiv_qm, cl_qm, equal_var=False)
    _, p_hiv_b = stats.ttest_ind(hiv_qb, cl_qb, equal_var=False)
    diff_m = float(np.mean(hiv_qm) - np.mean(cl_qm))
    diff_b = float(np.mean(hiv_qb) - np.mean(cl_qb))
    assert abs(diff_m - 0.0751) < 1e-4 and abs(p_hiv_m - 0.014) < 0.001
    assert abs(diff_b - 0.0181) < 1e-4 and abs(p_hiv_b - 0.375) < 0.002
    c_cl = float(np.mean([r["C"] for r in cmp["clifford"]]))
    c_hv = float(np.mean([r["C"] for r in cmp["magic_high_variance"]]))
    att_red = (1.0 - c_cl / c_hv) * 100.0
    assert abs(att_red - 24.36) < 0.1
    print(f"[Fig. 2c/d] C(V)={lr.intercept:.4f}+{lr.slope:.4f}*V (r={lr.rvalue:.4f}); "
          f"High-V vs Cliff: matched={diff_m:+.4f} (p={p_hiv_m:.4f}), Born={diff_b:+.4f} (p={p_hiv_b:.3f}), "
          f"attempt reduction={att_red:.1f}%")

    # Theorem A.3 algebraic identities verified on the 32-branch empirical gain profile
    g_n = np.array([b["g_exact"] for b in cmp["branches_32"]])
    g_n = g_n / np.mean(g_n)
    e = cal["eps_pre"]
    p_o = ((1.0 - e) * g_n + e) / len(g_n)
    w_n = ((1.0 - e) * g_n) / ((1.0 - e) * g_n + e)
    assert abs(np.sum(p_o * w_n) - (1.0 - e)) < 1e-15
    assert abs(np.sum(p_o * w_n**2) - (1.0 - e) ** 2 - np.sum(p_o * (w_n - (1.0 - e)) ** 2)) < 1e-15

    # Fig. 4 & Table VI/VII: 14-qubit lightcone scaling
    lc = res["lightcone"]
    w12 = lc["width_summary"][12]
    assert abs(w12["shallow_mean"] - 0.2991) < 1e-4 and abs(w12["shallow_se"] - 0.1189) < 1e-4
    assert abs(w12["enhancement_over_Haar"] - 1633.0) < 2.0
    assert abs(lc["r_69"] - 0.9945) < 1e-4
    sh_plat = [r["V_meas"] for n in (6, 8, 10, 12) for r in lc["width_summary"][n]["shallow_instances"]]
    dp_plat = [r["V_meas"] for n in (6, 8, 10, 12) for r in lc["width_summary"][n]["deep_instances"]]
    cl_plat = [r["V_meas"] for n in (6, 8, 10, 12) for r in lc["width_summary"][n]["cliff_instances"]]
    _, p_sh_dp = stats.ttest_ind(sh_plat, dp_plat, equal_var=False)
    _, p_sh_cl = stats.ttest_ind(sh_plat, cl_plat, equal_var=False)
    assert p_sh_dp < 1e-4 and p_sh_cl < 1e-5
    print(f"[Fig. 4 Scaling] n=12 shallow d=3 V={w12['shallow_mean']:.4f}+/-{w12['shallow_se']:.4f} "
          f"({w12['enhancement_over_Haar']:.0f}x Haar), deep d=12 V={w12['deep_mean']:.4f}, "
          f"69-circuit r={lc['r_69']:.4f}, plateau Welch p={p_sh_dp:.2e} / {p_sh_cl:.2e}")


def verify_dataset_2(d_ctrl: dict) -> None:
    print("\n" + "=" * 78)
    print("3. DATASET 2: 8-QUBIT CONTROLLED-NOISE MECHANISMS (3,003 CIRCUITS, 2,727,936 SHOTS)")
    print("=" * 78)
    assert d_ctrl["metadata"]["num_circuits"] == 3003
    assert d_ctrl["metadata"]["total_shots"] == 2727936
    res = analyze_controlled_noise(d_ctrl)
    cfgs = res["configs"]

    # Table IV & Table V checks
    pb_n = cfgs["profile_B_native"]["instances"]
    pb_j = cfgs["profile_B_joint"]["instances"]
    pb_d = cfgs["profile_B_data_only"]["instances"]
    pb_a = cfgs["profile_B_ancilla_only"]["instances"]
    pa_j = cfgs["profile_A_joint"]["instances"]
    cl_j = cfgs["clifford_joint"]["instances"]

    # Joint vs Data-only paired tests
    jd_q = [j["Q_match"] - d["Q_match"] for j, d in zip(pb_j, pb_d)]
    jd_d = [j["D"] - d["D"] for j, d in zip(pb_j, pb_d)]
    jd_k = [j["K"] - d["K"] for j, d in zip(pb_j, pb_d)]
    d_resid = [d["D"] - (4.0 / 9.0) * n["D"] for d, n in zip(pb_d, pb_n)]
    ratio_j = [j["K"] / n["K"] for j, n in zip(pb_j, pb_n)]
    ratio_d = [d["K"] / n["K"] for d, n in zip(pb_d, pb_n)]

    t_jd_q, p_jd_q = stats.ttest_1samp(jd_q, 0.0)
    t_jd_d, p_jd_d = stats.ttest_1samp(jd_d, 0.0)
    t_jd_k, p_jd_k = stats.ttest_1samp(jd_k, 0.0)
    t_dr, p_dr = stats.ttest_1samp(d_resid, 0.0)
    t_rj, p_rj = stats.ttest_1samp(ratio_j, 4.0 / 9.0)
    t_rd, p_rd = stats.ttest_1samp(ratio_d, 4.0 / 9.0)

    assert abs(mean_se(jd_q)[0] - 0.1030) < 1e-4 and abs(t_jd_q - 109.97) < 0.2
    assert abs(mean_se(jd_d)[0] - 0.0744) < 1e-4 and abs(p_jd_d - 0.0019) < 0.0002
    assert abs(mean_se(jd_k)[0] - 0.00093) < 2e-5 and abs(p_jd_k - 0.216) < 0.005
    assert abs(mean_se(ratio_j)[0] - 0.4501) < 1e-4 and abs(p_rj - 0.047) < 0.003
    assert abs(mean_se(ratio_d)[0] - 0.4470) < 1e-4 and abs(p_rd - 0.47) < 0.02
    print(f"[Fig. 3a Joint vs Data] Q_match diff={mean_se(jd_q)[0]:+.4f}+/-{mean_se(jd_q)[1]:.4f} (t={t_jd_q:.2f}, p={p_jd_q:.2e}); "
          f"D diff={mean_se(jd_d)[0]:+.4f}+/-{mean_se(jd_d)[1]:.4f} (p={p_jd_d:.4f}); "
          f"D_Data-(4/9)D_Native={mean_se(d_resid)[0]:+.4f}+/-{mean_se(d_resid)[1]:.4f} (p={p_dr:.2f})")
    print(f"[Fig. 3b K Invariance] K_Joint={cfgs['profile_B_joint']['K_mean']:.5f}, K_Data={cfgs['profile_B_data_only']['K_mean']:.5f}, "
          f"diff={mean_se(jd_k)[0]:+.5f}+/-{mean_se(jd_k)[1]:.5f} (p={p_jd_k:.3f}); "
          f"K_Joint/K0={mean_se(ratio_j)[0]:.4f} (p={p_rj:.3f}), K_Data/K0={mean_se(ratio_d)[0]:.4f} (p={p_rd:.2f})")

    # Equal-variance comparisons (Profile A vs Profile B vs Clifford)
    qb_a = [r["Q_born"] for r in pa_j]
    qb_b = [r["Q_born"] for r in pb_j]
    qm_a = [r["Q_match"] for r in pa_j]
    qm_b = [r["Q_match"] for r in pb_j]
    c_a = [r["C"] for r in pa_j]
    c_b = [r["C"] for r in pb_j]
    d_a = [r["D"] for r in pa_j]
    d_b = [r["D"] for r in pb_j]

    _, p_ab_b = stats.ttest_ind(qb_a, qb_b, equal_var=False)
    t_ba_d, p_ba_d = stats.ttest_ind(d_b, d_a, equal_var=False)
    tost_m02 = welch_tost(qm_a, qm_b, 0.02)
    tost_m03 = welch_tost(qm_a, qm_b, 0.03)
    tost_c02 = welch_tost(c_a, c_b, 0.02)
    tost_c03 = welch_tost(c_a, c_b, 0.03)
    assert abs(np.mean(qb_a) - np.mean(qb_b) - 0.0267) < 1e-4 and p_ab_b < 0.001
    assert abs(np.mean(d_b) - np.mean(d_a) - 0.0338) < 1e-4 and abs(t_ba_d - 15.66) < 0.2
    assert tost_m02["p_tost"] < 0.02 and tost_c02["p_tost"] < 0.005
    print(f"[Fig. 3c Equal-V] Born A-B={np.mean(qb_a)-np.mean(qb_b):+.4f} (p={p_ab_b:.2e}); "
          f"D_B-D_A={np.mean(d_b)-np.mean(d_a):+.4f} (t={t_ba_d:.2f}, p={p_ba_d:.2e}); "
          f"Matched A-B={tost_m02['diff']:+.4f} (TOST+/-0.02 p={tost_m02['p_tost']:.4f}, +/-0.03 p={tost_m03['p_tost']:.4f}); "
          f"C A-B={tost_c02['diff']:+.4f} (TOST+/-0.02 p={tost_c02['p_tost']:.4f}, +/-0.03 p={tost_c03['p_tost']:.5f})")

    # Tomography checks (Fig. 3d)
    tomo = res["tomography"]
    d_pa = tomo["profile_A_native_tomography"]["delta"]
    d_pb = tomo["profile_B_native_tomography"]["delta"]
    d_cl = tomo["clifford_native_tomography"]["delta"]
    assert abs(d_pa - 0.0166) < 2e-4 and abs(d_pb - 0.0221) < 2e-4 and abs(d_cl - 0.0161) < 2e-4
    print(f"[Fig. 3d Tomography vs Bell-SWAP] Profile A={d_pa:+.4f}, Profile B={d_pb:+.4f}, Clifford={d_cl:+.4f}")


def verify_dataset_3(d_rep: dict) -> None:
    print("\n" + "=" * 78)
    print("4. DATASET 3: REPLICATION & PACKING (229 CIRCUITS, 1,875,968 SHOTS)")
    print("=" * 78)
    assert d_rep["metadata"]["num_circuits"] == 229
    assert d_rep["metadata"]["total_shots"] == 1875968
    res = analyze_replication_and_packing(d_rep)

    # Table VIII: Virtual-T transition
    vt = res["virtual_T"]
    assert abs(vt["NT_0"]["mean"] - (-0.0042)) < 1e-4 and abs(vt["NT_0"]["se"] - 0.0052) < 1e-4
    assert abs(vt["NT_8"]["mean"] - 0.4600) < 1e-4 and abs(vt["NT_8"]["se"] - 0.0753) < 1e-4
    t_pair, p_pair = stats.ttest_rel(vt["NT_8"]["instances"], vt["NT_0"]["instances"])
    t_wel, p_wel = stats.ttest_ind(vt["NT_8"]["instances"], vt["NT_0"]["instances"], equal_var=False)
    assert abs(t_pair - 5.92) < 0.05 and abs(t_wel - 6.15) < 0.05
    print(f"[Fig. 5a / Table VIII] N_T=0: {vt['NT_0']['mean']:+.4f}+/-{vt['NT_0']['se']:.4f}; "
          f"N_T=8: {vt['NT_8']['mean']:+.4f}+/-{vt['NT_8']['se']:.4f} "
          f"(paired t={t_pair:.2f}, p={p_pair:.4f}; Welch t={t_wel:.2f}, p={p_wel:.4f})")

    # Fig. 5b-c: Optimal depth sweep
    ds = res["depth_sweep"]
    assert abs(ds["Gamma_fit"] - 0.0417) < 2e-4
    assert abs(ds["lambda_fit"] - 0.1324) < 2e-4
    assert abs(ds["d_star"] - 11.8) < 0.1
    assert abs(ds["magic"][12]["hs_margin"] - 0.3502) < 1e-4
    assert abs(ds["r_hs"] - 0.951) < 0.002 and abs(ds["mae_hs"] - 0.028) < 0.002
    print(f"[Fig. 5b-c Depth Sweep] Gamma={ds['Gamma_fit']:.4f}, lambda={ds['lambda_fit']:.4f}, "
          f"G_inf={ds['Ginf_fit']:.4f}, d*={ds['d_star']:.1f}, peak d=12: {ds['magic'][12]['hs_margin']:+.4f} "
          f"(r={ds['r_hs']:.3f}, MAE={ds['mae_hs']:.3f})")

    # Fig. 6a: Untwirled 39-branch replication
    ur = res["untwirled_replication"]
    assert len(ur["branches_40"]) == 40 and len(ur["branches_39"]) == 39
    assert abs(ur["spearman_39"] - 0.900) < 0.002 and abs(ur["pearson_39"] - 0.887) < 0.002
    assert abs(ur["wrmse_39"] - 0.038) < 0.002
    assert abs(ur["g_slope_39"] - 0.872) < 0.002 and abs(ur["g_r_39"] - 0.995) < 0.002
    wf_m, wf_se = mean_se(ur["within_filt"])
    wa_m, wa_se = mean_se(ur["within_all"])
    assert all(x > 0 for x in ur["within_filt"]) and abs(wf_m - 0.3453) < 2e-4 and abs(wa_m - 0.3472) < 2e-4
    print(f"[Fig. 6a Replication] 39/40 branches: Spearman={ur['spearman_39']:.3f}, Pearson={ur['pearson_39']:.3f}, "
          f"wRMSE={ur['wrmse_39']:.3f}; 10/10 rising: {wf_m:+.4f}+/-{wf_se:.4f} (all 40: {wa_m:+.4f}+/-{wa_se:.4f})")

    # Fig. 6b: Compression scaling m=0..3
    cs = res["compression_scaling"]
    p_post_rep = cs[0]["magic"]["pur"]
    c_m3 = cs[3]["magic"]["match_rate"]
    eps_m3 = 1.0 - math.sqrt((cs[3]["clifford"]["pur"] / p_post_rep - 0.125) / 0.875)
    c_m3_pred = (1.0 + (1.0 - eps_m3) ** 2 * cs[3]["magic"]["ideal_V"]) / 8.0
    assert abs(c_m3 - 0.1560) < 1e-4 and abs(c_m3_pred - 0.1563) < 2e-4
    print(f"[Fig. 6b Compression Scaling] m=3 (64->8) C_obs={c_m3:.4f} vs Thm. A.4 pred={c_m3_pred:.4f}")


def main() -> None:
    d_branch, d_ctrl, d_rep = load_datasets()
    tot_c = sum(d["metadata"]["num_circuits"] for d in (d_branch, d_ctrl, d_rep))
    tot_s = sum(d["metadata"]["total_shots"] for d in (d_branch, d_ctrl, d_rep))
    assert tot_c == 3522 and tot_s == 6979584

    verify_analytical_identities()
    verify_dataset_1(d_branch)
    verify_dataset_2(d_ctrl)
    verify_dataset_3(d_rep)

    print("\n" + "=" * 78)
    print(f"ALL CHECKS PASSED: {tot_c:,} hardware circuits ({tot_s:,} shots) + all theory checks verified.")
    print("=" * 78)


if __name__ == "__main__":
    main()
