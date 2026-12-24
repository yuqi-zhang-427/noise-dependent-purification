"""Shared raw-count loaders and statistical aggregators for all three hardware datasets.

Every summary statistic, per-instance table entry, and figure curve in this repository is
derived directly from the raw integer counts stored in ``data/*.json``.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy import stats
from scipy.optimize import curve_fit

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"


def load_datasets(data_dir: Path = DATA_DIR) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Load the three hardware datasets from ``data/``."""
    with open(data_dir / "branch_filtering_and_scaling.json", encoding="utf-8") as f:
        d_branch = json.load(f)
    with open(data_dir / "controlled_noise_mechanisms.json", encoding="utf-8") as f:
        d_ctrl = json.load(f)
    with open(data_dir / "replication_and_packing.json", encoding="utf-8") as f:
        d_rep = json.load(f)
    return d_branch, d_ctrl, d_rep


def mean_se(values: list[float] | np.ndarray) -> tuple[float, float]:
    """Sample mean and standard error across realizations (ddof = 1)."""
    arr = np.asarray(values, dtype=float)
    mean = float(np.mean(arr))
    se = float(np.std(arr, ddof=1) / math.sqrt(len(arr))) if len(arr) > 1 else 0.0
    return mean, se


def welch_tost(x: list[float] | np.ndarray, y: list[float] | np.ndarray, margin: float) -> dict[str, float]:
    """Two one-sided Welch t-tests (TOST) for equivalence within +/-margin plus 90% CI."""
    xa = np.asarray(x, dtype=float)
    ya = np.asarray(y, dtype=float)
    vx, vy = float(np.var(xa, ddof=1)), float(np.var(ya, ddof=1))
    nx, ny = len(xa), len(ya)
    se = math.sqrt(vx / nx + vy / ny)
    df = (vx / nx + vy / ny) ** 2 / ((vx / nx) ** 2 / (nx - 1) + (vy / ny) ** 2 / (ny - 1))
    diff = float(np.mean(xa) - np.mean(ya))
    p_lo = float(stats.t.sf((diff + margin) / se, df))
    p_hi = float(stats.t.sf((margin - diff) / se, df))
    t90 = float(stats.t.ppf(0.95, df))
    return {
        "diff": diff,
        "se": se,
        "df": df,
        "ci90_lo": diff - t90 * se,
        "ci90_hi": diff + t90 * se,
        "p_tost": max(p_lo, p_hi),
    }


def u_stat_variance(counts: list[int] | np.ndarray, d_p: int = 4) -> float:
    """Unbiased finite-shot U-statistic estimator for branch-gain variance V = D_P sum p_s^2 - 1."""
    c = np.asarray(counts, dtype=np.float64)
    s_tot = float(np.sum(c))
    return float(d_p * np.sum(c * (c - 1.0)) / (s_tot * (s_tot - 1.0)) - 1.0)


# ---------------------------------------------------------------------------
# Dataset 1: Branch Filtering (6q m=0, 10q m=2) and 14-Qubit Lightcone Scaling
# ---------------------------------------------------------------------------

def analyze_branch_filtering_and_scaling(d_branch: dict[str, Any]) -> dict[str, Any]:
    """Recompute all m=0, m=2, and 4--14 qubit scaling statistics directly from raw counts."""
    circuits = d_branch["circuits"]
    d_a, d_p = 8.0, 4.0

    # --- Isometric m=0 control (16 realizations x 4 twirls = 64 circuits) ---
    iso_by_inst: dict[tuple[str, int], list[dict[str, Any]]] = {}
    for c in circuits:
        if c["protocol"] == "isometric_control" and c["pair_type"] == "self":
            iso_by_inst.setdefault((c["mode"], int(c["instance_id"])), []).append(c)

    iso_cliff, iso_magic = [], []
    for (mode, inst_id), rows in sorted(iso_by_inst.items()):
        ms = sum(r["matched_shots"] for r in rows)
        msum = sum(r["match_sum"] for r in rows)
        rec = {"instance_id": inst_id, "overlap": float(msum / ms), "total_shots": sum(r["total_shots"] for r in rows)}
        (iso_cliff if mode == "clifford" else iso_magic).append(rec)

    iso_c_vals = [r["overlap"] for r in iso_cliff]
    iso_m_vals = [r["overlap"] for r in iso_magic]
    iso_c_mean, iso_c_se = mean_se(iso_c_vals)
    iso_m_mean, iso_m_se = mean_se(iso_m_vals)
    p_post, se_p_post = mean_se(iso_c_vals + iso_m_vals)
    t_iso, p_iso = stats.ttest_ind(iso_m_vals, iso_c_vals, equal_var=False)
    diff_iso = iso_m_mean - iso_c_mean
    se_diff_iso = math.sqrt(iso_m_se**2 + iso_c_se**2)

    # --- Compressed m=2 branch filtering (14 self-overlap realizations x 4 twirls = 56 circuits) ---
    comp_by_inst: dict[tuple[str, str, int], list[dict[str, Any]]] = {}
    for c in circuits:
        if c["protocol"] == "compressed_branch_filtering" and c["pair_type"] == "self":
            comp_by_inst.setdefault((c["mode"], c["ensemble"], int(c["instance_id"])), []).append(c)

    # First pass to extract Clifford baseline for independent eps_pre calibration
    raw_inst_rows = []
    for (mode, ens, inst_id), rows in sorted(comp_by_inst.items()):
        tot_sh = sum(r["total_shots"] for r in rows)
        tot_ms = sum(r["matched_shots"] for r in rows)
        tot_msum = sum(r["match_sum"] for r in rows)
        c_rate = float(tot_ms / tot_sh)
        q_match = float(tot_msum / tot_ms)
        g_ex = np.array(rows[0]["ideal_g"], dtype=float)
        v_ex = float(rows[0]["ideal_V"])

        cnt1 = np.array([sum(r["branches"][s]["count_copy1"] for r in rows) for s in range(4)], dtype=float)
        cnt2 = np.array([sum(r["branches"][s]["count_copy2"] for r in rows) for s in range(4)], dtype=float)
        p_marg = 0.5 * (cnt1 + cnt2) / tot_sh
        p_marg = p_marg / np.sum(p_marg)

        br_ms = np.array([sum(r["branches"][s]["matched_shots"] for r in rows) for s in range(4)], dtype=float)
        br_msum = np.array([sum(r["branches"][s]["match_sum"] for r in rows) for s in range(4)], dtype=float)
        q_br = br_msum / br_ms
        se_br = np.sqrt(np.maximum(0.0, 1.0 - q_br**2) / br_ms)
        q_born = float(np.sum(p_marg * q_br))
        g_meas = d_p * p_marg

        if mode == "magic":
            hi_idx, lo_idx = int(np.argmax(g_ex)), int(np.argmin(g_ex))
            within_delta = float(q_br[hi_idx] - q_br[lo_idx])
            rho_in = float(stats.spearmanr(g_ex, q_br).statistic)
            g_slope = float(stats.linregress(g_ex, g_meas).slope)
        else:
            within_delta = float(np.max(q_br) - np.min(q_br))
            rho_in = float("nan")
            g_slope = float("nan")

        raw_inst_rows.append({
            "mode": mode,
            "ensemble": ens,
            "instance_id": inst_id,
            "input_copy1": int(rows[0]["input_copy1"]),
            "V": v_ex,
            "C": c_rate,
            "Q_born": q_born,
            "Q_match": q_match,
            "D": float(q_match - q_born),
            "within_delta": within_delta,
            "rho_in": rho_in,
            "g_slope": g_slope,
            "g_exact": g_ex,
            "g_meas": g_meas,
            "p_marg": p_marg,
            "q_br": q_br,
            "se_br": se_br,
            "br_ms": br_ms,
            "total_shots": tot_sh,
            "matched_shots": tot_ms,
        })

    cliff_rows = [r for r in raw_inst_rows if r["ensemble"] == "clifford"]
    unb_rows = [r for r in raw_inst_rows if r["ensemble"] == "magic_unbiased"]
    hiv_rows = [r for r in raw_inst_rows if r["ensemble"] == "magic_high_variance"]
    magic_rows = unb_rows + hiv_rows

    cl_q_mean, cl_q_se = mean_se([r["Q_match"] for r in cliff_rows])
    eps_pre = 1.0 - math.sqrt((cl_q_mean / p_post - 1.0 / d_a) / (1.0 - 1.0 / d_a))
    w1 = 1.0 - eps_pre
    d_eps_d_cl = -1.0 / (2.0 * w1 * p_post * (1.0 - 1.0 / d_a))
    d_eps_d_p = cl_q_mean / (2.0 * w1 * (p_post**2) * (1.0 - 1.0 / d_a))
    se_eps_pre = math.sqrt((d_eps_d_cl * cl_q_se) ** 2 + (d_eps_d_p * se_p_post) ** 2)

    # Populate calibrated predictions and 32-branch table
    branches_32 = []
    for r in raw_inst_rows:
        g_ex = r["g_exact"]
        w_ex = ((1.0 - eps_pre) * g_ex) / ((1.0 - eps_pre) * g_ex + eps_pre)
        p_obs_pr = ((1.0 - eps_pre) * g_ex + eps_pre) / d_p
        q_br_pred = p_post * (w_ex**2 + (1.0 - w_ex**2) / d_a)
        r["C_pred"] = float((1.0 + (1.0 - eps_pre) ** 2 * r["V"]) / d_p)
        r["C_resid"] = float(r["C"] - r["C_pred"])
        r["Q_born_pred"] = float(np.sum(p_obs_pr * q_br_pred))
        w2_m = ((1.0 - eps_pre) ** 2 * (1.0 + r["V"])) / (1.0 + (1.0 - eps_pre) ** 2 * r["V"])
        r["Q_match_pred"] = float(p_post * (w2_m + (1.0 - w2_m) / d_a))
        if r["mode"] == "magic":
            for s in range(4):
                branches_32.append({
                    "ensemble": r["ensemble"],
                    "instance_id": r["instance_id"],
                    "s": s,
                    "g_exact": float(g_ex[s]),
                    "g_meas": float(r["g_meas"][s]),
                    "q_obs": float(r["q_br"][s]),
                    "se": float(r["se_br"][s]),
                    "q_pred": float(q_br_pred[s]),
                    "matched_shots": int(r["br_ms"][s]),
                })

    branches_32.sort(key=lambda b: b["g_exact"])
    gx32 = np.array([b["g_exact"] for b in branches_32])
    gm32 = np.array([b["g_meas"] for b in branches_32])
    qy32 = np.array([b["q_obs"] for b in branches_32])
    qp32 = np.array([b["q_pred"] for b in branches_32])
    se32 = np.array([b["se"] for b in branches_32])
    rho_32, p_rho_32 = stats.spearmanr(gx32, qy32)
    r_32, p_r_32 = stats.pearsonr(qy32, qp32)
    inv_v = 1.0 / (se32**2)
    wrmse_32 = math.sqrt(float(np.sum(inv_v * (qy32 - qp32) ** 2) / np.sum(inv_v)))
    ord_g = np.argsort(gx32)
    bot3_obs, bot3_pred = float(np.mean(qy32[ord_g[:3]])), float(np.mean(qp32[ord_g[:3]]))
    top3_obs, top3_pred = float(np.mean(qy32[ord_g[-3:]])), float(np.mean(qp32[ord_g[-3:]]))
    g_lr = stats.linregress(gx32, gm32)

    # 14-instance regression C(V) and correlation Q(V)
    all_v = np.array([r["V"] for r in raw_inst_rows])
    all_c = np.array([r["C"] for r in raw_inst_rows])
    all_qm = np.array([r["Q_match"] for r in raw_inst_rows])
    c_lr = stats.linregress(all_v, all_c)
    r_qv, p_qv = stats.pearsonr(all_v, all_qm)

    # --- Large-n lightcone scaling (4--14 qubits, 132 + 30 = 162 circuits) ---
    lc_by_inst: dict[tuple[str, int, int, str, int], list[dict[str, Any]]] = {}
    for c in circuits:
        if c["protocol"] in ("lightcone_width_scaling", "lightcone_depth_sweep"):
            key = (c["protocol"], int(c["n_phys"]), int(c["depth"]), c["regime"], int(c["instance_id"]))
            lc_by_inst.setdefault(key, []).append(c)

    lc_inst_records = []
    for (proto, n_phys, depth, regime, inst_id), rows in sorted(lc_by_inst.items()):
        pooled = np.sum([r["logical_counts"] for r in rows], axis=0)
        v_meas = u_stat_variance(pooled, d_p=4)
        lc_inst_records.append({
            "protocol": proto,
            "n_phys": n_phys,
            "depth": depth,
            "regime": regime,
            "mode": rows[0]["mode"],
            "instance_id": inst_id,
            "V_exact": float(rows[0]["ideal_V"]),
            "V_meas": v_meas,
            "total_shots": int(np.sum(pooled)),
        })

    width_summary = {}
    for n_phys in [2, 4, 6, 8, 10, 12]:
        v_haar = 3.0 / (2 ** (n_phys + 2) + 1)
        sh = [r for r in lc_inst_records if r["protocol"] == "lightcone_width_scaling" and r["n_phys"] == n_phys and r["regime"] == "shallow_magic"]
        dp = [r for r in lc_inst_records if r["protocol"] == "lightcone_width_scaling" and r["n_phys"] == n_phys and r["regime"] == "deep_magic"]
        cl = [r for r in lc_inst_records if r["protocol"] == "lightcone_width_scaling" and r["n_phys"] == n_phys and r["regime"] == "shallow_clifford"]
        sh_m, sh_se = mean_se([r["V_meas"] for r in sh])
        dp_m, dp_se = mean_se([r["V_meas"] for r in dp])
        cl_m, cl_se = mean_se([r["V_meas"] for r in cl])
        width_summary[n_phys] = {
            "n_phys": n_phys,
            "N_total": n_phys + 2,
            "D_A": 1 << n_phys,
            "V_Haar": v_haar,
            "shallow_mean": sh_m,
            "shallow_se": sh_se,
            "shallow_exact": float(np.mean([r["V_exact"] for r in sh])),
            "deep_mean": dp_m,
            "deep_se": dp_se,
            "cliff_mean": cl_m,
            "cliff_se": cl_se,
            "enhancement_over_Haar": sh_m / v_haar,
            "shallow_instances": sh,
            "deep_instances": dp,
            "cliff_instances": cl,
        }

    depth_summary = {}
    for depth in [2, 3, 4, 6, 8, 12, 16]:
        if depth == 3:
            recs = width_summary[6]["shallow_instances"]
        elif depth == 12:
            recs = width_summary[6]["deep_instances"]
        else:
            recs = [r for r in lc_inst_records if r["protocol"] == "lightcone_depth_sweep" and r["depth"] == depth]
        dm, dse = mean_se([r["V_meas"] for r in recs])
        depth_summary[depth] = {
            "depth": depth,
            "mean_V_meas": dm,
            "se_V_meas": dse,
            "mean_V_exact": float(np.mean([r["V_exact"] for r in recs])),
            "instances": recs,
        }

    magic_69 = [r for r in lc_inst_records if r["mode"] == "magic"]
    r_lc69, p_lc69 = stats.pearsonr([r["V_exact"] for r in magic_69], [r["V_meas"] for r in magic_69])

    return {
        "isometric": {
            "clifford": iso_cliff,
            "magic": iso_magic,
            "cliff_mean": iso_c_mean,
            "cliff_se": iso_c_se,
            "magic_mean": iso_m_mean,
            "magic_se": iso_m_se,
            "diff": diff_iso,
            "se_diff": se_diff_iso,
            "welch_t": float(t_iso),
            "welch_p": float(p_iso),
            "P_post": p_post,
            "se_P_post": se_p_post,
        },
        "calibration": {
            "P_post": p_post,
            "se_P_post": se_p_post,
            "cl_Q_match": cl_q_mean,
            "se_cl_Q_match": cl_q_se,
            "eps_pre": eps_pre,
            "se_eps_pre": se_eps_pre,
        },
        "compressed": {
            "all_instances": raw_inst_rows,
            "clifford": cliff_rows,
            "magic_unbiased": unb_rows,
            "magic_high_variance": hiv_rows,
            "magic_all": magic_rows,
            "branches_32": branches_32,
            "branch_spearman_rho": float(rho_32),
            "branch_spearman_p": float(p_rho_32),
            "branch_pearson_r": float(r_32),
            "branch_pearson_p": float(p_r_32),
            "branch_wrmse": wrmse_32,
            "bot3_obs": bot3_obs,
            "bot3_pred": bot3_pred,
            "top3_obs": top3_obs,
            "top3_pred": top3_pred,
            "g_slope_32": float(g_lr.slope),
            "g_intercept_32": float(g_lr.intercept),
            "g_r_32": float(g_lr.rvalue),
            "c_vs_v_reg": c_lr,
            "r_qv": float(r_qv),
            "p_qv": float(p_qv),
        },
        "lightcone": {
            "width_summary": width_summary,
            "depth_summary": depth_summary,
            "magic_69": magic_69,
            "r_69": float(r_lc69),
            "p_69": float(p_lc69),
        },
    }


# ---------------------------------------------------------------------------
# Dataset 2: 8-Qubit Controlled-Noise Mechanisms & Parallel Pauli Tomography
# ---------------------------------------------------------------------------

def _decode_tomography_config(recs: list[dict[str, Any]]) -> dict[str, Any]:
    """Decode parallel 2-qubit Pauli tomography directly from raw 8-bit measurement counts."""
    n_phys, m_post = 2, 2
    n_tot = n_phys + m_post
    n_br = 1 << m_post
    mask_phys = (1 << n_phys) - 1
    mask_post = n_br - 1
    paulis_15 = [
        p0 + p1
        for p0 in ("I", "X", "Y", "Z")
        for p1 in ("I", "X", "Y", "Z")
        if not (p0 == "I" and p1 == "I")
    ]
    accum = {c: {s: {p: [0.0, 0] for p in paulis_15} for s in range(n_br)} for c in ("copy1", "copy2")}
    anc_cnt = {"copy1": np.zeros(n_br, dtype=np.int64), "copy2": np.zeros(n_br, dtype=np.int64)}
    tot_shots = 0

    for rec in recs:
        b0, b1 = rec["pauli_basis"][0], rec["pauli_basis"][1]
        b_flip = int(rec["ancilla_flip_mask"])
        for bstr, cnt in rec["counts"].items():
            bits = int(bstr.replace(" ", ""), 2)
            tot_shots += cnt
            ba = bits & mask_phys
            sa = ((bits >> n_phys) & mask_post) ^ b_flip
            bb = (bits >> n_tot) & mask_phys
            sb = ((bits >> (n_tot + n_phys)) & mask_post) ^ b_flip
            anc_cnt["copy1"][sa] += cnt
            anc_cnt["copy2"][sb] += cnt
            for cname, b_phys, s_br in (("copy1", ba, sa), ("copy2", bb, sb)):
                z0 = 1.0 if ((b_phys & 1) == 0) else -1.0
                z1 = 1.0 if (((b_phys >> 1) & 1) == 0) else -1.0
                d = accum[cname][s_br]
                d[b0 + "I"][0] += z0 * cnt
                d[b0 + "I"][1] += cnt
                d["I" + b1][0] += z1 * cnt
                d["I" + b1][1] += cnt
                d[b0 + b1][0] += (z0 * z1) * cnt
                d[b0 + b1][1] += cnt

    out: dict[str, Any] = {"total_shots": int(tot_shots), "copies": {}}
    for cname in ("copy1", "copy2"):
        p_obs = anc_cnt[cname] / max(tot_shots, 1)
        p_born = 0.0
        br_rows = []
        for s in range(n_br):
            sum_sq = 0.0
            valid = True
            for p in paulis_15:
                sval, ncnt = accum[cname][s][p]
                if ncnt >= 2:
                    mu = sval / ncnt
                    sum_sq += (ncnt * mu * mu - 1.0) / (ncnt - 1.0)
                else:
                    valid = False
            pur_s = 0.25 * (1.0 + sum_sq) if valid else float("nan")
            br_rows.append({"s": s, "p_obs": float(p_obs[s]), "purity": pur_s})
            if valid:
                p_born += float(p_obs[s]) * pur_s
        out["copies"][cname] = {"born_purity": float(p_born), "branches": br_rows}
    return out


def analyze_controlled_noise(d_ctrl: dict[str, Any]) -> dict[str, Any]:
    """Recompute all 8 Bell-SWAP configurations, 3 tomography calibrations, and tests from raw counts."""
    records = d_ctrl["records"]
    by_cfg_bell: dict[str, list[dict[str, Any]]] = {}
    by_cfg_tomo: dict[str, list[dict[str, Any]]] = {}
    for r in records:
        if r["measurement_type"] == "bell_swap":
            by_cfg_bell.setdefault(r["configuration"], []).append(r)
        else:
            by_cfg_tomo.setdefault(r["configuration"], []).append(r)

    configs: dict[str, Any] = {}
    for cfg, recs in sorted(by_cfg_bell.items()):
        by_inst: dict[int, list[dict[str, Any]]] = {}
        for r in recs:
            by_inst.setdefault(int(r["instance_id"]), []).append(r)

        inst_rows = []
        for inst_id in sorted(by_inst.keys()):
            i_recs = by_inst[inst_id]
            tot_sh = sum(r["total_shots"] for r in i_recs)
            cnt1 = np.zeros(4, dtype=np.int64)
            cnt2 = np.zeros(4, dtype=np.int64)
            br_ms = np.zeros(4, dtype=np.int64)
            br_msum = np.zeros(4, dtype=np.float64)
            for r in i_recs:
                for b in r["branches"]:
                    s = b["s"]
                    cnt1[s] += b["count_copy1"]
                    cnt2[s] += b["count_copy2"]
                    br_ms[s] += b["matched_shots"]
                    br_msum[s] += b["match_sum"]

            p_marg = 0.5 * (cnt1 + cnt2) / tot_sh
            tot_ms = int(np.sum(br_ms))
            tot_msum = float(np.sum(br_msum))
            c_rate = float(tot_ms / tot_sh)
            q_match = float(tot_msum / tot_ms)
            se_match = math.sqrt(max(0.0, 1.0 - q_match**2) / tot_ms)
            g_ex = np.array(i_recs[0]["ideal_g"], dtype=float)

            q_born = 0.0
            q_br = []
            for s in range(4):
                ns = int(br_ms[s])
                ov_s = float(br_msum[s] / ns) if ns > 0 else float("nan")
                q_br.append(ov_s)
                if not math.isnan(ov_s):
                    q_born += float(p_marg[s]) * ov_s

            hi_s, lo_s = int(np.argmax(g_ex)), int(np.argmin(g_ex))
            within_delta = float(q_br[hi_s] - q_br[lo_s]) if not (math.isnan(q_br[hi_s]) or math.isnan(q_br[lo_s])) else float("nan")
            k_val = float(c_rate * (q_match - 0.25))
            v_obs = float(4.0 * np.sum(p_marg**2) - 1.0)
            inst_rows.append({
                "instance_id": inst_id,
                "total_shots": tot_sh,
                "matched_shots": tot_ms,
                "C": c_rate,
                "C_shot_se": math.sqrt(c_rate * (1.0 - c_rate) / tot_sh),
                "Q_born": q_born,
                "Q_match": q_match,
                "Q_match_shot_se": se_match,
                "D": float(q_match - q_born),
                "within_delta": within_delta,
                "V_obs": v_obs,
                "K": k_val,
                "q_branches": q_br,
            })

        configs[cfg] = {
            "instances": inst_rows,
            "C_mean": mean_se([r["C"] for r in inst_rows])[0],
            "C_se": mean_se([r["C"] for r in inst_rows])[1],
            "Q_born_mean": mean_se([r["Q_born"] for r in inst_rows])[0],
            "Q_born_se": mean_se([r["Q_born"] for r in inst_rows])[1],
            "Q_match_mean": mean_se([r["Q_match"] for r in inst_rows])[0],
            "Q_match_se": mean_se([r["Q_match"] for r in inst_rows])[1],
            "D_mean": mean_se([r["D"] for r in inst_rows])[0],
            "D_se": mean_se([r["D"] for r in inst_rows])[1],
            "within_mean": mean_se([r["within_delta"] for r in inst_rows])[0],
            "within_se": mean_se([r["within_delta"] for r in inst_rows])[1],
            "V_obs_mean": mean_se([r["V_obs"] for r in inst_rows])[0],
            "V_obs_se": mean_se([r["V_obs"] for r in inst_rows])[1],
            "K_mean": mean_se([r["K"] for r in inst_rows])[0],
            "K_se": mean_se([r["K"] for r in inst_rows])[1],
        }

    # Tomography checks vs Instance 1 Native Bell-SWAP
    tomo_checks: dict[str, Any] = {}
    for t_cfg, b_cfg in [
        ("profile_A_native_tomography", "profile_A_native"),
        ("profile_B_native_tomography", "profile_B_native"),
        ("clifford_native_tomography", "clifford_native"),
    ]:
        t_res = _decode_tomography_config(by_cfg_tomo[t_cfg])
        p1 = t_res["copies"]["copy1"]["born_purity"]
        p2 = t_res["copies"]["copy2"]["born_purity"]
        p_avg = 0.5 * (p1 + p2)
        bell_b = configs[b_cfg]["instances"][0]["Q_born"]
        tomo_checks[t_cfg] = {
            "copy1_born": p1,
            "copy2_born": p2,
            "avg_born": p_avg,
            "bell_swap_born": bell_b,
            "delta": p_avg - bell_b,
        }

    return {"configs": configs, "tomography": tomo_checks}


# ---------------------------------------------------------------------------
# Dataset 3: Independent Replication, Virtual-T Transition, Depth & m-Scaling
# ---------------------------------------------------------------------------

def analyze_replication_and_packing(d_rep: dict[str, Any]) -> dict[str, Any]:
    """Recompute Appendix E (Figs. 5 and 6, Table VIII) directly from raw counts."""
    circuits = d_rep["circuits"]

    # --- Virtual-T transition (8q, 7 settings x 3 instances) ---
    settings_order = ["NT_0", "NT_1", "NT_2", "NT_3", "NT_4", "NT_8", "full_continuous"]
    vt_table = {}
    for st in settings_order:
        cs = [c for c in circuits if c["protocol"] == "virtual_T_transition" and c["setting"] == st]
        inst_vals = []
        for inst_id in [1, 2, 3]:
            ps = np.mean([c["match_sum"] / c["matched_shots"] for c in cs if c["instance_id"] == inst_id and c["pair_type"] == "self"])
            pw = np.mean([c["match_sum"] / c["matched_shots"] for c in cs if c["instance_id"] == inst_id and c["pair_type"] == "worst"])
            inst_vals.append(float(ps - pw))
        selfs = [c for c in cs if c["pair_type"] == "self"]
        worsts = [c for c in cs if c["pair_type"] == "worst"]
        p_mean = float(np.mean([c["match_sum"] / c["matched_shots"] for c in selfs]))
        w_mean = float(np.mean([c["match_sum"] / c["matched_shots"] for c in worsts]))
        w_ex = float(np.mean([c["ideal_overlap"] for c in worsts]))
        se_self = math.sqrt(np.mean([(1.0 - (c["match_sum"] / c["matched_shots"]) ** 2) / c["matched_shots"] for c in selfs]) / len(selfs))
        se_worst = math.sqrt(np.mean([(1.0 - (c["match_sum"] / c["matched_shots"]) ** 2) / c["matched_shots"] for c in worsts]) / len(worsts))
        m_val, se_val = mean_se(inst_vals)
        vt_table[st] = {
            "instances": inst_vals,
            "mean": m_val,
            "se": se_val,
            "shot_se": math.sqrt(se_self**2 + se_worst**2),
            "ideal_worst_overlap": w_ex,
            "cos2_worst_obs": w_mean / p_mean,
        }

    # --- Depth sweep margin (12q, d=1..36) ---
    depths = [1, 2, 4, 6, 8, 12, 16, 20, 28, 36]
    ds_magic, ds_cliff = {}, {}
    for mode, target, d_list in [("magic", ds_magic, depths), ("clifford", ds_cliff, [6, 12])]:
        for dp in d_list:
            selfs = [c for c in circuits if c["protocol"] == "depth_sweep_margin" and c["mode"] == mode and c["depth"] == dp and c["pair_type"] == "self"]
            worsts = [c for c in circuits if c["protocol"] == "depth_sweep_margin" and c["mode"] == mode and c["depth"] == dp and c["pair_type"] == "worst"]
            p_mean = float(np.mean([c["match_sum"] / c["matched_shots"] for c in selfs]))
            w_mean = float(np.mean([c["match_sum"] / c["matched_shots"] for c in worsts]))
            p_se = math.sqrt(np.mean([(1.0 - (c["match_sum"] / c["matched_shots"]) ** 2) / c["matched_shots"] for c in selfs]) / len(selfs))
            w_se = math.sqrt(np.mean([(1.0 - (c["match_sum"] / c["matched_shots"]) ** 2) / c["matched_shots"] for c in worsts]) / len(worsts))
            target[dp] = {
                "pur": p_mean,
                "pur_se": p_se,
                "worst_ov": w_mean,
                "cos2_worst": w_mean / p_mean,
                "worst_exact": float(np.mean([c["ideal_overlap"] for c in worsts])),
                "hs_margin": p_mean - w_mean,
                "hs_se": math.sqrt(p_se**2 + w_se**2),
            }

    d_arr = np.array(depths, dtype=float)
    purs_arr = np.array([ds_magic[d]["pur"] for d in depths])
    wex_arr = np.array([ds_magic[d]["worst_exact"] for d in depths])
    hs_arr = np.array([ds_magic[d]["hs_margin"] for d in depths])

    def pur_mod(dp, p0, gamma):
        return p0 * (np.exp(-gamma * dp) + (1.0 - np.exp(-gamma * dp)) / 16.0)

    def scr_mod(dp, g_inf, lam):
        return g_inf + (1.0 - g_inf) * np.exp(-lam * (dp - 1.0))

    (p0_fit, gamma_fit), _ = curve_fit(pur_mod, d_arr, purs_arr, p0=[0.88, 0.04])
    (ginf_fit, lam_fit), _ = curve_fit(scr_mod, d_arr, wex_arr, p0=[0.18, 0.15])
    d_star = 1.0 + (1.0 / lam_fit) * math.log(1.0 + lam_fit / gamma_fit)
    hs_pred = p0_fit * np.exp(-gamma_fit * d_arr) * (1.0 - scr_mod(d_arr, ginf_fit, lam_fit))
    r_hs, p_hs = stats.pearsonr(hs_arr, hs_pred)
    mae_hs = float(np.mean(np.abs(hs_arr - hs_pred)))

    # --- Compression scaling (m = 0, 1, 2, 3) ---
    comp_scale = {}
    for m_val in [0, 1, 2, 3]:
        comp_scale[m_val] = {}
        for mode in ["clifford", "magic"]:
            selfs = [c for c in circuits if c["protocol"] == "compression_scaling" and c["m_post"] == m_val and c["mode"] == mode and c["pair_type"] == "self"]
            worsts = [c for c in circuits if c["protocol"] == "compression_scaling" and c["m_post"] == m_val and c["mode"] == mode and c["pair_type"] == "worst"]
            p_m = float(np.mean([c["match_sum"] / c["matched_shots"] for c in selfs]))
            w_m = float(np.mean([c["match_sum"] / c["matched_shots"] for c in worsts]))
            mr_m = float(np.mean([c["matched_shots"] / c["total_shots"] for c in selfs]))
            v_ex = float(np.mean([np.var(c["ideal_g"]) for c in selfs]))
            comp_scale[m_val][mode] = {
                "pur": p_m,
                "worst_ov": w_m,
                "hs_margin": p_m - w_m,
                "match_rate": mr_m,
                "ideal_V": v_ex,
            }

    # --- Untwirled 39-branch replication (10q, n=3, m=2, d=5) ---
    r2_cl_self = [c for c in circuits if c["protocol"] == "untwirled_branch_replication" and c["mode"] == "clifford" and c["pair_type"] == "self"]
    r2_mg_self = [c for c in circuits if c["protocol"] == "untwirled_branch_replication" and c["mode"] == "magic" and c["pair_type"] == "self"]
    cl_pur = float(np.mean([c["match_sum"] / c["matched_shots"] for c in r2_cl_self]))
    p_post_rep = comp_scale[0]["magic"]["pur"]
    d_a = 8.0
    eps_rep = 1.0 - math.sqrt((cl_pur / p_post_rep - 1.0 / d_a) / (1.0 - 1.0 / d_a))

    br_all_40, br_filt_39 = [], []
    within_filt, within_all = [], []
    for c in r2_mg_self:
        sh = c["total_shots"]
        g_ex = c["ideal_g"]
        c_all, c_filt = [], []
        for b in c["branches"]:
            s = b["s"]
            # Copy-1 marginal branch gain (matching Fig. 6a inset)
            g_meas = 4.0 * b["count_copy1"] / sh
            q_obs = float(b["match_sum"] / b["matched_shots"])
            se_obs = math.sqrt(max(0.0, 1.0 - q_obs**2) / b["matched_shots"])
            w_s = ((1.0 - eps_rep) * g_ex[s]) / ((1.0 - eps_rep) * g_ex[s] + eps_rep)
            q_pred = p_post_rep * (w_s**2 + (1.0 - w_s**2) / d_a)
            row = {
                "input": int(c["input_copy1"]),
                "s": s,
                "g_exact": float(g_ex[s]),
                "g_meas": float(g_meas),
                "q_obs": q_obs,
                "se": se_obs,
                "q_pred": q_pred,
                "matched_shots": int(b["matched_shots"]),
            }
            br_all_40.append(row)
            c_all.append(row)
            if b["matched_shots"] >= 25:
                br_filt_39.append(row)
                c_filt.append(row)
        c_all_hi = max(c_all, key=lambda x: x["g_exact"])
        c_all_lo = min(c_all, key=lambda x: x["g_exact"])
        within_all.append(c_all_hi["q_obs"] - c_all_lo["q_obs"])
        c_f_hi = max(c_filt, key=lambda x: x["g_exact"])
        c_f_lo = min(c_filt, key=lambda x: x["g_exact"])
        within_filt.append(c_f_hi["q_obs"] - c_f_lo["q_obs"])

    br_filt_39.sort(key=lambda b: b["g_exact"])
    gx39 = np.array([b["g_exact"] for b in br_filt_39])
    gm39 = np.array([b["g_meas"] for b in br_filt_39])
    qy39 = np.array([b["q_obs"] for b in br_filt_39])
    qp39 = np.array([b["q_pred"] for b in br_filt_39])
    se39 = np.array([b["se"] for b in br_filt_39])
    rho_39, _ = stats.spearmanr(gx39, qy39)
    r_39, _ = stats.pearsonr(qy39, qp39)
    inv_v39 = 1.0 / (se39**2)
    wrmse_39 = math.sqrt(float(np.sum(inv_v39 * (qy39 - qp39) ** 2) / np.sum(inv_v39)))
    g39_lr = stats.linregress(gx39, gm39)

    return {
        "virtual_T": vt_table,
        "depth_sweep": {
            "magic": ds_magic,
            "clifford": ds_cliff,
            "P0_fit": float(p0_fit),
            "Gamma_fit": float(gamma_fit),
            "Ginf_fit": float(ginf_fit),
            "lambda_fit": float(lam_fit),
            "d_star": float(d_star),
            "r_hs": float(r_hs),
            "p_hs": float(p_hs),
            "mae_hs": mae_hs,
        },
        "compression_scaling": comp_scale,
        "untwirled_replication": {
            "P_post": p_post_rep,
            "cliff_pur": cl_pur,
            "eps_pre": eps_rep,
            "branches_40": br_all_40,
            "branches_39": br_filt_39,
            "spearman_39": float(rho_39),
            "pearson_39": float(r_39),
            "wrmse_39": wrmse_39,
            "g_slope_39": float(g39_lr.slope),
            "g_r_39": float(g39_lr.rvalue),
            "within_filt": within_filt,
            "within_all": within_all,
        },
    }
