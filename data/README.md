# Hardware Datasets

This directory contains the three globally interleaved superconducting-processor datasets reported in *Noise-Dependent Purification in Projected Quantum Ensembles* (Appendix D.1), totaling **3,522 circuits** and **6,979,584 shots** ($6.98 \times 10^6$ shots).

All circuits were executed on a 156-qubit superconducting heavy-hex processor (Heron architecture) with native gate set $\{\mathrm{CZ}, \sqrt{X}, R_z(\theta), X\}$, zero hardware error mitigation, zero dynamical decoupling, and global randomized circuit interleaving within each execution batch.

## Dataset Summary

| File | Circuits | Shots | Manuscript Figures & Tables |
|---|---:|---:|---|
| `branch_filtering_and_scaling.json` | 290 | 2,375,680 | Figs. 2, 4; Tables II, III, VI, VII |
| `controlled_noise_mechanisms.json` | 3,003 | 2,727,936 | Fig. 3; Tables IV, V, VII |
| `replication_and_packing.json` | 229 | 1,875,968 | Figs. 5, 6; Table VIII |
| **Total** | **3,522** | **6,979,584** | **All hardware results (Appendices D–E)** |

---

## 1. `branch_filtering_and_scaling.json`

Schedule-locked absorbed Pauli-twirled branch-filtering circuits ($m=0$ isometric control and $m=2$ compressed circuits) interleaved with native 14-qubit linear-chain ancilla-marginal scaling circuits (8,192 shots per circuit).

- **`metadata`**: Architecture metadata, shot count, template gate counts (`cz`, `sx`, `x`, `depth_2q`), and totals.
- **`circuits`** (290 entries), organized by `protocol`:
  - `isometric_control` (64 circuits): 8 Clifford + 8 magic realizations ($n=3, m=0, d=5$, 6 qubits, 4 twirls each; calibrates $P_{\mathrm{post}}$).
  - `compressed_branch_filtering` (64 circuits): 6 entangled flat Clifford + 4 unbiased magic + 4 high-$V$ magic self-overlap realizations ($n=3, m=2, d=5$, 10 qubits, 4 twirls each; 56 self-overlap circuits plus 8 paired worst-pair probe circuits).
  - `lightcone_width_scaling` (132 circuits): Native linear chains across $n \in \{2, 4, 6, 8, 10, 12\}$ ($m=2$, $N = 4\text{--}14$ qubits, zero routing SWAPs) at shallow $d=3$ magic (6 realizations $\times$ 2 complementary readout flips), deep $d=12$ magic (3 $\times$ 2), and Clifford $d=3$ (2 $\times$ 2).
  - `lightcone_depth_sweep` (30 circuits): Additional $n=6$ ($N=8$) depths $d \in \{2, 4, 6, 8, 16\}$ (3 realizations $\times$ 2 readout flips each).

### Key Fields

- For `measurement_type == "bell_swap"`:
  - `total_shots`: Executed shots for the circuit.
  - `matched_shots`: Number of shots where copy 1 and copy 2 recorded identical logical ancilla outcomes $s_1 = s_2$.
  - `match_sum`: Sum of $\pm 1$ destructive Bell-SWAP parity eigenvalues over all matched shots; the matched Bell-SWAP overlap is `match_sum / matched_shots` and the matching probability is `matched_shots / total_shots`.
  - `branches`: List of $D_P = 2^m$ branch entries, each containing logical outcome `s`, marginal ancilla counts `count_copy1` and `count_copy2`, branch `matched_shots`, and branch `match_sum`.
- For `measurement_type == "ancilla_marginal"`:
  - `logical_counts`: Four-element integer count vector $[c_0, c_1, c_2, c_3]$ after classically inverting `ancilla_flip_mask`. Pooling the two complementary readout-flip circuits (`twirl_id` 0 and 1) per `instance_id` yields the unbiased finite-shot variance estimate $\widehat{V} = 4\sum_s c_s(c_s - 1)/[S(S - 1)] - 1$.

---

## 2. `controlled_noise_mechanisms.json`

8-qubit center-symmetric controlled-noise dataset ($n=2, m=2, d=4$, $\epsilon = 1/3$, 3,003 circuits across 4 interleaved execution blocks, 2,727,936 total shots).

- **`metadata`**: Circuit geometry, depolarizing strength $\epsilon = 1/3$, native gate counts for Bell-SWAP (`20 CZ, 96 SX, 0 X`) and parallel tomography (`12 CZ, 80 SX, 0 X`), and totals.
- **`records`** (3,003 entries), organized by `configuration` (every record includes `total_shots` summing to 2,727,936):
  - Bell-SWAP configurations (`measurement_type == "bell_swap"`, 2,976 records; 3 independent circuit realizations `instance_id` $\in \{1, 2, 3\}$ per configuration):
    - `profile_B_native`, `profile_A_native`, `clifford_native` (12 circuits each: 3 instances $\times$ 4 twirls).
    - `profile_B_joint`, `profile_A_joint`, `clifford_joint` (876 circuits each: 3 instances $\times$ 292 fault-pattern circuits).
    - `profile_B_data_only`, `profile_B_ancilla_only` (156 circuits each: 3 instances $\times$ 52 fault-pattern circuits).
  - Parallel single-copy Pauli tomography (`measurement_type == "tomography"`, 27 records; Instance 1 of each native profile across all $3^2 = 9$ two-qubit Pauli bases, 8,192 shots per basis):
    - `profile_A_native_tomography`, `profile_B_native_tomography`, `clifford_native_tomography`.
    - Each record stores the complete raw 8-bit measurement histogram in `counts` (little-endian bit ordering: bits 0–1 physical copy 1, bits 2–3 ancilla copy 1, bits 4–5 physical copy 2, bits 6–7 ancilla copy 2, with ancilla bits XOR-decoded via `ancilla_flip_mask`).

---

## 3. `replication_and_packing.json`

Independent untwirled multi-protocol dataset executed on disjoint physical qubits (229 circuits $\times$ 8,192 shots = 1,875,968 shots).

- **`circuits`** (229 entries), organized by `protocol`:
  - `virtual_T_transition` (63 circuits): 8-qubit ($n=3, m=1, d=4$) virtual-$T$ sweep across `setting` $\in \{\text{NT\_0}, \text{NT\_1}, \text{NT\_2}, \text{NT\_3}, \text{NT\_4}, \text{NT\_8}, \text{full\_continuous}\}$ and 3 independent circuit realizations (Fig. 5a, Table VIII).
  - `untwirled_branch_replication` (18 circuits): 10-qubit ($n=3, m=2, d=5$) untwirled branch replication across 10 computational-basis inputs (40 raw branches; 39 branches with $\ge 25$ matched shots; Fig. 6a).
  - `depth_sweep_margin` (48 circuits): 12-qubit ($n=4, m=2$) depth sweep across $d \in \{1, 2, 4, 6, 8, 12, 16, 20, 28, 36\}$ for magic circuits plus Clifford controls at $d \in \{6, 12\}$ (Fig. 5b–c).
  - `compression_scaling` (32 circuits): Schedule-locked pairwise separation and matching probability across $m \in \{0, 1, 2, 3\}$ at $n=3$ (Fig. 6b).
  - `auxiliary_subsystem_entropy` (68 circuits): Auxiliary subsystem-entropy diagnostic circuits executed within the same globally interleaved hardware batch and omitted from the final manuscript figures; retained here for exact circuit and shot parity (`290 + 3,003 + 229 = 3,522` circuits) with Appendix D.1.
