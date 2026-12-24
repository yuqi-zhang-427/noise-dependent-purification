# Noise-Dependent Purification in Projected Quantum Ensembles

Official data, numerical analysis, figure reproduction scripts, and machine-checked Lean 4 formal verification suite accompanying:

> **Noise-Dependent Purification in Projected Quantum Ensembles**  
> Yuqi Zhang and Qiang Guan\*  
> Department of Computer Science, Kent State University, Kent, Ohio 44242, USA  
> *Preprint:* [arXiv:2612.38753](https://arxiv.org/abs/2612.38753) | *Correspondence:* `qguan@kent.edu`

---

## Overview

This repository contains the experimental datasets, numerical verification and figure reproduction scripts, and Lean 4 formal proofs for the manuscript:

1. **Raw Hardware Datasets (`data/`, 3,522 circuits, 6,979,584 shots)**: Three globally interleaved superconducting-processor datasets executed on a 156-qubit heavy-hex processor (Heron architecture) with native gates $\{\mathrm{CZ}, \sqrt{X}, R_z(\theta), X\}$, zero hardware error mitigation, and zero dynamical decoupling.
2. **Numerical Verification & Figure Reproduction (`analysis/`)**: Pure-Python scripts that recompute every analytical check (Appendices A, B, and D), every hardware table (Tables II–VIII), every statistical test, and all seven publication figures (Figs. 1–7) directly from raw integer measurement counts.
3. **Machine-Checked Formal Proofs (`formal/`)**: Self-contained Lean 4 (`v4.19.0`) + Mathlib (`v4.19.0`) library `ProjectedPurification` verifying 94 headline propositions and 16 auxiliary lemmas (110 proofs total) across all eight thematic domains of Table I, relying exclusively on standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

---

## Repository Structure

```text
.
├── README.md                                 # Project overview and reproduction guide
├── LICENSE                                   # MIT (code/proofs) + CC-BY-4.0 (data)
├── requirements.txt                          # Minimal Python dependencies
├── verify_all.sh                             # End-to-end verification & figure runner
├── data/
│   ├── README.md                             # Exact JSON schemas and shot reconciliation
│   ├── branch_filtering_and_scaling.json     # 290 circuits, 2,375,680 shots (Figs. 2, 4; Tables II, III, VI, VII)
│   ├── controlled_noise_mechanisms.json      # 3,003 circuits, 2,727,936 shots (Fig. 3; Tables IV, V, VII)
│   └── replication_and_packing.json          # 229 circuits, 1,875,968 shots (Figs. 5, 6; Table VIII)
├── analysis/
│   ├── loaders.py                            # Raw-count decoders and statistical aggregators
│   ├── verify_all_results.py                 # Verifies all analytical identities, tables, and tests
│   └── reproduce_figures.py                  # Regenerates Figs. 1–7 into figures/
└── formal/
    ├── lean-toolchain                        # leanprover/lean4:v4.19.0
    ├── lakefile.toml                         # Lake configuration (Mathlib v4.19.0)
    ├── lake-manifest.json                    # Pinned dependency revisions
    ├── ProjectedPurification.lean            # Root library import
    └── ProjectedPurification/
        ├── WelchGeometry.lean                # Domain 1: 13 propositions, 2 lemmas (Thms. B.4–B.5)
        ├── GainPurityStability.lean          # Domain 2: 10 propositions, 6 lemmas (Thms. A.1–A.2)
        ├── PurificationAndLocation.lean      # Domain 3: 25 propositions, 1 lemma (Thms. A.3–A.7, Cor. A.5, Prop. A.8)
        ├── LowGainBounds.lean                # Domain 4: 7 propositions, 0 lemmas (Thms. A.9–A.10)
        ├── EffectiveDepthMargin.lean         # Domain 5: 14 propositions, 7 lemmas (Thms. B.6, B.7(3))
        ├── ScalingRegimes.lean               # Domain 6: 9 propositions, 0 lemmas (Thm. B.1)
        ├── LocalNoiseAsymptotics.lean        # Domain 7: 7 propositions, 0 lemmas (Thms. B.2–B.3)
        ├── PackingRateBounds.lean            # Domain 8: 9 propositions, 0 lemmas (Thm. B.7(1–2))
        └── AxiomCheck.lean                   # Prints #print axioms for all 94 propositions
```

---

## Quick Start

### 1. Python Verification & Figure Reproduction

Requires Python $\ge 3.10$ with `numpy`, `scipy`, and `matplotlib`:

```bash
pip install -r requirements.txt
./verify_all.sh
```

Or run the verification and figure scripts individually:

```bash
python3 analysis/verify_all_results.py
python3 analysis/reproduce_figures.py
```

`analysis/verify_all_results.py` validates every analytical identity, channel construction, table value (Tables II–VIII), and statistical hypothesis test from raw counts. `analysis/reproduce_figures.py` writes all seven vector PDF figures (`fig1_fluctuation_purification_theory.pdf` through `fig7_microscopic_local_noise.pdf`) into `figures/`.

### 2. Lean 4 Formal Verification

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.19.0` from `formal/lean-toolchain`):

```bash
cd formal
lake exe cache get   # downloads precompiled Mathlib v4.19.0 oleans
lake build
```

Equivalently, run `./verify_all.sh --with-lean` from the repository root. The build compiles all eight modules and runs `ProjectedPurification.AxiomCheck`, printing the exact axiom dependencies of all 94 headline propositions and confirming that every theorem depends solely on `{propext, Classical.choice, Quot.sound}`.

---

## Formal Verification Scope (Table I)

The Lean 4 library `ProjectedPurification` mechanically verifies the complete algebraic, convexity, covariance, variance, normed-stability, 2-design Weingarten, and geometric-packing core (94 propositions + 16 auxiliary lemmas = 110 checked proofs). As detailed in Appendix C of the manuscript, four quantum-circuit and limiting reductions are proved analytically rather than in Lean:

1. Density-matrix partial-trace, $B'_s = (1 - \epsilon)B_s$, and $D_{\mathrm{Data}} = (1 - \epsilon)^2 D_0$ channel reductions in Corollary A.5 and Theorem A.6 (numerically cross-checked to $< 10^{-14}$ in `analysis/verify_all_results.py`).
2. The $\epsilon \to 0^+$ limit evaluation in Theorem B.3 (beyond the machine-checked zero-gain splitting identity and positive-support upper bound).
3. The stabilizer measurement-update reduction to $O_{xy}^{(s)} \in \{0, 1\}$ in Theorem B.5.
4. The noisy Bell-SWAP operator expansion in Proposition D.1 (numerically cross-checked to $< 10^{-14}$ in `analysis/verify_all_results.py`).

---

## License

- **Code and Lean 4 formal proofs** (`analysis/`, `formal/`, `verify_all.sh`): [MIT License](LICENSE).
- **Experimental hardware datasets** (`data/`): [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

---

## Citation

If you use this dataset, analysis code, or formal verification suite in your research, please cite:

```bibtex
@misc{zhang2026noise,
  title         = {Noise-Dependent Purification in Projected Quantum Ensembles},
  author        = {Zhang, Yuqi and Guan, Qiang},
  year          = {2026},
  eprint        = {2612.38753},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph}
}
```
