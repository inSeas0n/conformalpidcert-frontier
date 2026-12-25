<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConformalPidCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Conformal PID Control for Time Series Prediction (arXiv:2307.16895)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25638756) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# ConformalPidCert: Pure-`Init` Lean `4.37.0` Verification of Conformal PID Control for Time Series Prediction (`arXiv:2307.16895`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.5950%25-C5221F)](docs/TRUSTED_BASE.md)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25641189.svg)](https://doi.org/10.5281/zenodo.25641189)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and zero-dependency Python exact-rational / outward-interval reference engine for **Anastasios N. Angelopoulos, Emmanuel J. Candès, and Ryan J. Tibshirani (NeurIPS 2023, [`arXiv:2307.16895`](https://arxiv.org/abs/2307.16895))**, *"Conformal PID Control for Time Series Prediction"*.

Consumes **6 / 12 pillars** of verbatim vendored **`ConstellationCore v1.6.0`** (`RatQ`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `30` canon refs, `0` duplicates, `PIN_VERIFIED`), certifies all five pillars (`P1`–`P5`) including Propositions 1–3, Theorem 1 (`Eq. 3 / Eq. 5 / Eq. 11`), constructive `eq:long-run-coverage` `o(1)` sublinearity, Section 2.1 Gibbs–Candès ACI isomorphism, exact zero-float rational-pole saturation, Appendix D clipping trap, and `8` constructive `BugCert` failure disproofs (`W1`–`W8`), and verifies **`128 / 128`** Lean-emitted balanced golden vectors bit-for-bit (`r = 1.0`, `0.0` drift).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Proof Tower (`lean/`)** | **18** positive modules (`17` project + `1` vendored `ConstellationCore v1.6.0`), **170** project public theorems (`18 []`, `152 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **54** anonymous `example`s, **54** `#guard_msgs` pins (`10 []`, `44 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **128 / 128** balanced exact-rational vectors (`8` families × `16`) emitted via `ConstellationCore.WireJson`, verified 1:1 against zero-dep `python/conformal_pid_engine.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/conformal_pid_engine.py`](python/conformal_pid_engine.py) |
| **Red-Team Suite & Channel-1 Wave-Drift Audit** | **4 / 4** adversarial time-series classes (`RT1`–`RT4`); read-only Channel-1 Connectome audit (`?mode=ro`, `0` writes, `0 B` GPU) over `ev_calibration.sqlite` (`EWMA-PID` `13.3%` err vs. static `86.7%`) and `reflex_ab_evidence.json` (`Prop. 3` CRC `22.85%` risk within envelope) | [`artifacts/redteam_receipt.json`](artifacts/redteam_receipt.json) · [`artifacts/channel1_connectome_pid_audit.json`](artifacts/channel1_connectome_pid_audit.json) |
| **Anti-Goodhart Dual TCB (`0`-LOC Delta vs. `rc`)** | **Tier-1:** `35` LOC (**`0.5950%`** `<= 5.00%` of `5,882` project LOC) · **Tier-2:** `809` LOC · **Proofs:** `2,814` LOC · **Safe Host:** `2,224` LOC · **Vendor (`4,492` LOC):** excluded (`10,374` positive full-repo, `0.3374%`; `10,410` total across `35` files with `36` LOC `lean/neg/`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **BugCert Disproofs, Neg Controls & Governance** | **8 / 8** `BugCert` constructive disproofs (`W1`–`W8`); **9 / 9** lowercase `lean/neg/neg_01..09.lean` kernel refutations (`rc = 1`); **8 / 8** AST-hardened `trust_audit` self-tests; **13 / 13** pytest; `0` `ruff` / `ty` issues; `rc reuse-audit` `PIN_VERIFIED` (`30` refs, `0` duplicates) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/ConformalPidCert/`)

| Pillar | Lean Module | Certified Theorems & Sharpness Disproofs (`arXiv:2307.16895`) | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/ConformalPidCert/Spec/SecuritySpec.lean) | Tier-1 normative declarative specification (`35` LOC, `0.5950%`, `11` specs, `0` orphaned): `BoundedClosedSpec`, `BoundedHalfOpenSpec`, `AdmissibleGrowthSpec`, `SublinearGrowthSpec`, `SaturationSpec`, `CumulativeErrorBoundSpec`, `AvgErrorRateSpec`, `AciIsomorphismSpec`, `ScorecasterShiftEquivSpec`, `OnlineRiskEndpointSpec`, `AntiGoodhartDualTcbSpec` | Spec (`0`) |
| **Core** | [`Core.lean`](lean/ConformalPidCert/Core.lean) | Pure-`Init` exact `RatQ` ordered-field algebra, constructive `divPos` / `halfRat` / `pidClip` / `errVal` shift-invariance, and `LinAlg` scaled-dot wrapper | `96` (`2` / `94`) |
| **P1** | [`Proofs/QuantileAci.lean`](lean/ConformalPidCert/Proofs/QuantileAci.lean) | **Prop. 1 (`CP03`):** exact unraveling `q_t = q_0 + η E_t`, linear saturation, `|E_T|/T <= (b + η)/(η T)`; **Sec. 2.1 (`CP04`):** exact Gibbs–Candès ACI isomorphism `q_t = 1 - α_t` & pinball loss/subgradient identity | `13` (`0` / `13`) |
| **P2** | [`Proofs/SaturatingIntegrator.lean`](lean/ConformalPidCert/Proofs/SaturatingIntegrator.lean) + [`Spec/SaturatingIntegrator.lean`](lean/ConformalPidCert/Spec/SaturatingIntegrator.lean) | **Prop. 2 (`CP01`–`CP02`):** exact two-sided induction `|E_T|/T <= (c h(T) + 1)/T`, constructive admissible & sublinear envelopes (`hConst`, `hLog2Int`, zero-choice `isqrtNat` `hSqrtInt`) + `long_run_coverage_vanishes` (`o(1)`); **`CP06`:** exact zero-float rational-pole integrator (`eq:saturation`, odd symmetry, zero-crossing, sign preservation, boundedness) | `26` (`5` / `21`) |
| **P3** | [`Proofs/ConformalPid.lean`](lean/ConformalPidCert/Proofs/ConformalPid.lean) | **Thm. 1 (`Eq. 11`, `CP05`):** arbitrary (even adversarial) bounded scorecaster `qhat_t ∈ [-b/2, b/2]` shift invariance, exact reduction to `Prop. 2`, `Eq. 3 -> Eq. 5 / Eq. 11` reparameterization, and `ConstellationCore.LinAlg` clamped linear-filter scorecaster end-to-end guarantee | `9` (`0` / `9`) |
| **P4** | [`Proofs/OnlineRiskControl.lean`](lean/ConformalPidCert/Proofs/OnlineRiskControl.lean) | **Prop. 3 (`CP07`):** online continuous-loss `L_t ∈ [0, 1]` Conformal Risk Control `|∑(L_t - α)| <= c h(T) + 1` & binary miscoverage generalization | `5` (`0` / `5`) |
| **P5** | [`Proofs/CompositionalSafety.lean`](lean/ConformalPidCert/Proofs/CompositionalSafety.lean) + [`BugInjection/PidFailureDisproofs.lean`](lean/ConformalPidCert/BugInjection/PidFailureDisproofs.lean) | **`CP08`:** unclipped saturation precludes miscoverage; **`CP09`:** instantiated 8-class compositional domain safety & `CertComb.checkAllZip` trace parity; **`PairwiseWitness`:** 28-pair `W1`–`W8` separation; **`CP10`:** Anti-Goodhart Dual-TCB dominance & gaming witness; **`BugCert`:** `8/8` constructive disproofs (`W1`–`W8`) | `19` (`10` / `9`) |
| **Root** | [`ConformalPidCert.lean`](lean/ConformalPidCert.lean) | `WireJson` LF-hygiene certificate & unified full 5-pillar (`P1`–`P5`) + 8-disproof capstone `conformalpidcert_frontier_complete_pack` | `2` (`1` / `1`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (`conformalpidcert-frontier/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B python/redteam_suite.py --strict
python -B scripts/channel1_connectome_pid_audit.py --read-only
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
pytest tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/ tests/
ty check
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, Python golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2307.16895`, UC Berkeley, Stanford University, Carnegie Mellon University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
