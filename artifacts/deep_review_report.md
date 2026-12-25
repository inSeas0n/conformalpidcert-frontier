# Deep Review Report: `ConformalPidCert` (`v1.0.0`, `arXiv:2307.16895`)

**Verdict:** `PASS`

**Audit Scope:** Independent, read-only adversarial review of `conformalpidcert-frontier` (`ConformalPidCert v1.0.0`), verifying mathematical fidelity to Angelopoulos, Candès & Tibshirani (NeurIPS 2023, `arXiv:2307.16895`), Pure-`Init` Lean `4.37.0` proof hygiene, negative controls, Lean-to-Python golden-vector parity, read-only Channel-1 Connectome auditing, Anti-Goodhart Dual-TCB ledger accuracy, and metadata/attribution hygiene.

**Summary:** `0` Critical, `0` Major, `4` Minor findings, `5` Observations. All mathematical theorems (`170` audited project-owned public theorems; `54` Palomar `Challenge.lean` restatements & `#guard_msgs` pins), `9/9` negative controls, `128/128` golden-vector parity checks (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`), `4/4` red-team stress classes, `13/13` pytest tests, `ruff`/`ty` checks, and `scripts/verify_all.py --strict --skip-lean-build --no-write` pass cleanly with axioms strictly $`\subseteq \{\mathrm{propext}\}`$ and exact `0`-LOC TCB reconciliation.

---

## Findings Table

| Severity | ID | File(s) | Finding |
| :---: | :---: | :--- | :--- |
| **Critical** | — | — | *None.* |
| **Major** | — | — | *None.* |
| **Minor** | `M1` | `lean/ConformalPidCert/Spec/SecuritySpec.lean`, `lean/ConformalPidCert/Spec/ConformalPid.lean`, `lean/ConformalPidCert/Proofs/ConformalPid.lean`, `lean/ConformalPidCert.lean`, `docs/REPORT.md`, `README.md`, `formalization.yaml`, `CITATION.cff`, `.zenodo.json`, `python/conformal_pid_engine.py` | **Equation-label conflation (`Eq. 5` vs. `Eq. 11`):** In `arXiv:2307.16895`, Eq. (5) (`eq:main`, Sec. 1.1) is the scorecast + integrator update $`q_{t+1} = \hat{q}_{t+1} + r_t(\sum_{i=1}^t(\mathrm{err}_i - \alpha))`$ used in Theorem 1, whereas Eq. (11) (Sec. 2.4) is the restatement of Eq. (3), $`q_{t+1} = g'_t + \eta(\mathrm{err}_t - \alpha) + r_t(\sum_{i=1}^t(\mathrm{err}_i - \alpha))`$. Several docstrings and docs label the Eq. (5) form as `Eq. 11` (or `Eq. 5 / Eq. 11`). Mathematical soundness is unaffected because `thm1_conformal_pid_cum_bound`, `thm1_conformal_pid_avg_rate`, and `thm1_pid_eq3_eq5_reparam` formalize both forms and prove their exact algebraic equivalence. |
| **Minor** | `M2` | `lean/ConformalPidCert/BugInjection/PidFailureDisproofs.lean`, `python/verify_parity.py` | **`cleanW3Safe` is semantically constant-`true`:** Although `cleanW3Safe` syntactically invokes `rationalPoleIntegrator sT RatQ.one (RatQ.ofInt 2) (by decide)`, hardcoding `cap = 1` and `x = 2` (`1 ≤ 2`) forces `qSat = sT` and `RatQ.bleRat sT qSat = true` identically for every `inp : W3Input`, and `python/verify_parity.py` (line 90) simplifies the check to `(s_t <= s_t)`. The core refutation (`¬ ∀ x : W3Input, buggyW3Safe x = true`, `q_100 = 891/100 < s_100 = 20`) and separation (`cleanW3Safe ≠ buggyW3Safe`) remain mathematically genuine (and `RT1` steps the full 100-round trajectory), while all other 7 clean predicates (`W1, W2, W4–W8`, including `W6Input.cap` in `cleanW6Safe`) are non-constant on their input domains. |
| **Minor** | `M3` | `CITATION.cff` | **Misplaced modifier in `CITATION.cff` TCB summary (lines 45–46):** Fixed immediately post-review so `excluding 4,492 LOC vendored canon` modifies `5,882 project-owned LOC` rather than `10,374 positive full-repo LOC`. |
| **Minor** | `M4` | `scripts/verify_all.py`, `lean/ConformalPidCert/Proofs/CompositionalSafety.lean`, `lean/neg/neg_08_dual_tcb_vendor_gaming_claimed_valid.lean` | **Minor comment inaccuracies:** (a) `scripts/verify_all.py` comment updated from `8` to `9` (`EXPECTED_NEG_FILES = 9`, all `9` controls executed); (b) `cp10_anti_goodhart_gaming_detected` docstring (`CompositionalSafety.lean`) and `neg_08_dual_tcb_vendor_gaming_claimed_valid.lean` refer to `5,525` raw lines (`4,492` stripped code LOC; accurately distinguished in `docs/TRUSTED_BASE.md`). |
| **Observation** | `O1` | `lean/ConformalPidCert/Spec/SecuritySpec.lean`, `lean/ConformalPidCert/Proofs/SaturatingIntegrator.lean` | **Sharp split of admissibility vs. sublinearity:** Separating monotonicity/nonnegativity (`AdmissibleGrowthSpec`) from constructive $`\varepsilon`$-$`N`$ sublinearity (`SublinearGrowthSpec`) makes the formalization sharper than bundling them: finite-sample bounds (`Prop. 2`, `Thm. 1`, `Prop. 3`) require only `AdmissibleGrowthSpec`, while `long_run_coverage_vanishes` (`eq:long-run-coverage` `o(1)`) explicitly requires `SublinearGrowthSpec`. |
| **Observation** | `O2` | `lean/ConformalPidCert/Spec/SecuritySpec.lean`, `lean/ConformalPidCert/Proofs/SaturatingIntegrator.lean`, `docs/REPORT.md`, `docs/TRUSTED_BASE.md` | **Rigorous resolution of the paper's lower-endpoint corner case:** Under non-strict $`r_t(x) \le -b`$ and $`\mathrm{err}_t = \mathbb{1}\{s_t > q_t\}`$, the boundary case $`s_t = q_t = -b`$ produces $`\mathrm{err}_t = 0`$ rather than $`1`$. The formalization handles this sharply by proving `Prop. 2`/`Thm. 1` over half-open $`(-b, b]`$ (`BoundedHalfOpenSpec`) under non-strict `SaturationSpec`, proving `Prop. 1` over closed $`[-b, b]`$ (`BoundedClosedSpec`) under strict linear `StrictSaturationSpec`, and transparently disclosing both this and finite-$`b`$ rational bounds in `docs/REPORT.md` and `docs/TRUSTED_BASE.md`. |
| **Observation** | `O3` | `lean/ConformalPidCert/Spec/SaturatingIntegrator.lean`, `lean/ConformalPidCert/Proofs/SaturatingIntegrator.lean` | **Constructive zero-axiom `isqrtNat`:** `isqrtAux n n` computes exact $\lfloor\sqrt{n}\rfloor$ structurally in $O(n)$ with zero axioms (`[]`), avoiding `WellFounded.fix`/`Classical.choice`, while `python/conformal_pid_engine.py` uses `math.isqrt`. |
| **Observation** | `O4` | `scripts/channel1_connectome_pid_audit.py`, `artifacts/channel1_connectome_pid_audit.json`, `docs/REPORT.md` | **Reflex A/B 2-wave horizon expansion:** When fewer than 16 proposals are present (`13` live proposals), `scripts/channel1_connectome_pid_audit.py` deterministically appends a `+1/20`-shifted wave-2 copy (clipped to `[0, 1]`) to exercise a 26-step multi-wave Online CRC horizon (`13 proposals / 26 wave steps`). |
| **Observation** | `O5` | `python/conformal_pid_engine.py` | **NaN guard nuance in `tan_integrator_interval`:** For finite inputs (`k_i > 0, c_sat > 0, t >= 2`), `tan_integrator_interval` handles positive/negative asymptotes, straddling, and `denom_lo <= 0.0` cleanly. |

---

## Detailed Verification Checklist

### 1. Mathematical Fidelity to `arXiv:2307.16895`

- **Tier-1 Spec (`lean/ConformalPidCert/Spec/SecuritySpec.lean`) — PASS:** Imports strictly `Vendor.ConstellationCoreSingle`; `11` pure `Prop` definitions, zero `ite` in `Prop`, `35` stripped code LOC (`0.5950% <= 5.00%`), `0` orphaned predicates.
- **Pillar 1 (`lean/ConformalPidCert/Proofs/QuantileAci.lean`) — PASS:** `qt_unravel_eqv`, `cp03_qt_linear_strict_saturation`, `prop1_quantile_tracker_cum_bound`, `prop1_quantile_tracker_avg_bound`, `cp04_aci_step_isomorphism`, `cp04_aci_trajectory_isomorphism`, `cp04_aci_coverage_equiv`, `pinball_subgrad_dichotomy`, `pinball_loss_nonneg`, `pinball_loss_eq_subgrad_mul`.
- **Pillar 2 (`lean/ConformalPidCert/Proofs/SaturatingIntegrator.lean`) — PASS:** `cp01_integrator_upper_step`, `cp02_integrator_lower_step`, `prop2_integrator_cum_bound`, `prop2_integrator_avg_rate`, `hConst_sublinear`, `hLog2Int_sublinear`, `hSqrtInt_sublinear`, `long_run_coverage_vanishes`, and `CP06` rational-pole saturation, odd symmetry, zero-crossing, sign preservation, and boundedness.
- **Pillar 3 (`lean/ConformalPidCert/Proofs/ConformalPid.lean`) — PASS:** `cp05_scorecaster_shift_invariance`, `cp05_scorecaster_half_open`, `pid_reduces_to_shifted_integrator`, `thm1_conformal_pid_cum_bound`, `thm1_conformal_pid_avg_rate`, `thm1_pid_eq3_eq5_reparam`, `linAlgClampedScorecaster_bounded`, `thm1_pid_linalg_rational_pole_end_to_end`.
- **Pillar 4 (`lean/ConformalPidCert/Proofs/OnlineRiskControl.lean`) — PASS:** `cp07_crc_upper_step`, `cp07_crc_lower_step`, `prop3_online_crc_cum_bound`, `prop3_online_crc_avg_rate`, `prop3_generalizes_binary_miscoverage`.
- **Pillar 5 (`Spec/CompositionalSafety.lean`, `Proofs/CompositionalSafety.lean`, `BugInjection/PidFailureDisproofs.lean`, `ConformalPidCert.lean`) — PASS:** `cp08_unclipped_saturation_prevents_miscoverage`, `certcomb_pid_trace_pair_sound`, `pairwise_w1_to_w8_strictly_separated`, `cp10_anti_goodhart_dual_tcb_dominance`, `cp10_anti_goodhart_gaming_detected`, `cp09_compositional_8class_safety`, `cp09_instantiated_domain_safety`, `all_8_bugcert_disproofs_pack`, and full 5-pillar capstone `conformalpidcert_frontier_complete_pack`.

### 2. Proof Hygiene, Negative Controls & Parity

- **`lean/Challenge.lean` — PASS:** `54` anonymous `example`s, `54` `#guard_msgs` pins (`10 []`, `44 [propext]`), matching `comparator.json` 1:1.
- **`lean/VerifyAxioms.lean` — PASS:** `170` unique `#guard_msgs` pins covering `100%` of project-owned public theorems (`18 []`, `152 [propext]`, `0` disallowed axioms).
- **`lean/neg/neg_01..09_*.lean` — PASS:** `9/9` genuine kernel refutations (`rc = 1`).
- **Golden Parity — PASS:** `128/128` balanced exact-rational vectors (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`), saturation exercised across `f4`, `f5`, `f6`, and `f7`.
- **Comparator & Python Engine — PASS:** `comparator.json` == `comparator/conformal_pid.json`; stdlib-only `python/conformal_pid_engine.py` with pole-guarded `tan_integrator_interval`; strictly read-only Channel-1 audit (`?mode=ro`, `0` external writes, CI fallback).
- **Live Verification — PASS:** `scripts/verify_all.py --strict --skip-lean-build --no-write`, `pytest` (`13/13`), `ruff` (`0`), `ty` (`0`).

### 3. Documentation, TCB Ledger & Attribution Accuracy

- **Dual-TCB & Per-File LOC Ledger — PASS:** All `26/26` per-file LOC counts in `docs/TRUSTED_BASE.md` match `artifacts/trust_boundary_report.json` 1:1 (`35 / 5,882 = 0.5950% <= 5.00%`; `+ 4,492` vendor `= 10,374`; `+ 36` neg `= 10,410` across `35` files; `0`-LOC delta vs. `rc trust-audit boundary`).
- **Scope Disclosures & Attribution — PASS:** Finite-$`b`$ rational bounds and half-open $`(-b, b]`$ vs. closed $`[-b, b]`$ endpoints explicitly disclosed; clean attribution, non-affiliation, `0` banned labels, `0` BOMs/CRLF, `0` host-path/username leaks, `0` fabricated Zenodo DOIs.
