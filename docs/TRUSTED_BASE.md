# ConformalPidCert Trusted Computing Base (Anti-Goodhart Dual-TCB)

This document audits the exact Trusted Computing Base (TCB) of `conformalpidcert-frontier` (`ConformalPidCert`, `arXiv:2307.16895`), reconciling AST-hardened `scripts/trust_audit.py` against Connectome `rc trust-audit boundary` (**`0`-LOC delta across all `35` scanned code files**, `0 sorry`, `beta_audit = 0.0%`).

---

## 1. Anti-Goodhart Dual-TCB Summary

Under our **Anti-Goodhart Dual-TCB** rule, vendored shared libraries (`lean/Vendor/ConstellationCoreSingle.lean`, `ConstellationCore v1.6.0`, Zenodo DOI [`10.5281/zenodo.25638756`](https://doi.org/10.5281/zenodo.25638756), LF SHA-256 `aa3d18ed6de75b19050bd8e0b7acca3351fb356badb751b01542c44d2dffefe1`, `246,695` B, `5,525` raw lines / `4,492` stripped code LOC) and negative-control test files (`lean/neg/neg_*.lean`, `36` LOC) are **strictly excluded** from the project-owned Tier-1 denominator so neither vendored code nor failing control scripts can artificially dilute the human-audited specification budget (`<= 5.00%`).

### 4-Strata Project-Owned Accounting (Normative Tier-1 Budget)

| Stratum | Scope | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **Stratum 1** | **Tier-1 Normative Spec** (`lean/ConformalPidCert/Spec/SecuritySpec.lean`) | `1` | **`35`** | **`0.5950%`** (`<= 5.00%`) |
| **Stratum 2** | **Tier-2 Models & Pillar Specs** (`Core.lean` + `Spec/*.lean`) | `6` | `809` | `13.7538%` |
| **Stratum 3** | **Disjoint Lean Proofs, BugCert & Harnesses** (`Proofs/*.lean`, `BugInjection/*.lean`, `ConformalPidCert.lean`, `VerifyAxioms.lean`, `Challenge.lean`, `EmitGoldenVectors.lean`) | `10` | `2,814` | `47.8409%` |
| **Stratum 4** | **Safe Host Python** (`python/`, `scripts/`, `tests/`) | `8` | `2,224` | `37.8103%` |
| **Total (Project)** | **4-Strata Project-Owned Positive Total** | **`25`** | **`5,882`** | **`100.0000%`** |

### 5-Strata Full-Repository Sum & `rc trust-audit boundary` Reconciliation

| Accounting View | Stripped Code LOC | Formula / Reconciliation |
| :--- | :---: | :--- |
| **Stratum 5 (Vendored Canon, Excluded)** | `4,492` | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.6.0`, `PIN_VERIFIED`, `6/12` pillars, `30` canon refs, `0` duplicates) |
| **Positive 5-Strata Full-Repo Total** | **`10,374`** | `5,882 + 4,492 = 10,374` (full-repo Tier-1 ratio `35 / 10,374 = 0.3374%`) |
| **Lowercase Negative Controls (`lean/neg/`)** | `36` | `9` failing kernel refutation controls (`4` LOC each, `0 sorry`) |
| **`rc trust-audit boundary` (`machine_verified_loc`)** | `8,186` | `35 + 809 + 2,814 + 4,492 + 36 = 8,186` across `27` Lean files (`0 sorry`, `0` boundary items) |
| **`rc trust-audit boundary` (`safe_host_loc`)** | `2,224` | Exact match across `8` Python files (`0` `eval`/`exec`/`shell=True`/`os.system` calls) |
| **LOC Delta (`scripts/trust_audit.py` vs. `rc`)** | **`0`** | `files_scanned = 35`, `total_loc = 10,410`, `beta_audit = 0.0%`, verdict `PASS_BOUNDARY_WITHIN_BUDGET` |

---

## 2. Transitive Tier-1 Import Closure

`lean/ConformalPidCert/Spec/SecuritySpec.lean` imports **strictly** `Vendor.ConstellationCoreSingle` and zero project-owned Tier-2 modules. Consequently, the **transitive project-owned Tier-1 import closure** equals `SecuritySpec.lean` alone: **`35` LOC (`0.5950%`)**.

All 11 normative `Prop` definitions in `SecuritySpec.lean` (`BoundedClosedSpec`, `BoundedHalfOpenSpec`, `AdmissibleGrowthSpec`, `SublinearGrowthSpec`, `SaturationSpec`, `CumulativeErrorBoundSpec`, `AvgErrorRateSpec`, `AciIsomorphismSpec`, `ScorecasterShiftEquivSpec`, `OnlineRiskEndpointSpec`, and `AntiGoodhartDualTcbSpec`) contain zero `ite` branches inside `Prop`, never call Tier-2 solver implementations in hypotheses, and have **0 orphaned predicates** (every predicate is discharged by universal theorems in `Proofs/` and mirrored in `lean/Challenge.lean`).

---

## 3. Complete Per-File LOC Ledger (`artifacts/trust_boundary_report.json`)

| File | Stratum | Stripped Code LOC |
| :--- | :--- | :---: |
| `lean/ConformalPidCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | `35` |
| `lean/ConformalPidCert/Core.lean` | Stratum 2 (Tier-2 Model) | `612` |
| `lean/ConformalPidCert/Spec/SaturatingIntegrator.lean` | Stratum 2 (Tier-2 Model) | `60` |
| `lean/ConformalPidCert/Spec/CompositionalSafety.lean` | Stratum 2 (Tier-2 Model) | `52` |
| `lean/ConformalPidCert/Spec/ConformalPid.lean` | Stratum 2 (Tier-2 Model) | `32` |
| `lean/ConformalPidCert/Spec/QuantileAci.lean` | Stratum 2 (Tier-2 Model) | `31` |
| `lean/ConformalPidCert/Spec/OnlineRiskControl.lean` | Stratum 2 (Tier-2 Model) | `22` |
| `lean/ConformalPidCert/Proofs/SaturatingIntegrator.lean` | Stratum 3 (Disjoint Proofs) | `694` |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | `415` |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | `404` |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | `341` |
| `lean/ConformalPidCert/Proofs/QuantileAci.lean` | Stratum 3 (Disjoint Proofs) | `255` |
| `lean/ConformalPidCert/BugInjection/PidFailureDisproofs.lean` | Stratum 3 (Disjoint Proofs) | `172` |
| `lean/ConformalPidCert/Proofs/ConformalPid.lean` | Stratum 3 (Disjoint Proofs) | `166` |
| `lean/ConformalPidCert/Proofs/CompositionalSafety.lean` | Stratum 3 (Disjoint Proofs) | `148` |
| `lean/ConformalPidCert/Proofs/OnlineRiskControl.lean` | Stratum 3 (Disjoint Proofs) | `139` |
| `lean/ConformalPidCert.lean` | Stratum 3 (Disjoint Proofs) | `80` |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon, Excluded) | `4,492` |
| `python/conformal_pid_engine.py` | Stratum 4 (Safe Host) | `424` |
| `scripts/verify_all.py` | Stratum 4 (Safe Host) | `401` |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host) | `385` |
| `python/verify_parity.py` | Stratum 4 (Safe Host) | `319` |
| `scripts/channel1_connectome_pid_audit.py` | Stratum 4 (Safe Host) | `273` |
| `python/redteam_suite.py` | Stratum 4 (Safe Host) | `236` |
| `tests/test_conformal_pid.py` | Stratum 4 (Safe Host) | `123` |
| `tests/test_red_team_and_governance.py` | Stratum 4 (Safe Host) | `63` |

---

## 4. Scanner Hard-Negative Self-Tests & Negative Controls

- **AST-Hardened Hard-Negative Scanner Self-Tests (`8 / 8` PASS via `scripts/trust_audit.py --self-test`):**
  1. `anti_goodhart_vendor_excluded`: proves a 600-LOC vendored canon file cannot dilute a project-owned Tier-1 breach below `5.0%`.
  2. `reject_lean_sorry_after_string_double_dash`: rejects `sorry` placed on the same line after `"--"` inside a Lean string literal.
  3. `reject_lean_sorry_after_quote_char_literal`: rejects `sorry` following a Lean `'"'` character literal.
  4. `reject_lean_hole_after_primed_ident`: ensures primed identifiers (`s'`) never mask subsequent `sorry` holes.
  5. `reject_lean_native_decide_after_nested_comment`: strips nested `/- ... /- ... -/ ... -/` comments and catches trailing `native_decide`.
  6. `reject_python_eval_after_string_literal`: AST-hardened Python audit catches `eval` after benign string literals with zero file exemptions.
  7. `reject_python_shell_true_and_os_system`: rejects `subprocess.run(..., shell=True)` and `os.system(...)` via Python AST walk.
  8. `accept_benign_python_string_literal`: avoids false positives on harmless quoted strings.
- **Lean Negative Controls (`9 / 9` genuine `rc = 1` kernel refutations under `lean/neg/`):**
  - `neg_01_nonmonotone_h_claimed_safe.lean`
  - `neg_02_inverted_feedback_claimed_safe.lean`
  - `neg_03_linear_drift_pctrl_claimed_covered.lean`
  - `neg_04_unbounded_scorecaster_claimed_in_range.lean`
  - `neg_05_undersaturated_integrator_claimed_admissible.lean`
  - `neg_06_unbounded_loss_crc_claimed_bounded.lean`
  - `neg_07_app_d_clipped_q_claimed_covers.lean`
  - `neg_08_dual_tcb_vendor_gaming_claimed_valid.lean`
  - `neg_09_static_eta0_claimed_valid.lean`

---

## 5. Modeling Boundaries & Explicit Assumptions

1. **Lean Kernel & Multi-Kernel Replay TCB:** Trust in the mathematical proofs rests on the Lean `4.37.0` Pure-`Init` kernel independently cross-checked by the Palomar 5-kernel replay suite (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) over axioms strictly $`\subseteq \{\mathrm{propext}\}`$.
2. **Exact Rational Representation (`ConstellationCore.RatQ`) & Finite Score Bounds:** `RatQ` represents exact rationals with positive natural denominators (`den > 0`); all proofs establish exact deterministic bounds for finite $`b \in \mathbb{Q}_{>0}`$ (whereas `arXiv:2307.16895` also allows $`b = \infty`$ in extended reals $`\mathbb{R} \cup \{\pm\infty\}`$). Under non-strict lower saturation $`r_t(x) \le -b`$ and $`\mathrm{err}_t = \mathbb{1}\{s_t > q_t\}`$, the sharp score domain is half-open $`(-b, b]`$ (`BoundedHalfOpenSpec`), whereas Proposition 1 uses closed $`[-b, b]`$ (`BoundedClosedSpec`) under strict linear saturation (`StrictSaturationSpec`).
3. **Python Runtime & IEEE-754 Directed Rounding:** `python/conformal_pid_engine.py` uses strictly Python's standard library (`fractions.Fraction`, `math.nextafter`). Outward IEEE-754 interval verification assumes standard binary64 arithmetic (`FE_TONEAREST`) and fails closed to `UNRESOLVED_NUMERICAL` whenever directed rounding intervals straddle the boundary (including pole-straddling `tan_integrator_interval` arguments).
4. **Channel-1 Read-Only Isolation:** `scripts/channel1_connectome_pid_audit.py` copies local SQLite telemetry into a disposable `TemporaryDirectory()` opened strictly via `?mode=ro` + `PRAGMA query_only = ON`, never mutates external state (`external_writes = 0`, `gpu_vram_mib = 0`), and provides a deterministic CI fallback fixture when local Connectome stores are absent.
