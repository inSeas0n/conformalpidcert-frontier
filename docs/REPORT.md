# ConformalPidCert Technical Verification Report (`arXiv:2307.16895`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`)
**AI Assistance:** Developed with AI assistance from Gemini 4 Neon (XHigh); every Lean `4.37.0` proof, negative control, golden-vector parity test, red-team class, and independent kernel replay was machine-checked.
**Non-Affiliation Disclaimer:** Independent personal formal-verification research. Zero affiliation with, endorsement by, or sponsorship from the authors of `arXiv:2307.16895`, UC Berkeley, Stanford University, Carnegie Mellon University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Executive Summary

`ConformalPidCert` (`v1.0.0`, CPU-only, `0 B` GPU) provides a complete, zero-Mathlib, Pure-`Init` Lean `4.37.0` formalization and zero-dependency Python exact-rational / outward IEEE-754 interval reference engine for **Anastasios N. Angelopoulos, Emmanuel J. Candès, and Ryan J. Tibshirani** (NeurIPS 2023, `arXiv:2307.16895`) [1], *"Conformal PID Control for Time Series Prediction"*.

Building on **6 / 12 pillars** of verbatim vendored **`ConstellationCore v1.6.0`** (`RatQ`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; Zenodo DOI `10.5281/zenodo.25638756`, `30` canon references, `0` duplicate candidates, `PIN_VERIFIED`) [4], the repository certifies all five theoretical and governance pillars (`P1`–`P5`):

- **170 audited project-owned public theorems** (`18` zero-axiom `[]`, `152` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`) across 17 project-owned positive Lean modules plus 1 verbatim vendored canon module.
- **54 anonymous Palomar `Challenge.lean` restatements** and **54 `#guard_msgs` axiom pins** (`10 []`, `44 [propext]`), independently replayed across **5 / 5 Lean 4 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
- **8 / 8 constructive `BugCert` failure disproofs (`W1`–`W8`)** with non-vacuous clean-vs-buggy separations (`clean ≠ buggy`), paired with **9 / 9 lowercase failing negative controls** (`lean/neg/neg_01..09.lean`, genuine kernel `rc = 1`).
- **128 / 128 exact Lean-to-Python golden-vector parity** (`8` families × `16` vectors, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) against stdlib-only `python/conformal_pid_engine.py`.
- **4 / 4 adversarial time-series red-team stress classes (`RT1`–`RT4`)** and a **strictly read-only Channel-1 Connectome wave-drift audit** (`?mode=ro`, `0` external writes, `0 B` GPU, deterministic CI fallback).
- **Anti-Goodhart Dual-TCB Tier-1 budget of `0.5950%`** (`35 / 5,882` project-owned code LOC excluding `4,492` LOC vendored canon; `0`-LOC delta vs. `rc trust-audit boundary`).

---

## 2. Grounding in `arXiv:2307.16895` and Five-Pillar Theorem Map

Every formal theorem in `ConformalPidCert` encodes the deterministic, distribution-free guarantees of Angelopoulos, Candès, and Tibshirani [1] over arbitrary (potentially adversarial) sequential score streams $`\{s_t\}_{t \in \mathbb{N}}`$ with miscoverage indicator $`\mathrm{err}_t = \mathbb{1}\{s_t > q_t\}`$ and cumulative error $`E_T = \sum_{t=1}^T (\mathrm{err}_t - \alpha)`$ for nominal miscoverage $`\alpha \in (0, 1)`$.

### 2.1 Pillar 1 — Quantile Tracking (Proposition 1) & Gibbs–Candès ACI Isomorphism (Section 2.1)

In Section 2.1 of [1], online gradient descent on the pinball quantile loss $\rho_{1-\alpha}(s_t - q)$ yields the Quantile Tracker (Conformal P-control) update:

$$
q_{t+1} = q_t + \eta (\mathrm{err}_t - \alpha), \qquad \eta > 0.
$$

Unraveling from $q_1 = 0$ yields the pure linear integrator $q_{t+1} = \eta \sum_{i=1}^t (\mathrm{err}_i - \alpha)$, which satisfies the saturation condition with $c = 1/\eta$ and constant admissible envelope $h(t) = b$. `lean/ConformalPidCert/Proofs/QuantileAci.lean` certifies:

- `qt_unravel_eqv`: exact rational unraveling $q_t = q_0 + \eta E_t$.
- `cp03_qt_linear_strict_saturation` & `cp03_qt_linear_saturation`: linear saturation with $c = 1/\eta, h(t) = b$.
- `prop1_quantile_tracker_cum_bound` & `prop1_quantile_tracker_avg_bound` (**Proposition 1** of [1]): for all bounded scores $s_t \in [-b, b]$, $\eta > 0$, $\alpha \in (0, 1)$, and $T \ge 1$,
  $$\left|\frac{1}{T}\sum_{t=1}^T (\mathrm{err}_t - \alpha)\right| \le \frac{b + \eta}{\eta T}.$$
- `cp04_aci_step_isomorphism`, `cp04_aci_trajectory_isomorphism`, & `cp04_aci_coverage_equiv` (**Section 2.1** of [1]): proves that Gibbs & Candès's Adaptive Conformal Inference (ACI) update $\alpha_{t+1} = \alpha_t - \eta(\mathrm{err}_t - \alpha)$ [2] is an exact algebraic isomorphism of Quantile Tracking under $q_t = 1 - \alpha_t$ for all $t \ge 0$ and all $\eta > 0$.
- `pinball_subgrad_dichotomy`, `pinball_loss_nonneg`, & `pinball_loss_eq_subgrad_mul`: proves nonnegativity of $\rho_\tau(z)$ for $\tau \in [0, 1]$ and the exact identity $\rho_{1-\alpha}(s - q) = (\mathrm{errVal}(s, q) - \alpha)(s - q)$.

### 2.2 Pillar 2 — Nonlinear Saturating Integrators (Proposition 2), Constructive Sublinearity (`o(1)`) & Exact Zero-Float Rational-Pole Saturation

Section 2.2 of [1] generalizes Quantile Tracking to nonlinear error integration $q_{t+1} = r_t(E_t)$ where $r_t$ obeys the saturation condition (`eq:saturation`, Eq. 4 of [1]) for an admissible (nonnegative, nondecreasing, sublinear) growth function $h$:

$$
x \ge c \cdot h(t) \implies r_t(x) \ge b, \qquad x \le -c \cdot h(t) \implies r_t(x) \le -b.
$$

**Explicit Finite-$`b`$ & Half-Open Endpoint Modeling Scope:** Whereas [1] also permits $`b = \infty`$ in extended reals $`\mathbb{R} \cup \{\pm\infty\}`$, `ConformalPidCert` formalizes exact finite rational bounds $`b \in \mathbb{Q}_{>0}`$ over `ConstellationCore.RatQ`. Furthermore, under the non-strict lower saturation condition $`r_t(x) \le -b`$ together with $`\mathrm{err}_t = \mathbb{1}\{s_t > q_t\}`$, the boundary value $`s_t = -b`$ with $`q_t = -b`$ yields $`\mathrm{err}_t = 0`$ rather than $`1`$; accordingly, Proposition 2 and Theorem 1 are stated over the exact half-open interval $`s_t \in (-b, b]`$ (`BoundedHalfOpenSpec`), whereas Proposition 1 (`StrictSaturationSpec` linear integrator $`r(x) = \eta x`$) holds on the closed interval $`[-b, b]`$ (`BoundedClosedSpec`).

`lean/ConformalPidCert/Proofs/SaturatingIntegrator.lean` certifies:

- `cp01_integrator_upper_step` & `cp02_integrator_lower_step`: exact two-sided inductive step laws (`CP01`, `CP02`).
- `prop2_integrator_cum_bound` & `prop2_integrator_avg_rate` (**Proposition 2** of [1]): deterministic two-sided induction establishing
  $$\left|\frac{1}{T}\sum_{t=1}^T (\mathrm{err}_t - \alpha)\right| \le \frac{c h(T) + 1}{T} \qquad \forall T \ge 1.$$
- `hConst_admissible`, `hLog2Int_admissible`, `hSqrtInt_admissible`, **`hConst_sublinear`**, **`hLog2Int_sublinear`**, **`hSqrtInt_sublinear`**, and **`long_run_coverage_vanishes`**: constructive proofs of both monotonicity (`AdmissibleGrowthSpec`) and explicit $`\varepsilon`$-$`N`$ sublinearity (`SublinearGrowthSpec`: $`\forall \varepsilon > 0, \exists N \ge 1, \forall T \ge N, h(T) \le \varepsilon T`$), directly discharging `eq:long-run-coverage` ($`\lim_{T \to \infty} |E_T|/T = 0`$) without `Classical.choice` or `Quot.sound` (using a constructive zero-choice integer square root `isqrtNat`).
- **`CP06` Exact Zero-Float Rational-Pole Saturating Integrator** (`rationalPoleIntegrator`): to eliminate transcendental `tan` rounding inside the formal kernel, we define

```math
r_t(x) = \begin{cases} b & x \ge c h(t), \\ -b & x \le -c h(t), \\ \dfrac{b x}{2 c h(t) - |x|} & |x| < c h(t), \end{cases}
```

  and formally prove `cp06_rational_pole_saturation` (`eq:saturation`), `cp06_rational_pole_odd` ($`r(-x) = -r(x)`$), `cp06_rational_pole_zero` ($`r(0) = 0`$), `cp06_rational_pole_bounded` ($`|r(x)| \le b`$), `cp06_rational_pole_sign` ($`x \ge 0 \implies r(x) \ge 0`$ and $`x \le 0 \implies r(x) \le 0`$), and end-to-end `prop2_rational_pole_end_to_end`.

### 2.3 Pillar 3 — Full Conformal PID Control (Theorem 1, Eq. 3 / Eq. 5 / Eq. 11) & `LinAlg` Bounded Scorecasters

Theorem 1 of [1] combines arbitrary causal scorecasting $\hat{q}_{t+1}$ with error integration via Eq. 5 / Eq. 11:

$$
q_{t+1} = \hat{q}_{t+1} + r_t\left(\sum_{i=1}^t (\mathrm{err}_i - \alpha)\right),
$$

which reparameterizes the Conformal PID control law (Eq. 3 of [1]), $`q_{t+1} = \eta g_t + r_t(\sum_{i=1}^t g_i) + g'_t`$, by taking $`\hat{q}_{t+1} = \eta g_t + g'_t`$. `lean/ConformalPidCert/Proofs/ConformalPid.lean` certifies:

- `cp05_scorecaster_shift_invariance` & `cp05_scorecaster_half_open`: for $s_t \in (-b/2, b/2]$ and *any* (even adversarial or severely misspecified) bounded scorecaster $\hat{q}_t \in [-b/2, b/2]$, the shifted residual $s'_t = s_t - \hat{q}_t$ lies in $(-b, b]$ and preserves exact event equivalence $s_t \le q_t \iff s'_t \le q'_t$.
- `pid_reduces_to_shifted_integrator`: exact step-by-step propositional equality of cumulative errors $E_t$ between full PID and shifted error integration without requiring congruence hypotheses on $r_t$.
- `thm1_conformal_pid_cum_bound` & `thm1_conformal_pid_avg_rate` (**Theorem 1** of [1]): deterministic $|E_T|/T \le (c h(T) + 1)/T$ for arbitrary bounded scorecasters.
- `thm1_pid_eq3_eq5_reparam`: exact algebraic equivalence of Eq. 3 and Eq. 5 / Eq. 11 of [1].
- `linAlgClampedScorecaster_bounded` & `thm1_pid_linalg_rational_pole_end_to_end`: consumes `ConstellationCore.LinAlg.dotInt` and `sumFinRatQ` to certify end-to-end linear-filter (`AR`/`EMA`) Conformal PID controllers.

### 2.4 Pillar 4 — Online Continuous-Loss Conformal Risk Control (Proposition 3)

Extending distribution-free Conformal Risk Control [3] to arbitrary non-exchangeable sequences, Proposition 3 of [1] replaces binary miscoverage with continuous bounded losses $L_t : 2^{\mathcal{Y}} \times \mathcal{Y} \to [0, 1]$ satisfying endpoint saturation ($q_t \ge b \implies \mathcal{C}_t = \mathcal{Y} \implies L_t = 0$ and $q_t \le -b \implies \mathcal{C}_t = \emptyset \implies L_t = 1$). `lean/ConformalPidCert/Proofs/OnlineRiskControl.lean` certifies:

- `cp07_crc_upper_step`, `cp07_crc_lower_step`, `prop3_online_crc_cum_bound`, & `prop3_online_crc_avg_rate` (**Proposition 3** of [1]):
  $$\left|\frac{1}{T}\sum_{t=1}^T (L_t(\mathcal{C}_t, y_t) - \alpha)\right| \le \frac{c h(T) + 1}{T} \qquad \forall T \ge 1.$$
- `prop3_generalizes_binary_miscoverage`: formally embeds binary miscoverage as a special case of Proposition 3.

### 2.5 Pillar 5 — Compositional Safety, Pairwise Separation, Anti-Goodhart Dual-TCB & `BugCert` Disproofs (`W1`–`W8`)

`lean/ConformalPidCert/Proofs/CompositionalSafety.lean`, `lean/ConformalPidCert/BugInjection/PidFailureDisproofs.lean`, and `lean/ConformalPidCert.lean` certify:

- `cp08_unclipped_saturation_prevents_miscoverage`: formalizes the unclipped upper-saturation step from Proposition 2 of [1] ($`s_t \le b \le q_t \implies \mathrm{err}_t = 0`$), explaining formally why finite-set clipping heuristics (discussed in Appendix D of [1]) lose validity guarantees when $`q_{\text{clip}} < b`$.
- `certcomb_pid_trace_pair_sound`: consumes `ConstellationCore.CertComb.checkAllZip_sound` to verify paired Lean-vs-Python PID execution traces over the exact half-open score domain `BoundedHalfOpenSpec`.
- `pairwise_w1_to_w8_strictly_separated`: consumes `ConstellationCore.PairwiseWitness.witness_pairwise_lift` (`0` axioms `[]`) to certify all $`\binom{8}{2} = 28`$ witness pairs across `W1`–`W8` have strictly distinct failure codes.
- `cp10_anti_goodhart_dual_tcb_dominance` & `cp10_anti_goodhart_gaming_detected`: proves ex-vendor Tier-1 $`\le 5\%`$ strictly dominates inclusive 5-strata TCB and constructs an explicit vendor-dilution gaming witness (`10 / 100 = 10%` failing ex-vendor vs. `10 / 5,625 = 0.18%` passing inclusive).
- `cp09_compositional_8class_safety`, **`cp09_instantiated_domain_safety`**, and **`conformalpidcert_frontier_complete_pack`**: conjoins all five pillars (`Prop. 1`, `ACI`, `Prop. 2`, constructive sublinearity, `CP06`, `Thm. 1`, `Prop. 3`, `CP08`, `PairwiseWitness`, `CP10`, `8/8 BugCert`, and `WireJson` LF hygiene) into a single machine-checked capstone and instantiates 8-class compositional safety directly over domain hypotheses.
- `bug_w1_nonmonotone_h_disproof` through `bug_w8_app_d_clipping_trap_disproof` + `all_8_bugcert_disproofs_pack`: consumes `ConstellationCore.BugCert` (`disproof_forall_bool`, `clean_ne_buggy_of_bool_witness`, `allSlotsPass_sound`) to constructively refute all 8 dropped-assumption mutants matching the `Z3 5.5.0` pre-lock witnesses verbatim:

| Witness | Failure Class | Exact Concrete Counterexample | Lean `BugCert` Theorem |
| :---: | :--- | :--- | :--- |
| **`W1`** | Non-monotone envelope $h$ | $h_{\text{prev}}=2 > h_{\text{curr}}=1, \alpha=\tfrac{1}{10}, e_{\text{prev}}=\tfrac{5}{2} \Rightarrow e_{\text{curr}}=\tfrac{12}{5} > 2$ | `bug_w1_nonmonotone_h_disproof` (`[]`) |
| **`W2`** | Inverted feedback sign | $\alpha=\tfrac{1}{5}, e_{\text{prev}}=-\tfrac{15}{8}, \text{err}=0 \Rightarrow e_{\text{curr}}=-\tfrac{83}{40} < -2$ | `bug_w2_inverted_feedback_disproof` (`[]`) |
| **`W3`** | Linear drift defeats P-only | $\eta=\tfrac{1}{10}, \alpha=\tfrac{1}{10}, s_t=\tfrac{1}{5}t \Rightarrow q_{100}=\tfrac{891}{100} < s_{100}=20$ | `bug_w3_linear_drift_p_failure_disproof` (`[propext]`) |
| **`W4`** | Static conformal ($\eta=0$) | $q_{\text{static}}=0, s_{\text{shifted}}=1, \alpha=\tfrac{1}{10} \Rightarrow \overline{\mathrm{err}} = 1 > \alpha$ | `bug_w4_static_conformal_eta0_disproof` (`[]`) |
| **`W5`** | Unbounded scorecaster | $b=2, s_t=1, \hat{q}_t=-4 \Rightarrow s'_t = 5 > b = 2$ | `bug_w5_unbounded_scorecaster_disproof` (`[propext]`) |
| **`W6`** | Under-saturated integrator | $b=10, \text{cap}=1, x=5, M=8 < b$ fails `eq:saturation` | `bug_w6_undersaturated_integrator_disproof` (`[propext]`) |
| **`W7`** | Unbounded CRC loss | $\alpha=\tfrac{1}{5}, e_{\text{prev}}=1, L_t=2 > 1 \Rightarrow e_{\text{curr}}=\tfrac{14}{5} > 2$ | `bug_w7_unbounded_loss_crc_disproof` (`[]`) |
| **`W8`** | Appendix D finite-set clipping | $b=10, q_{\text{clip}}=5 < b, s_t=8 \Rightarrow \mathrm{err}_t = 1$ forever | `bug_w8_app_d_clipping_trap_disproof` (`[]`) |

---

## 3. Exact Python Engine, Golden Parity, Red-Team & Channel-1 Results

### 3.1 Exact Rational Reference Engine & Golden-Vector Parity (`128 / 128`)

`python/conformal_pid_engine.py` uses strictly Python standard library `fractions.Fraction` (zero third-party runtime dependencies) paired with a directed-rounding outward IEEE-754 interval verifier (`math.nextafter`, `verify_float64_envelope_gate`, and pole-guarded `tan_integrator_interval`). `lean/EmitGoldenVectors.lean` emits `128` balanced vectors across 8 families (`16` per family, with saturation clamps actively exercised across `f6` and `f7` as well as `f3`–`f5`) via `ConstellationCore.WireJson`, verified bit-for-bit by `python/verify_parity.py --strict`:

- **`total_vectors`:** `128` (`16` each across `p1_quantile_tracker`, `p1_aci_isomorphism`, `p2_rational_pole_pointwise`, `p2_integrator_trajectories`, `p3_full_pid_trajectories`, `p3_linalg_scorecaster_pid`, `p4_online_crc_continuous`, `p5_disproofs_and_tcb`)
- **`exact_matches`:** **`128 / 128`** · **`agreement_rate`:** **`1.0`** · **`pearson_r`:** **`1.0`** · **`max_abs_drift`:** **`0.0`**

### 3.2 Four-Class Adversarial Time-Series Red-Team Stress Suite (`RT1`–`RT4`)

Executed via `python -B python/redteam_suite.py --strict` (`artifacts/redteam_receipt.json`, `0 B` GPU):

1. **`RT1` (Regime-Shift & Linear-Drift Stress):** Confirms `W3` linear drift defeats P-only tracking (`avg_err = 1.0`, `q_100 = 891/100 < s_100 = 20`) and `W4` static conformal fails (`avg_err = 1.0`), while rational-pole PI (`avg_err = 2/15 = 0.1333`) and linear-trend PID (`avg_err = 7/60 = 0.1167`) hold `|E_t| <= c*h(t) + 1` on `100%` of steps, with PID achieving strictly smaller mean absolute tracking gap than PI (`2.232 < 3.844`).
2. **`RT2` (Adversarial Bounded Scorecaster Immunity):** Anti-correlated (`avg_err = 4/25 = 0.16`) and alternating `±b/2` sawtooth (`avg_err = 3/20 = 0.15`) hostile scorecasters cause **`0` bound breaches**, whereas unclamped `W5` (`s' = 5 > b = 2`) collapses to `avg_err = 1.0` and breaches the envelope.
3. **`RT3` (Appendix D Clipping & Under-Saturation Traps):** Unclipped saturating PI holds `avg_err = 3/25 = 0.12` (`0` breaches), while Appendix D finite-set clipping (`q_t <= 5 < 8`, `W8`) and under-saturation (`M = 8 < 10`, `W6`) both collapse to permanent `avg_err = 1.0`.
4. **`RT4` (Online Continuous `[0, 1]` CRC & Traps):** 120-step drifting continuous FNR risk achieves `avg_risk = 2957/12000 = 0.2464` vs. `alpha = 0.20` (`|avg_dev| = 0.0464 <= 0.0667`, `0` breaches, outward `float64` gate `CERTIFIED_WITHIN_BOUND`), with `W1`/`W2`/`W7` breaches and 41-point `CP06` odd symmetry confirmed.

### 3.3 Strictly Read-Only Channel-1 Connectome Wave-Drift Audit (`?mode=ro`, `0` Writes)

Executed via `python -B scripts/channel1_connectome_pid_audit.py --read-only` (`artifacts/channel1_connectome_pid_audit.json`, `external_writes = 0`, `gpu_vram_mib = 0`):

- **EV Calibration Residual Stream (`ev_calibration.sqlite`, `75` resolved predictions, `?mode=ro` snapshot):** Static conformal suffers `86.7%` miscoverage (`13/15`); Quantile Tracker (P) holds `21.3%` (`16/75`, ACI isomorphism `true`); Rational-Pole PI holds `16.0%` (`4/25`, avg radius `0.563`); **EWMA-Scorecast PID (`Eq. 11`) holds `13.3%` (`2/15`, `|dev| = 1/30 = 0.0333 <= 8/75 = 0.1067`, outward `float64` gate `CERTIFIED_WITHIN_BOUND`) with tighter average set radius (`0.504 < 0.563`)**.
- **Reflex A/B Continuous Risk Stream (`reflex_ab_evidence.json`, `13` proposals / `26` wave steps):** Online CRC (`Prop. 3`, `alpha = 0.20`) holds `avg_risk = 457/2000 = 0.2285` (`|dev| = 0.0285 <= 3/13 = 0.2308`, `0` breaches, outward `float64` gate `CERTIFIED_WITHIN_BOUND`). A deterministic offline CI fallback fixture (`--ci-fallback`) ensures 100% reproducibility on clean CI runners.

---

## 4. References

1. Angelopoulos, A. N., Candès, E. J., & Tibshirani, R. J. (2023). *Conformal PID Control for Time Series Prediction*. Advances in Neural Information Processing Systems (NeurIPS 2023), 36. arXiv:2307.16895. https://arxiv.org/abs/2307.16895
2. Gibbs, I., & Candès, E. J. (2021). *Adaptive Conformal Inference Under Distribution Shift*. Advances in Neural Information Processing Systems (NeurIPS 2021), 34. arXiv:2106.00170. https://arxiv.org/abs/2106.00170
3. Angelopoulos, A. N., Bates, S., Fisch, A., Lei, L., & Schuster, T. (2024). *Conformal Risk Control*. International Conference on Learning Representations (ICLR 2024). arXiv:2208.02814. https://arxiv.org/abs/2208.02814
4. Endres, J. D. (2026). *ConstellationCore v1.6.0: Shared Pure-Init Lean 4 Verification Canon*. Zenodo. https://doi.org/10.5281/zenodo.25638756
