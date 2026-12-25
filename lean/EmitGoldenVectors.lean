/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator
  Emits 128 balanced exact-rational golden vectors across 8 families (16 each) using
  `ConstellationCore.WireJson`:
    1. p1_quantile_tracker        (16 vectors: Prop. 1 P-control trajectories)
    2. p1_aci_isomorphism         (16 vectors: Sec. 2.1 Gibbs-Candes ACI q_t = 1 - alpha_t)
    3. p2_rational_pole_pointwise (16 vectors: CP06 zero-float rational-pole & odd symmetry)
    4. p2_integrator_trajectories (16 vectors: Prop. 2 PI trajectories over hConst/hLog2/hSqrt)
    5. p3_full_pid_trajectories   (16 vectors: Thm. 1 Eq. 11 PID with bounded scorecasters)
    6. p3_linalg_scorecaster_pid  (16 vectors: LinAlg dotInt clamped scorecaster + PID)
    7. p4_online_crc_continuous   (16 vectors: Prop. 3 online [0,1] continuous-loss CRC)
    8. p5_disproofs_and_tcb       (16 vectors: 8 BugCert W1-W8 + 8 CP08/CP10 checks)

  CLI: `lake exe emit_golden_vectors --stdout` or `lake env lean --run EmitGoldenVectors.lean --stdout`.
-/
import ConformalPidCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open ConformalPidCert.Core
open ConformalPidCert.Spec
open ConformalPidCert.Proofs
open ConformalPidCert.BugInjection

/-! ### 1. Canonical Reduced Rational Formatting (`ConstellationCore.WireJson`) -/

private def mkQ (num : Int) (den : Nat) : RatQ :=
  if h : 0 < den then ⟨num, den, h⟩ else RatQ.ofInt num

private def reduceRat (q : RatQ) : RatQ :=
  if q.num == 0 then RatQ.zero
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g == 0 then q
    else
      let d' := Nat.div q.den g
      if h : 0 < d' then ⟨q.num / (g : Int), d', h⟩ else q

private def jRat (q : RatQ) : String :=
  let r := reduceRat q
  jArr [jInt r.num, jNat r.den]

private def jRatList (xs : List RatQ) : String :=
  jArr (xs.map jRat)

private def jIntList (xs : List Int) : String :=
  jArr (xs.map jInt)

private def detHash (seed k : Nat) : Nat :=
  (seed * 1103515245 + k * 2654435761 + 12345) % 997

private def genBoundedScores (seed len numMax den : Nat) : List RatQ :=
  (List.range len).map fun t =>
    let h := detHash seed (t * 7 + 3)
    let span := 2 * numMax
    let raw : Int := ((h % span : Nat) : Int) - (numMax : Int) + 1
    reduceRat (mkQ raw den)

private def genBoundedQhats (seed len numMax den : Nat) : List RatQ :=
  (List.range len).map fun t =>
    let h := detHash (seed + 77) (t * 11 + 5)
    let span := 2 * numMax + 1
    let raw : Int := ((h % span : Nat) : Int) - (numMax : Int)
    reduceRat (mkQ raw den)

private def evalH (kind : String) (b : RatQ) (t : Nat) : RatQ :=
  if kind == "h_const_one" then RatQ.one
  else if kind == "h_log2_int" then hLog2Int t
  else if kind == "h_sqrt_int" then hSqrtInt t
  else hConst b t

private def safeCapPos (c h : RatQ) : RatQ :=
  let p := reduceRat (RatQ.mul c h)
  match RatQ.bltRat RatQ.zero p with
  | true => p
  | false => RatQ.one

private theorem zero_lt_safeCapPos (c h : RatQ) : RatQ.lt RatQ.zero (safeCapPos c h) := by
  unfold safeCapPos
  dsimp only
  cases hlt : RatQ.bltRat RatQ.zero (reduceRat (RatQ.mul c h)) with
  | true => exact (rat_blt_true_iff _ _).mp hlt
  | false => exact (by decide : RatQ.lt RatQ.zero RatQ.one)

/-! ### 2. O(T) Exact Reduced-Rational Trajectory Steppers (Zero Denominator Blowup) -/

private def runQtReduced (q0 eta alpha : RatQ) (scores : List RatQ) :
    List RatQ × List RatQ :=
  let rec go (qCur eCur : RatQ) (qsAcc esAcc : List RatQ) : List RatQ → List RatQ × List RatQ
    | [] => (qsAcc.reverse, esAcc.reverse)
    | s :: rest =>
      let err := errVal s qCur
      let eNext := reduceRat (RatQ.add eCur (RatQ.sub err alpha))
      let qNext := reduceRat (qtStep qCur eta alpha err)
      go qNext eNext (qCur :: qsAcc) (eNext :: esAcc) rest
  go (reduceRat q0) RatQ.zero [] [RatQ.zero] scores

private def runAciReduced (q0 a0 eta alpha : RatQ) (errs : List RatQ) :
    List RatQ × List RatQ × Bool :=
  let rec go (qCur aCur : RatQ) (qsAcc asAcc : List RatQ) (isoOk : Bool) :
      List RatQ → List RatQ × List RatQ × Bool
    | [] =>
      let okFinal := isoOk && RatQ.beqRat qCur (RatQ.sub RatQ.one aCur)
      (qsAcc.reverse, asAcc.reverse, okFinal)
    | e :: rest =>
      let okNow := isoOk && RatQ.beqRat qCur (RatQ.sub RatQ.one aCur)
      let qNext := reduceRat (qtStep qCur eta alpha e)
      let aNext := reduceRat (aciStep aCur eta alpha e)
      go qNext aNext (qNext :: qsAcc) (aNext :: asAcc) okNow rest
  go (reduceRat q0) (reduceRat a0) [reduceRat q0] [reduceRat a0] true errs

private def runIntegratorReduced (hKind : String) (b c alpha q0 : RatQ) (scores : List RatQ) :
    List RatQ × List RatQ :=
  let rec go (idx : Nat) (qCur eCur : RatQ) (qsAcc esAcc : List RatQ) :
      List RatQ → List RatQ × List RatQ
    | [] => (qsAcc.reverse, esAcc.reverse)
    | s :: rest =>
      let err := errVal s qCur
      let eNext := reduceRat (RatQ.add eCur (RatQ.sub err alpha))
      let cap := safeCapPos c (evalH hKind b (idx + 1))
      let qNext := reduceRat (rationalPoleIntegrator b cap eNext (zero_lt_safeCapPos c (evalH hKind b (idx + 1))))
      go (idx + 1) qNext eNext (qCur :: qsAcc) (eNext :: esAcc) rest
  go 0 (reduceRat q0) RatQ.zero [] [RatQ.zero] scores

private def runPidReduced (hKind : String) (b c alpha : RatQ)
    (scores qhats : List RatQ) : List RatQ × List RatQ :=
  let q0 := match qhats with | qh :: _ => reduceRat qh | [] => RatQ.zero
  let rec go (idx : Nat) (qCur eCur : RatQ) (qsAcc esAcc : List RatQ) :
      List RatQ → List RatQ → List RatQ × List RatQ
    | [], _ => (qsAcc.reverse, esAcc.reverse)
    | s :: sRest, qhRest =>
      let err := errVal s qCur
      let eNext := reduceRat (RatQ.add eCur (RatQ.sub err alpha))
      let qNext :=
        match qhRest with
        | qhNext :: _ =>
          let cap := safeCapPos c (evalH hKind b (idx + 1))
          let rv := rationalPoleIntegrator b cap eNext (zero_lt_safeCapPos c (evalH hKind b (idx + 1)))
          reduceRat (RatQ.add qhNext rv)
        | [] => qCur
      let nextQhTail := match qhRest with | _ :: tl => tl | [] => []
      go (idx + 1) qNext eNext (qCur :: qsAcc) (eNext :: esAcc) sRest nextQhTail
  let tailQhats := match qhats with | _ :: tl => tl | [] => []
  go 0 q0 RatQ.zero [] [RatQ.zero] scores tailQhats

private def linearRampLossStep (b drift q : RatQ) : RatQ :=
  if RatQ.bleRat b q then RatQ.zero
  else if RatQ.bleRat q (RatQ.neg b) then RatQ.one
  else
    let twoB := safeCapPos (RatQ.ofInt 2) b
    let raw := RatQ.divPos (RatQ.sub b (RatQ.sub q drift)) twoB (zero_lt_safeCapPos (RatQ.ofInt 2) b)
    reduceRat (pidClip raw RatQ.zero RatQ.one)

private def runCrcReduced (hKind : String) (b c alpha q0 : RatQ) (drifts : List RatQ) :
    List RatQ × List RatQ × List RatQ :=
  let rec go (idx : Nat) (qCur eCur : RatQ) (qsAcc lsAcc esAcc : List RatQ) :
      List RatQ → List RatQ × List RatQ × List RatQ
    | [] => (qsAcc.reverse, lsAcc.reverse, esAcc.reverse)
    | d :: rest =>
      let lt := linearRampLossStep b d qCur
      let eNext := reduceRat (RatQ.add eCur (RatQ.sub lt alpha))
      let cap := safeCapPos c (evalH hKind b (idx + 1))
      let qNext := reduceRat (rationalPoleIntegrator b cap eNext (zero_lt_safeCapPos c (evalH hKind b (idx + 1))))
      go (idx + 1) qNext eNext (qCur :: qsAcc) (lt :: lsAcc) (eNext :: esAcc) rest
  go 0 (reduceRat q0) RatQ.zero [] [] [RatQ.zero] drifts

/-! ### 3. Family 1: `p1_quantile_tracker` (16 Vectors) -/

private def buildFamily1 : List String :=
  (List.range 16).map fun idx =>
    let steps := 8 + (idx % 4) * 4
    let alpha := mkQ ((idx % 3 : Nat) + 1 : Int) 10
    let eta := mkQ ((idx % 4 : Nat) + 1 : Int) 10
    let b := RatQ.ofInt ((idx % 3 + 2 : Nat) : Int)
    let scores := genBoundedScores (100 + idx) steps ((idx % 3 + 2) * 4) 4
    let (qs, es) := runQtReduced RatQ.zero eta alpha scores
    let finalE := es.getLast?.getD RatQ.zero
    jObj [
      jField "id" (jStr s!"f1_qt_{idx}"),
      jField "family" (jStr "p1_quantile_tracker"),
      jField "kind" (jStr "quantile_tracker"),
      jField "alpha" (jRat alpha),
      jField "eta" (jRat eta),
      jField "b" (jRat b),
      jField "q0" (jRat RatQ.zero),
      jField "scores" (jRatList scores),
      jField "quantiles" (jRatList qs),
      jField "cum_errors" (jRatList es),
      jField "final_cum_err" (jRat finalE)
    ]

/-! ### 4. Family 2: `p1_aci_isomorphism` (16 Vectors) -/

private def buildFamily2 : List String :=
  (List.range 16).map fun idx =>
    let steps := 10 + (idx % 4) * 3
    let alpha := mkQ ((idx % 4 : Nat) + 1 : Int) 10
    let eta := mkQ ((idx % 5 : Nat) + 1 : Int) 20
    let a0 := mkQ ((idx % 4 : Nat) + 1 : Int) 10
    let q0 := reduceRat (RatQ.sub RatQ.one a0)
    let errs : List RatQ := (List.range steps).map fun t =>
      if (detHash (200 + idx) (t * 5 + 1)) % 4 == 0 then RatQ.one else RatQ.zero
    let (qs, als, isoAll) := runAciReduced q0 a0 eta alpha errs
    jObj [
      jField "id" (jStr s!"f2_aci_{idx}"),
      jField "family" (jStr "p1_aci_isomorphism"),
      jField "kind" (jStr "aci_isomorphism"),
      jField "alpha" (jRat alpha),
      jField "eta" (jRat eta),
      jField "a0" (jRat a0),
      jField "q0" (jRat q0),
      jField "errs" (jRatList errs),
      jField "quantiles" (jRatList qs),
      jField "aci_alphas" (jRatList als),
      jField "iso_verified" (jBool isoAll)
    ]

/-! ### 5. Family 3: `p2_rational_pole_pointwise` (16 Vectors) -/

private def buildFamily3 : List String :=
  let specs : List (Int × Nat × Int × Nat × Int × Nat) := [
    (10, 1, 2, 1, 0, 1),
    (10, 1, 2, 1, 1, 2),
    (10, 1, 2, 1, -1, 2),
    (10, 1, 2, 1, 1, 1),
    (10, 1, 2, 1, -1, 1),
    (10, 1, 2, 1, 2, 1),
    (10, 1, 2, 1, -2, 1),
    (10, 1, 2, 1, 5, 1),
    (10, 1, 2, 1, -5, 1),
    (4, 1, 3, 2, 5, 4),
    (4, 1, 3, 2, -5, 4),
    (7, 2, 5, 4, 3, 4),
    (7, 2, 5, 4, -3, 4),
    (1, 1, 1, 10, 1, 20),
    (1, 1, 1, 10, 1, 10),
    (20, 1, 7, 2, 7, 4)
  ]
  (List.range specs.length).map fun idx =>
    let (bn, bd, cn, cd, xn, xd) :=
      match specs[idx]? with
      | some v => v
      | none => (1, 1, 1, 1, 0, 1)
    let b := mkQ bn bd
    let cap := safeCapPos (mkQ cn cd) RatQ.one
    let hcap : RatQ.lt RatQ.zero cap := zero_lt_safeCapPos (mkQ cn cd) RatQ.one
    let x := mkQ xn xd
    let rx := reduceRat (rationalPoleIntegrator b cap x hcap)
    let rNegX := reduceRat (rationalPoleIntegrator b cap (RatQ.neg x) hcap)
    let oddOk := RatQ.beqRat rNegX (RatQ.neg rx)
    jObj [
      jField "id" (jStr s!"f3_rpole_{idx}"),
      jField "family" (jStr "p2_rational_pole_pointwise"),
      jField "kind" (jStr "rational_pole"),
      jField "b" (jRat b),
      jField "cap" (jRat cap),
      jField "x" (jRat x),
      jField "r_x" (jRat rx),
      jField "r_neg_x" (jRat rNegX),
      jField "odd_ok" (jBool oddOk)
    ]

/-! ### 6. Family 4: `p2_integrator_trajectories` (16 Vectors) -/

private def buildFamily4 : List String :=
  (List.range 16).map fun idx =>
    let hKind :=
      if idx % 3 == 0 then "h_const_one"
      else if idx % 3 == 1 then "h_log2_int"
      else "h_sqrt_int"
    let steps := 10 + (idx % 4) * 3
    let alpha := mkQ ((idx % 3 : Nat) + 1 : Int) 10
    let b := RatQ.ofInt ((idx % 3 + 4 : Nat) : Int)
    let c := mkQ ((idx % 2 : Nat) + 1 : Int) 2
    let scores := genBoundedScores (400 + idx) steps ((idx % 3 + 4) * 2) 2
    let (qs, es) := runIntegratorReduced hKind b c alpha RatQ.zero scores
    let finalE := es.getLast?.getD RatQ.zero
    let finalEnv := reduceRat (RatQ.add (RatQ.mul c (evalH hKind b steps)) RatQ.one)
    jObj [
      jField "id" (jStr s!"f4_integ_{idx}"),
      jField "family" (jStr "p2_integrator_trajectories"),
      jField "kind" (jStr "error_integrator"),
      jField "h_kind" (jStr hKind),
      jField "alpha" (jRat alpha),
      jField "b" (jRat b),
      jField "c" (jRat c),
      jField "scores" (jRatList scores),
      jField "quantiles" (jRatList qs),
      jField "cum_errors" (jRatList es),
      jField "final_cum_err" (jRat finalE),
      jField "final_envelope" (jRat finalEnv)
    ]

/-! ### 7. Family 5: `p3_full_pid_trajectories` (16 Vectors) -/

private def buildFamily5 : List String :=
  (List.range 16).map fun idx =>
    let hKind := if idx % 2 == 0 then "h_log2_int" else "h_sqrt_int"
    let steps := 10 + (idx % 4) * 3
    let alpha := mkQ ((idx % 3 : Nat) + 1 : Int) 10
    let b := RatQ.ofInt ((idx % 2 + 4 : Nat) : Int)
    let c := mkQ ((idx % 2 : Nat) + 1 : Int) 2
    let numMax := (idx % 2 + 4) * 2
    let scores := genBoundedScores (500 + idx) steps numMax 4
    let qhats := genBoundedQhats (550 + idx) steps numMax 4
    let (qs, es) := runPidReduced hKind b c alpha scores qhats
    let finalE := es.getLast?.getD RatQ.zero
    jObj [
      jField "id" (jStr s!"f5_pid_{idx}"),
      jField "family" (jStr "p3_full_pid_trajectories"),
      jField "kind" (jStr "conformal_pid"),
      jField "h_kind" (jStr hKind),
      jField "alpha" (jRat alpha),
      jField "b" (jRat b),
      jField "c" (jRat c),
      jField "scores" (jRatList scores),
      jField "qhats" (jRatList qhats),
      jField "quantiles" (jRatList qs),
      jField "cum_errors" (jRatList es),
      jField "final_cum_err" (jRat finalE)
    ]

/-! ### 8. Family 6: `p3_linalg_scorecaster_pid` (16 Vectors) -/

private def buildFamily6 : List String :=
  (List.range 16).map fun idx =>
    let steps := 10
    let alpha := mkQ 1 10
    let b := RatQ.ofInt 6
    let c := if idx % 2 == 0 then mkQ 1 5 else RatQ.one
    let scale : Nat := 4
    let wList : List Int := [2, -1, 1, ((idx % 3 : Nat) : Int) - 1]
    let wFn : Fin 4 → Int := fun i =>
      match wList[i.val]? with
      | some v => v
      | none => 0
    let scores := genBoundedScores (600 + idx) steps 10 4
    let featRows : List (List Int) := (List.range steps).map fun t =>
      (List.range 4).map fun j =>
        let h := detHash (650 + idx) (t * 13 + j * 3 + 1)
        ((h % 11 : Nat) : Int) - 5
    let qhats : List RatQ := featRows.map fun row =>
      let xFn : Fin 4 → Int := fun i =>
        match row[i.val]? with
        | some v => v
        | none => 0
      reduceRat (linAlgClampedScorecaster b wFn xFn scale (by decide))
    let (qs, es) := runPidReduced "h_log2_int" b c alpha scores qhats
    jObj [
      jField "id" (jStr s!"f6_linalg_pid_{idx}"),
      jField "family" (jStr "p3_linalg_scorecaster_pid"),
      jField "kind" (jStr "linalg_pid"),
      jField "h_kind" (jStr "h_log2_int"),
      jField "alpha" (jRat alpha),
      jField "b" (jRat b),
      jField "c" (jRat c),
      jField "scale" (jNat scale),
      jField "weights" (jIntList wList),
      jField "features" (jArr (featRows.map jIntList)),
      jField "scores" (jRatList scores),
      jField "qhats" (jRatList qhats),
      jField "quantiles" (jRatList qs),
      jField "cum_errors" (jRatList es)
    ]

/-! ### 9. Family 7: `p4_online_crc_continuous` (16 Vectors, 6-step exact rational ramp) -/

private def buildFamily7 : List String :=
  (List.range 16).map fun idx =>
    let hKind := if idx % 2 == 0 then "h_log2_int" else "h_sqrt_int"
    let steps := 5 + (idx % 3) -- exact rational pole feedback stays compact & exact
    let alpha := mkQ ((idx % 4 : Nat) + 1 : Int) 10
    let b := RatQ.ofInt ((idx % 3 + 4 : Nat) : Int)
    let c := if idx % 2 == 0 then mkQ 1 6 else RatQ.one
    let drifts := genBoundedQhats (700 + idx) steps 4 2
    let (qs, ls, es) := runCrcReduced hKind b c alpha RatQ.zero drifts
    jObj [
      jField "id" (jStr s!"f7_crc_{idx}"),
      jField "family" (jStr "p4_online_crc_continuous"),
      jField "kind" (jStr "online_crc"),
      jField "h_kind" (jStr hKind),
      jField "alpha" (jRat alpha),
      jField "b" (jRat b),
      jField "c" (jRat c),
      jField "drifts" (jRatList drifts),
      jField "quantiles" (jRatList qs),
      jField "losses" (jRatList ls),
      jField "cum_errors" (jRatList es)
    ]

/-! ### 10. Family 8: `p5_disproofs_and_tcb` (8 BugCert W1-W8 + 8 Dual-TCB Vectors) -/

private def buildFamily8 : List String :=
  let bugRows : List (String × Bool × Bool) := [
    ("W1_nonmonotone_h", cleanW1Safe witnessW1, buggyW1Safe witnessW1),
    ("W2_inverted_feedback", cleanW2Safe witnessW2, buggyW2Safe witnessW2),
    ("W3_linear_drift_p_fail", cleanW3Safe witnessW3, buggyW3Safe witnessW3),
    ("W4_static_eta0", cleanW4Safe witnessW4, buggyW4Safe witnessW4),
    ("W5_unbounded_scorecaster", cleanW5Safe witnessW5, buggyW5Safe witnessW5),
    ("W6_undersaturated_integrator", cleanW6Safe witnessW6, buggyW6Safe witnessW6),
    ("W7_unbounded_loss_crc", cleanW7Safe witnessW7, buggyW7Safe witnessW7),
    ("W8_app_d_clipping_trap", cleanW8Safe witnessW8, buggyW8Safe witnessW8)
  ]
  let bugJson := (List.range bugRows.length).map fun i =>
    let (tag, cleanOk, buggyOk) :=
      match bugRows[i]? with
      | some v => v
      | none => ("unknown", false, false)
    jObj [
      jField "id" (jStr s!"f8_bug_{i + 1}"),
      jField "family" (jStr "p5_disproofs_and_tcb"),
      jField "kind" (jStr "bugcert_witness"),
      jField "witness_tag" (jStr tag),
      jField "clean_safe" (jBool cleanOk),
      jField "buggy_safe" (jBool buggyOk)
    ]
  let tcbCases : List (Nat × Nat × Nat) := [
    (40, 4000, 5525),
    (50, 1000, 5525),
    (51, 1000, 5525),
    (10, 100, 5525),
    (100, 2000, 5525),
    (250, 4999, 5525),
    (1, 20, 5525),
    (2, 20, 5525)
  ]
  let tcbJson := (List.range tcbCases.length).map fun i =>
    let (t1, owned, vendor) :=
      match tcbCases[i]? with
      | some v => v
      | none => (0, 1, 5525)
    jObj [
      jField "id" (jStr s!"f8_tcb_{i + 1}"),
      jField "family" (jStr "p5_disproofs_and_tcb"),
      jField "kind" (jStr "dual_tcb_gate"),
      jField "tier1_loc" (jNat t1),
      jField "owned_loc" (jNat owned),
      jField "vendor_loc" (jNat vendor),
      jField "ex_vendor_ok" (jBool (dualTcbExVendorOk t1 owned)),
      jField "inclusive_ok" (jBool (dualTcbInclusiveOk t1 owned vendor))
    ]
  bugJson ++ tcbJson

private def renderGoldenVectorsJson : String :=
  let allVecs : List String :=
    buildFamily1 ++ buildFamily2 ++ buildFamily3 ++ buildFamily4 ++
    buildFamily5 ++ buildFamily6 ++ buildFamily7 ++ buildFamily8
  let lines := allVecs.map fun v => "    " ++ v
  let vecsBlock := "[\n" ++ String.intercalate ",\n" lines ++ "\n  ]"
  "{\n" ++
  "  \"schema_version\": \"conformalpidcert.golden_vectors.v1\",\n" ++
  "  \"paper_arxiv\": \"2307.16895\",\n" ++
  "  \"total_vectors\": " ++ toString allVecs.length ++ ",\n" ++
  "  \"families\": 8,\n" ++
  "  \"vectors_per_family\": 16,\n" ++
  "  \"vectors\": " ++ vecsBlock ++ "\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let payload := renderGoldenVectorsJson
  if args.contains "--stdout" then
    IO.print payload
  else
    let outPath : System.FilePath := "../artifacts/golden_vectors.json"
    IO.FS.writeFile outPath payload
    IO.println s!"Wrote {outPath} ({payload.length} chars)"
