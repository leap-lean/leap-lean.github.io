import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem cupk_entrywise_diff_intertwining : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crsL crsR : PlanarDiagram) (csign : List Bool)
      (objOfL objOfR : ℤ → ℕ → List Bool × List Bool)
      (idxOfL idxOfR : List Bool × List Bool → ℕ)
      (q h : ℤ),
      isCheckerboardColoredBool (crsL ++ crsR) csign = true →
      CupkUnreducedData crsL (subFrontierCol crsL (csign.take crsL.length)) objOfL idxOfL →
      CupkUnreducedData crsR (subFrontierCol crsR (csign.drop crsL.length)) objOfR idxOfR →
      CupkMatchingCycleAndBlockSpec (subFrontier crsL) (subFrontierCol crsL (csign.take crsL.length)) →
      CupkGluedOrbitAndGenSpec crsL crsR csign objOfL objOfR idxOfL idxOfR →
      ∀ gp_src ∈ cpucPairGenList (khScanUnreduced crsL) (khScanUnreduced crsR) q h,
      ∀ gp_tgt ∈ cpucPairGenList (khScanUnreduced crsL) (khScanUnreduced crsR) q (h + 1),
        let D := crsL ++ crsR
        let nL := crsL.length
        let nR := crsR.length
        let B := subFrontier crsL
        let UL := khScanUnreduced crsL
        let UR := khScanUnreduced crsR
        let (a, iL, b, iR, b0) := gp_src
        let (a', jL, b', jR, b1) := gp_tgt
        let ML0 := ((khGetObjs UL a).getD iL ([], 0)).1
        let ML1 := ((khGetObjs UL a').getD jL ([], 0)).1
        let MR0 := ((khGetObjs UR b).getD iR ([], 0)).1
        let MR1 := ((khGetObjs UR b').getD jR ([], 0)).1
        let g_src := cupkGlueGen crsL crsR objOfL objOfR gp_src
        let g_tgt := cupkGlueGen crsL crsR objOfL objOfR gp_tgt
        (cupkEtaSign D g_tgt.1 *
            (if a = a' - 1 ∧ b = b' ∧ iR = jR then
               closedPairMap B ML0 ML1 MR1 (tangleDiffEntry UL (a' - 1) iL jL) b0 b1
             else 0) =
          cupkEtaSign D g_src.1 *
            (((List.range nL).map (fun r => khEdgeCoeffInt D g_src g_tgt r)).sum : ℚ)) ∧
        (cupkEtaSign D g_tgt.1 *
            (if a = a' ∧ b = b' - 1 ∧ iL = jL then
               (if khIntEven a' then 1 else -1) *
                 closedPairMap B MR0 MR1 ML1 (tangleDiffEntry UR (b' - 1) iR jR) b0 b1
             else 0) =
          cupkEtaSign D g_src.1 *
            (((List.range nR).map (fun rR => khEdgeCoeffInt D g_src g_tgt (nL + rR))).sum : ℚ)) :=
by
  intro hTF _hCob
  have hIntEven : ∀ a : ℤ, khIntEven a = true ↔ Even a :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

  let eps (k : ℕ) : ℚ := if k % 2 == 0 then 1 else -1
  let subSign (crs : PlanarDiagram) (v : List Bool) (r : ℕ) : ℚ :=
    let negBefore := ((crs.take r).filter (fun c => !crossingIsPos c)).length
    let onesBefore := ((v.take r).filter (fun b => b)).length
    if (onesBefore + negBefore) % 2 == 0 then 1 else -1

  have h_eps_sq : ∀ k : ℕ, eps k * eps k = 1 := by
    intro k
    dsimp only [eps]
    split_ifs <;> norm_num

  have h_eps_add : ∀ x y : ℕ, eps (x + y) = eps x * eps y := by
    intro x y
    dsimp only [eps]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · have hxy : (x + y) % 2 = 0 := by omega
      simp only [hx0, hy0, hxy]; norm_num
    · have hxy : (x + y) % 2 = 1 := by omega
      simp only [hx0, hy1, hxy]; norm_num
    · have hxy : (x + y) % 2 = 1 := by omega
      simp only [hx1, hy0, hxy]; norm_num
    · have hxy : (x + y) % 2 = 0 := by omega
      simp only [hx1, hy1, hxy]; norm_num

  have h_koszul_eq : ∀ (w : List Bool) (r : ℕ),
      (koszulSignInt w r : ℚ) = eps (((w.take r).filter (fun b => b)).length) := by
    intro w r
    unfold koszulSignInt
    dsimp only [eps]
    split_ifs <;> norm_num

  have h_koszul_sq : ∀ (w : List Bool) (r : ℕ),
      (koszulSignInt w r : ℚ) * (koszulSignInt w r : ℚ) = 1 := by
    intro w r
    rw [h_koszul_eq, h_eps_sq]

  have h_range_delta : ∀ (k rD val : ℕ),
      ((List.range k).map (fun t => if t = rD then val else 0)).sum =
        if rD < k then val else 0 := by
    intro k rD val
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_singleton, List.sum_singleton]
        split_ifs <;> omega

  have h_eta_step : ∀ (D : PlanarDiagram) (w : List Bool) (rD : ℕ),
      w.length = D.length → rD < D.length → w.getD rD false = false →
      cupkEtaSign D (w.set rD true) = cupkEtaSign D w * eps (cupkNegBefore D rD) := by
    intro D w rD hw_len hrD hw_rD
    have h_pt : ∀ t : ℕ,
        (if (w.set rD true).getD t false then cupkNegBefore D t else 0) =
          (if w.getD t false then cupkNegBefore D t else 0) +
          (if t = rD then cupkNegBefore D rD else 0) := by
      intro t
      rw [List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases ht : rD = t
      · subst ht
        have hrw : rD < w.length := by omega
        simp only [↓reduceIte, hrw, Option.getD_some, hw_rD, Bool.false_eq_true, zero_add]
      · have hne : t ≠ rD := Ne.symm ht
        simp only [ht, hne, ↓reduceIte, ← List.getD_eq_getElem?_getD, add_zero]
    have h_exp :
        ((List.range D.length).map (fun t =>
          if (w.set rD true).getD t false then cupkNegBefore D t else 0)).sum =
        ((List.range D.length).map (fun t =>
          if w.getD t false then cupkNegBefore D t else 0)).sum + cupkNegBefore D rD := by
      rw [List.map_congr_left (fun t _ => h_pt t), List.sum_map_add, h_range_delta]
      simp only [hrD, ↓reduceIte]
    unfold cupkEtaSign
    change eps _ = eps _ * _
    rw [h_exp, h_eps_add]

  have h_s1 : ∀ (crsL crsR : PlanarDiagram) (vL vR : List Bool),
      vL.length = crsL.length → vR.length = crsR.length →
      let D := crsL ++ crsR
      let nL := crsL.length
      let nR := crsR.length
      let v := vL ++ vR
      (∀ r < nL, vL.getD r false = false →
        let v' := (vL.set r true) ++ vR
        v' = v.set r true ∧
        cupkEtaSign D v' * subSign crsL vL r =
          cupkEtaSign D v * (koszulSignInt v r : ℚ)) ∧
      (∀ rR < nR, vR.getD rR false = false →
        let v' := vL ++ (vR.set rR true)
        let a' := leeHomGrading crsL vL
        v' = v.set (nL + rR) true ∧
        cupkEtaSign D v' * (if khIntEven a' then 1 else -1) * subSign crsR vR rR =
          cupkEtaSign D v * (koszulSignInt v (nL + rR) : ℚ)) := by
    intro crsL crsR vL vR hvL hvR D nL nR v
    have hv_len : v.length = D.length := by
      simp [v, D, hvL, hvR]
    constructor
    · intro r hr hvLr
      have hv_set : (vL.set r true) ++ vR = v.set r true :=
        (List.set_append_left r true (by omega)).symm
      have hvr : v.getD r false = false := by
        dsimp only [v]
        have hrL : r < vL.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append]
        simp only [hrL, ↓reduceIte, ← List.getD_eq_getElem?_getD, hvLr]
      have hrD : r < D.length := by simp [D]; omega
      have hD_take : D.take r = crsL.take r :=
        List.take_append_of_le_length (by omega)
      have hv_take : v.take r = vL.take r :=
        List.take_append_of_le_length (by omega)
      refine ⟨hv_set, ?_⟩
      rw [hv_set, h_eta_step D v r hv_len hrD hvr, h_koszul_eq]
      change (cupkEtaSign D v * eps (cupkNegBefore D r)) *
        eps (((vL.take r).filter (fun b => b)).length +
          ((crsL.take r).filter (fun c => !crossingIsPos c)).length) = _
      unfold cupkNegBefore
      rw [hD_take, hv_take, h_eps_add]
      have hsq := h_eps_sq (((crsL.take r).filter (fun c => !crossingIsPos c)).length)
      calc
        cupkEtaSign D v * eps (((crsL.take r).filter (fun c => !crossingIsPos c)).length) *
            (eps (((vL.take r).filter (fun b => b)).length) *
              eps (((crsL.take r).filter (fun c => !crossingIsPos c)).length))
          = cupkEtaSign D v * eps (((vL.take r).filter (fun b => b)).length) *
              (eps (((crsL.take r).filter (fun c => !crossingIsPos c)).length) *
                eps (((crsL.take r).filter (fun c => !crossingIsPos c)).length)) := by ring
        _ = cupkEtaSign D v * eps (((vL.take r).filter (fun b => b)).length) := by
              rw [hsq, mul_one]
    · intro rR hrR hvRr
      have hv_set : vL ++ (vR.set rR true) = v.set (nL + rR) true := by
        dsimp only [v]
        rw [List.set_append_right (nL + rR) true (by omega)]
        have hsub : nL + rR - vL.length = rR := by omega
        rw [hsub]
      have hvr : v.getD (nL + rR) false = false := by
        dsimp only [v]
        have hnrL : ¬ nL + rR < vL.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append]
        simp only [hnrL, ↓reduceIte]
        have hsub : nL + rR - vL.length = rR := by omega
        rw [hsub, ← List.getD_eq_getElem?_getD, hvRr]
      have hrD : nL + rR < D.length := by simp [D]; omega
      have hD_take : D.take (nL + rR) = crsL ++ crsR.take rR := by
        dsimp only [D]
        rw [List.take_append, List.take_of_length_le (by omega)]
        have hsub : nL + rR - crsL.length = rR := by omega
        rw [hsub]
      have hv_take : v.take (nL + rR) = vL ++ vR.take rR := by
        dsimp only [v]
        rw [List.take_append, List.take_of_length_le (by omega)]
        have hsub : nL + rR - vL.length = rR := by omega
        rw [hsub]
      let onesL := (vL.filter (fun b => b)).length
      let negL := numNegCrossings crsL
      let onesR := ((vR.take rR).filter (fun b => b)).length
      let negR := ((crsR.take rR).filter (fun c => !crossingIsPos c)).length
      have h_even_a :
          (if khIntEven (leeHomGrading crsL vL) then (1 : ℚ) else -1) = eps (onesL + negL) := by
        dsimp only [eps]
        cases hkh : khIntEven (leeHomGrading crsL vL)
        · have hne : ¬ Even (leeHomGrading crsL vL) := fun hev => by
            rw [(hIntEven _).mpr hev] at hkh; cases hkh
          rw [Int.even_iff] at hne
          unfold leeHomGrading at hne
          have hmod : (onesL + negL) % 2 = 1 := by
            dsimp only [onesL, negL]
            omega
          simp only [Bool.false_eq_true, ↓reduceIte, hmod]
          norm_num
        · have hev : Even (leeHomGrading crsL vL) := (hIntEven _).mp hkh
          rw [Int.even_iff] at hev
          unfold leeHomGrading at hev
          have hmod : (onesL + negL) % 2 = 0 := by
            dsimp only [onesL, negL]
            omega
          simp only [↓reduceIte, hmod]
          norm_num
      have h_negD : cupkNegBefore D (nL + rR) = negL + negR := by
        unfold cupkNegBefore
        rw [hD_take, List.filter_append, List.length_append]
        rfl
      have h_onesD : ((v.take (nL + rR)).filter (fun b => b)).length = onesL + onesR := by
        rw [hv_take, List.filter_append, List.length_append]
      refine ⟨hv_set, ?_⟩
      rw [hv_set, h_eta_step D v (nL + rR) hv_len hrD hvr, h_even_a, h_koszul_eq,
          h_negD, h_onesD]
      change (cupkEtaSign D v * eps (negL + negR)) * eps (onesL + negL) *
        eps (onesR + negR) = cupkEtaSign D v * eps (onesL + onesR)
      rw [h_eps_add negL negR, h_eps_add onesL negL, h_eps_add onesR negR, h_eps_add onesL onesR]
      have hsq1 := h_eps_sq negL
      have hsq2 := h_eps_sq negR
      calc
        cupkEtaSign D v * (eps negL * eps negR) * (eps onesL * eps negL) *
            (eps onesR * eps negR)
          = cupkEtaSign D v * (eps onesL * eps onesR) *
              (eps negL * eps negL) * (eps negR * eps negR) := by ring
        _ = cupkEtaSign D v * (eps onesL * eps onesR) := by rw [hsq1, hsq2, mul_one, mul_one]

  have h_testBit_eq : ∀ m i : ℕ, khTestBit m i = m.testBit i := by
    intro m i
    unfold khTestBit Nat.testBit
    rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
    have hlt : (m >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : (m >>> i) % 2 = 0 ∨ (m >>> i) % 2 = 1) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl

  have h_bits_ext : ∀ (c b0 b1 : ℕ),
      b0 < (1 <<< c) → b1 < (1 <<< c) →
      (b0 = b1 ↔ ∀ i < c, khTestBit b0 i = khTestBit b1 i) := by
    intro c b0 b1 hb0 hb1
    rw [Nat.shiftLeft_eq, one_mul] at hb0 hb1
    constructor
    · rintro rfl _ _; rfl
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < c
      · rw [← h_testBit_eq, ← h_testBit_eq]
        exact h i hi
      · have hle : 2 ^ c ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb0 hle),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 hle)]

  have h_list_eq_of_getD : ∀ (l₁ l₂ : List Bool) (N : ℕ),
      l₁.length = N → l₂.length = N →
      (∀ i < N, l₁.getD i false = l₂.getD i false) → l₁ = l₂ := by
    intro l₁ l₂ N h₁ h₂ hpt
    apply List.ext_getElem (h₁.trans h₂.symm)
    intro i hi₁ hi₂
    have hiN : i < N := h₁ ▸ hi₁
    have hgi := hpt i hiN
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂] at hgi
    exact hgi

  have h_setLbl_len : ∀ (k : ℕ) (C : List ℕ) (b : Bool) (f : List Bool),
      (setCircleLabelFlat k C b f).length = 4 * k := by
    intro k C b f
    simp [setCircleLabelFlat]

  have h_setLbl_getD : ∀ (k : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ),
      p < 4 * k →
      (setCircleLabelFlat k C b f).getD p false =
        if C.contains p then b else f.getD p false := by
    intro k C b f p hp
    unfold setCircleLabelFlat
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    rfl

  have h_setLbl_true : ∀ (k : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ),
      p < 4 * k → C.contains p = true →
      (setCircleLabelFlat k C b f).getD p false = b := by
    intro k C b f p hp hc
    rw [h_setLbl_getD k C b f p hp, hc]
    rfl

  have h_setLbl_false : ∀ (k : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ),
      p < 4 * k → C.contains p = false →
      (setCircleLabelFlat k C b f).getD p false = f.getD p false := by
    intro k C b f p hp hc
    rw [h_setLbl_getD k C b f p hp, hc]
    rfl

  have h_setLbl_comm : ∀ (k : ℕ) (C₁ C₂ : List ℕ) (b₁ b₂ : Bool) (f : List Bool),
      (∀ x ∈ C₁, x ∉ C₂) →
      setCircleLabelFlat k C₁ b₁ (setCircleLabelFlat k C₂ b₂ f) =
        setCircleLabelFlat k C₂ b₂ (setCircleLabelFlat k C₁ b₁ f) := by
    intro k C₁ C₂ b₁ b₂ f hdisj
    apply h_list_eq_of_getD _ _ (4 * k) (h_setLbl_len ..) (h_setLbl_len ..)
    intro p hp
    rw [h_setLbl_getD _ _ _ _ _ hp, h_setLbl_getD _ _ _ _ _ hp,
        h_setLbl_getD _ _ _ _ _ hp, h_setLbl_getD _ _ _ _ _ hp]
    cases hc1 : C₁.contains p
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · have hnc2 : C₂.contains p = false := by
        cases hc2 : C₂.contains p
        · rfl
        · exfalso
          exact hdisj p (List.contains_iff_mem.mp hc1) (List.contains_iff_mem.mp hc2)
      simp only [hnc2, Bool.false_eq_true, ↓reduceIte]

  have h_cpm_zero : ∀ (B : List ℕ) (M0 M1 MFix : KhMatching) (b0 b1 : ℕ),
      closedPairMap B M0 M1 MFix (fun _ => 0) b0 b1 = 0 := by
    intro B M0 M1 MFix b0 b1
    unfold closedPairMap
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    simp

  have h_cpm_smul : ∀ (B : List ℕ) (M0 M1 MFix : KhMatching) (s : ℚ) (f : ℕ → ℚ) (b0 b1 : ℕ),
      closedPairMap B M0 M1 MFix (fun m => s * f m) b0 b1 =
        s * closedPairMap B M0 M1 MFix f b0 b1 := by
    intro B M0 M1 MFix s f b0 b1
    unfold closedPairMap
    simp only [mul_assoc, List.sum_map_mul_left]

  have h_cpm_add : ∀ (B : List ℕ) (M0 M1 MFix : KhMatching) (f g : ℕ → ℚ) (b0 b1 : ℕ),
      closedPairMap B M0 M1 MFix (fun m => f m + g m) b0 b1 =
        closedPairMap B M0 M1 MFix f b0 b1 + closedPairMap B M0 M1 MFix g b0 b1 := by
    intro B M0 M1 MFix f g b0 b1
    unfold closedPairMap
    simp only [add_mul, List.sum_map_add]

  have h_sub_props : ∀ (crs : PlanarDiagram) (col : ℕ → Bool)
      (objOf : ℤ → ℕ → List Bool × List Bool) (idxOf : List Bool × List Bool → ℕ)
      (B : List ℕ),
      CupkUnreducedData crs col objOf idxOf →
      subFrontier crs = B →
      ∀ v : List Bool, v.length = crs.length →
        let m := crs.length
        (∀ p < 4 * m, cpucIsOpenOrbit crs v p = false ↔
          ∀ x ∈ circleOfFlat crs v p, sigmaArcFlat crs x ≠ x) ∧
        (∀ p < 4 * m, ∀ x ∈ circleOfFlat crs v p, x < 4 * m) ∧
        (∀ p < 4 * m, ∀ q < 4 * m, q ∈ circleOfFlat crs v p ↔ p ∈ circleOfFlat crs v q) ∧
        (∀ p < 4 * m, ∀ q ∈ circleOfFlat crs v p,
          (∀ x : ℕ, x ∈ circleOfFlat crs v q ↔ x ∈ circleOfFlat crs v p) ∧
          cpucIsOpenOrbit crs v q = cpucIsOpenOrbit crs v p) ∧
        (∀ a ∈ B,
          cpucSubPortOfArc crs a < 4 * m ∧
          (diagramAllArcsFlat crs).getD (cpucSubPortOfArc crs a) 0 = a ∧
          sigmaArcFlat crs (cpucSubPortOfArc crs a) = cpucSubPortOfArc crs a ∧
          cpucIsOpenOrbit crs v (cpucSubPortOfArc crs a) = true) ∧
        (∀ f : List Bool, IsCpucSubLabeling crs v f → ∀ p < 4 * m,
          (∀ x ∈ circleOfFlat crs v p, f.getD x false = f.getD p false) ∧
          (cpucIsOpenOrbit crs v p = true → f.getD p false = false)) ∧
        (∀ a ∈ B, ∀ b ∈ B, b ≠ a →
          cpucSubPortOfArc crs b ∈ circleOfFlat crs v (cpucSubPortOfArc crs a) →
          khPartner (cpucSubMatching crs v) a = b) := by
    intro crs col objOf idxOf B hData hFr v hv m
    obtain ⟨_, _, _, hSig, hPort, hOrbAll, _, _, _, _, _⟩ := hData
    obtain ⟨hOrb, hSymm, hTrans, _, _, _, _, _, hPartSpec, hBdryArc⟩ := hOrbAll v hv
    have h_open_f : ∀ p, cpucIsOpenOrbit crs v p = false ↔
        ∀ x ∈ circleOfFlat crs v p, sigmaArcFlat crs x ≠ x := by
      intro p
      unfold cpucIsOpenOrbit
      rw [Bool.not_eq_false', List.all_eq_true]
      constructor
      · intro hall x hx heq
        have h1 := hall x hx
        rw [heq] at h1
        simp at h1
      · intro hall x hx
        have hne := hall x hx
        cases hbeq : Nat.beq (sigmaArcFlat crs x) x
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbeq) hne
    have h_lt : ∀ p < 4 * m, ∀ x ∈ circleOfFlat crs v p, x < 4 * m :=
      fun p hp x hx => ((hOrb p hp).2.2.2.2.2.1 x hx).1
    have h_symm_mem : ∀ p < 4 * m, ∀ q < 4 * m,
        q ∈ circleOfFlat crs v p ↔ p ∈ circleOfFlat crs v q := by
      intro p hp q hq
      rw [← List.contains_iff_mem, ← List.contains_iff_mem]
      change sameCircleFlat crs v p q = true ↔ sameCircleFlat crs v q p = true
      rw [hSymm p q hp hq]
    have h_eq_orb : ∀ p < 4 * m, ∀ q ∈ circleOfFlat crs v p,
        (∀ x : ℕ, x ∈ circleOfFlat crs v q ↔ x ∈ circleOfFlat crs v p) ∧
        cpucIsOpenOrbit crs v q = cpucIsOpenOrbit crs v p := by
      intro p hp q hqp
      have hq_lt : q < 4 * m := h_lt p hp q hqp
      have h_iff : ∀ x : ℕ, x ∈ circleOfFlat crs v q ↔ x ∈ circleOfFlat crs v p := by
        intro x
        constructor
        · intro hxq
          have hpq : sameCircleFlat crs v p q = true := List.contains_iff_mem.mpr hqp
          have hqx : sameCircleFlat crs v q x = true := List.contains_iff_mem.mpr hxq
          exact List.contains_iff_mem.mp (hTrans p q x hp hpq hqx)
        · intro hxp
          have hqp' : sameCircleFlat crs v q p = true :=
            List.contains_iff_mem.mpr ((h_symm_mem p hp q hq_lt).mp hqp)
          have hpx : sameCircleFlat crs v p x = true := List.contains_iff_mem.mpr hxp
          exact List.contains_iff_mem.mp (hTrans q p x hq_lt hqp' hpx)
      refine ⟨h_iff, ?_⟩
      cases hop : cpucIsOpenOrbit crs v p
      · rw [h_open_f] at hop ⊢
        exact fun x hx => hop x ((h_iff x).mp hx)
      · by_contra hnq
        have hqf : cpucIsOpenOrbit crs v q = false := by
          cases hq_b : cpucIsOpenOrbit crs v q
          · rfl
          · exact absurd hq_b hnq
        have hpf : cpucIsOpenOrbit crs v p = false :=
          (h_open_f p).mpr (fun x hx => (h_open_f q).mp hqf x ((h_iff x).mpr hx))
        rw [hpf] at hop
        cases hop
    have h_bdry : ∀ a ∈ B,
        cpucSubPortOfArc crs a < 4 * m ∧
        (diagramAllArcsFlat crs).getD (cpucSubPortOfArc crs a) 0 = a ∧
        sigmaArcFlat crs (cpucSubPortOfArc crs a) = cpucSubPortOfArc crs a ∧
        cpucIsOpenOrbit crs v (cpucSubPortOfArc crs a) = true := by
      intro a ha
      have ha' : a ∈ subFrontier crs := hFr.symm ▸ ha
      obtain ⟨hpa_lt, hpa_lbl, _⟩ := hPort a ha'
      have hpa_fix : sigmaArcFlat crs (cpucSubPortOfArc crs a) = cpucSubPortOfArc crs a :=
        (hSig _ hpa_lt).2.2.2.1.mpr (by rw [hpa_lbl]; exact ha')
      have hpa_op : cpucIsOpenOrbit crs v (cpucSubPortOfArc crs a) = true := by
        cases hb : cpucIsOpenOrbit crs v (cpucSubPortOfArc crs a)
        · exfalso
          exact (h_open_f _).mp hb _ (hOrb _ hpa_lt).2.2.2.2.1 hpa_fix
        · rfl
      exact ⟨hpa_lt, hpa_lbl, hpa_fix, hpa_op⟩
    have h_lbl : ∀ f : List Bool, IsCpucSubLabeling crs v f → ∀ p < 4 * m,
        (∀ x ∈ circleOfFlat crs v p, f.getD x false = f.getD p false) ∧
        (cpucIsOpenOrbit crs v p = true → f.getD p false = false) := by
      intro f ⟨_, _, hf_inv, hf_bdry⟩ p hp
      have h_const : ∀ x ∈ circleOfFlat crs v p,
          x < 4 * m ∧ f.getD x false = f.getD p false := by
        apply (hOrb p hp).2.2.2.2.2.2 {z : ℕ | z < 4 * m ∧ f.getD z false = f.getD p false}
        · exact ⟨hp, rfl⟩
        · intro z ⟨hz_lt, hz_eq⟩ _
          exact ⟨⟨(hSig z hz_lt).1, (hf_inv z hz_lt).1.trans hz_eq⟩,
                 ⟨(hOrb z hz_lt).1, (hf_inv z hz_lt).2.trans hz_eq⟩⟩
      refine ⟨fun x hx => (h_const x hx).2, fun hop => ?_⟩
      obtain ⟨ha_in, hpa_mem⟩ := hBdryArc p hp hop
      have haB : cpucOrbitBdryArc crs v p ∈ B := hFr ▸ ha_in
      obtain ⟨hpa_lt, _, hpa_fix, _⟩ := h_bdry _ haB
      rw [← (h_const _ hpa_mem).2]
      exact hf_bdry _ hpa_lt hpa_fix
    have h_puniq : ∀ a ∈ B, ∀ b ∈ B, b ≠ a →
        cpucSubPortOfArc crs b ∈ circleOfFlat crs v (cpucSubPortOfArc crs a) →
        khPartner (cpucSubMatching crs v) a = b := by
      intro a ha b hb hne hpb_in
      have ha' : a ∈ subFrontier crs := hFr.symm ▸ ha
      obtain ⟨hb_part_in, _, _, _, hfix_iff⟩ := hPartSpec a ha'
      obtain ⟨_, hpa_lbl, _, _⟩ := h_bdry a ha
      obtain ⟨_, hpb_lbl, hpb_fix, _⟩ := h_bdry b hb
      obtain ⟨_, hpart_lbl, _, _⟩ := h_bdry _ (hFr ▸ hb_part_in)
      rcases (hfix_iff _ hpb_in).mp hpb_fix with heq_a | heq_p
      · exfalso
        have : b = a := by rw [← hpb_lbl, heq_a, hpa_lbl]
        exact hne this
      · rw [← hpart_lbl, ← heq_p, hpb_lbl]
    exact ⟨fun p _ => h_open_f p, h_lt, h_symm_mem, h_eq_orb, h_bdry, h_lbl, h_puniq⟩

  let SideCtx (D : PlanarDiagram) (B : List ℕ) (colL : ℕ → Bool)
      (crsA : PlanarDiagram) (colA : ℕ → Bool)
      (objOfA : ℤ → ℕ → List Bool × List Bool) (idxOfA : List Bool × List Bool → ℕ)
      (crsP : PlanarDiagram) (colP : ℕ → Bool)
      (objOfP : ℤ → ℕ → List Bool × List Bool) (idxOfP : List Bool × List Bool → ℕ)
      (ιA ιP rOf : ℕ → ℕ)
      (V : List Bool → List Bool → List Bool) : Prop :=
    let n := D.length
    let mA := crsA.length
    let mP := crsP.length
    DiagramCircleSpec D ∧
    (∀ (v : List Bool) (r : ℕ), v.length = n → r < n → v.getD r false = false →
      BinaryCircleSurgery D D v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1)) ∧
    CupkUnreducedData crsA colA objOfA idxOfA ∧
    CupkUnreducedData crsP colP objOfP idxOfP ∧
    CupkMatchingCycleAndBlockSpec B colL ∧
    subFrontier crsA = B ∧
    subFrontier crsP = B ∧
    (∀ vA : List Bool, vA.length = mA → IsBipartiteMatching B colL (cpucSubMatching crsA vA)) ∧
    (∀ vP : List Bool, vP.length = mP → IsBipartiteMatching B colL (cpucSubMatching crsP vP)) ∧
    (∀ p < 4 * mA, ιA p < 4 * n) ∧
    (∀ p₁ < 4 * mA, ∀ p₂ < 4 * mA, ιA p₁ = ιA p₂ → p₁ = p₂) ∧
    (∀ q < 4 * mP, ιP q < 4 * n) ∧
    (∀ q₁ < 4 * mP, ∀ q₂ < 4 * mP, ιP q₁ = ιP q₂ → q₁ = q₂) ∧
    (∀ p < 4 * mA, ∀ q < 4 * mP, ιA p ≠ ιP q) ∧
    (∀ x < 4 * n, (∃ p < 4 * mA, x = ιA p) ∨ (∃ q < 4 * mP, x = ιP q)) ∧
    (∀ r < mA, rOf r < n ∧ ∀ j < 4, ιA (4 * r + j) = 4 * rOf r + j) ∧
    (∀ (vA vP : List Bool), vA.length = mA → vP.length = mP →
      (V vA vP).length = n ∧
      (∀ r < mA, (V vA vP).getD (rOf r) false = vA.getD r false ∧
        (V vA vP).set (rOf r) true = V (vA.set r true) vP) ∧
      (∀ (vA' vP' : List Bool), vA'.length = mA → vP'.length = mP →
        V vA' vP' = V vA vP → vA' = vA ∧ vP' = vP) ∧
      let v := V vA vP
      let cycs := khCyclesOfMatchings (cpucSubMatching crsA vA) (cpucSubMatching crsP vP)
      (∀ p < 4 * mA,
        (cpucIsOpenOrbit crsA vA p = false →
          ∀ x : ℕ, x ∈ circleOfFlat D v (ιA p) ↔ ∃ y ∈ circleOfFlat crsA vA p, x = ιA y) ∧
        (cpucIsOpenOrbit crsA vA p = true →
          ∀ a ∈ B, cpucSubPortOfArc crsA a ∈ circleOfFlat crsA vA p →
            let k := khCycleIdxOfPt cycs a
            ∀ x : ℕ, x ∈ circleOfFlat D v (ιA p) ↔
              ∃ b ∈ cycs.getD k [],
                (∃ y ∈ circleOfFlat crsA vA (cpucSubPortOfArc crsA b), x = ιA y) ∨
                (∃ z ∈ circleOfFlat crsP vP (cpucSubPortOfArc crsP b), x = ιP z))) ∧
      (∀ q < 4 * mP,
        (cpucIsOpenOrbit crsP vP q = false →
          ∀ x : ℕ, x ∈ circleOfFlat D v (ιP q) ↔ ∃ z ∈ circleOfFlat crsP vP q, x = ιP z) ∧
        (cpucIsOpenOrbit crsP vP q = true →
          ∀ a ∈ B, cpucSubPortOfArc crsP a ∈ circleOfFlat crsP vP q →
            let k := khCycleIdxOfPt cycs a
            ∀ x : ℕ, x ∈ circleOfFlat D v (ιP q) ↔
              ∃ b ∈ cycs.getD k [],
                (∃ y ∈ circleOfFlat crsA vA (cpucSubPortOfArc crsA b), x = ιA y) ∨
                (∃ z ∈ circleOfFlat crsP vP (cpucSubPortOfArc crsP b), x = ιP z))))

  let GluedLabeling (D crsA crsP : PlanarDiagram) (ιA ιP : ℕ → ℕ)
      (vA fA vP fP : List Bool) (bits : ℕ) (fD : List Bool) : Prop :=
    let cycs := khCyclesOfMatchings (cpucSubMatching crsA vA) (cpucSubMatching crsP vP)
    fD.length = 4 * D.length ∧
    IsCpucSubLabeling crsA vA fA ∧
    IsCpucSubLabeling crsP vP fP ∧
    bits < (1 <<< cycs.length) ∧
    (∀ p < 4 * crsA.length, fD.getD (ιA p) false =
      if cpucIsOpenOrbit crsA vA p then
        khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsA vA p))
      else fA.getD p false) ∧
    (∀ q < 4 * crsP.length, fD.getD (ιP q) false =
      if cpucIsOpenOrbit crsP vP q then
        khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsP vP q))
      else fP.getD q false)

  have h_glued_toolkit : ∀ (D : PlanarDiagram) (B : List ℕ) (colL : ℕ → Bool)
      (crsA : PlanarDiagram) (colA : ℕ → Bool)
      (objOfA : ℤ → ℕ → List Bool × List Bool) (idxOfA : List Bool × List Bool → ℕ)
      (crsP : PlanarDiagram) (colP : ℕ → Bool)
      (objOfP : ℤ → ℕ → List Bool × List Bool) (idxOfP : List Bool × List Bool → ℕ)
      (ιA ιP rOf : ℕ → ℕ) (V : List Bool → List Bool → List Bool),
      SideCtx D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V →
      ∀ (wA wP : List Bool), wA.length = crsA.length → wP.length = crsP.length →
        let mA := crsA.length
        let mP := crsP.length
        let w := V wA wP
        let MA := cpucSubMatching crsA wA
        let MP := cpucSubMatching crsP wP
        let cycs := khCyclesOfMatchings MA MP
        (∀ (M' : KhMatching), IsBipartiteMatching B colL M' →
          ∀ p < 4 * mA, cpucIsOpenOrbit crsA wA p = true →
          ∀ a ∈ B, cpucSubPortOfArc crsA a ∈ circleOfFlat crsA wA p →
            khCycleIdxOfPt (khCyclesOfMatchings MA M') (cpucOrbitBdryArc crsA wA p) =
              khCycleIdxOfPt (khCyclesOfMatchings MA M') a) ∧
        (∀ k < cycs.length,
          let hk := (cycs.getD k []).headD 0
          let pk := cpucSubPortOfArc crsA hk
          hk ∈ B ∧ khCycleIdxOfPt cycs hk = k ∧
          pk < 4 * mA ∧ cpucIsOpenOrbit crsA wA pk = true ∧
          khCycleIdxOfPt cycs (cpucOrbitBdryArc crsA wA pk) = k) ∧
        (∀ p_cl < 4 * mA, cpucIsOpenOrbit crsA wA p_cl = false →
          (∀ p < 4 * mA,
            (circleOfFlat D w (ιA p_cl)).contains (ιA p) =
              (circleOfFlat crsA wA p_cl).contains p) ∧
          (∀ q < 4 * mP,
            (circleOfFlat D w (ιA p_cl)).contains (ιP q) = false)) ∧
        (∀ p_op < 4 * mA, cpucIsOpenOrbit crsA wA p_op = true →
          ∀ a0 ∈ B, cpucSubPortOfArc crsA a0 ∈ circleOfFlat crsA wA p_op →
            let k0 := khCycleIdxOfPt cycs a0
            k0 < cycs.length ∧
            (∀ p < 4 * mA,
              (circleOfFlat D w (ιA p_op)).contains (ιA p) =
                (cpucIsOpenOrbit crsA wA p &&
                  decide (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsA wA p) = k0))) ∧
            (∀ q < 4 * mP,
              (circleOfFlat D w (ιA p_op)).contains (ιP q) =
                (cpucIsOpenOrbit crsP wP q &&
                  decide (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsP wP q) = k0)))) := by
    intro D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V hCtx
      wA wP hwA hwP mA mP w MA MP cycs
    obtain ⟨_, _, hDataA, hDataP, hMatch, hFrA, hFrP, hMatchA, hMatchP,
            _, hInjA, _, hInjP, hDisjAP, _, _, hV⟩ := hCtx
    obtain ⟨_, hCycSpec, _, _, _⟩ := hMatch
    have hMA : IsBipartiteMatching B colL MA := hMatchA wA hwA
    have hMP : IsBipartiteMatching B colL MP := hMatchP wP hwP
    obtain ⟨_, hLtA, hSymmA, hEqOrbA, hBdryA, _, _⟩ :=
      h_sub_props crsA colA objOfA idxOfA B hDataA hFrA wA hwA
    obtain ⟨_, hLtP, hSymmP, hEqOrbP, hBdryP, _, _⟩ :=
      h_sub_props crsP colP objOfP idxOfP B hDataP hFrP wP hwP
    obtain ⟨_, _, _, _, _, hOrbAllA, _, _, _, _, _⟩ := hDataA
    obtain ⟨_, _, _, _, _, hOrbAllP, _, _, _, _, _⟩ := hDataP
    obtain ⟨_, _, _, _, _, _, _, _, hPartSpecA, hBdryArcA⟩ := hOrbAllA wA hwA
    obtain ⟨_, _, _, _, _, _, _, _, hPartSpecP, hBdryArcP⟩ := hOrbAllP wP hwP

    have h_open_cyc : ∀ (M' : KhMatching), IsBipartiteMatching B colL M' →
        ∀ p < 4 * mA, cpucIsOpenOrbit crsA wA p = true →
        ∀ a ∈ B, cpucSubPortOfArc crsA a ∈ circleOfFlat crsA wA p →
          khCycleIdxOfPt (khCyclesOfMatchings MA M') (cpucOrbitBdryArc crsA wA p) =
            khCycleIdxOfPt (khCyclesOfMatchings MA M') a := by
      intro M' hM' p hp hop a ha hpa_in
      obtain ⟨ha_bd_fr, hpa_bd_in⟩ := hBdryArcA p hp hop
      have ha_bd_B : cpucOrbitBdryArc crsA wA p ∈ B := hFrA ▸ ha_bd_fr
      obtain ⟨_, hpa_lbl, _, _⟩ := hBdryA a ha
      obtain ⟨_, hpa_bd_lbl, hpa_bd_fix, _⟩ := hBdryA _ ha_bd_B
      obtain ⟨hpart_fr, _, _, _, hfix_iff⟩ := hPartSpecA a (hFrA.symm ▸ ha)
      obtain ⟨_, hpart_lbl, _, _⟩ := hBdryA _ (hFrA ▸ hpart_fr)
      have hpa_bd_in_a : cpucSubPortOfArc crsA (cpucOrbitBdryArc crsA wA p) ∈
          circleOfFlat crsA wA (cpucSubPortOfArc crsA a) :=
        ((hEqOrbA p hp _ hpa_in).1 _).mpr hpa_bd_in
      have hor : cpucOrbitBdryArc crsA wA p = a ∨
          cpucOrbitBdryArc crsA wA p = khPartner MA a := by
        rcases (hfix_iff _ hpa_bd_in_a).mp hpa_bd_fix with h1 | h2
        · left; rw [← hpa_bd_lbl, h1, hpa_lbl]
        · right; rw [← hpa_bd_lbl, h2, hpart_lbl]
      rw [(hCycSpec MA M' hMA hM').2.2 _ ha_bd_B a ha]
      rcases hor with rfl | heq
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl heq.symm))

    obtain ⟨hCycsK, hCycsPt, hCycsEqv⟩ := hCycSpec MA MP hMA hMP

    have h_witness : ∀ k < cycs.length,
        let hk := (cycs.getD k []).headD 0
        let pk := cpucSubPortOfArc crsA hk
        hk ∈ B ∧ khCycleIdxOfPt cycs hk = k ∧
        pk < 4 * mA ∧ cpucIsOpenOrbit crsA wA pk = true ∧
        khCycleIdxOfPt cycs (cpucOrbitBdryArc crsA wA pk) = k := by
      intro k hk_lt hk pk
      obtain ⟨hlen1, _, hmemB⟩ := hCycsK k hk_lt
      have hhk_mem : hk ∈ cycs.getD k [] := by
        dsimp only [hk]
        cases hL : cycs.getD k [] with
        | nil => rw [hL] at hlen1; simp at hlen1
        | cons x xs => exact List.mem_cons_self
      have hhk_B : hk ∈ B := hmemB hk hhk_mem
      have hhk_idx : khCycleIdxOfPt cycs hk = k :=
        ((hCycsPt hk hhk_B).2.2 k hk_lt).mp hhk_mem |>.symm
      obtain ⟨hpk_lt, _, _, hpk_op⟩ := hBdryA hk hhk_B
      have hpk_self : pk ∈ circleOfFlat crsA wA pk :=
        ((hOrbAllA wA hwA).1 pk hpk_lt).2.2.2.2.1
      have hpk_cyc : khCycleIdxOfPt cycs (cpucOrbitBdryArc crsA wA pk) = k := by
        rw [h_open_cyc MP hMP pk hpk_lt hpk_op hk hhk_B hpk_self, hhk_idx]
      exact ⟨hhk_B, hhk_idx, hpk_lt, hpk_op, hpk_cyc⟩

    obtain ⟨_, _, _, hVOrbA, hVOrbP⟩ := hV wA wP hwA hwP

    have h_cl_mem : ∀ p_cl < 4 * mA, cpucIsOpenOrbit crsA wA p_cl = false →
        (∀ p < 4 * mA,
          (circleOfFlat D w (ιA p_cl)).contains (ιA p) =
            (circleOfFlat crsA wA p_cl).contains p) ∧
        (∀ q < 4 * mP,
          (circleOfFlat D w (ιA p_cl)).contains (ιP q) = false) := by
      intro p_cl hp_cl hcl
      have horb := (hVOrbA p_cl hp_cl).1 hcl
      refine ⟨fun p hp => ?_, fun q hq => ?_⟩
      · apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, List.contains_iff_mem, horb]
        constructor
        · rintro ⟨y, hy, heq⟩
          have hy_lt : y < 4 * mA := hLtA p_cl hp_cl y hy
          rw [hInjA p hp y hy_lt heq]
          exact hy
        · exact fun hp_in => ⟨p, hp_in, rfl⟩
      · cases hc : (circleOfFlat D w (ιA p_cl)).contains (ιP q)
        · rfl
        · exfalso
          obtain ⟨y, hy, heq⟩ := (horb (ιP q)).mp (List.contains_iff_mem.mp hc)
          exact hDisjAP y (hLtA p_cl hp_cl y hy) q hq heq.symm

    have h_op_mem : ∀ p_op < 4 * mA, cpucIsOpenOrbit crsA wA p_op = true →
        ∀ a0 ∈ B, cpucSubPortOfArc crsA a0 ∈ circleOfFlat crsA wA p_op →
          let k0 := khCycleIdxOfPt cycs a0
          k0 < cycs.length ∧
          (∀ p < 4 * mA,
            (circleOfFlat D w (ιA p_op)).contains (ιA p) =
              (cpucIsOpenOrbit crsA wA p &&
                decide (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsA wA p) = k0))) ∧
          (∀ q < 4 * mP,
            (circleOfFlat D w (ιA p_op)).contains (ιP q) =
              (cpucIsOpenOrbit crsP wP q &&
                decide (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsP wP q) = k0))) := by
      intro p_op hp_op hop a0 ha0 hpa0 k0
      have hk0_lt : k0 < cycs.length := (hCycsPt a0 ha0).1
      have horb := (hVOrbA p_op hp_op).2 hop a0 ha0 hpa0
      refine ⟨hk0_lt, fun p hp => ?_, fun q hq => ?_⟩
      · apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, horb, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨b, hb_mem, ⟨y, hy, heq⟩ | ⟨z, hz, heq⟩⟩
          · have hb_B : b ∈ B := (hCycsK k0 hk0_lt).2.2 b hb_mem
            have hb_idx : khCycleIdxOfPt cycs b = k0 :=
              ((hCycsPt b hb_B).2.2 k0 hk0_lt).mp hb_mem |>.symm
            obtain ⟨hpb_lt, _, _, hpb_op⟩ := hBdryA b hb_B
            have hy_lt : y < 4 * mA := hLtA _ hpb_lt y hy
            have hpy : p = y := hInjA p hp y hy_lt heq
            subst hpy
            have hp_op_true : cpucIsOpenOrbit crsA wA p = true :=
              (hEqOrbA _ hpb_lt p hy).2.trans hpb_op
            have hpb_in_p : cpucSubPortOfArc crsA b ∈ circleOfFlat crsA wA p :=
              (hSymmA _ hpb_lt p hp).mp hy
            refine ⟨hp_op_true, ?_⟩
            rw [h_open_cyc MP hMP p hp hp_op_true b hb_B hpb_in_p, hb_idx]
          · exfalso
            obtain ⟨hpb_lt, _, _, _⟩ := hBdryP b ((hCycsK k0 hk0_lt).2.2 b hb_mem)
            exact hDisjAP p hp z (hLtP _ hpb_lt z hz) heq
        · rintro ⟨hp_op_true, hidx_eq⟩
          obtain ⟨ha_p_fr, hpa_p_in⟩ := hBdryArcA p hp hp_op_true
          have ha_p_B : cpucOrbitBdryArc crsA wA p ∈ B := hFrA ▸ ha_p_fr
          obtain ⟨hpa_p_lt, _, _, _⟩ := hBdryA _ ha_p_B
          have ha_p_mem : cpucOrbitBdryArc crsA wA p ∈ cycs.getD k0 [] := by
            rw [← hidx_eq]
            exact (hCycsPt _ ha_p_B).2.1
          exact ⟨cpucOrbitBdryArc crsA wA p, ha_p_mem,
            Or.inl ⟨p, (hSymmA p hp _ hpa_p_lt).mp hpa_p_in, rfl⟩⟩
      · apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, horb, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨b, hb_mem, ⟨y, hy, heq⟩ | ⟨z, hz, heq⟩⟩
          · exfalso
            obtain ⟨hpb_lt, _, _, _⟩ := hBdryA b ((hCycsK k0 hk0_lt).2.2 b hb_mem)
            exact hDisjAP y (hLtA _ hpb_lt y hy) q hq heq.symm
          · have hb_B : b ∈ B := (hCycsK k0 hk0_lt).2.2 b hb_mem
            have hb_idx : khCycleIdxOfPt cycs b = k0 :=
              ((hCycsPt b hb_B).2.2 k0 hk0_lt).mp hb_mem |>.symm
            obtain ⟨hpb_lt, hpb_lbl, _, hpb_op⟩ := hBdryP b hb_B
            have hz_lt : z < 4 * mP := hLtP _ hpb_lt z hz
            have hqz : q = z := hInjP q hq z hz_lt heq
            subst hqz
            have hq_op_true : cpucIsOpenOrbit crsP wP q = true :=
              (hEqOrbP _ hpb_lt q hz).2.trans hpb_op
            obtain ⟨ha_q_fr, hpa_q_in⟩ := hBdryArcP q hq hq_op_true
            have ha_q_B : cpucOrbitBdryArc crsP wP q ∈ B := hFrP ▸ ha_q_fr
            obtain ⟨_, ha_q_lbl, ha_q_fix, _⟩ := hBdryP _ ha_q_B
            obtain ⟨hpart_fr, _, _, _, hfix_iff⟩ := hPartSpecP b (hFrP.symm ▸ hb_B)
            obtain ⟨_, hpart_lbl, _, _⟩ := hBdryP _ (hFrP ▸ hpart_fr)
            have hpa_q_in_b : cpucSubPortOfArc crsP (cpucOrbitBdryArc crsP wP q) ∈
                circleOfFlat crsP wP (cpucSubPortOfArc crsP b) :=
              ((hEqOrbP _ hpb_lt q hz).1 _).mp hpa_q_in
            have hor : cpucOrbitBdryArc crsP wP q = b ∨
                cpucOrbitBdryArc crsP wP q = khPartner MP b := by
              rcases (hfix_iff _ hpa_q_in_b).mp ha_q_fix with h1 | h2
              · left; rw [← ha_q_lbl, h1, hpb_lbl]
              · right; rw [← ha_q_lbl, h2, hpart_lbl]
            refine ⟨hq_op_true, ?_⟩
            rw [← hb_idx, hCycsEqv _ ha_q_B b hb_B]
            rcases hor with rfl | heq_p
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr heq_p.symm))
        · rintro ⟨hq_op_true, hidx_eq⟩
          obtain ⟨ha_q_fr, hpa_q_in⟩ := hBdryArcP q hq hq_op_true
          have ha_q_B : cpucOrbitBdryArc crsP wP q ∈ B := hFrP ▸ ha_q_fr
          obtain ⟨hpa_q_lt, _, _, _⟩ := hBdryP _ ha_q_B
          have ha_q_mem : cpucOrbitBdryArc crsP wP q ∈ cycs.getD k0 [] := by
            rw [← hidx_eq]
            exact (hCycsPt _ ha_q_B).2.1
          exact ⟨cpucOrbitBdryArc crsP wP q, ha_q_mem,
            Or.inr ⟨q, (hSymmP q hq _ hpa_q_lt).mp hpa_q_in, rfl⟩⟩

    exact ⟨h_open_cyc, h_witness, h_cl_mem, h_op_mem⟩

  have h_s2 : ∀ (D : PlanarDiagram) (B : List ℕ) (colL : ℕ → Bool)
      (crsA : PlanarDiagram) (colA : ℕ → Bool)
      (objOfA : ℤ → ℕ → List Bool × List Bool) (idxOfA : List Bool × List Bool → ℕ)
      (crsP : PlanarDiagram) (colP : ℕ → Bool)
      (objOfP : ℤ → ℕ → List Bool × List Bool) (idxOfP : List Bool × List Bool → ℕ)
      (ιA ιP rOf : ℕ → ℕ) (V : List Bool → List Bool → List Bool),
      SideCtx D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V →
      (∀ (vA0 fA0 vP0 fP0 vA1 fA1 vP1 fP1 fSrc fTgt : List Bool) (b0 b1 r : ℕ),
        GluedLabeling D crsA crsP ιA ιP vA0 fA0 vP0 fP0 b0 fSrc →
        GluedLabeling D crsA crsP ιA ιP vA1 fA1 vP1 fP1 b1 fTgt →
        r < crsA.length →
        khEdgeCoeffInt D (V vA0 vP0, fSrc) (V vA1 vP1, fTgt) (rOf r) ≠ 0 →
        vA0.getD r false = false ∧ vA1 = vA0.set r true ∧ vP1 = vP0 ∧ fP1 = fP0) ∧
      (∀ (a : ℤ) (iA jA b0 b1 : ℕ) (MFix : KhMatching),
        let UA := khScanUnreduced crsA
        iA < (khGetObjs UA a).length →
        jA < (khGetObjs UA (a + 1)).length →
        let (vA0, fA0) := objOfA a iA
        let (vA1, fA1) := objOfA (a + 1) jA
        let M0 := cpucSubMatching crsA vA0
        let M1 := cpucSubMatching crsA vA1
        closedPairMap B M0 M1 MFix (tangleDiffEntry UA a iA jA) b0 b1 =
          ((List.range crsA.length).map (fun r =>
            closedPairMap B M0 M1 MFix
              (fun m => (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ)) b0 b1)).sum) := by
    intro D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V hCtx
    obtain ⟨hDC, _, hDataA, hDataP, _, _, hFrP, _, _,
            hLtIA, _, hLtIP, _, hDisjAP, _, hROf, hV⟩ := hCtx
    have hSymmD := hDC.2.2.2.2.2.2.1
    constructor
    · intro vA0 fA0 vP0 fP0 vA1 fA1 vP1 fP1 fSrc fTgt b0 b1 r hGl0 hGl1 hr hnz
      obtain ⟨_, hSubA0, hSubP0, _, _, hGlP0⟩ := hGl0
      obtain ⟨_, hSubA1, hSubP1, _, _, hGlP1⟩ := hGl1
      let v0 := V vA0 vP0
      let v1 := V vA1 vP1
      let rD := rOf r
      have hrD_lt : rD < D.length := (hROf r hr).1
      obtain ⟨_, hv0_r, _, _, _⟩ := hV vA0 vP0 hSubA0.1 hSubP0.1
      have h_edge_inv :
          v0.getD rD false = false ∧
          v1 = v0.set rD true ∧
          (∀ x < 4 * D.length,
            x ∉ circleOfFlat D (v0.set rD true) (4 * rD) →
            x ∉ circleOfFlat D (v0.set rD true) (4 * rD + 1) →
            fTgt.getD x false = fSrc.getD x false) := by
        change khEdgeCoeffInt D (v0, fSrc) (v1, fTgt) rD ≠ 0 at hnz
        unfold khEdgeCoeffInt at hnz
        dsimp only at hnz
        cases hvr : v0.getD rD false
        · simp only [hvr, Bool.false_eq_true, ↓reduceIte] at hnz
          refine ⟨rfl, ?_⟩
          cases hsc : !sameCircleFlat D v0 (4 * rD) (4 * rD + 2)
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hnz
            cases hb : fSrc.getD (4 * rD) false
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnz
              cases heq : ((v1, fTgt) ==
                  (v0.set rD true,
                    setCircleLabelFlat D.length (circleOfFlat D (v0.set rD true) (4 * rD)) false
                      (setCircleLabelFlat D.length (circleOfFlat D (v0.set rD true) (4 * rD + 1))
                        false fSrc)))
              · simp only [heq, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hnz
              · obtain ⟨hv1_eq, hf_eq⟩ := Prod.mk.inj (beq_iff_eq.mp heq)
                refine ⟨hv1_eq, fun x hx hn0 hn1 => ?_⟩
                have hc0 : (circleOfFlat D (v0.set rD true) (4 * rD)).contains x = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hn0)
                have hc1 : (circleOfFlat D (v0.set rD true) (4 * rD + 1)).contains x = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hn1)
                rw [hf_eq, h_setLbl_false _ _ _ _ _ hx hc0, h_setLbl_false _ _ _ _ _ hx hc1]
            · simp only [hb, ↓reduceIte] at hnz
              let fout1 := setCircleLabelFlat D.length (circleOfFlat D (v0.set rD true) (4 * rD)) true
                (setCircleLabelFlat D.length (circleOfFlat D (v0.set rD true) (4 * rD + 1)) false fSrc)
              let fout2 := setCircleLabelFlat D.length (circleOfFlat D (v0.set rD true) (4 * rD)) false
                (setCircleLabelFlat D.length (circleOfFlat D (v0.set rD true) (4 * rD + 1)) true fSrc)
              have hor : (v1, fTgt) = (v0.set rD true, fout1) ∨
                  (v1, fTgt) = (v0.set rD true, fout2) := by
                cases h1 : ((v1, fTgt) == (v0.set rD true, fout1)) <;>
                  cases h2 : ((v1, fTgt) == (v0.set rD true, fout2))
                · dsimp only [fout1, fout2] at h1 h2
                  rw [h1, h2] at hnz
                  simp at hnz
                · exact Or.inr (beq_iff_eq.mp h2)
                · exact Or.inl (beq_iff_eq.mp h1)
                · exact Or.inl (beq_iff_eq.mp h1)
              rcases hor with h_eq | h_eq
              · obtain ⟨hv1_eq, hf_eq⟩ := Prod.mk.inj h_eq
                refine ⟨hv1_eq, fun x hx hn0 hn1 => ?_⟩
                have hc0 : (circleOfFlat D (v0.set rD true) (4 * rD)).contains x = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hn0)
                have hc1 : (circleOfFlat D (v0.set rD true) (4 * rD + 1)).contains x = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hn1)
                rw [hf_eq, h_setLbl_false _ _ _ _ _ hx hc0, h_setLbl_false _ _ _ _ _ hx hc1]
              · obtain ⟨hv1_eq, hf_eq⟩ := Prod.mk.inj h_eq
                refine ⟨hv1_eq, fun x hx hn0 hn1 => ?_⟩
                have hc0 : (circleOfFlat D (v0.set rD true) (4 * rD)).contains x = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hn0)
                have hc1 : (circleOfFlat D (v0.set rD true) (4 * rD + 1)).contains x = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hn1)
                rw [hf_eq, h_setLbl_false _ _ _ _ _ hx hc0, h_setLbl_false _ _ _ _ _ hx hc1]
          · simp only [hsc, ↓reduceIte] at hnz
            cases hbor : (fSrc.getD (4 * rD) false || fSrc.getD (4 * rD + 2) false)
            · simp only [hbor, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hnz
            · simp only [hbor, ↓reduceIte] at hnz
              let fout := setCircleLabelFlat D.length (circleOfFlat D (v0.set rD true) (4 * rD))
                (fSrc.getD (4 * rD) false && fSrc.getD (4 * rD + 2) false) fSrc
              cases heq : ((v1, fTgt) == (v0.set rD true, fout))
              · dsimp only [fout] at heq
                rw [heq] at hnz
                simp at hnz
              · obtain ⟨hv1_eq, hf_eq⟩ := Prod.mk.inj (beq_iff_eq.mp heq)
                refine ⟨hv1_eq, fun x hx hn0 _ => ?_⟩
                have hc0 : (circleOfFlat D (v0.set rD true) (4 * rD)).contains x = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hn0)
                rw [hf_eq, h_setLbl_false _ _ _ _ _ hx hc0]
        · simp only [hvr, ↓reduceIte, ne_eq, not_true_eq_false] at hnz
      obtain ⟨hv0_false, hv1_set, hf_outside⟩ := h_edge_inv
      have hvA0_r : vA0.getD r false = false := by
        rw [← (hv0_r r hr).1]; exact hv0_false
      have hvA0_set_len : (vA0.set r true).length = crsA.length := by
        rw [List.length_set, hSubA0.1]
      have hV_eq : V vA1 vP1 = V (vA0.set r true) vP0 := by
        change v1 = _; rw [hv1_set]; exact (hv0_r r hr).2
      obtain ⟨hvA1_eq, hvP1_eq⟩ :=
        (hV (vA0.set r true) vP0 hvA0_set_len hSubP0.1).2.2.1 vA1 vP1 hSubA1.1 hSubP1.1 hV_eq
      subst vP1
      refine ⟨hvA0_r, hvA1_eq, rfl, ?_⟩
      obtain ⟨_, hLtP, _, _, _, hLblP, _⟩ :=
        h_sub_props crsP colP objOfP idxOfP B hDataP hFrP vP0 hSubP0.1
      obtain ⟨_, _, _, _, hVOrbP1⟩ := hV vA1 vP0 hSubA1.1 hSubP0.1
      apply h_list_eq_of_getD fP1 fP0 (4 * crsP.length) hSubP1.2.1 hSubP0.2.1
      intro q hq
      cases hop : cpucIsOpenOrbit crsP vP0 q
      · have hqD : ιP q < 4 * D.length := hLtIP q hq
        have horbP := (hVOrbP1 q hq).1 hop
        have hn0 : ιP q ∉ circleOfFlat D (v0.set rD true) (4 * rD) := by
          rw [← hv1_set]
          intro hmem
          have hsym : 4 * rD ∈ circleOfFlat D v1 (ιP q) := by
            rw [← List.contains_iff_mem] at hmem ⊢
            change sameCircleFlat D v1 _ _ = true at hmem ⊢
            rwa [hSymmD v1 (ιP q) (4 * rD) hqD (by omega)]
          obtain ⟨z, hz, heq⟩ := (horbP (4 * rD)).mp hsym
          have hi0 : ιA (4 * r) = 4 * rD := by
            have := (hROf r hr).2 0 (by decide); omega
          exact hDisjAP (4 * r) (by omega) z (hLtP q hq z hz) (hi0.trans heq)
        have hn1 : ιP q ∉ circleOfFlat D (v0.set rD true) (4 * rD + 1) := by
          rw [← hv1_set]
          intro hmem
          have hsym : 4 * rD + 1 ∈ circleOfFlat D v1 (ιP q) := by
            rw [← List.contains_iff_mem] at hmem ⊢
            change sameCircleFlat D v1 _ _ = true at hmem ⊢
            rwa [hSymmD v1 (ιP q) (4 * rD + 1) hqD (by omega)]
          obtain ⟨z, hz, heq⟩ := (horbP (4 * rD + 1)).mp hsym
          have hi1 : ιA (4 * r + 1) = 4 * rD + 1 := (hROf r hr).2 1 (by decide)
          exact hDisjAP (4 * r + 1) (by omega) z (hLtP q hq z hz) (hi1.trans heq)
        have hf_eq := hf_outside (ιP q) hqD hn0 hn1
        have hg1 := hGlP1 q hq
        have hg0 := hGlP0 q hq
        rw [hop] at hg1 hg0
        simp only [Bool.false_eq_true, ↓reduceIte] at hg1 hg0
        rw [← hg1, hf_eq, hg0]
      · rw [(hLblP fP1 hSubP1 q hq).2 hop, (hLblP fP0 hSubP0 q hq).2 hop]
    · intro a iA jA b0 b1 MFix UA hiA hjA
      rcases h0_eq : objOfA a iA with ⟨vA0, fA0⟩
      rcases h1_eq : objOfA (a + 1) jA with ⟨vA1, fA1⟩
      dsimp only
      let M0 := cpucSubMatching crsA vA0
      let M1 := cpucSubMatching crsA vA1
      have hDiffA := hDataA.2.2.2.2.2.2.2.2.2.2 a iA jA
      have h_int_sum : ∀ (l : List ℕ) (g : ℕ → ℤ),
          ((l.map g).sum : ℚ) = (l.map (fun r => (g r : ℚ))).sum := by
        intro l g
        induction l with
        | nil => simp
        | cons x xs ih => simp [ih]
      have h_swap : ∀ (K R : ℕ) (F : ℕ → ℕ → ℚ),
          ((List.range K).map (fun m => ((List.range R).map (fun r => F r m)).sum)).sum =
            ((List.range R).map (fun r => ((List.range K).map (fun m => F r m)).sum)).sum := by
        intro K R F
        induction K with
        | zero => simp
        | succ K ih =>
            simp only [List.range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, ih, ← List.sum_map_add]
      unfold closedPairMap
      have h_congr :
          ((List.range (1 <<< (khCyclesOfMatchings M0 M1).length)).map (fun mA =>
            tangleDiffEntry UA a iA jA mA *
              (((khClosedPairBlock B M0 mA M1 MFix).filter (fun tr =>
                Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map
                (fun tr => (tr.2.2 : ℚ))).sum)).sum =
          ((List.range (1 <<< (khCyclesOfMatchings M0 M1).length)).map (fun mA =>
            ((List.range crsA.length).map (fun r =>
              (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r mA : ℚ) *
                (((khClosedPairBlock B M0 mA M1 MFix).filter (fun tr =>
                  Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map
                  (fun tr => (tr.2.2 : ℚ))).sum)).sum)).sum := by
        refine congrArg List.sum (List.map_congr_left (fun mA hmA => ?_))
        have hmA_lt : mA < 1 <<< (khCyclesOfMatchings M0 M1).length := List.mem_range.mp hmA
        have hd := hDiffA mA hiA hjA
        change tangleDiffEntry UA a iA jA mA = _ at hd
        rw [h0_eq, h1_eq] at hd
        dsimp only at hd
        change tangleDiffEntry UA a iA jA mA =
          if mA < 1 <<< (khCyclesOfMatchings M0 M1).length then _ else 0 at hd
        rw [hd]
        simp only [hmA_lt, ↓reduceIte, h_int_sum, List.sum_map_mul_right]
      rw [h_congr, h_swap]

  have h_pat1_ind : ∀ (B : List ℕ) (colL : ℕ → Bool) (M MFix : KhMatching)
      (b0 b1 : ℕ) (cond : Bool),
      CupkMatchingCycleAndBlockSpec B colL →
      IsBipartiteMatching B colL M →
      IsBipartiteMatching B colL MFix →
      b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      closedPairMap B M M MFix (fun m => if cond && Nat.beq m 0 then 1 else 0) b0 b1 =
        if cond = true ∧ b0 = b1 then 1 else 0 := by
    intro B colL M MFix b0 b1 cond hMatch hM hMFix hb0 hb1
    cases cond
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_and]
      exact h_cpm_zero B M M MFix b0 b1
    · have hfn : (fun m => if (true && Nat.beq m 0) = true then (1 : ℚ) else 0) = cobIdQ := by
        funext m
        unfold cobIdQ
        cases m <;> rfl
      rw [hfn, hMatch.2.2.1 M MFix b0 b1 hM hMFix hb0 hb1]
      simp only [true_and]

  have h_pat2_ind : ∀ (B : List ℕ) (colL : ℕ → Bool) (M MFix : KhMatching)
      (a b0 b1 : ℕ) (cond : Bool),
      CupkMatchingCycleAndBlockSpec B colL →
      IsBipartiteMatching B colL M →
      IsBipartiteMatching B colL MFix →
      a ∈ B →
      b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      let k := khCycleIdxOfPt (khCyclesOfMatchings M M) a
      let cycs := khCyclesOfMatchings M MFix
      let iAct := khCycleIdxOfPt cycs a
      closedPairMap B M M MFix (fun m => if cond && Nat.beq m (1 <<< k) then 1 else 0) b0 b1 =
        if cond = true ∧ khTestBit b0 iAct = true ∧ khTestBit b1 iAct = false ∧
           (∀ i < cycs.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i)
        then 1 else 0 := by
    intro B colL M MFix a b0 b1 cond hMatch hM hMFix ha hb0 hb1 k cycs iAct
    cases cond
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_and]
      exact h_cpm_zero B M M MFix b0 b1
    · have hfn : (fun m => if (true && Nat.beq m (1 <<< k)) = true then (1 : ℚ) else 0) =
          (fun m => if m = (1 <<< k) then 1 else 0) := by
        funext m
        simp only [Bool.true_and]
        cases hbeq : Nat.beq m (1 <<< k)
        · have hne : m ≠ (1 <<< k) := fun heq => by subst heq; simp at hbeq
          simp only [Bool.false_eq_true, ↓reduceIte, hne]
        · have heq : m = (1 <<< k) := Nat.eq_of_beq_eq_true hbeq
          simp only [↓reduceIte, heq]
      rw [hfn, hMatch.2.2.2.1 M MFix a b0 b1 hM hMFix ha hb0 hb1]
      have hiff :
          ((khTestBit b0 iAct && !khTestBit b1 iAct &&
            (List.range cycs.length).all (fun i =>
              Nat.beq i iAct || Bool.beq (khTestBit b1 i) (khTestBit b0 i))) = true) ↔
          (true = true ∧ khTestBit b0 iAct = true ∧ khTestBit b1 iAct = false ∧
            ∀ i < cycs.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
          Bool.or_eq_true, true_and]
        refine ⟨fun ⟨⟨h0, h1⟩, hall⟩ => ⟨h0, h1, fun i hi hne => ?_⟩,
                fun ⟨h0, h1, hall⟩ => ⟨⟨h0, h1⟩, fun i hi => ?_⟩⟩
        · rcases hall i hi with hbeq | hbits
          · exact absurd (Nat.eq_of_beq_eq_true hbeq) hne
          · cases hx : khTestBit b1 i <;> cases hy : khTestBit b0 i <;>
              rw [hx, hy] at hbits <;> first | rfl | cases hbits
        · by_cases heq : i = iAct
          · left; subst heq; simp
          · right; rw [hall i hi heq]; cases khTestBit b0 i <;> rfl
      by_cases hL : (khTestBit b0 iAct && !khTestBit b1 iAct &&
          (List.range cycs.length).all (fun i =>
            Nat.beq i iAct || Bool.beq (khTestBit b1 i) (khTestBit b0 i))) = true
      · rw [if_pos hL, if_pos (hiff.mp hL)]
      · rw [if_neg hL, if_neg (mt hiff.mpr hL)]

  have h_khEdge_not_same : ∀ (D : PlanarDiagram) (v v' fSrc fTgt : List Bool) (rD : ℕ),
      v.getD rD false = false →
      v.set rD true = v' →
      sameCircleFlat D v (4 * rD) (4 * rD + 2) = false →
      khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD =
        if fSrc.getD (4 * rD) false || fSrc.getD (4 * rD + 2) false then
          if fTgt == setCircleLabelFlat D.length (circleOfFlat D v' (4 * rD))
              (fSrc.getD (4 * rD) false && fSrc.getD (4 * rD + 2) false) fSrc
          then koszulSignInt v rD else 0
        else 0 := by
    intro D v v' fSrc fTgt rD hvr hv_set hsc
    unfold khEdgeCoeffInt
    dsimp only
    rw [hvr, hsc, hv_set]
    simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    have hp : ∀ fout : List Bool, ((v', fTgt) == (v', fout)) = (fTgt == fout) := by
      intro fout; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
    rw [hp]

  have h_khEdge_same : ∀ (D : PlanarDiagram) (v v' fSrc fTgt : List Bool) (rD : ℕ),
      v.getD rD false = false →
      v.set rD true = v' →
      sameCircleFlat D v (4 * rD) (4 * rD + 2) = true →
      khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD =
        if fSrc.getD (4 * rD) false then
          (if fTgt == setCircleLabelFlat D.length (circleOfFlat D v' (4 * rD)) true
              (setCircleLabelFlat D.length (circleOfFlat D v' (4 * rD + 1)) false fSrc)
           then koszulSignInt v rD else 0) +
          (if fTgt == setCircleLabelFlat D.length (circleOfFlat D v' (4 * rD)) false
              (setCircleLabelFlat D.length (circleOfFlat D v' (4 * rD + 1)) true fSrc)
           then koszulSignInt v rD else 0)
        else
          if fTgt == setCircleLabelFlat D.length (circleOfFlat D v' (4 * rD)) false
              (setCircleLabelFlat D.length (circleOfFlat D v' (4 * rD + 1)) false fSrc)
          then koszulSignInt v rD else 0 := by
    intro D v v' fSrc fTgt rD hvr hv_set hsc
    unfold khEdgeCoeffInt
    dsimp only
    rw [hvr, hsc, hv_set]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    have hp : ∀ fout : List Bool, ((v', fTgt) == (v', fout)) = (fTgt == fout) := by
      intro fout; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
    rw [hp, hp, hp]

  have h_s3 : ∀ (D : PlanarDiagram) (B : List ℕ) (colL : ℕ → Bool)
      (crsA : PlanarDiagram) (colA : ℕ → Bool)
      (objOfA : ℤ → ℕ → List Bool × List Bool) (idxOfA : List Bool × List Bool → ℕ)
      (crsP : PlanarDiagram) (colP : ℕ → Bool)
      (objOfP : ℤ → ℕ → List Bool × List Bool) (idxOfP : List Bool × List Bool → ℕ)
      (ιA ιP rOf : ℕ → ℕ) (V : List Bool → List Bool → List Bool)
      (vA0 fA0 fA1 vP fP fSrc fTgt : List Bool) (b0 b1 r : ℕ),
      SideCtx D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V →
      r < crsA.length →
      vA0.getD r false = false →
      sameCircleFlat crsA vA0 (4 * r) (4 * r + 2) = false →
      let vA1 := vA0.set r true
      GluedLabeling D crsA crsP ιA ιP vA0 fA0 vP fP b0 fSrc →
      GluedLabeling D crsA crsP ιA ιP vA1 fA1 vP fP b1 fTgt →
      let M0 := cpucSubMatching crsA vA0
      let M1 := cpucSubMatching crsA vA1
      let MFix := cpucSubMatching crsP vP
      let v := V vA0 vP
      let v' := V vA1 vP
      closedPairMap B M0 M1 MFix
        (fun m => (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ)) b0 b1 =
        subSign crsA vA0 r * (koszulSignInt v (rOf r) : ℚ) *
          (khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) : ℚ) := by
    intro D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V
      vA0 fA0 fA1 vP fP fSrc fTgt b0 b1 r
      hCtx hr hvA0_r hscA vA1 hGl0 hGl1 M0 M1 MFix v v'
    let mA := crsA.length
    let mP := crsP.length
    let n := D.length
    let rD := rOf r
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    let P0 := 4 * rD
    let P1 := 4 * rD + 1
    let P2 := 4 * rD + 2
    have hp0 : p0 < 4 * mA := by dsimp [p0, mA]; omega
    have hp1 : p1 < 4 * mA := by dsimp [p1, mA]; omega
    have hp2 : p2 < 4 * mA := by dsimp [p2, mA]; omega

    have hCtx_keep := hCtx
    obtain ⟨hDC, hSurgD, hDataA, hDataP, hMatch, hFrA, hFrP, hMatchA, hMatchP,
            hLtIA, hInjA, hLtIP, hInjP, hDisjAP, hPartD, hROf, hV⟩ := hCtx_keep
    have hSymmD := hDC.2.2.2.2.2.2.1
    obtain ⟨hfSrc_len, hSubA0, hSubP, hb0_lt, hGlA0, hGlP0⟩ := hGl0
    obtain ⟨hfTgt_len, hSubA1, _, hb1_lt, hGlA1, hGlP1⟩ := hGl1
    have hrD : rD < n := (hROf r hr).1
    have hP0_lt : P0 < 4 * n := by dsimp [P0, n]; omega
    have hP1_lt : P1 < 4 * n := by dsimp [P1, n]; omega
    have hP2_lt : P2 < 4 * n := by dsimp [P2, n]; omega
    have hIA_p0 : ιA p0 = P0 := by have := (hROf r hr).2 0 (by decide); dsimp [p0, P0]; omega
    have hIA_p1 : ιA p1 = P1 := (hROf r hr).2 1 (by decide)
    have hIA_p2 : ιA p2 = P2 := (hROf r hr).2 2 (by decide)

    obtain ⟨hv_len, hv_r, _, _, _⟩ := hV vA0 vP hSubA0.1 hSubP.1
    have hv_rD : v.getD rD false = false := (hv_r r hr).1.trans hvA0_r
    have hv_set : v.set rD true = v' := (hv_r r hr).2
    have hM0 : IsBipartiteMatching B colL M0 := hMatchA vA0 hSubA0.1
    have hM1 : IsBipartiteMatching B colL M1 := hMatchA vA1 hSubA1.1
    have hMFix : IsBipartiteMatching B colL MFix := hMatchP vP hSubP.1

    obtain ⟨hOpenF0, hLtA0, hSymmA0, hEqOrbA0, hBdryA0, hLblA0, hPUniq0⟩ :=
      h_sub_props crsA colA objOfA idxOfA B hDataA hFrA vA0 hSubA0.1
    obtain ⟨hOpenF1, hLtA1, hSymmA1, hEqOrbA1, hBdryA1, hLblA1, hPUniq1⟩ :=
      h_sub_props crsA colA objOfA idxOfA B hDataA hFrA vA1 hSubA1.1
    obtain ⟨_, _, _, _, _, hLblP, _⟩ :=
      h_sub_props crsP colP objOfP idxOfP B hDataP hFrP vP hSubP.1

    obtain ⟨hOpenCyc0, hWit0, hClMem0, hOpMem0⟩ :=
      h_glued_toolkit D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V
        hCtx vA0 vP hSubA0.1 hSubP.1
    obtain ⟨hOpenCyc1, hWit1, hClMem1, hOpMem1⟩ :=
      h_glued_toolkit D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V
        hCtx vA1 vP hSubA1.1 hSubP.1

    obtain ⟨_, _, _, _, _, hOrbAllA, hSurgAllA, _, _, _, _⟩ := hDataA
    obtain ⟨_, _, _, _, _, _, _, _, hPartSpecA0, hBdryArcA0⟩ := hOrbAllA vA0 hSubA0.1
    obtain ⟨_, _, _, _, _, _, _, _, _, hBdryArcA1⟩ := hOrbAllA vA1 hSubA1.1
    obtain ⟨hPassA, hMergeA, _⟩ := hSurgAllA vA0 r hSubA0.1 hr hvA0_r
    obtain ⟨hMergeNotBoth, hMergeBoth⟩ := hMergeA hscA

    have h_pass_port : ∀ p < 4 * mA,
        p ∉ circleOfFlat crsA vA0 p0 → p ∉ circleOfFlat crsA vA0 p2 →
        cpucIsOpenOrbit crsA vA1 p = cpucIsOpenOrbit crsA vA0 p ∧
        (cpucIsOpenOrbit crsA vA0 p = true →
          ∀ (M' : KhMatching), IsBipartiteMatching B colL M' →
            khCycleIdxOfPt (khCyclesOfMatchings M1 M') (cpucOrbitBdryArc crsA vA1 p) =
              khCycleIdxOfPt (khCyclesOfMatchings M1 M') (cpucOrbitBdryArc crsA vA0 p)) := by
      intro p hp hn0 hn2
      have hm_iff := hPassA p hp hn0 hn2
      have hop_eq : cpucIsOpenOrbit crsA vA1 p = cpucIsOpenOrbit crsA vA0 p := by
        cases hop0 : cpucIsOpenOrbit crsA vA0 p
        · exact (hOpenF1 p hp).mpr (fun x hx => (hOpenF0 p hp).mp hop0 x ((hm_iff x).mp hx))
        · cases hop1 : cpucIsOpenOrbit crsA vA1 p
          · exfalso
            have hf0 := (hOpenF0 p hp).mpr (fun x hx => (hOpenF1 p hp).mp hop1 x ((hm_iff x).mpr hx))
            rw [hf0] at hop0; cases hop0
          · rfl
      refine ⟨hop_eq, fun hop0 M' hM' => ?_⟩
      obtain ⟨ha_fr, hpa_in0⟩ := hBdryArcA0 p hp hop0
      have ha_B : cpucOrbitBdryArc crsA vA0 p ∈ B := hFrA ▸ ha_fr
      have hpa_in1 : cpucSubPortOfArc crsA (cpucOrbitBdryArc crsA vA0 p) ∈
          circleOfFlat crsA vA1 p := (hm_iff _).mpr hpa_in0
      exact hOpenCyc1 M' hM' p hp (hop_eq.trans hop0) _ ha_B hpa_in1

    have h_guard : (!(r < crsA.length) || vA0.getD r false || !(vA1 == vA0.set r true)) = false := by
      have hbeq : (vA1 == vA0.set r true) = true := beq_iff_eq.mpr rfl
      rw [hvA0_r, hbeq]
      simp [hr]
    let sgnInt : ℤ :=
      if (((vA0.take r).filter (fun b => b)).length +
          ((crsA.take r).filter (fun c => !crossingIsPos c)).length) % 2 == 0 then 1 else -1
    have h_sgn_rat : (sgnInt : ℚ) = subSign crsA vA0 r := by
      dsimp only [sgnInt, subSign]
      split_ifs <;> norm_num
    have h_cond_sgn : ∀ c : Bool,
        ((if c then sgnInt else 0 : ℤ) : ℚ) = subSign crsA vA0 r * (if c then 1 else 0) := by
      intro c
      cases c <;> simp [h_sgn_rat]
    have h_pair_beq : ∀ fout : List Bool, ((v', fTgt) == (v', fout)) = (fTgt == fout) := by
      intro fout
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Prod.mk.injEq, true_and]

    let cBot := khCyclesOfMatchings M0 MFix
    let cTop := khCyclesOfMatchings M1 MFix
    let o0 := cpucIsOpenOrbit crsA vA0 p0
    let o2 := cpucIsOpenOrbit crsA vA0 p2

    cases h_both : (o0 && o2)
    · 
      obtain ⟨hM10_raw, hcm_iff⟩ := hMergeNotBoth h_both
      have hM10_sub : cpucSubMatching crsA vA1 = cpucSubMatching crsA vA0 := hM10_raw
      have hM10 : M1 = M0 := hM10_raw
      let cm := circleOfFlat crsA vA1 p0
      rw [hM10_sub] at hb1_lt hGlA1 hGlP1 hOpMem1 hWit1
      have h_pass_port0 : ∀ p < 4 * mA,
          p ∉ circleOfFlat crsA vA0 p0 → p ∉ circleOfFlat crsA vA0 p2 →
          cpucIsOpenOrbit crsA vA1 p = cpucIsOpenOrbit crsA vA0 p ∧
          (cpucIsOpenOrbit crsA vA0 p = true →
            khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
              (cpucOrbitBdryArc crsA vA1 p) =
            khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
              (cpucOrbitBdryArc crsA vA0 p)) := by
        intro p hp hn0 hn2
        obtain ⟨h1, h2⟩ := h_pass_port p hp hn0 hn2
        refine ⟨h1, fun hop0 => ?_⟩
        have h3 := h2 hop0 MFix hMFix
        dsimp only [M1, MFix] at h3
        rwa [hM10_sub] at h3

      cases ho0 : o0 <;> cases ho2 : o2
      · 
        have ho0_raw : cpucIsOpenOrbit crsA vA0 (4 * r) = false := ho0
        have ho2_raw : cpucIsOpenOrbit crsA vA0 (4 * r + 2) = false := ho2
        have h_sub_m : ∀ m : ℕ,
            (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ) =
              subSign crsA vA0 r *
                (if ((fA0.getD p0 false || fA0.getD p2 false) &&
                    (fA1 == setCircleLabelFlat mA cm (fA0.getD p0 false && fA0.getD p2 false) fA0)) &&
                    Nat.beq m 0 then 1 else 0) := by
          intro m
          have h_int : cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m =
              if ((fA0.getD p0 false || fA0.getD p2 false) &&
                  (fA1 == setCircleLabelFlat mA cm (fA0.getD p0 false && fA0.getD p2 false) fA0)) &&
                  Nat.beq m 0 then sgnInt else 0 := by
            unfold cpucSubEdgeCoeff
            dsimp only
            simp only [h_guard, hscA, ho0_raw, ho2_raw, Bool.not_false, Bool.and_self,
              Bool.false_eq_true, ↓reduceIte, Bool.and_assoc]
            rfl
          rw [h_int]
          exact h_cond_sgn _
        rw [funext h_sub_m, h_cpm_smul, hM10,
            h_pat1_ind B colL M0 MFix b0 b1 _ hMatch hM0 hMFix hb0_lt hb1_lt]

        have hcm_cl : cpucIsOpenOrbit crsA vA1 p0 = false := by
          rw [hOpenF1 p0 hp0]
          intro x hx
          rcases (hcm_iff x).mp hx with hx0 | hx2
          · exact (hOpenF0 p0 hp0).mp ho0 x hx0
          · exact (hOpenF0 p2 hp2).mp ho2 x hx2

        have hscD : sameCircleFlat D v P0 P2 = false := by
          change (circleOfFlat D v P0).contains P2 = false
          rw [← hIA_p0, ← hIA_p2, (hClMem0 p0 hp0 ho0).1 p2 hp2]
          exact hscA

        have hB0 : fSrc.getD P0 false = fA0.getD p0 false := by
          rw [← hIA_p0, hGlA0 p0 hp0]; simp only [o0, ho0, Bool.false_eq_true, ↓reduceIte]
        have hB2 : fSrc.getD P2 false = fA0.getD p2 false := by
          rw [← hIA_p2, hGlA0 p2 hp2]; simp only [o2, ho2, Bool.false_eq_true, ↓reduceIte]

        let Cm := circleOfFlat D v' P0
        let β := fA0.getD p0 false && fA0.getD p2 false
        have hCm_A : ∀ p < 4 * mA, Cm.contains (ιA p) = cm.contains p := by
          intro p hp; dsimp only [Cm, cm]; rw [← hIA_p0]; exact (hClMem1 p0 hp0 hcm_cl).1 p hp
        have hCm_P : ∀ q < 4 * mP, Cm.contains (ιP q) = false := by
          intro q hq; dsimp only [Cm]; rw [← hIA_p0]; exact (hClMem1 p0 hp0 hcm_cl).2 q hq

        have h_edge_eval :
            subSign crsA vA0 r * (koszulSignInt v rD : ℚ) *
              (khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD : ℚ) =
            subSign crsA vA0 r *
              (if (fA0.getD p0 false || fA0.getD p2 false) = true ∧
                  fTgt = setCircleLabelFlat n Cm β fSrc then 1 else 0) := by
          rw [h_khEdge_not_same D v v' fSrc fTgt rD hv_rD hv_set hscD]
          change subSign crsA vA0 r * (koszulSignInt v rD : ℚ) *
            ((if fSrc.getD P0 false || fSrc.getD P2 false then
                if fTgt == setCircleLabelFlat n Cm (fSrc.getD P0 false && fSrc.getD P2 false) fSrc
                then koszulSignInt v rD else 0
              else 0 : ℤ) : ℚ) = _
          rw [hB0, hB2]
          cases hbor : (fA0.getD p0 false || fA0.getD p2 false)
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero, false_and]
          · simp only [↓reduceIte, true_and]
            cases hfeq : (fTgt == setCircleLabelFlat n Cm β fSrc)
            · have hne : fTgt ≠ setCircleLabelFlat n Cm β fSrc :=
                fun he => by rw [beq_iff_eq.mpr he] at hfeq; cases hfeq
              simp only [Bool.false_eq_true, ↓reduceIte, hne, Int.cast_zero, mul_zero]
            · rw [if_pos (beq_iff_eq.mp hfeq)]
              simp only [↓reduceIte]
              calc
                subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)
                  = subSign crsA vA0 r *
                      ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by ring
                _ = subSign crsA vA0 r * 1 := by rw [h_koszul_sq]
        rw [h_edge_eval]
        congr 1

        have h_lbl_iff :
            fTgt = setCircleLabelFlat n Cm β fSrc ↔
              fA1 = setCircleLabelFlat mA cm β fA0 ∧ b0 = b1 := by
          constructor
          · intro hf_eq
            have hf_pt : ∀ x < 4 * n,
                fTgt.getD x false = (setCircleLabelFlat n Cm β fSrc).getD x false :=
              fun x _ => by rw [hf_eq]
            refine ⟨?_, ?_⟩
            · apply h_list_eq_of_getD fA1 _ (4 * mA) hSubA1.2.1 (h_setLbl_len ..)
              intro p hp
              cases hcp : cm.contains p
              · have hp_not : p ∉ cm := mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp hcp)
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := fun h => hp_not ((hcm_iff p).mpr (Or.inl h))
                have hn2 : p ∉ circleOfFlat crsA vA0 p2 := fun h => hp_not ((hcm_iff p).mpr (Or.inr h))
                obtain ⟨hop_eq, _⟩ := h_pass_port0 p hp hn0 hn2
                rw [h_setLbl_false mA cm β fA0 p hp hcp]
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := hop_eq.trans hop0
                  have hpt := hf_pt (ιA p) (hLtIA p hp)
                  rw [hGlA1 p hp, hop1, h_setLbl_false n Cm β fSrc _ (hLtIA p hp)
                        ((hCm_A p hp).trans hcp), hGlA0 p hp, hop0] at hpt
                  simpa using hpt
                · rw [(hLblA1 fA1 hSubA1 p hp).2 (hop_eq.trans hop0),
                      (hLblA0 fA0 hSubA0 p hp).2 hop0]
              · have hp_in : p ∈ cm := List.contains_iff_mem.mp hcp
                have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                  (hEqOrbA1 p0 hp0 p hp_in).2.trans hcm_cl
                have hpt := hf_pt (ιA p) (hLtIA p hp)
                rw [hGlA1 p hp, hop1, h_setLbl_true n Cm β fSrc _ (hLtIA p hp)
                      ((hCm_A p hp).trans hcp)] at hpt
                rw [h_setLbl_true mA cm β fA0 p hp hcp]
                simpa using hpt
            · rw [h_bits_ext cBot.length b0 b1 hb0_lt hb1_lt]
              intro k hk
              obtain ⟨_, _, hpk_lt, hpk_op0, hpk_cyc0⟩ := hWit0 k hk
              let pk := cpucSubPortOfArc crsA ((cBot.getD k []).headD 0)
              have hpk_not : cm.contains pk = false := by
                cases hc : cm.contains pk
                · rfl
                · exfalso
                  have hop1 := (hEqOrbA1 p0 hp0 pk (List.contains_iff_mem.mp hc)).2.trans hcm_cl
                  have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
                    have := (hEqOrbA0 p0 hp0 pk h).2.trans ho0
                    rw [hpk_op0] at this; cases this
                  have hn2 : pk ∉ circleOfFlat crsA vA0 p2 := fun h => by
                    have := (hEqOrbA0 p2 hp2 pk h).2.trans ho2
                    rw [hpk_op0] at this; cases this
                  have hop1' := (h_pass_port0 pk hpk_lt hn0 hn2).1.trans hpk_op0
                  rw [hop1] at hop1'; cases hop1'
              have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
                have hc : cm.contains pk = true :=
                  List.contains_iff_mem.mpr ((hcm_iff pk).mpr (Or.inl h))
                rw [hpk_not] at hc; cases hc
              have hn2 : pk ∉ circleOfFlat crsA vA0 p2 := fun h => by
                have hc : cm.contains pk = true :=
                  List.contains_iff_mem.mpr ((hcm_iff pk).mpr (Or.inr h))
                rw [hpk_not] at hc; cases hc
              obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port0 pk hpk_lt hn0 hn2
              have hop1 : cpucIsOpenOrbit crsA vA1 pk = true := hop_eq.trans hpk_op0
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hop1, h_setLbl_false n Cm β fSrc _ (hLtIA pk hpk_lt)
                    ((hCm_A pk hpk_lt).trans hpk_not), hGlA0 pk hpk_lt, hpk_op0] at hpt
              simp only [↓reduceIte] at hpt
              rw [hcyc_eq hpk_op0, hpk_cyc0] at hpt
              exact hpt.symm
          · rintro ⟨hfA1_eq, rfl⟩
            apply h_list_eq_of_getD fTgt _ (4 * n) hfTgt_len (h_setLbl_len ..)
            intro x hx
            rcases hPartD x hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
            · cases hcp : cm.contains p
              · have hp_not : p ∉ cm := mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp hcp)
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := fun h => hp_not ((hcm_iff p).mpr (Or.inl h))
                have hn2 : p ∉ circleOfFlat crsA vA0 p2 := fun h => hp_not ((hcm_iff p).mpr (Or.inr h))
                obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port0 p hp hn0 hn2
                rw [h_setLbl_false n Cm β fSrc _ (hLtIA p hp) ((hCm_A p hp).trans hcp),
                    hGlA1 p hp, hGlA0 p hp, hop_eq]
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                    h_setLbl_false mA cm β fA0 p hp hcp]
                · simp only [↓reduceIte]
                  rw [hcyc_eq hop0]
              · have hp_in : p ∈ cm := List.contains_iff_mem.mp hcp
                have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                  (hEqOrbA1 p0 hp0 p hp_in).2.trans hcm_cl
                rw [h_setLbl_true n Cm β fSrc _ (hLtIA p hp) ((hCm_A p hp).trans hcp),
                    hGlA1 p hp, hop1]
                simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                  h_setLbl_true mA cm β fA0 p hp hcp]
            · rw [h_setLbl_false n Cm β fSrc _ (hLtIP q hq) (hCm_P q hq),
                  hGlP1 q hq, hGlP0 q hq]

        have h_lhs_iff :
            (((fA0.getD p0 false || fA0.getD p2 false) &&
              (fA1 == setCircleLabelFlat mA cm β fA0)) = true ∧ b0 = b1) ↔
            ((fA0.getD p0 false || fA0.getD p2 false) = true ∧
              fTgt = setCircleLabelFlat n Cm β fSrc) := by
          rw [Bool.and_eq_true, beq_iff_eq, and_assoc, h_lbl_iff]
        by_cases hL : ((fA0.getD p0 false || fA0.getD p2 false) &&
            (fA1 == setCircleLabelFlat mA cm β fA0)) = true ∧ b0 = b1
        · rw [if_pos hL, if_pos (h_lhs_iff.mp hL)]
        · rw [if_neg hL, if_neg (mt h_lhs_iff.mpr hL)]

      · 
        have ho0_raw : cpucIsOpenOrbit crsA vA0 (4 * r) = false := ho0
        have ho2_raw : cpucIsOpenOrbit crsA vA0 (4 * r + 2) = true := ho2
        let a_act := cpucOrbitBdryArc crsA vA0 p2
        let k := khCycleIdxOfPt (khCyclesOfMatchings M0 M0) a_act
        let iAct := khCycleIdxOfPt cBot a_act
        let reqM := if fA0.getD p0 false then 0 else (1 <<< k)
        have h_sub_m : ∀ m : ℕ,
            (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ) =
              subSign crsA vA0 r *
                (if (fA1 == setCircleLabelFlat mA cm false fA0) && Nat.beq m reqM
                 then 1 else 0) := by
          intro m
          have h_int : cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m =
              if (fA1 == setCircleLabelFlat mA cm false fA0) && Nat.beq m reqM
              then sgnInt else 0 := by
            unfold cpucSubEdgeCoeff
            dsimp only
            simp only [h_guard, hscA, ho0_raw, ho2_raw, Bool.not_false, Bool.not_true,
              Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
            rw [hM10_sub]
          rw [h_int]
          exact h_cond_sgn _
        rw [funext h_sub_m, h_cpm_smul, hM10]

        obtain ⟨ha_fr, hpa_in2⟩ := hBdryArcA0 p2 hp2 ho2
        have ha_act_B : a_act ∈ B := hFrA ▸ ha_fr
        have hpa_cm : cpucSubPortOfArc crsA a_act ∈ cm :=
          (hcm_iff _).mpr (Or.inr hpa_in2)
        obtain ⟨_, _, _, hpa_op1⟩ := hBdryA1 a_act ha_act_B
        have hcm_op : cpucIsOpenOrbit crsA vA1 p0 = true :=
          (hEqOrbA1 p0 hp0 _ hpa_cm).2.symm.trans hpa_op1

        have hscD : sameCircleFlat D v P0 P2 = false := by
          change (circleOfFlat D v P0).contains P2 = false
          rw [← hIA_p0, ← hIA_p2, (hClMem0 p0 hp0 ho0).1 p2 hp2]
          exact hscA
        have hB0 : fSrc.getD P0 false = fA0.getD p0 false := by
          rw [← hIA_p0, hGlA0 p0 hp0]; simp only [o0, ho0, Bool.false_eq_true, ↓reduceIte]
        have hB2 : fSrc.getD P2 false = khTestBit b0 iAct := by
          rw [← hIA_p2, hGlA0 p2 hp2]; simp only [o2, ho2, ↓reduceIte]; rfl

        let Cm := circleOfFlat D v' P0
        obtain ⟨hiAct_lt, hCm_A_raw, hCm_P_raw⟩ := hOpMem1 p0 hp0 hcm_op a_act ha_act_B hpa_cm
        have hCm_A : ∀ p < 4 * mA,
            Cm.contains (ιA p) =
              (cpucIsOpenOrbit crsA vA1 p &&
                decide (khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA1 p) = iAct)) := by
          intro p hp; dsimp only [Cm]; rw [← hIA_p0]; exact hCm_A_raw p hp
        have hCm_P : ∀ q < 4 * mP,
            Cm.contains (ιP q) =
              (cpucIsOpenOrbit crsP vP q &&
                decide (khCycleIdxOfPt cBot (cpucOrbitBdryArc crsP vP q) = iAct)) := by
          intro q hq; dsimp only [Cm]; rw [← hIA_p0]; exact hCm_P_raw q hq

        have h_lbl_iff : ∀ β : Bool,
            fTgt = setCircleLabelFlat n Cm β fSrc ↔
              fA1 = setCircleLabelFlat mA cm false fA0 ∧
              khTestBit b1 iAct = β ∧
              (∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
          intro β
          constructor
          · intro hf_eq
            have hf_pt : ∀ x < 4 * n,
                fTgt.getD x false = (setCircleLabelFlat n Cm β fSrc).getD x false :=
              fun x _ => by rw [hf_eq]
            refine ⟨?_, ?_, ?_⟩
            · apply h_list_eq_of_getD fA1 _ (4 * mA) hSubA1.2.1 (h_setLbl_len ..)
              intro p hp
              cases hcp : cm.contains p
              · have hp_not : p ∉ cm := mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp hcp)
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := fun h => hp_not ((hcm_iff p).mpr (Or.inl h))
                have hn2 : p ∉ circleOfFlat crsA vA0 p2 := fun h => hp_not ((hcm_iff p).mpr (Or.inr h))
                obtain ⟨hop_eq, _⟩ := h_pass_port0 p hp hn0 hn2
                rw [h_setLbl_false mA cm false fA0 p hp hcp]
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := hop_eq.trans hop0
                  have hcCm : Cm.contains (ιA p) = false := by rw [hCm_A p hp, hop1]; rfl
                  have hpt := hf_pt (ιA p) (hLtIA p hp)
                  rw [hGlA1 p hp, hop1, h_setLbl_false n Cm β fSrc _ (hLtIA p hp) hcCm,
                      hGlA0 p hp, hop0] at hpt
                  simpa using hpt
                · rw [(hLblA1 fA1 hSubA1 p hp).2 (hop_eq.trans hop0),
                      (hLblA0 fA0 hSubA0 p hp).2 hop0]
              · have hp_in : p ∈ cm := List.contains_iff_mem.mp hcp
                have hop1 : cpucIsOpenOrbit crsA vA1 p = true :=
                  (hEqOrbA1 p0 hp0 p hp_in).2.trans hcm_op
                rw [h_setLbl_true mA cm false fA0 p hp hcp, (hLblA1 fA1 hSubA1 p hp).2 hop1]
            · obtain ⟨_, _, hpk_lt, hpk_op1, hpk_cyc1⟩ := hWit1 iAct hiAct_lt
              let pk := cpucSubPortOfArc crsA ((cBot.getD iAct []).headD 0)
              have hcCm : Cm.contains (ιA pk) = true := by
                rw [hCm_A pk hpk_lt, hpk_op1]
                simp only [Bool.true_and, decide_eq_true_eq]
                exact hpk_cyc1
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hpk_op1, hpk_cyc1,
                  h_setLbl_true n Cm β fSrc _ (hLtIA pk hpk_lt) hcCm] at hpt
              simpa using hpt
            · intro i hi hne
              obtain ⟨_, _, hpk_lt, hpk_op0, hpk_cyc0⟩ := hWit0 i hi
              let pk := cpucSubPortOfArc crsA ((cBot.getD i []).headD 0)
              have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
                have := (hEqOrbA0 p0 hp0 pk h).2.trans ho0
                rw [hpk_op0] at this; cases this
              have hn2 : pk ∉ circleOfFlat crsA vA0 p2 := fun h => by
                have hpa_in_pk : cpucSubPortOfArc crsA a_act ∈ circleOfFlat crsA vA0 pk :=
                  ((hEqOrbA0 p2 hp2 pk h).1 _).mpr hpa_in2
                exact hne (hpk_cyc0 ▸ hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 a_act ha_act_B hpa_in_pk)
              obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port0 pk hpk_lt hn0 hn2
              have hop1 : cpucIsOpenOrbit crsA vA1 pk = true := hop_eq.trans hpk_op0
              have hcCm : Cm.contains (ιA pk) = false := by
                rw [hCm_A pk hpk_lt, hop1]; dsimp [cBot, M0, MFix]
                rw [hcyc_eq hpk_op0, hpk_cyc0]; simp [hne]
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hop1, hcyc_eq hpk_op0, hpk_cyc0,
                  h_setLbl_false n Cm β fSrc _ (hLtIA pk hpk_lt) hcCm,
                  hGlA0 pk hpk_lt, hpk_op0, hpk_cyc0] at hpt
              simpa using hpt
          · rintro ⟨hfA1_eq, hb1_act, hb_pass⟩
            apply h_list_eq_of_getD fTgt _ (4 * n) hfTgt_len (h_setLbl_len ..)
            intro x hx
            rcases hPartD x hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
            · cases hcp : cm.contains p
              · have hp_not : p ∉ cm := mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp hcp)
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := fun h => hp_not ((hcm_iff p).mpr (Or.inl h))
                have hn2 : p ∉ circleOfFlat crsA vA0 p2 := fun h => hp_not ((hcm_iff p).mpr (Or.inr h))
                obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port0 p hp hn0 hn2
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := hop_eq.trans hop0
                  have hcCm : Cm.contains (ιA p) = false := by rw [hCm_A p hp, hop1]; rfl
                  rw [h_setLbl_false n Cm β fSrc _ (hLtIA p hp) hcCm,
                      hGlA1 p hp, hop1, hGlA0 p hp, hop0]
                  simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                    h_setLbl_false mA cm false fA0 p hp hcp]
                · have hop1 : cpucIsOpenOrbit crsA vA1 p = true := hop_eq.trans hop0
                  let idx_p := khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA0 p)
                  obtain ⟨ha_p_fr, _⟩ := hBdryArcA0 p hp hop0
                  have hidx_lt : idx_p < cBot.length :=
                    ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 _ (hFrA ▸ ha_p_fr)).1
                  by_cases h_is_act : idx_p = iAct
                  · have hcCm : Cm.contains (ιA p) = true := by
                      rw [hCm_A p hp, hop1]; dsimp [cBot, M0, MFix]
                      rw [hcyc_eq hop0]; dsimp [idx_p, cBot, M0, MFix] at h_is_act; simp [h_is_act]
                    rw [h_setLbl_true n Cm β fSrc _ (hLtIA p hp) hcCm,
                        hGlA1 p hp, hop1, hcyc_eq hop0]
                    dsimp [idx_p, cBot, M0, MFix] at h_is_act
                    simp only [↓reduceIte, h_is_act, hb1_act]
                  · have hcCm : Cm.contains (ιA p) = false := by
                      rw [hCm_A p hp, hop1]; dsimp [cBot, M0, MFix]
                      rw [hcyc_eq hop0]; dsimp [idx_p, cBot, M0, MFix] at h_is_act; simp [h_is_act]
                    rw [h_setLbl_false n Cm β fSrc _ (hLtIA p hp) hcCm,
                        hGlA1 p hp, hop1, hcyc_eq hop0, hGlA0 p hp, hop0]
                    simpa using hb_pass idx_p hidx_lt h_is_act
              · have hp_in : p ∈ cm := List.contains_iff_mem.mp hcp
                have hop1 : cpucIsOpenOrbit crsA vA1 p = true :=
                  (hEqOrbA1 p0 hp0 p hp_in).2.trans hcm_op
                have hpa_in_p : cpucSubPortOfArc crsA a_act ∈ circleOfFlat crsA vA1 p :=
                  ((hEqOrbA1 p0 hp0 p hp_in).1 _).mpr hpa_cm
                have hcyc_p :
                    khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
                      (cpucOrbitBdryArc crsA vA1 p) = iAct := by
                  have hc1 := hOpenCyc1 MFix hMFix p hp hop1 a_act ha_act_B hpa_in_p
                  rwa [hM10_sub] at hc1
                have hcCm : Cm.contains (ιA p) = true := by
                  rw [hCm_A p hp, hop1]; dsimp [cBot, M0, MFix]; simp [hcyc_p]
                rw [h_setLbl_true n Cm β fSrc _ (hLtIA p hp) hcCm,
                    hGlA1 p hp, hop1, hcyc_p]
                simpa using hb1_act
            · cases hopP : cpucIsOpenOrbit crsP vP q
              · have hcCm : Cm.contains (ιP q) = false := by rw [hCm_P q hq, hopP]; rfl
                rw [h_setLbl_false n Cm β fSrc _ (hLtIP q hq) hcCm,
                    hGlP1 q hq, hGlP0 q hq, hopP]
                simp
              · obtain ⟨_, _, _, _, _, hOrbAllP, _, _, _, _, _⟩ := hDataP
                obtain ⟨_, _, _, _, _, _, _, _, _, hBdryArcP⟩ := hOrbAllP vP hSubP.1
                obtain ⟨ha_q_fr, _⟩ := hBdryArcP q hq hopP
                let idx_q := khCycleIdxOfPt cBot (cpucOrbitBdryArc crsP vP q)
                have hidx_lt : idx_q < cBot.length :=
                  ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 _ (hFrP ▸ ha_q_fr)).1
                by_cases h_is_act : idx_q = iAct
                · have hcCm : Cm.contains (ιP q) = true := by
                    rw [hCm_P q hq, hopP]; dsimp [idx_q] at h_is_act; simp [h_is_act]
                  rw [h_setLbl_true n Cm β fSrc _ (hLtIP q hq) hcCm,
                      hGlP1 q hq, hopP]
                  dsimp [idx_q, cBot, M0, MFix] at h_is_act
                  simp only [↓reduceIte, h_is_act, hb1_act]
                · have hcCm : Cm.contains (ιP q) = false := by
                    rw [hCm_P q hq, hopP]; dsimp [idx_q] at h_is_act; simp [h_is_act]
                  rw [h_setLbl_false n Cm β fSrc _ (hLtIP q hq) hcCm,
                      hGlP1 q hq, hopP, hGlP0 q hq, hopP]
                  simpa using hb_pass idx_q hidx_lt h_is_act

        rw [show khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) =
            khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD from rfl,
            h_khEdge_not_same D v v' fSrc fTgt rD hv_rD hv_set hscD]
        change _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) *
          ((if fSrc.getD P0 false || fSrc.getD P2 false then
              if fTgt == setCircleLabelFlat n Cm (fSrc.getD P0 false && fSrc.getD P2 false) fSrc
              then koszulSignInt v rD else 0
            else 0 : ℤ) : ℚ)
        rw [hB0, hB2]

        cases hb0_int : fA0.getD p0 false
        · have hreq : reqM = (1 <<< k) := by dsimp only [reqM]; rw [hb0_int]; simp
          rw [hreq, h_pat2_ind B colL M0 MFix a_act b0 b1 _ hMatch hM0 hMFix
                ha_act_B hb0_lt hb1_lt]
          simp only [Bool.false_or, Bool.false_and]
          cases hbit0 : khTestBit b0 iAct
          · simp only [Bool.false_eq_true, ↓reduceIte, false_and, and_false,
              Int.cast_zero, mul_zero]
          · simp only [↓reduceIte, true_and]
            cases hfeq : (fTgt == setCircleLabelFlat n Cm false fSrc)
            · have hne : ¬ ((fA1 == setCircleLabelFlat mA cm false fA0) = true ∧
                  khTestBit b1 iAct = false ∧
                  ∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
                rintro ⟨hf1, hb1_f, hpass⟩
                have := beq_iff_eq.mpr ((h_lbl_iff false).mpr ⟨beq_iff_eq.mp hf1, hb1_f, hpass⟩)
                rw [this] at hfeq; cases hfeq
              rw [if_neg hne]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
            · have h3 := (h_lbl_iff false).mp (beq_iff_eq.mp hfeq)
              have hok : (fA1 == setCircleLabelFlat mA cm false fA0) = true ∧
                  khTestBit b1 iAct = false ∧
                  ∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i :=
                ⟨beq_iff_eq.mpr h3.1, h3.2.1, h3.2.2⟩
              rw [if_pos hok]
              simp only [↓reduceIte]
              calc
                subSign crsA vA0 r * 1 =
                    subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                  rw [h_koszul_sq]
                _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                  ring
        · have hreq : reqM = 0 := by dsimp only [reqM]; rw [hb0_int]; simp
          rw [hreq, h_pat1_ind B colL M0 MFix b0 b1 _ hMatch hM0 hMFix hb0_lt hb1_lt]
          simp only [Bool.true_or, Bool.true_and, ↓reduceIte]
          have hb_iff :
              b0 = b1 ↔
                khTestBit b1 iAct = khTestBit b0 iAct ∧
                (∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
            rw [h_bits_ext cBot.length b0 b1 hb0_lt hb1_lt]
            refine ⟨fun h => ⟨(h iAct hiAct_lt).symm, fun i hi _ => (h i hi).symm⟩,
                    fun ⟨h1, h2⟩ i hi => ?_⟩
            by_cases heq : i = iAct
            · subst heq; exact h1.symm
            · exact (h2 i hi heq).symm
          cases hfeq : (fTgt == setCircleLabelFlat n Cm (khTestBit b0 iAct) fSrc)
          · have hne : ¬ ((fA1 == setCircleLabelFlat mA cm false fA0) = true ∧ b0 = b1) := by
              rintro ⟨hf1, hb01⟩
              obtain ⟨h_act, h_pass⟩ := hb_iff.mp hb01
              have := beq_iff_eq.mpr
                ((h_lbl_iff (khTestBit b0 iAct)).mpr ⟨beq_iff_eq.mp hf1, h_act, h_pass⟩)
              rw [this] at hfeq; cases hfeq
            rw [if_neg hne]
            simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
          · obtain ⟨hf1, h_act, h_pass⟩ :=
              (h_lbl_iff (khTestBit b0 iAct)).mp (beq_iff_eq.mp hfeq)
            have hok : (fA1 == setCircleLabelFlat mA cm false fA0) = true ∧ b0 = b1 :=
              ⟨beq_iff_eq.mpr hf1, hb_iff.mpr ⟨h_act, h_pass⟩⟩
            rw [if_pos hok]
            simp only [↓reduceIte]
            calc
              subSign crsA vA0 r * 1 =
                  subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                rw [h_koszul_sq]
              _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                ring

      · 
        have ho0_raw : cpucIsOpenOrbit crsA vA0 (4 * r) = true := ho0
        have ho2_raw : cpucIsOpenOrbit crsA vA0 (4 * r + 2) = false := ho2
        let a_act := cpucOrbitBdryArc crsA vA0 p0
        let k := khCycleIdxOfPt (khCyclesOfMatchings M0 M0) a_act
        let iAct := khCycleIdxOfPt cBot a_act
        let reqM := if fA0.getD p2 false then 0 else (1 <<< k)
        have h_sub_m : ∀ m : ℕ,
            (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ) =
              subSign crsA vA0 r *
                (if (fA1 == setCircleLabelFlat mA cm false fA0) && Nat.beq m reqM
                 then 1 else 0) := by
          intro m
          have h_int : cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m =
              if (fA1 == setCircleLabelFlat mA cm false fA0) && Nat.beq m reqM
              then sgnInt else 0 := by
            unfold cpucSubEdgeCoeff
            dsimp only
            simp only [h_guard, hscA, ho0_raw, ho2_raw, Bool.not_false, Bool.not_true,
              Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
            rw [hM10_sub]
          rw [h_int]
          exact h_cond_sgn _
        rw [funext h_sub_m, h_cpm_smul, hM10]

        obtain ⟨ha_fr, hpa_in0⟩ := hBdryArcA0 p0 hp0 ho0
        have ha_act_B : a_act ∈ B := hFrA ▸ ha_fr
        have hpa_cm : cpucSubPortOfArc crsA a_act ∈ cm :=
          (hcm_iff _).mpr (Or.inl hpa_in0)
        obtain ⟨_, _, _, hpa_op1⟩ := hBdryA1 a_act ha_act_B
        have hcm_op : cpucIsOpenOrbit crsA vA1 p0 = true :=
          (hEqOrbA1 p0 hp0 _ hpa_cm).2.symm.trans hpa_op1

        have hscD : sameCircleFlat D v P0 P2 = false := by
          rw [hSymmD v P0 P2 hP0_lt hP2_lt]
          change (circleOfFlat D v P2).contains P0 = false
          rw [← hIA_p2, ← hIA_p0, (hClMem0 p2 hp2 ho2).1 p0 hp0]
          change sameCircleFlat crsA vA0 p2 p0 = false
          rw [((hOrbAllA vA0 hSubA0.1).2.1 p2 p0 hp2 hp0)]
          exact hscA
        have hB0 : fSrc.getD P0 false = khTestBit b0 iAct := by
          rw [← hIA_p0, hGlA0 p0 hp0]; simp only [o0, ho0, ↓reduceIte]; rfl
        have hB2 : fSrc.getD P2 false = fA0.getD p2 false := by
          rw [← hIA_p2, hGlA0 p2 hp2]; simp only [o2, ho2, Bool.false_eq_true, ↓reduceIte]

        let Cm := circleOfFlat D v' P0
        obtain ⟨hiAct_lt, hCm_A_raw, hCm_P_raw⟩ := hOpMem1 p0 hp0 hcm_op a_act ha_act_B hpa_cm
        have hCm_A : ∀ p < 4 * mA,
            Cm.contains (ιA p) =
              (cpucIsOpenOrbit crsA vA1 p &&
                decide (khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA1 p) = iAct)) := by
          intro p hp; dsimp only [Cm]; rw [← hIA_p0]; exact hCm_A_raw p hp
        have hCm_P : ∀ q < 4 * mP,
            Cm.contains (ιP q) =
              (cpucIsOpenOrbit crsP vP q &&
                decide (khCycleIdxOfPt cBot (cpucOrbitBdryArc crsP vP q) = iAct)) := by
          intro q hq; dsimp only [Cm]; rw [← hIA_p0]; exact hCm_P_raw q hq

        have h_lbl_iff : ∀ β : Bool,
            fTgt = setCircleLabelFlat n Cm β fSrc ↔
              fA1 = setCircleLabelFlat mA cm false fA0 ∧
              khTestBit b1 iAct = β ∧
              (∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
          intro β
          constructor
          · intro hf_eq
            have hf_pt : ∀ x < 4 * n,
                fTgt.getD x false = (setCircleLabelFlat n Cm β fSrc).getD x false :=
              fun x _ => by rw [hf_eq]
            refine ⟨?_, ?_, ?_⟩
            · apply h_list_eq_of_getD fA1 _ (4 * mA) hSubA1.2.1 (h_setLbl_len ..)
              intro p hp
              cases hcp : cm.contains p
              · have hp_not : p ∉ cm := mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp hcp)
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := fun h => hp_not ((hcm_iff p).mpr (Or.inl h))
                have hn2 : p ∉ circleOfFlat crsA vA0 p2 := fun h => hp_not ((hcm_iff p).mpr (Or.inr h))
                obtain ⟨hop_eq, _⟩ := h_pass_port0 p hp hn0 hn2
                rw [h_setLbl_false mA cm false fA0 p hp hcp]
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := hop_eq.trans hop0
                  have hcCm : Cm.contains (ιA p) = false := by rw [hCm_A p hp, hop1]; rfl
                  have hpt := hf_pt (ιA p) (hLtIA p hp)
                  rw [hGlA1 p hp, hop1, h_setLbl_false n Cm β fSrc _ (hLtIA p hp) hcCm,
                      hGlA0 p hp, hop0] at hpt
                  simpa using hpt
                · rw [(hLblA1 fA1 hSubA1 p hp).2 (hop_eq.trans hop0),
                      (hLblA0 fA0 hSubA0 p hp).2 hop0]
              · have hp_in : p ∈ cm := List.contains_iff_mem.mp hcp
                have hop1 : cpucIsOpenOrbit crsA vA1 p = true :=
                  (hEqOrbA1 p0 hp0 p hp_in).2.trans hcm_op
                rw [h_setLbl_true mA cm false fA0 p hp hcp, (hLblA1 fA1 hSubA1 p hp).2 hop1]
            · obtain ⟨_, _, hpk_lt, hpk_op1, hpk_cyc1⟩ := hWit1 iAct hiAct_lt
              let pk := cpucSubPortOfArc crsA ((cBot.getD iAct []).headD 0)
              have hcCm : Cm.contains (ιA pk) = true := by
                rw [hCm_A pk hpk_lt, hpk_op1]
                simp only [Bool.true_and, decide_eq_true_eq]
                exact hpk_cyc1
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hpk_op1, hpk_cyc1,
                  h_setLbl_true n Cm β fSrc _ (hLtIA pk hpk_lt) hcCm] at hpt
              simpa using hpt
            · intro i hi hne
              obtain ⟨_, _, hpk_lt, hpk_op0, hpk_cyc0⟩ := hWit0 i hi
              let pk := cpucSubPortOfArc crsA ((cBot.getD i []).headD 0)
              have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
                have hpa_in_pk : cpucSubPortOfArc crsA a_act ∈ circleOfFlat crsA vA0 pk :=
                  ((hEqOrbA0 p0 hp0 pk h).1 _).mpr hpa_in0
                exact hne (hpk_cyc0 ▸ hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 a_act ha_act_B hpa_in_pk)
              have hn2 : pk ∉ circleOfFlat crsA vA0 p2 := fun h => by
                have := (hEqOrbA0 p2 hp2 pk h).2.trans ho2
                rw [hpk_op0] at this; cases this
              obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port0 pk hpk_lt hn0 hn2
              have hop1 : cpucIsOpenOrbit crsA vA1 pk = true := hop_eq.trans hpk_op0
              have hcCm : Cm.contains (ιA pk) = false := by
                rw [hCm_A pk hpk_lt, hop1]; dsimp [cBot, M0, MFix]
                rw [hcyc_eq hpk_op0, hpk_cyc0]; simp [hne]
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hop1, hcyc_eq hpk_op0, hpk_cyc0,
                  h_setLbl_false n Cm β fSrc _ (hLtIA pk hpk_lt) hcCm,
                  hGlA0 pk hpk_lt, hpk_op0, hpk_cyc0] at hpt
              simpa using hpt
          · rintro ⟨hfA1_eq, hb1_act, hb_pass⟩
            apply h_list_eq_of_getD fTgt _ (4 * n) hfTgt_len (h_setLbl_len ..)
            intro x hx
            rcases hPartD x hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
            · cases hcp : cm.contains p
              · have hp_not : p ∉ cm := mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp hcp)
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := fun h => hp_not ((hcm_iff p).mpr (Or.inl h))
                have hn2 : p ∉ circleOfFlat crsA vA0 p2 := fun h => hp_not ((hcm_iff p).mpr (Or.inr h))
                obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port0 p hp hn0 hn2
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := hop_eq.trans hop0
                  have hcCm : Cm.contains (ιA p) = false := by rw [hCm_A p hp, hop1]; rfl
                  rw [h_setLbl_false n Cm β fSrc _ (hLtIA p hp) hcCm,
                      hGlA1 p hp, hop1, hGlA0 p hp, hop0]
                  simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                    h_setLbl_false mA cm false fA0 p hp hcp]
                · have hop1 : cpucIsOpenOrbit crsA vA1 p = true := hop_eq.trans hop0
                  let idx_p := khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA0 p)
                  obtain ⟨ha_p_fr, _⟩ := hBdryArcA0 p hp hop0
                  have hidx_lt : idx_p < cBot.length :=
                    ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 _ (hFrA ▸ ha_p_fr)).1
                  by_cases h_is_act : idx_p = iAct
                  · have hcCm : Cm.contains (ιA p) = true := by
                      rw [hCm_A p hp, hop1]; dsimp [cBot, M0, MFix]
                      rw [hcyc_eq hop0]; dsimp [idx_p, cBot, M0, MFix] at h_is_act; simp [h_is_act]
                    rw [h_setLbl_true n Cm β fSrc _ (hLtIA p hp) hcCm,
                        hGlA1 p hp, hop1, hcyc_eq hop0]
                    dsimp [idx_p, cBot, M0, MFix] at h_is_act
                    simp only [↓reduceIte, h_is_act, hb1_act]
                  · have hcCm : Cm.contains (ιA p) = false := by
                      rw [hCm_A p hp, hop1]; dsimp [cBot, M0, MFix]
                      rw [hcyc_eq hop0]; dsimp [idx_p, cBot, M0, MFix] at h_is_act; simp [h_is_act]
                    rw [h_setLbl_false n Cm β fSrc _ (hLtIA p hp) hcCm,
                        hGlA1 p hp, hop1, hcyc_eq hop0, hGlA0 p hp, hop0]
                    simpa using hb_pass idx_p hidx_lt h_is_act
              · have hp_in : p ∈ cm := List.contains_iff_mem.mp hcp
                have hop1 : cpucIsOpenOrbit crsA vA1 p = true :=
                  (hEqOrbA1 p0 hp0 p hp_in).2.trans hcm_op
                have hpa_in_p : cpucSubPortOfArc crsA a_act ∈ circleOfFlat crsA vA1 p :=
                  ((hEqOrbA1 p0 hp0 p hp_in).1 _).mpr hpa_cm
                have hcyc_p :
                    khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
                      (cpucOrbitBdryArc crsA vA1 p) = iAct := by
                  have hc1 := hOpenCyc1 MFix hMFix p hp hop1 a_act ha_act_B hpa_in_p
                  rwa [hM10_sub] at hc1
                have hcCm : Cm.contains (ιA p) = true := by
                  rw [hCm_A p hp, hop1]; dsimp [cBot, M0, MFix]; simp [hcyc_p]
                rw [h_setLbl_true n Cm β fSrc _ (hLtIA p hp) hcCm,
                    hGlA1 p hp, hop1, hcyc_p]
                simpa using hb1_act
            · cases hopP : cpucIsOpenOrbit crsP vP q
              · have hcCm : Cm.contains (ιP q) = false := by rw [hCm_P q hq, hopP]; rfl
                rw [h_setLbl_false n Cm β fSrc _ (hLtIP q hq) hcCm,
                    hGlP1 q hq, hGlP0 q hq, hopP]
                simp
              · obtain ⟨_, _, _, _, _, hOrbAllP, _, _, _, _, _⟩ := hDataP
                obtain ⟨_, _, _, _, _, _, _, _, _, hBdryArcP⟩ := hOrbAllP vP hSubP.1
                obtain ⟨ha_q_fr, _⟩ := hBdryArcP q hq hopP
                let idx_q := khCycleIdxOfPt cBot (cpucOrbitBdryArc crsP vP q)
                have hidx_lt : idx_q < cBot.length :=
                  ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 _ (hFrP ▸ ha_q_fr)).1
                by_cases h_is_act : idx_q = iAct
                · have hcCm : Cm.contains (ιP q) = true := by
                    rw [hCm_P q hq, hopP]; dsimp [idx_q] at h_is_act; simp [h_is_act]
                  rw [h_setLbl_true n Cm β fSrc _ (hLtIP q hq) hcCm,
                      hGlP1 q hq, hopP]
                  dsimp [idx_q, cBot, M0, MFix] at h_is_act
                  simp only [↓reduceIte, h_is_act, hb1_act]
                · have hcCm : Cm.contains (ιP q) = false := by
                    rw [hCm_P q hq, hopP]; dsimp [idx_q] at h_is_act; simp [h_is_act]
                  rw [h_setLbl_false n Cm β fSrc _ (hLtIP q hq) hcCm,
                      hGlP1 q hq, hopP, hGlP0 q hq, hopP]
                  simpa using hb_pass idx_q hidx_lt h_is_act

        rw [show khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) =
            khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD from rfl,
            h_khEdge_not_same D v v' fSrc fTgt rD hv_rD hv_set hscD]
        change _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) *
          ((if fSrc.getD P0 false || fSrc.getD P2 false then
              if fTgt == setCircleLabelFlat n Cm (fSrc.getD P0 false && fSrc.getD P2 false) fSrc
              then koszulSignInt v rD else 0
            else 0 : ℤ) : ℚ)
        rw [hB0, hB2]

        cases hb2_int : fA0.getD p2 false
        · have hreq : reqM = (1 <<< k) := by dsimp only [reqM]; rw [hb2_int]; simp
          rw [hreq, h_pat2_ind B colL M0 MFix a_act b0 b1 _ hMatch hM0 hMFix
                ha_act_B hb0_lt hb1_lt]
          simp only [Bool.or_false, Bool.and_false]
          cases hbit0 : khTestBit b0 iAct
          · simp only [Bool.false_eq_true, ↓reduceIte, false_and, and_false,
              Int.cast_zero, mul_zero]
          · simp only [↓reduceIte, true_and]
            cases hfeq : (fTgt == setCircleLabelFlat n Cm false fSrc)
            · have hne : ¬ ((fA1 == setCircleLabelFlat mA cm false fA0) = true ∧
                  khTestBit b1 iAct = false ∧
                  ∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
                rintro ⟨hf1, hb1_f, hpass⟩
                have := beq_iff_eq.mpr ((h_lbl_iff false).mpr ⟨beq_iff_eq.mp hf1, hb1_f, hpass⟩)
                rw [this] at hfeq; cases hfeq
              rw [if_neg hne]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
            · have h3 := (h_lbl_iff false).mp (beq_iff_eq.mp hfeq)
              have hok : (fA1 == setCircleLabelFlat mA cm false fA0) = true ∧
                  khTestBit b1 iAct = false ∧
                  ∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i :=
                ⟨beq_iff_eq.mpr h3.1, h3.2.1, h3.2.2⟩
              rw [if_pos hok]
              simp only [↓reduceIte]
              calc
                subSign crsA vA0 r * 1 =
                    subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                  rw [h_koszul_sq]
                _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                  ring
        · have hreq : reqM = 0 := by dsimp only [reqM]; rw [hb2_int]; simp
          rw [hreq, h_pat1_ind B colL M0 MFix b0 b1 _ hMatch hM0 hMFix hb0_lt hb1_lt]
          simp only [Bool.or_true, Bool.and_true, ↓reduceIte]
          have hb_iff :
              b0 = b1 ↔
                khTestBit b1 iAct = khTestBit b0 iAct ∧
                (∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
            rw [h_bits_ext cBot.length b0 b1 hb0_lt hb1_lt]
            refine ⟨fun h => ⟨(h iAct hiAct_lt).symm, fun i hi _ => (h i hi).symm⟩,
                    fun ⟨h1, h2⟩ i hi => ?_⟩
            by_cases heq : i = iAct
            · subst heq; exact h1.symm
            · exact (h2 i hi heq).symm
          cases hfeq : (fTgt == setCircleLabelFlat n Cm (khTestBit b0 iAct) fSrc)
          · have hne : ¬ ((fA1 == setCircleLabelFlat mA cm false fA0) = true ∧ b0 = b1) := by
              rintro ⟨hf1, hb01⟩
              obtain ⟨h_act, h_pass⟩ := hb_iff.mp hb01
              have := beq_iff_eq.mpr
                ((h_lbl_iff (khTestBit b0 iAct)).mpr ⟨beq_iff_eq.mp hf1, h_act, h_pass⟩)
              rw [this] at hfeq; cases hfeq
            rw [if_neg hne]
            simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
          · obtain ⟨hf1, h_act, h_pass⟩ :=
              (h_lbl_iff (khTestBit b0 iAct)).mp (beq_iff_eq.mp hfeq)
            have hok : (fA1 == setCircleLabelFlat mA cm false fA0) = true ∧ b0 = b1 :=
              ⟨beq_iff_eq.mpr hf1, hb_iff.mpr ⟨h_act, h_pass⟩⟩
            rw [if_pos hok]
            simp only [↓reduceIte]
            calc
              subSign crsA vA0 r * 1 =
                  subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                rw [h_koszul_sq]
              _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                ring

      · rw [ho0, ho2] at h_both; cases h_both

    · 
      have ho0 : o0 = true := by cases h : o0 <;> rw [h] at h_both <;> first | rfl | cases h_both
      have ho2 : o2 = true := by cases h : o2 <;> rw [ho0, h] at h_both <;> first | rfl | cases h_both
      obtain ⟨hscA1_01, hop1_0, hop1_1, h_act_union,
              a0, a2, ha0_fr, ha2_fr, hpa0_0, hpa2_2, hpa0_10, hpa2_10,
              hpb0_11, hpb2_11⟩ := hMergeBoth h_both
      have ha0_B : a0 ∈ B := hFrA ▸ ha0_fr
      have ha2_B : a2 ∈ B := hFrA ▸ ha2_fr
      let b0_arc := khPartner M0 a0
      let b2_arc := khPartner M0 a2
      obtain ⟨hb0_B, hb0_ne_a0, _, hb0_inv, _⟩ := hMatch.1 M0 a0 hM0 ha0_B
      obtain ⟨hb2_B, hb2_ne_a2, _, hb2_inv, _⟩ := hMatch.1 M0 a2 hM0 ha2_B

      have ha2_ne_a0 : a2 ≠ a0 := by
        intro heq
        subst heq
        have hp2_in0 : p2 ∈ circleOfFlat crsA vA0 p0 := by
          have hpa_lt := (hBdryA0 a2 ha2_B).1
          exact ((hEqOrbA0 p0 hp0 _ hpa0_0).1 p2).mp ((hSymmA0 p2 hp2 _ hpa_lt).mp hpa2_2)
        have hc := List.contains_iff_mem.mpr hp2_in0
        change sameCircleFlat crsA vA0 p0 p2 = true at hc
        rw [hscA] at hc; cases hc

      have ha2_ne_b0 : a2 ≠ b0_arc := by
        intro heq
        have hpb0_in_a0 := (hPartSpecA0 a0 ha0_fr).2.2.2.1
        have hpb0_in0 : cpucSubPortOfArc crsA b0_arc ∈ circleOfFlat crsA vA0 p0 :=
          ((hEqOrbA0 p0 hp0 _ hpa0_0).1 _).mp hpb0_in_a0
        rw [← heq] at hpb0_in0
        have hp2_in0 : p2 ∈ circleOfFlat crsA vA0 p0 := by
          have hpa_lt := (hBdryA0 a2 ha2_B).1
          exact ((hEqOrbA0 p0 hp0 _ hpb0_in0).1 p2).mp ((hSymmA0 p2 hp2 _ hpa_lt).mp hpa2_2)
        have hc := List.contains_iff_mem.mpr hp2_in0
        change sameCircleFlat crsA vA0 p0 p2 = true at hc
        rw [hscA] at hc; cases hc

      have hM1_a0 : khPartner M1 a0 = a2 :=
        hPUniq1 a0 ha0_B a2 ha2_B ha2_ne_a0 (((hEqOrbA1 p0 hp0 _ hpa0_10).1 _).mpr hpa2_10)

      have hb2_ne_b0 : b2_arc ≠ b0_arc := by
        intro heq
        dsimp only [b2_arc, b0_arc] at heq
        apply ha2_ne_a0
        rw [← hb2_inv, heq, hb0_inv]

      have hM1_b0 : khPartner M1 b0_arc = b2_arc :=
        hPUniq1 b0_arc hb0_B b2_arc hb2_B hb2_ne_b0
          (((hEqOrbA1 p1 hp1 _ hpb0_11).1 _).mpr hpb2_11)

      have hM1_pass : ∀ x ∈ B, x ∉ [a0, b0_arc, a2, b2_arc] → khPartner M1 x = khPartner M0 x := by
        intro x hx hx_not
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx_not
        obtain ⟨hne_a0, hne_b0, hne_a2, hne_b2⟩ := hx_not
        obtain ⟨hpx_lt, hpx_lbl, hpx_fix, _⟩ := hBdryA0 x hx
        have hn0 : cpucSubPortOfArc crsA x ∉ circleOfFlat crsA vA0 p0 := by
          intro hin0
          have hin_a0 := ((hEqOrbA0 p0 hp0 _ hpa0_0).1 _).mpr hin0
          rcases ((hPartSpecA0 a0 ha0_fr).2.2.2.2 _ hin_a0).mp hpx_fix with h1 | h2
          · exact hne_a0 (by rw [← hpx_lbl, h1, (hBdryA0 a0 ha0_B).2.1])
          · exact hne_b0 (by rw [← hpx_lbl, h2, (hBdryA0 b0_arc hb0_B).2.1])
        have hn2 : cpucSubPortOfArc crsA x ∉ circleOfFlat crsA vA0 p2 := by
          intro hin2
          have hin_a2 := ((hEqOrbA0 p2 hp2 _ hpa2_2).1 _).mpr hin2
          rcases ((hPartSpecA0 a2 ha2_fr).2.2.2.2 _ hin_a2).mp hpx_fix with h1 | h2
          · exact hne_a2 (by rw [← hpx_lbl, h1, (hBdryA0 a2 ha2_B).2.1])
          · exact hne_b2 (by rw [← hpx_lbl, h2, (hBdryA0 b2_arc hb2_B).2.1])
        obtain ⟨hy_fr, hy_ne, _, hpy_in0, _⟩ := hPartSpecA0 x (hFrA.symm ▸ hx)
        have hpy_in1 := (hPassA _ hpx_lt hn0 hn2 _).mpr hpy_in0
        exact hPUniq1 x hx _ (hFrA ▸ hy_fr) hy_ne hpy_in1

      obtain ⟨hPassCyc, hPat3A, hPat3B⟩ :=
        hMatch.2.2.2.2 M0 M1 MFix a0 a2 b0 b1 hM0 hM1 hMFix ha0_B ha2_B
          ha2_ne_a0 ha2_ne_b0 hM1_a0 hM1_b0 hM1_pass hb0_lt hb1_lt

      let i0 := khCycleIdxOfPt cBot a0
      let i2 := khCycleIdxOfPt cBot a2
      let j0 := khCycleIdxOfPt cTop a0
      let j1 := khCycleIdxOfPt cTop b0_arc
      let passiveOk : Bool := (List.range cBot.length).all (fun i =>
        Nat.beq i i0 || Nat.beq i i2 ||
          Bool.beq (khTestBit b1 (khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)))
                   (khTestBit b0 i))

      have ho0_raw : cpucIsOpenOrbit crsA vA0 (4 * r) = true := ho0
      have ho2_raw : cpucIsOpenOrbit crsA vA0 (4 * r + 2) = true := ho2
      have h_sub_m : ∀ m : ℕ,
          (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ) =
            subSign crsA vA0 r * (if fA1 == fA0 then cobIdQ m else 0) := by
        intro m
        have h_int : cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m =
            if (fA1 == fA0) && Nat.beq m 0 then sgnInt else 0 := by
          unfold cpucSubEdgeCoeff
          dsimp only
          simp only [h_guard, hscA, ho0_raw, ho2_raw, Bool.not_true, Bool.not_false,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [h_int, h_cond_sgn]
        congr 1
        unfold cobIdQ
        cases hf : (fA1 == fA0) <;> cases m <;> rfl
      have h_lhs_cpm :
          closedPairMap B M0 M1 MFix
            (fun m => (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ)) b0 b1 =
          subSign crsA vA0 r *
            (if fA1 = fA0 then closedPairMap B M0 M1 MFix cobIdQ b0 b1 else 0) := by
        rw [funext h_sub_m, h_cpm_smul]
        congr 1
        by_cases hfeq : fA1 = fA0
        · have hb : (fA1 == fA0) = true := beq_iff_eq.mpr hfeq
          simp only [hfeq, beq_self_eq_true, ↓reduceIte]
        · have hb : (fA1 == fA0) = false :=
            Bool.eq_false_iff.mpr (fun h => hfeq (beq_iff_eq.mp h))
          simp only [hb, hfeq, Bool.false_eq_true, ↓reduceIte]
          exact h_cpm_zero B M0 M1 MFix b0 b1
      rw [h_lhs_cpm]

      have hop_eq_all : ∀ p < 4 * mA,
          cpucIsOpenOrbit crsA vA1 p = cpucIsOpenOrbit crsA vA0 p := by
        intro p hp
        by_cases hin : p ∈ circleOfFlat crsA vA0 p0 ∨ p ∈ circleOfFlat crsA vA0 p2
        · have h0_t : cpucIsOpenOrbit crsA vA0 p = true := by
            rcases hin with h0 | h2
            · exact (hEqOrbA0 p0 hp0 p h0).2.trans ho0
            · exact (hEqOrbA0 p2 hp2 p h2).2.trans ho2
          have h1_t : cpucIsOpenOrbit crsA vA1 p = true := by
            rcases (h_act_union p).mpr hin with h10 | h11
            · exact (hEqOrbA1 p0 hp0 p h10).2.trans hop1_0
            · exact (hEqOrbA1 p1 hp1 p h11).2.trans hop1_1
          rw [h1_t, h0_t]
        · rw [not_or] at hin
          exact (h_pass_port p hp hin.1 hin.2).1

      have h_passOk_iff :
          passiveOk = true ↔
            ∀ i < cBot.length, i ≠ i0 → i ≠ i2 →
              khTestBit b1 (khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)) = khTestBit b0 i := by
        dsimp only [passiveOk]
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true]
        refine ⟨fun hall i hi hne0 hne2 => ?_, fun hall i hi => ?_⟩
        · rcases hall i hi with (hb0 | hb2) | hbits
          · exact absurd (Nat.eq_of_beq_eq_true hb0) hne0
          · exact absurd (Nat.eq_of_beq_eq_true hb2) hne2
          · cases hx : khTestBit b1 (khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)) <;>
              cases hy : khTestBit b0 i <;> rw [hx, hy] at hbits <;> first | rfl | cases hbits
        · by_cases he0 : i = i0
          · left; left; subst he0; simp
          · by_cases he2 : i = i2
            · left; right; subst he2; simp
            · right; rw [hall i hi he0 he2]; cases khTestBit b0 i <;> rfl

      have h_pass_head_idx : ∀ x ∈ B,
          khCycleIdxOfPt cBot x ≠ i0 → khCycleIdxOfPt cBot x ≠ i2 →
          khCycleIdxOfPt cTop x =
            khCycleIdxOfPt cTop ((cBot.getD (khCycleIdxOfPt cBot x) []).headD 0) := by
        intro x hx hne0 hne2
        let ix := khCycleIdxOfPt cBot x
        have hix_lt : ix < cBot.length := ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 x hx).1
        have hjx_lt : khCycleIdxOfPt cTop x < cTop.length :=
          ((hMatch.2.1 M1 MFix hM1 hMFix).2.1 x hx).1
        obtain ⟨hh_B, _, _, _, _⟩ := hWit0 ix hix_lt
        let hx_head := (cBot.getD ix []).headD 0
        have hh_mem_bot : hx_head ∈ cBot.getD ix [] := by
          have hlen1 := ((hMatch.2.1 M0 MFix hM0 hMFix).1 ix hix_lt).1
          dsimp only [hx_head]
          cases hL : cBot.getD ix [] with
          | nil => rw [hL] at hlen1; simp at hlen1
          | cons u us => exact List.mem_cons_self
        have hh_mem_top : hx_head ∈ cTop.getD (khCycleIdxOfPt cTop x) [] := by
          rw [hPassCyc x hx hne0 hne2]; exact hh_mem_bot
        exact (((hMatch.2.1 M1 MFix hM1 hMFix).2.1 hx_head hh_B).2.2 _ hjx_lt).mp hh_mem_top

      obtain ⟨hi0_lt, hC0_A, _⟩ := hOpMem0 p0 hp0 ho0 a0 ha0_B hpa0_0
      obtain ⟨hi2_lt, _, _⟩ := hOpMem0 p2 hp2 ho2 a2 ha2_B hpa2_2
      have hcyc_p0 : khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA0 p0) = i0 :=
        hOpenCyc0 MFix hMFix p0 hp0 ho0 a0 ha0_B hpa0_0
      have hcyc_p2 : khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA0 p2) = i2 :=
        hOpenCyc0 MFix hMFix p2 hp2 ho2 a2 ha2_B hpa2_2
      have ho0_p0 : cpucIsOpenOrbit crsA vA0 p0 = true := ho0
      have ho2_p2 : cpucIsOpenOrbit crsA vA0 p2 = true := ho2
      have hB0 : fSrc.getD P0 false = khTestBit b0 i0 := by
        rw [← hIA_p0, hGlA0 p0 hp0, ho0_p0]
        simp only [↓reduceIte]
        congr 1
      have hB2 : fSrc.getD P2 false = khTestBit b0 i2 := by
        rw [← hIA_p2, hGlA0 p2 hp2, ho2_p2]
        simp only [↓reduceIte]
        congr 1
      have hscD_eq : sameCircleFlat D v P0 P2 = decide (i2 = i0) := by
        change (circleOfFlat D v P0).contains P2 = _
        rw [← hIA_p0, ← hIA_p2, hC0_A p2 hp2, ho2_p2, Bool.true_and,
            show khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
              (cpucOrbitBdryArc crsA vA0 p2) = i2 from hcyc_p2]

      obtain ⟨hj0_lt, hC1_A_raw, hC1_P_raw⟩ := hOpMem1 p0 hp0 hop1_0 a0 ha0_B hpa0_10
      obtain ⟨hj1_lt, hC2_A_raw, hC2_P_raw⟩ := hOpMem1 p1 hp1 hop1_1 b0_arc hb0_B hpb0_11

      by_cases hi02 : i0 = i2
      · 
        obtain ⟨hj01_ne, hSplit_mem, hCpm_3B⟩ := hPat3B hi02
        have hscD : sameCircleFlat D v P0 P2 = true := by
          rw [hscD_eq]; simp [hi02]
        let C1 := circleOfFlat D v' P0
        let C2 := circleOfFlat D v' P1
        have hC1_A : ∀ p < 4 * mA,
            C1.contains (ιA p) =
              (cpucIsOpenOrbit crsA vA1 p &&
                decide (khCycleIdxOfPt cTop (cpucOrbitBdryArc crsA vA1 p) = j0)) := by
          intro p hp; dsimp only [C1]; rw [← hIA_p0]; exact hC1_A_raw p hp
        have hC1_P : ∀ q < 4 * mP,
            C1.contains (ιP q) =
              (cpucIsOpenOrbit crsP vP q &&
                decide (khCycleIdxOfPt cTop (cpucOrbitBdryArc crsP vP q) = j0)) := by
          intro q hq; dsimp only [C1]; rw [← hIA_p0]; exact hC1_P_raw q hq
        have hC2_A : ∀ p < 4 * mA,
            C2.contains (ιA p) =
              (cpucIsOpenOrbit crsA vA1 p &&
                decide (khCycleIdxOfPt cTop (cpucOrbitBdryArc crsA vA1 p) = j1)) := by
          intro p hp; dsimp only [C2]; rw [← hIA_p1]; exact hC2_A_raw p hp
        have hC2_P : ∀ q < 4 * mP,
            C2.contains (ιP q) =
              (cpucIsOpenOrbit crsP vP q &&
                decide (khCycleIdxOfPt cTop (cpucOrbitBdryArc crsP vP q) = j1)) := by
          intro q hq; dsimp only [C2]; rw [← hIA_p1]; exact hC2_P_raw q hq

        have h_cyc_iff_3B : ∀ x ∈ B,
            khCycleIdxOfPt cBot x = i0 ↔
              (khCycleIdxOfPt cTop x = j0 ∨ khCycleIdxOfPt cTop x = j1) := by
          intro x hx
          rw [@eq_comm _ (khCycleIdxOfPt cBot x) i0,
              @eq_comm _ (khCycleIdxOfPt cTop x) j0,
              @eq_comm _ (khCycleIdxOfPt cTop x) j1,
              ← ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 x hx).2.2 i0 hi0_lt,
              ← ((hMatch.2.1 M1 MFix hM1 hMFix).2.1 x hx).2.2 j0 hj0_lt,
              ← ((hMatch.2.1 M1 MFix hM1 hMFix).2.1 x hx).2.2 j1 hj1_lt]
          exact hSplit_mem x

        have h_lbl_3B : ∀ β₁ β₂ : Bool,
            fTgt = setCircleLabelFlat n C1 β₁ (setCircleLabelFlat n C2 β₂ fSrc) ↔
              fA1 = fA0 ∧ passiveOk = true ∧
              khTestBit b1 j0 = β₁ ∧ khTestBit b1 j1 = β₂ := by
          intro β₁ β₂
          constructor
          · intro hf_eq
            have hf_pt : ∀ x < 4 * n,
                fTgt.getD x false =
                  (setCircleLabelFlat n C1 β₁ (setCircleLabelFlat n C2 β₂ fSrc)).getD x false :=
              fun x _ => by rw [hf_eq]
            refine ⟨?_, ?_, ?_, ?_⟩
            · apply h_list_eq_of_getD fA1 fA0 (4 * mA) hSubA1.2.1 hSubA0.2.1
              intro p hp
              cases hop0 : cpucIsOpenOrbit crsA vA0 p
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := (hop_eq_all p hp).trans hop0
                have hc1 : C1.contains (ιA p) = false := by rw [hC1_A p hp, hop1]; rfl
                have hc2 : C2.contains (ιA p) = false := by rw [hC2_A p hp, hop1]; rfl
                have hpt := hf_pt (ιA p) (hLtIA p hp)
                rw [hGlA1 p hp, hop1, h_setLbl_false n C1 β₁ _ _ (hLtIA p hp) hc1,
                    h_setLbl_false n C2 β₂ _ _ (hLtIA p hp) hc2, hGlA0 p hp, hop0] at hpt
                simpa using hpt
              · rw [(hLblA1 fA1 hSubA1 p hp).2 ((hop_eq_all p hp).trans hop0),
                    (hLblA0 fA0 hSubA0 p hp).2 hop0]
            · rw [h_passOk_iff]
              intro i hi hne0 _
              obtain ⟨hh_B, hh_idx0, hpk_lt, hpk_op0, hpk_cyc0⟩ := hWit0 i hi
              let hk := (cBot.getD i []).headD 0
              let pk := cpucSubPortOfArc crsA hk
              have htop_not : khCycleIdxOfPt cTop hk ≠ j0 ∧ khCycleIdxOfPt cTop hk ≠ j1 := by
                constructor <;> intro heq
                · exact hne0 (hh_idx0 ▸ (h_cyc_iff_3B hk hh_B).mpr (Or.inl heq))
                · exact hne0 (hh_idx0 ▸ (h_cyc_iff_3B hk hh_B).mpr (Or.inr heq))
              have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
                have hpa0_pk : cpucSubPortOfArc crsA a0 ∈ circleOfFlat crsA vA0 pk :=
                  ((hEqOrbA0 p0 hp0 pk h).1 _).mpr hpa0_0
                have hpk_self := ((hOrbAllA vA0 hSubA0.1).1 pk hpk_lt).2.2.2.2.1
                have hi_eq : i = i0 := by
                  rw [← hh_idx0, ← hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 hk hh_B hpk_self,
                      hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 a0 ha0_B hpa0_pk]
                exact hne0 hi_eq
              have hn2 : pk ∉ circleOfFlat crsA vA0 p2 := fun h => by
                have hpa2_pk : cpucSubPortOfArc crsA a2 ∈ circleOfFlat crsA vA0 pk :=
                  ((hEqOrbA0 p2 hp2 pk h).1 _).mpr hpa2_2
                have hpk_self := ((hOrbAllA vA0 hSubA0.1).1 pk hpk_lt).2.2.2.2.1
                have hi_eq : i = i0 := by
                  rw [hi02, ← hh_idx0, ← hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 hk hh_B hpk_self,
                      hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 a2 ha2_B hpa2_pk]
                exact hne0 hi_eq
              obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port pk hpk_lt hn0 hn2
              have hop1 : cpucIsOpenOrbit crsA vA1 pk = true := hop_eq.trans hpk_op0
              have hpk_self1 := ((hOrbAllA vA1 hSubA1.1).1 pk hpk_lt).2.2.2.2.1
              have hcyc1 : khCycleIdxOfPt cTop (cpucOrbitBdryArc crsA vA1 pk) =
                  khCycleIdxOfPt cTop hk :=
                hOpenCyc1 MFix hMFix pk hpk_lt hop1 hk hh_B hpk_self1
              have hc1 : C1.contains (ιA pk) = false := by
                rw [hC1_A pk hpk_lt, hop1, hcyc1]; simp [htop_not.1]
              have hc2 : C2.contains (ιA pk) = false := by
                rw [hC2_A pk hpk_lt, hop1, hcyc1]; simp [htop_not.2]
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hop1, hcyc1,
                  h_setLbl_false n C1 β₁ _ _ (hLtIA pk hpk_lt) hc1,
                  h_setLbl_false n C2 β₂ _ _ (hLtIA pk hpk_lt) hc2,
                  hGlA0 pk hpk_lt, hpk_op0, hpk_cyc0] at hpt
              simp only [↓reduceIte] at hpt
              exact hpt
            · obtain ⟨_, _, hpk_lt, hpk_op1, hpk_cyc1⟩ := hWit1 j0 hj0_lt
              let pk := cpucSubPortOfArc crsA ((cTop.getD j0 []).headD 0)
              have hc1 : C1.contains (ιA pk) = true := by
                rw [hC1_A pk hpk_lt, hpk_op1, hpk_cyc1]; simp
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hpk_op1, hpk_cyc1,
                  h_setLbl_true n C1 β₁ _ _ (hLtIA pk hpk_lt) hc1] at hpt
              simpa using hpt
            · obtain ⟨_, _, hpk_lt, hpk_op1, hpk_cyc1⟩ := hWit1 j1 hj1_lt
              let pk := cpucSubPortOfArc crsA ((cTop.getD j1 []).headD 0)
              have hc1 : C1.contains (ιA pk) = false := by
                rw [hC1_A pk hpk_lt, hpk_op1, hpk_cyc1]
                simp only [Bool.true_and, decide_eq_false_iff_not]
                exact Ne.symm hj01_ne
              have hc2 : C2.contains (ιA pk) = true := by
                rw [hC2_A pk hpk_lt, hpk_op1, hpk_cyc1]; simp
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hpk_op1, hpk_cyc1,
                  h_setLbl_false n C1 β₁ _ _ (hLtIA pk hpk_lt) hc1,
                  h_setLbl_true n C2 β₂ _ _ (hLtIA pk hpk_lt) hc2] at hpt
              simpa using hpt
          · rintro ⟨hfA1_eq, hpass, hj0_eq, hj1_eq⟩
            have hpass_fn := h_passOk_iff.mp hpass
            apply h_list_eq_of_getD fTgt _ (4 * n) hfTgt_len (h_setLbl_len ..)
            intro x hx
            rcases hPartD x hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
            · cases hop0 : cpucIsOpenOrbit crsA vA0 p
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := (hop_eq_all p hp).trans hop0
                have hc1 : C1.contains (ιA p) = false := by rw [hC1_A p hp, hop1]; rfl
                have hc2 : C2.contains (ιA p) = false := by rw [hC2_A p hp, hop1]; rfl
                rw [h_setLbl_false n C1 β₁ _ _ (hLtIA p hp) hc1,
                    h_setLbl_false n C2 β₂ _ _ (hLtIA p hp) hc2,
                    hGlA1 p hp, hop1, hGlA0 p hp, hop0, hfA1_eq]
                simp
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = true := (hop_eq_all p hp).trans hop0
                let jt := khCycleIdxOfPt cTop (cpucOrbitBdryArc crsA vA1 p)
                by_cases heq0 : jt = j0
                · have hc1 : C1.contains (ιA p) = true := by
                    rw [hC1_A p hp, hop1]
                    simp only [Bool.true_and, decide_eq_true_eq]
                    exact heq0
                  rw [h_setLbl_true n C1 β₁ _ _ (hLtIA p hp) hc1, hGlA1 p hp, hop1]
                  simp only [↓reduceIte]
                  rw [← hj0_eq]
                  congr 1
                · have hc1 : C1.contains (ιA p) = false := by
                    rw [hC1_A p hp, hop1]
                    simp only [Bool.true_and, decide_eq_false_iff_not]
                    exact heq0
                  rw [h_setLbl_false n C1 β₁ _ _ (hLtIA p hp) hc1]
                  by_cases heq1 : jt = j1
                  · have hc2 : C2.contains (ιA p) = true := by
                      rw [hC2_A p hp, hop1]
                      simp only [Bool.true_and, decide_eq_true_eq]
                      exact heq1
                    rw [h_setLbl_true n C2 β₂ _ _ (hLtIA p hp) hc2, hGlA1 p hp, hop1]
                    simp only [↓reduceIte]
                    rw [← hj1_eq]
                    congr 1
                  · have hc2 : C2.contains (ιA p) = false := by
                      rw [hC2_A p hp, hop1]
                      simp only [Bool.true_and, decide_eq_false_iff_not]
                      exact heq1
                    rw [h_setLbl_false n C2 β₂ _ _ (hLtIA p hp) hc2]
                    have hn10 : p ∉ circleOfFlat crsA vA1 p0 := fun h => by
                      have hpa_in_p := ((hEqOrbA1 p0 hp0 p h).1 _).mpr hpa0_10
                      exact heq0 (hOpenCyc1 MFix hMFix p hp hop1 a0 ha0_B hpa_in_p)
                    have hn11 : p ∉ circleOfFlat crsA vA1 p1 := fun h => by
                      have hpa_in_p := ((hEqOrbA1 p1 hp1 p h).1 _).mpr hpb0_11
                      exact heq1 (hOpenCyc1 MFix hMFix p hp hop1 b0_arc hb0_B hpa_in_p)
                    have hnot_u : ¬ (p ∈ circleOfFlat crsA vA0 p0 ∨ p ∈ circleOfFlat crsA vA0 p2) :=
                      fun hu => by rcases (h_act_union p).mpr hu with h0 | h1; exact hn10 h0; exact hn11 h1
                    rw [not_or] at hnot_u
                    obtain ⟨_, hcyc_eq⟩ := h_pass_port p hp hnot_u.1 hnot_u.2
                    let ap := cpucOrbitBdryArc crsA vA0 p
                    have hap_B : ap ∈ B := hFrA ▸ (hBdryArcA0 p hp hop0).1
                    have hjt_ap : jt = khCycleIdxOfPt cTop ap := hcyc_eq hop0 MFix hMFix
                    have hap_ne0 : khCycleIdxOfPt cBot ap ≠ i0 := fun hib => by
                      rcases (h_cyc_iff_3B ap hap_B).mp hib with h0 | h1
                      · exact heq0 (hjt_ap.trans h0)
                      · exact heq1 (hjt_ap.trans h1)
                    have hap_ne2 : khCycleIdxOfPt cBot ap ≠ i2 := hi02 ▸ hap_ne0
                    have hip_lt : khCycleIdxOfPt cBot ap < cBot.length :=
                      ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 ap hap_B).1
                    rw [hGlA1 p hp, hop1, hGlA0 p hp, hop0]
                    simp only [↓reduceIte]
                    change khTestBit b1 jt = khTestBit b0 (khCycleIdxOfPt cBot ap)
                    rw [hjt_ap, h_pass_head_idx ap hap_B hap_ne0 hap_ne2]
                    exact hpass_fn _ hip_lt hap_ne0 hap_ne2
            · cases hopP : cpucIsOpenOrbit crsP vP q
              · have hc1 : C1.contains (ιP q) = false := by rw [hC1_P q hq, hopP]; rfl
                have hc2 : C2.contains (ιP q) = false := by rw [hC2_P q hq, hopP]; rfl
                rw [h_setLbl_false n C1 β₁ _ _ (hLtIP q hq) hc1,
                    h_setLbl_false n C2 β₂ _ _ (hLtIP q hq) hc2,
                    hGlP1 q hq, hGlP0 q hq, hopP]
                simp
              · obtain ⟨_, _, _, _, _, hOrbAllP, _, _, _, _, _⟩ := hDataP
                obtain ⟨_, _, _, _, _, _, _, _, _, hBdryArcP⟩ := hOrbAllP vP hSubP.1
                let aq := cpucOrbitBdryArc crsP vP q
                have haq_B : aq ∈ B := hFrP ▸ (hBdryArcP q hq hopP).1
                let jt := khCycleIdxOfPt cTop aq
                by_cases heq0 : jt = j0
                · have hc1 : C1.contains (ιP q) = true := by
                    rw [hC1_P q hq, hopP]
                    simp only [Bool.true_and, decide_eq_true_eq]
                    exact heq0
                  rw [h_setLbl_true n C1 β₁ _ _ (hLtIP q hq) hc1, hGlP1 q hq, hopP]
                  simp only [↓reduceIte]
                  rw [← hj0_eq]
                  congr 1
                · have hc1 : C1.contains (ιP q) = false := by
                    rw [hC1_P q hq, hopP]
                    simp only [Bool.true_and, decide_eq_false_iff_not]
                    exact heq0
                  rw [h_setLbl_false n C1 β₁ _ _ (hLtIP q hq) hc1]
                  by_cases heq1 : jt = j1
                  · have hc2 : C2.contains (ιP q) = true := by
                      rw [hC2_P q hq, hopP]
                      simp only [Bool.true_and, decide_eq_true_eq]
                      exact heq1
                    rw [h_setLbl_true n C2 β₂ _ _ (hLtIP q hq) hc2, hGlP1 q hq, hopP]
                    simp only [↓reduceIte]
                    rw [← hj1_eq]
                    congr 1
                  · have hc2 : C2.contains (ιP q) = false := by
                      rw [hC2_P q hq, hopP]
                      simp only [Bool.true_and, decide_eq_false_iff_not]
                      exact heq1
                    rw [h_setLbl_false n C2 β₂ _ _ (hLtIP q hq) hc2,
                        hGlP1 q hq, hopP, hGlP0 q hq, hopP]
                    have haq_ne0 : khCycleIdxOfPt cBot aq ≠ i0 := fun hib => by
                      rcases (h_cyc_iff_3B aq haq_B).mp hib with h0 | h1
                      · exact heq0 h0
                      · exact heq1 h1
                    have haq_ne2 : khCycleIdxOfPt cBot aq ≠ i2 := hi02 ▸ haq_ne0
                    have hiq_lt : khCycleIdxOfPt cBot aq < cBot.length :=
                      ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 aq haq_B).1
                    simp only [↓reduceIte]
                    rw [h_pass_head_idx aq haq_B haq_ne0 haq_ne2]
                    exact hpass_fn _ hiq_lt haq_ne0 haq_ne2

        have hCpm_3B' :
            closedPairMap B M0 M1 MFix cobIdQ b0 b1 =
              if passiveOk &&
                 (if khTestBit b0 i0 then !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)
                  else !khTestBit b1 j0 && !khTestBit b1 j1)
              then 1 else 0 := hCpm_3B
        rw [hCpm_3B']
        rw [show khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) =
            khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD from rfl,
            h_khEdge_same D v v' fSrc fTgt rD hv_rD hv_set hscD]
        change _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) *
          ((if fSrc.getD P0 false then
              (if fTgt == setCircleLabelFlat n C1 true (setCircleLabelFlat n C2 false fSrc)
               then koszulSignInt v rD else 0) +
              (if fTgt == setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 true fSrc)
               then koszulSignInt v rD else 0)
            else
              if fTgt == setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 false fSrc)
              then koszulSignInt v rD else 0 : ℤ) : ℚ)
        rw [hB0]

        cases hbit0 : khTestBit b0 i0
        · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
          cases hfeq : (fTgt == setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 false fSrc))
          · have hnot : ¬ (fA1 = fA0 ∧ (passiveOk && (!khTestBit b1 j0 && !khTestBit b1 j1)) = true) := by
              rintro ⟨hf1, hrest⟩
              have hp_ok : passiveOk = true := by
                cases h : passiveOk <;> rw [h] at hrest <;> first | rfl | cases hrest
              have hj0_f : khTestBit b1 j0 = false := by
                cases h : khTestBit b1 j0 <;> rw [hp_ok, h] at hrest <;> first | rfl | cases hrest
              have hj1_f : khTestBit b1 j1 = false := by
                cases h : khTestBit b1 j1 <;> rw [hp_ok, hj0_f, h] at hrest <;> first | rfl | cases hrest
              have := beq_iff_eq.mpr ((h_lbl_3B false false).mpr ⟨hf1, hp_ok, hj0_f, hj1_f⟩)
              rw [this] at hfeq; cases hfeq
            have hne : fTgt ≠ setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 false fSrc) :=
              fun he => by rw [beq_iff_eq.mpr he] at hfeq; cases hfeq
            simp only [hne, ↓reduceIte, Int.cast_zero, mul_zero]
            by_cases hf1 : fA1 = fA0
            · have hn2 : ¬ (passiveOk && (!khTestBit b1 j0 && !khTestBit b1 j1)) = true :=
                fun hr => hnot ⟨hf1, hr⟩
              simp only [hf1, hn2, Bool.false_eq_true, ↓reduceIte, mul_zero]
            · simp only [hf1, ↓reduceIte, mul_zero]
          · have heq := beq_iff_eq.mp hfeq
            obtain ⟨hf1, hp_ok, hj0_f, hj1_f⟩ := (h_lbl_3B false false).mp heq
            have hrest : (passiveOk && (!khTestBit b1 j0 && !khTestBit b1 j1)) = true := by
              rw [hp_ok, hj0_f, hj1_f]; rfl
            simp only [heq, hf1, hrest, ↓reduceIte]
            calc
              subSign crsA vA0 r * 1 =
                  subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                rw [h_koszul_sq]
              _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                ring
        · simp only [↓reduceIte, Int.cast_add, beq_iff_eq]
          let F_TF := setCircleLabelFlat n C1 true (setCircleLabelFlat n C2 false fSrc)
          let F_FT := setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 true fSrc)
          have h_excl : ¬ (fTgt = F_TF ∧ fTgt = F_FT) := by
            rintro ⟨h1, h2⟩
            have ht := ((h_lbl_3B true false).mp h1).2.2.1
            have hf := ((h_lbl_3B false true).mp h2).2.2.1
            rw [ht] at hf; cases hf
          by_cases h1 : fTgt = F_TF
          · have hn2 : fTgt ≠ F_FT := fun h2 => h_excl ⟨h1, h2⟩
            obtain ⟨hf1, hp_ok, hj0_t, hj1_f⟩ := (h_lbl_3B true false).mp h1
            have hrest : (passiveOk && !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)) = true := by
              rw [hp_ok, hj0_t, hj1_f]; rfl
            dsimp only [F_TF, F_FT] at h1 hn2
            rw [if_pos h1, if_neg hn2, if_pos hf1, if_pos hrest]
            simp only [Int.cast_zero, add_zero]
            calc
              subSign crsA vA0 r * 1 =
                  subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                rw [h_koszul_sq]
              _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                ring
          · by_cases h2 : fTgt = F_FT
            · obtain ⟨hf1, hp_ok, hj0_f, hj1_t⟩ := (h_lbl_3B false true).mp h2
              have hrest : (passiveOk && !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)) = true := by
                rw [hp_ok, hj0_f, hj1_t]; rfl
              dsimp only [F_TF, F_FT] at h1 h2
              rw [if_neg h1, if_pos h2, if_pos hf1, if_pos hrest]
              simp only [Int.cast_zero, zero_add]
              calc
                subSign crsA vA0 r * 1 =
                    subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                  rw [h_koszul_sq]
                _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                  ring
            · have hnot : ¬ (fA1 = fA0 ∧
                  (passiveOk && !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)) = true) := by
                rintro ⟨hf1, hrest⟩
                have hp_ok : passiveOk = true := by
                  cases h : passiveOk <;> rw [h] at hrest <;> first | rfl | cases hrest
                rw [hp_ok, Bool.true_and] at hrest
                cases hb_j0 : khTestBit b1 j0 <;> cases hb_j1 : khTestBit b1 j1
                · rw [hb_j0, hb_j1] at hrest; cases hrest
                · exact h2 ((h_lbl_3B false true).mpr ⟨hf1, hp_ok, hb_j0, hb_j1⟩)
                · exact h1 ((h_lbl_3B true false).mpr ⟨hf1, hp_ok, hb_j0, hb_j1⟩)
                · rw [hb_j0, hb_j1] at hrest; cases hrest
              dsimp only [F_TF, F_FT] at h1 h2
              simp only [h1, h2, ↓reduceIte, Int.cast_zero, add_zero, mul_zero]
              by_cases hf1 : fA1 = fA0
              · have hn_r : ¬ (passiveOk && !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)) = true :=
                  fun hr => hnot ⟨hf1, hr⟩
                simp only [hf1, hn_r, Bool.false_eq_true, ↓reduceIte, mul_zero]
              · simp only [hf1, ↓reduceIte, mul_zero]

      · 
        obtain ⟨hj01_eq, hMerge_mem, hCpm_3A⟩ := hPat3A hi02
        have hscD : sameCircleFlat D v P0 P2 = false := by
          rw [hscD_eq]; simp [Ne.symm hi02]
        let Cm := circleOfFlat D v' P0
        have hCm_A : ∀ p < 4 * mA,
            Cm.contains (ιA p) =
              (cpucIsOpenOrbit crsA vA1 p &&
                decide (khCycleIdxOfPt cTop (cpucOrbitBdryArc crsA vA1 p) = j0)) := by
          intro p hp; dsimp only [Cm]; rw [← hIA_p0]; exact hC1_A_raw p hp
        have hCm_P : ∀ q < 4 * mP,
            Cm.contains (ιP q) =
              (cpucIsOpenOrbit crsP vP q &&
                decide (khCycleIdxOfPt cTop (cpucOrbitBdryArc crsP vP q) = j0)) := by
          intro q hq; dsimp only [Cm]; rw [← hIA_p0]; exact hC1_P_raw q hq

        have h_cyc_iff_3A : ∀ x ∈ B,
            khCycleIdxOfPt cTop x = j0 ↔
              (khCycleIdxOfPt cBot x = i0 ∨ khCycleIdxOfPt cBot x = i2) := by
          intro x hx
          rw [@eq_comm _ (khCycleIdxOfPt cTop x) j0,
              @eq_comm _ (khCycleIdxOfPt cBot x) i0,
              @eq_comm _ (khCycleIdxOfPt cBot x) i2,
              ← ((hMatch.2.1 M1 MFix hM1 hMFix).2.1 x hx).2.2 j0 hj0_lt,
              ← ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 x hx).2.2 i0 hi0_lt,
              ← ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 x hx).2.2 i2 hi2_lt]
          exact hMerge_mem x

        have h_lbl_3A : ∀ β : Bool,
            fTgt = setCircleLabelFlat n Cm β fSrc ↔
              fA1 = fA0 ∧ passiveOk = true ∧ khTestBit b1 j0 = β := by
          intro β
          constructor
          · intro hf_eq
            have hf_pt : ∀ x < 4 * n,
                fTgt.getD x false = (setCircleLabelFlat n Cm β fSrc).getD x false :=
              fun x _ => by rw [hf_eq]
            refine ⟨?_, ?_, ?_⟩
            · apply h_list_eq_of_getD fA1 fA0 (4 * mA) hSubA1.2.1 hSubA0.2.1
              intro p hp
              cases hop0 : cpucIsOpenOrbit crsA vA0 p
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := (hop_eq_all p hp).trans hop0
                have hcCm : Cm.contains (ιA p) = false := by rw [hCm_A p hp, hop1]; rfl
                have hpt := hf_pt (ιA p) (hLtIA p hp)
                rw [hGlA1 p hp, hop1, h_setLbl_false n Cm β _ _ (hLtIA p hp) hcCm,
                    hGlA0 p hp, hop0] at hpt
                simpa using hpt
              · rw [(hLblA1 fA1 hSubA1 p hp).2 ((hop_eq_all p hp).trans hop0),
                    (hLblA0 fA0 hSubA0 p hp).2 hop0]
            · rw [h_passOk_iff]
              intro i hi hne0 hne2
              obtain ⟨hh_B, hh_idx0, hpk_lt, hpk_op0, hpk_cyc0⟩ := hWit0 i hi
              let hk := (cBot.getD i []).headD 0
              let pk := cpucSubPortOfArc crsA hk
              have htop_ne : khCycleIdxOfPt cTop hk ≠ j0 := fun heq => by
                rcases (h_cyc_iff_3A hk hh_B).mp heq with h0 | h2
                · exact hne0 (hh_idx0 ▸ h0)
                · exact hne2 (hh_idx0 ▸ h2)
              have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
                have hpa0_pk := ((hEqOrbA0 p0 hp0 pk h).1 _).mpr hpa0_0
                have hpk_self := ((hOrbAllA vA0 hSubA0.1).1 pk hpk_lt).2.2.2.2.1
                exact hne0 (hh_idx0 ▸
                  (hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 hk hh_B hpk_self).symm.trans
                  (hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 a0 ha0_B hpa0_pk))
              have hn2 : pk ∉ circleOfFlat crsA vA0 p2 := fun h => by
                have hpa2_pk := ((hEqOrbA0 p2 hp2 pk h).1 _).mpr hpa2_2
                have hpk_self := ((hOrbAllA vA0 hSubA0.1).1 pk hpk_lt).2.2.2.2.1
                exact hne2 (hh_idx0 ▸
                  (hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 hk hh_B hpk_self).symm.trans
                  (hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 a2 ha2_B hpa2_pk))
              obtain ⟨hop_eq, _⟩ := h_pass_port pk hpk_lt hn0 hn2
              have hop1 : cpucIsOpenOrbit crsA vA1 pk = true := hop_eq.trans hpk_op0
              have hpk_self1 := ((hOrbAllA vA1 hSubA1.1).1 pk hpk_lt).2.2.2.2.1
              have hcyc1 : khCycleIdxOfPt cTop (cpucOrbitBdryArc crsA vA1 pk) =
                  khCycleIdxOfPt cTop hk :=
                hOpenCyc1 MFix hMFix pk hpk_lt hop1 hk hh_B hpk_self1
              have hcCm : Cm.contains (ιA pk) = false := by
                rw [hCm_A pk hpk_lt, hop1, hcyc1]; simp [htop_ne]
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hop1, hcyc1,
                  h_setLbl_false n Cm β _ _ (hLtIA pk hpk_lt) hcCm,
                  hGlA0 pk hpk_lt, hpk_op0, hpk_cyc0] at hpt
              simp only [↓reduceIte] at hpt
              exact hpt
            · obtain ⟨_, _, hpk_lt, hpk_op1, hpk_cyc1⟩ := hWit1 j0 hj0_lt
              let pk := cpucSubPortOfArc crsA ((cTop.getD j0 []).headD 0)
              have hcCm : Cm.contains (ιA pk) = true := by
                rw [hCm_A pk hpk_lt, hpk_op1, hpk_cyc1]; simp
              have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
              rw [hGlA1 pk hpk_lt, hpk_op1, hpk_cyc1,
                  h_setLbl_true n Cm β _ _ (hLtIA pk hpk_lt) hcCm] at hpt
              simpa using hpt
          · rintro ⟨hfA1_eq, hpass, hj0_eq⟩
            have hpass_fn := h_passOk_iff.mp hpass
            apply h_list_eq_of_getD fTgt _ (4 * n) hfTgt_len (h_setLbl_len ..)
            intro x hx
            rcases hPartD x hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
            · cases hop0 : cpucIsOpenOrbit crsA vA0 p
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = false := (hop_eq_all p hp).trans hop0
                have hcCm : Cm.contains (ιA p) = false := by rw [hCm_A p hp, hop1]; rfl
                rw [h_setLbl_false n Cm β _ _ (hLtIA p hp) hcCm,
                    hGlA1 p hp, hop1, hGlA0 p hp, hop0, hfA1_eq]
                simp
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = true := (hop_eq_all p hp).trans hop0
                let jt := khCycleIdxOfPt cTop (cpucOrbitBdryArc crsA vA1 p)
                by_cases heq0 : jt = j0
                · have hcCm : Cm.contains (ιA p) = true := by
                    rw [hCm_A p hp, hop1]
                    simp only [Bool.true_and, decide_eq_true_eq]
                    exact heq0
                  rw [h_setLbl_true n Cm β _ _ (hLtIA p hp) hcCm, hGlA1 p hp, hop1]
                  simp only [↓reduceIte]
                  rw [← hj0_eq]
                  congr 1
                · have hcCm : Cm.contains (ιA p) = false := by
                    rw [hCm_A p hp, hop1]
                    simp only [Bool.true_and, decide_eq_false_iff_not]
                    exact heq0
                  rw [h_setLbl_false n Cm β _ _ (hLtIA p hp) hcCm]
                  have hn10 : p ∉ circleOfFlat crsA vA1 p0 := fun h => by
                    have hpa_in_p := ((hEqOrbA1 p0 hp0 p h).1 _).mpr hpa0_10
                    exact heq0 (hOpenCyc1 MFix hMFix p hp hop1 a0 ha0_B hpa_in_p)
                  have hn11 : p ∉ circleOfFlat crsA vA1 p1 := fun h => by
                    have hpa_in_p := ((hEqOrbA1 p1 hp1 p h).1 _).mpr hpb0_11
                    exact heq0 ((hOpenCyc1 MFix hMFix p hp hop1 b0_arc hb0_B hpa_in_p).trans hj01_eq.symm)
                  have hnot_u : ¬ (p ∈ circleOfFlat crsA vA0 p0 ∨ p ∈ circleOfFlat crsA vA0 p2) :=
                    fun hu => by rcases (h_act_union p).mpr hu with h0 | h1; exact hn10 h0; exact hn11 h1
                  rw [not_or] at hnot_u
                  obtain ⟨_, hcyc_eq⟩ := h_pass_port p hp hnot_u.1 hnot_u.2
                  let ap := cpucOrbitBdryArc crsA vA0 p
                  have hap_B : ap ∈ B := hFrA ▸ (hBdryArcA0 p hp hop0).1
                  have hjt_ap : jt = khCycleIdxOfPt cTop ap := hcyc_eq hop0 MFix hMFix
                  have hap_ne0 : khCycleIdxOfPt cBot ap ≠ i0 := fun hib =>
                    heq0 (hjt_ap.trans ((h_cyc_iff_3A ap hap_B).mpr (Or.inl hib)))
                  have hap_ne2 : khCycleIdxOfPt cBot ap ≠ i2 := fun hib =>
                    heq0 (hjt_ap.trans ((h_cyc_iff_3A ap hap_B).mpr (Or.inr hib)))
                  have hip_lt : khCycleIdxOfPt cBot ap < cBot.length :=
                    ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 ap hap_B).1
                  rw [hGlA1 p hp, hop1, hGlA0 p hp, hop0]
                  simp only [↓reduceIte]
                  change khTestBit b1 jt = khTestBit b0 (khCycleIdxOfPt cBot ap)
                  rw [hjt_ap, h_pass_head_idx ap hap_B hap_ne0 hap_ne2]
                  exact hpass_fn _ hip_lt hap_ne0 hap_ne2
            · cases hopP : cpucIsOpenOrbit crsP vP q
              · have hcCm : Cm.contains (ιP q) = false := by rw [hCm_P q hq, hopP]; rfl
                rw [h_setLbl_false n Cm β _ _ (hLtIP q hq) hcCm,
                    hGlP1 q hq, hGlP0 q hq, hopP]
                simp
              · obtain ⟨_, _, _, _, _, hOrbAllP, _, _, _, _, _⟩ := hDataP
                obtain ⟨_, _, _, _, _, _, _, _, _, hBdryArcP⟩ := hOrbAllP vP hSubP.1
                let aq := cpucOrbitBdryArc crsP vP q
                have haq_B : aq ∈ B := hFrP ▸ (hBdryArcP q hq hopP).1
                let jt := khCycleIdxOfPt cTop aq
                by_cases heq0 : jt = j0
                · have hcCm : Cm.contains (ιP q) = true := by
                    rw [hCm_P q hq, hopP]
                    simp only [Bool.true_and, decide_eq_true_eq]
                    exact heq0
                  rw [h_setLbl_true n Cm β _ _ (hLtIP q hq) hcCm, hGlP1 q hq, hopP]
                  simp only [↓reduceIte]
                  rw [← hj0_eq]
                  congr 1
                · have hcCm : Cm.contains (ιP q) = false := by
                    rw [hCm_P q hq, hopP]
                    simp only [Bool.true_and, decide_eq_false_iff_not]
                    exact heq0
                  rw [h_setLbl_false n Cm β _ _ (hLtIP q hq) hcCm,
                      hGlP1 q hq, hopP, hGlP0 q hq, hopP]
                  have haq_ne0 : khCycleIdxOfPt cBot aq ≠ i0 := fun hib =>
                    heq0 ((h_cyc_iff_3A aq haq_B).mpr (Or.inl hib))
                  have haq_ne2 : khCycleIdxOfPt cBot aq ≠ i2 := fun hib =>
                    heq0 ((h_cyc_iff_3A aq haq_B).mpr (Or.inr hib))
                  have hiq_lt : khCycleIdxOfPt cBot aq < cBot.length :=
                    ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 aq haq_B).1
                  simp only [↓reduceIte]
                  rw [h_pass_head_idx aq haq_B haq_ne0 haq_ne2]
                  exact hpass_fn _ hiq_lt haq_ne0 haq_ne2

        have hCpm_3A' :
            closedPairMap B M0 M1 MFix cobIdQ b0 b1 =
              if passiveOk && (khTestBit b0 i0 || khTestBit b0 i2) &&
                 Bool.beq (khTestBit b1 j0) (khTestBit b0 i0 && khTestBit b0 i2)
              then 1 else 0 := hCpm_3A
        rw [hCpm_3A']
        rw [show khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) =
            khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD from rfl,
            h_khEdge_not_same D v v' fSrc fTgt rD hv_rD hv_set hscD]
        change _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) *
          ((if fSrc.getD P0 false || fSrc.getD P2 false then
              if fTgt == setCircleLabelFlat n Cm (fSrc.getD P0 false && fSrc.getD P2 false) fSrc
              then koszulSignInt v rD else 0
            else 0 : ℤ) : ℚ)
        rw [hB0, hB2]

        cases hbor : (khTestBit b0 i0 || khTestBit b0 i2)
        · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            ite_self, Int.cast_zero, mul_zero]
        · simp only [Bool.and_true, ↓reduceIte, beq_iff_eq]
          let β := khTestBit b0 i0 && khTestBit b0 i2
          by_cases hfeq : fTgt = setCircleLabelFlat n Cm β fSrc
          · obtain ⟨hf1, hp_ok, hj0_eq⟩ := (h_lbl_3A β).mp hfeq
            have hok : (passiveOk && Bool.beq (khTestBit b1 j0) β) = true := by
              rw [hp_ok, hj0_eq]; cases β <;> rfl
            dsimp only [β] at hfeq hok
            simp only [hfeq, hf1, hok, ↓reduceIte]
            calc
              subSign crsA vA0 r * 1 =
                  subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
                rw [h_koszul_sq]
              _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
                ring
          · have hnot : ¬ (fA1 = fA0 ∧ (passiveOk && Bool.beq (khTestBit b1 j0) β) = true) := by
              rintro ⟨hf1, hok⟩
              have hp_ok : passiveOk = true := by
                cases h : passiveOk <;> rw [h] at hok <;> first | rfl | cases hok
              have hb_eq : khTestBit b1 j0 = β := by
                rw [hp_ok, Bool.true_and] at hok
                dsimp only [β] at hok ⊢
                cases hx : khTestBit b1 j0 <;> cases hy : (khTestBit b0 i0 && khTestBit b0 i2) <;>
                  rw [hx, hy] at hok <;> first | rfl | cases hok
              exact hfeq ((h_lbl_3A β).mpr ⟨hf1, hp_ok, hb_eq⟩)
            dsimp only [β] at hfeq hnot
            simp only [hfeq, ↓reduceIte, Int.cast_zero, mul_zero]
            by_cases hf1 : fA1 = fA0
            · have hn_ok : ¬ (passiveOk &&
                  Bool.beq (khTestBit b1 j0) (khTestBit b0 i0 && khTestBit b0 i2)) = true :=
                fun hr => hnot ⟨hf1, hr⟩
              simp only [hf1, hn_ok, Bool.false_eq_true, ↓reduceIte, mul_zero]
            · simp only [hf1, ↓reduceIte, mul_zero]

  have h_s4 : ∀ (D : PlanarDiagram) (B : List ℕ) (colL : ℕ → Bool)
      (crsA : PlanarDiagram) (colA : ℕ → Bool)
      (objOfA : ℤ → ℕ → List Bool × List Bool) (idxOfA : List Bool × List Bool → ℕ)
      (crsP : PlanarDiagram) (colP : ℕ → Bool)
      (objOfP : ℤ → ℕ → List Bool × List Bool) (idxOfP : List Bool × List Bool → ℕ)
      (ιA ιP rOf : ℕ → ℕ) (V : List Bool → List Bool → List Bool)
      (vA0 fA0 fA1 vP fP fSrc fTgt : List Bool) (b0 b1 r : ℕ),
      SideCtx D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V →
      r < crsA.length →
      vA0.getD r false = false →
      sameCircleFlat crsA vA0 (4 * r) (4 * r + 2) = true →
      let vA1 := vA0.set r true
      GluedLabeling D crsA crsP ιA ιP vA0 fA0 vP fP b0 fSrc →
      GluedLabeling D crsA crsP ιA ιP vA1 fA1 vP fP b1 fTgt →
      let M0 := cpucSubMatching crsA vA0
      let M1 := cpucSubMatching crsA vA1
      let MFix := cpucSubMatching crsP vP
      let v := V vA0 vP
      let v' := V vA1 vP
      closedPairMap B M0 M1 MFix
        (fun m => (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ)) b0 b1 =
        subSign crsA vA0 r * (koszulSignInt v (rOf r) : ℚ) *
          (khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) : ℚ) := by
    intro D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V
      vA0 fA0 fA1 vP fP fSrc fTgt b0 b1 r
      hCtx hr hvA0_r hscA vA1 hGl0 hGl1 M0 M1 MFix v v'
    let mA := crsA.length
    let mP := crsP.length
    let n := D.length
    let rD := rOf r
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    let P0 := 4 * rD
    let P1 := 4 * rD + 1
    let P2 := 4 * rD + 2
    have hp0 : p0 < 4 * mA := by dsimp [p0, mA]; omega
    have hp1 : p1 < 4 * mA := by dsimp [p1, mA]; omega
    have hp2 : p2 < 4 * mA := by dsimp [p2, mA]; omega

    have hCtx_keep := hCtx
    obtain ⟨hDC, _, hDataA, hDataP, hMatch, hFrA, hFrP, hMatchA, hMatchP,
            hLtIA, _, hLtIP, _, _, hPartD, hROf, hV⟩ := hCtx_keep
    obtain ⟨hfSrc_len, hSubA0, hSubP, hb0_lt, hGlA0, hGlP0⟩ := hGl0
    obtain ⟨hfTgt_len, hSubA1, _, hb1_lt, hGlA1, hGlP1⟩ := hGl1
    have hrD : rD < n := (hROf r hr).1
    have hIA_p0 : ιA p0 = P0 := by have := (hROf r hr).2 0 (by decide); dsimp [p0, P0]; omega
    have hIA_p1 : ιA p1 = P1 := (hROf r hr).2 1 (by decide)
    have hIA_p2 : ιA p2 = P2 := (hROf r hr).2 2 (by decide)

    obtain ⟨_, hv_r, _, _, _⟩ := hV vA0 vP hSubA0.1 hSubP.1
    have hv_rD : v.getD rD false = false := (hv_r r hr).1.trans hvA0_r
    have hv_set : v.set rD true = v' := (hv_r r hr).2
    have hM0 : IsBipartiteMatching B colL M0 := hMatchA vA0 hSubA0.1
    have hMFix : IsBipartiteMatching B colL MFix := hMatchP vP hSubP.1

    obtain ⟨hOpenF0, _, hSymmA0, hEqOrbA0, hBdryA0, hLblA0, _⟩ :=
      h_sub_props crsA colA objOfA idxOfA B hDataA hFrA vA0 hSubA0.1
    obtain ⟨hOpenF1, _, hSymmA1, hEqOrbA1, hBdryA1, hLblA1, _⟩ :=
      h_sub_props crsA colA objOfA idxOfA B hDataA hFrA vA1 hSubA1.1

    obtain ⟨hOpenCyc0, hWit0, hClMem0, hOpMem0⟩ :=
      h_glued_toolkit D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V
        hCtx vA0 vP hSubA0.1 hSubP.1
    obtain ⟨hOpenCyc1, hWit1, hClMem1, hOpMem1⟩ :=
      h_glued_toolkit D B colL crsA colA objOfA idxOfA crsP colP objOfP idxOfP ιA ιP rOf V
        hCtx vA1 vP hSubA1.1 hSubP.1

    obtain ⟨_, _, _, _, _, hOrbAllA, hSurgAllA, _, _, _, _⟩ := hDataA
    obtain ⟨_, _, _, _, _, _, _, _, _, hBdryArcA0⟩ := hOrbAllA vA0 hSubA0.1
    obtain ⟨hPassA, _, hSplitA⟩ := hSurgAllA vA0 r hSubA0.1 hr hvA0_r
    obtain ⟨hM10_raw, hscA1_01, hc0_iff, hSplitCl, hSplitOp⟩ := hSplitA hscA
    have hM10_sub : cpucSubMatching crsA vA1 = cpucSubMatching crsA vA0 := hM10_raw
    have hM10 : M1 = M0 := hM10_raw
    rw [hM10_sub] at hb1_lt hGlA1 hGlP1 hOpMem1 hWit1

    let cBot := khCyclesOfMatchings M0 MFix
    let c1 := circleOfFlat crsA vA1 p0
    let c2 := circleOfFlat crsA vA1 p1
    have hp2_in0 : p2 ∈ circleOfFlat crsA vA0 p0 := List.contains_iff_mem.mp hscA

    have hc12_disj : ∀ x ∈ c1, x ∉ c2 := by
      intro x hx1 hx2
      have hp1_in_c1 : p1 ∈ c1 :=
        ((hEqOrbA1 p0 hp0 x hx1).1 p1).mp ((hSymmA1 p1 hp1 x (by
          exact (((hOrbAllA vA1 hSubA1.1).1 p0 hp0).2.2.2.2.2.1 x hx1).1)).mp hx2)
      have hc := List.contains_iff_mem.mpr hp1_in_c1
      change sameCircleFlat crsA vA1 p0 p1 = true at hc
      rw [hscA1_01] at hc; cases hc

    have h_pass_port : ∀ p < 4 * mA,
        p ∉ circleOfFlat crsA vA0 p0 →
        cpucIsOpenOrbit crsA vA1 p = cpucIsOpenOrbit crsA vA0 p ∧
        (cpucIsOpenOrbit crsA vA0 p = true →
          khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
            (cpucOrbitBdryArc crsA vA1 p) =
          khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
            (cpucOrbitBdryArc crsA vA0 p)) := by
      intro p hp hn0
      have hn2 : p ∉ circleOfFlat crsA vA0 p2 :=
        fun hp_in2 => hn0 (((hEqOrbA0 p0 hp0 p2 hp2_in0).1 p).mp hp_in2)
      have hm_iff := hPassA p hp hn0 hn2
      have hop_eq : cpucIsOpenOrbit crsA vA1 p = cpucIsOpenOrbit crsA vA0 p := by
        cases hop0 : cpucIsOpenOrbit crsA vA0 p
        · exact (hOpenF1 p hp).mpr (fun x hx => (hOpenF0 p hp).mp hop0 x ((hm_iff x).mp hx))
        · cases hop1 : cpucIsOpenOrbit crsA vA1 p
          · exfalso
            have hf0 := (hOpenF0 p hp).mpr (fun x hx => (hOpenF1 p hp).mp hop1 x ((hm_iff x).mpr hx))
            rw [hf0] at hop0; cases hop0
          · rfl
      refine ⟨hop_eq, fun hop0 => ?_⟩
      obtain ⟨ha_fr, hpa_in0⟩ := hBdryArcA0 p hp hop0
      have ha_B : cpucOrbitBdryArc crsA vA0 p ∈ B := hFrA ▸ ha_fr
      have hpa_in1 := (hm_iff _).mpr hpa_in0
      have hc1 := hOpenCyc1 MFix hMFix p hp (hop_eq.trans hop0) _ ha_B hpa_in1
      rwa [hM10_sub] at hc1

    have h_guard : (!(r < crsA.length) || vA0.getD r false || !(vA1 == vA0.set r true)) = false := by
      have hbeq : (vA1 == vA0.set r true) = true := beq_iff_eq.mpr rfl
      rw [hvA0_r, hbeq]
      simp [hr]
    let sgnInt : ℤ :=
      if (((vA0.take r).filter (fun b => b)).length +
          ((crsA.take r).filter (fun c => !crossingIsPos c)).length) % 2 == 0 then 1 else -1
    have h_sgn_rat : (sgnInt : ℚ) = subSign crsA vA0 r := by
      dsimp only [sgnInt, subSign]
      split_ifs <;> norm_num
    have h_cond_sgn : ∀ c : Bool,
        ((if c then sgnInt else 0 : ℤ) : ℚ) = subSign crsA vA0 r * (if c then 1 else 0) := by
      intro c
      cases c <;> simp [h_sgn_rat]

    cases ho0 : cpucIsOpenOrbit crsA vA0 p0
    · 
      have ho0_raw : cpucIsOpenOrbit crsA vA0 (4 * r) = false := ho0
      obtain ⟨hop1_0, hop1_1⟩ := hSplitCl ho0
      have hscD : sameCircleFlat D v P0 P2 = true := by
        change (circleOfFlat D v P0).contains P2 = true
        rw [← hIA_p0, ← hIA_p2, (hClMem0 p0 hp0 ho0).1 p2 hp2]
        exact hscA
      have hB0 : fSrc.getD P0 false = fA0.getD p0 false := by
        rw [← hIA_p0, hGlA0 p0 hp0, ho0]; rfl

      let C1 := circleOfFlat D v' P0
      let C2 := circleOfFlat D v' P1
      have hC1_A : ∀ p < 4 * mA, C1.contains (ιA p) = c1.contains p := by
        intro p hp; dsimp only [C1, c1]; rw [← hIA_p0]; exact (hClMem1 p0 hp0 hop1_0).1 p hp
      have hC1_P : ∀ q < 4 * mP, C1.contains (ιP q) = false := by
        intro q hq; dsimp only [C1]; rw [← hIA_p0]; exact (hClMem1 p0 hp0 hop1_0).2 q hq
      have hC2_A : ∀ p < 4 * mA, C2.contains (ιA p) = c2.contains p := by
        intro p hp; dsimp only [C2, c2]; rw [← hIA_p1]; exact (hClMem1 p1 hp1 hop1_1).1 p hp
      have hC2_P : ∀ q < 4 * mP, C2.contains (ιP q) = false := by
        intro q hq; dsimp only [C2]; rw [← hIA_p1]; exact (hClMem1 p1 hp1 hop1_1).2 q hq

      have h_lbl_S1 : ∀ β₁ β₂ : Bool,
          fTgt = setCircleLabelFlat n C1 β₁ (setCircleLabelFlat n C2 β₂ fSrc) ↔
            fA1 = setCircleLabelFlat mA c1 β₁ (setCircleLabelFlat mA c2 β₂ fA0) ∧ b0 = b1 := by
        intro β₁ β₂
        constructor
        · intro hf_eq
          have hf_pt : ∀ x < 4 * n,
              fTgt.getD x false =
                (setCircleLabelFlat n C1 β₁ (setCircleLabelFlat n C2 β₂ fSrc)).getD x false :=
            fun x _ => by rw [hf_eq]
          refine ⟨?_, ?_⟩
          · apply h_list_eq_of_getD fA1 _ (4 * mA) hSubA1.2.1 (h_setLbl_len ..)
            intro p hp
            cases hc1p : c1.contains p
            · rw [h_setLbl_false mA c1 β₁ _ p hp hc1p]
              cases hc2p : c2.contains p
              · rw [h_setLbl_false mA c2 β₂ fA0 p hp hc2p]
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := by
                  intro hin
                  rcases (hc0_iff p).mp hin with h1 | h2
                  · have := List.contains_iff_mem.mpr h1; rw [hc1p] at this; cases this
                  · have := List.contains_iff_mem.mpr h2; rw [hc2p] at this; cases this
                obtain ⟨hop_eq, _⟩ := h_pass_port p hp hn0
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 := hop_eq.trans hop0
                  have hpt := hf_pt (ιA p) (hLtIA p hp)
                  rw [hGlA1 p hp, hop1,
                      h_setLbl_false n C1 β₁ _ _ (hLtIA p hp) ((hC1_A p hp).trans hc1p),
                      h_setLbl_false n C2 β₂ _ _ (hLtIA p hp) ((hC2_A p hp).trans hc2p),
                      hGlA0 p hp, hop0] at hpt
                  simpa using hpt
                · rw [(hLblA1 fA1 hSubA1 p hp).2 (hop_eq.trans hop0),
                      (hLblA0 fA0 hSubA0 p hp).2 hop0]
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                  (hEqOrbA1 p1 hp1 p (List.contains_iff_mem.mp hc2p)).2.trans hop1_1
                have hpt := hf_pt (ιA p) (hLtIA p hp)
                rw [hGlA1 p hp, hop1,
                    h_setLbl_false n C1 β₁ _ _ (hLtIA p hp) ((hC1_A p hp).trans hc1p),
                    h_setLbl_true n C2 β₂ _ _ (hLtIA p hp) ((hC2_A p hp).trans hc2p)] at hpt
                rw [h_setLbl_true mA c2 β₂ fA0 p hp hc2p]
                simpa using hpt
            · have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                (hEqOrbA1 p0 hp0 p (List.contains_iff_mem.mp hc1p)).2.trans hop1_0
              have hpt := hf_pt (ιA p) (hLtIA p hp)
              rw [hGlA1 p hp, hop1,
                  h_setLbl_true n C1 β₁ _ _ (hLtIA p hp) ((hC1_A p hp).trans hc1p)] at hpt
              rw [h_setLbl_true mA c1 β₁ _ p hp hc1p]
              simpa using hpt
          · rw [h_bits_ext cBot.length b0 b1 hb0_lt hb1_lt]
            intro k hk
            obtain ⟨_, _, hpk_lt, hpk_op0, hpk_cyc0⟩ := hWit0 k hk
            let pk := cpucSubPortOfArc crsA ((cBot.getD k []).headD 0)
            have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
              have := (hEqOrbA0 p0 hp0 pk h).2.trans ho0
              rw [hpk_op0] at this; cases this
            have hc1k : c1.contains pk = false := by
              cases hc : c1.contains pk
              · rfl
              · exfalso; exact hn0 ((hc0_iff pk).mpr (Or.inl (List.contains_iff_mem.mp hc)))
            have hc2k : c2.contains pk = false := by
              cases hc : c2.contains pk
              · rfl
              · exfalso; exact hn0 ((hc0_iff pk).mpr (Or.inr (List.contains_iff_mem.mp hc)))
            obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port pk hpk_lt hn0
            have hop1 := hop_eq.trans hpk_op0
            have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
            rw [hGlA1 pk hpk_lt, hop1, hcyc_eq hpk_op0, hpk_cyc0,
                h_setLbl_false n C1 β₁ _ _ (hLtIA pk hpk_lt) ((hC1_A pk hpk_lt).trans hc1k),
                h_setLbl_false n C2 β₂ _ _ (hLtIA pk hpk_lt) ((hC2_A pk hpk_lt).trans hc2k),
                hGlA0 pk hpk_lt, hpk_op0, hpk_cyc0] at hpt
            simpa using hpt.symm
        · rintro ⟨hfA1_eq, rfl⟩
          apply h_list_eq_of_getD fTgt _ (4 * n) hfTgt_len (h_setLbl_len ..)
          intro x hx
          rcases hPartD x hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · cases hc1p : c1.contains p
            · rw [h_setLbl_false n C1 β₁ _ _ (hLtIA p hp) ((hC1_A p hp).trans hc1p)]
              cases hc2p : c2.contains p
              · rw [h_setLbl_false n C2 β₂ _ _ (hLtIA p hp) ((hC2_A p hp).trans hc2p)]
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := by
                  intro hin
                  rcases (hc0_iff p).mp hin with h1 | h2
                  · have := List.contains_iff_mem.mpr h1; rw [hc1p] at this; cases this
                  · have := List.contains_iff_mem.mpr h2; rw [hc2p] at this; cases this
                obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port p hp hn0
                rw [hGlA1 p hp, hGlA0 p hp, hop_eq]
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                    h_setLbl_false mA c1 β₁ _ p hp hc1p,
                    h_setLbl_false mA c2 β₂ fA0 p hp hc2p]
                · simp only [↓reduceIte]
                  rw [hcyc_eq hop0]
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                  (hEqOrbA1 p1 hp1 p (List.contains_iff_mem.mp hc2p)).2.trans hop1_1
                rw [h_setLbl_true n C2 β₂ _ _ (hLtIA p hp) ((hC2_A p hp).trans hc2p),
                    hGlA1 p hp, hop1]
                simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                  h_setLbl_false mA c1 β₁ _ p hp hc1p,
                  h_setLbl_true mA c2 β₂ fA0 p hp hc2p]
            · have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                (hEqOrbA1 p0 hp0 p (List.contains_iff_mem.mp hc1p)).2.trans hop1_0
              rw [h_setLbl_true n C1 β₁ _ _ (hLtIA p hp) ((hC1_A p hp).trans hc1p),
                  hGlA1 p hp, hop1]
              simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                h_setLbl_true mA c1 β₁ _ p hp hc1p]
          · rw [h_setLbl_false n C1 β₁ _ _ (hLtIP q hq) (hC1_P q hq),
                h_setLbl_false n C2 β₂ _ _ (hLtIP q hq) (hC2_P q hq),
                hGlP1 q hq, hGlP0 q hq]

      rw [show khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) =
          khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD from rfl,
          h_khEdge_same D v v' fSrc fTgt rD hv_rD hv_set hscD]
      change _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) *
        ((if fSrc.getD P0 false then
            (if fTgt == setCircleLabelFlat n C1 true (setCircleLabelFlat n C2 false fSrc)
             then koszulSignInt v rD else 0) +
            (if fTgt == setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 true fSrc)
             then koszulSignInt v rD else 0)
          else
            if fTgt == setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 false fSrc)
            then koszulSignInt v rD else 0 : ℤ) : ℚ)
      rw [hB0]

      have h_ind_match : ∀ β₁ β₂ : Bool,
          closedPairMap B M0 M0 MFix
            (fun m => if (fA1 == setCircleLabelFlat mA c1 β₁ (setCircleLabelFlat mA c2 β₂ fA0)) &&
              Nat.beq m 0 then 1 else 0) b0 b1 =
          if fTgt == setCircleLabelFlat n C1 β₁ (setCircleLabelFlat n C2 β₂ fSrc) then 1 else 0 := by
        intro β₁ β₂
        rw [h_pat1_ind B colL M0 MFix b0 b1 _ hMatch hM0 hMFix hb0_lt hb1_lt]
        simp only [beq_iff_eq, ← h_lbl_S1 β₁ β₂]

      cases hfp0 : fA0.getD p0 false
      · have hfp0_raw : fA0.getD (4 * r) false = false := hfp0
        have h_sub_m : ∀ m : ℕ,
            (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ) =
              subSign crsA vA0 r *
                (if (fA1 == setCircleLabelFlat mA c1 false (setCircleLabelFlat mA c2 false fA0)) &&
                  Nat.beq m 0 then 1 else 0) := by
          intro m
          have h_int : cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m =
              if !Nat.beq m 0 then 0
              else if fA1 == setCircleLabelFlat mA c1 false (setCircleLabelFlat mA c2 false fA0)
              then sgnInt else 0 := by
            unfold cpucSubEdgeCoeff
            dsimp only
            simp only [h_guard, hscA, ho0_raw, hfp0_raw, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [h_int]
          cases hm : Nat.beq m 0
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true, h_cond_sgn]
        rw [funext h_sub_m, h_cpm_smul, hM10, h_ind_match false false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hfeq : (fTgt == setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 false fSrc))
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
        · simp only [↓reduceIte]
          calc
            subSign crsA vA0 r * 1 =
                subSign crsA vA0 r * ((koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ)) := by
              rw [h_koszul_sq]
            _ = subSign crsA vA0 r * (koszulSignInt v rD : ℚ) * (koszulSignInt v rD : ℚ) := by
              ring
      · have hfp0_raw : fA0.getD (4 * r) false = true := hfp0
        have h_sub_m : ∀ m : ℕ,
            (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ) =
              subSign crsA vA0 r *
                ((if (fA1 == setCircleLabelFlat mA c1 true (setCircleLabelFlat mA c2 false fA0)) &&
                    Nat.beq m 0 then 1 else 0) +
                 (if (fA1 == setCircleLabelFlat mA c1 false (setCircleLabelFlat mA c2 true fA0)) &&
                    Nat.beq m 0 then 1 else 0)) := by
          intro m
          have h_int : cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m =
              if !Nat.beq m 0 then 0
              else
                (if fA1 == setCircleLabelFlat mA c1 true (setCircleLabelFlat mA c2 false fA0)
                 then sgnInt else 0) +
                (if fA1 == setCircleLabelFlat mA c1 false (setCircleLabelFlat mA c2 true fA0)
                 then sgnInt else 0) := by
            unfold cpucSubEdgeCoeff
            dsimp only
            simp only [h_guard, hscA, ho0_raw, hfp0_raw, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [h_int]
          cases hm : Nat.beq m 0
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
              Int.cast_add, h_cond_sgn, mul_add]
        rw [funext h_sub_m, h_cpm_smul, hM10, h_cpm_add,
            h_ind_match true false, h_ind_match false true]
        simp only [↓reduceIte, Int.cast_add]
        have hsq := h_koszul_sq v rD
        cases (fTgt == setCircleLabelFlat n C1 true (setCircleLabelFlat n C2 false fSrc)) <;>
          cases (fTgt == setCircleLabelFlat n C1 false (setCircleLabelFlat n C2 true fSrc)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, add_zero, zero_add, mul_zero]
        · linear_combination -subSign crsA vA0 r * hsq
        · linear_combination -subSign crsA vA0 r * hsq
        · linear_combination -2 * subSign crsA vA0 r * hsq

    · 
      have ho0_raw : cpucIsOpenOrbit crsA vA0 (4 * r) = true := ho0
      have hop_ne := hSplitOp ho0
      let pClosed := if !cpucIsOpenOrbit crsA vA1 p0 then p0 else p1
      let pOpen := if !cpucIsOpenOrbit crsA vA1 p0 then p1 else p0
      let cClosed := circleOfFlat crsA vA1 pClosed
      let cOpen := circleOfFlat crsA vA1 pOpen
      have hcClosed_def : cClosed = if !cpucIsOpenOrbit crsA vA1 p0 then c1 else c2 := by
        dsimp [cClosed, pClosed, c1, c2]; split_ifs <;> rfl
      have hcOpen_def : cOpen = if !cpucIsOpenOrbit crsA vA1 p0 then c2 else c1 := by
        dsimp [cOpen, pOpen, c1, c2]; split_ifs <;> rfl
      have hpCl_lt : pClosed < 4 * mA := by dsimp [pClosed]; split_ifs <;> assumption
      have hpOp_lt : pOpen < 4 * mA := by dsimp [pOpen]; split_ifs <;> assumption
      have hop_cl : cpucIsOpenOrbit crsA vA1 pClosed = false := by
        dsimp [pClosed]
        cases h0' : cpucIsOpenOrbit crsA vA1 p0 <;> cases h1' : cpucIsOpenOrbit crsA vA1 p1
        · exfalso; exact hop_ne (h0'.trans h1'.symm)
        · simp [h0']
        · simp [h1']
        · exfalso; exact hop_ne (h0'.trans h1'.symm)
      have hop_op : cpucIsOpenOrbit crsA vA1 pOpen = true := by
        dsimp [pOpen]
        cases h0' : cpucIsOpenOrbit crsA vA1 p0 <;> cases h1' : cpucIsOpenOrbit crsA vA1 p1
        · exfalso; exact hop_ne (h0'.trans h1'.symm)
        · simp [h1']
        · simp [h0']
        · exfalso; exact hop_ne (h0'.trans h1'.symm)
      have hc0_cl_op : ∀ x : ℕ, x ∈ circleOfFlat crsA vA0 p0 ↔ x ∈ cClosed ∨ x ∈ cOpen := by
        intro x
        have hx0 : x ∈ circleOfFlat crsA vA0 p0 ↔ x ∈ c1 ∨ x ∈ c2 := hc0_iff x
        rw [hx0, hcClosed_def, hcOpen_def]
        cases cpucIsOpenOrbit crsA vA1 p0 <;> simp [or_comm]
      have hcl_op_disj : ∀ x ∈ cClosed, x ∉ cOpen := by
        rw [hcClosed_def, hcOpen_def]
        cases cpucIsOpenOrbit crsA vA1 p0
        · exact hc12_disj
        · intro x hx2 hx1; exact hc12_disj x hx1 hx2

      let a_act := cpucOrbitBdryArc crsA vA0 p0
      let k := khCycleIdxOfPt (khCyclesOfMatchings M0 M0) a_act
      let iAct := khCycleIdxOfPt cBot a_act
      obtain ⟨ha_fr, hpa_in0⟩ := hBdryArcA0 p0 hp0 ho0
      have ha_act_B : a_act ∈ B := hFrA ▸ ha_fr
      have hpa_in_op : cpucSubPortOfArc crsA a_act ∈ cOpen := by
        rcases (hc0_cl_op _).mp hpa_in0 with hcl | hop
        · exfalso
          exact (hOpenF1 pClosed hpCl_lt).mp hop_cl _ hcl (hBdryA1 a_act ha_act_B).2.2.1
        · exact hop

      obtain ⟨hiAct_lt, hC0_A, _⟩ := hOpMem0 p0 hp0 ho0 a_act ha_act_B hpa_in0
      have hpa_in2 : cpucSubPortOfArc crsA a_act ∈ circleOfFlat crsA vA0 p2 :=
        ((hEqOrbA0 p0 hp0 p2 hp2_in0).1 _).mpr hpa_in0
      have hop0_p2 : cpucIsOpenOrbit crsA vA0 p2 = true :=
        (hEqOrbA0 p0 hp0 p2 hp2_in0).2.trans ho0
      have hcyc_p2 :
          khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
            (cpucOrbitBdryArc crsA vA0 p2) =
          khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
            a_act :=
        hOpenCyc0 MFix hMFix p2 hp2 hop0_p2 a_act ha_act_B hpa_in2
      have hscD : sameCircleFlat D v P0 P2 = true := by
        change (circleOfFlat D v P0).contains P2 = true
        rw [← hIA_p0, ← hIA_p2, hC0_A p2 hp2, hop0_p2, hcyc_p2]; simp
      have hB0 : fSrc.getD P0 false = khTestBit b0 iAct := by
        rw [← hIA_p0, hGlA0 p0 hp0, ho0]; rfl

      let C_cl := circleOfFlat D v' (ιA pClosed)
      let C_op := circleOfFlat D v' (ιA pOpen)
      obtain ⟨hCcl_A, hCcl_P⟩ := hClMem1 pClosed hpCl_lt hop_cl
      obtain ⟨_, hCop_A_raw, hCop_P_raw⟩ := hOpMem1 pOpen hpOp_lt hop_op a_act ha_act_B hpa_in_op
      have hCop_A : ∀ p < 4 * mA,
          C_op.contains (ιA p) =
            (cpucIsOpenOrbit crsA vA1 p &&
              decide (khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA1 p) = iAct)) := by
        intro p hp; exact hCop_A_raw p hp
      have hCop_P : ∀ q < 4 * mP,
          C_op.contains (ιP q) =
            (cpucIsOpenOrbit crsP vP q &&
              decide (khCycleIdxOfPt cBot (cpucOrbitBdryArc crsP vP q) = iAct)) := by
        intro q hq; exact hCop_P_raw q hq

      have hC_disj : ∀ x ∈ C_cl, x ∉ C_op := by
        intro x hx_cl hx_op
        have hx_lt : x < 4 * n :=
          ((hDC.2.2.2.2.2.1 v' (ιA pClosed) (hLtIA pClosed hpCl_lt)).2.1 x hx_cl).1
        rcases hPartD x hx_lt with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · have hc_cl := (hCcl_A p hp).symm.trans (List.contains_iff_mem.mpr hx_cl)
          have hop1_p : cpucIsOpenOrbit crsA vA1 p = false :=
            (hEqOrbA1 pClosed hpCl_lt p (List.contains_iff_mem.mp hc_cl)).2.trans hop_cl
          have hc_op := List.contains_iff_mem.mpr hx_op
          rw [hCop_A p hp, hop1_p] at hc_op; cases hc_op
        · have hc_cl := List.contains_iff_mem.mpr hx_cl
          rw [hCcl_P q hq] at hc_cl; cases hc_cl

      have h_lbl_S2 : ∀ β_cl β_op : Bool,
          fTgt = setCircleLabelFlat n C_cl β_cl (setCircleLabelFlat n C_op β_op fSrc) ↔
            fA1 = setCircleLabelFlat mA cOpen false (setCircleLabelFlat mA cClosed β_cl fA0) ∧
            khTestBit b1 iAct = β_op ∧
            (∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
        intro β_cl β_op
        constructor
        · intro hf_eq
          have hf_pt : ∀ x < 4 * n,
              fTgt.getD x false =
                (setCircleLabelFlat n C_cl β_cl (setCircleLabelFlat n C_op β_op fSrc)).getD x false :=
            fun x _ => by rw [hf_eq]
          refine ⟨?_, ?_, ?_⟩
          · apply h_list_eq_of_getD fA1 _ (4 * mA) hSubA1.2.1 (h_setLbl_len ..)
            intro p hp
            cases hc_op : cOpen.contains p
            · rw [h_setLbl_false mA cOpen false _ p hp hc_op]
              cases hc_cl : cClosed.contains p
              · rw [h_setLbl_false mA cClosed β_cl fA0 p hp hc_cl]
                have hn0 : p ∉ circleOfFlat crsA vA0 p0 := by
                  intro hin
                  rcases (hc0_cl_op p).mp hin with h1 | h2
                  · have := List.contains_iff_mem.mpr h1; rw [hc_cl] at this; cases this
                  · have := List.contains_iff_mem.mpr h2; rw [hc_op] at this; cases this
                obtain ⟨hop_eq, _⟩ := h_pass_port p hp hn0
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 := hop_eq.trans hop0
                  have hcCop : C_op.contains (ιA p) = false := by
                    dsimp [C_op]; rw [hCop_A p hp, hop1]; rfl
                  have hpt := hf_pt (ιA p) (hLtIA p hp)
                  rw [hGlA1 p hp, hop1,
                      h_setLbl_false n C_cl β_cl _ _ (hLtIA p hp) ((hCcl_A p hp).trans hc_cl),
                      h_setLbl_false n C_op β_op _ _ (hLtIA p hp) hcCop,
                      hGlA0 p hp, hop0] at hpt
                  simpa using hpt
                · rw [(hLblA1 fA1 hSubA1 p hp).2 (hop_eq.trans hop0),
                      (hLblA0 fA0 hSubA0 p hp).2 hop0]
              · have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                  (hEqOrbA1 pClosed hpCl_lt p (List.contains_iff_mem.mp hc_cl)).2.trans hop_cl
                have hpt := hf_pt (ιA p) (hLtIA p hp)
                rw [hGlA1 p hp, hop1,
                    h_setLbl_true n C_cl β_cl _ _ (hLtIA p hp) ((hCcl_A p hp).trans hc_cl)] at hpt
                rw [h_setLbl_true mA cClosed β_cl fA0 p hp hc_cl]
                simpa using hpt
            · have hop1 : cpucIsOpenOrbit crsA vA1 p = true :=
                (hEqOrbA1 pOpen hpOp_lt p (List.contains_iff_mem.mp hc_op)).2.trans hop_op
              rw [h_setLbl_true mA cOpen false _ p hp hc_op, (hLblA1 fA1 hSubA1 p hp).2 hop1]
          · obtain ⟨_, _, hpk_lt, hpk_op1, hpk_cyc1⟩ := hWit1 iAct hiAct_lt
            let pk := cpucSubPortOfArc crsA ((cBot.getD iAct []).headD 0)
            have hc_cl : C_cl.contains (ιA pk) = false := by
              dsimp [C_cl]; rw [hCcl_A pk hpk_lt]
              cases hc : cClosed.contains pk
              · rfl
              · exfalso
                have := (hEqOrbA1 pClosed hpCl_lt pk (List.contains_iff_mem.mp hc)).2.trans hop_cl
                rw [hpk_op1] at this; cases this
            have hc_op : C_op.contains (ιA pk) = true := by
              dsimp [C_op]; rw [hCop_A pk hpk_lt, hpk_op1, hpk_cyc1]; simp
            have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
            rw [hGlA1 pk hpk_lt, hpk_op1, hpk_cyc1,
                h_setLbl_false n C_cl β_cl _ _ (hLtIA pk hpk_lt) hc_cl,
                h_setLbl_true n C_op β_op _ _ (hLtIA pk hpk_lt) hc_op] at hpt
            simpa using hpt
          · intro i hi hne
            obtain ⟨_, _, hpk_lt, hpk_op0, hpk_cyc0⟩ := hWit0 i hi
            let pk := cpucSubPortOfArc crsA ((cBot.getD i []).headD 0)
            have hn0 : pk ∉ circleOfFlat crsA vA0 p0 := fun h => by
              have hpa_pk := ((hEqOrbA0 p0 hp0 pk h).1 _).mpr hpa_in0
              exact hne (hpk_cyc0 ▸ hOpenCyc0 MFix hMFix pk hpk_lt hpk_op0 a_act ha_act_B hpa_pk)
            obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port pk hpk_lt hn0
            have hop1 := hop_eq.trans hpk_op0
            have hc_cl : C_cl.contains (ιA pk) = false := by
              dsimp [C_cl]; rw [hCcl_A pk hpk_lt]
              cases hc : cClosed.contains pk
              · rfl
              · exfalso; exact hn0 ((hc0_cl_op pk).mpr (Or.inl (List.contains_iff_mem.mp hc)))
            have hc_op : C_op.contains (ιA pk) = false := by
              dsimp [C_op]; rw [hCop_A pk hpk_lt, hop1, hcyc_eq hpk_op0, hpk_cyc0]; simp [hne]
            have hpt := hf_pt (ιA pk) (hLtIA pk hpk_lt)
            rw [hGlA1 pk hpk_lt, hop1, hcyc_eq hpk_op0, hpk_cyc0,
                h_setLbl_false n C_cl β_cl _ _ (hLtIA pk hpk_lt) hc_cl,
                h_setLbl_false n C_op β_op _ _ (hLtIA pk hpk_lt) hc_op,
                hGlA0 pk hpk_lt, hpk_op0, hpk_cyc0] at hpt
            simpa using hpt
        · rintro ⟨hfA1_eq, hb1_act, hb_pass⟩
          apply h_list_eq_of_getD fTgt _ (4 * n) hfTgt_len (h_setLbl_len ..)
          intro x hx
          rcases hPartD x hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
          · cases hc_cl : cClosed.contains p
            · rw [h_setLbl_false n C_cl β_cl _ _ (hLtIA p hp) ((hCcl_A p hp).trans hc_cl)]
              cases hc_op : cOpen.contains p
              · have hn0 : p ∉ circleOfFlat crsA vA0 p0 := by
                  intro hin
                  rcases (hc0_cl_op p).mp hin with h1 | h2
                  · have := List.contains_iff_mem.mpr h1; rw [hc_cl] at this; cases this
                  · have := List.contains_iff_mem.mpr h2; rw [hc_op] at this; cases this
                obtain ⟨hop_eq, hcyc_eq⟩ := h_pass_port p hp hn0
                cases hop0 : cpucIsOpenOrbit crsA vA0 p
                · have hop1 := hop_eq.trans hop0
                  have hcCop : C_op.contains (ιA p) = false := by
                    dsimp [C_op]; rw [hCop_A p hp, hop1]; rfl
                  rw [h_setLbl_false n C_op β_op _ _ (hLtIA p hp) hcCop,
                      hGlA1 p hp, hop1, hGlA0 p hp, hop0]
                  simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                    h_setLbl_false mA cOpen false _ p hp hc_op,
                    h_setLbl_false mA cClosed β_cl fA0 p hp hc_cl]
                · have hop1 := hop_eq.trans hop0
                  let idx_p := khCycleIdxOfPt cBot (cpucOrbitBdryArc crsA vA0 p)
                  obtain ⟨ha_p_fr, _⟩ := hBdryArcA0 p hp hop0
                  have hidx_lt : idx_p < cBot.length :=
                    ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 _ (hFrA ▸ ha_p_fr)).1
                  by_cases h_is_act : idx_p = iAct
                  · have hcCop : C_op.contains (ιA p) = true := by
                      dsimp [C_op]; rw [hCop_A p hp, hop1, hcyc_eq hop0]
                      dsimp [idx_p, cBot, M0, MFix] at h_is_act; simp [h_is_act]
                    rw [h_setLbl_true n C_op β_op _ _ (hLtIA p hp) hcCop,
                        hGlA1 p hp, hop1, hcyc_eq hop0]
                    dsimp [idx_p, cBot, M0, MFix] at h_is_act
                    simp only [↓reduceIte, h_is_act, hb1_act]
                  · have hcCop : C_op.contains (ιA p) = false := by
                      dsimp [C_op]; rw [hCop_A p hp, hop1, hcyc_eq hop0]
                      dsimp [idx_p, cBot, M0, MFix] at h_is_act; simp [h_is_act]
                    rw [h_setLbl_false n C_op β_op _ _ (hLtIA p hp) hcCop,
                        hGlA1 p hp, hop1, hcyc_eq hop0, hGlA0 p hp, hop0]
                    simpa using hb_pass idx_p hidx_lt h_is_act
              · have hp_in_op := List.contains_iff_mem.mp hc_op
                have hop1 : cpucIsOpenOrbit crsA vA1 p = true :=
                  (hEqOrbA1 pOpen hpOp_lt p hp_in_op).2.trans hop_op
                have hpa_in_p := ((hEqOrbA1 pOpen hpOp_lt p hp_in_op).1 _).mpr hpa_in_op
                have hcyc_p :
                    khCycleIdxOfPt (khCyclesOfMatchings (cpucSubMatching crsA vA0) (cpucSubMatching crsP vP))
                      (cpucOrbitBdryArc crsA vA1 p) = iAct := by
                  have hc1 := hOpenCyc1 MFix hMFix p hp hop1 a_act ha_act_B hpa_in_p
                  rwa [hM10_sub] at hc1
                have hcCop : C_op.contains (ιA p) = true := by
                  rw [hCop_A p hp, hop1, hcyc_p]; simp
                rw [h_setLbl_true n C_op β_op _ _ (hLtIA p hp) hcCop,
                    hGlA1 p hp, hop1, hcyc_p]
                simpa using hb1_act
            · have hop1 : cpucIsOpenOrbit crsA vA1 p = false :=
                (hEqOrbA1 pClosed hpCl_lt p (List.contains_iff_mem.mp hc_cl)).2.trans hop_cl
              rw [h_setLbl_true n C_cl β_cl _ _ (hLtIA p hp) ((hCcl_A p hp).trans hc_cl),
                  hGlA1 p hp, hop1]
              have hc_op_f : cOpen.contains p = false :=
                Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp
                  (hcl_op_disj p (List.contains_iff_mem.mp hc_cl)))
              simp only [Bool.false_eq_true, ↓reduceIte, hfA1_eq,
                h_setLbl_false mA cOpen false _ p hp hc_op_f,
                h_setLbl_true mA cClosed β_cl fA0 p hp hc_cl]
          · rw [h_setLbl_false n C_cl β_cl _ _ (hLtIP q hq) (hCcl_P q hq)]
            cases hopP : cpucIsOpenOrbit crsP vP q
            · have hcCop : C_op.contains (ιP q) = false := by
                dsimp [C_op]; rw [hCop_P q hq, hopP]; rfl
              rw [h_setLbl_false n C_op β_op _ _ (hLtIP q hq) hcCop,
                  hGlP1 q hq, hGlP0 q hq, hopP]
              simp
            · obtain ⟨_, _, _, _, _, hOrbAllP, _, _, _, _, _⟩ := hDataP
              obtain ⟨_, _, _, _, _, _, _, _, _, hBdryArcP⟩ := hOrbAllP vP hSubP.1
              let idx_q := khCycleIdxOfPt cBot (cpucOrbitBdryArc crsP vP q)
              have hidx_lt : idx_q < cBot.length :=
                ((hMatch.2.1 M0 MFix hM0 hMFix).2.1 _ (hFrP ▸ (hBdryArcP q hq hopP).1)).1
              by_cases h_is_act : idx_q = iAct
              · have hcCop : C_op.contains (ιP q) = true := by
                  dsimp [C_op]; rw [hCop_P q hq, hopP]; dsimp [idx_q] at h_is_act; simp [h_is_act]
                rw [h_setLbl_true n C_op β_op _ _ (hLtIP q hq) hcCop,
                    hGlP1 q hq, hopP]
                dsimp [idx_q, cBot, M0, MFix] at h_is_act
                simp only [↓reduceIte, h_is_act, hb1_act]
              · have hcCop : C_op.contains (ιP q) = false := by
                  dsimp [C_op]; rw [hCop_P q hq, hopP]; dsimp [idx_q] at h_is_act; simp [h_is_act]
                rw [h_setLbl_false n C_op β_op _ _ (hLtIP q hq) hcCop,
                    hGlP1 q hq, hopP, hGlP0 q hq, hopP]
                simpa using hb_pass idx_q hidx_lt h_is_act

      let outF := setCircleLabelFlat mA cOpen false (setCircleLabelFlat mA cClosed false fA0)
      let outT := setCircleLabelFlat mA cOpen false (setCircleLabelFlat mA cClosed true fA0)
      have h_sub_m : ∀ m : ℕ,
          (cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m : ℚ) =
            subSign crsA vA0 r *
              ((if (fA1 == outF) && Nat.beq m 0 then (1 : ℚ) else 0) +
               (if (fA1 == outT) && Nat.beq m (1 <<< k) then (1 : ℚ) else 0)) := by
        intro m
        have h_int : cpucSubEdgeCoeff crsA vA0 fA0 vA1 fA1 r m =
            (if (fA1 == outF) && Nat.beq m 0 then sgnInt else 0) +
            (if (fA1 == outT) && Nat.beq m (1 <<< k) then sgnInt else 0) := by
          unfold cpucSubEdgeCoeff
          dsimp only
          simp only [h_guard, hscA, ho0_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hM10_sub, ← hcClosed_def, ← hcOpen_def]
        rw [h_int, Int.cast_add, h_cond_sgn, h_cond_sgn, mul_add]
      rw [funext h_sub_m, h_cpm_smul, hM10, h_cpm_add,
          h_pat1_ind B colL M0 MFix b0 b1 _ hMatch hM0 hMFix hb0_lt hb1_lt,
          h_pat2_ind B colL M0 MFix a_act b0 b1 _ hMatch hM0 hMFix ha_act_B hb0_lt hb1_lt]

      let F_FF := setCircleLabelFlat n C_cl false (setCircleLabelFlat n C_op false fSrc)
      let F_FT := setCircleLabelFlat n C_cl false (setCircleLabelFlat n C_op true fSrc)
      let F_TF := setCircleLabelFlat n C_cl true (setCircleLabelFlat n C_op false fSrc)

      have h_edge_S2 :
          (khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD : ℚ) =
            (koszulSignInt v rD : ℚ) *
              (if khTestBit b0 iAct then
                 (if fTgt == F_FT then 1 else 0) + (if fTgt == F_TF then 1 else 0)
               else
                 if fTgt == F_FF then 1 else 0) := by
        rw [h_khEdge_same D v v' fSrc fTgt rD hv_rD hv_set hscD]
        change ((if fSrc.getD P0 false then
            (if fTgt == setCircleLabelFlat n (circleOfFlat D v' P0) true
                (setCircleLabelFlat n (circleOfFlat D v' P1) false fSrc)
             then koszulSignInt v rD else 0) +
            (if fTgt == setCircleLabelFlat n (circleOfFlat D v' P0) false
                (setCircleLabelFlat n (circleOfFlat D v' P1) true fSrc)
             then koszulSignInt v rD else 0)
          else
            if fTgt == setCircleLabelFlat n (circleOfFlat D v' P0) false
                (setCircleLabelFlat n (circleOfFlat D v' P1) false fSrc)
            then koszulSignInt v rD else 0 : ℤ) : ℚ) = _
        rw [hB0]
        have hC_swap :
            (circleOfFlat D v' P0 = C_cl ∧ circleOfFlat D v' P1 = C_op) ∨
            (circleOfFlat D v' P0 = C_op ∧ circleOfFlat D v' P1 = C_cl) := by
          dsimp only [C_cl, C_op, pClosed, pOpen]
          cases cpucIsOpenOrbit crsA vA1 p0
          · left; refine ⟨?_, ?_⟩ <;> simp only [Bool.not_false, ↓reduceIte, hIA_p0, hIA_p1]
          · right; refine ⟨?_, ?_⟩ <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hIA_p0, hIA_p1]
        rcases hC_swap with ⟨h0_cl, h1_op⟩ | ⟨h0_op, h1_cl⟩
        · rw [h0_cl, h1_op]
          change ((if khTestBit b0 iAct = true then
              (if (fTgt == F_TF) = true then koszulSignInt v rD else 0) +
              (if (fTgt == F_FT) = true then koszulSignInt v rD else 0)
            else
              if (fTgt == F_FF) = true then koszulSignInt v rD else 0 : ℤ) : ℚ) = _
          cases khTestBit b0 iAct
          · simp only [Bool.false_eq_true, ↓reduceIte]; cases (fTgt == F_FF) <;> simp
          · simp only [↓reduceIte, Int.cast_add]
            cases (fTgt == F_TF) <;> cases (fTgt == F_FT) <;> simp <;> ring
        · rw [h0_op, h1_cl]
          have h_ft : setCircleLabelFlat n C_op true (setCircleLabelFlat n C_cl false fSrc) = F_FT :=
            (h_setLbl_comm n C_cl C_op false true fSrc hC_disj).symm
          have h_tf : setCircleLabelFlat n C_op false (setCircleLabelFlat n C_cl true fSrc) = F_TF :=
            (h_setLbl_comm n C_cl C_op true false fSrc hC_disj).symm
          have h_ff : setCircleLabelFlat n C_op false (setCircleLabelFlat n C_cl false fSrc) = F_FF :=
            (h_setLbl_comm n C_cl C_op false false fSrc hC_disj).symm
          rw [h_ft, h_tf, h_ff]
          cases khTestBit b0 iAct
          · simp only [Bool.false_eq_true, ↓reduceIte]; cases (fTgt == F_FF) <;> simp
          · simp only [↓reduceIte, Int.cast_add]
            cases (fTgt == F_FT) <;> cases (fTgt == F_TF) <;> simp <;> ring
      rw [show khEdgeCoeffInt D (v, fSrc) (v', fTgt) (rOf r) =
          khEdgeCoeffInt D (v, fSrc) (v', fTgt) rD from rfl, h_edge_S2]

      have hb_iff :
          b0 = b1 ↔
            khTestBit b1 iAct = khTestBit b0 iAct ∧
            (∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) := by
        rw [h_bits_ext cBot.length b0 b1 hb0_lt hb1_lt]
        refine ⟨fun h => ⟨(h iAct hiAct_lt).symm, fun i hi _ => (h i hi).symm⟩,
                fun ⟨h1, h2⟩ i hi => ?_⟩
        by_cases heq : i = iAct
        · subst heq; exact h1.symm
        · exact (h2 i hi heq).symm

      have hsq := h_koszul_sq v rD
      cases hbit0 : khTestBit b0 iAct
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, and_false, add_zero, beq_iff_eq]
        have h_ff_iff : (fA1 = outF ∧ b0 = b1) ↔ fTgt = F_FF := by
          rw [hb_iff, hbit0, ← and_assoc]
          exact ⟨fun ⟨⟨hf1, hb1⟩, hp⟩ => (h_lbl_S2 false false).mpr ⟨hf1, hb1, hp⟩,
                 fun h => let ⟨hf1, hb1, hp⟩ := (h_lbl_S2 false false).mp h; ⟨⟨hf1, hb1⟩, hp⟩⟩
        by_cases hfeq : fTgt = F_FF
        · rw [if_pos (h_ff_iff.mpr hfeq), if_pos hfeq]
          linear_combination -subSign crsA vA0 r * hsq
        · rw [if_neg (mt h_ff_iff.mp hfeq), if_neg hfeq]
          ring
      · simp only [↓reduceIte, true_and, beq_iff_eq]
        have h_ft_iff : (fA1 = outF ∧ b0 = b1) ↔ fTgt = F_FT := by
          rw [hb_iff, hbit0]
          exact ⟨fun ⟨hf1, hb1, hp⟩ => (h_lbl_S2 false true).mpr ⟨hf1, hb1, hp⟩,
                 fun h => (h_lbl_S2 false true).mp h⟩
        have h_tf_iff :
            (fA1 = outT ∧ khTestBit b1 iAct = false ∧
              ∀ i < cBot.length, i ≠ iAct → khTestBit b1 i = khTestBit b0 i) ↔
            fTgt = F_TF :=
          (h_lbl_S2 true false).symm
        by_cases h1 : fTgt = F_FT <;> by_cases h2 : fTgt = F_TF
        · rw [if_pos (h_ft_iff.mpr h1), if_pos (h_tf_iff.mpr h2), if_pos h1, if_pos h2]
          linear_combination -2 * subSign crsA vA0 r * hsq
        · rw [if_pos (h_ft_iff.mpr h1), if_neg (mt h_tf_iff.mp h2), if_pos h1, if_neg h2]
          linear_combination -subSign crsA vA0 r * hsq
        · rw [if_neg (mt h_ft_iff.mp h1), if_pos (h_tf_iff.mpr h2), if_neg h1, if_pos h2]
          linear_combination -subSign crsA vA0 r * hsq
        · rw [if_neg (mt h_ft_iff.mp h1), if_neg (mt h_tf_iff.mp h2), if_neg h1, if_neg h2]
          ring

  have h_int_sum_rat : ∀ (l : List ℕ) (g : ℕ → ℤ),
      ((l.map g).sum : ℚ) = (l.map (fun r => (g r : ℚ))).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]

  have h_subEdge_zero_of_not : ∀ (crs : PlanarDiagram) (v0 f0 v1 f1 : List Bool) (r : ℕ),
      r < crs.length →
      ¬ (v0.getD r false = false ∧ v1 = v0.set r true) →
      ∀ m : ℕ, cpucSubEdgeCoeff crs v0 f0 v1 f1 r m = 0 := by
    intro crs v0 f0 v1 f1 r hr hnot m
    unfold cpucSubEdgeCoeff
    dsimp only
    have hguard_t : (!(r < crs.length) || v0.getD r false || !(v1 == v0.set r true)) = true := by
      cases hvr : v0.getD r false
      · have hne : v1 ≠ v0.set r true := fun heq => hnot ⟨hvr, heq⟩
        have hbf : (v1 == v0.set r true) = false :=
          Bool.eq_false_iff.mpr (fun hb => hne (beq_iff_eq.mp hb))
        simp [hr, hbf]
      · simp [hvr]
    rw [hguard_t]
    rfl

  intro crsL crsR csign objOfL objOfR idxOfL idxOfR q h
    _h_cb hDataL hDataR hMatchSpec hGlueSpec
    gp_src hgp_src gp_tgt hgp_tgt
  rcases gp_src with ⟨a, iL, b, iR, b0⟩
  rcases gp_tgt with ⟨a', jL, b', jR, b1⟩
  dsimp only

  let D := crsL ++ crsR
  let nL := crsL.length
  let nR := crsR.length
  let B := subFrontier crsL
  let colL := subFrontierCol crsL (csign.take nL)
  let colR := subFrontierCol crsR (csign.drop nL)
  let UL := khScanUnreduced crsL
  let UR := khScanUnreduced crsR
  let g_src := cupkGlueGen crsL crsR objOfL objOfR (a, iL, b, iR, b0)
  let g_tgt := cupkGlueGen crsL crsR objOfL objOfR (a', jL, b', jR, b1)

  obtain ⟨hDC, hSurgD, _, hFrR, _, hMatchL, hMatchR, hOrbits, hGenBijs⟩ := hGlueSpec
  have hDC_keep := hDC
  obtain ⟨_, _, _, _, _, _, _, _, _, hValidIff, _, _, hMemValid⟩ := hDC_keep

  obtain ⟨hb_eq, hiL_lt, hiR_lt, hb0_lt_raw, _⟩ :=
    ((hGenBijs q h).2.1 (a, iL, b, iR, b0)).mp hgp_src
  obtain ⟨hb'_eq, hjL_lt, hjR_lt, hb1_lt_raw, _⟩ :=
    ((hGenBijs q (h + 1)).2.1 (a', jL, b', jR, b1)).mp hgp_tgt

  have hObjSpecL := hDataL.2.2.2.2.2.2.2.2.1
  have hObjSpecR := hDataR.2.2.2.2.2.2.2.2.1
  obtain ⟨hSubL0_raw, hHomL0_raw, hIdxL0_raw, hGetL0⟩ := hObjSpecL a iL hiL_lt
  obtain ⟨hSubL1_raw, hHomL1_raw, hIdxL1_raw, hGetL1⟩ := hObjSpecL a' jL hjL_lt
  obtain ⟨hSubR0_raw, hHomR0_raw, hIdxR0_raw, hGetR0⟩ := hObjSpecR b iR hiR_lt
  obtain ⟨hSubR1_raw, hHomR1_raw, hIdxR1_raw, hGetR1⟩ := hObjSpecR b' jR hjR_lt

  rcases hOL0 : objOfL a iL with ⟨vL0, fL0⟩
  rcases hOL1 : objOfL a' jL with ⟨vL1, fL1⟩
  rcases hOR0 : objOfR b iR with ⟨vR0, fR0⟩
  rcases hOR1 : objOfR b' jR with ⟨vR1, fR1⟩

  have hSubL0 : IsCpucSubLabeling crsL vL0 fL0 := by simpa [hOL0] using hSubL0_raw
  have hSubL1 : IsCpucSubLabeling crsL vL1 fL1 := by simpa [hOL1] using hSubL1_raw
  have hSubR0 : IsCpucSubLabeling crsR vR0 fR0 := by simpa [hOR0] using hSubR0_raw
  have hSubR1 : IsCpucSubLabeling crsR vR1 fR1 := by simpa [hOR1] using hSubR1_raw
  have hHomL0 : leeHomGrading crsL vL0 = a := by simpa [hOL0] using hHomL0_raw
  have hHomL1 : leeHomGrading crsL vL1 = a' := by simpa [hOL1] using hHomL1_raw
  have hHomR0 : leeHomGrading crsR vR0 = b := by simpa [hOR0] using hHomR0_raw
  have hHomR1 : leeHomGrading crsR vR1 = b' := by simpa [hOR1] using hHomR1_raw
  have hIdxL0 : idxOfL (vL0, fL0) = iL := by simpa [hOL0] using hIdxL0_raw
  have hIdxL1 : idxOfL (vL1, fL1) = jL := by simpa [hOL1] using hIdxL1_raw
  have hIdxR0 : idxOfR (vR0, fR0) = iR := by simpa [hOR0] using hIdxR0_raw
  have hIdxR1 : idxOfR (vR1, fR1) = jR := by simpa [hOR1] using hIdxR1_raw

  have hML0_eq : ((khGetObjs UL a).getD iL ([], 0)).1 = cpucSubMatching crsL vL0 := by
    change ((khGetObjs (khScanUnreduced crsL) a).getD iL ([], 0)).1 = _
    rw [hGetL0, hOL0]
  have hML1_eq : ((khGetObjs UL a').getD jL ([], 0)).1 = cpucSubMatching crsL vL1 := by
    change ((khGetObjs (khScanUnreduced crsL) a').getD jL ([], 0)).1 = _
    rw [hGetL1, hOL1]
  have hMR0_eq : ((khGetObjs UR b).getD iR ([], 0)).1 = cpucSubMatching crsR vR0 := by
    change ((khGetObjs (khScanUnreduced crsR) b).getD iR ([], 0)).1 = _
    rw [hGetR0, hOR0]
  have hMR1_eq : ((khGetObjs UR b').getD jR ([], 0)).1 = cpucSubMatching crsR vR1 := by
    change ((khGetObjs (khScanUnreduced crsR) b').getD jR ([], 0)).1 = _
    rw [hGetR1, hOR1]

  have hb0_lt : b0 < 1 <<< (khCyclesOfMatchings (cpucSubMatching crsL vL0) (cpucSubMatching crsR vR0)).length := by
    rw [← hML0_eq, ← hMR0_eq]; exact hb0_lt_raw
  have hb1_lt : b1 < 1 <<< (khCyclesOfMatchings (cpucSubMatching crsL vL1) (cpucSubMatching crsR vR1)).length := by
    rw [← hML1_eq, ← hMR1_eq]; exact hb1_lt_raw

  have hGlue0 := (hGenBijs q h).2.2.1 (a, iL, b, iR, b0) hgp_src
  dsimp only at hGlue0
  rw [hOL0, hOR0] at hGlue0
  dsimp only at hGlue0
  obtain ⟨hg0_mem, _, _, hg0_fst, hg0_L, hg0_R, _⟩ := hGlue0

  have hGlue1 := (hGenBijs q (h + 1)).2.2.1 (a', jL, b', jR, b1) hgp_tgt
  dsimp only at hGlue1
  rw [hOL1, hOR1] at hGlue1
  dsimp only at hGlue1
  obtain ⟨hg1_mem, _, _, hg1_fst, hg1_L, hg1_R, _⟩ := hGlue1

  have hg0_len : g_src.2.length = 4 * D.length :=
    ((hValidIff g_src.1 g_src.2).mp ((hMemValid g_src).mp hg0_mem)).2.1
  have hg1_len : g_tgt.2.length = 4 * D.length :=
    ((hValidIff g_tgt.1 g_tgt.2).mp ((hMemValid g_tgt).mp hg1_mem)).2.1
  have hg0_pair : g_src = (vL0 ++ vR0, g_src.2) := Prod.ext hg0_fst rfl
  have hg1_pair : g_tgt = (vL1 ++ vR1, g_tgt.2) := Prod.ext hg1_fst rfl

  have hCtxL : SideCtx D B colL crsL colL objOfL idxOfL crsR colR objOfR idxOfR
      (fun p => p) (fun pR => 4 * nL + pR) (fun r => r) (fun wL wR => wL ++ wR) := by
    refine ⟨hDC, hSurgD, hDataL, hDataR, hMatchSpec, rfl, hFrR, hMatchL, hMatchR,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [D, List.length_append]; omega
    · intro _ _ _ _ h; exact h
    · intro pR hpR; simp only [D, nL, List.length_append]; omega
    · intro _ _ _ _ h; dsimp only at h; omega
    · intro p hp pR _; dsimp only [nL]; omega
    · intro x hx
      by_cases hxL : x < 4 * crsL.length
      · exact Or.inl ⟨x, hxL, rfl⟩
      · exact Or.inr ⟨x - 4 * nL, by simp only [D, nL, List.length_append] at hx hxL ⊢; omega,
          by simp only [nL] at hxL ⊢; omega⟩
    · intro r hr
      exact ⟨by simp only [D, List.length_append]; omega, fun _ _ => rfl⟩
    · intro wL wR hwL hwR
      obtain ⟨_, hOrbL, hOrbR⟩ := hOrbits wL wR hwL hwR
      refine ⟨by simp only [D, List.length_append, hwL, hwR],
              fun r hr => ⟨?_, (List.set_append_left r true (by omega))⟩,
              fun wL' wR' hwL' _ heq => List.append_inj heq (hwL'.trans hwL.symm),
              fun p hp => ⟨?_, ?_⟩,
              fun pR hpR => ⟨?_, ?_⟩⟩
      · have hrw : r < wL.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append]
        simp only [hrw, ↓reduceIte, ← List.getD_eq_getElem?_getD]
      · intro hcl x
        rw [(hOrbL p hp).1 hcl x]
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, rfl⟩ => hy⟩
      · intro hop a0 ha0 hpa0 k x
        dsimp only [D, nL, k]
        rw [(hOrbL p hp).2 hop a0 ha0 hpa0 x]
        exact ⟨fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.imp (fun hx => ⟨x, hx, rfl⟩) id⟩,
               fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.imp (fun ⟨_, hy, rfl⟩ => hy) id⟩⟩
      · intro hcl x
        exact (hOrbR pR hpR).1 hcl x
      · intro hop a0 ha0 hpa0 k x
        dsimp only [D, nL, k]
        rw [(hOrbR pR hpR).2 hop a0 ha0 hpa0 x]
        exact ⟨fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.imp (fun hx => ⟨x, hx, rfl⟩) id⟩,
               fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.imp (fun ⟨_, hy, rfl⟩ => hy) id⟩⟩

  have hCtxR : SideCtx D B colL crsR colR objOfR idxOfR crsL colL objOfL idxOfL
      (fun pR => 4 * nL + pR) (fun p => p) (fun rR => nL + rR) (fun wR wL => wL ++ wR) := by
    refine ⟨hDC, hSurgD, hDataR, hDataL, hMatchSpec, hFrR, rfl, hMatchR, hMatchL,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pR hpR; simp only [D, nL, List.length_append]; omega
    · intro _ _ _ _ h; dsimp only at h; omega
    · intro p hp; simp only [D, List.length_append]; omega
    · intro _ _ _ _ h; exact h
    · intro pR _ p hp; dsimp only [nL]; omega
    · intro x hx
      by_cases hxL : x < 4 * crsL.length
      · exact Or.inr ⟨x, hxL, rfl⟩
      · exact Or.inl ⟨x - 4 * nL, by simp only [D, nL, List.length_append] at hx hxL ⊢; omega,
          by simp only [nL] at hxL ⊢; omega⟩
    · intro rR hrR
      exact ⟨by simp only [D, nL, List.length_append]; omega, fun j _ => by dsimp only; omega⟩
    · intro wR wL hwR hwL
      obtain ⟨hCycSymm, hOrbL, hOrbR⟩ := hOrbits wL wR hwL hwR
      refine ⟨by simp only [D, List.length_append, hwL, hwR],
              fun rR hrR => ⟨?_, ?_⟩,
              fun wR' wL' _ hwL' heq => (List.append_inj heq (hwL'.trans hwL.symm)).symm,
              fun pR hpR => ⟨?_, ?_⟩,
              fun p hp => ⟨?_, ?_⟩⟩
      · have hnr : ¬ nL + rR < wL.length := by simp only [nL]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append]
        simp only [hnr, ↓reduceIte]
        have hsub : nL + rR - wL.length = rR := by simp only [nL]; omega
        rw [hsub, ← List.getD_eq_getElem?_getD]
      · rw [List.set_append_right (nL + rR) true (by simp only [nL]; omega)]
        have hsub : nL + rR - wL.length = rR := by simp only [nL]; omega
        rw [hsub]
      · intro hcl x
        exact (hOrbR pR hpR).1 hcl x
      · intro hop a0 ha0 hpa0 k x
        dsimp only [D, nL, k]
        rw [hCycSymm, (hOrbR pR hpR).2 hop a0 ha0 hpa0 x]
        exact ⟨fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.symm.imp id (fun hx => ⟨x, hx, rfl⟩)⟩,
               fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.symm.imp (fun ⟨_, hy, rfl⟩ => hy) id⟩⟩
      · intro hcl x
        rw [(hOrbL p hp).1 hcl x]
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, rfl⟩ => hy⟩
      · intro hop a0 ha0 hpa0 k x
        dsimp only [D, nL, k]
        rw [hCycSymm, (hOrbL p hp).2 hop a0 ha0 hpa0 x]
        exact ⟨fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.symm.imp id (fun hx => ⟨x, hx, rfl⟩)⟩,
               fun ⟨u, hu, hor⟩ => ⟨u, hu, hor.symm.imp (fun ⟨_, hy, rfl⟩ => hy) id⟩⟩

  have hGlL0 : GluedLabeling D crsL crsR (fun p => p) (fun pR => 4 * nL + pR)
      vL0 fL0 vR0 fR0 b0 g_src.2 :=
    ⟨hg0_len, hSubL0, hSubR0, hb0_lt, hg0_L, hg0_R⟩
  have hGlL1 : GluedLabeling D crsL crsR (fun p => p) (fun pR => 4 * nL + pR)
      vL1 fL1 vR1 fR1 b1 g_tgt.2 :=
    ⟨hg1_len, hSubL1, hSubR1, hb1_lt, hg1_L, hg1_R⟩

  have hCycSymm0 := (hOrbits vL0 vR0 hSubL0.1 hSubR0.1).1
  have hCycSymm1 := (hOrbits vL1 vR1 hSubL1.1 hSubR1.1).1
  have hGlR0 : GluedLabeling D crsR crsL (fun pR => 4 * nL + pR) (fun p => p)
      vR0 fR0 vL0 fL0 b0 g_src.2 := by
    refine ⟨hg0_len, hSubR0, hSubL0, ?_, ?_, ?_⟩
    · rwa [hCycSymm0]
    · intro pR hpR; dsimp only; rw [hCycSymm0]; exact hg0_R pR hpR
    · intro p hp; dsimp only; rw [hCycSymm0]; exact hg0_L p hp
  have hGlR1 : GluedLabeling D crsR crsL (fun pR => 4 * nL + pR) (fun p => p)
      vR1 fR1 vL1 fL1 b1 g_tgt.2 := by
    refine ⟨hg1_len, hSubR1, hSubL1, ?_, ?_, ?_⟩
    · rwa [hCycSymm1]
    · intro pR hpR; dsimp only; rw [hCycSymm1]; exact hg1_R pR hpR
    · intro p hp; dsimp only; rw [hCycSymm1]; exact hg1_L p hp

  constructor
  · 
    by_cases h_actL : a = a' - 1 ∧ b = b' ∧ iR = jR
    · obtain ⟨ha_eq, hb_b', hiR_jR⟩ := h_actL
      rw [if_pos ⟨ha_eq, hb_b', hiR_jR⟩]
      have hOR_same : (vR1, fR1) = (vR0, fR0) := by
        rw [← hOR1, ← hb_b', ← hiR_jR, hOR0]
      obtain ⟨hvR10, hfR10⟩ := Prod.mk.inj hOR_same
      subst vR1; subst fR1
      have hiL_lt' : iL < (khGetObjs UL (a' - 1)).length := ha_eq ▸ hiL_lt
      have hjL_lt' : jL < (khGetObjs UL ((a' - 1) + 1)).length := by
        rwa [sub_add_cancel a' 1]
      have hSumL := (h_s2 D B colL crsL colL objOfL idxOfL crsR colR objOfR idxOfR
        _ _ _ _ hCtxL).2 (a' - 1) iL jL b0 b1 (cpucSubMatching crsR vR0) hiL_lt' hjL_lt'
      dsimp only at hSumL
      have hOL0' : objOfL (a' - 1) iL = (vL0, fL0) := ha_eq ▸ hOL0
      have ha1_eq : a' - 1 + 1 = a' := sub_add_cancel a' 1
      rw [hOL0', ha1_eq, hOL1] at hSumL
      dsimp only at hSumL
      change cupkEtaSign D g_tgt.1 *
          closedPairMap B (((khGetObjs UL a).getD iL ([], 0)).1)
            (((khGetObjs UL a').getD jL ([], 0)).1)
            (((khGetObjs UR b').getD jR ([], 0)).1)
            (tangleDiffEntry UL (a' - 1) iL jL) b0 b1 =
        cupkEtaSign D g_src.1 *
          (((List.range nL).map (fun r => khEdgeCoeffInt D g_src g_tgt r)).sum : ℚ)
      rw [hML0_eq, hML1_eq, hMR1_eq, hSumL, ← List.sum_map_mul_left,
          h_int_sum_rat, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left (fun r hr_mem => ?_))
      have hr : r < crsL.length := List.mem_range.mp hr_mem
      by_cases h_step : vL0.getD r false = false ∧ vL1 = vL0.set r true
      · obtain ⟨hvL0_r, hvL1_set⟩ := h_step
        have h_entry :
            closedPairMap B (cpucSubMatching crsL vL0) (cpucSubMatching crsL vL1)
              (cpucSubMatching crsR vR0)
              (fun m => (cpucSubEdgeCoeff crsL vL0 fL0 vL1 fL1 r m : ℚ)) b0 b1 =
            subSign crsL vL0 r * (koszulSignInt (vL0 ++ vR0) r : ℚ) *
              (khEdgeCoeffInt D g_src g_tgt r : ℚ) := by
          rw [hg0_pair, hg1_pair]
          subst hvL1_set
          cases hsc : sameCircleFlat crsL vL0 (4 * r) (4 * r + 2)
          · exact h_s3 D B colL crsL colL objOfL idxOfL crsR colR objOfR idxOfR
              _ _ _ _ vL0 fL0 fL1 vR0 fR0 g_src.2 g_tgt.2 b0 b1 r
              hCtxL hr hvL0_r hsc hGlL0 hGlL1
          · exact h_s4 D B colL crsL colL objOfL idxOfL crsR colR objOfR idxOfR
              _ _ _ _ vL0 fL0 fL1 vR0 fR0 g_src.2 g_tgt.2 b0 b1 r
              hCtxL hr hvL0_r hsc hGlL0 hGlL1
        have h_eta := ((h_s1 crsL crsR vL0 vR0 hSubL0.1 hSubR0.1).1 r hr hvL0_r).2
        have hg1_v : g_tgt.1 = (vL0.set r true) ++ vR0 := by rw [hg1_fst, hvL1_set]
        rw [h_entry, hg1_v, hg0_fst]
        have hsq := h_koszul_sq (vL0 ++ vR0) r
        calc
          cupkEtaSign D (vL0.set r true ++ vR0) *
              (subSign crsL vL0 r * (koszulSignInt (vL0 ++ vR0) r : ℚ) *
                (khEdgeCoeffInt D g_src g_tgt r : ℚ))
            = (cupkEtaSign D (vL0.set r true ++ vR0) * subSign crsL vL0 r) *
                (koszulSignInt (vL0 ++ vR0) r : ℚ) *
                (khEdgeCoeffInt D g_src g_tgt r : ℚ) := by ring
          _ = cupkEtaSign D (vL0 ++ vR0) *
                ((koszulSignInt (vL0 ++ vR0) r : ℚ) * (koszulSignInt (vL0 ++ vR0) r : ℚ)) *
                (khEdgeCoeffInt D g_src g_tgt r : ℚ) := by
              rw [h_eta]; ring
          _ = cupkEtaSign D (vL0 ++ vR0) * (khEdgeCoeffInt D g_src g_tgt r : ℚ) := by
              rw [hsq, mul_one]
      · have h_sub0 : (fun m => (cpucSubEdgeCoeff crsL vL0 fL0 vL1 fL1 r m : ℚ)) = fun _ => 0 := by
          funext m
          rw [h_subEdge_zero_of_not crsL vL0 fL0 vL1 fL1 r hr h_step m, Int.cast_zero]
        have h_kh0 : khEdgeCoeffInt D g_src g_tgt r = 0 := by
          by_contra hnz
          rw [hg0_pair, hg1_pair] at hnz
          obtain ⟨h1, h2, _, _⟩ :=
            (h_s2 D B colL crsL colL objOfL idxOfL crsR colR objOfR idxOfR _ _ _ _ hCtxL).1
              vL0 fL0 vR0 fR0 vL1 fL1 vR0 fR0 g_src.2 g_tgt.2 b0 b1 r hGlL0 hGlL1 hr hnz
          exact h_step ⟨h1, h2⟩
        rw [h_sub0, h_cpm_zero, h_kh0, Int.cast_zero, mul_zero, mul_zero]
    · rw [if_neg h_actL, mul_zero]
      have h_all0 : ∀ x ∈ (List.range nL).map (fun r => khEdgeCoeffInt D g_src g_tgt r), x = 0 := by
        intro x hx
        obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hx
        have hr : r < crsL.length := List.mem_range.mp hr_mem
        by_contra hnz
        change khEdgeCoeffInt D g_src g_tgt r ≠ 0 at hnz
        rw [hg0_pair, hg1_pair] at hnz
        obtain ⟨_, _, hvR_eq, hfR_eq⟩ :=
          (h_s2 D B colL crsL colL objOfL idxOfL crsR colR objOfR idxOfR _ _ _ _ hCtxL).1
            vL0 fL0 vR0 fR0 vL1 fL1 vR1 fR1 g_src.2 g_tgt.2 b0 b1 r hGlL0 hGlL1 hr hnz
        have hb_same : b = b' := by rw [← hHomR0, ← hvR_eq, hHomR1]
        have ha_same : a = a' - 1 := by omega
        have hiR_same : iR = jR := by rw [← hIdxR0, ← hvR_eq, ← hfR_eq, hIdxR1]
        exact h_actL ⟨ha_same, hb_same, hiR_same⟩
      rw [List.sum_eq_zero h_all0, Int.cast_zero, mul_zero]

  · 
    by_cases h_actR : a = a' ∧ b = b' - 1 ∧ iL = jL
    · obtain ⟨ha_a', hb_eq', hiL_jL⟩ := h_actR
      rw [if_pos ⟨ha_a', hb_eq', hiL_jL⟩]
      have hOL_same : (vL1, fL1) = (vL0, fL0) := by
        rw [← hOL1, ← ha_a', ← hiL_jL, hOL0]
      obtain ⟨hvL10, hfL10⟩ := Prod.mk.inj hOL_same
      subst vL1; subst fL1
      have hiR_lt' : iR < (khGetObjs UR (b' - 1)).length := hb_eq' ▸ hiR_lt
      have hjR_lt' : jR < (khGetObjs UR ((b' - 1) + 1)).length := by
        rwa [sub_add_cancel b' 1]
      have hSumR := (h_s2 D B colL crsR colR objOfR idxOfR crsL colL objOfL idxOfL
        _ _ _ _ hCtxR).2 (b' - 1) iR jR b0 b1 (cpucSubMatching crsL vL0) hiR_lt' hjR_lt'
      dsimp only at hSumR
      have hOR0' : objOfR (b' - 1) iR = (vR0, fR0) := hb_eq' ▸ hOR0
      have hb1_eq : b' - 1 + 1 = b' := sub_add_cancel b' 1
      rw [hOR0', hb1_eq, hOR1] at hSumR
      dsimp only at hSumR
      change cupkEtaSign D g_tgt.1 *
          ((if khIntEven a' then 1 else -1) *
            closedPairMap B (((khGetObjs UR b).getD iR ([], 0)).1)
              (((khGetObjs UR b').getD jR ([], 0)).1)
              (((khGetObjs UL a').getD jL ([], 0)).1)
              (tangleDiffEntry UR (b' - 1) iR jR) b0 b1) =
        cupkEtaSign D g_src.1 *
          (((List.range nR).map (fun rR => khEdgeCoeffInt D g_src g_tgt (nL + rR))).sum : ℚ)
      rw [hMR0_eq, hMR1_eq, hML1_eq, hSumR, ← mul_assoc, ← List.sum_map_mul_left,
          h_int_sum_rat, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left (fun rR hrR_mem => ?_))
      have hrR : rR < crsR.length := List.mem_range.mp hrR_mem
      by_cases h_step : vR0.getD rR false = false ∧ vR1 = vR0.set rR true
      · obtain ⟨hvR0_r, hvR1_set⟩ := h_step
        have h_entry :
            closedPairMap B (cpucSubMatching crsR vR0) (cpucSubMatching crsR vR1)
              (cpucSubMatching crsL vL0)
              (fun m => (cpucSubEdgeCoeff crsR vR0 fR0 vR1 fR1 rR m : ℚ)) b0 b1 =
            subSign crsR vR0 rR * (koszulSignInt (vL0 ++ vR0) (nL + rR) : ℚ) *
              (khEdgeCoeffInt D g_src g_tgt (nL + rR) : ℚ) := by
          rw [hg0_pair, hg1_pair]
          subst hvR1_set
          cases hsc : sameCircleFlat crsR vR0 (4 * rR) (4 * rR + 2)
          · exact h_s3 D B colL crsR colR objOfR idxOfR crsL colL objOfL idxOfL
              _ _ _ _ vR0 fR0 fR1 vL0 fL0 g_src.2 g_tgt.2 b0 b1 rR
              hCtxR hrR hvR0_r hsc hGlR0 hGlR1
          · exact h_s4 D B colL crsR colR objOfR idxOfR crsL colL objOfL idxOfL
              _ _ _ _ vR0 fR0 fR1 vL0 fL0 g_src.2 g_tgt.2 b0 b1 rR
              hCtxR hrR hvR0_r hsc hGlR0 hGlR1
        have ha'_hom : a' = leeHomGrading crsL vL0 := ha_a'.symm.trans hHomL0.symm
        have h_eta := ((h_s1 crsL crsR vL0 vR0 hSubL0.1 hSubR0.1).2 rR hrR hvR0_r).2
        have hg1_v : g_tgt.1 = vL0 ++ (vR0.set rR true) := by rw [hg1_fst, hvR1_set]
        rw [h_entry, hg1_v, hg0_fst, ha'_hom]
        have hsq := h_koszul_sq (vL0 ++ vR0) (nL + rR)
        calc
          (cupkEtaSign D (vL0 ++ vR0.set rR true) *
              if khIntEven (leeHomGrading crsL vL0) then 1 else -1) *
              (subSign crsR vR0 rR * (koszulSignInt (vL0 ++ vR0) (nL + rR) : ℚ) *
                (khEdgeCoeffInt D g_src g_tgt (nL + rR) : ℚ))
            = (cupkEtaSign D (vL0 ++ vR0.set rR true) *
                (if khIntEven (leeHomGrading crsL vL0) then 1 else -1) *
                subSign crsR vR0 rR) *
                (koszulSignInt (vL0 ++ vR0) (nL + rR) : ℚ) *
                (khEdgeCoeffInt D g_src g_tgt (nL + rR) : ℚ) := by ring
          _ = cupkEtaSign D (vL0 ++ vR0) *
                ((koszulSignInt (vL0 ++ vR0) (nL + rR) : ℚ) *
                  (koszulSignInt (vL0 ++ vR0) (nL + rR) : ℚ)) *
                (khEdgeCoeffInt D g_src g_tgt (nL + rR) : ℚ) := by
              rw [h_eta]; ring
          _ = cupkEtaSign D (vL0 ++ vR0) *
                (khEdgeCoeffInt D g_src g_tgt (nL + rR) : ℚ) := by
              rw [hsq, mul_one]
      · have h_sub0 : (fun m => (cpucSubEdgeCoeff crsR vR0 fR0 vR1 fR1 rR m : ℚ)) = fun _ => 0 := by
          funext m
          rw [h_subEdge_zero_of_not crsR vR0 fR0 vR1 fR1 rR hrR h_step m, Int.cast_zero]
        have h_kh0 : khEdgeCoeffInt D g_src g_tgt (nL + rR) = 0 := by
          by_contra hnz
          rw [hg0_pair, hg1_pair] at hnz
          obtain ⟨h1, h2, _, _⟩ :=
            (h_s2 D B colL crsR colR objOfR idxOfR crsL colL objOfL idxOfL _ _ _ _ hCtxR).1
              vR0 fR0 vL0 fL0 vR1 fR1 vL0 fL0 g_src.2 g_tgt.2 b0 b1 rR hGlR0 hGlR1 hrR hnz
          exact h_step ⟨h1, h2⟩
        rw [h_sub0, h_cpm_zero, h_kh0, Int.cast_zero, mul_zero, mul_zero]
    · rw [if_neg h_actR, mul_zero]
      have h_all0 : ∀ x ∈ (List.range nR).map (fun rR => khEdgeCoeffInt D g_src g_tgt (nL + rR)), x = 0 := by
        intro x hx
        obtain ⟨rR, hrR_mem, rfl⟩ := List.mem_map.mp hx
        have hrR : rR < crsR.length := List.mem_range.mp hrR_mem
        by_contra hnz
        change khEdgeCoeffInt D g_src g_tgt (nL + rR) ≠ 0 at hnz
        rw [hg0_pair, hg1_pair] at hnz
        obtain ⟨_, _, hvL_eq, hfL_eq⟩ :=
          (h_s2 D B colL crsR colR objOfR idxOfR crsL colL objOfL idxOfL _ _ _ _ hCtxR).1
            vR0 fR0 vL0 fL0 vR1 fR1 vL1 fL1 g_src.2 g_tgt.2 b0 b1 rR hGlR0 hGlR1 hrR hnz
        have ha_same : a = a' := by rw [← hHomL0, ← hvL_eq, hHomL1]
        have hb_same : b = b' - 1 := by omega
        have hiL_same : iL = jL := by rw [← hIdxL0, ← hvL_eq, ← hfL_eq, hIdxL1]
        exact h_actR ⟨ha_same, hb_same, hiL_same⟩
      rw [List.sum_eq_zero h_all0, Int.cast_zero, mul_zero]

