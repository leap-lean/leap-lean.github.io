import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part36

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem free_curl_and_curl_free_step_propagation (M M_curl : CheckerboardLink) (cOut : Bool)
    (hM : IsValidCheckerboardLink M)
    (hMc : IsValidCheckerboardLink M_curl)
    (hCombM : LinkDiagramCombinatorics M)
    (hCombMc : LinkDiagramCombinatorics M_curl)
    (hf : 1 ≤ M.numFree)
    (hEq : M_curl = applyFreeCurl M cOut) :
    HasStepLeePropagation M M_curl 0 ∧ HasStepLeePropagation M_curl M 0 :=
by
  let _ := hMc
  let n : ℕ := M.crossings.length
  let f' : ℕ := M.numFree - 1
  have hf' : f' + 1 = M.numFree := Nat.sub_add_cancel hf
  let curlGen0 : LeeGen → Bool → Bool → List Bool → LinkLeeGen :=
    fun g₀ x y ff₀ => (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y], ff₀)
  let curlGen1 : LeeGen → Bool → List Bool → LinkLeeGen :=
    fun g₀ w ff₀ => (g₀.1 ++ [true], g₀.2 ++ [w, w, w, w], ff₀)
  let curlSourceGens : List LinkLeeGen :=
    (allValidLeeGens M.crossings).flatMap (fun g₀ =>
      (allBoolLists f').flatMap (fun ff₀ =>
        [(g₀.1, g₀.2, ff₀ ++ [false]), (g₀.1, g₀.2, ff₀ ++ [true])]))
  let curlTargetGens0 : List LinkLeeGen :=
    (allValidLeeGens M.crossings).flatMap (fun g₀ =>
      (allBoolLists f').flatMap (fun ff₀ =>
        [curlGen0 g₀ false false ff₀, curlGen0 g₀ false true ff₀,
         curlGen0 g₀ true false ff₀, curlGen0 g₀ true true ff₀]))
  let curlTargetGens1 : List LinkLeeGen :=
    (allValidLeeGens M.crossings).flatMap (fun g₀ =>
      (allBoolLists f').flatMap (fun ff₀ =>
        [curlGen1 g₀ false ff₀, curlGen1 g₀ true ff₀]))
  
  have hSpec :
      M_curl.crossings.length = n + 1 ∧
      M_curl.numFree = f' ∧
      M_curl.numSecondComps = M.numSecondComps ∧
      numPosCrossings M_curl.crossings = numPosCrossings M.crossings + 1 ∧
      numNegCrossings M_curl.crossings = numNegCrossings M.crossings ∧
      (∀ v₀ : List Bool, v₀.length = n →
        circleRepsFlat M_curl.crossings (v₀ ++ [false]) =
          circleRepsFlat M.crossings v₀ ++ [4 * n, 4 * n + 2] ∧
        circleRepsFlat M_curl.crossings (v₀ ++ [true]) =
          circleRepsFlat M.crossings v₀ ++ [4 * n]) ∧
      (allValidLinkLeeGens M).Perm curlSourceGens ∧
      (allValidLinkLeeGens M_curl).Perm (curlTargetGens0 ++ curlTargetGens1) ∧
      (∀ g₀ ∈ allValidLeeGens M.crossings, g₀.1.length = n ∧ g₀.2.length = 4 * n) ∧
      (∀ (v : List Bool), ∀ r ∈ circleRepsFlat M.crossings v, r < 4 * n) ∧
      (∀ bs : List Bool, bs ∈ allBoolLists f' ↔ bs.length = f') ∧
      (∀ (g₀ g'₀ : LeeGen),
        g₀ ∈ allValidLeeGens M.crossings →
        g'₀ ∈ allValidLeeGens M.crossings →
        (∀ (x y x' y' : Bool),
          leeDiffCoeffInt M_curl.crossings
            (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y])
            (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) =
            if (x == x') && (y == y') then leeDiffCoeffInt M.crossings g₀ g'₀ else 0) ∧
        (∀ (x y w' : Bool),
          leeDiffCoeffInt M_curl.crossings
            (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y])
            (g'₀.1 ++ [true], g'₀.2 ++ [w', w', w', w']) =
            if (g₀ == g'₀) && ((x == y) == w') then koszulSignInt (g₀.1 ++ [false]) n else 0) ∧
        (∀ (w x' y' : Bool),
          leeDiffCoeffInt M_curl.crossings
            (g₀.1 ++ [true], g₀.2 ++ [w, w, w, w])
            (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) = 0)) ∧
      (∀ (rootPos : Bool) (σ : List Bool),
        let o := permissibleOri M rootPos σ
        let o_curl := permissibleOri M_curl rootPos σ
        let s_α := (rootPos :: σ).getD (M.freeSurfComp.getD f' 0) false
        oriRes M_curl o_curl = oriRes M o ++ [false] ∧
        (∀ p < 4 * n, portRightCol M_curl o_curl p = portRightCol M o p) ∧
        portRightCol M_curl o_curl (4 * n) = (s_α == (!cOut)) ∧
        portRightCol M_curl o_curl (4 * n + 2) = (s_α == cOut) ∧
        (∀ u < f', freeRightCol M_curl o_curl u = freeRightCol M o u) ∧
        freeRightCol M o f' = (s_α == M.freeRightColor.getD f' false)) := by
    have hn_eq : M.crossings.length = n := rfl
    rcases hM with ⟨_, hCornerLenM, hFreeColLenM, hPortSurfLenM, hFreeSurfLenM, _⟩
    rcases hCombM with ⟨hArcsLenM, _, hArcLtM, _, hResM, _,
      hArcCharM, hCircM, _, _, hRepsM, _, hBoolLists,
      ⟨hLeeNodupM, hLeeMemM⟩, ⟨hLinkNodupM, hLinkMemM⟩, _, _⟩
    rcases hCombMc with ⟨_, _, _, _, _, _,
      hArcCharMc, hCircMc, hSymMc, _, _, _, _,
      ⟨_, _⟩, ⟨hLinkNodupMc, hLinkMemMc⟩, _, _⟩
    change M.cornerColor.length = 4 * n at hCornerLenM
    change M.portSurfComp.length = 4 * n at hPortSurfLenM
    change (diagramAllArcsFlat M.crossings).length = 4 * n at hArcsLenM
    let c_new : Crossing := (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true)
    have hDc_eq : M_curl.crossings = M.crossings ++ [c_new] := by
      rw [hEq]; rfl
    have hDc_len : M_curl.crossings.length = n + 1 := by
      rw [hDc_eq, List.length_append, List.length_singleton, hn_eq]
    have hMc_nf : M_curl.numFree = f' := by rw [hEq]; rfl
    have hMc_ns : M_curl.numSecondComps = M.numSecondComps := by rw [hEq]; rfl
    have hPos_c : numPosCrossings M_curl.crossings = numPosCrossings M.crossings + 1 := by
      unfold numPosCrossings
      rw [hDc_eq, List.filter_append]
      have hc1 : List.filter crossingIsPos [c_new] = [c_new] := rfl
      rw [hc1, List.length_append, List.length_singleton]
    have hNeg_c : numNegCrossings M_curl.crossings = numNegCrossings M.crossings := by
      unfold numNegCrossings
      rw [hDc_eq, List.filter_append]
      have hnil : List.filter (fun c => !crossingIsPos c) [c_new] = [] := rfl
      rw [hnil, List.append_nil]
    have hRange4 : List.range (4 * (n + 1)) =
        List.range (4 * n) ++ [4 * n, 4 * n + 1, 4 * n + 2, 4 * n + 3] := by
      have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
      rw [h4, List.range_add]
      rfl
    have hArcs_c : diagramAllArcsFlat M_curl.crossings =
        diagramAllArcsFlat M.crossings ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2] := by
      unfold diagramAllArcsFlat
      rw [hDc_eq, List.flatMap_append]
      rfl
    have hSigArc_lt : ∀ p < 4 * n, sigmaArcFlat M_curl.crossings p = sigmaArcFlat M.crossings p := by
      intro p hp
      let q := sigmaArcFlat M.crossings p
      have hq : q < 4 * n := (hArcLtM p).mp hp
      have ⟨hq_ne, hq_lbl⟩ := (hArcCharM p q hp hq).mp rfl
      have hp_c : p < 4 * M_curl.crossings.length := by rw [hDc_len]; omega
      have hq_c : q < 4 * M_curl.crossings.length := by rw [hDc_len]; omega
      symm
      apply (hArcCharMc p q hp_c hq_c).mpr
      refine ⟨hq_ne, ?_⟩
      rw [hArcs_c,
          List.getD_append _ _ 0 q (by omega),
          List.getD_append _ _ 0 p (by omega)]
      exact hq_lbl
    have hSigArc_0 : sigmaArcFlat M_curl.crossings (4 * n) = 4 * n + 1 := by
      symm
      apply (hArcCharMc (4 * n) (4 * n + 1) (by rw [hDc_len]; omega) (by rw [hDc_len]; omega)).mpr
      refine ⟨by omega, ?_⟩
      rw [hArcs_c,
          List.getD_append_right _ _ 0 (4 * n + 1) (by omega),
          List.getD_append_right _ _ 0 (4 * n) (by omega), hArcsLenM]
      have h1 : 4 * n + 1 - 4 * n = 1 := by omega
      have h0 : 4 * n - 4 * n = 0 := by omega
      rw [h1, h0]; rfl
    have hSigArc_1 : sigmaArcFlat M_curl.crossings (4 * n + 1) = 4 * n := by
      symm
      apply (hArcCharMc (4 * n + 1) (4 * n) (by rw [hDc_len]; omega) (by rw [hDc_len]; omega)).mpr
      refine ⟨by omega, ?_⟩
      rw [hArcs_c,
          List.getD_append_right _ _ 0 (4 * n) (by omega),
          List.getD_append_right _ _ 0 (4 * n + 1) (by omega), hArcsLenM]
      have h1 : 4 * n + 1 - 4 * n = 1 := by omega
      have h0 : 4 * n - 4 * n = 0 := by omega
      rw [h1, h0]; rfl
    have hSigArc_2 : sigmaArcFlat M_curl.crossings (4 * n + 2) = 4 * n + 3 := by
      symm
      apply (hArcCharMc (4 * n + 2) (4 * n + 3) (by rw [hDc_len]; omega) (by rw [hDc_len]; omega)).mpr
      refine ⟨by omega, ?_⟩
      rw [hArcs_c,
          List.getD_append_right _ _ 0 (4 * n + 3) (by omega),
          List.getD_append_right _ _ 0 (4 * n + 2) (by omega), hArcsLenM]
      have h3 : 4 * n + 3 - 4 * n = 3 := by omega
      have h2 : 4 * n + 2 - 4 * n = 2 := by omega
      rw [h3, h2]; rfl
    have hSigArc_3 : sigmaArcFlat M_curl.crossings (4 * n + 3) = 4 * n + 2 := by
      symm
      apply (hArcCharMc (4 * n + 3) (4 * n + 2) (by rw [hDc_len]; omega) (by rw [hDc_len]; omega)).mpr
      refine ⟨by omega, ?_⟩
      rw [hArcs_c,
          List.getD_append_right _ _ 0 (4 * n + 2) (by omega),
          List.getD_append_right _ _ 0 (4 * n + 3) (by omega), hArcsLenM]
      have h3 : 4 * n + 3 - 4 * n = 3 := by omega
      have h2 : 4 * n + 2 - 4 * n = 2 := by omega
      rw [h3, h2]; rfl
    have hSigRes_lt : ∀ (v₀ : List Bool) (b_n : Bool), v₀.length = n →
        ∀ p < 4 * n, sigmaResFlat (v₀ ++ [b_n]) p = sigmaResFlat v₀ p := by
      intro v₀ b_n hv₀ p hp
      unfold sigmaResFlat
      dsimp only
      rw [List.getD_append _ _ false (p / 4) (by omega)]
    have hSigRes_suf : ∀ (v₀ : List Bool) (b_n : Bool), v₀.length = n →
        sigmaResFlat (v₀ ++ [b_n]) (4 * n) = (if b_n then 4 * n + 3 else 4 * n + 1) ∧
        sigmaResFlat (v₀ ++ [b_n]) (4 * n + 1) = (if b_n then 4 * n + 2 else 4 * n) ∧
        sigmaResFlat (v₀ ++ [b_n]) (4 * n + 2) = (if b_n then 4 * n + 1 else 4 * n + 3) ∧
        sigmaResFlat (v₀ ++ [b_n]) (4 * n + 3) = (if b_n then 4 * n else 4 * n + 2) := by
      intro v₀ b_n hv₀
      have hget : (v₀ ++ [b_n]).getD n false = b_n := by
        rw [List.getD_append_right _ _ false n (by omega), hv₀, Nat.sub_self]; rfl
      have hd0 : (4 * n) / 4 = n ∧ (4 * n) % 4 = 0 := by omega
      have hd1 : (4 * n + 1) / 4 = n ∧ (4 * n + 1) % 4 = 1 := by omega
      have hd2 : (4 * n + 2) / 4 = n ∧ (4 * n + 2) % 4 = 2 := by omega
      have hd3 : (4 * n + 3) / 4 = n ∧ (4 * n + 3) % 4 = 3 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold sigmaResFlat; dsimp only; rw [hd0.1, hd0.2, hget]; cases b_n <;> simp
      · unfold sigmaResFlat; dsimp only; rw [hd1.1, hd1.2, hget]; cases b_n <;> simp
      · unfold sigmaResFlat; dsimp only; rw [hd2.1, hd2.2, hget]; cases b_n <;> simp
      · unfold sigmaResFlat; dsimp only; rw [hd3.1, hd3.2, hget]; cases b_n <;> simp
    have hCirc_lt : ∀ (v₀ : List Bool) (b_n : Bool), v₀.length = n →
        ∀ p < 4 * n, ∀ q : ℕ,
          (circleOfFlat M_curl.crossings (v₀ ++ [b_n]) p).contains q =
            (circleOfFlat M.crossings v₀ p).contains q := by
      intro v₀ b_n hv₀ p hp q
      have hp_c : p < 4 * M_curl.crossings.length := by rw [hDc_len]; omega
      apply Bool.eq_iff_iff.mpr
      rw [hCircMc (v₀ ++ [b_n]) p hp_c q, hCircM v₀ p hp q]
      constructor
      · rintro ⟨hq_c, hRT⟩
        clear hq_c
        induction hRT with
        | refl => exact ⟨hp, Relation.ReflTransGen.refl⟩
        | tail _ hstep ih =>
            rcases ih with ⟨hb_lt, hRT_D⟩
            rcases hstep with rfl | rfl
            · rw [hSigArc_lt _ hb_lt]
              exact ⟨(hArcLtM _).mp hb_lt, hRT_D.tail (Or.inl rfl)⟩
            · rw [hSigRes_lt v₀ b_n hv₀ _ hb_lt]
              exact ⟨(hResM v₀ _).2.mp hb_lt, hRT_D.tail (Or.inr rfl)⟩
      · rintro ⟨hq_lt, hRT⟩
        change q < 4 * n at hq_lt
        refine ⟨by rw [hDc_len]; omega, ?_⟩
        clear hq_lt
        have haux : ∀ z : ℕ, Relation.ReflTransGen (PortStepRel M.crossings v₀) p z →
            z < 4 * n ∧ Relation.ReflTransGen (PortStepRel M_curl.crossings (v₀ ++ [b_n])) p z := by
          intro z hz
          induction hz with
          | refl => exact ⟨hp, Relation.ReflTransGen.refl⟩
          | tail _ hstep ih =>
              rcases ih with ⟨hb_lt, hRT_c⟩
              rcases hstep with rfl | rfl
              · refine ⟨(hArcLtM _).mp hb_lt, hRT_c.tail (Or.inl ?_)⟩
                exact (hSigArc_lt _ hb_lt).symm
              · refine ⟨(hResM v₀ _).2.mp hb_lt, hRT_c.tail (Or.inr ?_)⟩
                exact (hSigRes_lt v₀ b_n hv₀ _ hb_lt).symm
        exact (haux q hRT).2
    have hDisj_suf_lt : ∀ (v₀ : List Bool) (b_n : Bool), v₀.length = n →
        ∀ p : ℕ, 4 * n ≤ p → p < 4 * n + 4 → ∀ q < 4 * n,
          sameCircleFlat M_curl.crossings (v₀ ++ [b_n]) p q = false := by
      intro v₀ b_n hv₀ p hp_ge hp_lt q hq_lt
      rw [hSymMc (v₀ ++ [b_n]) p q (by rw [hDc_len]; omega) (by rw [hDc_len]; omega)]
      unfold sameCircleFlat
      rw [hCirc_lt v₀ b_n hv₀ q hq_lt p]
      by_contra htr
      simp only [Bool.not_eq_false] at htr
      have hlt : p < 4 * n := ((hCircM v₀ q hq_lt p).mp htr).1
      omega
    have hCirc_f0 : ∀ (v₀ : List Bool), v₀.length = n →
        ∀ p : ℕ, (p = 4 * n ∨ p = 4 * n + 1) → ∀ q : ℕ,
          (circleOfFlat M_curl.crossings (v₀ ++ [false]) p).contains q =
            ((q == 4 * n) || (q == 4 * n + 1)) := by
      intro v₀ hv₀ p hp q
      have hp_c : p < 4 * M_curl.crossings.length := by rw [hDc_len]; omega
      have hsuf := hSigRes_suf v₀ false hv₀
      apply Bool.eq_iff_iff.mpr
      rw [hCircMc (v₀ ++ [false]) p hp_c q]
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hq_c, hRT⟩
        clear hq_c
        induction hRT with
        | refl => exact hp
        | tail _ hstep ih =>
            rcases ih with rfl | rfl <;> rcases hstep with rfl | rfl
            · right; exact hSigArc_0
            · right; rw [hsuf.1]; rfl
            · left; exact hSigArc_1
            · left; rw [hsuf.2.1]; rfl
      · intro hq
        refine ⟨by rw [hDc_len]; omega, ?_⟩
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl hSigArc_0.symm)
        · exact Relation.ReflTransGen.single (Or.inl hSigArc_1.symm)
        · exact Relation.ReflTransGen.refl
    have hCirc_f2 : ∀ (v₀ : List Bool), v₀.length = n →
        ∀ p : ℕ, (p = 4 * n + 2 ∨ p = 4 * n + 3) → ∀ q : ℕ,
          (circleOfFlat M_curl.crossings (v₀ ++ [false]) p).contains q =
            ((q == 4 * n + 2) || (q == 4 * n + 3)) := by
      intro v₀ hv₀ p hp q
      have hp_c : p < 4 * M_curl.crossings.length := by rw [hDc_len]; omega
      have hsuf := hSigRes_suf v₀ false hv₀
      apply Bool.eq_iff_iff.mpr
      rw [hCircMc (v₀ ++ [false]) p hp_c q]
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hq_c, hRT⟩
        clear hq_c
        induction hRT with
        | refl => exact hp
        | tail _ hstep ih =>
            rcases ih with rfl | rfl <;> rcases hstep with rfl | rfl
            · right; exact hSigArc_2
            · right; rw [hsuf.2.2.1]; rfl
            · left; exact hSigArc_3
            · left; rw [hsuf.2.2.2]; rfl
      · intro hq
        refine ⟨by rw [hDc_len]; omega, ?_⟩
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl hSigArc_2.symm)
        · exact Relation.ReflTransGen.single (Or.inl hSigArc_3.symm)
        · exact Relation.ReflTransGen.refl
    have hCirc_t : ∀ (v₀ : List Bool), v₀.length = n →
        ∀ p : ℕ, (p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3) → ∀ q : ℕ,
          (circleOfFlat M_curl.crossings (v₀ ++ [true]) p).contains q =
            ((q == 4 * n) || (q == 4 * n + 1) || (q == 4 * n + 2) || (q == 4 * n + 3)) := by
      intro v₀ hv₀ p hp q
      have hp_c : p < 4 * M_curl.crossings.length := by rw [hDc_len]; omega
      have hsuf := hSigRes_suf v₀ true hv₀
      have hs_01 : PortStepRel M_curl.crossings (v₀ ++ [true]) (4 * n) (4 * n + 1) :=
        Or.inl hSigArc_0.symm
      have hs_12 : PortStepRel M_curl.crossings (v₀ ++ [true]) (4 * n + 1) (4 * n + 2) :=
        Or.inr (by rw [hsuf.2.1]; rfl)
      have hs_03 : PortStepRel M_curl.crossings (v₀ ++ [true]) (4 * n) (4 * n + 3) :=
        Or.inr (by rw [hsuf.1]; rfl)
      have hs_10 : PortStepRel M_curl.crossings (v₀ ++ [true]) (4 * n + 1) (4 * n) :=
        Or.inl hSigArc_1.symm
      have hs_21 : PortStepRel M_curl.crossings (v₀ ++ [true]) (4 * n + 2) (4 * n + 1) :=
        Or.inr (by rw [hsuf.2.2.1]; rfl)
      have hs_30 : PortStepRel M_curl.crossings (v₀ ++ [true]) (4 * n + 3) (4 * n) :=
        Or.inr (by rw [hsuf.2.2.2]; rfl)
      have h4n_to : ∀ z : ℕ, (z = 4 * n ∨ z = 4 * n + 1 ∨ z = 4 * n + 2 ∨ z = 4 * n + 3) →
          Relation.ReflTransGen (PortStepRel M_curl.crossings (v₀ ++ [true])) (4 * n) z := by
        rintro z (rfl | rfl | rfl | rfl)
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single hs_01
        · exact (Relation.ReflTransGen.single hs_01).tail hs_12
        · exact Relation.ReflTransGen.single hs_03
      have h_to_4n : Relation.ReflTransGen (PortStepRel M_curl.crossings (v₀ ++ [true])) p (4 * n) := by
        rcases hp with rfl | rfl | rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single hs_10
        · exact (Relation.ReflTransGen.single hs_21).tail hs_10
        · exact Relation.ReflTransGen.single hs_30
      apply Bool.eq_iff_iff.mpr
      rw [hCircMc (v₀ ++ [true]) p hp_c q]
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]
      constructor
      · rintro ⟨hq_c, hRT⟩
        clear hq_c
        induction hRT with
        | refl => simpa [or_assoc] using hp
        | tail _ hstep ih =>
            rcases ih with rfl | rfl | rfl | rfl <;> rcases hstep with rfl | rfl
            · right; left; exact hSigArc_0
            · right; right; right; rw [hsuf.1]; rfl
            · left; exact hSigArc_1
            · right; right; left; rw [hsuf.2.1]; rfl
            · right; right; right; exact hSigArc_2
            · right; left; rw [hsuf.2.2.1]; rfl
            · right; right; left; exact hSigArc_3
            · left; rw [hsuf.2.2.2]; rfl
      · intro hq
        have hq' : q = 4 * n ∨ q = 4 * n + 1 ∨ q = 4 * n + 2 ∨ q = 4 * n + 3 := by
          simpa [or_assoc] using hq
        exact ⟨by rw [hDc_len]; omega, h_to_4n.trans (h4n_to q hq')⟩
    have hClause6 : ∀ v₀ : List Bool, v₀.length = n →
        circleRepsFlat M_curl.crossings (v₀ ++ [false]) =
          circleRepsFlat M.crossings v₀ ++ [4 * n, 4 * n + 2] ∧
        circleRepsFlat M_curl.crossings (v₀ ++ [true]) =
          circleRepsFlat M.crossings v₀ ++ [4 * n] := by
      intro v₀ hv₀
      have hPrefix : ∀ b_n : Bool,
          (List.range (4 * n)).filter (fun p =>
            (List.range (4 * n) ++ [4 * n, 4 * n + 1, 4 * n + 2, 4 * n + 3]).find?
              (fun q => sameCircleFlat M_curl.crossings (v₀ ++ [b_n]) p q) == some p) =
            circleRepsFlat M.crossings v₀ := by
        intro b_n
        unfold circleRepsFlat
        dsimp only
        rw [hn_eq]
        apply List.filter_congr
        intro p hp_mem
        have hp_lt : p < 4 * n := List.mem_range.mp hp_mem
        rw [List.find?_append]
        have hfind_eq : (List.range (4 * n)).find?
            (fun q => sameCircleFlat M_curl.crossings (v₀ ++ [b_n]) p q) =
            (List.range (4 * n)).find? (fun q => sameCircleFlat M.crossings v₀ p q) := by
          congr 1; funext q
          exact hCirc_lt v₀ b_n hv₀ p hp_lt q
        rw [hfind_eq]
        have hpp : sameCircleFlat M.crossings v₀ p p = true :=
          (hCircM v₀ p hp_lt p).mpr ⟨hp_lt, Relation.ReflTransGen.refl⟩
        cases hopt : (List.range (4 * n)).find? (fun q => sameCircleFlat M.crossings v₀ p q) with
        | none =>
            exfalso
            exact (List.find?_eq_none.mp hopt p hp_mem) hpp
        | some r => rfl
      have hSufNone : ∀ b_n : Bool, ∀ p : ℕ, 4 * n ≤ p → p < 4 * n + 4 →
          (List.range (4 * n)).find?
            (fun q => sameCircleFlat M_curl.crossings (v₀ ++ [b_n]) p q) = none := by
        intro b_n p hp1 hp2
        rw [List.find?_eq_none]
        intro q hq
        rw [hDisj_suf_lt v₀ b_n hv₀ p hp1 hp2 q (List.mem_range.mp hq)]
        decide
      constructor
      · unfold circleRepsFlat
        dsimp only
        rw [hDc_len, hRange4, List.filter_append, hPrefix false]
        congr 1
        have hn0 := hSufNone false (4 * n) (by omega) (by omega)
        have hn1 := hSufNone false (4 * n + 1) (by omega) (by omega)
        have hn2 := hSufNone false (4 * n + 2) (by omega) (by omega)
        have hn3 := hSufNone false (4 * n + 3) (by omega) (by omega)
        simp only [List.filter, List.find?_append, hn0, hn1, hn2, hn3, Option.none_or]
        unfold sameCircleFlat
        simp only [List.find?,
          hCirc_f0 v₀ hv₀ (4 * n) (Or.inl rfl),
          hCirc_f0 v₀ hv₀ (4 * n + 1) (Or.inr rfl),
          hCirc_f2 v₀ hv₀ (4 * n + 2) (Or.inl rfl),
          hCirc_f2 v₀ hv₀ (4 * n + 3) (Or.inr rfl)]
        have b01 : (4 * n == 4 * n + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        have b02 : (4 * n == 4 * n + 2) = false := beq_eq_false_iff_ne.mpr (by omega)
        have b03 : (4 * n == 4 * n + 3) = false := beq_eq_false_iff_ne.mpr (by omega)
        have b12 : (4 * n + 1 == 4 * n + 2) = false := beq_eq_false_iff_ne.mpr (by omega)
        have b13 : (4 * n + 1 == 4 * n + 3) = false := beq_eq_false_iff_ne.mpr (by omega)
        have b23 : (4 * n + 2 == 4 * n + 3) = false := beq_eq_false_iff_ne.mpr (by omega)
        have s01 : (some (4 * n) == some (4 * n + 1)) = false := by simp [b01]
        have s23 : (some (4 * n + 2) == some (4 * n + 3)) = false := by simp [b23]
        simp only [beq_self_eq_true, b01, b02, b03, b12, b13, b23, Bool.or_false, s01, s23]
      · unfold circleRepsFlat
        dsimp only
        rw [hDc_len, hRange4, List.filter_append, hPrefix true]
        congr 1
        have hn0 := hSufNone true (4 * n) (by omega) (by omega)
        have hn1 := hSufNone true (4 * n + 1) (by omega) (by omega)
        have hn2 := hSufNone true (4 * n + 2) (by omega) (by omega)
        have hn3 := hSufNone true (4 * n + 3) (by omega) (by omega)
        simp only [List.filter, List.find?_append, hn0, hn1, hn2, hn3, Option.none_or]
        unfold sameCircleFlat
        simp only [List.find?,
          hCirc_t v₀ hv₀ (4 * n) (Or.inl rfl),
          hCirc_t v₀ hv₀ (4 * n + 1) (Or.inr (Or.inl rfl)),
          hCirc_t v₀ hv₀ (4 * n + 2) (Or.inr (Or.inr (Or.inl rfl))),
          hCirc_t v₀ hv₀ (4 * n + 3) (Or.inr (Or.inr (Or.inr rfl)))]
        have b01 : (4 * n == 4 * n + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        have b02 : (4 * n == 4 * n + 2) = false := beq_eq_false_iff_ne.mpr (by omega)
        have b03 : (4 * n == 4 * n + 3) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [beq_self_eq_true, Bool.true_or]
        have s01 : (some (4 * n) == some (4 * n + 1)) = false := by simp [b01]
        have s02 : (some (4 * n) == some (4 * n + 2)) = false := by simp [b02]
        have s03 : (some (4 * n) == some (4 * n + 3)) = false := by simp [b03]
        simp only [s01, s02, s03]
    have hClause9 : ∀ g₀ ∈ allValidLeeGens M.crossings, g₀.1.length = n ∧ g₀.2.length = 4 * n := by
      intro g₀ hg₀
      have hval := (hLeeMemM g₀).mp hg₀
      unfold isValidLeeGen at hval
      dsimp only at hval
      simp only [Bool.and_eq_true, beq_iff_eq, hn_eq] at hval
      exact ⟨hval.1.1, hval.1.2⟩
    have hValidDc_char : ∀ (v₀ fp₀ : List Bool) (b_n s0 s1 s2 s3 : Bool),
        v₀.length = n → fp₀.length = 4 * n →
        (isValidLeeGen M_curl.crossings (v₀ ++ [b_n], fp₀ ++ [s0, s1, s2, s3]) = true ↔
          isValidLeeGen M.crossings (v₀, fp₀) = true ∧
          ((b_n = false ∧ s1 = s0 ∧ s3 = s2) ∨ (b_n = true ∧ s1 = s0 ∧ s2 = s0 ∧ s3 = s0))) := by
      intro v₀ fp₀ b_n s0 s1 s2 s3 hv₀ hfp₀
      unfold isValidLeeGen
      dsimp only
      rw [hDc_len, hn_eq, hRange4, List.all_append]
      have hlen1 : ((v₀ ++ [b_n]).length == n + 1) = true := by simp [hv₀]
      have hlen2 : ((fp₀ ++ [s0, s1, s2, s3]).length == 4 * (n + 1)) = true := by
        simp [hfp₀]; omega
      have hlenD1 : (v₀.length == n) = true := by simp [hv₀]
      have hlenD2 : (fp₀.length == 4 * n) = true := by simp [hfp₀]
      simp only [hlen1, hlen2, hlenD1, hlenD2, Bool.true_and, Bool.and_eq_true]
      have hPrefAll : (List.range (4 * n)).all (fun p =>
          ((fp₀ ++ [s0, s1, s2, s3]).getD (sigmaArcFlat M_curl.crossings p) false ==
            (fp₀ ++ [s0, s1, s2, s3]).getD p false) &&
          ((fp₀ ++ [s0, s1, s2, s3]).getD (sigmaResFlat (v₀ ++ [b_n]) p) false ==
            (fp₀ ++ [s0, s1, s2, s3]).getD p false)) =
        (List.range (4 * n)).all (fun p =>
          (fp₀.getD (sigmaArcFlat M.crossings p) false == fp₀.getD p false) &&
          (fp₀.getD (sigmaResFlat v₀ p) false == fp₀.getD p false)) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' (fun p => imp_congr_right (fun hp => ?_))
        have hp_lt : p < 4 * n := List.mem_range.mp hp
        have ha_lt : sigmaArcFlat M.crossings p < 4 * n := (hArcLtM p).mp hp_lt
        have hr_lt : sigmaResFlat v₀ p < 4 * n := (hResM v₀ p).2.mp hp_lt
        rw [hSigArc_lt p hp_lt, hSigRes_lt v₀ b_n hv₀ p hp_lt,
            List.getD_append _ _ false p (by omega),
            List.getD_append _ _ false (sigmaArcFlat M.crossings p) (by omega),
            List.getD_append _ _ false (sigmaResFlat v₀ p) (by omega)]
      rw [hPrefAll]
      apply and_congr_right'
      have hsuf := hSigRes_suf v₀ b_n hv₀
      have hg0 : (fp₀ ++ [s0, s1, s2, s3]).getD (4 * n) false = s0 := by
        rw [List.getD_append_right _ _ false (4 * n) (by omega), hfp₀, Nat.sub_self]; rfl
      have hg1 : (fp₀ ++ [s0, s1, s2, s3]).getD (4 * n + 1) false = s1 := by
        rw [List.getD_append_right _ _ false (4 * n + 1) (by omega), hfp₀]
        have h : 4 * n + 1 - 4 * n = 1 := by omega
        rw [h]; rfl
      have hg2 : (fp₀ ++ [s0, s1, s2, s3]).getD (4 * n + 2) false = s2 := by
        rw [List.getD_append_right _ _ false (4 * n + 2) (by omega), hfp₀]
        have h : 4 * n + 2 - 4 * n = 2 := by omega
        rw [h]; rfl
      have hg3 : (fp₀ ++ [s0, s1, s2, s3]).getD (4 * n + 3) false = s3 := by
        rw [List.getD_append_right _ _ false (4 * n + 3) (by omega), hfp₀]
        have h : 4 * n + 3 - 4 * n = 3 := by omega
        rw [h]; rfl
      simp only [List.all_cons, List.all_nil, Bool.and_true,
        hSigArc_0, hSigArc_1, hSigArc_2, hSigArc_3,
        hsuf.1, hsuf.2.1, hsuf.2.2.1, hsuf.2.2.2]
      cases b_n <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, hg0, hg1, hg2, hg3] <;>
        cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide
    have hClause7 : (allValidLinkLeeGens M).Perm curlSourceGens := by
      have hNodupR : curlSourceGens.Nodup := by
        dsimp only [curlSourceGens]
        rw [List.nodup_flatMap]
        refine ⟨?_, hLeeNodupM.imp_of_mem (fun {g₁ g₂} _ _ hne => List.disjoint_left.mpr ?_)⟩
        · intro g₀ _
          rw [List.nodup_flatMap]
          refine ⟨?_, (hBoolLists f').1.imp_of_mem (fun {ff₁ ff₂} hff₁ hff₂ hne =>
            List.disjoint_left.mpr ?_)⟩
          · intro ff₀ _; simp
          · intro z hz₁ hz₂
            have hl₁ : ff₁.length = f' := ((hBoolLists f').2 ff₁).mp hff₁
            have hl₂ : ff₂.length = f' := ((hBoolLists f').2 ff₂).mp hff₂
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
            rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;>
              injection h with _ hrest <;> injection hrest with _ hff <;>
              exact hne ((List.append_inj hff (hl₁.trans hl₂.symm)).1)
        · intro z hz₁ hz₂
          rw [List.mem_flatMap] at hz₁ hz₂
          rcases hz₁ with ⟨ff₁, _, hz₁⟩
          rcases hz₂ with ⟨ff₂, _, hz₂⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;>
            injection h with h1 hrest <;> injection hrest with h2 _ <;>
            exact hne (Prod.ext h1 h2)
      rw [List.perm_ext_iff_of_nodup hLinkNodupM hNodupR]
      intro g
      rw [hLinkMemM]
      dsimp only [curlSourceGens]
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hvg, hff_len⟩
        let ff₀ := g.2.2.take f'
        let tl := g.2.2.drop f'
        have htl_len : tl.length = 1 := by simp [tl, hff_len]; omega
        rcases htl : tl with _ | ⟨b, _ | _⟩
        · simp [htl] at htl_len
        · refine ⟨(g.1, g.2.1), (hLeeMemM _).mpr hvg, ff₀,
            ((hBoolLists f').2 ff₀).mpr (by simp [ff₀, hff_len]; omega), ?_⟩
          have hsplit : ff₀ ++ [b] = g.2.2 := by
            rw [← htl]; exact List.take_append_drop f' g.2.2
          rcases g with ⟨v, fp, ff⟩
          cases b
          · left; simp only [Prod.mk.injEq, true_and]; exact hsplit.symm
          · right; simp only [Prod.mk.injEq, true_and]; exact hsplit.symm
        · simp [htl] at htl_len
      · rintro ⟨g₀, hg₀, ff₀, hff₀, hEqG | hEqG⟩ <;> {
          subst hEqG
          exact ⟨(hLeeMemM g₀).mp hg₀, by
            rw [List.length_append, List.length_singleton, ((hBoolLists f').2 ff₀).mp hff₀, hf']⟩
        }
    have hClause8 : (allValidLinkLeeGens M_curl).Perm (curlTargetGens0 ++ curlTargetGens1) := by
      have hNodup0 : curlTargetGens0.Nodup := by
        dsimp only [curlTargetGens0]
        rw [List.nodup_flatMap]
        refine ⟨?_, hLeeNodupM.imp_of_mem (fun {g₁ g₂} hg₁ hg₂ hne => List.disjoint_left.mpr ?_)⟩
        · intro g₀ _
          rw [List.nodup_flatMap]
          refine ⟨?_, (hBoolLists f').1.imp_of_mem (fun {ff₁ ff₂} _ _ hne =>
            List.disjoint_left.mpr ?_)⟩
          · intro ff₀ _; simp [curlGen0]
          · intro z hz₁ hz₂
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
            rcases hz₁ with rfl | rfl | rfl | rfl <;>
              rcases hz₂ with h | h | h | h <;>
              exact hne (congrArg (fun x : LinkLeeGen => x.2.2) h)
        · intro z hz₁ hz₂
          rw [List.mem_flatMap] at hz₁ hz₂
          rcases hz₁ with ⟨ff₁, _, hz₁⟩
          rcases hz₂ with ⟨ff₂, _, hz₂⟩
          have hl₁ := hClause9 g₁ hg₁
          have hl₂ := hClause9 g₂ hg₂
          have hv_eq : ∃ x₁ y₁ x₂ y₂ : Bool,
              g₁.1 ++ [false] = g₂.1 ++ [false] ∧
              g₁.2 ++ [x₁, x₁, y₁, y₁] = g₂.2 ++ [x₂, x₂, y₂, y₂] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
            rcases hz₁ with rfl | rfl | rfl | rfl <;>
              rcases hz₂ with h | h | h | h <;>
              exact ⟨_, _, _, _, congrArg Prod.fst h, congrArg (fun u : LinkLeeGen => u.2.1) h⟩
          rcases hv_eq with ⟨_, _, _, _, heq1, heq2⟩
          exact hne (Prod.ext
            ((List.append_inj heq1 (hl₁.1.trans hl₂.1.symm)).1)
            ((List.append_inj heq2 (hl₁.2.trans hl₂.2.symm)).1))
      have hNodup1 : curlTargetGens1.Nodup := by
        dsimp only [curlTargetGens1]
        rw [List.nodup_flatMap]
        refine ⟨?_, hLeeNodupM.imp_of_mem (fun {g₁ g₂} hg₁ hg₂ hne => List.disjoint_left.mpr ?_)⟩
        · intro g₀ _
          rw [List.nodup_flatMap]
          refine ⟨?_, (hBoolLists f').1.imp_of_mem (fun {ff₁ ff₂} _ _ hne =>
            List.disjoint_left.mpr ?_)⟩
          · intro ff₀ _; simp [curlGen1]
          · intro z hz₁ hz₂
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
            rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;>
              exact hne (congrArg (fun x : LinkLeeGen => x.2.2) h)
        · intro z hz₁ hz₂
          rw [List.mem_flatMap] at hz₁ hz₂
          rcases hz₁ with ⟨ff₁, _, hz₁⟩
          rcases hz₂ with ⟨ff₂, _, hz₂⟩
          have hl₁ := hClause9 g₁ hg₁
          have hl₂ := hClause9 g₂ hg₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;>
            exact hne (Prod.ext
              ((List.append_inj (congrArg Prod.fst h) (hl₁.1.trans hl₂.1.symm)).1)
              ((List.append_inj (congrArg (fun u : LinkLeeGen => u.2.1) h) (hl₁.2.trans hl₂.2.symm)).1))
      have hNodup01 : (curlTargetGens0 ++ curlTargetGens1).Nodup := by
        rw [List.nodup_append]
        refine ⟨hNodup0, hNodup1, ?_⟩
        intro a ha b hb hab
        dsimp only [curlTargetGens0, curlTargetGens1] at ha hb
        rw [List.mem_flatMap] at ha hb
        rcases ha with ⟨g₁, hg₁, ha⟩
        rcases hb with ⟨g₂, hg₂, hb⟩
        rw [List.mem_flatMap] at ha hb
        rcases ha with ⟨ff₁, _, ha⟩
        rcases hb with ⟨ff₂, _, hb⟩
        have hl₁ := (hClause9 g₁ hg₁).1
        have hl₂ := (hClause9 g₂ hg₂).1
        have ha1 : a.1 = g₁.1 ++ [false] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> rfl
        have hb1 : b.1 = g₂.1 ++ [true] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> rfl
        have heq : g₁.1 ++ [false] = g₂.1 ++ [true] := by rw [← ha1, ← hb1, hab]
        have hft := (List.append_inj heq (hl₁.trans hl₂.symm)).2
        simp at hft
      rw [List.perm_ext_iff_of_nodup hLinkNodupMc hNodup01]
      intro g
      rw [hLinkMemMc, hMc_nf, List.mem_append]
      constructor
      · rintro ⟨hvg, hff_len⟩
        have hvg' := hvg
        unfold isValidLeeGen at hvg'
        dsimp only at hvg'
        simp only [Bool.and_eq_true, beq_iff_eq] at hvg'
        have hv_len : g.1.length = n + 1 := by rw [hvg'.1.1, hDc_len]
        have hfp_len : g.2.1.length = 4 * n + 4 := by rw [hvg'.1.2, hDc_len]; omega
        let v₀ := g.1.take n
        let tv := g.1.drop n
        have htv_len : tv.length = 1 := by simp [tv, hv_len]
        let fp₀ := g.2.1.take (4 * n)
        let tfp := g.2.1.drop (4 * n)
        have htfp_len : tfp.length = 4 := by simp [tfp, hfp_len]
        have hv₀_len : v₀.length = n := by simp [v₀, hv_len]
        have hfp₀_len : fp₀.length = 4 * n := by simp [fp₀, hfp_len]
        rcases htv : tv with _ | ⟨b_n, _ | _⟩
        · simp [htv] at htv_len
        · rcases htfp : tfp with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩
          · simp [htfp] at htfp_len
          · simp [htfp] at htfp_len
          · simp [htfp] at htfp_len
          · simp [htfp] at htfp_len
          · have hv_eq : g.1 = v₀ ++ [b_n] := by
              rw [← (List.take_append_drop n g.1), ← htv]
            have hfp_eq : g.2.1 = fp₀ ++ [s0, s1, s2, s3] := by
              rw [← (List.take_append_drop (4 * n) g.2.1), ← htfp]
            rw [hv_eq, hfp_eq] at hvg
            obtain ⟨hvalD, hsuf_cases⟩ :=
              (hValidDc_char v₀ fp₀ b_n s0 s1 s2 s3 hv₀_len hfp₀_len).mp hvg
            have hg₀_mem : (v₀, fp₀) ∈ allValidLeeGens M.crossings := (hLeeMemM _).mpr hvalD
            have hff_mem : g.2.2 ∈ allBoolLists f' := ((hBoolLists f').2 _).mpr hff_len
            have hg_eq : g = (v₀ ++ [b_n], fp₀ ++ [s0, s1, s2, s3], g.2.2) := by
              rcases g with ⟨gv, gfp, gff⟩
              exact Prod.ext hv_eq (Prod.ext hfp_eq rfl)
            rw [hg_eq]
            rcases hsuf_cases with ⟨hb, hs1, hs3⟩ | ⟨hb, hs1, hs2, hs3⟩
            · left
              rw [hb, hs1, hs3]
              dsimp only [curlTargetGens0]
              rw [List.mem_flatMap]
              refine ⟨(v₀, fp₀), hg₀_mem, ?_⟩
              rw [List.mem_flatMap]
              refine ⟨g.2.2, hff_mem, ?_⟩
              cases s0 <;> cases s2 <;> simp [curlGen0]
            · right
              rw [hb, hs1, hs2, hs3]
              dsimp only [curlTargetGens1]
              rw [List.mem_flatMap]
              refine ⟨(v₀, fp₀), hg₀_mem, ?_⟩
              rw [List.mem_flatMap]
              refine ⟨g.2.2, hff_mem, ?_⟩
              cases s0 <;> simp [curlGen1]
          · simp [htfp] at htfp_len
        · simp [htv] at htv_len
      · rintro (h0 | h1)
        · dsimp only [curlTargetGens0] at h0
          rw [List.mem_flatMap] at h0
          rcases h0 with ⟨g₀, hg₀, h0⟩
          rw [List.mem_flatMap] at h0
          rcases h0 with ⟨ff₀, hff₀, h0⟩
          have hl := hClause9 g₀ hg₀
          have hvD : isValidLeeGen M.crossings g₀ = true := (hLeeMemM g₀).mp hg₀
          have hff_l : ff₀.length = f' := ((hBoolLists f').2 ff₀).mp hff₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
          rcases h0 with rfl | rfl | rfl | rfl <;>
            exact ⟨(hValidDc_char g₀.1 g₀.2 false _ _ _ _ hl.1 hl.2).mpr
              ⟨hvD, Or.inl ⟨rfl, rfl, rfl⟩⟩, hff_l⟩
        · dsimp only [curlTargetGens1] at h1
          rw [List.mem_flatMap] at h1
          rcases h1 with ⟨g₀, hg₀, h1⟩
          rw [List.mem_flatMap] at h1
          rcases h1 with ⟨ff₀, hff₀, h1⟩
          have hl := hClause9 g₀ hg₀
          have hvD : isValidLeeGen M.crossings g₀ = true := (hLeeMemM g₀).mp hg₀
          have hff_l : ff₀.length = f' := ((hBoolLists f').2 ff₀).mp hff₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;>
            exact ⟨(hValidDc_char g₀.1 g₀.2 true _ _ _ _ hl.1 hl.2).mpr
              ⟨hvD, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩, hff_l⟩
    have hSetCirc_lt : ∀ (C_c C₀ : List ℕ) (b : Bool) (fp₀ : List Bool) (s0 s1 s2 s3 : Bool),
        fp₀.length = 4 * n →
        (∀ p < 4 * n, C_c.contains p = C₀.contains p) →
        (∀ p : ℕ, 4 * n ≤ p → p < 4 * n + 4 → C_c.contains p = false) →
        setCircleLabelFlat (n + 1) C_c b (fp₀ ++ [s0, s1, s2, s3]) =
          setCircleLabelFlat n C₀ b fp₀ ++ [s0, s1, s2, s3] := by
      intro C_c C₀ b fp₀ s0 s1 s2 s3 hfp₀ hEqC hOutC
      unfold setCircleLabelFlat
      rw [hRange4, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro p hp_mem
        have hp_lt : p < 4 * n := List.mem_range.mp hp_mem
        rw [hEqC p hp_lt, List.getD_append _ _ false p (by omega)]
      · have hc0 := hOutC (4 * n) (by omega) (by omega)
        have hc1 := hOutC (4 * n + 1) (by omega) (by omega)
        have hc2 := hOutC (4 * n + 2) (by omega) (by omega)
        have hc3 := hOutC (4 * n + 3) (by omega) (by omega)
        simp only [List.map, hc0, hc1, hc2, hc3, Bool.false_eq_true, ite_false]
        rw [List.getD_append_right _ _ false (4 * n) (by omega),
            List.getD_append_right _ _ false (4 * n + 1) (by omega),
            List.getD_append_right _ _ false (4 * n + 2) (by omega),
            List.getD_append_right _ _ false (4 * n + 3) (by omega), hfp₀]
        have d0 : 4 * n - 4 * n = 0 := by omega
        have d1 : 4 * n + 1 - 4 * n = 1 := by omega
        have d2 : 4 * n + 2 - 4 * n = 2 := by omega
        have d3 : 4 * n + 3 - 4 * n = 3 := by omega
        rw [d0, d1, d2, d3]; rfl
    have hEdge_lt : ∀ (v₀ fp₀ v'₀ fp'₀ : List Bool)
        (b_n b'_n s0 s1 s2 s3 s'0 s'1 s'2 s'3 : Bool) (r : ℕ),
        v₀.length = n → fp₀.length = 4 * n →
        v'₀.length = n → fp'₀.length = 4 * n →
        r < n →
        leeEdgeCoeffInt M_curl.crossings
          (v₀ ++ [b_n], fp₀ ++ [s0, s1, s2, s3])
          (v'₀ ++ [b'_n], fp'₀ ++ [s'0, s'1, s'2, s'3]) r =
        if (b_n == b'_n) && ([s0, s1, s2, s3] == [s'0, s'1, s'2, s'3]) then
          leeEdgeCoeffInt M.crossings (v₀, fp₀) (v'₀, fp'₀) r
        else 0 := by
      intro v₀ fp₀ v'₀ fp'₀ b_n b'_n s0 s1 s2 s3 s'0 s'1 s'2 s'3 r hv₀ hfp₀ hv'₀ hfp'₀ hr
      unfold leeEdgeCoeffInt
      dsimp only
      rw [hDc_len, hn_eq, List.getD_append _ _ false r (by omega)]
      by_cases hvr : v₀.getD r false = true
      · simp only [hvr, ite_true]; simp
      · have hvr_f : v₀.getD r false = false := Bool.eq_false_iff.mpr hvr
        simp only [hvr_f, Bool.false_eq_true, ite_false]
        have hset_v : (v₀ ++ [b_n]).set r true = v₀.set r true ++ [b_n] :=
          List.set_append_left r true (by omega)
        have hv_set_len : (v₀.set r true).length = n := by simp [hv₀]
        have hkosz : koszulSignInt (v₀ ++ [b_n]) r = koszulSignInt v₀ r := by
          unfold koszulSignInt
          rw [List.take_append_of_le_length (by omega)]
        have hb0_eq : (fp₀ ++ [s0, s1, s2, s3]).getD (4 * r) false = fp₀.getD (4 * r) false :=
          List.getD_append _ _ false (4 * r) (by omega)
        have hb2_eq : (fp₀ ++ [s0, s1, s2, s3]).getD (4 * r + 2) false = fp₀.getD (4 * r + 2) false :=
          List.getD_append _ _ false (4 * r + 2) (by omega)
        have hsc_eq : sameCircleFlat M_curl.crossings (v₀ ++ [b_n]) (4 * r) (4 * r + 2) =
            sameCircleFlat M.crossings v₀ (4 * r) (4 * r + 2) :=
          hCirc_lt v₀ b_n hv₀ (4 * r) (by omega) (4 * r + 2)
        have hPairEq : ∀ (fout : List Bool), fout.length = 4 * n →
            (((v'₀ ++ [b'_n], fp'₀ ++ [s'0, s'1, s'2, s'3]) ==
              (v₀.set r true ++ [b_n], fout ++ [s0, s1, s2, s3])) =
             (((b_n == b'_n) && ([s0, s1, s2, s3] == [s'0, s'1, s'2, s'3])) &&
              ((v'₀, fp'₀) == (v₀.set r true, fout)))) := by
          intro fout hfout
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨hv_eq, hb_eq⟩ := List.append_inj h1 (hv'₀.trans hv_set_len.symm)
            obtain ⟨hfp_eq, hs_eq⟩ := List.append_inj h2 (hfp'₀.trans hfout.symm)
            simp only [List.cons.injEq, and_true] at hb_eq
            exact ⟨⟨hb_eq.symm, hs_eq.symm⟩, ⟨hv_eq, hfp_eq⟩⟩
          · rintro ⟨⟨hb_eq, hs_eq⟩, ⟨hv_eq, hfp_eq⟩⟩
            exact ⟨by rw [hv_eq, hb_eq], by rw [hfp_eq, hs_eq]⟩
        have hC_out : ∀ p < 4 * n, ∀ q : ℕ, 4 * n ≤ q →
            (circleOfFlat M_curl.crossings (v₀.set r true ++ [b_n]) p).contains q = false := by
          intro p hp q hq
          rw [hCirc_lt (v₀.set r true) b_n hv_set_len p hp q]
          by_contra htr
          simp only [Bool.not_eq_false] at htr
          have hlt : q < 4 * n := ((hCircM (v₀.set r true) p hp q).mp htr).1
          omega
        rw [hset_v, hkosz, hb0_eq, hb2_eq, hsc_eq]
        cases hsc_val : sameCircleFlat M.crossings v₀ (4 * r) (4 * r + 2)
        · simp only [Bool.not_false, ite_true]
          have hf_eq := hSetCirc_lt
            (circleOfFlat M_curl.crossings (v₀.set r true ++ [b_n]) (4 * r))
            (circleOfFlat M.crossings (v₀.set r true) (4 * r))
            (fp₀.getD (4 * r) false == fp₀.getD (4 * r + 2) false)
            fp₀ s0 s1 s2 s3 hfp₀
            (fun p hp => hCirc_lt (v₀.set r true) b_n hv_set_len (4 * r) (by omega) p)
            (fun q hq _ => hC_out (4 * r) (by omega) q hq)
          have hf_len : (setCircleLabelFlat n (circleOfFlat M.crossings (v₀.set r true) (4 * r))
              (fp₀.getD (4 * r) false == fp₀.getD (4 * r + 2) false) fp₀).length = 4 * n := by
            unfold setCircleLabelFlat; simp
          rw [hf_eq, hPairEq _ hf_len]
          cases ((b_n == b'_n) && ([s0, s1, s2, s3] == [s'0, s'1, s'2, s'3])) <;> simp
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          have hStep2 : ∀ (bA bB : Bool),
              setCircleLabelFlat (n + 1) (circleOfFlat M_curl.crossings (v₀.set r true ++ [b_n]) (4 * r)) bA
                (setCircleLabelFlat (n + 1) (circleOfFlat M_curl.crossings (v₀.set r true ++ [b_n]) (4 * r + 1)) bB
                  (fp₀ ++ [s0, s1, s2, s3])) =
              setCircleLabelFlat n (circleOfFlat M.crossings (v₀.set r true) (4 * r)) bA
                (setCircleLabelFlat n (circleOfFlat M.crossings (v₀.set r true) (4 * r + 1)) bB fp₀) ++
                [s0, s1, s2, s3] := by
            intro bA bB
            have h1 := hSetCirc_lt
              (circleOfFlat M_curl.crossings (v₀.set r true ++ [b_n]) (4 * r + 1))
              (circleOfFlat M.crossings (v₀.set r true) (4 * r + 1)) bB fp₀ s0 s1 s2 s3 hfp₀
              (fun p hp => hCirc_lt (v₀.set r true) b_n hv_set_len (4 * r + 1) (by omega) p)
              (fun q hq _ => hC_out (4 * r + 1) (by omega) q hq)
            rw [h1]
            exact hSetCirc_lt
              (circleOfFlat M_curl.crossings (v₀.set r true ++ [b_n]) (4 * r))
              (circleOfFlat M.crossings (v₀.set r true) (4 * r)) bA _ s0 s1 s2 s3
              (by unfold setCircleLabelFlat; simp)
              (fun p hp => hCirc_lt (v₀.set r true) b_n hv_set_len (4 * r) (by omega) p)
              (fun q hq _ => hC_out (4 * r) (by omega) q hq)
          cases fp₀.getD (4 * r) false
          · simp only [Bool.false_eq_true, ite_false]
            rw [hStep2 false false, hStep2 true true,
                hPairEq _ (by unfold setCircleLabelFlat; simp),
                hPairEq _ (by unfold setCircleLabelFlat; simp)]
            cases ((b_n == b'_n) && ([s0, s1, s2, s3] == [s'0, s'1, s'2, s'3])) <;> simp
          · simp only [ite_true]
            rw [hStep2 true false, hStep2 false true,
                hPairEq _ (by unfold setCircleLabelFlat; simp),
                hPairEq _ (by unfold setCircleLabelFlat; simp)]
            cases ((b_n == b'_n) && ([s0, s1, s2, s3] == [s'0, s'1, s'2, s'3])) <;> simp
    have hEdge_n_false : ∀ (v₀ fp₀ : List Bool) (x y : Bool) (g'_c : LeeGen),
        v₀.length = n → fp₀.length = 4 * n →
        leeEdgeCoeffInt M_curl.crossings (v₀ ++ [false], fp₀ ++ [x, x, y, y]) g'_c n =
          if g'_c == (v₀ ++ [true], fp₀ ++ [x == y, x == y, x == y, x == y]) then
            koszulSignInt (v₀ ++ [false]) n
          else 0 := by
      intro v₀ fp₀ x y g'_c hv₀ hfp₀
      unfold leeEdgeCoeffInt
      dsimp only
      have hvn : (v₀ ++ [false]).getD n false = false := by
        rw [List.getD_append_right _ _ false n (by omega), hv₀, Nat.sub_self]; rfl
      have hvset : (v₀ ++ [false]).set n true = v₀ ++ [true] := by
        rw [List.set_append_right n true (by omega), hv₀, Nat.sub_self]; rfl
      have hsc : sameCircleFlat M_curl.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = false := by
        unfold sameCircleFlat
        rw [hCirc_f0 v₀ hv₀ (4 * n) (Or.inl rfl) (4 * n + 2)]
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
      have hb0 : (fp₀ ++ [x, x, y, y]).getD (4 * n) false = x := by
        rw [List.getD_append_right _ _ false (4 * n) (by omega), hfp₀, Nat.sub_self]; rfl
      have hb2 : (fp₀ ++ [x, x, y, y]).getD (4 * n + 2) false = y := by
        rw [List.getD_append_right _ _ false (4 * n + 2) (by omega), hfp₀]
        have h : 4 * n + 2 - 4 * n = 2 := by omega
        rw [h]; rfl
      simp only [hDc_len, hvn, Bool.false_eq_true, ite_false, hvset, hsc, Bool.not_false,
        ite_true, hb0, hb2]
      have hfout : setCircleLabelFlat (n + 1)
          (circleOfFlat M_curl.crossings (v₀ ++ [true]) (4 * n)) (x == y)
          (fp₀ ++ [x, x, y, y]) = fp₀ ++ [x == y, x == y, x == y, x == y] := by
        unfold setCircleLabelFlat
        rw [hRange4, List.map_append]
        congr 1
        · have hmap_id : (List.range (4 * n)).map (fun p =>
              if (circleOfFlat M_curl.crossings (v₀ ++ [true]) (4 * n)).contains p then (x == y)
              else (fp₀ ++ [x, x, y, y]).getD p false) =
              (List.range (4 * n)).map (fun p => fp₀.getD p false) := by
            apply List.map_congr_left
            intro p hp_mem
            have hp_lt : p < 4 * n := List.mem_range.mp hp_mem
            have hc_f : (circleOfFlat M_curl.crossings (v₀ ++ [true]) (4 * n)).contains p = false :=
              hDisj_suf_lt v₀ true hv₀ (4 * n) (by omega) (by omega) p hp_lt
            rw [hc_f]
            simp only [Bool.false_eq_true, ite_false]
            exact List.getD_append _ _ false p (by omega)
          rw [hmap_id]
          apply List.ext_getElem
          · simp [hfp₀]
          · intro i h1 h2
            simp [List.getD_eq_getElem?_getD, h2]
        · simp only [List.map, hCirc_t v₀ hv₀ (4 * n) (Or.inl rfl)]
          simp
      rw [hfout]
    have hClause10 : ∀ (g₀ g'₀ : LeeGen),
        g₀ ∈ allValidLeeGens M.crossings →
        g'₀ ∈ allValidLeeGens M.crossings →
        (∀ (x y x' y' : Bool),
          leeDiffCoeffInt M_curl.crossings
            (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y])
            (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) =
            if (x == x') && (y == y') then leeDiffCoeffInt M.crossings g₀ g'₀ else 0) ∧
        (∀ (x y w' : Bool),
          leeDiffCoeffInt M_curl.crossings
            (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y])
            (g'₀.1 ++ [true], g'₀.2 ++ [w', w', w', w']) =
            if (g₀ == g'₀) && ((x == y) == w') then koszulSignInt (g₀.1 ++ [false]) n else 0) ∧
        (∀ (w x' y' : Bool),
          leeDiffCoeffInt M_curl.crossings
            (g₀.1 ++ [true], g₀.2 ++ [w, w, w, w])
            (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) = 0) := by
      intro g₀ g'₀ hg₀ hg'₀
      have hl := hClause9 g₀ hg₀
      have hl' := hClause9 g'₀ hg'₀
      have hvD : isValidLeeGen M.crossings g₀ = true := (hLeeMemM g₀).mp hg₀
      refine ⟨?_, ?_, ?_⟩
      · intro x y x' y'
        have hv_c : isValidLeeGen M_curl.crossings (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y]) = true :=
          (hValidDc_char g₀.1 g₀.2 false x x y y hl.1 hl.2).mpr ⟨hvD, Or.inl ⟨rfl, rfl, rfl⟩⟩
        unfold leeDiffCoeffInt
        simp only [hv_c, hvD, ite_true]
        rw [hDc_len, hn_eq, List.range_succ, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton]
        rw [hEdge_n_false g₀.1 g₀.2 x y _ hl.1 hl.2]
        have hne_n : ((g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) ==
            (g₀.1 ++ [true], g₀.2 ++ [x == y, x == y, x == y, x == y])) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          rw [beq_iff_eq, Prod.mk.injEq] at heq
          have hft := (List.append_inj heq.1 (hl'.1.trans hl.1.symm)).2
          simp at hft
        simp only [hne_n, Bool.false_eq_true, ite_false, add_zero]
        have hsuf_beq : ([x, x, y, y] == [x', x', y', y']) = ((x == x') && (y == y')) := by
          cases x <;> cases y <;> cases x' <;> cases y' <;> rfl
        have hmap_eq : ((List.range n).map (fun r =>
            leeEdgeCoeffInt M_curl.crossings (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y])
              (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) r)) =
            (List.range n).map (fun r =>
              if (x == x') && (y == y') then leeEdgeCoeffInt M.crossings g₀ g'₀ r else 0) := by
          apply List.map_congr_left
          intro r hr_mem
          rw [hEdge_lt g₀.1 g₀.2 g'₀.1 g'₀.2 false false x x y y x' x' y' y' r
            hl.1 hl.2 hl'.1 hl'.2 (List.mem_range.mp hr_mem)]
          simp [hsuf_beq]
        rw [hmap_eq]
        cases ((x == x') && (y == y')) <;> simp
      · intro x y w'
        have hv_c : isValidLeeGen M_curl.crossings (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y]) = true :=
          (hValidDc_char g₀.1 g₀.2 false x x y y hl.1 hl.2).mpr ⟨hvD, Or.inl ⟨rfl, rfl, rfl⟩⟩
        unfold leeDiffCoeffInt
        simp only [hv_c, ite_true]
        rw [hDc_len, List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
        have hpref_zero : ((List.range n).map (fun r =>
            leeEdgeCoeffInt M_curl.crossings (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y])
              (g'₀.1 ++ [true], g'₀.2 ++ [w', w', w', w']) r)).sum = 0 := by
          have h0 : ((List.range n).map (fun r =>
              leeEdgeCoeffInt M_curl.crossings (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y])
                (g'₀.1 ++ [true], g'₀.2 ++ [w', w', w', w']) r)) =
              (List.range n).map (fun _ => (0 : ℤ)) := by
            apply List.map_congr_left
            intro r hr_mem
            rw [hEdge_lt g₀.1 g₀.2 g'₀.1 g'₀.2 false true x x y y w' w' w' w' r
              hl.1 hl.2 hl'.1 hl'.2 (List.mem_range.mp hr_mem)]
            rfl
          rw [h0]; simp
        rw [hpref_zero, zero_add, hEdge_n_false g₀.1 g₀.2 x y _ hl.1 hl.2]
        have hcond_eq : ((g'₀.1 ++ [true], g'₀.2 ++ [w', w', w', w']) ==
            (g₀.1 ++ [true], g₀.2 ++ [x == y, x == y, x == y, x == y])) =
            ((g₀ == g'₀) && ((x == y) == w')) := by
          rcases g₀ with ⟨v0, fp0⟩
          rcases g'₀ with ⟨v'0, fp'0⟩
          dsimp only at hl hl' ⊢
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨hv_eq, _⟩ := List.append_inj h1 (hl'.1.trans hl.1.symm)
            obtain ⟨hfp_eq, hs_eq⟩ := List.append_inj h2 (hl'.2.trans hl.2.symm)
            simp only [List.cons.injEq, and_true] at hs_eq
            exact ⟨⟨hv_eq.symm, hfp_eq.symm⟩, hs_eq.1.symm⟩
          · rintro ⟨⟨hv_eq, hfp_eq⟩, hw_eq⟩
            exact ⟨by rw [hv_eq], by rw [hfp_eq, hw_eq]⟩
        rw [hcond_eq]
      · intro w x' y'
        have hv_c : isValidLeeGen M_curl.crossings (g₀.1 ++ [true], g₀.2 ++ [w, w, w, w]) = true :=
          (hValidDc_char g₀.1 g₀.2 true w w w w hl.1 hl.2).mpr ⟨hvD, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
        unfold leeDiffCoeffInt
        simp only [hv_c, ite_true]
        rw [hDc_len, List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
        have hpref_zero : ((List.range n).map (fun r =>
            leeEdgeCoeffInt M_curl.crossings (g₀.1 ++ [true], g₀.2 ++ [w, w, w, w])
              (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) r)).sum = 0 := by
          have h0 : ((List.range n).map (fun r =>
              leeEdgeCoeffInt M_curl.crossings (g₀.1 ++ [true], g₀.2 ++ [w, w, w, w])
                (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) r)) =
              (List.range n).map (fun _ => (0 : ℤ)) := by
            apply List.map_congr_left
            intro r hr_mem
            rw [hEdge_lt g₀.1 g₀.2 g'₀.1 g'₀.2 true false w w w w x' x' y' y' r
              hl.1 hl.2 hl'.1 hl'.2 (List.mem_range.mp hr_mem)]
            rfl
          rw [h0]; simp
        have hn_zero : leeEdgeCoeffInt M_curl.crossings (g₀.1 ++ [true], g₀.2 ++ [w, w, w, w])
            (g'₀.1 ++ [false], g'₀.2 ++ [x', x', y', y']) n = 0 := by
          unfold leeEdgeCoeffInt
          dsimp only
          have hvn : (g₀.1 ++ [true]).getD n false = true := by
            rw [List.getD_append_right _ _ false n (by omega), hl.1, Nat.sub_self]; rfl
          simp only [hvn, ite_true]
        rw [hpref_zero, hn_zero, add_zero]
    have hClause11 : ∀ (rootPos : Bool) (σ : List Bool),
        let o := permissibleOri M rootPos σ
        let o_curl := permissibleOri M_curl rootPos σ
        let s_α := (rootPos :: σ).getD (M.freeSurfComp.getD f' 0) false
        oriRes M_curl o_curl = oriRes M o ++ [false] ∧
        (∀ p < 4 * n, portRightCol M_curl o_curl p = portRightCol M o p) ∧
        portRightCol M_curl o_curl (4 * n) = (s_α == (!cOut)) ∧
        portRightCol M_curl o_curl (4 * n + 2) = (s_α == cOut) ∧
        (∀ u < f', freeRightCol M_curl o_curl u = freeRightCol M o u) ∧
        freeRightCol M o f' = (s_α == M.freeRightColor.getD f' false) := by
      intro rootPos σ
      dsimp only
      set o := permissibleOri M rootPos σ
      set o_curl := permissibleOri M_curl rootPos σ
      set α := M.freeSurfComp.getD f' 0
      set s_α := (rootPos :: σ).getD α false
      have hMc_psc : M_curl.portSurfComp = M.portSurfComp ++ [α, α, α, α] := by rw [hEq]; rfl
      have hMc_cc : M_curl.cornerColor = M.cornerColor ++ [!cOut, cOut, !cOut, cOut] := by rw [hEq]; rfl
      have hMc_frc : M_curl.freeRightColor = M.freeRightColor.take f' := by rw [hEq]; rfl
      have hMc_fsc : M_curl.freeSurfComp = M.freeSurfComp.take f' := by rw [hEq]; rfl
      have hRef_lt : ∀ p < 4 * n, refPortIn M_curl.crossings p = refPortIn M.crossings p := by
        intro p hp
        unfold refPortIn
        dsimp only
        have hr : p / 4 < M.crossings.length := by rw [hn_eq]; omega
        have hrc : p / 4 < M_curl.crossings.length := by rw [hDc_len]; omega
        simp only [hr, hrc, dite_true]
        have hget : M_curl.crossings[p / 4]'hrc = M.crossings[p / 4]'hr := by
          simp only [hDc_eq]
          exact List.getElem_append_left hr
        rw [hget]
      have hRef_suf : refPortIn M_curl.crossings (4 * n) = true ∧
          refPortIn M_curl.crossings (4 * n + 1) = false ∧
          refPortIn M_curl.crossings (4 * n + 2) = false ∧
          refPortIn M_curl.crossings (4 * n + 3) = true := by
        have hn_lt : n < M_curl.crossings.length := by rw [hDc_len]; omega
        have hpos : crossingIsPos (M_curl.crossings[n]'hn_lt) = true := by
          have hget : M_curl.crossings[n]'hn_lt = c_new := by
            simp only [hDc_eq]
            rw [List.getElem_append_right (by rw [hn_eq])]
            simp [hn_eq]
          rw [hget]; rfl
        have hd0 : (4 * n) / 4 = n ∧ (4 * n) % 4 = 0 := by omega
        have hd1 : (4 * n + 1) / 4 = n ∧ (4 * n + 1) % 4 = 1 := by omega
        have hd2 : (4 * n + 2) / 4 = n ∧ (4 * n + 2) % 4 = 2 := by omega
        have hd3 : (4 * n + 3) / 4 = n ∧ (4 * n + 3) % 4 = 3 := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold refPortIn; dsimp only; simp [hd0.2]
        · unfold refPortIn; dsimp only; simp [hd1.1, hd1.2, hn_lt, hpos]
        · unfold refPortIn; dsimp only; simp [hd2.2]
        · unfold refPortIn; dsimp only; simp [hd3.1, hd3.2, hn_lt, hpos]
      have ho1_len : o.1.length = 4 * n := by
        change ((List.range (4 * M.crossings.length)).map _).length = 4 * n
        simp [hn_eq]
      have ho_curl_1 : o_curl.1 = o.1 ++ [s_α, !s_α, !s_α, s_α] := by
        change (List.range (4 * M_curl.crossings.length)).map _ =
          (List.range (4 * M.crossings.length)).map _ ++ _
        rw [hDc_len, hn_eq, hRange4, List.map_append]
        congr 1
        · apply List.map_congr_left
          intro p hp_mem
          have hp_lt : p < 4 * n := List.mem_range.mp hp_mem
          rw [hRef_lt p hp_lt, hMc_psc, List.getD_append _ _ 0 p (by omega)]
        · simp only [List.map, hRef_suf.1, hRef_suf.2.1, hRef_suf.2.2.1, hRef_suf.2.2.2, hMc_psc]
          rw [List.getD_append_right _ _ 0 (4 * n) (by omega),
              List.getD_append_right _ _ 0 (4 * n + 1) (by omega),
              List.getD_append_right _ _ 0 (4 * n + 2) (by omega),
              List.getD_append_right _ _ 0 (4 * n + 3) (by omega), hPortSurfLenM]
          have d0 : 4 * n - 4 * n = 0 := by omega
          have d1 : 4 * n + 1 - 4 * n = 1 := by omega
          have d2 : 4 * n + 2 - 4 * n = 2 := by omega
          have d3 : 4 * n + 3 - 4 * n = 3 := by omega
          rw [d0, d1, d2, d3]
          change [true == s_α, false == s_α, false == s_α, true == s_α] = _
          cases s_α <;> rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold oriRes
        rw [hDc_len, hn_eq, List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro r hr_mem
          have hr_lt : r < n := List.mem_range.mp hr_mem
          rw [ho_curl_1,
              List.getD_append _ _ false (4 * r) (by omega),
              List.getD_append _ _ false (4 * r + 1) (by omega)]
        · rw [ho_curl_1,
              List.getD_append_right _ _ false (4 * n) (by omega),
              List.getD_append_right _ _ false (4 * n + 1) (by omega), ho1_len]
          have d0 : 4 * n - 4 * n = 0 := by omega
          have d1 : 4 * n + 1 - 4 * n = 1 := by omega
          rw [d0, d1]
          cases s_α <;> rfl
      · intro p hp_lt
        unfold portRightCol
        have hq_lt : 4 * (p / 4) + (p % 4 + 3) % 4 < 4 * n := by omega
        rw [ho_curl_1, List.getD_append _ _ false p (by omega),
            hMc_cc,
            List.getD_append _ _ false p (by omega),
            List.getD_append _ _ false (4 * (p / 4) + (p % 4 + 3) % 4) (by omega)]
      · unfold portRightCol
        have hd : 4 * ((4 * n) / 4) + ((4 * n) % 4 + 3) % 4 = 4 * n + 3 := by omega
        rw [hd, ho_curl_1,
            List.getD_append_right _ _ false (4 * n) (by omega), ho1_len, Nat.sub_self,
            hMc_cc,
            List.getD_append_right _ _ false (4 * n) (by omega),
            List.getD_append_right _ _ false (4 * n + 3) (by omega), hCornerLenM]
        have d0 : 4 * n - 4 * n = 0 := by omega
        have d3 : 4 * n + 3 - 4 * n = 3 := by omega
        rw [d0, d3]
        cases s_α <;> cases cOut <;> rfl
      · unfold portRightCol
        have hd : 4 * ((4 * n + 2) / 4) + ((4 * n + 2) % 4 + 3) % 4 = 4 * n + 1 := by omega
        rw [hd, ho_curl_1,
            List.getD_append_right _ _ false (4 * n + 2) (by omega), ho1_len,
            hMc_cc,
            List.getD_append_right _ _ false (4 * n + 2) (by omega),
            List.getD_append_right _ _ false (4 * n + 1) (by omega), hCornerLenM]
        have d2 : 4 * n + 2 - 4 * n = 2 := by omega
        have d1 : 4 * n + 1 - 4 * n = 1 := by omega
        rw [d2, d1]
        cases s_α <;> cases cOut <;> rfl
      · intro u hu_lt
        unfold freeRightCol
        have huM : u < M.numFree := by omega
        have huMc : u < M_curl.numFree := by rw [hMc_nf]; exact hu_lt
        have ho2_c : o_curl.2.getD u false = (rootPos :: σ).getD (M_curl.freeSurfComp.getD u 0) false := by
          change ((List.range M_curl.numFree).map _).getD u false = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range huMc]
          rfl
        have ho2_m : o.2.getD u false = (rootPos :: σ).getD (M.freeSurfComp.getD u 0) false := by
          change ((List.range M.numFree).map _).getD u false = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range huM]
          rfl
        have hfsc_u : M_curl.freeSurfComp.getD u 0 = M.freeSurfComp.getD u 0 := by
          rw [hMc_fsc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt hu_lt]
        have hfrc_u : M_curl.freeRightColor.getD u false = M.freeRightColor.getD u false := by
          rw [hMc_frc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt hu_lt]
        rw [ho2_c, ho2_m, hfsc_u, hfrc_u]
      · unfold freeRightCol
        have hfM : f' < M.numFree := by omega
        have ho2_f : o.2.getD f' false = s_α := by
          change ((List.range M.numFree).map _).getD f' false = s_α
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hfM]
          rfl
        rw [ho2_f]
    exact ⟨hDc_len, hMc_nf, hMc_ns, hPos_c, hNeg_c, hClause6, hClause7, hClause8,
      hClause9, (fun v => (hRepsM v).2.1), (hBoolLists f').2, hClause10, hClause11⟩
  
  rcases hSpec with ⟨hDc_len, hMc_nf, hMc_ns, hPos_c, hNeg_c, hReps_c,
    hPermM, hPermMc, hLeeLen, hRepsLtM, hBoolF', hDiffMat, hOriSpec⟩
  let cR : Bool := M.freeRightColor.getD f' false
  let cw : Bool := (cR == (!cOut))
  let fcSign : Bool → Bool → Bool → ℚ :=
    fun cw₀ x y => if x == y then (if x then -1 else 1) else (if x == cw₀ then 1 else -1)
  have hSignId_fc : ∀ (P₀ F₀ : ℚ) (sA cR₀ cOut₀ x y : Bool),
      fcSign (cR₀ == (!cOut₀)) x y * (P₀ * (F₀ * (if (!(sA == cR₀)) && (x != y) then (-1 : ℚ) else 1))) =
      P₀ * ((if (!(sA == (!cOut₀))) && x then (-1 : ℚ) else 1) *
            (if (!(sA == cOut₀)) && y then (-1 : ℚ) else 1)) * F₀ := by
    intro P₀ F₀ sA cR₀ cOut₀ x y
    dsimp only [fcSign]
    cases sA <;> cases cR₀ <;> cases cOut₀ <;> cases x <;> cases y <;> simp
  have hSignId_cf : ∀ (P₀ F₀ : ℚ) (sA cR₀ cOut₀ b : Bool),
      let cw₀ := (cR₀ == (!cOut₀))
      P₀ * ((if (!(sA == (!cOut₀))) && (cw₀ && b) then (-1 : ℚ) else 1) *
            (if (!(sA == cOut₀)) && ((!cw₀) && b) then (-1 : ℚ) else 1)) * F₀ =
      P₀ * (F₀ * (if (!(sA == cR₀)) && b then (-1 : ℚ) else 1)) := by
    intro P₀ F₀ sA cR₀ cOut₀ b
    dsimp only
    cases sA <;> cases cR₀ <;> cases cOut₀ <;> cases b <;> simp
  have h_list_sum_smul : ∀ {α : Type} (c : ℚ) (l : List α) (f : α → ℚ),
      (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro α c l f
    induction l with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]
  have h_sum_flatMap : ∀ {α : Type} (l : List α) (f : α → List ℚ),
      (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
    intro α l f
    induction l with
    | nil => rfl
    | cons hd tl ih => simp [List.flatMap_cons, List.sum_append, ih]
  have h_diff_zero : ∀ L : CheckerboardLink, linkLeeDiff L 0 = 0 := by
    intro L; funext g'
    simp only [linkLeeDiff, Pi.zero_apply, zero_mul]
    split_ifs with h
    · induction (allValidLinkLeeGens L) with
      | nil => rfl
      | cons _ _ _ => simp
    · rfl
  have h_chain_zero : ∀ (L : CheckerboardLink) (i : ℤ), IsLinkLeeChain L i 0 :=
    fun _ _ _ hg => False.elim (hg rfl)
  have h_lin_map_sum : ∀ (Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)),
      (∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂) →
      ∀ (ls : List (List Bool)) (cf : List Bool → ℚ) (F : List Bool → LinkLeeGen → ℚ),
        Φ ((ls.map (fun σ => cf σ • F σ)).sum) = (ls.map (fun σ => cf σ • Φ (F σ))).sum := by
    intro Φ hlin ls cf F
    have h0 : Φ 0 = 0 := by simpa using hlin 0 0 0 0
    induction ls with
    | nil => simp [h0]
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hstep := hlin (F hd) ((tl.map (fun σ => cf σ • F σ)).sum) (cf hd) 1
        simpa [one_smul, ih] using hstep
  have h_beq_snoc : ∀ (l₁ l₂ : List Bool) (b₁ b₂ : Bool),
      l₁.length = l₂.length →
      ((l₁ ++ [b₁]) == (l₂ ++ [b₂])) = ((l₁ == l₂) && (b₁ == b₂)) := by
    intro l₁ l₂ b₁ b₂ hlen
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h => ⟨(List.append_inj h hlen).1, by simpa using (List.append_inj h hlen).2⟩,
           fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hMemSrc : ∀ g₀ ∈ allValidLeeGens M.crossings, ∀ ff₀ ∈ allBoolLists f', ∀ b : Bool,
      (allValidLinkLeeGens M).contains (g₀.1, g₀.2, ff₀ ++ [b]) = true := by
    intro g₀ hg₀ ff₀ hff₀ b
    rw [List.contains_iff_mem, hPermM.mem_iff]
    dsimp only [curlSourceGens]
    rw [List.mem_flatMap]
    refine ⟨g₀, hg₀, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨ff₀, hff₀, ?_⟩
    cases b <;> simp
  have hMemTgt0 : ∀ g₀ ∈ allValidLeeGens M.crossings, ∀ ff₀ ∈ allBoolLists f', ∀ x y : Bool,
      (allValidLinkLeeGens M_curl).contains (curlGen0 g₀ x y ff₀) = true := by
    intro g₀ hg₀ ff₀ hff₀ x y
    rw [List.contains_iff_mem, hPermMc.mem_iff, List.mem_append]
    left
    dsimp only [curlTargetGens0]
    rw [List.mem_flatMap]
    refine ⟨g₀, hg₀, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨ff₀, hff₀, ?_⟩
    cases x <;> cases y <;> simp [curlGen0]
  have hHom_snoc : ∀ v₀ : List Bool,
      linkLeeHomGrading M_curl (v₀ ++ [false]) = linkLeeHomGrading M v₀ := by
    intro v₀
    unfold linkLeeHomGrading leeHomGrading
    rw [List.filter_append, hNeg_c]
    simp
  have hQGr_curlGen0 : ∀ g₀ ∈ allValidLeeGens M.crossings, ∀ (ff₀ : List Bool) (x y b : Bool),
      linkLeeQuantumGrading M_curl (curlGen0 g₀ x y ff₀) =
        linkLeeQuantumGrading M (g₀.1, g₀.2, ff₀ ++ [b]) -
          (if b then (1 : ℤ) else -1) +
          (if x then (1 : ℤ) else -1) +
          (if y then (1 : ℤ) else -1) + 1 := by
    intro g₀ hg₀ ff₀ x y b
    have hl := hLeeLen g₀ hg₀
    unfold linkLeeQuantumGrading linkLeePGrading
    dsimp only [curlGen0]
    rw [hHom_snoc g₀.1, hPos_c, hNeg_c]
    unfold leePGrading
    dsimp only
    rw [(hReps_c g₀.1 hl.1).1, List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hmap_eq : ((circleRepsFlat M.crossings g₀.1).map (fun p =>
        if (g₀.2 ++ [x, x, y, y]).getD p false then (1 : ℤ) else -1)) =
        (circleRepsFlat M.crossings g₀.1).map (fun p =>
          if g₀.2.getD p false then (1 : ℤ) else -1) := by
      apply List.map_congr_left
      intro p hp
      have hp_lt : p < 4 * n := hRepsLtM g₀.1 p hp
      rw [List.getD_append _ _ false p (by omega)]
    have hx : (g₀.2 ++ [x, x, y, y]).getD (4 * n) false = x := by
      rw [List.getD_append_right _ _ false (4 * n) (by omega), hl.2, Nat.sub_self]; rfl
    have hy : (g₀.2 ++ [x, x, y, y]).getD (4 * n + 2) false = y := by
      rw [List.getD_append_right _ _ false (4 * n + 2) (by omega), hl.2]
      have d2 : 4 * n + 2 - 4 * n = 2 := by omega
      rw [d2]; rfl
    rw [hmap_eq]
    simp only [List.map, List.sum_cons, List.sum_nil, hx, hy, Nat.cast_add, Nat.cast_one]
    omega
  have hCocycle_eval : ∀ (rootPos : Bool) (σ : List Bool),
      let o := permissibleOri M rootPos σ
      let o_curl := permissibleOri M_curl rootPos σ
      let s_α := (rootPos :: σ).getD (M.freeSurfComp.getD f' 0) false
      ∀ g₀ ∈ allValidLeeGens M.crossings, ∀ ff₀ ∈ allBoolLists f', ∀ (x y b : Bool),
        (canonicalCocycle M_curl o_curl (curlGen0 g₀ x y ff₀) =
          if g₀.1 == oriRes M o then
            (((circleRepsFlat M.crossings g₀.1).map (fun p =>
              if (!portRightCol M o p) && g₀.2.getD p false then (-1 : ℚ) else 1)).prod) *
            ((if (!(s_α == (!cOut))) && x then (-1 : ℚ) else 1) *
             (if (!(s_α == cOut)) && y then (-1 : ℚ) else 1)) *
            (((List.range f').map (fun u =>
              if (!freeRightCol M o u) && ff₀.getD u false then (-1 : ℚ) else 1)).prod)
          else 0) ∧
        (canonicalCocycle M o (g₀.1, g₀.2, ff₀ ++ [b]) =
          if g₀.1 == oriRes M o then
            (((circleRepsFlat M.crossings g₀.1).map (fun p =>
              if (!portRightCol M o p) && g₀.2.getD p false then (-1 : ℚ) else 1)).prod) *
            ((((List.range f').map (fun u =>
              if (!freeRightCol M o u) && ff₀.getD u false then (-1 : ℚ) else 1)).prod) *
             (if (!(s_α == cR)) && b then (-1 : ℚ) else 1))
          else 0) := by
    intro rootPos σ
    dsimp only
    obtain ⟨hOri_eq, hPR_lt, hPR_0, hPR_2, hFR_lt, hFR_f⟩ := hOriSpec rootPos σ
    set o := permissibleOri M rootPos σ
    set o_curl := permissibleOri M_curl rootPos σ
    set s_α := (rootPos :: σ).getD (M.freeSurfComp.getD f' 0) false
    have hOri_len : (oriRes M o).length = n := by
      unfold oriRes; simp [n]
    intro g₀ hg₀ ff₀ hff₀ x y b
    have hl := hLeeLen g₀ hg₀
    have hff_len : ff₀.length = f' := (hBoolF' ff₀).mp hff₀
    have hc_mem := hMemTgt0 g₀ hg₀ ff₀ hff₀ x y
    have hm_mem := hMemSrc g₀ hg₀ ff₀ hff₀ b
    have hv_beq : ((g₀.1 ++ [false]) == oriRes M_curl o_curl) = (g₀.1 == oriRes M o) := by
      rw [hOri_eq, h_beq_snoc g₀.1 (oriRes M o) false false (hl.1.trans hOri_len.symm)]
      simp
    constructor
    · unfold canonicalCocycle
      dsimp only [curlGen0]
      rw [hc_mem, Bool.true_and, hv_beq]
      cases hg_ori : (g₀.1 == oriRes M o)
      · simp
      · simp only [ite_true]
        rw [(hReps_c g₀.1 hl.1).1, List.map_append, List.prod_append, hMc_nf]
        have hp_eq : ((circleRepsFlat M.crossings g₀.1).map (fun p =>
            if (!portRightCol M_curl o_curl p) && (g₀.2 ++ [x, x, y, y]).getD p false then (-1 : ℚ) else 1)) =
            (circleRepsFlat M.crossings g₀.1).map (fun p =>
              if (!portRightCol M o p) && g₀.2.getD p false then (-1 : ℚ) else 1) := by
          apply List.map_congr_left
          intro p hp
          have hp_lt := hRepsLtM g₀.1 p hp
          rw [hPR_lt p hp_lt, List.getD_append _ _ false p (by omega)]
        have hf_eq : ((List.range f').map (fun u =>
            if (!freeRightCol M_curl o_curl u) && ff₀.getD u false then (-1 : ℚ) else 1)) =
            (List.range f').map (fun u =>
              if (!freeRightCol M o u) && ff₀.getD u false then (-1 : ℚ) else 1) := by
          apply List.map_congr_left
          intro u hu
          rw [hFR_lt u (List.mem_range.mp hu)]
        have hx : (g₀.2 ++ [x, x, y, y]).getD (4 * n) false = x := by
          rw [List.getD_append_right _ _ false (4 * n) (by omega), hl.2, Nat.sub_self]; rfl
        have hy : (g₀.2 ++ [x, x, y, y]).getD (4 * n + 2) false = y := by
          rw [List.getD_append_right _ _ false (4 * n + 2) (by omega), hl.2]
          have d2 : 4 * n + 2 - 4 * n = 2 := by omega
          rw [d2]; rfl
        rw [hp_eq, hf_eq]
        simp only [List.map, List.prod_cons, List.prod_nil, mul_one, hx, hy]
        rw [hPR_0, hPR_2]
    · unfold canonicalCocycle
      dsimp only
      rw [hm_mem, Bool.true_and]
      cases hg_ori : (g₀.1 == oriRes M o)
      · simp
      · simp only [ite_true]
        rw [← hf', List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton]
        have hf_eq : ((List.range f').map (fun u =>
            if (!freeRightCol M o u) && (ff₀ ++ [b]).getD u false then (-1 : ℚ) else 1)) =
            (List.range f').map (fun u =>
              if (!freeRightCol M o u) && ff₀.getD u false then (-1 : ℚ) else 1) := by
          apply List.map_congr_left
          intro u hu
          have hu_lt : u < f' := List.mem_range.mp hu
          rw [List.getD_append _ _ false u (by omega)]
        have hget_f : (ff₀ ++ [b]).getD f' false = b := by
          rw [List.getD_append_right _ _ false f' (by omega), hff_len, Nat.sub_self]; rfl
        rw [hf_eq, hFR_f, hget_f]
  
  have hFwd : HasStepLeePropagation M M_curl 0 := by
    let Φ_fc : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z =>
      inGenList (allValidLinkLeeGens M_curl) (fun g' =>
        if g'.1.getD n false then 0
        else
          let v₀ := g'.1.take n
          let fp₀ := g'.2.1.take (4 * n)
          let ff₀ := g'.2.2
          let x := g'.2.1.getD (4 * n) false
          let y := g'.2.1.getD (4 * n + 2) false
          fcSign cw x y * z (v₀, fp₀, ff₀ ++ [x != y]))
    have hΦ_eval0 : ∀ (z : LinkLeeGen → ℚ),
        ∀ g₀ ∈ allValidLeeGens M.crossings, ∀ ff₀ ∈ allBoolLists f', ∀ x y : Bool,
          Φ_fc z (curlGen0 g₀ x y ff₀) = fcSign cw x y * z (g₀.1, g₀.2, ff₀ ++ [x != y]) := by
      intro z g₀ hg₀ ff₀ hff₀ x y
      have hl := hLeeLen g₀ hg₀
      have hmem := hMemTgt0 g₀ hg₀ ff₀ hff₀ x y
      dsimp only [Φ_fc, inGenList]
      rw [hmem]
      dsimp only [curlGen0]
      have hvn : (g₀.1 ++ [false]).getD n false = false := by
        rw [List.getD_append_right _ _ false n (by omega), hl.1, Nat.sub_self]; rfl
      have htv : (g₀.1 ++ [false]).take n = g₀.1 := List.take_left' hl.1
      have htfp : (g₀.2 ++ [x, x, y, y]).take (4 * n) = g₀.2 := List.take_left' hl.2
      have hx : (g₀.2 ++ [x, x, y, y]).getD (4 * n) false = x := by
        rw [List.getD_append_right _ _ false (4 * n) (by omega), hl.2, Nat.sub_self]; rfl
      have hy : (g₀.2 ++ [x, x, y, y]).getD (4 * n + 2) false = y := by
        rw [List.getD_append_right _ _ false (4 * n + 2) (by omega), hl.2]
        have d2 : 4 * n + 2 - 4 * n = 2 := by omega
        rw [d2]; rfl
      simp only [ite_true, hvn, Bool.false_eq_true, ite_false, htv, htfp, hx, hy]
    have hΦ_eval1 : ∀ (z : LinkLeeGen → ℚ),
        ∀ g₀ ∈ allValidLeeGens M.crossings, ∀ (ff₀ : List Bool) (w : Bool),
          Φ_fc z (curlGen1 g₀ w ff₀) = 0 := by
      intro z g₀ hg₀ ff₀ w
      have hl := hLeeLen g₀ hg₀
      dsimp only [Φ_fc, inGenList, curlGen1]
      have hvn : (g₀.1 ++ [true]).getD n false = true := by
        rw [List.getD_append_right _ _ false n (by omega), hl.1, Nat.sub_self]; rfl
      rw [hvn]
      simp only [ite_true, ite_self]
    have hΦ_lin : ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ,
        Φ_fc (a • g₁ + b • g₂) = a • Φ_fc g₁ + b • Φ_fc g₂ := by
      intro g₁ g₂ a b; funext g'
      dsimp only [Φ_fc, inGenList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hΦ_supp : ∀ (z : LinkLeeGen → ℚ) (g' : LinkLeeGen),
        Φ_fc z g' ≠ 0 →
        ∃ g₀ ∈ allValidLeeGens M.crossings, ∃ ff₀ ∈ allBoolLists f', ∃ x y : Bool,
          g' = curlGen0 g₀ x y ff₀ ∧ z (g₀.1, g₀.2, ff₀ ++ [x != y]) ≠ 0 := by
      intro z g' hne
      have hcont : (allValidLinkLeeGens M_curl).contains g' = true := by
        by_contra hc
        simp only [Bool.not_eq_true] at hc
        apply hne
        dsimp only [Φ_fc, inGenList]; rw [hc]; simp
      have hmem : g' ∈ curlTargetGens0 ++ curlTargetGens1 :=
        hPermMc.mem_iff.mp (List.contains_iff_mem.mp hcont)
      rw [List.mem_append] at hmem
      rcases hmem with h0 | h1
      · dsimp only [curlTargetGens0] at h0
        rw [List.mem_flatMap] at h0
        rcases h0 with ⟨g₀, hg₀, h0⟩
        rw [List.mem_flatMap] at h0
        rcases h0 with ⟨ff₀, hff₀, h0⟩
        have hex : ∃ x y : Bool, g' = curlGen0 g₀ x y ff₀ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
          rcases h0 with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
        rcases hex with ⟨x, y, rfl⟩
        rw [hΦ_eval0 z g₀ hg₀ ff₀ hff₀ x y] at hne
        exact ⟨g₀, hg₀, ff₀, hff₀, x, y, rfl, right_ne_zero_of_mul hne⟩
      · dsimp only [curlTargetGens1] at h1
        rw [List.mem_flatMap] at h1
        rcases h1 with ⟨g₀, hg₀, h1⟩
        rw [List.mem_flatMap] at h1
        rcases h1 with ⟨ff₀, _, h1⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> {
          rw [hΦ_eval1 z g₀ hg₀ ff₀ _] at hne
          exact False.elim (hne rfl)
        }
    refine ⟨Φ_fc, hΦ_lin, ?_, ?_, ?_, ?_⟩
    · 
      intro i z hz g' hne
      obtain ⟨g₀, hg₀, ff₀, hff₀, x, y, rfl, hzg⟩ := hΦ_supp z g' hne
      exact ⟨hMemTgt0 g₀ hg₀ ff₀ hff₀ x y, by rw [hHom_snoc g₀.1, (hz _ hzg).2]⟩
    · 
      intro z; funext g''
      by_cases hg'' : (allValidLinkLeeGens M_curl).contains g'' = true
      · have hmem : g'' ∈ curlTargetGens0 ++ curlTargetGens1 :=
          hPermMc.mem_iff.mp (List.contains_iff_mem.mp hg'')
        unfold linkLeeDiff
        simp only [hg'', ite_true]
        let F_lhs : LinkLeeGen → ℚ := fun g => Φ_fc z g * (linkLeeDiffCoeffInt M_curl g g'' : ℚ)
        change ((allValidLinkLeeGens M_curl).map F_lhs).sum = Φ_fc (linkLeeDiff M z) g''
        rw [(hPermMc.map F_lhs).sum_eq, List.map_append, List.sum_append]
        have hSum1_zero : (curlTargetGens1.map F_lhs).sum = 0 := by
          have h0 : curlTargetGens1.map F_lhs = curlTargetGens1.map (fun _ => (0 : ℚ)) := by
            apply List.map_congr_left
            intro g hg1
            dsimp only [curlTargetGens1] at hg1
            rw [List.mem_flatMap] at hg1
            rcases hg1 with ⟨g₀, hg₀, hg1⟩
            rw [List.mem_flatMap] at hg1
            rcases hg1 with ⟨ff₀, _, hg1⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1
            rcases hg1 with rfl | rfl <;> simp [F_lhs, hΦ_eval1 z g₀ hg₀]
          rw [h0]; simp
        rw [hSum1_zero, add_zero]
        rw [List.mem_append] at hmem
        rcases hmem with h0 | h1
        · dsimp only [curlTargetGens0] at h0
          rw [List.mem_flatMap] at h0
          rcases h0 with ⟨g'₀, hg'₀, h0⟩
          rw [List.mem_flatMap] at h0
          rcases h0 with ⟨ff'₀, hff'₀, h0⟩
          have hex : ∃ x' y' : Bool, g'' = curlGen0 g'₀ x' y' ff'₀ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
            rcases h0 with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
          rcases hex with ⟨x', y', rfl⟩
          rw [hΦ_eval0 (linkLeeDiff M z) g'₀ hg'₀ ff'₀ hff'₀ x' y']
          have hm_src := hMemSrc g'₀ hg'₀ ff'₀ hff'₀ (x' != y')
          unfold linkLeeDiff
          simp only [hm_src, ite_true]
          let F_rhs : LinkLeeGen → ℚ :=
            fun g => z g * (linkLeeDiffCoeffInt M g (g'₀.1, g'₀.2, ff'₀ ++ [x' != y']) : ℚ)
          change (curlTargetGens0.map F_lhs).sum = fcSign cw x' y' * ((allValidLinkLeeGens M).map F_rhs).sum
          rw [(hPermM.map F_rhs).sum_eq]
          dsimp only [curlTargetGens0, curlSourceGens]
          rw [List.map_flatMap, h_sum_flatMap, List.map_flatMap, h_sum_flatMap, ← h_list_sum_smul]
          apply congrArg List.sum
          apply List.map_congr_left
          intro g₀ hg₀
          rw [List.map_flatMap, h_sum_flatMap, List.map_flatMap, h_sum_flatMap, ← h_list_sum_smul]
          apply congrArg List.sum
          apply List.map_congr_left
          intro ff₀ hff₀
          have hff_len : ff₀.length = ff'₀.length :=
            ((hBoolF' ff₀).mp hff₀).trans ((hBoolF' ff'₀).mp hff'₀).symm
          have hd00 := (hDiffMat g₀ g'₀ hg₀ hg'₀).1
          simp only [List.map, List.sum_cons, List.sum_nil, add_zero, F_lhs, F_rhs,
            hΦ_eval0 z g₀ hg₀ ff₀ hff₀, linkLeeDiffCoeffInt]
          simp only [curlGen0, hd00, h_beq_snoc ff₀ ff'₀ _ _ hff_len]
          cases x' <;> cases y' <;> by_cases hff : (ff₀ == ff'₀) = true <;>
            simp [hff] <;> ring
        · dsimp only [curlTargetGens1] at h1
          rw [List.mem_flatMap] at h1
          rcases h1 with ⟨g'₀, hg'₀, h1⟩
          rw [List.mem_flatMap] at h1
          rcases h1 with ⟨ff'₀, _, h1⟩
          have hex : ∃ w' : Bool, g'' = curlGen1 g'₀ w' ff'₀ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> exact ⟨_, rfl⟩
          rcases hex with ⟨w', rfl⟩
          rw [hΦ_eval1 (linkLeeDiff M z) g'₀ hg'₀ ff'₀ w']
          dsimp only [curlTargetGens0]
          rw [List.map_flatMap, h_sum_flatMap]
          have hOuter0 : ((allValidLeeGens M.crossings).map (fun g₀ =>
              (((allBoolLists f').flatMap (fun ff₀ =>
                [curlGen0 g₀ false false ff₀, curlGen0 g₀ false true ff₀,
                 curlGen0 g₀ true false ff₀, curlGen0 g₀ true true ff₀])).map F_lhs).sum)) =
              (allValidLeeGens M.crossings).map (fun _ => (0 : ℚ)) := by
            apply List.map_congr_left
            intro g₀ hg₀
            rw [List.map_flatMap, h_sum_flatMap]
            have hInner0 : ((allBoolLists f').map (fun ff₀ =>
                ([curlGen0 g₀ false false ff₀, curlGen0 g₀ false true ff₀,
                  curlGen0 g₀ true false ff₀, curlGen0 g₀ true true ff₀].map F_lhs).sum)) =
                (allBoolLists f').map (fun _ => (0 : ℚ)) := by
              apply List.map_congr_left
              intro ff₀ hff₀
              have hd01 := (hDiffMat g₀ g'₀ hg₀ hg'₀).2.1
              simp only [List.map, List.sum_cons, List.sum_nil, add_zero, F_lhs,
                hΦ_eval0 z g₀ hg₀ ff₀ hff₀, linkLeeDiffCoeffInt, curlGen0, curlGen1, hd01]
              generalize (cw : Bool) = cw₀
              cases (ff₀ == ff'₀) <;> cases (g₀ == g'₀) <;> cases w' <;> cases cw₀ <;>
                simp [fcSign]
            rw [hInner0]; simp
          rw [hOuter0]; simp
      · simp only [Bool.not_eq_true] at hg''
        unfold linkLeeDiff
        dsimp only [Φ_fc, inGenList]
        simp only [hg'', Bool.false_eq_true, ite_false]
    · 
      intro q₀ z _ hq g' hne
      obtain ⟨g₀, hg₀, ff₀, _, x, y, rfl, hzg⟩ := hΦ_supp z g' hne
      have hqM := hq (g₀.1, g₀.2, ff₀ ++ [x != y]) hzg
      rw [hQGr_curlGen0 g₀ hg₀ ff₀ x y (x != y)]
      cases x <;> cases y <;> simp at * <;> omega
    · 
      intro rootPos coeffs hcoeffs
      have hCoc_pt : ∀ σ : List Bool,
          Φ_fc (canonicalCocycle M (permissibleOri M rootPos σ)) =
            canonicalCocycle M_curl (permissibleOri M_curl rootPos σ) := by
        intro σ
        set o := permissibleOri M rootPos σ
        set o_curl := permissibleOri M_curl rootPos σ
        set s_α := (rootPos :: σ).getD (M.freeSurfComp.getD f' 0) false
        have hOri_eq := (hOriSpec rootPos σ).1
        have hOri_len : (oriRes M o).length = n := by unfold oriRes; simp [n]
        funext g'
        by_cases hg' : (allValidLinkLeeGens M_curl).contains g' = true
        · have hmem : g' ∈ curlTargetGens0 ++ curlTargetGens1 :=
            hPermMc.mem_iff.mp (List.contains_iff_mem.mp hg')
          rw [List.mem_append] at hmem
          rcases hmem with h0 | h1
          · dsimp only [curlTargetGens0] at h0
            rw [List.mem_flatMap] at h0
            rcases h0 with ⟨g₀, hg₀, h0⟩
            rw [List.mem_flatMap] at h0
            rcases h0 with ⟨ff₀, hff₀, h0⟩
            have hex : ∃ x y : Bool, g' = curlGen0 g₀ x y ff₀ := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
              rcases h0 with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
            rcases hex with ⟨x, y, rfl⟩
            rw [hΦ_eval0 _ g₀ hg₀ ff₀ hff₀ x y]
            obtain ⟨he_c, he_m⟩ := hCocycle_eval rootPos σ g₀ hg₀ ff₀ hff₀ x y (x != y)
            rw [he_c, he_m]
            cases (g₀.1 == oriRes M o)
            · simp
            · simp only [ite_true]
              exact hSignId_fc _ _ s_α cR cOut x y
          · dsimp only [curlTargetGens1] at h1
            rw [List.mem_flatMap] at h1
            rcases h1 with ⟨g₀, hg₀, h1⟩
            rw [List.mem_flatMap] at h1
            rcases h1 with ⟨ff₀, _, h1⟩
            have hex : ∃ w : Bool, g' = curlGen1 g₀ w ff₀ := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl <;> exact ⟨_, rfl⟩
            rcases hex with ⟨w, rfl⟩
            rw [hΦ_eval1 _ g₀ hg₀ ff₀ w]
            unfold canonicalCocycle
            have hl := hLeeLen g₀ hg₀
            have hv_false : ((curlGen1 g₀ w ff₀).1 == oriRes M_curl o_curl) = false := by
              dsimp only [curlGen1]
              rw [hOri_eq, h_beq_snoc g₀.1 (oriRes M o) true false (hl.1.trans hOri_len.symm)]
              simp
            rw [hv_false, Bool.and_false]; simp
        · simp only [Bool.not_eq_true] at hg'
          unfold canonicalCocycle
          dsimp only [Φ_fc, inGenList]
          simp only [hg', Bool.false_and, Bool.false_eq_true, ite_false]
      refine ⟨coeffs, 0, ?_, h_chain_zero M_curl (-1), ?_⟩
      · intro σ' hσ'; exact hcoeffs σ' (hσ'.trans hMc_ns)
      · rw [h_diff_zero, add_zero, hMc_ns, h_lin_map_sum Φ_fc hΦ_lin]
        apply congrArg List.sum
        apply List.map_congr_left
        intro σ _
        rw [hCoc_pt σ]
  
  have hRev : HasStepLeePropagation M_curl M 0 := by
    let Φ_cf : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z =>
      inGenList (allValidLinkLeeGens M) (fun g =>
        let ff₀ := g.2.2.take f'
        let b := g.2.2.getD f' false
        z (curlGen0 (g.1, g.2.1) (cw && b) ((!cw) && b) ff₀))
    have hΨ_eval : ∀ (z : LinkLeeGen → ℚ),
        ∀ g₀ ∈ allValidLeeGens M.crossings, ∀ ff₀ ∈ allBoolLists f', ∀ b : Bool,
          Φ_cf z (g₀.1, g₀.2, ff₀ ++ [b]) =
            z (curlGen0 g₀ (cw && b) ((!cw) && b) ff₀) := by
      intro z g₀ hg₀ ff₀ hff₀ b
      have hff_len : ff₀.length = f' := (hBoolF' ff₀).mp hff₀
      have hmem := hMemSrc g₀ hg₀ ff₀ hff₀ b
      dsimp only [Φ_cf, inGenList]
      have ht : (ff₀ ++ [b]).take f' = ff₀ := List.take_left' hff_len
      have hg : (ff₀ ++ [b]).getD f' false = b := by
        rw [List.getD_append_right _ _ false f' (by omega), hff_len, Nat.sub_self]; rfl
      have hg0_pair : (g₀.1, g₀.2) = g₀ := Prod.ext rfl rfl
      simp only [hmem, ite_true, ht, hg, hg0_pair]
    have hΨ_lin : ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ,
        Φ_cf (a • g₁ + b • g₂) = a • Φ_cf g₁ + b • Φ_cf g₂ := by
      intro g₁ g₂ a b; funext g
      dsimp only [Φ_cf, inGenList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hΨ_supp : ∀ (z : LinkLeeGen → ℚ) (g : LinkLeeGen),
        Φ_cf z g ≠ 0 →
        ∃ g₀ ∈ allValidLeeGens M.crossings, ∃ ff₀ ∈ allBoolLists f', ∃ b : Bool,
          g = (g₀.1, g₀.2, ff₀ ++ [b]) ∧
          z (curlGen0 g₀ (cw && b) ((!cw) && b) ff₀) ≠ 0 := by
      intro z g hne
      have hcont : (allValidLinkLeeGens M).contains g = true := by
        by_contra hc
        simp only [Bool.not_eq_true] at hc
        apply hne
        dsimp only [Φ_cf, inGenList]; rw [hc]; simp
      have hmem : g ∈ curlSourceGens :=
        hPermM.mem_iff.mp (List.contains_iff_mem.mp hcont)
      dsimp only [curlSourceGens] at hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨g₀, hg₀, hmem⟩
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨ff₀, hff₀, hmem⟩
      have hex : ∃ b : Bool, g = (g₀.1, g₀.2, ff₀ ++ [b]) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> exact ⟨_, rfl⟩
      rcases hex with ⟨b, rfl⟩
      rw [hΨ_eval z g₀ hg₀ ff₀ hff₀ b] at hne
      exact ⟨g₀, hg₀, ff₀, hff₀, b, rfl, hne⟩
    refine ⟨Φ_cf, hΨ_lin, ?_, ?_, ?_, ?_⟩
    · 
      intro i z hz g hne
      obtain ⟨g₀, hg₀, ff₀, hff₀, b, rfl, hzc⟩ := hΨ_supp z g hne
      exact ⟨hMemSrc g₀ hg₀ ff₀ hff₀ b, by
        have hgr := (hz _ hzc).2
        dsimp only [curlGen0] at hgr
        rw [hHom_snoc g₀.1] at hgr
        exact hgr⟩
    · 
      intro z; funext g'_M
      by_cases hg'_M : (allValidLinkLeeGens M).contains g'_M = true
      · have hmem : g'_M ∈ curlSourceGens :=
          hPermM.mem_iff.mp (List.contains_iff_mem.mp hg'_M)
        dsimp only [curlSourceGens] at hmem
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨g'₀, hg'₀, hmem⟩
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨ff'₀, hff'₀, hmem⟩
        have hex : ∃ b' : Bool, g'_M = (g'₀.1, g'₀.2, ff'₀ ++ [b']) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> exact ⟨_, rfl⟩
        rcases hex with ⟨b', rfl⟩
        rw [hΨ_eval (linkLeeDiff M_curl z) g'₀ hg'₀ ff'₀ hff'₀ b']
        set x' := cw && b'
        set y' := (!cw) && b'
        have hc_tgt := hMemTgt0 g'₀ hg'₀ ff'₀ hff'₀ x' y'
        unfold linkLeeDiff
        simp only [hg'_M, hc_tgt, ite_true]
        let F_m : LinkLeeGen → ℚ :=
          fun g => Φ_cf z g * (linkLeeDiffCoeffInt M g (g'₀.1, g'₀.2, ff'₀ ++ [b']) : ℚ)
        let F_c : LinkLeeGen → ℚ :=
          fun g => z g * (linkLeeDiffCoeffInt M_curl g (curlGen0 g'₀ x' y' ff'₀) : ℚ)
        change ((allValidLinkLeeGens M).map F_m).sum = ((allValidLinkLeeGens M_curl).map F_c).sum
        rw [(hPermM.map F_m).sum_eq, (hPermMc.map F_c).sum_eq, List.map_append, List.sum_append]
        have hSum1_zero : (curlTargetGens1.map F_c).sum = 0 := by
          have h0 : curlTargetGens1.map F_c = curlTargetGens1.map (fun _ => (0 : ℚ)) := by
            apply List.map_congr_left
            intro g hg1
            dsimp only [curlTargetGens1] at hg1
            rw [List.mem_flatMap] at hg1
            rcases hg1 with ⟨g₀, hg₀, hg1⟩
            rw [List.mem_flatMap] at hg1
            rcases hg1 with ⟨ff₀, _, hg1⟩
            have hd10 := (hDiffMat g₀ g'₀ hg₀ hg'₀).2.2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1
            rcases hg1 with rfl | rfl <;>
              simp [F_c, linkLeeDiffCoeffInt, curlGen1, curlGen0, hd10]
          rw [h0]; simp
        rw [hSum1_zero, add_zero]
        dsimp only [curlSourceGens, curlTargetGens0]
        rw [List.map_flatMap, h_sum_flatMap, List.map_flatMap, h_sum_flatMap]
        apply congrArg List.sum
        apply List.map_congr_left
        intro g₀ hg₀
        rw [List.map_flatMap, h_sum_flatMap, List.map_flatMap, h_sum_flatMap]
        apply congrArg List.sum
        apply List.map_congr_left
        intro ff₀ hff₀
        have hff_len : ff₀.length = ff'₀.length :=
          ((hBoolF' ff₀).mp hff₀).trans ((hBoolF' ff'₀).mp hff'₀).symm
        have hd00 := (hDiffMat g₀ g'₀ hg₀ hg'₀).1
        have hg0_pair : (g₀.1, g₀.2) = g₀ := Prod.ext rfl rfl
        have hg'0_pair : (g'₀.1, g'₀.2) = g'₀ := Prod.ext rfl rfl
        simp only [List.map, List.sum_cons, List.sum_nil, add_zero, F_m, F_c,
          hΨ_eval z g₀ hg₀ ff₀ hff₀, linkLeeDiffCoeffInt, curlGen0, hd00,
          h_beq_snoc ff₀ ff'₀ _ _ hff_len, hg0_pair, hg'0_pair]
        dsimp only [x', y']
        have hCollapse_cf : ∀ (cw₀ b'₀ bff : Bool) (d : ℤ) (zf : Bool → Bool → ℚ),
            zf (cw₀ && false) ((!cw₀) && false) * (if bff && (false == b'₀) then d else 0 : ℤ) +
            zf (cw₀ && true) ((!cw₀) && true) * (if bff && (true == b'₀) then d else 0 : ℤ) =
            zf false false * (if bff then (if (false == (cw₀ && b'₀)) && (false == ((!cw₀) && b'₀)) then d else 0) else 0 : ℤ) +
            (zf false true * (if bff then (if (false == (cw₀ && b'₀)) && (true == ((!cw₀) && b'₀)) then d else 0) else 0 : ℤ) +
            (zf true false * (if bff then (if (true == (cw₀ && b'₀)) && (false == ((!cw₀) && b'₀)) then d else 0) else 0 : ℤ) +
             zf true true * (if bff then (if (true == (cw₀ && b'₀)) && (true == ((!cw₀) && b'₀)) then d else 0) else 0 : ℤ))) := by
          intro cw₀ b'₀ bff d zf
          cases cw₀ <;> cases b'₀ <;> cases bff <;> simp
        exact hCollapse_cf cw b' (ff₀ == ff'₀) (leeDiffCoeffInt M.crossings g₀ g'₀)
          (fun x y => z (g₀.1 ++ [false], g₀.2 ++ [x, x, y, y], ff₀))
      · simp only [Bool.not_eq_true] at hg'_M
        unfold linkLeeDiff
        dsimp only [Φ_cf, inGenList]
        simp only [hg'_M, Bool.false_eq_true, ite_false]
    · 
      intro q₀ z _ hq g hne
      obtain ⟨g₀, hg₀, ff₀, _, b, rfl, hzc⟩ := hΨ_supp z g hne
      have hqMc := hq _ hzc
      have hQ := hQGr_curlGen0 g₀ hg₀ ff₀ (cw && b) ((!cw) && b) b
      generalize (cw : Bool) = cw₀ at hQ hqMc
      cases cw₀ <;> cases b <;> simp at hQ hqMc ⊢ <;> omega
    · 
      intro rootPos coeffs hcoeffs
      have hCoc_pt : ∀ σ : List Bool,
          Φ_cf (canonicalCocycle M_curl (permissibleOri M_curl rootPos σ)) =
            canonicalCocycle M (permissibleOri M rootPos σ) := by
        intro σ
        set o := permissibleOri M rootPos σ
        set o_curl := permissibleOri M_curl rootPos σ
        set s_α := (rootPos :: σ).getD (M.freeSurfComp.getD f' 0) false
        funext g
        by_cases hg : (allValidLinkLeeGens M).contains g = true
        · have hmem : g ∈ curlSourceGens :=
            hPermM.mem_iff.mp (List.contains_iff_mem.mp hg)
          dsimp only [curlSourceGens] at hmem
          rw [List.mem_flatMap] at hmem
          rcases hmem with ⟨g₀, hg₀, hmem⟩
          rw [List.mem_flatMap] at hmem
          rcases hmem with ⟨ff₀, hff₀, hmem⟩
          have hex : ∃ b : Bool, g = (g₀.1, g₀.2, ff₀ ++ [b]) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> exact ⟨_, rfl⟩
          rcases hex with ⟨b, rfl⟩
          rw [hΨ_eval _ g₀ hg₀ ff₀ hff₀ b]
          obtain ⟨he_c, he_m⟩ := hCocycle_eval rootPos σ g₀ hg₀ ff₀ hff₀ (cw && b) ((!cw) && b) b
          rw [he_c, he_m]
          cases (g₀.1 == oriRes M o)
          · simp
          · simp only [ite_true]
            exact hSignId_cf _ _ s_α cR cOut b
        · simp only [Bool.not_eq_true] at hg
          unfold canonicalCocycle
          dsimp only [Φ_cf, inGenList]
          simp only [hg, Bool.false_and, Bool.false_eq_true, ite_false]
      refine ⟨coeffs, 0, ?_, h_chain_zero M (-1), ?_⟩
      · intro σ' hσ'; exact hcoeffs σ' (hσ'.trans hMc_ns.symm)
      · rw [h_diff_zero, add_zero, hMc_ns, h_lin_map_sum Φ_cf hΨ_lin]
        apply congrArg List.sum
        apply List.map_congr_left
        intro σ _
        rw [hCoc_pt σ]
  exact ⟨hFwd, hRev⟩


theorem relabel_and_curl_step_propagation (L L' : CheckerboardLink)
    (hL : IsValidCheckerboardLink L)
    (hL' : IsValidCheckerboardLink L')
    (hMove :
      (∃ π : ℕ → ℕ,
        Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) ∧
        L' = { L with crossings := relabelCrossingArcs π L.crossings }) ∨
      (∃ r : ℕ, r + 1 < L.crossings.length ∧
        L' = { L with
          crossings := swapListAdj L.crossings r
          cornerColor := swapPortBlock4 L.cornerColor r false
          portSurfComp := swapPortBlock4 L.portSurfComp r 0 }) ∨
      (∃ u : ℕ, u + 1 < L.numFree ∧
        L' = { L with
          freeRightColor := swapListAdj L.freeRightColor u
          freeSurfComp := swapListAdj L.freeSurfComp u }) ∨
      (∃ α : ℕ, 1 ≤ α ∧ α + 1 ≤ L.numSecondComps ∧
        L' = { L with
          portSurfComp := L.portSurfComp.map (swapSecondCompIdx α)
          freeSurfComp := L.freeSurfComp.map (swapSecondCompIdx α) }) ∨
      (∃ cOut : Bool, 1 ≤ L.numFree ∧ L' = applyFreeCurl L cOut) ∨
      (∃ cOut : Bool, 1 ≤ L'.numFree ∧ L = applyFreeCurl L' cOut)) :
    HasStepLeePropagation L L' 0 :=
by
  have hCombL : LinkDiagramCombinatorics L := valid_link_lee_gens_and_circles L hL
  have hCombL' : LinkDiagramCombinatorics L' := valid_link_lee_gens_and_circles L' hL'
  rcases hMove with hArc | ⟨r, hr, hEq⟩ | hFree | hSurf | ⟨cOut, hf, hEq⟩ | ⟨cOut, hf, hEq⟩
  · exact relabel_free_and_surf_step_propagation L L' hL hL' hCombL hCombL' (Or.inl hArc)
  · exact swap_crossings_step_propagation L L' r hL hL' hCombL hCombL' hr hEq
  · exact relabel_free_and_surf_step_propagation L L' hL hL' hCombL hCombL' (Or.inr (Or.inl hFree))
  · exact relabel_free_and_surf_step_propagation L L' hL hL' hCombL hCombL' (Or.inr (Or.inr hSurf))
  · exact (free_curl_and_curl_free_step_propagation L L' cOut hL hL' hCombL hCombL' hf hEq).1
  · exact (free_curl_and_curl_free_step_propagation L' L cOut hL' hL hCombL' hCombL hf hEq).2


theorem ext_two_step_to_homotopy_equiv (M M' : CheckerboardLink)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hProps : DiagramCircleAndStateProps)
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv)
    (hSpec : ExtTwoStepSpec M M') :
    ValidExtHomotopyEquiv M M' ∧ ValidExtHomotopyEquiv M' M :=
by
  rcases hSpec with ⟨hSpec_n, hSpec_ns, hSpec_nf, hSpec_perm, hSpec_ori_uniq,
    piv₁, piv₂, bijGen, invGen,
    hPiv1, hCol1, hPiv2, hCol2, hBij, hInv, hDiffBij, hStateFwd, hStateBwd⟩
  have hn' : 1 ≤ M'.crossings.length := le_trans hn hSpec_n
  have h4n_le : 4 * M.crossings.length ≤ 4 * M'.crossings.length := by omega
  let extP : List ℕ := List.range (4 * M.crossings.length)
  let CM : FilteredChainComplex := linkComplexOf M
  let C₀ : FilteredChainComplex := linkComplexOf M'
  let C₁ : FilteredChainComplex := gaussRedComplex C₀ piv₁
  let C₂ : FilteredChainComplex := gaussRedComplex C₁ piv₂
  let F₁ := gaussF C₀ piv₁
  let G₁ := gaussG C₀ piv₁
  let H₁ := gaussH C₀ piv₁
  let F₂ := gaussF C₁ piv₂
  let G₂ := gaussG C₁ piv₂
  let H₂ := gaussH C₁ piv₂
  let Bij := monoGenMap C₂.gens invGen
  let BijInv := monoGenMap CM.gens bijGen
  have ⟨hValidCM, _⟩ := hLeeValid M hM
  have ⟨hValidC₀, hDiffColM'⟩ := hLeeValid M' hM'
  have hStep1 : GaussStepProps M' C₀ piv₁ := hGauss M' C₀ piv₁ hValidC₀ hPiv1
  rcases hStep1 with ⟨hValidC₁, hF₁_lin, hG₁_lin, hH₁_lin,
    hF₁_ch, hG₁_ch, hH₁_ch, hF₁_diff, hG₁_diff, hGF₁, hFG₁, hF₁_q, hG₁_q, hColStep1⟩
  have hStep2 : GaussStepProps M' C₁ piv₂ := hGauss M' C₁ piv₂ hValidC₁ hPiv2
  rcases hStep2 with ⟨hValidC₂, hF₂_lin, hG₂_lin, hH₂_lin,
    hF₂_ch, hG₂_ch, hH₂_ch, hF₂_diff, hG₂_diff, hGF₂, hFG₂, hF₂_q, hG₂_q, hColStep2⟩
  rcases hValidCM with ⟨hCM_nodup, hCM_lin, hCM_supp, hCM_inGen, _, hCM_d2, _⟩
  rcases hValidC₀ with ⟨_, hC₀_lin, _, _, _, hC₀_d2, _⟩
  rcases hValidC₂ with ⟨hC₂_nodup, hC₂_lin, hC₂_supp, hC₂_inGen, _, _, _⟩
  have hCol1_inst := hColStep1 extP (fun κP κF z _ hz => hDiffColM' extP κP κF z hz) hCol1
  have hCol2_inst := hColStep2 extP
    (fun κP κF z hz_supp hz => (hCol1_inst κP κF).2.2 z hz_supp hz) hCol2

  have lin_zero : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → Φ 0 = 0 := by
    intro Φ hΦ
    simpa using hΦ 0 0 0 0
  have lin_add : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ u v, Φ (u + v) = Φ u + Φ v := by
    intro Φ hΦ u v
    simpa using hΦ u v 1 1
  have lin_smul : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ (c : ℚ) u, Φ (c • u) = c • Φ u := by
    intro Φ hΦ c u
    simpa using hΦ u 0 c 0
  have lin_sub : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ u v, Φ (u - v) = Φ u - Φ v := by
    intro Φ hΦ u v
    have h_eq : u - v = (1 : ℚ) • u + (-1 : ℚ) • v := by
      funext g
      simp [sub_eq_add_neg]
    rw [h_eq, hΦ u v 1 (-1)]
    funext g
    simp [sub_eq_add_neg]
  have lin_sum : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ (L : List (LinkLeeGen → ℚ)), Φ L.sum = (L.map Φ).sum := by
    intro Φ hΦ L
    induction L with
    | nil => exact lin_zero hΦ
    | cons hd tl ih =>
        simp only [List.sum_cons, List.map_cons]
        rw [lin_add hΦ, ih]
  have lin_comp : ∀ {Ψ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Ψ → IsLinearGenMap Φ → IsLinearGenMap (fun z => Ψ (Φ z)) := by
    intro Ψ Φ hΨ hΦ g₁ g₂ a b
    dsimp only
    rw [hΦ, hΨ]
  have lin_add_map : ∀ {Φ Ψ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → IsLinearGenMap Ψ → IsLinearGenMap (fun z => Φ z + Ψ z) := by
    intro Φ Ψ hΦ hΨ g₁ g₂ a b
    funext g
    have h1 := congrFun (hΦ g₁ g₂ a b) g
    have h2 := congrFun (hΨ g₁ g₂ a b) g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  have list_sum_mul : ∀ (c : ℚ) (L : List LinkLeeGen) (f : LinkLeeGen → ℚ),
      (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
    intro c L f
    induction L with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]
  have chain_zero : ∀ (C : FilteredChainComplex) (i : ℤ), IsChainOf C i 0 := by
    intro C i g hg
    exact False.elim (hg rfl)
  have chain_add : ∀ (C : FilteredChainComplex) (i : ℤ) (u v : LinkLeeGen → ℚ),
      IsChainOf C i u → IsChainOf C i v → IsChainOf C i (u + v) := by
    intro C i u v hu hv g hne
    by_cases hug : u g = 0
    · simp only [Pi.add_apply, hug, zero_add] at hne
      exact hv g hne
    · exact hu g hug
  have inGenList_eq_of_supp : ∀ (gens : List LinkLeeGen) (z : LinkLeeGen → ℚ),
      (∀ g, z g ≠ 0 → gens.contains g = true) → inGenList gens z = z := by
    intro gens z hsupp
    funext g
    unfold inGenList
    split_ifs with h
    · rfl
    · symm
      by_contra hne
      exact h (hsupp g hne)
  have remGens_sub : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec) (g : LinkLeeGen),
      (remGens C piv).contains g = true → C.gens.contains g = true := by
    intro C piv g hg
    unfold remGens at hg
    rw [List.contains_iff_mem, List.mem_filter] at hg
    exact List.contains_iff_mem.mpr hg.1
  have gaussF_supp : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec)
      (a : LinkLeeGen → ℚ) (g : LinkLeeGen),
      gaussF C piv a g ≠ 0 → C.gens.contains g = true := by
    intro C piv a g hne
    unfold gaussF at hne
    simp only [Pi.sub_apply] at hne
    by_cases ha : inGenList (remGens C piv) a g ≠ 0
    · unfold inGenList at ha
      split_ifs at ha with hrem
      · exact remGens_sub C piv g hrem
      · exact False.elim (ha rfl)
    · push_neg at ha
      rw [ha, zero_sub, neg_ne_zero] at hne
      unfold gaussH at hne
      split_ifs at hne with hh
      · cases hc : C.gens.contains g
        · rw [hc] at hh
          cases hh
        · rfl
      · exact False.elim (hne rfl)
  have gaussG_supp : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec)
      (x : LinkLeeGen → ℚ) (g : LinkLeeGen),
      gaussG C piv x g ≠ 0 → (remGens C piv).contains g = true := by
    intro C piv x g hne
    unfold gaussG inGenList at hne
    split_ifs at hne with hrem
    · exact hrem
    · exact False.elim (hne rfl)
  have filter_sum_eq_of_zero : ∀ (L : List LinkLeeGen) (p : LinkLeeGen → Bool)
      (f : LinkLeeGen → ℚ),
      (∀ x ∈ L, p x = false → f x = 0) →
      ((L.filter p).map f).sum = (L.map f).sum := by
    intro L p f hzero
    induction L with
    | nil => rfl
    | cons x xs ih =>
        have ih' := ih (fun y hy => hzero y (by simp [hy]))
        cases hpx : p x
        · have hx0 : f x = 0 := hzero x (by simp) hpx
          simp [List.filter, hpx, hx0, ih']
        · simp [List.filter, hpx, ih']
  have inGenList_delta_expand : ∀ (gens : List LinkLeeGen),
      gens.Nodup →
      ∀ z : LinkLeeGen → ℚ,
      inGenList gens z = (gens.map (fun g => z g • deltaLeeGen g)).sum := by
    intro gens hnd z
    induction gens with
    | nil =>
        funext x
        simp [inGenList]
    | cons g₀ tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hg₀_not_mem, htl_nd⟩
        simp only [List.map_cons, List.sum_cons, ← ih htl_nd]
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inGenList, deltaLeeGen]
        by_cases hx : x = g₀
        · have h_head : (g₀ :: tl).contains g₀ = true :=
            List.contains_iff_mem.mpr (by simp)
          have h_tail : tl.contains g₀ = false :=
            Bool.eq_false_iff.mpr (fun hc => hg₀_not_mem (List.contains_iff_mem.mp hc))
          rw [hx, h_head, h_tail]
          simp
        · have h_eq_cont : (g₀ :: tl).contains x = tl.contains x := by
            apply Bool.eq_iff_iff.mpr
            simp [List.contains_iff_mem, hx]
          rw [h_eq_cont, if_neg hx, mul_zero, zero_add]

  have mono_lin : ∀ (gens : List LinkLeeGen) (f_inv : LinkLeeGen → LinkLeeGen),
      IsLinearGenMap (monoGenMap gens f_inv) := by
    intro gens f_inv g₁ g₂ a b
    funext g'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, monoGenMap]
    cases h : gens.contains g' <;> simp
  have mono_supp : ∀ (gens : List LinkLeeGen) (f_inv : LinkLeeGen → LinkLeeGen)
      (z : LinkLeeGen → ℚ) (g' : LinkLeeGen),
      monoGenMap gens f_inv z g' ≠ 0 → gens.contains g' = true := by
    intro gens f_inv z g' hne
    unfold monoGenMap at hne
    split_ifs at hne with h
    · exact h
    · exact False.elim (hne rfl)
  have hBij_lin : IsLinearGenMap Bij := mono_lin C₂.gens invGen
  have hBijInv_lin : IsLinearGenMap BijInv := mono_lin CM.gens bijGen
  have BijInv_Bij : ∀ z : LinkLeeGen → ℚ, BijInv (Bij z) = inGenList CM.gens z := by
    intro z
    funext g
    change monoGenMap CM.gens bijGen (monoGenMap C₂.gens invGen z) g = inGenList CM.gens z g
    unfold monoGenMap inGenList
    cases hg : CM.gens.contains g
    · rfl
    · have ⟨hbg, hinv_bg, _, _⟩ := hBij g hg
      rw [if_pos rfl, if_pos hbg, hinv_bg, if_pos rfl]
  have Bij_BijInv : ∀ w : LinkLeeGen → ℚ, Bij (BijInv w) = inGenList C₂.gens w := by
    intro w
    funext g'
    change monoGenMap C₂.gens invGen (monoGenMap CM.gens bijGen w) g' = inGenList C₂.gens w g'
    unfold monoGenMap inGenList
    cases hg' : C₂.gens.contains g'
    · rfl
    · have ⟨hig', hbij_ig'⟩ := hInv g' hg'
      rw [if_pos rfl, if_pos hig', hbij_ig', if_pos rfl]
  have Bij_inGenList : ∀ z : LinkLeeGen → ℚ, Bij (inGenList CM.gens z) = Bij z := by
    intro z
    funext g'
    change monoGenMap C₂.gens invGen (inGenList CM.gens z) g' = monoGenMap C₂.gens invGen z g'
    unfold monoGenMap inGenList
    cases hg' : C₂.gens.contains g'
    · rfl
    · have ⟨hig', _⟩ := hInv g' hg'
      rw [if_pos rfl, if_pos hig', if_pos rfl]
  have Bij_chain : ∀ (i : ℤ) (z : LinkLeeGen → ℚ),
      IsChainOf CM i z → IsChainOf C₂ i (Bij z) := by
    intro i z hz g' hne
    have hg' : C₂.gens.contains g' = true := mono_supp C₂.gens invGen z g' hne
    have hzig' : z (invGen g') ≠ 0 := by
      change monoGenMap C₂.gens invGen z g' ≠ 0 at hne
      unfold monoGenMap at hne
      rw [if_pos hg'] at hne
      exact hne
    have ⟨hig', hbg_eq⟩ := hInv g' hg'
    have ⟨_, hgr_ig'⟩ := hz (invGen g') hzig'
    have ⟨_, _, hhom_eq, _⟩ := hBij (invGen g') hig'
    rw [hbg_eq] at hhom_eq
    exact ⟨hg', hhom_eq.trans hgr_ig'⟩
  have BijInv_chain : ∀ (i : ℤ) (w : LinkLeeGen → ℚ),
      IsChainOf C₂ i w → IsChainOf CM i (BijInv w) := by
    intro i w hw g hne
    have hg : CM.gens.contains g = true := mono_supp CM.gens bijGen w g hne
    have hwbg : w (bijGen g) ≠ 0 := by
      change monoGenMap CM.gens bijGen w g ≠ 0 at hne
      unfold monoGenMap at hne
      rw [if_pos hg] at hne
      exact hne
    have ⟨_, hgr_bg⟩ := hw (bijGen g) hwbg
    have ⟨_, _, hhom_eq, _⟩ := hBij g hg
    exact ⟨hg, hhom_eq.symm.trans hgr_bg⟩
  have Bij_qGr : ∀ (q₀ : ℤ) (z : LinkLeeGen → ℚ),
      (∀ g, z g ≠ 0 → q₀ ≤ CM.qGr g) →
      ∀ g', Bij z g' ≠ 0 → q₀ ≤ C₂.qGr g' := by
    intro q₀ z hq g' hne
    have hg' : C₂.gens.contains g' = true := mono_supp C₂.gens invGen z g' hne
    have hzig' : z (invGen g') ≠ 0 := by
      change monoGenMap C₂.gens invGen z g' ≠ 0 at hne
      unfold monoGenMap at hne
      rw [if_pos hg'] at hne
      exact hne
    have ⟨hig', hbg_eq⟩ := hInv g' hg'
    have ⟨_, _, _, hq_eq⟩ := hBij (invGen g') hig'
    rw [hbg_eq] at hq_eq
    rw [hq_eq]
    exact hq (invGen g') hzig'
  have BijInv_qGr : ∀ (q₀ : ℤ) (w : LinkLeeGen → ℚ),
      (∀ g', w g' ≠ 0 → q₀ ≤ C₂.qGr g') →
      ∀ g, BijInv w g ≠ 0 → q₀ ≤ CM.qGr g := by
    intro q₀ w hq g hne
    have hg : CM.gens.contains g = true := mono_supp CM.gens bijGen w g hne
    have hwbg : w (bijGen g) ≠ 0 := by
      change monoGenMap CM.gens bijGen w g ≠ 0 at hne
      unfold monoGenMap at hne
      rw [if_pos hg] at hne
      exact hne
    have ⟨_, _, _, hq_eq⟩ := hBij g hg
    rw [← hq_eq]
    exact hq (bijGen g) hwbg
  have Bij_delta : ∀ g : LinkLeeGen, CM.gens.contains g = true →
      Bij (deltaLeeGen g) = deltaLeeGen (bijGen g) := by
    intro g hg
    funext g'
    change monoGenMap C₂.gens invGen (deltaLeeGen g) g' = deltaLeeGen (bijGen g) g'
    unfold monoGenMap deltaLeeGen
    by_cases h_eq : g' = bijGen g
    · have ⟨hbg, hinv_bg, _, _⟩ := hBij g hg
      rw [h_eq, if_pos hbg, hinv_bg, if_pos rfl, if_pos rfl]
    · rw [if_neg h_eq]
      cases hg' : C₂.gens.contains g'
      · rfl
      · have ⟨_, hbg_ig'⟩ := hInv g' hg'
        have h_ne_inv : invGen g' ≠ g := by
          intro h_inv
          apply h_eq
          rw [← hbg_ig', h_inv]
        rw [if_pos rfl, if_neg h_ne_inv]
  have C₂_diff_delta : ∀ g : LinkLeeGen, CM.gens.contains g = true →
      C₂.diff (deltaLeeGen (bijGen g)) = Bij (CM.diff (deltaLeeGen g)) := by
    intro g hg
    funext g'
    change C₂.diff (deltaLeeGen (bijGen g)) g' =
      monoGenMap C₂.gens invGen (CM.diff (deltaLeeGen g)) g'
    unfold monoGenMap
    cases hg' : C₂.gens.contains g'
    · simp only [Bool.false_eq_true, ite_false]
      by_contra hne
      have h_cont := hC₂_supp (deltaLeeGen (bijGen g)) g' hne
      rw [hg'] at h_cont
      cases h_cont
    · simp only [ite_true]
      have ⟨hig', hbg_ig'⟩ := hInv g' hg'
      have h_entry := hDiffBij g (invGen g') hg hig'
      rw [hbg_ig'] at h_entry
      exact h_entry
  have C₂_diff_Bij : ∀ z : LinkLeeGen → ℚ, C₂.diff (Bij z) = Bij (CM.diff z) := by
    intro z
    have h1 : Bij z = (CM.gens.map (fun g => z g • deltaLeeGen (bijGen g))).sum := by
      rw [← Bij_inGenList z, inGenList_delta_expand CM.gens hCM_nodup z,
        lin_sum hBij_lin, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro g hg_mem
      dsimp only [Function.comp]
      rw [lin_smul hBij_lin, Bij_delta g (List.contains_iff_mem.mpr hg_mem)]
    have h2 : Bij (CM.diff z) =
        (CM.gens.map (fun g => z g • Bij (CM.diff (deltaLeeGen g)))).sum := by
      rw [← hCM_inGen z, inGenList_delta_expand CM.gens hCM_nodup z,
        lin_sum (lin_comp hBij_lin hCM_lin), List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro g _
      dsimp only [Function.comp]
      rw [lin_smul hCM_lin, lin_smul hBij_lin]
    rw [h1, h2, lin_sum hC₂_lin, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro g hg_mem
    dsimp only [Function.comp]
    rw [lin_smul hC₂_lin, C₂_diff_delta g (List.contains_iff_mem.mpr hg_mem)]
  have CM_diff_BijInv : ∀ w : LinkLeeGen → ℚ, CM.diff (BijInv w) = BijInv (C₂.diff w) := by
    intro w
    rw [← hC₂_inGen w, ← Bij_BijInv w, C₂_diff_Bij (BijInv w), BijInv_Bij]
    exact (inGenList_eq_of_supp CM.gens (CM.diff (BijInv w)) (hCM_supp (BijInv w))).symm

  have hMapNodup : (CM.gens.map bijGen).Nodup := by
    apply List.Nodup.map_on _ hCM_nodup
    intro x hx y hy hxy
    have hx_inv := (hBij x (List.contains_iff_mem.mpr hx)).2.1
    have hy_inv := (hBij y (List.contains_iff_mem.mpr hy)).2.1
    rw [← hx_inv, ← hy_inv, hxy]
  have hPerm : (CM.gens.map bijGen).Perm C₂.gens := by
    apply (List.perm_ext_iff_of_nodup hMapNodup hC₂_nodup).mpr
    intro a
    constructor
    · intro ha
      rcases List.mem_map.mp ha with ⟨g, hg_mem, rfl⟩
      exact List.contains_iff_mem.mp (hBij g (List.contains_iff_mem.mpr hg_mem)).1
    · intro ha
      have ⟨hig, hbg⟩ := hInv a (List.contains_iff_mem.mpr ha)
      exact List.mem_map.mpr ⟨invGen a, List.contains_iff_mem.mp hig, hbg⟩
  have sum_C₀_eq_sum_CM : ∀ f : LinkLeeGen → ℚ,
      (∀ g', C₂.gens.contains g' = false → f g' = 0) →
      ((allValidLinkLeeGens M').map f).sum = (CM.gens.map (fun g => f (bijGen g))).sum := by
    intro f hZero
    have h01 : (C₁.gens.map f).sum = (C₀.gens.map f).sum := by
      change ((C₀.gens.filter (fun g => !piv₁.isB g && !isPivotD C₀ piv₁ g)).map f).sum =
        (C₀.gens.map f).sum
      apply filter_sum_eq_of_zero
      intro g' _ hp₁
      apply hZero
      apply Bool.eq_false_iff.mpr
      intro hc₂
      have hm₂ : g' ∈ C₁.gens.filter (fun g => !piv₂.isB g && !isPivotD C₁ piv₂ g) :=
        List.contains_iff_mem.mp hc₂
      have hm₁ : g' ∈ C₀.gens.filter (fun g => !piv₁.isB g && !isPivotD C₀ piv₁ g) :=
        (List.mem_filter.mp hm₂).1
      have hp₁_true := (List.mem_filter.mp hm₁).2
      rw [hp₁] at hp₁_true
      cases hp₁_true
    have h12 : (C₂.gens.map f).sum = (C₁.gens.map f).sum := by
      change ((C₁.gens.filter (fun g => !piv₂.isB g && !isPivotD C₁ piv₂ g)).map f).sum =
        (C₁.gens.map f).sum
      apply filter_sum_eq_of_zero
      intro g' _ hp₂
      apply hZero
      apply Bool.eq_false_iff.mpr
      intro hc₂
      have hm₂ : g' ∈ C₁.gens.filter (fun g => !piv₂.isB g && !isPivotD C₁ piv₂ g) :=
        List.contains_iff_mem.mp hc₂
      have hp₂_true := (List.mem_filter.mp hm₂).2
      rw [hp₂] at hp₂_true
      cases hp₂_true
    have h_perm_sum : ((CM.gens.map bijGen).map f).sum = (C₂.gens.map f).sum :=
      (hPerm.map f).sum_eq
    change (C₀.gens.map f).sum = (CM.gens.map (fun g => f (bijGen g))).sum
    rw [← h01, ← h12, ← h_perm_sum, List.map_map]
    rfl

  let F₀ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z => F₁ (F₂ (Bij z))
  let G₀ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun w => BijInv (G₂ (G₁ w))
  have hF₀_lin : IsLinearGenMap F₀ := lin_comp hF₁_lin (lin_comp hF₂_lin hBij_lin)
  have hG₀_lin : IsLinearGenMap G₀ := lin_comp hBijInv_lin (lin_comp hG₂_lin hG₁_lin)
  have hF₀_ch : ∀ (i : ℤ) (z : LinkLeeGen → ℚ),
      IsLinkLeeChain M i z → IsLinkLeeChain M' i (F₀ z) := by
    intro i z hz
    exact hF₁_ch i (F₂ (Bij z)) (hF₂_ch i (Bij z) (Bij_chain i z hz))
  have hG₀_ch : ∀ (i : ℤ) (w : LinkLeeGen → ℚ),
      IsLinkLeeChain M' i w → IsLinkLeeChain M i (G₀ w) := by
    intro i w hw
    exact BijInv_chain i (G₂ (G₁ w)) (hG₂_ch i (G₁ w) (hG₁_ch i w hw))
  have hF₀_diff : ∀ z : LinkLeeGen → ℚ, linkLeeDiff M' (F₀ z) = F₀ (linkLeeDiff M z) := by
    intro z
    change C₀.diff (F₁ (F₂ (Bij z))) = F₁ (F₂ (Bij (CM.diff z)))
    rw [hF₁_diff, hF₂_diff, C₂_diff_Bij]
  have hG₀_diff : ∀ w : LinkLeeGen → ℚ, linkLeeDiff M (G₀ w) = G₀ (linkLeeDiff M' w) := by
    intro w
    change CM.diff (BijInv (G₂ (G₁ w))) = BijInv (G₂ (G₁ (C₀.diff w)))
    rw [CM_diff_BijInv, hG₂_diff, hG₁_diff]

  have ⟨_, _, _, hPermValidM, hCocycleExtM⟩ := hProps.2.2 M hM hn
  have ⟨_, _, hPortConstM', hPermValidM', hCocycleExtM'⟩ := hProps.2.2 M' hM' hn'
  have hextP_lt_M : ∀ p ∈ extP, p < 4 * M.crossings.length :=
    fun _ hp => List.mem_range.mp hp
  have hextP_lt_M' : ∀ p ∈ extP, p < 4 * M'.crossings.length :=
    fun p hp => lt_of_lt_of_le (List.mem_range.mp hp) h4n_le

  have bool_ite_not_inj : ∀ (b₁ b₂ c : Bool),
      (if b₁ then !c else c) = (if b₂ then !c else c) → b₁ = b₂ := by
    decide
  have bool_beq_inj : ∀ (b₁ b₂ c : Bool),
      (b₁ == c) = (b₂ == c) → b₁ = b₂ := by
    decide
  have ori_uniq_M : ∀ o₁ o₂ : List Bool × List Bool,
      IsValidLinkOri M o₁ → IsValidLinkOri M o₂ →
      (∀ p < 4 * M.crossings.length, portRightCol M o₁ p = portRightCol M o₂ p) →
      (∀ u < M.numFree, freeRightCol M o₁ u = freeRightCol M o₂ u) →
      o₁ = o₂ := by
    rcases hM with ⟨_, _, _, _, _, hM_cb1, _⟩
    intro o₁ o₂ ho₁ ho₂ hP hF
    apply Prod.ext
    · apply List.ext_getElem (ho₁.1.trans ho₂.1.symm)
      intro p hp₁ hp₂
      have hp : p < 4 * M.crossings.length := hp₁.trans_eq ho₁.1
      rw [← List.getD_eq_getElem o₁.1 false hp₁, ← List.getD_eq_getElem o₂.1 false hp₂]
      have hr : p / 4 < M.crossings.length := by omega
      have hj' : (p % 4 + 3) % 4 < 4 := by omega
      have h_cb := hM_cb1 (p / 4) hr ((p % 4 + 3) % 4) hj'
      have h_idx : 4 * (p / 4) + ((p % 4 + 3) % 4 + 1) % 4 = p := by omega
      rw [h_idx] at h_cb
      have hp_col := hP p hp
      unfold portRightCol at hp_col
      rw [h_cb] at hp_col
      exact bool_ite_not_inj _ _ _ hp_col
    · apply List.ext_getElem (ho₁.2.1.trans ho₂.2.1.symm)
      intro u hu₁ hu₂
      have hu : u < M.numFree := hu₁.trans_eq ho₁.2.1
      rw [← List.getD_eq_getElem o₁.2 false hu₁, ← List.getD_eq_getElem o₂.2 false hu₂]
      have hu_col := hF u hu
      unfold freeRightCol at hu_col
      exact bool_beq_inj _ _ _ hu_col

  have hFwd : ValidExtHomotopyEquiv M M' := by
    refine ⟨hC₀_d2, hSpec_ns, F₀, G₀, (fun _ => 0),
      hF₀_lin, hG₀_lin, ?_, hF₀_ch, hG₀_ch, ?_, hF₀_diff, hG₀_diff, ?_, ?_, ?_⟩
    · intro g₁ g₂ a b
      funext g
      simp
    · intro i z _
      exact chain_zero CM (i - 1)
    · intro q₀ z _ hq g' hne
      have hq2 : ∀ g₂, Bij z g₂ ≠ 0 → q₀ ≤ C₂.qGr g₂ := Bij_qGr q₀ z hq
      have hq1 : ∀ g₁, F₂ (Bij z) g₁ ≠ 0 → q₀ ≤ C₁.qGr g₁ :=
        hF₂_q q₀ (Bij z) (fun g₂ _ hg₂ => hq2 g₂ hg₂)
      exact hF₁_q q₀ (F₂ (Bij z)) (fun g₁ _ hg₁ => hq1 g₁ hg₁) g' hne
    · intro i z hz
      have h1 : G₁ (F₁ (F₂ (Bij z))) = F₂ (Bij z) := by
        dsimp only [G₁, F₁]
        rw [hGF₁]
        exact inGenList_eq_of_supp (remGens C₀ piv₁) (F₂ (Bij z)) (gaussF_supp C₁ piv₂ (Bij z))
      have h2 : G₂ (F₂ (Bij z)) = Bij z := by
        dsimp only [G₂, F₂]
        rw [hGF₂]
        exact inGenList_eq_of_supp (remGens C₁ piv₂) (Bij z) (mono_supp C₂.gens invGen z)
      have h3 : BijInv (Bij z) = z := by
        rw [BijInv_Bij]
        exact inGenList_eq_of_supp CM.gens z (fun g hg => (hz g hg).1)
      change BijInv (G₂ (G₁ (F₁ (F₂ (Bij z))))) = z - CM.diff 0 - 0
      rw [h1, h2, h3, lin_zero hCM_lin, sub_zero, sub_zero]
    · intro rootPos σ _ o₂ ho₂ hne
      let o_M := permissibleOri M rootPos σ
      let o_M' := permissibleOri M' rootPos σ
      let z_M := canonicalCocycle M o_M
      let κP' := portRightCol M' o_M'
      let κF' := freeRightCol M' o_M'
      have ho_M : IsValidLinkOri M o_M := hPermValidM rootPos σ
      have hz_M_col : ExtColorSupported M extP (portRightCol M o_M) (freeRightCol M o_M) z_M :=
        hCocycleExtM extP o_M hextP_lt_M ho_M
      have hBij_col : ExtColorSupported M' extP κP' κF' (Bij z_M) := by
        intro v' cPort' cFree' hcPort' hDis
        unfold innerLinkLee
        rw [sum_C₀_eq_sum_CM (fun g' => leeStateVec M' v' cPort' cFree' g' * Bij z_M g')
          (by
            intro g' hg'
            have h0 : Bij z_M g' = 0 := by
              change monoGenMap C₂.gens invGen z_M g' = 0
              unfold monoGenMap
              rw [hg']
              simp
            rw [h0, mul_zero])]
        have h_eval_bij : ∀ g ∈ CM.gens, Bij z_M (bijGen g) = z_M g := by
          intro g hg_mem
          have ⟨hbg, hinv_bg, _, _⟩ := hBij g (List.contains_iff_mem.mpr hg_mem)
          change monoGenMap C₂.gens invGen z_M (bijGen g) = z_M g
          unfold monoGenMap
          rw [if_pos hbg, hinv_bg]
        rcases hStateFwd v' cPort' cFree' hcPort' with hNoV | ⟨v₀, cPort₀, ε, hcPort₀, hAgreeP, hVecEq⟩
        · have h_map_zero : CM.gens.map (fun g => leeStateVec M' v' cPort' cFree' (bijGen g) *
              Bij z_M (bijGen g)) = CM.gens.map (fun _ => (0 : ℚ)) := by
            apply List.map_congr_left
            intro g hg_mem
            have hne_v : (bijGen g).1 ≠ v' := hNoV g (List.contains_iff_mem.mpr hg_mem)
            have h_sv_zero : leeStateVec M' v' cPort' cFree' (bijGen g) = 0 := by
              unfold leeStateVec
              have h_beq_false : ((bijGen g).1 == v') = false :=
                Bool.eq_false_iff.mpr (by simpa using hne_v)
              rw [h_beq_false]
              simp
            rw [h_sv_zero, zero_mul]
          rw [h_map_zero]
          simp
        · have h_map_eq : CM.gens.map (fun g => leeStateVec M' v' cPort' cFree' (bijGen g) *
              Bij z_M (bijGen g)) =
              CM.gens.map (fun g => ε * (leeStateVec M v₀ cPort₀ cFree' g * z_M g)) := by
            apply List.map_congr_left
            intro g hg_mem
            rw [h_eval_bij g hg_mem, hVecEq g (List.contains_iff_mem.mpr hg_mem), mul_assoc]
          rw [h_map_eq, list_sum_mul]
          have hDis_M : (∃ p ∈ extP, cPort₀ p ≠ portRightCol M o_M p) ∨
              (∃ u < M.numFree, cFree' u ≠ freeRightCol M o_M u) := by
            rcases hDis with ⟨p, hp_mem, hp_ne⟩ | ⟨u, hu_lt, hu_ne⟩
            · left
              have hp_lt : p < 4 * M.crossings.length := List.mem_range.mp hp_mem
              refine ⟨p, hp_mem, ?_⟩
              rw [hAgreeP p hp_lt, ← (hSpec_perm rootPos σ).1 p hp_lt]
              exact hp_ne
            · right
              have hu_lt_M : u < M.numFree := by omega
              refine ⟨u, hu_lt_M, ?_⟩
              rw [← (hSpec_perm rootPos σ).2 u hu_lt_M]
              exact hu_ne
          have h_inner_zero : innerLinkLee M (leeStateVec M v₀ cPort₀ cFree') z_M = 0 :=
            hz_M_col v₀ cPort₀ cFree' hcPort₀ hDis_M
          unfold innerLinkLee at h_inner_zero
          change ε * ((allValidLinkLeeGens M).map _).sum = 0
          rw [h_inner_zero, mul_zero]
      have hF₂_col_z : ExtColorSupported M' extP κP' κF' (F₂ (Bij z_M)) :=
        (hCol2_inst κP' κF').1 (Bij z_M) (mono_supp C₂.gens invGen z_M) hBij_col
      have hF₀_col_z : ExtColorSupported M' extP κP' κF' (F₀ z_M) :=
        (hCol1_inst κP' κF').1 (F₂ (Bij z_M)) (gaussF_supp C₁ piv₂ (Bij z_M)) hF₂_col_z
      have ho_M' : IsValidLinkOri M' o_M' := hPermValidM' rootPos σ
      have hDis_o₂ : (∃ p ∈ extP, portRightCol M' o₂ p ≠ κP' p) ∨
          (∃ u < M'.numFree, freeRightCol M' o₂ u ≠ κF' u) := by
        by_contra hNoDis
        push_neg at hNoDis
        apply hne
        apply hSpec_ori_uniq o₂ o_M' ho₂ ho_M'
        · intro p hp
          exact hNoDis.1 p (List.mem_range.mpr hp)
        · intro u hu
          exact hNoDis.2 u hu
      exact hF₀_col_z (oriRes M' o₂) (portRightCol M' o₂) (freeRightCol M' o₂)
        (hPortConstM' o₂ ho₂) hDis_o₂

  have hBwd : ValidExtHomotopyEquiv M' M := by
    let K' : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun w => H₁ w + F₁ (H₂ (G₁ w))
    refine ⟨hCM_d2, hSpec_ns.symm, G₀, F₀, K',
      hG₀_lin, hF₀_lin, ?_, hG₀_ch, hF₀_ch, ?_, hG₀_diff, hF₀_diff, ?_, ?_, ?_⟩
    · exact lin_add_map hH₁_lin (lin_comp hF₁_lin (lin_comp hH₂_lin hG₁_lin))
    · intro i w hw
      exact chain_add C₀ (i - 1) (H₁ w) (F₁ (H₂ (G₁ w)))
        (hH₁_ch i w hw)
        (hF₁_ch (i - 1) (H₂ (G₁ w)) (hH₂_ch i (G₁ w) (hG₁_ch i w hw)))
    · intro q₀ w _ hq g hne
      have hq1 : ∀ g₁, G₁ w g₁ ≠ 0 → q₀ ≤ C₀.qGr g₁ :=
        hG₁_q q₀ w (fun g₀ _ hg₀ => hq g₀ hg₀)
      have hq2 : ∀ g₂, G₂ (G₁ w) g₂ ≠ 0 → q₀ ≤ C₁.qGr g₂ :=
        hG₂_q q₀ (G₁ w) (fun g₁ _ hg₁ => hq1 g₁ hg₁)
      exact BijInv_qGr q₀ (G₂ (G₁ w)) hq2 g hne
    · intro i w hw
      have h_bij : Bij (BijInv (G₂ (G₁ w))) = G₂ (G₁ w) := by
        rw [Bij_BijInv]
        exact inGenList_eq_of_supp C₂.gens (G₂ (G₁ w)) (gaussG_supp C₁ piv₂ (G₁ w))
      have h_in1 : inGenList C₁.gens (G₁ w) = G₁ w :=
        inGenList_eq_of_supp C₁.gens (G₁ w) (gaussG_supp C₀ piv₁ w)
      have h_in0 : inGenList C₀.gens w = w :=
        inGenList_eq_of_supp C₀.gens w (fun g hg => (hw g hg).1)
      have h_fg2 : F₂ (G₂ (G₁ w)) = G₁ w - C₁.diff (H₂ (G₁ w)) - H₂ (G₁ (C₀.diff w)) := by
        have h := hFG₂ (G₁ w)
        rw [h_in1, hG₁_diff w] at h
        funext g
        have hg := congrFun h g
        simp only [Pi.sub_apply, Pi.add_apply] at hg ⊢
        linarith
      have h_fg1 : F₁ (G₁ w) = w - C₀.diff (H₁ w) - H₁ (C₀.diff w) := by
        have h := hFG₁ w
        rw [h_in0] at h
        funext g
        have hg := congrFun h g
        simp only [Pi.sub_apply, Pi.add_apply] at hg ⊢
        linarith
      change F₁ (F₂ (Bij (BijInv (G₂ (G₁ w))))) = w - C₀.diff (K' w) - K' (C₀.diff w)
      rw [h_bij, h_fg2,
        lin_sub (show IsLinearGenMap F₁ from hF₁_lin),
        lin_sub (show IsLinearGenMap F₁ from hF₁_lin),
        ← (show ∀ a, C₀.diff (F₁ a) = F₁ (C₁.diff a) from hF₁_diff),
        h_fg1]
      have h_dK : C₀.diff (K' w) = C₀.diff (H₁ w) + C₀.diff (F₁ (H₂ (G₁ w))) :=
        lin_add hC₀_lin (H₁ w) (F₁ (H₂ (G₁ w)))
      rw [h_dK]
      funext g
      dsimp only [K']
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
    · intro rootPos σ _ o₂ ho₂ hne
      let o_M' := permissibleOri M' rootPos σ
      let o_M := permissibleOri M rootPos σ
      let z_M' := canonicalCocycle M' o_M'
      let κP' := portRightCol M' o_M'
      let κF' := freeRightCol M' o_M'
      let w_red := G₂ (G₁ z_M')
      have ho_M' : IsValidLinkOri M' o_M' := hPermValidM' rootPos σ
      have ho_M : IsValidLinkOri M o_M := hPermValidM rootPos σ
      have hz_M'_supp : ∀ g', z_M' g' ≠ 0 → C₀.gens.contains g' = true := by
        intro g' hne_z
        dsimp only [z_M'] at hne_z
        unfold canonicalCocycle at hne_z
        split_ifs at hne_z with hc
        · change (allValidLinkLeeGens M').contains g' = true
          cases hg' : (allValidLinkLeeGens M').contains g'
          · rw [hg'] at hc
            cases hc
          · rfl
        · exact False.elim (hne_z rfl)
      have hz_M'_col : ExtColorSupported M' extP κP' κF' z_M' :=
        hCocycleExtM' extP o_M' hextP_lt_M' ho_M'
      have hG₁_col_z : ExtColorSupported M' extP κP' κF' (G₁ z_M') :=
        (hCol1_inst κP' κF').2.1 z_M' hz_M'_supp hz_M'_col
      have hw_col : ExtColorSupported M' extP κP' κF' w_red :=
        (hCol2_inst κP' κF').2.1 (G₁ z_M') (gaussG_supp C₀ piv₁ z_M') hG₁_col_z
      obtain ⟨v', cPort', hcPort', hcPort'_eq, hVecBwd⟩ := hStateBwd o₂ ho₂
      have h_inner_eq : innerLinkLee M (canonicalCocycle M o₂) (G₀ z_M') =
          innerLinkLee M' (leeStateVec M' v' cPort' (freeRightCol M o₂)) w_red := by
        unfold innerLinkLee
        rw [sum_C₀_eq_sum_CM (fun g' => leeStateVec M' v' cPort' (freeRightCol M o₂) g' * w_red g')
          (by
            intro g' hg'
            have hw0 : w_red g' = 0 := by
              by_contra hne_w
              have hc := gaussG_supp C₁ piv₂ (G₁ z_M') g' hne_w
              change C₂.gens.contains g' = true at hc
              rw [hg'] at hc
              cases hc
            rw [hw0, mul_zero])]
        apply congrArg List.sum
        apply List.map_congr_left
        intro g hg_mem
        have hg_c : CM.gens.contains g = true := List.contains_iff_mem.mpr hg_mem
        have h_bijinv_eval : G₀ z_M' g = w_red (bijGen g) := by
          change monoGenMap CM.gens bijGen w_red g = w_red (bijGen g)
          unfold monoGenMap
          rw [if_pos hg_c]
        rw [h_bijinv_eval, hVecBwd g hg_c]
      rw [h_inner_eq]
      have hDis : (∃ p ∈ extP, cPort' p ≠ κP' p) ∨
          (∃ u < M'.numFree, freeRightCol M o₂ u ≠ κF' u) := by
        by_contra hNoDis
        push_neg at hNoDis
        apply hne
        apply ori_uniq_M o₂ o_M ho₂ ho_M
        · intro p hp
          have h1 := hNoDis.1 p (List.mem_range.mpr hp)
          dsimp only [κP', o_M'] at h1
          rw [hcPort'_eq p hp, (hSpec_perm rootPos σ).1 p hp] at h1
          exact h1
        · intro u hu
          have hu' : u < M'.numFree := by omega
          have h2 := hNoDis.2 u hu'
          dsimp only [κF', o_M'] at h2
          rw [(hSpec_perm rootPos σ).2 u hu] at h2
          exact h2
      exact hw_col v' cPort' (freeRightCol M o₂) hcPort' hDis
  exact ⟨hFwd, hBwd⟩


theorem r1_port_pairing_and_ori_props (M M' : CheckerboardLink) (v : R1Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hM'eq : M' = applyR1Add M v)
    (hProps : DiagramCircleAndStateProps) :
    R1PortPairingSpec M M' v ∧
    (∀ (rootPos : Bool) (σ : List Bool),
      (∀ p < 4 * M.crossings.length,
        portRightCol M' (permissibleOri M' rootPos σ) p =
          portRightCol M (permissibleOri M rootPos σ) p) ∧
      (∀ u < M.numFree,
        freeRightCol M' (permissibleOri M' rootPos σ) u =
          freeRightCol M (permissibleOri M rootPos σ) u)) ∧
    (∀ o₁ o₂ : List Bool × List Bool,
      IsValidLinkOri M' o₁ → IsValidLinkOri M' o₂ →
      (∀ p < 4 * M.crossings.length, portRightCol M' o₁ p = portRightCol M' o₂ p) →
      (∀ u < M'.numFree, freeRightCol M' o₁ u = freeRightCol M' o₂ u) →
      o₁ = o₂) :=
by
  let n := M.crossings.length
  let pEnt := entryPortOfArc M.crossings (2 * n)
  let pExit := sigmaArcFlat M.crossings pEnt
  let cR := M.cornerColor.getD pEnt false
  let α := M.portSurfComp.getD pEnt 0
  let baseCr := replaceArcAtEntry M.crossings (2 * n) (2 * n + 2)
  let newCr : Crossing :=
    match v with
    | R1Variant.posLeft => (2 * n, 2 * n + 2, 2 * n + 1, 2 * n + 1, true)
    | R1Variant.posRight => (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)
    | R1Variant.negRight => (2 * n, 2 * n + 1, 2 * n + 1, 2 * n + 2, false)
    | R1Variant.negLeft => (2 * n + 1, 2 * n, 2 * n + 2, 2 * n + 1, false)
  let cbSuf : List Bool :=
    match v with
    | R1Variant.posLeft | R1Variant.negRight => [cR, !cR, cR, !cR]
    | R1Variant.posRight | R1Variant.negLeft => [!cR, cR, !cR, cR]
  have h_fields :
      M'.crossings = baseCr ++ [newCr] ∧
      M'.cornerColor = M.cornerColor ++ cbSuf ∧
      M'.portSurfComp = M.portSurfComp ++ [α, α, α, α] ∧
      M'.numFree = M.numFree ∧
      M'.freeRightColor = M.freeRightColor ∧
      M'.numSecondComps = M.numSecondComps ∧
      M'.freeSurfComp = M.freeSurfComp := by
    subst hM'eq
    cases v <;> simp [applyR1Add, baseCr, newCr, cbSuf, cR, α, pEnt, n]
  rcases h_fields with ⟨hM'_cr, hM'_cb, hM'_psc, hM'_nf, hM'_frc, hM'_nsc, hM'_fsc⟩
  have hbase_len : baseCr.length = n := by
    simp [baseCr, replaceArcAtEntry, n]
  have hM'_len : M'.crossings.length = n + 1 := by
    rw [hM'_cr, List.length_append, hbase_len]
    rfl
  have hM_wf_and :
      (IsWellFormedDiagram M.crossings ∧
        ∀ p < 4 * n, refPortIn M.crossings (sigmaArcFlat M.crossings p) = !refPortIn M.crossings p) ∧
      M.cornerColor.length = 4 * n ∧
      M.portSurfComp.length = 4 * n := by
    have hM0 := hM
    dsimp only [IsValidCheckerboardLink] at hM0
    rcases hM0 with ⟨h_or, hcb, _, hpsc, _⟩
    rcases h_or with ⟨hn0, _⟩ | hwf
    · omega
    · exact ⟨hwf, hcb, hpsc⟩
  rcases hM_wf_and with ⟨⟨hWF, hRefAlt⟩, hM_cb_len, hM_psc_len⟩
  have hM'_wf_and :
      IsWellFormedDiagram M'.crossings ∧
      (∀ r < n + 1, ∀ j < 4,
        M'.cornerColor.getD (4 * r + (j + 1) % 4) false = !M'.cornerColor.getD (4 * r + j) false) := by
    have hM'0 := hM'
    dsimp only [IsValidCheckerboardLink] at hM'0
    rw [hM'_len] at hM'0
    rcases hM'0 with ⟨h_or, _, _, _, _, hcb1, _⟩
    rcases h_or with ⟨hn0, _⟩ | ⟨hwf', _⟩
    · omega
    · exact ⟨hwf', hcb1⟩
  rcases hM'_wf_and with ⟨hWF', hCB1'⟩
  have h_range_map_getD_gen : ∀ {β : Type} (m : ℕ) (f : ℕ → β) (d : β) (q : ℕ), q < m →
      ((List.range m).map f).getD q d = f q := by
    intro β m f d q hq
    have hlen : ((List.range m).map f).length = m := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have h_sign_r : ∀ (r : ℕ) (hr : r < baseCr.length) (hrM : r < M.crossings.length),
      crossingIsPos (baseCr[r]'hr) = crossingIsPos (M.crossings[r]'hrM) := by
    intro r hr hrM
    have h_b : baseCr[r]'hr = baseCr.getD r (0, 0, 0, 0, true) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      rfl
    have h_getD : M.crossings.getD r (0, 0, 0, 0, true) = M.crossings[r]'hrM := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrM]
      rfl
    rw [h_b]
    dsimp only [baseCr, replaceArcAtEntry]
    rw [h_range_map_getD_gen M.crossings.length _ (0, 0, 0, 0, true) r hrM]
    dsimp only [crossingIsPos]
    rw [h_getD]
  have h_map_pos : baseCr.map crossingIsPos = M.crossings.map crossingIsPos := by
    apply List.ext_getElem
    · simp [hbase_len, n]
    · intro r hr1 hr2
      rw [List.getElem_map, List.getElem_map]
      exact h_sign_r r (by simpa using hr1) (by simpa using hr2)
  have h_newCr_pos : crossingIsPos newCr = r1IsPos v := by
    cases v <;> rfl
  have h_M'_map_pos : M'.crossings.map crossingIsPos = M.crossings.map crossingIsPos ++ [r1IsPos v] := by
    rw [hM'_cr, List.map_append, h_map_pos, List.map_cons, List.map_nil, h_newCr_pos]
  have h_numPos_eq : ∀ D : PlanarDiagram,
      numPosCrossings D = ((D.map crossingIsPos).filter id).length := by
    intro D
    unfold numPosCrossings
    have hfm := @List.filter_map Crossing Bool crossingIsPos id D
    have hlen := (congrArg List.length hfm).symm
    rw [List.length_map] at hlen
    exact hlen
  have h_numNeg_eq : ∀ D : PlanarDiagram,
      numNegCrossings D = ((D.map crossingIsPos).filter (fun b => !b)).length := by
    intro D
    unfold numNegCrossings
    have hfm := @List.filter_map Crossing Bool crossingIsPos (fun b => !b) D
    have hlen := (congrArg List.length hfm).symm
    rw [List.length_map] at hlen
    exact hlen
  have h_numPos :
      numPosCrossings M'.crossings = numPosCrossings M.crossings + (if r1IsPos v then 1 else 0) := by
    rw [h_numPos_eq M'.crossings, h_numPos_eq M.crossings, h_M'_map_pos, List.filter_append]
    cases r1IsPos v <;> simp
  have h_numNeg :
      numNegCrossings M'.crossings = numNegCrossings M.crossings + (if r1IsPos v then 0 else 1) := by
    rw [h_numNeg_eq M'.crossings, h_numNeg_eq M.crossings, h_M'_map_pos, List.filter_append]
    cases r1IsPos v <;> simp
  let crossingPortArc : Crossing → ℕ → ℕ := fun c j =>
    match j with
    | 0 => c.1
    | 1 => c.2.1
    | 2 => c.2.2.1
    | _ => c.2.2.2.1
  have h_arcs_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c cs ih =>
      simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  have h_arcs_getD : ∀ (D : PlanarDiagram) (p : ℕ), p < 4 * D.length →
      (diagramAllArcsFlat D).getD p 0 =
        crossingPortArc (D.getD (p / 4) (0, 0, 0, 0, true)) (p % 4) := by
    intro D
    induction D with
    | nil =>
      intro p hp
      simp at hp
    | cons c cs ih =>
      intro p hp
      have h_head : diagramAllArcsFlat (c :: cs) =
          [c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat cs := by
        simp [diagramAllArcsFlat]
      rw [h_head]
      by_cases hp4 : p < 4
      · rw [List.getD_append _ _ 0 p (by simpa using hp4)]
        have hdiv : p / 4 = 0 := by omega
        have hmod : p % 4 = p := by omega
        rw [hdiv, hmod]
        have h_c0 : (c :: cs).getD 0 (0, 0, 0, 0, true) = c := by
          simp [List.getD_eq_getElem?_getD]
        rw [h_c0]
        rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;> rfl
      · rw [List.getD_append_right _ _ 0 p (by simpa using Nat.not_lt.mp hp4)]
        have h_sub_len : [c.1, c.2.1, c.2.2.1, c.2.2.2.1].length = 4 := rfl
        rw [h_sub_len]
        have hp_cs : p - 4 < 4 * cs.length := by
          simp only [List.length_cons] at hp
          omega
        rw [ih (p - 4) hp_cs]
        have hdiv : p / 4 = (p - 4) / 4 + 1 := by omega
        have hmod : p % 4 = (p - 4) % 4 := by omega
        rw [hdiv, hmod]
        have h_getD_cons : ∀ (k : ℕ),
            (c :: cs).getD (k + 1) (0, 0, 0, 0, true) = cs.getD k (0, 0, 0, 0, true) := by
          intro k
          simp [List.getD_eq_getElem?_getD]
        rw [h_getD_cons]
  have h2n_mem : 2 * n ∈ Set.Icc 1 (2 * M.crossings.length) := ⟨by omega, le_rfl⟩
  obtain ⟨hpEnt_lt, hpEnt_arc, hpEnt_in⟩ := (hProps.2.2 M hM hn).1 (2 * n) h2n_mem
  change pEnt < 4 * n at hpEnt_lt
  change (diagramAllArcsFlat M.crossings).getD pEnt 0 = 2 * n at hpEnt_arc
  change refPortIn M.crossings pEnt = true at hpEnt_in
  obtain ⟨hpExit_lt, hpExit_ne, _, hpExit_arc_eq, h_sig_exit, h_uniq_ent⟩ :=
    (hProps.1 M.crossings hWF).1 pEnt hpEnt_lt
  change pExit < 4 * n at hpExit_lt
  change pExit ≠ pEnt at hpExit_ne
  change (diagramAllArcsFlat M.crossings).getD pExit 0 =
    (diagramAllArcsFlat M.crossings).getD pEnt 0 at hpExit_arc_eq
  change sigmaArcFlat M.crossings pExit = pEnt at h_sig_exit
  have hpExit_arc : (diagramAllArcsFlat M.crossings).getD pExit 0 = 2 * n := by
    rw [hpExit_arc_eq, hpEnt_arc]
  have hpExit_in : refPortIn M.crossings pExit = false := by
    have h := hRefAlt pEnt hpEnt_lt
    change refPortIn M.crossings pExit = !refPortIn M.crossings pEnt at h
    rw [hpEnt_in] at h
    exact h
  have h_arcs'_split :
      diagramAllArcsFlat M'.crossings =
        diagramAllArcsFlat baseCr ++ [newCr.1, newCr.2.1, newCr.2.2.1, newCr.2.2.2.1] := by
    rw [hM'_cr]
    simp [diagramAllArcsFlat, List.flatMap_append]
  have h_base_arcs_len : (diagramAllArcsFlat baseCr).length = 4 * n := by
    rw [h_arcs_len baseCr, hbase_len]
  have h_arc'_lt : ∀ p < 4 * n,
      (diagramAllArcsFlat M'.crossings).getD p 0 =
        if ((diagramAllArcsFlat M.crossings).getD p 0 == 2 * n) && refPortIn M.crossings p then
          2 * n + 2
        else
          (diagramAllArcsFlat M.crossings).getD p 0 := by
    intro p hp
    rw [h_arcs'_split, List.getD_append _ _ 0 p (by omega)]
    rw [h_arcs_getD baseCr p (by omega), h_arcs_getD M.crossings p hp]
    dsimp only [baseCr, replaceArcAtEntry]
    rw [h_range_map_getD_gen M.crossings.length _ (0, 0, 0, 0, true) (p / 4) (by omega)]
    rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with hj | hj | hj | hj
    · rw [hj]
      dsimp only [crossingPortArc]
      have h_in : refPortIn M.crossings (4 * (p / 4) + 0) = refPortIn M.crossings p :=
        congrArg (refPortIn M.crossings) (by omega)
      rw [h_in]; rfl
    · rw [hj]
      dsimp only [crossingPortArc]
      have h_in : refPortIn M.crossings (4 * (p / 4) + 1) = refPortIn M.crossings p :=
        congrArg (refPortIn M.crossings) (by omega)
      rw [h_in]; rfl
    · rw [hj]
      dsimp only [crossingPortArc]
      have h_in : refPortIn M.crossings (4 * (p / 4) + 2) = refPortIn M.crossings p :=
        congrArg (refPortIn M.crossings) (by omega)
      rw [h_in]; rfl
    · rw [hj]
      dsimp only [crossingPortArc]
      have h_in : refPortIn M.crossings (4 * (p / 4) + 3) = refPortIn M.crossings p :=
        congrArg (refPortIn M.crossings) (by omega)
      rw [h_in]; rfl
  have h_arc'_ent : (diagramAllArcsFlat M'.crossings).getD pEnt 0 = 2 * n + 2 := by
    rw [h_arc'_lt pEnt hpEnt_lt, hpEnt_arc, hpEnt_in]
    simp
  have h_arc'_exit : (diagramAllArcsFlat M'.crossings).getD pExit 0 = 2 * n := by
    rw [h_arc'_lt pExit hpExit_lt, hpExit_arc, hpExit_in]
    simp
  have h_arc'_other : ∀ p < 4 * n, p ≠ pEnt → p ≠ pExit →
      (diagramAllArcsFlat M'.crossings).getD p 0 =
        (diagramAllArcsFlat M.crossings).getD p 0 := by
    intro p hp hne_ent hne_exit
    rw [h_arc'_lt p hp]
    have hne_arc : (diagramAllArcsFlat M.crossings).getD p 0 ≠ 2 * n := by
      intro heq
      have h_iff := h_uniq_ent p hp hne_ent
      rw [hpEnt_arc] at h_iff
      exact hne_exit (h_iff.mp heq)
    have hbeq : ((diagramAllArcsFlat M.crossings).getD p 0 == 2 * n) = false :=
      beq_eq_false_iff_ne.mpr hne_arc
    rw [hbeq]
    simp
  have h_arc'_suf : ∀ j < 4,
      (diagramAllArcsFlat M'.crossings).getD (4 * n + j) 0 =
        [newCr.1, newCr.2.1, newCr.2.2.1, newCr.2.2.2.1].getD j 0 := by
    intro j hj
    rw [h_arcs'_split, List.getD_append_right _ _ 0 (4 * n + j) (by omega)]
    rw [h_base_arcs_len, show 4 * n + j - 4 * n = j by omega]
  have h_match' : ∀ x y : ℕ, x < 4 * (n + 1) → y < 4 * (n + 1) → y ≠ x →
      (diagramAllArcsFlat M'.crossings).getD y 0 =
        (diagramAllArcsFlat M'.crossings).getD x 0 →
      sigmaArcFlat M'.crossings x = y := by
    intro x y hx hy hyx heq
    have hx' : x < 4 * M'.crossings.length := by omega
    have hy' : y < 4 * M'.crossings.length := by omega
    obtain ⟨_, _, _, _, _, h_iff⟩ := (hProps.1 M'.crossings hWF').1 x hx'
    exact ((h_iff y hy' hyx).mp heq).symm
  have h_sig'_other : ∀ p < 4 * n, p ≠ pEnt → p ≠ pExit →
      sigmaArcFlat M'.crossings p = sigmaArcFlat M.crossings p := by
    intro p hp hne_ent hne_exit
    let q := sigmaArcFlat M.crossings p
    obtain ⟨hq_lt, hq_ne_p, _, hq_arc_eq, hq_inv, _⟩ := (hProps.1 M.crossings hWF).1 p hp
    change q < 4 * n at hq_lt
    change q ≠ p at hq_ne_p
    change (diagramAllArcsFlat M.crossings).getD q 0 =
      (diagramAllArcsFlat M.crossings).getD p 0 at hq_arc_eq
    change sigmaArcFlat M.crossings q = p at hq_inv
    have hq_ne_ent : q ≠ pEnt := by
      intro hqe
      apply hne_exit
      rw [← hq_inv, hqe]
    have hq_ne_exit : q ≠ pExit := by
      intro hqe
      apply hne_ent
      rw [← hq_inv, hqe, h_sig_exit]
    apply h_match' p q (by omega) (by omega) hq_ne_p
    rw [h_arc'_other q hq_lt hq_ne_ent hq_ne_exit, h_arc'_other p hp hne_ent hne_exit, hq_arc_eq]
  let lp := r1LoopPort v n
  let lp2 := r1LoopPort2 v n
  let epExit := r1ExtExitPort v n
  let epEnt := r1ExtEntPort v n
  have h_local_ports :
      lp < lp2 ∧
      4 * n ≤ lp ∧ lp < 4 * (n + 1) ∧
      4 * n ≤ lp2 ∧ lp2 < 4 * (n + 1) ∧
      4 * n ≤ epExit ∧ epExit < 4 * (n + 1) ∧
      4 * n ≤ epEnt ∧ epEnt < 4 * (n + 1) ∧
      List.Nodup [lp, lp2, epExit, epEnt] ∧
      (∀ p : ℕ, 4 * n ≤ p → p < 4 * (n + 1) →
        p = lp ∨ p = lp2 ∨ p = epExit ∨ p = epEnt) ∧
      (diagramAllArcsFlat M'.crossings).getD epExit 0 = 2 * n ∧
      (diagramAllArcsFlat M'.crossings).getD epEnt 0 = 2 * n + 2 ∧
      (diagramAllArcsFlat M'.crossings).getD lp 0 = 2 * n + 1 ∧
      (diagramAllArcsFlat M'.crossings).getD lp2 0 = 2 * n + 1 := by
    have hs0 : (diagramAllArcsFlat M'.crossings).getD (4 * n) 0 = newCr.1 := by
      simpa using h_arc'_suf 0 (by omega)
    have hs1 : (diagramAllArcsFlat M'.crossings).getD (4 * n + 1) 0 = newCr.2.1 :=
      h_arc'_suf 1 (by omega)
    have hs2 : (diagramAllArcsFlat M'.crossings).getD (4 * n + 2) 0 = newCr.2.2.1 :=
      h_arc'_suf 2 (by omega)
    have hs3 : (diagramAllArcsFlat M'.crossings).getD (4 * n + 3) 0 = newCr.2.2.2.1 :=
      h_arc'_suf 3 (by omega)
    cases v with
    | posLeft =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        newCr] at hs0 hs1 hs2 hs3 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by simp, ?_, hs0, hs1, hs2, hs3⟩
      intro p hp1 hp2; omega
    | posRight =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        newCr] at hs0 hs1 hs2 hs3 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by simp, ?_, hs3, hs2, hs0, hs1⟩
      intro p hp1 hp2; omega
    | negRight =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        newCr] at hs0 hs1 hs2 hs3 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by simp, ?_, hs0, hs3, hs1, hs2⟩
      intro p hp1 hp2; omega
    | negLeft =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        newCr] at hs0 hs1 hs2 hs3 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by simp, ?_, hs1, hs2, hs0, hs3⟩
      intro p hp1 hp2; omega
  rcases h_local_ports with
    ⟨hlp_lt_lp2, hlp_ge, hlp_lt, hlp2_ge, hlp2_lt, hepExit_ge, hepExit_lt,
      hepEnt_ge, hepEnt_lt, h_nodup4, h_exhaust,
      h_epExit_arc, h_epEnt_arc, h_lp_arc, h_lp2_arc⟩
  have h_sig'_pExit : sigmaArcFlat M'.crossings pExit = epExit :=
    h_match' pExit epExit (by omega) hepExit_lt (by omega) (by rw [h_epExit_arc, h_arc'_exit])
  have h_sig'_epExit : sigmaArcFlat M'.crossings epExit = pExit :=
    h_match' epExit pExit hepExit_lt (by omega) (by omega) (by rw [h_arc'_exit, h_epExit_arc])
  have h_sig'_pEnt : sigmaArcFlat M'.crossings pEnt = epEnt :=
    h_match' pEnt epEnt (by omega) hepEnt_lt (by omega) (by rw [h_epEnt_arc, h_arc'_ent])
  have h_sig'_epEnt : sigmaArcFlat M'.crossings epEnt = pEnt :=
    h_match' epEnt pEnt hepEnt_lt (by omega) (by omega) (by rw [h_arc'_ent, h_epEnt_arc])
  have h_sig'_lp : sigmaArcFlat M'.crossings lp = lp2 :=
    h_match' lp lp2 hlp_lt hlp2_lt (by omega) (by rw [h_lp2_arc, h_lp_arc])
  have h_sig'_lp2 : sigmaArcFlat M'.crossings lp2 = lp :=
    h_match' lp2 lp hlp2_lt hlp_lt (by omega) (by rw [h_lp_arc, h_lp2_arc])
  have h_res_n : ∀ (v₀ : List Bool) (b : Bool), v₀.length = n →
      sigmaResFlat (v₀ ++ [b]) (4 * n) = (if b then 4 * n + 3 else 4 * n + 1) ∧
      sigmaResFlat (v₀ ++ [b]) (4 * n + 1) = (if b then 4 * n + 2 else 4 * n) ∧
      sigmaResFlat (v₀ ++ [b]) (4 * n + 2) = (if b then 4 * n + 1 else 4 * n + 3) ∧
      sigmaResFlat (v₀ ++ [b]) (4 * n + 3) = (if b then 4 * n else 4 * n + 2) := by
    intro v₀ b hv₀
    have hbit : (v₀ ++ [b]).getD n false = b := by
      rw [List.getD_append_right v₀ [b] false n (by omega), hv₀, Nat.sub_self]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold sigmaResFlat
      dsimp only
      rw [show (4 * n) / 4 = n by omega, show (4 * n) % 4 = 0 by omega, hbit]
      cases b <;> rfl
    · unfold sigmaResFlat
      dsimp only
      rw [show (4 * n + 1) / 4 = n by omega, show (4 * n + 1) % 4 = 1 by omega, hbit]
      cases b <;> rfl
    · unfold sigmaResFlat
      dsimp only
      rw [show (4 * n + 2) / 4 = n by omega, show (4 * n + 2) % 4 = 2 by omega, hbit]
      cases b <;> rfl
    · unfold sigmaResFlat
      dsimp only
      rw [show (4 * n + 3) / 4 = n by omega, show (4 * n + 3) % 4 = 3 by omega, hbit]
      cases b <;> rfl
  have h_res_local : ∀ v₀ : List Bool, v₀.length = n →
      let v_lp := v₀ ++ [r1SurvBit v]
      let v_mg := v₀ ++ [!r1SurvBit v]
      (sigmaResFlat v_lp lp = lp2 ∧ sigmaResFlat v_lp lp2 = lp ∧
       sigmaResFlat v_lp epExit = epEnt ∧ sigmaResFlat v_lp epEnt = epExit) ∧
      ((sigmaResFlat v_mg lp = epExit ∧ sigmaResFlat v_mg lp2 = epEnt ∧
        sigmaResFlat v_mg epExit = lp ∧ sigmaResFlat v_mg epEnt = lp2) ∨
       (sigmaResFlat v_mg lp = epEnt ∧ sigmaResFlat v_mg lp2 = epExit ∧
        sigmaResFlat v_mg epEnt = lp ∧ sigmaResFlat v_mg epExit = lp2)) := by
    intro v₀ hv₀
    dsimp only
    rcases h_res_n v₀ (r1SurvBit v) hv₀ with ⟨hl0, hl1, hl2, hl3⟩
    rcases h_res_n v₀ (!r1SurvBit v) hv₀ with ⟨hm0, hm1, hm2, hm3⟩
    cases v with
    | posLeft =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3 ⊢
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3
      exact ⟨⟨hl2, hl3, hl0, hl1⟩, Or.inr ⟨hm2, hm3, hm1, hm0⟩⟩
    | posRight =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3 ⊢
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3
      exact ⟨⟨hl0, hl1, hl3, hl2⟩, Or.inl ⟨hm0, hm1, hm3, hm2⟩⟩
    | negRight =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3 ⊢
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3
      exact ⟨⟨hl1, hl2, hl0, hl3⟩, Or.inl ⟨hm1, hm2, hm0, hm3⟩⟩
    | negLeft =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3 ⊢
      simp only [Bool.not_true, Bool.not_false, ↓reduceIte] at hl0 hl1 hl2 hl3 hm0 hm1 hm2 hm3
      exact ⟨⟨hl0, hl3, hl1, hl2⟩, Or.inl ⟨hm0, hm3, hm1, hm2⟩⟩
  have h_suf_lookup : ∀ (fp₀ : List Bool) (b : Bool), fp₀.length = 4 * n →
      (fp₀ ++ r1Suf v b).length = 4 * (n + 1) ∧
      (fp₀ ++ r1Suf v b).getD lp false = r1SurvBit v ∧
      (fp₀ ++ r1Suf v b).getD lp2 false = r1SurvBit v ∧
      (fp₀ ++ r1Suf v b).getD epExit false = b ∧
      (fp₀ ++ r1Suf v b).getD epEnt false = b := by
    intro fp₀ b hfp₀
    have hg0 : (fp₀ ++ r1Suf v b).getD (4 * n) false = (r1Suf v b).getD 0 false := by
      rw [List.getD_append_right fp₀ (r1Suf v b) false (4 * n) (by omega), hfp₀, Nat.sub_self]
    have hg1 : (fp₀ ++ r1Suf v b).getD (4 * n + 1) false = (r1Suf v b).getD 1 false := by
      rw [List.getD_append_right fp₀ (r1Suf v b) false (4 * n + 1) (by omega), hfp₀]
      congr 1; omega
    have hg2 : (fp₀ ++ r1Suf v b).getD (4 * n + 2) false = (r1Suf v b).getD 2 false := by
      rw [List.getD_append_right fp₀ (r1Suf v b) false (4 * n + 2) (by omega), hfp₀]
      congr 1; omega
    have hg3 : (fp₀ ++ r1Suf v b).getD (4 * n + 3) false = (r1Suf v b).getD 3 false := by
      rw [List.getD_append_right fp₀ (r1Suf v b) false (4 * n + 3) (by omega), hfp₀]
      congr 1; omega
    cases v with
    | posLeft =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos, r1Suf] at hg0 hg1 hg2 hg3 ⊢
      exact ⟨by simp [List.length_append, hfp₀]; omega, hg2, hg3, hg0, hg1⟩
    | posRight =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos, r1Suf] at hg0 hg1 hg2 hg3 ⊢
      exact ⟨by simp [List.length_append, hfp₀]; omega, hg0, hg1, hg3, hg2⟩
    | negRight =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos, r1Suf] at hg0 hg1 hg2 hg3 ⊢
      exact ⟨by simp [List.length_append, hfp₀]; omega, hg1, hg2, hg0, hg3⟩
    | negLeft =>
      dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort,
        r1SurvBit, r1IsPos, r1Suf] at hg0 hg1 hg2 hg3 ⊢
      exact ⟨by simp [List.length_append, hfp₀]; omega, hg0, hg3, hg1, hg2⟩
  have hPort : R1PortPairingSpec M M' v :=
    ⟨hM'_len, hM'_nsc.symm, hM'_nf.symm, h_numPos, h_numNeg,
      hpEnt_lt, hpExit_lt, hpExit_ne, rfl, h_sig_exit,
      hlp_lt_lp2, hlp_ge, hlp_lt, hlp2_ge, hlp2_lt,
      hepExit_ge, hepExit_lt, hepEnt_ge, hepEnt_lt,
      h_nodup4, h_exhaust, h_sig'_other,
      h_sig'_pExit, h_sig'_epExit, h_sig'_pEnt, h_sig'_epEnt, h_sig'_lp, h_sig'_lp2,
      h_res_local, h_suf_lookup⟩
  have h_range_map_getD : ∀ (m : ℕ) (f : ℕ → Bool) (q : ℕ), q < m →
      ((List.range m).map f).getD q false = f q := by
    intro m f q hq
    have hlen : ((List.range m).map f).length = m := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have hPermOri : ∀ (rootPos : Bool) (σ : List Bool),
      (∀ p < 4 * M.crossings.length,
        portRightCol M' (permissibleOri M' rootPos σ) p =
          portRightCol M (permissibleOri M rootPos σ) p) ∧
      (∀ u < M.numFree,
        freeRightCol M' (permissibleOri M' rootPos σ) u =
          freeRightCol M (permissibleOri M rootPos σ) u) := by
    intro rootPos σ
    refine ⟨?_, ?_⟩
    · intro p hp
      have hrM : p / 4 < M.crossings.length := by omega
      have hrBase : p / 4 < baseCr.length := by omega
      have hrM' : p / 4 < M'.crossings.length := by omega
      have h_cr_elem : M'.crossings[p / 4]'hrM' = baseCr[p / 4]'hrBase := by
        have h1 : M'.crossings.getD (p / 4) (0, 0, 0, 0, true) = M'.crossings[p / 4]'hrM' := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrM']; rfl
        have h2 : baseCr.getD (p / 4) (0, 0, 0, 0, true) = baseCr[p / 4]'hrBase := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrBase]; rfl
        rw [← h1, ← h2, hM'_cr, List.getD_append _ _ _ _ hrBase]
      have h_ref_eq : refPortIn M'.crossings p = refPortIn M.crossings p := by
        unfold refPortIn
        dsimp only
        simp only [hrM', hrM, ↓reduceDIte, h_cr_elem, h_sign_r (p / 4) hrBase hrM]
      have h_psc_eq : M'.portSurfComp.getD p 0 = M.portSurfComp.getD p 0 := by
        rw [hM'_psc, List.getD_append _ _ 0 p (by omega)]
      have h_ori1_eq :
          (permissibleOri M' rootPos σ).1.getD p false =
            (permissibleOri M rootPos σ).1.getD p false := by
        unfold permissibleOri
        dsimp only
        rw [h_range_map_getD (4 * M'.crossings.length) _ p (by omega),
          h_range_map_getD (4 * M.crossings.length) _ p hp, h_ref_eq, h_psc_eq]
      have h_cb_p : M'.cornerColor.getD p false = M.cornerColor.getD p false := by
        rw [hM'_cb, List.getD_append _ _ false p (by omega)]
      have h_cb_prev :
          M'.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false =
            M.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false := by
        rw [hM'_cb, List.getD_append _ _ false _ (by omega)]
      unfold portRightCol
      rw [h_ori1_eq, h_cb_p, h_cb_prev]
    · intro u _hu
      have h_ori2_eq : (permissibleOri M' rootPos σ).2 = (permissibleOri M rootPos σ).2 := by
        unfold permissibleOri
        dsimp only
        rw [hM'_nf, hM'_fsc]
      unfold freeRightCol
      rw [h_ori2_eq, hM'_frc]
  have h_beq_cancel : ∀ b₁ b₂ c : Bool, (b₁ == c) = (b₂ == c) → b₁ = b₂ := by
    intro b₁ b₂ c
    cases b₁ <;> cases b₂ <;> cases c <;> simp
  have h_portRight_xnor : ∀ (o : List Bool × List Bool) (q : ℕ), q < 4 * (n + 1) →
      portRightCol M' o q = (o.1.getD q false == M'.cornerColor.getD q false) := by
    intro o q hq
    have hr : q / 4 < n + 1 := by omega
    have hj' : (q % 4 + 3) % 4 < 4 := by omega
    have h_step := hCB1' (q / 4) hr ((q % 4 + 3) % 4) hj'
    have h_idx : 4 * (q / 4) + ((q % 4 + 3) % 4 + 1) % 4 = q := by omega
    rw [h_idx] at h_step
    have h_prev_col :
        M'.cornerColor.getD (4 * (q / 4) + (q % 4 + 3) % 4) false =
          !M'.cornerColor.getD q false := by
      rw [h_step, Bool.not_not]
    unfold portRightCol
    rw [h_prev_col]
    cases o.1.getD q false <;> cases M'.cornerColor.getD q false <;> rfl
  have hOriUniq : ∀ o₁ o₂ : List Bool × List Bool,
      IsValidLinkOri M' o₁ → IsValidLinkOri M' o₂ →
      (∀ p < 4 * M.crossings.length, portRightCol M' o₁ p = portRightCol M' o₂ p) →
      (∀ u < M'.numFree, freeRightCol M' o₁ u = freeRightCol M' o₂ u) →
      o₁ = o₂ := by
    intro o₁ o₂ ho₁ ho₂ hP hF
    dsimp only [IsValidLinkOri] at ho₁ ho₂
    rw [hM'_len] at ho₁ ho₂
    rcases ho₁ with ⟨ho₁_len1, ho₁_len2, ho₁_arc, ho₁_opp⟩
    rcases ho₂ with ⟨ho₂_len1, ho₂_len2, ho₂_arc, ho₂_opp⟩
    have h_o1_lt : ∀ p < 4 * n, o₁.1.getD p false = o₂.1.getD p false := by
      intro p hp
      have hp' : p < 4 * (n + 1) := by omega
      have hp_col := hP p hp
      rw [h_portRight_xnor o₁ p hp', h_portRight_xnor o₂ p hp'] at hp_col
      exact h_beq_cancel _ _ _ hp_col
    have h_epExit_eq : o₁.1.getD epExit false = o₂.1.getD epExit false := by
      have h1 := ho₁_arc pExit (by omega)
      have h2 := ho₂_arc pExit (by omega)
      rw [h_sig'_pExit] at h1 h2
      rw [h1, h2, h_o1_lt pExit hpExit_lt]
    have h_epEnt_eq : o₁.1.getD epEnt false = o₂.1.getD epEnt false := by
      have h1 := ho₁_arc pEnt (by omega)
      have h2 := ho₂_arc pEnt (by omega)
      rw [h_sig'_pEnt] at h1 h2
      rw [h1, h2, h_o1_lt pEnt hpEnt_lt]
    have h_lp_lp2_eq :
        o₁.1.getD lp false = o₂.1.getD lp false ∧
        o₁.1.getD lp2 false = o₂.1.getD lp2 false := by
      have hop1_0 : o₁.1.getD (4 * n + 2) false = !o₁.1.getD (4 * n) false := by
        have h := ho₁_opp n (by omega) 0 (by omega)
        rw [show 4 * n + (0 + 2) % 4 = 4 * n + 2 by omega, show 4 * n + 0 = 4 * n by omega] at h
        exact h
      have hop2_0 : o₂.1.getD (4 * n + 2) false = !o₂.1.getD (4 * n) false := by
        have h := ho₂_opp n (by omega) 0 (by omega)
        rw [show 4 * n + (0 + 2) % 4 = 4 * n + 2 by omega, show 4 * n + 0 = 4 * n by omega] at h
        exact h
      have hop1_1 : o₁.1.getD (4 * n + 3) false = !o₁.1.getD (4 * n + 1) false := by
        have h := ho₁_opp n (by omega) 1 (by omega)
        rw [show 4 * n + (1 + 2) % 4 = 4 * n + 3 by omega] at h
        exact h
      have hop2_1 : o₂.1.getD (4 * n + 3) false = !o₂.1.getD (4 * n + 1) false := by
        have h := ho₂_opp n (by omega) 1 (by omega)
        rw [show 4 * n + (1 + 2) % 4 = 4 * n + 3 by omega] at h
        exact h
      have hop1_2 : o₁.1.getD (4 * n) false = !o₁.1.getD (4 * n + 2) false := by
        have h := ho₁_opp n (by omega) 2 (by omega)
        rw [show 4 * n + (2 + 2) % 4 = 4 * n by omega] at h
        exact h
      have hop2_2 : o₂.1.getD (4 * n) false = !o₂.1.getD (4 * n + 2) false := by
        have h := ho₂_opp n (by omega) 2 (by omega)
        rw [show 4 * n + (2 + 2) % 4 = 4 * n by omega] at h
        exact h
      have hop1_3 : o₁.1.getD (4 * n + 1) false = !o₁.1.getD (4 * n + 3) false := by
        have h := ho₁_opp n (by omega) 3 (by omega)
        rw [show 4 * n + (3 + 2) % 4 = 4 * n + 1 by omega] at h
        exact h
      have hop2_3 : o₂.1.getD (4 * n + 1) false = !o₂.1.getD (4 * n + 3) false := by
        have h := ho₂_opp n (by omega) 3 (by omega)
        rw [show 4 * n + (3 + 2) % 4 = 4 * n + 1 by omega] at h
        exact h
      cases v with
      | posLeft =>
        dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2,
          r1ExtExitPort, r1ExtEntPort] at h_epExit_eq h_epEnt_eq ⊢
        exact ⟨by rw [hop1_0, hop2_0, h_epExit_eq], by rw [hop1_1, hop2_1, h_epEnt_eq]⟩
      | posRight =>
        dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2,
          r1ExtExitPort, r1ExtEntPort] at h_epExit_eq h_epEnt_eq ⊢
        exact ⟨by rw [hop1_2, hop2_2, h_epEnt_eq], by rw [hop1_3, hop2_3, h_epExit_eq]⟩
      | negRight =>
        dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2,
          r1ExtExitPort, r1ExtEntPort] at h_epExit_eq h_epEnt_eq ⊢
        exact ⟨by rw [hop1_3, hop2_3, h_epEnt_eq], by rw [hop1_0, hop2_0, h_epExit_eq]⟩
      | negLeft =>
        dsimp only [lp, lp2, epExit, epEnt, r1LoopPort, r1LoopPort2,
          r1ExtExitPort, r1ExtEntPort] at h_epExit_eq h_epEnt_eq ⊢
        exact ⟨by rw [hop1_2, hop2_2, h_epEnt_eq], by rw [hop1_1, hop2_1, h_epExit_eq]⟩
    have ho_fst : o₁.1 = o₂.1 := by
      apply List.ext_getElem (by omega)
      intro q hq1 hq2
      have h_g1 : o₁.1[q]'hq1 = o₁.1.getD q false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq1]; rfl
      have h_g2 : o₂.1[q]'hq2 = o₂.1.getD q false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq2]; rfl
      rw [h_g1, h_g2]
      by_cases hq_lt : q < 4 * n
      · exact h_o1_lt q hq_lt
      · rcases h_exhaust q (by omega) (by omega) with rfl | rfl | rfl | rfl
        · exact h_lp_lp2_eq.1
        · exact h_lp_lp2_eq.2
        · exact h_epExit_eq
        · exact h_epEnt_eq
    have ho_snd : o₁.2 = o₂.2 := by
      apply List.ext_getElem (by omega)
      intro u hu1 hu2
      have h_g1 : o₁.2[u]'hu1 = o₁.2.getD u false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu1]; rfl
      have h_g2 : o₂.2[u]'hu2 = o₂.2.getD u false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu2]; rfl
      rw [h_g1, h_g2]
      have hu_lt : u < M'.numFree := by omega
      have hfu := hF u hu_lt
      unfold freeRightCol at hfu
      exact h_beq_cancel _ _ _ hfu
    exact Prod.ext ho_fst ho_snd
  exact ⟨hPort, hPermOri, hOriUniq⟩


theorem r1_circles_gens_and_state_transfer (M M' : CheckerboardLink) (v : R1Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hProps : DiagramCircleAndStateProps)
    (hPort : R1PortPairingSpec M M' v) :
    R1CircleAndGenSpec M M' v ∧
    (∀ (v' : List Bool) (cPort' : ℕ → Bool) (cFree' : ℕ → Bool),
      (∀ p < 4 * M'.crossings.length,
        cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
        cPort' (sigmaResFlat v' p) = cPort' p) →
      (∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true → (r1BijGen M v g).1 ≠ v') ∨
      (∃ (v₀ : List Bool) (cPort₀ : ℕ → Bool) (ε : ℚ),
        (∀ p < 4 * M.crossings.length,
          cPort₀ (sigmaArcFlat M.crossings p) = cPort₀ p ∧
          cPort₀ (sigmaResFlat v₀ p) = cPort₀ p) ∧
        (∀ p < 4 * M.crossings.length, cPort₀ p = cPort' p) ∧
        ∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true →
          leeStateVec M' v' cPort' cFree' (r1BijGen M v g) =
            ε * leeStateVec M v₀ cPort₀ cFree' g)) ∧
    (∀ o₂ : List Bool × List Bool, IsValidLinkOri M o₂ →
      ∃ (v' : List Bool) (cPort' : ℕ → Bool),
        (∀ p < 4 * M'.crossings.length,
          cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
          cPort' (sigmaResFlat v' p) = cPort' p) ∧
        (∀ p < 4 * M.crossings.length, cPort' p = portRightCol M o₂ p) ∧
        ∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true →
          leeStateVec M' v' cPort' (freeRightCol M o₂) (r1BijGen M v g) =
            canonicalCocycle M o₂ g) :=
by
  dsimp only [R1PortPairingSpec, R1CircleAndGenSpec] at hPort ⊢
  set n := M.crossings.length with hn_def
  set pEnt := entryPortOfArc M.crossings (2 * n) with hpEnt_def
  set pExit := sigmaArcFlat M.crossings pEnt with hpExit_def
  set lp := r1LoopPort v n with hlp_def
  set lp2 := r1LoopPort2 v n with hlp2_def
  set epExit := r1ExtExitPort v n with hepExit_def
  set epEnt := r1ExtEntPort v n with hepEnt_def
  set surv := r1SurvBit v with hsurv_def
  rcases hPort with ⟨hLenM', _hNumSec, hNumFree, _hPosCr, _hNegCr,
    hpEnt, hpExit, _hpExitNe, _hArcM_ent_triv, hArcM_exit,
    hlp_lt_lp2, hlp_ge, hlp_lt, hlp2_ge, hlp2_lt,
    hepExit_ge, hepExit_lt, hepEnt_ge, hepEnt_lt,
    hNodup, hExh, hArcEq,
    hArc_pExit, hArc_epExit, hArc_pEnt, hArc_epEnt,
    hArc_lp, hArc_lp2, hResPair, hSuf⟩
  have hArcM_ent : sigmaArcFlat M.crossings pEnt = pExit := hpExit_def.symm
  have hWFM : IsWellFormedDiagram M.crossings := by
    rcases hM.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf
  have hn' : 1 ≤ M'.crossings.length := by omega
  have hWFM' : IsWellFormedDiagram M'.crossings := by
    rcases hM'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf
  have h4M' : 4 * M'.crossings.length = 4 * (n + 1) := by omega
  have hArcM_lt : ∀ p < 4 * n, sigmaArcFlat M.crossings p < 4 * n :=
    fun p hp => ((hProps.1 M.crossings hWFM).1 p hp).1
  have hReflM : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
      sameCircleFlat M.crossings w p p = true :=
    fun w p hp => ((hProps.1 M.crossings hWFM).2 w p hp).1
  have hStepArcM : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
      sameCircleFlat M.crossings w p (sigmaArcFlat M.crossings p) = true :=
    fun w p hp => ((hProps.1 M.crossings hWFM).2 w p hp).2.1
  have hStepResM : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
      sameCircleFlat M.crossings w p (sigmaResFlat w p) = true :=
    fun w p hp => ((hProps.1 M.crossings hWFM).2 w p hp).2.2.1
  have hTransM : ∀ (w : List Bool) (p : ℕ), p < 4 * n → ∀ {q r : ℕ},
      sameCircleFlat M.crossings w p q = true →
      sameCircleFlat M.crossings w q r = true →
      sameCircleFlat M.crossings w p r = true :=
    fun w p hp _ _ h1 h2 => ((hProps.1 M.crossings hWFM).2 w p hp).2.2.2.2.1 _ _ h1 h2
  have hIndM : ∀ (w : List Bool) (p : ℕ), p < 4 * n → ∀ (P : ℕ → Prop),
      P p →
      (∀ x < 4 * n, P x → P (sigmaArcFlat M.crossings x) ∧ P (sigmaResFlat w x)) →
      ∀ q : ℕ, sameCircleFlat M.crossings w p q = true → P q :=
    fun w p hp P h0 hstep q hq => ((hProps.1 M.crossings hWFM).2 w p hp).2.2.2.2.2 P h0 hstep q hq
  have hReflM' : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 1) →
      sameCircleFlat M'.crossings w p p = true :=
    fun w p hp => ((hProps.1 M'.crossings hWFM').2 w p (by omega)).1
  have hStepArcM' : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 1) →
      sameCircleFlat M'.crossings w p (sigmaArcFlat M'.crossings p) = true :=
    fun w p hp => ((hProps.1 M'.crossings hWFM').2 w p (by omega)).2.1
  have hStepResM' : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 1) →
      sameCircleFlat M'.crossings w p (sigmaResFlat w p) = true :=
    fun w p hp => ((hProps.1 M'.crossings hWFM').2 w p (by omega)).2.2.1
  have hSymmM' : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 1) → ∀ (q : ℕ),
      sameCircleFlat M'.crossings w p q = true →
      sameCircleFlat M'.crossings w q p = true :=
    fun w p hp q hq => (((hProps.1 M'.crossings hWFM').2 w p (by omega)).2.2.2.1 q hq).2
  have hTransM' : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 1) → ∀ {q r : ℕ},
      sameCircleFlat M'.crossings w p q = true →
      sameCircleFlat M'.crossings w q r = true →
      sameCircleFlat M'.crossings w p r = true :=
    fun w p hp _ _ h1 h2 => ((hProps.1 M'.crossings hWFM').2 w p (by omega)).2.2.2.2.1 _ _ h1 h2
  have hIndM' : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 1) → ∀ (P : ℕ → Prop),
      P p →
      (∀ x < 4 * (n + 1), P x → P (sigmaArcFlat M'.crossings x) ∧ P (sigmaResFlat w x)) →
      ∀ q : ℕ, sameCircleFlat M'.crossings w p q = true → P q := by
    intro w p hp P h0 hstep q hq
    exact ((hProps.1 M'.crossings hWFM').2 w p (by omega)).2.2.2.2.2 P h0
      (fun x hx hxP => hstep x (by omega) hxP) q hq

  
  have hResBounds : ∀ (w : List Bool) (x : ℕ),
      4 * (x / 4) ≤ sigmaResFlat w x ∧ sigmaResFlat w x < 4 * (x / 4) + 4 := by
    intro w x
    dsimp only [sigmaResFlat]
    have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> rw [h] <;> split_ifs <;>
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by decide) _⟩
  have hResLt4n : ∀ (w : List Bool) (x : ℕ), x < 4 * n → sigmaResFlat w x < 4 * n := by
    intro w x hx; have := hResBounds w x; omega
  have hResGe4n : ∀ (w : List Bool) (x : ℕ), 4 * n ≤ x → 4 * n ≤ sigmaResFlat w x := by
    intro w x hx; have := hResBounds w x; omega
  have hResLoc : ∀ (w : List Bool) (x : ℕ), 4 * n ≤ x → x < 4 * (n + 1) →
      4 * n ≤ sigmaResFlat w x ∧ sigmaResFlat w x < 4 * (n + 1) := by
    intro w x hx1 hx2; have := hResBounds w x; omega
  have hResAppend : ∀ (v₀ suf : List Bool) (x : ℕ),
      v₀.length = n → x < 4 * n → sigmaResFlat (v₀ ++ suf) x = sigmaResFlat v₀ x := by
    intro v₀ suf x hv₀ hx
    dsimp only [sigmaResFlat]
    have hr : x / 4 < v₀.length := by omega
    rw [List.getD_append v₀ suf false (x / 4) hr]

  
  have hExtCircEq : ∀ (v₀ : List Bool) (b : Bool),
      v₀.length = n →
      sameCircleFlat M'.crossings (v₀ ++ [b]) epEnt pExit = true →
      ∀ p < 4 * n, ∀ q < 4 * n,
        sameCircleFlat M'.crossings (v₀ ++ [b]) p q = sameCircleFlat M.crossings v₀ p q := by
    intro v₀ b hv₀ hepEnt_pExit p hp q hq
    have hEntExitM : sameCircleFlat M.crossings v₀ pEnt pExit = true := by
      have h1 := hStepArcM v₀ pEnt hpEnt
      rwa [hArcM_ent] at h1
    have hExitEntM : sameCircleFlat M.crossings v₀ pExit pEnt = true := by
      have h1 := hStepArcM v₀ pExit hpExit
      rwa [hArcM_exit] at h1
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hpq'
      let proj : ℕ → ℕ := fun x => if x < 4 * n then x else pExit
      have hP_q : sameCircleFlat M.crossings v₀ p (proj q) = true := by
        apply hIndM' (v₀ ++ [b]) p (by omega)
          (fun x => sameCircleFlat M.crossings v₀ p (proj x) = true)
        · dsimp only [proj]; rw [if_pos hp]; exact hReflM v₀ p hp
        · intro x hx' hxP
          by_cases hx : x < 4 * n
          · have hxP' : sameCircleFlat M.crossings v₀ p x = true := by
              dsimp only [proj] at hxP; rwa [if_pos hx] at hxP
            refine ⟨?_, ?_⟩
            · by_cases hxEnt : x = pEnt
              · subst hxEnt
                rw [hArc_pEnt]
                dsimp only [proj]
                rw [if_neg (by omega)]
                exact hTransM v₀ p hp hxP' hEntExitM
              · by_cases hxExit : x = pExit
                · subst hxExit
                  rw [hArc_pExit]
                  dsimp only [proj]
                  rw [if_neg (by omega)]
                  exact hxP'
                · rw [hArcEq x hx hxEnt hxExit]
                  dsimp only [proj]
                  rw [if_pos (hArcM_lt x hx)]
                  exact hTransM v₀ p hp hxP' (hStepArcM v₀ x hx)
            · rw [hResAppend v₀ [b] x hv₀ hx]
              dsimp only [proj]
              rw [if_pos (hResLt4n v₀ x hx)]
              exact hTransM v₀ p hp hxP' (hStepResM v₀ x hx)
          · have hxP' : sameCircleFlat M.crossings v₀ p pExit = true := by
              dsimp only [proj] at hxP; rwa [if_neg hx] at hxP
            refine ⟨?_, ?_⟩
            · rcases hExh x (by omega) hx' with rfl | rfl | rfl | rfl
              · rw [hArc_lp]; dsimp only [proj]; rw [if_neg (by omega)]; exact hxP'
              · rw [hArc_lp2]; dsimp only [proj]; rw [if_neg (by omega)]; exact hxP'
              · rw [hArc_epExit]; dsimp only [proj]; rw [if_pos hpExit]; exact hxP'
              · rw [hArc_epEnt]; dsimp only [proj]; rw [if_pos hpEnt]
                exact hTransM v₀ p hp hxP' hExitEntM
            · have hge := hResGe4n (v₀ ++ [b]) x (by omega)
              dsimp only [proj]
              rw [if_neg (by omega)]
              exact hxP'
        · exact hpq'
      dsimp only [proj] at hP_q
      rwa [if_pos hq] at hP_q
    · intro hpq
      have hEntExitM' : sameCircleFlat M'.crossings (v₀ ++ [b]) pEnt pExit = true := by
        have h1 := hStepArcM' (v₀ ++ [b]) pEnt (by omega)
        rw [hArc_pEnt] at h1
        exact hTransM' (v₀ ++ [b]) pEnt (by omega) h1 hepEnt_pExit
      have hExitEntM' : sameCircleFlat M'.crossings (v₀ ++ [b]) pExit pEnt = true :=
        hSymmM' (v₀ ++ [b]) pEnt (by omega) pExit hEntExitM'
      apply hIndM v₀ p hp (fun x => sameCircleFlat M'.crossings (v₀ ++ [b]) p x = true)
      · exact hReflM' (v₀ ++ [b]) p (by omega)
      · intro x hx hxP
        refine ⟨?_, ?_⟩
        · by_cases hxEnt : x = pEnt
          · subst hxEnt
            rw [hArcM_ent]
            exact hTransM' (v₀ ++ [b]) p (by omega) hxP hEntExitM'
          · by_cases hxExit : x = pExit
            · subst hxExit
              rw [hArcM_exit]
              exact hTransM' (v₀ ++ [b]) p (by omega) hxP hExitEntM'
            · rw [← hArcEq x hx hxEnt hxExit]
              exact hTransM' (v₀ ++ [b]) p (by omega) hxP (hStepArcM' (v₀ ++ [b]) x (by omega))
        · rw [← hResAppend v₀ [b] x hv₀ hx]
          exact hTransM' (v₀ ++ [b]) p (by omega) hxP (hStepResM' (v₀ ++ [b]) x (by omega))
      · exact hpq

  
  have hPortRestrict : ∀ (v₀ : List Bool) (b : Bool) (κ : ℕ → Bool),
      v₀.length = n →
      (∀ p < 4 * (n + 1),
        κ (sigmaArcFlat M'.crossings p) = κ p ∧ κ (sigmaResFlat (v₀ ++ [b]) p) = κ p) →
      κ pEnt = κ pExit →
      ∀ p < 4 * n, κ (sigmaArcFlat M.crossings p) = κ p ∧ κ (sigmaResFlat v₀ p) = κ p := by
    intro v₀ b κ hv₀ hInv' hEntExit p hp
    refine ⟨?_, ?_⟩
    · by_cases hp1 : p = pEnt
      · subst hp1; rw [hArcM_ent, hEntExit]
      · by_cases hp2 : p = pExit
        · subst hp2; rw [hArcM_exit, hEntExit]
        · rw [← hArcEq p hp hp1 hp2]
          exact (hInv' p (by omega)).1
    · rw [← hResAppend v₀ [b] p hv₀ hp]
      exact (hInv' p (by omega)).2

  have hPortExtendLp : ∀ (v₀ : List Bool) (κ : ℕ → Bool),
      v₀.length = n →
      (∀ p < 4 * n, κ (sigmaArcFlat M.crossings p) = κ p ∧ κ (sigmaResFlat v₀ p) = κ p) →
      κ lp = κ lp2 →
      κ epExit = κ pExit →
      κ epEnt = κ pExit →
      ∀ p < 4 * (n + 1),
        κ (sigmaArcFlat M'.crossings p) = κ p ∧ κ (sigmaResFlat (v₀ ++ [surv]) p) = κ p := by
    intro v₀ κ hv₀ hInvM hklp hkepExit hkepEnt p hp
    obtain ⟨⟨hRes_lp, hRes_lp2, hRes_epExit, hRes_epEnt⟩, _⟩ := hResPair v₀ hv₀
    have hkExitEnt : κ pExit = κ pEnt := by
      have h := (hInvM pEnt hpEnt).1
      rwa [hArcM_ent] at h
    by_cases hp4n : p < 4 * n
    · refine ⟨?_, ?_⟩
      · by_cases hp1 : p = pEnt
        · subst hp1; rw [hArc_pEnt, hkepEnt, hkExitEnt]
        · by_cases hp2 : p = pExit
          · subst hp2; rw [hArc_pExit, hkepExit]
          · rw [hArcEq p hp4n hp1 hp2]; exact (hInvM p hp4n).1
      · rw [hResAppend v₀ [surv] p hv₀ hp4n]; exact (hInvM p hp4n).2
    · rcases hExh p (by omega) hp with rfl | rfl | rfl | rfl
      · rw [hArc_lp, hRes_lp]; exact ⟨hklp.symm, hklp.symm⟩
      · rw [hArc_lp2, hRes_lp2]; exact ⟨hklp, hklp⟩
      · rw [hArc_epExit, hRes_epExit]; exact ⟨hkepExit.symm, hkepEnt.trans hkepExit.symm⟩
      · rw [hArc_epEnt, hRes_epEnt]
        exact ⟨hkExitEnt.symm.trans hkepEnt.symm, hkepExit.trans hkepEnt.symm⟩

  have hPortExtendMg : ∀ (v₀ : List Bool) (κ : ℕ → Bool),
      v₀.length = n →
      (∀ p < 4 * n, κ (sigmaArcFlat M.crossings p) = κ p ∧ κ (sigmaResFlat v₀ p) = κ p) →
      (∀ j < 4, κ (4 * n + j) = κ pExit) →
      ∀ p < 4 * (n + 1),
        κ (sigmaArcFlat M'.crossings p) = κ p ∧ κ (sigmaResFlat (v₀ ++ [!surv]) p) = κ p := by
    intro v₀ κ hv₀ hInvM hkLoc p hp
    have hkExitEnt : κ pExit = κ pEnt := by
      have h := (hInvM pEnt hpEnt).1
      rwa [hArcM_ent] at h
    have hkGe : ∀ q : ℕ, 4 * n ≤ q → q < 4 * (n + 1) → κ q = κ pExit := by
      intro q hq1 hq2
      have hq_eq : q = 4 * n + (q - 4 * n) := by omega
      rw [hq_eq]
      exact hkLoc (q - 4 * n) (by omega)
    by_cases hp4n : p < 4 * n
    · refine ⟨?_, ?_⟩
      · by_cases hp1 : p = pEnt
        · subst hp1; rw [hArc_pEnt, hkGe epEnt hepEnt_ge hepEnt_lt, hkExitEnt]
        · by_cases hp2 : p = pExit
          · subst hp2; rw [hArc_pExit, hkGe epExit hepExit_ge hepExit_lt]
          · rw [hArcEq p hp4n hp1 hp2]; exact (hInvM p hp4n).1
      · rw [hResAppend v₀ [!surv] p hv₀ hp4n]; exact (hInvM p hp4n).2
    · have hp_ge : 4 * n ≤ p := by omega
      have hkp : κ p = κ pExit := hkGe p hp_ge hp
      refine ⟨?_, ?_⟩
      · rcases hExh p hp_ge hp with rfl | rfl | rfl | rfl
        · rw [hArc_lp, hkGe lp2 hlp2_ge hlp2_lt, hkp]
        · rw [hArc_lp2, hkGe lp hlp_ge hlp_lt, hkp]
        · rw [hArc_epExit, hkp]
        · rw [hArc_epEnt, ← hkExitEnt, hkp]
      · obtain ⟨hr1, hr2⟩ := hResLoc (v₀ ++ [!surv]) p hp_ge hp
        rw [hkGe _ hr1 hr2, hkp]

  
  have hValidIff : ∀ (D : PlanarDiagram) (w f : List Bool),
      isValidLeeGen D (w, f) = true ↔
        w.length = D.length ∧
        f.length = 4 * D.length ∧
        ∀ p < 4 * D.length,
          f.getD (sigmaArcFlat D p) false = f.getD p false ∧
          f.getD (sigmaResFlat w p) false = f.getD p false := by
    intro D w f
    simp only [isValidLeeGen, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    tauto

  have hTakeGetD : ∀ (fp' : List Bool) (x : ℕ),
      x < 4 * n → (fp'.take (4 * n)).getD x false = fp'.getD x false := by
    intro fp' x hx
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hx]

  
  have hCircSpec : ∀ v₀ : List Bool, v₀.length = n →
      let v_lp := v₀ ++ [surv]
      let v_mg := v₀ ++ [!surv]
      (∀ q : ℕ, sameCircleFlat M'.crossings v_lp lp q = true ↔ (q = lp ∨ q = lp2)) ∧
      sameCircleFlat M'.crossings v_lp epExit pExit = true ∧
      sameCircleFlat M'.crossings v_lp epEnt pExit = true ∧
      (∀ p < 4 * n, ∀ q < 4 * n,
        sameCircleFlat M'.crossings v_lp p q = sameCircleFlat M.crossings v₀ p q) ∧
      circleRepsFlat M'.crossings v_lp = circleRepsFlat M.crossings v₀ ++ [lp] ∧
      (∀ j < 4, sameCircleFlat M'.crossings v_mg (4 * n + j) pExit = true) ∧
      (∀ p < 4 * n, ∀ q < 4 * n,
        sameCircleFlat M'.crossings v_mg p q = sameCircleFlat M.crossings v₀ p q) ∧
      circleRepsFlat M'.crossings v_mg = circleRepsFlat M.crossings v₀ ∧
      sameCircleFlat M'.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = !r1IsPos v ∧
      (∀ fp' : List Bool,
        isValidLeeGen M'.crossings (v_lp, fp') = true ↔
          isValidLeeGen M.crossings (v₀, fp'.take (4 * n)) = true ∧
          fp'.length = 4 * (n + 1) ∧
          fp'.getD lp false = fp'.getD lp2 false ∧
          fp'.getD epExit false = fp'.getD pExit false ∧
          fp'.getD epEnt false = fp'.getD pExit false) ∧
      (∀ fp' : List Bool,
        isValidLeeGen M'.crossings (v_mg, fp') = true ↔
          isValidLeeGen M.crossings (v₀, fp'.take (4 * n)) = true ∧
          fp'.length = 4 * (n + 1) ∧
          (∀ j < 4, fp'.getD (4 * n + j) false = fp'.getD pExit false)) := by
    intro v₀ hv₀
    dsimp only
    set v_lp := v₀ ++ [surv]
    set v_mg := v₀ ++ [!surv]
    obtain ⟨⟨hRes_lp, hRes_lp2, hRes_epExit, hRes_epEnt⟩, hResMg⟩ := hResPair v₀ hv₀
    
    have hIso : ∀ q : ℕ, sameCircleFlat M'.crossings v_lp lp q = true ↔ (q = lp ∨ q = lp2) := by
      intro q
      constructor
      · intro hq
        apply hIndM' v_lp lp hlp_lt (fun x => x = lp ∨ x = lp2) (Or.inl rfl) _ q hq
        intro x _ hx
        rcases hx with rfl | rfl
        · rw [hArc_lp, hRes_lp]; exact ⟨Or.inr rfl, Or.inr rfl⟩
        · rw [hArc_lp2, hRes_lp2]; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · rintro (rfl | rfl)
        · exact hReflM' v_lp lp hlp_lt
        · have h := hStepArcM' v_lp lp hlp_lt
          rwa [hArc_lp] at h
    
    have hepExit_lp : sameCircleFlat M'.crossings v_lp epExit pExit = true := by
      have h := hStepArcM' v_lp epExit hepExit_lt
      rwa [hArc_epExit] at h
    have hepEnt_lp : sameCircleFlat M'.crossings v_lp epEnt pExit = true := by
      have h := hStepResM' v_lp epEnt hepEnt_lt
      rw [hRes_epEnt] at h
      exact hTransM' v_lp epEnt hepEnt_lt h hepExit_lp
    
    have hExt_lp : ∀ p < 4 * n, ∀ q < 4 * n,
        sameCircleFlat M'.crossings v_lp p q = sameCircleFlat M.crossings v₀ p q :=
      hExtCircEq v₀ surv hv₀ hepEnt_lp
    
    have hReps_lp : circleRepsFlat M'.crossings v_lp = circleRepsFlat M.crossings v₀ ++ [lp] := by
      apply (hProps.2.1 M.crossings M'.crossings v₀ v_lp (4 * n) hWFM hWFM'
        (by omega) (by omega) hExt_lp (fun _ hp1 hp2 => by omega)).2 lp hlp_ge (by omega)
      · intro q hq
        rcases (hIso q).mp hq with rfl | rfl <;> omega
      · intro p hp1 hp2 hfalse
        rcases hExh p hp1 (by omega) with rfl | rfl | rfl | rfl
        · exfalso; rw [(hIso lp).mpr (Or.inl rfl)] at hfalse; cases hfalse
        · exfalso; rw [(hIso lp2).mpr (Or.inr rfl)] at hfalse; cases hfalse
        · exact ⟨pExit, hpExit, hepExit_lp⟩
        · exact ⟨pExit, hpExit, hepEnt_lp⟩
    
    have hepExit_mg : sameCircleFlat M'.crossings v_mg epExit pExit = true := by
      have h := hStepArcM' v_mg epExit hepExit_lt
      rwa [hArc_epExit] at h
    have hLocMg : sameCircleFlat M'.crossings v_mg lp pExit = true ∧
        sameCircleFlat M'.crossings v_mg lp2 pExit = true ∧
        sameCircleFlat M'.crossings v_mg epEnt pExit = true := by
      rcases hResMg with ⟨h1, _h2, _h3, h4⟩ | ⟨_h1, h2, h3, _h4⟩
      · have h_lp : sameCircleFlat M'.crossings v_mg lp pExit = true := by
          have hs := hStepResM' v_mg lp hlp_lt
          rw [h1] at hs
          exact hTransM' v_mg lp hlp_lt hs hepExit_mg
        have h_lp2 : sameCircleFlat M'.crossings v_mg lp2 pExit = true := by
          have hs := hStepArcM' v_mg lp2 hlp2_lt
          rw [hArc_lp2] at hs
          exact hTransM' v_mg lp2 hlp2_lt hs h_lp
        have h_epEnt : sameCircleFlat M'.crossings v_mg epEnt pExit = true := by
          have hs := hStepResM' v_mg epEnt hepEnt_lt
          rw [h4] at hs
          exact hTransM' v_mg epEnt hepEnt_lt hs h_lp2
        exact ⟨h_lp, h_lp2, h_epEnt⟩
      · have h_lp2 : sameCircleFlat M'.crossings v_mg lp2 pExit = true := by
          have hs := hStepResM' v_mg lp2 hlp2_lt
          rw [h2] at hs
          exact hTransM' v_mg lp2 hlp2_lt hs hepExit_mg
        have h_lp : sameCircleFlat M'.crossings v_mg lp pExit = true := by
          have hs := hStepArcM' v_mg lp hlp_lt
          rw [hArc_lp] at hs
          exact hTransM' v_mg lp hlp_lt hs h_lp2
        have h_epEnt : sameCircleFlat M'.crossings v_mg epEnt pExit = true := by
          have hs := hStepResM' v_mg epEnt hepEnt_lt
          rw [h3] at hs
          exact hTransM' v_mg epEnt hepEnt_lt hs h_lp
        exact ⟨h_lp, h_lp2, h_epEnt⟩
    have hAbs_mg : ∀ j < 4, sameCircleFlat M'.crossings v_mg (4 * n + j) pExit = true := by
      intro j hj
      rcases hExh (4 * n + j) (by omega) (by omega) with h | h | h | h <;> rw [h]
      · exact hLocMg.1
      · exact hLocMg.2.1
      · exact hepExit_mg
      · exact hLocMg.2.2
    
    have hExt_mg : ∀ p < 4 * n, ∀ q < 4 * n,
        sameCircleFlat M'.crossings v_mg p q = sameCircleFlat M.crossings v₀ p q :=
      hExtCircEq v₀ (!surv) hv₀ hLocMg.2.2
    
    have hReps_mg : circleRepsFlat M'.crossings v_mg = circleRepsFlat M.crossings v₀ := by
      apply (hProps.2.1 M.crossings M'.crossings v₀ v_mg (4 * n) hWFM hWFM'
        (by omega) (by omega) hExt_mg (fun _ hp1 hp2 => by omega)).1
      intro p hp1 hp2
      have hp_eq : p = 4 * n + (p - 4 * n) := by omega
      rw [hp_eq]
      exact ⟨pExit, hpExit, hAbs_mg (p - 4 * n) (by omega)⟩
    
    have hZeroSm : sameCircleFlat M'.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = !r1IsPos v := by
      cases v with
      | posLeft =>
          have hsurv_eq : surv = false := hsurv_def
          have hlp_eq : lp = 4 * n + 2 := hlp_def
          have hlp2_eq : lp2 = 4 * n + 3 := hlp2_def
          change sameCircleFlat M'.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = false
          apply Bool.eq_false_iff.mpr
          intro htrue
          have hsym := hSymmM' (v₀ ++ [false]) (4 * n) (by omega) (4 * n + 2) htrue
          have hiso := hIso (4 * n)
          dsimp only [v_lp] at hiso
          rw [hsurv_eq, hlp_eq, hlp2_eq] at hiso
          rcases hiso.mp hsym with h | h <;> omega
      | posRight =>
          have hsurv_eq : surv = false := hsurv_def
          have hlp_eq : lp = 4 * n := hlp_def
          have hlp2_eq : lp2 = 4 * n + 1 := hlp2_def
          change sameCircleFlat M'.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = false
          apply Bool.eq_false_iff.mpr
          intro htrue
          have hiso := hIso (4 * n + 2)
          dsimp only [v_lp] at hiso
          rw [hsurv_eq, hlp_eq, hlp2_eq] at hiso
          rcases hiso.mp htrue with h | h <;> omega
      | negRight =>
          have hsurv_eq : (!surv) = false := by rw [hsurv_def]; rfl
          change sameCircleFlat M'.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = true
          have h0 := hAbs_mg 0 (by omega)
          have h2 := hAbs_mg 2 (by omega)
          dsimp only [v_mg] at h0 h2
          rw [hsurv_eq, Nat.add_zero] at h0
          rw [hsurv_eq] at h2
          have h2sym := hSymmM' (v₀ ++ [false]) (4 * n + 2) (by omega) pExit h2
          exact hTransM' (v₀ ++ [false]) (4 * n) (by omega) h0 h2sym
      | negLeft =>
          have hsurv_eq : (!surv) = false := by rw [hsurv_def]; rfl
          change sameCircleFlat M'.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = true
          have h0 := hAbs_mg 0 (by omega)
          have h2 := hAbs_mg 2 (by omega)
          dsimp only [v_mg] at h0 h2
          rw [hsurv_eq, Nat.add_zero] at h0
          rw [hsurv_eq] at h2
          have h2sym := hSymmM' (v₀ ++ [false]) (4 * n + 2) (by omega) pExit h2
          exact hTransM' (v₀ ++ [false]) (4 * n) (by omega) h0 h2sym
    
    have hGen_lp : ∀ fp' : List Bool,
        isValidLeeGen M'.crossings (v_lp, fp') = true ↔
          isValidLeeGen M.crossings (v₀, fp'.take (4 * n)) = true ∧
          fp'.length = 4 * (n + 1) ∧
          fp'.getD lp false = fp'.getD lp2 false ∧
          fp'.getD epExit false = fp'.getD pExit false ∧
          fp'.getD epEnt false = fp'.getD pExit false := by
      intro fp'
      rw [hValidIff M'.crossings v_lp fp', hValidIff M.crossings v₀ (fp'.take (4 * n))]
      rw [hLenM', ← hn_def]
      constructor
      · rintro ⟨_hvl, hfpl, hInv'⟩
        have hfp_lp : fp'.getD lp false = fp'.getD lp2 false := by
          have h := (hInv' lp hlp_lt).1; rw [hArc_lp] at h; exact h.symm
        have hfp_epExit : fp'.getD epExit false = fp'.getD pExit false := by
          have h := (hInv' epExit hepExit_lt).1; rw [hArc_epExit] at h; exact h.symm
        have hfp_epEnt : fp'.getD epEnt false = fp'.getD pExit false := by
          have h := (hInv' epEnt hepEnt_lt).2; rw [hRes_epEnt] at h; exact h.symm.trans hfp_epExit
        have hfp_ent_exit : fp'.getD pEnt false = fp'.getD pExit false := by
          have h := (hInv' pEnt (by omega)).1; rw [hArc_pEnt] at h; exact h.symm.trans hfp_epEnt
        have hInvM := hPortRestrict v₀ surv (fun p => fp'.getD p false) hv₀ hInv' hfp_ent_exit
        have hTakeLen : (fp'.take (4 * n)).length = 4 * n := by
          rw [List.length_take]; omega
        refine ⟨⟨hv₀, hTakeLen, ?_⟩, hfpl, hfp_lp, hfp_epExit, hfp_epEnt⟩
        intro p hp
        rw [hTakeGetD fp' p hp, hTakeGetD fp' (sigmaArcFlat M.crossings p) (hArcM_lt p hp),
            hTakeGetD fp' (sigmaResFlat v₀ p) (hResLt4n v₀ p hp)]
        exact hInvM p hp
      · rintro ⟨⟨_, _, hInvTake⟩, hfpl, hfp_lp, hfp_epExit, hfp_epEnt⟩
        have hvlp_len : v_lp.length = n + 1 := by simp [v_lp, hv₀]
        refine ⟨hvlp_len, hfpl, ?_⟩
        apply hPortExtendLp v₀ (fun p => fp'.getD p false) hv₀ _ hfp_lp hfp_epExit hfp_epEnt
        intro p hp
        have h := hInvTake p hp
        rwa [hTakeGetD fp' p hp, hTakeGetD fp' (sigmaArcFlat M.crossings p) (hArcM_lt p hp),
             hTakeGetD fp' (sigmaResFlat v₀ p) (hResLt4n v₀ p hp)] at h
    
    have hGen_mg : ∀ fp' : List Bool,
        isValidLeeGen M'.crossings (v_mg, fp') = true ↔
          isValidLeeGen M.crossings (v₀, fp'.take (4 * n)) = true ∧
          fp'.length = 4 * (n + 1) ∧
          (∀ j < 4, fp'.getD (4 * n + j) false = fp'.getD pExit false) := by
      intro fp'
      rw [hValidIff M'.crossings v_mg fp', hValidIff M.crossings v₀ (fp'.take (4 * n))]
      rw [hLenM', ← hn_def]
      constructor
      · rintro ⟨_hvl, hfpl, hInv'⟩
        have h_epExit : fp'.getD epExit false = fp'.getD pExit false := by
          have h := (hInv' epExit hepExit_lt).1; rw [hArc_epExit] at h; exact h.symm
        have h_lp_lp2 : fp'.getD lp2 false = fp'.getD lp false := by
          have h := (hInv' lp hlp_lt).1; rwa [hArc_lp] at h
        have hAll4 : fp'.getD lp false = fp'.getD pExit false ∧
            fp'.getD lp2 false = fp'.getD pExit false ∧
            fp'.getD epEnt false = fp'.getD pExit false := by
          rcases hResMg with ⟨h1, _h2, _h3, h4⟩ | ⟨_h1, h2, h3, _h4⟩
          · have h_lp : fp'.getD lp false = fp'.getD pExit false := by
              have hs := (hInv' lp hlp_lt).2; rw [h1] at hs; exact hs.symm.trans h_epExit
            have h_lp2 : fp'.getD lp2 false = fp'.getD pExit false := h_lp_lp2.trans h_lp
            have h_epEnt : fp'.getD epEnt false = fp'.getD pExit false := by
              have hs := (hInv' epEnt hepEnt_lt).2; rw [h4] at hs; exact hs.symm.trans h_lp2
            exact ⟨h_lp, h_lp2, h_epEnt⟩
          · have h_lp2 : fp'.getD lp2 false = fp'.getD pExit false := by
              have hs := (hInv' lp2 hlp2_lt).2; rw [h2] at hs; exact hs.symm.trans h_epExit
            have h_lp : fp'.getD lp false = fp'.getD pExit false := h_lp_lp2.symm.trans h_lp2
            have h_epEnt : fp'.getD epEnt false = fp'.getD pExit false := by
              have hs := (hInv' epEnt hepEnt_lt).2; rw [h3] at hs; exact hs.symm.trans h_lp
            exact ⟨h_lp, h_lp2, h_epEnt⟩
        have hLocEq : ∀ j < 4, fp'.getD (4 * n + j) false = fp'.getD pExit false := by
          intro j hj
          rcases hExh (4 * n + j) (by omega) (by omega) with h | h | h | h <;> rw [h]
          · exact hAll4.1
          · exact hAll4.2.1
          · exact h_epExit
          · exact hAll4.2.2
        have hfp_ent_exit : fp'.getD pEnt false = fp'.getD pExit false := by
          have h := (hInv' pEnt (by omega)).1; rw [hArc_pEnt] at h; exact h.symm.trans hAll4.2.2
        have hInvM := hPortRestrict v₀ (!surv) (fun p => fp'.getD p false) hv₀ hInv' hfp_ent_exit
        have hTakeLen : (fp'.take (4 * n)).length = 4 * n := by
          rw [List.length_take]; omega
        refine ⟨⟨hv₀, hTakeLen, ?_⟩, hfpl, hLocEq⟩
        intro p hp
        rw [hTakeGetD fp' p hp, hTakeGetD fp' (sigmaArcFlat M.crossings p) (hArcM_lt p hp),
            hTakeGetD fp' (sigmaResFlat v₀ p) (hResLt4n v₀ p hp)]
        exact hInvM p hp
      · rintro ⟨⟨_, _, hInvTake⟩, hfpl, hLocEq⟩
        have hvmg_len : v_mg.length = n + 1 := by simp [v_mg, hv₀]
        refine ⟨hvmg_len, hfpl, ?_⟩
        apply hPortExtendMg v₀ (fun p => fp'.getD p false) hv₀ _ hLocEq
        intro p hp
        have h := hInvTake p hp
        rwa [hTakeGetD fp' p hp, hTakeGetD fp' (sigmaArcFlat M.crossings p) (hArcM_lt p hp),
             hTakeGetD fp' (sigmaResFlat v₀ p) (hResLt4n v₀ p hp)] at h
    exact ⟨hIso, hepExit_lp, hepEnt_lp, hExt_lp, hReps_lp,
           hAbs_mg, hExt_mg, hReps_mg, hZeroSm, hGen_lp, hGen_mg⟩

  
  have hBijMem : ∀ g : LinkLeeGen,
      (allValidLinkLeeGens M).contains g = true →
      g.1.length = n ∧ g.2.1.length = 4 * n ∧
      (allValidLinkLeeGens M').contains (r1BijGen M v g) = true := by
    intro g hg
    obtain ⟨hValM, hffM⟩ := ((hProps.2.2 M hM hn).2.1 g).mp hg
    obtain ⟨hg1_len, hg21_len, _⟩ := (hValidIff M.crossings g.1 g.2.1).mp hValM
    rw [← hn_def] at hg1_len hg21_len
    refine ⟨hg1_len, hg21_len, ?_⟩
    apply ((hProps.2.2 M' hM' hn').2.1 (r1BijGen M v g)).mpr
    have hBijEq : r1BijGen M v g =
        (g.1 ++ [surv], g.2.1 ++ r1Suf v (g.2.1.getD pExit false), g.2.2) := rfl
    rw [hBijEq]
    refine ⟨?_, hffM.trans hNumFree⟩
    let b := g.2.1.getD pExit false
    let fp' := g.2.1 ++ r1Suf v b
    obtain ⟨hfp'_len, hfp'_lp, hfp'_lp2, hfp'_epExit, hfp'_epEnt⟩ := hSuf g.2.1 b hg21_len
    have hfp'_take : fp'.take (4 * n) = g.2.1 := List.take_left' hg21_len
    have hfp'_pExit : fp'.getD pExit false = b := by
      dsimp only [fp', b]
      exact List.getD_append g.2.1 (r1Suf v (g.2.1.getD pExit false)) false pExit (by omega)
    apply ((hCircSpec g.1 hg1_len).2.2.2.2.2.2.2.2.2.1 fp').mpr
    rw [hfp'_take, hfp'_lp, hfp'_lp2, hfp'_epExit, hfp'_epEnt, hfp'_pExit]
    exact ⟨hValM, hfp'_len, rfl, rfl, rfl⟩

  
  have hStateFactor : ∀ (v₀ : List Bool) (cPort' cPort₀ cFree' : ℕ → Bool),
      v₀.length = n →
      (∀ p < 4 * n, cPort₀ p = cPort' p) →
      let ε : ℚ := if (!cPort' lp) && surv then (-1 : ℚ) else 1
      ∀ g : LinkLeeGen, (allValidLinkLeeGens M).contains g = true →
        leeStateVec M' (v₀ ++ [surv]) cPort' cFree' (r1BijGen M v g) =
          ε * leeStateVec M v₀ cPort₀ cFree' g := by
    intro v₀ cPort' cPort₀ cFree' hv₀ hcEq ε g hg
    obtain ⟨hg1_len, hg21_len, hg'_mem⟩ := hBijMem g hg
    have hBijEq : r1BijGen M v g =
        (g.1 ++ [surv], g.2.1 ++ r1Suf v (g.2.1.getD pExit false), g.2.2) := rfl
    by_cases hgv : g.1 = v₀
    · unfold leeStateVec
      rw [hBijEq]
      have hcond' : ((allValidLinkLeeGens M').contains
          (g.1 ++ [surv], g.2.1 ++ r1Suf v (g.2.1.getD pExit false), g.2.2) &&
          ((g.1 ++ [surv]) == (v₀ ++ [surv]))) = true := by
        rw [← hBijEq, hg'_mem, hgv]; simp
      have hcond : ((allValidLinkLeeGens M).contains g && (g.1 == v₀)) = true := by
        rw [hg, hgv]; simp
      rw [if_pos hcond', if_pos hcond]
      dsimp only
      rw [hgv]
      have hReps := (hCircSpec v₀ hv₀).2.2.2.2.1
      rw [hReps, List.map_append, List.prod_append, ← hNumFree]
      have hMapEq :
          (circleRepsFlat M.crossings v₀).map (fun p =>
            if (!cPort' p) && (g.2.1 ++ r1Suf v (g.2.1.getD pExit false)).getD p false
            then (-1 : ℚ) else 1) =
          (circleRepsFlat M.crossings v₀).map (fun p =>
            if (!cPort₀ p) && g.2.1.getD p false then (-1 : ℚ) else 1) := by
        apply List.map_congr_left
        intro p hp
        have hp_lt : p < 4 * n := List.mem_range.mp (List.mem_of_mem_filter hp)
        rw [hcEq p hp_lt,
            List.getD_append g.2.1 (r1Suf v (g.2.1.getD pExit false)) false p (by omega)]
      have hSufLp : (g.2.1 ++ r1Suf v (g.2.1.getD pExit false)).getD lp false = surv :=
        (hSuf g.2.1 (g.2.1.getD pExit false) hg21_len).2.1
      rw [hMapEq]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hSufLp]
      change _ * ε * _ = ε * (_ * _)
      ring
    · unfold leeStateVec
      have hne' : (r1BijGen M v g).1 ≠ v₀ ++ [surv] := by
        rw [hBijEq]; dsimp only
        intro heq
        simp only [List.append_cancel_right_eq] at heq
        exact hgv heq
      have hcond' : ¬ (((allValidLinkLeeGens M').contains (r1BijGen M v g) &&
          ((r1BijGen M v g).1 == v₀ ++ [surv])) = true) := by
        simp [hne']
      have hcond : ¬ (((allValidLinkLeeGens M).contains g && (g.1 == v₀)) = true) := by
        simp [hgv]
      rw [if_neg hcond', if_neg hcond, mul_zero]

  refine ⟨hCircSpec, ?_, ?_⟩
  · 
    intro v' cPort' cFree' hcPort'
    by_cases h_sh : v'.length = n + 1 ∧ v'.drop n = [surv]
    · right
      rcases h_sh with ⟨hv'_len, hv'_drop⟩
      let v₀ := v'.take n
      have hv₀_len : v₀.length = n := by
        dsimp only [v₀]; rw [List.length_take]; omega
      have hv'_eq : v₀ ++ [surv] = v' := by
        dsimp only [v₀]
        rw [← hv'_drop, List.take_append_drop n v']
      refine ⟨v₀, cPort', (if (!cPort' lp) && surv then (-1 : ℚ) else 1), ?_,
        fun _ _ => rfl, ?_⟩
      · have hcPort'_4n1 : ∀ p < 4 * (n + 1),
            cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
            cPort' (sigmaResFlat (v₀ ++ [surv]) p) = cPort' p := by
          intro p hp
          rw [hv'_eq]
          exact hcPort' p (by omega)
        obtain ⟨⟨_, _, hRes_epExit, _⟩, _⟩ := hResPair v₀ hv₀_len
        have hc_epExit : cPort' epExit = cPort' pExit := by
          have h := (hcPort'_4n1 pExit (by omega)).1; rwa [hArc_pExit] at h
        have hc_epEnt : cPort' epEnt = cPort' epExit := by
          have h := (hcPort'_4n1 epExit hepExit_lt).2; rwa [hRes_epExit] at h
        have hc_pEnt : cPort' epEnt = cPort' pEnt := by
          have h := (hcPort'_4n1 pEnt (by omega)).1; rwa [hArc_pEnt] at h
        exact hPortRestrict v₀ surv cPort' hv₀_len hcPort'_4n1
          (hc_pEnt.symm.trans (hc_epEnt.trans hc_epExit))
      · intro g hg
        rw [← hv'_eq]
        exact hStateFactor v₀ cPort' cPort' cFree' hv₀_len (fun _ _ => rfl) g hg
    · left
      intro g hg heq
      obtain ⟨hg1_len, _, _⟩ := hBijMem g hg
      have h1 : (r1BijGen M v g).1 = g.1 ++ [surv] := rfl
      apply h_sh
      rw [← heq, h1]
      exact ⟨by simp [hg1_len], List.drop_left' hg1_len⟩
  · 
    intro o₂ ho₂
    let v₀ := oriRes M o₂
    have hv₀_len : v₀.length = n := by
      simp [v₀, oriRes, hn_def]
    let v' := v₀ ++ [surv]
    let cPort' : ℕ → Bool := fun p =>
      if p < 4 * n then portRightCol M o₂ p
      else if p = lp ∨ p = lp2 then true
      else portRightCol M o₂ pExit
    have hcPort'_lt : ∀ p < 4 * n, cPort' p = portRightCol M o₂ p := by
      intro p hp; dsimp only [cPort']; exact if_pos hp
    have hNodup_unpack := hNodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup_unpack
    rcases hNodup_unpack with ⟨⟨_hlp_lp2, hlp_epExit, hlp_epEnt⟩, ⟨hlp2_epExit, hlp2_epEnt⟩, _⟩
    have hc_lp : cPort' lp = true := by
      dsimp only [cPort']
      rw [if_neg (by omega), if_pos (Or.inl rfl)]
    have hc_lp2 : cPort' lp2 = true := by
      dsimp only [cPort']
      rw [if_neg (by omega), if_pos (Or.inr rfl)]
    have hc_epExit : cPort' epExit = cPort' pExit := by
      dsimp only [cPort']
      rw [if_neg (by omega), if_neg (by rintro (h | h); exact hlp_epExit h.symm; exact hlp2_epExit h.symm),
          if_pos hpExit]
    have hc_epEnt : cPort' epEnt = cPort' pExit := by
      dsimp only [cPort']
      rw [if_neg (by omega), if_neg (by rintro (h | h); exact hlp_epEnt h.symm; exact hlp2_epEnt h.symm),
          if_pos hpExit]
    have hInvM_cPort' : ∀ p < 4 * n,
        cPort' (sigmaArcFlat M.crossings p) = cPort' p ∧
        cPort' (sigmaResFlat v₀ p) = cPort' p := by
      intro p hp
      have hOriInv := (hProps.2.2 M hM hn).2.2.1 o₂ ho₂ p hp
      rw [hcPort'_lt p hp, hcPort'_lt (sigmaArcFlat M.crossings p) (hArcM_lt p hp),
          hcPort'_lt (sigmaResFlat v₀ p) (hResLt4n v₀ p hp)]
      exact hOriInv
    refine ⟨v', cPort', ?_, hcPort'_lt, ?_⟩
    · intro p hp
      exact hPortExtendLp v₀ cPort' hv₀_len hInvM_cPort'
        (hc_lp.trans hc_lp2.symm) hc_epExit hc_epEnt p (by omega)
    · intro g hg
      have hFac := hStateFactor v₀ cPort' (portRightCol M o₂) (freeRightCol M o₂) hv₀_len
        (fun p hp => (hcPort'_lt p hp).symm) g hg
      rw [hc_lp] at hFac
      have hCocEq : canonicalCocycle M o₂ g =
          leeStateVec M v₀ (portRightCol M o₂) (freeRightCol M o₂) g := rfl
      rw [hCocEq]
      simpa [v'] using hFac


theorem r1_pivot_valid_and_ext_color (M M' : CheckerboardLink) (v : R1Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hProps : DiagramCircleAndStateProps)
    (hPort : R1PortPairingSpec M M' v)
    (hCirc : R1CircleAndGenSpec M M' v)
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv) :
    let extP := List.range (4 * M.crossings.length)
    let C₀ := linkComplexOf M'
    let piv₁ := r1Pivot M M' v
    let C₁ := gaussRedComplex C₀ piv₁
    ValidBlockPivot C₀ piv₁ ∧
    PivotPreservesExtColor M' C₀ extP piv₁ ∧
    R1RemGensChar M M' v ∧
    ValidBlockPivot C₁ idlePivot ∧
    PivotPreservesExtColor M' C₁ extP idlePivot :=
by
  have _ := hGauss
  dsimp only
  unfold R1PortPairingSpec at hPort
  unfold R1CircleAndGenSpec at hCirc
  unfold R1RemGensChar
  dsimp only at hPort hCirc ⊢

  set n := M.crossings.length with hn_def
  set pEnt := entryPortOfArc M.crossings (2 * n) with hpEnt_def
  set pExit := sigmaArcFlat M.crossings pEnt with hpExit_def
  set lp := r1LoopPort v n with hlp_def
  set lp2 := r1LoopPort2 v n with hlp2_def
  set epExit := r1ExtExitPort v n with hepExit_def
  set epEnt := r1ExtEntPort v n with hepEnt_def
  set extP := List.range (4 * n) with hextP_def
  set C₀ := linkComplexOf M' with hC₀_def
  set piv₁ := r1Pivot M M' v with hpiv₁_def
  set C₁ := gaussRedComplex C₀ piv₁ with hC₁_def

  rcases hPort with ⟨hD'_len, _, _, _, _,
    hpEnt_lt, hpExit_lt, _, _, _,
    _, hlp_ge, hlp_lt, hlp2_ge, hlp2_lt,
    hepExit_ge, hepExit_lt, hepEnt_ge, hepEnt_lt,
    hFourNodup, hFourExh, hArcBase,
    hArc_pExit, hArc_epExit, hArc_pEnt, hArc_epEnt, hArc_lp, hArc_lp2,
    hResLocal, _⟩

  have hn' : 1 ≤ M'.crossings.length := by omega
  have hWF_M : IsWellFormedDiagram M.crossings := by
    rcases hM.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf
  have hWF_M' : IsWellFormedDiagram M'.crossings := by
    rcases hM'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf

  have hC₀_nodup : C₀.gens.Nodup := (hLeeValid M' hM').1.1
  have hC₀_mem : ∀ g : LinkLeeGen,
      C₀.gens.contains g = true ↔
        isValidLeeGen M'.crossings (g.1, g.2.1) = true ∧ g.2.2.length = M'.numFree :=
    (hProps.2.2 M' hM' hn').2.1
  have ⟨hArcPropsM, hCircPropsM⟩ := hProps.1 M.crossings hWF_M
  have ⟨hArcPropsM', hCircPropsM'⟩ := hProps.1 M'.crossings hWF_M'

  have hCircleConstM : ∀ (v₀ f₀ : List Bool),
      isValidLeeGen M.crossings (v₀, f₀) = true →
      ∀ p q : ℕ, p < 4 * n → sameCircleFlat M.crossings v₀ p q = true →
        f₀.getD p false = f₀.getD q false := by
    intro v₀ f₀ hval p q hp hsc
    unfold isValidLeeGen at hval
    rw [← hn_def] at hval
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval
    rcases hval with ⟨⟨_, _⟩, hall⟩
    have hp' : p < 4 * M.crossings.length := by omega
    have h_ind := (hCircPropsM v₀ p hp').2.2.2.2.2 (fun x => f₀.getD x false = f₀.getD p false) rfl
      (by
        intro x hx hxp
        have ⟨hxa, hxr⟩ := hall x (by omega)
        exact ⟨hxa.trans hxp, hxr.trans hxp⟩)
      q hsc
    exact h_ind.symm

  have hC₀_len : ∀ g : LinkLeeGen, C₀.gens.contains g = true →
      g.1.length = n + 1 ∧ g.2.1.length = 4 * (n + 1) ∧ g.2.2.length = M'.numFree := by
    intro g hg
    have ⟨hvg, hfg⟩ := (hC₀_mem g).mp hg
    unfold isValidLeeGen at hvg
    simp only [Bool.and_eq_true, beq_iff_eq] at hvg
    rcases hvg with ⟨⟨hl1, hl2⟩, _⟩
    rw [hD'_len] at hl1 hl2
    exact ⟨hl1, hl2, hfg⟩

  have hSplit1 : ∀ (xs : List Bool), xs.length = n + 1 →
      (xs.take n).length = n ∧
      xs.drop n = [xs.getD n false] ∧
      xs = xs.take n ++ [xs.getD n false] := by
    intro xs hlen
    have htake : (xs.take n).length = n := by simp [hlen]
    have hdrop_len : (xs.drop n).length = 1 := by simp [hlen]
    cases h_eq : xs.drop n with
    | nil => simp [h_eq] at hdrop_len
    | cons x tl =>
        have htl : tl = [] := by simpa [h_eq] using hdrop_len
        subst htl
        have hxs : xs = xs.take n ++ [x] := by
          have h := (List.take_append_drop n xs).symm
          rwa [h_eq] at h
        have hx : xs.getD n false = x := by
          conv_lhs => rw [hxs]
          rw [List.getD_append_right _ _ false n (by omega)]
          simp [htake]
        rw [hx]
        exact ⟨htake, rfl, hxs⟩

  have hDrop1_iff : ∀ (xs : List Bool) (bit : Bool), xs.length = n + 1 →
      (xs.drop n = [bit] ↔ xs.getD n false = bit) := by
    intro xs bit hlen
    rw [(hSplit1 xs hlen).2.1]
    simp

  have hSetLabel_len : ∀ (m : ℕ) (C : List ℕ) (val : Bool) (f : List Bool),
      (setCircleLabelFlat m C val f).length = 4 * m := by
    intro m C val f
    simp [setCircleLabelFlat]

  have hSetLabel_getD : ∀ (m : ℕ) (C : List ℕ) (val : Bool) (f : List Bool) (p : ℕ),
      p < 4 * m →
      (setCircleLabelFlat m C val f).getD p false = if C.contains p then val else f.getD p false := by
    intro m C val f p hp
    unfold setCircleLabelFlat
    rw [List.getD_eq_getElem _ false (by simp [hp])]
    simp

  have hTake_getD : ∀ (f : List Bool) (k p : ℕ), p < k →
      (f.take k).getD p false = f.getD p false := by
    intro f k p hp
    by_cases hpf : p < f.length
    · rw [List.getD_eq_getElem _ false (by simp [hp, hpf]),
          List.getD_eq_getElem f false hpf, List.getElem_take]
    · have htl : (f.take k).length ≤ p := by simp; omega
      have hfl : f.length ≤ p := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none htl, List.getElem?_eq_none hfl]

  have hFourNe : lp ≠ lp2 ∧ lp ≠ epExit ∧ lp ≠ epEnt ∧
      lp2 ≠ epExit ∧ lp2 ≠ epEnt ∧ epExit ≠ epEnt := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hFourNodup
    exact ⟨hFourNodup.1.1, hFourNodup.1.2.1, hFourNodup.1.2.2,
      hFourNodup.2.1.1, hFourNodup.2.1.2, hFourNodup.2.2.1⟩

  have hIsB : ∀ b : LinkLeeGen, C₀.gens.contains b = true →
      (piv₁.isB b = true ↔
        b.1.drop n = [false] ∧ (r1IsPos v = true → b.2.1.getD lp false = true)) := by
    intro b hb
    have ⟨hbl1, _, _⟩ := hC₀_len b hb
    rw [hDrop1_iff b.1 false hbl1]
    rw [hpiv₁_def]
    dsimp only [r1Pivot]
    rw [← hn_def, ← hlp_def, hbl1]
    cases hv : r1IsPos v <;> cases hbn : b.1.getD n false <;> cases hblp : b.2.1.getD lp false <;> simp

  have hMate : ∀ b : LinkLeeGen, C₀.gens.contains b = true → piv₁.isB b = true →
      C₀.gens.contains (piv₁.mate b) = true ∧
      piv₁.isB (piv₁.mate b) = false ∧
      (piv₁.mate b).1 = b.1.take n ++ [true] ∧
      (piv₁.mate b).2.2 = b.2.2 ∧
      (piv₁.mate b).2.1.length = 4 * (n + 1) ∧
      (∀ p < 4 * n, (piv₁.mate b).2.1.getD p false = b.2.1.getD p false) ∧
      (r1IsPos v = true →
        ∀ j < 4, (piv₁.mate b).2.1.getD (4 * n + j) false = b.2.1.getD pExit false) ∧
      (r1IsPos v = false →
        (piv₁.mate b).2.1.getD lp false = false ∧
        (piv₁.mate b).2.1.getD lp2 false = false ∧
        (piv₁.mate b).2.1.getD epExit false = b.2.1.getD pExit false ∧
        (piv₁.mate b).2.1.getD epEnt false = b.2.1.getD pExit false) := by
    intro b hb hbB
    have ⟨hbl1, hbl2, hbl3⟩ := hC₀_len b hb
    have ⟨hb_drop, hb_pos_lp⟩ := (hIsB b hb).mp hbB
    have ⟨hv₀_len, _, hb1_eq⟩ := hSplit1 b.1 hbl1
    have hbn_false : b.1.getD n false = false := (hDrop1_iff b.1 false hbl1).mp hb_drop
    rw [hbn_false] at hb1_eq
    set v₀ := b.1.take n with hv₀_def
    have hm1 : (piv₁.mate b).1 = v₀ ++ [true] := by
      rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [← hn_def]
      rw [hb1_eq, List.set_append_right n true (by omega)]
      simp [hv₀_len]
    have hm22 : (piv₁.mate b).2.2 = b.2.2 := by
      rw [hpiv₁_def]; rfl
    have hm_notB : piv₁.isB (piv₁.mate b) = false := by
      have hm_n_true : (b.1.set n true).getD n false = true := by
        rw [hb1_eq, List.set_append_right n true (by omega)]
        simp [hv₀_len]
      rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [← hn_def, hm_n_true]
      simp
    have hm21_len : (piv₁.mate b).2.1.length = 4 * (n + 1) := by
      rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [← hn_def]
      cases v <;> exact hSetLabel_len (n + 1) _ _ _
    have hb_valid : isValidLeeGen M'.crossings (b.1, b.2.1) = true := ((hC₀_mem b).mp hb).1
    have hCirc_v₀ := hCirc v₀ hv₀_len
    rcases hCirc_v₀ with ⟨hc_lp_iff, hc_epExit, hc_epEnt, hc_lp_base, _,
      hc_mg_4n, hc_mg_base, _, _, hc_val_lp, hc_val_mg⟩

    by_cases hv : r1IsPos v = true
    · have hsurv : r1SurvBit v = false := by simp [r1SurvBit, hv]
      have hnsurv : (!r1SurvBit v) = true := by simp [hsurv]
      have hb1_lp : b.1 = v₀ ++ [r1SurvBit v] := by rw [hsurv]; exact hb1_eq
      have hm1_mg : (piv₁.mate b).1 = v₀ ++ [!r1SurvBit v] := by rw [hnsurv]; exact hm1
      rw [hb1_lp] at hb_valid
      rcases (hc_val_lp b.2.1).mp hb_valid with ⟨hb_base, _, _, hb_epExit, hb_epEnt⟩
      have hb_lp_true : b.2.1.getD lp false = true := hb_pos_lp hv
      have hb_b02 : (b.2.1.getD (4 * n) false == b.2.1.getD (4 * n + 2) false) =
          b.2.1.getD pExit false := by
        rcases hv_eq : v with _ | _ | _ | _
        · have h1 : epExit = 4 * n := by simp [hepExit_def, hv_eq, r1ExtExitPort]
          have h2 : lp = 4 * n + 2 := by simp [hlp_def, hv_eq, r1LoopPort]
          rw [← h2, ← h1, hb_epExit, hb_lp_true]
          simp
        · have h1 : lp = 4 * n := by simp [hlp_def, hv_eq, r1LoopPort]
          have h2 : epEnt = 4 * n + 2 := by simp [hepEnt_def, hv_eq, r1ExtEntPort]
          rw [← h2, ← h1, hb_lp_true, hb_epEnt]
          simp
        · simp [hv_eq, r1IsPos] at hv
        · simp [hv_eq, r1IsPos] at hv
      have hfp'_eq : (piv₁.mate b).2.1 =
          setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (v₀ ++ [!r1SurvBit v]) (4 * n))
            (b.2.1.getD pExit false) b.2.1 := by
        have hset : b.1.set n true = v₀ ++ [!r1SurvBit v] := by
          rw [hb1_eq, List.set_append_right n true (by omega)]
          simp [hv₀_len, hnsurv]
        rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [← hn_def]
        rcases hv_eq : v with _ | _ | _ | _
        · dsimp only; rw [hset, hv_eq, hb_b02]
        · dsimp only; rw [hset, hv_eq, hb_b02]
        · simp [hv_eq, r1IsPos] at hv
        · simp [hv_eq, r1IsPos] at hv
      have h4n_lt : 4 * n < 4 * M'.crossings.length := by omega
      have hpExit_lt' : pExit < 4 * M'.crossings.length := by omega
      have h_4n_pExit : sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) (4 * n) pExit = true := by
        simpa using hc_mg_4n 0 (by omega)
      have h_pExit_4n : sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) pExit (4 * n) = true :=
        ((hCircPropsM' _ (4 * n) h4n_lt).2.2.2.1 pExit h_4n_pExit).2
      have hm_4nj : ∀ j < 4,
          (piv₁.mate b).2.1.getD (4 * n + j) false = b.2.1.getD pExit false := by
        intro j hj
        rw [hfp'_eq, hSetLabel_getD (n + 1) _ _ _ (4 * n + j) (by omega)]
        change (if sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) (4 * n) (4 * n + j) then _ else _) = _
        have hj_pExit := hc_mg_4n j hj
        have h_pExit_j : sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) pExit (4 * n + j) = true :=
          ((hCircPropsM' _ (4 * n + j) (by omega)).2.2.2.1 pExit hj_pExit).2
        have h_4n_j : sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) (4 * n) (4 * n + j) = true :=
          (hCircPropsM' _ (4 * n) h4n_lt).2.2.2.2.1 pExit (4 * n + j) h_4n_pExit h_pExit_j
        rw [h_4n_j]
        simp
      have hm_base : ∀ p < 4 * n, (piv₁.mate b).2.1.getD p false = b.2.1.getD p false := by
        intro p hp
        rw [hfp'_eq, hSetLabel_getD (n + 1) _ _ _ p (by omega)]
        change (if sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) (4 * n) p then _ else _) = _
        cases hsc : sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) (4 * n) p
        · rfl
        · simp only [ite_true]
          have h_pExit_p : sameCircleFlat M'.crossings (v₀ ++ [!r1SurvBit v]) pExit p = true :=
            (hCircPropsM' _ pExit hpExit_lt').2.2.2.2.1 (4 * n) p h_pExit_4n hsc
          rw [hc_mg_base pExit hpExit_lt p hp] at h_pExit_p
          have hconst := hCircleConstM v₀ (b.2.1.take (4 * n)) hb_base pExit p hpExit_lt h_pExit_p
          rwa [hTake_getD b.2.1 (4 * n) pExit hpExit_lt,
               hTake_getD b.2.1 (4 * n) p hp] at hconst
      have hm_take_eq : (piv₁.mate b).2.1.take (4 * n) = b.2.1.take (4 * n) := by
        apply List.ext_getElem (by simp [hm21_len, hbl2])
        intro p hp1 hp2
        have hp : p < 4 * n := by simp [hm21_len] at hp1; omega
        rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2,
            hTake_getD _ (4 * n) p hp, hTake_getD _ (4 * n) p hp]
        exact hm_base p hp
      have hm_valid : isValidLeeGen M'.crossings ((piv₁.mate b).1, (piv₁.mate b).2.1) = true := by
        rw [hm1_mg]
        apply (hc_val_mg (piv₁.mate b).2.1).mpr
        refine ⟨by rwa [hm_take_eq], hm21_len, ?_⟩
        intro j hj
        rw [hm_4nj j hj, hm_base pExit hpExit_lt]
      have hm_mem : C₀.gens.contains (piv₁.mate b) = true :=
        (hC₀_mem (piv₁.mate b)).mpr ⟨hm_valid, (congrArg List.length hm22).trans hbl3⟩
      exact ⟨hm_mem, hm_notB, hm1, hm22, hm21_len, hm_base,
        fun _ => hm_4nj, fun hvf => by simp [hv] at hvf⟩
    · have hv_false : r1IsPos v = false := Bool.eq_false_iff.mpr hv
      have hsurv : r1SurvBit v = true := by simp [r1SurvBit, hv_false]
      have hnsurv : (!r1SurvBit v) = false := by simp [hsurv]
      have hb1_mg : b.1 = v₀ ++ [!r1SurvBit v] := by rw [hnsurv]; exact hb1_eq
      have hm1_lp : (piv₁.mate b).1 = v₀ ++ [r1SurvBit v] := by rw [hsurv]; exact hm1
      rw [hb1_mg] at hb_valid
      rcases (hc_val_mg b.2.1).mp hb_valid with ⟨hb_base, _, hb_4nj⟩
      have hb_4n_eq : b.2.1.getD (4 * n) false = b.2.1.getD pExit false := by
        simpa using hb_4nj 0 (by omega)
      set v_lp := v₀ ++ [r1SurvBit v]
      set C_loop := circleOfFlat M'.crossings v_lp lp
      set C_ext := circleOfFlat M'.crossings v_lp epExit
      have hCloop_iff : ∀ q : ℕ, C_loop.contains q = true ↔ (q = lp ∨ q = lp2) := hc_lp_iff
      have hepExit_lt' : epExit < 4 * M'.crossings.length := by omega
      have hepEnt_lt' : epEnt < 4 * M'.crossings.length := by omega
      have hpExit_lt' : pExit < 4 * M'.crossings.length := by omega
      have hlp_lt' : lp < 4 * M'.crossings.length := by omega
      have hCext_epExit : C_ext.contains epExit = true :=
        (hCircPropsM' v_lp epExit hepExit_lt').1
      have h_pExit_epEnt : sameCircleFlat M'.crossings v_lp pExit epEnt = true :=
        ((hCircPropsM' v_lp epEnt hepEnt_lt').2.2.2.1 pExit hc_epEnt).2
      have hCext_epEnt : C_ext.contains epEnt = true :=
        (hCircPropsM' v_lp epExit hepExit_lt').2.2.2.2.1 pExit epEnt hc_epExit h_pExit_epEnt
      have hDisj : ∀ q : ℕ, ¬ (C_loop.contains q = true ∧ C_ext.contains q = true) := by
        intro q ⟨hL, hE⟩
        have h_q_epExit : sameCircleFlat M'.crossings v_lp q epExit = true :=
          ((hCircPropsM' v_lp epExit hepExit_lt').2.2.2.1 q hE).2
        have h_lp_epExit : sameCircleFlat M'.crossings v_lp lp epExit = true :=
          (hCircPropsM' v_lp lp hlp_lt').2.2.2.2.1 q epExit hL h_q_epExit
        rcases (hc_lp_iff epExit).mp h_lp_epExit with h_eq | h_eq
        · exact hFourNe.2.1 h_eq.symm
        · exact hFourNe.2.2.2.1 h_eq.symm
      have hm_getD_unified : ∀ q < 4 * (n + 1),
          (piv₁.mate b).2.1.getD q false =
            if C_loop.contains q then false
            else if C_ext.contains q then b.2.1.getD pExit false
            else b.2.1.getD q false := by
        intro q hq
        have hset : b.1.set n true = v_lp := by
          rw [hb1_eq, List.set_append_right n true (by omega)]
          simp [hv₀_len, v_lp, hsurv]
        rcases hv_eq : v with _ | _ | _ | _
        · simp [hv_eq, r1IsPos] at hv_false
        · simp [hv_eq, r1IsPos] at hv_false
        · have h1 : epExit = 4 * n := by simp [hepExit_def, hv_eq, r1ExtExitPort]
          have h2 : lp = 4 * n + 1 := by simp [hlp_def, hv_eq, r1LoopPort]
          have hfp_nr : (piv₁.mate b).2.1 =
              setCircleLabelFlat (n + 1) C_ext (b.2.1.getD pExit false)
                (setCircleLabelFlat (n + 1) C_loop false b.2.1) := by
            rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]; dsimp only
            rw [← hn_def, hset, hb_4n_eq, ← h2, ← h1]
          rw [hfp_nr, hSetLabel_getD (n + 1) _ _ _ q hq, hSetLabel_getD (n + 1) _ _ _ q hq]
          cases hL : C_loop.contains q <;> cases hE : C_ext.contains q
          · rfl
          · rfl
          · rfl
          · exact False.elim (hDisj q ⟨hL, hE⟩)
        · have h1 : lp = 4 * n := by simp [hlp_def, hv_eq, r1LoopPort]
          have h2 : epExit = 4 * n + 1 := by simp [hepExit_def, hv_eq, r1ExtExitPort]
          have hfp_nl : (piv₁.mate b).2.1 =
              setCircleLabelFlat (n + 1) C_loop false
                (setCircleLabelFlat (n + 1) C_ext (b.2.1.getD pExit false) b.2.1) := by
            rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]; dsimp only
            rw [← hn_def, hset, hb_4n_eq, ← h2, ← h1]
          rw [hfp_nl, hSetLabel_getD (n + 1) _ _ _ q hq, hSetLabel_getD (n + 1) _ _ _ q hq]
      have hm_lp : (piv₁.mate b).2.1.getD lp false = false := by
        have hL : C_loop.contains lp = true := (hCloop_iff lp).mpr (Or.inl rfl)
        rw [hm_getD_unified lp hlp_lt, hL]
        rfl
      have hm_lp2 : (piv₁.mate b).2.1.getD lp2 false = false := by
        have hL : C_loop.contains lp2 = true := (hCloop_iff lp2).mpr (Or.inr rfl)
        rw [hm_getD_unified lp2 hlp2_lt, hL]
        rfl
      have hm_epExit : (piv₁.mate b).2.1.getD epExit false = b.2.1.getD pExit false := by
        have hL_f : C_loop.contains epExit = false :=
          Bool.eq_false_iff.mpr (fun hc => hDisj epExit ⟨hc, hCext_epExit⟩)
        rw [hm_getD_unified epExit hepExit_lt, hL_f, hCext_epExit]
        rfl
      have hm_epEnt : (piv₁.mate b).2.1.getD epEnt false = b.2.1.getD pExit false := by
        have hL_f : C_loop.contains epEnt = false :=
          Bool.eq_false_iff.mpr (fun hc => hDisj epEnt ⟨hc, hCext_epEnt⟩)
        rw [hm_getD_unified epEnt hepEnt_lt, hL_f, hCext_epEnt]
        rfl
      have hm_base : ∀ p < 4 * n, (piv₁.mate b).2.1.getD p false = b.2.1.getD p false := by
        intro p hp
        have hL_f : C_loop.contains p = false := by
          apply Bool.eq_false_iff.mpr
          intro hc
          rcases (hCloop_iff p).mp hc with h_eq | h_eq <;> omega
        rw [hm_getD_unified p (by omega), hL_f]
        simp only [Bool.false_eq_true, ite_false]
        cases hE : C_ext.contains p
        · rfl
        · simp only [ite_true]
          have h_pExit_epExit : sameCircleFlat M'.crossings v_lp pExit epExit = true :=
            ((hCircPropsM' v_lp epExit hepExit_lt').2.2.2.1 pExit hc_epExit).2
          have h_pExit_p : sameCircleFlat M'.crossings v_lp pExit p = true :=
            (hCircPropsM' v_lp pExit hpExit_lt').2.2.2.2.1 epExit p h_pExit_epExit hE
          rw [hc_lp_base pExit hpExit_lt p hp] at h_pExit_p
          have hconst := hCircleConstM v₀ (b.2.1.take (4 * n)) hb_base pExit p hpExit_lt h_pExit_p
          rwa [hTake_getD b.2.1 (4 * n) pExit hpExit_lt,
               hTake_getD b.2.1 (4 * n) p hp] at hconst
      have hm_take_eq : (piv₁.mate b).2.1.take (4 * n) = b.2.1.take (4 * n) := by
        apply List.ext_getElem (by simp [hm21_len, hbl2])
        intro p hp1 hp2
        have hp : p < 4 * n := by simp [hm21_len] at hp1; omega
        rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2,
            hTake_getD _ (4 * n) p hp, hTake_getD _ (4 * n) p hp]
        exact hm_base p hp
      have hm_valid : isValidLeeGen M'.crossings ((piv₁.mate b).1, (piv₁.mate b).2.1) = true := by
        rw [hm1_lp]
        apply (hc_val_lp (piv₁.mate b).2.1).mpr
        refine ⟨by rwa [hm_take_eq], hm21_len, ?_, ?_, ?_⟩
        · rw [hm_lp, hm_lp2]
        · rw [hm_epExit, hm_base pExit hpExit_lt]
        · rw [hm_epEnt, hm_base pExit hpExit_lt]
      have hm_mem : C₀.gens.contains (piv₁.mate b) = true :=
        (hC₀_mem (piv₁.mate b)).mpr ⟨hm_valid, (congrArg List.length hm22).trans hbl3⟩
      exact ⟨hm_mem, hm_notB, hm1, hm22, hm21_len, hm_base,
        fun hvt => by simp [hv_false] at hvt,
        fun _ => ⟨hm_lp, hm_lp2, hm_epExit, hm_epEnt⟩⟩

  have hMateInj : ∀ b₁ b₂ : LinkLeeGen,
      C₀.gens.contains b₁ = true → C₀.gens.contains b₂ = true →
      piv₁.isB b₁ = true → piv₁.isB b₂ = true →
      piv₁.mate b₁ = piv₁.mate b₂ → b₁ = b₂ := by
    intro b₁ b₂ hb₁ hb₂ hB₁ hB₂ hm_eq
    have ⟨h1_l1, h1_l2, _⟩ := hC₀_len b₁ hb₁
    have ⟨h2_l1, h2_l2, _⟩ := hC₀_len b₂ hb₂
    have ⟨hb₁_drop, hb₁_pos⟩ := (hIsB b₁ hb₁).mp hB₁
    have ⟨hb₂_drop, hb₂_pos⟩ := (hIsB b₂ hb₂).mp hB₂
    have hm₁ := hMate b₁ hb₁ hB₁
    have hm₂ := hMate b₂ hb₂ hB₂
    have ⟨hv₀₁_len, _, hb₁_1⟩ := hSplit1 b₁.1 h1_l1
    have ⟨hv₀₂_len, _, hb₂_1⟩ := hSplit1 b₂.1 h2_l1
    rw [(hDrop1_iff b₁.1 false h1_l1).mp hb₁_drop] at hb₁_1
    rw [(hDrop1_iff b₂.1 false h2_l1).mp hb₂_drop] at hb₂_1
    have h_take_eq : b₁.1.take n = b₂.1.take n := by
      have h1 : (piv₁.mate b₁).1 = (piv₁.mate b₂).1 := congrArg Prod.fst hm_eq
      rw [hm₁.2.2.1, hm₂.2.2.1] at h1
      have ht := congrArg (List.take n) h1
      have ht1 : (b₁.1.take n ++ [true]).take n = b₁.1.take n := by simp [hv₀₁_len]
      have ht2 : (b₂.1.take n ++ [true]).take n = b₂.1.take n := by simp [hv₀₂_len]
      rwa [ht1, ht2] at ht
    have h_fst : b₁.1 = b₂.1 := by rw [hb₁_1, hb₂_1, h_take_eq]
    have h_trd : b₁.2.2 = b₂.2.2 := by
      have h3 : (piv₁.mate b₁).2.2 = (piv₁.mate b₂).2.2 :=
        congrArg (fun x => x.2.2) hm_eq
      rwa [hm₁.2.2.2.1, hm₂.2.2.2.1] at h3
    have h_base_getD : ∀ p < 4 * n, b₁.2.1.getD p false = b₂.2.1.getD p false := by
      intro p hp
      have hm21 : (piv₁.mate b₁).2.1 = (piv₁.mate b₂).2.1 :=
        congrArg (fun x => x.2.1) hm_eq
      rw [← hm₁.2.2.2.2.2.1 p hp, ← hm₂.2.2.2.2.2.1 p hp, hm21]
    have h_pExit_eq : b₁.2.1.getD pExit false = b₂.2.1.getD pExit false :=
      h_base_getD pExit hpExit_lt
    have h_snd : b₁.2.1 = b₂.2.1 := by
      apply List.ext_getElem (h1_l2.trans h2_l2.symm)
      intro p hp1 hp2
      rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2]
      by_cases hp : p < 4 * n
      · exact h_base_getD p hp
      · have hp_ub : p < 4 * (n + 1) := hp1.trans_eq h1_l2
        have hb₁_val : isValidLeeGen M'.crossings (b₁.1, b₁.2.1) = true := ((hC₀_mem b₁).mp hb₁).1
        have hb₂_val : isValidLeeGen M'.crossings (b₂.1, b₂.2.1) = true := ((hC₀_mem b₂).mp hb₂).1
        set v₀ := b₁.1.take n
        have hc_v₀ := hCirc v₀ hv₀₁_len
        by_cases hv : r1IsPos v = true
        · have hsurv : r1SurvBit v = false := by simp [r1SurvBit, hv]
          have hb₁_lp_eq : b₁.1 = v₀ ++ [r1SurvBit v] := by rw [hsurv]; exact hb₁_1
          rw [← h_fst] at hb₂_val
          rw [hb₁_lp_eq] at hb₁_val hb₂_val
          rcases (hc_v₀.2.2.2.2.2.2.2.2.2.1 b₁.2.1).mp hb₁_val with ⟨_, _, h1_lp2, h1_epEx, h1_epEn⟩
          rcases (hc_v₀.2.2.2.2.2.2.2.2.2.1 b₂.2.1).mp hb₂_val with ⟨_, _, h2_lp2, h2_epEx, h2_epEn⟩
          rcases hFourExh p (by omega) hp_ub with rfl | rfl | rfl | rfl
          · rw [hb₁_pos hv, hb₂_pos hv]
          · rw [← h1_lp2, ← h2_lp2, hb₁_pos hv, hb₂_pos hv]
          · rw [h1_epEx, h2_epEx, h_pExit_eq]
          · rw [h1_epEn, h2_epEn, h_pExit_eq]
        · have hv_false : r1IsPos v = false := Bool.eq_false_iff.mpr hv
          have hnsurv : (!r1SurvBit v) = false := by simp [r1SurvBit, hv_false]
          have hb₁_mg_eq : b₁.1 = v₀ ++ [!r1SurvBit v] := by rw [hnsurv]; exact hb₁_1
          rw [← h_fst] at hb₂_val
          rw [hb₁_mg_eq] at hb₁_val hb₂_val
          rcases (hc_v₀.2.2.2.2.2.2.2.2.2.2 b₁.2.1).mp hb₁_val with ⟨_, _, h1_4nj⟩
          rcases (hc_v₀.2.2.2.2.2.2.2.2.2.2 b₂.2.1).mp hb₂_val with ⟨_, _, h2_4nj⟩
          have hj_lt : p - 4 * n < 4 := by omega
          have hp_eq : p = 4 * n + (p - 4 * n) := by omega
          rw [hp_eq, h1_4nj _ hj_lt, h2_4nj _ hj_lt, h_pExit_eq]
    rcases b₁ with ⟨x1, y1, z1⟩
    rcases b₂ with ⟨x2, y2, z2⟩
    dsimp at h_fst h_snd h_trd
    rw [h_fst, h_snd, h_trd]

  have hIsD : ∀ d : LinkLeeGen, C₀.gens.contains d = true →
      (isPivotD C₀ piv₁ d = true ↔
        d.1.drop n = [true] ∧ (r1IsPos v = false → d.2.1.getD lp false = false)) := by
    intro d hd
    have ⟨hdl1, hdl2, hdl3⟩ := hC₀_len d hd
    unfold isPivotD
    rw [List.any_eq_true]
    constructor
    · rintro ⟨b, hb_mem, hb_and⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hb_and
      rcases hb_and with ⟨hbB, rfl⟩
      have hm := hMate b (List.contains_iff_mem.mpr hb_mem) hbB
      have ⟨hbl1, _, _⟩ := hC₀_len b (List.contains_iff_mem.mpr hb_mem)
      have hv₀_len : (b.1.take n).length = n := by simp [hbl1]
      refine ⟨?_, fun hvf => (hm.2.2.2.2.2.2.2 hvf).1⟩
      rw [hm.2.2.1]
      simp [hv₀_len]
    · rintro ⟨hd_drop, hd_neg_lp⟩
      have ⟨hv₀_len, _, hd1_eq⟩ := hSplit1 d.1 hdl1
      rw [(hDrop1_iff d.1 true hdl1).mp hd_drop] at hd1_eq
      set v₀ := d.1.take n
      set fp₀ := d.2.1.take (4 * n)
      have hfp₀_len : fp₀.length = 4 * n := by simp [fp₀, hdl2]
      set β := d.2.1.getD pExit false
      have hd_valid : isValidLeeGen M'.crossings (d.1, d.2.1) = true := ((hC₀_mem d).mp hd).1
      have hc_v₀ := hCirc v₀ hv₀_len
      by_cases hv : r1IsPos v = true
      · have hsurv : r1SurvBit v = false := by simp [r1SurvBit, hv]
        have hnsurv : (!r1SurvBit v) = true := by simp [hsurv]
        have hd1_mg : d.1 = v₀ ++ [!r1SurvBit v] := by rw [hnsurv]; exact hd1_eq
        rw [hd1_mg] at hd_valid
        rcases (hc_v₀.2.2.2.2.2.2.2.2.2.2 d.2.1).mp hd_valid with ⟨hd_base, _, hd_4nj⟩
        let sufFn : R1Variant → List Bool := fun w =>
          match w with
          | R1Variant.posLeft => [β, β, true, true]
          | _ => [true, true, β, β]
        let suf : List Bool := sufFn v
        have hsuf_len : suf.length = 4 := by cases v <;> rfl
        let b : LinkLeeGen := (v₀ ++ [false], fp₀ ++ suf, d.2.2)
        have hb_take : b.2.1.take (4 * n) = fp₀ := by simp [b, hfp₀_len]
        have hb_pExit : b.2.1.getD pExit false = β := by
          change (fp₀ ++ suf).getD pExit false = β
          rw [List.getD_append fp₀ suf false pExit (by omega),
              hTake_getD d.2.1 (4 * n) pExit hpExit_lt]
        have hb_suf_props :
            b.2.1.getD lp false = true ∧
            b.2.1.getD lp2 false = true ∧
            b.2.1.getD epExit false = β ∧
            b.2.1.getD epEnt false = β := by
          change (fp₀ ++ sufFn v).getD lp false = true ∧
            (fp₀ ++ sufFn v).getD lp2 false = true ∧
            (fp₀ ++ sufFn v).getD epExit false = β ∧
            (fp₀ ++ sufFn v).getD epEnt false = β
          rcases hv_eq : v with _ | _ | _ | _
          · rw [hlp_def, hlp2_def, hepExit_def, hepEnt_def, hv_eq]
            dsimp only [sufFn, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort]
            rw [List.getD_append_right fp₀ _ false (4 * n + 2) (by omega),
                List.getD_append_right fp₀ _ false (4 * n + 3) (by omega),
                List.getD_append_right fp₀ _ false (4 * n) (by omega),
                List.getD_append_right fp₀ _ false (4 * n + 1) (by omega)]
            simp [hfp₀_len]
          · rw [hlp_def, hlp2_def, hepExit_def, hepEnt_def, hv_eq]
            dsimp only [sufFn, r1LoopPort, r1LoopPort2, r1ExtExitPort, r1ExtEntPort]
            rw [List.getD_append_right fp₀ _ false (4 * n) (by omega),
                List.getD_append_right fp₀ _ false (4 * n + 1) (by omega),
                List.getD_append_right fp₀ _ false (4 * n + 3) (by omega),
                List.getD_append_right fp₀ _ false (4 * n + 2) (by omega)]
            simp [hfp₀_len]
          · simp [hv_eq, r1IsPos] at hv
          · simp [hv_eq, r1IsPos] at hv
        have hb_val : isValidLeeGen M'.crossings (b.1, b.2.1) = true := by
          have hb1_lp : b.1 = v₀ ++ [r1SurvBit v] := by simp [b, hsurv]
          rw [hb1_lp]
          apply (hc_v₀.2.2.2.2.2.2.2.2.2.1 b.2.1).mpr
          refine ⟨by rwa [hb_take], by simp [b, hfp₀_len, hsuf_len]; omega, ?_, ?_, ?_⟩
          · rw [hb_suf_props.1, hb_suf_props.2.1]
          · rw [hb_suf_props.2.2.1, hb_pExit]
          · rw [hb_suf_props.2.2.2, hb_pExit]
        have hb_cont : C₀.gens.contains b = true := (hC₀_mem b).mpr ⟨hb_val, hdl3⟩
        have hb_isB : piv₁.isB b = true := by
          apply (hIsB b hb_cont).mpr
          refine ⟨?_, fun _ => hb_suf_props.1⟩
          change (v₀ ++ [false]).drop n = [false]
          simp [hv₀_len]
        have hm := hMate b hb_cont hb_isB
        have hm_eq_d : piv₁.mate b = d := by
          rcases hm_p : piv₁.mate b with ⟨m1, m21, m22⟩
          rcases d with ⟨d1, d21, d22⟩
          have heq1 : m1 = d1 := by
            have h := hm.2.2.1
            rw [hm_p] at h
            dsimp [b] at h hd1_eq ⊢
            have hbt : (v₀ ++ [false]).take n = v₀ := by
              simp [hv₀_len]
            rw [h, hbt, hd1_eq]
          have heq3 : m22 = d22 := by
            have h := hm.2.2.2.1
            rw [hm_p] at h
            exact h
          have heq2 : m21 = d21 := by
            have hmlen : m21.length = 4 * (n + 1) := by
              have h := hm.2.2.2.2.1; rw [hm_p] at h; exact h
            apply List.ext_getElem (hmlen.trans hdl2.symm)
            intro p hp1 hp2
            rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2]
            by_cases hp : p < 4 * n
            · have h := hm.2.2.2.2.2.1 p hp
              rw [hm_p] at h
              dsimp [b] at h
              rw [h, List.getD_append fp₀ suf false p (by omega),
                  hTake_getD d21 (4 * n) p hp]
            · have hp_ub : p < 4 * (n + 1) := hp1.trans_eq hmlen
              have hj_lt : p - 4 * n < 4 := by omega
              have hp_eq : p = 4 * n + (p - 4 * n) := by omega
              have h := hm.2.2.2.2.2.2.1 hv (p - 4 * n) hj_lt
              rw [hm_p, ← hp_eq] at h
              dsimp at h
              rw [h, hb_pExit, hp_eq]
              exact (hd_4nj (p - 4 * n) hj_lt).symm
          rw [heq1, heq2, heq3]
        refine ⟨b, List.contains_iff_mem.mp hb_cont, ?_⟩
        simp [hb_isB, hm_eq_d]
      · have hv_false : r1IsPos v = false := Bool.eq_false_iff.mpr hv
        have hsurv : r1SurvBit v = true := by simp [r1SurvBit, hv_false]
        have hnsurv : (!r1SurvBit v) = false := by simp [hsurv]
        have hd1_lp : d.1 = v₀ ++ [r1SurvBit v] := by rw [hsurv]; exact hd1_eq
        rw [hd1_lp] at hd_valid
        rcases (hc_v₀.2.2.2.2.2.2.2.2.2.1 d.2.1).mp hd_valid with
          ⟨hd_base, _, hd_lp2_eq, hd_epEx, hd_epEn⟩
        have hd_lp_f : d.2.1.getD lp false = false := hd_neg_lp hv_false
        have hd_lp2_f : d.2.1.getD lp2 false = false := hd_lp2_eq.symm.trans hd_lp_f
        let suf : List Bool := [β, β, β, β]
        let b : LinkLeeGen := (v₀ ++ [false], fp₀ ++ suf, d.2.2)
        have hb_take : b.2.1.take (4 * n) = fp₀ := by simp [b, hfp₀_len]
        have hb_pExit : b.2.1.getD pExit false = β := by
          change (fp₀ ++ suf).getD pExit false = β
          rw [List.getD_append fp₀ suf false pExit (by omega),
              hTake_getD d.2.1 (4 * n) pExit hpExit_lt]
        have hb_4nj : ∀ j < 4, b.2.1.getD (4 * n + j) false = β := by
          intro j hj
          change (fp₀ ++ [β, β, β, β]).getD (4 * n + j) false = β
          rw [List.getD_append_right fp₀ _ false (4 * n + j) (by omega)]
          have hsub : 4 * n + j - fp₀.length = j := by omega
          rw [hsub]
          rcases j with _ | _ | _ | _ | j
          · rfl
          · rfl
          · rfl
          · rfl
          · omega
        have hb_val : isValidLeeGen M'.crossings (b.1, b.2.1) = true := by
          have hb1_mg : b.1 = v₀ ++ [!r1SurvBit v] := by simp [b, hnsurv]
          rw [hb1_mg]
          apply (hc_v₀.2.2.2.2.2.2.2.2.2.2 b.2.1).mpr
          refine ⟨by rwa [hb_take], by simp [b, hfp₀_len, suf]; omega, ?_⟩
          intro j hj
          rw [hb_4nj j hj, hb_pExit]
        have hb_cont : C₀.gens.contains b = true := (hC₀_mem b).mpr ⟨hb_val, hdl3⟩
        have hb_isB : piv₁.isB b = true := by
          apply (hIsB b hb_cont).mpr
          refine ⟨?_, fun hvt => by simp [hv_false] at hvt⟩
          change (v₀ ++ [false]).drop n = [false]
          simp [hv₀_len]
        have hm := hMate b hb_cont hb_isB
        have hm_eq_d : piv₁.mate b = d := by
          rcases hm_p : piv₁.mate b with ⟨m1, m21, m22⟩
          rcases d with ⟨d1, d21, d22⟩
          have heq1 : m1 = d1 := by
            have h := hm.2.2.1
            rw [hm_p] at h
            dsimp [b] at h hd1_eq ⊢
            have hbt : (v₀ ++ [false]).take n = v₀ := by
              simp [hv₀_len]
            rw [h, hbt, hd1_eq]
          have heq3 : m22 = d22 := by
            have h := hm.2.2.2.1; rw [hm_p] at h; exact h
          have heq2 : m21 = d21 := by
            have hmlen : m21.length = 4 * (n + 1) := by
              have h := hm.2.2.2.2.1; rw [hm_p] at h; exact h
            apply List.ext_getElem (hmlen.trans hdl2.symm)
            intro p hp1 hp2
            rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2]
            by_cases hp : p < 4 * n
            · have h := hm.2.2.2.2.2.1 p hp
              rw [hm_p] at h
              dsimp [b] at h
              rw [h, List.getD_append fp₀ suf false p (by omega),
                  hTake_getD d21 (4 * n) p hp]
            · have hp_ub : p < 4 * (n + 1) := hp1.trans_eq hmlen
              have ⟨h_mlp, h_mlp2, h_mepEx, h_mepEn⟩ := hm.2.2.2.2.2.2.2 hv_false
              rw [hm_p] at h_mlp h_mlp2 h_mepEx h_mepEn
              dsimp at h_mlp h_mlp2 h_mepEx h_mepEn
              rcases hFourExh p (by omega) hp_ub with rfl | rfl | rfl | rfl
              · rw [h_mlp, hd_lp_f]
              · rw [h_mlp2, hd_lp2_f]
              · rw [h_mepEx, hb_pExit, hd_epEx]
              · rw [h_mepEn, hb_pExit, hd_epEn]
          rw [heq1, heq2, heq3]
        refine ⟨b, List.contains_iff_mem.mp hb_cont, ?_⟩
        simp [hb_isB, hm_eq_d]

  have hRemChar : ∀ g : LinkLeeGen,
      (remGens C₀ piv₁).contains g = true ↔
        C₀.gens.contains g = true ∧
        g.1.drop n = [r1SurvBit v] ∧
        g.2.1.getD lp false = r1SurvBit v := by
    intro g
    change (C₀.gens.filter (fun x => !piv₁.isB x && !isPivotD C₀ piv₁ x)).contains g = true ↔ _
    rw [List.contains_iff_mem, List.mem_filter]
    by_cases hg : C₀.gens.contains g = true
    · have hg_mem : g ∈ C₀.gens := List.contains_iff_mem.mp hg
      have ⟨hgl1, _, _⟩ := hC₀_len g hg
      have hB_iff := hIsB g hg
      have hD_iff := hIsD g hg
      rw [hDrop1_iff g.1 false hgl1] at hB_iff
      rw [hDrop1_iff g.1 true hgl1] at hD_iff
      rw [hDrop1_iff g.1 (r1SurvBit v) hgl1]
      simp only [hg_mem, hg, true_and, Bool.and_eq_true, Bool.not_eq_true']
      have hB_f : piv₁.isB g = false ↔
          ¬ (g.1.getD n false = false ∧ (r1IsPos v = true → g.2.1.getD lp false = true)) := by
        rw [← Bool.not_eq_true, hB_iff]
      have hD_f : isPivotD C₀ piv₁ g = false ↔
          ¬ (g.1.getD n false = true ∧ (r1IsPos v = false → g.2.1.getD lp false = false)) := by
        rw [← Bool.not_eq_true, hD_iff]
      rw [hB_f, hD_f]
      unfold r1SurvBit
      cases hv : r1IsPos v <;> cases hgn : g.1.getD n false <;> cases hglp : g.2.1.getD lp false <;> simp
    · have hg_not_mem : g ∉ C₀.gens := fun hm => hg (List.contains_iff_mem.mpr hm)
      simp [hg_not_mem]

  have hPiv₁ : ValidBlockPivot C₀ piv₁ := by
    refine ⟨?_, hMateInj, ?_⟩
    · intro b hb hbB
      have hm := hMate b hb hbB
      have ⟨hbl1, _, _⟩ := hC₀_len b hb
      have ⟨hb_drop, hb_pos_lp⟩ := (hIsB b hb).mp hbB
      have ⟨hv₀_len, _, hb1_eq⟩ := hSplit1 b.1 hbl1
      rw [(hDrop1_iff b.1 false hbl1).mp hb_drop] at hb1_eq
      set v₀ := b.1.take n
      have hhom : C₀.homGr (piv₁.mate b) = C₀.homGr b + 1 := by
        rw [hC₀_def]; dsimp only [linkComplexOf, linkLeeHomGrading]
        unfold leeHomGrading
        rw [hm.2.2.1, hb1_eq, List.filter_append, List.filter_append]
        simp only [List.filter, List.length_append, List.length_cons, List.length_nil]
        omega
      have hpgr : leePGrading M'.crossings ((piv₁.mate b).1, (piv₁.mate b).2.1) =
          leePGrading M'.crossings (b.1, b.2.1) - 1 := by
        have hBaseMap :
            (circleRepsFlat M.crossings v₀).map
              (fun p => if (piv₁.mate b).2.1.getD p false then (1 : ℤ) else -1) =
            (circleRepsFlat M.crossings v₀).map
              (fun p => if b.2.1.getD p false then (1 : ℤ) else -1) := by
          apply List.map_congr_left
          intro p hp_mem
          have hp_lt : p < 4 * n := by
            have h := List.mem_range.mp (List.mem_of_mem_filter hp_mem)
            omega
          rw [hm.2.2.2.2.2.1 p hp_lt]
        have hc_v₀ := hCirc v₀ hv₀_len
        have hreps_lp := hc_v₀.2.2.2.2.1
        have hreps_mg := hc_v₀.2.2.2.2.2.2.2.1
        unfold leePGrading
        dsimp only
        by_cases hv : r1IsPos v = true
        · have hsurv : r1SurvBit v = false := by simp [r1SurvBit, hv]
          have hnsurv : (!r1SurvBit v) = true := by simp [hsurv]
          have hb_lp_eq : b.1 = v₀ ++ [r1SurvBit v] := by rw [hsurv]; exact hb1_eq
          have hm_mg_eq : (piv₁.mate b).1 = v₀ ++ [!r1SurvBit v] := by rw [hnsurv]; exact hm.2.2.1
          rw [hb_lp_eq, hm_mg_eq, hreps_lp, hreps_mg,
              List.map_append, List.sum_append, hBaseMap]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            hb_pos_lp hv, ite_true, add_zero]
          omega
        · have hv_false : r1IsPos v = false := Bool.eq_false_iff.mpr hv
          have hsurv : r1SurvBit v = true := by simp [r1SurvBit, hv_false]
          have hnsurv : (!r1SurvBit v) = false := by simp [hsurv]
          have hb_mg_eq : b.1 = v₀ ++ [!r1SurvBit v] := by rw [hnsurv]; exact hb1_eq
          have hm_lp_eq : (piv₁.mate b).1 = v₀ ++ [r1SurvBit v] := by rw [hsurv]; exact hm.2.2.1
          have hm_lp_f : (piv₁.mate b).2.1.getD lp false = false := (hm.2.2.2.2.2.2.2 hv_false).1
          rw [hb_mg_eq, hm_lp_eq, hreps_mg, hreps_lp,
              List.map_append, List.sum_append, hBaseMap]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            hm_lp_f, Bool.false_eq_true, ite_false, add_zero]
          omega
      have hqgr : C₀.qGr (piv₁.mate b) = C₀.qGr b := by
        have hhom' : linkLeeHomGrading M' (piv₁.mate b).1 = linkLeeHomGrading M' b.1 + 1 := hhom
        rw [hC₀_def]; dsimp only [linkComplexOf]
        unfold linkLeeQuantumGrading linkLeePGrading
        rw [hm.2.2.2.1, hpgr, hhom']
        omega
      have hsgn : piv₁.sgn b = 1 ∨ piv₁.sgn b = -1 := by
        rw [hpiv₁_def]; dsimp only [r1Pivot]
        unfold koszulSignInt
        dsimp only
        split_ifs <;> simp
      exact ⟨hm.1, hm.2.1, hhom, hqgr, hsgn⟩
    · have hDeltaSum : ∀ (L : List LinkLeeGen) (a : LinkLeeGen) (F : LinkLeeGen → ℚ),
          L.Nodup → a ∈ L →
          (L.map (fun g => deltaLeeGen a g * F g)).sum = F a := by
        intro L a F hnd ha
        induction L with
        | nil => cases ha
        | cons hd tl ih =>
            rcases List.nodup_cons.mp hnd with ⟨hhd_not, htl_nd⟩
            rcases List.mem_cons.mp ha with h_eq | htl_mem
            · subst h_eq
              have hzero : (tl.map (fun g => deltaLeeGen a g * F g)).sum = 0 := by
                have hmap0 : tl.map (fun g => deltaLeeGen a g * F g) =
                    tl.map (fun _ => (0 : ℚ)) := by
                  apply List.map_congr_left
                  intro g hg
                  have hne : g ≠ a := fun heq => hhd_not (heq ▸ hg)
                  simp [deltaLeeGen, hne]
                rw [hmap0]
                clear hnd ha hhd_not htl_nd ih hmap0
                induction tl with
                | nil => rfl
                | cons _ _ _ => simp
              rw [List.map_cons, List.sum_cons, hzero, add_zero]
              simp [deltaLeeGen]
            · have hne : hd ≠ a := fun heq => hhd_not (heq ▸ htl_mem)
              simp only [List.map_cons, List.sum_cons, deltaLeeGen,
                ite_eq_right_iff.mpr (fun h => False.elim (hne h)), zero_mul, zero_add]
              exact ih htl_nd htl_mem
      intro b₁ b₂ hb₁ hb₂ hB₁ hB₂
      set m₂ := piv₁.mate b₂
      have hm₂ := hMate b₂ hb₂ hB₂
      rw [hC₀_def]; dsimp only [linkComplexOf]
      unfold linkLeeDiff
      have hm₂_cont : (allValidLinkLeeGens M').contains m₂ = true := by
        have h := hm₂.1; rw [hC₀_def] at h; exact h
      have hb₁_mem_all : b₁ ∈ allValidLinkLeeGens M' := by
        have h := List.contains_iff_mem.mp hb₁; rw [hC₀_def] at h; exact h
      have hall_nd : (allValidLinkLeeGens M').Nodup := by
        have h := hC₀_nodup; rw [hC₀_def] at h; exact h
      rw [hm₂_cont]
      simp only [ite_true]
      rw [hDeltaSum (allValidLinkLeeGens M') b₁
        (fun g => (linkLeeDiffCoeffInt M' g m₂ : ℚ)) hall_nd hb₁_mem_all]
      unfold linkLeeDiffCoeffInt
      by_cases hff : b₁.2.2 = m₂.2.2
      · have hbeq_ff : (b₁.2.2 == m₂.2.2) = true := beq_iff_eq.mpr hff
        rw [hbeq_ff]
        simp only [ite_true]
        have hb₁_val : isValidLeeGen M'.crossings (b₁.1, b₁.2.1) = true := ((hC₀_mem b₁).mp hb₁).1
        unfold leeDiffCoeffInt
        rw [hb₁_val]
        simp only [ite_true]
        have ⟨h1_l1, _, _⟩ := hC₀_len b₁ hb₁
        have ⟨h2_l1, _, _⟩ := hC₀_len b₂ hb₂
        have ⟨hb₁_drop, _⟩ := (hIsB b₁ hb₁).mp hB₁
        have ⟨hv₀₁_len, _, hb₁_1⟩ := hSplit1 b₁.1 h1_l1
        have hbn₁_false : b₁.1.getD n false = false := (hDrop1_iff b₁.1 false h1_l1).mp hb₁_drop
        rw [hbn₁_false] at hb₁_1
        set v₀₁ := b₁.1.take n
        have hv₀₂_len : (b₂.1.take n).length = n := by simp [h2_l1]
        have hm₂_n_true : m₂.1.getD n false = true := by
          rw [hm₂.2.2.1, List.getD_append_right _ _ false n (by omega)]
          simp [hv₀₂_len]
        have hRangeZero :
            ((List.range n).map
              (fun r => leeEdgeCoeffInt M'.crossings (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) r)).sum = 0 := by
          have hmap0 :
              (List.range n).map
                (fun r => leeEdgeCoeffInt M'.crossings (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) r) =
              (List.range n).map (fun _ => (0 : ℤ)) := by
            apply List.map_congr_left
            intro r hr_mem
            have hr : r < n := List.mem_range.mp hr_mem
            unfold leeEdgeCoeffInt
            dsimp only
            cases hbr : b₁.1.getD r false
            · simp only [Bool.false_eq_true, ite_false]
              have hset_n : (b₁.1.set r true).getD n false = false := by
                rw [hb₁_1, List.set_append_left r true (by omega)]
                have hlen_s : (v₀₁.set r true).length = n := by simp [hv₀₁_len]
                rw [List.getD_append_right _ _ false n (by omega)]
                simp [hlen_s]
              have hneq_pair : ∀ fp : List Bool,
                  ((m₂.1, m₂.2.1) == (b₁.1.set r true, fp)) = false := by
                intro fp
                apply Bool.eq_false_iff.mpr
                intro hc
                have heq := beq_iff_eq.mp hc
                have h1 := congrArg (fun p : LeeGen => p.1.getD n false) heq
                dsimp at h1
                rw [hm₂_n_true, hset_n] at h1
                cases h1
              simp only [hneq_pair, Bool.false_eq_true, ite_false, add_zero]
              split_ifs <;> rfl
            · rfl
          rw [hmap0]
          induction (List.range n) with
          | nil => rfl
          | cons _ _ _ => simp
        have hRangeSplit : List.range M'.crossings.length = List.range n ++ [n] := by
          rw [hD'_len, List.range_succ]
        rw [hRangeSplit, List.map_append, List.sum_append, hRangeZero, zero_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hPairEq : ∀ (vc fpc : List Bool),
            vc = (piv₁.mate b₁).1 → fpc = (piv₁.mate b₁).2.1 →
            ((m₂.1, m₂.2.1) == (vc, fpc)) = decide (b₁ = b₂) := by
          intro vc fpc hvc hfpc
          subst hvc hfpc
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq, decide_eq_true_iff]
          constructor
          · intro hp_eq
            rcases Prod.mk.inj hp_eq with ⟨h1, h2⟩
            have hm₁_22 : (piv₁.mate b₁).2.2 = b₁.2.2 := by rw [hpiv₁_def]; rfl
            have h3 : m₂.2.2 = (piv₁.mate b₁).2.2 := hff.symm.trans hm₁_22.symm
            have hm_full : piv₁.mate b₁ = m₂ := by
              rcases hp1 : piv₁.mate b₁ with ⟨x1, y1, z1⟩
              rcases hp2 : m₂ with ⟨x2, y2, z2⟩
              rw [hp1, hp2] at h1 h2 h3
              dsimp at h1 h2 h3
              rw [h1, h2, h3]
            exact hMateInj b₁ b₂ hb₁ hb₂ hB₁ hB₂ hm_full
          · rintro rfl
            rfl
        have hsc_4n : sameCircleFlat M'.crossings b₁.1 (4 * n) (4 * n + 2) = !r1IsPos v := by
          rw [hb₁_1]
          exact (hCirc v₀₁ hv₀₁_len).2.2.2.2.2.2.2.2.1
        unfold leeEdgeCoeffInt
        dsimp only
        rw [hbn₁_false]
        simp only [Bool.false_eq_true, ite_false]
        rw [hsc_4n, hD'_len]
        have hset1_eq : b₁.1.set n true = v₀₁ ++ [true] := by
          rw [hb₁_1, List.set_append_right n true (by omega)]
          simp [hv₀₁_len]
        have hm1_fst : b₁.1.set n true = (piv₁.mate b₁).1 := by rw [hpiv₁_def]; rfl
        have hsgn_eq : (koszulSignInt b₁.1 n : ℚ) = piv₁.sgn b₁ := by
          rw [hpiv₁_def]; rfl
        have hc_v₀₁ := hCirc v₀₁ hv₀₁_len
        rcases hv_eq : v with _ | _ | _ | _
        · simp only [r1IsPos, Bool.not_true, Bool.not_false, ite_true]
          have hm1_snd :
              setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n))
                (b₁.2.1.getD (4 * n) false == b₁.2.1.getD (4 * n + 2) false) b₁.2.1 =
              (piv₁.mate b₁).2.1 := by
            rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]
          rw [hPairEq _ _ hm1_fst hm1_snd]
          by_cases h_eq : b₁ = b₂
          · simp [← h_eq, hsgn_eq]
          · simp [h_eq]
        · simp only [r1IsPos, Bool.not_true, Bool.not_false, ite_true]
          have hm1_snd :
              setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n))
                (b₁.2.1.getD (4 * n) false == b₁.2.1.getD (4 * n + 2) false) b₁.2.1 =
              (piv₁.mate b₁).2.1 := by
            rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]
          rw [hPairEq _ _ hm1_fst hm1_snd]
          by_cases h_eq : b₁ = b₂
          · simp [← h_eq, hsgn_eq]
          · simp [h_eq]
        · have hv_false : r1IsPos v = false := by simp [hv_eq, r1IsPos]
          have hsurv : r1SurvBit v = true := by simp [hv_eq, r1SurvBit, r1IsPos]
          have hlp_val : lp = 4 * n + 1 := by simp [hlp_def, hv_eq, r1LoopPort]
          have hm₂_lp_f : m₂.2.1.getD lp false = false := (hm₂.2.2.2.2.2.2.2 hv_false).1
          have hc2_lp : (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)).contains lp = true := by
            have hv_lp_eq : b₁.1.set n true = v₀₁ ++ [r1SurvBit v] := by rw [hsurv]; exact hset1_eq
            rw [hv_lp_eq, ← hlp_val]
            exact (hc_v₀₁.1 lp).mpr (Or.inl rfl)
          have hc1_lp_f : (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)).contains lp = false := by
            apply Bool.eq_false_iff.mpr
            intro hc1
            have hv_lp_eq : b₁.1.set n true = v₀₁ ++ [r1SurvBit v] := by rw [hsurv]; exact hset1_eq
            rw [hv_lp_eq] at hc1
            have hsym := ((hCircPropsM' (v₀₁ ++ [r1SurvBit v]) (4 * n) (by omega)).2.2.2.1 lp hc1).2
            rcases (hc_v₀₁.1 (4 * n)).mp hsym with heq | heq
            · omega
            · have hlp2_val : lp2 = 4 * n + 2 := by simp [hlp2_def, hv_eq, r1LoopPort2]
              omega
          simp only [r1IsPos, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]
          cases hb0 : b₁.2.1.getD (4 * n) false
          · simp only [Bool.false_eq_true, ite_false]
            have hm1_snd :
                setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) false
                  (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) false b₁.2.1) =
                (piv₁.mate b₁).2.1 := by
              rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]; dsimp only; rw [← hn_def, hb0]
            have hfout2_ne :
                ((m₂.1, m₂.2.1) ==
                  (b₁.1.set n true,
                   setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) true
                     (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) true b₁.2.1))) =
                false := by
              apply Bool.eq_false_iff.mpr; intro hc
              have heq := beq_iff_eq.mp hc
              have h := congrArg (fun p : LeeGen => p.2.getD lp false) heq
              dsimp at h
              rw [hm₂_lp_f, hSetLabel_getD (n + 1) _ _ _ lp hlp_lt,
                  hSetLabel_getD (n + 1) _ _ _ lp hlp_lt, hc1_lp_f, hc2_lp] at h
              cases h
            rw [hPairEq _ _ hm1_fst hm1_snd, hfout2_ne]
            by_cases h_eq : b₁ = b₂
            · simp [← h_eq, hsgn_eq]
            · simp [h_eq]
          · simp only [ite_true]
            have hm1_snd :
                setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) true
                  (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) false b₁.2.1) =
                (piv₁.mate b₁).2.1 := by
              rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]; dsimp only; rw [← hn_def, hb0]
            have hfout2_ne :
                ((m₂.1, m₂.2.1) ==
                  (b₁.1.set n true,
                   setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) false
                     (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) true b₁.2.1))) =
                false := by
              apply Bool.eq_false_iff.mpr; intro hc
              have heq := beq_iff_eq.mp hc
              have h := congrArg (fun p : LeeGen => p.2.getD lp false) heq
              dsimp at h
              rw [hm₂_lp_f, hSetLabel_getD (n + 1) _ _ _ lp hlp_lt,
                  hSetLabel_getD (n + 1) _ _ _ lp hlp_lt, hc1_lp_f, hc2_lp] at h
              cases h
            rw [hPairEq _ _ hm1_fst hm1_snd, hfout2_ne]
            by_cases h_eq : b₁ = b₂
            · simp [← h_eq, hsgn_eq]
            · simp [h_eq]
        · have hv_false : r1IsPos v = false := by simp [hv_eq, r1IsPos]
          have hsurv : r1SurvBit v = true := by simp [hv_eq, r1SurvBit, r1IsPos]
          have hlp_val : lp = 4 * n := by simp [hlp_def, hv_eq, r1LoopPort]
          have hm₂_lp_f : m₂.2.1.getD lp false = false := (hm₂.2.2.2.2.2.2.2 hv_false).1
          have hc1_lp : (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)).contains lp = true := by
            have hv_lp_eq : b₁.1.set n true = v₀₁ ++ [r1SurvBit v] := by rw [hsurv]; exact hset1_eq
            rw [hv_lp_eq, ← hlp_val]
            exact (hc_v₀₁.1 lp).mpr (Or.inl rfl)
          simp only [r1IsPos, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]
          cases hb0 : b₁.2.1.getD (4 * n) false
          · simp only [Bool.false_eq_true, ite_false]
            have hm1_snd :
                setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) false
                  (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) false b₁.2.1) =
                (piv₁.mate b₁).2.1 := by
              rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]; dsimp only; rw [← hn_def, hb0]
            have hfout2_ne :
                ((m₂.1, m₂.2.1) ==
                  (b₁.1.set n true,
                   setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) true
                     (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) true b₁.2.1))) =
                false := by
              apply Bool.eq_false_iff.mpr; intro hc
              have heq := beq_iff_eq.mp hc
              have h := congrArg (fun p : LeeGen => p.2.getD lp false) heq
              dsimp at h
              rw [hm₂_lp_f, hSetLabel_getD (n + 1) _ _ _ lp hlp_lt, hc1_lp] at h
              cases h
            rw [hPairEq _ _ hm1_fst hm1_snd, hfout2_ne]
            by_cases h_eq : b₁ = b₂
            · simp [← h_eq, hsgn_eq]
            · simp [h_eq]
          · simp only [ite_true]
            have hm1_snd :
                setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) false
                  (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) true b₁.2.1) =
                (piv₁.mate b₁).2.1 := by
              rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [hv_eq]; dsimp only; rw [← hn_def, hb0]
            have hfout1_ne :
                ((m₂.1, m₂.2.1) ==
                  (b₁.1.set n true,
                   setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n)) true
                     (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (b₁.1.set n true) (4 * n + 1)) false b₁.2.1))) =
                false := by
              apply Bool.eq_false_iff.mpr; intro hc
              have heq := beq_iff_eq.mp hc
              have h := congrArg (fun p : LeeGen => p.2.getD lp false) heq
              dsimp at h
              rw [hm₂_lp_f, hSetLabel_getD (n + 1) _ _ _ lp hlp_lt, hc1_lp] at h
              cases h
            rw [hfout1_ne, hPairEq _ _ hm1_fst hm1_snd]
            by_cases h_eq : b₁ = b₂
            · simp [← h_eq, hsgn_eq]
            · simp [h_eq]
      · have hbeq_ff : (b₁.2.2 == m₂.2.2) = false :=
          Bool.eq_false_iff.mpr (fun hc => hff (beq_iff_eq.mp hc))
        have hne_b : b₁ ≠ b₂ := by
          rintro rfl
          exact hff hm₂.2.2.2.1.symm
        rw [hbeq_ff]
        simp [hne_b]

  have hExt₁ : PivotPreservesExtColor M' C₀ extP piv₁ := by
    have hSumZero : ∀ (L : List LinkLeeGen) (f : LinkLeeGen → ℚ),
        (∀ g ∈ L, f g = 0) → (L.map f).sum = 0 := by
      intro L f hz0
      induction L with
      | nil => rfl
      | cons hd tl ih =>
          rw [List.map_cons, List.sum_cons, hz0 hd (by simp),
              ih (fun g hg => hz0 g (by simp [hg])), add_zero]
    have hSumSmul : ∀ (c : ℚ) (L : List LinkLeeGen) (f : LinkLeeGen → ℚ),
        (L.map (fun g => c * f g)).sum = c * (L.map f).sum := by
      intro c L f
      induction L with
      | nil => simp
      | cons hd tl ih => simp [mul_add, ih]
    have hFilterSum : ∀ (L : List LinkLeeGen) (p : LinkLeeGen → Bool) (f : LinkLeeGen → ℚ),
        ((L.filter p).map f).sum = (L.map (fun g => if p g then f g else 0)).sum := by
      intro L p f
      induction L with
      | nil => rfl
      | cons hd tl ih =>
          cases hphd : p hd <;> simp [List.filter, hphd, ih]
    have hSigmaResDiv : ∀ (w : List Bool) (p : ℕ), (sigmaResFlat w p) / 4 = p / 4 := by
      intro w p
      have hmod4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hmod4 with hm | hm | hm | hm <;>
        cases hw : w.getD (p / 4) false <;>
        (unfold sigmaResFlat; dsimp only; rw [hm, hw]; simp only [Bool.false_eq_true, ite_false, ite_true]; omega)
    have hSigmaResLt : ∀ (w : List Bool) (k p : ℕ),
        p < 4 * k → sigmaResFlat w p < 4 * k := by
      intro w k p hp
      have hmod4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hmod4 with hm | hm | hm | hm <;>
        cases hw : w.getD (p / 4) false <;>
        (unfold sigmaResFlat; dsimp only; rw [hm, hw]; simp only [Bool.false_eq_true, ite_false, ite_true]; omega)
    have hSigmaResInv : ∀ (w : List Bool) (p : ℕ),
        sigmaResFlat w (sigmaResFlat w p) = p := by
      intro w p
      have hmod4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hmod4 with hm | hm | hm | hm <;>
        cases hw : w.getD (p / 4) false
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 1 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 1) % 4 = 1 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [Bool.false_eq_true, ite_false]; omega
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 3 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 3) % 4 = 3 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [ite_true]; omega
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 0 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 0) % 4 = 0 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [Bool.false_eq_true, ite_false]; omega
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 2 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 2) % 4 = 2 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [ite_true]; omega
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 3 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 3) % 4 = 3 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [Bool.false_eq_true, ite_false]; omega
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 1 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 1) % 4 = 1 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [ite_true]; omega
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 2 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 2) % 4 = 2 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [Bool.false_eq_true, ite_false]; omega
      · have h1 : sigmaResFlat w p = 4 * (p / 4) + 0 := by
          unfold sigmaResFlat; dsimp only; rw [hm, hw]; rfl
        have hd : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hmd : (4 * (p / 4) + 0) % 4 = 0 := by omega
        rw [h1]; unfold sigmaResFlat; dsimp only; rw [hd, hmd, hw]; simp only [ite_true]; omega
    have hSigmaResBaseEq : ∀ (v₀ : List Bool) (b₁ b₂ : Bool) (p : ℕ),
        v₀.length = n → p < 4 * n →
        sigmaResFlat (v₀ ++ [b₁]) p = sigmaResFlat (v₀ ++ [b₂]) p := by
      intro v₀ b₁ b₂ p hv₀_len hp
      have hr : p / 4 < v₀.length := by omega
      unfold sigmaResFlat
      dsimp only
      rw [List.getD_append v₀ [b₁] false (p / 4) hr,
          List.getD_append v₀ [b₂] false (p / 4) hr]
    have hInvSwap : ∀ (τ : ℕ → ℕ),
        (∀ p < 4 * M'.crossings.length, τ p < 4 * M'.crossings.length ∧ τ (τ p) = p) →
        τ lp = lp2 → τ lp2 = lp →
        ∀ p < 4 * M'.crossings.length, (τ p = lp ∨ τ p = lp2) ↔ (p = lp ∨ p = lp2) := by
      intro τ hτ h12 h21 p hp
      constructor
      · intro htp
        have hinv := (hτ p hp).2
        rcases htp with h_eq | h_eq
        · right; rw [← hinv, h_eq, h12]
        · left; rw [← hinv, h_eq, h21]
      · rintro (rfl | rfl)
        · exact Or.inr h12
        · exact Or.inl h21

    intro κPort κFree z _ hz_ext
    constructor
    · intro v_col cPort cFree hcInv hDis
      set vec := leeStateVec M' v_col cPort cFree
      set rem₁ := remGens C₀ piv₁
      by_cases hSlice : v_col.length = n + 1 ∧ v_col.drop n = [r1SurvBit v]
      · rcases hSlice with ⟨hv_len, hv_drop⟩
        have ⟨hv₀_len, _, hv_eq⟩ := hSplit1 v_col hv_len
        rw [(hDrop1_iff v_col (r1SurvBit v) hv_len).mp hv_drop] at hv_eq
        set v₀ := v_col.take n
        let cPort_b := fun (b₀ : Bool) (p : ℕ) =>
          if p = lp ∨ p = lp2 then b₀ else cPort p
        have hArcInv_τ : ∀ p < 4 * M'.crossings.length,
            sigmaArcFlat M'.crossings p < 4 * M'.crossings.length ∧
            sigmaArcFlat M'.crossings (sigmaArcFlat M'.crossings p) = p :=
          fun p hp => ⟨(hArcPropsM' p hp).1, (hArcPropsM' p hp).2.2.2.2.1⟩
        have hResInv_τ : ∀ p < 4 * M'.crossings.length,
            sigmaResFlat v_col p < 4 * M'.crossings.length ∧
            sigmaResFlat v_col (sigmaResFlat v_col p) = p :=
          fun p hp => ⟨hSigmaResLt v_col M'.crossings.length p hp, hSigmaResInv v_col p⟩
        have ⟨hRes_lp_local, _⟩ := hResLocal v₀ hv₀_len
        have hRes_lp_swap1 : sigmaResFlat v_col lp = lp2 := by
          rw [hv_eq]; exact hRes_lp_local.1
        have hRes_lp_swap2 : sigmaResFlat v_col lp2 = lp := by
          rw [hv_eq]; exact hRes_lp_local.2.1
        have hcInv_b : ∀ (b₀ : Bool), ∀ p < 4 * M'.crossings.length,
            cPort_b b₀ (sigmaArcFlat M'.crossings p) = cPort_b b₀ p ∧
            cPort_b b₀ (sigmaResFlat v_col p) = cPort_b b₀ p := by
          intro b₀ p hp
          have hsw1 := hInvSwap (sigmaArcFlat M'.crossings) hArcInv_τ hArc_lp hArc_lp2 p hp
          have hsw2 := hInvSwap (sigmaResFlat v_col) hResInv_τ hRes_lp_swap1 hRes_lp_swap2 p hp
          dsimp only [cPort_b]
          constructor
          · by_cases hmem : p = lp ∨ p = lp2
            · simp [hsw1.mpr hmem, hmem]
            · have hn_arc : ¬ (sigmaArcFlat M'.crossings p = lp ∨ sigmaArcFlat M'.crossings p = lp2) :=
                fun hc => hmem (hsw1.mp hc)
              simp [hn_arc, hmem, (hcInv p hp).1]
          · by_cases hmem : p = lp ∨ p = lp2
            · simp [hsw2.mpr hmem, hmem]
            · have hn_res : ¬ (sigmaResFlat v_col p = lp ∨ sigmaResFlat v_col p = lp2) :=
                fun hc => hmem (hsw2.mp hc)
              simp [hn_res, hmem, (hcInv p hp).2]
        have hDis_b : ∀ (b₀ : Bool),
            (∃ p ∈ extP, cPort_b b₀ p ≠ κPort p) ∨
            (∃ u < M'.numFree, cFree u ≠ κFree u) := by
          intro b₀
          rcases hDis with ⟨p, hp_ext, hp_ne⟩ | hFreeDis
          · left
            refine ⟨p, hp_ext, ?_⟩
            have hp_lt : p < 4 * n := by rw [hextP_def] at hp_ext; exact List.mem_range.mp hp_ext
            have hnot : ¬ (p = lp ∨ p = lp2) := by rintro (rfl | rfl) <;> omega
            dsimp only [cPort_b]
            simp [hnot, hp_ne]
          · exact Or.inr hFreeDis
        set vec_T := leeStateVec M' v_col (cPort_b true) cFree
        set vec_F := leeStateVec M' v_col (cPort_b false) cFree
        have hZT : innerLinkLee M' vec_T z = 0 :=
          hz_ext v_col (cPort_b true) cFree (hcInv_b true) (hDis_b true)
        have hZF : innerLinkLee M' vec_F z = 0 :=
          hz_ext v_col (cPort_b false) cFree (hcInv_b false) (hDis_b false)
        have hreps_lp : circleRepsFlat M'.crossings v_col = circleRepsFlat M.crossings v₀ ++ [lp] := by
          rw [hv_eq]
          exact (hCirc v₀ hv₀_len).2.2.2.2.1
        have hVecEval : ∀ g ∈ C₀.gens, g.1 = v_col →
            let P₀ := ((circleRepsFlat M.crossings v₀).map (fun p =>
              if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod
            let F₀ := ((List.range M'.numFree).map (fun u =>
              if (!cFree u) && g.2.2.getD u false then (-1 : ℚ) else 1)).prod
            vec g = P₀ * (if (!cPort lp) && g.2.1.getD lp false then (-1 : ℚ) else 1) * F₀ ∧
            vec_T g = P₀ * F₀ ∧
            vec_F g = P₀ * (if g.2.1.getD lp false then (-1 : ℚ) else 1) * F₀ := by
          intro g hg_mem hg1
          have hg_cont : (allValidLinkLeeGens M').contains g = true := by
            have h := List.contains_iff_mem.mpr hg_mem; rw [hC₀_def] at h; exact h
          have hBaseEq : ∀ b₀ : Bool,
              (circleRepsFlat M.crossings v₀).map (fun p =>
                if (!(cPort_b b₀ p)) && g.2.1.getD p false then (-1 : ℚ) else 1) =
              (circleRepsFlat M.crossings v₀).map (fun p =>
                if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1) := by
            intro b₀
            apply List.map_congr_left
            intro p hp_mem
            have hp_lt : p < 4 * n := by
              have h := List.mem_range.mp (List.mem_of_mem_filter hp_mem); omega
            have hnot : ¬ (p = lp ∨ p = lp2) := by rintro (rfl | rfl) <;> omega
            have hcb : cPort_b b₀ p = cPort p := by simp [cPort_b, hnot]
            simp only [hcb]
          have hlp_T : cPort_b true lp = true := by simp [cPort_b]
          have hlp_F : cPort_b false lp = false := by simp [cPort_b]
          dsimp only [vec, vec_T, vec_F, leeStateVec]
          rw [hg_cont, hg1]
          simp only [beq_self_eq_true, Bool.and_self, ite_true]
          rw [hreps_lp, List.map_append, List.map_append, List.map_append,
              List.prod_append, List.prod_append, List.prod_append,
              hBaseEq true, hBaseEq false]
          simp [hlp_T, hlp_F]

        by_cases hsurv : r1SurvBit v = true
        · let η : ℚ := if !cPort lp then -1 else 1
          have hPtwise : ∀ g ∈ C₀.gens,
              vec g * inGenList rem₁ z g =
                (η / 2) * (vec_T g * z g + (-1 : ℚ) * (vec_F g * z g)) := by
            intro g hg_mem
            have hg_cont : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_mem
            by_cases hg1 : g.1 = v_col
            · have ⟨hV, hVT, hVF⟩ := hVecEval g hg_mem hg1
              have hrem_iff : rem₁.contains g = g.2.1.getD lp false := by
                apply Bool.eq_iff_iff.mpr
                rw [hRemChar g, hg1, hv_drop, hsurv]
                simp only [hg_cont, true_and]
              unfold inGenList
              rw [hrem_iff, hV, hVT, hVF]
              dsimp only [η]
              cases hc_lp : cPort lp <;> cases hg_lp : g.2.1.getD lp false <;> simp <;> ring
            · have hbeq_f : (g.1 == v_col) = false :=
                Bool.eq_false_iff.mpr (fun hc => hg1 (beq_iff_eq.mp hc))
              dsimp only [vec, vec_T, vec_F, leeStateVec]
              rw [hbeq_f]
              simp
          unfold innerLinkLee
          have hgens_eq : allValidLinkLeeGens M' = C₀.gens := by rw [hC₀_def]; rfl
          rw [hgens_eq, List.map_congr_left (fun g hg => hPtwise g hg),
              hSumSmul (η / 2), List.sum_map_add, hSumSmul (-1 : ℚ), ← hgens_eq]
          change (η / 2) * (innerLinkLee M' vec_T z + (-1 : ℚ) * innerLinkLee M' vec_F z) = 0
          rw [hZT, hZF]
          ring
        · have hsurv_f : r1SurvBit v = false := Bool.eq_false_iff.mpr hsurv
          have hPtwise : ∀ g ∈ C₀.gens,
              vec g * inGenList rem₁ z g =
                (1 / 2 : ℚ) * (vec_T g * z g + vec_F g * z g) := by
            intro g hg_mem
            have hg_cont : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_mem
            by_cases hg1 : g.1 = v_col
            · have ⟨hV, hVT, hVF⟩ := hVecEval g hg_mem hg1
              have hrem_iff : rem₁.contains g = !g.2.1.getD lp false := by
                apply Bool.eq_iff_iff.mpr
                rw [hRemChar g, hg1, hv_drop, hsurv_f]
                simp only [hg_cont, true_and]
                cases g.2.1.getD lp false <;> simp
              unfold inGenList
              rw [hrem_iff, hV, hVT, hVF]
              cases hc_lp : cPort lp <;> cases hg_lp : g.2.1.getD lp false <;> simp <;> ring
            · have hbeq_f : (g.1 == v_col) = false :=
                Bool.eq_false_iff.mpr (fun hc => hg1 (beq_iff_eq.mp hc))
              dsimp only [vec, vec_T, vec_F, leeStateVec]
              rw [hbeq_f]
              simp
          unfold innerLinkLee
          have hgens_eq : allValidLinkLeeGens M' = C₀.gens := by rw [hC₀_def]; rfl
          rw [hgens_eq, List.map_congr_left (fun g hg => hPtwise g hg),
              hSumSmul (1 / 2 : ℚ), List.sum_map_add, ← hgens_eq]
          change (1 / 2 : ℚ) * (innerLinkLee M' vec_T z + innerLinkLee M' vec_F z) = 0
          rw [hZT, hZF]
          ring
      · unfold innerLinkLee
        apply hSumZero
        intro g _
        unfold inGenList
        cases hrem : rem₁.contains g
        · simp
        · have ⟨hg_cont, hg_drop, _⟩ := (hRemChar g).mp hrem
          have ⟨hgl1, _, _⟩ := hC₀_len g hg_cont
          have hne : g.1 ≠ v_col := by
            intro heq
            exact hSlice ⟨heq ▸ hgl1, heq ▸ hg_drop⟩
          have hbeq_f : (g.1 == v_col) = false :=
            Bool.eq_false_iff.mpr (fun hc => hne (beq_iff_eq.mp hc))
          dsimp only [vec, leeStateVec]
          rw [hbeq_f]
          simp

    · intro v_col cPort cFree hcInv hDis
      set vec := leeStateVec M' v_col cPort cFree
      by_cases hSliceB : v_col.length = n + 1 ∧ v_col.drop n = [false]
      · rcases hSliceB with ⟨hv_len, hv_drop⟩
        have ⟨hv₀_len, _, hv_eq⟩ := hSplit1 v_col hv_len
        rw [(hDrop1_iff v_col false hv_len).mp hv_drop] at hv_eq
        set v₀ := v_col.take n
        set w_col := v₀ ++ [true] with hw_col_def
        let s₀ : ℚ := (koszulSignInt v_col n : ℚ)
        set B_slice := C₀.gens.filter (fun b => piv₁.isB b && (b.1 == v_col))
        set D_slice := C₀.gens.filter (fun d =>
          (d.1 == w_col) && (if r1IsPos v then true else !d.2.1.getD lp false))

        have hSumB : innerLinkLee M' vec (gaussH C₀ piv₁ z) =
            s₀ * (B_slice.map (fun b => vec b * z (piv₁.mate b))).sum := by
          unfold innerLinkLee
          have hgens_eq : allValidLinkLeeGens M' = C₀.gens := by rw [hC₀_def]; rfl
          rw [hgens_eq]
          have hPt : ∀ g ∈ C₀.gens,
              vec g * gaussH C₀ piv₁ z g =
                s₀ * (if piv₁.isB g && (g.1 == v_col) then vec g * z (piv₁.mate g) else 0) := by
            intro g hg_mem
            have hg_cont : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_mem
            unfold gaussH inGenList
            rw [hg_cont]
            cases hBg : piv₁.isB g
            · simp
            · cases hg1 : (g.1 == v_col)
              · dsimp only [vec, leeStateVec]
                rw [hg1]
                simp
              · have hg1_eq : g.1 = v_col := beq_iff_eq.mp hg1
                have hm_cont : C₀.gens.contains (piv₁.mate g) = true := (hMate g hg_cont hBg).1
                have hsgn_eq : piv₁.sgn g = s₀ := by
                  rw [hpiv₁_def]; dsimp only [r1Pivot]; rw [← hn_def, hg1_eq]
                rw [hm_cont, hsgn_eq]
                simp only [Bool.and_self, ite_true]
                ring
          rw [List.map_congr_left (fun g hg => hPt g hg), hSumSmul s₀, ← hFilterSum]

        have hPermBD : (B_slice.map piv₁.mate).Perm D_slice := by
          have hB_nd : B_slice.Nodup := List.Nodup.filter _ hC₀_nodup
          have hMap_nd : (B_slice.map piv₁.mate).Nodup := by
            apply List.Nodup.map_on _ hB_nd
            intro b₁ hb₁ b₂ hb₂ heq
            rcases List.mem_filter.mp hb₁ with ⟨hm₁, ha₁⟩
            rcases List.mem_filter.mp hb₂ with ⟨hm₂, ha₂⟩
            simp only [Bool.and_eq_true] at ha₁ ha₂
            exact hMateInj b₁ b₂
              (List.contains_iff_mem.mpr hm₁) (List.contains_iff_mem.mpr hm₂) ha₁.1 ha₂.1 heq
          have hD_nd : D_slice.Nodup := List.Nodup.filter _ hC₀_nodup
          apply (List.perm_ext_iff_of_nodup hMap_nd hD_nd).mpr
          intro d
          constructor
          · intro hd_map
            rcases List.mem_map.mp hd_map with ⟨b, hb_mem, rfl⟩
            rcases List.mem_filter.mp hb_mem with ⟨hb_c, hb_and⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hb_and
            rcases hb_and with ⟨hbB, hb1_v⟩
            have hm := hMate b (List.contains_iff_mem.mpr hb_c) hbB
            have hbt : b.1.take n = v₀ := by rw [hb1_v]
            have hm1_w : (piv₁.mate b).1 = w_col := by rw [hm.2.2.1, hbt]
            apply List.mem_filter.mpr
            refine ⟨List.contains_iff_mem.mp hm.1, ?_⟩
            simp only [hm1_w, beq_self_eq_true, Bool.true_and]
            by_cases hv_c : r1IsPos v = true
            · simp [hv_c]
            · have hv_f : r1IsPos v = false := Bool.eq_false_iff.mpr hv_c
              rw [hv_f, (hm.2.2.2.2.2.2.2 hv_f).1]
              rfl
          · intro hd_mem
            rcases List.mem_filter.mp hd_mem with ⟨hd_c, hd_and⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hd_and
            rcases hd_and with ⟨hd1_w, hd_cond⟩
            have hd_cont : C₀.gens.contains d = true := List.contains_iff_mem.mpr hd_c
            have hd_drop : d.1.drop n = [true] := by
              rw [hd1_w, hw_col_def]
              simp [hv₀_len]
            have hd_neg : r1IsPos v = false → d.2.1.getD lp false = false := by
              intro hv_f
              rw [hv_f] at hd_cond
              simpa using hd_cond
            have hd_isD : isPivotD C₀ piv₁ d = true := (hIsD d hd_cont).mpr ⟨hd_drop, hd_neg⟩
            unfold isPivotD at hd_isD
            rcases List.any_eq_true.mp hd_isD with ⟨b, hb_c, hb_and⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hb_and
            rcases hb_and with ⟨hbB, rfl⟩
            have hb_cont : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_c
            have ⟨hbl1, _, _⟩ := hC₀_len b hb_cont
            have ⟨hb_drop, _⟩ := (hIsB b hb_cont).mp hbB
            have ⟨hbt_len, _, hb1_split⟩ := hSplit1 b.1 hbl1
            rw [(hDrop1_iff b.1 false hbl1).mp hb_drop] at hb1_split
            have hm := hMate b hb_cont hbB
            have hbt_eq : b.1.take n = v₀ := by
              have h1 : b.1.take n ++ [true] = v₀ ++ [true] := hm.2.2.1.symm.trans hd1_w
              have ht := congrArg (List.take n) h1
              have ht1 : (b.1.take n ++ [true]).take n = b.1.take n := by simp [hbt_len]
              have ht2 : (v₀ ++ [true]).take n = v₀ := by simp [hv₀_len]
              rwa [ht1, ht2] at ht
            have hb1_v : b.1 = v_col := by rw [hb1_split, hbt_eq, ← hv_eq]
            refine List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb_c, ?_⟩, rfl⟩
            simp [hbB, hb1_v]

        have hc_v₀ := hCirc v₀ hv₀_len
        have ⟨hRes_lp_loc, hRes_mg_loc⟩ := hResLocal v₀ hv₀_len

        by_cases hv : r1IsPos v = true
        · have hsurv : r1SurvBit v = false := by simp [r1SurvBit, hv]
          have hnsurv : (!r1SurvBit v) = true := by simp [hsurv]
          have hv_lp_eq : v_col = v₀ ++ [r1SurvBit v] := by rw [hsurv]; exact hv_eq
          have hw_mg_eq : w_col = v₀ ++ [!r1SurvBit v] := by simp [w_col, hnsurv]
          have hc_epExit_eq : cPort epExit = cPort pExit := by
            have h := (hcInv pExit (by omega)).1
            rwa [hArc_pExit] at h
          have hc_epEnt_eq : cPort epEnt = cPort pExit := by
            have h := (hcInv epExit (by omega)).2
            rw [hv_lp_eq, hRes_lp_loc.2.2.1] at h
            exact h.trans hc_epExit_eq
          have hc_pEnt_eq : cPort pEnt = cPort pExit := by
            have h := (hcInv pEnt (by omega)).1
            rw [hArc_pEnt] at h
            exact h.symm.trans hc_epEnt_eq
          let cPort_mg := fun (p : ℕ) => if p < 4 * n then cPort p else cPort pExit
          have hcInv_mg : ∀ p < 4 * M'.crossings.length,
              cPort_mg (sigmaArcFlat M'.crossings p) = cPort_mg p ∧
              cPort_mg (sigmaResFlat w_col p) = cPort_mg p := by
            intro p hp
            constructor
            · by_cases hp_base : p < 4 * n
              · by_cases hpe1 : p = pEnt
                · subst hpe1
                  rw [hArc_pEnt]
                  simp [cPort_mg, hpEnt_lt, hc_pEnt_eq, show ¬ (epEnt < 4 * n) by omega]
                · by_cases hpe2 : p = pExit
                  · subst hpe2
                    rw [hArc_pExit]
                    simp [cPort_mg, show ¬ (epExit < 4 * n) by omega]
                  · have harc_eq := hArcBase p (by omega) hpe1 hpe2
                    have harc_lt : sigmaArcFlat M.crossings p < 4 * n := by
                      have h := (hArcPropsM p (by omega)).1; omega
                    have h1 : cPort_mg (sigmaArcFlat M'.crossings p) = cPort (sigmaArcFlat M'.crossings p) := by
                      simp [cPort_mg, harc_eq, harc_lt]
                    have h2 : cPort_mg p = cPort p := by simp [cPort_mg, hp_base]
                    rw [h1, h2, (hcInv p hp).1]
              · have hp_ub : p < 4 * (n + 1) := by omega
                dsimp only [cPort_mg]
                rcases hFourExh p (by omega) hp_ub with rfl | rfl | rfl | rfl
                · rw [hArc_lp]; simp [show ¬ (lp < 4 * n) by omega, show ¬ (lp2 < 4 * n) by omega]
                · rw [hArc_lp2]; simp [show ¬ (lp < 4 * n) by omega, show ¬ (lp2 < 4 * n) by omega]
                · rw [hArc_epExit]; simp [hpExit_lt, show ¬ (epExit < 4 * n) by omega]
                · rw [hArc_epEnt]; simp [hpEnt_lt, hc_pEnt_eq, show ¬ (epEnt < 4 * n) by omega]
            · by_cases hp_base : p < 4 * n
              · have hres_lt : sigmaResFlat w_col p < 4 * n := hSigmaResLt w_col n p hp_base
                have hres_eq : sigmaResFlat w_col p = sigmaResFlat v_col p := by
                  rw [hv_eq]
                  exact hSigmaResBaseEq v₀ true false p hv₀_len hp_base
                have h1 : cPort_mg (sigmaResFlat w_col p) = cPort (sigmaResFlat w_col p) := by
                  simp [cPort_mg, hres_lt]
                have h2 : cPort_mg p = cPort p := by simp [cPort_mg, hp_base]
                rw [h1, h2, hres_eq, (hcInv p hp).2]
              · have hres_ge : ¬ (sigmaResFlat w_col p < 4 * n) := by
                  have hdiv := hSigmaResDiv w_col p
                  omega
                simp [cPort_mg, hres_ge, hp_base]
          have hDis_mg :
              (∃ p ∈ extP, cPort_mg p ≠ κPort p) ∨
              (∃ u < M'.numFree, cFree u ≠ κFree u) := by
            rcases hDis with ⟨p, hp_ext, hp_ne⟩ | hFreeDis
            · left
              refine ⟨p, hp_ext, ?_⟩
              have hp_lt : p < 4 * n := by rw [hextP_def] at hp_ext; exact List.mem_range.mp hp_ext
              simp [cPort_mg, hp_lt, hp_ne]
            · exact Or.inr hFreeDis
          set vec_mg := leeStateVec M' w_col cPort_mg cFree
          have hZ_mg : innerLinkLee M' vec_mg z = 0 :=
            hz_ext w_col cPort_mg cFree hcInv_mg hDis_mg
          let η : ℚ := if !cPort lp then -1 else 1
          have hVecMate : ∀ b ∈ B_slice, vec b = η * vec_mg (piv₁.mate b) := by
            intro b hb_mem
            rcases List.mem_filter.mp hb_mem with ⟨hb_c, hb_and⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hb_and
            rcases hb_and with ⟨hbB, hb1_v⟩
            have hb_cont : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_c
            have hm := hMate b hb_cont hbB
            have hb_lp_t : b.2.1.getD lp false = true := ((hIsB b hb_cont).mp hbB).2 hv
            have hbt : b.1.take n = v₀ := by rw [hb1_v]
            have hm1_w : (piv₁.mate b).1 = w_col := by rw [hm.2.2.1, hbt]
            have hreps_v : circleRepsFlat M'.crossings v_col = circleRepsFlat M.crossings v₀ ++ [lp] := by
              rw [hv_lp_eq]; exact hc_v₀.2.2.2.2.1
            have hreps_w : circleRepsFlat M'.crossings w_col = circleRepsFlat M.crossings v₀ := by
              rw [hw_mg_eq]; exact hc_v₀.2.2.2.2.2.2.2.1
            have hBaseMap :
                (circleRepsFlat M.crossings v₀).map (fun p =>
                  if (!cPort p) && b.2.1.getD p false then (-1 : ℚ) else 1) =
                (circleRepsFlat M.crossings v₀).map (fun p =>
                  if (!cPort_mg p) && (piv₁.mate b).2.1.getD p false then (-1 : ℚ) else 1) := by
              apply List.map_congr_left
              intro p hp_mem
              have hp_lt : p < 4 * n := by
                have h := List.mem_range.mp (List.mem_of_mem_filter hp_mem); omega
              have hcmg : cPort_mg p = cPort p := by simp [cPort_mg, hp_lt]
              have hm_p := hm.2.2.2.2.2.1 p hp_lt
              simp only [hcmg, hm_p]
            dsimp only [vec, vec_mg, leeStateVec, η]
            have hb_cont' : (allValidLinkLeeGens M').contains b = true := by
              have h := hb_cont; rw [hC₀_def] at h; exact h
            have hm_cont' : (allValidLinkLeeGens M').contains (piv₁.mate b) = true := by
              have h := hm.1; rw [hC₀_def] at h; exact h
            rw [hb_cont', hm_cont', hb1_v, hm1_w]
            simp only [beq_self_eq_true, Bool.and_self, ite_true]
            rw [hreps_v, hreps_w, hm.2.2.2.1, List.map_append, List.prod_append, hBaseMap]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              hb_lp_t, Bool.and_true, mul_one]
            ring
          have hMapEq :
              (B_slice.map (fun b => vec b * z (piv₁.mate b))).sum =
              η * (D_slice.map (fun d => vec_mg d * z d)).sum := by
            have h1 : B_slice.map (fun b => vec b * z (piv₁.mate b)) =
                B_slice.map (fun b => η * (vec_mg (piv₁.mate b) * z (piv₁.mate b))) := by
              apply List.map_congr_left
              intro b hb
              rw [hVecMate b hb, mul_assoc]
            have h2 : ((B_slice.map piv₁.mate).map (fun d => vec_mg d * z d)).sum =
                (D_slice.map (fun d => vec_mg d * z d)).sum :=
              (hPermBD.map (fun d => vec_mg d * z d)).sum_eq
            rw [h1, hSumSmul η, ← h2, List.map_map]
            rfl
          have hDSum : (D_slice.map (fun d => vec_mg d * z d)).sum =
              innerLinkLee M' vec_mg z := by
            dsimp only [D_slice]
            rw [hFilterSum]
            unfold innerLinkLee
            have hgens_eq : allValidLinkLeeGens M' = C₀.gens := by rw [hC₀_def]; rfl
            rw [hgens_eq]
            apply congrArg List.sum
            apply List.map_congr_left
            intro d _
            rw [hv]
            simp only [ite_true, Bool.and_true]
            cases hd1 : (d.1 == w_col)
            · dsimp only [vec_mg, leeStateVec]
              rw [hd1]
              simp
            · rfl
          rw [hSumB, hMapEq, hDSum, hZ_mg]
          ring

        · have hv_false : r1IsPos v = false := Bool.eq_false_iff.mpr hv
          have hsurv : r1SurvBit v = true := by simp [r1SurvBit, hv_false]
          have hnsurv : (!r1SurvBit v) = false := by simp [hsurv]
          have hv_mg_eq : v_col = v₀ ++ [!r1SurvBit v] := by rw [hnsurv]; exact hv_eq
          have hw_lp_eq : w_col = v₀ ++ [r1SurvBit v] := by simp [w_col, hsurv]
          have hc_lp_lp2 : cPort lp2 = cPort lp := by
            have h := (hcInv lp (by omega)).1
            rwa [hArc_lp] at h
          have hc_ep_eq : cPort epExit = cPort epEnt := by
            have h1 := (hcInv lp (by omega)).2
            have h2 := (hcInv lp2 (by omega)).2
            rw [hv_mg_eq] at h1 h2
            rcases hRes_mg_loc with ⟨hr1, hr2, _, _⟩ | ⟨hr1, hr2, _, _⟩
            · rw [hr1] at h1
              rw [hr2] at h2
              exact h1.trans (hc_lp_lp2.symm.trans h2.symm)
            · rw [hr1] at h1
              rw [hr2] at h2
              exact h2.trans (hc_lp_lp2.trans h1.symm)
          let cPort_w := fun (b₀ : Bool) (p : ℕ) =>
            if p = lp ∨ p = lp2 then b₀ else cPort p
          have hArcInv_τ : ∀ p < 4 * M'.crossings.length,
              sigmaArcFlat M'.crossings p < 4 * M'.crossings.length ∧
              sigmaArcFlat M'.crossings (sigmaArcFlat M'.crossings p) = p :=
            fun p hp => ⟨(hArcPropsM' p hp).1, (hArcPropsM' p hp).2.2.2.2.1⟩
          have hcInv_w : ∀ (b₀ : Bool), ∀ p < 4 * M'.crossings.length,
              cPort_w b₀ (sigmaArcFlat M'.crossings p) = cPort_w b₀ p ∧
              cPort_w b₀ (sigmaResFlat w_col p) = cPort_w b₀ p := by
            intro b₀ p hp
            constructor
            · have hsw := hInvSwap (sigmaArcFlat M'.crossings) hArcInv_τ hArc_lp hArc_lp2 p hp
              dsimp only [cPort_w]
              by_cases hmem : p = lp ∨ p = lp2
              · simp [hsw.mpr hmem, hmem]
              · have hn_arc : ¬ (sigmaArcFlat M'.crossings p = lp ∨ sigmaArcFlat M'.crossings p = lp2) :=
                  fun hc => hmem (hsw.mp hc)
                simp [hn_arc, hmem, (hcInv p hp).1]
            · by_cases hp_base : p < 4 * n
              · have hres_lt : sigmaResFlat w_col p < 4 * n := hSigmaResLt w_col n p hp_base
                have hres_eq : sigmaResFlat w_col p = sigmaResFlat v_col p := by
                  rw [hv_eq]
                  exact hSigmaResBaseEq v₀ true false p hv₀_len hp_base
                have hn1 : ¬ (sigmaResFlat w_col p = lp ∨ sigmaResFlat w_col p = lp2) := by
                  rintro (h_eq | h_eq) <;> omega
                have hn2 : ¬ (p = lp ∨ p = lp2) := by rintro (rfl | rfl) <;> omega
                have h1 : cPort_w b₀ (sigmaResFlat w_col p) = cPort (sigmaResFlat w_col p) := by
                  simp [cPort_w, hn1]
                have h2 : cPort_w b₀ p = cPort p := by simp [cPort_w, hn2]
                rw [h1, h2, hres_eq, (hcInv p hp).2]
              · have hp_ub : p < 4 * (n + 1) := by omega
                dsimp only [cPort_w]
                rcases hFourExh p (by omega) hp_ub with rfl | rfl | rfl | rfl
                · rw [hw_lp_eq, hRes_lp_loc.1]; simp
                · rw [hw_lp_eq, hRes_lp_loc.2.1]; simp
                · rw [hw_lp_eq, hRes_lp_loc.2.2.1]
                  have hn1 : ¬ (epEnt = lp ∨ epEnt = lp2) := by
                    rintro (heq | heq)
                    · exact hFourNe.2.2.1 heq.symm
                    · exact hFourNe.2.2.2.2.1 heq.symm
                  have hn2 : ¬ (epExit = lp ∨ epExit = lp2) := by
                    rintro (heq | heq)
                    · exact hFourNe.2.1 heq.symm
                    · exact hFourNe.2.2.2.1 heq.symm
                  simp [hn1, hn2, hc_ep_eq]
                · rw [hw_lp_eq, hRes_lp_loc.2.2.2]
                  have hn1 : ¬ (epExit = lp ∨ epExit = lp2) := by
                    rintro (heq | heq)
                    · exact hFourNe.2.1 heq.symm
                    · exact hFourNe.2.2.2.1 heq.symm
                  have hn2 : ¬ (epEnt = lp ∨ epEnt = lp2) := by
                    rintro (heq | heq)
                    · exact hFourNe.2.2.1 heq.symm
                    · exact hFourNe.2.2.2.2.1 heq.symm
                  simp [hn1, hn2, hc_ep_eq]
          have hDis_w : ∀ (b₀ : Bool),
              (∃ p ∈ extP, cPort_w b₀ p ≠ κPort p) ∨
              (∃ u < M'.numFree, cFree u ≠ κFree u) := by
            intro b₀
            rcases hDis with ⟨p, hp_ext, hp_ne⟩ | hFreeDis
            · left
              refine ⟨p, hp_ext, ?_⟩
              have hp_lt : p < 4 * n := by rw [hextP_def] at hp_ext; exact List.mem_range.mp hp_ext
              have hnot : ¬ (p = lp ∨ p = lp2) := by rintro (rfl | rfl) <;> omega
              simp [cPort_w, hnot, hp_ne]
            · exact Or.inr hFreeDis
          set vec_T := leeStateVec M' w_col (cPort_w true) cFree
          set vec_F := leeStateVec M' w_col (cPort_w false) cFree
          have hZT : innerLinkLee M' vec_T z = 0 :=
            hz_ext w_col (cPort_w true) cFree (hcInv_w true) (hDis_w true)
          have hZF : innerLinkLee M' vec_F z = 0 :=
            hz_ext w_col (cPort_w false) cFree (hcInv_w false) (hDis_w false)
          have hreps_v : circleRepsFlat M'.crossings v_col = circleRepsFlat M.crossings v₀ := by
            rw [hv_mg_eq]; exact hc_v₀.2.2.2.2.2.2.2.1
          have hreps_w : circleRepsFlat M'.crossings w_col = circleRepsFlat M.crossings v₀ ++ [lp] := by
            rw [hw_lp_eq]; exact hc_v₀.2.2.2.2.1
          have hVecMateT : ∀ b ∈ B_slice, vec b = vec_T (piv₁.mate b) := by
            intro b hb_mem
            rcases List.mem_filter.mp hb_mem with ⟨hb_c, hb_and⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hb_and
            rcases hb_and with ⟨hbB, hb1_v⟩
            have hb_cont : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_c
            have hm := hMate b hb_cont hbB
            have hbt : b.1.take n = v₀ := by rw [hb1_v]
            have hm1_w : (piv₁.mate b).1 = w_col := by rw [hm.2.2.1, hbt]
            have hlp_T : cPort_w true lp = true := by simp [cPort_w]
            have hBaseMap :
                (circleRepsFlat M.crossings v₀).map (fun p =>
                  if (!cPort p) && b.2.1.getD p false then (-1 : ℚ) else 1) =
                (circleRepsFlat M.crossings v₀).map (fun p =>
                  if (!(cPort_w true p)) && (piv₁.mate b).2.1.getD p false then (-1 : ℚ) else 1) := by
              apply List.map_congr_left
              intro p hp_mem
              have hp_lt : p < 4 * n := by
                have h := List.mem_range.mp (List.mem_of_mem_filter hp_mem); omega
              have hnot : ¬ (p = lp ∨ p = lp2) := by rintro (rfl | rfl) <;> omega
              have hcw : cPort_w true p = cPort p := by simp [cPort_w, hnot]
              have hm_p := hm.2.2.2.2.2.1 p hp_lt
              simp only [hcw, hm_p]
            dsimp only [vec, vec_T, leeStateVec]
            have hb_cont' : (allValidLinkLeeGens M').contains b = true := by
              have h := hb_cont; rw [hC₀_def] at h; exact h
            have hm_cont' : (allValidLinkLeeGens M').contains (piv₁.mate b) = true := by
              have h := hm.1; rw [hC₀_def] at h; exact h
            rw [hb_cont', hm_cont', hb1_v, hm1_w]
            simp only [beq_self_eq_true, Bool.and_self, ite_true]
            rw [hreps_v, hreps_w, hm.2.2.2.1, List.map_append, List.prod_append, hBaseMap]
            simp [hlp_T]
          have hMapEq :
              (B_slice.map (fun b => vec b * z (piv₁.mate b))).sum =
              (D_slice.map (fun d => vec_T d * z d)).sum := by
            have h1 : B_slice.map (fun b => vec b * z (piv₁.mate b)) =
                B_slice.map (fun b => vec_T (piv₁.mate b) * z (piv₁.mate b)) := by
              apply List.map_congr_left
              intro b hb
              rw [hVecMateT b hb]
            have h2 : ((B_slice.map piv₁.mate).map (fun d => vec_T d * z d)).sum =
                (D_slice.map (fun d => vec_T d * z d)).sum :=
              (hPermBD.map (fun d => vec_T d * z d)).sum_eq
            rw [h1, ← h2, List.map_map]
            rfl
          have hDSum : (D_slice.map (fun d => vec_T d * z d)).sum =
              (1 / 2 : ℚ) * (innerLinkLee M' vec_T z + innerLinkLee M' vec_F z) := by
            dsimp only [D_slice]
            rw [hFilterSum]
            have hPtD : ∀ d ∈ C₀.gens,
                (if (d.1 == w_col) && (if r1IsPos v then true else !d.2.1.getD lp false) then
                   vec_T d * z d else 0) =
                (1 / 2 : ℚ) * (vec_T d * z d + vec_F d * z d) := by
              intro d hd_mem
              rw [hv_false]
              simp only [Bool.false_eq_true, ite_false]
              by_cases hd1 : d.1 = w_col
              · have hd_cont : (allValidLinkLeeGens M').contains d = true := by
                  have h := List.contains_iff_mem.mpr hd_mem; rw [hC₀_def] at h; exact h
                have hBaseEq :
                    (circleRepsFlat M.crossings v₀).map (fun p =>
                      if (!(cPort_w false p)) && d.2.1.getD p false then (-1 : ℚ) else 1) =
                    (circleRepsFlat M.crossings v₀).map (fun p =>
                      if (!(cPort_w true p)) && d.2.1.getD p false then (-1 : ℚ) else 1) := by
                  apply List.map_congr_left
                  intro p hp_mem
                  have hp_lt : p < 4 * n := by
                    have h := List.mem_range.mp (List.mem_of_mem_filter hp_mem); omega
                  have hnot : ¬ (p = lp ∨ p = lp2) := by rintro (rfl | rfl) <;> omega
                  have hcwF : cPort_w false p = cPort p := by simp [cPort_w, hnot]
                  have hcwT : cPort_w true p = cPort p := by simp [cPort_w, hnot]
                  simp only [hcwF, hcwT]
                have hlp_T : cPort_w true lp = true := by simp [cPort_w]
                have hlp_F : cPort_w false lp = false := by simp [cPort_w]
                dsimp only [vec_T, vec_F, leeStateVec]
                rw [hd_cont, hd1]
                simp only [beq_self_eq_true, Bool.true_and, Bool.and_self, ite_true]
                rw [hreps_w, List.map_append, List.map_append,
                    List.prod_append, List.prod_append, hBaseEq]
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                  hlp_T, hlp_F, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
                  Bool.false_eq_true, ite_false, mul_one]
                cases hdlp : d.2.1.getD lp false
                · simp; ring
                · simp
              · have hbeq_f : (d.1 == w_col) = false :=
                  Bool.eq_false_iff.mpr (fun hc => hd1 (beq_iff_eq.mp hc))
                dsimp only [vec_T, vec_F, leeStateVec]
                rw [hbeq_f]
                simp
            unfold innerLinkLee
            have hgens_eq : allValidLinkLeeGens M' = C₀.gens := by rw [hC₀_def]; rfl
            rw [List.map_congr_left (fun d hd => hPtD d hd), hSumSmul (1 / 2 : ℚ),
                List.sum_map_add, hgens_eq]
          rw [hSumB, hMapEq, hDSum, hZT, hZF]
          ring
      · unfold innerLinkLee
        apply hSumZero
        intro g hg_mem
        have hg_cont : C₀.gens.contains g = true := by
          rw [hC₀_def]; exact List.contains_iff_mem.mpr hg_mem
        unfold gaussH
        rw [hg_cont]
        cases hBg : piv₁.isB g
        · simp
        · have ⟨hgl1, _, _⟩ := hC₀_len g hg_cont
          have ⟨hg_drop, _⟩ := (hIsB g hg_cont).mp hBg
          have hne : g.1 ≠ v_col := by
            intro heq
            exact hSliceB ⟨heq ▸ hgl1, heq ▸ hg_drop⟩
          have hbeq_f : (g.1 == v_col) = false :=
            Bool.eq_false_iff.mpr (fun hc => hne (beq_iff_eq.mp hc))
          dsimp only [vec, leeStateVec]
          rw [hbeq_f]
          simp

  have hPiv₂ : ValidBlockPivot C₁ idlePivot := by
    simp [ValidBlockPivot, idlePivot]

  have hExt₂ : PivotPreservesExtColor M' C₁ extP idlePivot := by
    intro κPort κFree z hz_supp hz_ext
    have hrem_idle : remGens C₁ idlePivot = C₁.gens := by
      simp [remGens, idlePivot, isPivotD]
    have hinGen_z : inGenList C₁.gens z = z := by
      funext g
      unfold inGenList
      cases hc : C₁.gens.contains g
      · simp only [Bool.false_eq_true, ite_false]
        symm
        by_contra hne
        have htrue := hz_supp g hne
        rw [hc] at htrue
        cases htrue
      · rfl
    have hH_zero : gaussH C₁ idlePivot z = 0 := by
      funext g
      simp [gaussH, idlePivot]
    constructor
    · rw [hrem_idle, hinGen_z]
      exact hz_ext
    · rw [hH_zero]
      intro v_col cPort cFree _ _
      simp [innerLinkLee]

  exact ⟨hPiv₁, hExt₁, hRemChar, hPiv₂, hExt₂⟩

