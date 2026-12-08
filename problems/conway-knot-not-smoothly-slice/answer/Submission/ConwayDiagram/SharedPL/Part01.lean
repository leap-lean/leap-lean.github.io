import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem poly_cell_partition_restriction_and_pullback : (∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
      IsPolyCellPartition X cells_X →
      X ⊆ Y →
      IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn X F) ∧
    (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
      (∀ x : R3, A_inv (A x) = x) →
      (∀ y : R3, A (A_inv y) = y) →
      IsPiecewiseAffineMapOn X (F ∘ A) →
      IsPiecewiseAffineMapOn (A '' X) F) :=
by
  classical
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCellAppend : ∀ H₁ H₂ : PolyCell3, polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h₁, h₂⟩ p hp => hp.elim (h₁ p) (h₂ p)⟩

  have hUnionClosed : ∀ L : List PolyCell3, IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq]
      exact isClosed_empty
    | cons H Ls ih =>
      have hEq : {x : R3 | ∃ K ∈ H :: Ls, x ∈ polyCellSet K} =
          polyCellSet H ∪ {x : R3 | ∃ K ∈ Ls, x ∈ polyCellSet K} := by
        ext x
        simp [List.mem_cons, or_and_right, exists_or]
      rw [hEq]
      exact (hCellClosed H).union ih

  have hEmptyIntUnion : ∀ {A B : Set R3},
      IsClosed A → interior A = ∅ → interior B = ∅ → interior (A ∪ B) = ∅ := by
    intro A B hCA hIA hIB
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hNotSubA : ¬ (interior (A ∪ B) ⊆ A) := by
      intro hSubA
      have hzA : z ∈ interior A := interior_maximal hSubA isOpen_interior hz
      rw [hIA] at hzA
      exact hzA
    obtain ⟨w, hw_int, hw_notA⟩ := Set.not_subset.mp hNotSubA
    have hSubB : interior (A ∪ B) \ A ⊆ B := by
      rintro u ⟨hu_int, hu_notA⟩
      rcases interior_subset hu_int with huA | huB
      · exact False.elim (hu_notA huA)
      · exact huB
    have hwB : w ∈ interior B :=
      interior_maximal hSubB (isOpen_interior.sdiff hCA) ⟨hw_int, hw_notA⟩
    rw [hIB] at hwB
    exact hwB

  have hEmptyCellsUnion : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L hL
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq]
      exact interior_empty
    | cons H Ls ih =>
      have hEq : {x : R3 | ∃ K ∈ H :: Ls, x ∈ polyCellSet K} =
          polyCellSet H ∪ {x : R3 | ∃ K ∈ Ls, x ∈ polyCellSet K} := by
        ext x
        simp [List.mem_cons, or_and_right, exists_or]
      rw [hEq]
      exact hEmptyIntUnion (hCellClosed H) (hL H List.mem_cons_self)
        (ih (fun K hK => hL K (List.mem_cons_of_mem H hK)))

  have hPartRegClosed : ∀ {X : Set R3} {cells : List PolyCell3},
      IsPolyCellPartition X cells → X ⊆ closure (interior X) := by
    intro X cells hPart x hx
    have hx_mem : x ∈ {z : R3 | ∃ H ∈ cells, z ∈ polyCellSet H} := by
      rwa [← hPart.2.2]
    rcases hx_mem with ⟨H, hH, hxH⟩
    have hSubH : polyCellSet H ⊆ X := by
      intro z hz
      rw [hPart.2.2]
      exact ⟨H, hH, hz⟩
    have hClEq : closure (interior (polyCellSet H)) = polyCellSet H := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior (hCellConvex H) (hPart.1 H hH),
        (hCellClosed H).closure_eq]
    have hx_clH : x ∈ closure (interior (polyCellSet H)) := by
      rwa [hClEq]
    exact closure_mono (interior_mono hSubH) hx_clH

  let keepPred : PolyCell3 → Bool := fun H => decide (interior (polyCellSet H)).Nonempty
  have hFilterNonemptyEq : ∀ {X : Set R3} (L : List PolyCell3),
      X ⊆ closure (interior X) →
      X = {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      X = {x : R3 | ∃ H ∈ L.filter keepPred, x ∈ polyCellSet H} := by
    intro X L hReg hXEq
    let L_pos := L.filter keepPred
    let L_zero := L.filter (fun H => !keepPred H)
    let U_pos : Set R3 := {x : R3 | ∃ H ∈ L_pos, x ∈ polyCellSet H}
    let U_zero : Set R3 := {x : R3 | ∃ H ∈ L_zero, x ∈ polyCellSet H}
    have hPosSubX : U_pos ⊆ X := by
      rintro x ⟨H, hH, hx⟩
      rw [hXEq]
      exact ⟨H, (List.mem_filter.mp hH).1, hx⟩
    have hClosedPos : IsClosed U_pos := hUnionClosed L_pos
    have hIntZero : interior U_zero = ∅ := by
      refine hEmptyCellsUnion L_zero (fun H hH => ?_)
      have hFalse : (!keepPred H) = true := (List.mem_filter.mp hH).2
      have hNotNe : ¬ (interior (polyCellSet H)).Nonempty := by
        dsimp [keepPred] at hFalse
        simpa using hFalse
      exact Set.not_nonempty_iff_eq_empty.mp hNotNe
    have hIntXSubPos : interior X ⊆ U_pos := by
      intro z hz
      by_contra hz_not
      have hSubZero : interior X \ U_pos ⊆ U_zero := by
        rintro u ⟨hu_int, hu_notPos⟩
        have huX : u ∈ X := interior_subset hu_int
        rw [hXEq] at huX
        rcases huX with ⟨H, hH, huH⟩
        cases hk : keepPred H
        · exact ⟨H, List.mem_filter.mpr ⟨hH, by simp [hk]⟩, huH⟩
        · exfalso
          exact hu_notPos ⟨H, List.mem_filter.mpr ⟨hH, hk⟩, huH⟩
      have hz_zero : z ∈ interior U_zero :=
        interior_maximal hSubZero (isOpen_interior.sdiff hClosedPos) ⟨hz, hz_not⟩
      rw [hIntZero] at hz_zero
      exact hz_zero
    exact Set.Subset.antisymm (hReg.trans (closure_minimal hIntXSubPos hClosedPos)) hPosSubX

  have hPairwiseToFin : ∀ (L : List PolyCell3),
      L.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPW i j hij
    have hGet := List.pairwise_iff_getElem.mp hPW
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hGet i.val j.val i.isLt j.isLt hlt
    · exact (hGet j.val i.val j.isLt i.isLt hgt).symm

  have hProdPW : ∀ {α β : Type} (L₁ : List α) (L₂ : List β),
      L₁.Nodup → L₂.Nodup →
      (L₁.flatMap (fun a => L₂.map (fun b => (a, b)))).Pairwise (· ≠ ·) := by
    intro α β L₁ L₂ hN₁ hN₂
    induction L₁ with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rcases List.nodup_cons.mp hN₁ with ⟨ha_nmem, has_nodup⟩
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih has_nodup, ?_⟩
      · exact (List.nodup_iff_pairwise_ne.mp hN₂).map (fun b => (a, b))
          (fun b₁ b₂ hne hEq => hne (Prod.mk.inj hEq).2)
      · intro x hx y hy hEq
        rcases List.mem_map.mp hx with ⟨b₁, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨a', ha', hy_map⟩
        rcases List.mem_map.mp hy_map with ⟨b₂, _, rfl⟩
        exact ha_nmem ((Prod.mk.inj hEq).1 ▸ ha')

  refine ⟨?_, ?_⟩
  · intro X Y cells_X F hPart_X hSub ⟨hContY, cells_Y, hPart_Y, hAff_Y⟩
    let pairs : List (Fin cells_X.length × Fin cells_Y.length) :=
      (List.finRange cells_X.length).flatMap (fun i =>
        (List.finRange cells_Y.length).map (fun j => (i, j)))
    let rawCell : Fin cells_X.length × Fin cells_Y.length → PolyCell3 :=
      fun p => cells_X[p.1] ++ cells_Y[p.2]
    let rawCells : List PolyCell3 := pairs.map rawCell
    have hRawPW : rawCells.Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) := by
      refine (hProdPW (List.finRange cells_X.length) (List.finRange cells_Y.length)
        (List.nodup_finRange _) (List.nodup_finRange _)).map rawCell ?_
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
      dsimp only [rawCell]
      rw [hCellAppend, hCellAppend]
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun h => hne (congrArg _ h)
        exact (hPart_Y.2.1 j₁ j₂ hj).mono
          (interior_mono Set.inter_subset_right)
          (interior_mono Set.inter_subset_right)
      · exact (hPart_X.2.1 i₁ i₂ hi).mono
          (interior_mono Set.inter_subset_left)
          (interior_mono Set.inter_subset_left)
    have hUnfiltUnion : X = {x : R3 | ∃ H ∈ rawCells, x ∈ polyCellSet H} := by
      ext x
      constructor
      · intro hx
        have hxX : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := by
          rwa [← hPart_X.2.2]
        rcases hxX with ⟨HX, hHX, hxHX⟩
        obtain ⟨i_val, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hHX
        have hxY_set : x ∈ {z : R3 | ∃ H ∈ cells_Y, z ∈ polyCellSet H} := by
          rw [← hPart_Y.2.2]
          exact hSub hx
        rcases hxY_set with ⟨HY, hHY, hxHY⟩
        obtain ⟨j_val, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hHY
        let i : Fin cells_X.length := ⟨i_val, hi_lt⟩
        let j : Fin cells_Y.length := ⟨j_val, hj_lt⟩
        have hij_mem : (i, j) ∈ pairs := by
          simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
          exact ⟨i, j, rfl⟩
        refine ⟨rawCell (i, j), List.mem_map_of_mem hij_mem, ?_⟩
        dsimp only [rawCell]
        rw [hCellAppend]
        exact ⟨hxHX, hxHY⟩
      · rintro ⟨H, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨⟨i, j⟩, _, rfl⟩
        dsimp only [rawCell] at hxH
        rw [hCellAppend] at hxH
        rw [hPart_X.2.2]
        exact ⟨cells_X[i], List.getElem_mem _, hxH.1⟩
    let cells_XY : List PolyCell3 := rawCells.filter keepPred
    refine ⟨hContY.mono hSub, cells_XY, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      have hk : keepPred H = true := (List.mem_filter.mp hH).2
      dsimp only [keepPred] at hk
      exact of_decide_eq_true hk
    · exact hPairwiseToFin cells_XY (hRawPW.filter keepPred)
    · exact hFilterNonemptyEq rawCells (hPartRegClosed hPart_X) hUnfiltUnion
    · intro H hH
      rcases List.mem_map.mp (List.mem_filter.mp hH).1 with ⟨⟨i, j⟩, _, rfl⟩
      obtain ⟨B, hEqB⟩ := hAff_Y cells_Y[j] (List.getElem_mem _)
      refine ⟨B, hEqB.mono ?_⟩
      dsimp only [rawCell]
      rw [hCellAppend]
      exact Set.inter_subset_right
  · intro X A A_inv F hL hR ⟨hContFA, cells_X, hPart_X, hAff_X⟩
    let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun B K =>
      K.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))
    have hPullbackCellSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
        polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
      intro B K
      ext y
      have hBy : B y = B.linear y + B 0 := by
        simpa using B.map_vadd 0 y
      simp only [polyCellSet, pullbackCell, List.mem_map, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h p hp
        have hq := h (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)) ⟨p, hp, rfl⟩
        dsimp only at hq
        rw [LinearMap.adjoint_inner_left] at hq
        rw [hBy, inner_add_right]
        linarith
      · rintro h _ ⟨p, hp, rfl⟩
        dsimp only
        have hp' := h p hp
        rw [hBy, inner_add_right] at hp'
        rw [LinearMap.adjoint_inner_left]
        linarith
    have hContA : Continuous A := A.continuous_of_finiteDimensional
    have hContAinv : Continuous A_inv := A_inv.continuous_of_finiteDimensional
    let h_inv_hom : R3 ≃ₜ R3 := {
      toFun := A_inv
      invFun := A
      left_inv := hR
      right_inv := hL
      continuous_toFun := hContAinv
      continuous_invFun := hContA
    }
    have hPreEqImg : ∀ S : Set R3, A_inv ⁻¹' S = A '' S := by
      intro S
      ext y
      constructor
      · intro hy
        exact ⟨A_inv y, hy, hR y⟩
      · rintro ⟨x, hx, rfl⟩
        change A_inv (A x) ∈ S
        rwa [hL x]
    have hIntPullback : ∀ H : PolyCell3,
        interior (polyCellSet (pullbackCell A_inv H)) = A_inv ⁻¹' interior (polyCellSet H) := by
      intro H
      rw [hPullbackCellSet A_inv H]
      exact (h_inv_hom.preimage_interior (polyCellSet H)).symm
    have hMaps : Set.MapsTo A_inv (A '' X) X := by
      rintro y ⟨x, hx, rfl⟩
      rwa [hL x]
    have hContF : ContinuousOn F (A '' X) := by
      refine (hContFA.comp hContAinv.continuousOn hMaps).congr ?_
      intro y _
      exact (congrArg F (hR y)).symm
    let cells_img : List PolyCell3 := cells_X.map (pullbackCell A_inv)
    refine ⟨hContF, cells_img, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rw [hIntPullback H, hPreEqImg]
      exact (hPart_X.1 H hH).image A
    · intro i j hij
      have hi : i.val < cells_X.length := by simpa [cells_img] using i.isLt
      have hj : j.val < cells_X.length := by simpa [cells_img] using j.isLt
      let i' : Fin cells_X.length := ⟨i.val, hi⟩
      let j' : Fin cells_X.length := ⟨j.val, hj⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      change Disjoint (interior (polyCellSet (cells_img[i.val]'i.isLt)))
        (interior (polyCellSet (cells_img[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hIntPullback, hIntPullback]
      exact (hPart_X.2.1 i' j' hij').preimage A_inv
    · ext y
      rw [← hPreEqImg X]
      change A_inv y ∈ X ↔ ∃ H' ∈ cells_img, y ∈ polyCellSet H'
      rw [hPart_X.2.2]
      simp only [cells_img, List.mem_map, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨H, hH, hy⟩
        exact ⟨pullbackCell A_inv H, ⟨H, hH, rfl⟩, by rwa [hPullbackCellSet A_inv H]⟩
      · rintro ⟨_, ⟨H, hH, rfl⟩, hy⟩
        exact ⟨H, hH, by rwa [hPullbackCellSet A_inv H] at hy⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      obtain ⟨B_H, hEqB⟩ := hAff_X H hH
      refine ⟨B_H.comp A_inv, fun y hy => ?_⟩
      have hyH : A_inv y ∈ polyCellSet H := by
        rwa [hPullbackCellSet A_inv H] at hy
      calc F y = F (A (A_inv y)) := by rw [hR y]
        _ = (F ∘ A) (A_inv y) := rfl
        _ = B_H (A_inv y) := hEqB hyH
        _ = (B_H.comp A_inv) y := (AffineMap.comp_apply B_H A_inv y).symm


theorem arr_poset_rank_openness_and_mesh : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetBasicAndMeshSpec planes R_box N_grid :=
by
  intro planes R_box N_grid hGrid
  rcases hGrid with ⟨hR, hN, hNe0, hSubG⟩
  have hN_pos : (0 : ℝ) < (N_grid : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne0 : (N_grid : ℝ) ≠ 0 := ne_of_gt hN_pos
  let h_step : ℝ := R_box / (N_grid : ℝ)
  have hh_pos : 0 < h_step := div_pos hR hN_pos

  have hFin3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by
    intro s; fin_cases s <;> decide

  have hReal_iff : ∀ τ : ArrSign planes.length,
      τ ∈ arrRealizable planes R_box ↔ (arrRelInt planes R_box τ).Nonempty := by
    intro τ
    dsimp only [arrRealizable]
    rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ τ, h⟩⟩

  have hPtSign0 : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 z < (planes[i.val]'i.isLt).2 := by
    intro z i
    dsimp only [arrPtSign]
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 z) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
    · simp [hlt]
    · simp [heq]
    · have hnlt : ¬ (inner ℝ (planes[i.val]'i.isLt).1 z < (planes[i.val]'i.isLt).2) := by linarith
      have hneq : ¬ (inner ℝ (planes[i.val]'i.isLt).1 z = (planes[i.val]'i.isLt).2) := by linarith
      simp [hnlt, hneq]

  have hPtSign1 : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 z = (planes[i.val]'i.isLt).2 := by
    intro z i
    dsimp only [arrPtSign]
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 z) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
    · have hneq : ¬ (inner ℝ (planes[i.val]'i.isLt).1 z = (planes[i.val]'i.isLt).2) := by linarith
      simp [hlt, hneq]
    · simp [heq]
    · have hnlt : ¬ (inner ℝ (planes[i.val]'i.isLt).1 z < (planes[i.val]'i.isLt).2) := by linarith
      have hneq : ¬ (inner ℝ (planes[i.val]'i.isLt).1 z = (planes[i.val]'i.isLt).2) := by linarith
      simp [hnlt, hneq]

  have hPtSign2 : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 z := by
    intro z i
    dsimp only [arrPtSign]
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 z) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
    · have hngt : ¬ ((planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 z) := by linarith
      simp [hlt, hngt]
    · simp [heq]
    · have hnlt : ¬ (inner ℝ (planes[i.val]'i.isLt).1 z < (planes[i.val]'i.isLt).2) := by linarith
      have hneq : ¬ (inner ℝ (planes[i.val]'i.isLt).1 z = (planes[i.val]'i.isLt).2) := by linarith
      simp [hnlt, hneq, hgt]

  have hPtSign_ne0 : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i ≠ 0 ↔ (planes[i.val]'i.isLt).2 ≤ inner ℝ (planes[i.val]'i.isLt).1 z := by
    intro z i; rw [ne_eq, hPtSign0, not_lt]

  have hPtSign_ne2 : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i ≠ 2 ↔ inner ℝ (planes[i.val]'i.isLt).1 z ≤ (planes[i.val]'i.isLt).2 := by
    intro z i; rw [ne_eq, hPtSign2, not_lt]

  have hHalf_iff : ∀ (x : R3) (i : Fin planes.length) (t : Fin 3),
      ((t ≠ 2 → inner ℝ (planes[i.val]'i.isLt).1 x ≤ (planes[i.val]'i.isLt).2) ∧
       (t ≠ 0 → (planes[i.val]'i.isLt).2 ≤ inner ℝ (planes[i.val]'i.isLt).1 x)) ↔
      (arrPtSign planes x i = t ∨ arrPtSign planes x i = 1) := by
    intro x i t
    rcases hFin3 t with rfl | rfl | rfl
    · constructor
      · intro h
        rcases lt_or_eq_of_le (h.1 (by decide)) with hlt | heq
        · exact Or.inl ((hPtSign0 x i).mpr hlt)
        · exact Or.inr ((hPtSign1 x i).mpr heq)
      · rintro (h0 | h1)
        · exact ⟨fun _ => le_of_lt ((hPtSign0 x i).mp h0), fun h => absurd rfl h⟩
        · exact ⟨fun _ => le_of_eq ((hPtSign1 x i).mp h1), fun h => absurd rfl h⟩
    · constructor
      · intro h
        exact Or.inl ((hPtSign1 x i).mpr (le_antisymm (h.1 (by decide)) (h.2 (by decide))))
      · rintro (h1 | h1) <;>
        · have heq := (hPtSign1 x i).mp h1
          exact ⟨fun _ => le_of_eq heq, fun _ => le_of_eq heq.symm⟩
    · constructor
      · intro h
        rcases lt_or_eq_of_le (h.2 (by decide)) with hgt | heq
        · exact Or.inl ((hPtSign2 x i).mpr hgt)
        · exact Or.inr ((hPtSign1 x i).mpr heq.symm)
      · rintro (h2 | h1)
        · exact ⟨fun h => absurd rfl h, fun _ => le_of_lt ((hPtSign2 x i).mp h2)⟩
        · exact ⟨fun h => absurd rfl h, fun _ => le_of_eq ((hPtSign1 x i).mp h1).symm⟩

  have hInnerAxis : ∀ (j : Fin 3) (z : R3), inner ℝ (arrAxisVec j) z = z j := by
    intro j z
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]

  have hGridPlane : ∀ (j : Fin 3) (k : ℕ), k < 2 * N_grid + 1 →
      ∃ i : Fin planes.length,
        planes[i.val]'i.isLt = (arrAxisVec j, -R_box + (k : ℝ) * h_step) := by
    intro j k hk
    have hmemG : (arrAxisVec j, -R_box + (k : ℝ) * (R_box / (N_grid : ℝ))) ∈
        arrGridPlanes R_box N_grid := by
      unfold arrGridPlanes
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨(k : ℝ), ?_, rfl⟩⟩
      simp
      omega
    obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp (hSubG _ hmemG)
    exact ⟨⟨n, hn⟩, hget⟩

  have hPlaneLo : ∀ j : Fin 3, ∃ i : Fin planes.length,
      planes[i.val]'i.isLt = (arrAxisVec j, -R_box) := by
    intro j
    obtain ⟨i, hi⟩ := hGridPlane j 0 (by omega)
    refine ⟨i, ?_⟩
    rw [hi]; congr 1; simp

  have hPlaneHi : ∀ j : Fin 3, ∃ i : Fin planes.length,
      planes[i.val]'i.isLt = (arrAxisVec j, R_box) := by
    intro j
    obtain ⟨i, hi⟩ := hGridPlane j (2 * N_grid) (by omega)
    refine ⟨i, ?_⟩
    rw [hi]; congr 1
    dsimp only [h_step]
    push_cast
    field_simp
    ring

  have hB1 : ∀ τ : ArrSign planes.length, arrSignLe τ τ :=
    fun τ _ => Or.inl rfl

  have hB2 : ∀ τ₁ τ₂ τ₃ : ArrSign planes.length,
      arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₃ → arrSignLe τ₁ τ₃ := by
    intro τ₁ τ₂ τ₃ h12 h23 i
    rcases h12 i with h | h
    · rw [h]; exact h23 i
    · exact Or.inr h

  have hB3 : ∀ τ₁ τ₂ : ArrSign planes.length,
      arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₁ → τ₁ = τ₂ := by
    intro τ₁ τ₂ h12 h21
    funext i
    rcases h12 i with h1 | h1
    · exact h1
    · rcases h21 i with h2 | h2
      · exact h2.symm
      · exact h1.trans h2.symm

  have hB4 : ∀ x ∈ closedCube3 R_box,
      arrPtSign planes x ∈ arrRealizable planes R_box ∧
      x ∈ arrRelInt planes R_box (arrPtSign planes x) := by
    intro x hx
    have hx_rel : x ∈ arrRelInt planes R_box (arrPtSign planes x) := ⟨hx, rfl⟩
    exact ⟨(hReal_iff _).mpr ⟨x, hx_rel⟩, hx_rel⟩

  have hB5 : ∀ τ ∈ arrRealizable planes R_box, ∀ x ∈ closedCube3 R_box,
      x ∈ arrClosedFace planes R_box τ ↔ arrSignLe (arrPtSign planes x) τ := by
    intro τ _ x hx
    constructor
    · intro h i
      exact (hHalf_iff x i (τ i)).mp (h.2 i)
    · intro h
      exact ⟨hx, fun i => (hHalf_iff x i (τ i)).mpr (h i)⟩

  have hB6 : ∀ τ₁ ∈ arrRealizable planes R_box, ∀ τ₂ ∈ arrRealizable planes R_box,
      arrClosedFace planes R_box τ₁ ⊆ arrClosedFace planes R_box τ₂ ↔ arrSignLe τ₁ τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂
    constructor
    · intro hSub
      obtain ⟨x₁, hx₁_cube, hx₁_sign⟩ := (hReal_iff τ₁).mp hτ₁
      have hx₁_cl1 : x₁ ∈ arrClosedFace planes R_box τ₁ :=
        (hB5 τ₁ hτ₁ x₁ hx₁_cube).mpr (hx₁_sign ▸ hB1 τ₁)
      have hx₁_cl2 : x₁ ∈ arrClosedFace planes R_box τ₂ := hSub hx₁_cl1
      have hLe := (hB5 τ₂ hτ₂ x₁ hx₁_cube).mp hx₁_cl2
      rwa [hx₁_sign] at hLe
    · intro h12 x hx
      have hx_cube : x ∈ closedCube3 R_box := hx.1
      have hLe1 : arrSignLe (arrPtSign planes x) τ₁ := (hB5 τ₁ hτ₁ x hx_cube).mp hx
      exact (hB5 τ₂ hτ₂ x hx_cube).mpr (hB2 _ _ _ hLe1 h12)

  have hCont_coord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
    fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j

  have hClosedCube : IsClosed (closedCube3 R_box) := by
    have hEq : closedCube3 R_box = ⋂ j : Fin 3, {x : R3 | |x j| ≤ R_box} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le (hCont_coord j).abs continuous_const

  have hCompCube : IsCompact (closedCube3 R_box) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R_box)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ j : Fin 3, |x j| ^ 2 ≤ R_box ^ 2 := by
      intro j
      have hj : |x j| ≤ R_box := hx j
      nlinarith [abs_nonneg (x j)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ j : Fin 3, ‖x.ofLp j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    nlinarith [norm_nonneg x]

  have hConvLe : ∀ {a b u v c : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u ≤ c → v ≤ c →
      a * u + b * v ≤ c := by
    intro a b u v c ha hb hab hu hv
    calc a * u + b * v
        ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]

  have hConvGe : ∀ {a b u v c : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → c ≤ u → c ≤ v →
      c ≤ a * u + b * v := by
    intro a b u v c ha hb hab hu hv
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * u + b * v := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

  have hConvLt : ∀ {a b u v c : ℝ}, 0 < a → 0 < b → a + b = 1 → u < c → v < c →
      a * u + b * v < c := by
    intro a b u v c ha hb hab hu hv
    calc a * u + b * v
        < a * c + b * c := add_lt_add (mul_lt_mul_of_pos_left hu ha) (mul_lt_mul_of_pos_left hv hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]

  have hConvGt : ∀ {a b u v c : ℝ}, 0 < a → 0 < b → a + b = 1 → c < u → c < v →
      c < a * u + b * v := by
    intro a b u v c ha hb hab hu hv
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ < a * u + b * v := add_lt_add (mul_lt_mul_of_pos_left hu ha) (mul_lt_mul_of_pos_left hv hb)

  have hConvCube : Convex ℝ (closedCube3 R_box) := by
    intro x hx y hy a b ha hb hab j
    change |a * x j + b * y j| ≤ R_box
    rcases abs_le.mp (hx j) with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp (hy j) with ⟨hy_lo, hy_hi⟩
    exact abs_le.mpr ⟨hConvGe ha hb hab hx_lo hy_lo, hConvLe ha hb hab hx_hi hy_hi⟩

  have hB7 : ∀ τ ∈ arrRealizable planes R_box,
      arrRank planes τ ≤ 3 ∧
      IsCompact (arrClosedFace planes R_box τ) ∧
      Convex ℝ (arrClosedFace planes R_box τ) ∧
      Convex ℝ (arrRelInt planes R_box τ) := by
    intro τ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc arrRank planes τ
          = Module.finrank ℝ (arrDirSubmod planes τ) := rfl
        _ ≤ Module.finrank ℝ R3 := Submodule.finrank_le _
        _ = 3 := by rw [finrank_euclideanSpace_fin]
    · have hClosedFace : IsClosed (arrClosedFace planes R_box τ) := by
        have hEq : arrClosedFace planes R_box τ =
            closedCube3 R_box ∩
              ⋂ i : Fin planes.length,
                ((if τ i = 2 then Set.univ
                  else {x : R3 | inner ℝ (planes[i.val]'i.isLt).1 x ≤ (planes[i.val]'i.isLt).2}) ∩
                 (if τ i = 0 then Set.univ
                  else {x : R3 | (planes[i.val]'i.isLt).2 ≤ inner ℝ (planes[i.val]'i.isLt).1 x})) := by
          ext x
          simp only [arrClosedFace, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          refine and_congr_right fun _ => forall_congr' fun i => ?_
          by_cases h2 : τ i = 2 <;> by_cases h0 : τ i = 0 <;> simp [h2, h0]
        rw [hEq]
        refine hClosedCube.inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_)
        · by_cases h2 : τ i = 2
          · simp only [h2, ↓reduceIte, isClosed_univ]
          · simp only [h2, ↓reduceIte]
            exact isClosed_le (continuous_const.inner continuous_id) continuous_const
        · by_cases h0 : τ i = 0
          · simp only [h0, ↓reduceIte, isClosed_univ]
          · simp only [h0, ↓reduceIte]
            exact isClosed_le continuous_const (continuous_const.inner continuous_id)
      exact IsCompact.of_isClosed_subset hCompCube hClosedFace (fun _ hx => hx.1)
    · intro x hx y hy a b ha hb hab
      refine ⟨hConvCube hx.1 hy.1 ha hb hab, fun i => ?_⟩
      have hLin : inner ℝ (planes[i.val]'i.isLt).1 (a • x + b • y) =
          a * inner ℝ (planes[i.val]'i.isLt).1 x + b * inner ℝ (planes[i.val]'i.isLt).1 y := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      refine ⟨fun h2 => ?_, fun h0 => ?_⟩
      · change inner ℝ (planes[i.val]'i.isLt).1 (a • x + b • y) ≤ (planes[i.val]'i.isLt).2
        rw [hLin]
        exact hConvLe ha hb hab ((hx.2 i).1 h2) ((hy.2 i).1 h2)
      · change (planes[i.val]'i.isLt).2 ≤ inner ℝ (planes[i.val]'i.isLt).1 (a • x + b • y)
        rw [hLin]
        exact hConvGe ha hb hab ((hx.2 i).2 h0) ((hy.2 i).2 h0)
    · intro x hx y hy a b ha hb hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_smul, zero_add, show b = 1 by linarith, one_smul]
        exact hy
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rw [zero_smul, add_zero, show a = 1 by linarith, one_smul]
          exact hx
        · refine ⟨hConvCube hx.1 hy.1 ha hb hab, ?_⟩
          funext i
          have hLin : inner ℝ (planes[i.val]'i.isLt).1 (a • x + b • y) =
              a * inner ℝ (planes[i.val]'i.isLt).1 x + b * inner ℝ (planes[i.val]'i.isLt).1 y := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
          have hxi : arrPtSign planes x i = τ i := congrFun hx.2 i
          have hyi : arrPtSign planes y i = τ i := congrFun hy.2 i
          rcases hFin3 (τ i) with h0 | h1 | h2
          · rw [h0] at hxi hyi ⊢
            refine (hPtSign0 (a • x + b • y) i).mpr ?_
            rw [hLin]
            exact hConvLt ha_pos hb_pos hab ((hPtSign0 x i).mp hxi) ((hPtSign0 y i).mp hyi)
          · rw [h1] at hxi hyi ⊢
            refine (hPtSign1 (a • x + b • y) i).mpr ?_
            rw [hLin, (hPtSign1 x i).mp hxi, (hPtSign1 y i).mp hyi]
            calc a * (planes[i.val]'i.isLt).2 + b * (planes[i.val]'i.isLt).2
                = (a + b) * (planes[i.val]'i.isLt).2 := by ring
              _ = (planes[i.val]'i.isLt).2 := by rw [hab, one_mul]
          · rw [h2] at hxi hyi ⊢
            refine (hPtSign2 (a • x + b • y) i).mpr ?_
            rw [hLin]
            exact hConvGt ha_pos hb_pos hab ((hPtSign2 x i).mp hxi) ((hPtSign2 y i).mp hyi)

  have hB8 : ∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
      arrSignLt σ τ → arrRank planes σ < arrRank planes τ := by
    intro σ hσ τ hτ ⟨hLe, hNe⟩
    have hSub : arrDirSubmod planes σ ≤ arrDirSubmod planes τ := by
      intro v hv i hτi
      have hσi : σ i = 1 := by
        rcases hLe i with hEq | h1
        · exact hEq.trans hτi
        · exact h1
      exact hv i hσi
    have hEx : ∃ i₀ : Fin planes.length, σ i₀ ≠ τ i₀ := by
      by_contra hAll
      exact hNe (funext fun i => Classical.not_not.mp fun h => hAll ⟨i, h⟩)
    obtain ⟨i₀, hi₀⟩ := hEx
    have hσ0 : σ i₀ = 1 := by
      rcases hLe i₀ with hEq | h1
      · exact absurd hEq hi₀
      · exact h1
    have hτ0 : τ i₀ ≠ 1 := fun h1 => hi₀ (hσ0.trans h1.symm)
    obtain ⟨x_σ, _, hx_σ⟩ := (hReal_iff σ).mp hσ
    obtain ⟨x_τ, _, hx_τ⟩ := (hReal_iff τ).mp hτ
    let v : R3 := x_τ - x_σ
    have hv_τ : v ∈ arrDirSubmod planes τ := by
      intro i hτi
      have hσi : σ i = 1 := by
        rcases hLe i with hEq | h1
        · exact hEq.trans hτi
        · exact h1
      have h1 : inner ℝ (planes[i.val]'i.isLt).1 x_τ = (planes[i.val]'i.isLt).2 :=
        (hPtSign1 x_τ i).mp ((congrFun hx_τ i).trans hτi)
      have h2 : inner ℝ (planes[i.val]'i.isLt).1 x_σ = (planes[i.val]'i.isLt).2 :=
        (hPtSign1 x_σ i).mp ((congrFun hx_σ i).trans hσi)
      dsimp only [v]
      rw [inner_sub_right, h1, h2, sub_self]
    have hv_not_σ : v ∉ arrDirSubmod planes σ := by
      intro hv_σ
      have h0 : inner ℝ (planes[i₀.val]'i₀.isLt).1 v = 0 := hv_σ i₀ hσ0
      dsimp only [v] at h0
      rw [inner_sub_right] at h0
      have hxσ0 : inner ℝ (planes[i₀.val]'i₀.isLt).1 x_σ = (planes[i₀.val]'i₀.isLt).2 :=
        (hPtSign1 x_σ i₀).mp ((congrFun hx_σ i₀).trans hσ0)
      have hxτ0 : inner ℝ (planes[i₀.val]'i₀.isLt).1 x_τ = (planes[i₀.val]'i₀.isLt).2 := by linarith
      have hSignτ0 : arrPtSign planes x_τ i₀ = 1 := (hPtSign1 x_τ i₀).mpr hxτ0
      rw [congrFun hx_τ i₀] at hSignτ0
      exact hτ0 hSignτ0
    have hStrict : arrDirSubmod planes σ < arrDirSubmod planes τ :=
      lt_of_le_not_ge hSub (fun hGe => hv_not_σ (hGe hv_τ))
    exact Submodule.finrank_strictMono hStrict

  have hB9 : ∀ τ ∈ arrRealizable planes R_box, ∀ x ∈ arrRelInt planes R_box τ,
      ∃ ε > 0,
        (∀ y ∈ Metric.ball x ε ∩ closedCube3 R_box, arrSignLe τ (arrPtSign planes y)) ∧
        (∀ v ∈ arrDirSubmod planes τ, ‖v‖ < ε → x + v ∈ arrRelInt planes R_box τ) := by
    intro τ _ x ⟨hx_cube, hx_sign⟩
    let S_neq : Finset (Fin planes.length) := Finset.univ.filter (fun i => τ i ≠ 1)
    let r : Fin planes.length → ℝ := fun i =>
      |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| /
        (2 * ‖(planes[i.val]'i.isLt).1‖)
    have hr_pos : ∀ i : Fin planes.length, τ i ≠ 1 → 0 < r i := by
      intro i hτi
      have hp0 : (planes[i.val]'i.isLt).1 ≠ 0 := hNe0 _ (List.getElem_mem _)
      have hp_norm : 0 < ‖(planes[i.val]'i.isLt).1‖ := norm_pos_iff.mpr hp0
      have hneq_val : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 := by
        intro heq
        have hs1 : arrPtSign planes x i = 1 := (hPtSign1 x i).mpr heq
        rw [congrFun hx_sign i] at hs1
        exact hτi hs1
      have habs_pos : 0 < |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| :=
        abs_pos.mpr (sub_ne_zero.mpr hneq_val)
      exact div_pos habs_pos (by linarith)
    let ε : ℝ := if hS : S_neq.Nonempty then (S_neq.image r).min' (hS.image r) else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hS
      · rw [Finset.lt_min'_iff]
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        exact hr_pos i (Finset.mem_filter.mp hi).2
      · norm_num
    have hε_le : ∀ i : Fin planes.length, τ i ≠ 1 → ε ≤ r i := by
      intro i hτi
      have hi : i ∈ S_neq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hτi⟩
      have hS : S_neq.Nonempty := ⟨i, hi⟩
      dsimp only [ε]
      simp only [hS, ↓reduceDIte]
      exact Finset.min'_le _ (r i) (Finset.mem_image_of_mem r hi)
    have hStrictPres : ∀ (y : R3), ‖y - x‖ < ε → ∀ i : Fin planes.length, τ i ≠ 1 →
        arrPtSign planes y i = τ i := by
      intro y hy_norm i hτi
      have hp0 : (planes[i.val]'i.isLt).1 ≠ 0 := hNe0 _ (List.getElem_mem _)
      have hp_norm : 0 < ‖(planes[i.val]'i.isLt).1‖ := norm_pos_iff.mpr hp0
      have hp_ne0 : ‖(planes[i.val]'i.isLt).1‖ ≠ 0 := ne_of_gt hp_norm
      have hlt_r : ‖y - x‖ < r i := lt_of_lt_of_le hy_norm (hε_le i hτi)
      have hmul : ‖(planes[i.val]'i.isLt).1‖ * ‖y - x‖ <
          |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| / 2 := by
        have h1 : ‖(planes[i.val]'i.isLt).1‖ * ‖y - x‖ < ‖(planes[i.val]'i.isLt).1‖ * r i :=
          mul_lt_mul_of_pos_left hlt_r hp_norm
        have h2 : ‖(planes[i.val]'i.isLt).1‖ * r i =
            |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| / 2 := by
          dsimp only [r]
          field_simp [hp_ne0]
        linarith
      have hcs : |inner ℝ (planes[i.val]'i.isLt).1 y - inner ℝ (planes[i.val]'i.isLt).1 x| ≤
          ‖(planes[i.val]'i.isLt).1‖ * ‖y - x‖ := by
        rw [← inner_sub_right]
        exact abs_real_inner_le_norm (planes[i.val]'i.isLt).1 (y - x)
      have hdiff : |inner ℝ (planes[i.val]'i.isLt).1 y - inner ℝ (planes[i.val]'i.isLt).1 x| <
          |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| / 2 :=
        lt_of_le_of_lt hcs hmul
      have hxi : arrPtSign planes x i = τ i := congrFun hx_sign i
      rcases hFin3 (τ i) with h0 | h1 | h2
      · rw [h0] at hxi ⊢
        have hx0 : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 :=
          (hPtSign0 x i).mp hxi
        rw [abs_of_neg (sub_neg.mpr hx0)] at hdiff
        have hy_lt : inner ℝ (planes[i.val]'i.isLt).1 y < (planes[i.val]'i.isLt).2 := by
          linarith [(abs_lt.mp hdiff).2]
        exact (hPtSign0 y i).mpr hy_lt
      · exact absurd h1 hτi
      · rw [h2] at hxi ⊢
        have hx2 : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x :=
          (hPtSign2 x i).mp hxi
        rw [abs_of_pos (sub_pos.mpr hx2)] at hdiff
        have hy_gt : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 y := by
          linarith [(abs_lt.mp hdiff).1]
        exact (hPtSign2 y i).mpr hy_gt
    refine ⟨ε, hε_pos, ?_, ?_⟩
    · intro y hy i
      have hy_norm : ‖y - x‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hy.1
      by_cases h1 : τ i = 1
      · exact Or.inr h1
      · exact Or.inl (hStrictPres y hy_norm i h1).symm
    · intro v hv hv_norm
      have hy_norm : ‖(x + v) - x‖ < ε := by simpa only [add_sub_cancel_left] using hv_norm
      have hSign : arrPtSign planes (x + v) = τ := by
        funext i
        by_cases h1 : τ i = 1
        · have hv0 : inner ℝ (planes[i.val]'i.isLt).1 v = 0 := hv i h1
          have hx1 : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 :=
            (hPtSign1 x i).mp ((congrFun hx_sign i).trans h1)
          rw [h1]
          refine (hPtSign1 (x + v) i).mpr ?_
          rw [inner_add_right, hx1, hv0, add_zero]
        · exact hStrictPres (x + v) hy_norm i h1
      refine ⟨?_, hSign⟩
      intro j
      rcases abs_le.mp (hx_cube j) with ⟨hx_lo, hx_hi⟩
      obtain ⟨i_lo, hi_lo⟩ := hPlaneLo j
      obtain ⟨i_hi, hi_hi⟩ := hPlaneHi j
      have hx_ne0 : arrPtSign planes x i_lo ≠ 0 := by
        rw [hPtSign_ne0, hi_lo, hInnerAxis]
        exact hx_lo
      have hxv_ne0 : arrPtSign planes (x + v) i_lo ≠ 0 := by
        rwa [hSign, ← hx_sign]
      have hxv_lo : -R_box ≤ (x + v) j := by
        have h := (hPtSign_ne0 (x + v) i_lo).mp hxv_ne0
        rwa [hi_lo, hInnerAxis] at h
      have hx_ne2 : arrPtSign planes x i_hi ≠ 2 := by
        rw [hPtSign_ne2, hi_hi, hInnerAxis]
        exact hx_hi
      have hxv_ne2 : arrPtSign planes (x + v) i_hi ≠ 2 := by
        rwa [hSign, ← hx_sign]
      have hxv_hi : (x + v) j ≤ R_box := by
        have h := (hPtSign_ne2 (x + v) i_hi).mp hxv_ne2
        rwa [hi_hi, hInnerAxis] at h
      exact abs_le.mpr ⟨hxv_lo, hxv_hi⟩

  have hB10 : ∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
      (∀ i : Fin planes.length, τ i ≠ 1) ∧
      IsOpen (arrRelInt planes R_box τ) ∧
      arrRelInt planes R_box τ = interior (arrClosedFace planes R_box τ) ∧
      arrRelInt planes R_box τ ⊆ openCube3 R_box := by
    intro τ hτ hRk3
    have hTop : arrDirSubmod planes τ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change arrRank planes τ = Module.finrank ℝ R3
      rw [hRk3, finrank_euclideanSpace_fin]
    have hNe1 : ∀ i : Fin planes.length, τ i ≠ 1 := by
      intro i h1
      have hp_mem : (planes[i.val]'i.isLt).1 ∈ arrDirSubmod planes τ := by
        rw [hTop]; exact Submodule.mem_top
      have h0 : inner ℝ (planes[i.val]'i.isLt).1 (planes[i.val]'i.isLt).1 = 0 := hp_mem i h1
      exact hNe0 _ (List.getElem_mem _) (inner_self_eq_zero.mp h0)
    have hOpen : IsOpen (arrRelInt planes R_box τ) := by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨ε, hε, _, hDir⟩ := hB9 τ hτ x hx
      refine ⟨ε, hε, fun y hy => ?_⟩
      have hy_norm : ‖y - x‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      have hy_mem : y - x ∈ arrDirSubmod planes τ := by rw [hTop]; exact Submodule.mem_top
      have hxv := hDir (y - x) hy_mem hy_norm
      rwa [add_sub_cancel] at hxv
    have hIntEq : arrRelInt planes R_box τ = interior (arrClosedFace planes R_box τ) := by
      refine Set.Subset.antisymm ?_ ?_
      · refine interior_maximal ?_ hOpen
        intro x hx
        exact (hB5 τ hτ x hx.1).mpr (hx.2 ▸ hB1 τ)
      · intro x hx
        have hx_cl : x ∈ arrClosedFace planes R_box τ := interior_subset hx
        obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        refine ⟨hx_cl.1, ?_⟩
        funext i
        have hp0 : (planes[i.val]'i.isLt).1 ≠ 0 := hNe0 _ (List.getElem_mem _)
        have hp_norm : 0 < ‖(planes[i.val]'i.isLt).1‖ := norm_pos_iff.mpr hp0
        have hp_ne0 : ‖(planes[i.val]'i.isLt).1‖ ≠ 0 := ne_of_gt hp_norm
        let t : ℝ := δ / (2 * ‖(planes[i.val]'i.isLt).1‖)
        have ht_pos : 0 < t := div_pos hδ (by linarith)
        have ht_norm : ‖t • (planes[i.val]'i.isLt).1‖ < δ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have h1 : t * ‖(planes[i.val]'i.isLt).1‖ = δ / 2 := by
            dsimp only [t]; field_simp [hp_ne0]
          linarith
        rcases hFin3 (τ i) with h0 | h1 | h2
        · rw [h0]
          have hle : inner ℝ (planes[i.val]'i.isLt).1 x ≤ (planes[i.val]'i.isLt).2 :=
            (hx_cl.2 i).1 (by rw [h0]; decide)
          refine (hPtSign0 x i).mpr (lt_of_le_of_ne hle fun heq => ?_)
          have hz_mem : x + t • (planes[i.val]'i.isLt).1 ∈ Metric.ball x δ := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact ht_norm
          have hz_cl : x + t • (planes[i.val]'i.isLt).1 ∈ arrClosedFace planes R_box τ :=
            interior_subset (hBall hz_mem)
          have hz_le : inner ℝ (planes[i.val]'i.isLt).1 (x + t • (planes[i.val]'i.isLt).1) ≤
              (planes[i.val]'i.isLt).2 := (hz_cl.2 i).1 (by rw [h0]; decide)
          have hz_eq : inner ℝ (planes[i.val]'i.isLt).1 (x + t • (planes[i.val]'i.isLt).1) =
              (planes[i.val]'i.isLt).2 + t * ‖(planes[i.val]'i.isLt).1‖ ^ 2 := by
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
          have hpos_sq : 0 < t * ‖(planes[i.val]'i.isLt).1‖ ^ 2 :=
            mul_pos ht_pos (sq_pos_of_pos hp_norm)
          linarith
        · exact absurd h1 (hNe1 i)
        · rw [h2]
          have hge : (planes[i.val]'i.isLt).2 ≤ inner ℝ (planes[i.val]'i.isLt).1 x :=
            (hx_cl.2 i).2 (by rw [h2]; decide)
          refine (hPtSign2 x i).mpr (lt_of_le_of_ne hge fun heq => ?_)
          have hz_mem : x - t • (planes[i.val]'i.isLt).1 ∈ Metric.ball x δ := by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact ht_norm
          have hz_cl : x - t • (planes[i.val]'i.isLt).1 ∈ arrClosedFace planes R_box τ :=
            interior_subset (hBall hz_mem)
          have hz_ge : (planes[i.val]'i.isLt).2 ≤
              inner ℝ (planes[i.val]'i.isLt).1 (x - t • (planes[i.val]'i.isLt).1) :=
            (hz_cl.2 i).2 (by rw [h2]; decide)
          have hz_eq : inner ℝ (planes[i.val]'i.isLt).1 (x - t • (planes[i.val]'i.isLt).1) =
              (planes[i.val]'i.isLt).2 - t * ‖(planes[i.val]'i.isLt).1‖ ^ 2 := by
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ← heq]
          have hpos_sq : 0 < t * ‖(planes[i.val]'i.isLt).1‖ ^ 2 :=
            mul_pos ht_pos (sq_pos_of_pos hp_norm)
          linarith
    have hSubOpen : arrRelInt planes R_box τ ⊆ openCube3 R_box := by
      intro x ⟨hx_cube, hx_sign⟩ j
      rcases abs_le.mp (hx_cube j) with ⟨hx_lo, hx_hi⟩
      obtain ⟨i_lo, hi_lo⟩ := hPlaneLo j
      obtain ⟨i_hi, hi_hi⟩ := hPlaneHi j
      have hne_lo : x j ≠ -R_box := by
        intro heq
        have hs1 : arrPtSign planes x i_lo = 1 := by
          rw [hPtSign1, hi_lo, hInnerAxis]
          exact heq
        rw [congrFun hx_sign i_lo] at hs1
        exact hNe1 i_lo hs1
      have hne_hi : x j ≠ R_box := by
        intro heq
        have hs1 : arrPtSign planes x i_hi = 1 := by
          rw [hPtSign1, hi_hi, hInnerAxis]
          exact heq
        rw [congrFun hx_sign i_hi] at hs1
        exact hNe1 i_hi hs1
      exact abs_lt.mpr ⟨lt_of_le_of_ne hx_lo hne_lo.symm, lt_of_le_of_ne hx_hi hne_hi⟩
    exact ⟨hNe1, hOpen, hIntEq, hSubOpen⟩

  have hB11 : ∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
      arrSignLe σ τ →
      ∀ x ∈ arrRelInt planes R_box σ, ∀ y ∈ arrRelInt planes R_box τ,
        x ∈ openCube3 R_box → y ∈ openCube3 R_box := by
    intro σ _ τ _ hLe x ⟨_, hx_sign⟩ y ⟨_, hy_sign⟩ hx_open j
    rcases abs_lt.mp (hx_open j) with ⟨hx_lo, hx_hi⟩
    obtain ⟨i_lo, hi_lo⟩ := hPlaneLo j
    obtain ⟨i_hi, hi_hi⟩ := hPlaneHi j
    have hσ_lo : σ i_lo = 2 := by
      rw [← congrFun hx_sign i_lo, hPtSign2, hi_lo, hInnerAxis]
      exact hx_lo
    have hτ_lo : τ i_lo = 2 := by
      rcases hLe i_lo with hEq | h1
      · exact hEq.symm.trans hσ_lo
      · rw [hσ_lo] at h1; exact absurd h1 (by decide)
    have hy_lo : -R_box < y j := by
      have h : (planes[i_lo.val]'i_lo.isLt).2 < inner ℝ (planes[i_lo.val]'i_lo.isLt).1 y :=
        (hPtSign2 y i_lo).mp ((congrFun hy_sign i_lo).trans hτ_lo)
      rwa [hi_lo, hInnerAxis] at h
    have hσ_hi : σ i_hi = 0 := by
      rw [← congrFun hx_sign i_hi, hPtSign0, hi_hi, hInnerAxis]
      exact hx_hi
    have hτ_hi : τ i_hi = 0 := by
      rcases hLe i_hi with hEq | h1
      · exact hEq.symm.trans hσ_hi
      · rw [hσ_hi] at h1; exact absurd h1 (by decide)
    have hy_hi : y j < R_box := by
      have h : inner ℝ (planes[i_hi.val]'i_hi.isLt).1 y < (planes[i_hi.val]'i_hi.isLt).2 :=
        (hPtSign0 y i_hi).mp ((congrFun hy_sign i_hi).trans hτ_hi)
      rwa [hi_hi, hInnerAxis] at h
    exact abs_lt.mpr ⟨hy_lo, hy_hi⟩

  have hB12 : ∀ τ ∈ arrRealizable planes R_box,
      ∀ x ∈ arrClosedFace planes R_box τ, ∀ y ∈ arrClosedFace planes R_box τ,
        ‖x - y‖ < 2 * (R_box / (N_grid : ℝ)) := by
    intro τ hτ x hx y hy
    obtain ⟨z, hz_cube, hz_sign⟩ := (hReal_iff τ).mp hτ
    have hSlab : ∀ j : Fin 3, ∃ a : ℝ,
        ∀ u ∈ arrClosedFace planes R_box τ, a ≤ u j ∧ u j ≤ a + h_step := by
      intro j
      rcases abs_le.mp (hz_cube j) with ⟨hz_lo, hz_hi⟩
      rcases lt_or_eq_of_le hz_hi with hz_lt | hz_eq
      · let q : ℝ := (z j + R_box) / h_step
        have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hh_pos)
        have hfl_nonneg : 0 ≤ Int.floor q := Int.floor_nonneg.mpr hq_nonneg
        have h2N_eq : ((2 * N_grid : ℕ) : ℝ) * h_step = 2 * R_box := by
          dsimp only [h_step]
          push_cast
          field_simp
        have hq_lt : q < ((2 * N_grid : ℕ) : ℝ) := by
          dsimp only [q]
          rw [div_lt_iff₀ hh_pos, h2N_eq]
          linarith
        have hfl_lt : Int.floor q < ((2 * N_grid : ℕ) : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast hq_lt)
        let k : ℕ := (Int.floor q).toNat
        have hk_int : (k : ℤ) = Int.floor q := Int.toNat_of_nonneg hfl_nonneg
        have hk_real : (k : ℝ) = (Int.floor q : ℝ) := by exact_mod_cast hk_int
        have hk_lt_2N : k < 2 * N_grid := by
          have : (k : ℤ) < ((2 * N_grid : ℕ) : ℤ) := hk_int.trans_lt hfl_lt
          exact_mod_cast this
        have hk0 : k < 2 * N_grid + 1 := by omega
        have hk1 : k + 1 < 2 * N_grid + 1 := by omega
        let a : ℝ := -R_box + (k : ℝ) * h_step
        have ha_le_z : a ≤ z j := by
          have hfl_le : (k : ℝ) ≤ (z j + R_box) / h_step := by
            rw [hk_real]; exact Int.floor_le q
          have hmul : (k : ℝ) * h_step ≤ z j + R_box := (le_div_iff₀ hh_pos).mp hfl_le
          dsimp only [a]; linarith
        have hz_lt_ah : z j < a + h_step := by
          have hlt_fl : (z j + R_box) / h_step < (k : ℝ) + 1 := by
            rw [hk_real]; exact Int.lt_floor_add_one q
          have hmul : z j + R_box < ((k : ℝ) + 1) * h_step := (div_lt_iff₀ hh_pos).mp hlt_fl
          dsimp only [a]; linarith
        obtain ⟨i₀, hi₀⟩ := hGridPlane j k hk0
        obtain ⟨i₁, hi₁⟩ := hGridPlane j (k + 1) hk1
        have hi₁_eq : planes[i₁.val]'i₁.isLt = (arrAxisVec j, a + h_step) := by
          rw [hi₁]; congr 1; dsimp only [a]; push_cast; ring
        have hτ0 : τ i₀ ≠ 0 := by
          rw [← congrFun hz_sign i₀, hPtSign_ne0, hi₀, hInnerAxis]
          exact ha_le_z
        have hτ1 : τ i₁ = 0 := by
          rw [← congrFun hz_sign i₁, hPtSign0, hi₁_eq, hInnerAxis]
          exact hz_lt_ah
        refine ⟨a, fun u hu => ⟨?_, ?_⟩⟩
        · have h := (hu.2 i₀).2 hτ0
          rwa [hi₀, hInnerAxis] at h
        · have h := (hu.2 i₁).1 (by rw [hτ1]; decide)
          rwa [hi₁_eq, hInnerAxis] at h
      · obtain ⟨i_hi, hi_hi⟩ := hPlaneHi j
        have hτ_hi : τ i_hi = 1 := by
          rw [← congrFun hz_sign i_hi, hPtSign1, hi_hi, hInnerAxis]
          exact hz_eq
        refine ⟨R_box - h_step, fun u hu => ?_⟩
        have hu_le : u j ≤ R_box := by
          have h := (hu.2 i_hi).1 (by rw [hτ_hi]; decide)
          rwa [hi_hi, hInnerAxis] at h
        have hu_ge : R_box ≤ u j := by
          have h := (hu.2 i_hi).2 (by rw [hτ_hi]; decide)
          rwa [hi_hi, hInnerAxis] at h
        exact ⟨by linarith, by linarith⟩
    have hDiffSq : ∀ j : Fin 3, (x j - y j) ^ 2 ≤ h_step ^ 2 := by
      intro j
      obtain ⟨a, ha⟩ := hSlab j
      rcases ha x hx with ⟨hx_lo, hx_hi⟩
      rcases ha y hy with ⟨hy_lo, hy_hi⟩
      nlinarith
    have hnorm_sq : ‖x - y‖ ^ 2 = ∑ j : Fin 3, ‖(x - y).ofLp j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - y)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(x - y).ofLp 0‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      change ‖x 0 - y 0‖ ^ 2 = (x 0 - y 0) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have h1' : ‖(x - y).ofLp 1‖ ^ 2 = (x 1 - y 1) ^ 2 := by
      change ‖x 1 - y 1‖ ^ 2 = (x 1 - y 1) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have h2' : ‖(x - y).ofLp 2‖ ^ 2 = (x 2 - y 2) ^ 2 := by
      change ‖x 2 - y 2‖ ^ 2 = (x 2 - y 2) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have hd0 := hDiffSq 0; have hd1 := hDiffSq 1; have hd2 := hDiffSq 2
    have hh_sq_pos : 0 < h_step ^ 2 := sq_pos_of_pos hh_pos
    change ‖x - y‖ < 2 * h_step
    nlinarith [norm_nonneg (x - y)]

  exact ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12⟩


theorem arr_krein_milman_barycenter_and_closure : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetBasicAndMeshSpec planes R_box N_grid →
      ArrPosetBarycenterSpec planes R_box :=
by
  intro planes R_box N_grid _hGrid hBasic
  rcases hBasic with ⟨hRefl, hTrans, _hAntisymm, hCubePt, hClosedIff, hSubIff,
    hRkCompConv, hRkLt, hLocOpen, _hRk3, hUpOpenPts, hMesh⟩
  have hFin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by
    intro c
    fin_cases c <;> simp
  have ptSign_zero_iff : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
    intro x i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · simp [hlt]
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h hlt
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h hlt
  have ptSign_one_iff : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro x i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; linarith
    · simp [heq]
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h heq
  have ptSign_two_iff : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
    intro x i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; linarith
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; linarith
    · constructor
      · intro _
        rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 x) (planes[i.val]'i.isLt).2 with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact absurd h2 heq
        · exact h3
      · intro _; rfl
  have closedFace_eq_on_one : ∀ (τ : ArrSign planes.length) (x : R3),
      x ∈ arrClosedFace planes R_box τ →
      ∀ i : Fin planes.length, τ i = 1 →
        inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro τ x hx i hi
    have h1 : inner ℝ (planes[i.val]'i.isLt).1 x ≤ (planes[i.val]'i.isLt).2 :=
      (hx.2 i).1 (by rw [hi]; decide)
    have h2 : (planes[i.val]'i.isLt).2 ≤ inner ℝ (planes[i.val]'i.isLt).1 x :=
      (hx.2 i).2 (by rw [hi]; decide)
    exact le_antisymm h1 h2
  have relInt_sub_closedFace : ∀ τ ∈ arrRealizable planes R_box,
      arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
    intro τ hτ x hx
    rw [hClosedIff τ hτ x hx.1, hx.2]
    exact hRefl τ
  have repPt_mem_relInt : ∀ τ ∈ arrRealizable planes R_box,
      arrRepPt planes R_box τ ∈ arrRelInt planes R_box τ := by
    intro τ hτ
    have hne : (arrRelInt planes R_box τ).Nonempty :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ).2
    unfold arrRepPt
    simp only [hne, ↓reduceDIte]
    exact Classical.choose_spec hne
  have repPt_mem_closedFace : ∀ τ ∈ arrRealizable planes R_box,
      arrRepPt planes R_box τ ∈ arrClosedFace planes R_box τ :=
    fun τ hτ => relInt_sub_closedFace τ hτ (repPt_mem_relInt τ hτ)
  have hRk0_props : ∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 0 →
      arrVerts0 planes R_box τ = {τ} ∧
      arrBary planes R_box τ = arrRepPt planes R_box τ ∧
      arrRelInt planes R_box τ = {arrBary planes R_box τ} ∧
      arrClosedFace planes R_box τ = {arrBary planes R_box τ} := by
    intro τ hτ hRk0
    let p₀ : R3 := arrRepPt planes R_box τ
    have hp₀_rel : p₀ ∈ arrRelInt planes R_box τ := repPt_mem_relInt τ hτ
    have hp₀_cl : p₀ ∈ arrClosedFace planes R_box τ := repPt_mem_closedFace τ hτ
    have hBot : arrDirSubmod planes τ = ⊥ := Submodule.finrank_eq_zero.mp hRk0
    have hCl_sub : arrClosedFace planes R_box τ ⊆ {p₀} := by
      intro x hx
      have hmem : x - p₀ ∈ arrDirSubmod planes τ := by
        intro i hi
        rw [inner_sub_right, closedFace_eq_on_one τ x hx i hi,
          closedFace_eq_on_one τ p₀ hp₀_cl i hi, sub_self]
      rw [hBot, Submodule.mem_bot ℝ] at hmem
      exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hmem)
    have hCl_eq : arrClosedFace planes R_box τ = {p₀} :=
      Set.Subset.antisymm hCl_sub (Set.singleton_subset_iff.mpr hp₀_cl)
    have hRel_eq : arrRelInt planes R_box τ = {p₀} :=
      Set.Subset.antisymm
        (Set.Subset.trans (relInt_sub_closedFace τ hτ) hCl_sub)
        (Set.singleton_subset_iff.mpr hp₀_rel)
    have hV0_eq : arrVerts0 planes R_box τ = {τ} := by
      ext ν
      unfold arrVerts0
      rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _, Finset.mem_singleton]
      constructor
      · rintro ⟨hν_real, _, hLe_ντ⟩
        by_contra hNe
        have hlt : arrRank planes ν < arrRank planes τ :=
          hRkLt ν hν_real τ hτ ⟨hLe_ντ, hNe⟩
        omega
      · intro hEq
        rw [hEq]
        exact ⟨hτ, hRk0, hRefl τ⟩
    have hBary_eq : arrBary planes R_box τ = p₀ := by
      dsimp only [arrBary, p₀]
      rw [hV0_eq, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_smul]
    refine ⟨hV0_eq, hBary_eq, ?_, ?_⟩
    · rwa [hBary_eq]
    · rwa [hBary_eq]
  let V_set : ArrSign planes.length → Set R3 := fun τ =>
    (arrRepPt planes R_box) '' (arrVerts0 planes R_box τ : Set (ArrSign planes.length))
  let H_hull : ArrSign planes.length → Set R3 := fun τ =>
    convexHull ℝ (V_set τ)
  have hVset_sub_cl : ∀ τ ∈ arrRealizable planes R_box,
      V_set τ ⊆ arrClosedFace planes R_box τ := by
    rintro τ hτ _ ⟨ν, hν, rfl⟩
    have hν_mem : ν ∈ arrVerts0 planes R_box τ := Finset.mem_coe.mp hν
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_mem with
      ⟨hν_real, _, hLe_ντ⟩
    exact (hSubIff ν hν_real τ hτ).mpr hLe_ντ (repPt_mem_closedFace ν hν_real)
  have hHull_sub_cl : ∀ τ ∈ arrRealizable planes R_box,
      H_hull τ ⊆ arrClosedFace planes R_box τ :=
    fun τ hτ => convexHull_min (hVset_sub_cl τ hτ) (hRkCompConv τ hτ).2.2.1
  have hCl_sub_hull_rk : ∀ k : ℕ, ∀ τ ∈ arrRealizable planes R_box,
      arrRank planes τ = k → arrClosedFace planes R_box τ ⊆ H_hull τ := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih τ hτ hRk
    have hBdry : ∀ y ∈ arrClosedFace planes R_box τ,
        y ∉ arrRelInt planes R_box τ → y ∈ H_hull τ := by
      intro y hy hny
      let σ : ArrSign planes.length := arrPtSign planes y
      obtain ⟨hσ_real, hy_rel_σ⟩ := hCubePt y hy.1
      have hy_cl_σ : y ∈ arrClosedFace planes R_box σ :=
        relInt_sub_closedFace σ hσ_real hy_rel_σ
      have hLe_στ : arrSignLe σ τ := (hClosedIff τ hτ y hy.1).mp hy
      have hne_στ : σ ≠ τ := fun hEq => hny ⟨hy.1, hEq⟩
      have hRk_σ_lt : arrRank planes σ < k :=
        hRk ▸ hRkLt σ hσ_real τ hτ ⟨hLe_στ, hne_στ⟩
      have hy_Hσ : y ∈ H_hull σ := ih (arrRank planes σ) hRk_σ_lt σ hσ_real rfl hy_cl_σ
      have hV0_mono : arrVerts0 planes R_box σ ⊆ arrVerts0 planes R_box τ := by
        intro ν hν
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν with
          ⟨hν_real, hν_rk0, hLe_νσ⟩
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hν_real, hν_rk0, hTrans ν σ τ hLe_νσ hLe_στ⟩
      exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hV0_mono)) hy_Hσ
    intro x hx
    by_cases hx_rel : x ∈ arrRelInt planes R_box τ
    · by_cases hk0 : k = 0
      · have hRk0 : arrRank planes τ = 0 := hRk.trans hk0
        obtain ⟨hV0_eq, hBary_eq, _, hCl_eq⟩ := hRk0_props τ hτ hRk0
        have hx_eq : x = arrRepPt planes R_box τ := by
          rw [hCl_eq, hBary_eq] at hx
          exact Set.mem_singleton_iff.mp hx
        have hτ_in_V0 : τ ∈ (arrVerts0 planes R_box τ : Set (ArrSign planes.length)) := by
          rw [hV0_eq]
          simp
        rw [hx_eq]
        exact subset_convexHull ℝ (V_set τ) (Set.mem_image_of_mem _ hτ_in_V0)
      · have hRk_ne0 : arrRank planes τ ≠ 0 := by omega
        have hNeBot : arrDirSubmod planes τ ≠ ⊥ :=
          (Submodule.finrank_eq_zero).not.mp hRk_ne0
        obtain ⟨d, hd_mem, hd_ne⟩ := (Submodule.ne_bot_iff (arrDirSubmod planes τ)).mp hNeBot
        have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        have hd_norm_ne : ‖d‖ ≠ 0 := ne_of_gt hd_pos
        let γ : ℝ → R3 := fun t => x + t • d
        have hCont_γ : Continuous γ :=
          continuous_const.add (continuous_id.smul continuous_const)
        let I : Set ℝ := γ ⁻¹' arrClosedFace planes R_box τ
        have h0_mem : (0 : ℝ) ∈ I := by
          change x + (0 : ℝ) • d ∈ arrClosedFace planes R_box τ
          simpa using hx
        have hI_ne : I.Nonempty := ⟨0, h0_mem⟩
        have hCl_I : IsClosed I := (hRkCompConv τ hτ).2.1.isClosed.preimage hCont_γ
        let M : ℝ := (2 * (R_box / (N_grid : ℝ))) / ‖d‖
        have hSub_I : I ⊆ Set.Icc (-M) M := by
          intro t ht
          have hlt_mesh : ‖(x + t • d) - x‖ < 2 * (R_box / (N_grid : ℝ)) :=
            hMesh τ hτ (x + t • d) ht x hx
          have hnorm_td : ‖(x + t • d) - x‖ = |t| * ‖d‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hle_M : |t| ≤ M := by
            dsimp only [M]
            rw [le_div_iff₀ hd_pos]
            linarith
          exact abs_le.mp hle_M
        have hComp_I : IsCompact I := IsCompact.of_isClosed_subset isCompact_Icc hCl_I hSub_I
        obtain ⟨t_min, ht_min_mem, hMin⟩ := hComp_I.exists_isMinOn hI_ne continuousOn_id
        obtain ⟨t_max, ht_max_mem, hMax⟩ := hComp_I.exists_isMaxOn hI_ne continuousOn_id
        have ht_min_le : ∀ t ∈ I, t_min ≤ t := isMinOn_iff.mp hMin
        have ht_max_ge : ∀ t ∈ I, t ≤ t_max := isMaxOn_iff.mp hMax
        let y_min : R3 := x + t_min • d
        let y_max : R3 := x + t_max • d
        have hy_min_cl : y_min ∈ arrClosedFace planes R_box τ := ht_min_mem
        have hy_max_cl : y_max ∈ arrClosedFace planes R_box τ := ht_max_mem
        have hy_min_not_rel : y_min ∉ arrRelInt planes R_box τ := by
          intro hy_rel
          obtain ⟨ε, hε_pos, _, hStep⟩ := hLocOpen τ hτ y_min hy_rel
          let δ : ℝ := ε / (2 * ‖d‖)
          have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
          let v : R3 := (-δ) • d
          have hv_mem : v ∈ arrDirSubmod planes τ := Submodule.smul_mem _ (-δ) hd_mem
          have hv_norm : ‖v‖ < ε := by
            have hnorm_v : ‖v‖ = ε / 2 := by
              dsimp only [v]
              rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
              dsimp only [δ]
              field_simp
            linarith
          have hy_step_cl : y_min + v ∈ arrClosedFace planes R_box τ :=
            relInt_sub_closedFace τ hτ (hStep v hv_mem hv_norm)
          have hEq_step : y_min + v = x + (t_min - δ) • d := by
            dsimp only [y_min, v]
            rw [add_assoc, ← add_smul, ← sub_eq_add_neg]
          have hmem_step : t_min - δ ∈ I := by
            change x + (t_min - δ) • d ∈ arrClosedFace planes R_box τ
            rwa [← hEq_step]
          have hle_step : t_min ≤ t_min - δ := ht_min_le (t_min - δ) hmem_step
          linarith
        have hy_max_not_rel : y_max ∉ arrRelInt planes R_box τ := by
          intro hy_rel
          obtain ⟨ε, hε_pos, _, hStep⟩ := hLocOpen τ hτ y_max hy_rel
          let δ : ℝ := ε / (2 * ‖d‖)
          have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
          let v : R3 := δ • d
          have hv_mem : v ∈ arrDirSubmod planes τ := Submodule.smul_mem _ δ hd_mem
          have hv_norm : ‖v‖ < ε := by
            have hnorm_v : ‖v‖ = ε / 2 := by
              dsimp only [v]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
              dsimp only [δ]
              field_simp
            linarith
          have hy_step_cl : y_max + v ∈ arrClosedFace planes R_box τ :=
            relInt_sub_closedFace τ hτ (hStep v hv_mem hv_norm)
          have hEq_step : y_max + v = x + (t_max + δ) • d := by
            dsimp only [y_max, v]
            rw [add_assoc, ← add_smul]
          have hmem_step : t_max + δ ∈ I := by
            change x + (t_max + δ) • d ∈ arrClosedFace planes R_box τ
            rwa [← hEq_step]
          have hge_step : t_max + δ ≤ t_max := ht_max_ge (t_max + δ) hmem_step
          linarith
        have ht_min_neg : t_min < 0 := by
          refine lt_of_le_of_ne (ht_min_le 0 h0_mem) ?_
          intro hEq0
          apply hy_min_not_rel
          dsimp only [y_min]
          simpa [hEq0] using hx_rel
        have ht_max_pos : 0 < t_max := by
          refine lt_of_le_of_ne (ht_max_ge 0 h0_mem) ?_
          intro hEq0
          apply hy_max_not_rel
          dsimp only [y_max]
          simpa [← hEq0] using hx_rel
        have hy_min_H : y_min ∈ H_hull τ := hBdry y_min hy_min_cl hy_min_not_rel
        have hy_max_H : y_max ∈ H_hull τ := hBdry y_max hy_max_cl hy_max_not_rel
        let denom : ℝ := t_max - t_min
        have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith
        have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
        let w₁ : ℝ := t_max / denom
        let w₂ : ℝ := (-t_min) / denom
        have hw₁_nonneg : 0 ≤ w₁ := div_nonneg (le_of_lt ht_max_pos) (le_of_lt hdenom_pos)
        have hw₂_nonneg : 0 ≤ w₂ := div_nonneg (by linarith) (le_of_lt hdenom_pos)
        have hw_sum : w₁ + w₂ = 1 := by
          dsimp only [w₁, w₂, denom]
          rw [← add_div, ← sub_eq_add_neg, div_self hdenom_ne]
        have hw_t : w₁ * t_min + w₂ * t_max = 0 := by
          dsimp only [w₁, w₂]
          field_simp
          ring
        have hw_comb : w₁ • y_min + w₂ • y_max = x := by
          dsimp only [y_min, y_max]
          calc w₁ • (x + t_min • d) + w₂ • (x + t_max • d)
              = (w₁ • x + w₂ • x) + ((w₁ * t_min) • d + (w₂ * t_max) • d) := by
                  rw [smul_add, smul_add, mul_smul, mul_smul]
                  abel
            _ = (w₁ + w₂) • x + (w₁ * t_min + w₂ * t_max) • d := by
                  rw [← add_smul, ← add_smul]
            _ = x := by
                  rw [hw_sum, hw_t, one_smul, zero_smul, add_zero]
        rw [← hw_comb]
        exact (convex_convexHull ℝ (V_set τ)) hy_min_H hy_max_H hw₁_nonneg hw₂_nonneg hw_sum
    · exact hBdry x hx hx_rel
  have hHullEq : ∀ τ ∈ arrRealizable planes R_box,
      arrClosedFace planes R_box τ = H_hull τ :=
    fun τ hτ => Set.Subset.antisymm (hCl_sub_hull_rk (arrRank planes τ) τ hτ rfl)
      (hHull_sub_cl τ hτ)
  have hV0_ne : ∀ τ ∈ arrRealizable planes R_box,
      (arrVerts0 planes R_box τ).Nonempty := by
    intro τ hτ
    by_contra hNotNe
    have hEmpty : arrVerts0 planes R_box τ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hNotNe
    have hp₀ : arrRepPt planes R_box τ ∈ H_hull τ := by
      rw [← hHullEq τ hτ]
      exact repPt_mem_closedFace τ hτ
    dsimp only [H_hull, V_set] at hp₀
    rw [hEmpty, Finset.coe_empty, Set.image_empty, convexHull_empty] at hp₀
    exact hp₀
  have hBary_cl : ∀ τ ∈ arrRealizable planes R_box,
      arrBary planes R_box τ ∈ arrClosedFace planes R_box τ := by
    intro τ hτ
    let V₀ := arrVerts0 planes R_box τ
    have hCard_pos : 0 < V₀.card := Finset.card_pos.mpr (hV0_ne τ hτ)
    have hCard_rpos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.mpr hCard_pos
    have hCard_rne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hCard_rpos
    have hEq_sum : arrBary planes R_box τ =
        ∑ ν ∈ V₀, (V₀.card : ℝ)⁻¹ • arrRepPt planes R_box ν := by
      dsimp only [arrBary, V₀]
      rw [Finset.smul_sum]
    rw [hEq_sum]
    refine (hRkCompConv τ hτ).2.2.1.sum_mem (fun _ _ => inv_nonneg.mpr (le_of_lt hCard_rpos)) ?_ ?_
    · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hCard_rne]
    · intro ν hν
      exact hVset_sub_cl τ hτ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hν))
  have hBary_rel : ∀ τ ∈ arrRealizable planes R_box,
      arrBary planes R_box τ ∈ arrRelInt planes R_box τ := by
    intro τ hτ
    let V₀ := arrVerts0 planes R_box τ
    let b := arrBary planes R_box τ
    have hb_cl : b ∈ arrClosedFace planes R_box τ := hBary_cl τ hτ
    have hb_le : arrSignLe (arrPtSign planes b) τ :=
      (hClosedIff τ hτ b hb_cl.1).mp hb_cl
    refine ⟨hb_cl.1, ?_⟩
    funext i
    rcases hb_le i with hEq | hb1
    · exact hEq
    · by_cases hti1 : τ i = 1
      · exact hb1.trans hti1.symm
      · exfalso
        let p := planes[i.val]'i.isLt
        have hCard_pos : 0 < V₀.card := Finset.card_pos.mpr (hV0_ne τ hτ)
        have hCard_rpos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.mpr hCard_pos
        have hCard_rne : (V₀.card : ℝ) ≠ 0 := ne_of_gt hCard_rpos
        have hInner_b : inner ℝ p.1 b = p.2 := (ptSign_one_iff b i).mp hb1
        have hSum_eq : ∑ ν ∈ V₀, inner ℝ p.1 (arrRepPt planes R_box ν) = ∑ _ν ∈ V₀, p.2 := by
          have hExp : inner ℝ p.1 b =
              (V₀.card : ℝ)⁻¹ * ∑ ν ∈ V₀, inner ℝ p.1 (arrRepPt planes R_box ν) := by
            dsimp only [b, arrBary, V₀]
            rw [real_inner_smul_right, inner_sum]
          rw [hInner_b] at hExp
          have hMul : ∑ ν ∈ V₀, inner ℝ p.1 (arrRepPt planes R_box ν) = (V₀.card : ℝ) * p.2 := by
            calc ∑ ν ∈ V₀, inner ℝ p.1 (arrRepPt planes R_box ν)
                = (V₀.card : ℝ) * ((V₀.card : ℝ)⁻¹ *
                    ∑ ν ∈ V₀, inner ℝ p.1 (arrRepPt planes R_box ν)) := by
                    field_simp
              _ = (V₀.card : ℝ) * p.2 := by rw [← hExp]
          rw [hMul, Finset.sum_const, nsmul_eq_mul]
        have hAll_eq : ∀ ν ∈ V₀, inner ℝ p.1 (arrRepPt planes R_box ν) = p.2 := by
          rcases hFin3 (τ i) with hti0 | hti_one | hti2
          · have hNonneg : ∀ ν ∈ V₀, 0 ≤ p.2 - inner ℝ p.1 (arrRepPt planes R_box ν) := by
              intro ν hν
              have hν_cl : arrRepPt planes R_box ν ∈ arrClosedFace planes R_box τ :=
                hVset_sub_cl τ hτ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hν))
              have hle : inner ℝ p.1 (arrRepPt planes R_box ν) ≤ p.2 :=
                (hν_cl.2 i).1 (by rw [hti0]; decide)
              linarith
            have hDiff_zero : ∑ ν ∈ V₀, (p.2 - inner ℝ p.1 (arrRepPt planes R_box ν)) = 0 := by
              rw [Finset.sum_sub_distrib, hSum_eq, sub_self]
            have hZero_all := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hDiff_zero
            intro ν hν
            linarith [hZero_all ν hν]
          · exact absurd hti_one hti1
          · have hNonneg : ∀ ν ∈ V₀, 0 ≤ inner ℝ p.1 (arrRepPt planes R_box ν) - p.2 := by
              intro ν hν
              have hν_cl : arrRepPt planes R_box ν ∈ arrClosedFace planes R_box τ :=
                hVset_sub_cl τ hτ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hν))
              have hge : p.2 ≤ inner ℝ p.1 (arrRepPt planes R_box ν) :=
                (hν_cl.2 i).2 (by rw [hti2]; decide)
              linarith
            have hDiff_zero : ∑ ν ∈ V₀, (inner ℝ p.1 (arrRepPt planes R_box ν) - p.2) = 0 := by
              rw [Finset.sum_sub_distrib, hSum_eq, sub_self]
            have hZero_all := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hDiff_zero
            intro ν hν
            linarith [hZero_all ν hν]
        let S_eq : Set R3 := {u : R3 | inner ℝ p.1 u = p.2}
        have hConv_Seq : Convex ℝ S_eq := by
          intro u hu v hv a c _ _ hac
          change inner ℝ p.1 (a • u + c • v) = p.2
          have hu' : inner ℝ p.1 u = p.2 := hu
          have hv' : inner ℝ p.1 v = p.2 := hv
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu', hv']
          calc a * p.2 + c * p.2 = (a + c) * p.2 := by ring
            _ = p.2 := by rw [hac, one_mul]
        have hV_sub_Seq : V_set τ ⊆ S_eq := by
          rintro _ ⟨ν, hν, rfl⟩
          exact hAll_eq ν (Finset.mem_coe.mp hν)
        have hCl_sub_Seq : arrClosedFace planes R_box τ ⊆ S_eq := by
          rw [hHullEq τ hτ]
          exact convexHull_min hV_sub_Seq hConv_Seq
        let x₀ : R3 := arrRepPt planes R_box τ
        have hx₀_rel : x₀ ∈ arrRelInt planes R_box τ := repPt_mem_relInt τ hτ
        have hx₀_eq : inner ℝ p.1 x₀ = p.2 := hCl_sub_Seq (repPt_mem_closedFace τ hτ)
        have hx₀_sign1 : arrPtSign planes x₀ i = 1 := (ptSign_one_iff x₀ i).mpr hx₀_eq
        rw [hx₀_rel.2] at hx₀_sign1
        exact hti1 hx₀_sign1
  have hClosure_eq : ∀ τ ∈ arrRealizable planes R_box,
      arrClosedFace planes R_box τ = closure (arrRelInt planes R_box τ) := by
    intro τ hτ
    refine Set.Subset.antisymm ?_
      (closure_minimal (relInt_sub_closedFace τ hτ) (hRkCompConv τ hτ).2.1.isClosed)
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let b : R3 := arrBary planes R_box τ
    have hb_rel : b ∈ arrRelInt planes R_box τ := hBary_rel τ hτ
    have hb_cl : b ∈ arrClosedFace planes R_box τ := hBary_cl τ hτ
    let D : ℝ := 2 * (‖x - b‖ + 1)
    have hnorm_nonneg : 0 ≤ ‖x - b‖ := norm_nonneg (x - b)
    have hD_pos : 0 < D := by dsimp only [D]; linarith
    let t : ℝ := min 1 (ε / D)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε hD_pos)
    have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
    have ht_le1 : t ≤ 1 := min_le_left 1 (ε / D)
    have ht_le_div : t ≤ ε / D := min_le_right 1 (ε / D)
    have h1t_nonneg : 0 ≤ 1 - t := by linarith
    let z : R3 := (1 - t) • x + t • b
    have hz_cl : z ∈ arrClosedFace planes R_box τ :=
      (hRkCompConv τ hτ).2.2.1 hx hb_cl h1t_nonneg ht_nonneg (by ring)
    have hz_rel : z ∈ arrRelInt planes R_box τ := by
      refine ⟨hz_cl.1, ?_⟩
      funext i
      let p := planes[i.val]'i.isLt
      have hz_in : inner ℝ p.1 z = (1 - t) * inner ℝ p.1 x + t * inner ℝ p.1 b := by
        dsimp only [z]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases hFin3 (τ i) with hti0 | hti1 | hti2
      · have hx_le : inner ℝ p.1 x ≤ p.2 := (hx.2 i).1 (by rw [hti0]; decide)
        have hb_sign0 : arrPtSign planes b i = 0 := by rw [hb_rel.2, hti0]
        have hb_lt : inner ℝ p.1 b < p.2 := (ptSign_zero_iff b i).mp hb_sign0
        have h1 := mul_le_mul_of_nonneg_left hx_le h1t_nonneg
        have h2 := mul_lt_mul_of_pos_left hb_lt ht_pos
        have h3 : (1 - t) * p.2 + t * p.2 = p.2 := by ring
        have hz_lt : inner ℝ p.1 z < p.2 := by linarith
        rw [hti0]
        exact (ptSign_zero_iff z i).mpr hz_lt
      · have hx_eq : inner ℝ p.1 x = p.2 := closedFace_eq_on_one τ x hx i hti1
        have hb_eq : inner ℝ p.1 b = p.2 := closedFace_eq_on_one τ b hb_cl i hti1
        have hz_eq : inner ℝ p.1 z = p.2 := by
          rw [hz_in, hx_eq, hb_eq]
          ring
        rw [hti1]
        exact (ptSign_one_iff z i).mpr hz_eq
      · have hx_ge : p.2 ≤ inner ℝ p.1 x := (hx.2 i).2 (by rw [hti2]; decide)
        have hb_sign2 : arrPtSign planes b i = 2 := by rw [hb_rel.2, hti2]
        have hb_gt : p.2 < inner ℝ p.1 b := (ptSign_two_iff b i).mp hb_sign2
        have h1 := mul_le_mul_of_nonneg_left hx_ge h1t_nonneg
        have h2 := mul_lt_mul_of_pos_left hb_gt ht_pos
        have h3 : (1 - t) * p.2 + t * p.2 = p.2 := by ring
        have hz_gt : p.2 < inner ℝ p.1 z := by linarith
        rw [hti2]
        exact (ptSign_two_iff z i).mpr hz_gt
    refine ⟨z, hz_rel, ?_⟩
    have hxz : x - z = t • (x - b) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hdist_eq : dist x z = t * ‖x - b‖ := by
      rw [dist_eq_norm, hxz, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
    have hle1 : t * ‖x - b‖ ≤ (ε / D) * ‖x - b‖ :=
      mul_le_mul_of_nonneg_right ht_le_div hnorm_nonneg
    have hdiv_nonneg : 0 ≤ ε / D := le_of_lt (div_pos hε hD_pos)
    have hle2 : (ε / D) * ‖x - b‖ ≤ (ε / D) * (‖x - b‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hdiv_nonneg
    have hHalf : (ε / D) * (‖x - b‖ + 1) = ε / 2 := by
      have h1 : ‖x - b‖ + 1 ≠ 0 := by linarith
      dsimp only [D]
      field_simp
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    exact ⟨hV0_ne τ hτ, hHullEq τ hτ, hBary_rel τ hτ, hClosure_eq τ hτ⟩
  · intro τ hτ hRk0
    exact ⟨(hRk0_props τ hτ hRk0).2.2.1, (hRk0_props τ hτ hRk0).2.2.2⟩
  · intro σ hσ τ hτ hLe hOpen
    exact hUpOpenPts σ hσ τ hτ hLe (arrBary planes R_box σ) (hBary_rel σ hσ)
      (arrBary planes R_box τ) (hBary_rel τ hτ) hOpen


theorem arr_graded_coatoms_and_diamond_card_two : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetBasicAndMeshSpec planes R_box N_grid →
      ArrPosetBarycenterSpec planes R_box →
      ArrPosetDiamondSpec planes R_box :=
by
  intro planes R_box N_grid hGrid hBasic hBary
  classical
  rcases hGrid with ⟨hR_pos, hN_ge1, hPlaneNe0, hSubGrid⟩
  rcases hBasic with ⟨hLe_refl, hLe_trans, hLe_antisymm, hPtReal, hClosedIff, hSubIff,
    hGeom, hRankMono, hLocOpen, hRank3, _, hMesh⟩
  rcases hBary with ⟨hBaryProps, hRank0, _⟩

  have hSign0 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 0 ↔
        inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
    intro x i
    unfold arrPtSign
    dsimp only
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 x) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
    · simp [hlt]
    · simp [heq]
    · have hnlt : ¬ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 :=
        not_lt.mpr (le_of_lt hgt)
      have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 := ne_of_gt hgt
      simp [hnlt, hne]

  have hSign1 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 1 ↔
        inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro x i
    unfold arrPtSign
    dsimp only
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 x) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
    · have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 := ne_of_lt hlt
      simp [hlt, hne]
    · simp [heq]
    · have hnlt : ¬ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 :=
        not_lt.mpr (le_of_lt hgt)
      have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 := ne_of_gt hgt
      simp [hnlt, hne]

  have hSign2 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 2 ↔
        (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
    intro x i
    unfold arrPtSign
    dsimp only
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 x) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
    · have hngt : ¬ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x :=
        not_lt.mpr (le_of_lt hlt)
      simp [hlt, hngt]
    · simp [heq]
    · have hnlt : ¬ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 :=
        not_lt.mpr (le_of_lt hgt)
      have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 := ne_of_gt hgt
      simp [hnlt, hne, hgt]

  have hFin3_ne1 : ∀ s : Fin 3, s ≠ 1 → s = 0 ∨ s = 2 := by
    intro s hs; fin_cases s <;> simp_all

  have hFin3_cases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by
    intro s; fin_cases s <;> simp

  have hRelSubClosed : ∀ τ ∈ arrRealizable planes R_box,
      arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
    intro τ hτ x hx
    rw [hClosedIff τ hτ x hx.1, hx.2]
    exact hLe_refl τ

  have hClosedEqAt1 : ∀ τ : ArrSign planes.length, ∀ x ∈ arrClosedFace planes R_box τ,
      ∀ i : Fin planes.length, τ i = 1 →
        inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro τ x hx i hi
    have h1 := (hx.2 i).1 (by rw [hi]; decide)
    have h2 := (hx.2 i).2 (by rw [hi]; decide)
    exact le_antisymm h1 h2

  have hDiff_mem_dir : ∀ τ : ArrSign planes.length,
      ∀ x ∈ arrClosedFace planes R_box τ, ∀ y ∈ arrClosedFace planes R_box τ,
        x - y ∈ arrDirSubmod planes τ := by
    intro τ x hx y hy i hi
    rw [inner_sub_right, hClosedEqAt1 τ x hx i hi, hClosedEqAt1 τ y hy i hi, sub_self]

  have hExistsDiffIdx : ∀ {σ τ : ArrSign planes.length}, arrSignLt σ τ →
      ∃ i : Fin planes.length, σ i = 1 ∧ τ i ≠ 1 := by
    rintro σ τ ⟨hLe, hNe⟩
    have hex : ∃ i : Fin planes.length, σ i ≠ τ i := by
      by_contra hall
      exact hNe (funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
    rcases hex with ⟨i, hi_ne⟩
    rcases hLe i with heq | h1
    · exact absurd heq hi_ne
    · exact ⟨i, h1, fun ht1 => hi_ne (h1.trans ht1.symm)⟩

  have hCardTwo : ∀ (F : Finset (ArrSign planes.length)) (u v : ArrSign planes.length),
      u ≠ v → u ∈ F → v ∈ F → (∀ x ∈ F, x = u ∨ x = v) → F.card = 2 := by
    intro F u v huv hu hv hall
    have hEq : F = {u, v} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hall x, fun h => by rcases h with rfl | rfl <;> assumption⟩
    rw [hEq]
    exact Finset.card_pair huv

  have hConvexRelIntLeft : ∀ τ ∈ arrRealizable planes R_box,
      ∀ a ∈ arrRelInt planes R_box τ, ∀ b ∈ arrClosedFace planes R_box τ,
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        θ • a + (1 - θ) • b ∈ arrRelInt planes R_box τ := by
    intro τ hτ a ha b hb θ hθ_pos hθ_le1
    have ha_closed : a ∈ arrClosedFace planes R_box τ := hRelSubClosed τ hτ ha
    have hz_closed : θ • a + (1 - θ) • b ∈ arrClosedFace planes R_box τ :=
      (hGeom τ hτ).2.2.1 ha_closed hb (le_of_lt hθ_pos) (by linarith) (by ring)
    refine ⟨hz_closed.1, ?_⟩
    funext i
    let p := planes[i.val]'i.isLt
    have hz_inner : inner ℝ p.1 (θ • a + (1 - θ) • b) =
        θ * inner ℝ p.1 a + (1 - θ) * inner ℝ p.1 b := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rcases hFin3_cases (τ i) with hτ0 | hτ1 | hτ2
    · rw [hτ0]
      apply (hSign0 _ i).mpr
      have ha_lt : inner ℝ p.1 a < p.2 := (hSign0 a i).mp ((congrFun ha.2 i).trans hτ0)
      have hb_le : inner ℝ p.1 b ≤ p.2 := (hb.2 i).1 (by rw [hτ0]; decide)
      change inner ℝ p.1 (θ • a + (1 - θ) • b) < p.2
      rw [hz_inner]
      nlinarith
    · rw [hτ1]
      exact (hSign1 _ i).mpr (hClosedEqAt1 τ _ hz_closed i hτ1)
    · rw [hτ2]
      apply (hSign2 _ i).mpr
      have ha_gt : p.2 < inner ℝ p.1 a := (hSign2 a i).mp ((congrFun ha.2 i).trans hτ2)
      have hb_ge : p.2 ≤ inner ℝ p.1 b := (hb.2 i).2 (by rw [hτ2]; decide)
      change p.2 < inner ℝ p.1 (θ • a + (1 - θ) • b)
      rw [hz_inner]
      nlinarith

  have hInnerAxis : ∀ (j : Fin 3) (z : R3), inner ℝ (arrAxisVec j) z = z j := by
    intro j z
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]

  have hGridBdry : ∀ j : Fin 3,
      (∃ i_lo : Fin planes.length, planes[i_lo.val]'i_lo.isLt = (arrAxisVec j, -R_box)) ∧
      (∃ i_hi : Fin planes.length, planes[i_hi.val]'i_hi.isLt = (arrAxisVec j, R_box)) := by
    intro j
    have hN_ne : (N_grid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0_lt : 0 < 2 * N_grid + 1 := by omega
    have h2N_lt : 2 * N_grid < 2 * N_grid + 1 := by omega
    have hmem_lo : (arrAxisVec j, -R_box) ∈ arrGridPlanes R_box N_grid := by
      unfold arrGridPlanes
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      simp only [List.pure_def, List.bind_eq_flatMap, List.mem_map, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨(0 : ℝ), ⟨0, h0_lt, by simp⟩, by simp⟩
    have hmem_hi : (arrAxisVec j, R_box) ∈ arrGridPlanes R_box N_grid := by
      have hEqHi : -R_box + ((2 * N_grid : ℕ) : ℝ) * (R_box / (N_grid : ℝ)) = R_box := by
        push_cast; field_simp; ring
      unfold arrGridPlanes
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      simp only [List.pure_def, List.bind_eq_flatMap, List.mem_map, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨((2 * N_grid : ℕ) : ℝ), ⟨2 * N_grid, h2N_lt, rfl⟩, Prod.ext rfl hEqHi⟩
    rcases List.mem_iff_getElem.mp (hSubGrid _ hmem_lo) with ⟨k_lo, hk_lo, hEq_lo⟩
    rcases List.mem_iff_getElem.mp (hSubGrid _ hmem_hi) with ⟨k_hi, hk_hi, hEq_hi⟩
    exact ⟨⟨⟨k_lo, hk_lo⟩, hEq_lo⟩, ⟨⟨k_hi, hk_hi⟩, hEq_hi⟩⟩

  have hAvoid : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (L : List (V →ₗ[ℝ] ℝ)),
      (∀ f ∈ L, ∃ u : V, f u ≠ 0) → ∃ d : V, ∀ f ∈ L, f d ≠ 0 := by
    intro V _ _ L
    induction L with
    | nil =>
      intro _
      exact ⟨0, by simp⟩
    | cons f fs ih =>
      intro hL
      obtain ⟨d₀, hd₀⟩ := ih (fun g hg => hL g (List.mem_cons_of_mem f hg))
      by_cases hf₀ : f d₀ ≠ 0
      · refine ⟨d₀, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact hf₀
        · exact hd₀ g hmem
      · have hfd₀ : f d₀ = 0 := not_ne_iff.mp hf₀
        obtain ⟨u, hu⟩ := hL f List.mem_cons_self
        let ratios : List ℝ := fs.map (fun g : V →ₗ[ℝ] ℝ => |g u| / |g d₀|)
        have hRatNonneg : ∀ x ∈ ratios, (0 : ℝ) ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨g, _, rfl⟩
          exact div_nonneg (abs_nonneg _) (abs_nonneg _)
        let M : ℝ := 1 + ratios.sum
        have hSumNonneg : 0 ≤ ratios.sum := List.sum_nonneg hRatNonneg
        have hM_pos : 0 < M := by dsimp only [M]; linarith
        let t : ℝ := 1 / M
        have ht_pos : 0 < t := div_pos one_pos hM_pos
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        refine ⟨d₀ + t • u, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · rw [map_add, map_smul, smul_eq_mul, hfd₀, zero_add]
          exact mul_ne_zero ht_ne hu
        · have hgd₀_ne : g d₀ ≠ 0 := hd₀ g hmem
          have hgd₀_pos : 0 < |g d₀| := abs_pos.mpr hgd₀_ne
          have hle_sum : |g u| / |g d₀| ≤ ratios.sum :=
            List.single_le_sum hRatNonneg (|g u| / |g d₀|) (List.mem_map.mpr ⟨g, hmem, rfl⟩)
          have hlt_M : |g u| / |g d₀| < M := by dsimp only [M]; linarith
          have hmul_lt : |g u| < M * |g d₀| := (div_lt_iff₀ hgd₀_pos).mp hlt_M
          have ht_lt : t * |g u| < |g d₀| := by
            dsimp only [t]
            rw [one_div, inv_mul_lt_iff₀ hM_pos]
            exact hmul_lt
          intro hzero
          rw [map_add, map_smul, smul_eq_mul] at hzero
          have heq_neg : g d₀ = -(t * g u) := eq_neg_of_add_eq_zero_left hzero
          have habs_eq : |g d₀| = t * |g u| := by
            rw [heq_neg, abs_neg, abs_mul, abs_of_pos ht_pos]
          linarith

  have hKerRank : ∀ (W : Submodule ℝ R3) (f : ↥W →ₗ[ℝ] ℝ),
      (∃ w_star : ↥W, f w_star ≠ 0) →
      Module.finrank ℝ ↥((LinearMap.ker f).map W.subtype) + 1 = Module.finrank ℝ ↥W := by
    rintro W f ⟨w_star, hw_star⟩
    have hRangeTop : LinearMap.range f = ⊤ := by
      ext r
      simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
      refine ⟨(r / f w_star) • w_star, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hw_star]
    have hRange1 : Module.finrank ℝ ↥(LinearMap.range f) = 1 := by
      rw [hRangeTop, LinearEquiv.finrank_eq Submodule.topEquiv, Module.finrank_self]
    have hAdd := LinearMap.finrank_range_add_finrank_ker f
    have hMapEq : Module.finrank ℝ ↥(LinearMap.ker f) =
        Module.finrank ℝ ↥((LinearMap.ker f).map W.subtype) :=
      LinearEquiv.finrank_eq ((LinearMap.ker f).equivMapOfInjective W.subtype W.injective_subtype)
    omega

  have hConeStep : ∀ (σ τ : ArrSign planes.length),
      σ ∈ arrRealizable planes R_box →
      τ ∈ arrRealizable planes R_box →
      arrSignLe σ τ →
      ∀ w : R3, w ∈ arrDirSubmod planes τ →
      (∀ i : Fin planes.length, σ i = 1 → τ i ≠ 1 →
        0 ≤ (inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes R_box τ - arrBary planes R_box σ))⁻¹ *
              inner ℝ (planes[i.val]'i.isLt).1 w) →
      ∃ τ' ∈ arrRealizable planes R_box,
        arrSignLe σ τ' ∧
        arrSignLe τ' τ ∧
        (∀ i : Fin planes.length, σ i ≠ 1 → τ' i = σ i) ∧
        (∀ i : Fin planes.length, τ i = 1 → τ' i = 1) ∧
        (∀ i : Fin planes.length, σ i = 1 → τ i ≠ 1 →
          (τ' i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 w = 0) ∧
          (τ' i = τ i ↔
            0 < (inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes R_box τ - arrBary planes R_box σ))⁻¹ *
                  inner ℝ (planes[i.val]'i.isLt).1 w)) := by
    intro σ τ hσ hτ hLe w hwW hwCone
    let x_σ := arrBary planes R_box σ
    let x_τ := arrBary planes R_box τ
    have hx_σ : x_σ ∈ arrRelInt planes R_box σ := (hBaryProps σ hσ).2.2.1
    have hx_τ : x_τ ∈ arrRelInt planes R_box τ := (hBaryProps τ hτ).2.2.1
    obtain ⟨ε_σ, hε_σ, hBallLe, _⟩ := hLocOpen σ hσ x_σ hx_σ
    let η_hi : Fin 3 → ℝ := fun j => if x_σ j < R_box then R_box - x_σ j else R_box
    let η_lo : Fin 3 → ℝ := fun j => if -R_box < x_σ j then x_σ j + R_box else R_box
    let η_j : Fin 3 → ℝ := fun j => min (η_hi j) (η_lo j)
    have hη_hi_pos : ∀ j : Fin 3, 0 < η_hi j := by
      intro j; dsimp only [η_hi]; split_ifs with h <;> linarith
    have hη_lo_pos : ∀ j : Fin 3, 0 < η_lo j := by
      intro j; dsimp only [η_lo]; split_ifs with h <;> linarith
    have hη_j_pos : ∀ j : Fin 3, 0 < η_j j :=
      fun j => lt_min (hη_hi_pos j) (hη_lo_pos j)
    let η_cube : ℝ := min (min (η_j 0) (η_j 1)) (η_j 2)
    have hη_cube_pos : 0 < η_cube :=
      lt_min (lt_min (hη_j_pos 0) (hη_j_pos 1)) (hη_j_pos 2)
    let η : ℝ := min ε_σ η_cube
    have hη_pos : 0 < η := lt_min hε_σ hη_cube_pos
    let D : ℝ := 2 * (‖w‖ + 1)
    have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg w]
    let s : ℝ := η / D
    have hs_pos : 0 < s := div_pos hη_pos hD_pos
    have hsw_norm : ‖s • w‖ < η := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
      dsimp only [s, D]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]
      have hw_lt : ‖w‖ < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
      nlinarith
    let y : R3 := x_σ + s • w
    have hy_cube : y ∈ closedCube3 R_box := by
      intro j
      have hη_le_j : η ≤ η_j j := by
        have h1 : η ≤ η_cube := min_le_right _ _
        fin_cases j
        · exact le_trans h1 (le_trans (min_le_left _ _) (min_le_left _ _))
        · exact le_trans h1 (le_trans (min_le_left _ _) (min_le_right _ _))
        · exact le_trans h1 (min_le_right _ _)
      have hcoord_norm : |(s • w) j| ≤ ‖s • w‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (s • w) j
      have hcoord_lt : |(s • w) j| < η_j j := lt_of_le_of_lt hcoord_norm (lt_of_lt_of_le hsw_norm hη_le_j)
      have hx_σ_abs : |x_σ j| ≤ R_box := hx_σ.1 j
      have hx_τ_abs : |x_τ j| ≤ R_box := hx_τ.1 j
      obtain ⟨⟨i_lo, hi_lo⟩, ⟨i_hi, hi_hi⟩⟩ := hGridBdry j
      have hy_j_eq : y j = x_σ j + s * w j := rfl
      have h_upper : y j ≤ R_box := by
        rcases lt_or_eq_of_le (abs_le.mp hx_σ_abs).2 with hlt | heq
        · have hlt_hi : |(s • w) j| < R_box - x_σ j := by
            have h1 : |(s • w) j| < η_hi j := lt_of_lt_of_le hcoord_lt (min_le_left _ _)
            simpa only [η_hi, hlt, ↓reduceIte] using h1
          have hsw_le : s * w j ≤ |(s • w) j| := le_abs_self (s * w j)
          linarith
        · have hσ_ihi : σ i_hi = 1 := by
            rw [← congrFun hx_σ.2 i_hi]
            apply (hSign1 x_σ i_hi).mpr
            rw [hi_hi, hInnerAxis j x_σ]
            exact heq
          by_cases hτ_ihi : τ i_hi = 1
          · have hw_j0 : w j = 0 := by
              have h0 := hwW i_hi hτ_ihi
              rwa [hi_hi, hInnerAxis j w] at h0
            rw [hy_j_eq, heq, hw_j0, mul_zero, add_zero]
          · have hcone_hi := hwCone i_hi hσ_ihi hτ_ihi
            rw [hi_hi, hInnerAxis j (x_τ - x_σ), hInnerAxis j w] at hcone_hi
            have hxτ_ne : x_τ j ≠ R_box := by
              intro hxτ_eq
              apply hτ_ihi
              rw [← congrFun hx_τ.2 i_hi]
              apply (hSign1 x_τ i_hi).mpr
              rw [hi_hi, hInnerAxis j x_τ]
              exact hxτ_eq
            have hxτ_lt : x_τ j < R_box := lt_of_le_of_ne (abs_le.mp hx_τ_abs).2 hxτ_ne
            have hdiff_neg : (x_τ - x_σ) j < 0 := by
              change x_τ j - x_σ j < 0
              linarith
            have hinv_neg : ((x_τ - x_σ) j)⁻¹ < 0 := inv_lt_zero.mpr hdiff_neg
            have hw_nonpos : w j ≤ 0 := by
              by_contra hw_pos
              have hw_pos' : 0 < w j := not_le.mp hw_pos
              have hprod_neg : ((x_τ - x_σ) j)⁻¹ * w j < 0 :=
                mul_neg_of_neg_of_pos hinv_neg hw_pos'
              linarith
            have hsw_nonpos : s * w j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_pos) hw_nonpos
            linarith
      have h_lower : -R_box ≤ y j := by
        rcases lt_or_eq_of_le (abs_le.mp hx_σ_abs).1 with hlt | heq
        · have hlt_lo : |(s • w) j| < x_σ j + R_box := by
            have h1 : |(s • w) j| < η_lo j := lt_of_lt_of_le hcoord_lt (min_le_right _ _)
            simpa only [η_lo, hlt, ↓reduceIte] using h1
          have hsw_ge : -|(s • w) j| ≤ s * w j := neg_abs_le (s * w j)
          linarith
        · have heq' : x_σ j = -R_box := heq.symm
          have hσ_ilo : σ i_lo = 1 := by
            rw [← congrFun hx_σ.2 i_lo]
            apply (hSign1 x_σ i_lo).mpr
            rw [hi_lo, hInnerAxis j x_σ]
            exact heq'
          by_cases hτ_ilo : τ i_lo = 1
          · have hw_j0 : w j = 0 := by
              have h0 := hwW i_lo hτ_ilo
              rwa [hi_lo, hInnerAxis j w] at h0
            rw [hy_j_eq, heq', hw_j0, mul_zero, add_zero]
          · have hcone_lo := hwCone i_lo hσ_ilo hτ_ilo
            rw [hi_lo, hInnerAxis j (x_τ - x_σ), hInnerAxis j w] at hcone_lo
            have hxτ_ne : x_τ j ≠ -R_box := by
              intro hxτ_eq
              apply hτ_ilo
              rw [← congrFun hx_τ.2 i_lo]
              apply (hSign1 x_τ i_lo).mpr
              rw [hi_lo, hInnerAxis j x_τ]
              exact hxτ_eq
            have hxτ_gt : -R_box < x_τ j := lt_of_le_of_ne (abs_le.mp hx_τ_abs).1 hxτ_ne.symm
            have hdiff_pos : 0 < (x_τ - x_σ) j := by
              change 0 < x_τ j - x_σ j
              linarith
            have hinv_pos : 0 < ((x_τ - x_σ) j)⁻¹ := inv_pos.mpr hdiff_pos
            have hw_nonneg : 0 ≤ w j := by
              by_contra hw_neg
              have hw_neg' : w j < 0 := not_le.mp hw_neg
              have hprod_neg : ((x_τ - x_σ) j)⁻¹ * w j < 0 :=
                mul_neg_of_pos_of_neg hinv_pos hw_neg'
              linarith
            have hsw_nonneg : 0 ≤ s * w j := mul_nonneg (le_of_lt hs_pos) hw_nonneg
            linarith
      exact abs_le.mpr ⟨h_lower, h_upper⟩
    have hy_ball : y ∈ Metric.ball x_σ ε_σ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x_σ = s • w := by dsimp only [y]; abel
      rw [hsub]
      exact lt_of_lt_of_le hsw_norm (min_le_left _ _)
    let τ' := arrPtSign planes y
    have hτ'_real : τ' ∈ arrRealizable planes R_box := (hPtReal y hy_cube).1
    have hLe_στ' : arrSignLe σ τ' := hBallLe y ⟨hy_ball, hy_cube⟩
    have hWhenσNe1 : ∀ i : Fin planes.length, σ i ≠ 1 → τ' i = σ i := by
      intro i hσi
      rcases hLe_στ' i with heq | h1
      · exact heq.symm
      · exact absurd h1 hσi
    have hWhenτEq1 : ∀ i : Fin planes.length, τ i = 1 → τ' i = 1 := by
      intro i hτi
      have hσi : σ i = 1 := by
        rcases hLe i with heq | h1
        · exact heq.trans hτi
        · exact h1
      have hxσ_eq : inner ℝ (planes[i.val]'i.isLt).1 x_σ = (planes[i.val]'i.isLt).2 :=
        (hSign1 x_σ i).mp ((congrFun hx_σ.2 i).trans hσi)
      have hw_eq0 : inner ℝ (planes[i.val]'i.isLt).1 w = 0 := hwW i hτi
      apply (hSign1 y i).mpr
      dsimp only [y]
      rw [inner_add_right, inner_smul_right, hxσ_eq, hw_eq0, mul_zero, add_zero]
    have hTransition : ∀ i : Fin planes.length, σ i = 1 → τ i ≠ 1 →
        (τ' i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 w = 0) ∧
        (τ' i = τ i ↔
          0 < (inner ℝ (planes[i.val]'i.isLt).1 (x_τ - x_σ))⁻¹ *
                inner ℝ (planes[i.val]'i.isLt).1 w) := by
      intro i hσi hτi
      let p := planes[i.val]'i.isLt
      have hxσ_eq : inner ℝ p.1 x_σ = p.2 := (hSign1 x_σ i).mp ((congrFun hx_σ.2 i).trans hσi)
      have hy_inner : inner ℝ p.1 y = p.2 + s * inner ℝ p.1 w := by
        dsimp only [y]
        rw [inner_add_right, inner_smul_right, hxσ_eq]
      have hδ_eq : inner ℝ p.1 (x_τ - x_σ) = inner ℝ p.1 x_τ - p.2 := by
        rw [inner_sub_right, hxσ_eq]
      have h1_iff : τ' i = 1 ↔ inner ℝ p.1 w = 0 := by
        rw [hSign1 y i]
        change inner ℝ p.1 y = p.2 ↔ inner ℝ p.1 w = 0
        rw [hy_inner]
        constructor
        · intro h
          have hmul : s * inner ℝ p.1 w = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hs_pos)
        · intro hw0
          rw [hw0, mul_zero, add_zero]
      have hτ_iff : τ' i = τ i ↔
          0 < (inner ℝ p.1 (x_τ - x_σ))⁻¹ * inner ℝ p.1 w := by
        have hcone_i := hwCone i hσi hτi
        change 0 ≤ (inner ℝ p.1 (x_τ - x_σ))⁻¹ * inner ℝ p.1 w at hcone_i
        rcases hFin3_ne1 (τ i) hτi with hτ0 | hτ2
        · have hxτ_lt : inner ℝ p.1 x_τ < p.2 := (hSign0 x_τ i).mp ((congrFun hx_τ.2 i).trans hτ0)
          have hδ_neg : inner ℝ p.1 (x_τ - x_σ) < 0 := by linarith [hδ_eq]
          have hinv_neg : (inner ℝ p.1 (x_τ - x_σ))⁻¹ < 0 := inv_lt_zero.mpr hδ_neg
          rw [hτ0, hSign0 y i]
          change inner ℝ p.1 y < p.2 ↔ _
          rw [hy_inner]
          constructor
          · intro hlt
            have hsw_neg : s * inner ℝ p.1 w < 0 := by linarith
            have hw_neg : inner ℝ p.1 w < 0 := by nlinarith
            exact mul_pos_of_neg_of_neg hinv_neg hw_neg
          · intro hpos
            have hw_neg : inner ℝ p.1 w < 0 := by
              by_contra hw_nonneg
              have hw_nonneg' : 0 ≤ inner ℝ p.1 w := not_lt.mp hw_nonneg
              have hle0 : (inner ℝ p.1 (x_τ - x_σ))⁻¹ * inner ℝ p.1 w ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (le_of_lt hinv_neg) hw_nonneg'
              linarith
            have hsw_neg : s * inner ℝ p.1 w < 0 := mul_neg_of_pos_of_neg hs_pos hw_neg
            linarith
        · have hxτ_gt : p.2 < inner ℝ p.1 x_τ := (hSign2 x_τ i).mp ((congrFun hx_τ.2 i).trans hτ2)
          have hδ_pos : 0 < inner ℝ p.1 (x_τ - x_σ) := by linarith [hδ_eq]
          have hinv_pos : 0 < (inner ℝ p.1 (x_τ - x_σ))⁻¹ := inv_pos.mpr hδ_pos
          rw [hτ2, hSign2 y i]
          change p.2 < inner ℝ p.1 y ↔ _
          rw [hy_inner]
          constructor
          · intro hgt
            have hsw_pos : 0 < s * inner ℝ p.1 w := by linarith
            have hw_pos : 0 < inner ℝ p.1 w := by nlinarith
            exact mul_pos hinv_pos hw_pos
          · intro hpos
            have hw_pos : 0 < inner ℝ p.1 w := by
              by_contra hw_nonpos
              have hw_nonpos' : inner ℝ p.1 w ≤ 0 := not_lt.mp hw_nonpos
              have hle0 : (inner ℝ p.1 (x_τ - x_σ))⁻¹ * inner ℝ p.1 w ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt hinv_pos) hw_nonpos'
              linarith
            have hsw_pos : 0 < s * inner ℝ p.1 w := mul_pos hs_pos hw_pos
            linarith
      exact ⟨h1_iff, hτ_iff⟩
    have hLe_τ'τ : arrSignLe τ' τ := by
      intro i
      by_cases hτi : τ i = 1
      · exact Or.inr (hWhenτEq1 i hτi)
      · by_cases hσi : σ i = 1
        · have hcone_i := hwCone i hσi hτi
          rcases eq_or_lt_of_le hcone_i with heq0 | hpos
          · have hne0 : (inner ℝ (planes[i.val]'i.isLt).1 (x_τ - x_σ))⁻¹ ≠ 0 := by
              apply inv_ne_zero
              rw [inner_sub_right, (hSign1 x_σ i).mp ((congrFun hx_σ.2 i).trans hσi)]
              intro hEq
              exact hτi (congrFun hx_τ.2 i ▸ (hSign1 x_τ i).mpr (sub_eq_zero.mp hEq))
            have hw0 : inner ℝ (planes[i.val]'i.isLt).1 w = 0 :=
              (mul_eq_zero.mp heq0.symm).resolve_left hne0
            exact Or.inr ((hTransition i hσi hτi).1.mpr hw0)
          · exact Or.inl ((hTransition i hσi hτi).2.mpr hpos)
        · have hστ_eq : σ i = τ i := (hLe i).resolve_right hσi
          exact Or.inl ((hWhenσNe1 i hσi).trans hστ_eq)
    exact ⟨τ', hτ'_real, hLe_στ', hLe_τ'τ, hWhenσNe1, hWhenτEq1, hTransition⟩

  
  have hC15 : ∀ τ ∈ arrRealizable planes R_box, 0 < arrRank planes τ →
      ∃ σ ∈ arrRealizable planes R_box, arrSignLt σ τ ∧ arrRank planes σ + 1 = arrRank planes τ := by
    intro τ hτ hRkPos
    let x₀ := arrBary planes R_box τ
    have hx₀_rel : x₀ ∈ arrRelInt planes R_box τ := (hBaryProps τ hτ).2.2.1
    have hx₀_closed : x₀ ∈ arrClosedFace planes R_box τ := hRelSubClosed τ hτ hx₀_rel
    let W := arrDirSubmod planes τ
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank ℝ ↥W = 0 := Submodule.finrank_eq_zero.mpr hbot
      change 0 < Module.finrank ℝ ↥W at hRkPos
      omega
    have hex_v : ∃ v_nz ∈ W, v_nz ≠ 0 := by
      by_contra hall
      apply hW_ne_bot
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => Classical.not_not.mp (fun hne => hall ⟨v, hv, hne⟩),
        fun hv0 => hv0 ▸ W.zero_mem⟩
    obtain ⟨v_nz, hv_nz_mem, hv_nz⟩ := hex_v
    let w₀ : ↥W := ⟨v_nz, hv_nz_mem⟩
    have hex_j₀ : ∃ j₀ : Fin 3, w₀.1 j₀ ≠ 0 := by
      by_contra hall
      apply hv_nz
      ext j
      exact Classical.not_not.mp (fun hne => hall ⟨j, hne⟩)
    rcases hex_j₀ with ⟨j₀, hj₀_ne⟩
    obtain ⟨_, ⟨i_hi₀, hi_hi₀⟩⟩ := hGridBdry j₀
    have hw₀_ihi : inner ℝ (planes[i_hi₀.val]'i_hi₀.isLt).1 w₀.1 ≠ 0 := by
      rw [hi_hi₀, hInnerAxis j₀ w₀.1]
      exact hj₀_ne
    have hτ_ihi_ne1 : τ i_hi₀ ≠ 1 := fun h1 => hw₀_ihi (w₀.2 i_hi₀ h1)
    let Δ : Fin planes.length → ℝ :=
      fun i => (planes[i.val]'i.isLt).2 - inner ℝ (planes[i.val]'i.isLt).1 x₀
    have hΔ_ne0 : ∀ i : Fin planes.length, τ i ≠ 1 → Δ i ≠ 0 := by
      intro i hi h0
      apply hi
      rw [← congrFun hx₀_rel.2 i]
      exact (hSign1 x₀ i).mpr (sub_eq_zero.mp h0).symm
    let ℓ : Fin planes.length → (↥W →ₗ[ℝ] ℝ) := fun i => {
      toFun := fun w => (Δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 w.1
      map_add' := fun u v => by simp only [Submodule.coe_add, inner_add_right, mul_add]
      map_smul' := fun r u => by
        simp only [SetLike.val_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring
    }
    have hℓ_ihi_w₀ : ℓ i_hi₀ w₀ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hΔ_ne0 i_hi₀ hτ_ihi_ne1)) hw₀_ihi
    let I_out : Finset (Fin planes.length) := Finset.univ.filter (fun i => τ i ≠ 1)
    let diffPairs := (I_out ×ˢ I_out).toList.filter
      (fun p => @decide (∃ u : ↥W, ℓ p.1 u ≠ ℓ p.2 u) (Classical.propDecidable _))
    let L_avoid : List (↥W →ₗ[ℝ] ℝ) :=
      (ℓ i_hi₀) :: diffPairs.map (fun p => ℓ p.1 - ℓ p.2)
    have hL_nontriv : ∀ f ∈ L_avoid, ∃ u : ↥W, f u ≠ 0 := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hmem
      · exact ⟨w₀, hℓ_ihi_w₀⟩
      · rcases List.mem_map.mp hmem with ⟨p, hp_mem, rfl⟩
        rw [List.mem_filter] at hp_mem
        obtain ⟨u, hu⟩ := @of_decide_eq_true (∃ u : ↥W, ℓ p.1 u ≠ ℓ p.2 u)
          (Classical.propDecidable _) hp_mem.2
        exact ⟨u, sub_ne_zero.mpr hu⟩
    obtain ⟨d, hd_avoid⟩ := hAvoid L_avoid hL_nontriv
    have hd_ihi_ne0 : ℓ i_hi₀ d ≠ 0 := hd_avoid (ℓ i_hi₀) List.mem_cons_self
    have hd_ne0 : d.1 ≠ 0 := by
      intro h0
      apply hd_ihi_ne0
      change (Δ i_hi₀)⁻¹ * inner ℝ (planes[i_hi₀.val]'i_hi₀.isLt).1 d.1 = 0
      rw [h0, inner_zero_right, mul_zero]
    have hd_norm_pos : 0 < ‖d.1‖ := norm_pos_iff.mpr hd_ne0
    have hd_sep : ∀ i₁ i₂ : Fin planes.length,
        τ i₁ ≠ 1 → τ i₂ ≠ 1 → ℓ i₁ d = ℓ i₂ d → ℓ i₁ = ℓ i₂ := by
      intro i₁ i₂ hi₁ hi₂ heq_d
      by_contra hne_f
      have hex_u : ∃ u : ↥W, ℓ i₁ u ≠ ℓ i₂ u := by
        by_contra hall
        exact hne_f (LinearMap.ext fun u => Classical.not_not.mp fun h => hall ⟨u, h⟩)
      have hp_in_prod : (i₁, i₂) ∈ (I_out ×ˢ I_out).toList := by
        rw [Finset.mem_toList, Finset.mem_product]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩⟩
      have hp_in_diff : (i₁, i₂) ∈ diffPairs := by
        rw [List.mem_filter]
        exact ⟨hp_in_prod,
          @decide_eq_true (∃ u : ↥W, ℓ i₁ u ≠ ℓ i₂ u) (Classical.propDecidable _) hex_u⟩
      have hf_in_L : ℓ i₁ - ℓ i₂ ∈ L_avoid :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(i₁, i₂), hp_in_diff, rfl⟩)
      exact hd_avoid (ℓ i₁ - ℓ i₂) hf_in_L (by simp [heq_d])
    let I_plus : Set ℝ := {t : ℝ | 0 ≤ t ∧ x₀ + t • d.1 ∈ arrClosedFace planes R_box τ}
    have h0_mem : (0 : ℝ) ∈ I_plus := ⟨le_rfl, by simpa using hx₀_closed⟩
    have hClosed_I : IsClosed I_plus := by
      have hEq : I_plus = {t : ℝ | 0 ≤ t} ∩
          ((fun t : ℝ => x₀ + t • d.1) ⁻¹' arrClosedFace planes R_box τ) := rfl
      rw [hEq]
      exact (isClosed_le continuous_const continuous_id).inter
        ((hGeom τ hτ).2.1.isClosed.preimage
          (continuous_const.add (continuous_id.smul continuous_const)))
    let M_ray : ℝ := (2 * (R_box / (N_grid : ℝ))) / ‖d.1‖
    have hSub_I : I_plus ⊆ Set.Icc 0 M_ray := by
      intro t ht
      refine ⟨ht.1, le_of_lt ?_⟩
      have hdist := hMesh τ hτ (x₀ + t • d.1) ht.2 x₀ hx₀_closed
      have hsub : (x₀ + t • d.1) - x₀ = t • d.1 := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hdist
      exact (lt_div_iff₀ hd_norm_pos).mpr (by linarith)
    have hComp_I : IsCompact I_plus :=
      IsCompact.of_isClosed_subset isCompact_Icc hClosed_I hSub_I
    obtain ⟨t_plus, ht_plus_mem, ht_max⟩ :=
      hComp_I.exists_isMaxOn ⟨0, h0_mem⟩ continuousOn_id
    have ht_max' : ∀ t ∈ I_plus, t ≤ t_plus := isMaxOn_iff.mp ht_max
    obtain ⟨ε₀, hε₀_pos, _, hDir₀⟩ := hLocOpen τ hτ x₀ hx₀_rel
    have ht_plus_pos : 0 < t_plus := by
      let s₀ : ℝ := ε₀ / (2 * ‖d.1‖)
      have hs₀_pos : 0 < s₀ := div_pos hε₀_pos (by linarith)
      have hs₀_norm : ‖s₀ • d.1‖ < ε₀ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        dsimp only [s₀]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hd_norm_pos)]
        linarith
      have hs₀_in : s₀ ∈ I_plus :=
        ⟨le_of_lt hs₀_pos, hRelSubClosed τ hτ (hDir₀ (s₀ • d.1) (W.smul_mem s₀ d.2) hs₀_norm)⟩
      exact lt_of_lt_of_le hs₀_pos (ht_max' s₀ hs₀_in)
    let y_plus : R3 := x₀ + t_plus • d.1
    have hy_closed : y_plus ∈ arrClosedFace planes R_box τ := ht_plus_mem.2
    have hy_not_rel : y_plus ∉ arrRelInt planes R_box τ := by
      intro hy_rel
      obtain ⟨ε₁, hε₁_pos, _, hDir₁⟩ := hLocOpen τ hτ y_plus hy_rel
      let s₁ : ℝ := ε₁ / (2 * ‖d.1‖)
      have hs₁_pos : 0 < s₁ := div_pos hε₁_pos (by linarith)
      have hs₁_norm : ‖s₁ • d.1‖ < ε₁ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₁_pos)]
        dsimp only [s₁]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hd_norm_pos)]
        linarith
      have hstep_rel : x₀ + (t_plus + s₁) • d.1 ∈ arrRelInt planes R_box τ := by
        rw [add_smul, ← add_assoc]
        exact hDir₁ (s₁ • d.1) (W.smul_mem s₁ d.2) hs₁_norm
      have hstep_in : t_plus + s₁ ∈ I_plus :=
        ⟨by linarith, hRelSubClosed τ hτ hstep_rel⟩
      have hle := ht_max' (t_plus + s₁) hstep_in
      linarith
    let σ := arrPtSign planes y_plus
    have hσ_real : σ ∈ arrRealizable planes R_box := (hPtReal y_plus hy_closed.1).1
    have hLe_στ : arrSignLe σ τ := (hClosedIff τ hτ y_plus hy_closed.1).mp hy_closed
    have hNe_στ : σ ≠ τ := fun hEq => hy_not_rel ⟨hy_closed.1, hEq⟩
    have hLt_στ : arrSignLt σ τ := ⟨hLe_στ, hNe_στ⟩
    obtain ⟨i₀, hσ_i₀, hτ_i₀⟩ := hExistsDiffIdx hLt_στ
    have hℓ_hit : ∀ i : Fin planes.length, τ i ≠ 1 → σ i = 1 → ℓ i d = t_plus⁻¹ := by
      intro i hτi hσi
      have hy_eq : inner ℝ (planes[i.val]'i.isLt).1 y_plus = (planes[i.val]'i.isLt).2 :=
        (hSign1 y_plus i).mp hσi
      dsimp only [y_plus] at hy_eq
      rw [inner_add_right, inner_smul_right] at hy_eq
      have hprod : t_plus * inner ℝ (planes[i.val]'i.isLt).1 d.1 = Δ i := by
        dsimp only [Δ]; linarith
      have hΔi_ne : Δ i ≠ 0 := hΔ_ne0 i hτi
      have ht_ne : t_plus ≠ 0 := ne_of_gt ht_plus_pos
      change (Δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 d.1 = t_plus⁻¹
      calc (Δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 d.1
          = (Δ i)⁻¹ * (t_plus⁻¹ * (t_plus * inner ℝ (planes[i.val]'i.isLt).1 d.1)) := by
              rw [inv_mul_cancel_left₀ ht_ne]
        _ = (Δ i)⁻¹ * (t_plus⁻¹ * Δ i) := by rw [hprod]
        _ = t_plus⁻¹ * ((Δ i)⁻¹ * Δ i) := by ring
        _ = t_plus⁻¹ := by rw [inv_mul_cancel₀ hΔi_ne, mul_one]
    have hSubmodEq : arrDirSubmod planes σ = (LinearMap.ker (ℓ i₀)).map W.subtype := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
      constructor
      · intro hv
        have hvW : v ∈ W := by
          intro i hτi
          have hσi : σ i = 1 := by
            rcases hLe_στ i with heq | h1
            · exact heq.trans hτi
            · exact h1
          exact hv i hσi
        refine ⟨⟨v, hvW⟩, ?_, rfl⟩
        change (Δ i₀)⁻¹ * inner ℝ (planes[i₀.val]'i₀.isLt).1 v = 0
        rw [hv i₀ hσ_i₀, mul_zero]
      · rintro ⟨u, hu_ker, rfl⟩ i hσi
        by_cases hτi : τ i = 1
        · exact u.2 i hτi
        · have hEq_ℓ : ℓ i = ℓ i₀ :=
            hd_sep i i₀ hτi hτ_i₀ ((hℓ_hit i hτi hσi).trans (hℓ_hit i₀ hτ_i₀ hσ_i₀).symm)
          have hu_i : ℓ i u = 0 := by rw [hEq_ℓ]; exact hu_ker
          change (Δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 u.1 = 0 at hu_i
          exact (mul_eq_zero.mp hu_i).resolve_left (inv_ne_zero (hΔ_ne0 i hτi))
    have hRkEq : arrRank planes σ + 1 = arrRank planes τ := by
      dsimp only [arrRank]
      rw [hSubmodEq]
      exact hKerRank W (ℓ i₀) ⟨d, by rw [hℓ_hit i₀ hτ_i₀ hσ_i₀]; exact inv_ne_zero (ne_of_gt ht_plus_pos)⟩
    exact ⟨σ, hσ_real, hLt_στ, hRkEq⟩

  
  have hC16 : ∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
      arrSignLt σ τ → arrRank planes σ + 1 < arrRank planes τ →
      ∃ τ' ∈ arrRealizable planes R_box,
        arrSignLe σ τ' ∧ arrSignLt τ' τ ∧ arrRank planes τ' + 1 = arrRank planes τ := by
    intro σ hσ τ hτ hLt _
    let x_σ := arrBary planes R_box σ
    let x_τ := arrBary planes R_box τ
    have hx_σ : x_σ ∈ arrRelInt planes R_box σ := (hBaryProps σ hσ).2.2.1
    have hx_τ : x_τ ∈ arrRelInt planes R_box τ := (hBaryProps τ hτ).2.2.1
    have hx_σ_in_τ : x_σ ∈ arrClosedFace planes R_box τ :=
      (hSubIff σ hσ τ hτ).mpr hLt.1 (hRelSubClosed σ hσ hx_σ)
    let W := arrDirSubmod planes τ
    have hv₀_mem : x_τ - x_σ ∈ W :=
      hDiff_mem_dir τ x_τ (hRelSubClosed τ hτ hx_τ) x_σ hx_σ_in_τ
    let v₀_hat : ↥W := ⟨x_τ - x_σ, hv₀_mem⟩
    let J : Finset (Fin planes.length) := Finset.univ.filter (fun i => σ i = 1 ∧ τ i ≠ 1)
    obtain ⟨i_init, hσ_init, hτ_init⟩ := hExistsDiffIdx hLt
    have hJ_ne : J.Nonempty := ⟨i_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_init, hτ_init⟩⟩
    let δ : Fin planes.length → ℝ :=
      fun i => inner ℝ (planes[i.val]'i.isLt).1 (x_τ - x_σ)
    have hδ_ne0 : ∀ i ∈ J, δ i ≠ 0 := by
      intro i hi h0
      rcases (Finset.mem_filter.mp hi).2 with ⟨hσi, hτi⟩
      apply hτi
      rw [← congrFun hx_τ.2 i]
      apply (hSign1 x_τ i).mpr
      have hxσ_eq : inner ℝ (planes[i.val]'i.isLt).1 x_σ = (planes[i.val]'i.isLt).2 :=
        (hSign1 x_σ i).mp ((congrFun hx_σ.2 i).trans hσi)
      dsimp only [δ] at h0
      rw [inner_sub_right, hxσ_eq] at h0
      linarith
    let g : Fin planes.length → (↥W →ₗ[ℝ] ℝ) := fun i => {
      toFun := fun w => (δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 w.1
      map_add' := fun u v => by simp only [Submodule.coe_add, inner_add_right, mul_add]
      map_smul' := fun r u => by
        simp only [SetLike.val_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring
    }
    have hg_v₀ : ∀ i ∈ J, g i v₀_hat = 1 := by
      intro i hi
      exact inv_mul_cancel₀ (hδ_ne0 i hi)
    let diffPairs := (J ×ˢ J).toList.filter
      (fun p => @decide (∃ u : ↥W, g p.1 u ≠ g p.2 u) (Classical.propDecidable _))
    let L_avoid : List (↥W →ₗ[ℝ] ℝ) := diffPairs.map (fun p => g p.1 - g p.2)
    have hL_nontriv : ∀ f ∈ L_avoid, ∃ u : ↥W, f u ≠ 0 := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨p, hp_mem, rfl⟩
      rw [List.mem_filter] at hp_mem
      obtain ⟨u, hu⟩ := @of_decide_eq_true (∃ u : ↥W, g p.1 u ≠ g p.2 u)
        (Classical.propDecidable _) hp_mem.2
      exact ⟨u, sub_ne_zero.mpr hu⟩
    obtain ⟨u, hu_avoid⟩ := hAvoid L_avoid hL_nontriv
    have hu_sep : ∀ i₁ ∈ J, ∀ i₂ ∈ J, g i₁ u = g i₂ u → g i₁ = g i₂ := by
      intro i₁ hi₁ i₂ hi₂ heq_u
      by_contra hne_f
      have hex_z : ∃ z : ↥W, g i₁ z ≠ g i₂ z := by
        by_contra hall
        exact hne_f (LinearMap.ext fun z => Classical.not_not.mp fun h => hall ⟨z, h⟩)
      have hp_in_prod : (i₁, i₂) ∈ (J ×ˢ J).toList := by
        rw [Finset.mem_toList, Finset.mem_product]
        exact ⟨hi₁, hi₂⟩
      have hp_in_diff : (i₁, i₂) ∈ diffPairs := by
        rw [List.mem_filter]
        exact ⟨hp_in_prod,
          @decide_eq_true (∃ z : ↥W, g i₁ z ≠ g i₂ z) (Classical.propDecidable _) hex_z⟩
      have hf_in_L : g i₁ - g i₂ ∈ L_avoid := List.mem_map.mpr ⟨(i₁, i₂), hp_in_diff, rfl⟩
      exact hu_avoid (g i₁ - g i₂) hf_in_L (by simp [heq_u])
    let img_gu := J.image (fun i => g i u)
    let m : ℝ := img_gu.min' (hJ_ne.image _)
    have hm_mem : m ∈ img_gu := Finset.min'_mem img_gu (hJ_ne.image _)
    rcases Finset.mem_image.mp hm_mem with ⟨i_star, hi_star_J, hgi_star_eq⟩
    let w : ↥W := u - m • v₀_hat
    have hgw_nonneg : ∀ i ∈ J, 0 ≤ g i w := by
      intro i hi
      have hle : m ≤ g i u := Finset.min'_le img_gu (g i u) (Finset.mem_image_of_mem _ hi)
      dsimp only [w]
      rw [map_sub, map_smul, smul_eq_mul, hg_v₀ i hi, mul_one]
      linarith
    have hgw_star0 : g i_star w = 0 := by
      dsimp only [w]
      rw [map_sub, map_smul, smul_eq_mul, hg_v₀ i_star hi_star_J, mul_one, hgi_star_eq, sub_self]
    obtain ⟨τ', hτ'_real, hLe_στ', hLe_τ'τ, hWhenσNe1, hWhenτEq1, hTrans⟩ :=
      hConeStep σ τ hσ hτ hLt.1 w.1 w.2 (fun i hσi hτi =>
        hgw_nonneg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi, hτi⟩))
    rcases (Finset.mem_filter.mp hi_star_J).2 with ⟨hσ_star, hτ_star⟩
    have hw_inner_star0 : inner ℝ (planes[i_star.val]'i_star.isLt).1 w.1 = 0 :=
      (mul_eq_zero.mp hgw_star0).resolve_left (inv_ne_zero (hδ_ne0 i_star hi_star_J))
    have hτ'_star1 : τ' i_star = 1 := (hTrans i_star hσ_star hτ_star).1.mpr hw_inner_star0
    have hLt_τ'τ : arrSignLt τ' τ := ⟨hLe_τ'τ, fun hEq => hτ_star (hEq ▸ hτ'_star1)⟩
    have hSubmodEq : arrDirSubmod planes τ' = (LinearMap.ker (g i_star)).map W.subtype := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
      constructor
      · intro hv
        have hvW : v ∈ W := fun i hτi => hv i (hWhenτEq1 i hτi)
        refine ⟨⟨v, hvW⟩, ?_, rfl⟩
        change (δ i_star)⁻¹ * inner ℝ (planes[i_star.val]'i_star.isLt).1 v = 0
        rw [hv i_star hτ'_star1, mul_zero]
      · rintro ⟨z, hz_ker, rfl⟩ i hτ'i
        by_cases hτi : τ i = 1
        · exact z.2 i hτi
        · have hσi : σ i = 1 := by
            by_contra hne1
            have h1 := hWhenσNe1 i hne1
            exact hne1 (h1 ▸ hτ'i)
          have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi, hτi⟩
          have hw_i0 : inner ℝ (planes[i.val]'i.isLt).1 w.1 = 0 :=
            (hTrans i hσi hτi).1.mp hτ'i
          have hgw_i0 : g i w = 0 := by
            change (δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 w.1 = 0
            rw [hw_i0, mul_zero]
          have hgi_u_eq : g i u = m := by
            dsimp only [w] at hgw_i0
            rw [map_sub, map_smul, smul_eq_mul, hg_v₀ i hiJ, mul_one] at hgw_i0
            linarith
          have hEq_g : g i = g i_star :=
            hu_sep i hiJ i_star hi_star_J (hgi_u_eq.trans hgi_star_eq.symm)
          have hgz_i0 : g i z = 0 := by rw [hEq_g]; exact hz_ker
          change (δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 z.1 = 0 at hgz_i0
          exact (mul_eq_zero.mp hgz_i0).resolve_left (inv_ne_zero (hδ_ne0 i hiJ))
    have hRkEq : arrRank planes τ' + 1 = arrRank planes τ := by
      dsimp only [arrRank]
      rw [hSubmodEq]
      exact hKerRank W (g i_star) ⟨v₀_hat, by rw [hg_v₀ i_star hi_star_J]; exact one_ne_zero⟩
    exact ⟨τ', hτ'_real, hLe_στ', hLt_τ'τ, hRkEq⟩

  
  have hC17 : ∀ τ₁ ∈ arrRealizable planes R_box, arrRank planes τ₁ = 1 →
      (arrVerts0 planes R_box τ₁).card = 2 := by
    intro τ₁ hτ₁ hRk1
    let x₀ := arrBary planes R_box τ₁
    have hx₀_rel : x₀ ∈ arrRelInt planes R_box τ₁ := (hBaryProps τ₁ hτ₁).2.2.1
    have hx₀_closed : x₀ ∈ arrClosedFace planes R_box τ₁ := hRelSubClosed τ₁ hτ₁ hx₀_rel
    let W := arrDirSubmod planes τ₁
    obtain ⟨d_W, hdW_ne0, hdW_span⟩ := finrank_eq_one_iff'.mp hRk1
    let d : R3 := d_W.1
    have hd_ne0 : d ≠ 0 := fun h0 => hdW_ne0 (Subtype.ext h0)
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne0
    have hLineParam : ∀ y ∈ arrClosedFace planes R_box τ₁, ∃ t : ℝ, y = x₀ + t • d := by
      intro y hy
      have hdiff : y - x₀ ∈ W := hDiff_mem_dir τ₁ y hy x₀ hx₀_closed
      obtain ⟨t, ht⟩ := hdW_span ⟨y - x₀, hdiff⟩
      have htd : t • d = y - x₀ := congrArg Subtype.val ht
      exact ⟨t, by rw [htd]; abel⟩
    let I : Set ℝ := {t : ℝ | x₀ + t • d ∈ arrClosedFace planes R_box τ₁}
    have h0_mem : (0 : ℝ) ∈ I := by simpa [I] using hx₀_closed
    have hClosed_I : IsClosed I :=
      (hGeom τ₁ hτ₁).2.1.isClosed.preimage
        (continuous_const.add (continuous_id.smul continuous_const))
    let M_I : ℝ := (2 * (R_box / (N_grid : ℝ))) / ‖d‖
    have hSub_I : I ⊆ Set.Icc (-M_I) M_I := by
      intro t ht
      have hdist := hMesh τ₁ hτ₁ (x₀ + t • d) ht x₀ hx₀_closed
      have hsub : (x₀ + t • d) - x₀ = t • d := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs] at hdist
      have habs_lt : |t| < M_I := (lt_div_iff₀ hd_norm_pos).mpr (by linarith)
      exact abs_le.mp (le_of_lt habs_lt)
    have hComp_I : IsCompact I :=
      IsCompact.of_isClosed_subset isCompact_Icc hClosed_I hSub_I
    obtain ⟨t_minus, ht_minus_mem, ht_min⟩ :=
      hComp_I.exists_isMinOn ⟨0, h0_mem⟩ continuousOn_id
    obtain ⟨t_plus, ht_plus_mem, ht_max⟩ :=
      hComp_I.exists_isMaxOn ⟨0, h0_mem⟩ continuousOn_id
    have ht_min' : ∀ t ∈ I, t_minus ≤ t := isMinOn_iff.mp ht_min
    have ht_max' : ∀ t ∈ I, t ≤ t_plus := isMaxOn_iff.mp ht_max
    obtain ⟨ε₀, hε₀_pos, _, hDir₀⟩ := hLocOpen τ₁ hτ₁ x₀ hx₀_rel
    have ht_signs : t_minus < 0 ∧ 0 < t_plus := by
      let s₀ : ℝ := ε₀ / (2 * ‖d‖)
      have hs₀_pos : 0 < s₀ := div_pos hε₀_pos (by linarith)
      have hs₀_norm : ‖s₀ • d‖ < ε₀ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        dsimp only [s₀]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hd_norm_pos)]
        linarith
      have hns₀_norm : ‖(-s₀) • d‖ < ε₀ := by
        rw [neg_smul, norm_neg]
        exact hs₀_norm
      have hs₀_in : s₀ ∈ I :=
        hRelSubClosed τ₁ hτ₁ (hDir₀ (s₀ • d) (W.smul_mem s₀ d_W.2) hs₀_norm)
      have hns₀_in : -s₀ ∈ I :=
        hRelSubClosed τ₁ hτ₁ (hDir₀ ((-s₀) • d) (W.smul_mem (-s₀) d_W.2) hns₀_norm)
      exact ⟨lt_of_le_of_lt (ht_min' (-s₀) hns₀_in) (by linarith),
        lt_of_lt_of_le hs₀_pos (ht_max' s₀ hs₀_in)⟩
    let y_minus : R3 := x₀ + t_minus • d
    let y_plus : R3 := x₀ + t_plus • d
    have hy_minus_not_rel : y_minus ∉ arrRelInt planes R_box τ₁ := by
      intro hy_rel
      obtain ⟨ε₁, hε₁_pos, _, hDir₁⟩ := hLocOpen τ₁ hτ₁ y_minus hy_rel
      let s₁ : ℝ := ε₁ / (2 * ‖d‖)
      have hs₁_pos : 0 < s₁ := div_pos hε₁_pos (by linarith)
      have hns₁_norm : ‖(-s₁) • d‖ < ε₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs₁_pos]
        dsimp only [s₁]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hd_norm_pos)]
        linarith
      have hstep_rel : x₀ + (t_minus + (-s₁)) • d ∈ arrRelInt planes R_box τ₁ := by
        rw [add_smul, ← add_assoc]
        exact hDir₁ ((-s₁) • d) (W.smul_mem (-s₁) d_W.2) hns₁_norm
      have hle := ht_min' (t_minus + (-s₁)) (hRelSubClosed τ₁ hτ₁ hstep_rel)
      linarith
    have hy_plus_not_rel : y_plus ∉ arrRelInt planes R_box τ₁ := by
      intro hy_rel
      obtain ⟨ε₁, hε₁_pos, _, hDir₁⟩ := hLocOpen τ₁ hτ₁ y_plus hy_rel
      let s₁ : ℝ := ε₁ / (2 * ‖d‖)
      have hs₁_pos : 0 < s₁ := div_pos hε₁_pos (by linarith)
      have hs₁_norm : ‖s₁ • d‖ < ε₁ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₁_pos)]
        dsimp only [s₁]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hd_norm_pos)]
        linarith
      have hstep_rel : x₀ + (t_plus + s₁) • d ∈ arrRelInt planes R_box τ₁ := by
        rw [add_smul, ← add_assoc]
        exact hDir₁ (s₁ • d) (W.smul_mem s₁ d_W.2) hs₁_norm
      have hle := ht_max' (t_plus + s₁) (hRelSubClosed τ₁ hτ₁ hstep_rel)
      linarith
    have hy_ne : y_minus ≠ y_plus := by
      intro hEq
      have hsub : (t_plus - t_minus) • d = 0 := by
        rw [sub_smul]
        dsimp only [y_minus, y_plus] at hEq
        exact sub_eq_zero.mpr (add_left_cancel hEq.symm)
      have ht_ne : t_plus - t_minus ≠ 0 := by linarith [ht_signs.1, ht_signs.2]
      exact hd_ne0 ((smul_eq_zero.mp hsub).resolve_left ht_ne)
    let ν_minus := arrPtSign planes y_minus
    let ν_plus := arrPtSign planes y_plus
    have hEndptInVerts : ∀ {y : R3}, y ∈ arrClosedFace planes R_box τ₁ →
        y ∉ arrRelInt planes R_box τ₁ →
        let ν := arrPtSign planes y
        ν ∈ arrVerts0 planes R_box τ₁ ∧ arrRank planes ν = 0 ∧ ν ∈ arrRealizable planes R_box := by
      intro y hy_cl hy_nrel
      let ν := arrPtSign planes y
      have hν_real : ν ∈ arrRealizable planes R_box := (hPtReal y hy_cl.1).1
      have hLe_ν : arrSignLe ν τ₁ := (hClosedIff τ₁ hτ₁ y hy_cl.1).mp hy_cl
      have hLt_ν : arrSignLt ν τ₁ := ⟨hLe_ν, fun hEq => hy_nrel ⟨hy_cl.1, hEq⟩⟩
      have hRk_lt : arrRank planes ν < 1 := hRk1 ▸ hRankMono ν hν_real τ₁ hτ₁ hLt_ν
      have hRk0 : arrRank planes ν = 0 := by omega
      have hmem : ν ∈ arrVerts0 planes R_box τ₁ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hν_real, hRk0, hLe_ν⟩
      exact ⟨hmem, hRk0, hν_real⟩
    obtain ⟨hνm_mem, hνm_rk0, hνm_real⟩ := hEndptInVerts ht_minus_mem hy_minus_not_rel
    obtain ⟨hνp_mem, _, _⟩ := hEndptInVerts ht_plus_mem hy_plus_not_rel
    have hν_ne : ν_minus ≠ ν_plus := by
      intro hEq
      have hym_rel : y_minus ∈ arrRelInt planes R_box ν_minus := ⟨ht_minus_mem.1, rfl⟩
      have hyp_rel : y_plus ∈ arrRelInt planes R_box ν_minus := ⟨ht_plus_mem.1, hEq.symm⟩
      rw [(hRank0 ν_minus hνm_real hνm_rk0).1] at hym_rel hyp_rel
      exact hy_ne (hym_rel.trans hyp_rel.symm)
    refine hCardTwo (arrVerts0 planes R_box τ₁) ν_minus ν_plus hν_ne hνm_mem hνp_mem ?_
    intro ν hν
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν with ⟨hν_real, hν_rk0, hν_le⟩
    let y := arrBary planes R_box ν
    have hy_ν : y ∈ arrRelInt planes R_box ν := (hBaryProps ν hν_real).2.2.1
    have hy_τ₁ : y ∈ arrClosedFace planes R_box τ₁ :=
      (hSubIff ν hν_real τ₁ hτ₁).mpr hν_le (hRelSubClosed ν hν_real hy_ν)
    obtain ⟨t, hy_eq⟩ := hLineParam y hy_τ₁
    have ht_in : t ∈ I := by
      change x₀ + t • d ∈ arrClosedFace planes R_box τ₁
      rwa [← hy_eq]
    have ht_lo : t_minus ≤ t := ht_min' t ht_in
    have ht_hi : t ≤ t_plus := ht_max' t ht_in
    rcases eq_or_lt_of_le ht_lo with rfl | hlt_lo
    · exact Or.inl (hy_ν.2.symm.trans (congrArg (arrPtSign planes) hy_eq))
    · rcases eq_or_lt_of_le ht_hi with rfl | hlt_hi
      · exact Or.inr (hy_ν.2.symm.trans (congrArg (arrPtSign planes) hy_eq))
      · exfalso
        have hy_in_rel : y ∈ arrRelInt planes R_box τ₁ := by
          rcases le_or_gt 0 t with ht0 | ht_neg
          · let θ : ℝ := 1 - t / t_plus
            have hdiv_nonneg : 0 ≤ t / t_plus := div_nonneg ht0 (le_of_lt ht_signs.2)
            have hdiv_lt1 : t / t_plus < 1 := (div_lt_one ht_signs.2).mpr hlt_hi
            have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
            have hθ_le1 : θ ≤ 1 := by dsimp only [θ]; linarith
            have hcomb : θ • x₀ + (1 - θ) • y_plus = y := by
              rw [hy_eq]
              dsimp only [θ, y_plus]
              have h1 : 1 - (1 - t / t_plus) = t / t_plus := by ring
              rw [h1, smul_add, smul_smul, div_mul_cancel₀ t (ne_of_gt ht_signs.2)]
              module
            rw [← hcomb]
            exact hConvexRelIntLeft τ₁ hτ₁ x₀ hx₀_rel y_plus ht_plus_mem θ hθ_pos hθ_le1
          · let θ : ℝ := 1 - t / t_minus
            have hdiv_pos : 0 < t / t_minus := div_pos_of_neg_of_neg ht_neg ht_signs.1
            have hdiv_lt1 : t / t_minus < 1 := (div_lt_one_of_neg ht_signs.1).mpr hlt_lo
            have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
            have hθ_le1 : θ ≤ 1 := by dsimp only [θ]; linarith
            have hcomb : θ • x₀ + (1 - θ) • y_minus = y := by
              rw [hy_eq]
              dsimp only [θ, y_minus]
              have h1 : 1 - (1 - t / t_minus) = t / t_minus := by ring
              rw [h1, smul_add, smul_smul, div_mul_cancel₀ t (ne_of_lt ht_signs.1)]
              module
            rw [← hcomb]
            exact hConvexRelIntLeft τ₁ hτ₁ x₀ hx₀_rel y_minus ht_minus_mem θ hθ_pos hθ_le1
        have hν_eq_τ₁ : ν = τ₁ := hy_ν.2.symm.trans hy_in_rel.2
        rw [hν_eq_τ₁, hRk1] at hν_rk0
        exact Nat.one_ne_zero hν_rk0

  
  have hCorank2 : ∀ (r : ℕ) (σ τ : ArrSign planes.length),
      σ ∈ arrRealizable planes R_box →
      τ ∈ arrRealizable planes R_box →
      arrRank planes σ = r →
      arrRank planes τ = r + 2 →
      arrSignLe σ τ →
      (@Finset.filter _ (fun τ' : ArrSign planes.length =>
        arrRank planes τ' = r + 1 ∧ arrSignLe σ τ' ∧ arrSignLe τ' τ)
        (Classical.decPred _) (arrRealizable planes R_box)).card = 2 := by
    intro r σ τ hσ hτ hRkσ hRkτ hLe
    let x_σ := arrBary planes R_box σ
    let x_τ := arrBary planes R_box τ
    have hx_σ : x_σ ∈ arrRelInt planes R_box σ := (hBaryProps σ hσ).2.2.1
    have hx_τ : x_τ ∈ arrRelInt planes R_box τ := (hBaryProps τ hτ).2.2.1
    have hLt : arrSignLt σ τ := ⟨hLe, fun hEq => by rw [hEq, hRkτ] at hRkσ; omega⟩
    let W₀ := arrDirSubmod planes σ
    let W := arrDirSubmod planes τ
    have hW₀W : W₀ ≤ W := by
      intro v hv i hτi
      have hσi : σ i = 1 := by
        rcases hLe i with heq | h1
        · exact heq.trans hτi
        · exact h1
      exact hv i hσi
    let U : Submodule ℝ R3 := W₀ᗮ ⊓ W
    have hDimU : Module.finrank ℝ ↥U = 2 := by
      refine Submodule.finrank_add_inf_finrank_orthogonal' hW₀W ?_
      change arrRank planes σ + 2 = arrRank planes τ
      omega
    have hDisj_W₀_U : ∀ x : R3, x ∈ W₀ → x ∈ U → x = 0 := by
      intro x hx0 hxU
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal W₀ x).mp hxU.1 x hx0)
    have hProjMemU : ∀ z : R3, z ∈ W → z - W₀.starProjection z ∈ U := by
      intro z hz
      have hp : W₀.starProjection z ∈ W₀ := Submodule.starProjection_apply_mem W₀ z
      exact ⟨Submodule.sub_starProjection_mem_orthogonal z, W.sub_mem hz (hW₀W hp)⟩
    let J : Finset (Fin planes.length) := Finset.univ.filter (fun i => σ i = 1 ∧ τ i ≠ 1)
    obtain ⟨i_init, hσ_init, hτ_init⟩ := hExistsDiffIdx hLt
    have hJ_ne : J.Nonempty := ⟨i_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_init, hτ_init⟩⟩
    have hx_σ_in_τ : x_σ ∈ arrClosedFace planes R_box τ :=
      (hSubIff σ hσ τ hτ).mpr hLe (hRelSubClosed σ hσ hx_σ)
    let v₀ : R3 := x_τ - x_σ
    have hv₀_mem : v₀ ∈ W := hDiff_mem_dir τ x_τ (hRelSubClosed τ hτ hx_τ) x_σ hx_σ_in_τ
    let v_perp : ↥U := ⟨v₀ - W₀.starProjection v₀, hProjMemU v₀ hv₀_mem⟩
    let δ : Fin planes.length → ℝ := fun i => inner ℝ (planes[i.val]'i.isLt).1 v₀
    have hδ_ne0 : ∀ i ∈ J, δ i ≠ 0 := by
      intro i hi h0
      rcases (Finset.mem_filter.mp hi).2 with ⟨hσi, hτi⟩
      apply hτi
      rw [← congrFun hx_τ.2 i]
      apply (hSign1 x_τ i).mpr
      have hxσ_eq : inner ℝ (planes[i.val]'i.isLt).1 x_σ = (planes[i.val]'i.isLt).2 :=
        (hSign1 x_σ i).mp ((congrFun hx_σ.2 i).trans hσi)
      dsimp only [δ, v₀] at h0
      rw [inner_sub_right, hxσ_eq] at h0
      linarith
    let g : Fin planes.length → (↥U →ₗ[ℝ] ℝ) := fun i => {
      toFun := fun u => (δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 u.1
      map_add' := fun u₁ u₂ => by simp only [Submodule.coe_add, inner_add_right, mul_add]
      map_smul' := fun c u => by
        simp only [SetLike.val_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring
    }
    have hg_vperp : ∀ i ∈ J, g i v_perp = 1 := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hσi, _⟩
      have hp_mem : W₀.starProjection v₀ ∈ W₀ := Submodule.starProjection_apply_mem W₀ v₀
      have hp_zero : inner ℝ (planes[i.val]'i.isLt).1 (W₀.starProjection v₀) = 0 := hp_mem i hσi
      change (δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 (v₀ - W₀.starProjection v₀) = 1
      rw [inner_sub_right, hp_zero, sub_zero]
      exact inv_mul_cancel₀ (hδ_ne0 i hi)
    have hg_joint_inj : ∀ u : ↥U, (∀ i ∈ J, g i u = 0) → u = 0 := by
      intro u hu0
      apply Subtype.ext
      refine hDisj_W₀_U u.1 ?_ u.2
      intro i hσi
      by_cases hτi : τ i = 1
      · exact u.2.2 i hτi
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi, hτi⟩
        have hgi0 : (δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 u.1 = 0 := hu0 i hiJ
        exact (mul_eq_zero.mp hgi0).resolve_left (inv_ne_zero (hδ_ne0 i hiJ))
    obtain ⟨a, ha_J⟩ := id hJ_ne
    have hRange_ga : LinearMap.range (g a) = ⊤ := by
      ext c
      simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
      exact ⟨c • v_perp, by rw [map_smul, smul_eq_mul, hg_vperp a ha_J, mul_one]⟩
    have hDimKer_ga : Module.finrank ℝ ↥(LinearMap.ker (g a)) = 1 := by
      have hAdd := LinearMap.finrank_range_add_finrank_ker (g a)
      have hR1 : Module.finrank ℝ ↥(LinearMap.range (g a)) = 1 := by
        rw [hRange_ga, LinearEquiv.finrank_eq Submodule.topEquiv, Module.finrank_self]
      omega
    obtain ⟨q_ker, hq_ker_ne0, hq_ker_span⟩ := finrank_eq_one_iff'.mp hDimKer_ga
    let q_raw : ↥U := q_ker.1
    have hq_raw_ne0 : q_raw ≠ 0 := fun h0 => hq_ker_ne0 (Subtype.ext h0)
    have hga_qraw : g a q_raw = 0 := q_ker.2
    have hex_b : ∃ b ∈ J, g b q_raw ≠ 0 := by
      by_contra hall
      exact hq_raw_ne0 (hg_joint_inj q_raw fun b hb =>
        Classical.not_not.mp fun hne => hall ⟨b, hb, hne⟩)
    rcases hex_b with ⟨b, hb_J, hgb_qraw_ne0⟩
    let q₀ : ↥U := (g b q_raw)⁻¹ • q_raw
    have hga_q₀ : g a q₀ = 0 := by
      dsimp only [q₀]; rw [map_smul, smul_eq_mul, hga_qraw, mul_zero]
    have hgb_q₀ : g b q₀ = 1 := by
      dsimp only [q₀]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hgb_qraw_ne0]
    let e : ↥U := (2 : ℝ) • q₀ - v_perp
    have hga_e : g a e = -1 := by
      dsimp only [e]; rw [map_sub, map_smul, smul_eq_mul, hga_q₀, hg_vperp a ha_J]; ring
    have hgb_e : g b e = 1 := by
      dsimp only [e]; rw [map_sub, map_smul, smul_eq_mul, hgb_q₀, hg_vperp b hb_J]; ring
    let α_fn : ↥U → ℝ := fun u => (g a u + g b u) / 2
    let β_fn : ↥U → ℝ := fun u => (g b u - g a u) / 2
    have hCoordU : ∀ u : ↥U, u = α_fn u • v_perp + β_fn u • e := by
      intro u
      let rem : ↥U := u - α_fn u • v_perp - β_fn u • e
      have hga_rem : g a rem = 0 := by
        dsimp only [rem, α_fn, β_fn]
        rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hg_vperp a ha_J, hga_e]
        ring
      have hgb_rem : g b rem = 0 := by
        dsimp only [rem, α_fn, β_fn]
        rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hg_vperp b hb_J, hgb_e]
        ring
      obtain ⟨c, hc⟩ := hq_ker_span ⟨rem, hga_rem⟩
      have hrem_eq : c • q_raw = rem := congrArg Subtype.val hc
      have hc_gb : c * g b q_raw = 0 := by
        have h1 : g b (c • q_raw) = g b rem := congrArg (g b) hrem_eq
        rwa [map_smul, smul_eq_mul, hgb_rem] at h1
      have hc0 : c = 0 := (mul_eq_zero.mp hc_gb).resolve_right hgb_qraw_ne0
      have hrem0 : rem = 0 := by rw [← hrem_eq, hc0, zero_smul]
      dsimp only [rem] at hrem0
      have hsub := sub_eq_zero.mp hrem0
      calc u = (u - α_fn u • v_perp) + α_fn u • v_perp := (sub_add_cancel u _).symm
        _ = β_fn u • e + α_fn u • v_perp := by rw [hsub]
        _ = α_fn u • v_perp + β_fn u • e := add_comm _ _
    have hg_decomp : ∀ i ∈ J, ∀ u : ↥U, g i u = α_fn u + β_fn u * g i e := by
      intro i hi u
      conv_lhs => rw [hCoordU u]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hg_vperp i hi, mul_one]
    have hα_pos_of_cone : ∀ u : ↥U, u ≠ 0 → (∀ i ∈ J, 0 ≤ g i u) → 0 < α_fn u := by
      intro u hu_ne hcone
      have h1 : 0 ≤ g a u := hcone a ha_J
      have h2 : 0 ≤ g b u := hcone b hb_J
      rw [hg_decomp a ha_J u, hga_e] at h1
      rw [hg_decomp b hb_J u, hgb_e] at h2
      have hα_nonneg : 0 ≤ α_fn u := by linarith
      rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
      · exfalso
        have hβ0 : β_fn u = 0 := by linarith
        apply hu_ne
        rw [hCoordU u, ← hα0, hβ0, zero_smul, zero_smul, add_zero]
      · exact hα_pos
    let S : Set ℝ := {t : ℝ | ∀ i ∈ J, 0 ≤ 1 + t * g i e}
    have h0_S : (0 : ℝ) ∈ S := fun _ _ => by norm_num
    have hSub_S : S ⊆ Set.Icc (-1) 1 := by
      intro t ht
      have h1 := ht b hb_J
      have h2 := ht a ha_J
      rw [hgb_e] at h1
      rw [hga_e] at h2
      exact ⟨by linarith, by linarith⟩
    have hClosed_S : IsClosed S := by
      have hEq : S = ⋂ i : Fin planes.length,
          if i ∈ J then {t : ℝ | 0 ≤ 1 + t * g i e} else Set.univ := by
        ext t
        simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro ht i
          by_cases hi : i ∈ J
          · simp [hi, ht i hi]
          · simp [hi]
        · intro ht i hi
          have hti := ht i
          simpa [hi] using hti
      rw [hEq]
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte]
        exact isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      · simp [hi, isClosed_univ]
    have hComp_S : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hClosed_S hSub_S
    obtain ⟨t_minus, ht_minus_S, ht_min⟩ := hComp_S.exists_isMinOn ⟨0, h0_S⟩ continuousOn_id
    obtain ⟨t_plus, ht_plus_S, ht_max⟩ := hComp_S.exists_isMaxOn ⟨0, h0_S⟩ continuousOn_id
    have ht_min' : ∀ t ∈ S, t_minus ≤ t := isMinOn_iff.mp ht_min
    have ht_max' : ∀ t ∈ S, t ≤ t_plus := isMaxOn_iff.mp ht_max
    let absList : List ℝ := J.toList.map (fun i => |g i e|)
    have hAbsNonneg : ∀ x ∈ absList, (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact abs_nonneg _
    let M_e : ℝ := 1 + absList.sum
    have hMe_ge1 : 1 ≤ M_e := by dsimp only [M_e]; linarith [List.sum_nonneg hAbsNonneg]
    have hMe_pos : 0 < M_e := by linarith
    have hgi_le_Me : ∀ i ∈ J, |g i e| ≤ M_e := by
      intro i hi
      have hle : |g i e| ≤ absList.sum :=
        List.single_le_sum hAbsNonneg (|g i e|)
          (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
      dsimp only [M_e]
      linarith
    have ht_signs : t_minus < 0 ∧ 0 < t_plus := by
      let s₀ : ℝ := 1 / (2 * M_e)
      have hs₀_pos : 0 < s₀ := div_pos one_pos (by linarith)
      have hs₀_S : s₀ ∈ S := by
        intro i hi
        have habs : |s₀ * g i e| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hs₀_pos]
          dsimp only [s₀]
          have h1 := hgi_le_Me i hi
          rw [one_div, inv_mul_le_iff₀ (by linarith : 0 < 2 * M_e)]
          linarith
        linarith [(abs_le.mp habs).1]
      have hns₀_S : -s₀ ∈ S := by
        intro i hi
        have habs : |(-s₀) * g i e| ≤ 1 / 2 := by
          rw [abs_mul, abs_neg, abs_of_pos hs₀_pos]
          dsimp only [s₀]
          have h1 := hgi_le_Me i hi
          rw [one_div, inv_mul_le_iff₀ (by linarith : 0 < 2 * M_e)]
          linarith
        linarith [(abs_le.mp habs).1]
      exact ⟨lt_of_le_of_lt (ht_min' (-s₀) hns₀_S) (by linarith),
        lt_of_lt_of_le hs₀_pos (ht_max' s₀ hs₀_S)⟩
    have hex_iplus : ∃ i_plus ∈ J, 1 + t_plus * g i_plus e = 0 ∧ g i_plus e < 0 := by
      have hex0 : ∃ i_plus ∈ J, 1 + t_plus * g i_plus e = 0 := by
        by_contra hall
        have hall_pos : ∀ i ∈ J, 0 < 1 + t_plus * g i e := fun i hi =>
          lt_of_le_of_ne (ht_plus_S i hi) (fun h => hall ⟨i, hi, h.symm⟩)
        let img_p := J.image (fun i => 1 + t_plus * g i e)
        let m_p : ℝ := img_p.min' (hJ_ne.image _)
        rcases Finset.mem_image.mp (Finset.min'_mem img_p (hJ_ne.image _)) with ⟨i_m, hi_m, hm_eq⟩
        have hmp_pos : 0 < m_p := by dsimp only [m_p]; rw [← hm_eq]; exact hall_pos i_m hi_m
        let step_p : ℝ := m_p / (2 * M_e)
        have hstep_pos : 0 < step_p := div_pos hmp_pos (by linarith)
        have hstep_in : t_plus + step_p ∈ S := by
          intro i hi
          have hmin_le : m_p ≤ 1 + t_plus * g i e :=
            Finset.min'_le img_p _ (Finset.mem_image_of_mem _ hi)
          have habs : |step_p * g i e| ≤ m_p / 2 := by
            rw [abs_mul, abs_of_pos hstep_pos]
            dsimp only [step_p]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith : 0 < 2 * M_e) (by norm_num : (0 : ℝ) < 2)]
            nlinarith [hgi_le_Me i hi]
          have hlo := (abs_le.mp habs).1
          linarith
        have hle := ht_max' (t_plus + step_p) hstep_in
        linarith
      rcases hex0 with ⟨i_plus, hi_plus_J, hzero_p⟩
      refine ⟨i_plus, hi_plus_J, hzero_p, ?_⟩
      have hprod : t_plus * g i_plus e = -1 := by linarith
      by_contra hnonneg
      have hge0 : 0 ≤ g i_plus e := not_lt.mp hnonneg
      have hmul_ge0 : 0 ≤ t_plus * g i_plus e := mul_nonneg (le_of_lt ht_signs.2) hge0
      linarith
    have hex_iminus : ∃ i_minus ∈ J, 1 + t_minus * g i_minus e = 0 ∧ 0 < g i_minus e := by
      have hex0 : ∃ i_minus ∈ J, 1 + t_minus * g i_minus e = 0 := by
        by_contra hall
        have hall_pos : ∀ i ∈ J, 0 < 1 + t_minus * g i e := fun i hi =>
          lt_of_le_of_ne (ht_minus_S i hi) (fun h => hall ⟨i, hi, h.symm⟩)
        let img_m := J.image (fun i => 1 + t_minus * g i e)
        let m_m : ℝ := img_m.min' (hJ_ne.image _)
        rcases Finset.mem_image.mp (Finset.min'_mem img_m (hJ_ne.image _)) with ⟨i_m, hi_m, hm_eq⟩
        have hmm_pos : 0 < m_m := by dsimp only [m_m]; rw [← hm_eq]; exact hall_pos i_m hi_m
        let step_m : ℝ := m_m / (2 * M_e)
        have hstep_pos : 0 < step_m := div_pos hmm_pos (by linarith)
        have hstep_in : t_minus - step_m ∈ S := by
          intro i hi
          have hmin_le : m_m ≤ 1 + t_minus * g i e :=
            Finset.min'_le img_m _ (Finset.mem_image_of_mem _ hi)
          have habs : |(-step_m) * g i e| ≤ m_m / 2 := by
            rw [abs_mul, abs_neg, abs_of_pos hstep_pos]
            dsimp only [step_m]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith : 0 < 2 * M_e) (by norm_num : (0 : ℝ) < 2)]
            nlinarith [hgi_le_Me i hi]
          have hlo := (abs_le.mp habs).1
          have hlin : 1 + (t_minus - step_m) * g i e =
              (1 + t_minus * g i e) + (-step_m) * g i e := by ring
          linarith
        have hle := ht_min' (t_minus - step_m) hstep_in
        linarith
      rcases hex0 with ⟨i_minus, hi_minus_J, hzero_m⟩
      refine ⟨i_minus, hi_minus_J, hzero_m, ?_⟩
      have hprod : t_minus * g i_minus e = -1 := by linarith
      by_contra hnonpos
      have hle0 : g i_minus e ≤ 0 := not_lt.mp hnonpos
      have hmul_ge0 : 0 ≤ t_minus * g i_minus e :=
        mul_nonneg_of_nonpos_of_nonpos (le_of_lt ht_signs.1) hle0
      linarith
    rcases hex_iplus with ⟨i_plus, hi_plus_J, hzero_plus, hgi_plus_neg⟩
    rcases hex_iminus with ⟨i_minus, hi_minus_J, hzero_minus, _⟩
    have hBuildCoatom : ∀ (t_c : ℝ) (i_c : Fin planes.length),
        t_c ∈ S → i_c ∈ J → 1 + t_c * g i_c e = 0 →
        ∃ τ'_c ∈ arrRealizable planes R_box,
          arrRank planes τ'_c = r + 1 ∧
          arrSignLe σ τ'_c ∧
          arrSignLe τ'_c τ ∧
          (∀ i : Fin planes.length, σ i ≠ 1 → τ'_c i = σ i) ∧
          (∀ i : Fin planes.length, τ i = 1 → τ'_c i = 1) ∧
          (∀ i ∈ J,
            (τ'_c i = 1 ↔ 1 + t_c * g i e = 0) ∧
            (τ'_c i = τ i ↔ 0 < 1 + t_c * g i e)) := by
      intro t_c i_c htc_S hic_J htc_zero
      let w_c : ↥U := v_perp + t_c • e
      have hgw_c : ∀ i ∈ J, g i w_c = 1 + t_c * g i e := by
        intro i hi
        dsimp only [w_c]
        rw [map_add, map_smul, smul_eq_mul, hg_vperp i hi]
      have hw_c_ne0 : w_c.1 ≠ 0 := by
        intro h0
        have hw_sub0 : w_c = 0 := Subtype.ext h0
        have hga_w := hgw_c a ha_J
        have hgb_w := hgw_c b hb_J
        rw [hw_sub0, map_zero, hga_e] at hga_w
        rw [hw_sub0, map_zero, hgb_e] at hgb_w
        linarith
      obtain ⟨τ'_c, hτ'c_real, hLe_σc, hLe_cτ, hσNe1_c, hτEq1_c, hTrans_c⟩ :=
        hConeStep σ τ hσ hτ hLe w_c.1 w_c.2.2 (fun i hσi hτi => by
          have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi, hτi⟩
          have h1 := htc_S i hiJ
          rw [← hgw_c i hiJ] at h1
          exact h1)
      have hJ_iff : ∀ i ∈ J,
          (τ'_c i = 1 ↔ 1 + t_c * g i e = 0) ∧
          (τ'_c i = τ i ↔ 0 < 1 + t_c * g i e) := by
        intro i hiJ
        rcases (Finset.mem_filter.mp hiJ).2 with ⟨hσi, hτi⟩
        obtain ⟨h1_iff, hτ_iff⟩ := hTrans_c i hσi hτi
        have hgi_eq : (δ i)⁻¹ * inner ℝ (planes[i.val]'i.isLt).1 w_c.1 = 1 + t_c * g i e :=
          hgw_c i hiJ
        refine ⟨h1_iff.trans ?_, ?_⟩
        · constructor
          · intro hw0
            rw [← hgi_eq, hw0, mul_zero]
          · intro h0
            rw [← hgi_eq] at h0
            exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hδ_ne0 i hiJ))
        · rwa [← hgi_eq]
      have hτ'c_ic1 : τ'_c i_c = 1 := (hJ_iff i_c hic_J).1.mpr htc_zero
      have hτ_ic_ne1 : τ i_c ≠ 1 := (Finset.mem_filter.mp hic_J).2.2
      have hLt_cτ : arrSignLt τ'_c τ := ⟨hLe_cτ, fun hEq => hτ_ic_ne1 (hEq ▸ hτ'c_ic1)⟩
      have hRk_lt : arrRank planes τ'_c < r + 2 := hRkτ ▸ hRankMono τ'_c hτ'c_real τ hτ hLt_cτ
      have hW₀_le_c : W₀ ≤ arrDirSubmod planes τ'_c := by
        intro v hv i h1
        have hσi : σ i = 1 := by
          rcases hLe_σc i with heq | hσ1
          · exact heq.trans h1
          · exact hσ1
        exact hv i hσi
      have hwc_mem_c : w_c.1 ∈ arrDirSubmod planes τ'_c := by
        intro i h1
        by_cases hτi : τ i = 1
        · exact w_c.2.2 i hτi
        · have hσi : σ i = 1 := by
            by_contra hne1
            exact hne1 ((hσNe1_c i hne1) ▸ h1)
          exact (hTrans_c i hσi hτi).1.mp h1
      have hSup_le : W₀ ⊔ (ℝ ∙ w_c.1) ≤ arrDirSubmod planes τ'_c :=
        sup_le hW₀_le_c ((Submodule.span_singleton_le_iff_mem w_c.1 _).mpr hwc_mem_c)
      have hInf_bot : W₀ ⊓ (ℝ ∙ w_c.1) = ⊥ := by
        rw [eq_bot_iff]
        rintro z ⟨hz0, hzs⟩
        rw [Submodule.mem_bot]
        rcases Submodule.mem_span_singleton.mp hzs with ⟨c_s, rfl⟩
        exact hDisj_W₀_U (c_s • w_c.1) hz0 (U.smul_mem c_s w_c.2)
      have hDimSup : Module.finrank ℝ ↥(W₀ ⊔ (ℝ ∙ w_c.1)) = r + 1 := by
        have hAdd := Submodule.finrank_sup_add_finrank_inf_eq W₀ (ℝ ∙ w_c.1)
        rw [hInf_bot, finrank_bot, finrank_span_singleton hw_c_ne0] at hAdd
        change Module.finrank ℝ ↥W₀ = r at hRkσ
        omega
      have hRk_ge : r + 1 ≤ arrRank planes τ'_c := by
        dsimp only [arrRank]
        rw [← hDimSup]
        exact Submodule.finrank_mono hSup_le
      exact ⟨τ'_c, hτ'c_real, by omega, hLe_σc, hLe_cτ, hσNe1_c, hτEq1_c, hJ_iff⟩
    obtain ⟨τ'_minus, hτ'm_real, hτ'm_rk, hLe_σm, hLe_mτ, hσNe1_m, hτEq1_m, hJ_m⟩ :=
      hBuildCoatom t_minus i_minus ht_minus_S hi_minus_J hzero_minus
    obtain ⟨τ'_plus, hτ'p_real, hτ'p_rk, hLe_σp, hLe_pτ, hσNe1_p, hτEq1_p, hJ_p⟩ :=
      hBuildCoatom t_plus i_plus ht_plus_S hi_plus_J hzero_plus
    let Mid := @Finset.filter _ (fun τ' : ArrSign planes.length =>
      arrRank planes τ' = r + 1 ∧ arrSignLe σ τ' ∧ arrSignLe τ' τ)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hm_in_Mid : τ'_minus ∈ Mid :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ'm_real, hτ'm_rk, hLe_σm, hLe_mτ⟩
    have hp_in_Mid : τ'_plus ∈ Mid :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ'p_real, hτ'p_rk, hLe_σp, hLe_pτ⟩
    have hmp_ne : τ'_minus ≠ τ'_plus := by
      intro hEq
      have hp1 : τ'_plus i_plus = 1 := (hJ_p i_plus hi_plus_J).1.mpr hzero_plus
      have hm_pos : 0 < 1 + t_minus * g i_plus e := by
        have hmul_pos : 0 < t_minus * g i_plus e := mul_pos_of_neg_of_neg ht_signs.1 hgi_plus_neg
        linarith
      have hm_eq_τ : τ'_minus i_plus = τ i_plus := (hJ_m i_plus hi_plus_J).2.mpr hm_pos
      have hτ_ip_ne1 : τ i_plus ≠ 1 := (Finset.mem_filter.mp hi_plus_J).2.2
      exact hτ_ip_ne1 (hm_eq_τ.symm.trans ((congrFun hEq i_plus).trans hp1))
    refine hCardTwo Mid τ'_minus τ'_plus hmp_ne hm_in_Mid hp_in_Mid ?_
    intro τ' hτ'_Mid
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ'_Mid with
      ⟨hτ'_real, hτ'_rk, hLe_σ', hLe_'τ⟩
    have hLt_σ' : arrSignLt σ τ' := ⟨hLe_σ', fun hEq => by rw [hEq, hτ'_rk] at hRkσ; omega⟩
    have hLt_'τ : arrSignLt τ' τ := ⟨hLe_'τ, fun hEq => by rw [hEq, hRkτ] at hτ'_rk; omega⟩
    let x' := arrBary planes R_box τ'
    have hx' : x' ∈ arrRelInt planes R_box τ' := (hBaryProps τ' hτ'_real).2.2.1
    have hx'_in_τ : x' ∈ arrClosedFace planes R_box τ :=
      (hSubIff τ' hτ'_real τ hτ).mpr hLe_'τ (hRelSubClosed τ' hτ'_real hx')
    let z : R3 := x' - x_σ
    have hz_W : z ∈ W := hDiff_mem_dir τ x' hx'_in_τ x_σ hx_σ_in_τ
    let u : ↥U := ⟨z - W₀.starProjection z, hProjMemU z hz_W⟩
    have hgu_J : ∀ i ∈ J, 0 ≤ g i u ∧ (τ' i = 1 ↔ g i u = 0) := by
      intro i hiJ
      rcases (Finset.mem_filter.mp hiJ).2 with ⟨hσi, hτi⟩
      let p := planes[i.val]'i.isLt
      have hxσ_eq : inner ℝ p.1 x_σ = p.2 := (hSign1 x_σ i).mp ((congrFun hx_σ.2 i).trans hσi)
      have hp_mem : W₀.starProjection z ∈ W₀ := Submodule.starProjection_apply_mem W₀ z
      have hp_zero : inner ℝ p.1 (W₀.starProjection z) = 0 := hp_mem i hσi
      have hu_inner : inner ℝ p.1 u.1 = inner ℝ p.1 x' - p.2 := by
        change inner ℝ p.1 ((x' - x_σ) - W₀.starProjection z) = inner ℝ p.1 x' - p.2
        rw [inner_sub_right, inner_sub_right, hp_zero, hxσ_eq, sub_zero]
      have hδ_eq : δ i = inner ℝ p.1 x_τ - p.2 := by
        change inner ℝ p.1 (x_τ - x_σ) = inner ℝ p.1 x_τ - p.2
        rw [inner_sub_right, hxσ_eq]
      have hgi_val : g i u = (δ i)⁻¹ * (inner ℝ p.1 x' - p.2) := by
        change (δ i)⁻¹ * inner ℝ p.1 u.1 = _
        rw [hu_inner]
      have h1_iff : τ' i = 1 ↔ g i u = 0 := by
        rw [← congrFun hx'.2 i, hSign1 x' i, hgi_val]
        change inner ℝ p.1 x' = p.2 ↔ _
        constructor
        · intro h; rw [h, sub_self, mul_zero]
        · intro h
          have hsub0 := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (hδ_ne0 i hiJ))
          linarith
      refine ⟨?_, h1_iff⟩
      by_cases hτ'1 : τ' i = 1
      · exact le_of_eq (h1_iff.mp hτ'1).symm
      · have hτ'eq : τ' i = τ i := (hLe_'τ i).resolve_right hτ'1
        rw [hgi_val]
        rcases hFin3_ne1 (τ i) hτi with hτ0 | hτ2
        · have hxτ_lt : inner ℝ p.1 x_τ < p.2 := (hSign0 x_τ i).mp ((congrFun hx_τ.2 i).trans hτ0)
          have hx'_lt : inner ℝ p.1 x' < p.2 :=
            (hSign0 x' i).mp ((congrFun hx'.2 i).trans (hτ'eq.trans hτ0))
          have hδ_neg : δ i < 0 := by linarith [hδ_eq]
          exact le_of_lt (mul_pos_of_neg_of_neg (inv_lt_zero.mpr hδ_neg) (by linarith))
        · have hxτ_gt : p.2 < inner ℝ p.1 x_τ := (hSign2 x_τ i).mp ((congrFun hx_τ.2 i).trans hτ2)
          have hx'_gt : p.2 < inner ℝ p.1 x' :=
            (hSign2 x' i).mp ((congrFun hx'.2 i).trans (hτ'eq.trans hτ2))
          have hδ_pos : 0 < δ i := by linarith [hδ_eq]
          exact le_of_lt (mul_pos (inv_pos.mpr hδ_pos) (by linarith))
    obtain ⟨i₁, hσ_i₁, hτ'_i₁⟩ := hExistsDiffIdx hLt_σ'
    have hτ_i₁ : τ i₁ ≠ 1 := by
      intro h1
      exact hτ'_i₁ ((hLe_'τ i₁).elim (fun h => h.trans h1) id)
    have hi₁_J : i₁ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_i₁, hτ_i₁⟩
    have hu_ne0 : u ≠ 0 := by
      intro hu0
      apply hτ'_i₁
      rw [(hgu_J i₁ hi₁_J).2, hu0, map_zero]
    have hα_pos : 0 < α_fn u := hα_pos_of_cone u hu_ne0 (fun i hi => (hgu_J i hi).1)
    have hα_ne0 : α_fn u ≠ 0 := ne_of_gt hα_pos
    let t : ℝ := β_fn u / α_fn u
    have hgu_t : ∀ i ∈ J, g i u = α_fn u * (1 + t * g i e) := by
      intro i hi
      rw [hg_decomp i hi u]
      dsimp only [t]
      field_simp
    have ht_S : t ∈ S := by
      intro i hi
      have hnonneg : 0 ≤ α_fn u * (1 + t * g i e) := hgu_t i hi ▸ (hgu_J i hi).1
      by_contra hneg
      have hneg' : 1 + t * g i e < 0 := not_le.mp hneg
      have hprod_neg : α_fn u * (1 + t * g i e) < 0 := mul_neg_of_pos_of_neg hα_pos hneg'
      linarith
    have ht_lo : t_minus ≤ t := ht_min' t ht_S
    have ht_hi : t ≤ t_plus := ht_max' t ht_S
    obtain ⟨i₀, hτ'_i₀, hτ_i₀⟩ := hExistsDiffIdx hLt_'τ
    have hσ_i₀ : σ i₀ = 1 := (hLe_σ' i₀).elim (fun h => h.trans hτ'_i₀) id
    have hi₀_J : i₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_i₀, hτ_i₀⟩
    have hgu_i₀0 : g i₀ u = 0 := (hgu_J i₀ hi₀_J).2.mp hτ'_i₀
    have ht_hit0 : 1 + t * g i₀ e = 0 := by
      rw [hgu_t i₀ hi₀_J] at hgu_i₀0
      exact (mul_eq_zero.mp hgu_i₀0).resolve_left hα_ne0
    have hgi₀_ne0 : g i₀ e ≠ 0 := by
      intro h0; rw [h0, mul_zero, add_zero] at ht_hit0; exact one_ne_zero ht_hit0
    have hEqFromParam : ∀ {t_c : ℝ} {τ'_c : ArrSign planes.length},
        arrSignLe τ'_c τ →
        (∀ i : Fin planes.length, σ i ≠ 1 → τ'_c i = σ i) →
        (∀ i : Fin planes.length, τ i = 1 → τ'_c i = 1) →
        (∀ i ∈ J, τ'_c i = 1 ↔ 1 + t_c * g i e = 0) →
        t = t_c → τ' = τ'_c := by
      intro t_c τ'_c hLe_cτ hσNe1_c hτEq1_c hJ_c ht_eq
      funext i
      by_cases hτi : τ i = 1
      · have h'1 : τ' i = 1 := (hLe_'τ i).elim (fun h => h.trans hτi) id
        exact h'1.trans (hτEq1_c i hτi).symm
      · by_cases hσi : σ i = 1
        · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi, hτi⟩
          have h1_equiv : τ' i = 1 ↔ τ'_c i = 1 := by
            rw [(hgu_J i hiJ).2, hgu_t i hiJ, mul_eq_zero, or_iff_right hα_ne0,
              ht_eq, ← hJ_c i hiJ]
          by_cases h'1 : τ' i = 1
          · exact h'1.trans (h1_equiv.mp h'1).symm
          · have hc_ne1 : τ'_c i ≠ 1 := fun hc1 => h'1 (h1_equiv.mpr hc1)
            exact ((hLe_'τ i).resolve_right h'1).trans ((hLe_cτ i).resolve_right hc_ne1).symm
        · have h'eq : τ' i = σ i := (hLe_σ' i).elim Eq.symm (fun h1 => absurd h1 hσi)
          exact h'eq.trans (hσNe1_c i hσi).symm
    rcases lt_or_gt_of_ne hgi₀_ne0 with hneg | hpos
    · right
      have ht_eq_plus : t = t_plus := by
        have hp_nonneg : 0 ≤ 1 + t_plus * g i₀ e := ht_plus_S i₀ hi₀_J
        have hdiff_nonneg : 0 ≤ (t_plus - t) * g i₀ e := by linarith
        by_contra hne
        have hlt : t < t_plus := lt_of_le_of_ne ht_hi hne
        have hprod_neg : (t_plus - t) * g i₀ e < 0 :=
          mul_neg_of_pos_of_neg (by linarith) hneg
        linarith
      exact hEqFromParam hLe_pτ hσNe1_p hτEq1_p (fun i hi => (hJ_p i hi).1) ht_eq_plus
    · left
      have ht_eq_minus : t = t_minus := by
        have hm_nonneg : 0 ≤ 1 + t_minus * g i₀ e := ht_minus_S i₀ hi₀_J
        have hdiff_nonneg : 0 ≤ (t_minus - t) * g i₀ e := by linarith
        by_contra hne
        have hlt : t_minus < t := lt_of_le_of_ne ht_lo (fun h => hne h.symm)
        have hprod_neg : (t_minus - t) * g i₀ e < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hpos
        linarith
      exact hEqFromParam hLe_mτ hσNe1_m hτEq1_m (fun i hi => (hJ_m i hi).1) ht_eq_minus

  
  have hC20 : ∀ τ₂ ∈ arrRealizable planes R_box,
      arrRank planes τ₂ = 2 → arrBary planes R_box τ₂ ∈ openCube3 R_box →
      (@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
        arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
        (Classical.decPred _) (arrRealizable planes R_box)).card = 2 := by
    intro τ₂ hτ₂ hRk2 hq_open
    let q := arrBary planes R_box τ₂
    have hq_rel : q ∈ arrRelInt planes R_box τ₂ := (hBaryProps τ₂ hτ₂).2.2.1
    let W := arrDirSubmod planes τ₂
    have hDimR3 : Module.finrank ℝ R3 = 3 := by simp [R3]
    have hDimPerp : Module.finrank ℝ ↥Wᗮ = 1 := by
      refine Submodule.finrank_add_finrank_orthogonal' ?_
      change arrRank planes τ₂ + 1 = Module.finrank ℝ R3
      omega
    obtain ⟨n_sub, hn_sub_ne0, hn_sub_span⟩ := finrank_eq_one_iff'.mp hDimPerp
    let n_star : R3 := n_sub.1
    have hn_ne0 : n_star ≠ 0 := fun h0 => hn_sub_ne0 (Subtype.ext h0)
    have hn_norm_pos : 0 < ‖n_star‖ := norm_pos_iff.mpr hn_ne0
    have hn_inner_pos : 0 < inner ℝ n_star n_star := real_inner_self_pos.mpr hn_ne0
    have hex_istar : ∃ i_star : Fin planes.length, τ₂ i_star = 1 := by
      by_contra hall
      have hW_top : W = ⊤ := by
        ext v
        simp only [W, arrDirSubmod, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
        intro i hi1
        exact absurd hi1 (fun h => hall ⟨i, h⟩)
      have hRk3 : arrRank planes τ₂ = 3 := by
        change Module.finrank ℝ ↥W = 3
        rw [hW_top, LinearEquiv.finrank_eq Submodule.topEquiv, hDimR3]
      omega
    rcases hex_istar with ⟨i_star, hτ₂_istar⟩
    have hNormalCollin : ∀ i : Fin planes.length, τ₂ i = 1 →
        ∃ c : ℝ, c ≠ 0 ∧ (planes[i.val]'i.isLt).1 = c • n_star := by
      intro i hi1
      let ni := (planes[i.val]'i.isLt).1
      have hni_ne0 : ni ≠ 0 := hPlaneNe0 (planes[i.val]'i.isLt) (List.getElem_mem _)
      have hni_perp : ni ∈ Wᗮ :=
        (Submodule.mem_orthogonal' W ni).mpr (fun u hu => hu i hi1)
      obtain ⟨c, hc⟩ := hn_sub_span ⟨ni, hni_perp⟩
      have h_eq : c • n_star = ni := congrArg Subtype.val hc
      have hc_ne0 : c ≠ 0 := fun hc0 => hni_ne0 (by rw [← h_eq, hc0, zero_smul])
      exact ⟨c, hc_ne0, h_eq.symm⟩
    obtain ⟨ε_q, hε_q_pos, hBallLe, _⟩ := hLocOpen τ₂ hτ₂ q hq_rel
    let η_q : ℝ := min (min (R_box - |q 0|) (R_box - |q 1|)) (R_box - |q 2|)
    have hη_q_pos : 0 < η_q := by
      have h0 : 0 < R_box - |q 0| := sub_pos.mpr (hq_open 0)
      have h1 : 0 < R_box - |q 1| := sub_pos.mpr (hq_open 1)
      have h2 : 0 < R_box - |q 2| := sub_pos.mpr (hq_open 2)
      exact lt_min (lt_min h0 h1) h2
    let δ_step : ℝ := min ε_q η_q / (2 * ‖n_star‖)
    have hδ_pos : 0 < δ_step := div_pos (lt_min hε_q_pos hη_q_pos) (by linarith)
    have hPerturbValid : ∀ sgn : ℝ, |sgn| = 1 →
        q + (sgn * δ_step) • n_star ∈ Metric.ball q ε_q ∩ closedCube3 R_box := by
      intro sgn hsgn
      let v : R3 := (sgn * δ_step) • n_star
      have hv_norm : ‖v‖ < min ε_q η_q := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
        dsimp only [δ_step]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hn_norm_pos)]
        linarith [lt_min hε_q_pos hη_q_pos]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (q + v) - q = v := by abel
        rw [hsub]
        exact lt_of_lt_of_le hv_norm (min_le_left _ _)
      · intro j
        have hv_lt_η : ‖v‖ < η_q := lt_of_lt_of_le hv_norm (min_le_right _ _)
        have hv_j_le : |v j| ≤ ‖v‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        have hη_le_j : η_q ≤ R_box - |q j| := by
          fin_cases j
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
          · exact min_le_right _ _
        have htri : |(q + v) j| ≤ |q j| + |v j| := abs_add_le (q j) (v j)
        exact le_of_lt (by linarith)
    have hq_plus_mem := hPerturbValid 1 (by norm_num)
    have hq_minus_mem := hPerturbValid (-1) (by norm_num)
    rw [one_mul] at hq_plus_mem
    rw [neg_one_mul] at hq_minus_mem
    let q_plus : R3 := q + δ_step • n_star
    let q_minus : R3 := q + (-δ_step) • n_star
    let τ_plus := arrPtSign planes q_plus
    let τ_minus := arrPtSign planes q_minus
    have hτp_real : τ_plus ∈ arrRealizable planes R_box := (hPtReal q_plus hq_plus_mem.2).1
    have hτm_real : τ_minus ∈ arrRealizable planes R_box := (hPtReal q_minus hq_minus_mem.2).1
    have hLe_p : arrSignLe τ₂ τ_plus := hBallLe q_plus hq_plus_mem
    have hLe_m : arrSignLe τ₂ τ_minus := hBallLe q_minus hq_minus_mem
    have hChamberOfStep : ∀ (t_s : ℝ), t_s ≠ 0 →
        arrSignLe τ₂ (arrPtSign planes (q + t_s • n_star)) →
        arrRank planes (arrPtSign planes (q + t_s • n_star)) = 3 := by
      intro t_s hts_ne hLe_s
      have hAllNe1 : ∀ i : Fin planes.length, arrPtSign planes (q + t_s • n_star) i ≠ 1 := by
        intro i
        by_cases hτ₂i : τ₂ i = 1
        · obtain ⟨c, hc_ne0, hni_eq⟩ := hNormalCollin i hτ₂i
          have hq_eq : inner ℝ (planes[i.val]'i.isLt).1 q = (planes[i.val]'i.isLt).2 :=
            (hSign1 q i).mp ((congrFun hq_rel.2 i).trans hτ₂i)
          intro h1
          have hqs_eq := (hSign1 (q + t_s • n_star) i).mp h1
          rw [inner_add_right, hq_eq, hni_eq, real_inner_smul_left, real_inner_smul_right] at hqs_eq
          have hprod0 : c * (t_s * inner ℝ n_star n_star) = 0 := by linarith
          have hprod1 : t_s * inner ℝ n_star n_star = 0 :=
            (mul_eq_zero.mp hprod0).resolve_left hc_ne0
          exact (ne_of_gt hn_inner_pos) ((mul_eq_zero.mp hprod1).resolve_left hts_ne)
        · have heq := (hLe_s i).resolve_right hτ₂i
          exact heq ▸ hτ₂i
      have hTop : arrDirSubmod planes (arrPtSign planes (q + t_s • n_star)) = ⊤ := by
        ext v
        simp only [arrDirSubmod, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
        intro i hi1
        exact absurd hi1 (hAllNe1 i)
      dsimp only [arrRank]
      rw [hTop, LinearEquiv.finrank_eq Submodule.topEquiv, hDimR3]
    have hRk_p : arrRank planes τ_plus = 3 := hChamberOfStep δ_step (ne_of_gt hδ_pos) hLe_p
    have hRk_m : arrRank planes τ_minus = 3 :=
      hChamberOfStep (-δ_step) (neg_ne_zero.mpr (ne_of_gt hδ_pos)) hLe_m
    let Ch := @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
      arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hp_in_Ch : τ_plus ∈ Ch :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτp_real, hRk_p, hLe_p⟩
    have hm_in_Ch : τ_minus ∈ Ch :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτm_real, hRk_m, hLe_m⟩
    have hpm_ne : τ_plus ≠ τ_minus := by
      intro hEq
      obtain ⟨c_s, hcs_ne0, hns_eq⟩ := hNormalCollin i_star hτ₂_istar
      let p_s := planes[i_star.val]'i_star.isLt
      have hq_eq : inner ℝ p_s.1 q = p_s.2 :=
        (hSign1 q i_star).mp ((congrFun hq_rel.2 i_star).trans hτ₂_istar)
      have hp_inner : inner ℝ p_s.1 q_plus = p_s.2 + c_s * (δ_step * inner ℝ n_star n_star) := by
        dsimp only [q_plus, p_s]
        rw [inner_add_right, hq_eq, hns_eq, real_inner_smul_left, real_inner_smul_right]
      have hm_inner : inner ℝ p_s.1 q_minus = p_s.2 - c_s * (δ_step * inner ℝ n_star n_star) := by
        dsimp only [q_minus, p_s]
        rw [inner_add_right, hq_eq, hns_eq, real_inner_smul_left, real_inner_smul_right]
        ring
      have hstep_pos : 0 < δ_step * inner ℝ n_star n_star := mul_pos hδ_pos hn_inner_pos
      rcases lt_or_gt_of_ne hcs_ne0 with hcs_neg | hcs_pos
      · have hp0 : τ_plus i_star = 0 := by
          apply (hSign0 q_plus i_star).mpr
          change inner ℝ p_s.1 q_plus < p_s.2
          rw [hp_inner]
          nlinarith
        have hm2 : τ_minus i_star = 2 := by
          apply (hSign2 q_minus i_star).mpr
          change p_s.2 < inner ℝ p_s.1 q_minus
          rw [hm_inner]
          nlinarith
        have heq_i := congrFun hEq i_star
        rw [hp0, hm2] at heq_i
        exact absurd heq_i (by decide)
      · have hp2 : τ_plus i_star = 2 := by
          apply (hSign2 q_plus i_star).mpr
          change p_s.2 < inner ℝ p_s.1 q_plus
          rw [hp_inner]
          nlinarith
        have hm0 : τ_minus i_star = 0 := by
          apply (hSign0 q_minus i_star).mpr
          change inner ℝ p_s.1 q_minus < p_s.2
          rw [hm_inner]
          nlinarith
        have heq_i := congrFun hEq i_star
        rw [hp2, hm0] at heq_i
        exact absurd heq_i (by decide)
    refine hCardTwo Ch τ_plus τ_minus hpm_ne hp_in_Ch hm_in_Ch ?_
    intro τ₃ hτ₃_Ch
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₃_Ch with
      ⟨hτ₃_real, hτ₃_rk3, hLe_23⟩
    let x₃ := arrBary planes R_box τ₃
    have hx₃_rel : x₃ ∈ arrRelInt planes R_box τ₃ := (hBaryProps τ₃ hτ₃_real).2.2.1
    have hτ₃_ne1 : ∀ i : Fin planes.length, τ₃ i ≠ 1 := (hRank3 τ₃ hτ₃_real hτ₃_rk3).1
    let μ : ℝ := inner ℝ n_star (x₃ - q)
    have hμ_ne0 : μ ≠ 0 := by
      intro hμ0
      obtain ⟨c_s, _, hns_eq⟩ := hNormalCollin i_star hτ₂_istar
      have hq_eq : inner ℝ (planes[i_star.val]'i_star.isLt).1 q =
          (planes[i_star.val]'i_star.isLt).2 :=
        (hSign1 q i_star).mp ((congrFun hq_rel.2 i_star).trans hτ₂_istar)
      apply hτ₃_ne1 i_star
      rw [← congrFun hx₃_rel.2 i_star]
      apply (hSign1 x₃ i_star).mpr
      have hdiff : inner ℝ (planes[i_star.val]'i_star.isLt).1 (x₃ - q) = 0 := by
        rw [hns_eq, real_inner_smul_left]
        dsimp only [μ] at hμ0
        rw [hμ0, mul_zero]
      rw [inner_sub_right, hq_eq] at hdiff
      linarith
    have hstep_pos : 0 < δ_step * inner ℝ n_star n_star := mul_pos hδ_pos hn_inner_pos
    rcases lt_or_gt_of_ne hμ_ne0 with hμ_neg | hμ_pos
    · right
      funext i
      by_cases hτ₂i : τ₂ i = 1
      · obtain ⟨c, hc_ne0, hni_eq⟩ := hNormalCollin i hτ₂i
        let p := planes[i.val]'i.isLt
        have hq_eq : inner ℝ p.1 q = p.2 :=
          (hSign1 q i).mp ((congrFun hq_rel.2 i).trans hτ₂i)
        have hx₃_inner : inner ℝ p.1 x₃ = p.2 + c * μ := by
          have h1 : inner ℝ p.1 (x₃ - q) = c * μ := by
            dsimp only [p, μ]
            rw [hni_eq, real_inner_smul_left]
          rw [inner_sub_right, hq_eq] at h1
          linarith
        have hqm_inner : inner ℝ p.1 q_minus = p.2 - c * (δ_step * inner ℝ n_star n_star) := by
          dsimp only [q_minus, p]
          rw [inner_add_right, hq_eq, hni_eq, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [← congrFun hx₃_rel.2 i]
        rcases lt_or_gt_of_ne hc_ne0 with hc_neg | hc_pos
        · have h1 : arrPtSign planes x₃ i = 2 := by
            apply (hSign2 x₃ i).mpr; change p.2 < inner ℝ p.1 x₃; rw [hx₃_inner]; nlinarith
          have h2 : τ_minus i = 2 := by
            apply (hSign2 q_minus i).mpr; change p.2 < inner ℝ p.1 q_minus; rw [hqm_inner]; nlinarith
          exact h1.trans h2.symm
        · have h1 : arrPtSign planes x₃ i = 0 := by
            apply (hSign0 x₃ i).mpr; change inner ℝ p.1 x₃ < p.2; rw [hx₃_inner]; nlinarith
          have h2 : τ_minus i = 0 := by
            apply (hSign0 q_minus i).mpr; change inner ℝ p.1 q_minus < p.2; rw [hqm_inner]; nlinarith
          exact h1.trans h2.symm
      · exact ((hLe_23 i).resolve_right hτ₂i).symm.trans ((hLe_m i).resolve_right hτ₂i)
    · left
      funext i
      by_cases hτ₂i : τ₂ i = 1
      · obtain ⟨c, hc_ne0, hni_eq⟩ := hNormalCollin i hτ₂i
        let p := planes[i.val]'i.isLt
        have hq_eq : inner ℝ p.1 q = p.2 :=
          (hSign1 q i).mp ((congrFun hq_rel.2 i).trans hτ₂i)
        have hx₃_inner : inner ℝ p.1 x₃ = p.2 + c * μ := by
          have h1 : inner ℝ p.1 (x₃ - q) = c * μ := by
            dsimp only [p, μ]
            rw [hni_eq, real_inner_smul_left]
          rw [inner_sub_right, hq_eq] at h1
          linarith
        have hqp_inner : inner ℝ p.1 q_plus = p.2 + c * (δ_step * inner ℝ n_star n_star) := by
          dsimp only [q_plus, p]
          rw [inner_add_right, hq_eq, hni_eq, real_inner_smul_left, real_inner_smul_right]
        rw [← congrFun hx₃_rel.2 i]
        rcases lt_or_gt_of_ne hc_ne0 with hc_neg | hc_pos
        · have h1 : arrPtSign planes x₃ i = 0 := by
            apply (hSign0 x₃ i).mpr; change inner ℝ p.1 x₃ < p.2; rw [hx₃_inner]; nlinarith
          have h2 : τ_plus i = 0 := by
            apply (hSign0 q_plus i).mpr; change inner ℝ p.1 q_plus < p.2; rw [hqp_inner]; nlinarith
          exact h1.trans h2.symm
        · have h1 : arrPtSign planes x₃ i = 2 := by
            apply (hSign2 x₃ i).mpr; change p.2 < inner ℝ p.1 x₃; rw [hx₃_inner]; nlinarith
          have h2 : τ_plus i = 2 := by
            apply (hSign2 q_plus i).mpr; change p.2 < inner ℝ p.1 q_plus; rw [hqp_inner]; nlinarith
          exact h1.trans h2.symm
      · exact ((hLe_23 i).resolve_right hτ₂i).symm.trans ((hLe_p i).resolve_right hτ₂i)

  exact ⟨hC15, hC16, hC17,
    fun τ₀ hτ₀ τ₂ hτ₂ hr0 hr2 hle => hCorank2 0 τ₀ τ₂ hτ₀ hτ₂ hr0 hr2 hle,
    fun τ₁ hτ₁ τ₃ hτ₃ hr1 hr3 hle => hCorank2 1 τ₁ τ₃ hτ₁ hτ₃ hr1 hr3 hle,
    hC20⟩


theorem arr_combman3_weight_peeling_and_carrier_bij : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetBasicAndMeshSpec planes R_box N_grid →
      ArrPosetBarycenterSpec planes R_box →
      ArrPosetDiamondSpec planes R_box →
      ArrPosetCombManSpec planes R_box :=
by
  intro planes R_box N_grid hGrid hBasic hBary hDiam
  rcases hGrid with ⟨hR_box, _, _, _⟩
  rcases hBasic with ⟨hLe_refl, hLe_trans, _, hCube_sign, hClosed_iff,
    hSub_iff, hGeom, hRank_lt, hLocal, _, _, _⟩
  rcases hBary with ⟨hBary_int, hBary_rk0, _⟩
  rcases hDiam with ⟨hCoatom, hIntCoatom, _, _, _, _⟩
  intro chambers hCh_ne hCh_rk3
  let K := arrBuildCombMan3 planes R_box chambers
  let V_act := arrActiveVerts planes R_box chambers
  let eV : ↥V_act ≃ Fin K.n := V_act.equivFin
  let posV : Fin K.n → R3 := fun v => arrBary planes R_box (eV.symm v).1
  let Φ : Fin K.n → ArrSign planes.length := arrVertOf planes R_box chambers
  let mkTet : {F // F ∈ arrFlags planes R_box chambers} →
      Fin K.n × Fin K.n × Fin K.n × Fin K.n := fun ⟨F, hF⟩ =>
    have h0 : F.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h1 : F.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h2 : F.2.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h3 : F.2.2.2 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    let v₀ := eV ⟨F.1, h0⟩
    let v₁ := eV ⟨F.2.1, h1⟩
    let v₂ := eV ⟨F.2.2.1, h2⟩
    let v₃ := eV ⟨F.2.2.2, h3⟩
    if @decide (0 < det3Vec (posV v₁ - posV v₀) (posV v₂ - posV v₀) (posV v₃ - posV v₀))
        (Classical.propDecidable _) then
      (v₀, v₁, v₂, v₃)
    else
      (v₀, v₂, v₁, v₃)
  have hKTets : K.tets = (arrFlags planes R_box chambers).attach.toList.map mkTet := rfl
  have hKOldBdry : K.oldBdry = ((Finset.univ : Finset (Finset (Fin K.n))).filter
      (fun f => @decide (K.isBdryFace f) (Classical.propDecidable _))).toList := rfl
  have hFlagMem : ∀ F, F ∈ arrFlags planes R_box chambers ↔ IsArrFlag4 planes R_box chambers F := by
    intro F
    exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ F).trans
      (and_iff_right (Finset.mem_univ F))
  have hRelSubClosed : ∀ τ ∈ arrRealizable planes R_box,
      arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
    intro τ hτ x hx
    rw [hClosed_iff τ hτ x hx.1, hx.2]
    exact hLe_refl τ
  have hBaryClosed : ∀ τ ∈ arrRealizable planes R_box,
      arrBary planes R_box τ ∈ arrClosedFace planes R_box τ := by
    intro τ hτ
    exact hRelSubClosed τ hτ (hBary_int τ hτ).2.2.1
  have hΦ_eV : ∀ (σ : ArrSign planes.length) (hσ : σ ∈ V_act), Φ (eV ⟨σ, hσ⟩) = σ := by
    intro σ hσ
    exact congrArg Subtype.val (eV.symm_apply_apply ⟨σ, hσ⟩)

  
  have hC1 : ∀ σ : ArrSign planes.length,
      σ ∈ arrActiveVerts planes R_box chambers ↔
        (σ ∈ arrRealizable planes R_box ∧ ∃ τ₃ ∈ chambers, arrSignLe σ τ₃) := by
    intro σ
    constructor
    · intro hσ
      rcases Finset.mem_biUnion.mp hσ with ⟨F, hF, hin⟩
      obtain ⟨h0r, h1r, h2r, h3ch, _, _, _, _, h01, h12, h23⟩ := (hFlagMem F).mp hF
      have h3r : F.2.2.2 ∈ arrRealizable planes R_box := (hCh_rk3 F.2.2.2 h3ch).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with rfl | rfl | rfl | rfl
      · exact ⟨h0r, F.2.2.2, h3ch, hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩
      · exact ⟨h1r, F.2.2.2, h3ch, hLe_trans _ _ _ h12 h23⟩
      · exact ⟨h2r, F.2.2.2, h3ch, h23⟩
      · exact ⟨h3r, F.2.2.2, h3ch, hLe_refl _⟩
    · rintro ⟨hσ_real, τ₃, hτ₃_ch, hLe⟩
      obtain ⟨hτ₃_real, hτ₃_rk⟩ := hCh_rk3 τ₃ hτ₃_ch
      have hσ_le3 : arrRank planes σ ≤ 3 := (hGeom σ hσ_real).1
      have hRkCases : arrRank planes σ = 0 ∨ arrRank planes σ = 1 ∨
          arrRank planes σ = 2 ∨ arrRank planes σ = 3 := by omega
      rcases hRkCases with hrk0 | hrk1 | hrk2 | hrk3
      · have hne3 : σ ≠ τ₃ := fun h => by rw [h, hτ₃_rk] at hrk0; omega
        obtain ⟨τ₂, hτ₂_real, hLe_σ2, hLt_23, hrk2'⟩ :=
          hIntCoatom σ hσ_real τ₃ hτ₃_real ⟨hLe, hne3⟩ (by omega)
        have hτ₂_rk : arrRank planes τ₂ = 2 := by omega
        have hne2 : σ ≠ τ₂ := fun h => by rw [h, hτ₂_rk] at hrk0; omega
        obtain ⟨τ₁, hτ₁_real, hLe_σ1, hLt_12, hrk1'⟩ :=
          hIntCoatom σ hσ_real τ₂ hτ₂_real ⟨hLe_σ2, hne2⟩ (by omega)
        have hτ₁_rk : arrRank planes τ₁ = 1 := by omega
        have hF : (σ, τ₁, τ₂, τ₃) ∈ arrFlags planes R_box chambers :=
          (hFlagMem _).mpr ⟨hσ_real, hτ₁_real, hτ₂_real, hτ₃_ch,
            hrk0, hτ₁_rk, hτ₂_rk, hτ₃_rk, hLe_σ1, hLt_12.1, hLt_23.1⟩
        exact Finset.mem_biUnion.mpr ⟨(σ, τ₁, τ₂, τ₃), hF, by simp⟩
      · have hne3 : σ ≠ τ₃ := fun h => by rw [h, hτ₃_rk] at hrk1; omega
        obtain ⟨τ₂, hτ₂_real, hLe_σ2, hLt_23, hrk2'⟩ :=
          hIntCoatom σ hσ_real τ₃ hτ₃_real ⟨hLe, hne3⟩ (by omega)
        have hτ₂_rk : arrRank planes τ₂ = 2 := by omega
        obtain ⟨τ₀, hτ₀_real, hLt_0σ, hrk0'⟩ :=
          hCoatom σ hσ_real (by omega)
        have hτ₀_rk : arrRank planes τ₀ = 0 := by omega
        have hF : (τ₀, σ, τ₂, τ₃) ∈ arrFlags planes R_box chambers :=
          (hFlagMem _).mpr ⟨hτ₀_real, hσ_real, hτ₂_real, hτ₃_ch,
            hτ₀_rk, hrk1, hτ₂_rk, hτ₃_rk, hLt_0σ.1, hLe_σ2, hLt_23.1⟩
        exact Finset.mem_biUnion.mpr ⟨(τ₀, σ, τ₂, τ₃), hF, by simp⟩
      · obtain ⟨τ₁, hτ₁_real, hLt_1σ, hrk1'⟩ :=
          hCoatom σ hσ_real (by omega)
        have hτ₁_rk : arrRank planes τ₁ = 1 := by omega
        obtain ⟨τ₀, hτ₀_real, hLt_01, hrk0'⟩ :=
          hCoatom τ₁ hτ₁_real (by omega)
        have hτ₀_rk : arrRank planes τ₀ = 0 := by omega
        have hF : (τ₀, τ₁, σ, τ₃) ∈ arrFlags planes R_box chambers :=
          (hFlagMem _).mpr ⟨hτ₀_real, hτ₁_real, hσ_real, hτ₃_ch,
            hτ₀_rk, hτ₁_rk, hrk2, hτ₃_rk, hLt_01.1, hLt_1σ.1, hLe⟩
        exact Finset.mem_biUnion.mpr ⟨(τ₀, τ₁, σ, τ₃), hF, by simp⟩
      · have hEq3 : σ = τ₃ := by
          by_contra hne
          have hlt := hRank_lt σ hσ_real τ₃ hτ₃_real ⟨hLe, hne⟩
          omega
        subst hEq3
        obtain ⟨τ₂, hτ₂_real, hLt_23, hrk2'⟩ := hCoatom σ hσ_real (by omega)
        have hτ₂_rk : arrRank planes τ₂ = 2 := by omega
        obtain ⟨τ₁, hτ₁_real, hLt_12, hrk1'⟩ := hCoatom τ₂ hτ₂_real (by omega)
        have hτ₁_rk : arrRank planes τ₁ = 1 := by omega
        obtain ⟨τ₀, hτ₀_real, hLt_01, hrk0'⟩ := hCoatom τ₁ hτ₁_real (by omega)
        have hτ₀_rk : arrRank planes τ₀ = 0 := by omega
        have hF : (τ₀, τ₁, τ₂, σ) ∈ arrFlags planes R_box chambers :=
          (hFlagMem _).mpr ⟨hτ₀_real, hτ₁_real, hτ₂_real, hτ₃_ch,
            hτ₀_rk, hτ₁_rk, hτ₂_rk, hrk3, hLt_01.1, hLt_12.1, hLt_23.1⟩
        exact Finset.mem_biUnion.mpr ⟨(τ₀, τ₁, τ₂, σ), hF, by simp⟩

  have hC2 : Function.Injective Φ := by
    intro v₁ v₂ hEq
    exact eV.symm.injective (Subtype.ext hEq)

  have hC3 : Finset.univ.image Φ = V_act := by
    ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact (eV.symm v).2
    · intro hσ
      exact ⟨eV ⟨σ, hσ⟩, hΦ_eV σ hσ⟩

  have hC4 : ∀ v : Fin K.n, Φ v ∈ V_act ∧ K.pos v = arrBary planes R_box (Φ v) :=
    fun v => ⟨(eV.symm v).2, rfl⟩

  have hVertReal : ∀ v : Fin K.n, Φ v ∈ arrRealizable planes R_box :=
    fun v => (hC1 (Φ v)).mp (hC4 v).1 |>.1

  have hMkTetFinset : ∀ x : {F // F ∈ arrFlags planes R_box chambers},
      let F := x.1
      have h0 : F.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, x.2, by simp⟩
      have h1 : F.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, x.2, by simp⟩
      have h2 : F.2.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, x.2, by simp⟩
      have h3 : F.2.2.2 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, x.2, by simp⟩
      tetFinset (mkTet x) = {eV ⟨F.1, h0⟩, eV ⟨F.2.1, h1⟩, eV ⟨F.2.2.1, h2⟩, eV ⟨F.2.2.2, h3⟩} ∧
      (tetFinset (mkTet x)).image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2} ∧
      (tetFinset (mkTet x)).card = 4 := by
    rintro ⟨F, hF⟩
    have h0 : F.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h1 : F.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h2 : F.2.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h3 : F.2.2.2 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    let v₀ : Fin K.n := eV ⟨F.1, h0⟩
    let v₁ : Fin K.n := eV ⟨F.2.1, h1⟩
    let v₂ : Fin K.n := eV ⟨F.2.2.1, h2⟩
    let v₃ : Fin K.n := eV ⟨F.2.2.2, h3⟩
    have hSetEq : tetFinset (mkTet ⟨F, hF⟩) = {v₀, v₁, v₂, v₃} := by
      dsimp only [mkTet]
      split_ifs
      · rfl
      · ext u
        change u ∈ ({v₀, v₂, v₁, v₃} : Finset (Fin K.n)) ↔
          u ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin K.n))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    have hImgEq : (tetFinset (mkTet ⟨F, hF⟩)).image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
      rw [hSetEq]
      dsimp only [v₀, v₁, v₂, v₃]
      simp only [Finset.image_insert, Finset.image_singleton]
      rw [hΦ_eV F.1 h0, hΦ_eV F.2.1 h1, hΦ_eV F.2.2.1 h2, hΦ_eV F.2.2.2 h3]
    obtain ⟨_, _, _, _, hrk0, hrk1, hrk2, hrk3, _, _, _⟩ := (hFlagMem F).mp hF
    have hCardImg : ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h; have := congrArg (arrRank planes) h; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> { have := congrArg (arrRank planes) h; omega }
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> { have := congrArg (arrRank planes) h; omega }
    have hCardTet : (tetFinset (mkTet ⟨F, hF⟩)).card = 4 := by
      calc (tetFinset (mkTet ⟨F, hF⟩)).card
          = ((tetFinset (mkTet ⟨F, hF⟩)).image Φ).card :=
              (Finset.card_image_of_injective _ hC2).symm
        _ = 4 := by rw [hImgEq, hCardImg]
    exact ⟨hSetEq, hImgEq, hCardTet⟩

  have hFlagSetInj : ∀ {F G}, F ∈ arrFlags planes R_box chambers →
      G ∈ arrFlags planes R_box chambers →
      ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)) =
        {G.1, G.2.1, G.2.2.1, G.2.2.2} → F = G := by
    intro F G hF hG hSetEq
    obtain ⟨_, _, _, _, hF0, hF1, hF2, hF3, _, _, _⟩ := (hFlagMem F).mp hF
    obtain ⟨_, _, _, _, hG0, hG1, hG2, hG3, _, _, _⟩ := (hFlagMem G).mp hG
    have hMem : ∀ σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _),
        σ = G.1 ∨ σ = G.2.1 ∨ σ = G.2.2.1 ∨ σ = G.2.2.2 := by
      intro σ hσ
      rw [hSetEq] at hσ
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hσ
    have hEq0 : F.1 = G.1 := by
      rcases hMem F.1 (by simp) with h | h | h | h
      · exact h
      all_goals { exfalso; have := congrArg (arrRank planes) h; omega }
    have hEq1 : F.2.1 = G.2.1 := by
      rcases hMem F.2.1 (by simp) with h | h | h | h
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exact h
      all_goals { exfalso; have := congrArg (arrRank planes) h; omega }
    have hEq2 : F.2.2.1 = G.2.2.1 := by
      rcases hMem F.2.2.1 (by simp) with h | h | h | h
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exact h
      · exfalso; have := congrArg (arrRank planes) h; omega
    have hEq3 : F.2.2.2 = G.2.2.2 := by
      rcases hMem F.2.2.2 (by simp) with h | h | h | h
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exact h
    exact Prod.ext hEq0 (Prod.ext hEq1 (Prod.ext hEq2 hEq3))

  have hC5 : K.tets ≠ [] := by
    rcases hCh_ne with ⟨τ₃, hτ₃_ch⟩
    have hτ₃_act : τ₃ ∈ V_act :=
      (hC1 τ₃).mpr ⟨(hCh_rk3 τ₃ hτ₃_ch).1, τ₃, hτ₃_ch, hLe_refl τ₃⟩
    rcases Finset.mem_biUnion.mp hτ₃_act with ⟨F₀, hF₀, _⟩
    rw [hKTets]
    intro hNil
    have hNil' : (arrFlags planes R_box chambers).attach.toList = [] :=
      List.map_eq_nil_iff.mp hNil
    have hMem : (⟨F₀, hF₀⟩ : {F // F ∈ arrFlags planes R_box chambers}) ∈
        (arrFlags planes R_box chambers).attach.toList :=
      Finset.mem_toList.mpr (Finset.mem_attach _ ⟨F₀, hF₀⟩)
    rw [hNil'] at hMem
    exact List.not_mem_nil hMem

  have hC6 : (K.tets.map tetFinset).Nodup := by
    rw [hKTets, List.map_map]
    refine List.Nodup.map ?_ (Finset.nodup_toList _)
    intro x y hEq
    have hImgEq : (tetFinset (mkTet x)).image Φ = (tetFinset (mkTet y)).image Φ :=
      congrArg (fun s => s.image Φ) hEq
    rw [(hMkTetFinset x).2.1, (hMkTetFinset y).2.1] at hImgEq
    exact Subtype.ext (hFlagSetInj x.2 y.2 hImgEq)

  have hC7 : ∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ tetFinset t := by
    intro v
    rcases Finset.mem_biUnion.mp (hC4 v).1 with ⟨F, hF, hmem⟩
    refine ⟨mkTet ⟨F, hF⟩, ?_, ?_⟩
    · rw [hKTets]
      exact List.mem_map.mpr ⟨⟨F, hF⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨F, hF⟩), rfl⟩
    · rw [← (hMkTetFinset ⟨F, hF⟩).2.1] at hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, huEq⟩
      rwa [← hC2 huEq]

  have hC12 : ∀ f : Finset (Fin K.n), f ∈ K.oldBdry ↔ K.isBdryFace f := by
    intro f
    rw [hKOldBdry, Finset.mem_toList, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact @decide_eq_true_iff (K.isBdryFace f) (Classical.propDecidable _)

  have hC11 : K.newBdryCarrier = ∅ := by
    ext w
    simp only [CombMan3.newBdryCarrier, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, hf_bdry, hf_not_old, _⟩
    exact hf_not_old ((hC12 f).mpr hf_bdry)

  have hC13 : ∀ s : Finset (Fin K.n),
      s ∈ K.tets.map tetFinset ↔
        (s.card = 4 ∧ ∃ F ∈ arrFlags planes R_box chambers,
          s.image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2}) := by
    intro s
    constructor
    · intro hs
      rw [hKTets, List.map_map, List.mem_map] at hs
      rcases hs with ⟨⟨F, hF⟩, _, rfl⟩
      exact ⟨(hMkTetFinset ⟨F, hF⟩).2.2, F, hF, (hMkTetFinset ⟨F, hF⟩).2.1⟩
    · rintro ⟨_, F, hF, hImg⟩
      have hImgEq : s.image Φ = (tetFinset (mkTet ⟨F, hF⟩)).image Φ :=
        hImg.trans (hMkTetFinset ⟨F, hF⟩).2.1.symm
      have hsEq : s = tetFinset (mkTet ⟨F, hF⟩) := Finset.image_injective hC2 hImgEq
      rw [hsEq, hKTets, List.map_map]
      exact List.mem_map.mpr ⟨⟨F, hF⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨F, hF⟩), rfl⟩

  
  have hDetNeZero : ∀ u₁ u₂ u₃ : R3,
      (∀ a₁ a₂ a₃ : ℝ, a₁ • u₁ + a₂ • u₂ + a₃ • u₃ = 0 → a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) →
      det3Vec u₁ u₂ u₃ ≠ 0 := by
    intro u₁ u₂ u₃ hLin hdet
    have hCombZero : ∀ a₁ a₂ a₃ : ℝ,
        (∀ k : Fin 3, a₁ * u₁ k + a₂ * u₂ k + a₃ * u₃ k = 0) →
        a₁ • u₁ + a₂ • u₂ + a₃ • u₃ = 0 := by
      intro a₁ a₂ a₃ hk
      rw [PiLp.ext_iff]
      intro k
      simpa using hk k
    by_cases hu₁ : u₁ = 0
    · have h10 := hLin 1 0 0 (by simp [hu₁])
      linarith [h10.1]
    · have hu₁_coord : u₁ 0 ≠ 0 ∨ u₁ 1 ≠ 0 ∨ u₁ 2 ≠ 0 := by
        by_contra hAll
        simp only [not_or, Classical.not_not] at hAll
        apply hu₁
        rw [PiLp.ext_iff]
        intro k
        fin_cases k
        · exact hAll.1
        · exact hAll.2.1
        · exact hAll.2.2
      let m01 : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
      let m12 : ℝ := u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1
      let m20 : ℝ := u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2
      by_cases hm01 : m01 ≠ 0
      · have hc := hLin (u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0) (-(u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0)) m01
          (hCombZero _ _ _ fun k => by
            fin_cases k
            · dsimp [m01]; ring
            · dsimp [m01]; ring
            · unfold det3Vec at hdet; dsimp [m01]; linarith)
        exact hm01 hc.2.2
      · have hm01_z : m01 = 0 := Classical.not_not.mp hm01
        by_cases hm12 : m12 ≠ 0
        · have hc := hLin (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) (-(u₁ 1 * u₃ 2 - u₁ 2 * u₃ 1)) m12
            (hCombZero _ _ _ fun k => by
              fin_cases k
              · unfold det3Vec at hdet; dsimp [m12]; linarith
              · dsimp [m12]; ring
              · dsimp [m12]; ring)
          exact hm12 hc.2.2
        · have hm12_z : m12 = 0 := Classical.not_not.mp hm12
          by_cases hm20 : m20 ≠ 0
          · have hc := hLin (u₂ 2 * u₃ 0 - u₂ 0 * u₃ 2) (-(u₁ 2 * u₃ 0 - u₁ 0 * u₃ 2)) m20
              (hCombZero _ _ _ fun k => by
                fin_cases k
                · dsimp [m20]; ring
                · unfold det3Vec at hdet; dsimp [m20]; linarith
                · dsimp [m20]; ring)
            exact hm20 hc.2.2
          · have hm20_z : m20 = 0 := Classical.not_not.mp hm20
            rcases hu₁_coord with hc0 | hc1 | hc2
            · have hc := hLin (-(u₂ 0)) (u₁ 0) 0
                (hCombZero _ _ _ fun k => by
                  fin_cases k
                  · dsimp; ring
                  · dsimp [m01] at hm01_z ⊢; linear_combination hm01_z
                  · dsimp [m20] at hm20_z ⊢; linear_combination -hm20_z)
              exact hc0 hc.2.1
            · have hc := hLin (-(u₂ 1)) (u₁ 1) 0
                (hCombZero _ _ _ fun k => by
                  fin_cases k
                  · dsimp [m01] at hm01_z ⊢; linear_combination -hm01_z
                  · dsimp; ring
                  · dsimp [m12] at hm12_z ⊢; linear_combination hm12_z)
              exact hc1 hc.2.1
            · have hc := hLin (-(u₂ 2)) (u₁ 2) 0
                (hCombZero _ _ _ fun k => by
                  fin_cases k
                  · dsimp [m20] at hm20_z ⊢; linear_combination hm20_z
                  · dsimp [m12] at hm12_z ⊢; linear_combination -hm12_z
                  · dsimp; ring)
              exact hc2 hc.2.1

  have hPtSignEqOne : ∀ (p : R3) (i : Fin planes.length),
      arrPtSign planes p i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 p = (planes[i.val]'i.isLt).2 := by
    intro p i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · constructor
      · intro h; exfalso; revert h; decide
      · intro h; linarith
    · exact ⟨fun _ => heq, fun _ => rfl⟩
    · constructor
      · intro h; exfalso; revert h; decide
      · intro h; exact absurd h heq

  have hExistsSepPlane : ∀ {σ τ : ArrSign planes.length},
      arrSignLe σ τ → σ ≠ τ → ∃ i : Fin planes.length, σ i = 1 ∧ τ i ≠ 1 := by
    intro σ τ hLe hNe
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hNe
    rcases hLe i with hEq | hOne
    · exact absurd hEq hi
    · exact ⟨i, hOne, fun hτ1 => hi (hOne.trans hτ1.symm)⟩

  have hC8 : ∀ t ∈ K.tets,
      0 < det3Vec (K.pos t.2.1 - K.pos t.1)
        (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) := by
    intro t ht
    rw [hKTets, List.mem_map] at ht
    rcases ht with ⟨⟨F, hF⟩, _, rfl⟩
    obtain ⟨h0r, h1r, h2r, h3ch, hrk0, hrk1, hrk2, hrk3, h01, h12, h23⟩ := (hFlagMem F).mp hF
    have h3r : F.2.2.2 ∈ arrRealizable planes R_box := (hCh_rk3 F.2.2.2 h3ch).1
    let p₀ := arrBary planes R_box F.1
    let p₁ := arrBary planes R_box F.2.1
    let p₂ := arrBary planes R_box F.2.2.1
    let p₃ := arrBary planes R_box F.2.2.2
    have hp₀ : arrPtSign planes p₀ = F.1 := (hBary_int F.1 h0r).2.2.1.2
    have hp₁ : arrPtSign planes p₁ = F.2.1 := (hBary_int F.2.1 h1r).2.2.1.2
    have hp₂ : arrPtSign planes p₂ = F.2.2.1 := (hBary_int F.2.2.1 h2r).2.2.1.2
    have hp₃ : arrPtSign planes p₃ = F.2.2.2 := (hBary_int F.2.2.2 h3r).2.2.1.2
    let u₁ := p₁ - p₀
    let u₂ := p₂ - p₀
    let u₃ := p₃ - p₀
    obtain ⟨i₂, hi₂_2, hi₂_3⟩ := hExistsSepPlane h23
      (fun h => by have := congrArg (arrRank planes) h; omega)
    have hi₂_1 : F.2.1 i₂ = 1 := by rcases h12 i₂ with h | h <;> omega
    have hi₂_0 : F.1 i₂ = 1 := by rcases h01 i₂ with h | h <;> omega
    obtain ⟨i₁, hi₁_1, hi₁_2⟩ := hExistsSepPlane h12
      (fun h => by have := congrArg (arrRank planes) h; omega)
    have hi₁_0 : F.1 i₁ = 1 := by rcases h01 i₁ with h | h <;> omega
    obtain ⟨i₀, hi₀_0, hi₀_1⟩ := hExistsSepPlane h01
      (fun h => by have := congrArg (arrRank planes) h; omega)
    have hLin : ∀ a₁ a₂ a₃ : ℝ, a₁ • u₁ + a₂ • u₂ + a₃ • u₃ = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
      intro a₁ a₂ a₃ hComb
      have hPair : ∀ i : Fin planes.length,
          a₁ * inner ℝ (planes[i.val]'i.isLt).1 u₁ +
          a₂ * inner ℝ (planes[i.val]'i.isLt).1 u₂ +
          a₃ * inner ℝ (planes[i.val]'i.isLt).1 u₃ = 0 := by
        intro i
        have h0 := congrArg (inner ℝ (planes[i.val]'i.isLt).1) hComb
        simpa only [inner_add_right, inner_smul_right, inner_zero_right] using h0
      have hu₁_i₂ : inner ℝ (planes[i₂.val]'i₂.isLt).1 u₁ = 0 := by
        rw [inner_sub_right,
          (hPtSignEqOne p₁ i₂).mp (hp₁ ▸ hi₂_1),
          (hPtSignEqOne p₀ i₂).mp (hp₀ ▸ hi₂_0), sub_self]
      have hu₂_i₂ : inner ℝ (planes[i₂.val]'i₂.isLt).1 u₂ = 0 := by
        rw [inner_sub_right,
          (hPtSignEqOne p₂ i₂).mp (hp₂ ▸ hi₂_2),
          (hPtSignEqOne p₀ i₂).mp (hp₀ ▸ hi₂_0), sub_self]
      have hu₃_i₂ : inner ℝ (planes[i₂.val]'i₂.isLt).1 u₃ ≠ 0 := by
        rw [inner_sub_right, (hPtSignEqOne p₀ i₂).mp (hp₀ ▸ hi₂_0), sub_ne_zero]
        exact fun hEq => hi₂_3 (hp₃ ▸ (hPtSignEqOne p₃ i₂).mpr hEq)
      have ha₃ : a₃ = 0 := by
        have eq₂ := hPair i₂
        rw [hu₁_i₂, hu₂_i₂, mul_zero, mul_zero, zero_add, zero_add] at eq₂
        exact (mul_eq_zero.mp eq₂).resolve_right hu₃_i₂
      have hu₁_i₁ : inner ℝ (planes[i₁.val]'i₁.isLt).1 u₁ = 0 := by
        rw [inner_sub_right,
          (hPtSignEqOne p₁ i₁).mp (hp₁ ▸ hi₁_1),
          (hPtSignEqOne p₀ i₁).mp (hp₀ ▸ hi₁_0), sub_self]
      have hu₂_i₁ : inner ℝ (planes[i₁.val]'i₁.isLt).1 u₂ ≠ 0 := by
        rw [inner_sub_right, (hPtSignEqOne p₀ i₁).mp (hp₀ ▸ hi₁_0), sub_ne_zero]
        exact fun hEq => hi₁_2 (hp₂ ▸ (hPtSignEqOne p₂ i₁).mpr hEq)
      have ha₂ : a₂ = 0 := by
        have eq₁ := hPair i₁
        rw [hu₁_i₁, ha₃, mul_zero, zero_mul, zero_add, add_zero] at eq₁
        exact (mul_eq_zero.mp eq₁).resolve_right hu₂_i₁
      have hu₁_i₀ : inner ℝ (planes[i₀.val]'i₀.isLt).1 u₁ ≠ 0 := by
        rw [inner_sub_right, (hPtSignEqOne p₀ i₀).mp (hp₀ ▸ hi₀_0), sub_ne_zero]
        exact fun hEq => hi₀_1 (hp₁ ▸ (hPtSignEqOne p₁ i₀).mpr hEq)
      have ha₁ : a₁ = 0 := by
        have eq₀ := hPair i₀
        rw [ha₂, ha₃, zero_mul, zero_mul, add_zero, add_zero] at eq₀
        exact (mul_eq_zero.mp eq₀).resolve_right hu₁_i₀
      exact ⟨ha₁, ha₂, ha₃⟩
    have hDetNe : det3Vec u₁ u₂ u₃ ≠ 0 := hDetNeZero u₁ u₂ u₃ hLin
    have h0 : F.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h1 : F.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h2 : F.2.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h3 : F.2.2.2 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have hPos0 : posV (eV ⟨F.1, h0⟩) = p₀ := by
      change arrBary planes R_box (Φ (eV ⟨F.1, h0⟩)) = p₀
      rw [hΦ_eV F.1 h0]
    have hPos1 : posV (eV ⟨F.2.1, h1⟩) = p₁ := by
      change arrBary planes R_box (Φ (eV ⟨F.2.1, h1⟩)) = p₁
      rw [hΦ_eV F.2.1 h1]
    have hPos2 : posV (eV ⟨F.2.2.1, h2⟩) = p₂ := by
      change arrBary planes R_box (Φ (eV ⟨F.2.2.1, h2⟩)) = p₂
      rw [hΦ_eV F.2.2.1 h2]
    have hPos3 : posV (eV ⟨F.2.2.2, h3⟩) = p₃ := by
      change arrBary planes R_box (Φ (eV ⟨F.2.2.2, h3⟩)) = p₃
      rw [hΦ_eV F.2.2.2 h3]
    change 0 < det3Vec (posV (mkTet ⟨F, hF⟩).2.1 - posV (mkTet ⟨F, hF⟩).1)
      (posV (mkTet ⟨F, hF⟩).2.2.1 - posV (mkTet ⟨F, hF⟩).1)
      (posV (mkTet ⟨F, hF⟩).2.2.2 - posV (mkTet ⟨F, hF⟩).1)
    dsimp only [mkTet]
    split_ifs with hDec
    · exact @of_decide_eq_true _ (Classical.propDecidable _) hDec
    · have hNotPos : ¬ (0 < det3Vec u₁ u₂ u₃) := by
        dsimp only [u₁, u₂, u₃]
        rw [← hPos0, ← hPos1, ← hPos2, ← hPos3]
        exact @of_decide_eq_false _ (Classical.propDecidable _)
          (Bool.eq_false_iff.mpr hDec)
      dsimp only
      rw [hPos0, hPos1, hPos2, hPos3]
      have hSwap : det3Vec u₂ u₁ u₃ = -det3Vec u₁ u₂ u₃ := by unfold det3Vec; ring
      have hNeg : det3Vec u₁ u₂ u₃ < 0 := lt_of_le_of_ne (not_lt.mp hNotPos) hDetNe
      linarith

  
  have hC9 : Set.InjOn K.geomMap K.carrier := by
    let supp : (Fin K.n → ℝ) → Finset (Fin K.n) := fun w =>
      @Finset.filter _ (fun u : Fin K.n => 0 < w u) (Classical.decPred _) Finset.univ
    have hMemSupp : ∀ (w : Fin K.n → ℝ) (u : Fin K.n), u ∈ supp w ↔ 0 < w u := by
      intro w u
      exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u).trans
        (and_iff_right (Finset.mem_univ u))
    let IsChain : Finset (Fin K.n) → Prop := fun s =>
      ∀ u ∈ s, ∀ v ∈ s, arrSignLe (Φ u) (Φ v) ∨ arrSignLe (Φ v) (Φ u)

    have hTopSign : ∀ (w : Fin K.n → ℝ) (u_max : Fin K.n),
        (∀ u, 0 ≤ w u) →
        (∑ u : Fin K.n, w u = 1) →
        u_max ∈ supp w →
        (∀ u ∈ supp w, arrSignLe (Φ u) (Φ u_max)) →
        arrPtSign planes (K.geomMap w) = Φ u_max := by
      intro w u_max hw_nonneg hw_sum1 hu_max hLe_max
      let τ_top := Φ u_max
      have hτ_real : τ_top ∈ arrRealizable planes R_box := hVertReal u_max
      have hZeroOut : ∀ u : Fin K.n, u ∉ supp w → w u = 0 := by
        intro u hnot
        have hle : w u ≤ 0 := not_lt.mp (fun hpos => hnot ((hMemSupp w u).mpr hpos))
        linarith [hw_nonneg u]
      have hSumSupp : ∑ u ∈ supp w, w u = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ (supp w)) (fun u _ hu => hZeroOut u hu)]
        exact hw_sum1
      have hGeomSupp : K.geomMap w = ∑ u ∈ supp w, w u • K.pos u := by
        dsimp only [CombMan3.geomMap]
        symm
        exact Finset.sum_subset (Finset.subset_univ (supp w))
          (fun u _ hu => by rw [hZeroOut u hu, zero_smul])
      have hPosInTop : ∀ u ∈ supp w, K.pos u ∈ arrClosedFace planes R_box τ_top := by
        intro u hu
        have hRel_u : K.pos u ∈ arrRelInt planes R_box (Φ u) := by
          rw [(hC4 u).2]
          exact (hBary_int (Φ u) (hVertReal u)).2.2.1
        rw [hClosed_iff τ_top hτ_real (K.pos u) hRel_u.1, hRel_u.2]
        exact hLe_max u hu
      have hx_closed : K.geomMap w ∈ arrClosedFace planes R_box τ_top := by
        rw [hGeomSupp]
        exact (hGeom τ_top hτ_real).2.2.1.sum_mem
          (fun u _ => hw_nonneg u) hSumSupp hPosInTop
      have hx_le : arrSignLe (arrPtSign planes (K.geomMap w)) τ_top :=
        (hClosed_iff τ_top hτ_real (K.geomMap w) hx_closed.1).mp hx_closed
      have hRel_max : K.pos u_max ∈ arrRelInt planes R_box τ_top := by
        rw [(hC4 u_max).2]
        exact (hBary_int τ_top hτ_real).2.2.1
      have hu_max_pos : 0 < w u_max := (hMemSupp w u_max).mp hu_max
      funext i
      let pl := planes[i.val]'i.isLt
      have hInnerX : inner ℝ pl.1 (K.geomMap w) =
          w u_max * inner ℝ pl.1 (K.pos u_max) +
            ∑ u ∈ (supp w).erase u_max, w u * inner ℝ pl.1 (K.pos u) := by
        rw [hGeomSupp, inner_sum]
        simp_rw [inner_smul_right]
        exact (Finset.add_sum_erase (supp w)
          (fun u => w u * inner ℝ pl.1 (K.pos u)) hu_max).symm
      have hConstP : pl.2 =
          w u_max * pl.2 + ∑ u ∈ (supp w).erase u_max, w u * pl.2 := by
        calc pl.2 = 1 * pl.2 := (one_mul _).symm
          _ = (∑ u ∈ supp w, w u) * pl.2 := by rw [hSumSupp]
          _ = ∑ u ∈ supp w, w u * pl.2 := Finset.sum_mul (supp w) w pl.2
          _ = w u_max * pl.2 + ∑ u ∈ (supp w).erase u_max, w u * pl.2 :=
              (Finset.add_sum_erase (supp w) (fun u => w u * pl.2) hu_max).symm
      have hFin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 :=
        fun a => by fin_cases a <;> simp
      rcases hFin3 (τ_top i) with h0 | h1 | h2
      · have hMaxSign : arrPtSign planes (K.pos u_max) i = 0 := by
          rw [hRel_max.2, h0]
        have hMaxLt : inner ℝ pl.1 (K.pos u_max) < pl.2 := by
          unfold arrPtSign at hMaxSign
          dsimp only at hMaxSign
          split_ifs at hMaxSign with hlt heq
          · exact hlt
          · exfalso; revert hMaxSign; decide
          · exfalso; revert hMaxSign; decide
        have hRestLe : ∑ u ∈ (supp w).erase u_max, w u * inner ℝ pl.1 (K.pos u) ≤
            ∑ u ∈ (supp w).erase u_max, w u * pl.2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu_in : u ∈ supp w := Finset.mem_of_mem_erase hu
          have hFace_u := (hPosInTop u hu_in).2 i
          have hle_u : inner ℝ pl.1 (K.pos u) ≤ pl.2 :=
            hFace_u.1 (by rw [h0]; decide)
          exact mul_le_mul_of_nonneg_left hle_u (hw_nonneg u)
        have hStrictLt : inner ℝ pl.1 (K.geomMap w) < pl.2 := by
          rw [hInnerX, hConstP]
          exact add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hMaxLt hu_max_pos) hRestLe
        change arrPtSign planes (K.geomMap w) i = τ_top i
        rw [h0]
        unfold arrPtSign
        dsimp only [pl] at hStrictLt ⊢
        simp only [hStrictLt, ↓reduceIte]
      · rcases hx_le i with hEq | hOne
        · exact hEq
        · exact hOne.trans h1.symm
      · have hMaxSign : arrPtSign planes (K.pos u_max) i = 2 := by
          rw [hRel_max.2, h2]
        have hMaxGt : pl.2 < inner ℝ pl.1 (K.pos u_max) := by
          unfold arrPtSign at hMaxSign
          dsimp only at hMaxSign
          split_ifs at hMaxSign with hlt heq
          · exfalso; revert hMaxSign; decide
          · exfalso; revert hMaxSign; decide
          · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hRestGe : ∑ u ∈ (supp w).erase u_max, w u * pl.2 ≤
            ∑ u ∈ (supp w).erase u_max, w u * inner ℝ pl.1 (K.pos u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu_in : u ∈ supp w := Finset.mem_of_mem_erase hu
          have hFace_u := (hPosInTop u hu_in).2 i
          have hge_u : pl.2 ≤ inner ℝ pl.1 (K.pos u) :=
            hFace_u.2 (by rw [h2]; decide)
          exact mul_le_mul_of_nonneg_left hge_u (hw_nonneg u)
        have hStrictGt : pl.2 < inner ℝ pl.1 (K.geomMap w) := by
          rw [hInnerX, hConstP]
          exact add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hMaxGt hu_max_pos) hRestGe
        change arrPtSign planes (K.geomMap w) i = τ_top i
        rw [h2]
        unfold arrPtSign
        have hNotLt : ¬ inner ℝ (planes[i.val]'i.isLt).1 (K.geomMap w) <
            (planes[i.val]'i.isLt).2 := not_lt.mpr (le_of_lt hStrictGt)
        have hNeEq : inner ℝ (planes[i.val]'i.isLt).1 (K.geomMap w) ≠
            (planes[i.val]'i.isLt).2 := ne_of_gt hStrictGt
        dsimp only
        simp only [hNotLt, hNeEq, ↓reduceIte]

    have hPeel : ∀ m : ℕ, ∀ w₁ w₂ : Fin K.n → ℝ,
        (supp w₁).card + (supp w₂).card = m →
        (∀ u, 0 ≤ w₁ u) →
        (∀ u, 0 ≤ w₂ u) →
        (∑ u : Fin K.n, w₁ u = ∑ u : Fin K.n, w₂ u) →
        IsChain (supp w₁) →
        IsChain (supp w₂) →
        K.geomMap w₁ = K.geomMap w₂ →
        w₁ = w₂ := by
      intro m
      refine Nat.strongRecOn m ?_
      intro m ih w₁ w₂ hm hw₁_nn hw₂_nn hSumEq hCh₁ hCh₂ hGeomEq
      by_cases hne₁ : (supp w₁).Nonempty
      · rcases hne₁ with ⟨a₁, ha₁⟩
        have ha₁_pos : 0 < w₁ a₁ := (hMemSupp w₁ a₁).mp ha₁
        let S : ℝ := ∑ u : Fin K.n, w₁ u
        have hS_ge : w₁ a₁ ≤ S :=
          Finset.single_le_sum (fun u _ => hw₁_nn u) (Finset.mem_univ a₁)
        have hS_pos : 0 < S := lt_of_lt_of_le ha₁_pos hS_ge
        have hS_ne : S ≠ 0 := ne_of_gt hS_pos
        have hne₂ : (supp w₂).Nonempty := by
          by_contra hEmpty₂
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty₂
          have hw₂_zero : ∀ u : Fin K.n, w₂ u = 0 := by
            intro u
            have hnot : ¬ (0 < w₂ u) := by
              rw [← hMemSupp w₂ u, hEmpty₂]
              exact Finset.notMem_empty u
            linarith [hw₂_nn u]
          have hSum₂_zero : ∑ u : Fin K.n, w₂ u = 0 :=
            Finset.sum_eq_zero fun u _ => hw₂_zero u
          linarith [hSumEq]
        let w₁_til : Fin K.n → ℝ := fun u => S⁻¹ * w₁ u
        let w₂_til : Fin K.n → ℝ := fun u => S⁻¹ * w₂ u
        have hSinv_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
        have hSupp₁_til : supp w₁_til = supp w₁ := by
          ext u
          rw [hMemSupp, hMemSupp]
          exact mul_pos_iff_of_pos_left hSinv_pos
        have hSupp₂_til : supp w₂_til = supp w₂ := by
          ext u
          rw [hMemSupp, hMemSupp]
          exact mul_pos_iff_of_pos_left hSinv_pos
        have hSum₁_til : ∑ u : Fin K.n, w₁_til u = 1 := by
          dsimp only [w₁_til]
          rw [← Finset.mul_sum, inv_mul_cancel₀ hS_ne]
        have hSum₂_til : ∑ u : Fin K.n, w₂_til u = 1 := by
          dsimp only [w₂_til]
          rw [← Finset.mul_sum, ← hSumEq, inv_mul_cancel₀ hS_ne]
        have hGeom_til : K.geomMap w₁_til = K.geomMap w₂_til := by
          have hScale : ∀ w : Fin K.n → ℝ,
              K.geomMap (fun u => S⁻¹ * w u) = S⁻¹ • K.geomMap w := by
            intro w
            dsimp only [CombMan3.geomMap]
            simp_rw [mul_smul]
            rw [← Finset.smul_sum]
          rw [hScale w₁, hScale w₂, hGeomEq]
        obtain ⟨u₁, hu₁_in, hu₁_max⟩ :=
          Finset.exists_max_image (supp w₁) (fun u => arrRank planes (Φ u)) ⟨a₁, ha₁⟩
        obtain ⟨u₂, hu₂_in, hu₂_max⟩ :=
          Finset.exists_max_image (supp w₂) (fun u => arrRank planes (Φ u)) hne₂
        have hu₁_top : ∀ u ∈ supp w₁, arrSignLe (Φ u) (Φ u₁) := by
          intro u hu
          rcases hCh₁ u hu u₁ hu₁_in with hle | hge
          · exact hle
          · by_cases hEqΦ : Φ u₁ = Φ u
            · rw [hEqΦ]; exact hLe_refl _
            · exfalso
              have hlt := hRank_lt (Φ u₁) (hVertReal u₁) (Φ u) (hVertReal u) ⟨hge, hEqΦ⟩
              have hle_rk := hu₁_max u hu
              omega
        have hu₂_top : ∀ u ∈ supp w₂, arrSignLe (Φ u) (Φ u₂) := by
          intro u hu
          rcases hCh₂ u hu u₂ hu₂_in with hle | hge
          · exact hle
          · by_cases hEqΦ : Φ u₂ = Φ u
            · rw [hEqΦ]; exact hLe_refl _
            · exfalso
              have hlt := hRank_lt (Φ u₂) (hVertReal u₂) (Φ u) (hVertReal u) ⟨hge, hEqΦ⟩
              have hle_rk := hu₂_max u hu
              omega
        have hSign₁ := hTopSign w₁_til u₁
          (fun u => mul_nonneg (le_of_lt hSinv_pos) (hw₁_nn u))
          hSum₁_til (hSupp₁_til ▸ hu₁_in) (hSupp₁_til ▸ hu₁_top)
        have hSign₂ := hTopSign w₂_til u₂
          (fun u => mul_nonneg (le_of_lt hSinv_pos) (hw₂_nn u))
          hSum₂_til (hSupp₂_til ▸ hu₂_in) (hSupp₂_til ▸ hu₂_top)
        have hu_eq : u₁ = u₂ := hC2 (hSign₁.symm.trans ((congrArg (arrPtSign planes) hGeom_til).trans hSign₂))
        subst hu_eq
        have hw₁_pos : 0 < w₁ u₁ := (hMemSupp w₁ u₁).mp hu₁_in
        have hw₂_pos : 0 < w₂ u₁ := (hMemSupp w₂ u₁).mp hu₂_in
        let c : ℝ := min (w₁ u₁) (w₂ u₁)
        have hc_pos : 0 < c := lt_min hw₁_pos hw₂_pos
        have hc_le₁ : c ≤ w₁ u₁ := min_le_left _ _
        have hc_le₂ : c ≤ w₂ u₁ := min_le_right _ _
        let w₁' : Fin K.n → ℝ := fun u => w₁ u - if u = u₁ then c else 0
        let w₂' : Fin K.n → ℝ := fun u => w₂ u - if u = u₁ then c else 0
        have hw₁'_nn : ∀ u, 0 ≤ w₁' u := by
          intro u; dsimp only [w₁']; split_ifs with h
          · subst h; linarith
          · linarith [hw₁_nn u]
        have hw₂'_nn : ∀ u, 0 ≤ w₂' u := by
          intro u; dsimp only [w₂']; split_ifs with h
          · subst h; linarith
          · linarith [hw₂_nn u]
        have hSub₁ : supp w₁' ⊆ supp w₁ := by
          intro u hu
          rw [hMemSupp] at hu ⊢
          dsimp only [w₁'] at hu
          split_ifs at hu <;> linarith
        have hSub₂ : supp w₂' ⊆ supp w₂ := by
          intro u hu
          rw [hMemSupp] at hu ⊢
          dsimp only [w₂'] at hu
          split_ifs at hu <;> linarith
        have hCardLt : (supp w₁').card + (supp w₂').card < m := by
          rcases le_total (w₁ u₁) (w₂ u₁) with hle | hge
          · have hc_eq : c = w₁ u₁ := min_eq_left hle
            have hNotMem : u₁ ∉ supp w₁' := by
              rw [hMemSupp]; dsimp only [w₁']; simp [hc_eq]
            have hSSub : supp w₁' ⊂ supp w₁ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hSub₁, fun hEq => hNotMem (hEq ▸ hu₁_in)⟩
            have hlt1 := Finset.card_lt_card hSSub
            have hle2 := Finset.card_le_card hSub₂
            omega
          · have hc_eq : c = w₂ u₁ := min_eq_right hge
            have hNotMem : u₁ ∉ supp w₂' := by
              rw [hMemSupp]; dsimp only [w₂']; simp [hc_eq]
            have hSSub : supp w₂' ⊂ supp w₂ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hSub₂, fun hEq => hNotMem (hEq ▸ hu₂_in)⟩
            have hle1 := Finset.card_le_card hSub₁
            have hlt2 := Finset.card_lt_card hSSub
            omega
        have hSumEq' : ∑ u : Fin K.n, w₁' u = ∑ u : Fin K.n, w₂' u := by
          dsimp only [w₁', w₂']
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hSumEq]
        have hGeomEq' : K.geomMap w₁' = K.geomMap w₂' := by
          have hSubGeom : ∀ w : Fin K.n → ℝ,
              K.geomMap (fun u => w u - if u = u₁ then c else 0) =
                K.geomMap w - c • K.pos u₁ := by
            intro w
            dsimp only [CombMan3.geomMap]
            simp_rw [sub_smul]
            rw [Finset.sum_sub_distrib]
            simp
          rw [hSubGeom w₁, hSubGeom w₂, hGeomEq]
        have hEq' : w₁' = w₂' := ih _ hCardLt w₁' w₂' rfl
          hw₁'_nn hw₂'_nn hSumEq'
          (fun u hu v hv => hCh₁ u (hSub₁ hu) v (hSub₁ hv))
          (fun u hu v hv => hCh₂ u (hSub₂ hu) v (hSub₂ hv))
          hGeomEq'
        funext u
        have hu_eq' := congrFun hEq' u
        dsimp only [w₁', w₂'] at hu_eq'
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne₁
        have hw₁_zero : ∀ u : Fin K.n, w₁ u = 0 := by
          intro u
          have hnot : ¬ (0 < w₁ u) := by
            rw [← hMemSupp w₁ u, hne₁]
            exact Finset.notMem_empty u
          linarith [hw₁_nn u]
        have hSum₂_zero : ∑ u : Fin K.n, w₂ u = 0 := by
          rw [← hSumEq]
          exact Finset.sum_eq_zero fun u _ => hw₁_zero u
        have hw₂_zero : ∀ u : Fin K.n, w₂ u = 0 := by
          intro u
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hw₂_nn v)).mp
            hSum₂_zero u (Finset.mem_univ u)
        funext u
        rw [hw₁_zero u, hw₂_zero u]

    have hTetChain : ∀ t ∈ K.tets, IsChain (tetFinset t) := by
      intro t ht u hu v hv
      obtain ⟨_, F, hF, hImg⟩ := (hC13 (tetFinset t)).mp (List.mem_map.mpr ⟨t, ht, rfl⟩)
      obtain ⟨_, _, _, _, _, _, _, _, h01, h12, h23⟩ := (hFlagMem F).mp hF
      have h02 : arrSignLe F.1 F.2.2.1 := hLe_trans _ _ _ h01 h12
      have h03 : arrSignLe F.1 F.2.2.2 := hLe_trans _ _ _ h02 h23
      have h13 : arrSignLe F.2.1 F.2.2.2 := hLe_trans _ _ _ h12 h23
      have hu_in : Φ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) :=
        hImg ▸ Finset.mem_image_of_mem Φ hu
      have hv_in : Φ v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) :=
        hImg ▸ Finset.mem_image_of_mem Φ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
      rcases hu_in with huEq | huEq | huEq | huEq <;>
        rcases hv_in with hvEq | hvEq | hvEq | hvEq <;>
        rw [huEq, hvEq]
      · exact Or.inl (hLe_refl _)
      · exact Or.inl h01
      · exact Or.inl h02
      · exact Or.inl h03
      · exact Or.inr h01
      · exact Or.inl (hLe_refl _)
      · exact Or.inl h12
      · exact Or.inl h13
      · exact Or.inr h02
      · exact Or.inr h12
      · exact Or.inl (hLe_refl _)
      · exact Or.inl h23
      · exact Or.inr h03
      · exact Or.inr h13
      · exact Or.inr h23
      · exact Or.inl (hLe_refl _)

    rintro w₁ ⟨t₁, ht₁, hw₁⟩ w₂ ⟨t₂, ht₂, hw₂⟩ hGeomEq
    have hSub₁ : supp w₁ ⊆ tetFinset t₁ := by
      intro u hu
      by_contra hnot
      have hz := hw₁.2.2 u hnot
      have hpos := (hMemSupp w₁ u).mp hu
      linarith
    have hSub₂ : supp w₂ ⊆ tetFinset t₂ := by
      intro u hu
      by_contra hnot
      have hz := hw₂.2.2 u hnot
      have hpos := (hMemSupp w₂ u).mp hu
      linarith
    exact hPeel ((supp w₁).card + (supp w₂).card) w₁ w₂ rfl
      hw₁.1 hw₂.1 (hw₁.2.1.trans hw₂.2.1.symm)
      (fun u hu v hv => hTetChain t₁ ht₁ u (hSub₁ hu) v (hSub₁ hv))
      (fun u hu v hv => hTetChain t₂ ht₂ u (hSub₂ hu) v (hSub₂ hv))
      hGeomEq

  
  have hCubeNorm : ∀ z ∈ closedCube3 R_box, ‖z‖ ≤ 2 * R_box := by
    intro z hz
    have hsq : ∀ i : Fin 3, |z i| ^ 2 ≤ R_box ^ 2 := by
      intro i
      nlinarith [hz i, abs_nonneg (z i)]
    have hnsq : ‖z‖ ^ 2 = ∑ i : Fin 3, ‖z.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) z
    rw [Fin.sum_univ_three] at hnsq
    have h0' : ‖z.ofLp 0‖ ^ 2 = |z 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖z.ofLp 1‖ ^ 2 = |z 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖z.ofLp 2‖ ^ 2 = |z 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg z]

  have hRayStep : ∀ τ ∈ arrRealizable planes R_box,
      0 < arrRank planes τ →
      ∀ x ∈ arrClosedFace planes R_box τ,
        ∃ σ ∈ arrRealizable planes R_box,
          ∃ y ∈ arrClosedFace planes R_box σ,
            ∃ lam : ℝ,
              arrSignLt σ τ ∧
              arrRank planes σ + 1 = arrRank planes τ ∧
              0 ≤ lam ∧ lam ≤ 1 ∧
              x = (1 - lam) • arrBary planes R_box τ + lam • y := by
    intro τ hτ hRkPos x hx
    let b := arrBary planes R_box τ
    have hb_rel : b ∈ arrRelInt planes R_box τ := (hBary_int τ hτ).2.2.1
    have hb_closed : b ∈ arrClosedFace planes R_box τ := hBaryClosed τ hτ
    by_cases hxb : x = b
    · obtain ⟨σ, hσ, hLt, hRkEq⟩ := hCoatom τ hτ hRkPos
      refine ⟨σ, hσ, arrBary planes R_box σ, hBaryClosed σ hσ, 0,
        hLt, hRkEq, le_rfl, zero_le_one, ?_⟩
      simp [hxb, b]
    · let d := x - b
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hxb
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      have hd_dir : d ∈ arrDirSubmod planes τ := by
        intro i hi
        have hb_eq : inner ℝ (planes[i.val]'i.isLt).1 b = (planes[i.val]'i.isLt).2 :=
          (hPtSignEqOne b i).mp (hb_rel.2 ▸ hi)
        have hx_i := hx.2 i
        have hx_eq : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 :=
          le_antisymm (hx_i.1 (by rw [hi]; decide)) (hx_i.2 (by rw [hi]; decide))
        rw [inner_sub_right, hx_eq, hb_eq, sub_self]
      let I_plus : Set ℝ := {t : ℝ | 0 ≤ t ∧ b + t • d ∈ arrClosedFace planes R_box τ}
      have h1_mem : (1 : ℝ) ∈ I_plus := by
        refine ⟨zero_le_one, ?_⟩
        simpa only [one_smul, d, add_sub_cancel] using hx
      have hClosed_I : IsClosed I_plus := by
        have hEq : I_plus = {t : ℝ | 0 ≤ t} ∩
            ((fun t : ℝ => b + t • d) ⁻¹' arrClosedFace planes R_box τ) := rfl
        rw [hEq]
        exact (isClosed_le continuous_const continuous_id).inter
          ((hGeom τ hτ).2.1.isClosed.preimage
            (continuous_const.add (continuous_id.smul continuous_const)))
      have hComp_I : IsCompact I_plus := by
        refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 4 * R_box / ‖d‖))
          hClosed_I ?_
        rintro t ⟨ht0, hy_closed⟩
        have ht_norm : t * ‖d‖ = ‖t • d‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht0]
        have htd_eq : t • d = (b + t • d) - b := by abel
        have htd_le : ‖t • d‖ ≤ 4 * R_box := by
          rw [htd_eq]
          linarith [norm_sub_le (b + t • d) b, hCubeNorm _ hy_closed.1, hCubeNorm _ hb_rel.1]
        exact ⟨ht0, (le_div_iff₀ hd_pos).mpr (by linarith)⟩
      obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
        hComp_I.exists_isMaxOn ⟨1, h1_mem⟩ continuousOn_id
      have ht_max_le : ∀ t ∈ I_plus, t ≤ t_max := isMaxOn_iff.mp ht_max
      have ht_ge1 : 1 ≤ t_max := ht_max_le 1 h1_mem
      have ht_pos : 0 < t_max := by linarith
      let y_plus := b + t_max • d
      have hy_closed : y_plus ∈ arrClosedFace planes R_box τ := ht_max_mem.2
      have hy_not_rel : y_plus ∉ arrRelInt planes R_box τ := by
        intro hy_rel
        obtain ⟨ε, hε_pos, _, hDirOpen⟩ := hLocal τ hτ y_plus hy_rel
        let δ : ℝ := ε / (2 * ‖d‖)
        have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
        have hδd_dir : δ • d ∈ arrDirSubmod planes τ :=
          (arrDirSubmod planes τ).smul_mem δ hd_dir
        have hδd_norm : ‖δ • d‖ < ε := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hcalc : δ * ‖d‖ = ε / 2 := by
            dsimp only [δ]
            field_simp [ne_of_gt hd_pos]
          linarith
        have hNextRel : y_plus + δ • d ∈ arrRelInt planes R_box τ :=
          hDirOpen (δ • d) hδd_dir hδd_norm
        have hNextEq : y_plus + δ • d = b + (t_max + δ) • d := by
          dsimp only [y_plus]
          rw [add_smul, add_assoc]
        have hNextMem : t_max + δ ∈ I_plus :=
          ⟨by linarith, hNextEq ▸ hRelSubClosed τ hτ hNextRel⟩
        have hle := ht_max_le (t_max + δ) hNextMem
        linarith
      let μ := arrPtSign planes y_plus
      obtain ⟨hμ_real, hy_rel_μ⟩ := hCube_sign y_plus hy_closed.1
      have hy_closed_μ : y_plus ∈ arrClosedFace planes R_box μ :=
        hRelSubClosed μ hμ_real hy_rel_μ
      have hLe_μτ : arrSignLe μ τ :=
        (hClosed_iff τ hτ y_plus hy_closed.1).mp hy_closed
      have hNe_μτ : μ ≠ τ := fun hEq => hy_not_rel (hEq ▸ hy_rel_μ)
      have hLt_μτ : arrSignLt μ τ := ⟨hLe_μτ, hNe_μτ⟩
      have hRkLt : arrRank planes μ < arrRank planes τ :=
        hRank_lt μ hμ_real τ hτ hLt_μτ
      have hLam0 : 0 ≤ t_max⁻¹ := inv_nonneg.mpr (le_of_lt ht_pos)
      have hLam1 : t_max⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht_ge1
      have hx_comb : x = (1 - t_max⁻¹) • b + t_max⁻¹ • y_plus := by
        symm
        calc (1 - t_max⁻¹) • b + t_max⁻¹ • (b + t_max • (x - b))
            = (1 - t_max⁻¹) • b + (t_max⁻¹ • b + (t_max⁻¹ * t_max) • (x - b)) := by
                rw [smul_add, smul_smul]
          _ = ((1 - t_max⁻¹) + t_max⁻¹) • b + (1 : ℝ) • (x - b) := by
                rw [inv_mul_cancel₀ (ne_of_gt ht_pos), ← add_assoc, ← add_smul]
          _ = x := by
                rw [sub_add_cancel, one_smul, one_smul, add_sub_cancel]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hRkLt) with hStrict | hCoatomEq
      · obtain ⟨σ, hσ_real, hLe_μσ, hLt_στ, hRkEq⟩ :=
          hIntCoatom μ hμ_real τ hτ hLt_μτ hStrict
        have hy_closed_σ : y_plus ∈ arrClosedFace planes R_box σ :=
          (hSub_iff μ hμ_real σ hσ_real).mpr hLe_μσ hy_closed_μ
        exact ⟨σ, hσ_real, y_plus, hy_closed_σ, t_max⁻¹, hLt_στ, hRkEq, hLam0, hLam1, hx_comb⟩
      · exact ⟨μ, hμ_real, y_plus, hy_closed_μ, t_max⁻¹, hLt_μτ, hCoatomEq, hLam0, hLam1, hx_comb⟩

  have hSimplexInFace : ∀ (s : Finset (Fin K.n)) (τ : ArrSign planes.length),
      τ ∈ arrRealizable planes R_box →
      (∀ u ∈ s, arrSignLe (Φ u) τ) →
      ∀ w ∈ simplexCarrier K.n s, K.geomMap w ∈ arrClosedFace planes R_box τ := by
    intro s τ hτ hLe_s w hw
    have hSum_s : ∑ u ∈ s, w u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => hw.2.2 u hu)]
      exact hw.2.1
    have hGeom_s : K.geomMap w = ∑ u ∈ s, w u • K.pos u := by
      dsimp only [CombMan3.geomMap]
      symm
      exact Finset.sum_subset (Finset.subset_univ s)
        (fun u _ hu => by rw [hw.2.2 u hu, zero_smul])
    have hVertInFace : ∀ u ∈ s, K.pos u ∈ arrClosedFace planes R_box τ := by
      intro u hu
      have hRel_u : K.pos u ∈ arrRelInt planes R_box (Φ u) := by
        rw [(hC4 u).2]
        exact (hBary_int (Φ u) (hVertReal u)).2.2.1
      rw [hClosed_iff τ hτ (K.pos u) hRel_u.1, hRel_u.2]
      exact hLe_s u hu
    rw [hGeom_s]
    exact (hGeom τ hτ).2.2.1.sum_mem (fun u _ => hw.1 u) hSum_s hVertInFace

  have hC10 : K.geomMap '' K.carrier = (⋃ τ ∈ chambers, arrClosedFace planes R_box τ) := by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, ⟨t, ht, hw⟩, rfl⟩
      obtain ⟨_, F, hF, hImg⟩ := (hC13 (tetFinset t)).mp (List.mem_map.mpr ⟨t, ht, rfl⟩)
      obtain ⟨_, _, _, h3ch, _, _, _, _, h01, h12, h23⟩ := (hFlagMem F).mp hF
      have h3r : F.2.2.2 ∈ arrRealizable planes R_box := (hCh_rk3 F.2.2.2 h3ch).1
      refine ⟨F.2.2.2, h3ch, hSimplexInFace (tetFinset t) F.2.2.2 h3r ?_ w hw⟩
      intro u hu
      have hu_in : Φ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) :=
        hImg ▸ Finset.mem_image_of_mem Φ hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with hEq | hEq | hEq | hEq <;> rw [hEq]
      · exact hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)
      · exact hLe_trans _ _ _ h12 h23
      · exact h23
      · exact hLe_refl _
    · rintro ⟨τ₃, hτ₃_ch, hx₃⟩
      obtain ⟨hτ₃_real, hrk3⟩ := hCh_rk3 τ₃ hτ₃_ch
      obtain ⟨τ₂, hτ₂_real, x₂, hx₂, lam₃, hLt23, hrk2', hlam₃0, hlam₃1, hx₃_eq⟩ :=
        hRayStep τ₃ hτ₃_real (by omega) x hx₃
      have hrk2 : arrRank planes τ₂ = 2 := by omega
      obtain ⟨τ₁, hτ₁_real, x₁, hx₁, lam₂, hLt12, hrk1', hlam₂0, hlam₂1, hx₂_eq⟩ :=
        hRayStep τ₂ hτ₂_real (by omega) x₂ hx₂
      have hrk1 : arrRank planes τ₁ = 1 := by omega
      obtain ⟨τ₀, hτ₀_real, x₀, hx₀, lam₁, hLt01, hrk0', hlam₁0, hlam₁1, hx₁_eq⟩ :=
        hRayStep τ₁ hτ₁_real (by omega) x₁ hx₁
      have hrk0 : arrRank planes τ₀ = 0 := by omega
      have hx₀_eq : x₀ = arrBary planes R_box τ₀ := by
        rw [(hBary_rk0 τ₀ hτ₀_real hrk0).2] at hx₀
        exact hx₀
      let F := (τ₀, τ₁, τ₂, τ₃)
      have hF : F ∈ arrFlags planes R_box chambers :=
        (hFlagMem F).mpr ⟨hτ₀_real, hτ₁_real, hτ₂_real, hτ₃_ch,
          hrk0, hrk1, hrk2, hrk3, hLt01.1, hLt12.1, hLt23.1⟩
      have h0 : τ₀ ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp [F]⟩
      have h1 : τ₁ ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp [F]⟩
      have h2 : τ₂ ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp [F]⟩
      have h3 : τ₃ ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp [F]⟩
      let v₀ : Fin K.n := eV ⟨τ₀, h0⟩
      let v₁ : Fin K.n := eV ⟨τ₁, h1⟩
      let v₂ : Fin K.n := eV ⟨τ₂, h2⟩
      let v₃ : Fin K.n := eV ⟨τ₃, h3⟩
      let β₀ : ℝ := lam₃ * (lam₂ * lam₁)
      let β₁ : ℝ := lam₃ * (lam₂ * (1 - lam₁))
      let β₂ : ℝ := lam₃ * (1 - lam₂)
      let β₃ : ℝ := 1 - lam₃
      have hβ₀ : 0 ≤ β₀ := mul_nonneg hlam₃0 (mul_nonneg hlam₂0 hlam₁0)
      have hβ₁ : 0 ≤ β₁ := mul_nonneg hlam₃0 (mul_nonneg hlam₂0 (by linarith))
      have hβ₂ : 0 ≤ β₂ := mul_nonneg hlam₃0 (by linarith)
      have hβ₃ : 0 ≤ β₃ := by linarith
      let w : Fin K.n → ℝ := fun u =>
        (if u = v₀ then β₀ else 0) +
        (if u = v₁ then β₁ else 0) +
        (if u = v₂ then β₂ else 0) +
        (if u = v₃ then β₃ else 0)
      let t := mkTet ⟨F, hF⟩
      have ht_mem : t ∈ K.tets := by
        rw [hKTets]
        exact List.mem_map.mpr ⟨⟨F, hF⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨F, hF⟩), rfl⟩
      have ht_set : tetFinset t = {v₀, v₁, v₂, v₃} := (hMkTetFinset ⟨F, hF⟩).1
      have hw_simp : w ∈ simplexCarrier K.n (tetFinset t) := by
        refine ⟨?_, ?_, ?_⟩
        · intro u
          dsimp only [w]
          have h_a : 0 ≤ (if u = v₀ then β₀ else 0) := by split_ifs <;> linarith
          have h_b : 0 ≤ (if u = v₁ then β₁ else 0) := by split_ifs <;> linarith
          have h_c : 0 ≤ (if u = v₂ then β₂ else 0) := by split_ifs <;> linarith
          have h_d : 0 ≤ (if u = v₃ then β₃ else 0) := by split_ifs <;> linarith
          linarith
        · dsimp only [w]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          dsimp only [β₀, β₁, β₂, β₃]
          ring
        · intro u hu_not
          rw [ht_set] at hu_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
          rcases hu_not with ⟨hne0, hne1, hne2, hne3⟩
          dsimp only [w]
          simp [hne0, hne1, hne2, hne3]
      refine ⟨w, ⟨t, ht_mem, hw_simp⟩, ?_⟩
      dsimp only [CombMan3.geomMap, w]
      simp_rw [add_smul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hKv₀ : K.pos v₀ = arrBary planes R_box τ₀ := by
        rw [(hC4 v₀).2, hΦ_eV τ₀ h0]
      have hKv₁ : K.pos v₁ = arrBary planes R_box τ₁ := by
        rw [(hC4 v₁).2, hΦ_eV τ₁ h1]
      have hKv₂ : K.pos v₂ = arrBary planes R_box τ₂ := by
        rw [(hC4 v₂).2, hΦ_eV τ₂ h2]
      have hKv₃ : K.pos v₃ = arrBary planes R_box τ₃ := by
        rw [(hC4 v₃).2, hΦ_eV τ₃ h3]
      rw [hKv₀, hKv₁, hKv₂, hKv₃]
      dsimp only [β₀, β₁, β₂, β₃]
      calc (lam₃ * (lam₂ * lam₁)) • arrBary planes R_box τ₀ +
            (lam₃ * (lam₂ * (1 - lam₁))) • arrBary planes R_box τ₁ +
            (lam₃ * (1 - lam₂)) • arrBary planes R_box τ₂ +
            (1 - lam₃) • arrBary planes R_box τ₃
          = (1 - lam₃) • arrBary planes R_box τ₃ +
              lam₃ • ((1 - lam₂) • arrBary planes R_box τ₂ +
                lam₂ • ((1 - lam₁) • arrBary planes R_box τ₁ +
                  lam₁ • arrBary planes R_box τ₀)) := by
              simp only [mul_smul, smul_add]
              abel
        _ = (1 - lam₃) • arrBary planes R_box τ₃ +
              lam₃ • ((1 - lam₂) • arrBary planes R_box τ₂ + lam₂ • x₁) := by
              rw [← hx₀_eq, ← hx₁_eq]
        _ = (1 - lam₃) • arrBary planes R_box τ₃ + lam₃ • x₂ := by
              rw [← hx₂_eq]
        _ = x := hx₃_eq.symm

  have hC14 : ∀ τ₂ ∈ arrActiveVerts planes R_box chambers, arrRank planes τ₂ = 2 →
      arrClosedFace planes R_box τ₂ =
        {x : R3 | ∃ f : Finset (Fin K.n), f.card = 3 ∧
          (∃ τ₀ ∈ arrActiveVerts planes R_box chambers,
           ∃ τ₁ ∈ arrActiveVerts planes R_box chambers,
            arrRank planes τ₀ = 0 ∧ arrRank planes τ₁ = 1 ∧
            arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
            f.image Φ = {τ₀, τ₁, τ₂}) ∧
          x ∈ K.geomMap '' (simplexCarrier K.n f)} := by
    intro τ₂ hτ₂_act hrk2
    obtain ⟨hτ₂_real, τ₃, hτ₃_ch, hLe23⟩ := (hC1 τ₂).mp hτ₂_act
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx₂
      obtain ⟨τ₁, hτ₁_real, x₁, hx₁, lam₂, hLt12, hrk1', hlam₂0, hlam₂1, hx₂_eq⟩ :=
        hRayStep τ₂ hτ₂_real (by omega) x hx₂
      have hrk1 : arrRank planes τ₁ = 1 := by omega
      obtain ⟨τ₀, hτ₀_real, x₀, hx₀, lam₁, hLt01, hrk0', hlam₁0, hlam₁1, hx₁_eq⟩ :=
        hRayStep τ₁ hτ₁_real (by omega) x₁ hx₁
      have hrk0 : arrRank planes τ₀ = 0 := by omega
      have hx₀_eq : x₀ = arrBary planes R_box τ₀ := by
        rw [(hBary_rk0 τ₀ hτ₀_real hrk0).2] at hx₀
        exact hx₀
      have hτ₁_act : τ₁ ∈ V_act :=
        (hC1 τ₁).mpr ⟨hτ₁_real, τ₃, hτ₃_ch, hLe_trans _ _ _ hLt12.1 hLe23⟩
      have hτ₀_act : τ₀ ∈ V_act :=
        (hC1 τ₀).mpr ⟨hτ₀_real, τ₃, hτ₃_ch,
          hLe_trans _ _ _ hLt01.1 (hLe_trans _ _ _ hLt12.1 hLe23)⟩
      let v₀ : Fin K.n := eV ⟨τ₀, hτ₀_act⟩
      let v₁ : Fin K.n := eV ⟨τ₁, hτ₁_act⟩
      let v₂ : Fin K.n := eV ⟨τ₂, hτ₂_act⟩
      let f : Finset (Fin K.n) := {v₀, v₁, v₂}
      have hf_img : f.image Φ = {τ₀, τ₁, τ₂} := by
        dsimp only [f, v₀, v₁, v₂]
        simp only [Finset.image_insert, Finset.image_singleton]
        rw [hΦ_eV τ₀ hτ₀_act, hΦ_eV τ₁ hτ₁_act, hΦ_eV τ₂ hτ₂_act]
      have hCard3 : ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          intro h; have := congrArg (arrRank planes) h; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> { have := congrArg (arrRank planes) h; omega }
      have hf_card : f.card = 3 := by
        calc f.card = (f.image Φ).card := (Finset.card_image_of_injective _ hC2).symm
          _ = 3 := by rw [hf_img, hCard3]
      let α₀ : ℝ := lam₂ * lam₁
      let α₁ : ℝ := lam₂ * (1 - lam₁)
      let α₂ : ℝ := 1 - lam₂
      have hα₀ : 0 ≤ α₀ := mul_nonneg hlam₂0 hlam₁0
      have hα₁ : 0 ≤ α₁ := mul_nonneg hlam₂0 (by linarith)
      have hα₂ : 0 ≤ α₂ := by linarith
      let w : Fin K.n → ℝ := fun u =>
        (if u = v₀ then α₀ else 0) +
        (if u = v₁ then α₁ else 0) +
        (if u = v₂ then α₂ else 0)
      have hw_simp : w ∈ simplexCarrier K.n f := by
        refine ⟨?_, ?_, ?_⟩
        · intro u
          dsimp only [w]
          have h_a : 0 ≤ (if u = v₀ then α₀ else 0) := by split_ifs <;> linarith
          have h_b : 0 ≤ (if u = v₁ then α₁ else 0) := by split_ifs <;> linarith
          have h_c : 0 ≤ (if u = v₂ then α₂ else 0) := by split_ifs <;> linarith
          linarith
        · dsimp only [w]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          dsimp only [α₀, α₁, α₂]
          ring
        · intro u hu_not
          dsimp only [f] at hu_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
          rcases hu_not with ⟨hne0, hne1, hne2⟩
          dsimp only [w]
          simp [hne0, hne1, hne2]
      refine ⟨f, hf_card, ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, hrk0, hrk1, hLt01.1, hLt12.1, hf_img⟩,
        w, hw_simp, ?_⟩
      dsimp only [CombMan3.geomMap, w]
      simp_rw [add_smul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hKv₀ : K.pos v₀ = arrBary planes R_box τ₀ := by
        rw [(hC4 v₀).2, hΦ_eV τ₀ hτ₀_act]
      have hKv₁ : K.pos v₁ = arrBary planes R_box τ₁ := by
        rw [(hC4 v₁).2, hΦ_eV τ₁ hτ₁_act]
      have hKv₂ : K.pos v₂ = arrBary planes R_box τ₂ := by
        rw [(hC4 v₂).2, hΦ_eV τ₂ hτ₂_act]
      rw [hKv₀, hKv₁, hKv₂]
      dsimp only [α₀, α₁, α₂]
      calc (lam₂ * lam₁) • arrBary planes R_box τ₀ +
            (lam₂ * (1 - lam₁)) • arrBary planes R_box τ₁ +
            (1 - lam₂) • arrBary planes R_box τ₂
          = (1 - lam₂) • arrBary planes R_box τ₂ +
              lam₂ • ((1 - lam₁) • arrBary planes R_box τ₁ +
                lam₁ • arrBary planes R_box τ₀) := by
              rw [mul_smul, mul_smul, smul_add]
              abel
        _ = (1 - lam₂) • arrBary planes R_box τ₂ + lam₂ • x₁ := by
              rw [← hx₀_eq, ← hx₁_eq]
        _ = x := hx₂_eq.symm
    · rintro ⟨f, _, ⟨τ₀, _, τ₁, _, _, _, hLe01, hLe12, hf_img⟩, w, hw, rfl⟩
      refine hSimplexInFace f τ₂ hτ₂_real ?_ w hw
      intro u hu
      have hu_in : Φ u ∈ ({τ₀, τ₁, τ₂} : Finset _) :=
        hf_img ▸ Finset.mem_image_of_mem Φ hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with hEq | hEq | hEq <;> rw [hEq]
      · exact hLe_trans _ _ _ hLe01 hLe12
      · exact hLe12
      · exact hLe_refl _

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14⟩


theorem arrangement_face_poset_barycenters_and_carrier_bij : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid :=
by
  intro planes R_box N_grid hGrid
  have hBasic : ArrPosetBasicAndMeshSpec planes R_box N_grid :=
    arr_poset_rank_openness_and_mesh planes R_box N_grid hGrid
  have hBary : ArrPosetBarycenterSpec planes R_box :=
    arr_krein_milman_barycenter_and_closure planes R_box N_grid hGrid hBasic
  have hDiam : ArrPosetDiamondSpec planes R_box :=
    arr_graded_coatoms_and_diamond_card_two planes R_box N_grid hGrid hBasic hBary
  have hComb : ArrPosetCombManSpec planes R_box :=
    arr_combman3_weight_peeling_and_carrier_bij planes R_box N_grid hGrid hBasic hBary hDiam
  rcases hBasic with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, _, h14⟩
  rcases hBary with ⟨h10, h11, h13⟩
  rcases hDiam with ⟨h15, h16, h17, h18, h19, h20⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, hComb⟩


theorem subdiv_edge_link_graph_transfer : ∀ {n₀ n₁ : ℕ} (lkEdges₀ : List (Finset (Fin n₀))) (lkEdges : List (Finset (Fin n₁)))
      (ι : Fin n₀ → Fin n₁) (Sub : Finset (Fin n₀) → Prop)
      (μ : Finset (Fin n₀) → Fin n₁) (emit : Finset (Fin n₀) → List (Finset (Fin n₁))),
      lkEdges₀.Nodup →
      IsOneDimLinkSubdiv lkEdges₀ lkEdges ι Sub μ emit →
      let lkVerts₀ := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts₀ lkEdges₀ →
      IsSimpleGraphConn lkVerts lkEdges ∧
      (((lkVerts₀.filter (fun w => (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 1)).card = 2 ∧
        ∀ w ∈ lkVerts₀, (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 1 ∨
          (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 2) →
        ((lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      ((∀ w ∈ lkVerts₀, (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 2) →
        (∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) :=
by
  intro n₀ n₁ lkEdges₀ lkEdges ι Sub μ emit hNodup₀ hSubdiv lkVerts₀ lkVerts hConn₀
  obtain ⟨hFlat, hInj_ι, hInj_μ, hNe_ιμ, hEmit_unsub, hEmit_sub⟩ := hSubdiv
  have hMemV₀ : ∀ {s₀ : Finset (Fin n₀)} {w : Fin n₀}, s₀ ∈ lkEdges₀ → w ∈ s₀ → w ∈ lkVerts₀ :=
    fun hs₀ hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hs₀, hw⟩
  have hMemE : ∀ {s₀ : Finset (Fin n₀)} {s : Finset (Fin n₁)},
      s₀ ∈ lkEdges₀ → s ∈ emit s₀ → s ∈ lkEdges := by
    intro s₀ s hs₀ hs
    rw [hFlat]
    exact List.mem_flatMap.mpr ⟨s₀, hs₀, hs⟩
  have hIotaMem : ∀ w ∈ lkVerts₀, ι w ∈ lkVerts := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨s₀, hs₀, hw_s₀⟩
    rcases Classical.em (Sub s₀) with hS | hS
    · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_sub s₀ hs₀ hS
      rw [hs₀_eq] at hw_s₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_s₀
      rcases hw_s₀ with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, {ι w, μ s₀}, hMemE hs₀ (by rw [hemit]; simp), by simp⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, {ι w, μ s₀}, hMemE hs₀ (by rw [hemit]; simp), by simp⟩
    · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_unsub s₀ hs₀ hS
      rw [hs₀_eq] at hw_s₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_s₀
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, {ι p, ι q}, hMemE hs₀ (by rw [hemit]; simp), ?_⟩
      rcases hw_s₀ with rfl | rfl <;> simp
  have hDichot : ∀ u ∈ lkVerts,
      (∃ w ∈ lkVerts₀, u = ι w) ∨ (∃ s₀ ∈ lkEdges₀, Sub s₀ ∧ u = μ s₀) := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
    rw [hFlat, List.mem_flatMap] at hs
    rcases hs with ⟨s₀, hs₀, hs_emit⟩
    rcases Classical.em (Sub s₀) with hS | hS
    · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_sub s₀ hs₀ hS
      have hp : p ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      have hq : q ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      rw [hemit] at hs_emit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_emit
      rcases hs_emit with rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
        rcases hu_s with rfl | rfl
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact Or.inr ⟨s₀, hs₀, hS, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
        rcases hu_s with rfl | rfl
        · exact Or.inl ⟨q, hq, rfl⟩
        · exact Or.inr ⟨s₀, hs₀, hS, rfl⟩
    · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_unsub s₀ hs₀ hS
      have hp : p ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      have hq : q ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      rw [hemit] at hs_emit
      simp only [List.mem_singleton] at hs_emit
      subst hs_emit
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
      rcases hu_s with rfl | rfl
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
  have hConn : IsSimpleGraphConn lkVerts lkEdges := by
    obtain ⟨⟨w₀, hw₀⟩, hPath₀⟩ := hConn₀
    let Adj₀ : Fin n₀ → Fin n₀ → Prop := fun a b => ∃ c ∈ lkEdges₀, a ∈ c ∧ b ∈ c
    let Adj : Fin n₁ → Fin n₁ → Prop := fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c
    have hStepLift : ∀ {a b : Fin n₀}, Adj₀ a b → Relation.ReflTransGen Adj (ι a) (ι b) := by
      rintro a b ⟨s₀, hs₀, ha, hb⟩
      rcases Classical.em (Sub s₀) with hS | hS
      · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_sub s₀ hs₀ hS
        have he₁ : ({ι p, μ s₀} : Finset (Fin n₁)) ∈ lkEdges :=
          hMemE hs₀ (by rw [hemit]; simp)
        have he₂ : ({ι q, μ s₀} : Finset (Fin n₁)) ∈ lkEdges :=
          hMemE hs₀ (by rw [hemit]; simp)
        rw [hs₀_eq] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.trans (b := μ s₀)
            (Relation.ReflTransGen.single ⟨_, he₁, by simp, by simp⟩)
            (Relation.ReflTransGen.single ⟨_, he₂, by simp, by simp⟩)
        · exact Relation.ReflTransGen.trans (b := μ s₀)
            (Relation.ReflTransGen.single ⟨_, he₂, by simp, by simp⟩)
            (Relation.ReflTransGen.single ⟨_, he₁, by simp, by simp⟩)
        · exact Relation.ReflTransGen.refl
      · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_unsub s₀ hs₀ hS
        have he : ({ι p, ι q} : Finset (Fin n₁)) ∈ lkEdges :=
          hMemE hs₀ (by rw [hemit]; simp)
        rw [hs₀_eq] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        refine Relation.ReflTransGen.single ⟨_, he, ?_, ?_⟩
        · rcases ha with rfl | rfl <;> simp
        · rcases hb with rfl | rfl <;> simp
    have hPathLift : ∀ {a b : Fin n₀},
        Relation.ReflTransGen Adj₀ a b → Relation.ReflTransGen Adj (ι a) (ι b) := by
      intro a b hrel
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.trans ih (hStepLift hstep)
    have hAttach : ∀ x ∈ lkVerts, ∃ w ∈ lkVerts₀,
        Relation.ReflTransGen Adj x (ι w) ∧ Relation.ReflTransGen Adj (ι w) x := by
      intro x hx
      rcases hDichot x hx with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, hS, rfl⟩
      · exact ⟨w, hw, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_sub s₀ hs₀ hS
        have hp : p ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
        have he₁ : ({ι p, μ s₀} : Finset (Fin n₁)) ∈ lkEdges :=
          hMemE hs₀ (by rw [hemit]; simp)
        exact ⟨p, hp,
          Relation.ReflTransGen.single ⟨_, he₁, by simp, by simp⟩,
          Relation.ReflTransGen.single ⟨_, he₁, by simp, by simp⟩⟩
    refine ⟨⟨ι w₀, hIotaMem w₀ hw₀⟩, ?_⟩
    intro u hu v hv
    obtain ⟨wu, hwu, hu_to, _⟩ := hAttach u hu
    obtain ⟨wv, hwv, _, hv_from⟩ := hAttach v hv
    exact Relation.ReflTransGen.trans hu_to
      (Relation.ReflTransGen.trans (hPathLift (hPath₀ wu hwu wv hwv)) hv_from)
  have hSumIte : ∀ {α : Type} (L : List α) (g : α → ℕ) (P : α → Bool),
      (∀ x ∈ L, g x = if P x then 1 else 0) →
      (L.map g).sum = (L.filter P).length := by
    intro α L g P hg
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons,
        hg hd List.mem_cons_self, ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
      cases P hd
      · simp
      · simp [Nat.add_comm]
  have hDegIota : ∀ w ∈ lkVerts₀,
      (lkEdges.filter (fun s => decide (ι w ∈ s))).length =
      (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length := by
    intro w hw
    rw [hFlat, List.filter_flatMap, List.length_flatMap]
    refine hSumIte lkEdges₀ _ (fun s₀ => decide (w ∈ s₀)) ?_
    intro s₀ hs₀
    rcases Classical.em (Sub s₀) with hS | hS
    · obtain ⟨p, q, hpq, hs₀_eq, hemit⟩ := hEmit_sub s₀ hs₀ hS
      have hp : p ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      have hq : q ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      have hne_μ : ι w ≠ μ s₀ := hNe_ιμ w hw s₀ hs₀ hS
      have hws₀ : w ∈ s₀ ↔ w = p ∨ w = q := by rw [hs₀_eq]; simp
      rw [hemit]
      by_cases hwp : w = p
      · subst hwp
        have hwq : w ≠ q := hpq
        have hne_q : ι w ≠ ι q := fun h => hwq (hInj_ι hw hq h)
        simp [hws₀, hne_q, hne_μ]
      · have hne_p : ι w ≠ ι p := fun h => hwp (hInj_ι hw hp h)
        by_cases hwq : w = q
        · subst hwq
          simp [hws₀, hwp, hne_p, hne_μ]
        · have hne_q : ι w ≠ ι q := fun h => hwq (hInj_ι hw hq h)
          simp [hws₀, hwp, hwq, hne_p, hne_q, hne_μ]
    · obtain ⟨p, q, _, hs₀_eq, hemit⟩ := hEmit_unsub s₀ hs₀ hS
      have hp : p ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      have hq : q ∈ lkVerts₀ := hMemV₀ hs₀ (by rw [hs₀_eq]; simp)
      rw [hemit, hs₀_eq]
      by_cases hwp : w = p
      · subst hwp
        simp
      · have hne_p : ι w ≠ ι p := fun h => hwp (hInj_ι hw hp h)
        by_cases hwq : w = q
        · subst hwq
          simp [hwp]
        · have hne_q : ι w ≠ ι q := fun h => hwq (hInj_ι hw hq h)
          simp [hwp, hwq, hne_p, hne_q]
  have hSumZero : ∀ {α : Type} (L : List α) (g : α → ℕ),
      (∀ x ∈ L, g x = 0) → (L.map g).sum = 0 := by
    intro α L g hg
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp [hg hd List.mem_cons_self, ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
  have hSumSingle2 : ∀ {α : Type} [DecidableEq α] (L : List α) (x₀ : α) (g : α → ℕ),
      L.Nodup → x₀ ∈ L → g x₀ = 2 → (∀ x ∈ L, x ≠ x₀ → g x = 0) →
      (L.map g).sum = 2 := by
    intro α _ L x₀ g hnd hx₀ hg₀ hgz
    induction L with
    | nil => cases hx₀
    | cons hd tl ih =>
      obtain ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd
      by_cases hEq : hd = x₀
      · subst hEq
        have hz : (tl.map g).sum = 0 :=
          hSumZero tl g (fun y hy => hgz y (List.mem_cons_of_mem _ hy) (fun hy_eq => hnotmem (hy_eq ▸ hy)))
        simp [hg₀, hz]
      · have hx₀_tl : x₀ ∈ tl := by
          rcases List.mem_cons.mp hx₀ with rfl | hmem
          · exact absurd rfl hEq
          · exact hmem
        have hhd0 : g hd = 0 := hgz hd List.mem_cons_self hEq
        have htl2 : (tl.map g).sum = 2 :=
          ih hnd_tl hx₀_tl (fun y hy hy_ne => hgz y (List.mem_cons_of_mem _ hy) hy_ne)
        simp [hhd0, htl2]
  have hDegMu : ∀ s₀ ∈ lkEdges₀, Sub s₀ →
      (lkEdges.filter (fun s => decide (μ s₀ ∈ s))).length = 2 := by
    intro s₀ hs₀ hS
    rw [hFlat, List.filter_flatMap, List.length_flatMap]
    refine hSumSingle2 lkEdges₀ s₀ _ hNodup₀ hs₀ ?_ ?_
    · obtain ⟨p, q, _, _, hemit⟩ := hEmit_sub s₀ hs₀ hS
      rw [hemit]
      simp
    · intro s' hs' hne
      rcases Classical.em (Sub s') with hS' | hS'
      · obtain ⟨p', q', _, hs'_eq, hemit'⟩ := hEmit_sub s' hs' hS'
        have hp' : p' ∈ lkVerts₀ := hMemV₀ hs' (by rw [hs'_eq]; simp)
        have hq' : q' ∈ lkVerts₀ := hMemV₀ hs' (by rw [hs'_eq]; simp)
        have hne_p' : μ s₀ ≠ ι p' := (hNe_ιμ p' hp' s₀ hs₀ hS).symm
        have hne_q' : μ s₀ ≠ ι q' := (hNe_ιμ q' hq' s₀ hs₀ hS).symm
        have hne_μ' : μ s₀ ≠ μ s' := fun h => hne (hInj_μ s₀ hs₀ s' hs' hS hS' h).symm
        rw [hemit']
        simp [hne_p', hne_q', hne_μ']
      · obtain ⟨p', q', _, hs'_eq, hemit'⟩ := hEmit_unsub s' hs' hS'
        have hp' : p' ∈ lkVerts₀ := hMemV₀ hs' (by rw [hs'_eq]; simp)
        have hq' : q' ∈ lkVerts₀ := hMemV₀ hs' (by rw [hs'_eq]; simp)
        have hne_p' : μ s₀ ≠ ι p' := (hNe_ιμ p' hp' s₀ hs₀ hS).symm
        have hne_q' : μ s₀ ≠ ι q' := (hNe_ιμ q' hq' s₀ hs₀ hS).symm
        rw [hemit']
        simp [hne_p', hne_q']
  refine ⟨hConn, ?_, ?_⟩
  · rintro ⟨hCard1₀, hDeg12₀⟩
    constructor
    · have hFilterEq :
          lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
          (lkVerts₀.filter (fun w => (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 1)).image ι := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hu, hdeg1⟩
          rcases hDichot u hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, hS, rfl⟩
          · rw [hDegIota w hw] at hdeg1
            exact ⟨w, ⟨hw, hdeg1⟩, rfl⟩
          · rw [hDegMu s₀ hs₀ hS] at hdeg1
            omega
        · rintro ⟨w, ⟨hw, hdeg1⟩, rfl⟩
          exact ⟨hIotaMem w hw, by rw [hDegIota w hw, hdeg1]⟩
      rw [hFilterEq, Finset.card_image_of_injOn (hInj_ι.mono (fun w hw => (Finset.mem_filter.mp hw).1))]
      exact hCard1₀
    · intro u hu
      rcases hDichot u hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, hS, rfl⟩
      · rw [hDegIota w hw]
        exact hDeg12₀ w hw
      · exact Or.inr (hDegMu s₀ hs₀ hS)
  · intro hDeg2₀ u hu
    rcases hDichot u hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, hS, rfl⟩
    · rw [hDegIota w hw]
      exact hDeg2₀ w hw
    · exact hDegMu s₀ hs₀ hS


theorem comb_disk2_f2_homology_and_bdry_spec : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc :=
by
  intro N tris hDisk
  have hNodup : tris.Nodup := hDisk.2.1
  have hCard3 : ∀ f ∈ tris, f.card = 3 := hDisk.2.2.1
  have hEdgeMult : ∀ e ∈ surf2Edges N tris,
      (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris.filter (fun f => decide (e ⊆ f))).length = 2 := hDisk.2.2.2.1
  have hVertLink := hDisk.2.2.2.2.1
  have hSkelConn : IsSimpleGraphConn (surf2Verts N tris) tris := hDisk.2.2.2.2.2.1
  have hBdryNe : (surf2BdryEdges N tris).Nonempty := hDisk.2.2.2.2.2.2.1
  have hEuler : ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) +
      (tris.length : ℤ) = 1 := hDisk.2.2.2.2.2.2.2.2
  have hZ2_eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hZ2_self : ∀ a : ZMod 2, a + a = 0 := by decide
  have hZ2_cancel : ∀ x y z : ZMod 2, (x + y) + (y + z) = x + z := by decide
  have hFilterLen : ∀ e : Finset (Fin N),
      (tris.filter (fun f => decide (e ⊆ f))).length =
        (tris.toFinset.filter (fun f => e ⊆ f)).card := by
    intro e
    have hEqFinset : (tris.filter (fun f => decide (e ⊆ f))).toFinset =
        tris.toFinset.filter (fun f => e ⊆ f) := by
      ext f
      simp
    rw [← List.toFinset_card_of_nodup (hNodup.filter _), hEqFinset]

  
  have hLinkConst : ∀ (c : Finset (Fin N) → ZMod 2) (v : Fin N),
      v ∈ surf2Verts N tris →
      (∀ e ∈ surf2Edges N tris, e ∉ surf2BdryEdges N tris → v ∈ e →
        (∑ f ∈ tris.toFinset, if e ⊆ f then c f else 0) = 0) →
      ∀ f₁ ∈ tris, ∀ f₂ ∈ tris, v ∈ f₁ → v ∈ f₂ → c f₁ = c f₂ := by
    intro c v hv hIntVanish
    have hShareEdge : ∀ (x : Fin N), x ≠ v →
        ∀ h₁ ∈ tris, v ∈ h₁ → x ∈ h₁ →
        ∀ h₂ ∈ tris, v ∈ h₂ → x ∈ h₂ → c h₁ = c h₂ := by
      intro x hxv h₁ hh₁ hv₁ hx₁ h₂ hh₂ hv₂ hx₂
      by_cases h12 : h₁ = h₂
      · rw [h12]
      · let e : Finset (Fin N) := {v, x}
        have he_card : e.card = 2 := Finset.card_pair hxv.symm
        have he_sub₁ : e ⊆ h₁ :=
          Finset.insert_subset_iff.mpr ⟨hv₁, Finset.singleton_subset_iff.mpr hx₁⟩
        have he_sub₂ : e ⊆ h₂ :=
          Finset.insert_subset_iff.mpr ⟨hv₂, Finset.singleton_subset_iff.mpr hx₂⟩
        have he_edge : e ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, h₁, hh₁, he_sub₁⟩
        let S_e : Finset (Finset (Fin N)) := tris.toFinset.filter (fun f => e ⊆ f)
        have hh₁_S : h₁ ∈ S_e := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh₁, he_sub₁⟩
        have hh₂_S : h₂ ∈ S_e := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh₂, he_sub₂⟩
        have hPairSub : ({h₁, h₂} : Finset (Finset (Fin N))) ⊆ S_e :=
          Finset.insert_subset_iff.mpr ⟨hh₁_S, Finset.singleton_subset_iff.mpr hh₂_S⟩
        have hPairCard : ({h₁, h₂} : Finset (Finset (Fin N))).card = 2 := Finset.card_pair h12
        have hCardGe2 : 2 ≤ S_e.card := by
          have := Finset.card_le_card hPairSub
          omega
        have hLenEq : (tris.filter (fun f => decide (e ⊆ f))).length = S_e.card := hFilterLen e
        have hNotBdry : e ∉ surf2BdryEdges N tris := by
          intro hBdry
          have hLen1 : (tris.filter (fun f => decide (e ⊆ f))).length = 1 :=
            (Finset.mem_filter.mp hBdry).2
          omega
        have hCardEq2 : S_e.card = 2 := by
          rcases hEdgeMult e he_edge with hL1 | hL2 <;> omega
        have hSe_eq : ({h₁, h₂} : Finset (Finset (Fin N))) = S_e :=
          (Finset.subset_iff_eq_of_card_le (by omega)).mp hPairSub
        have hSum0 : (∑ f ∈ tris.toFinset, if e ⊆ f then c f else 0) = 0 :=
          hIntVanish e he_edge hNotBdry (Finset.mem_insert_self v {x})
        rw [← Finset.sum_filter] at hSum0
        change (∑ f ∈ S_e, c f) = 0 at hSum0
        rw [← hSe_eq, Finset.sum_pair h12] at hSum0
        exact hZ2_eq (c h₁) (c h₂) hSum0
    let lkEdges : List (Finset (Fin N)) :=
      (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hVertLink v hv).1
    have hWalkEq : ∀ {a b : Fin N},
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
        ∀ h_a ∈ tris, v ∈ h_a → a ∈ h_a \ {v} →
        ∀ h_b ∈ tris, v ∈ h_b → b ∈ h_b \ {v} → c h_a = c h_b := by
      intro a b hab
      induction hab with
      | refl =>
        intro h_a hh_a hv_a ha_s h_b hh_b hv_b hb_s
        have ha_in : a ∈ h_a := (Finset.mem_sdiff.mp ha_s).1
        have ha_ne : a ≠ v := by simpa using (Finset.mem_sdiff.mp ha_s).2
        have hb_in : a ∈ h_b := (Finset.mem_sdiff.mp hb_s).1
        exact hShareEdge a ha_ne h_a hh_a hv_a ha_in h_b hh_b hv_b hb_in
      | @tail m b _ hstep ih =>
        intro h_a hh_a hv_a ha_s h_b hh_b hv_b hb_s
        rcases hstep with ⟨s, hs_lk, hm_s, hb_s'⟩
        rcases List.mem_map.mp hs_lk with ⟨g, hg_filt, rfl⟩
        rcases List.mem_filter.mp hg_filt with ⟨hg_mem, hvg_dec⟩
        have hv_g : v ∈ g := of_decide_eq_true hvg_dec
        have h1 : c h_a = c g := ih h_a hh_a hv_a ha_s g hg_mem hv_g hm_s
        have hb_g : b ∈ g := (Finset.mem_sdiff.mp hb_s').1
        have hb_ne : b ≠ v := by simpa using (Finset.mem_sdiff.mp hb_s').2
        have hb_in : b ∈ h_b := (Finset.mem_sdiff.mp hb_s).1
        have h2 : c g = c h_b := hShareEdge b hb_ne g hg_mem hv_g hb_g h_b hh_b hv_b hb_in
        exact h1.trans h2
    intro f₁ hf₁ f₂ hf₂ hv₁ hv₂
    have hsdiff_ne : ∀ f ∈ tris, v ∈ f → ∃ u, u ∈ f \ {v} := by
      intro f hf hvf
      have hpos : 0 < (f.erase v).card := by
        rw [Finset.card_erase_of_mem hvf, hCard3 f hf]
        omega
      obtain ⟨u, hu_er⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_erase.mp hu_er with ⟨hu_ne, hu_f⟩
      exact ⟨u, by simp [hu_f, hu_ne]⟩
    obtain ⟨u₁, hu₁⟩ := hsdiff_ne f₁ hf₁ hv₁
    obtain ⟨u₂, hu₂⟩ := hsdiff_ne f₂ hf₂ hv₂
    have hu₁_lk : u₁ ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {v},
        List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hv₁⟩, rfl⟩, hu₁⟩
    have hu₂_lk : u₂ ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂ \ {v},
        List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂, decide_eq_true hv₂⟩, rfl⟩, hu₂⟩
    exact hWalkEq (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) f₁ hf₁ hv₁ hu₁ f₂ hf₂ hv₂ hu₂

  
  have hBounding : ∀ z : Finset (Fin N) → ZMod 2,
      (∀ v ∈ surf2Verts N tris,
        (∑ e ∈ surf2Edges N tris, if v ∈ e then z e else 0) = 0) →
      ∃ c : Finset (Fin N) → ZMod 2,
        ∀ e ∈ surf2Edges N tris,
          z e = ∑ f ∈ tris.toFinset, if e ⊆ f then c f else 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let V_K : Finset (Fin N) := surf2Verts N tris
    let E_K : Finset (Finset (Fin N)) := surf2Edges N tris
    let F_K : Finset (Finset (Fin N)) := tris.toFinset
    let eV : ↥V_K → (↥V_K → ZMod 2) := fun v u => if u = v then 1 else 0
    let d2 : (↥F_K → ZMod 2) →ₗ[ZMod 2] (↥E_K → ZMod 2) := {
      toFun := fun c e => ∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0
      map_add' := fun c₁ c₂ => by
        funext e
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      map_smul' := fun r c => by
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    }
    let d1 : (↥E_K → ZMod 2) →ₗ[ZMod 2] (↥V_K → ZMod 2) := {
      toFun := fun w v => ∑ e : ↥E_K, if v.1 ∈ e.1 then w e else 0
      map_add' := fun w₁ w₂ => by
        funext v
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r w => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    }
    let aug : Module.Dual (ZMod 2) (↥V_K → ZMod 2) := {
      toFun := fun x => ∑ v : ↥V_K, x v
      map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    }
    
    have hRange_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      funext v
      change (∑ e : ↥E_K, if v.1 ∈ e.1 then (∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hPush : ∀ e : ↥E_K,
          (if v.1 ∈ e.1 then (∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0) else 0) =
            ∑ f : ↥F_K, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        intro e
        by_cases hve : v.1 ∈ e.1 <;> simp [hve]
      simp_rw [hPush]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_mem : f.1 ∈ tris := List.mem_toFinset.mp f.2
      have hf_card : f.1.card = 3 := hCard3 f.1 hf_mem
      by_cases hvf : v.1 ∈ f.1
      · have her_card : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hf_card]
        obtain ⟨u₁, u₂, hu12, hf_er⟩ := Finset.card_eq_two.mp her_card
        have hu₁_er : u₁ ∈ f.1.erase v.1 := by rw [hf_er]; simp
        have hu₂_er : u₂ ∈ f.1.erase v.1 := by rw [hf_er]; simp
        rcases Finset.mem_erase.mp hu₁_er with ⟨hu₁_ne, hu₁_f⟩
        rcases Finset.mem_erase.mp hu₂_er with ⟨hu₂_ne, hu₂_f⟩
        let e₁ : Finset (Fin N) := {v.1, u₁}
        let e₂ : Finset (Fin N) := {v.1, u₂}
        have he₁_sub : e₁ ⊆ f.1 :=
          Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₁_f⟩
        have he₂_sub : e₂ ⊆ f.1 :=
          Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₂_f⟩
        have he₁ : e₁ ∈ E_K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_ne.symm, f.1, hf_mem, he₁_sub⟩
        have he₂ : e₂ ∈ E_K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₂_ne.symm, f.1, hf_mem, he₂_sub⟩
        have he12_ne : (⟨e₁, he₁⟩ : ↥E_K) ≠ ⟨e₂, he₂⟩ := by
          intro hEq
          have hSetEq : e₁ = e₂ := Subtype.ext_iff.mp hEq
          have hu₁_in_e₂ : u₁ ∈ e₂ := by
            rw [← hSetEq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hu₁_in_e₂ with h1 | h2
          · exact hu₁_ne h1
          · exact hu12 (Finset.mem_singleton.mp h2)
        have hFiltEq : (Finset.univ : Finset ↥E_K).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) =
            {⟨e₁, he₁⟩, ⟨e₂, he₂⟩} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · rintro ⟨hve, hef⟩
            have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have he_er_card : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card2]
            obtain ⟨u, he_er⟩ := Finset.card_eq_one.mp he_er_card
            have hu_er : u ∈ e.1.erase v.1 := by rw [he_er]; simp
            rcases Finset.mem_erase.mp hu_er with ⟨hu_ne, hu_e⟩
            have hu_fer : u ∈ f.1.erase v.1 := Finset.mem_erase.mpr ⟨hu_ne, hef hu_e⟩
            rw [hf_er] at hu_fer
            have he_ins : e.1 = {v.1, u} := by
              rw [← Finset.insert_erase hve, he_er]
            rcases Finset.mem_insert.mp hu_fer with rfl | hu2
            · exact Or.inl he_ins
            · rw [Finset.mem_singleton.mp hu2] at he_ins
              exact Or.inr he_ins
          · rintro (hEq1 | hEq2)
            · rw [hEq1]
              exact ⟨Finset.mem_insert_self _ _, he₁_sub⟩
            · rw [hEq2]
              exact ⟨Finset.mem_insert_self _ _, he₂_sub⟩
        rw [← Finset.sum_filter, hFiltEq, Finset.sum_pair he12_ne]
        exact hZ2_self (c f)
      · refine Finset.sum_eq_zero fun e _ => ?_
        have hnot : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
        simp [hnot]
    
    obtain ⟨v₀, hv₀⟩ := hSkelConn.1
    let vhat₀ : ↥V_K := ⟨v₀, hv₀⟩
    have hAugNe : aug ≠ 0 := by
      intro h0
      have hEval : aug (eV vhat₀) = 0 := by rw [h0]; rfl
      change (∑ v : ↥V_K, if v = vhat₀ then (1 : ZMod 2) else 0) = 0 at hEval
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hEval
      exact one_ne_zero hEval
    have hKerAugCard : Module.finrank (ZMod 2) (LinearMap.ker aug) + 1 = V_K.card := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hAugNe
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    have hRange_d1_le : LinearMap.range d1 ≤ LinearMap.ker aug := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change (∑ v : ↥V_K, ∑ e : ↥E_K, if v.1 ∈ e.1 then w e else 0) = 0
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases (Finset.mem_filter.mp e.2).2 with ⟨he_card, f, hf_mem, he_sub⟩
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he_card
      have ha_e : a ∈ e.1 := by rw [he_eq]; simp
      have hb_e : b ∈ e.1 := by rw [he_eq]; simp
      have ha_V : a ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, he_sub ha_e⟩
      have hb_V : b ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, he_sub hb_e⟩
      have hab_sub : (⟨a, ha_V⟩ : ↥V_K) ≠ ⟨b, hb_V⟩ := fun h => hab (Subtype.ext_iff.mp h)
      have hFiltV : (Finset.univ : Finset ↥V_K).filter (fun v => v.1 ∈ e.1) =
          {⟨a, ha_V⟩, ⟨b, hb_V⟩} := by
        ext v
        simp [he_eq, Subtype.ext_iff]
      rw [← Finset.sum_filter, hFiltV, Finset.sum_pair hab_sub]
      exact hZ2_self (w e)
    have hAdjPair : ∀ (a b : Fin N) (ha : a ∈ V_K) (hb : b ∈ V_K),
        a ≠ b → (∃ f ∈ tris, a ∈ f ∧ b ∈ f) →
        eV ⟨a, ha⟩ + eV ⟨b, hb⟩ ∈ LinearMap.range d1 := by
      intro a b ha hb hab ⟨f, hf, haf, hbf⟩
      let e : Finset (Fin N) := {a, b}
      have he_sub : e ⊆ f :=
        Finset.insert_subset_iff.mpr ⟨haf, Finset.singleton_subset_iff.mpr hbf⟩
      have he : e ∈ E_K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f, hf, he_sub⟩
      refine ⟨fun e' => if e' = ⟨e, he⟩ then 1 else 0, ?_⟩
      funext u
      change (∑ e' : ↥E_K, if u.1 ∈ e'.1 then (if e' = ⟨e, he⟩ then (1 : ZMod 2) else 0) else 0) =
        (if u = ⟨a, ha⟩ then (1 : ZMod 2) else 0) + (if u = ⟨b, hb⟩ then (1 : ZMod 2) else 0)
      rw [Finset.sum_eq_single ⟨e, he⟩
        (fun e' _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      change (if u.1 ∈ ({a, b} : Finset (Fin N)) then (1 : ZMod 2) else 0) = _
      by_cases hua : u.1 = a
      · have hu_eq : u = ⟨a, ha⟩ := Subtype.ext hua
        simp [hu_eq, hab]
      · have hu_nea : u ≠ ⟨a, ha⟩ := fun h => hua (Subtype.ext_iff.mp h)
        by_cases hub : u.1 = b
        · have hu_eq : u = ⟨b, hb⟩ := Subtype.ext hub
          simp [hu_eq, hab.symm]
        · have hu_neb : u ≠ ⟨b, hb⟩ := fun h => hub (Subtype.ext_iff.mp h)
          simp [hua, hub, hu_nea, hu_neb]
    have hDeltaMem : ∀ {u : Fin N},
        Relation.ReflTransGen (fun x y => ∃ f ∈ tris, x ∈ f ∧ y ∈ f) v₀ u →
        ∀ hu : u ∈ V_K,
          eV vhat₀ + eV ⟨u, hu⟩ ∈ LinearMap.range d1 := by
      intro u hPath
      induction hPath with
      | refl =>
        intro hu
        have hEq : (⟨v₀, hu⟩ : ↥V_K) = vhat₀ := rfl
        rw [hEq]
        have hZero : eV vhat₀ + eV vhat₀ = 0 := by
          funext w
          exact hZ2_self _
        rw [hZero]
        exact Submodule.zero_mem _
      | @tail m b _ hstep ih =>
        intro hb
        rcases hstep with ⟨f, hf, hmf, hbf⟩
        have hm : m ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hmf⟩
        have hdm := ih hm
        by_cases hmb : m = b
        · subst hmb
          exact hdm
        · have he_mb := hAdjPair m b hm hb hmb ⟨f, hf, hmf, hbf⟩
          have hSumMem := Submodule.add_mem _ hdm he_mb
          have hSumEq : (eV vhat₀ + eV ⟨m, hm⟩) + (eV ⟨m, hm⟩ + eV ⟨b, hb⟩) =
              eV vhat₀ + eV ⟨b, hb⟩ := by
            funext w
            exact hZ2_cancel _ _ _
          rwa [hSumEq] at hSumMem
    have hKer_le_range_d1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      change (∑ v : ↥V_K, x v) = 0 at hx
      let S : ↥V_K → ZMod 2 :=
        ∑ v : ↥V_K, x v • (eV vhat₀ + eV v)
      have hSMem : S ∈ LinearMap.range d1 :=
        Submodule.sum_mem _ fun v _ =>
          Submodule.smul_mem _ (x v) (hDeltaMem (hSkelConn.2 v₀ hv₀ v.1 v.2) v.2)
      have hSEq : S = x := by
        funext u
        simp only [S, eV, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        by_cases hu0 : u = vhat₀
        · simp only [hu0, ↓reduceIte, hx, zero_add]
        · simp only [hu0, ↓reduceIte, Finset.sum_const_zero, zero_add]
      rwa [hSEq] at hSMem
    have hRange_d1 : LinearMap.range d1 = LinearMap.ker aug :=
      le_antisymm hRange_d1_le hKer_le_range_d1
    have hKerD1Card :
        Module.finrank (ZMod 2) (LinearMap.ker d1) + (surf2Verts N tris).card =
          (surf2Edges N tris).card + 1 := by
      have hRN := LinearMap.finrank_range_add_finrank_ker d1
      rw [hRange_d1, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
      have hVCard : V_K.card = (surf2Verts N tris).card := rfl
      have hECard : E_K.card = (surf2Edges N tris).card := rfl
      omega
    
    have hInj_d2 : Function.Injective d2 := by
      intro c₁ c₂ hEq
      let c₀ : ↥F_K → ZMod 2 := c₁ - c₂
      have hc₀ : d2 c₀ = 0 := by
        dsimp only [c₀]
        rw [map_sub, hEq, sub_self]
      let c_ext : Finset (Fin N) → ZMod 2 := fun f => if hf : f ∈ F_K then c₀ ⟨f, hf⟩ else 0
      have hc_ext_val : ∀ f : ↥F_K, c_ext f.1 = c₀ f := fun f => by simp only [c_ext, f.2, ↓reduceDIte]
      have hEdgeZero : ∀ e ∈ E_K, (∑ f ∈ F_K, if e ⊆ f then c_ext f else 0) = 0 := by
        intro e he
        rw [← Finset.sum_coe_sort F_K (fun f => if e ⊆ f then c_ext f else 0)]
        have hCongr : (∑ f : ↥F_K, if e ⊆ f.1 then c_ext f.1 else 0) = (d2 c₀) ⟨e, he⟩ := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hc_ext_val f]
        rw [hCongr, hc₀]
        rfl
      have hVertConst : ∀ v ∈ V_K, ∀ f₁ ∈ tris, ∀ f₂ ∈ tris, v ∈ f₁ → v ∈ f₂ →
          c_ext f₁ = c_ext f₂ :=
        fun v hv => hLinkConst c_ext v hv (fun e he _ _ => hEdgeZero e he)
      have hGlobalWalk : ∀ {a b : Fin N},
          Relation.ReflTransGen (fun x y => ∃ g ∈ tris, x ∈ g ∧ y ∈ g) a b →
          ∀ h_a ∈ tris, a ∈ h_a → ∀ h_b ∈ tris, b ∈ h_b → c_ext h_a = c_ext h_b := by
        intro a b hab
        induction hab with
        | refl =>
          intro h_a hh_a ha_in h_b hh_b hb_in
          have ha_V : a ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_a, hh_a, ha_in⟩
          exact hVertConst a ha_V h_a hh_a h_b hh_b ha_in hb_in
        | @tail m b _ hstep ih =>
          intro h_a hh_a ha_in h_b hh_b hb_in
          rcases hstep with ⟨g, hg, hmg, hbg⟩
          have hb_V : b ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hbg⟩
          exact (ih h_a hh_a ha_in g hg hmg).trans (hVertConst b hb_V g hg h_b hh_b hbg hb_in)
      obtain ⟨e₀, he₀_bdry⟩ := hBdryNe
      rcases Finset.mem_filter.mp he₀_bdry with ⟨he₀_edge, he₀_len1⟩
      have he₀_card1 : (F_K.filter (fun f => e₀ ⊆ f)).card = 1 := by
        rw [← hFilterLen e₀]
        exact he₀_len1
      obtain ⟨f₀, hf₀_sing⟩ := Finset.card_eq_one.mp he₀_card1
      have hf₀_filt : f₀ ∈ F_K.filter (fun f => e₀ ⊆ f) := by rw [hf₀_sing]; simp
      have hf₀_mem : f₀ ∈ tris := List.mem_toFinset.mp (Finset.mem_filter.mp hf₀_filt).1
      have hc_f₀ : c_ext f₀ = 0 := by
        have h0 := hEdgeZero e₀ he₀_edge
        rw [← Finset.sum_filter, hf₀_sing, Finset.sum_singleton] at h0
        exact h0
      obtain ⟨a₀, ha₀_f₀⟩ := Finset.card_pos.mp (by rw [hCard3 f₀ hf₀_mem]; omega)
      have ha₀_V : a₀ ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_mem, ha₀_f₀⟩
      have hc₀_zero : c₀ = 0 := by
        funext f
        have hf_mem : f.1 ∈ tris := List.mem_toFinset.mp f.2
        obtain ⟨a, ha_f⟩ := Finset.card_pos.mp (by rw [hCard3 f.1 hf_mem]; omega)
        have ha_V : a ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.1, hf_mem, ha_f⟩
        calc c₀ f = c_ext f.1 := (hc_ext_val f).symm
          _ = c_ext f₀ := hGlobalWalk (hSkelConn.2 a ha_V a₀ ha₀_V) f.1 hf_mem ha_f f₀ hf₀_mem ha₀_f₀
          _ = 0 := hc_f₀
      exact sub_eq_zero.mp hc₀_zero
    have hRangeD2Card : Module.finrank (ZMod 2) (LinearMap.range d2) = tris.length := by
      rw [LinearMap.finrank_range_of_inj hInj_d2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
      exact List.toFinset_card_of_nodup hNodup
    have hRangeEqKer : LinearMap.range d2 = LinearMap.ker d1 :=
      Submodule.eq_of_le_of_finrank_eq hRange_le_ker (by omega)
    intro z hz
    let z₀ : ↥E_K → ZMod 2 := fun e => z e.1
    have hz₀_ker : z₀ ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker]
      funext v
      change (∑ e : ↥E_K, if v.1 ∈ e.1 then z e.1 else 0) = 0
      rw [Finset.sum_coe_sort E_K (fun e => if v.1 ∈ e then z e else 0)]
      exact hz v.1 v.2
    rw [← hRangeEqKer] at hz₀_ker
    rcases hz₀_ker with ⟨c₀, hc₀⟩
    refine ⟨fun f => if hf : f ∈ F_K then c₀ ⟨f, hf⟩ else 0, ?_⟩
    intro e he
    rw [← Finset.sum_coe_sort F_K
      (fun f => if e ⊆ f then (if hf : f ∈ F_K then c₀ ⟨f, hf⟩ else 0) else 0)]
    have hSumEq :
        (∑ f : ↥F_K, if e ⊆ f.1 then (if hf : f.1 ∈ F_K then c₀ ⟨f.1, hf⟩ else 0) else 0) =
          (d2 c₀) ⟨e, he⟩ := by
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [f.2, ↓reduceDIte]
    rw [hSumEq, hc₀]

  
  have hBdrySpec : ∀ cyc : List (Fin N),
      IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc := by
    intro cyc hWalk
    let M : ℕ := cyc.length
    have hM3 : 3 ≤ M := hWalk.1
    have hM_pos : 0 < M := by omega
    have hCycNodup : cyc.Nodup := hWalk.2.1
    have hCycVerts : ∀ v : Fin N, v ∈ cyc ↔ ∃ e ∈ surf2BdryEdges N tris, v ∈ e := hWalk.2.2.1
    have hCycEdges : ∀ k : Fin M,
        ({cyc[k.val]'k.isLt, cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) ∈
          surf2BdryEdges N tris := hWalk.2.2.2
    have hIdxCongr : ∀ (i j : ℕ) (hi : i < M) (hj : j < M), i = j → cyc[i]'hi = cyc[j]'hj := by
      rintro i _ hi _ rfl
      rfl
    let lkEdgesOf : Fin N → List (Finset (Fin N)) := fun v =>
      (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVertsOf : Fin N → Finset (Fin N) := fun v =>
      Finset.univ.filter (fun u => ∃ s ∈ lkEdgesOf v, u ∈ s)
    have hLkLenEq : ∀ (v u : Fin N), u ≠ v →
        ((lkEdgesOf v).filter (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro v u huv
      dsimp only [lkEdgesOf]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun f _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        have hu_f : u ∈ f := (Finset.mem_sdiff.mp h.1).1
        exact Finset.insert_subset_iff.mpr ⟨h.2, Finset.singleton_subset_iff.mpr hu_f⟩
      · intro hsub
        have hv_f : v ∈ f := hsub (Finset.mem_insert_self v {u})
        have hu_f : u ∈ f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        exact ⟨by simp [hu_f, huv], hv_f⟩
    have hLkDeg1Iff : ∀ (v u : Fin N),
        u ∈ (lkVertsOf v).filter
          (fun u => ((lkEdgesOf v).filter (fun s => decide (u ∈ s))).length = 1) ↔
          ({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
      intro v u
      constructor
      · intro hu_d1
        rcases Finset.mem_filter.mp hu_d1 with ⟨hu_lk, hu_len1⟩
        rcases (Finset.mem_filter.mp hu_lk).2 with ⟨s, hs_lk, hu_s⟩
        rcases List.mem_map.mp hs_lk with ⟨f₀, hf₀_filt, rfl⟩
        rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hvf₀_dec⟩
        have hv_f₀ : v ∈ f₀ := of_decide_eq_true hvf₀_dec
        have hu_f₀ : u ∈ f₀ := (Finset.mem_sdiff.mp hu_s).1
        have huv : u ≠ v := by simpa using (Finset.mem_sdiff.mp hu_s).2
        have he_sub : ({v, u} : Finset (Fin N)) ⊆ f₀ :=
          Finset.insert_subset_iff.mpr ⟨hv_f₀, Finset.singleton_subset_iff.mpr hu_f₀⟩
        have he_edge : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f₀, hf₀_mem, he_sub⟩
        rw [hLkLenEq v u huv] at hu_len1
        exact Finset.mem_filter.mpr ⟨he_edge, hu_len1⟩
      · intro hvu_bdry
        rcases Finset.mem_filter.mp hvu_bdry with ⟨hvu_edge, hvu_len1⟩
        rcases (Finset.mem_filter.mp hvu_edge).2 with ⟨hvu_card, f₀, hf₀_mem, hvu_sub⟩
        have huv : u ≠ v := by
          intro hEq
          subst hEq
          simp at hvu_card
        have hv_f₀ : v ∈ f₀ := hvu_sub (Finset.mem_insert_self v {u})
        have hu_f₀ : u ∈ f₀ := hvu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        have hu_lk : u ∈ lkVertsOf v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀ \ {v},
            List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true hv_f₀⟩, rfl⟩,
            by simp [hu_f₀, huv]⟩
        refine Finset.mem_filter.mpr ⟨hu_lk, ?_⟩
        rw [hLkLenEq v u huv]
        exact hvu_len1
    have hPrevSucc : ∀ k : Fin M, (((k.val + M - 1) % M) + 1) % M = k.val := by
      intro k
      by_cases hk0 : k.val = 0
      · have hsub : k.val + M - 1 = M - 1 := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
        have hadd : M - 1 + 1 = M := by omega
        rw [hadd, Nat.mod_self]
        omega
      · have hsub : k.val + M - 1 = (k.val - 1) + M := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < M)]
        have hadd : k.val - 1 + 1 = k.val := by omega
        rw [hadd, Nat.mod_eq_of_lt k.isLt]
    have hPrevNeNext : ∀ k : Fin M, (k.val + M - 1) % M ≠ (k.val + 1) % M := by
      intro k
      by_cases hk0 : k.val = 0
      · have hsub : k.val + M - 1 = M - 1 := by omega
        have h1 : k.val + 1 = 1 := by omega
        rw [hsub, h1, Nat.mod_eq_of_lt (by omega : M - 1 < M),
          Nat.mod_eq_of_lt (by omega : 1 < M)]
        omega
      · have hsub : k.val + M - 1 = (k.val - 1) + M := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < M)]
        by_cases hk1 : k.val + 1 < M
        · rw [Nat.mod_eq_of_lt hk1]
          omega
        · have hkM : k.val + 1 = M := by omega
          rw [hkM, Nat.mod_self]
          omega
    
    have hConj3 : ∀ k : Fin M,
        let v : Fin N := cyc[k.val]'k.isLt
        let u_prev : Fin N := cyc[(k.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let u_next : Fin N := cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        u_prev ≠ u_next ∧
        (lkVertsOf v).filter (fun u => ((lkEdgesOf v).filter (fun s => decide (u ∈ s))).length = 1) =
          ({u_prev, u_next} : Finset (Fin N)) := by
      intro k
      let p : ℕ := (k.val + M - 1) % M
      let q : ℕ := (k.val + 1) % M
      have hp : p < M := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have hq : q < M := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      let v : Fin N := cyc[k.val]'k.isLt
      let u_prev : Fin N := cyc[p]'hp
      let u_next : Fin N := cyc[q]'hq
      have hNeVerts : u_prev ≠ u_next := by
        intro hEq
        have hpq : p = q := (hCycNodup.getElem_inj_iff).mp hEq
        exact hPrevNeNext k hpq
      have hNextBdry : ({v, u_next} : Finset (Fin N)) ∈ surf2BdryEdges N tris := hCycEdges k
      have hPrevEdgeRaw := hCycEdges ⟨p, hp⟩
      have hPrevNextEq : cyc[(p + 1) % M]'(Nat.mod_lt _ hM_pos) = v :=
        hIdxCongr ((p + 1) % M) k.val _ k.isLt (hPrevSucc k)
      change ({u_prev, cyc[(p + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) ∈
        surf2BdryEdges N tris at hPrevEdgeRaw
      rw [hPrevNextEq, Finset.pair_comm] at hPrevEdgeRaw
      have hOnBdry : ∃ e ∈ surf2BdryEdges N tris, v ∈ e :=
        ⟨{v, u_next}, hNextBdry, Finset.mem_insert_self v {u_next}⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hNextBdry).1).2 with ⟨_, f₀, hf₀, hsub₀⟩
      have hv_surf : v ∈ surf2Verts N tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hsub₀ (Finset.mem_insert_self v _)⟩
      have hSubD1 : ({u_prev, u_next} : Finset (Fin N)) ⊆
          (lkVertsOf v).filter
            (fun u => ((lkEdgesOf v).filter (fun s => decide (u ∈ s))).length = 1) :=
        Finset.insert_subset_iff.mpr
          ⟨(hLkDeg1Iff v u_prev).mpr hPrevEdgeRaw,
           Finset.singleton_subset_iff.mpr ((hLkDeg1Iff v u_next).mpr hNextBdry)⟩
      have hCardD1 :
          ((lkVertsOf v).filter
            (fun u => ((lkEdgesOf v).filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
        ((hVertLink v hv_surf).2.1 hOnBdry).1
      have hPairCard : ({u_prev, u_next} : Finset (Fin N)).card = 2 := Finset.card_pair hNeVerts
      refine ⟨hNeVerts, ?_⟩
      exact ((Finset.subset_iff_eq_of_card_le (by omega)).mp hSubD1).symm
    refine ⟨?_, ?_, hConj3⟩
    
    · intro k₁ k₂ hEdgeEq
      let n₁ : ℕ := (k₁.val + 1) % M
      let n₂ : ℕ := (k₂.val + 1) % M
      have hn₁ : n₁ < M := Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)
      have hn₂ : n₂ < M := Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)
      have hn₁_ne : n₁ ≠ k₁.val := by
        dsimp only [n₁]
        by_cases h1 : k₁.val + 1 < M
        · rw [Nat.mod_eq_of_lt h1]
          omega
        · have hk1M : k₁.val + 1 = M := by omega
          rw [hk1M, Nat.mod_self]
          omega
      have hk1_mem : cyc[k₁.val]'k₁.isLt ∈ ({cyc[k₂.val]'k₂.isLt, cyc[n₂]'hn₂} : Finset (Fin N)) := by
        rw [← hEdgeEq]
        exact Finset.mem_insert_self _ _
      have hn1_mem : cyc[n₁]'hn₁ ∈ ({cyc[k₂.val]'k₂.isLt, cyc[n₂]'hn₂} : Finset (Fin N)) := by
        rw [← hEdgeEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hk1_idx : k₁.val = k₂.val ∨ k₁.val = n₂ := by
        rcases Finset.mem_insert.mp hk1_mem with hA | hB
        · exact Or.inl ((hCycNodup.getElem_inj_iff).mp hA)
        · exact Or.inr ((hCycNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp hB))
      have hn1_idx : n₁ = k₂.val ∨ n₁ = n₂ := by
        rcases Finset.mem_insert.mp hn1_mem with hA | hB
        · exact Or.inl ((hCycNodup.getElem_inj_iff).mp hA)
        · exact Or.inr ((hCycNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp hB))
      rcases hk1_idx with hk_eq | hk_n2
      · exact Fin.ext hk_eq
      · exfalso
        rcases hn1_idx with hn_k2 | hn_n2
        · dsimp only [n₁, n₂] at hk_n2 hn_k2
          by_cases h2 : k₂.val + 1 < M
          · rw [Nat.mod_eq_of_lt h2] at hk_n2
            rw [hk_n2] at hn_k2
            by_cases h22 : k₂.val + 1 + 1 < M
            · rw [Nat.mod_eq_of_lt h22] at hn_k2
              omega
            · have hk22M : k₂.val + 1 + 1 = M := by omega
              rw [hk22M, Nat.mod_self] at hn_k2
              omega
          · have hk2M : k₂.val + 1 = M := by omega
            rw [hk2M, Nat.mod_self] at hk_n2
            rw [hk_n2, Nat.mod_eq_of_lt (by omega : 0 + 1 < M)] at hn_k2
            omega
        · exact hn₁_ne (hn_n2.trans hk_n2.symm)
    
    · intro e
      constructor
      · intro he_bdry
        have he_card2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
        obtain ⟨v, u, _, rfl⟩ := Finset.card_eq_two.mp he_card2
        have hv_cyc : v ∈ cyc := (hCycVerts v).mpr ⟨{v, u}, he_bdry, Finset.mem_insert_self v {u}⟩
        obtain ⟨k₀, hk₀, hvk₀⟩ := List.mem_iff_getElem.mp hv_cyc
        let k : Fin M := ⟨k₀, hk₀⟩
        have hvk : cyc[k.val]'k.isLt = v := hvk₀
        rw [← hvk] at he_bdry
        have hu_d1 : u ∈ (lkVertsOf (cyc[k.val]'k.isLt)).filter
            (fun u => ((lkEdgesOf (cyc[k.val]'k.isLt)).filter (fun s => decide (u ∈ s))).length = 1) :=
          (hLkDeg1Iff (cyc[k.val]'k.isLt) u).mpr he_bdry
        rw [(hConj3 k).2] at hu_d1
        rcases Finset.mem_insert.mp hu_d1 with hu_prev | hu_next
        · let p : ℕ := (k.val + M - 1) % M
          have hp : p < M := Nat.mod_lt _ hM_pos
          refine ⟨⟨p, hp⟩, ?_⟩
          rw [hu_prev]
          have hSuccEq : cyc[(p + 1) % M]'(Nat.mod_lt _ hM_pos) = cyc[k.val]'k.isLt :=
            hIdxCongr ((p + 1) % M) k.val _ k.isLt (hPrevSucc k)
          dsimp only
          rw [hSuccEq, hvk, Finset.pair_comm]
        · refine ⟨k, ?_⟩
          rw [Finset.mem_singleton.mp hu_next, hvk]
      · rintro ⟨k, rfl⟩
        exact hCycEdges k

  exact ⟨⟨hBounding, hLinkConst⟩, hBdrySpec⟩


theorem comb_disk2_chord_two_ears_or_apex_dichotomy : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      Surf2DiskF2BoundingAndLinkConst N tris →
      Surf2BdryCycleSpec N tris cyc →
      2 ≤ tris.length →
      (∃ (i : Fin cyc.length) (f₀ : Finset (Fin N)) (w : Fin N),
        f₀ ∈ tris ∧
        w ∉ cyc ∧
        f₀ = ({cyc[i.val]'i.isLt,
               cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
               w} : Finset (Fin N))) ∨
      (4 ≤ cyc.length ∧
       ∃ (i₁ i₂ : Fin cyc.length) (f₁ f₂ : Finset (Fin N)),
        i₁ ≠ i₂ ∧
        f₁ ∈ tris ∧
        f₁ = ({cyc[(i₁.val + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)),
               cyc[i₁.val]'i₁.isLt,
               cyc[(i₁.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt))} : Finset (Fin N)) ∧
        f₂ ∈ tris ∧
        f₂ = ({cyc[(i₂.val + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)),
               cyc[i₂.val]'i₂.isLt,
               cyc[(i₂.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt))} : Finset (Fin N))) :=
by
  intro N tris cyc hDisk hWalk hF2 hBdry hLen2
  have hM3_le : 3 ≤ cyc.length := hWalk.1
  have hM_pos : 0 < cyc.length := by omega
  have hIdxCongr : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < cyc.length) (h₂ : k₂ < cyc.length),
      k₁ = k₂ → cyc[k₁]'h₁ = cyc[k₂]'h₂ := by
    rintro k₁ _ h₁ _ rfl
    rfl
  have hModVal : ∀ x : ℕ, x < 2 * cyc.length →
      (x < cyc.length ∧ x % cyc.length = x) ∨
      (cyc.length ≤ x ∧ x % cyc.length = x - cyc.length) := by
    intro x hx2
    by_cases hx : x < cyc.length
    · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
    · exact Or.inr ⟨by omega,
        (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))⟩
  have hBdryUniqueTri : ∀ e ∈ surf2BdryEdges N tris,
      ∃ f₀ ∈ tris, e ⊆ f₀ ∧ ∀ f ∈ tris, e ⊆ f → f = f₀ := by
    intro e he
    have hlen1 : (tris.filter (fun f => decide (e ⊆ f))).length = 1 :=
      (Finset.mem_filter.mp he).2
    obtain ⟨f₀, hf₀_list⟩ := List.length_eq_one_iff.mp hlen1
    have hf₀_filt : f₀ ∈ tris.filter (fun f => decide (e ⊆ f)) := by
      rw [hf₀_list]
      exact List.mem_singleton_self f₀
    obtain ⟨hf₀_mem, hf₀_dec⟩ := List.mem_filter.mp hf₀_filt
    refine ⟨f₀, hf₀_mem, of_decide_eq_true hf₀_dec, ?_⟩
    intro f hf_mem he_sub
    have hf_filt : f ∈ tris.filter (fun h => decide (e ⊆ h)) :=
      List.mem_filter.mpr ⟨hf_mem, decide_eq_true he_sub⟩
    rw [hf₀_list] at hf_filt
    exact List.mem_singleton.mp hf_filt
  have hPair : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < cyc.length) (hk₂ : k₂ < cyc.length),
      k₁ ≠ k₂ →
      (({cyc[k₁]'hk₁, cyc[k₂]'hk₂} : Finset (Fin N)) ∈ surf2BdryEdges N tris ↔
        k₂ = (k₁ + 1) % cyc.length ∨ k₁ = (k₂ + 1) % cyc.length) := by
    intro k₁ k₂ hk₁ hk₂ hne
    constructor
    · intro he
      obtain ⟨k, hk_eq⟩ := (hBdry.2.1 _).mp he
      have hk_next_lt : (k.val + 1) % cyc.length < cyc.length := Nat.mod_lt _ hM_pos
      have hm₁ : cyc[k₁]'hk₁ ∈
          ({cyc[k.val]'k.isLt, cyc[(k.val + 1) % cyc.length]'hk_next_lt} : Finset (Fin N)) := by
        rw [← hk_eq]
        simp
      have hm₂ : cyc[k₂]'hk₂ ∈
          ({cyc[k.val]'k.isLt, cyc[(k.val + 1) % cyc.length]'hk_next_lt} : Finset (Fin N)) := by
        rw [← hk_eq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      have hi₁ : k₁ = k.val ∨ k₁ = (k.val + 1) % cyc.length :=
        hm₁.imp hWalk.2.1.getElem_inj_iff.mp hWalk.2.1.getElem_inj_iff.mp
      have hi₂ : k₂ = k.val ∨ k₂ = (k.val + 1) % cyc.length :=
        hm₂.imp hWalk.2.1.getElem_inj_iff.mp hWalk.2.1.getElem_inj_iff.mp
      rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl (by rw [h1, h2])
      · exact Or.inr (by rw [h1, h2])
      · exact absurd (h1.trans h2.symm) hne
    · rintro (h2 | h1)
      · have hEq2 : cyc[k₂]'hk₂ = cyc[(k₁ + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) :=
          hIdxCongr k₂ _ hk₂ _ h2
        rw [hEq2]
        exact hWalk.2.2.2 ⟨k₁, hk₁⟩
      · have hEq1 : cyc[k₁]'hk₁ = cyc[(k₂ + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) :=
          hIdxCongr k₁ _ hk₁ _ h1
        rw [hEq1, Finset.pair_comm]
        exact hWalk.2.2.2 ⟨k₂, hk₂⟩
  have no_all_bdry_tri : ∀ f ∈ tris,
      ¬ (∀ e : Finset (Fin N), e ⊆ f → e.card = 2 → e ∈ surf2BdryEdges N tris) := by
    intro f hf hAllB
    have hVertIso : ∀ v ∈ f, ∀ f' ∈ tris, v ∈ f' → f' = f := by
      intro v hvf f' hf' hvf'
      have hShareEdge : ∀ g ∈ tris, v ∈ g → ∀ u : Fin N,
          u ∈ f \ {v} → u ∈ g \ {v} → g = f := by
        intro g hg hvg u huf hug
        have huf_mem : u ∈ f := (Finset.mem_sdiff.mp huf).1
        have huv : u ≠ v := by
          have := (Finset.mem_sdiff.mp huf).2
          simpa using this
        have hug_mem : u ∈ g := (Finset.mem_sdiff.mp hug).1
        let e : Finset (Fin N) := {v, u}
        have he_sub_f : e ⊆ f := by
          intro x hx
          simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he_sub_g : e ⊆ g := by
          intro x hx
          simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he_card : e.card = 2 := Finset.card_pair huv.symm
        have he_bdry : e ∈ surf2BdryEdges N tris := hAllB e he_sub_f he_card
        obtain ⟨f₀, _, _, hf₀_uniq⟩ := hBdryUniqueTri e he_bdry
        exact (hf₀_uniq g hg he_sub_g).trans (hf₀_uniq f hf he_sub_f).symm
      have hv_surf : v ∈ surf2Verts N tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hvf⟩
      let lkEdges := (tris.filter (fun h => decide (v ∈ h))).map (fun h => h \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hLkConn : IsSimpleGraphConn lkVerts lkEdges :=
        (hDisk.2.2.2.2.1 v hv_surf).1
      have hs₀_mem : f \ {v} ∈ lkEdges :=
        List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩, rfl⟩
      have hs'_mem : f' \ {v} ∈ lkEdges :=
        List.mem_map.mpr ⟨f', List.mem_filter.mpr ⟨hf', decide_eq_true hvf'⟩, rfl⟩
      have hs₀_card : (f \ {v}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvf),
          hDisk.2.2.1 f hf, Finset.card_singleton]
      have hs'_card : (f' \ {v}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvf'),
          hDisk.2.2.1 f' hf', Finset.card_singleton]
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (f \ {v}).card)
      obtain ⟨u', hu'⟩ := Finset.card_pos.mp (by omega : 0 < (f' \ {v}).card)
      have hu₀_lk : u₀ ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f \ {v}, hs₀_mem, hu₀⟩
      have hu'_lk : u' ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u', f' \ {v}, hs'_mem, hu'⟩
      have hPath := hLkConn.2 u₀ hu₀_lk u' hu'_lk
      have hu'_in_s₀ : u' ∈ f \ {v} := by
        clear hu' hu'_lk
        induction hPath with
        | refl => exact hu₀
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs_lk, hb_s, hc_s⟩
          rcases List.mem_map.mp hs_lk with ⟨g, hg_filt, rfl⟩
          obtain ⟨hg_mem, hg_dec⟩ := List.mem_filter.mp hg_filt
          have hgf : g = f := hShareEdge g hg_mem (of_decide_eq_true hg_dec) _ ih hb_s
          rwa [hgf] at hc_s
      exact hShareEdge f' hf' hvf' u' hu'_in_s₀ hu'
    have hExistsOther : ∃ f₁ ∈ tris, f₁ ≠ f := by
      by_contra hAllEq
      push_neg at hAllEq
      have hSub : tris.toFinset ⊆ {f} := by
        intro g hg
        exact Finset.mem_singleton.mpr (hAllEq g (List.mem_toFinset.mp hg))
      have hCardLe : tris.toFinset.card ≤ ({f} : Finset (Finset (Fin N))).card :=
        Finset.card_le_card hSub
      have hCardEq : tris.toFinset.card = tris.length :=
        List.toFinset_card_of_nodup hDisk.2.1
      rw [hCardEq, Finset.card_singleton] at hCardLe
      omega
    obtain ⟨f₁, hf₁, hf₁_ne⟩ := hExistsOther
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hDisk.2.2.1 f hf]; omega)
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by rw [hDisk.2.2.1 f₁ hf₁]; omega)
    have hv₀_surf : v₀ ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f, hf, hv₀⟩
    have hv₁_surf : v₁ ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, f₁, hf₁, hv₁⟩
    have hPathV := hDisk.2.2.2.2.2.1.2 v₀ hv₀_surf v₁ hv₁_surf
    have hv₁_in_f : v₁ ∈ f := by
      clear hv₁ hv₁_surf
      induction hPathV with
      | refl => exact hv₀
      | tail _ hstep ih =>
        rcases hstep with ⟨g, hg_mem, hb_g, hc_g⟩
        have hgf : g = f := hVertIso _ ih g hg_mem hb_g
        rwa [hgf] at hc_g
    exact hf₁_ne (hVertIso v₁ hv₁_in_f f₁ hf₁ hv₁)
  have hBdryTriAt : ∀ i : Fin cyc.length,
      ∃ (f : Finset (Fin N)) (w : Fin N),
        f ∈ tris ∧
        w ≠ cyc[i.val]'i.isLt ∧
        w ≠ cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) ∧
        f = ({cyc[i.val]'i.isLt,
              cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hM_pos),
              w} : Finset (Fin N)) := by
    intro i
    let b₀ : Fin N := cyc[i.val]'i.isLt
    let b₁ : Fin N := cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hM_pos)
    let e_i : Finset (Fin N) := {b₀, b₁}
    have he_bdry : e_i ∈ surf2BdryEdges N tris := hWalk.2.2.2 i
    have he_card : e_i.card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
    obtain ⟨f_i, hf_i, he_sub, _⟩ := hBdryUniqueTri e_i he_bdry
    have hsdiff_card : (f_i \ e_i).card = 1 := by
      rw [Finset.card_sdiff_of_subset he_sub, hDisk.2.2.1 f_i hf_i, he_card]
    obtain ⟨w_i, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_sdiff : w_i ∈ f_i \ e_i := by rw [hw_eq]; simp
    have hw_mem : w_i ∈ f_i := (Finset.mem_sdiff.mp hw_sdiff).1
    have hw_not_e : w_i ∉ e_i := (Finset.mem_sdiff.mp hw_sdiff).2
    have hw_ne0 : w_i ≠ b₀ := fun h => hw_not_e (by simp [e_i, h])
    have hw_ne1 : w_i ≠ b₁ := fun h => hw_not_e (by simp [e_i, h])
    refine ⟨f_i, w_i, hf_i, hw_ne0, hw_ne1, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxe : x ∈ e_i
      · simp only [e_i, Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hx_sdiff : x ∈ f_i \ e_i := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
        rw [hw_eq, Finset.mem_singleton] at hx_sdiff
        exact Or.inr (Or.inr hx_sdiff)
    · rintro (rfl | rfl | rfl)
      · exact he_sub (by simp [e_i, b₀, b₁])
      · exact he_sub (by simp [e_i, b₀, b₁])
      · exact hw_mem
  by_cases hApex : ∃ (i : Fin cyc.length) (f₀ : Finset (Fin N)) (w : Fin N),
      f₀ ∈ tris ∧
      w ∉ cyc ∧
      f₀ = ({cyc[i.val]'i.isLt,
             cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
             w} : Finset (Fin N))
  · exact Or.inl hApex
  · right
    have hAllApex : ∀ i : Fin cyc.length,
        ∃ (f : Finset (Fin N)) (w : Fin N),
          f ∈ tris ∧
          w ∈ cyc ∧
          w ≠ cyc[i.val]'i.isLt ∧
          w ≠ cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) ∧
          f = ({cyc[i.val]'i.isLt,
                cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hM_pos),
                w} : Finset (Fin N)) := by
      intro i
      obtain ⟨f, w, hf, hw0, hw1, hfeq⟩ := hBdryTriAt i
      have hw_cyc : w ∈ cyc := by
        by_contra hwnot
        exact hApex ⟨i, f, w, hf, hwnot, hfeq⟩
      exact ⟨f, w, hf, hw_cyc, hw0, hw1, hfeq⟩
    have hM4 : 4 ≤ cyc.length := by
      by_contra hlt4
      have hM3 : cyc.length = 3 := by omega
      obtain ⟨f₀, w₀, hf₀, hw₀_cyc, hw₀_ne0, hw₀_ne1, hf₀_eq⟩ :=
        hAllApex ⟨0, by omega⟩
      obtain ⟨r, hr, hcr⟩ := List.mem_iff_getElem.mp hw₀_cyc
      have hmod01 : (0 + 1) % cyc.length = 1 := by rw [hM3]
      have hr_ne0 : r ≠ 0 := by
        rintro rfl
        exact hw₀_ne0 hcr.symm
      have hr_ne1 : r ≠ 1 := by
        rintro rfl
        apply hw₀_ne1
        rw [← hcr]
        exact hIdxCongr 1 _ hr _ hmod01.symm
      have hr2 : r = 2 := by omega
      let c0 : Fin N := cyc[0]'(by omega)
      let c1 : Fin N := cyc[1]'(by omega)
      let c2 : Fin N := cyc[2]'(by omega)
      have hc01 : c0 ≠ c1 := fun h => by
        have := hWalk.2.1.getElem_inj_iff.mp h; omega
      have hc12 : c1 ≠ c2 := fun h => by
        have := hWalk.2.1.getElem_inj_iff.mp h; omega
      have hc02 : c0 ≠ c2 := fun h => by
        have := hWalk.2.1.getElem_inj_iff.mp h; omega
      have hf₀_c : f₀ = ({c0, c1, c2} : Finset (Fin N)) := by
        rw [hf₀_eq]
        have h1 : cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) = c1 :=
          hIdxCongr _ 1 _ _ hmod01
        have h2 : w₀ = c2 := by
          rw [← hcr]
          exact hIdxCongr r 2 hr _ hr2
        rw [h1, h2]
      refine no_all_bdry_tri f₀ hf₀ ?_
      intro e he_sub he_card
      have hsdiff1 : (f₀ \ e).card = 1 := by
        rw [Finset.card_sdiff_of_subset he_sub, hDisk.2.2.1 f₀ hf₀, he_card]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff1
      have hz_sdiff : z ∈ f₀ \ e := by rw [hz_eq]; simp
      have hz_f₀ : z ∈ f₀ := (Finset.mem_sdiff.mp hz_sdiff).1
      have hz_not_e : z ∉ e := (Finset.mem_sdiff.mp hz_sdiff).2
      have he_char : ∀ x : Fin N, x ∈ e ↔ x ∈ f₀ ∧ x ≠ z := by
        intro x
        constructor
        · intro hx
          exact ⟨he_sub hx, fun hxz => hz_not_e (hxz ▸ hx)⟩
        · rintro ⟨hxf, hxne⟩
          by_contra hxne_e
          have hxs : x ∈ f₀ \ e := Finset.mem_sdiff.mpr ⟨hxf, hxne_e⟩
          rw [hz_eq, Finset.mem_singleton] at hxs
          exact hxne hxs
      rw [hf₀_c] at hz_f₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_f₀
      rcases hz_f₀ with rfl | rfl | rfl
      · have he_eq : e = ({c1, c2} : Finset (Fin N)) := by
          ext x
          rw [he_char, hf₀_c]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hc01.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), hc02.symm⟩
        rw [he_eq]
        exact (hPair 1 2 (by omega) (by omega) (by omega)).mpr (Or.inl (by rw [hM3]))
      · have he_eq : e = ({c0, c2} : Finset (Fin N)) := by
          ext x
          rw [he_char, hf₀_c]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hc01⟩
            · exact ⟨Or.inr (Or.inr rfl), hc12.symm⟩
        rw [he_eq]
        exact (hPair 0 2 (by omega) (by omega) (by omega)).mpr (Or.inr (by rw [hM3]))
      · have he_eq : e = ({c0, c1} : Finset (Fin N)) := by
          ext x
          rw [he_char, hf₀_c]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hne
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hc02⟩
            · exact ⟨Or.inr (Or.inl rfl), hc12⟩
        rw [he_eq]
        exact (hPair 0 1 (by omega) (by omega) (by omega)).mpr (Or.inl (by rw [hM3]))
    have hInitChord : ∃ (p₀ q₀ : ℕ) (hp₀ : p₀ < cyc.length) (hq₀ : q₀ < cyc.length),
        p₀ + 2 ≤ q₀ ∧
        q₀ + 2 ≤ p₀ + cyc.length ∧
        ({cyc[p₀]'hp₀, cyc[q₀]'hq₀} : Finset (Fin N)) ∈
          surf2Edges N tris \ surf2BdryEdges N tris := by
      obtain ⟨f₀, w₀, hf₀, hw₀_cyc, hw₀_ne0, hw₀_ne1, hf₀_eq⟩ :=
        hAllApex ⟨0, by omega⟩
      obtain ⟨r, hr, hcr⟩ := List.mem_iff_getElem.mp hw₀_cyc
      have hmod01 : (0 + 1) % cyc.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hr_ne0 : r ≠ 0 := by
        rintro rfl
        exact hw₀_ne0 hcr.symm
      have hr_ne1 : r ≠ 1 := by
        rintro rfl
        apply hw₀_ne1
        rw [← hcr]
        exact hIdxCongr 1 _ hr _ hmod01.symm
      have hr2 : 2 ≤ r := by omega
      by_cases hr_lt : r + 1 < cyc.length
      · refine ⟨0, r, by omega, hr, by omega, by omega, ?_⟩
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · have hc0_ne : cyc[0]'(by omega) ≠ cyc[r]'hr := by
            intro heq
            have := hWalk.2.1.getElem_inj_iff.mp heq
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hc0_ne, f₀, hf₀, ?_⟩
          intro x hx
          rw [hf₀_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hcr)
        · intro hbdry
          rcases (hPair 0 r (by omega) hr (by omega)).mp hbdry with h1 | h2
          · rw [hmod01] at h1; omega
          · rw [Nat.mod_eq_of_lt hr_lt] at h2; omega
      · have hr_eq : r + 1 = cyc.length := by omega
        have hmod12 : (1 + 1) % cyc.length = 2 := Nat.mod_eq_of_lt (by omega)
        refine ⟨1, r, by omega, hr, by omega, by omega, ?_⟩
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · have hc1_ne : cyc[1]'(by omega) ≠ cyc[r]'hr := by
            intro heq
            have := hWalk.2.1.getElem_inj_iff.mp heq
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hc1_ne, f₀, hf₀, ?_⟩
          intro x hx
          rw [hf₀_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl (hIdxCongr 1 _ (by omega) _ hmod01.symm))
          · exact Or.inr (Or.inr hcr)
        · intro hbdry
          rcases (hPair 1 r (by omega) hr (by omega)).mp hbdry with h1 | h2
          · rw [hmod12] at h1; omega
          · rw [hr_eq, Nat.mod_self] at h2; omega
    have hPairZMod2 : ∀ (x y v : Fin N), x ≠ y →
        (if v ∈ ({x, y} : Finset (Fin N)) then (1 : ZMod 2) else 0) =
          (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
      intro x y v hxy
      by_cases hvx : v = x <;> by_cases hvy : v = y
      · exact absurd (hvx.symm.trans hvy) hxy
      · subst hvx; simp [hxy]
      · subst hvy; simp [hxy.symm]
      · simp [hvx, hvy]
    have hTelescopeZMod2 : ∀ (g : ℕ → ZMod 2) (n : ℕ),
        (∑ m ∈ Finset.range n, (g m + g (m + 1))) = g 0 + g n := by
      intro g n
      induction n with
      | zero =>
        rw [Finset.sum_range_zero, CharTwo.add_self_eq_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        calc (g 0 + g n) + (g n + g (n + 1))
            = g 0 + (g n + g n) + g (n + 1) := by ring
          _ = g 0 + 0 + g (n + 1) := by rw [CharTwo.add_self_eq_zero]
          _ = g 0 + g (n + 1) := by simp
    have hTrapGen : ∀ (u₀ L : ℕ) (hu₀ : u₀ < cyc.length),
        2 ≤ L → L < cyc.length →
        ({cyc[u₀]'hu₀, cyc[(u₀ + L) % cyc.length]'(Nat.mod_lt _ hM_pos)} :
          Finset (Fin N)) ∈ surf2Edges N tris \ surf2BdryEdges N tris →
        ∃ (f : Finset (Fin N)) (m : ℕ),
          f ∈ tris ∧ 2 ≤ m ∧ m ≤ L ∧
          f = ({cyc[u₀]'hu₀,
                cyc[(u₀ + 1) % cyc.length]'(Nat.mod_lt _ hM_pos),
                cyc[(u₀ + m) % cyc.length]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) := by
      intro u₀ L hu₀ h2L hLM hc_sdiff
      obtain ⟨τ₀, w₀, hτ₀_mem, hw₀_cyc, hw₀_ne0, hw₀_ne1, hτ₀_eq⟩ :=
        hAllApex ⟨u₀, hu₀⟩
      let E_K := surf2Edges N tris
      let z_v : ℕ → Fin N := fun t => cyc[(u₀ + t) % cyc.length]'(Nat.mod_lt _ hM_pos)
      have hz0_eq : z_v 0 = cyc[u₀]'hu₀ :=
        hIdxCongr _ u₀ _ hu₀ (by simp [Nat.mod_eq_of_lt hu₀])
      let c_star : Finset (Fin N) := {z_v 0, z_v L}
      have hc_star_eq : c_star =
          ({cyc[u₀]'hu₀, cyc[(u₀ + L) % cyc.length]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) := by
        dsimp only [c_star]
        rw [hz0_eq]
      have hc_star_sdiff : c_star ∈ E_K \ surf2BdryEdges N tris := by
        rwa [hc_star_eq]
      have hc_star_edge : c_star ∈ E_K := (Finset.mem_sdiff.mp hc_star_sdiff).1
      have hc_star_not_bdry : c_star ∉ surf2BdryEdges N tris :=
        (Finset.mem_sdiff.mp hc_star_sdiff).2
      have hz0L_ne : z_v 0 ≠ z_v L := by
        intro heq
        have hcard2 : c_star.card = 2 := (Finset.mem_filter.mp hc_star_edge).2.1
        have hcard1 : c_star.card = 1 := by
          dsimp only [c_star]
          rw [heq]
          simp
        omega
      let e_arc : ℕ → Finset (Fin N) := fun m => {z_v m, z_v (m + 1)}
      have he_arc_bdry : ∀ m : ℕ, e_arc m ∈ surf2BdryEdges N tris := by
        intro m
        let k_m : Fin cyc.length := ⟨(u₀ + m) % cyc.length, Nat.mod_lt _ hM_pos⟩
        have hkm_next : (k_m.val + 1) % cyc.length = (u₀ + (m + 1)) % cyc.length := by
          dsimp only [k_m]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hEq_m1 : z_v (m + 1) = cyc[(k_m.val + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) :=
          hIdxCongr _ _ _ _ hkm_next.symm
        dsimp only [e_arc]
        rw [hEq_m1]
        exact hWalk.2.2.2 k_m
      have he_arc_edge : ∀ m : ℕ, e_arc m ∈ E_K :=
        fun m => (Finset.mem_filter.mp (he_arc_bdry m)).1
      have hz_step_ne : ∀ m : ℕ, z_v m ≠ z_v (m + 1) := by
        intro m heq
        have hcard2 : (e_arc m).card = 2 := (Finset.mem_filter.mp (he_arc_edge m)).2.1
        have hcard1 : (e_arc m).card = 1 := by
          dsimp only [e_arc]
          rw [heq]
          simp
        omega
      let z_chain : Finset (Fin N) → ZMod 2 := fun e =>
        (if e = c_star then 1 else 0) +
          ∑ m ∈ Finset.range L, (if e = e_arc m then 1 else 0)
      have hCollapseEdge : ∀ (e₀ : Finset (Fin N)) (v : Fin N),
          e₀ ∈ E_K →
          (∑ e ∈ E_K, if v ∈ e then (if e = e₀ then (1 : ZMod 2) else 0) else 0) =
            (if v ∈ e₀ then 1 else 0) := by
        intro e₀ v he₀
        have hcongr : (∑ e ∈ E_K, if v ∈ e then (if e = e₀ then (1 : ZMod 2) else 0) else 0) =
            (∑ e ∈ E_K, if e = e₀ then (if v ∈ e₀ then (1 : ZMod 2) else 0) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : e = e₀ <;> simp [he]
        rw [hcongr, Finset.sum_ite_eq' E_K e₀ (fun _ => if v ∈ e₀ then (1 : ZMod 2) else 0)]
        simp [he₀]
      have hz_closed : ∀ v ∈ surf2Verts N tris,
          (∑ e ∈ E_K, if v ∈ e then z_chain e else 0) = 0 := by
        intro v _
        have hDist : (∑ e ∈ E_K, if v ∈ e then z_chain e else 0) =
            (∑ e ∈ E_K, if v ∈ e then (if e = c_star then (1 : ZMod 2) else 0) else 0) +
            (∑ e ∈ E_K, ∑ m ∈ Finset.range L,
              if v ∈ e then (if e = e_arc m then (1 : ZMod 2) else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hve : v ∈ e <;> simp [z_chain, hve]
        rw [hDist, hCollapseEdge c_star v hc_star_edge, Finset.sum_comm]
        have hArcSums :
            (∑ m ∈ Finset.range L, ∑ e ∈ E_K,
              if v ∈ e then (if e = e_arc m then (1 : ZMod 2) else 0) else 0) =
            (∑ m ∈ Finset.range L, if v ∈ e_arc m then (1 : ZMod 2) else 0) :=
          Finset.sum_congr rfl fun m _ => hCollapseEdge (e_arc m) v (he_arc_edge m)
        rw [hArcSums]
        let g : ℕ → ZMod 2 := fun t => if v = z_v t then 1 else 0
        have hc_pair : (if v ∈ c_star then (1 : ZMod 2) else 0) = g 0 + g L :=
          hPairZMod2 (z_v 0) (z_v L) v hz0L_ne
        have ha_pair : (∑ m ∈ Finset.range L, if v ∈ e_arc m then (1 : ZMod 2) else 0) =
            (∑ m ∈ Finset.range L, (g m + g (m + 1))) :=
          Finset.sum_congr rfl fun m _ => hPairZMod2 (z_v m) (z_v (m + 1)) v (hz_step_ne m)
        rw [hc_pair, ha_pair, hTelescopeZMod2 g L]
        exact CharTwo.add_self_eq_zero (g 0 + g L)
      obtain ⟨c, hc_bdry⟩ := hF2.1 z_chain hz_closed
      have hEvalBdry : ∀ (e_b τ : Finset (Fin N)),
          e_b ∈ surf2BdryEdges N tris → τ ∈ tris → e_b ⊆ τ → z_chain e_b = c τ := by
        intro e_b τ he_b hτ he_sub
        have he_b_edge : e_b ∈ E_K := (Finset.mem_filter.mp he_b).1
        rw [hc_bdry e_b he_b_edge]
        obtain ⟨f₀, _, _, hf₀_uniq⟩ := hBdryUniqueTri e_b he_b
        have hτ_eq : τ = f₀ := hf₀_uniq τ hτ he_sub
        have hSumCongr : (∑ f ∈ tris.toFinset, if e_b ⊆ f then c f else 0) =
            (∑ f ∈ tris.toFinset, if f = τ then c f else 0) := by
          refine Finset.sum_congr rfl fun f hf_fin => ?_
          have hf_mem : f ∈ tris := List.mem_toFinset.mp hf_fin
          have hiff : e_b ⊆ f ↔ f = τ := by
            constructor
            · intro hsub
              exact (hf₀_uniq f hf_mem hsub).trans hτ_eq.symm
            · rintro rfl
              exact he_sub
          by_cases h : e_b ⊆ f
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun heq => h (hiff.mpr heq))]
        rw [hSumCongr, Finset.sum_ite_eq' tris.toFinset τ c]
        simp [List.mem_toFinset.mpr hτ]
      have he0_sub_τ₀ : e_arc 0 ⊆ τ₀ := by
        intro x hx
        rw [hτ₀_eq]
        dsimp only [e_arc] at hx
        rw [hz0_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      have hc_τ₀ : c τ₀ = 1 := by
        rw [← hEvalBdry (e_arc 0) τ₀ (he_arc_bdry 0) hτ₀_mem he0_sub_τ₀]
        have hne_c : e_arc 0 ≠ c_star := fun heq =>
          hc_star_not_bdry (heq ▸ he_arc_bdry 0)
        have hSum1 : (∑ m ∈ Finset.range L, if e_arc 0 = e_arc m then (1 : ZMod 2) else 0) =
            (∑ m ∈ Finset.range L, if m = 0 then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun m hm_range => ?_
          have hm_lt : m < L := Finset.mem_range.mp hm_range
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hne_m : e_arc 0 ≠ e_arc m := by
              intro heq_arc
              let k_m : Fin cyc.length := ⟨(u₀ + m) % cyc.length, Nat.mod_lt _ hM_pos⟩
              have hkm_next : (k_m.val + 1) % cyc.length = (u₀ + (m + 1)) % cyc.length := by
                dsimp only [k_m]
                rw [Nat.mod_add_mod, Nat.add_assoc]
              have hEq0 : e_arc 0 =
                  ({cyc[u₀]'hu₀, cyc[(u₀ + 1) % cyc.length]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) := by
                dsimp only [e_arc]
                rw [hz0_eq]
              have hEqM : e_arc m =
                  ({cyc[k_m.val]'k_m.isLt,
                    cyc[(k_m.val + 1) % cyc.length]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) := by
                dsimp only [e_arc, z_v]
                rw [hIdxCongr ((u₀ + (m + 1)) % cyc.length) ((k_m.val + 1) % cyc.length)
                  (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hkm_next.symm]
              rw [hEq0, hEqM] at heq_arc
              have hk_eq : (⟨u₀, hu₀⟩ : Fin cyc.length) = k_m :=
                hBdry.1 ⟨u₀, hu₀⟩ k_m heq_arc
              have hval_eq : u₀ = (u₀ + m) % cyc.length := congrArg Fin.val hk_eq
              rcases hModVal (u₀ + m) (by omega) with ⟨_, hmod⟩ | ⟨_, hmod⟩ <;>
                rw [hmod] at hval_eq <;> omega
            simp [hm0, hne_m]
        dsimp only [z_chain]
        rw [if_neg hne_c, hSum1, Finset.sum_ite_eq' (Finset.range L) 0 (fun _ => (1 : ZMod 2))]
        simp [show 0 < L by omega]
      have hw₀_sub : ∃ m : ℕ, m ≤ L ∧ w₀ = z_v m := by
        by_contra hNotSub
        push_neg at hNotSub
        have hz_w₀ : ∀ e : Finset (Fin N), w₀ ∈ e → z_chain e = 0 := by
          intro e hw_e
          have hne_c : e ≠ c_star := by
            rintro rfl
            simp only [c_star, Finset.mem_insert, Finset.mem_singleton] at hw_e
            rcases hw_e with hw0 | hwL
            · exact hNotSub 0 (by omega) hw0
            · exact hNotSub L le_rfl hwL
          have hSum0 : (∑ m ∈ Finset.range L, if e = e_arc m then (1 : ZMod 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm_range => ?_
            have hm_lt : m < L := Finset.mem_range.mp hm_range
            have hne_m : e ≠ e_arc m := by
              rintro rfl
              simp only [e_arc, Finset.mem_insert, Finset.mem_singleton] at hw_e
              rcases hw_e with hwm | hwm1
              · exact hNotSub m (by omega) hwm
              · exact hNotSub (m + 1) (by omega) hwm1
            simp [hne_m]
          dsimp only [z_chain]
          rw [if_neg hne_c, hSum0, add_zero]
        have hw₀_in_τ₀ : w₀ ∈ τ₀ := by rw [hτ₀_eq]; simp
        have hw₀_surf : w₀ ∈ surf2Verts N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, τ₀, hτ₀_mem, hw₀_in_τ₀⟩
        have hLinkConst := hF2.2 c w₀ hw₀_surf (by
          intro e he_edge _ hw_e
          rw [← hc_bdry e he_edge, hz_w₀ e hw_e])
        obtain ⟨e_bdry, he_bdry, hw₀_ebdry⟩ := (hWalk.2.2.1 w₀).mp hw₀_cyc
        obtain ⟨τ_bdry, hτ_bdry_mem, he_sub_τbdry, _⟩ := hBdryUniqueTri e_bdry he_bdry
        have hw₀_in_τbdry : w₀ ∈ τ_bdry := he_sub_τbdry hw₀_ebdry
        have hc_τbdry : c τ_bdry = 0 := by
          rw [← hEvalBdry e_bdry τ_bdry he_bdry hτ_bdry_mem he_sub_τbdry]
          exact hz_w₀ e_bdry hw₀_ebdry
        have hEq10 : c τ₀ = c τ_bdry :=
          hLinkConst τ₀ hτ₀_mem τ_bdry hτ_bdry_mem hw₀_in_τ₀ hw₀_in_τbdry
        rw [hc_τ₀, hc_τbdry] at hEq10
        exact absurd hEq10 (by decide)
      obtain ⟨m, hmL, hw₀_eq⟩ := hw₀_sub
      have hm_ne0 : m ≠ 0 := by
        rintro rfl
        exact hw₀_ne0 (hw₀_eq.trans hz0_eq)
      have hm_ne1 : m ≠ 1 := by
        rintro rfl
        exact hw₀_ne1 hw₀_eq
      refine ⟨τ₀, m, hτ₀_mem, by omega, hmL, ?_⟩
      rwa [hw₀_eq] at hτ₀_eq
    have hModNonAdj : ∀ (k₁ d : ℕ) (hk₁ : k₁ < cyc.length),
        2 ≤ d → d + 2 ≤ cyc.length →
        cyc[k₁]'hk₁ ≠ cyc[(k₁ + d) % cyc.length]'(Nat.mod_lt _ hM_pos) ∧
        ({cyc[k₁]'hk₁, cyc[(k₁ + d) % cyc.length]'(Nat.mod_lt _ hM_pos)} :
          Finset (Fin N)) ∉ surf2BdryEdges N tris := by
      intro k₁ d hk₁ h2d hdM
      let k₂ : ℕ := (k₁ + d) % cyc.length
      have hk₂ : k₂ < cyc.length := Nat.mod_lt _ hM_pos
      have hk₂_next : (k₂ + 1) % cyc.length = (k₁ + d + 1) % cyc.length := by
        dsimp only [k₂]
        rw [Nat.mod_add_mod]
      have hk12_ne : k₁ ≠ k₂ := by
        dsimp only [k₂]
        rcases hModVal (k₁ + d) (by omega) with ⟨_, hmod⟩ | ⟨_, hmod⟩ <;>
          rw [hmod] <;> omega
      have hk_not_adj1 : k₂ ≠ (k₁ + 1) % cyc.length := by
        dsimp only [k₂]
        rcases hModVal (k₁ + d) (by omega) with ⟨_, hmod1⟩ | ⟨_, hmod1⟩ <;>
          rcases hModVal (k₁ + 1) (by omega) with ⟨_, hmod2⟩ | ⟨_, hmod2⟩ <;>
          rw [hmod1, hmod2] <;> omega
      have hk_not_adj2 : k₁ ≠ (k₂ + 1) % cyc.length := by
        rw [hk₂_next]
        rcases hModVal (k₁ + d + 1) (by omega) with ⟨_, hmod⟩ | ⟨_, hmod⟩ <;>
          rw [hmod] <;> omega
      refine ⟨?_, ?_⟩
      · intro heq
        exact hk12_ne (hWalk.2.1.getElem_inj_iff.mp heq)
      · intro hbdry
        rcases (hPair k₁ k₂ hk₁ hk₂ hk12_ne).mp hbdry with h1 | h2
        · exact hk_not_adj1 h1
        · exact hk_not_adj2 h2
    have hSubarcEar : ∀ (u₀ K : ℕ) (hu₀ : u₀ < cyc.length),
        2 ≤ K → K + 2 ≤ cyc.length →
        ({cyc[u₀]'hu₀, cyc[(u₀ + K) % cyc.length]'(Nat.mod_lt _ hM_pos)} :
          Finset (Fin N)) ∈ surf2Edges N tris \ surf2BdryEdges N tris →
        ∃ (a : ℕ) (f₀ : Finset (Fin N)),
          a + 2 ≤ K ∧
          f₀ ∈ tris ∧
          f₀ = ({cyc[((u₀ + a + 1) % cyc.length + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ hM_pos),
                 cyc[(u₀ + a + 1) % cyc.length]'(Nat.mod_lt _ hM_pos),
                 cyc[((u₀ + a + 1) % cyc.length + 1) % cyc.length]'(Nat.mod_lt _ hM_pos)} :
                  Finset (Fin N)) := by
      intro u₀ K hu₀ h2K hKM hc_init
      let z : ℕ → Fin N := fun t => cyc[(u₀ + t) % cyc.length]'(Nat.mod_lt _ hM_pos)
      have hz0 : z 0 = cyc[u₀]'hu₀ :=
        hIdxCongr _ u₀ _ hu₀ (by simp [Nat.mod_eq_of_lt hu₀])
      let P_arc : Finset (ℕ × ℕ) :=
        ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
          (fun p => p.1 < p.2 ∧
            ({z p.1, z p.2} : Finset (Fin N)) ∈ surf2Edges N tris \ surf2BdryEdges N tris)
      have h0K_mem : (0, K) ∈ P_arc := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩, by omega, ?_⟩
        dsimp only
        rw [hz0]
        exact hc_init
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image P_arc (fun p : ℕ × ℕ => p.2 - p.1) ⟨(0, K), h0K_mem⟩
      obtain ⟨hab_prod, hab_lt, hab_chord⟩ := Finset.mem_filter.mp hab_mem
      have ha_le : a ≤ K := by
        have := (Finset.mem_product.mp hab_prod).1
        rw [Finset.mem_range] at this
        omega
      have hb_le : b ≤ K := by
        have := (Finset.mem_product.mp hab_prod).2
        rw [Finset.mem_range] at this
        omega
      let L : ℕ := b - a
      have haL : a + L = b := by omega
      let u_star : ℕ := (u₀ + a) % cyc.length
      have hu_star : u_star < cyc.length := Nat.mod_lt _ hM_pos
      have hz_shift : ∀ t : ℕ,
          cyc[(u_star + t) % cyc.length]'(Nat.mod_lt _ hM_pos) = z (a + t) := by
        intro t
        refine hIdxCongr _ _ _ _ ?_
        dsimp only [u_star]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have h2L : 2 ≤ L := by
        by_contra hlt2
        have hL1 : L = 1 := by omega
        have hb_eq : b = a + 1 := by omega
        have hza1 : cyc[(u_star + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) = z b := by
          rw [hz_shift 1, hb_eq]
        have hbdry_ab : ({z a, z b} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
          rw [← hza1]
          exact hWalk.2.2.2 ⟨u_star, hu_star⟩
        exact (Finset.mem_sdiff.mp hab_chord).2 hbdry_ab
      have hLM : L < cyc.length := by omega
      have hc_ustar :
          ({cyc[u_star]'hu_star, cyc[(u_star + L) % cyc.length]'(Nat.mod_lt _ hM_pos)} :
            Finset (Fin N)) ∈ surf2Edges N tris \ surf2BdryEdges N tris := by
        rw [hz_shift L, haL]
        exact hab_chord
      obtain ⟨f₀, m, hf₀_mem, hm2, hmL, hf₀_eq⟩ :=
        hTrapGen u_star L hu_star h2L hLM hc_ustar
      have hf₀_z : f₀ = ({z a, z (a + 1), z (a + m)} : Finset (Fin N)) := by
        rw [hf₀_eq, hz_shift 1, hz_shift m]
      have hm_eq_L : m = L := by
        by_contra hm_ne
        have hm_lt : m < L := by omega
        obtain ⟨hne_am, hnot_bdry_am⟩ :=
          hModNonAdj u_star m hu_star hm2 (by omega)
        rw [hz_shift m] at hne_am hnot_bdry_am
        have hsub_am : ({z a, z (a + m)} : Finset (Fin N)) ⊆ f₀ := by
          rw [hf₀_z]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        have hmem_am : (a, a + m) ∈ P_arc := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega, ?_⟩
          · rw [Finset.mem_range]; omega
          · rw [Finset.mem_range]; omega
          · exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne_am, f₀, hf₀_mem, hsub_am⟩,
               hnot_bdry_am⟩
        have hmin_le := hab_min (a, a + m) hmem_am
        dsimp only at hmin_le
        omega
      have hL2 : L = 2 := by
        by_contra hL_ne2
        have h2_lt_L : 2 < L := by omega
        let d : ℕ := L - 1
        let u1 : ℕ := (u₀ + (a + 1)) % cyc.length
        have hu1 : u1 < cyc.length := Nat.mod_lt _ hM_pos
        have hu1_shift : cyc[(u1 + d) % cyc.length]'(Nat.mod_lt _ hM_pos) = z b := by
          refine hIdxCongr _ _ _ _ ?_
          dsimp only [u1]
          rw [Nat.mod_add_mod]
          have : u₀ + (a + 1) + d = u₀ + b := by omega
          rw [this]
        obtain ⟨hne_1b, hnot_bdry_1b⟩ :=
          hModNonAdj u1 d hu1 (by omega) (by omega)
        rw [hu1_shift] at hne_1b hnot_bdry_1b
        have hsub_1b : ({z (a + 1), z b} : Finset (Fin N)) ⊆ f₀ := by
          rw [hf₀_z, hm_eq_L, haL]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hmem_1b : (a + 1, b) ∈ P_arc := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega, ?_⟩
          · rw [Finset.mem_range]; omega
          · rw [Finset.mem_range]; omega
          · exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne_1b, f₀, hf₀_mem, hsub_1b⟩,
               hnot_bdry_1b⟩
        have hmin_le := hab_min (a + 1, b) hmem_1b
        dsimp only at hmin_le
        omega
      have hm2_eq : m = 2 := hm_eq_L.trans hL2
      refine ⟨a, f₀, by omega, hf₀_mem, ?_⟩
      rw [hf₀_z, hm2_eq]
      have hi₀_eq : (u₀ + a + 1) % cyc.length = (u_star + 1) % cyc.length := by
        dsimp only [u_star]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hprev_idx :
          ((u₀ + a + 1) % cyc.length + cyc.length - 1) % cyc.length = u_star := by
        rw [hi₀_eq]
        by_cases hu_lt : u_star + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hu_lt]
          have hsub : u_star + 1 + cyc.length - 1 = u_star + cyc.length := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hu_star]
        · have hu_eq : u_star + 1 = cyc.length := by omega
          rw [hu_eq, Nat.mod_self]
          have hsub : 0 + cyc.length - 1 = u_star := by omega
          rw [hsub, Nat.mod_eq_of_lt hu_star]
      have hcur_idx : (u₀ + a + 1) % cyc.length = (u₀ + (a + 1)) % cyc.length := by
        rw [Nat.add_assoc]
      have hnext_idx :
          ((u₀ + a + 1) % cyc.length + 1) % cyc.length = (u₀ + (a + 2)) % cyc.length := by
        rw [Nat.mod_add_mod]
        have : u₀ + a + 1 + 1 = u₀ + (a + 2) := by omega
        rw [this]
      have hEqPrev :
          cyc[((u₀ + a + 1) % cyc.length + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ hM_pos) = z a :=
        hIdxCongr _ u_star _ hu_star hprev_idx
      have hEqCur : cyc[(u₀ + a + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) = z (a + 1) :=
        hIdxCongr _ _ _ _ hcur_idx
      have hEqNext :
          cyc[((u₀ + a + 1) % cyc.length + 1) % cyc.length]'(Nat.mod_lt _ hM_pos) = z (a + 2) :=
        hIdxCongr _ _ _ _ hnext_idx
      rw [hEqPrev, hEqCur, hEqNext]
    refine ⟨hM4, ?_⟩
    obtain ⟨p₀, q₀, hp₀, hq₀, hpq2, hqpM, hc₀⟩ := hInitChord
    let K₁ : ℕ := q₀ - p₀
    have hK₁_eq : (p₀ + K₁) % cyc.length = q₀ := by
      have hsum : p₀ + K₁ = q₀ := by omega
      rw [hsum, Nat.mod_eq_of_lt hq₀]
    have hc₁ : ({cyc[p₀]'hp₀, cyc[(p₀ + K₁) % cyc.length]'(Nat.mod_lt _ hM_pos)} :
        Finset (Fin N)) ∈ surf2Edges N tris \ surf2BdryEdges N tris := by
      rw [hIdxCongr _ q₀ _ hq₀ hK₁_eq]
      exact hc₀
    obtain ⟨a₁, f₁, ha₁_le, hf₁_mem, hf₁_eq⟩ :=
      hSubarcEar p₀ K₁ hp₀ (by omega) (by omega) hc₁
    let K₂ : ℕ := p₀ + cyc.length - q₀
    have hK₂_eq : (q₀ + K₂) % cyc.length = p₀ := by
      have hsum : q₀ + K₂ = p₀ + cyc.length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hp₀]
    have hc₂ : ({cyc[q₀]'hq₀, cyc[(q₀ + K₂) % cyc.length]'(Nat.mod_lt _ hM_pos)} :
        Finset (Fin N)) ∈ surf2Edges N tris \ surf2BdryEdges N tris := by
      rw [hIdxCongr _ p₀ _ hp₀ hK₂_eq, Finset.pair_comm]
      exact hc₀
    obtain ⟨a₂, f₂, ha₂_le, hf₂_mem, hf₂_eq⟩ :=
      hSubarcEar q₀ K₂ hq₀ (by omega) (by omega) hc₂
    let i₁ : Fin cyc.length := ⟨(p₀ + a₁ + 1) % cyc.length, Nat.mod_lt _ hM_pos⟩
    let i₂ : Fin cyc.length := ⟨(q₀ + a₂ + 1) % cyc.length, Nat.mod_lt _ hM_pos⟩
    have hi₁_val : i₁.val = p₀ + a₁ + 1 := by
      dsimp only [i₁]
      exact Nat.mod_eq_of_lt (by omega)
    have hne : i₁ ≠ i₂ := by
      intro heq
      have hval : i₁.val = i₂.val := congrArg Fin.val heq
      rw [hi₁_val] at hval
      dsimp only [i₂] at hval
      rcases hModVal (q₀ + a₂ + 1) (by omega) with ⟨_, hmod⟩ | ⟨_, hmod⟩ <;>
        rw [hmod] at hval <;> omega
    exact ⟨i₁, i₂, f₁, f₂, hne, hf₁_mem, hf₁_eq, hf₂_mem, hf₂_eq⟩

