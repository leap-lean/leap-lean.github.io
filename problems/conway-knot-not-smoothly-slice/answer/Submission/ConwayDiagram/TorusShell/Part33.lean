import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part85
import Submission.ConwayDiagram.SharedPL.Part86
import Submission.ConwayDiagram.SharedPL.Part88
import Submission.ConwayDiagram.TorusShell.Part32

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem handle_rim_excision_and_barycentric_cap_surgery (V_out O_sub : Set R3)
    (β_out β_in Φ_col E_Δ : R3 → R3)
    (c r₀ r₁ r₁' r₂' r₂ r₃ : ℝ)
    (S K_ext : List AnnTri3)
    (M_K O_B : Set R3)
    (hr₀_lo : 39 / 128 < r₀)
    (hr₀_r₁ : r₀ < r₁)
    (hr₁_r₁' : r₁ < r₁')
    (hr₁'_r₂' : r₁' < r₂')
    (hr₂'_r₂ : r₂' < r₂)
    (hr₂_r₃ : r₂ < r₃)
    (hr₃_hi : r₃ < 57 / 128) :
    let W_mid := annSubShell V_out O_sub Φ_col
    let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
    IsCompact V_out →
    IsOpen O_sub →
    ContinuousOn Φ_col (V_out \ O_sub) →
    IsOrientedTriSurf2 S →
    IsOrientedTriSurf2 K_ext →
    annSurfCarrier S ⊆ W_core →
    annSurfCarrier S ⊆ M_K \ interior M_K →
    annSurfCarrier K_ext ⊆
      {y : R3 | y ∈ W_mid ∧ (plTorusDist (Φ_col y) ≤ r₁ ∨ r₂ ≤ plTorusDist (Φ_col y))} →
    annSurfCarrier S ∩ annSurfCarrier K_ext = annBdryCarrier S →
    (∀ y ∈ annBdryCarrier S, plTorusDist (Φ_col y) = r₁ ∨ plTorusDist (Φ_col y) = r₂) →
    (∀ t ∈ K_ext, (annTriSet t ∩ annBdryCarrier S).Nonempty →
      ∀ y ∈ annTriSet t, r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃) →
    (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext →
      IsClosed C → IsClosed (annSurfCarrier K_ext \ C) →
      (C ∩ annBdryCarrier (S ++ K_ext)).Nonempty) →
    IsCollarAlignedSurf W_mid β_out β_in Φ_col c (S ++ K_ext) →
    M_K ⊆ W_core →
    (∀ y ∈ interior M_K, r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂) →
    O_B ∩ (M_K \ interior M_K) =
      {y : R3 | y ∈ annSurfCarrier S ∧ r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} →
    (∀ α : ℝ → R3, ContinuousOn α (Set.Icc 0 1) → α 0 = α 1 →
      Set.MapsTo α (Set.Icc 0 1) (O_B ∩ (M_K \ interior M_K)) →
      IsNullhomotopicLoopIn (annSurfCarrier S) α →
      IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α) →
    IsPiecewiseAffineMapOn (closedCube3 1) E_Δ →
    Set.InjOn E_Δ (closedCube3 1) →
    E_Δ '' closedCube3 1 ⊆ M_K →
    (∀ x ∈ closedCube3 1, E_Δ x ∈ M_K \ interior M_K ↔ max (|x 0|) (|x 1|) = 1) →
    (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_Δ x ∈ O_B ∩ (M_K \ interior M_K)) →
    ¬ IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) (cubeRimLoop E_Δ) →
    ∃ (K_rem D_pos D_neg : List AnnTri3) (P_pos P_neg : List R3),
      IsSurgeredSurfSplit W_mid Φ_col r₀ r₃ (S ++ K_ext) S K_rem D_pos D_neg P_pos P_neg :=
by
  classical
  intro W_mid W_core _hComp_V _hOpen_Osub _hCont_Φcol
    hOri_S hOri_Kext hSub_S_Wcore hSub_S_bdry hSub_Kext
    hInter_S_Kext _hBdryR_S hAdj_Kext hClopen_Kext hSurf_pre
    hMK_sub_Wcore hInt_MK hOB_eq hLift_OB
    hPA_E hInj_E hSub_E_MK hBdry_E hRim_OB hEss_OB

  have hCont_E : ContinuousOn E_Δ (closedCube3 1) := hPA_E.1
  have hOri_pre : IsOrientedTriSurf2 (S ++ K_ext) := hSurf_pre.2.2.1
  have hConn_pre : IsPreconnected (annSurfCarrier (S ++ K_ext)) := hSurf_pre.2.2.2.1
  have hSub_pre_Wmid : annSurfCarrier (S ++ K_ext) ⊆ W_mid := hSurf_pre.2.2.2.2.1

  have hCar_append : ∀ A B : List AnnTri3,
      annSurfCarrier (A ++ B) = annSurfCarrier A ∪ annSurfCarrier B := by
    intro A B
    ext z
    simp only [annSurfCarrier, List.mem_append, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht | ht, hz⟩
      · exact Or.inl ⟨t, ht, hz⟩
      · exact Or.inr ⟨t, ht, hz⟩
    · rintro (⟨t, ht, hz⟩ | ⟨t, ht, hz⟩)
      · exact ⟨t, Or.inl ht, hz⟩
      · exact ⟨t, Or.inr ht, hz⟩

  have hVert_in_Car : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K → v ∈ annSurfCarrier K := by
    intro K v hv
    dsimp only [annSurfVerts] at hv
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hv
    rcases hv with ⟨t, ht, hvt⟩
    refine ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt
    rcases hvt with rfl | rfl | rfl <;> simp

  have hClosed_Car : ∀ K : List AnnTri3, IsClosed (annSurfCarrier K) := by
    intro K
    suffices hComp : IsCompact (annSurfCarrier K) from hComp.isClosed
    induction K with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEmpty]
      exact isCompact_empty
    | cons t ts ih =>
      have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hCons]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_cube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hComp_rimDom : IsCompact sreCubeRimSet := by
    refine IsCompact.of_isClosed_subset hComp_cube1 ?_ (fun _ hx => hx.1)
    exact hClosed_cube1.inter
      (isClosed_eq ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const)
  have hClosed_RimImg : IsClosed (E_Δ '' sreCubeRimSet) :=
    (hComp_rimDom.image_of_continuousOn (hCont_E.mono fun _ hx => hx.1)).isClosed

  
  have hWcore_bounds : ∀ y ∈ W_core,
      y ∈ W_mid ∧
      r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃ ∧
      39 / 128 < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < 57 / 128 := by
    rintro y ⟨hyV, hr1, hr2⟩
    refine ⟨⟨hyV, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩

  have hWcore_sub_Wmid : W_core ⊆ W_mid := fun y hy => (hWcore_bounds y hy).1
  have hE_in_Wcore : E_Δ '' closedCube3 1 ⊆ W_core := hSub_E_MK.trans hMK_sub_Wcore

  have hDisj_E_Kext : Disjoint (E_Δ '' closedCube3 1) (annSurfCarrier K_ext) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hzK
    have hge_or_le := (hSub_Kext hzK).2
    by_cases hm : max (|x 0|) (|x 1|) = 1
    · have hmem := hRim_OB x hx hm
      rw [hOB_eq] at hmem
      rcases hmem with ⟨_, hr1'_lt, hr2'_gt⟩
      rcases hge_or_le with hle1 | hge2 <;> linarith
    · have hx_MK : E_Δ x ∈ M_K := hSub_E_MK ⟨x, hx, rfl⟩
      have hx_int : E_Δ x ∈ interior M_K := by
        by_contra hn_int
        exact hm ((hBdry_E x hx).mp ⟨hx_MK, hn_int⟩)
      obtain ⟨hr1_lt, hr2_gt⟩ := hInt_MK (E_Δ x) hx_int
      rcases hge_or_le with hle1 | hge2 <;> linarith

  have hDisj_E_bdryS : Disjoint (E_Δ '' closedCube3 1) (annBdryCarrier S) := by
    rw [← hInter_S_Kext]
    exact hDisj_E_Kext.mono_right Set.inter_subset_right

  have hDisj_rim_bdryS : Disjoint (E_Δ '' sreCubeRimSet) (annBdryCarrier S) :=
    hDisj_E_bdryS.mono_left (Set.image_mono fun _ hx => hx.1)

  have hInter_E_S :
      (E_Δ '' closedCube3 1) ∩ annSurfCarrier S = E_Δ '' sreCubeRimSet := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hzS⟩
      exact ⟨x, ⟨hx, (hBdry_E x hx).mp (hSub_S_bdry hzS)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
      have hmem := hRim_OB x hx hm
      rw [hOB_eq] at hmem
      exact ⟨⟨x, hx, rfl⟩, hmem.1⟩

  have hRim_in_S : E_Δ '' sreCubeRimSet ⊆ annSurfCarrier S := by
    rw [← hInter_E_S]
    exact Set.inter_subset_right

  have hSqPerim_max : ∀ s : ℝ, max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul]
    set u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu_lo : 0 ≤ u := by
      have hfl := Int.floor_le (s / 8)
      dsimp only [u]; linarith
    have hu_hi : u < 8 := by
      have hfl := Int.lt_floor_add_one (s / 8)
      dsimp only [u]; linarith
    by_cases h2 : u < 2
    · rw [if_pos h2]; dsimp only
      have habs : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_one]; exact max_eq_left habs
    · rw [if_neg h2]
      by_cases h4 : u < 4
      · rw [if_pos h4]; dsimp only
        have habs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_one]; exact max_eq_right habs
      · rw [if_neg h4]
        by_cases h6 : u < 6
        · rw [if_pos h6]; dsimp only
          have habs : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [abs_neg, abs_one]; exact max_eq_left habs
        · rw [if_neg h6]; dsimp only
          have habs : |-7 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [abs_neg, abs_one]; exact max_eq_right habs

  have hSqPerim_Ico : ∀ t : ℝ, 0 ≤ t → t < 1 →
      sqPerimParam 1 (8 * t) =
        if 8 * t < 2 then (1, -1 + 8 * t)
        else if 8 * t < 4 then (3 - 8 * t, 1)
        else if 8 * t < 6 then (-1, 5 - 8 * t)
        else (-7 + 8 * t, -1) := by
    intro t ht0 ht1
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hdiv : (8 * t) / 8 = t := by ring
    have hfl : Int.floor ((8 * t) / 8) = 0 := by
      rw [hdiv, Int.floor_eq_iff]
      norm_num
      exact ⟨ht0, ht1⟩
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul, hfl, Int.cast_zero, mul_zero, sub_zero]

  have hSqPerim_0 : sqPerimParam 1 (8 * 0) = (1, -1) := by
    rw [hSqPerim_Ico 0 le_rfl zero_lt_one]
    norm_num

  have hSqPerim_1 : sqPerimParam 1 (8 * 1) = (1, -1) := by
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul]
    rw [show (8 : ℝ) / 8 = 1 by norm_num, Int.floor_one]
    norm_num

  have hCont_sq : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) 1) := by
    have hF0 : Continuous (fun t : ℝ => ((1 : ℝ), -1 + 8 * t)) :=
      continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
    have hF1 : Continuous (fun t : ℝ => (3 - 8 * t, (1 : ℝ))) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const
    have hF2 : Continuous (fun t : ℝ => ((-1 : ℝ), 5 - 8 * t)) :=
      continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
    have hF3 : Continuous (fun t : ℝ => (-7 + 8 * t, (-1 : ℝ))) :=
      (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
    have hC0 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) (1 / 4)) := by
      refine hF0.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rw [hSqPerim_Ico t ht0 (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num
    have hC1 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
        (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
      refine hF1.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rw [hSqPerim_Ico t (by linarith) (by linarith)]
      rw [if_neg (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num
    have hC2 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
        (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
      refine hF2.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rw [hSqPerim_Ico t (by linarith) (by linarith)]
      rw [if_neg (by linarith), if_neg (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num
    have hC3 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t))
        (Set.Icc (3 / 4 : ℝ) 1) := by
      refine hF3.continuousOn.congr ?_
      rintro t ⟨ht0, ht1⟩
      dsimp only
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [hSqPerim_Ico t (by linarith) hlt,
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      · rw [hSqPerim_1]; norm_num
    have hU : Set.Icc (0 : ℝ) 1 =
        ((Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∪
          Set.Icc (1 / 2 : ℝ) (3 / 4)) ∪ Set.Icc (3 / 4 : ℝ) 1 := by
      ext t
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨h0, h1⟩
        rcases le_total t (1 / 4) with h_a | h_a
        · exact Or.inl (Or.inl (Or.inl ⟨h0, h_a⟩))
        · rcases le_total t (1 / 2) with h_b | h_b
          · exact Or.inl (Or.inl (Or.inr ⟨h_a, h_b⟩))
          · rcases le_total t (3 / 4) with h_c | h_c
            · exact Or.inl (Or.inr ⟨h_b, h_c⟩)
            · exact Or.inr ⟨h_c, h1⟩
      · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;>
          exact ⟨by linarith, by linarith⟩
    rw [hU]
    have h01 := hC0.union_of_isClosed hC1 isClosed_Icc isClosed_Icc
    have h012 := h01.union_of_isClosed hC2 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    exact h012.union_of_isClosed hC3
      ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc

  let liftXY0 : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 q.1 q.2 0
  have hCont_liftXY0 : Continuous liftXY0 := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  let γ_dom : ℝ → R3 := fun t => liftXY0 (sqPerimParam 1 (8 * t))
  have hγdom_rim : ∀ t : ℝ, γ_dom t ∈ closedCube3 1 ∧ max (|γ_dom t 0|) (|γ_dom t 1|) = 1 := by
    intro t
    have hm := hSqPerim_max (8 * t)
    have h0 : γ_dom t 0 = (sqPerimParam 1 (8 * t)).1 := rfl
    have h1 : γ_dom t 1 = (sqPerimParam 1 (8 * t)).2 := rfl
    have h2 : γ_dom t 2 = 0 := rfl
    refine ⟨fun i => ?_, by rw [h0, h1]; exact hm⟩
    fin_cases i
    · change |γ_dom t 0| ≤ 1
      rw [h0]
      exact le_trans (le_max_left _ _) (le_of_eq hm)
    · change |γ_dom t 1| ≤ 1
      rw [h1]
      exact le_trans (le_max_right _ _) (le_of_eq hm)
    · change |γ_dom t 2| ≤ 1; rw [h2, abs_zero]; norm_num

  have hCont_rim : ContinuousOn (cubeRimLoop E_Δ) (Set.Icc (0 : ℝ) 1) :=
    hCont_E.comp (hCont_liftXY0.comp_continuousOn hCont_sq) (fun t _ => (hγdom_rim t).1)

  have hPer_rim : cubeRimLoop E_Δ 0 = cubeRimLoop E_Δ 1 := by
    dsimp only [cubeRimLoop]
    rw [hSqPerim_0, hSqPerim_1]

  have hMaps_rim : Set.MapsTo (cubeRimLoop E_Δ) (Set.Icc (0 : ℝ) 1) (O_B ∩ (M_K \ interior M_K)) :=
    fun t _ => hRim_OB (γ_dom t) (hγdom_rim t).1 (hγdom_rim t).2

  have hEss_rim : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (cubeRimLoop E_Δ) :=
    fun hNull => hEss_OB (hLift_OB (cubeRimLoop E_Δ) hCont_rim hPer_rim hMaps_rim hNull)

  
  obtain ⟨T_top, T_rim, T_bot, Λ_rim,
      hNe_top, hNe_bot, hOri_top, hOri_rim, hOri_bot, hConn_top, hConn_bot,
      hCar_top, hCar_bot, hCar_rim, hBdry_top, hBdry_bot, _hBdry_rim,
      hChi_top, hChi_bot, hAff_E, hRim_tri_S, hBij_Λ, hBdry_Λ, hAff_Λ⟩ :=
    cube_rim_and_caps_plane_subdiv_and_frame_unfold
      cut_surf_by_planes_preserves_surf_and_chi
      E_Δ S hPA_E hInj_E hOri_S hRim_in_S

  let V_pin : List R3 := annSurfVerts (T_top ++ T_rim ++ T_bot)
  have hPin_top : ∀ u ∈ annSurfVerts T_top, u ∈ sreCubeCapBdry 1 → u ∈ V_pin := by
    intro u hu _
    dsimp only [V_pin, annSurfVerts] at hu ⊢
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hu ⊢
    rcases hu with ⟨τ, hτ, huτ⟩
    exact ⟨τ, by simp [hτ], huτ⟩
  have hPin_bot : ∀ u ∈ annSurfVerts T_bot, u ∈ sreCubeCapBdry (-1) → u ∈ V_pin := by
    intro u hu _
    dsimp only [V_pin, annSurfVerts] at hu ⊢
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hu ⊢
    rcases hu with ⟨τ, hτ, huτ⟩
    exact ⟨τ, by simp [hτ], huτ⟩

  have hAff_top : ∀ τ ∈ T_top, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ) :=
    fun τ hτ => hAff_E τ (by simp [hτ])
  have hAff_rim : ∀ τ ∈ T_rim, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ) :=
    fun τ hτ => hAff_E τ (by simp [hτ])
  have hAff_bot : ∀ τ ∈ T_bot, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ) :=
    fun τ hτ => hAff_E τ (by simp [hτ])

  
  obtain ⟨S_rem, B_S₁, B_seam_pos, B_seam_neg,
      hOri_Srem, hChi_Srem, hSub_Srem_S, hCar_S_split, hInter_Srem_rim,
      hPerm_Srem, hNodup_BS1, hCar_BS1, hVerts_BS1, hDisjOpen_BS1,
      hSub_BS1, hCent_Srem, hSeam_pos, hSeam_neg⟩ :=
    core_surf_rim_band_excision_and_oriented_bdry_subedges
      cut_surf_by_planes_preserves_surf_and_chi
      planar_square_frame_tri_surf_zero_chi
      E_Δ Λ_rim S T_rim V_pin
      hInj_E hDisj_rim_bdryS hOri_S hOri_rim hCar_rim
      hAff_rim hRim_tri_S hBij_Λ hBdry_Λ hAff_Λ

  
  obtain ⟨D_pos₁, U_pos, Q_pos,
      hNe_Dpos1, hOri_Dpos1, hConn_Dpos1, hChi_Dpos1, hCar_Dpos1, hBdry_Dpos1,
      hLen_Upos, _hNodup_Upos, hMem_Upos, hSort_Upos, hCorners_Upos, hAff_Upos,
      hQpos_cases, hLen_Qpos, hNodup_Qpos, hBdry_Qpos, hSeam_Qpos⟩ :=
    cap_bdry_one_edge_split_and_cycle_pushforward E_Δ 1 T_top V_pin B_seam_pos
      (Or.inl rfl) hCont_E hInj_E hNe_top hOri_top hConn_top hCar_top hBdry_top hChi_top
      hAff_top hPin_top hSeam_pos

  obtain ⟨D_neg₁, U_neg, Q_neg,
      hNe_Dneg1, hOri_Dneg1, hConn_Dneg1, hChi_Dneg1, hCar_Dneg1, hBdry_Dneg1,
      hLen_Uneg, _hNodup_Uneg, hMem_Uneg, hSort_Uneg, hCorners_Uneg, hAff_Uneg,
      hQneg_cases, hLen_Qneg, hNodup_Qneg, hBdry_Qneg, hSeam_Qneg⟩ :=
    cap_bdry_one_edge_split_and_cycle_pushforward E_Δ (-1) T_bot V_pin B_seam_neg
      (Or.inr rfl) hCont_E hInj_E hNe_bot hOri_bot hConn_bot hCar_bot hBdry_bot hChi_bot
      hAff_bot hPin_bot hSeam_neg

  
  let P_pos : List R3 := sreMidDoubledCycle Q_pos
  let P_neg : List R3 := sreMidDoubledCycle Q_neg

  have hEss_Ppos : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_pos) :=
    square_perim_mid_doubled_loop_essential_transfer E_Δ (annSurfCarrier S) 1 U_pos Q_pos
      (Or.inl rfl) hCont_E hRim_in_S hEss_rim
      hLen_Upos hMem_Upos hSort_Upos hCorners_Upos hAff_Upos hQpos_cases

  have hEss_Pneg : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_neg) :=
    square_perim_mid_doubled_loop_essential_transfer E_Δ (annSurfCarrier S) (-1) U_neg Q_neg
      (Or.inr rfl) hCont_E hRim_in_S hEss_rim
      hLen_Uneg hMem_Uneg hSort_Uneg hCorners_Uneg hAff_Uneg hQneg_cases

  
  have hPerm_Srem_Q :
      (annBdryEdges S_rem).Perm
        (B_S₁ ++ compRevCycEdges Q_pos ++ compRevCycEdges Q_neg) :=
    hPerm_Srem.trans (((List.Perm.refl B_S₁).append hSeam_Qpos).append hSeam_Qneg)

  have hCapSub_cube : ∀ c₂ : ℝ, E_Δ '' sreCubeCapSet c₂ ⊆ E_Δ '' closedCube3 1 :=
    fun _ => Set.image_mono fun _ hx => hx.1

  have hDisj_BS1_caps :
      Disjoint {z : R3 | ∃ e ∈ B_S₁, z ∈ segment ℝ e.1 e.2}
        (annSurfCarrier D_pos₁ ∪ annSurfCarrier D_neg₁) := by
    rw [hCar_BS1, hCar_Dpos1, hCar_Dneg1, Set.disjoint_left]
    intro z hz_bdryS hz_caps
    have hz_E : z ∈ E_Δ '' closedCube3 1 := by
      rcases hz_caps with hpos | hneg
      · exact hCapSub_cube 1 hpos
      · exact hCapSub_cube (-1) hneg
    exact Set.disjoint_left.mp hDisj_E_bdryS hz_E hz_bdryS

  have hDisj_caps1 : Disjoint (annSurfCarrier D_pos₁) (annSurfCarrier D_neg₁) := by
    rw [hCar_Dpos1, hCar_Dneg1, Set.disjoint_left]
    rintro _ ⟨x, ⟨hx_c, hx2⟩, rfl⟩ ⟨y, ⟨hy_c, hy2⟩, hEq⟩
    have hxy : x = y := hInj_E hx_c hy_c hEq.symm
    rw [hxy] at hx2
    linarith

  have hInter_Dpos1_Srem :
      annSurfCarrier D_pos₁ ∩ annSurfCarrier S_rem = annBdryCarrier D_pos₁ := by
    rw [hCar_Dpos1, hBdry_Dpos1]
    ext z
    constructor
    · rintro ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, hz_Srem⟩
      have hz_E : E_Δ x ∈ E_Δ '' closedCube3 1 := ⟨x, hx_c, rfl⟩
      have hz_S : E_Δ x ∈ annSurfCarrier S := hSub_Srem_S hz_Srem
      have hz_rim : E_Δ x ∈ E_Δ '' sreCubeRimSet := by
        have hmem : E_Δ x ∈ (E_Δ '' closedCube3 1) ∩ annSurfCarrier S := ⟨hz_E, hz_S⟩
        rwa [hInter_E_S] at hmem
      have hz_inter : E_Δ x ∈ annSurfCarrier S_rem ∩ (E_Δ '' sreCubeRimSet) :=
        ⟨hz_Srem, hz_rim⟩
      rw [hInter_Srem_rim] at hz_inter
      rcases hz_inter with ⟨y, hy_bdry, hy_eq⟩
      rcases hy_bdry with hy_top | hy_bot
      · exact ⟨y, hy_top, hy_eq⟩
      · exfalso
        have hyx : y = x := hInj_E hy_bot.1 hx_c hy_eq
        have hy2 : y 2 = -1 := hy_bot.2.2
        rw [hyx] at hy2
        linarith
    · rintro ⟨x, ⟨hx_c, hxm, hx2⟩, rfl⟩
      refine ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, ?_⟩
      have hmem : E_Δ x ∈ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) :=
        ⟨x, Or.inl ⟨hx_c, hxm, hx2⟩, rfl⟩
      rw [← hInter_Srem_rim] at hmem
      exact hmem.1

  have hInter_Dneg1_Srem :
      annSurfCarrier D_neg₁ ∩ annSurfCarrier S_rem = annBdryCarrier D_neg₁ := by
    rw [hCar_Dneg1, hBdry_Dneg1]
    ext z
    constructor
    · rintro ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, hz_Srem⟩
      have hz_E : E_Δ x ∈ E_Δ '' closedCube3 1 := ⟨x, hx_c, rfl⟩
      have hz_S : E_Δ x ∈ annSurfCarrier S := hSub_Srem_S hz_Srem
      have hz_rim : E_Δ x ∈ E_Δ '' sreCubeRimSet := by
        have hmem : E_Δ x ∈ (E_Δ '' closedCube3 1) ∩ annSurfCarrier S := ⟨hz_E, hz_S⟩
        rwa [hInter_E_S] at hmem
      have hz_inter : E_Δ x ∈ annSurfCarrier S_rem ∩ (E_Δ '' sreCubeRimSet) :=
        ⟨hz_Srem, hz_rim⟩
      rw [hInter_Srem_rim] at hz_inter
      rcases hz_inter with ⟨y, hy_bdry, hy_eq⟩
      rcases hy_bdry with hy_top | hy_bot
      · exfalso
        have hyx : y = x := hInj_E hy_top.1 hx_c hy_eq
        have hy2 : y 2 = 1 := hy_top.2.2
        rw [hyx] at hy2
        linarith
      · exact ⟨y, hy_bot, hy_eq⟩
    · rintro ⟨x, ⟨hx_c, hxm, hx2⟩, rfl⟩
      refine ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, ?_⟩
      have hmem : E_Δ x ∈ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) :=
        ⟨x, Or.inr ⟨hx_c, hxm, hx2⟩, rfl⟩
      rw [← hInter_Srem_rim] at hmem
      exact hmem.1

  obtain ⟨hOri_Ssurg, hOri_Sremsd, hOri_Dpos, hOri_Dneg,
      hChi_Ssurg, hChi_Dpos, hChi_Dneg, hNe_Dpos, hNe_Dneg,
      hConn_Dpos, hConn_Dneg,
      hLen_Ppos, hNodup_Ppos, hBdry_Ppos,
      hLen_Pneg, hNodup_Pneg, hBdry_Pneg,
      hPerm_Sremsd_surg,
      hCar_Sremsd, hCar_Dpos, hCar_Dneg,
      hBdryCar_Dpos, hBdryCar_Dneg, _hBdryCar_Ssurg,
      hDisj_Dpm, hInter_Dpos_Sremsd, hInter_Dneg_Sremsd,
      hVerts_pos_Sremsd, hVerts_neg_Sremsd, hVerts_disj⟩ :=
    barysubdiv_cap_gluing_oriented_surf_and_chi S_rem D_pos₁ D_neg₁ Q_pos Q_neg B_S₁
      hOri_Srem hOri_Dpos1 hOri_Dneg1 hNe_Dpos1 hNe_Dneg1
      hChi_Dpos1 hChi_Dneg1 hConn_Dpos1 hConn_Dneg1
      hLen_Qpos hNodup_Qpos hBdry_Qpos
      hLen_Qneg hNodup_Qneg hBdry_Qneg
      hPerm_Srem_Q hDisj_BS1_caps hDisj_caps1
      hInter_Dpos1_Srem hInter_Dneg1_Srem

  let S_rem_sd : List AnnTri3 := sreBarySubdivSurf S_rem
  let D_pos : List AnnTri3 := sreBarySubdivSurf D_pos₁
  let D_neg : List AnnTri3 := sreBarySubdivSurf D_neg₁
  let S_surg_core : List AnnTri3 := S_rem_sd ++ D_pos ++ D_neg

  
  obtain ⟨hDisj_S_bdryPre, hBdryPre_in_Kext, hChi_pre_add,
      K_ext', hOri_Kext', hCar_Kext', _hBdryCar_Kext', hChi_Kext',
      hPerm_Kext', hTris_Kext'⟩ :=
    localized_kext_interface_bdry_refinement S K_ext B_S₁
      hOri_S hOri_Kext hOri_pre hInter_S_Kext
      hNodup_BS1 hCar_BS1 hVerts_BS1 hDisjOpen_BS1 hSub_BS1

  
  have hCaps_in_E : annSurfCarrier D_pos ∪ annSurfCarrier D_neg ⊆ E_Δ '' closedCube3 1 := by
    rw [hCar_Dpos, hCar_Dneg, hCar_Dpos1, hCar_Dneg1]
    rintro z (hz | hz)
    · exact hCapSub_cube 1 hz
    · exact hCapSub_cube (-1) hz

  have hCent_Srem_X0 :
      ∀ τ ∈ S_rem, triCentroid τ ∉ {z : R3 | ∃ e ∈ B_S₁, z ∈ segment ℝ e.1 e.2} := by
    rw [hCar_BS1]
    exact hCent_Srem

  have hInter_Sremsd_Kext' :
      annSurfCarrier S_rem_sd ∩ annSurfCarrier K_ext' =
        {z : R3 | ∃ e ∈ B_S₁, z ∈ segment ℝ e.1 e.2} := by
    rw [hCar_Sremsd, hCar_Kext', hCar_BS1]
    ext z
    constructor
    · rintro ⟨hz_Sr, hz_Ke⟩
      rw [← hInter_S_Kext]
      exact ⟨hSub_Srem_S hz_Sr, hz_Ke⟩
    · intro hz_bdry
      have hz_SK : z ∈ annSurfCarrier S ∩ annSurfCarrier K_ext := by
        rwa [hInter_S_Kext]
      rcases hz_SK with ⟨hz_S, hz_Ke⟩
      rw [hCar_S_split] at hz_S
      rcases hz_S with hz_Sr | hz_rim
      · exact ⟨hz_Sr, hz_Ke⟩
      · exact False.elim (Set.disjoint_left.mp hDisj_rim_bdryS hz_rim hz_bdry)

  have hDisj_caps_Kext' :
      Disjoint (annSurfCarrier D_pos ∪ annSurfCarrier D_neg) (annSurfCarrier K_ext') := by
    rw [hCar_Kext']
    exact hDisj_E_Kext.mono_left hCaps_in_E

  have hDisj_outer_Ssurg :
      Disjoint {z : R3 | ∃ e ∈ annBdryEdges (S ++ K_ext), z ∈ segment ℝ e.1 e.2}
        (annSurfCarrier S_surg_core) := by
    change Disjoint (annBdryCarrier (S ++ K_ext)) (annSurfCarrier (S_rem_sd ++ D_pos ++ D_neg))
    rw [hCar_append, hCar_append, hCar_Sremsd, Set.disjoint_left]
    intro z hz_bdry hz_core
    rcases hz_core with (hz_Sr | hz_pos) | hz_neg
    · exact Set.disjoint_left.mp hDisj_S_bdryPre (hSub_Srem_S hz_Sr) hz_bdry
    · exact Set.disjoint_left.mp hDisj_E_Kext (hCaps_in_E (Or.inl hz_pos))
        (hBdryPre_in_Kext hz_bdry)
    · exact Set.disjoint_left.mp hDisj_E_Kext (hCaps_in_E (Or.inr hz_neg))
        (hBdryPre_in_Kext hz_bdry)

  obtain ⟨hOri_Ksurg, hOri_Krem, hPerm_Krem, hPerm_Ksurg_outer, hChi_Ksurg_add⟩ :=
    barysubdiv_core_and_localized_ext_seam_gluing
      S_rem D_pos₁ D_neg₁ K_ext' Q_pos Q_neg B_S₁ (annBdryEdges (S ++ K_ext))
      hOri_Srem hOri_Dpos1 hOri_Dneg1
      hLen_Qpos hNodup_Qpos hBdry_Qpos
      hLen_Qneg hNodup_Qneg hBdry_Qneg
      hPerm_Srem_Q hCent_Srem_X0
      hOri_Ssurg hOri_Sremsd hOri_Dpos hOri_Dneg hPerm_Sremsd_surg
      hOri_Kext' hPerm_Kext' hInter_Sremsd_Kext' hDisj_caps_Kext' hDisj_outer_Ssurg

  let K_rem : List AnnTri3 := S_rem_sd ++ K_ext'
  let K_surg : List AnnTri3 := K_rem ++ D_pos ++ D_neg
  let K_pre : List AnnTri3 := S ++ K_ext

  
  have hChi_Ksurg_final : annNegTwoChi K_surg + 4 = annNegTwoChi K_pre := by
    change annNegTwoChi K_surg = annNegTwoChi S_surg_core + annNegTwoChi K_ext' at hChi_Ksurg_add
    change annNegTwoChi S_surg_core + 4 = annNegTwoChi S_rem at hChi_Ssurg
    dsimp only [K_pre]
    linarith [hChi_Ksurg_add, hChi_Ssurg, hChi_Srem, hChi_Kext', hChi_pre_add]

  have hCar_Krem : annSurfCarrier K_rem = annSurfCarrier S_rem ∪ annSurfCarrier K_ext := by
    dsimp only [K_rem]
    rw [hCar_append, hCar_Sremsd, hCar_Kext']

  have hCar_pre_split :
      annSurfCarrier K_pre = annSurfCarrier K_rem ∪ E_Δ '' sreCubeRimSet := by
    dsimp only [K_pre]
    rw [hCar_append, hCar_S_split, hCar_Krem]
    ext z
    simp only [Set.mem_union]
    tauto

  have hInter_Krem_rim :
      annSurfCarrier K_rem ∩ (E_Δ '' sreCubeRimSet) =
        annBdryCarrier D_pos ∪ annBdryCarrier D_neg := by
    have hBdry_pm_eq :
        annBdryCarrier D_pos ∪ annBdryCarrier D_neg =
          E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) := by
      rw [hBdryCar_Dpos, hBdryCar_Dneg, hBdry_Dpos1, hBdry_Dneg1, Set.image_union]
    rw [hBdry_pm_eq, ← hInter_Srem_rim, hCar_Krem]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hz_Sr | hz_Ke, hz_rim⟩
      · exact ⟨hz_Sr, hz_rim⟩
      · exfalso
        rcases hz_rim with ⟨x, hx, rfl⟩
        exact Set.disjoint_left.mp hDisj_E_Kext ⟨x, hx.1, rfl⟩ hz_Ke
    · rintro ⟨hz_Sr, hz_rim⟩
      exact ⟨Or.inl hz_Sr, hz_rim⟩

  have hInter_Dpos_Krem :
      annSurfCarrier D_pos ∩ annSurfCarrier K_rem = annBdryCarrier D_pos := by
    dsimp only [K_rem]
    rw [hCar_append, ← hInter_Dpos_Sremsd]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hz_pos, hz_Sr | hz_Ke⟩
      · exact ⟨hz_pos, hz_Sr⟩
      · exact False.elim (Set.disjoint_left.mp hDisj_caps_Kext' (Or.inl hz_pos) hz_Ke)
    · rintro ⟨hz_pos, hz_Sr⟩
      exact ⟨hz_pos, Or.inl hz_Sr⟩

  have hInter_Dneg_Krem :
      annSurfCarrier D_neg ∩ annSurfCarrier K_rem = annBdryCarrier D_neg := by
    dsimp only [K_rem]
    rw [hCar_append, ← hInter_Dneg_Sremsd]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hz_neg, hz_Sr | hz_Ke⟩
      · exact ⟨hz_neg, hz_Sr⟩
      · exact False.elim (Set.disjoint_left.mp hDisj_caps_Kext' (Or.inr hz_neg) hz_Ke)
    · rintro ⟨hz_neg, hz_Sr⟩
      exact ⟨hz_neg, Or.inl hz_Sr⟩

  have hVerts_Krem_iff : ∀ v : R3,
      v ∈ annSurfVerts K_rem ↔ v ∈ annSurfVerts S_rem_sd ∨ v ∈ annSurfVerts K_ext' := by
    intro v
    dsimp only [K_rem, annSurfVerts]
    simp only [@List.mem_dedup R3 (Classical.decEq R3), List.flatMap_append, List.mem_append]

  have hVerts_pos_Krem : ∀ v ∈ annSurfVerts D_pos, v ∈ annSurfVerts K_rem ↔ v ∈ P_pos := by
    intro v hv_pos
    rw [hVerts_Krem_iff v, ← hVerts_pos_Sremsd v hv_pos]
    constructor
    · rintro (hv_Sr | hv_Ke)
      · exact hv_Sr
      · exfalso
        exact Set.disjoint_left.mp hDisj_caps_Kext'
          (Or.inl (hVert_in_Car D_pos v hv_pos))
          (hVert_in_Car K_ext' v hv_Ke)
    · exact Or.inl

  have hVerts_neg_Krem : ∀ v ∈ annSurfVerts D_neg, v ∈ annSurfVerts K_rem ↔ v ∈ P_neg := by
    intro v hv_neg
    rw [hVerts_Krem_iff v, ← hVerts_neg_Sremsd v hv_neg]
    constructor
    · rintro (hv_Sr | hv_Ke)
      · exact hv_Sr
      · exfalso
        exact Set.disjoint_left.mp hDisj_caps_Kext'
          (Or.inr (hVert_in_Car D_neg v hv_neg))
          (hVert_in_Car K_ext' v hv_Ke)
    · exact Or.inl

  have hBdryCar_Ksurg : annBdryCarrier K_surg = annBdryCarrier K_pre := by
    ext z
    simp only [annBdryCarrier, Set.mem_setOf_eq]
    exact exists_congr fun e => and_congr_left fun _ => hPerm_Ksurg_outer.mem_iff

  refine ⟨K_rem, D_pos, D_neg, P_pos, P_neg,
    hOri_Ksurg, hOri_Krem, hOri_Dpos, hOri_Dneg,
    hChi_Ksurg_final, hChi_Dpos, hChi_Dneg,
    hNe_Dpos, hNe_Dneg, hConn_Dpos, hConn_Dneg,
    hLen_Ppos, hNodup_Ppos, hBdry_Ppos,
    hLen_Pneg, hNodup_Pneg, hBdry_Pneg,
    hPerm_Krem, hDisj_Dpm, hInter_Dpos_Krem, hInter_Dneg_Krem,
    hVerts_pos_Krem, hVerts_neg_Krem, hVerts_disj,
    ?_, ?_, ?_, hBdryCar_Ksurg, ?_, ?_, ?_,
    hEss_Ppos, hEss_Pneg⟩
  · 
    intro C hC_ne hC_sub hClosed_C hClosed_diff
    by_contra hNotNe
    let V : Set R3 := (annSurfCarrier K_rem \ C) ∪ E_Δ '' sreCubeRimSet
    have hClosed_V : IsClosed V := hClosed_diff.union hClosed_RimImg
    have hSub_UV : annSurfCarrier K_pre ⊆ C ∪ V := by
      intro z hz
      rw [hCar_pre_split] at hz
      rcases hz with hz_rem | hz_rim
      · by_cases hzC : z ∈ C
        · exact Or.inl hzC
        · exact Or.inr (Or.inl ⟨hz_rem, hzC⟩)
      · exact Or.inr (Or.inr hz_rim)
    have hDisj_UV : Disjoint C V := by
      rw [Set.disjoint_left]
      rintro z hzC (⟨_, hnzC⟩ | hz_rim)
      · exact hnzC hzC
      · have hz_int : z ∈ annSurfCarrier K_rem ∩ (E_Δ '' sreCubeRimSet) :=
          ⟨hC_sub hzC, hz_rim⟩
        rw [hInter_Krem_rim] at hz_int
        exact hNotNe ⟨z, hzC, hz_int⟩
    have hSplit_pre :=
      (isPreconnected_iff_subset_of_fully_disjoint_closed (hClosed_Car K_pre)).mp
        hConn_pre C V hClosed_C hClosed_V hSub_UV hDisj_UV
    rcases hSplit_pre with hPre_in_C | hPre_in_V
    · let x₀ : R3 := BraidClosure.mkR3 1 (-1) 0
      have hx₀_rim : x₀ ∈ sreCubeRimSet := by
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> simp [x₀, BraidClosure.mkR3]
        · change max (|(1 : ℝ)|) (|(-1 : ℝ)|) = 1
          norm_num
      have hz₀_R : E_Δ x₀ ∈ E_Δ '' sreCubeRimSet := ⟨x₀, hx₀_rim, rfl⟩
      have hz₀_pre : E_Δ x₀ ∈ annSurfCarrier K_pre := by
        rw [hCar_pre_split]
        exact Or.inr hz₀_R
      exact Set.disjoint_left.mp hDisj_UV (hPre_in_C hz₀_pre) (Or.inr hz₀_R)
    · rcases hC_ne with ⟨z₀, hz₀_C⟩
      have hz₀_pre : z₀ ∈ annSurfCarrier K_pre := by
        rw [hCar_pre_split]
        exact Or.inl (hC_sub hz₀_C)
      exact Set.disjoint_left.mp hDisj_UV hz₀_C (hPre_in_V hz₀_pre)
  · 
    intro C hC_sub hClosed_C hClosed_diff hDisj_bdry
    have hKext_sub_rem : annSurfCarrier K_ext ⊆ annSurfCarrier K_rem := by
      rw [hCar_Krem]
      exact Set.subset_union_right
    let C_ext : Set R3 := C ∩ annSurfCarrier K_ext
    have hClosed_Cext : IsClosed C_ext := hClosed_C.inter (hClosed_Car K_ext)
    have hDiff_eq :
        annSurfCarrier K_ext \ C_ext =
          (annSurfCarrier K_rem \ C) ∩ annSurfCarrier K_ext := by
      ext y
      simp only [C_ext, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hyK, hny⟩
        exact ⟨⟨hKext_sub_rem hyK, fun hyC => hny ⟨hyC, hyK⟩⟩, hyK⟩
      · rintro ⟨⟨_, hnyC⟩, hyK⟩
        exact ⟨hyK, fun h => hnyC h.1⟩
    have hClosed_Cext_diff : IsClosed (annSurfCarrier K_ext \ C_ext) := by
      rw [hDiff_eq]
      exact hClosed_diff.inter (hClosed_Car K_ext)
    intro z hzC
    have hz_rem : z ∈ annSurfCarrier K_rem := hC_sub hzC
    rw [hCar_Krem] at hz_rem
    rcases hz_rem with hz_Sr | hz_Ke
    · exact hSub_Srem_S hz_Sr
    · exfalso
      obtain ⟨w, ⟨hwC, _⟩, hwBdry⟩ :=
        hClopen_Kext C_ext ⟨z, hzC, hz_Ke⟩ Set.inter_subset_right hClosed_Cext hClosed_Cext_diff
      exact Set.disjoint_left.mp hDisj_bdry hwC hwBdry
  · 
    intro y hy
    have hy_u : y ∈ (annSurfCarrier K_rem ∪ annSurfCarrier D_pos) ∪ annSurfCarrier D_neg := by
      change y ∈ annSurfCarrier ((K_rem ++ D_pos) ++ D_neg) at hy
      rwa [hCar_append, hCar_append] at hy
    rcases hy_u with (hy_rem | hy_pos) | hy_neg
    · apply hSub_pre_Wmid
      rw [hCar_pre_split]
      exact Or.inl hy_rem
    · exact hWcore_sub_Wmid (hE_in_Wcore (hCaps_in_E (Or.inl hy_pos)))
    · exact hWcore_sub_Wmid (hE_in_Wcore (hCaps_in_E (Or.inr hy_neg)))
  · 
    ext y
    simp only [Set.mem_setOf_eq]
    have hNotWcore :
        (plTorusDist (Φ_col y) ≤ r₀ ∨ r₃ ≤ plTorusDist (Φ_col y)) → y ∉ W_core := by
      intro hrad hyW
      obtain ⟨_, hr0_lt, hr3_gt, _, _⟩ := hWcore_bounds y hyW
      rcases hrad with hle0 | hge3 <;> linarith
    constructor
    · rintro ⟨hy_surg, hrad⟩
      have hy_not_W : y ∉ W_core := hNotWcore hrad
      have hy_u : y ∈ (annSurfCarrier K_rem ∪ annSurfCarrier D_pos) ∪ annSurfCarrier D_neg := by
        change y ∈ annSurfCarrier ((K_rem ++ D_pos) ++ D_neg) at hy_surg
        rwa [hCar_append, hCar_append] at hy_surg
      refine ⟨?_, hrad⟩
      rw [hCar_pre_split]
      rcases hy_u with (hy_rem | hy_pos) | hy_neg
      · exact Or.inl hy_rem
      · exact False.elim (hy_not_W (hE_in_Wcore (hCaps_in_E (Or.inl hy_pos))))
      · exact False.elim (hy_not_W (hE_in_Wcore (hCaps_in_E (Or.inr hy_neg))))
    · rintro ⟨hy_pre, hrad⟩
      have hy_not_W : y ∉ W_core := hNotWcore hrad
      rw [hCar_pre_split] at hy_pre
      rcases hy_pre with hy_rem | ⟨x, hx, rfl⟩
      · refine ⟨?_, hrad⟩
        change y ∈ annSurfCarrier ((K_rem ++ D_pos) ++ D_neg)
        rw [hCar_append, hCar_append]
        exact Or.inl (Or.inl hy_rem)
      · exact False.elim (hy_not_W (hE_in_Wcore ⟨x, hx.1, rfl⟩))
  · 
    intro y hy_caps
    have hy_W : y ∈ W_core := hE_in_Wcore (hCaps_in_E hy_caps)
    exact ⟨(hWcore_bounds y hy_W).2.1, (hWcore_bounds y hy_W).2.2.1⟩
  · 
    intro t ht_surg hCol_t
    have ht1_mem : t.1 ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
    have ht1_out : 57 / 128 ≤ plTorusDist (Φ_col t.1) ∨ plTorusDist (Φ_col t.1) ≤ 39 / 128 := by
      rcases hCol_t with h57 | h39
      · exact Or.inl (h57 t.1 ht1_mem)
      · exact Or.inr (h39 t.1 ht1_mem)
    have ht1_not_Wcore : t.1 ∉ W_core := by
      intro htW
      obtain ⟨_, _, _, h39_lt, h57_gt⟩ := hWcore_bounds t.1 htW
      rcases ht1_out with h57 | h39 <;> linarith
    dsimp only [K_surg, K_rem] at ht_surg
    rcases List.mem_append.mp ht_surg with ht_12 | ht_neg
    · rcases List.mem_append.mp ht_12 with ht_rem | ht_pos
      · rcases List.mem_append.mp ht_rem with ht_Ssd | ht_Ke'
        · exfalso
          have hCar1 : t.1 ∈ annSurfCarrier S_rem_sd := ⟨t, ht_Ssd, ht1_mem⟩
          rw [hCar_Sremsd] at hCar1
          exact ht1_not_Wcore (hSub_S_Wcore (hSub_Srem_S hCar1))
        · rcases hTris_Kext' t ht_Ke' with ht_Ke | ⟨τ, hτ_Ke, hτ_ne, ht_sub_τ⟩
          · exact List.mem_append_right S ht_Ke
          · exfalso
            obtain ⟨hr0_lt, hr3_gt⟩ := hAdj_Kext τ hτ_Ke hτ_ne t.1 (ht_sub_τ ht1_mem)
            rcases ht1_out with h57 | h39 <;> linarith
      · exfalso
        have hCar1 : t.1 ∈ annSurfCarrier D_pos := ⟨t, ht_pos, ht1_mem⟩
        exact ht1_not_Wcore (hE_in_Wcore (hCaps_in_E (Or.inl hCar1)))
    · exfalso
      have hCar1 : t.1 ∈ annSurfCarrier D_neg := ⟨t, ht_neg, ht1_mem⟩
      exact ht1_not_Wcore (hE_in_Wcore (hCaps_in_E (Or.inr hCar1)))


theorem surgered_surf_at_most_two_components_and_remnant : ∀ (K_pre S K_rem D_pos D_neg : List AnnTri3) (P_pos P_neg : List R3),
      let K_surg := K_rem ++ D_pos ++ D_neg
      IsOrientedTriSurf2 K_surg →
      IsOrientedTriSurf2 K_rem →
      IsOrientedTriSurf2 D_pos →
      IsOrientedTriSurf2 D_neg →
      annNegTwoChi D_pos = -2 →
      annNegTwoChi D_neg = -2 →
      D_pos ≠ [] →
      D_neg ≠ [] →
      IsPreconnected (annSurfCarrier D_pos) →
      IsPreconnected (annSurfCarrier D_neg) →
      3 ≤ P_pos.length →
      P_pos.Nodup →
      (annBdryEdges D_pos).Perm (compCycEdges P_pos) →
      3 ≤ P_neg.length →
      P_neg.Nodup →
      (annBdryEdges D_neg).Perm (compCycEdges P_neg) →
      (annBdryEdges K_rem).Perm
        (annBdryEdges K_pre ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) →
      (∀ v ∈ annSurfVerts D_pos, v ∈ annSurfVerts K_rem ↔ v ∈ P_pos) →
      (∀ v ∈ annSurfVerts D_neg, v ∈ annSurfVerts K_rem ↔ v ∈ P_neg) →
      (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_rem →
        IsClosed C → IsClosed (annSurfCarrier K_rem \ C) →
        (C ∩ (annBdryCarrier D_pos ∪ annBdryCarrier D_neg)).Nonempty) →
      (∀ C : Set R3, C ⊆ annSurfCarrier K_rem →
        IsClosed C → IsClosed (annSurfCarrier K_rem \ C) →
        Disjoint C (annBdryCarrier K_pre) → C ⊆ annSurfCarrier S) →
      annBdryCarrier K_surg = annBdryCarrier K_pre →
      IsPreconnected (annSurfCarrier K_surg) ∨
      ∃ K_pos K_neg : List AnnTri3,
        (∀ t ∈ K_pos, t ∈ K_surg) ∧
        (∀ t ∈ K_neg, t ∈ K_surg) ∧
        K_pos ≠ [] ∧
        K_neg ≠ [] ∧
        IsOrientedTriSurf2 K_pos ∧
        IsOrientedTriSurf2 K_neg ∧
        IsPreconnected (annSurfCarrier K_pos) ∧
        IsPreconnected (annSurfCarrier K_neg) ∧
        Disjoint (annSurfCarrier K_pos) (annSurfCarrier K_neg) ∧
        annSurfCarrier K_surg = annSurfCarrier K_pos ∪ annSurfCarrier K_neg ∧
        annBdryCarrier K_surg = annBdryCarrier K_pos ∪ annBdryCarrier K_neg ∧
        annNegTwoChi K_surg = annNegTwoChi K_pos + annNegTwoChi K_neg ∧
        (annBdryCarrier K_pos = ∅ →
          ∃ D_rem : List AnnTri3,
            D_rem ≠ [] ∧
            IsOrientedTriSurf2 D_rem ∧
            (∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem,
              Relation.ReflTransGen
                (fun x y => (x, y) ∈ annDirEdges D_rem ∨ (y, x) ∈ annDirEdges D_rem) u w) ∧
            (annBdryEdges D_rem).Perm (compRevCycEdges P_pos) ∧
            annSurfCarrier D_rem ⊆ annSurfCarrier S ∧
            annNegTwoChi D_rem = annNegTwoChi K_pos + 2) ∧
        (annBdryCarrier K_neg = ∅ →
          ∃ D_rem : List AnnTri3,
            D_rem ≠ [] ∧
            IsOrientedTriSurf2 D_rem ∧
            (∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem,
              Relation.ReflTransGen
                (fun x y => (x, y) ∈ annDirEdges D_rem ∨ (y, x) ∈ annDirEdges D_rem) u w) ∧
            (annBdryEdges D_rem).Perm (compRevCycEdges P_neg) ∧
            annSurfCarrier D_rem ⊆ annSurfCarrier S ∧
            annNegTwoChi D_rem = annNegTwoChi K_neg + 2) :=
by
  classical
  intro K_pre S K_rem D_pos D_neg P_pos P_neg K_surg
    hOri_surg hOri_rem hOri_Dpos hOri_Dneg
    hChi_Dpos hChi_Dneg hDpos_ne hDneg_ne
    hConn_Dpos hConn_Dneg
    hLen_Ppos hNodup_Ppos hPerm_Dpos
    hLen_Pneg hNodup_Pneg hPerm_Dneg
    _hPerm_rem hVerts_Dpos hVerts_Dneg
    hClopen_reach hClopen_S hBdry_surg

  let triVertSet : AnnTri3 → Set R3 := fun t => ({t.1, t.2.1, t.2.2} : Set R3)
  let adj : List AnnTri3 → R3 → R3 → Prop :=
    fun M x y => (x, y) ∈ annDirEdges M ∨ (y, x) ∈ annDirEdges M
  let conn : List AnnTri3 → R3 → R3 → Prop :=
    fun M => Relation.ReflTransGen (adj M)

  have hNd_verts : ∀ L : List AnnTri3, (annSurfVerts L).Nodup := by
    intro L
    unfold annSurfVerts
    exact @List.nodup_dedup R3 (Classical.decEq R3) _

  have hMem_verts : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v ∈ triVertSet t := by
    intro L v
    unfold annSurfVerts
    simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rfl

  have hMem_bdryEdges : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges L ↔ e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
    intro L e
    unfold annBdryEdges
    simp only [List.mem_filter, decide_eq_true_eq]

  have hNd_bdryEdges : ∀ {L : List AnnTri3}, (annDirEdges L).Nodup → (annBdryEdges L).Nodup := by
    intro L hNd
    unfold annBdryEdges
    exact hNd.filter _

  have hDirEdge_tri : ∀ {L : List AnnTri3} {e : R3 × R3},
      e ∈ annDirEdges L → ∃ t ∈ L, e.1 ∈ triVertSet t ∧ e.2 ∈ triVertSet t := by
    intro L e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl <;> simp [triVertSet]

  have hDirEdge_verts : ∀ {L : List AnnTri3} {e : R3 × R3},
      e ∈ annDirEdges L → e.1 ∈ annSurfVerts L ∧ e.2 ∈ annSurfVerts L := by
    intro L e he
    rcases hDirEdge_tri he with ⟨t, ht, h1, h2⟩
    exact ⟨(hMem_verts L e.1).mpr ⟨t, ht, h1⟩, (hMem_verts L e.2).mpr ⟨t, ht, h2⟩⟩

  have hAdj_verts : ∀ {L : List AnnTri3} {x y : R3},
      adj L x y → x ∈ annSurfVerts L ∧ y ∈ annSurfVerts L := by
    intro L x y hxy
    rcases hxy with h1 | h2
    · exact hDirEdge_verts h1
    · exact (hDirEdge_verts h2).symm

  have hConn_symm : ∀ {L : List AnnTri3} {x y : R3}, conn L x y → conn L y x := by
    intro L x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

  have hConn_mono : ∀ {L₁ L₂ : List AnnTri3}, (∀ t ∈ L₁, t ∈ L₂) →
      ∀ {x y : R3}, conn L₁ x y → conn L₂ x y := by
    intro L₁ L₂ hSub x y h
    have hSubE : ∀ {e : R3 × R3}, e ∈ annDirEdges L₁ → e ∈ annDirEdges L₂ := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
      exact List.mem_flatMap.mpr ⟨t, hSub t ht, he_t⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ?_
      rcases hbc with h1 | h2
      · exact Or.inl (hSubE h1)
      · exact Or.inr (hSubE h2)

  have hTri_vert_props : ∀ {L : List AnnTri3} {t : AnnTri3} {x : R3},
      t ∈ L → x ∈ triVertSet t →
      conn L t.1 x ∧ x ∈ annSurfVerts L ∧ x ∈ annTriSet t := by
    intro L t x ht hx
    refine ⟨?_, (hMem_verts L x).mpr ⟨t, ht, hx⟩, subset_convexHull ℝ (triVertSet t) hx⟩
    rcases hx with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
    · exact Relation.ReflTransGen.single
        (Or.inr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))

  have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEq]
      exact isClosed_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hEq]
      have hFin : (triVertSet t).Finite := by simp [triVertSet]
      exact (hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed.union ih

  have hBdrySub : ∀ L : List AnnTri3, annBdryCarrier L ⊆ annSurfCarrier L := by
    rintro L y ⟨e, he_bdry, hy_seg⟩
    have he_dir : e ∈ annDirEdges L := ((hMem_bdryEdges L e).mp he_bdry).1
    rcases hDirEdge_tri he_dir with ⟨t, ht, h1, h2⟩
    refine ⟨t, ht, ?_⟩
    rw [← convexHull_pair] at hy_seg
    refine convexHull_mono ?_ hy_seg
    intro z hz
    rcases hz with rfl | rfl
    · exact h1
    · exact h2

  have hCarrier_mono : ∀ {L₁ L₂ : List AnnTri3}, (∀ t ∈ L₁, t ∈ L₂) →
      annSurfCarrier L₁ ⊆ annSurfCarrier L₂ := by
    rintro L₁ L₂ hSub y ⟨t, ht, hyt⟩
    exact ⟨t, hSub t ht, hyt⟩

  have hFilterMap_filter : ∀ {α β : Type} (f : α → Option β) (q : α → Bool) (L : List α),
      (∀ a ∈ L, q a = false → f a = none) →
      (L.filter q).filterMap f = L.filterMap f := by
    intro α β f q L hNone
    induction L with
    | nil => rfl
    | cons a as ih =>
      have ih_as := ih (fun x hx => hNone x (List.mem_cons_of_mem a hx))
      cases hqa : q a
      · rw [List.filter_cons, hqa]
        simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
          hNone a List.mem_cons_self hqa, ih_as]
      · rw [List.filter_cons, hqa]
        simp only [↓reduceIte, List.filterMap_cons, ih_as]

  have hNd_dirEdges_filter : ∀ (L : List AnnTri3) (q : AnnTri3 → Bool),
      (annDirEdges L).Nodup → (annDirEdges (L.filter q)).Nodup := by
    intro L q hNd
    induction L with
    | nil => simp [annDirEdges]
    | cons t ts ih =>
      have hEq : annDirEdges (t :: ts) =
          [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ++ annDirEdges ts := rfl
      rw [hEq, List.nodup_append] at hNd
      rcases hNd with ⟨hNd_hd, hNd_ts, hDisj⟩
      cases hqt : q t
      · rw [List.filter_cons, hqt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hNd_ts
      · rw [List.filter_cons, hqt]
        simp only [↓reduceIte]
        change ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ++ annDirEdges (ts.filter q)).Nodup
        rw [List.nodup_append]
        refine ⟨hNd_hd, ih hNd_ts, ?_⟩
        intro e₁ he1 e₂ he2 hEqE
        rcases List.mem_flatMap.mp he2 with ⟨t', ht', he_t'⟩
        exact hDisj e₁ he1 e₂ (List.mem_flatMap.mpr ⟨t', List.mem_of_mem_filter ht', he_t'⟩) hEqE

  
  have hFilterSplit : ∀ (M : List AnnTri3) (p : AnnTri3 → Bool),
      IsOrientedTriSurf2 M →
      (∀ t₁ ∈ M, ∀ t₂ ∈ M, (triVertSet t₁ ∩ triVertSet t₂).Nonempty → p t₁ = p t₂) →
      let M₁ := M.filter p
      let M₂ := M.filter (fun t => !p t)
      IsOrientedTriSurf2 M₁ ∧
      IsOrientedTriSurf2 M₂ ∧
      IsClosed (annSurfCarrier M₁) ∧
      IsClosed (annSurfCarrier M₂) ∧
      Disjoint (annSurfCarrier M₁) (annSurfCarrier M₂) ∧
      annSurfCarrier M = annSurfCarrier M₁ ∪ annSurfCarrier M₂ ∧
      (∀ v ∈ annSurfVerts M₁, v ∉ annSurfVerts M₂) ∧
      annBdryCarrier M = annBdryCarrier M₁ ∪ annBdryCarrier M₂ ∧
      annNegTwoChi M = annNegTwoChi M₁ + annNegTwoChi M₂ := by
    intro M p hOri hClosedP M₁ M₂
    have hOriFilter : ∀ (q : AnnTri3 → Bool),
        (∀ t₁ ∈ M, ∀ t₂ ∈ M, (triVertSet t₁ ∩ triVertSet t₂).Nonempty → q t₁ = q t₂) →
        IsOrientedTriSurf2 (M.filter q) := by
      intro q hClosedQ
      refine ⟨hOri.1.filter q, hNd_dirEdges_filter M q hOri.2.1,
        fun t ht => hOri.2.2.1 t (List.mem_of_mem_filter ht),
        fun t₁ ht₁ t₂ ht₂ => hOri.2.2.2.1 t₁ (List.mem_of_mem_filter ht₁) t₂ (List.mem_of_mem_filter ht₂),
        ?_⟩
      intro v hv
      rcases (hMem_verts (M.filter q) v).mp hv with ⟨t₀, ht₀_f, hvt₀⟩
      rcases List.mem_filter.mp ht₀_f with ⟨ht₀_M, hqt₀⟩
      have hv_M : v ∈ annSurfVerts M := (hMem_verts M v).mpr ⟨t₀, ht₀_M, hvt₀⟩
      have hEqArrows : annLinkArrows (M.filter q) v = annLinkArrows M v := by
        unfold annLinkArrows
        refine hFilterMap_filter _ q M ?_
        intro t ht_M hqt_false
        have hnot_vt : v ∉ triVertSet t := by
          intro hvt
          have hEq := hClosedQ t ht_M t₀ ht₀_M ⟨v, hvt, hvt₀⟩
          rw [hqt_false, hqt₀] at hEq
          exact Bool.false_ne_true hEq
        have hv1 : v ≠ t.1 := fun h => hnot_vt (Or.inl h)
        have hv2 : v ≠ t.2.1 := fun h => hnot_vt (Or.inr (Or.inl h))
        have hv3 : v ≠ t.2.2 := fun h => hnot_vt (Or.inr (Or.inr h))
        simp only [decide_eq_true_eq, hv1, hv2, hv3, ↓reduceIte]
      rw [hEqArrows]
      exact hOri.2.2.2.2 v hv_M
    have hOri₁ : IsOrientedTriSurf2 M₁ := hOriFilter p hClosedP
    have hOri₂ : IsOrientedTriSurf2 M₂ :=
      hOriFilter (fun t => !p t) (fun t₁ ht₁ t₂ ht₂ hNe => congrArg not (hClosedP t₁ ht₁ t₂ ht₂ hNe))
    have hVertDisj : ∀ v ∈ annSurfVerts M₁, v ∉ annSurfVerts M₂ := by
      intro v hv₁ hv₂
      rcases (hMem_verts M₁ v).mp hv₁ with ⟨t₁, ht₁_f, hvt₁⟩
      rcases (hMem_verts M₂ v).mp hv₂ with ⟨t₂, ht₂_f, hvt₂⟩
      rcases List.mem_filter.mp ht₁_f with ⟨ht₁_M, hpt₁⟩
      rcases List.mem_filter.mp ht₂_f with ⟨ht₂_M, hpt₂⟩
      have hEq := hClosedP t₁ ht₁_M t₂ ht₂_M ⟨v, hvt₁, hvt₂⟩
      rw [hpt₁] at hEq
      rw [← hEq] at hpt₂
      exact absurd hpt₂ (by decide)
    have hMem_M_iff : ∀ t : AnnTri3, t ∈ M ↔ t ∈ M₁ ∨ t ∈ M₂ := by
      intro t
      constructor
      · intro ht
        cases hpt : p t
        · exact Or.inr (List.mem_filter.mpr ⟨ht, by simp [hpt]⟩)
        · exact Or.inl (List.mem_filter.mpr ⟨ht, hpt⟩)
      · rintro (ht₁ | ht₂)
        · exact List.mem_of_mem_filter ht₁
        · exact List.mem_of_mem_filter ht₂
    have hCarrUnion : annSurfCarrier M = annSurfCarrier M₁ ∪ annSurfCarrier M₂ := by
      ext y
      simp only [annSurfCarrier, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨t, ht, hyt⟩
        rcases (hMem_M_iff t).mp ht with ht₁ | ht₂
        · exact Or.inl ⟨t, ht₁, hyt⟩
        · exact Or.inr ⟨t, ht₂, hyt⟩
      · rintro (⟨t, ht₁, hyt⟩ | ⟨t, ht₂, hyt⟩)
        · exact ⟨t, List.mem_of_mem_filter ht₁, hyt⟩
        · exact ⟨t, List.mem_of_mem_filter ht₂, hyt⟩
    have hCarrDisj : Disjoint (annSurfCarrier M₁) (annSurfCarrier M₂) := by
      rw [Set.disjoint_left]
      rintro y ⟨t₁, ht₁_f, hy₁⟩ ⟨t₂, ht₂_f, hy₂⟩
      rcases List.mem_filter.mp ht₁_f with ⟨ht₁_M, hpt₁⟩
      rcases List.mem_filter.mp ht₂_f with ⟨ht₂_M, hpt₂⟩
      have hy_inter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
      rw [hOri.2.2.2.1 t₁ ht₁_M t₂ ht₂_M] at hy_inter
      by_cases hNe : (triVertSet t₁ ∩ triVertSet t₂).Nonempty
      · have hEq := hClosedP t₁ ht₁_M t₂ ht₂_M hNe
        rw [hpt₁] at hEq
        rw [← hEq] at hpt₂
        exact absurd hpt₂ (by decide)
      · rw [Set.not_nonempty_iff_eq_empty.mp hNe, convexHull_empty] at hy_inter
        exact hy_inter
    have hDirSplit : ∀ e : R3 × R3, e ∈ annDirEdges M ↔ e ∈ annDirEdges M₁ ∨ e ∈ annDirEdges M₂ := by
      intro e
      simp only [annDirEdges, List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, he⟩
        rcases (hMem_M_iff t).mp ht with ht₁ | ht₂
        · exact Or.inl ⟨t, ht₁, he⟩
        · exact Or.inr ⟨t, ht₂, he⟩
      · rintro (⟨t, ht₁, he⟩ | ⟨t, ht₂, he⟩)
        · exact ⟨t, List.mem_of_mem_filter ht₁, he⟩
        · exact ⟨t, List.mem_of_mem_filter ht₂, he⟩
    have hBdrySplit : ∀ e : R3 × R3, e ∈ annBdryEdges M ↔ e ∈ annBdryEdges M₁ ∨ e ∈ annBdryEdges M₂ := by
      intro e
      rw [hMem_bdryEdges, hMem_bdryEdges, hMem_bdryEdges, hDirSplit e, hDirSplit (e.2, e.1)]
      constructor
      · rintro ⟨he₁ | he₂, hnot⟩
        · exact Or.inl ⟨he₁, fun h => hnot (Or.inl h)⟩
        · exact Or.inr ⟨he₂, fun h => hnot (Or.inr h)⟩
      · rintro (⟨he₁, hnot₁⟩ | ⟨he₂, hnot₂⟩)
        · refine ⟨Or.inl he₁, ?_⟩
          rintro (hrev₁ | hrev₂)
          · exact hnot₁ hrev₁
          · exact hVertDisj e.1 (hDirEdge_verts he₁).1 (hDirEdge_verts hrev₂).2
        · refine ⟨Or.inr he₂, ?_⟩
          rintro (hrev₁ | hrev₂)
          · exact hVertDisj e.1 (hDirEdge_verts hrev₁).2 (hDirEdge_verts he₂).1
          · exact hnot₂ hrev₂
    have hBdryUnion : annBdryCarrier M = annBdryCarrier M₁ ∪ annBdryCarrier M₂ := by
      ext y
      simp only [annBdryCarrier, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases (hBdrySplit e).mp he with he₁ | he₂
        · exact Or.inl ⟨e, he₁, hy⟩
        · exact Or.inr ⟨e, he₂, hy⟩
      · rintro (⟨e, he₁, hy⟩ | ⟨e, he₂, hy⟩)
        · exact ⟨e, (hBdrySplit e).mpr (Or.inl he₁), hy⟩
        · exact ⟨e, (hBdrySplit e).mpr (Or.inr he₂), hy⟩
    have hPerm_M : M.Perm (M₁ ++ M₂) := by
      rw [List.perm_ext_iff_of_nodup hOri.1]
      · intro t
        rw [List.mem_append]
        exact hMem_M_iff t
      · rw [List.nodup_append]
        refine ⟨hOri₁.1, hOri₂.1, ?_⟩
        intro t₁ ht₁ t₂ ht₂ hEqT
        subst hEqT
        have h1 := (List.mem_filter.mp ht₁).2
        have h2 := (List.mem_filter.mp ht₂).2
        rw [h1] at h2
        exact absurd h2 (by decide)
    have hPerm_B : (annBdryEdges M).Perm (annBdryEdges M₁ ++ annBdryEdges M₂) := by
      rw [List.perm_ext_iff_of_nodup (hNd_bdryEdges hOri.2.1)]
      · intro e
        rw [List.mem_append]
        exact hBdrySplit e
      · rw [List.nodup_append]
        refine ⟨hNd_bdryEdges hOri₁.2.1, hNd_bdryEdges hOri₂.2.1, ?_⟩
        intro e₁ he₁ e₂ he₂ hEqE
        subst hEqE
        have hv₁ := (hDirEdge_verts ((hMem_bdryEdges M₁ e₁).mp he₁).1).1
        have hv₂ := (hDirEdge_verts ((hMem_bdryEdges M₂ e₁).mp he₂).1).1
        exact hVertDisj e₁.1 hv₁ hv₂
    have hPerm_V : (annSurfVerts M).Perm (annSurfVerts M₁ ++ annSurfVerts M₂) := by
      rw [List.perm_ext_iff_of_nodup (hNd_verts M)]
      · intro v
        rw [List.mem_append, hMem_verts, hMem_verts, hMem_verts]
        constructor
        · rintro ⟨t, ht, hv⟩
          rcases (hMem_M_iff t).mp ht with ht₁ | ht₂
          · exact Or.inl ⟨t, ht₁, hv⟩
          · exact Or.inr ⟨t, ht₂, hv⟩
        · rintro (⟨t, ht₁, hv⟩ | ⟨t, ht₂, hv⟩)
          · exact ⟨t, List.mem_of_mem_filter ht₁, hv⟩
          · exact ⟨t, List.mem_of_mem_filter ht₂, hv⟩
      · rw [List.nodup_append]
        refine ⟨hNd_verts M₁, hNd_verts M₂, ?_⟩
        intro v₁ hv₁ v₂ hv₂ hEqV
        subst hEqV
        exact hVertDisj v₁ hv₁ hv₂
    have hLen_M : M.length = M₁.length + M₂.length := by
      rw [hPerm_M.length_eq, List.length_append]
    have hLen_B : (annBdryEdges M).length = (annBdryEdges M₁).length + (annBdryEdges M₂).length := by
      rw [hPerm_B.length_eq, List.length_append]
    have hLen_V : (annSurfVerts M).length = (annSurfVerts M₁).length + (annSurfVerts M₂).length := by
      rw [hPerm_V.length_eq, List.length_append]
    have hChi_eq : annNegTwoChi M = annNegTwoChi M₁ + annNegTwoChi M₂ := by
      unfold annNegTwoChi
      rw [hLen_M, hLen_B, hLen_V]
      push_cast
      ring
    exact ⟨hOri₁, hOri₂, hClosedCarrier M₁, hClosedCarrier M₂,
      hCarrDisj, hCarrUnion, hVertDisj, hBdryUnion, hChi_eq⟩

  
  have hPreconnIffSkel : ∀ (M : List AnnTri3),
      IsOrientedTriSurf2 M →
      (IsPreconnected (annSurfCarrier M) ↔
        ∀ u ∈ annSurfVerts M, ∀ w ∈ annSurfVerts M, conn M u w) := by
    intro M hOri
    constructor
    · intro hPre u hu w hw
      let p_u : AnnTri3 → Bool := fun t => @decide (conn M u t.1) (Classical.propDecidable _)
      have hClosed_pu : ∀ t₁ ∈ M, ∀ t₂ ∈ M,
          (triVertSet t₁ ∩ triVertSet t₂).Nonempty → p_u t₁ = p_u t₂ := by
        rintro t₁ ht₁ t₂ ht₂ ⟨x, hx₁, hx₂⟩
        have hc₁ : conn M t₁.1 x := (hTri_vert_props ht₁ hx₁).1
        have hc₂ : conn M t₂.1 x := (hTri_vert_props ht₂ hx₂).1
        have h12 : conn M t₁.1 t₂.1 := hc₁.trans (hConn_symm hc₂)
        have h21 : conn M t₂.1 t₁.1 := hConn_symm h12
        have hiff : conn M u t₁.1 ↔ conn M u t₂.1 :=
          ⟨fun h => h.trans h12, fun h => h.trans h21⟩
        dsimp only [p_u]
        by_cases h : conn M u t₁.1
        · have h' : conn M u t₂.1 := hiff.mp h
          simp [h, h']
        · have h' : ¬ conn M u t₂.1 := fun hc => h (hiff.mpr hc)
          simp [h, h']
      obtain ⟨_, _, hCl₁, hCl₂, hDisj₁₂, hUnion₁₂, _, _, _⟩ :=
        hFilterSplit M p_u hOri hClosed_pu
      let M₁ := M.filter p_u
      let M₂ := M.filter (fun t => !p_u t)
      rcases (hMem_verts M u).mp hu with ⟨t_u, ht_u, hvt_u⟩
      rcases (hMem_verts M w).mp hw with ⟨t_w, ht_w, hvt_w⟩
      have hu_t1 : conn M u t_u.1 := hConn_symm (hTri_vert_props ht_u hvt_u).1
      have ht_u_M₁ : t_u ∈ M₁ := by
        refine List.mem_filter.mpr ⟨ht_u, ?_⟩
        dsimp only [p_u]
        simp [hu_t1]
      have hu_F₁ : u ∈ annSurfCarrier M₁ :=
        ⟨t_u, ht_u_M₁, (hTri_vert_props ht_u hvt_u).2.2⟩
      by_contra hNotConn
      have hNot_tw : ¬ conn M u t_w.1 := fun h =>
        hNotConn (h.trans (hTri_vert_props ht_w hvt_w).1)
      have ht_w_M₂ : t_w ∈ M₂ := by
        refine List.mem_filter.mpr ⟨ht_w, ?_⟩
        dsimp only [p_u]
        simp [hNot_tw]
      have hw_F₂ : w ∈ annSurfCarrier M₂ :=
        ⟨t_w, ht_w_M₂, (hTri_vert_props ht_w hvt_w).2.2⟩
      have hSubUV : annSurfCarrier M ⊆ (annSurfCarrier M₂)ᶜ ∪ (annSurfCarrier M₁)ᶜ := by
        intro z hz
        rw [hUnion₁₂] at hz
        rcases hz with hz₁ | hz₂
        · exact Or.inl (Set.disjoint_left.mp hDisj₁₂ hz₁)
        · exact Or.inr (Set.disjoint_right.mp hDisj₁₂ hz₂)
      have hNeU : (annSurfCarrier M ∩ (annSurfCarrier M₂)ᶜ).Nonempty :=
        ⟨u, by rw [hUnion₁₂]; exact Or.inl hu_F₁, Set.disjoint_left.mp hDisj₁₂ hu_F₁⟩
      have hNeV : (annSurfCarrier M ∩ (annSurfCarrier M₁)ᶜ).Nonempty :=
        ⟨w, by rw [hUnion₁₂]; exact Or.inr hw_F₂, Set.disjoint_right.mp hDisj₁₂ hw_F₂⟩
      obtain ⟨z, hzM, hzU, hzV⟩ :=
        hPre (annSurfCarrier M₂)ᶜ (annSurfCarrier M₁)ᶜ
          (isOpen_compl_iff.mpr hCl₂) (isOpen_compl_iff.mpr hCl₁) hSubUV hNeU hNeV
      rw [hUnion₁₂] at hzM
      rcases hzM with hz₁ | hz₂
      · exact hzV hz₁
      · exact hzU hz₂
    · intro hSkel U V hOpenU hOpenV hSubUV hNeU hNeV
      by_contra hDisjUV
      have hTriU : ∀ {t : AnnTri3}, t ∈ M → ∀ {a b : R3},
          a ∈ annTriSet t → b ∈ annTriSet t → a ∈ U → b ∈ U := by
        intro t ht a b ha hb haU
        by_contra hbNotU
        have hbM : b ∈ annSurfCarrier M := ⟨t, ht, hb⟩
        have hbV : b ∈ V := by
          rcases hSubUV hbM with hbU | hbV
          · exact absurd hbU hbNotU
          · exact hbV
        have hPreT : IsPreconnected (annTriSet t) :=
          (convex_convexHull ℝ (triVertSet t)).isPreconnected
        have hSubT : annTriSet t ⊆ U ∪ V := fun z hz => hSubUV ⟨t, ht, hz⟩
        obtain ⟨z, hzt, hzUV⟩ :=
          hPreT U V hOpenU hOpenV hSubT ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
        exact hDisjUV ⟨z, ⟨t, ht, hzt⟩, hzUV⟩
      have hStepU : ∀ {x y : R3}, adj M x y → x ∈ U → y ∈ U := by
        intro x y hxy hxU
        rcases hxy with h1 | h2
        · rcases hDirEdge_tri h1 with ⟨t, ht, hx_v, hy_v⟩
          exact hTriU ht (hTri_vert_props ht hx_v).2.2 (hTri_vert_props ht hy_v).2.2 hxU
        · rcases hDirEdge_tri h2 with ⟨t, ht, hy_v, hx_v⟩
          exact hTriU ht (hTri_vert_props ht hx_v).2.2 (hTri_vert_props ht hy_v).2.2 hxU
      have hConnU : ∀ {x y : R3}, conn M x y → x ∈ U → y ∈ U := by
        intro x y hConn hxU
        induction hConn with
        | refl => exact hxU
        | tail _ hbc ih => exact hStepU hbc ih
      rcases hNeU with ⟨y₁, ⟨t₁, ht₁, hy₁_t₁⟩, hy₁U⟩
      rcases hNeV with ⟨y₂, ⟨t₂, ht₂, hy₂_t₂⟩, hy₂V⟩
      have ht₁_1 : t₁.1 ∈ triVertSet t₁ := Or.inl rfl
      have ht₂_1 : t₂.1 ∈ triVertSet t₂ := Or.inl rfl
      have ht₁U : t₁.1 ∈ U :=
        hTriU ht₁ hy₁_t₁ (hTri_vert_props ht₁ ht₁_1).2.2 hy₁U
      have hWalk12 : conn M t₁.1 t₂.1 :=
        hSkel t₁.1 (hTri_vert_props ht₁ ht₁_1).2.1 t₂.1 (hTri_vert_props ht₂ ht₂_1).2.1
      have ht₂U : t₂.1 ∈ U := hConnU hWalk12 ht₁U
      have hy₂U : y₂ ∈ U :=
        hTriU ht₂ (hTri_vert_props ht₂ ht₂_1).2.2 hy₂_t₂ ht₂U
      exact hDisjUV ⟨y₂, ⟨t₂, ht₂, hy₂_t₂⟩, hy₂U, hy₂V⟩

  
  have hExciseCap : ∀ (K_comp D_rem D_cap : List AnnTri3) (P_cap : List R3),
      K_comp = D_rem ++ D_cap →
      IsOrientedTriSurf2 K_comp →
      IsOrientedTriSurf2 D_rem →
      IsOrientedTriSurf2 D_cap →
      annNegTwoChi D_cap = -2 →
      (∀ u ∈ annSurfVerts K_comp, ∀ w ∈ annSurfVerts K_comp, conn K_comp u w) →
      3 ≤ P_cap.length →
      P_cap.Nodup →
      (annBdryEdges D_cap).Perm (compCycEdges P_cap) →
      (∀ v ∈ annSurfVerts D_cap, v ∈ annSurfVerts D_rem → v ∈ P_cap) →
      annBdryCarrier K_comp = ∅ →
      D_rem ≠ [] ∧
      (∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem, conn D_rem u w) ∧
      (annBdryEdges D_rem).Perm (compRevCycEdges P_cap) ∧
      annNegTwoChi D_rem = annNegTwoChi K_comp + 2 := by
    intro K_comp D_rem D_cap P_cap hEq_comp hOri_K hOri_R hOri_D hChi_D
      hSkel_K hLen_P hNd_P hPerm_D hVerts_inter hEmpty_bdry
    have hBdryNil_K : annBdryEdges K_comp = [] := by
      cases hB : annBdryEdges K_comp with
      | nil => rfl
      | cons e es =>
        exfalso
        have he_mem : e ∈ annBdryEdges K_comp := by rw [hB]; exact List.mem_cons_self
        have hmem_carr : e.1 ∈ annBdryCarrier K_comp :=
          ⟨e, he_mem, left_mem_segment ℝ e.1 e.2⟩
        rw [hEmpty_bdry] at hmem_carr
        exact hmem_carr
    have hPaired_K : ∀ e ∈ annDirEdges K_comp, (e.2, e.1) ∈ annDirEdges K_comp := by
      intro e he
      by_contra hnot
      have he_bdry : e ∈ annBdryEdges K_comp := (hMem_bdryEdges K_comp e).mpr ⟨he, hnot⟩
      rw [hBdryNil_K] at he_bdry
      exact List.not_mem_nil he_bdry
    have hDirApp : annDirEdges K_comp = annDirEdges D_rem ++ annDirEdges D_cap := by
      rw [hEq_comp]
      exact List.flatMap_append
    have hDisj_dir : ∀ {e : R3 × R3}, e ∈ annDirEdges D_rem → e ∈ annDirEdges D_cap → False := by
      have hNd_app : (annDirEdges D_rem ++ annDirEdges D_cap).Nodup := by
        rw [← hDirApp]
        exact hOri_K.2.1
      exact fun {e} he₁ he₂ => (List.nodup_append.mp hNd_app).2.2 e he₁ e he₂ rfl
    have hRevBdry_iff : ∀ u w : R3,
        (u, w) ∈ annBdryEdges D_rem ↔ (w, u) ∈ annBdryEdges D_cap := by
      intro u w
      rw [hMem_bdryEdges, hMem_bdryEdges]
      dsimp only
      constructor
      · rintro ⟨huw_R, hwu_notR⟩
        have hwu_K : (w, u) ∈ annDirEdges K_comp := by
          apply hPaired_K (u, w)
          rw [hDirApp, List.mem_append]
          exact Or.inl huw_R
        rw [hDirApp, List.mem_append] at hwu_K
        rcases hwu_K with hwu_R | hwu_D
        · exact absurd hwu_R hwu_notR
        · exact ⟨hwu_D, fun huw_D => hDisj_dir huw_R huw_D⟩
      · rintro ⟨hwu_D, huw_notD⟩
        have huw_K : (u, w) ∈ annDirEdges K_comp := by
          apply hPaired_K (w, u)
          rw [hDirApp, List.mem_append]
          exact Or.inr hwu_D
        rw [hDirApp, List.mem_append] at huw_K
        rcases huw_K with huw_R | huw_D
        · exact ⟨huw_R, fun hwu_R => hDisj_dir hwu_R hwu_D⟩
        · exact absurd huw_D huw_notD
    let swapFn : R3 × R3 → R3 × R3 := fun e => (e.2, e.1)
    have hSwapInj : Function.Injective swapFn := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      dsimp only [swapFn] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl
    have hPerm_R_swap : (annBdryEdges D_rem).Perm ((annBdryEdges D_cap).map swapFn) := by
      rw [List.perm_ext_iff_of_nodup (hNd_bdryEdges hOri_R.2.1)
        ((hNd_bdryEdges hOri_D.2.1).map hSwapInj)]
      rintro ⟨u, w⟩
      rw [hRevBdry_iff u w]
      constructor
      · intro hwu
        exact List.mem_map.mpr ⟨(w, u), hwu, rfl⟩
      · intro hmap
        rcases List.mem_map.mp hmap with ⟨⟨a, b⟩, hab, hEq⟩
        dsimp only [swapFn] at hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hab
    have hPerm_R : (annBdryEdges D_rem).Perm (compRevCycEdges P_cap) :=
      hPerm_R_swap.trans (hPerm_D.map swapFn)
    have hLen_cyc : (compCycEdges P_cap).length = P_cap.length := by
      simp [compCycEdges]
    have hLen_rev : (compRevCycEdges P_cap).length = P_cap.length := by
      simp [compRevCycEdges, compCycEdges]
    have hLen_bdryR : (annBdryEdges D_rem).length = P_cap.length :=
      hPerm_R.length_eq.trans hLen_rev
    have hLen_bdryD : (annBdryEdges D_cap).length = P_cap.length :=
      hPerm_D.length_eq.trans hLen_cyc
    have hDrem_ne : D_rem ≠ [] := by
      intro hNil
      have h0 : (annBdryEdges D_rem).length = 0 := by
        rw [hNil]
        simp [annBdryEdges, annDirEdges]
      omega
    have hIdx_edges : ∀ (i : ℕ) (hi : i < P_cap.length),
        let j := (i + 1) % P_cap.length
        have hj : j < P_cap.length := Nat.mod_lt _ (by omega)
        (P_cap[i]'hi, P_cap[j]'hj) ∈ annDirEdges D_cap ∧
        (P_cap[j]'hj, P_cap[i]'hi) ∈ annDirEdges D_rem := by
      intro i hi j hj
      let i_fin : Fin P_cap.length := ⟨i, hi⟩
      have he_cyc : (P_cap[i]'hi, P_cap[j]'hj) ∈ compCycEdges P_cap := by
        unfold compCycEdges
        exact List.mem_map.mpr ⟨i_fin, List.mem_finRange i_fin, rfl⟩
      have he_bdryD : (P_cap[i]'hi, P_cap[j]'hj) ∈ annBdryEdges D_cap :=
        hPerm_D.mem_iff.mpr he_cyc
      have he_rev : (P_cap[j]'hj, P_cap[i]'hi) ∈ compRevCycEdges P_cap := by
        unfold compRevCycEdges
        exact List.mem_map.mpr ⟨(P_cap[i]'hi, P_cap[j]'hj), he_cyc, rfl⟩
      have he_bdryR : (P_cap[j]'hj, P_cap[i]'hi) ∈ annBdryEdges D_rem :=
        hPerm_R.mem_iff.mpr he_rev
      exact ⟨((hMem_bdryEdges D_cap _).mp he_bdryD).1,
        ((hMem_bdryEdges D_rem _).mp he_bdryR).1⟩
    have hVertInter_iff : ∀ v : R3,
        (v ∈ annSurfVerts D_rem ∧ v ∈ annSurfVerts D_cap) ↔ v ∈ P_cap := by
      intro v
      constructor
      · rintro ⟨hvR, hvD⟩
        exact hVerts_inter v hvD hvR
      · intro hvP
        rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, rfl⟩
        obtain ⟨heD, heR⟩ := hIdx_edges i hi
        exact ⟨(hDirEdge_verts heR).2, (hDirEdge_verts heD).1⟩
    have hP_pos : 0 < P_cap.length := by omega
    let v₀ : R3 := P_cap[0]'hP_pos
    have hConn_P : ∀ (i : ℕ) (hi : i < P_cap.length), conn D_rem v₀ (P_cap[i]'hi) := by
      intro i
      induction i with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk1
        have hk : k < P_cap.length := Nat.lt_of_succ_lt hk1
        have hprev : conn D_rem v₀ (P_cap[k]'hk) := ih hk
        have heR := (hIdx_edges k hk).2
        have hmod : (k + 1) % P_cap.length = k + 1 := Nat.mod_eq_of_lt hk1
        have hget_eq : P_cap[(k + 1) % P_cap.length]'(Nat.mod_lt _ (by omega)) = P_cap[k + 1]'hk1 := by
          congr 1
        rw [hget_eq] at heR
        exact hprev.tail (Or.inr heR)
    have hConn_memP : ∀ v ∈ P_cap, conn D_rem v₀ v := by
      intro v hvP
      rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, rfl⟩
      exact hConn_P i hi
    have hReflect : ∀ {x : R3}, conn K_comp v₀ x → x ∈ annSurfVerts D_rem → conn D_rem v₀ x := by
      intro x hW
      induction hW with
      | refl =>
        intro _
        exact Relation.ReflTransGen.refl
      | @tail y z _ hStep ih =>
        intro hz_R
        have hStep_split : adj D_rem y z ∨ adj D_cap y z := by
          rcases hStep with h1 | h2
          · rw [hDirApp, List.mem_append] at h1
            rcases h1 with h1R | h1D
            · exact Or.inl (Or.inl h1R)
            · exact Or.inr (Or.inl h1D)
          · rw [hDirApp, List.mem_append] at h2
            rcases h2 with h2R | h2D
            · exact Or.inl (Or.inr h2R)
            · exact Or.inr (Or.inr h2D)
        rcases hStep_split with hR | hD
        · have hy_R : y ∈ annSurfVerts D_rem := (hAdj_verts hR).1
          exact (ih hy_R).tail hR
        · have hz_D : z ∈ annSurfVerts D_cap := (hAdj_verts hD).2
          have hz_P : z ∈ P_cap := (hVertInter_iff z).mp ⟨hz_R, hz_D⟩
          exact hConn_memP z hz_P
    have hSub_R_K : ∀ {v : R3}, v ∈ annSurfVerts D_rem → v ∈ annSurfVerts K_comp := by
      intro v hv
      rcases (hMem_verts D_rem v).mp hv with ⟨t, ht, hvt⟩
      refine (hMem_verts K_comp v).mpr ⟨t, ?_, hvt⟩
      rw [hEq_comp, List.mem_append]
      exact Or.inl ht
    have hv₀_P : v₀ ∈ P_cap := List.getElem_mem hP_pos
    have hv₀_K : v₀ ∈ annSurfVerts K_comp :=
      hSub_R_K ((hVertInter_iff v₀).mpr hv₀_P).1
    have hSkel_R : ∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem, conn D_rem u w := by
      intro u hu w hw
      have hu_v0 : conn D_rem v₀ u := hReflect (hSkel_K v₀ hv₀_K u (hSub_R_K hu)) hu
      have hw_v0 : conn D_rem v₀ w := hReflect (hSkel_K v₀ hv₀_K w (hSub_R_K hw)) hw
      exact (hConn_symm hu_v0).trans hw_v0
    let V_K : Finset R3 := (annSurfVerts K_comp).toFinset
    let V_R : Finset R3 := (annSurfVerts D_rem).toFinset
    let V_D : Finset R3 := (annSurfVerts D_cap).toFinset
    let V_P : Finset R3 := P_cap.toFinset
    have hFinUnion : V_R ∪ V_D = V_K := by
      ext v
      simp only [V_R, V_D, V_K, Finset.mem_union, List.mem_toFinset, hMem_verts]
      rw [hEq_comp]
      constructor
      · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
        · exact ⟨t, List.mem_append.mpr (Or.inl ht), hv⟩
        · exact ⟨t, List.mem_append.mpr (Or.inr ht), hv⟩
      · rintro ⟨t, ht, hv⟩
        rcases List.mem_append.mp ht with htR | htD
        · exact Or.inl ⟨t, htR, hv⟩
        · exact Or.inr ⟨t, htD, hv⟩
    have hFinInter : V_R ∩ V_D = V_P := by
      ext v
      simp only [V_R, V_D, V_P, Finset.mem_inter, List.mem_toFinset]
      exact hVertInter_iff v
    have hCardAdd : V_K.card + V_P.card = V_R.card + V_D.card := by
      rw [← hFinUnion, ← hFinInter]
      exact Finset.card_union_add_card_inter V_R V_D
    have hCard_K : V_K.card = (annSurfVerts K_comp).length :=
      List.toFinset_card_of_nodup (hNd_verts K_comp)
    have hCard_R : V_R.card = (annSurfVerts D_rem).length :=
      List.toFinset_card_of_nodup (hNd_verts D_rem)
    have hCard_D : V_D.card = (annSurfVerts D_cap).length :=
      List.toFinset_card_of_nodup (hNd_verts D_cap)
    have hCard_P : V_P.card = P_cap.length :=
      List.toFinset_card_of_nodup hNd_P
    rw [hCard_K, hCard_P, hCard_R, hCard_D] at hCardAdd
    have hLen_K : K_comp.length = D_rem.length + D_cap.length := by
      rw [hEq_comp, List.length_append]
    have hLen_bdryK : (annBdryEdges K_comp).length = 0 := by
      rw [hBdryNil_K]; rfl
    have hChi_R : annNegTwoChi D_rem = annNegTwoChi K_comp + 2 := by
      unfold annNegTwoChi at hChi_D ⊢
      rw [hLen_K, hLen_bdryK, hLen_bdryR]
      rw [hLen_bdryD] at hChi_D
      omega
    exact ⟨hDrem_ne, hSkel_R, hPerm_R, hChi_R⟩

  
  have hSub_rem_surg : ∀ t ∈ K_rem, t ∈ K_surg :=
    fun t ht => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht)))
  have hSub_pos_surg : ∀ t ∈ D_pos, t ∈ K_surg :=
    fun t ht => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ht)))
  have hSub_neg_surg : ∀ t ∈ D_neg, t ∈ K_surg :=
    fun t ht => List.mem_append.mpr (Or.inr ht)

  have hConnClosed : ∀ (v₀ : R3) (M : List AnnTri3), (∀ t ∈ M, t ∈ K_surg) →
      ∀ t₁ ∈ M, ∀ t₂ ∈ M, (triVertSet t₁ ∩ triVertSet t₂).Nonempty →
      @decide (conn K_surg v₀ t₁.1) (Classical.propDecidable _) =
        @decide (conn K_surg v₀ t₂.1) (Classical.propDecidable _) := by
    rintro v₀ M hSubM t₁ ht₁ t₂ ht₂ ⟨x, hx₁, hx₂⟩
    have hc₁ : conn K_surg t₁.1 x := (hTri_vert_props (hSubM t₁ ht₁) hx₁).1
    have hc₂ : conn K_surg t₂.1 x := (hTri_vert_props (hSubM t₂ ht₂) hx₂).1
    have h12 : conn K_surg t₁.1 t₂.1 := hc₁.trans (hConn_symm hc₂)
    have h21 : conn K_surg t₂.1 t₁.1 := hConn_symm h12
    have hiff : conn K_surg v₀ t₁.1 ↔ conn K_surg v₀ t₂.1 :=
      ⟨fun h => h.trans h12, fun h => h.trans h21⟩
    by_cases h : conn K_surg v₀ t₁.1
    · have h' : conn K_surg v₀ t₂.1 := hiff.mp h
      simp [h, h']
    · have h' : ¬ conn K_surg v₀ t₂.1 := fun hc => h (hiff.mpr hc)
      simp [h, h']

  have hSdiff_disj : ∀ {U A B : Set R3}, U = A ∪ B → Disjoint A B → U \ A = B := by
    intro U A B hU hDisj
    ext x
    rw [hU]
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hxA | hxB, hnotA⟩
      · exact absurd hxA hnotA
      · exact hxB
    · intro hxB
      exact ⟨Or.inr hxB, fun hxA => Set.disjoint_left.mp hDisj hxA hxB⟩

  obtain ⟨t_pos, ht_pos⟩ := List.exists_mem_of_ne_nil D_pos hDpos_ne
  obtain ⟨t_neg, ht_neg⟩ := List.exists_mem_of_ne_nil D_neg hDneg_ne
  let v_pos : R3 := t_pos.1
  let v_neg : R3 := t_neg.1

  have hv_pos_verts : v_pos ∈ annSurfVerts D_pos :=
    (hTri_vert_props ht_pos (Or.inl rfl)).2.1
  have hv_neg_verts : v_neg ∈ annSurfVerts D_neg :=
    (hTri_vert_props ht_neg (Or.inl rfl)).2.1

  have hSkel_Dpos : ∀ u ∈ annSurfVerts D_pos, ∀ w ∈ annSurfVerts D_pos, conn D_pos u w :=
    (hPreconnIffSkel D_pos hOri_Dpos).mp hConn_Dpos
  have hSkel_Dneg : ∀ u ∈ annSurfVerts D_neg, ∀ w ∈ annSurfVerts D_neg, conn D_neg u w :=
    (hPreconnIffSkel D_neg hOri_Dneg).mp hConn_Dneg

  have hReach_Dpos : ∀ t ∈ D_pos, conn K_surg v_pos t.1 := by
    intro t ht
    exact hConn_mono hSub_pos_surg
      (hSkel_Dpos v_pos hv_pos_verts t.1 (hTri_vert_props ht (Or.inl rfl)).2.1)

  have hReach_Dneg : ∀ t ∈ D_neg, conn K_surg v_neg t.1 := by
    intro t ht
    exact hConn_mono hSub_neg_surg
      (hSkel_Dneg v_neg hv_neg_verts t.1 (hTri_vert_props ht (Or.inl rfl)).2.1)

  
  have hCover : ∀ t₀ ∈ K_surg, conn K_surg v_pos t₀.1 ∨ conn K_surg v_neg t₀.1 := by
    intro t₀ ht₀
    by_contra hNotOr
    rcases not_or.mp hNotOr with ⟨hn_pos, hn_neg⟩
    let q : AnnTri3 → Bool := fun t => @decide (conn K_surg t₀.1 t.1) (Classical.propDecidable _)
    have hq_pos_false : ∀ t ∈ D_pos, q t = false := by
      intro t ht
      dsimp only [q]
      simp only [decide_eq_false_iff_not]
      intro hc
      exact hn_pos ((hReach_Dpos t ht).trans (hConn_symm hc))
    have hq_neg_false : ∀ t ∈ D_neg, q t = false := by
      intro t ht
      dsimp only [q]
      simp only [decide_eq_false_iff_not]
      intro hc
      exact hn_neg ((hReach_Dneg t ht).trans (hConn_symm hc))
    have hFilt_Dpos : D_pos.filter q = [] :=
      List.filter_eq_nil_iff.mpr (fun t ht => by simp [hq_pos_false t ht])
    have hFilt_Dneg : D_neg.filter q = [] :=
      List.filter_eq_nil_iff.mpr (fun t ht => by simp [hq_neg_false t ht])
    have hFilt_surg_eq : K_surg.filter q = K_rem.filter q := by
      change ((K_rem ++ D_pos) ++ D_neg).filter q = K_rem.filter q
      rw [List.filter_append, List.filter_append, hFilt_Dpos, hFilt_Dneg,
        List.append_nil, List.append_nil]
    let M₀ := K_rem.filter q
    let M₀_c := K_rem.filter (fun t => !q t)
    obtain ⟨_, _, _, _, hDisj_surg_q, _, _, _, _⟩ :=
      hFilterSplit K_surg q hOri_surg (hConnClosed t₀.1 K_surg (fun _ h => h))
    rw [hFilt_surg_eq] at hDisj_surg_q
    obtain ⟨_, _, hCl_M₀, hCl_M₀c, hDisj_rem_q, hUnion_rem_q, _, _, _⟩ :=
      hFilterSplit K_rem q hOri_rem (hConnClosed t₀.1 K_rem hSub_rem_surg)
    have hSdiff_M₀ : annSurfCarrier K_rem \ annSurfCarrier M₀ = annSurfCarrier M₀_c :=
      hSdiff_disj hUnion_rem_q hDisj_rem_q
    have ht₀_M₀ : t₀ ∈ M₀ := by
      change t₀ ∈ K_rem.filter q
      rw [← hFilt_surg_eq]
      refine List.mem_filter.mpr ⟨ht₀, ?_⟩
      dsimp only [q]
      simp only [decide_eq_true_eq]
      exact Relation.ReflTransGen.refl
    have hNe_M₀ : (annSurfCarrier M₀).Nonempty :=
      ⟨t₀.1, t₀, ht₀_M₀, (hTri_vert_props ht₀_M₀ (Or.inl rfl)).2.2⟩
    have hSub_M₀ : annSurfCarrier M₀ ⊆ annSurfCarrier K_rem :=
      hCarrier_mono (fun _ ht => List.mem_of_mem_filter ht)
    have hCl_compl : IsClosed (annSurfCarrier K_rem \ annSurfCarrier M₀) := by
      rw [hSdiff_M₀]
      exact hCl_M₀c
    obtain ⟨y, hy_M₀, hy_bdry⟩ :=
      hClopen_reach (annSurfCarrier M₀) hNe_M₀ hSub_M₀ hCl_M₀ hCl_compl
    have hy_compl_surg : y ∈ annSurfCarrier (K_surg.filter (fun t => !q t)) := by
      rcases hy_bdry with hy_pos | hy_neg
      · rcases hBdrySub D_pos hy_pos with ⟨t, ht, hyt⟩
        refine ⟨t, List.mem_filter.mpr ⟨hSub_pos_surg t ht, ?_⟩, hyt⟩
        simp [hq_pos_false t ht]
      · rcases hBdrySub D_neg hy_neg with ⟨t, ht, hyt⟩
        refine ⟨t, List.mem_filter.mpr ⟨hSub_neg_surg t ht, ?_⟩, hyt⟩
        simp [hq_neg_false t ht]
    exact Set.disjoint_left.mp hDisj_surg_q hy_M₀ hy_compl_surg

  
  have hAbsorbSkel : ∀ (v₀ : R3),
      let q_v : AnnTri3 → Bool := fun t => @decide (conn K_surg v₀ t.1) (Classical.propDecidable _)
      let K_q := K_surg.filter q_v
      ∀ u ∈ annSurfVerts K_q, ∀ w ∈ annSurfVerts K_q, conn K_q u w := by
    intro v₀ q_v K_q
    have hAbsorb : ∀ {z : R3}, conn K_surg v₀ z → conn K_q v₀ z := by
      intro z hW
      induction hW with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y hWx hStep ih =>
        refine ih.tail ?_
        rcases hStep with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨t, ht, he_t⟩
          have hx_vt : x ∈ triVertSet t := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
            rcases he_t with hEq | hEq | hEq <;> { cases hEq; simp [triVertSet] }
          have hvt_conn : conn K_surg v₀ t.1 :=
            hWx.trans (hConn_symm (hTri_vert_props ht hx_vt).1)
          have ht_Kq : t ∈ K_q := by
            refine List.mem_filter.mpr ⟨ht, ?_⟩
            dsimp only [q_v]
            simp [hvt_conn]
          exact Or.inl (List.mem_flatMap.mpr ⟨t, ht_Kq, he_t⟩)
        · rcases List.mem_flatMap.mp h2 with ⟨t, ht, he_t⟩
          have hx_vt : x ∈ triVertSet t := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
            rcases he_t with hEq | hEq | hEq <;> { cases hEq; simp [triVertSet] }
          have hvt_conn : conn K_surg v₀ t.1 :=
            hWx.trans (hConn_symm (hTri_vert_props ht hx_vt).1)
          have ht_Kq : t ∈ K_q := by
            refine List.mem_filter.mpr ⟨ht, ?_⟩
            dsimp only [q_v]
            simp [hvt_conn]
          exact Or.inr (List.mem_flatMap.mpr ⟨t, ht_Kq, he_t⟩)
    have hToAnchor : ∀ {u : R3}, u ∈ annSurfVerts K_q → conn K_q v₀ u := by
      intro u hu
      rcases (hMem_verts K_q u).mp hu with ⟨t, ht_Kq, hu_vt⟩
      rcases List.mem_filter.mp ht_Kq with ⟨ht_surg, hqt⟩
      dsimp only [q_v] at hqt
      have hvt_conn : conn K_surg v₀ t.1 := of_decide_eq_true hqt
      exact hAbsorb (hvt_conn.trans (hTri_vert_props ht_surg hu_vt).1)
    intro u hu w hw
    exact (hConn_symm (hToAnchor hu)).trans (hToAnchor hw)

  
  by_cases hLink : conn K_surg v_pos v_neg
  · left
    refine (hPreconnIffSkel K_surg hOri_surg).mpr ?_
    have hToPos : ∀ {u : R3}, u ∈ annSurfVerts K_surg → conn K_surg v_pos u := by
      intro u hu
      rcases (hMem_verts K_surg u).mp hu with ⟨t, ht, hu_vt⟩
      have ht_conn : conn K_surg v_pos t.1 := by
        rcases hCover t ht with hpos | hneg
        · exact hpos
        · exact hLink.trans hneg
      exact ht_conn.trans (hTri_vert_props ht hu_vt).1
    intro u hu w hw
    exact (hConn_symm (hToPos hu)).trans (hToPos hw)
  · right
    let p : AnnTri3 → Bool := fun t => @decide (conn K_surg v_pos t.1) (Classical.propDecidable _)
    let K_pos : List AnnTri3 := K_surg.filter p
    let K_neg : List AnnTri3 := K_surg.filter (fun t => !p t)
    obtain ⟨hOri_Kpos, hOri_Kneg, _, _, hDisj_K, hCarr_union, _, hBdry_union, hChi_add⟩ :=
      hFilterSplit K_surg p hOri_surg (hConnClosed v_pos K_surg (fun _ h => h))
    have hp_pos_true : ∀ t ∈ D_pos, p t = true := by
      intro t ht
      dsimp only [p]
      simp [hReach_Dpos t ht]
    have hp_neg_false : ∀ t ∈ D_neg, p t = false := by
      intro t ht
      dsimp only [p]
      simp only [decide_eq_false_iff_not]
      intro hc
      exact hLink (hc.trans (hConn_symm (hReach_Dneg t ht)))
    have ht_pos_Kpos : t_pos ∈ K_pos :=
      List.mem_filter.mpr ⟨hSub_pos_surg t_pos ht_pos, hp_pos_true t_pos ht_pos⟩
    have ht_neg_Kneg : t_neg ∈ K_neg :=
      List.mem_filter.mpr ⟨hSub_neg_surg t_neg ht_neg, by simp [hp_neg_false t_neg ht_neg]⟩
    have hKpos_ne : K_pos ≠ [] := List.ne_nil_of_mem ht_pos_Kpos
    have hKneg_ne : K_neg ≠ [] := List.ne_nil_of_mem ht_neg_Kneg
    have hSkel_Kpos : ∀ u ∈ annSurfVerts K_pos, ∀ w ∈ annSurfVerts K_pos, conn K_pos u w :=
      hAbsorbSkel v_pos
    have hPre_Kpos : IsPreconnected (annSurfCarrier K_pos) :=
      (hPreconnIffSkel K_pos hOri_Kpos).mpr hSkel_Kpos
    let p_neg : AnnTri3 → Bool := fun t => @decide (conn K_surg v_neg t.1) (Classical.propDecidable _)
    have hKneg_eq : K_neg = K_surg.filter p_neg := by
      refine List.filter_congr ?_
      intro t ht
      dsimp only [p, p_neg]
      by_cases hc_pos : conn K_surg v_pos t.1
      · have hc_not_neg : ¬ conn K_surg v_neg t.1 := fun hc_neg =>
          hLink (hc_pos.trans (hConn_symm hc_neg))
        simp [hc_pos, hc_not_neg]
      · have hc_neg : conn K_surg v_neg t.1 := by
          rcases hCover t ht with h1 | h2
          · exact absurd h1 hc_pos
          · exact h2
        simp [hc_pos, hc_neg]
    have hSkel_Kneg : ∀ u ∈ annSurfVerts K_neg, ∀ w ∈ annSurfVerts K_neg, conn K_neg u w := by
      rw [hKneg_eq]
      exact hAbsorbSkel v_neg
    have hPre_Kneg : IsPreconnected (annSurfCarrier K_neg) :=
      (hPreconnIffSkel K_neg hOri_Kneg).mpr hSkel_Kneg

    let D_rem_pos : List AnnTri3 := K_rem.filter p
    let D_rem_neg : List AnnTri3 := K_rem.filter (fun t => !p t)
    obtain ⟨hOri_Rpos, hOri_Rneg, hCl_Rpos, hCl_Rneg, hDisj_R, hUnion_R, _, _, _⟩ :=
      hFilterSplit K_rem p hOri_rem (hConnClosed v_pos K_rem hSub_rem_surg)

    have hKpos_decomp : K_pos = D_rem_pos ++ D_pos := by
      change ((K_rem ++ D_pos) ++ D_neg).filter p = K_rem.filter p ++ D_pos
      have hFp_pos : D_pos.filter p = D_pos := List.filter_eq_self.mpr hp_pos_true
      have hFp_neg : D_neg.filter p = [] :=
        List.filter_eq_nil_iff.mpr (fun t ht => by simp [hp_neg_false t ht])
      rw [List.filter_append, List.filter_append, hFp_pos, hFp_neg, List.append_nil]

    have hKneg_decomp : K_neg = D_rem_neg ++ D_neg := by
      change ((K_rem ++ D_pos) ++ D_neg).filter (fun t => !p t) =
        K_rem.filter (fun t => !p t) ++ D_neg
      have hFn_pos : D_pos.filter (fun t => !p t) = [] :=
        List.filter_eq_nil_iff.mpr (fun t ht => by simp [hp_pos_true t ht])
      have hFn_neg : D_neg.filter (fun t => !p t) = D_neg :=
        List.filter_eq_self.mpr (fun t ht => by simp [hp_neg_false t ht])
      rw [List.filter_append, List.filter_append, hFn_pos, hFn_neg, List.append_nil]

    have hRem_pos_goal : annBdryCarrier K_pos = ∅ →
        ∃ D_rem : List AnnTri3,
          D_rem ≠ [] ∧
          IsOrientedTriSurf2 D_rem ∧
          (∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem, conn D_rem u w) ∧
          (annBdryEdges D_rem).Perm (compRevCycEdges P_pos) ∧
          annSurfCarrier D_rem ⊆ annSurfCarrier S ∧
          annNegTwoChi D_rem = annNegTwoChi K_pos + 2 := by
      intro hEmpty_pos
      have hVerts_pos_R : ∀ v ∈ annSurfVerts D_pos, v ∈ annSurfVerts D_rem_pos → v ∈ P_pos := by
        intro v hvD hvR
        rcases (hMem_verts D_rem_pos v).mp hvR with ⟨t, ht, hvt⟩
        have hv_rem : v ∈ annSurfVerts K_rem :=
          (hMem_verts K_rem v).mpr ⟨t, List.mem_of_mem_filter ht, hvt⟩
        exact (hVerts_Dpos v hvD).mp hv_rem
      obtain ⟨hNe_R, hSkel_R, hPerm_R, hChi_R⟩ :=
        hExciseCap K_pos D_rem_pos D_pos P_pos hKpos_decomp
          hOri_Kpos hOri_Rpos hOri_Dpos hChi_Dpos hSkel_Kpos
          hLen_Ppos hNodup_Ppos hPerm_Dpos hVerts_pos_R hEmpty_pos
      have hSub_Rpos_S : annSurfCarrier D_rem_pos ⊆ annSurfCarrier S := by
        refine hClopen_S (annSurfCarrier D_rem_pos)
          (hCarrier_mono (fun _ ht => List.mem_of_mem_filter ht))
          hCl_Rpos
          ?_
          ?_
        · rw [hSdiff_disj hUnion_R hDisj_R]
          exact hCl_Rneg
        · have hSub1 : annSurfCarrier D_rem_pos ⊆ annSurfCarrier K_pos := by
            rw [hKpos_decomp]
            exact hCarrier_mono (fun _ ht => List.mem_append.mpr (Or.inl ht))
          have hSub2 : annBdryCarrier K_pre ⊆ annSurfCarrier K_neg := by
            rw [← hBdry_surg, hBdry_union, hEmpty_pos, Set.empty_union]
            exact hBdrySub K_neg
          exact hDisj_K.mono hSub1 hSub2
      exact ⟨D_rem_pos, hNe_R, hOri_Rpos, hSkel_R, hPerm_R, hSub_Rpos_S, hChi_R⟩

    have hRem_neg_goal : annBdryCarrier K_neg = ∅ →
        ∃ D_rem : List AnnTri3,
          D_rem ≠ [] ∧
          IsOrientedTriSurf2 D_rem ∧
          (∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem, conn D_rem u w) ∧
          (annBdryEdges D_rem).Perm (compRevCycEdges P_neg) ∧
          annSurfCarrier D_rem ⊆ annSurfCarrier S ∧
          annNegTwoChi D_rem = annNegTwoChi K_neg + 2 := by
      intro hEmpty_neg
      have hVerts_neg_R : ∀ v ∈ annSurfVerts D_neg, v ∈ annSurfVerts D_rem_neg → v ∈ P_neg := by
        intro v hvD hvR
        rcases (hMem_verts D_rem_neg v).mp hvR with ⟨t, ht, hvt⟩
        have hv_rem : v ∈ annSurfVerts K_rem :=
          (hMem_verts K_rem v).mpr ⟨t, List.mem_of_mem_filter ht, hvt⟩
        exact (hVerts_Dneg v hvD).mp hv_rem
      obtain ⟨hNe_R, hSkel_R, hPerm_R, hChi_R⟩ :=
        hExciseCap K_neg D_rem_neg D_neg P_neg hKneg_decomp
          hOri_Kneg hOri_Rneg hOri_Dneg hChi_Dneg hSkel_Kneg
          hLen_Pneg hNodup_Pneg hPerm_Dneg hVerts_neg_R hEmpty_neg
      have hSub_Rneg_S : annSurfCarrier D_rem_neg ⊆ annSurfCarrier S := by
        refine hClopen_S (annSurfCarrier D_rem_neg)
          (hCarrier_mono (fun _ ht => List.mem_of_mem_filter ht))
          hCl_Rneg
          ?_
          ?_
        · have hUnion_comm : annSurfCarrier K_rem = annSurfCarrier D_rem_neg ∪ annSurfCarrier D_rem_pos := by
            rw [hUnion_R, Set.union_comm]
          rw [hSdiff_disj hUnion_comm hDisj_R.symm]
          exact hCl_Rpos
        · have hSub1 : annSurfCarrier D_rem_neg ⊆ annSurfCarrier K_neg := by
            rw [hKneg_decomp]
            exact hCarrier_mono (fun _ ht => List.mem_append.mpr (Or.inl ht))
          have hSub2 : annBdryCarrier K_pre ⊆ annSurfCarrier K_pos := by
            rw [← hBdry_surg, hBdry_union, hEmpty_neg, Set.union_empty]
            exact hBdrySub K_pos
          exact hDisj_K.symm.mono hSub1 hSub2
      exact ⟨D_rem_neg, hNe_R, hOri_Rneg, hSkel_R, hPerm_R, hSub_Rneg_S, hChi_R⟩

    exact ⟨K_pos, K_neg,
      fun _ ht => List.mem_of_mem_filter ht,
      fun _ ht => List.mem_of_mem_filter ht,
      hKpos_ne, hKneg_ne,
      hOri_Kpos, hOri_Kneg,
      hPre_Kpos, hPre_Kneg,
      hDisj_K, hCarr_union, hBdry_union, hChi_add,
      hRem_pos_goal, hRem_neg_goal⟩


theorem no_single_bdry_surf_retract_to_addCircle : ∀ (M : List AnnTri3) (A : Set R3) (ψ : R3 → AddCircle (1 : ℝ)),
      M ≠ [] →
      IsOrientedTriSurf2 M →
      IsClosed A →
      A.Nonempty →
      IsPreconnected A →
      annBdryCarrier M = A →
      ContinuousOn ψ (annSurfCarrier M) →
      Set.BijOn ψ A Set.univ →
      False :=
by
  intro M A ψ _hM_ne hSurf _hClosedA hNeA hPreA hBdryA hContψ hBijψ
  
  
  
  have hTriDist : ∀ t ∈ M, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hnc := hSurf.2.2.1 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        rw [h12]; ext x; simp
      rw [hset] at hnc
      exact hnc (collinear_pair ℝ t.1 t.2.2)
    · intro h23
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        rw [h23]; ext x; simp
      rw [hset] at hnc
      exact hnc (collinear_pair ℝ t.1 t.2.2)
    · intro h31
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        rw [h31]; ext x; simp; tauto
      rw [hset] at hnc
      exact hnc (collinear_pair ℝ t.1 t.2.1)

  have hVertMem : ∀ {t : AnnTri3}, t ∈ M →
      t.1 ∈ annSurfVerts M ∧ t.2.1 ∈ annSurfVerts M ∧ t.2.2 ∈ annSurfVerts M := by
    intro t ht
    unfold annSurfVerts
    let _ : DecidableEq R3 := Classical.decEq R3
    refine ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩

  have hDirEdgeProps : ∀ {x y : R3}, (x, y) ∈ annDirEdges M →
      x ≠ y ∧ x ∈ annSurfVerts M ∧ y ∈ annSurfVerts M ∧
      ∃ t ∈ M, ({x, y} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro x y hxy
    unfold annDirEdges at hxy
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hxy
    obtain ⟨hd12, hd23, hd31⟩ := hTriDist t ht
    obtain ⟨hv1, hv2, hv3⟩ := hVertMem ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hd12, hv1, hv2, t, ht, fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto⟩
    · exact ⟨hd23, hv2, hv3, t, ht, fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto⟩
    · exact ⟨hd31, hv3, hv1, t, ht, fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto⟩

  have hMemBdry : ∀ e : R3 × R3,
      e ∈ annBdryEdges M ↔ e ∈ annDirEdges M ∧ (e.2, e.1) ∉ annDirEdges M := by
    intro e
    unfold annBdryEdges
    simp only [List.mem_filter, decide_eq_true_eq]

  have hNodupB : (annBdryEdges M).Nodup := hSurf.2.1.filter _
  have hNoLoopB : ∀ x : R3, (x, x) ∉ annBdryEdges M := fun x hx =>
    (hDirEdgeProps ((hMemBdry (x, x)).mp hx).1).1 rfl
  have hAntiB : ∀ x y : R3, (x, y) ∈ annBdryEdges M → (y, x) ∉ annBdryEdges M :=
    fun x y hxy hyx => ((hMemBdry (x, y)).mp hxy).2 ((hMemBdry (y, x)).mp hyx).1

  have hLinkMem : ∀ v a b : R3,
      (a, b) ∈ annLinkArrows M v ↔
        ∃ t ∈ M, (v = t.1 ∧ a = t.2.1 ∧ b = t.2.2) ∨
                 (v = t.2.1 ∧ a = t.2.2 ∧ b = t.1) ∨
                 (v = t.2.2 ∧ a = t.1 ∧ b = t.2.1) := by
    intro v a b
    unfold annLinkArrows
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hopt⟩
      simp only [decide_eq_true_eq] at hopt
      split_ifs at hopt with h1 h2 h3
      · simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        exact ⟨t, ht, Or.inl ⟨h1, hopt.1.symm, hopt.2.symm⟩⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        exact ⟨t, ht, Or.inr (Or.inl ⟨h2, hopt.1.symm, hopt.2.symm⟩)⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        exact ⟨t, ht, Or.inr (Or.inr ⟨h3, hopt.1.symm, hopt.2.symm⟩)⟩
    · rintro ⟨t, ht, hcase⟩
      obtain ⟨hd12, hd23, hd31⟩ := hTriDist t ht
      refine ⟨t, ht, ?_⟩
      simp only [decide_eq_true_eq]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp
      · simp [hd12.symm]
      · simp [hd31, hd23.symm]

  have hOutLink : ∀ v w : R3,
      (v, w) ∈ annDirEdges M ↔ w ∈ (annLinkArrows M v).map Prod.fst := by
    intro v w
    rw [List.mem_map]
    unfold annDirEdges
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.1, t.2.2), (hLinkMem t.1 t.2.1 t.2.2).mpr ⟨t, ht, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
      · exact ⟨(t.2.2, t.1), (hLinkMem t.2.1 t.2.2 t.1).mpr ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
      · exact ⟨(t.1, t.2.1), (hLinkMem t.2.2 t.1 t.2.1).mpr ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rcases (hLinkMem v a b).mp hab with ⟨t, ht, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
        exact ⟨t, ht, by simp⟩

  have hInLink : ∀ u v : R3,
      (u, v) ∈ annDirEdges M ↔ u ∈ (annLinkArrows M v).map Prod.snd := by
    intro u v
    rw [List.mem_map]
    unfold annDirEdges
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.2, t.1), (hLinkMem t.2.1 t.2.2 t.1).mpr ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
      · exact ⟨(t.1, t.2.1), (hLinkMem t.2.2 t.1 t.2.1).mpr ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
      · exact ⟨(t.2.1, t.2.2), (hLinkMem t.1 t.2.1 t.2.2).mpr ⟨t, ht, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rcases (hLinkMem v a b).mp hab with ⟨t, ht, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
        exact ⟨t, ht, by simp⟩

  have hDegB : ∀ v : R3,
      ((∃ w : R3, (v, w) ∈ annBdryEdges M) ↔ (∃ u : R3, (u, v) ∈ annBdryEdges M)) ∧
      (∀ w₁ w₂ : R3, (v, w₁) ∈ annBdryEdges M → (v, w₂) ∈ annBdryEdges M → w₁ = w₂) ∧
      (∀ u₁ u₂ : R3, (u₁, v) ∈ annBdryEdges M → (u₂, v) ∈ annBdryEdges M → u₁ = u₂) := by
    intro v
    by_cases hv : v ∈ annSurfVerts M
    · obtain ⟨us, hUsNodup, _, hFan⟩ := hSurf.2.2.2.2 v hv
      rcases hFan with ⟨_, hPermCyc⟩ | ⟨hk2, hPermLin⟩
      · have hOutEq : ∀ w : R3, (v, w) ∈ annDirEdges M ↔ w ∈ us := by
          intro w
          rw [hOutLink, (hPermCyc.map Prod.fst).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
          · intro hw
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            exact ⟨⟨j, hj⟩, rfl⟩
        have hInEq : ∀ w : R3, (w, v) ∈ annDirEdges M ↔ w ∈ us := by
          intro w
          rw [hInLink, (hPermCyc.map Prod.snd).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, rfl⟩; exact List.getElem_mem _
          · intro hw
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            by_cases hj0 : j = 0
            · refine ⟨⟨us.length - 1, by omega⟩, ?_⟩
              dsimp only
              have hmod : (us.length - 1 + 1) % us.length = 0 := by
                rw [show us.length - 1 + 1 = us.length by omega, Nat.mod_self]
              simp [hj0, hmod]
            · refine ⟨⟨j - 1, by omega⟩, ?_⟩
              dsimp only
              have hmod : (j - 1 + 1) % us.length = j := by
                rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
              simp [hmod]
        have hNoOut : ∀ w : R3, (v, w) ∉ annBdryEdges M := fun w hvw =>
          ((hMemBdry (v, w)).mp hvw).2 ((hInEq w).mpr ((hOutEq w).mp ((hMemBdry (v, w)).mp hvw).1))
        have hNoIn : ∀ u : R3, (u, v) ∉ annBdryEdges M := fun u huv =>
          ((hMemBdry (u, v)).mp huv).2 ((hOutEq u).mpr ((hInEq u).mp ((hMemBdry (u, v)).mp huv).1))
        exact ⟨⟨fun ⟨w, hw⟩ => absurd hw (hNoOut w), fun ⟨u, hu⟩ => absurd hu (hNoIn u)⟩,
          fun w₁ _ hw₁ _ => absurd hw₁ (hNoOut w₁),
          fun u₁ _ hu₁ _ => absurd hu₁ (hNoIn u₁)⟩
      · have hOutLin : ∀ w : R3, (v, w) ∈ annDirEdges M ↔
            ∃ i : Fin (us.length - 1), us[i.val]'(by omega) = w := by
          intro w
          rw [hOutLink, (hPermLin.map Prod.fst).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
        have hInLin : ∀ u : R3, (u, v) ∈ annDirEdges M ↔
            ∃ j : Fin (us.length - 1), us[j.val + 1]'(by omega) = u := by
          intro u
          rw [hInLink, (hPermLin.map Prod.snd).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
        have hOutChar : ∀ w : R3, (v, w) ∈ annBdryEdges M ↔ w = us[0]'(by omega) := by
          intro w
          rw [hMemBdry]; dsimp only; rw [hOutLin, hInLin]
          constructor
          · rintro ⟨⟨i, rfl⟩, hnot⟩
            by_cases hi0 : i.val = 0
            · simp [hi0]
            · exfalso
              refine hnot ⟨⟨i.val - 1, by omega⟩, ?_⟩
              have heq : i.val - 1 + 1 = i.val := by omega
              simp [heq]
          · rintro rfl
            refine ⟨⟨⟨0, by omega⟩, rfl⟩, ?_⟩
            rintro ⟨j, hjEq⟩
            have hinj := (hUsNodup.getElem_inj_iff (i := j.val + 1) (j := 0)
              (hi := by omega) (hj := by omega)).mp hjEq
            omega
        have hInChar : ∀ u : R3, (u, v) ∈ annBdryEdges M ↔ u = us[us.length - 1]'(by omega) := by
          intro u
          rw [hMemBdry]; dsimp only; rw [hInLin, hOutLin]
          constructor
          · rintro ⟨⟨j, rfl⟩, hnot⟩
            by_cases hjLast : j.val + 1 = us.length - 1
            · simp [hjLast]
            · exfalso; exact hnot ⟨⟨j.val + 1, by omega⟩, rfl⟩
          · rintro rfl
            refine ⟨⟨⟨us.length - 2, by omega⟩, ?_⟩, ?_⟩
            · have heq : us.length - 2 + 1 = us.length - 1 := by omega
              simp [heq]
            · rintro ⟨i, hiEq⟩
              have hinj := (hUsNodup.getElem_inj_iff (i := i.val) (j := us.length - 1)
                (hi := by omega) (hj := by omega)).mp hiEq
              omega
        refine ⟨⟨fun _ => ⟨us[us.length - 1]'(by omega), (hInChar _).mpr rfl⟩,
                 fun _ => ⟨us[0]'(by omega), (hOutChar _).mpr rfl⟩⟩,
                fun w₁ w₂ hw₁ hw₂ => ((hOutChar w₁).mp hw₁).trans ((hOutChar w₂).mp hw₂).symm,
                fun u₁ u₂ hu₁ hu₂ => ((hInChar u₁).mp hu₁).trans ((hInChar u₂).mp hu₂).symm⟩
    · have hNoOut : ∀ w : R3, (v, w) ∉ annBdryEdges M := fun w hvw =>
        hv (hDirEdgeProps ((hMemBdry (v, w)).mp hvw).1).2.1
      have hNoIn : ∀ u : R3, (u, v) ∉ annBdryEdges M := fun u huv =>
        hv (hDirEdgeProps ((hMemBdry (u, v)).mp huv).1).2.2.1
      exact ⟨⟨fun ⟨w, hw⟩ => absurd hw (hNoOut w), fun ⟨u, hu⟩ => absurd hu (hNoIn u)⟩,
        fun w₁ _ hw₁ _ => absurd hw₁ (hNoOut w₁),
        fun u₁ _ hu₁ _ => absurd hu₁ (hNoIn u₁)⟩

  have hDigraphDecomp : ∀ n : ℕ, ∀ B : List (R3 × R3),
      B.length = n →
      B.Nodup →
      (∀ x : R3, (x, x) ∉ B) →
      (∀ x y : R3, (x, y) ∈ B → (y, x) ∉ B) →
      (∀ v : R3,
        ((∃ w : R3, (v, w) ∈ B) ↔ (∃ u : R3, (u, v) ∈ B)) ∧
        (∀ w₁ w₂ : R3, (v, w₁) ∈ B → (v, w₂) ∈ B → w₁ = w₂) ∧
        (∀ u₁ u₂ : R3, (u₁, v) ∈ B → (u₂, v) ∈ B → u₁ = u₂)) →
      ∃ cycles : List (List R3),
        (∀ D ∈ cycles, 3 ≤ D.length ∧ D.Nodup) ∧
        cycles.Pairwise (fun D₁ D₂ => ∀ x ∈ D₁, x ∉ D₂) ∧
        B.Perm (cycles.flatMap compCycEdges) := by
    intro n
    refine WellFoundedLT.induction
      (motive := fun n : ℕ => ∀ B : List (R3 × R3),
        B.length = n →
        B.Nodup →
        (∀ x : R3, (x, x) ∉ B) →
        (∀ x y : R3, (x, y) ∈ B → (y, x) ∉ B) →
        (∀ v : R3,
          ((∃ w : R3, (v, w) ∈ B) ↔ (∃ u : R3, (u, v) ∈ B)) ∧
          (∀ w₁ w₂ : R3, (v, w₁) ∈ B → (v, w₂) ∈ B → w₁ = w₂) ∧
          (∀ u₁ u₂ : R3, (u₁, v) ∈ B → (u₂, v) ∈ B → u₁ = u₂)) →
        ∃ cycles : List (List R3),
          (∀ D ∈ cycles, 3 ≤ D.length ∧ D.Nodup) ∧
          cycles.Pairwise (fun D₁ D₂ => ∀ x ∈ D₁, x ∉ D₂) ∧
          B.Perm (cycles.flatMap compCycEdges))
      n ?_
    intro m ih B hLen hBNodup hBNoLoop hBAnti hBDeg
    cases B with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons e₀ B_tl =>
      let v₀ : R3 := e₀.1
      let w₀ : R3 := e₀.2
      let B_cur : List (R3 × R3) := e₀ :: B_tl
      have hv₀_mem : (v₀, w₀) ∈ B_cur := by simp [B_cur, v₀, w₀]
      let OutV : R3 → Prop := fun x => ∃ y : R3, (x, y) ∈ B_cur
      have hv₀_out : OutV v₀ := ⟨w₀, hv₀_mem⟩
      let σ : R3 → R3 := fun x =>
        @dite R3 (OutV x) (Classical.propDecidable _) (fun hx => Classical.choose hx) (fun _ => x)
      have hσ_mem : ∀ {x : R3}, OutV x → (x, σ x) ∈ B_cur := by
        intro x hx; dsimp only [σ]; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec hx
      have hσ_eq : ∀ {x y : R3}, (x, y) ∈ B_cur → σ x = y := fun hxy =>
        (hBDeg _).2.1 _ _ (hσ_mem ⟨_, hxy⟩) hxy
      have hOut_step : ∀ {x : R3}, OutV x → OutV (σ x) := fun hx =>
        (hBDeg (σ _)).1.mpr ⟨_, hσ_mem hx⟩
      have hOut_iter : ∀ k : ℕ, OutV (σ^[k] v₀) := by
        intro k; induction k with
        | zero => exact hv₀_out
        | succ k ihk => rw [Function.iterate_succ_apply']; exact hOut_step ihk
      have hσ_inj : ∀ {x₁ x₂ : R3}, OutV x₁ → OutV x₂ → σ x₁ = σ x₂ → x₁ = x₂ := by
        intro x₁ x₂ hx₁ hx₂ hEq
        have hm₁ := hσ_mem hx₁; rw [hEq] at hm₁
        exact (hBDeg (σ x₂)).2.2 x₁ x₂ hm₁ (hσ_mem hx₂)
      have hIter_cancel : ∀ (i d : ℕ), σ^[i] v₀ = σ^[i + d] v₀ → v₀ = σ^[d] v₀ := by
        intro i; induction i with
        | zero => intro _ h; simpa using h
        | succ i ihi =>
          intro d h
          rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          exact ihi d (hσ_inj (hOut_iter i) (hOut_iter (i + d)) h)
      have hExPer : ∃ p : ℕ, 0 < p ∧ σ^[p] v₀ = v₀ := by
        let _ : DecidableEq R3 := Classical.decEq R3
        let S_B : Finset R3 := (B_cur.map Prod.fst).toFinset
        have hInSB : ∀ k : ℕ, σ^[k] v₀ ∈ S_B := fun k =>
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨(σ^[k] v₀, σ (σ^[k] v₀)), hσ_mem (hOut_iter k), rfl⟩)
        have hCardLt : Fintype.card ↥S_B < Fintype.card (Fin (B_cur.length + 1)) := by
          rw [Fintype.card_coe, Fintype.card_fin]
          have hle : S_B.card ≤ (B_cur.map Prod.fst).length := List.toFinset_card_le _
          rw [List.length_map] at hle; omega
        obtain ⟨r₁, r₂, hr_ne, hr_eq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (B_cur.length + 1) =>
            (⟨σ^[r.val] v₀, hInSB r.val⟩ : ↥S_B)) hCardLt
        have hValEq : σ^[r₁.val] v₀ = σ^[r₂.val] v₀ := Subtype.mk.inj hr_eq
        rcases Nat.lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
        · refine ⟨r₂.val - r₁.val, by omega, ?_⟩
          have hadd : r₁.val + (r₂.val - r₁.val) = r₂.val := by omega
          rw [← hadd] at hValEq
          exact (hIter_cancel r₁.val (r₂.val - r₁.val) hValEq).symm
        · exact absurd (Fin.ext heq) hr_ne
        · refine ⟨r₁.val - r₂.val, by omega, ?_⟩
          have hadd : r₂.val + (r₁.val - r₂.val) = r₁.val := by omega
          rw [← hadd] at hValEq
          exact (hIter_cancel r₂.val (r₁.val - r₂.val) hValEq.symm).symm
      let _ : DecidablePred (fun p : ℕ => 0 < p ∧ σ^[p] v₀ = v₀) := Classical.decPred _
      let m₀ : ℕ := Nat.find hExPer
      have hm₀_spec : 0 < m₀ ∧ σ^[m₀] v₀ = v₀ := Nat.find_spec hExPer
      have hm₀_min : ∀ p : ℕ, p < m₀ → ¬ (0 < p ∧ σ^[p] v₀ = v₀) := fun p hp => Nat.find_min hExPer hp
      have hm₀_ge3 : 3 ≤ m₀ := by
        have hm0_pos : 0 < m₀ := hm₀_spec.1
        have hm0_ne1 : m₀ ≠ 1 := by
          intro h1
          have hfix : σ v₀ = v₀ := by simpa [h1] using hm₀_spec.2
          have hloop := hσ_mem hv₀_out; rw [hfix] at hloop
          exact hBNoLoop v₀ hloop
        have hm0_ne2 : m₀ ≠ 2 := by
          intro h2
          have hfix2 : σ (σ v₀) = v₀ := by simpa [h2, Function.iterate_succ_apply'] using hm₀_spec.2
          have he1 := hσ_mem hv₀_out
          have he2 := hσ_mem (hOut_step hv₀_out); rw [hfix2] at he2
          exact hBAnti v₀ (σ v₀) he1 he2
        omega
      let C₀ : List R3 := (List.range m₀).map (fun k => σ^[k] v₀)
      have hCLen : C₀.length = m₀ := by simp [C₀]
      have hCGet : ∀ (k : ℕ) (hk : k < C₀.length), C₀[k]'hk = σ^[k] v₀ := by intro k hk; simp [C₀]
      have hCNodup : C₀.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        have hi_lt : i.val < m₀ := hCLen ▸ i.isLt
        have hj_lt : j.val < m₀ := hCLen ▸ j.isLt
        have hEq : σ^[i.val] v₀ = σ^[j.val] v₀ := by simpa [List.get_eq_getElem, C₀] using hij
        rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
        · exfalso
          have hadd : i.val + (j.val - i.val) = j.val := by omega
          rw [← hadd] at hEq
          exact hm₀_min (j.val - i.val) (by omega) ⟨by omega, (hIter_cancel _ _ hEq).symm⟩
        · exact Fin.ext heq
        · exfalso
          have hadd : j.val + (i.val - j.val) = i.val := by omega
          rw [← hadd] at hEq
          exact hm₀_min (i.val - j.val) (by omega) ⟨by omega, (hIter_cancel _ _ hEq.symm).symm⟩
      have hCNext : ∀ i : Fin C₀.length,
          C₀[(i.val + 1) % C₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            σ (C₀[i.val]'i.isLt) := by
        rintro ⟨iv, hiv⟩; dsimp only
        have hi_lt : iv < m₀ := hCLen ▸ hiv
        rw [hCGet, hCGet]
        by_cases hlast : iv + 1 = m₀
        · have hmod : (iv + 1) % C₀.length = 0 := by rw [hCLen, hlast, Nat.mod_self]
          rw [hmod]; simp only [Function.iterate_zero_apply]
          calc v₀ = σ^[m₀] v₀ := hm₀_spec.2.symm
            _ = σ^[iv + 1] v₀ := by rw [hlast]
            _ = σ (σ^[iv] v₀) := Function.iterate_succ_apply' σ iv v₀
        · have hmod : (iv + 1) % C₀.length = iv + 1 := by
            rw [hCLen]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod, Function.iterate_succ_apply']
      have hCycEdgesNodup : (compCycEdges C₀).Nodup := by
        unfold compCycEdges
        refine (List.nodup_finRange C₀.length).map ?_
        intro i j hij
        exact Fin.ext ((hCNodup.getElem_inj_iff).mp (Prod.mk.inj hij).1)
      have hEdgeC_iff : ∀ e : R3 × R3,
          e ∈ compCycEdges C₀ ↔ e ∈ B_cur ∧ e.1 ∈ C₀ := by
        intro ⟨x, y⟩; unfold compCycEdges
        simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨i, rfl, rfl⟩
          rw [hCNext i]
          have hOutCi : OutV (C₀[i.val]'i.isLt) := by rw [hCGet]; exact hOut_iter i.val
          exact ⟨hσ_mem hOutCi, List.getElem_mem i.isLt⟩
        · rintro ⟨hxyB, hxC⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxC
          refine ⟨⟨k, hk⟩, rfl, ?_⟩
          rw [hCNext ⟨k, hk⟩]; exact hσ_eq hxyB
      have hClopenC : ∀ {x y : R3}, (x, y) ∈ B_cur → (x ∈ C₀ ↔ y ∈ C₀) := by
        intro x y hxyB
        constructor
        · intro hxC
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxC
          have hy_eq : y = C₀[(k + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) := by
            rw [hCNext ⟨k, hk⟩]; exact (hσ_eq hxyB).symm
          rw [hy_eq]; exact List.getElem_mem _
        · intro hyC
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyC
          have hj_m : j < m₀ := hCLen ▸ hj
          let i_prev : ℕ := if j = 0 then m₀ - 1 else j - 1
          have hi_lt : i_prev < C₀.length := by rw [hCLen]; dsimp [i_prev]; split_ifs <;> omega
          have hmod_prev : (i_prev + 1) % C₀.length = j := by
            rw [hCLen]; dsimp [i_prev]; split_ifs with hj0
            · rw [hj0, show m₀ - 1 + 1 = m₀ by omega, Nat.mod_self]
            · rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj_m]
          have hσ_prev : σ (C₀[i_prev]'hi_lt) = C₀[j]'hj := by
            rw [← hCNext ⟨i_prev, hi_lt⟩]; simp [hmod_prev]
          have hOut_prev : OutV (C₀[i_prev]'hi_lt) := by rw [hCGet]; exact hOut_iter i_prev
          have hMem_prev : (C₀[i_prev]'hi_lt, C₀[j]'hj) ∈ B_cur := by
            have hm := hσ_mem hOut_prev; rwa [hσ_prev] at hm
          have hx_eq : x = C₀[i_prev]'hi_lt := (hBDeg (C₀[j]'hj)).2.2 x _ hxyB hMem_prev
          rw [hx_eq]; exact List.getElem_mem hi_lt
      let B' : List (R3 × R3) :=
        B_cur.filter fun e => !@decide (e.1 ∈ C₀) (Classical.propDecidable _)
      have hMemB' : ∀ e : R3 × R3, e ∈ B' ↔ e ∈ B_cur ∧ e.1 ∉ C₀ := by
        intro e; simp only [B', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      have hv₀_in_C : v₀ ∈ C₀ := by
        have h0_lt : 0 < C₀.length := by omega
        have h0_eq : C₀[0]'h0_lt = v₀ := by simp [C₀]
        exact h0_eq ▸ List.getElem_mem h0_lt
      have hLenLt : B'.length < m := by
        rw [← hLen]
        refine List.length_filter_lt_length_iff_exists.mpr ⟨(v₀, w₀), hv₀_mem, ?_⟩
        simp [hv₀_in_C]
      have hSubB' : ∀ {e : R3 × R3}, e ∈ B' → e ∈ B_cur := fun he => ((hMemB' _).mp he).1
      have hDegB' : ∀ v : R3,
          ((∃ w : R3, (v, w) ∈ B') ↔ (∃ u : R3, (u, v) ∈ B')) ∧
          (∀ w₁ w₂ : R3, (v, w₁) ∈ B' → (v, w₂) ∈ B' → w₁ = w₂) ∧
          (∀ u₁ u₂ : R3, (u₁, v) ∈ B' → (u₂, v) ∈ B' → u₁ = u₂) := by
        intro v
        refine ⟨⟨?_, ?_⟩,
          fun w₁ w₂ h1 h2 => (hBDeg v).2.1 w₁ w₂ (hSubB' h1) (hSubB' h2),
          fun u₁ u₂ h1 h2 => (hBDeg v).2.2 u₁ u₂ (hSubB' h1) (hSubB' h2)⟩
        · rintro ⟨w, hvw'⟩
          obtain ⟨hvwB, hvNotC⟩ := (hMemB' (v, w)).mp hvw'
          obtain ⟨u, huvB⟩ := (hBDeg v).1.mp ⟨w, hvwB⟩
          exact ⟨u, (hMemB' (u, v)).mpr ⟨huvB, fun huC => hvNotC ((hClopenC huvB).mp huC)⟩⟩
        · rintro ⟨u, huv'⟩
          obtain ⟨huvB, huNotC⟩ := (hMemB' (u, v)).mp huv'
          have hvNotC : v ∉ C₀ := fun hvC => huNotC ((hClopenC huvB).mpr hvC)
          obtain ⟨w, hvwB⟩ := (hBDeg v).1.mpr ⟨u, huvB⟩
          exact ⟨w, (hMemB' (v, w)).mpr ⟨hvwB, hvNotC⟩⟩
      obtain ⟨cycles', hValid', hDisj', hPerm'⟩ := ih B'.length hLenLt B' rfl
        (hBNodup.filter _)
        (fun x hx => hBNoLoop x (hSubB' hx))
        (fun x y hxy hyx => hBAnti x y (hSubB' hxy) (hSubB' hyx))
        hDegB'
      refine ⟨C₀ :: cycles', ?_, ?_, ?_⟩
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact ⟨hCLen ▸ hm₀_ge3, hCNodup⟩
        · exact hValid' D hD'
      · rw [List.pairwise_cons]
        refine ⟨?_, hDisj'⟩
        intro D hD x hxC hxD
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxD
        have hk_pos : 0 < D.length := Nat.zero_lt_of_lt hk
        let eD : R3 × R3 := (D[k]'hk, D[(k + 1) % D.length]'(Nat.mod_lt _ hk_pos))
        have heD_cyc : eD ∈ compCycEdges D :=
          List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
        have heD_B' : eD ∈ B' :=
          hPerm'.mem_iff.mpr (List.mem_flatMap.mpr ⟨D, hD, heD_cyc⟩)
        exact ((hMemB' eD).mp heD_B').2 hxC
      · rw [List.flatMap_cons]
        have hNodupApp : (compCycEdges C₀ ++ B').Nodup :=
          hCycEdgesNodup.append (hBNodup.filter _) (fun e heC heB' =>
            ((hMemB' e).mp heB').2 ((hEdgeC_iff e).mp heC).2)
        have hPermSplit : B_cur.Perm (compCycEdges C₀ ++ B') := by
          rw [List.perm_ext_iff_of_nodup hBNodup hNodupApp]
          intro e
          rw [List.mem_append, hEdgeC_iff, hMemB']
          by_cases heC : e.1 ∈ C₀ <;> tauto
        exact hPermSplit.trans ((List.Perm.refl (compCycEdges C₀)).append hPerm')

  obtain ⟨cycles, hCycValid, hCycDisj, hCycPerm⟩ :=
    hDigraphDecomp (annBdryEdges M).length (annBdryEdges M) rfl hNodupB hNoLoopB hAntiB hDegB

  have hHullInter : ∀ {t : AnnTri3}, t ∈ M →
      ∀ {X Y : Set R3}, X ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      Y ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
    intro t ht X Y hX hY
    let _ : DecidableEq R3 := Classical.decEq R3
    let V : Finset R3 := {t.1, t.2.1, t.2.2}
    have hVCoe : (V : Set R3) = {t.1, t.2.1, t.2.2} := by ext z; simp [V]
    have hAff3 : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
      affineIndependent_iff_not_collinear_set.mpr (hSurf.2.2.1 t ht)
    let idx : ↥V → Fin 3 := fun x =>
      if x.1 = t.1 then 0 else if x.1 = t.2.1 then 1 else 2
    have hComp : (![t.1, t.2.1, t.2.2] ∘ idx) = (Subtype.val : ↥V → R3) := by
      funext ⟨x, hx⟩
      dsimp only [Function.comp_apply, idx]
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · have hxSet : x ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rwa [← hVCoe]
        rcases hxSet with rfl | rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl
    have hInj : Function.Injective idx := by
      intro u v huv
      have hval : (![t.1, t.2.1, t.2.2] ∘ idx) u = (![t.1, t.2.1, t.2.2] ∘ idx) v :=
        congrArg ![t.1, t.2.1, t.2.2] huv
      rw [hComp] at hval
      exact Subtype.ext hval
    have hAffV : AffineIndependent ℝ ((↑) : V → R3) := by
      have hEmb := hAff3.comp_embedding ⟨idx, hInj⟩
      change AffineIndependent ℝ (![t.1, t.2.1, t.2.2] ∘ idx) at hEmb
      rwa [hComp] at hEmb
    let FX : Finset R3 := V.filter (fun z => @decide (z ∈ X) (Classical.propDecidable _))
    let FY : Finset R3 := V.filter (fun z => @decide (z ∈ Y) (Classical.propDecidable _))
    have hFX : (FX : Set R3) = X := by
      ext z
      simp only [FX, Finset.coe_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun hz => ⟨by rw [← Finset.mem_coe, hVCoe]; exact hX hz, hz⟩⟩
    have hFY : (FY : Set R3) = Y := by
      ext z
      simp only [FY, Finset.coe_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun hz => ⟨by rw [← Finset.mem_coe, hVCoe]; exact hY hz, hz⟩⟩
    have hSubFX : FX ⊆ V := fun _ hz => (Finset.mem_filter.mp hz).1
    have hSubFY : FY ⊆ V := fun _ hz => (Finset.mem_filter.mp hz).1
    have hInter := (hAffV.convexHull_inter hSubFX hSubFY).symm
    rwa [hFX, hFY] at hInter

  have hSegInterSub : ∀ {e₁ e₂ : R3 × R3} {p : R3},
      e₁ ∈ annDirEdges M → e₂ ∈ annDirEdges M →
      p ∈ segment ℝ e₁.1 e₁.2 → p ∈ segment ℝ e₂.1 e₂.2 →
      p ∈ convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) := by
    intro e₁ e₂ p he₁ he₂ hp₁ hp₂
    obtain ⟨t₁, ht₁, hSub₁⟩ := (hDirEdgeProps he₁).2.2.2
    obtain ⟨t₂, ht₂, hSub₂⟩ := (hDirEdgeProps he₂).2.2.2
    let W₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let W₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    let E₁ : Set R3 := {e₁.1, e₁.2}
    let E₂ : Set R3 := {e₂.1, e₂.2}
    rw [← convexHull_pair e₁.1 e₁.2] at hp₁
    rw [← convexHull_pair e₂.1 e₂.2] at hp₂
    have hpW12 : p ∈ convexHull ℝ (W₁ ∩ W₂) := by
      have hpInt : p ∈ annTriSet t₁ ∩ annTriSet t₂ :=
        ⟨convexHull_mono hSub₁ hp₁, convexHull_mono hSub₂ hp₂⟩
      rwa [hSurf.2.2.2.1 t₁ ht₁ t₂ ht₂] at hpInt
    have hpE1W2 : p ∈ convexHull ℝ (E₁ ∩ W₂) := by
      have hp1 : p ∈ convexHull ℝ E₁ ∩ convexHull ℝ (W₁ ∩ W₂) := ⟨hp₁, hpW12⟩
      rw [hHullInter ht₁ hSub₁ Set.inter_subset_left] at hp1
      have hSubEW : E₁ ∩ (W₁ ∩ W₂) ⊆ E₁ ∩ W₂ := fun _ hz => ⟨hz.1, hz.2.2⟩
      exact convexHull_mono hSubEW hp1
    have hpE1E2 : p ∈ convexHull ℝ ((E₁ ∩ W₂) ∩ E₂) := by
      have hp2 : p ∈ convexHull ℝ (E₁ ∩ W₂) ∩ convexHull ℝ E₂ := ⟨hpE1W2, hp₂⟩
      rwa [hHullInter ht₂ Set.inter_subset_right hSub₂] at hp2
    have hSubEE : (E₁ ∩ W₂) ∩ E₂ ⊆ E₁ ∩ E₂ := fun _ hz => ⟨hz.1.1, hz.2⟩
    exact convexHull_mono hSubEE hpE1E2

  have hClosedSegList : ∀ L_e : List (R3 × R3),
      IsClosed {y : R3 | ∃ e ∈ L_e, y ∈ segment ℝ e.1 e.2} := by
    intro L_e
    induction L_e with
    | nil =>
      have hEmp : {y : R3 | ∃ e ∈ ([] : List (R3 × R3)), y ∈ segment ℝ e.1 e.2} = ∅ := by
        ext y; simp
      rw [hEmp]; exact isClosed_empty
    | cons e es ih =>
      have hEq : {y : R3 | ∃ e' ∈ e :: es, y ∈ segment ℝ e'.1 e'.2} =
          segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ es, y ∈ segment ℝ e'.1 e'.2} := by
        ext y; simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨d, hd, hy⟩ => hd.elim (fun h => Or.inl (h ▸ hy)) (fun h => Or.inr ⟨d, h, hy⟩),
          fun h => h.elim (fun hy => ⟨e, Or.inl rfl, hy⟩) (fun ⟨d, hd, hy⟩ => ⟨d, Or.inr hd, hy⟩)⟩
      rw [hEq, ← convexHull_pair e.1 e.2]
      have hFin : ({e.1, e.2} : Set R3).Finite := by simp
      exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed.union ih

  have hSingleCyc : ∃ C : List R3,
      3 ≤ C.length ∧ C.Nodup ∧ (annBdryEdges M).Perm (compCycEdges C) := by
    rcases cycles with _ | ⟨C, _ | ⟨C₁, rest⟩⟩
    · exfalso
      have hNilB : annBdryEdges M = [] := hCycPerm.eq_nil
      obtain ⟨y₀, hy₀⟩ := hNeA
      rw [← hBdryA] at hy₀
      obtain ⟨e, he, _⟩ := hy₀
      rw [hNilB] at he
      exact List.not_mem_nil he
    · obtain ⟨hLenC, hNodupC⟩ := hCycValid C (by simp)
      refine ⟨C, hLenC, hNodupC, ?_⟩
      simpa using hCycPerm
    · exfalso
      let F₁ : Set R3 := {y : R3 | ∃ e ∈ compCycEdges C, y ∈ segment ℝ e.1 e.2}
      let F₂ : Set R3 := {y : R3 | ∃ e ∈ (C₁ :: rest).flatMap compCycEdges, y ∈ segment ℝ e.1 e.2}
      have hCl₁ : IsClosed F₁ := hClosedSegList _
      have hCl₂ : IsClosed F₂ := hClosedSegList _
      have hA_union : A = F₁ ∪ F₂ := by
        rw [← hBdryA]
        ext y
        simp only [annBdryCarrier, F₁, F₂, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨e, heB, hy⟩
          have heFlat := hCycPerm.mem_iff.mp heB
          rw [List.flatMap_cons, List.mem_append] at heFlat
          rcases heFlat with he1 | he2
          · exact Or.inl ⟨e, he1, hy⟩
          · exact Or.inr ⟨e, he2, hy⟩
        · rintro (⟨e, he1, hy⟩ | ⟨e, he2, hy⟩)
          · exact ⟨e, hCycPerm.mem_iff.mpr (by rw [List.flatMap_cons, List.mem_append]; exact Or.inl he1), hy⟩
          · exact ⟨e, hCycPerm.mem_iff.mpr (by rw [List.flatMap_cons, List.mem_append]; exact Or.inr he2), hy⟩
      have hLenC0 : 3 ≤ C.length := (hCycValid C (by simp)).1
      have hLenC1 : 3 ≤ C₁.length := (hCycValid C₁ (by simp)).1
      have hF₁_ne : F₁.Nonempty := by
        have h0 : 0 < C.length := by omega
        let e0 : R3 × R3 := (C[0]'h0, C[(0 + 1) % C.length]'(Nat.mod_lt _ h0))
        exact ⟨e0.1, e0, List.mem_map.mpr ⟨⟨0, h0⟩, List.mem_finRange _, rfl⟩, left_mem_segment ℝ _ _⟩
      have hF₂_ne : F₂.Nonempty := by
        have h0 : 0 < C₁.length := by omega
        let e1 : R3 × R3 := (C₁[0]'h0, C₁[(0 + 1) % C₁.length]'(Nat.mod_lt _ h0))
        have he1 : e1 ∈ (C₁ :: rest).flatMap compCycEdges :=
          List.mem_flatMap.mpr ⟨C₁, by simp, List.mem_map.mpr ⟨⟨0, h0⟩, List.mem_finRange _, rfl⟩⟩
        exact ⟨e1.1, e1, he1, left_mem_segment ℝ _ _⟩
      have hDisjF : Disjoint F₁ F₂ := by
        rw [Set.disjoint_left]
        rintro p ⟨e₁, he₁, hp₁⟩ ⟨e₂, he₂, hp₂⟩
        obtain ⟨D, hD, he₂D⟩ := List.mem_flatMap.mp he₂
        have hDisjCD : ∀ x ∈ C, x ∉ D := (List.pairwise_cons.mp hCycDisj).1 D hD
        have he₁Dir : e₁ ∈ annDirEdges M :=
          ((hMemBdry e₁).mp (hCycPerm.mem_iff.mpr
            (by rw [List.flatMap_cons, List.mem_append]; exact Or.inl he₁))).1
        have he₂Dir : e₂ ∈ annDirEdges M :=
          ((hMemBdry e₂).mp (hCycPerm.mem_iff.mpr
            (by rw [List.flatMap_cons, List.mem_append]; exact Or.inr he₂))).1
        have hpHull := hSegInterSub he₁Dir he₂Dir hp₁ hp₂
        have he₁V : e₁.1 ∈ C ∧ e₁.2 ∈ C := by
          unfold compCycEdges at he₁
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp he₁
          exact ⟨List.getElem_mem r.isLt, List.getElem_mem _⟩
        have he₂V : e₂.1 ∈ D ∧ e₂.2 ∈ D := by
          unfold compCycEdges at he₂D
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp he₂D
          exact ⟨List.getElem_mem r.isLt, List.getElem_mem _⟩
        have hEmp : ({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2} = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl) (h1 | h2)
          · exact hDisjCD _ he₁V.1 (h1 ▸ he₂V.1)
          · exact hDisjCD _ he₁V.1 (h2 ▸ he₂V.2)
          · exact hDisjCD _ he₁V.2 (h1 ▸ he₂V.1)
          · exact hDisjCD _ he₁V.2 (h2 ▸ he₂V.2)
        rw [hEmp, convexHull_empty] at hpHull
        exact hpHull
      obtain ⟨x₁, hx₁⟩ := hF₁_ne
      obtain ⟨x₂, hx₂⟩ := hF₂_ne
      have hSubUV : A ⊆ F₂ᶜ ∪ F₁ᶜ := by
        intro x _
        by_cases hxF₂ : x ∈ F₂
        · exact Or.inr (fun hxF₁ => Set.disjoint_left.mp hDisjF hxF₁ hxF₂)
        · exact Or.inl hxF₂
      have hInter1 : (A ∩ F₂ᶜ).Nonempty :=
        ⟨x₁, by rw [hA_union]; exact Or.inl hx₁, fun h2 => Set.disjoint_left.mp hDisjF hx₁ h2⟩
      have hInter2 : (A ∩ F₁ᶜ).Nonempty :=
        ⟨x₂, by rw [hA_union]; exact Or.inr hx₂, fun h1 => Set.disjoint_left.mp hDisjF h1 hx₂⟩
      obtain ⟨z, hzA, hzNot₂, hzNot₁⟩ :=
        hPreA F₂ᶜ F₁ᶜ hCl₂.isOpen_compl hCl₁.isOpen_compl hSubUV hInter1 hInter2
      rw [hA_union] at hzA
      exact hzA.elim hzNot₁ hzNot₂

  obtain ⟨C, hLenC, hNodupC, hPermC⟩ := hSingleCyc

  
  
  
  let L : ℕ := C.length
  have hL3 : 3 ≤ L := hLenC
  have hL_pos : 0 < L := by omega
  have hL_ne : L ≠ 0 := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hLr_ne : (L : ℝ) ≠ 0 := ne_of_gt hLr_pos

  have hLoopSeg : ∀ (k : ℕ) (hk : k < L) (σ : ℝ), σ ∈ Set.Icc (0 : ℝ) 1 →
      compPolyLoop C (((k : ℝ) + σ) / (L : ℝ)) =
        (1 - σ) • (C[k]'hk) + σ • (C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
    intro k hk σ hσ
    unfold compPolyLoop
    have hmul : (C.length : ℝ) * (((k : ℝ) + σ) / (L : ℝ)) = (k : ℝ) + σ :=
      mul_div_cancel₀ _ hLr_ne
    rw [hmul]
    unfold plCurve
    have hClen_ne : C.length ≠ 0 := hL_ne
    simp only [hClen_ne, ↓reduceDIte]
    let x : ℝ := (k : ℝ) + σ
    let s₀ : ℝ := x - (C.length : ℝ) * (Int.floor (x / (C.length : ℝ)) : ℝ)
    let m₀ : ℕ := (Int.floor s₀).toNat
    let α₀ : ℝ := s₀ - (m₀ : ℝ)
    change (1 - α₀) • (C[m₀ % C.length]'(Nat.mod_lt _ hL_pos)) +
        α₀ • (C[(m₀ + 1) % C.length]'(Nat.mod_lt _ hL_pos)) =
      (1 - σ) • (C[k]'hk) + σ • (C[(k + 1) % L]'(Nat.mod_lt _ hL_pos))
    rcases lt_or_eq_of_le hσ.2 with hσ_lt | rfl
    · have hk_le : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show k + 1 ≤ L by omega)
      have hdiv_fl : Int.floor (x / (C.length : ℝ)) = 0 := by
        change Int.floor (((k : ℝ) + σ) / (L : ℝ)) = 0
        rw [Int.floor_eq_iff]; norm_num
        exact ⟨div_nonneg (by linarith [hσ.1, Nat.cast_nonneg (α := ℝ) k]) (le_of_lt hLr_pos),
          (div_lt_one hLr_pos).mpr (by linarith)⟩
      have hs₀ : s₀ = (k : ℝ) + σ := by
        dsimp [s₀, x]; rw [hdiv_fl]; ring
      have hfl_s : Int.floor s₀ = (k : ℤ) := by
        rw [hs₀, Int.floor_eq_iff]
        exact ⟨by simp [hσ.1], by simp [hσ_lt]⟩
      have hm₀ : m₀ = k := by dsimp [m₀]; rw [hfl_s]; omega
      have hα₀ : α₀ = σ := by dsimp [α₀]; rw [hs₀, hm₀]; ring
      have h1 : C[m₀ % C.length]'(Nat.mod_lt _ hL_pos) = C[k]'hk := by
        congr 1; rw [hm₀]; exact Nat.mod_eq_of_lt hk
      have h2 : C[(m₀ + 1) % C.length]'(Nat.mod_lt _ hL_pos) =
          C[(k + 1) % L]'(Nat.mod_lt _ hL_pos) := by
        congr 1; rw [hm₀]
      rw [hα₀, h1, h2]
    · have hx1 : x = ((k + 1 : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
      by_cases hk1 : k + 1 < L
      · have hk1_lt : (k : ℝ) + 1 < (L : ℝ) := by exact_mod_cast hk1
        have hdiv_fl : Int.floor (x / (C.length : ℝ)) = 0 := by
          change Int.floor (((k : ℝ) + 1) / (L : ℝ)) = 0
          rw [Int.floor_eq_iff]; norm_num
          exact ⟨div_nonneg (by positivity) (le_of_lt hLr_pos),
            (div_lt_one hLr_pos).mpr hk1_lt⟩
        have hs₀ : s₀ = ((k + 1 : ℕ) : ℝ) := by
          dsimp [s₀]; rw [hdiv_fl, hx1]; ring
        have hm₀ : m₀ = k + 1 := by
          dsimp [m₀]; rw [hs₀, Int.floor_natCast]; omega
        have hα₀ : α₀ = 0 := by
          dsimp [α₀]; rw [hs₀, hm₀]; ring
        have h1 : C[m₀ % C.length]'(Nat.mod_lt _ hL_pos) =
            C[(k + 1) % L]'(Nat.mod_lt _ hL_pos) := by
          congr 1; rw [hm₀]
        rw [hα₀, h1]
        simp
      · have hk_eq : k + 1 = L := by omega
        have hxL : x = (L : ℝ) := by rw [hx1, hk_eq]
        have hdiv_fl : Int.floor (x / (C.length : ℝ)) = 1 := by
          rw [hxL]
          change Int.floor ((L : ℝ) / (L : ℝ)) = 1
          rw [div_self hLr_ne]; norm_num
        have hs₀ : s₀ = 0 := by
          change x - (L : ℝ) * (Int.floor (x / (C.length : ℝ)) : ℝ) = 0
          rw [hdiv_fl, hxL]; ring
        have hm₀ : m₀ = 0 := by
          dsimp [m₀]; rw [hs₀]; norm_num
        have hα₀ : α₀ = 0 := by
          dsimp [α₀]; rw [hs₀, hm₀]; norm_num
        have h1 : C[m₀ % C.length]'(Nat.mod_lt _ hL_pos) =
            C[(k + 1) % L]'(Nat.mod_lt _ hL_pos) := by
          congr 1; rw [hm₀, Nat.zero_mod, hk_eq, Nat.mod_self]
        rw [hα₀, h1]
        simp

  have hCycEdgeBdry : ∀ (k : ℕ) (hk : k < L),
      (C[k]'hk, C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) ∈ annBdryEdges M := by
    intro k hk
    exact hPermC.mem_iff.mpr (List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩)

  have hDecompIco : ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) 1 →
      ∃ (k : ℕ) (hk : k < L) (σ : ℝ),
        σ ∈ Set.Ico (0 : ℝ) 1 ∧ t = ((k : ℝ) + σ) / (L : ℝ) := by
    intro t ht
    let x : ℝ := (L : ℝ) * t
    have hx0 : 0 ≤ x := mul_nonneg (le_of_lt hLr_pos) ht.1
    have hxL : x < (L : ℝ) := by dsimp [x]; nlinarith [ht.2]
    let k : ℕ := (Int.floor x).toNat
    have hfl_nonneg : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
    have hk_int : (k : ℤ) = Int.floor x := Int.toNat_of_nonneg hfl_nonneg
    have hk_real : (k : ℝ) = (Int.floor x : ℝ) := by exact_mod_cast hk_int
    have hk_lt : k < L := by
      by_contra hge
      have hge' : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hge)
      linarith [Int.floor_le x]
    let σ : ℝ := x - (k : ℝ)
    have hσ0 : 0 ≤ σ := by dsimp [σ]; rw [hk_real]; linarith [Int.floor_le x]
    have hσ1 : σ < 1 := by dsimp [σ]; rw [hk_real]; linarith [Int.lt_floor_add_one x]
    refine ⟨k, hk_lt, σ, ⟨hσ0, hσ1⟩, ?_⟩
    dsimp [σ, x]
    field_simp [hLr_ne]
    ring

  have hBij_γ : Set.BijOn (compPolyLoop C) (Set.Ico (0 : ℝ) 1) A := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨k, hk, σ, hσ, rfl⟩ := hDecompIco ht
      rw [hLoopSeg k hk σ ⟨hσ.1, le_of_lt hσ.2⟩, ← hBdryA]
      refine ⟨(C[k]'hk, C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)), hCycEdgeBdry k hk, ?_⟩
      rw [segment_eq_image]
      exact ⟨σ, ⟨hσ.1, le_of_lt hσ.2⟩, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨i, hi, σ₁, hσ₁, rfl⟩ := hDecompIco ht₁
      obtain ⟨j, hj, σ₂, hσ₂, rfl⟩ := hDecompIco ht₂
      rw [hLoopSeg i hi σ₁ ⟨hσ₁.1, le_of_lt hσ₁.2⟩,
          hLoopSeg j hj σ₂ ⟨hσ₂.1, le_of_lt hσ₂.2⟩] at hEq
      have hEndNe : ∀ (k : ℕ) (hk : k < L) (σ : ℝ), σ ∈ Set.Ico (0 : ℝ) 1 →
          C[k]'hk ≠ C[(k + 1) % L]'(Nat.mod_lt _ hL_pos) ∧
          (1 - σ) • (C[k]'hk) + σ • (C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) ≠
            C[(k + 1) % L]'(Nat.mod_lt _ hL_pos) := by
        intro k hk σ hσ
        have hmod_ne : (k + 1) % L ≠ k := by
          by_cases hk1 : k + 1 < L
          · rw [Nat.mod_eq_of_lt hk1]; omega
          · have hk_eq : k + 1 = L := by omega
            rw [hk_eq, Nat.mod_self]; omega
        have hv_ne : C[k]'hk ≠ C[(k + 1) % L]'(Nat.mod_lt _ hL_pos) := fun h =>
          hmod_ne ((hNodupC.getElem_inj_iff).mp h.symm)
        refine ⟨hv_ne, ?_⟩
        intro hpt
        have hzero : (1 - σ) • (C[k]'hk - C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) = 0 := by
          calc (1 - σ) • (C[k]'hk - C[(k + 1) % L]'(Nat.mod_lt _ hL_pos))
              = ((1 - σ) • (C[k]'hk) + σ • (C[(k + 1) % L]'(Nat.mod_lt _ hL_pos))) -
                C[(k + 1) % L]'(Nat.mod_lt _ hL_pos) := by
                simp only [smul_sub, sub_smul, one_smul]; abel
            _ = 0 := by rw [hpt, sub_self]
        rcases smul_eq_zero.mp hzero with h1 | h2
        · linarith [hσ.2]
        · exact hv_ne (sub_eq_zero.mp h2)
      have hij_eq : i = j := by
        by_contra hij
        let a_i := C[i]'hi
        let b_i := C[(i + 1) % L]'(Nat.mod_lt _ hL_pos)
        let a_j := C[j]'hj
        let b_j := C[(j + 1) % L]'(Nat.mod_lt _ hL_pos)
        let p := (1 - σ₁) • a_i + σ₁ • b_i
        have hp_seg1 : p ∈ segment ℝ a_i b_i := by
          rw [segment_eq_image]; exact ⟨σ₁, ⟨hσ₁.1, le_of_lt hσ₁.2⟩, rfl⟩
        have hp_seg2 : p ∈ segment ℝ a_j b_j := by
          dsimp [p]; rw [hEq, segment_eq_image]; exact ⟨σ₂, ⟨hσ₂.1, le_of_lt hσ₂.2⟩, rfl⟩
        have he_i : (a_i, b_i) ∈ annDirEdges M := ((hMemBdry _).mp (hCycEdgeBdry i hi)).1
        have he_j : (a_j, b_j) ∈ annDirEdges M := ((hMemBdry _).mp (hCycEdgeBdry j hj)).1
        have hp_hull := hSegInterSub he_i he_j hp_seg1 hp_seg2
        have hai_aj : a_i ≠ a_j := fun h => hij ((hNodupC.getElem_inj_iff).mp h)
        have hbi_bj : b_i ≠ b_j := by
          intro h
          have hmod_eq : (i + 1) % L = (j + 1) % L := (hNodupC.getElem_inj_iff).mp h
          by_cases hi1 : i + 1 < L <;> by_cases hj1 : j + 1 < L
          · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod_eq; omega
          · have hjL : j + 1 = L := by omega
            rw [Nat.mod_eq_of_lt hi1, hjL, Nat.mod_self] at hmod_eq; omega
          · have hiL : i + 1 = L := by omega
            rw [hiL, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod_eq; omega
          · omega
        have hNotBoth : ¬ (a_i = b_j ∧ b_i = a_j) := by
          rintro ⟨h1, h2⟩
          have hm1 : i = (j + 1) % L := (hNodupC.getElem_inj_iff).mp h1
          have hm2 : (i + 1) % L = j := (hNodupC.getElem_inj_iff).mp h2
          by_cases hi1 : i + 1 < L <;> by_cases hj1 : j + 1 < L
          · rw [Nat.mod_eq_of_lt hj1] at hm1; rw [Nat.mod_eq_of_lt hi1] at hm2; omega
          · have hjL : j + 1 = L := by omega
            rw [hjL, Nat.mod_self] at hm1; rw [Nat.mod_eq_of_lt hi1] at hm2; omega
          · have hiL : i + 1 = L := by omega
            rw [Nat.mod_eq_of_lt hj1] at hm1; rw [hiL, Nat.mod_self] at hm2; omega
          · omega
        by_cases h_ai_bj : a_i = b_j
        · have h_bi_aj : b_i ≠ a_j := fun h => hNotBoth ⟨h_ai_bj, h⟩
          have hSub : ({a_i, b_i} : Set R3) ∩ {a_j, b_j} ⊆ {b_j} := by
            intro z hz
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
            rcases hz with ⟨h1 | h1, h2 | h2⟩
            · exact absurd (h1.symm.trans h2) hai_aj
            · exact h2
            · exact absurd (h1.symm.trans h2) h_bi_aj
            · exact absurd (h1.symm.trans h2) hbi_bj
          have hp_bj : p ∈ ({b_j} : Set R3) := by
            rw [← convexHull_singleton (𝕜 := ℝ) b_j]
            exact convexHull_mono hSub hp_hull
          have hp_eq_bj : (1 - σ₂) • a_j + σ₂ • b_j = b_j := by
            rw [← hEq]; exact Set.mem_singleton_iff.mp hp_bj
          exact (hEndNe j hj σ₂ hσ₂).2 hp_eq_bj
        · by_cases h_bi_aj : b_i = a_j
          · have hSub : ({a_i, b_i} : Set R3) ∩ {a_j, b_j} ⊆ {b_i} := by
              intro z hz
              simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
              rcases hz with ⟨h1 | h1, h2 | h2⟩
              · exact absurd (h1.symm.trans h2) hai_aj
              · exact absurd (h1.symm.trans h2) h_ai_bj
              · exact h1
              · exact absurd (h1.symm.trans h2) hbi_bj
            have hp_bi : p ∈ ({b_i} : Set R3) := by
              rw [← convexHull_singleton (𝕜 := ℝ) b_i]
              exact convexHull_mono hSub hp_hull
            exact (hEndNe i hi σ₁ hσ₁).2 (Set.mem_singleton_iff.mp hp_bi)
          · have hEmp : ({a_i, b_i} : Set R3) ∩ {a_j, b_j} = ∅ := by
              ext z
              simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]
              rintro (h1 | h1) (h2 | h2)
              · exact hai_aj (h1.symm.trans h2)
              · exact h_ai_bj (h1.symm.trans h2)
              · exact h_bi_aj (h1.symm.trans h2)
              · exact hbi_bj (h1.symm.trans h2)
            rw [hEmp, convexHull_empty] at hp_hull
            exact hp_hull
      subst hij_eq
      have hzero : (σ₁ - σ₂) • (C[(i + 1) % L]'(Nat.mod_lt _ hL_pos) - C[i]'hi) = 0 := by
        calc (σ₁ - σ₂) • (C[(i + 1) % L]'(Nat.mod_lt _ hL_pos) - C[i]'hi)
            = ((1 - σ₁) • (C[i]'hi) + σ₁ • (C[(i + 1) % L]'(Nat.mod_lt _ hL_pos))) -
              ((1 - σ₂) • (C[i]'hi) + σ₂ • (C[(i + 1) % L]'(Nat.mod_lt _ hL_pos))) := by
              simp only [smul_sub, sub_smul, one_smul]; abel
          _ = 0 := by rw [hEq, sub_self]
      rcases smul_eq_zero.mp hzero with hσ_eq | hv_eq
      · have h12 : σ₁ = σ₂ := sub_eq_zero.mp hσ_eq
        rw [h12]
      · exact absurd (sub_eq_zero.mp hv_eq).symm (hEndNe i hi σ₁ hσ₁).1
    · intro y hyA
      rw [← hBdryA] at hyA
      obtain ⟨e, heB, hy_seg⟩ := hyA
      have heCyc : e ∈ compCycEdges C := hPermC.mem_iff.mp heB
      unfold compCycEdges at heCyc
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp heCyc
      rw [segment_eq_image] at hy_seg
      obtain ⟨v, hv, rfl⟩ := hy_seg
      rcases lt_or_eq_of_le hv.2 with hv_lt | rfl
      · have hi_le : (i : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show i + 1 ≤ L by omega)
        refine ⟨((i : ℝ) + v) / (L : ℝ),
          ⟨div_nonneg (by linarith [hv.1, Nat.cast_nonneg (α := ℝ) i]) (le_of_lt hLr_pos),
           (div_lt_one hLr_pos).mpr (by linarith)⟩,
          hLoopSeg i hi v hv⟩
      · let i' : ℕ := (i + 1) % L
        have hi' : i' < L := Nat.mod_lt _ hL_pos
        have hi'_lt : (i' : ℝ) < (L : ℝ) := by exact_mod_cast hi'
        refine ⟨((i' : ℝ) + 0) / (L : ℝ),
          ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i']) (le_of_lt hLr_pos),
           (div_lt_one hLr_pos).mpr (by linarith)⟩, ?_⟩
        rw [hLoopSeg i' hi' 0 ⟨le_rfl, zero_le_one⟩]
        simp [i', L]

  
  
  
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let p_cov : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCov : IsCoveringMap p_cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let sec₁ : AddCircle (1 : ℝ) → ℝ := Function.surjInv QuotientAddGroup.mk_surjective
  have hSec₁ : ∀ z : AddCircle (1 : ℝ), p_cov (sec₁ z) = z :=
    fun z => Function.surjInv_eq QuotientAddGroup.mk_surjective z
  have _ : PreconnectedSpace ↑unitInterval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

  have hConstDiff : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
      {g₁ g₂ : X → ℝ}, Continuous g₁ → Continuous g₂ →
      (∀ x : X, p_cov (g₁ x) = p_cov (g₂ x)) →
      ∀ x y : X, g₁ x - g₁ y = g₂ x - g₂ y := by
    intro X _ _ g₁ g₂ hg₁ hg₂ hEq x y
    let d : X → ℝ := fun z => g₁ z - g₂ z
    have hCont_d : Continuous d := hg₁.sub hg₂
    have hd0 : ∀ z : X, p_cov (d z) = 0 := by
      intro z
      change QuotientAddGroup.mk (g₁ z - g₂ z) = (0 : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.mk_sub,
        show (QuotientAddGroup.mk (g₁ z) : AddCircle (1 : ℝ)) = p_cov (g₁ z) from rfl,
        hEq z, sub_self]
    have hconst : d x = d y := hCov.const_of_comp hCont_d (fun a b => by rw [hd0 a, hd0 b]) x y
    dsimp [d] at hconst
    linarith

  let pathDisp : C(↑unitInterval, AddCircle (1 : ℝ)) → ℝ := fun α =>
    let α_lift := hCov.liftPath α (sec₁ (α 0)) (hSec₁ (α 0)).symm
    α_lift 1 - α_lift 0

  have hPathDisp_eq : ∀ (α : C(↑unitInterval, AddCircle (1 : ℝ))) (β : ↑unitInterval → ℝ),
      Continuous β → (∀ s : ↑unitInterval, p_cov (β s) = α s) →
      β 1 - β 0 = pathDisp α := by
    intro α β hContβ hLiftβ
    let α_lift := hCov.liftPath α (sec₁ (α 0)) (hSec₁ (α 0)).symm
    have hLiftα : ∀ s : ↑unitInterval, p_cov (α_lift s) = α s :=
      fun s => congrFun (hCov.liftPath_lifts α (sec₁ (α 0)) (hSec₁ (α 0)).symm) s
    exact hConstDiff hContβ α_lift.continuous (fun s => (hLiftβ s).trans (hLiftα s).symm) 1 0

  let IsUndirEdge : R3 × R3 → Prop := fun e =>
    e ∈ annDirEdges M ∨ (e.2, e.1) ∈ annDirEdges M

  have hUndirSegSub : ∀ {e : R3 × R3}, IsUndirEdge e →
      ∀ s : ↑unitInterval, ((1 - (s : ℝ)) • e.1 + (s : ℝ) • e.2) ∈ annSurfCarrier M := by
    intro e he s
    have hTri : ∃ t ∈ M, ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
      rcases he with h1 | h2
      · exact (hDirEdgeProps h1).2.2.2
      · obtain ⟨t, ht, hsub⟩ := (hDirEdgeProps h2).2.2.2
        exact ⟨t, ht, fun z hz => hsub (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)⟩
    obtain ⟨t, ht, hsub⟩ := hTri
    refine ⟨t, ht, ?_⟩
    have he1 : e.1 ∈ annTriSet t := subset_convexHull ℝ _ (hsub (by simp))
    have he2 : e.2 ∈ annTriSet t := subset_convexHull ℝ _ (hsub (by simp))
    exact (convex_convexHull ℝ _) he1 he2 (by linarith [s.2.2]) s.2.1 (by ring)

  let edgePath : ∀ (e : R3 × R3), IsUndirEdge e → C(↑unitInterval, AddCircle (1 : ℝ)) :=
    fun e he => ⟨fun s => ψ ((1 - (s : ℝ)) • e.1 + (s : ℝ) • e.2),
      hContψ.comp_continuous
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const))
        (hUndirSegSub he)⟩

  let δθ : R3 × R3 → ℝ := fun e =>
    @dite ℝ (IsUndirEdge e) (Classical.propDecidable _)
      (fun he => pathDisp (edgePath e he)) (fun _ => 0)

  have hδθ_lift : ∀ {e : R3 × R3} (he : IsUndirEdge e) (β : ↑unitInterval → ℝ),
      Continuous β →
      (∀ s : ↑unitInterval, p_cov (β s) = ψ ((1 - (s : ℝ)) • e.1 + (s : ℝ) • e.2)) →
      δθ e = β 1 - β 0 := by
    intro e he β hContβ hLiftβ
    have hdef : δθ e = pathDisp (edgePath e he) := by
      dsimp only [δθ]; simp only [he, ↓reduceDIte]
    rw [hdef]
    exact (hPathDisp_eq (edgePath e he) β hContβ hLiftβ).symm

  have hδθ_anti : ∀ u w : R3, δθ (w, u) = -δθ (u, w) := by
    intro u w
    by_cases huw : IsUndirEdge (u, w)
    · have hwu : IsUndirEdge (w, u) := huw.symm
      let α_lift := hCov.liftPath (edgePath (u, w) huw)
        (sec₁ ((edgePath (u, w) huw) 0)) (hSec₁ _).symm
      have hLiftα : ∀ s : ↑unitInterval,
          p_cov (α_lift s) = ψ ((1 - (s : ℝ)) • u + (s : ℝ) • w) :=
        fun s => congrFun (hCov.liftPath_lifts (edgePath (u, w) huw) _ _) s
      have hduw : δθ (u, w) = α_lift 1 - α_lift 0 :=
        hδθ_lift huw α_lift α_lift.continuous hLiftα
      have hdwu : δθ (w, u) =
          α_lift (unitInterval.symm 1) - α_lift (unitInterval.symm 0) := by
        refine hδθ_lift hwu (fun s => α_lift (unitInterval.symm s))
          (α_lift.continuous.comp unitInterval.continuous_symm) ?_
        intro s
        rw [hLiftα (unitInterval.symm s), unitInterval.coe_symm_eq]
        congr 1
        rw [sub_sub_cancel, add_comm]
      rw [hdwu, unitInterval.symm_one, unitInterval.symm_zero, hduw]
      ring
    · have hnwu : ¬ IsUndirEdge (w, u) := fun h => huw h.symm
      dsimp only [δθ]
      simp [huw, hnwu]

  have hTriZero : ∀ t ∈ M, δθ (t.1, t.2.1) + δθ (t.2.1, t.2.2) + δθ (t.2.2, t.1) = 0 := by
    intro t ht
    let a := t.1; let b := t.2.1; let c := t.2.2
    have hab : IsUndirEdge (a, b) := Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp [a, b]⟩)
    have hbc : IsUndirEdge (b, c) := Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp [b, c]⟩)
    have hca : IsUndirEdge (c, a) := Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp [c, a]⟩)
    let Φ_tri : ↑unitInterval × ↑unitInterval → R3 := fun q =>
      (1 - (q.1 : ℝ)) • c + (q.1 : ℝ) • ((1 - (q.2 : ℝ)) • a + (q.2 : ℝ) • b)
    have hContΦ : Continuous Φ_tri := by
      refine (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
            continuous_const).add
            ((continuous_subtype_val.comp continuous_snd).smul continuous_const))))
    have hMemΦ : ∀ q : ↑unitInterval × ↑unitInterval, Φ_tri q ∈ annSurfCarrier M := by
      intro q
      refine ⟨t, ht, ?_⟩
      have ha : a ∈ annTriSet t := subset_convexHull ℝ _ (by simp [a])
      have hb : b ∈ annTriSet t := subset_convexHull ℝ _ (by simp [b])
      have hc : c ∈ annTriSet t := subset_convexHull ℝ _ (by simp [c])
      have hconv := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      have hab_mem : (1 - (q.2 : ℝ)) • a + (q.2 : ℝ) • b ∈ annTriSet t :=
        hconv ha hb (by linarith [q.2.2.2]) q.2.2.1 (by ring)
      exact hconv hc hab_mem (by linarith [q.1.2.2]) q.1.2.1 (by ring)
    let H_tri : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun q => ψ (Φ_tri q), hContψ.comp_continuous hContΦ hMemΦ⟩
    let f₀ : C(↑unitInterval, ℝ) := ContinuousMap.const ↑unitInterval (sec₁ (ψ c))
    have hH0 : ∀ σ : ↑unitInterval, H_tri (0, σ) = p_cov (f₀ σ) := by
      intro σ
      change ψ (Φ_tri (0, σ)) = p_cov (sec₁ (ψ c))
      have hΦ0 : Φ_tri (0, σ) = c := by simp [Φ_tri]
      rw [hΦ0, hSec₁]
    let G_tilde := hCov.liftHomotopy H_tri f₀ hH0
    have hG_lifts : ∀ q : ↑unitInterval × ↑unitInterval, p_cov (G_tilde q) = ψ (Φ_tri q) :=
      fun q => congrFun (hCov.liftHomotopy_lifts H_tri f₀ hH0) q
    have hG00 : G_tilde (0, 0) = sec₁ (ψ c) := hCov.liftHomotopy_zero H_tri f₀ hH0 0
    have hG01 : G_tilde (0, 1) = sec₁ (ψ c) := hCov.liftHomotopy_zero H_tri f₀ hH0 1
    have hd_ca : δθ (c, a) = G_tilde (1, 0) - G_tilde (0, 0) := by
      refine hδθ_lift hca (fun τ => G_tilde (τ, 0))
        (G_tilde.continuous.comp (continuous_id.prodMk continuous_const)) ?_
      intro τ
      rw [hG_lifts (τ, 0)]
      congr 1
      simp [Φ_tri]
    have hd_ab : δθ (a, b) = G_tilde (1, 1) - G_tilde (1, 0) := by
      refine hδθ_lift hab (fun σ => G_tilde (1, σ))
        (G_tilde.continuous.comp (continuous_const.prodMk continuous_id)) ?_
      intro σ
      rw [hG_lifts (1, σ)]
      congr 1
      simp [Φ_tri]
    have hd_bc : δθ (b, c) =
        G_tilde (unitInterval.symm 1, 1) - G_tilde (unitInterval.symm 0, 1) := by
      refine hδθ_lift hbc (fun τ => G_tilde (unitInterval.symm τ, 1))
        (G_tilde.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)) ?_
      intro τ
      rw [hG_lifts (unitInterval.symm τ, 1)]
      congr 1
      dsimp [Φ_tri]
      simp only [sub_self, zero_smul, one_smul, zero_add, sub_sub_cancel]
      exact add_comm _ _
    rw [unitInterval.symm_one, unitInterval.symm_zero] at hd_bc
    change δθ (a, b) + δθ (b, c) + δθ (c, a) = 0
    linarith

  have hSumDirZero : ((annDirEdges M).map δθ).sum = 0 := by
    have hSubSum : ∀ L_t : List AnnTri3, (∀ t ∈ L_t, t ∈ M) →
        ((annDirEdges L_t).map δθ).sum = 0 := by
      intro L_t
      induction L_t with
      | nil => intro _; simp [annDirEdges]
      | cons t ts ih =>
        intro hSub
        have htM : t ∈ M := hSub t (by simp)
        have htsM : ∀ t' ∈ ts, t' ∈ M := fun t' ht' => hSub t' (by simp [ht'])
        unfold annDirEdges
        rw [List.flatMap_cons, List.map_append, List.sum_append]
        have hhead : (([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]).map δθ).sum = 0 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          linarith [hTriZero t htM]
        rw [hhead, zero_add]
        exact ih htsM
    exact hSubSum M (fun _ h => h)

  have hSumCycZero : ((compCycEdges C).map δθ).sum = 0 := by
    let _ : DecidableEq R3 := Classical.decEq R3
    have hNodupSumEq : ∀ L_e : List (R3 × R3), L_e.Nodup →
        (L_e.map δθ).sum = ∑ e ∈ L_e.toFinset, δθ e := by
      intro L_e
      induction L_e with
      | nil => intro _; simp
      | cons e es ih =>
        intro hnd
        obtain ⟨hne, hnd_es⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr hne), ih hnd_es]
    let E_all : Finset (R3 × R3) := (annDirEdges M).toFinset
    let E_int : Finset (R3 × R3) := E_all.filter (fun e => (e.2, e.1) ∈ E_all)
    let E_bdry : Finset (R3 × R3) := E_all.filter (fun e => (e.2, e.1) ∉ E_all)
    have hSplitFin : ∑ e ∈ E_int, δθ e + ∑ e ∈ E_bdry, δθ e = ∑ e ∈ E_all, δθ e :=
      Finset.sum_filter_add_sum_filter_not E_all (fun e => (e.2, e.1) ∈ E_all) δθ
    have hAllZero : ∑ e ∈ E_all, δθ e = 0 := by
      rw [← hNodupSumEq (annDirEdges M) hSurf.2.1]
      exact hSumDirZero
    have hIntZero : ∑ e ∈ E_int, δθ e = 0 := by
      refine Finset.sum_involution (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
      · intro e _
        linarith [hδθ_anti e.1 e.2]
      · intro e _ hne heq
        have hfst : e.2 = e.1 := (Prod.mk.inj heq).1
        have he_eq : e = (e.1, e.1) := Prod.ext rfl hfst
        rw [he_eq] at hne
        have hdiag := hδθ_anti e.1 e.1
        exact hne (by linarith)
      · intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨he2, he1⟩
      · intro e _
        exact Prod.ext rfl rfl
    have hBdryFinEq : (annBdryEdges M).toFinset = E_bdry := by
      ext e
      simp only [List.mem_toFinset, hMemBdry, E_bdry, E_all, Finset.mem_filter]
    have hBdryZero : ((annBdryEdges M).map δθ).sum = 0 := by
      rw [hNodupSumEq (annBdryEdges M) hNodupB, hBdryFinEq]
      linarith
    rw [← (hPermC.map δθ).sum_eq]
    exact hBdryZero

  have hLoopContMaps : ContinuousOn (compPolyLoop C) (Set.Icc (0 : ℝ) 1) ∧
      Set.MapsTo (compPolyLoop C) (Set.Icc (0 : ℝ) 1) (annSurfCarrier M) := by
    have hSubSeg : ∀ (k : ℕ) (hk : k < L),
        let I_k := Set.Icc ((k : ℝ) / (L : ℝ)) (((k + 1 : ℕ) : ℝ) / (L : ℝ))
        ContinuousOn (compPolyLoop C) I_k ∧
        Set.MapsTo (compPolyLoop C) I_k (annSurfCarrier M) := by
      intro k hk
      let I_k := Set.Icc ((k : ℝ) / (L : ℝ)) (((k + 1 : ℕ) : ℝ) / (L : ℝ))
      let aff_k : ℝ → R3 := fun t =>
        (1 - ((L : ℝ) * t - (k : ℝ))) • (C[k]'hk) +
        ((L : ℝ) * t - (k : ℝ)) • (C[(k + 1) % L]'(Nat.mod_lt _ hL_pos))
      have hContAff : Continuous aff_k :=
        (((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).smul
          continuous_const).add
          (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const))
      have hEqOn : ∀ t ∈ I_k, compPolyLoop C t = aff_k t ∧
          ((L : ℝ) * t - (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        intro t ⟨ht_lo, ht_hi⟩
        let σ : ℝ := (L : ℝ) * t - (k : ℝ)
        have hlo' : (k : ℝ) ≤ (L : ℝ) * t := by
          have h := (div_le_iff₀ hLr_pos).mp ht_lo; linarith
        have hhi' : (L : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) := by
          have h := (le_div_iff₀ hLr_pos).mp ht_hi; linarith
        have hσ_Icc : σ ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨by dsimp [σ]; linarith, ?_⟩
          dsimp [σ]
          have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          linarith
        have ht_eq : t = ((k : ℝ) + σ) / (L : ℝ) := by
          dsimp [σ]; field_simp [hLr_ne]; ring
        refine ⟨?_, hσ_Icc⟩
        conv_lhs => rw [ht_eq]
        exact hLoopSeg k hk σ hσ_Icc
      refine ⟨hContAff.continuousOn.congr (fun t ht => (hEqOn t ht).1), ?_⟩
      intro t ht
      obtain ⟨hval, hσ⟩ := hEqOn t ht
      rw [hval]
      have hUndir : IsUndirEdge (C[k]'hk, C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) :=
        Or.inl ((hMemBdry _).mp (hCycEdgeBdry k hk)).1
      exact hUndirSegSub hUndir ⟨(L : ℝ) * t - (k : ℝ), hσ⟩
    have hPrefix : ∀ m : ℕ, m ≤ L →
        ContinuousOn (compPolyLoop C) (Set.Icc (0 : ℝ) ((m : ℝ) / (L : ℝ))) ∧
        Set.MapsTo (compPolyLoop C) (Set.Icc (0 : ℝ) ((m : ℝ) / (L : ℝ))) (annSurfCarrier M) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.cast_zero, zero_div]
        have hSing : Set.Icc (0 : ℝ) 0 = {0} := Set.Icc_self 0
        rw [hSing]
        refine ⟨continuousOn_singleton _ _, ?_⟩
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        exact (hSubSeg 0 hL_pos).2 ⟨by simp, div_nonneg (by positivity) (le_of_lt hLr_pos)⟩
      | succ m ihm =>
        intro hm1
        have hm_lt : m < L := by omega
        obtain ⟨hCont_m, hMaps_m⟩ := ihm (by omega)
        obtain ⟨hCont_step, hMaps_step⟩ := hSubSeg m hm_lt
        have h0_le : (0 : ℝ) ≤ (m : ℝ) / (L : ℝ) :=
          div_nonneg (Nat.cast_nonneg m) (le_of_lt hLr_pos)
        have hm_le : (m : ℝ) / (L : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (L : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hLr_pos)
          exact_mod_cast Nat.le_succ m
        have hUnion : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (L : ℝ)) =
            Set.Icc (0 : ℝ) ((m : ℝ) / (L : ℝ)) ∪
            Set.Icc ((m : ℝ) / (L : ℝ)) (((m + 1 : ℕ) : ℝ) / (L : ℝ)) :=
          (Set.Icc_union_Icc_eq_Icc h0_le hm_le).symm
        rw [hUnion]
        exact ⟨hCont_m.union_of_isClosed hCont_step isClosed_Icc isClosed_Icc,
          hMaps_m.union_union hMaps_step |>.mono Set.Subset.rfl (Set.union_self _).subset⟩
    have hFull := hPrefix L le_rfl
    rwa [div_self hLr_ne] at hFull

  let g_loop : C(↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun t => ψ (compPolyLoop C (t : ℝ)),
      hContψ.comp_continuous
        (hLoopContMaps.1.comp_continuous continuous_subtype_val (fun t => t.2))
        (fun t => hLoopContMaps.2 t.2)⟩
  let G_loop := hCov.liftPath g_loop (sec₁ (g_loop 0)) (hSec₁ (g_loop 0)).symm
  let θ_tilde : ℝ → ℝ := fun t => G_loop (Set.projIcc (0 : ℝ) 1 zero_le_one t)

  have hCont_θ : ContinuousOn θ_tilde (Set.Icc (0 : ℝ) 1) :=
    (G_loop.continuous.comp continuous_projIcc).continuousOn
  have hLift_θ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (QuotientAddGroup.mk (θ_tilde t) : AddCircle (1 : ℝ)) = ψ (compPolyLoop C t) := by
    intro t ht
    dsimp only [θ_tilde]
    rw [Set.projIcc_of_mem zero_le_one ht]
    exact congrFun (hCov.liftPath_lifts g_loop (sec₁ (g_loop 0)) (hSec₁ (g_loop 0)).symm) ⟨t, ht⟩

  have hStepInc : ∀ (k : ℕ) (hk : k < L),
      θ_tilde (((k + 1 : ℕ) : ℝ) / (L : ℝ)) - θ_tilde ((k : ℝ) / (L : ℝ)) =
        δθ (C[k]'hk, C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
    intro k hk
    have hUndir : IsUndirEdge (C[k]'hk, C[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) :=
      Or.inl ((hMemBdry _).mp (hCycEdgeBdry k hk)).1
    let β_k : ↑unitInterval → ℝ := fun s => θ_tilde (((k : ℝ) + (s : ℝ)) / (L : ℝ))
    have hContβ : Continuous β_k :=
      (G_loop.continuous.comp continuous_projIcc).comp
        ((continuous_const.add continuous_subtype_val).div_const (L : ℝ))
    have hLiftβ : ∀ s : ↑unitInterval,
        p_cov (β_k s) =
          ψ ((1 - (s : ℝ)) • (C[k]'hk) + (s : ℝ) • (C[(k + 1) % L]'(Nat.mod_lt _ hL_pos))) := by
      intro s
      have hk_le : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show k + 1 ≤ L by omega)
      have ht_mem : ((k : ℝ) + (s : ℝ)) / (L : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [s.2.1, Nat.cast_nonneg (α := ℝ) k]) (le_of_lt hLr_pos),
         (div_le_one hLr_pos).mpr (by linarith [s.2.2])⟩
      dsimp only [β_k, p_cov]
      rw [hLift_θ _ ht_mem, hLoopSeg k hk (s : ℝ) s.2]
    have heq := (hδθ_lift hUndir β_k hContβ hLiftβ).symm
    have hβ1 : β_k 1 = θ_tilde (((k + 1 : ℕ) : ℝ) / (L : ℝ)) := by
      dsimp [β_k]; congr 1; push_cast; ring
    have hβ0 : β_k 0 = θ_tilde ((k : ℝ) / (L : ℝ)) := by
      dsimp [β_k]; simp
    rwa [hβ1, hβ0] at heq

  have hPer_θ : θ_tilde 1 = θ_tilde 0 := by
    have hCycOfFn : compCycEdges C = List.ofFn (fun i : Fin L =>
        (C[i.val]'i.isLt, C[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos))) := by
      unfold compCycEdges
      rw [List.ofFn_eq_map]
    have hMapSum : ((compCycEdges C).map δθ).sum =
        ∑ i : Fin L, (θ_tilde (((i.val + 1 : ℕ) : ℝ) / (L : ℝ)) -
                      θ_tilde ((i.val : ℝ) / (L : ℝ))) := by
      rw [hCycOfFn, List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (hStepInc i.val i.isLt).symm
    have hTel : ∑ i : Fin L,
        (θ_tilde (((i.val + 1 : ℕ) : ℝ) / (L : ℝ)) - θ_tilde ((i.val : ℝ) / (L : ℝ))) =
        θ_tilde 1 - θ_tilde 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => θ_tilde (((k + 1 : ℕ) : ℝ) / (L : ℝ)) - θ_tilde ((k : ℝ) / (L : ℝ))) L]
      rw [Finset.sum_range_sub (fun k => θ_tilde ((k : ℝ) / (L : ℝ))) L]
      simp [div_self hLr_ne]
    linarith [hSumCycZero, hMapSum, hTel]

  
  
  
  let g : ℝ → AddCircle (1 : ℝ) := ψ ∘ compPolyLoop C
  have hBij_g : Set.BijOn g (Set.Ico (0 : ℝ) 1) Set.univ := hBijψ.comp hBij_γ
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t₀, ht₀, hMin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hCont_θ
  obtain ⟨t₁, ht₁, hMax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hCont_θ
  have hMin' : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ_tilde t₀ ≤ θ_tilde t := isMinOn_iff.mp hMin
  have hMax' : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ_tilde t ≤ θ_tilde t₁ := isMaxOn_iff.mp hMax
  let m_lo : ℝ := θ_tilde t₀
  let M_hi : ℝ := θ_tilde t₁

  let t₀' : ℝ := if t₀ = 1 then 0 else t₀
  have ht₀'_Ico : t₀' ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [t₀']
    split_ifs with h1
    · norm_num
    · exact ⟨ht₀.1, lt_of_le_of_ne ht₀.2 h1⟩
  have hθ_t₀' : θ_tilde t₀' = m_lo := by
    dsimp [t₀', m_lo]
    split_ifs with h1
    · rw [h1, hPer_θ]
    · rfl

  by_cases hSpan : M_hi - m_lo < 1
  · let x_star : ℝ := (M_hi + m_lo + 1) / 2
    obtain ⟨t_s, ht_s, hgt_s⟩ :=
      hBij_g.surjOn (Set.mem_univ (QuotientAddGroup.mk x_star : AddCircle (1 : ℝ)))
    have ht_s_Icc : t_s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_s.1, le_of_lt ht_s.2⟩
    have hmk_eq : (QuotientAddGroup.mk (θ_tilde t_s) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk x_star := by
      rw [hLift_θ t_s ht_s_Icc]
      exact hgt_s
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmk_eq
    obtain ⟨k, hk_eq⟩ := hmk_eq
    have hk_real : (k : ℝ) = -θ_tilde t_s + x_star := by
      simpa [zsmul_eq_mul] using hk_eq
    have h_lo_s : m_lo ≤ θ_tilde t_s := hMin' t_s ht_s_Icc
    have h_hi_s : θ_tilde t_s ≤ M_hi := hMax' t_s ht_s_Icc
    have hk_gt0 : (0 : ℝ) < (k : ℝ) := by dsimp [x_star] at hk_real; linarith
    have hk_lt1 : (k : ℝ) < 1 := by dsimp [x_star] at hk_real; linarith
    have hk_int0 : (0 : ℤ) < k := by exact_mod_cast hk_gt0
    have hk_int1 : k < (1 : ℤ) := by exact_mod_cast hk_lt1
    omega
  · have hSpan_ge : 1 ≤ M_hi - m_lo := le_of_not_gt hSpan
    have hTargetMem : m_lo + 1 ∈ Set.Icc (θ_tilde t₀) (θ_tilde t₁) :=
      ⟨by dsimp [m_lo]; linarith, by dsimp [m_lo, M_hi] at hSpan_ge ⊢; linarith⟩
    have hExS : ∃ s ∈ Set.Icc (0 : ℝ) 1, θ_tilde s = m_lo + 1 := by
      rcases le_total t₀ t₁ with hle | hge
      · have hSub : Set.Icc t₀ t₁ ⊆ Set.Icc (0 : ℝ) 1 :=
          fun x hx => ⟨le_trans ht₀.1 hx.1, le_trans hx.2 ht₁.2⟩
        obtain ⟨s, hs_sub, hs_eq⟩ :=
          intermediate_value_Icc hle (hCont_θ.mono hSub) hTargetMem
        exact ⟨s, hSub hs_sub, hs_eq⟩
      · have hSub : Set.Icc t₁ t₀ ⊆ Set.Icc (0 : ℝ) 1 :=
          fun x hx => ⟨le_trans ht₁.1 hx.1, le_trans hx.2 ht₀.2⟩
        obtain ⟨s, hs_sub, hs_eq⟩ :=
          intermediate_value_Icc' hge (hCont_θ.mono hSub) hTargetMem
        exact ⟨s, hSub hs_sub, hs_eq⟩
    obtain ⟨s, hs_Icc, hs_val⟩ := hExS
    let s' : ℝ := if s = 1 then 0 else s
    have hs'_Ico : s' ∈ Set.Ico (0 : ℝ) 1 := by
      dsimp [s']
      split_ifs with hs1
      · norm_num
      · exact ⟨hs_Icc.1, lt_of_le_of_ne hs_Icc.2 hs1⟩
    have hθ_s' : θ_tilde s' = m_lo + 1 := by
      dsimp [s']
      split_ifs with hs1
      · rw [hs1] at hs_val
        rw [← hPer_θ, hs_val]
      · exact hs_val
    have hs'_ne_t₀' : s' ≠ t₀' := by
      intro hEq
      have : θ_tilde s' = θ_tilde t₀' := congrArg θ_tilde hEq
      linarith [hθ_s', hθ_t₀']
    have hg_eq : g s' = g t₀' := by
      dsimp [g]
      rw [← hLift_θ s' ⟨hs'_Ico.1, le_of_lt hs'_Ico.2⟩,
          ← hLift_θ t₀' ⟨ht₀'_Ico.1, le_of_lt ht₀'_Ico.2⟩,
          hθ_s', hθ_t₀', QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-1, ?_⟩
      simp
    exact hs'_ne_t₀' (hBij_g.injOn hs'_Ico ht₀'_Ico hg_eq)


theorem single_bdry_remnant_le_neg_two_contracts_bdry_loop : CombDisk2SquareParamProp →
    ∀ (D_rem : List AnnTri3) (P : List R3),
      D_rem ≠ [] →
      IsOrientedTriSurf2 D_rem →
      (∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges D_rem ∨ (y, x) ∈ annDirEdges D_rem) u w) →
      3 ≤ P.length →
      P.Nodup →
      (annBdryEdges D_rem).Perm (compRevCycEdges P) →
      annNegTwoChi D_rem ≤ -2 →
      IsNullhomotopicLoopIn (annSurfCarrier D_rem) (compPolyLoop P) :=
by
  intro hDiskParam D_rem P hNe hOri hConn hLen_P hNodup_P hBdry_D hChi_le
  have hStep1 :
      ∃ (N : ℕ) (valD : Fin N → R3) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
        tris ≠ [] ∧
        tris.Nodup ∧
        (∀ f ∈ tris, f.card = 3) ∧
        (∀ e ∈ surf2Edges N tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ v ∈ surf2Verts N tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
        IsSimpleGraphConn (surf2Verts N tris) tris ∧
        (surf2BdryEdges N tris).Nonempty ∧
        (∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
          ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v) ∧
        1 ≤ ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ∧
        IsBdryCycleWalk2 N tris cyc ∧
        P = cyc.map valD ∧
        ∀ f ∈ tris, convexHull ℝ (valD '' (f : Set (Fin N))) ⊆ annSurfCarrier D_rem := by
    clear hDiskParam
    have hTriDist : ∀ t ∈ D_rem, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hOri.2.2.1 t ht
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        apply hnc
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by ext z; simp [hEq]
        rw [hSet]; exact collinear_pair ℝ t.2.1 t.2.2
      · intro hEq
        apply hnc
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by ext z; simp [hEq]
        rw [hSet]; exact collinear_pair ℝ t.1 t.2.2
      · intro hEq
        apply hnc
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by ext z; simp [hEq]; tauto
        rw [hSet]; exact collinear_pair ℝ t.1 t.2.1
    letI : DecidableEq R3 := Classical.decEq R3
    let V' : List R3 := annSurfVerts D_rem
    let N : ℕ := V'.length
    have hNodup_V' : V'.Nodup := by
      dsimp [V', annSurfVerts]; exact List.nodup_dedup _
    have hMem_V' : ∀ x : R3, x ∈ V' ↔ ∃ t ∈ D_rem, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
      intro x
      dsimp [V', annSurfVerts]
      rw [List.mem_dedup, List.mem_flatMap]
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
    have hDirEdge_V' : ∀ d ∈ annDirEdges D_rem, d.1 ∈ V' ∧ d.2 ∈ V' ∧ d.1 ≠ d.2 := by
      intro d hd
      unfold annDirEdges at hd
      rcases List.mem_flatMap.mp hd with ⟨t, ht, hd_t⟩
      rcases hTriDist t ht with ⟨h12, h23, h31⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd_t
      rcases hd_t with rfl | rfl | rfl
      · exact ⟨(hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩,
               (hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩, h12⟩
      · exact ⟨(hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
               (hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩, h23⟩
      · exact ⟨(hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩,
               (hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩, h31⟩
    have hBdry_iff : ∀ e : R3 × R3, e ∈ annBdryEdges D_rem ↔
        e ∈ annDirEdges D_rem ∧ (e.2, e.1) ∉ annDirEdges D_rem := by
      intro e
      unfold annBdryEdges
      rw [List.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩⟩
    have hP_sub_V' : ∀ x ∈ P, x ∈ V' := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have hMemRev : (P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)), P[i]'hi) ∈ compRevCycEdges P := by
        unfold compRevCycEdges compCycEdges
        rw [List.mem_map]
        refine ⟨(P[i]'hi, P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega))), ?_, rfl⟩
        rw [List.mem_map]
        exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
      have hMemBdry : (P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)), P[i]'hi) ∈ annBdryEdges D_rem :=
        hBdry_D.mem_iff.mpr hMemRev
      exact (hDirEdge_V' _ ((hBdry_iff _).mp hMemBdry).1).2.1
    have hN_pos : 0 < N := by
      rcases List.exists_mem_of_ne_nil D_rem hNe with ⟨t₀, ht₀⟩
      exact List.length_pos_of_mem ((hMem_V' t₀.1).mpr ⟨t₀, ht₀, Or.inl rfl⟩)
    let valD : Fin N → R3 := fun i => V'[i.val]'i.isLt
    have hInj_valD : Function.Injective valD := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup_V').mp hij)
    let idxD : R3 → Fin N := fun x =>
      if h : V'.idxOf x < N then ⟨V'.idxOf x, h⟩ else ⟨0, hN_pos⟩
    have hVal_idx : ∀ x ∈ V', valD (idxD x) = x := by
      intro x hx
      have hlt : V'.idxOf x < N := List.idxOf_lt_length_iff.mpr hx
      dsimp [idxD, valD]
      rw [dif_pos hlt]
      exact List.getElem_idxOf hlt
    have hIdx_val : ∀ i : Fin N, idxD (valD i) = i := by
      intro i
      apply hInj_valD
      exact hVal_idx (valD i) (List.getElem_mem _)
    have hInj_idxD : ∀ x ∈ V', ∀ y ∈ V', idxD x = idxD y → x = y := by
      intro x hx y hy hEq
      calc x = valD (idxD x) := (hVal_idx x hx).symm
        _ = valD (idxD y) := congrArg valD hEq
        _ = y := hVal_idx y hy
    let triSetOf : AnnTri3 → Finset (Fin N) := fun t => {idxD t.1, idxD t.2.1, idxD t.2.2}
    let tris : List (Finset (Fin N)) := D_rem.map triSetOf
    let cyc : List (Fin N) := P.map idxD
    have hTris_ne : tris ≠ [] := by
      dsimp [tris]
      cases D_rem with
      | nil => exact False.elim (hNe rfl)
      | cons _ _ => exact List.cons_ne_nil _ _
    have hP_eq : P = cyc.map valD := by
      dsimp [cyc]
      rw [List.map_map]
      refine List.ext_getElem (by simp) (fun i hi1 _ => ?_)
      simp only [List.getElem_map, Function.comp_apply]
      exact (hVal_idx (P[i]'hi1) (hP_sub_V' _ (List.getElem_mem _))).symm
    have hCyc_len : cyc.length = P.length := List.length_map _
    have hCyc_nodup : cyc.Nodup := by
      apply List.Nodup.of_map valD
      rwa [← hP_eq]
    have hTriImg : ∀ t ∈ D_rem,
        valD '' ((triSetOf t : Finset (Fin N)) : Set (Fin N)) = {t.1, t.2.1, t.2.2} := by
      intro t ht
      have ht1 : t.1 ∈ V' := (hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩
      have ht2 : t.2.1 ∈ V' := (hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩
      have ht3 : t.2.2 ∈ V' := (hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩
      dsimp [triSetOf]
      simp [Set.image_insert_eq, hVal_idx t.1 ht1, hVal_idx t.2.1 ht2, hVal_idx t.2.2 ht3]
    have hCard3 : ∀ f ∈ tris, f.card = 3 := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
      rcases hTriDist t ht with ⟨h12, h23, h31⟩
      have ht1 : t.1 ∈ V' := (hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩
      have ht2 : t.2.1 ∈ V' := (hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩
      have ht3 : t.2.2 ∈ V' := (hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩
      have hi12 : idxD t.1 ≠ idxD t.2.1 := fun h => h12 (hInj_idxD t.1 ht1 t.2.1 ht2 h)
      have hi23 : idxD t.2.1 ≠ idxD t.2.2 := fun h => h23 (hInj_idxD t.2.1 ht2 t.2.2 ht3 h)
      have hi31 : idxD t.2.2 ≠ idxD t.1 := fun h => h31 (hInj_idxD t.2.2 ht3 t.1 ht1 h)
      have hnotMem : idxD t.1 ∉ ({idxD t.2.1, idxD t.2.2} : Finset (Fin N)) := by
        simp [hi12, hi31.symm]
      dsimp [triSetOf]
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_pair hi23]
    have hTri_sub : ∀ f ∈ tris, convexHull ℝ (valD '' (f : Set (Fin N))) ⊆ annSurfCarrier D_rem := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
      rw [hTriImg t ht]
      intro y hy
      exact ⟨t, ht, hy⟩
    have hSurfVerts_univ : surf2Verts N tris = Finset.univ := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hv_mem : valD v ∈ V' := List.getElem_mem _
      rcases (hMem_V' (valD v)).mp hv_mem with ⟨t, ht, hvt⟩
      refine ⟨triSetOf t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      dsimp [triSetOf]
      rw [← hIdx_val v]
      rcases hvt with h1 | h2 | h3
      · rw [h1]; simp
      · rw [h2]; simp
      · rw [h3]; simp
    have hFanNoRev : ∀ {arrows : List (R3 × R3)} {v b c : R3},
        IsValidVertexFan arrows v → (b, c) ∈ arrows → (c, b) ∈ arrows → False := by
      rintro arrows v b c ⟨us, hNodup, _, hCyc | hLin⟩ hbc hcb
      · rcases hCyc with ⟨hlen3, hPerm⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp hbc) with ⟨i, _, hi⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp hcb) with ⟨j, _, hj⟩
        rcases Prod.mk.inj hi with ⟨hb_i, hc_i⟩
        rcases Prod.mk.inj hj with ⟨hc_j, hb_j⟩
        have h1 : us[j.val]'j.isLt = us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) :=
          hc_j.trans hc_i.symm
        have h2 : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = us[i.val]'i.isLt :=
          hb_j.trans hb_i.symm
        have hj_eq : j.val = (i.val + 1) % us.length := (List.Nodup.getElem_inj_iff hNodup).mp h1
        have hi_eq : (j.val + 1) % us.length = i.val := (List.Nodup.getElem_inj_iff hNodup).mp h2
        have hLt_i : i.val < us.length := i.isLt
        by_cases hWrap1 : i.val + 1 < us.length
        · have hj_val : j.val = i.val + 1 := by rw [hj_eq, Nat.mod_eq_of_lt hWrap1]
          by_cases hWrap2 : j.val + 1 < us.length
          · have : j.val + 1 = i.val := by rw [← hi_eq, Nat.mod_eq_of_lt hWrap2]
            omega
          · have hj_last : j.val + 1 = us.length := by have := j.isLt; omega
            have hi0 : i.val = 0 := by rw [← hi_eq, hj_last, Nat.mod_self]
            omega
        · have hi_last : i.val + 1 = us.length := by omega
          have hj0 : j.val = 0 := by rw [hj_eq, hi_last, Nat.mod_self]
          have h1_lt : 1 < us.length := by omega
          have hi1 : i.val = 1 := by
            rw [← hi_eq, hj0, zero_add]; exact Nat.mod_eq_of_lt h1_lt
          omega
      · rcases hLin with ⟨_, hPerm⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp hbc) with ⟨i, _, hi⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp hcb) with ⟨j, _, hj⟩
        rcases Prod.mk.inj hi with ⟨hb_i, hc_i⟩
        rcases Prod.mk.inj hj with ⟨hc_j, hb_j⟩
        have hj_eq : j.val = i.val + 1 :=
          (List.Nodup.getElem_inj_iff hNodup).mp (hc_j.trans hc_i.symm)
        have hi_eq : j.val + 1 = i.val :=
          (List.Nodup.getElem_inj_iff hNodup).mp (hb_j.trans hb_i.symm)
        omega
    let triEdges : AnnTri3 → List (R3 × R3) := fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
    have hDisjOfAppendNodup : ∀ {α : Type} {l₁ l₂ : List α}, (l₁ ++ l₂).Nodup →
        (∀ x ∈ l₁, x ∉ l₂) ∧ l₂.Nodup := by
      intro α l₁ l₂ hN
      induction l₁ with
      | nil => exact ⟨fun _ h => (by cases h), hN⟩
      | cons a as ih =>
        rw [List.cons_append, List.nodup_cons] at hN
        obtain ⟨hDisj_as, hN2⟩ := ih hN.2
        refine ⟨fun x hx hx2 => ?_, hN2⟩
        rcases List.mem_cons.mp hx with rfl | hx_as
        · exact hN.1 (List.mem_append_right _ hx2)
        · exact hDisj_as x hx_as hx2
    have hDisjTriEdges : ∀ t₁ ∈ D_rem, ∀ t₂ ∈ D_rem, t₁ ≠ t₂ →
        ∀ d ∈ triEdges t₁, d ∉ triEdges t₂ := by
      suffices hGen : ∀ K : List AnnTri3, K.Nodup → (K.flatMap triEdges).Nodup →
          ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ → ∀ d ∈ triEdges t₁, d ∉ triEdges t₂ from
        hGen D_rem hOri.1 hOri.2.1
      intro K hKN hFN
      induction K with
      | nil => intro t₁ ht₁; cases ht₁
      | cons hd tl ih =>
        rw [List.nodup_cons] at hKN
        rw [List.flatMap_cons] at hFN
        obtain ⟨hDisj_hd, hFN_tl⟩ := hDisjOfAppendNodup hFN
        intro t₁ ht₁ t₂ ht₂ hne d hd1 hd2
        rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
        · exact hne rfl
        · exact hDisj_hd d hd1 (List.mem_flatMap.mpr ⟨t₂, ht₂_tl, hd2⟩)
        · exact hDisj_hd d hd2 (List.mem_flatMap.mpr ⟨t₁, ht₁_tl, hd1⟩)
        · exact ih hKN.2 hFN_tl t₁ ht₁_tl t₂ ht₂_tl hne d hd1 hd2
    have hMemLinkArrows : ∀ t ∈ D_rem,
        (t.2.1, t.2.2) ∈ annLinkArrows D_rem t.1 ∧
        (t.2.2, t.1) ∈ annLinkArrows D_rem t.2.1 ∧
        (t.1, t.2.1) ∈ annLinkArrows D_rem t.2.2 := by
      intro t ht
      rcases hTriDist t ht with ⟨h12, h23, h31⟩
      unfold annLinkArrows
      refine ⟨List.mem_filterMap.mpr ⟨t, ht, ?_⟩,
              List.mem_filterMap.mpr ⟨t, ht, ?_⟩,
              List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
      · rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) rfl)]
      · rw [if_neg (by intro h; exact h12.symm (@of_decide_eq_true _ (Classical.propDecidable _) h)),
            if_pos (@decide_eq_true _ (Classical.propDecidable _) rfl)]
      · rw [if_neg (by intro h; exact h31 (@of_decide_eq_true _ (Classical.propDecidable _) h)),
            if_neg (by intro h; exact h23.symm (@of_decide_eq_true _ (Classical.propDecidable _) h)),
            if_pos (@decide_eq_true _ (Classical.propDecidable _) rfl)]
    have hTris_nodup : tris.Nodup := by
      dsimp [tris]
      rw [List.nodup_map_iff_inj_on hOri.1]
      intro t₁ ht₁ t₂ ht₂ hEqSet
      by_contra hne
      have hSetEq : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by
        rw [← hTriImg t₁ ht₁, ← hTriImg t₂ ht₂, hEqSet]
      rcases hTriDist t₁ ht₁ with ⟨hxy, hyz, hzx⟩
      have hx_V' : t₁.1 ∈ V' := (hMem_V' t₁.1).mpr ⟨t₁, ht₁, Or.inl rfl⟩
      have hFan := hOri.2.2.2.2 t₁.1 hx_V'
      have hArr1 := (hMemLinkArrows t₁ ht₁).1
      have hNotDir : (t₁.1, t₁.2.1) ∉ triEdges t₂ :=
        hDisjTriEdges t₁ ht₁ t₂ ht₂ hne (t₁.1, t₁.2.1) (List.mem_cons.mpr (Or.inl rfl))
      have hx_in2 : t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetEq]; simp
      have hy_in2 : t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetEq]; simp
      have hz_in2 : t₁.2.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetEq]; simp
      rcases hx_in2 with hx1 | hx2 | hx3
      · rcases hy_in2 with hy1 | hy2 | hy3
        · exact hxy (hx1.trans hy1.symm)
        · exact hNotDir (by simp [triEdges, hx1, hy2])
        · rcases hz_in2 with hz1 | hz2 | hz3
          · exact hzx.symm (hx1.trans hz1.symm)
          · have hArr2 : (t₁.2.2, t₁.2.1) ∈ annLinkArrows D_rem t₁.1 := by
              rw [hx1, hy3, hz2]; exact (hMemLinkArrows t₂ ht₂).1
            exact hFanNoRev hFan hArr1 hArr2
          · exact hyz (hy3.trans hz3.symm)
      · rcases hy_in2 with hy1 | hy2 | hy3
        · rcases hz_in2 with hz1 | hz2 | hz3
          · exact hyz (hy1.trans hz1.symm)
          · exact hzx.symm (hx2.trans hz2.symm)
          · have hArr2 : (t₁.2.2, t₁.2.1) ∈ annLinkArrows D_rem t₁.1 := by
              rw [hx2, hy1, hz3]; exact (hMemLinkArrows t₂ ht₂).2.1
            exact hFanNoRev hFan hArr1 hArr2
        · exact hxy (hx2.trans hy2.symm)
        · rw [Set.mem_singleton_iff] at hy3
          exact hNotDir (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Prod.ext hx2 hy3)))))
      · rw [Set.mem_singleton_iff] at hx3
        rcases hy_in2 with hy1 | hy2 | hy3
        · exact hNotDir (by dsimp [triEdges]; right; right; exact List.mem_singleton.mpr (Prod.ext hx3 hy1))
        · rcases hz_in2 with hz1 | hz2 | hz3
          · have hArr2 : (t₁.2.2, t₁.2.1) ∈ annLinkArrows D_rem t₁.1 := by
              rw [hx3, hy2, hz1]; exact (hMemLinkArrows t₂ ht₂).2.2
            exact hFanNoRev hFan hArr1 hArr2
          · exact hyz (hy2.trans hz2.symm)
          · exact hzx.symm (hx3.trans hz3.symm)
        · exact hxy (hx3.trans hy3.symm)
    have hCountDirEdge : ∀ d : R3 × R3,
        (D_rem.filter (fun t => @decide (d ∈ triEdges t) (Classical.propDecidable _))).length =
          if d ∈ annDirEdges D_rem then 1 else 0 := by
      intro d
      suffices hGen : ∀ K : List AnnTri3, (K.flatMap triEdges).Nodup →
          (K.filter (fun t => @decide (d ∈ triEdges t) (Classical.propDecidable _))).length =
            if d ∈ K.flatMap triEdges then 1 else 0 from hGen D_rem hOri.2.1
      intro K hFN
      induction K with
      | nil => simp
      | cons hd tl ih =>
        rw [List.flatMap_cons] at hFN ⊢
        obtain ⟨hDisj_hd, hFN_tl⟩ := hDisjOfAppendNodup hFN
        rw [List.filter_cons]
        by_cases hd_in : d ∈ triEdges hd
        · have hDec : @decide (d ∈ triEdges hd) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hd_in
          have hd_not_tl : d ∉ tl.flatMap triEdges := hDisj_hd d hd_in
          have hd_mem_all : d ∈ triEdges hd ++ tl.flatMap triEdges := List.mem_append_left _ hd_in
          simp only [hDec, ↓reduceIte, List.length_cons]
          rw [ih hFN_tl, if_neg hd_not_tl, if_pos hd_mem_all]
        · have hDec : @decide (d ∈ triEdges hd) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hd_in
          have hIff : d ∈ triEdges hd ++ tl.flatMap triEdges ↔ d ∈ tl.flatMap triEdges := by
            rw [List.mem_append]; exact ⟨fun h => h.resolve_left hd_in, Or.inr⟩
          simp only [hDec, Bool.false_eq_true, ↓reduceIte]
          rw [ih hFN_tl]
          by_cases htl : d ∈ tl.flatMap triEdges
          · rw [if_pos htl, if_pos (hIff.mpr htl)]
          · rw [if_neg htl, if_neg (fun h => htl (hIff.mp h))]
    have hPairSub_iff : ∀ {u w : Fin N}, u ≠ w → ∀ t ∈ D_rem,
        (({u, w} : Finset (Fin N)) ⊆ triSetOf t ↔
          (valD u, valD w) ∈ triEdges t ∨ (valD w, valD u) ∈ triEdges t) ∧
        ¬ ((valD u, valD w) ∈ triEdges t ∧ (valD w, valD u) ∈ triEdges t) := by
      intro u w huw t ht
      rcases hTriDist t ht with ⟨h12, h23, h31⟩
      have ht1 : t.1 ∈ V' := (hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩
      have ht2 : t.2.1 ∈ V' := (hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩
      have ht3 : t.2.2 ∈ V' := (hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩
      have hxy : valD u ≠ valD w := fun h => huw (hInj_valD h)
      have hMemVert : ∀ q : Fin N, q ∈ triSetOf t ↔
          valD q = t.1 ∨ valD q = t.2.1 ∨ valD q = t.2.2 := by
        intro q
        dsimp [triSetOf]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro (rfl | rfl | rfl)
          · exact Or.inl (hVal_idx t.1 ht1)
          · exact Or.inr (Or.inl (hVal_idx t.2.1 ht2))
          · exact Or.inr (Or.inr (hVal_idx t.2.2 ht3))
        · rintro (hq | hq | hq)
          · left; rw [← hq, hIdx_val]
          · right; left; rw [← hq, hIdx_val]
          · right; right; rw [← hq, hIdx_val]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hsub
        have hu_t := (hMemVert u).mp (hsub (Finset.mem_insert_self u {w}))
        have hw_t := (hMemVert w).mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        dsimp [triEdges]
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rcases hu_t with hu1 | hu2 | hu3 <;> rcases hw_t with hw1 | hw2 | hw3
        · exact False.elim (hxy (hu1.trans hw1.symm))
        · exact Or.inl (Or.inl (Prod.ext hu1 hw2))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext hw3 hu1)))
        · exact Or.inr (Or.inl (Prod.ext hw1 hu2))
        · exact False.elim (hxy (hu2.trans hw2.symm))
        · exact Or.inl (Or.inr (Or.inl (Prod.ext hu2 hw3)))
        · exact Or.inl (Or.inr (Or.inr (Prod.ext hu3 hw1)))
        · exact Or.inr (Or.inr (Or.inl (Prod.ext hw2 hu3)))
        · exact False.elim (hxy (hu3.trans hw3.symm))
      · intro hOr z hz
        dsimp [triEdges] at hOr
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hOr
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · rw [hMemVert]
          rcases hOr with (h | h | h) | (h | h | h)
          · exact Or.inl (Prod.mk.inj h).1
          · exact Or.inr (Or.inl (Prod.mk.inj h).1)
          · exact Or.inr (Or.inr (Prod.mk.inj h).1)
          · exact Or.inr (Or.inl (Prod.mk.inj h).2)
          · exact Or.inr (Or.inr (Prod.mk.inj h).2)
          · exact Or.inl (Prod.mk.inj h).2
        · rw [Finset.mem_singleton.mp hz', hMemVert]
          rcases hOr with (h | h | h) | (h | h | h)
          · exact Or.inr (Or.inl (Prod.mk.inj h).2)
          · exact Or.inr (Or.inr (Prod.mk.inj h).2)
          · exact Or.inl (Prod.mk.inj h).2
          · exact Or.inl (Prod.mk.inj h).1
          · exact Or.inr (Or.inl (Prod.mk.inj h).1)
          · exact Or.inr (Or.inr (Prod.mk.inj h).1)
      · rintro ⟨h1, h2⟩
        dsimp [triEdges] at h1 h2
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · exact h12 ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).2)
        · exact h31 ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).1)
        · exact h23 ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).1)
        · exact h31 ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).1)
        · exact h23 ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).2)
        · exact h12 ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).1)
        · exact h23 ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).1)
        · exact h12 (((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).2).symm)
        · exact h31 ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).2)
    have hEdgeMult_formula : ∀ {u w : Fin N}, u ≠ w →
        (tris.filter (fun f => decide (({u, w} : Finset (Fin N)) ⊆ f))).length =
          (if (valD u, valD w) ∈ annDirEdges D_rem then 1 else 0) +
          (if (valD w, valD u) ∈ annDirEdges D_rem then 1 else 0) := by
      intro u w huw
      dsimp [tris]
      rw [List.filter_map, List.length_map, ← hCountDirEdge (valD u, valD w),
        ← hCountDirEdge (valD w, valD u)]
      suffices hSplit : ∀ K : List AnnTri3, (∀ t ∈ K, t ∈ D_rem) →
          (K.filter (fun t => decide (({u, w} : Finset (Fin N)) ⊆ triSetOf t))).length =
            (K.filter (fun t => @decide ((valD u, valD w) ∈ triEdges t) (Classical.propDecidable _))).length +
            (K.filter (fun t => @decide ((valD w, valD u) ∈ triEdges t) (Classical.propDecidable _))).length from
        hSplit D_rem (fun _ h => h)
      intro K hSubK
      induction K with
      | nil => simp
      | cons hd tl ih =>
        have hhd := hSubK hd (List.mem_cons.mpr (Or.inl rfl))
        have htl : ∀ t ∈ tl, t ∈ D_rem := fun t ht => hSubK t (List.mem_cons_of_mem _ ht)
        obtain ⟨hIff, hExcl⟩ := hPairSub_iff huw hd hhd
        simp only [List.filter_cons]
        by_cases h1 : (valD u, valD w) ∈ triEdges hd
        · have h2 : (valD w, valD u) ∉ triEdges hd := fun h2 => hExcl ⟨h1, h2⟩
          have hSub_true : ({u, w} : Finset (Fin N)) ⊆ triSetOf hd := hIff.mpr (Or.inl h1)
          rw [decide_eq_true hSub_true,
            @decide_eq_true _ (Classical.propDecidable _) h1,
            @decide_eq_false _ (Classical.propDecidable _) h2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          have := ih htl; omega
        · by_cases h2 : (valD w, valD u) ∈ triEdges hd
          · have hSub_true : ({u, w} : Finset (Fin N)) ⊆ triSetOf hd := hIff.mpr (Or.inr h2)
            rw [decide_eq_true hSub_true,
              @decide_eq_false _ (Classical.propDecidable _) h1,
              @decide_eq_true _ (Classical.propDecidable _) h2]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
            have := ih htl; omega
          · have hSub_false : ¬ (({u, w} : Finset (Fin N)) ⊆ triSetOf hd) :=
              fun hs => (hIff.mp hs).elim h1 h2
            rw [decide_eq_false hSub_false,
              @decide_eq_false _ (Classical.propDecidable _) h1,
              @decide_eq_false _ (Classical.propDecidable _) h2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih htl
    have hEdgeMult : ∀ e ∈ surf2Edges N tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hc2, f, hf_tris, hef⟩
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hc2
      have hPos : 0 < (tris.filter (fun g => decide (({u, w} : Finset (Fin N)) ⊆ g))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hf_tris, decide_eq_true hef⟩)
      rw [hEdgeMult_formula huw] at hPos ⊢
      by_cases h1 : (valD u, valD w) ∈ annDirEdges D_rem <;>
        by_cases h2 : (valD w, valD u) ∈ annDirEdges D_rem <;>
        simp [h1, h2] at hPos ⊢
    have hBdryEdges_cyc : ∀ e : Finset (Fin N),
        e ∈ surf2BdryEdges N tris ↔
          ∃ k : Fin cyc.length,
            e = {cyc[k.val]'k.isLt,
                 cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))} := by
      intro e
      constructor
      · intro he_bdry
        rcases Finset.mem_filter.mp he_bdry with ⟨he_edges, hlen1⟩
        obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he_edges).2.1
        rw [hEdgeMult_formula huw] at hlen1
        have hOrBdry : (valD u, valD w) ∈ annBdryEdges D_rem ∨
            (valD w, valD u) ∈ annBdryEdges D_rem := by
          by_cases h1 : (valD u, valD w) ∈ annDirEdges D_rem <;>
            by_cases h2 : (valD w, valD u) ∈ annDirEdges D_rem
          · simp [h1, h2] at hlen1
          · exact Or.inl ((hBdry_iff _).mpr ⟨h1, h2⟩)
          · exact Or.inr ((hBdry_iff _).mpr ⟨h2, h1⟩)
          · simp [h1, h2] at hlen1
        have hFromBdry : ∀ d ∈ annBdryEdges D_rem,
            ∃ k : Fin cyc.length,
              ({idxD d.1, idxD d.2} : Finset (Fin N)) =
                {cyc[k.val]'k.isLt, cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))} := by
          intro d hd
          have hd_rev : d ∈ compRevCycEdges P := hBdry_D.mem_iff.mp hd
          unfold compRevCycEdges compCycEdges at hd_rev
          rcases List.mem_map.mp hd_rev with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          dsimp [cyc]
          simp only [List.getElem_map, List.length_map]
          exact Finset.pair_comm _ _
        rcases hOrBdry with h1 | h2
        · obtain ⟨k, hk⟩ := hFromBdry _ h1
          rw [hIdx_val u, hIdx_val w] at hk
          exact ⟨k, hk⟩
        · obtain ⟨k, hk⟩ := hFromBdry _ h2
          rw [hIdx_val w, hIdx_val u, Finset.pair_comm w u] at hk
          exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        have hkP : k.val < P.length := by omega
        have hk1P : (k.val + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
        let d : R3 × R3 := (P[(k.val + 1) % P.length]'hk1P, P[k.val]'hkP)
        have hd_rev : d ∈ compRevCycEdges P := by
          unfold compRevCycEdges compCycEdges
          rw [List.mem_map]
          refine ⟨(P[k.val]'hkP, P[(k.val + 1) % P.length]'hk1P), ?_, rfl⟩
          rw [List.mem_map]
          exact ⟨⟨k.val, hkP⟩, List.mem_finRange _, rfl⟩
        have hd_bdry : d ∈ annBdryEdges D_rem := hBdry_D.mem_iff.mpr hd_rev
        rcases (hBdry_iff d).mp hd_bdry with ⟨hd_dir, hd_not_rev⟩
        rcases hDirEdge_V' d hd_dir with ⟨hd1_V, hd2_V, hd_ne⟩
        have hcyck : cyc[k.val]'k.isLt = idxD d.2 := by simp [cyc, d]
        have hcyck1 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = idxD d.1 := by
          simp [cyc, d, hCyc_len]
        rw [hcyck, hcyck1]
        have huw : idxD d.2 ≠ idxD d.1 := fun h => hd_ne.symm (hInj_idxD d.2 hd2_V d.1 hd1_V h)
        have he_edges : ({idxD d.2, idxD d.1} : Finset (Fin N)) ∈ surf2Edges N tris := by
          unfold annDirEdges at hd_dir
          rcases List.mem_flatMap.mp hd_dir with ⟨t, ht, hd_t⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw,
            triSetOf t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
          rw [Finset.pair_comm]
          exact ((hPairSub_iff huw.symm t ht).1).mpr (by
            rw [hVal_idx d.1 hd1_V, hVal_idx d.2 hd2_V]
            exact Or.inl hd_t)
        refine Finset.mem_filter.mpr ⟨he_edges, ?_⟩
        rw [hEdgeMult_formula huw, hVal_idx d.2 hd2_V, hVal_idx d.1 hd1_V,
          if_neg hd_not_rev, if_pos hd_dir]
    have hBdryNe : (surf2BdryEdges N tris).Nonempty := by
      have hk0 : 0 < cyc.length := by omega
      exact ⟨_, (hBdryEdges_cyc _).mpr ⟨⟨0, hk0⟩, rfl⟩⟩
    have hWalk : IsBdryCycleWalk2 N tris cyc := by
      refine ⟨by omega, hCyc_nodup, ?_, fun k => (hBdryEdges_cyc _).mpr ⟨k, rfl⟩⟩
      intro v
      constructor
      · intro hv_cyc
        rcases List.mem_iff_getElem.mp hv_cyc with ⟨i, hi, rfl⟩
        exact ⟨_, (hBdryEdges_cyc _).mpr ⟨⟨i, hi⟩, rfl⟩, Finset.mem_insert_self _ _⟩
      · rintro ⟨e, he_bdry, hv_e⟩
        obtain ⟨k, rfl⟩ := (hBdryEdges_cyc e).mp he_bdry
        rcases Finset.mem_insert.mp hv_e with rfl | hv'
        · exact List.getElem_mem _
        · rw [Finset.mem_singleton.mp hv']; exact List.getElem_mem _
    have hBdryConn : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v := by
      have hSymm : ∀ {a b : Fin N},
          Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N tris, x ∈ e ∧ y ∈ e) a b →
          Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N tris, x ∈ e ∧ y ∈ e) b a := by
        intro a b hRel
        induction hRel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
          rcases hStep with ⟨e, he, h1, h2⟩
          exact Relation.ReflTransGen.head ⟨e, he, h2, h1⟩ ih
      have hFrom0 : ∀ (m : ℕ) (hm : m < cyc.length),
          Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N tris, x ∈ e ∧ y ∈ e)
            (cyc[0]'(by omega)) (cyc[m]'hm) := by
        intro m
        induction m with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ d ih =>
          intro hd1
          have hd : d < cyc.length := by omega
          have he_d : ({cyc[d]'hd, cyc[(d + 1) % cyc.length]'(Nat.mod_lt _ (by omega))} :
              Finset (Fin N)) ∈ surf2BdryEdges N tris :=
            (hBdryEdges_cyc _).mpr ⟨⟨d, hd⟩, rfl⟩
          have hmod : (d + 1) % cyc.length = d + 1 := Nat.mod_eq_of_lt hd1
          have hStep : ∃ e ∈ surf2BdryEdges N tris, cyc[d]'hd ∈ e ∧ cyc[d + 1]'hd1 ∈ e := by
            refine ⟨_, he_d, Finset.mem_insert_self _ _, ?_⟩
            apply Finset.mem_insert_of_mem
            rw [Finset.mem_singleton]
            congr 1; exact hmod.symm
          exact Relation.ReflTransGen.tail (ih hd) hStep
      intro u hu v hv
      rcases List.mem_iff_getElem.mp ((hWalk.2.2.1 u).mpr hu) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp ((hWalk.2.2.1 v).mpr hv) with ⟨j, hj, rfl⟩
      exact Relation.ReflTransGen.trans (hSymm (hFrom0 i hi)) (hFrom0 j hj)
    have hChi_ge1 : 1 ≤ ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) +
        (tris.length : ℤ) := by
      letI : DecidableEq (R3 × R3) := Classical.decEq (R3 × R3)
      let DE : Finset (R3 × R3) := (annDirEdges D_rem).toFinset
      let BE : Finset (R3 × R3) := (annBdryEdges D_rem).toFinset
      let φ : R3 × R3 → Finset (Fin N) := fun d => {idxD d.1, idxD d.2}
      have hLenDE : (annDirEdges D_rem).length = 3 * D_rem.length := by
        unfold annDirEdges
        induction D_rem with
        | nil => simp
        | cons _ tl ih => simp [List.flatMap_cons]; omega
      have hCardDE : DE.card = 3 * D_rem.length := by
        dsimp [DE]
        rw [List.toFinset_card_of_nodup hOri.2.1, hLenDE]
      have hNodupBE : (annBdryEdges D_rem).Nodup := hOri.2.1.filter _
      have hCardBE : BE.card = (annBdryEdges D_rem).length :=
        List.toFinset_card_of_nodup hNodupBE
      have hMaps_DE : ∀ d ∈ DE, φ d ∈ surf2Edges N tris := by
        intro d hd
        have hd_dir : d ∈ annDirEdges D_rem := List.mem_toFinset.mp hd
        rcases hDirEdge_V' d hd_dir with ⟨hd1, hd2, hd_ne⟩
        have huw : idxD d.1 ≠ idxD d.2 := fun h => hd_ne (hInj_idxD d.1 hd1 d.2 hd2 h)
        unfold annDirEdges at hd_dir
        rcases List.mem_flatMap.mp hd_dir with ⟨t, ht, hd_t⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw,
          triSetOf t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
        exact ((hPairSub_iff huw t ht).1).mpr (by
          rw [hVal_idx d.1 hd1, hVal_idx d.2 hd2]
          exact Or.inl hd_t)
      have hImgBE : BE.image φ = surf2BdryEdges N tris := by
        ext e
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨d, hd_BE, rfl⟩
          have hd_bdry : d ∈ annBdryEdges D_rem := List.mem_toFinset.mp hd_BE
          rcases (hBdry_iff d).mp hd_bdry with ⟨hd_dir, hd_not_rev⟩
          rcases hDirEdge_V' d hd_dir with ⟨hd1, hd2, hd_ne⟩
          have huw : idxD d.1 ≠ idxD d.2 := fun h => hd_ne (hInj_idxD d.1 hd1 d.2 hd2 h)
          refine Finset.mem_filter.mpr ⟨hMaps_DE d (List.mem_toFinset.mpr hd_dir), ?_⟩
          dsimp [φ]
          rw [hEdgeMult_formula huw, hVal_idx d.1 hd1, hVal_idx d.2 hd2,
            if_pos hd_dir, if_neg hd_not_rev]
        · intro he_bdry
          rcases Finset.mem_filter.mp he_bdry with ⟨he_edges, hlen1⟩
          obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he_edges).2.1
          rw [hEdgeMult_formula huw] at hlen1
          by_cases h1 : (valD u, valD w) ∈ annDirEdges D_rem <;>
            by_cases h2 : (valD w, valD u) ∈ annDirEdges D_rem
          · simp [h1, h2] at hlen1
          · refine ⟨(valD u, valD w), List.mem_toFinset.mpr ((hBdry_iff _).mpr ⟨h1, h2⟩), ?_⟩
            dsimp [φ]; rw [hIdx_val, hIdx_val]
          · refine ⟨(valD w, valD u), List.mem_toFinset.mpr ((hBdry_iff _).mpr ⟨h2, h1⟩), ?_⟩
            dsimp [φ]; rw [hIdx_val, hIdx_val, Finset.pair_comm]
          · simp [h1, h2] at hlen1
      have hInjBE : Set.InjOn φ (BE : Set (R3 × R3)) := by
        intro d₁ hd₁ d₂ hd₂ hEq
        have hb₁ := (hBdry_iff d₁).mp (List.mem_toFinset.mp hd₁)
        have hb₂ := (hBdry_iff d₂).mp (List.mem_toFinset.mp hd₂)
        rcases hDirEdge_V' d₁ hb₁.1 with ⟨h1a, h1b, h1ne⟩
        rcases hDirEdge_V' d₂ hb₂.1 with ⟨h2a, h2b, _⟩
        have ha_mem : idxD d₂.1 ∈ ({idxD d₁.1, idxD d₁.2} : Finset (Fin N)) := by
          dsimp [φ] at hEq
          rw [hEq]; exact Finset.mem_insert_self _ _
        have hb_mem : idxD d₂.2 ∈ ({idxD d₁.1, idxD d₁.2} : Finset (Fin N)) := by
          dsimp [φ] at hEq
          rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hne2 : idxD d₂.1 ≠ idxD d₂.2 := by
          intro hEq2
          have := hInj_idxD d₂.1 h2a d₂.2 h2b hEq2
          exact (hDirEdge_V' d₂ hb₂.1).2.2 this
        rcases Finset.mem_insert.mp ha_mem with ha1 | ha2
        · rcases Finset.mem_insert.mp hb_mem with hb1 | hb2
          · exact False.elim (hne2 (ha1.trans hb1.symm))
          · rw [Finset.mem_singleton] at hb2
            exact Prod.ext (hInj_idxD _ h2a _ h1a ha1).symm (hInj_idxD _ h2b _ h1b hb2).symm
        · rw [Finset.mem_singleton] at ha2
          rcases Finset.mem_insert.mp hb_mem with hb1 | hb2
          · exfalso
            have hd2_eq : d₂ = (d₁.2, d₁.1) :=
              Prod.ext (hInj_idxD _ h2a _ h1b ha2) (hInj_idxD _ h2b _ h1a hb1)
            rw [hd2_eq] at hb₂
            exact hb₁.2 hb₂.1
          · rw [Finset.mem_singleton] at hb2
            exact False.elim (hne2 (ha2.trans hb2.symm))
      have hCardSurfBdry : (surf2BdryEdges N tris).card = (annBdryEdges D_rem).length := by
        rw [← hImgBE, Finset.card_image_of_injOn hInjBE, hCardBE]
      have hFiberCard : ∀ e ∈ surf2Edges N tris,
          (DE.filter (fun d => φ d = e)).card =
            if e ∈ surf2BdryEdges N tris then 1 else 2 := by
        intro e he
        obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1
        have hxy_ne : (valD u, valD w) ≠ (valD w, valD u) := by
          intro hEq; exact huw (hInj_valD (Prod.mk.inj hEq).1)
        have hFibSet : ∀ d ∈ DE, φ d = ({u, w} : Finset (Fin N)) ↔
            d = (valD u, valD w) ∨ d = (valD w, valD u) := by
          intro d hd
          rcases hDirEdge_V' d (List.mem_toFinset.mp hd) with ⟨hd1, hd2, hd_ne⟩
          have hne_d : idxD d.1 ≠ idxD d.2 := fun h => hd_ne (hInj_idxD _ hd1 _ hd2 h)
          constructor
          · intro hEq
            have hm1 : idxD d.1 ∈ ({u, w} : Finset (Fin N)) := by
              rw [← hEq]; exact Finset.mem_insert_self _ _
            have hm2 : idxD d.2 ∈ ({u, w} : Finset (Fin N)) := by
              rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rcases Finset.mem_insert.mp hm1 with h1u | h1w
            · rcases Finset.mem_insert.mp hm2 with h2u | h2w
              · exact False.elim (hne_d (h1u.trans h2u.symm))
              · rw [Finset.mem_singleton] at h2w
                left
                exact Prod.ext (by rw [← hVal_idx d.1 hd1, h1u]) (by rw [← hVal_idx d.2 hd2, h2w])
            · rw [Finset.mem_singleton] at h1w
              rcases Finset.mem_insert.mp hm2 with h2u | h2w
              · right
                exact Prod.ext (by rw [← hVal_idx d.1 hd1, h1w]) (by rw [← hVal_idx d.2 hd2, h2u])
              · rw [Finset.mem_singleton] at h2w
                exact False.elim (hne_d (h1w.trans h2w.symm))
          · rintro (rfl | rfl)
            · dsimp [φ]; rw [hIdx_val, hIdx_val]
            · dsimp [φ]; rw [hIdx_val, hIdx_val, Finset.pair_comm]
        have hMult := hEdgeMult _ he
        rw [hEdgeMult_formula huw] at hMult
        by_cases h1 : (valD u, valD w) ∈ annDirEdges D_rem <;>
          by_cases h2 : (valD w, valD u) ∈ annDirEdges D_rem
        · have hNotBdry : ({u, w} : Finset (Fin N)) ∉ surf2BdryEdges N tris := by
            intro hb
            have h1len := (Finset.mem_filter.mp hb).2
            rw [hEdgeMult_formula huw] at h1len
            simp [h1, h2] at h1len
          rw [if_neg hNotBdry]
          have hEqPair : DE.filter (fun d => φ d = {u, w}) = {(valD u, valD w), (valD w, valD u)} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hd, hφ⟩; exact (hFibSet d hd).mp hφ
            · rintro (rfl | rfl)
              · exact ⟨List.mem_toFinset.mpr h1, (hFibSet _ (List.mem_toFinset.mpr h1)).mpr (Or.inl rfl)⟩
              · exact ⟨List.mem_toFinset.mpr h2, (hFibSet _ (List.mem_toFinset.mpr h2)).mpr (Or.inr rfl)⟩
          rw [hEqPair, Finset.card_pair hxy_ne]
        · have hIsBdry : ({u, w} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
            refine Finset.mem_filter.mpr ⟨he, ?_⟩
            rw [hEdgeMult_formula huw]; simp [h1, h2]
          rw [if_pos hIsBdry]
          have hEqSing : DE.filter (fun d => φ d = {u, w}) = {(valD u, valD w)} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hd, hφ⟩
              rcases (hFibSet d hd).mp hφ with rfl | rfl
              · rfl
              · exact False.elim (h2 (List.mem_toFinset.mp hd))
            · rintro rfl
              exact ⟨List.mem_toFinset.mpr h1, (hFibSet _ (List.mem_toFinset.mpr h1)).mpr (Or.inl rfl)⟩
          rw [hEqSing, Finset.card_singleton]
        · have hIsBdry : ({u, w} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
            refine Finset.mem_filter.mpr ⟨he, ?_⟩
            rw [hEdgeMult_formula huw]; simp [h1, h2]
          rw [if_pos hIsBdry]
          have hEqSing : DE.filter (fun d => φ d = {u, w}) = {(valD w, valD u)} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hd, hφ⟩
              rcases (hFibSet d hd).mp hφ with rfl | rfl
              · exact False.elim (h1 (List.mem_toFinset.mp hd))
              · rfl
            · rintro rfl
              exact ⟨List.mem_toFinset.mpr h2, (hFibSet _ (List.mem_toFinset.mpr h2)).mpr (Or.inr rfl)⟩
          rw [hEqSing, Finset.card_singleton]
        · simp [h1, h2] at hMult
      have hFibSum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := DE) (t := surf2Edges N tris) hMaps_DE
      have hSubBdry : surf2BdryEdges N tris ⊆ surf2Edges N tris := Finset.filter_subset _ _
      have hLeBdry : (surf2BdryEdges N tris).card ≤ (surf2Edges N tris).card :=
        Finset.card_le_card hSubBdry
      have hSumEval : ∑ e ∈ surf2Edges N tris, (DE.filter (fun d => φ d = e)).card =
          2 * ((surf2Edges N tris).card - (surf2BdryEdges N tris).card) +
            (surf2BdryEdges N tris).card := by
        rw [← Finset.sum_sdiff hSubBdry]
        have hS1 : ∑ e ∈ surf2Edges N tris \ surf2BdryEdges N tris,
            (DE.filter (fun d => φ d = e)).card =
            ∑ _ ∈ surf2Edges N tris \ surf2BdryEdges N tris, 2 := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rcases Finset.mem_sdiff.mp he with ⟨heE, heNB⟩
          rw [hFiberCard e heE, if_neg heNB]
        have hS2 : ∑ e ∈ surf2BdryEdges N tris, (DE.filter (fun d => φ d = e)).card =
            ∑ _ ∈ surf2BdryEdges N tris, 1 := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [hFiberCard e (hSubBdry he), if_pos he]
        rw [hS1, hS2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.card_sdiff_of_subset hSubBdry]
        omega
      rw [hCardDE, hSumEval, hCardSurfBdry] at hFibSum
      rw [hCardSurfBdry] at hLeBdry
      have h2E : 2 * (surf2Edges N tris).card = 3 * D_rem.length + (annBdryEdges D_rem).length := by
        omega
      have hVertCard : (surf2Verts N tris).card = N := by
        rw [hSurfVerts_univ, Finset.card_univ, Fintype.card_fin]
      have hTrisLen : tris.length = D_rem.length := List.length_map _
      unfold annNegTwoChi at hChi_le
      rw [hVertCard, hTrisLen]
      have hN_def : N = (annSurfVerts D_rem).length := rfl
      omega
    have hLinks : ∀ v ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v _
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let x : R3 := valD v
      have hx_V' : x ∈ V' := List.getElem_mem _
      have hLkEdges_eq : lkEdges =
          (annLinkArrows D_rem x).map (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N))) := by
        dsimp [lkEdges, tris]
        suffices hGen : ∀ K : List AnnTri3, (∀ t ∈ K, t ∈ D_rem) →
            (((K.map triSetOf).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) =
              (annLinkArrows K x).map (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N))) from
          hGen D_rem (fun _ h => h)
        intro K hSubK
        induction K with
        | nil => rfl
        | cons t ts ih =>
          have ht := hSubK t (List.mem_cons.mpr (Or.inl rfl))
          have hts : ∀ s ∈ ts, s ∈ D_rem := fun s hs => hSubK s (List.mem_cons_of_mem _ hs)
          rcases hTriDist t ht with ⟨h12, h23, h31⟩
          have ht1 : t.1 ∈ V' := (hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩
          have ht2 : t.2.1 ∈ V' := (hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩
          have ht3 : t.2.2 ∈ V' := (hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩
          have hi12 : idxD t.1 ≠ idxD t.2.1 := fun h => h12 (hInj_idxD _ ht1 _ ht2 h)
          have hi23 : idxD t.2.1 ≠ idxD t.2.2 := fun h => h23 (hInj_idxD _ ht2 _ ht3 h)
          have hi31 : idxD t.2.2 ≠ idxD t.1 := fun h => h31 (hInj_idxD _ ht3 _ ht1 h)
          simp only [List.map_cons, List.filter_cons, annLinkArrows, List.filterMap_cons]
          by_cases hx1 : x = t.1
          · have hv1 : v = idxD t.1 := by dsimp only [x] at hx1; rw [← hx1, hIdx_val]
            have hv_mem : v ∈ triSetOf t := by rw [hv1]; dsimp [triSetOf]; simp
            have hsd : triSetOf t \ {v} = {idxD t.2.1, idxD t.2.2} := by
              rw [hv1]; dsimp [triSetOf]
              ext u
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | h | h, hne⟩
                · exact False.elim (hne rfl)
                · exact Or.inl h
                · exact Or.inr h
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), hi12.symm⟩
                · exact ⟨Or.inr (Or.inr rfl), hi31⟩
            rw [decide_eq_true hv_mem, if_pos (@decide_eq_true _ (Classical.propDecidable _) hx1)]
            simp only [↓reduceIte, List.map_cons, hsd]
            congr 1; exact ih hts
          · by_cases hx2 : x = t.2.1
            · have hv2 : v = idxD t.2.1 := by dsimp only [x] at hx2; rw [← hx2, hIdx_val]
              have hv_mem : v ∈ triSetOf t := by rw [hv2]; dsimp [triSetOf]; simp
              have hsd : triSetOf t \ {v} = {idxD t.2.2, idxD t.1} := by
                rw [hv2]; dsimp [triSetOf]
                ext u
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨h | rfl | h, hne⟩
                  · exact Or.inr h
                  · exact False.elim (hne rfl)
                  · exact Or.inl h
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inr rfl), hi23.symm⟩
                  · exact ⟨Or.inl rfl, hi12⟩
              have hd1 : @decide (x = t.1) (Classical.propDecidable _) = false :=
                @decide_eq_false _ (Classical.propDecidable _) hx1
              have hd2 : @decide (x = t.2.1) (Classical.propDecidable _) = true :=
                @decide_eq_true _ (Classical.propDecidable _) hx2
              simp only [decide_eq_true hv_mem, hd1, hd2, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, hsd]
              congr 1; exact ih hts
            · by_cases hx3 : x = t.2.2
              · have hv3 : v = idxD t.2.2 := by dsimp only [x] at hx3; rw [← hx3, hIdx_val]
                have hv_mem : v ∈ triSetOf t := by rw [hv3]; dsimp [triSetOf]; simp
                have hsd : triSetOf t \ {v} = {idxD t.1, idxD t.2.1} := by
                  rw [hv3]; dsimp [triSetOf]
                  ext u
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨h | h | rfl, hne⟩
                    · exact Or.inl h
                    · exact Or.inr h
                    · exact False.elim (hne rfl)
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inl rfl, hi31.symm⟩
                    · exact ⟨Or.inr (Or.inl rfl), hi23⟩
                have hd1 : @decide (x = t.1) (Classical.propDecidable _) = false :=
                  @decide_eq_false _ (Classical.propDecidable _) hx1
                have hd2 : @decide (x = t.2.1) (Classical.propDecidable _) = false :=
                  @decide_eq_false _ (Classical.propDecidable _) hx2
                have hd3 : @decide (x = t.2.2) (Classical.propDecidable _) = true :=
                  @decide_eq_true _ (Classical.propDecidable _) hx3
                simp only [decide_eq_true hv_mem, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte,
                  List.map_cons, hsd]
                congr 1; exact ih hts
              · have hv_not : v ∉ triSetOf t := by
                  dsimp [triSetOf]
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  rintro (h | h | h)
                  · exact hx1 (by dsimp only [x]; rw [h, hVal_idx _ ht1])
                  · exact hx2 (by dsimp only [x]; rw [h, hVal_idx _ ht2])
                  · exact hx3 (by dsimp only [x]; rw [h, hVal_idx _ ht3])
                have hd1 : @decide (x = t.1) (Classical.propDecidable _) = false :=
                  @decide_eq_false _ (Classical.propDecidable _) hx1
                have hd2 : @decide (x = t.2.1) (Classical.propDecidable _) = false :=
                  @decide_eq_false _ (Classical.propDecidable _) hx2
                have hd3 : @decide (x = t.2.2) (Classical.propDecidable _) = false :=
                  @decide_eq_false _ (Classical.propDecidable _) hx3
                simp only [decide_eq_false hv_not, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte]
                exact ih hts
      have hArrow_V' : ∀ p ∈ annLinkArrows D_rem x, p.1 ∈ V' ∧ p.2 ∈ V' := by
        intro p hp
        unfold annLinkArrows at hp
        rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
        have ht1 : t.1 ∈ V' := (hMem_V' t.1).mpr ⟨t, ht, Or.inl rfl⟩
        have ht2 : t.2.1 ∈ V' := (hMem_V' t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩
        have ht3 : t.2.2 ∈ V' := (hMem_V' t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩
        split_ifs at hopt with c1 c2 c3
        · cases hopt; exact ⟨ht2, ht3⟩
        · cases hopt; exact ⟨ht3, ht1⟩
        · cases hopt; exact ⟨ht1, ht2⟩
      have hLkDeg_eq_mult : ∀ u : Fin N, u ≠ v →
          (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
        intro u huv
        dsimp [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr (fun f _ => ?_)
        dsimp only [Function.comp_apply]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hu, _⟩, hv⟩ z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hv
          · rw [Finset.mem_singleton.mp hz']; exact hu
        · intro hsub
          exact ⟨⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huv⟩,
            hsub (Finset.mem_insert_self v {u})⟩
      rcases hOri.2.2.2.2 x hx_V' with ⟨us', hNodup_us', hx_not_us', hCyc | hLin⟩
      · rcases hCyc with ⟨hlen3, hPerm⟩
        have hus'_V' : ∀ y ∈ us', y ∈ V' := by
          intro y hy
          rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
          have hMemArr : (us'[i]'hi, us'[(i + 1) % us'.length]'(Nat.mod_lt _ (by omega))) ∈
              annLinkArrows D_rem x := by
            apply hPerm.mem_iff.mpr
            rw [List.mem_map]
            exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
          exact (hArrow_V' _ hMemArr).1
        let us : List (Fin N) := us'.map idxD
        let M : ℕ := us.length
        have hM_eq : M = us'.length := List.length_map _
        have hM3 : 3 ≤ M := by omega
        have hus_map : us.map valD = us' := by
          dsimp [us]; rw [List.map_map]
          refine List.ext_getElem (by simp) (fun i hi1 _ => ?_)
          simp only [List.getElem_map, Function.comp_apply]
          exact hVal_idx _ (hus'_V' _ (List.getElem_mem _))
        have hNodup_us : us.Nodup := by
          apply List.Nodup.of_map valD; rwa [hus_map]
        have hv_not_us : v ∉ us := by
          intro hmem
          have : valD v ∈ us.map valD := List.mem_map.mpr ⟨v, hmem, rfl⟩
          rw [hus_map] at this
          exact hx_not_us' this
        let cycPairs : List (Finset (Fin N)) :=
          (List.finRange M).map fun i =>
            ({us[i.val]'i.isLt, us[(i.val + 1) % M]'(Nat.mod_lt _ (by omega))} : Finset (Fin N))
        have hPermLk : lkEdges.Perm cycPairs := by
          rw [hLkEdges_eq]
          have hMapEq : ((List.finRange us'.length).map fun i =>
              (us'[i.val]'i.isLt,
               us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (by omega)))).map
                (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N))) = cycPairs := by
            rw [List.map_map]
            refine List.ext_getElem (by simp [cycPairs, M, us]) (fun i hi1 hi2 => ?_)
            simp [cycPairs, M, us]
          rw [← hMapEq]
          exact hPerm.map _
        have hLkVerts_iff : ∀ u : Fin N, u ∈ lkVerts ↔ u ∈ us := by
          intro u
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs, hu_s⟩
            have hs' : s ∈ cycPairs := hPermLk.mem_iff.mp hs
            rcases List.mem_map.mp hs' with ⟨i, _, rfl⟩
            rcases Finset.mem_insert.mp hu_s with rfl | hu'
            · exact List.getElem_mem _
            · rw [Finset.mem_singleton.mp hu']; exact List.getElem_mem _
          · intro hu_us
            rcases List.mem_iff_getElem.mp hu_us with ⟨i, hi, rfl⟩
            have hs_cyc : ({us[i]'hi, us[(i + 1) % M]'(Nat.mod_lt _ (by omega))} :
                Finset (Fin N)) ∈ cycPairs := by
              dsimp [cycPairs]; rw [List.mem_map]
              exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
            exact ⟨_, hPermLk.mem_iff.mpr hs_cyc, Finset.mem_insert_self _ _⟩
        have hConnLk : IsSimpleGraphConn lkVerts lkEdges := by
          refine ⟨⟨us[0]'(by omega), (hLkVerts_iff _).mpr (List.getElem_mem _)⟩, ?_⟩
          have hSymm : ∀ {a b : Fin N},
              Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) a b →
              Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) b a := by
            intro a b hRel
            induction hRel with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hStep ih =>
              rcases hStep with ⟨s, hs, h1, h2⟩
              exact Relation.ReflTransGen.head ⟨s, hs, h2, h1⟩ ih
          have hFrom0 : ∀ (m : ℕ) (hm : m < M),
              Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s)
                (us[0]'(by omega)) (us[m]'hm) := by
            intro m
            induction m with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ d ih =>
              intro hd1
              have hd : d < M := by omega
              have hs_cyc : ({us[d]'hd, us[(d + 1) % M]'(Nat.mod_lt _ (by omega))} :
                  Finset (Fin N)) ∈ cycPairs := by
                dsimp [cycPairs]; rw [List.mem_map]
                exact ⟨⟨d, hd⟩, List.mem_finRange _, rfl⟩
              have hmod : (d + 1) % M = d + 1 := Nat.mod_eq_of_lt hd1
              refine Relation.ReflTransGen.tail (ih hd) ⟨_, hPermLk.mem_iff.mpr hs_cyc,
                Finset.mem_insert_self _ _, ?_⟩
              apply Finset.mem_insert_of_mem; rw [Finset.mem_singleton]
              congr 1; exact hmod.symm
          intro u₁ hu₁ u₂ hu₂
          rcases List.mem_iff_getElem.mp ((hLkVerts_iff u₁).mp hu₁) with ⟨i, hi, rfl⟩
          rcases List.mem_iff_getElem.mp ((hLkVerts_iff u₂).mp hu₂) with ⟨j, hj, rfl⟩
          exact Relation.ReflTransGen.trans (hSymm (hFrom0 i hi)) (hFrom0 j hj)
        have hDeg2 : ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
          intro u hu
          rcases List.mem_iff_getElem.mp ((hLkVerts_iff u).mp hu) with ⟨k, hk, rfl⟩
          rw [(hPermLk.filter _).length_eq]
          dsimp [cycPairs]
          rw [List.filter_map, List.length_map]
          let pred : Fin M → Bool := fun i =>
            decide (us[k]'hk ∈ ({us[i.val]'i.isLt,
              us[(i.val + 1) % M]'(Nat.mod_lt _ (by omega))} : Finset (Fin N)))
          have hNodupFilt : ((List.finRange M).filter pred).Nodup :=
            (List.nodup_finRange M).filter _
          change ((List.finRange M).filter pred).length = 2
          rw [← List.toFinset_card_of_nodup hNodupFilt]
          let k0 : Fin M := ⟨k, hk⟩
          let kp : Fin M := ⟨(k + M - 1) % M, Nat.mod_lt _ (by omega)⟩
          have hne_kp : k0 ≠ kp := by
            intro hEq
            have hval : k = (k + M - 1) % M := congrArg Fin.val hEq
            by_cases hk0_z : k = 0
            · subst hk0_z
              rw [zero_add, Nat.mod_eq_of_lt (show M - 1 < M by omega)] at hval
              omega
            · have h1 : k + M - 1 = (k - 1) + M := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show k - 1 < M by omega)] at hval
              omega
          have hEqFin : ((List.finRange M).filter pred).toFinset = ({k0, kp} : Finset (Fin M)) := by
            ext i
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred,
              decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
              List.Nodup.getElem_inj_iff hNodup_us, Fin.ext_iff, k0, kp]
            constructor
            · rintro (rfl | hmod)
              · exact Or.inl rfl
              · right
                by_cases hi1 : i.val + 1 < M
                · rw [Nat.mod_eq_of_lt hi1] at hmod
                  have h1 : k + M - 1 = i.val + M := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                · have hi_last : i.val + 1 = M := by have := i.isLt; omega
                  rw [hi_last, Nat.mod_self] at hmod
                  subst hmod
                  rw [zero_add, Nat.mod_eq_of_lt (show M - 1 < M by omega)]
                  omega
            · rintro (h1 | h2)
              · exact Or.inl h1.symm
              · right
                by_cases hk0_z : k = 0
                · subst hk0_z
                  rw [zero_add, Nat.mod_eq_of_lt (show M - 1 < M by omega)] at h2
                  rw [h2, show M - 1 + 1 = M by omega, Nat.mod_self]
                · have h1 : k + M - 1 = (k - 1) + M := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show k - 1 < M by omega)] at h2
                  rw [h2, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
          rw [hEqFin, Finset.card_pair hne_kp]
        have hNoBdry : ¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e := by
          rintro ⟨e, he_bdry, hv_e⟩
          rcases Finset.mem_filter.mp he_bdry with ⟨he_edges, hlen1⟩
          have hc2 := (Finset.mem_filter.mp he_edges).2.1
          have hsd1 : (e \ {v}).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_e), hc2,
              Finset.card_singleton]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsd1
          have hu_mem : u ∈ e \ {v} := by rw [hu_eq]; exact Finset.mem_singleton_self u
          rcases Finset.mem_sdiff.mp hu_mem with ⟨hu_e, hu_not_v⟩
          have huv : u ≠ v := Finset.notMem_singleton.mp hu_not_v
          have he_pair : e = {v, u} := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              by_cases hzv : z = v
              · exact Or.inl hzv
              · right
                have hz_sd : z ∈ e \ {v} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzv⟩
                rw [hu_eq] at hz_sd
                exact Finset.mem_singleton.mp hz_sd
            · rintro (rfl | rfl); exact hv_e; exact hu_e
          rw [he_pair, ← hLkDeg_eq_mult u huv] at hlen1
          have hpos : 0 < (lkEdges.filter (fun s => decide (u ∈ s))).length := by omega
          rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨s, hs_filt⟩
          have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            s, (List.mem_filter.mp hs_filt).1, of_decide_eq_true (List.mem_filter.mp hs_filt).2⟩
          have hlen2 := hDeg2 u hu_lk
          omega
        exact ⟨hConnLk, fun h => False.elim (hNoBdry h), fun _ => hDeg2⟩
      · rcases hLin with ⟨hlen2, hPerm⟩
        have hus'_V' : ∀ y ∈ us', y ∈ V' := by
          intro y hy
          rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
          by_cases hi_lt : i < us'.length - 1
          · have hMemArr : (us'[i]'hi, us'[i + 1]'(by omega)) ∈ annLinkArrows D_rem x := by
              apply hPerm.mem_iff.mpr; rw [List.mem_map]
              exact ⟨⟨i, hi_lt⟩, List.mem_finRange _, rfl⟩
            exact (hArrow_V' _ hMemArr).1
          · have hi_eq : i = us'.length - 1 := by omega
            have hMemArr : (us'[us'.length - 2]'(by omega), us'[us'.length - 2 + 1]'(by omega)) ∈
                annLinkArrows D_rem x := by
              apply hPerm.mem_iff.mpr; rw [List.mem_map]
              exact ⟨⟨us'.length - 2, by omega⟩, List.mem_finRange _, rfl⟩
            have idx_eq : us'.length - 2 + 1 = i := by omega
            have h2 := (hArrow_V' _ hMemArr).2
            simpa [idx_eq] using h2
        let us : List (Fin N) := us'.map idxD
        let M : ℕ := us.length
        have hM_eq : M = us'.length := List.length_map _
        have hM2 : 2 ≤ M := by omega
        have hus_map : us.map valD = us' := by
          dsimp [us]; rw [List.map_map]
          refine List.ext_getElem (by simp) (fun i hi1 _ => ?_)
          simp only [List.getElem_map, Function.comp_apply]
          exact hVal_idx _ (hus'_V' _ (List.getElem_mem _))
        have hNodup_us : us.Nodup := by
          apply List.Nodup.of_map valD; rwa [hus_map]
        have hv_not_us : v ∉ us := by
          intro hmem
          have : valD v ∈ us.map valD := List.mem_map.mpr ⟨v, hmem, rfl⟩
          rw [hus_map] at this
          exact hx_not_us' this
        let linPairs : List (Finset (Fin N)) :=
          (List.finRange (M - 1)).map fun i =>
            ({us[i.val]'(by omega), us[i.val + 1]'(by omega)} : Finset (Fin N))
        have hPermLk : lkEdges.Perm linPairs := by
          rw [hLkEdges_eq]
          have hMapEq : ((List.finRange (us'.length - 1)).map fun i =>
              (us'[i.val]'(by omega), us'[i.val + 1]'(by omega))).map
                (fun p => ({idxD p.1, idxD p.2} : Finset (Fin N))) = linPairs := by
            rw [List.map_map]
            refine List.ext_getElem (by simp [linPairs, M, us]) (fun i hi1 hi2 => ?_)
            simp [linPairs, M, us]
          rw [← hMapEq]
          exact hPerm.map _
        have hLkVerts_iff : ∀ u : Fin N, u ∈ lkVerts ↔ u ∈ us := by
          intro u
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs, hu_s⟩
            have hs' : s ∈ linPairs := hPermLk.mem_iff.mp hs
            rcases List.mem_map.mp hs' with ⟨i, _, rfl⟩
            rcases Finset.mem_insert.mp hu_s with rfl | hu'
            · exact List.getElem_mem _
            · rw [Finset.mem_singleton.mp hu']; exact List.getElem_mem _
          · intro hu_us
            rcases List.mem_iff_getElem.mp hu_us with ⟨i, hi, rfl⟩
            by_cases hi_lt : i < M - 1
            · have hs_lin : ({us[i]'(by omega), us[i + 1]'(by omega)} : Finset (Fin N)) ∈ linPairs := by
                dsimp [linPairs]; rw [List.mem_map]
                exact ⟨⟨i, hi_lt⟩, List.mem_finRange _, rfl⟩
              exact ⟨_, hPermLk.mem_iff.mpr hs_lin, Finset.mem_insert_self _ _⟩
            · have hi_eq : i = M - 1 := by omega
              have hs_lin : ({us[M - 2]'(by omega), us[M - 2 + 1]'(by omega)} :
                  Finset (Fin N)) ∈ linPairs := by
                dsimp [linPairs]; rw [List.mem_map]
                exact ⟨⟨M - 2, by omega⟩, List.mem_finRange _, rfl⟩
              refine ⟨_, hPermLk.mem_iff.mpr hs_lin, ?_⟩
              apply Finset.mem_insert_of_mem; rw [Finset.mem_singleton]
              congr 1; omega
        have hConnLk : IsSimpleGraphConn lkVerts lkEdges := by
          refine ⟨⟨us[0]'(by omega), (hLkVerts_iff _).mpr (List.getElem_mem _)⟩, ?_⟩
          have hSymm : ∀ {a b : Fin N},
              Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) a b →
              Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) b a := by
            intro a b hRel
            induction hRel with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hStep ih =>
              rcases hStep with ⟨s, hs, h1, h2⟩
              exact Relation.ReflTransGen.head ⟨s, hs, h2, h1⟩ ih
          have hFrom0 : ∀ (m : ℕ) (hm : m < M),
              Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s)
                (us[0]'(by omega)) (us[m]'hm) := by
            intro m
            induction m with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ d ih =>
              intro hd1
              have hd : d < M := by omega
              have hs_lin : ({us[d]'hd, us[d + 1]'hd1} : Finset (Fin N)) ∈ linPairs := by
                dsimp [linPairs]; rw [List.mem_map]
                exact ⟨⟨d, by omega⟩, List.mem_finRange _, rfl⟩
              exact Relation.ReflTransGen.tail (ih hd) ⟨_, hPermLk.mem_iff.mpr hs_lin,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          intro u₁ hu₁ u₂ hu₂
          rcases List.mem_iff_getElem.mp ((hLkVerts_iff u₁).mp hu₁) with ⟨i, hi, rfl⟩
          rcases List.mem_iff_getElem.mp ((hLkVerts_iff u₂).mp hu₂) with ⟨j, hj, rfl⟩
          exact Relation.ReflTransGen.trans (hSymm (hFrom0 i hi)) (hFrom0 j hj)
        have hDegFormula : ∀ (k : ℕ) (hk : k < M),
            (lkEdges.filter (fun s => decide (us[k]'hk ∈ s))).length =
              if k = 0 ∨ k = M - 1 then 1 else 2 := by
          intro k hk
          rw [(hPermLk.filter _).length_eq]
          dsimp [linPairs]
          rw [List.filter_map, List.length_map]
          let pred : Fin (M - 1) → Bool := fun i =>
            decide (us[k]'hk ∈ ({us[i.val]'(by omega), us[i.val + 1]'(by omega)} : Finset (Fin N)))
          have hNodupFilt : ((List.finRange (M - 1)).filter pred).Nodup :=
            (List.nodup_finRange (M - 1)).filter _
          change ((List.finRange (M - 1)).filter pred).length =
            if k = 0 ∨ k = M - 1 then 1 else 2
          rw [← List.toFinset_card_of_nodup hNodupFilt]
          by_cases hk0 : k = 0
          · rw [if_pos (Or.inl hk0)]
            have hEqFin : ((List.finRange (M - 1)).filter pred).toFinset =
                ({⟨0, by omega⟩} : Finset (Fin (M - 1))) := by
              ext i
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred,
                decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
                List.Nodup.getElem_inj_iff hNodup_us, Fin.ext_iff, hk0]
              omega
            rw [hEqFin, Finset.card_singleton]
          · by_cases hkL : k = M - 1
            · rw [if_pos (Or.inr hkL)]
              have hEqFin : ((List.finRange (M - 1)).filter pred).toFinset =
                  ({⟨M - 2, by omega⟩} : Finset (Fin (M - 1))) := by
                ext i
                simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred,
                  decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
                  List.Nodup.getElem_inj_iff hNodup_us, Fin.ext_iff, hkL]
                have := i.isLt
                omega
              rw [hEqFin, Finset.card_singleton]
            · rw [if_neg (by tauto)]
              let i1 : Fin (M - 1) := ⟨k, by omega⟩
              let i2 : Fin (M - 1) := ⟨k - 1, by omega⟩
              have hne_i : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
              have hEqFin : ((List.finRange (M - 1)).filter pred).toFinset =
                  ({i1, i2} : Finset (Fin (M - 1))) := by
                ext i
                simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred,
                  decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
                  List.Nodup.getElem_inj_iff hNodup_us, Fin.ext_iff, i1, i2]
                omega
              rw [hEqFin, Finset.card_pair hne_i]
        have hHasBdry : ∃ e ∈ surf2BdryEdges N tris, v ∈ e := by
          let u₀ : Fin N := us[0]'(by omega)
          have hu₀_ne_v : u₀ ≠ v := fun h => hv_not_us (h ▸ List.getElem_mem _)
          have hdeg1 : (lkEdges.filter (fun s => decide (u₀ ∈ s))).length = 1 := by
            dsimp [u₀]; rw [hDegFormula 0 (by omega), if_pos (Or.inl rfl)]
          have hmult1 : (tris.filter (fun f => decide (({v, u₀} : Finset (Fin N)) ⊆ f))).length = 1 := by
            rw [← hLkDeg_eq_mult u₀ hu₀_ne_v, hdeg1]
          rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega :
            0 < (tris.filter (fun f => decide (({v, u₀} : Finset (Fin N)) ⊆ f))).length)) with ⟨f, hf_filt⟩
          have he_edges : ({v, u₀} : Finset (Fin N)) ∈ surf2Edges N tris :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₀_ne_v.symm,
              f, (List.mem_filter.mp hf_filt).1, of_decide_eq_true (List.mem_filter.mp hf_filt).2⟩
          exact ⟨{v, u₀}, Finset.mem_filter.mpr ⟨he_edges, hmult1⟩, Finset.mem_insert_self _ _⟩
        refine ⟨hConnLk, fun _ => ⟨?_, ?_⟩, fun h => False.elim (h hHasBdry)⟩
        · let a₀ : Fin N := us[0]'(by omega)
          let a₁ : Fin N := us[M - 1]'(by omega)
          have ha_ne : a₀ ≠ a₁ := by
            intro hEq
            have := (List.Nodup.getElem_inj_iff hNodup_us).mp hEq
            omega
          have hSetDeg1 : lkVerts.filter (fun u =>
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = ({a₀, a₁} : Finset (Fin N)) := by
            ext u
            simp only [Finset.mem_filter, hLkVerts_iff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hu_us, hd1⟩
              rcases List.mem_iff_getElem.mp hu_us with ⟨k, hk, rfl⟩
              rw [hDegFormula k hk] at hd1
              split_ifs at hd1 with hk_end
              · rcases hk_end with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
              · omega
            · rintro (rfl | rfl)
              · exact ⟨List.getElem_mem _, by dsimp [a₀]; rw [hDegFormula 0 (by omega), if_pos (Or.inl rfl)]⟩
              · exact ⟨List.getElem_mem _,
                  by dsimp [a₁]; rw [hDegFormula (M - 1) (by omega), if_pos (Or.inr rfl)]⟩
          rw [hSetDeg1, Finset.card_pair ha_ne]
        · intro u hu
          rcases List.mem_iff_getElem.mp ((hLkVerts_iff u).mp hu) with ⟨k, hk, rfl⟩
          rw [hDegFormula k hk]
          split_ifs <;> simp
    have hSkelConn : IsSimpleGraphConn (surf2Verts N tris) tris := by
      refine ⟨⟨⟨0, hN_pos⟩, by rw [hSurfVerts_univ]; exact Finset.mem_univ _⟩, ?_⟩
      intro u _ w _
      have hRel := hConn (valD u) (List.getElem_mem _) (valD w) (List.getElem_mem _)
      have hLift : ∀ a b : R3,
          Relation.ReflTransGen
            (fun p q => (p, q) ∈ annDirEdges D_rem ∨ (q, p) ∈ annDirEdges D_rem) a b →
          Relation.ReflTransGen (fun i j => ∃ c ∈ tris, i ∈ c ∧ j ∈ c) (idxD a) (idxD b) := by
        intro a b hR
        induction hR with
        | refl => exact Relation.ReflTransGen.refl
        | @tail mid endv _ hStep ih =>
          have hStepTri : ∃ t ∈ D_rem,
              (mid = t.1 ∨ mid = t.2.1 ∨ mid = t.2.2) ∧
              (endv = t.1 ∨ endv = t.2.1 ∨ endv = t.2.2) := by
            rcases hStep with hd | hd <;>
            · unfold annDirEdges at hd
              rcases List.mem_flatMap.mp hd with ⟨t, ht, hd_t⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd_t
              refine ⟨t, ht, ?_⟩
              rcases hd_t with h | h | h <;>
                rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> simp [h1, h2]
          obtain ⟨t, ht, hm_t, he_t⟩ := hStepTri
          refine Relation.ReflTransGen.tail ih ⟨triSetOf t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_, ?_⟩
          · dsimp [triSetOf]; rcases hm_t with rfl | rfl | rfl <;> simp
          · dsimp [triSetOf]; rcases he_t with rfl | rfl | rfl <;> simp
      have hOut := hLift (valD u) (valD w) hRel
      rwa [hIdx_val u, hIdx_val w] at hOut
    exact ⟨N, valD, tris, cyc, hTris_ne, hTris_nodup, hCard3, hEdgeMult, hLinks, hSkelConn,
      hBdryNe, hBdryConn, hChi_ge1, hWalk, hP_eq, hTri_sub⟩
  obtain ⟨N, valD, tris, cyc, hTris_ne, hTris_nodup, hCard3, hEdgeMult, hLinks, hSkelConn,
    hBdryNe, hBdryConn, hChi_ge1, hWalk, hP_eq, hTri_sub⟩ := hStep1
  have hChi_le1 :
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1 := by
    have hNodup := hTris_nodup
    have hLkConn : ∀ v ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges := fun v hv => (hLinks v hv).1
    clear hDiskParam D_rem P hNe hOri hConn hLen_P hNodup_P hBdry_D hChi_le valD cyc
      hTris_ne hTris_nodup hLinks hBdryConn hChi_ge1 hWalk hP_eq hTri_sub
    let V : Finset (Fin N) := surf2Verts N tris
    let E : Finset (Finset (Fin N)) := surf2Edges N tris
    change (V.card : ℤ) - (E.card : ℤ) + (tris.length : ℤ) ≤ 1
    classical
    let F : Finset (Finset (Fin N)) := tris.toFinset
    let GraphConn : Finset (Finset (Fin N)) → Fin N → Fin N → Prop :=
      fun E' u v => Relation.ReflTransGen (fun a b => ({a, b} : Finset (Fin N)) ∈ E' ∧ a ≠ b) u v
    have hF_card_eq : F.card = tris.length := List.toFinset_card_of_nodup hNodup
    have hV_ne : V.Nonempty := hSkelConn.1
    have hE_sub : ∀ e ∈ E, e.card = 2 ∧ e ⊆ V := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hc2, f, hf_tris, hef⟩
      refine ⟨hc2, fun x hx => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf_tris, hef hx⟩
    have hF_card : ∀ f ∈ F, f.card = 3 ∧ ∀ u ∈ f, ∀ v ∈ f, u ≠ v → ({u, v} : Finset (Fin N)) ∈ E := by
      intro f hf
      have hf_tris : f ∈ tris := List.mem_toFinset.mp hf
      refine ⟨hCard3 f hf_tris, fun u hu v hv huv => ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, f, hf_tris, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hu
      · rw [Finset.mem_singleton.mp hz']; exact hv
    have hConn_E : ∀ u ∈ V, ∀ v ∈ V, GraphConn E u v := by
      intro u hu v hv
      have hRel := hSkelConn.2 u hu v hv
      clear hu hv
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail mid endv _ hStep ih =>
        obtain ⟨c, hc_tris, hmid_c, hend_c⟩ := hStep
        by_cases hEq : mid = endv
        · subst hEq; exact ih
        · have he_E : ({mid, endv} : Finset (Fin N)) ∈ E :=
            (hF_card c (List.mem_toFinset.mpr hc_tris)).2 mid hmid_c endv hend_c hEq
          exact Relation.ReflTransGen.tail ih ⟨he_E, hEq⟩
    have hFilterCard : ∀ e : Finset (Fin N),
        (F.filter (fun f => e ⊆ f)).card = (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hSubNodup : (tris.filter (fun f => decide (e ⊆ f))).Nodup := hNodup.filter _
      have hEqFin : (tris.filter (fun f => decide (e ⊆ f))).toFinset = F.filter (fun f => e ⊆ f) := by
        ext f
        simp [F]
      rw [← hEqFin, List.toFinset_card_of_nodup hSubNodup]
    have hRelBdry : ∀ F' ⊆ F, F'.Nonempty →
        ∃ f_s ∈ F', ∃ e_s ∈ E, e_s ⊆ f_s ∧ ∀ f ∈ F', e_s ⊆ f → f = f_s := by
      intro F' hF'Sub hF'Ne
      by_contra hNot
      have hNoUnique : ∀ f₁ ∈ F', ∀ e ∈ E, e ⊆ f₁ → ∃ f₂ ∈ F', e ⊆ f₂ ∧ f₂ ≠ f₁ := by
        intro f₁ hf₁ e heE hef₁
        by_contra hNone
        apply hNot
        refine ⟨f₁, hf₁, e, heE, hef₁, fun f₂ hf₂ hef₂ => ?_⟩
        by_contra hne
        exact hNone ⟨f₂, hf₂, hef₂, hne⟩
      have hSat2 : ∀ e ∈ E, ∀ f₁ ∈ F', e ⊆ f₁ → ∀ f ∈ F, e ⊆ f → f ∈ F' := by
        intro e heE f₁ hf₁ hef₁ f hfF hef
        obtain ⟨f₂, hf₂, hef₂, hne⟩ := hNoUnique f₁ hf₁ e heE hef₁
        have hPairSub : ({f₁, f₂} : Finset (Finset (Fin N))) ⊆ F.filter (fun g => e ⊆ g) := by
          intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact Finset.mem_filter.mpr ⟨hF'Sub hf₁, hef₁⟩
          · rw [Finset.mem_singleton.mp hg']
            exact Finset.mem_filter.mpr ⟨hF'Sub hf₂, hef₂⟩
        have hPairCard : ({f₁, f₂} : Finset (Finset (Fin N))).card = 2 :=
          Finset.card_pair hne.symm
        have hMultLe : (F.filter (fun g => e ⊆ g)).card ≤ 2 := by
          rw [hFilterCard e]
          rcases hEdgeMult e heE with h1 | h2 <;> omega
        have hEqSet : ({f₁, f₂} : Finset (Finset (Fin N))) = F.filter (fun g => e ⊆ g) :=
          Finset.eq_of_subset_of_card_le hPairSub (by omega)
        have hfMem : f ∈ ({f₁, f₂} : Finset (Finset (Fin N))) := by
          rw [hEqSet]
          exact Finset.mem_filter.mpr ⟨hfF, hef⟩
        rcases Finset.mem_insert.mp hfMem with rfl | hf'
        · exact hf₁
        · rw [Finset.mem_singleton.mp hf']
          exact hf₂
      have hStarSat : ∀ v ∈ V, ∀ f₀ ∈ F', v ∈ f₀ → ∀ f₁ ∈ F, v ∈ f₁ → f₁ ∈ F' := by
        intro v hv f₀ hf₀F' hvf₀ f₁ hf₁F hvf₁
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        have hf₀F : f₀ ∈ F := hF'Sub hf₀F'
        have hf₀_tris : f₀ ∈ tris := List.mem_toFinset.mp hf₀F
        have hf₁_tris : f₁ ∈ tris := List.mem_toFinset.mp hf₁F
        have hu₀_ex : (f₀ \ {v}).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvf₀),
            hCard3 f₀ hf₀_tris, Finset.card_singleton]
          omega
        have hu₁_ex : (f₁ \ {v}).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvf₁),
            hCard3 f₁ hf₁_tris, Finset.card_singleton]
          omega
        obtain ⟨u₀, hu₀_sd⟩ := hu₀_ex
        obtain ⟨u₁, hu₁_sd⟩ := hu₁_ex
        have hu₀_lk : u₀ ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀ \ {v}, ?_, hu₀_sd⟩
          exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_tris, decide_eq_true hvf₀⟩, rfl⟩
        have hu₁_lk : u₁ ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, f₁ \ {v}, ?_, hu₁_sd⟩
          exact List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁_tris, decide_eq_true hvf₁⟩, rfl⟩
        have hRelLk := (hLkConn v hv).2 u₀ hu₀_lk u₁ hu₁_lk
        have hPropLk : ∀ a b : Fin N,
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
            (a ≠ v ∧ ∃ f ∈ F', ({v, a} : Finset (Fin N)) ⊆ f) →
            (b ≠ v ∧ ∃ f ∈ F', ({v, b} : Finset (Fin N)) ⊆ f) := by
          intro a b hRel
          induction hRel with
          | refl => exact id
          | @tail mid endv _ hStep ih =>
            intro ha
            obtain ⟨hmid_ne, f_a, hf_a_F', hva_sub⟩ := ih ha
            obtain ⟨s, hs_lk, hmid_s, hend_s⟩ := hStep
            rcases List.mem_map.mp hs_lk with ⟨f_s, hf_s_filt, rfl⟩
            have hf_s_tris : f_s ∈ tris := (List.mem_filter.mp hf_s_filt).1
            have hvf_s : v ∈ f_s := of_decide_eq_true (List.mem_filter.mp hf_s_filt).2
            have hf_s_F : f_s ∈ F := List.mem_toFinset.mpr hf_s_tris
            have hmid_fs : mid ∈ f_s := (Finset.mem_sdiff.mp hmid_s).1
            have hend_fs : endv ∈ f_s := (Finset.mem_sdiff.mp hend_s).1
            have hend_ne : endv ≠ v := by
              intro hEq; exact (Finset.mem_sdiff.mp hend_s).2 (Finset.mem_singleton.mpr hEq)
            have hva_E : ({v, mid} : Finset (Fin N)) ∈ E :=
              (hF_card f_s hf_s_F).2 v hvf_s mid hmid_fs hmid_ne.symm
            have hva_fs : ({v, mid} : Finset (Fin N)) ⊆ f_s := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvf_s
              · rw [Finset.mem_singleton.mp hz']; exact hmid_fs
            have hf_s_F' : f_s ∈ F' := hSat2 _ hva_E f_a hf_a_F' hva_sub f_s hf_s_F hva_fs
            refine ⟨hend_ne, f_s, hf_s_F', ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvf_s
            · rw [Finset.mem_singleton.mp hz']; exact hend_fs
        have hu₀_init : u₀ ≠ v ∧ ∃ f ∈ F', ({v, u₀} : Finset (Fin N)) ⊆ f := by
          refine ⟨fun hEq => (Finset.mem_sdiff.mp hu₀_sd).2 (Finset.mem_singleton.mpr hEq),
            f₀, hf₀F', ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf₀
          · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hu₀_sd).1
        obtain ⟨hu₁_ne, f_end, hf_end_F', hvu₁_end⟩ := hPropLk u₀ u₁ hRelLk hu₀_init
        have hu₁_f₁ : u₁ ∈ f₁ := (Finset.mem_sdiff.mp hu₁_sd).1
        have hvu₁_E : ({v, u₁} : Finset (Fin N)) ∈ E :=
          (hF_card f₁ hf₁F).2 v hvf₁ u₁ hu₁_f₁ hu₁_ne.symm
        have hvu₁_f₁ : ({v, u₁} : Finset (Fin N)) ⊆ f₁ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf₁
          · rw [Finset.mem_singleton.mp hz']; exact hu₁_f₁
        exact hSat2 _ hvu₁_E f_end hf_end_F' hvu₁_end f₁ hf₁F hvu₁_f₁
      obtain ⟨f_init, hf_init⟩ := hF'Ne
      have hf_init_ne : f_init.Nonempty := by
        apply Finset.card_pos.mp
        rw [(hF_card f_init (hF'Sub hf_init)).1]
        omega
      obtain ⟨v₀, hv₀_f⟩ := hf_init_ne
      have hv₀_V : v₀ ∈ V :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f_init, List.mem_toFinset.mp (hF'Sub hf_init), hv₀_f⟩
      have hVertProp : ∀ a b : Fin N,
          Relation.ReflTransGen (fun x y => ∃ c ∈ tris, x ∈ c ∧ y ∈ c) a b →
          (∃ f ∈ F', a ∈ f) → (∃ f ∈ F', b ∈ f) := by
        intro a b hRel
        induction hRel with
        | refl => exact id
        | @tail mid endv _ hStep ih =>
          intro ha
          obtain ⟨f_a, hf_a_F', hmid_fa⟩ := ih ha
          obtain ⟨c, hc_tris, hmid_c, hend_c⟩ := hStep
          have hmid_V : mid ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ mid, c, hc_tris, hmid_c⟩
          have hc_F' : c ∈ F' :=
            hStarSat mid hmid_V f_a hf_a_F' hmid_fa c (List.mem_toFinset.mpr hc_tris) hmid_c
          exact ⟨c, hc_F', hend_c⟩
      have hF_sub_F' : F ⊆ F' := by
        intro f hfF
        have hf_ne : f.Nonempty := by
          apply Finset.card_pos.mp
          rw [(hF_card f hfF).1]
          omega
        obtain ⟨w, hw_f⟩ := hf_ne
        have hw_V : w ∈ V :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, f, List.mem_toFinset.mp hfF, hw_f⟩
        obtain ⟨f_w, hf_w_F', hw_fw⟩ :=
          hVertProp v₀ w (hSkelConn.2 v₀ hv₀_V w hw_V) ⟨f_init, hf_init, hv₀_f⟩
        exact hStarSat w hw_V f_w hf_w_F' hw_fw f hfF hw_f
      obtain ⟨e_b, he_b_bdry⟩ := hBdryNe
      have he_b_E : e_b ∈ E := (Finset.mem_filter.mp he_b_bdry).1
      have hCard_eb : (F.filter (fun g => e_b ⊆ g)).card = 1 := by
        rw [hFilterCard e_b]
        exact (Finset.mem_filter.mp he_b_bdry).2
      obtain ⟨f_b, hf_b_eq⟩ := Finset.card_eq_one.mp hCard_eb
      have hf_b_mem : f_b ∈ F.filter (fun g => e_b ⊆ g) := by
        rw [hf_b_eq]; exact Finset.mem_singleton_self f_b
      rcases Finset.mem_filter.mp hf_b_mem with ⟨hf_b_F, heb_fb⟩
      obtain ⟨f₂, hf₂_F', heb_f₂, hne₂⟩ :=
        hNoUnique f_b (hF_sub_F' hf_b_F) e_b he_b_E heb_fb
      have hf₂_mem : f₂ ∈ F.filter (fun g => e_b ⊆ g) :=
        Finset.mem_filter.mpr ⟨hF'Sub hf₂_F', heb_f₂⟩
      rw [hf_b_eq] at hf₂_mem
      exact hne₂ (Finset.mem_singleton.mp hf₂_mem)
    have hPeel : ∀ k : ℕ, ∀ (F' E' : Finset (Finset (Fin N))),
        F'.card = k →
        F' ⊆ F →
        E' ⊆ E →
        (∀ f ∈ F', ∀ e ∈ E, e ⊆ f → e ∈ E') →
        (∀ u ∈ V, ∀ v ∈ V, GraphConn E' u v) →
        (E'.card : ℤ) - (F'.card : ℤ) = (E.card : ℤ) - (F.card : ℤ) →
        ∃ E_tree ⊆ E,
          (∀ u ∈ V, ∀ v ∈ V, GraphConn E_tree u v) ∧
          (E_tree.card : ℤ) = (E.card : ℤ) - (F.card : ℤ) := by
      intro k
      induction k with
      | zero =>
        intro F' E' hk0 _ hE'Sub _ hConn' hDiff
        have hF'Empty : F' = ∅ := Finset.card_eq_zero.mp hk0
        rw [hF'Empty, Finset.card_empty] at hDiff
        exact ⟨E', hE'Sub, hConn', by omega⟩
      | succ k ih =>
        intro F' E' hk hF'Sub hE'Sub hKeep hConn' hDiff
        have hF'Ne : F'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨f_s, hf_s, e_s, he_s_E, he_s_sub, hUnique⟩ := hRelBdry F' hF'Sub hF'Ne
        have he_s_E' : e_s ∈ E' := hKeep f_s hf_s e_s he_s_E he_s_sub
        let F'' := F'.erase f_s
        let E'' := E'.erase e_s
        have hCardF'' : F''.card = k := by
          dsimp only [F'']
          rw [Finset.card_erase_of_mem hf_s, hk]
          rfl
        have hCardDiff : (E''.card : ℤ) - (F''.card : ℤ) = (E.card : ℤ) - (F.card : ℤ) := by
          have h1 : E''.card = E'.card - 1 := Finset.card_erase_of_mem he_s_E'
          have hE'pos : 1 ≤ E'.card := Finset.one_le_card.mpr ⟨e_s, he_s_E'⟩
          rw [h1, hCardF'']
          omega
        have hKeep'' : ∀ f ∈ F'', ∀ e ∈ E, e ⊆ f → e ∈ E'' := by
          intro f hf e heE hef
          rcases Finset.mem_erase.mp hf with ⟨hf_ne, hfF'⟩
          refine Finset.mem_erase.mpr ⟨?_, hKeep f hfF' e heE hef⟩
          intro he_eq
          rw [he_eq] at hef
          exact hf_ne (hUnique f hfF' hef)
        have hDetour : ∀ a b : Fin N, ({a, b} : Finset (Fin N)) ∈ E' → a ≠ b →
            GraphConn E'' a b := by
          intro a b hab hab_ne
          by_cases hEq_es : ({a, b} : Finset (Fin N)) = e_s
          · have hCard_fs : f_s.card = 3 := (hF_card f_s (hF'Sub hf_s)).1
            have hCard_sdiff : (f_s \ e_s).card = 1 := by
              rw [Finset.card_sdiff_of_subset he_s_sub, hCard_fs, (hE_sub e_s he_s_E).1]
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hCard_sdiff
            have hc_mem : c ∈ f_s \ e_s := by rw [hc_eq]; exact Finset.mem_singleton_self c
            rcases Finset.mem_sdiff.mp hc_mem with ⟨hc_fs, hc_not_es⟩
            have ha_es : a ∈ e_s := by rw [← hEq_es]; exact Finset.mem_insert_self a {b}
            have hb_es : b ∈ e_s := by
              rw [← hEq_es]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            have ha_fs : a ∈ f_s := he_s_sub ha_es
            have hb_fs : b ∈ f_s := he_s_sub hb_es
            have hac_ne : a ≠ c := fun h => hc_not_es (h ▸ ha_es)
            have hcb_ne : c ≠ b := fun h => hc_not_es (h.symm ▸ hb_es)
            have hac_E : ({a, c} : Finset (Fin N)) ∈ E :=
              (hF_card f_s (hF'Sub hf_s)).2 a ha_fs c hc_fs hac_ne
            have hcb_E : ({c, b} : Finset (Fin N)) ∈ E :=
              (hF_card f_s (hF'Sub hf_s)).2 c hc_fs b hb_fs hcb_ne
            have hac_sub : ({a, c} : Finset (Fin N)) ⊆ f_s := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact ha_fs
              · rw [Finset.mem_singleton.mp hx']; exact hc_fs
            have hcb_sub : ({c, b} : Finset (Fin N)) ⊆ f_s := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hc_fs
              · rw [Finset.mem_singleton.mp hx']; exact hb_fs
            have hac_ne_es : ({a, c} : Finset (Fin N)) ≠ e_s := by
              intro hEq
              apply hc_not_es
              rw [← hEq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
            have hcb_ne_es : ({c, b} : Finset (Fin N)) ≠ e_s := by
              intro hEq
              apply hc_not_es
              rw [← hEq]
              exact Finset.mem_insert_self c {b}
            have hac_E'' : ({a, c} : Finset (Fin N)) ∈ E'' :=
              Finset.mem_erase.mpr ⟨hac_ne_es, hKeep f_s hf_s _ hac_E hac_sub⟩
            have hcb_E'' : ({c, b} : Finset (Fin N)) ∈ E'' :=
              Finset.mem_erase.mpr ⟨hcb_ne_es, hKeep f_s hf_s _ hcb_E hcb_sub⟩
            exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨hac_E'', hac_ne⟩) ⟨hcb_E'', hcb_ne⟩
          · exact Relation.ReflTransGen.single ⟨Finset.mem_erase.mpr ⟨hEq_es, hab⟩, hab_ne⟩
        have hConn'' : ∀ u ∈ V, ∀ v ∈ V, GraphConn E'' u v := by
          intro u hu v hv
          have hRel := hConn' u hu v hv
          clear hu hv
          induction hRel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hStep ih_r =>
            exact Relation.ReflTransGen.trans ih_r (hDetour _ _ hStep.1 hStep.2)
        exact ih F'' E'' hCardF''
          (Finset.Subset.trans (Finset.erase_subset f_s F') hF'Sub)
          (Finset.Subset.trans (Finset.erase_subset e_s E') hE'Sub)
          hKeep'' hConn'' hCardDiff
    obtain ⟨E_tree, hSub_tree, hConn_tree, hCard_tree⟩ :=
      hPeel F.card F E rfl Finset.Subset.rfl Finset.Subset.rfl
        (fun _ _ _ he _ => he) hConn_E rfl
    obtain ⟨v₀, hv₀⟩ := hV_ne
    have hGrow : ∀ k : ℕ, k ≤ V.card - 1 →
        ∃ (S : Finset (Fin N)) (E_S : Finset (Finset (Fin N))),
          v₀ ∈ S ∧ S ⊆ V ∧ E_S ⊆ E_tree ∧ (∀ e ∈ E_S, e ⊆ S) ∧ S.card = k + 1 ∧ E_S.card = k := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨{v₀}, ∅, Finset.mem_singleton_self v₀, Finset.singleton_subset_iff.mpr hv₀,
          Finset.empty_subset E_tree, fun _ h => False.elim (Finset.notMem_empty _ h),
          Finset.card_singleton v₀, Finset.card_empty⟩
      | succ k ih =>
        intro hk
        obtain ⟨S, E_S, hv₀S, hSV, hEE, hES_sub, hScard, hEcard⟩ := ih (by omega)
        have hStrict : ¬ (V ⊆ S) := by
          intro hVS
          have hEq : S = V := Finset.Subset.antisymm hSV hVS
          rw [hEq] at hScard
          omega
        obtain ⟨w, hwV, hwNotS⟩ := Finset.not_subset.mp hStrict
        have hPath : GraphConn E_tree v₀ w := hConn_tree v₀ hv₀ w hwV
        have hCross : ∀ u z : Fin N, GraphConn E_tree u z → u ∈ S → z ∉ S →
            ∃ a ∈ S, ∃ b ∈ V, b ∉ S ∧ ({a, b} : Finset (Fin N)) ∈ E_tree := by
          intro u z hRel
          induction hRel with
          | refl => intro hu hz; exact False.elim (hz hu)
          | @tail mid endv _ hStep ih_p =>
            intro hu hz
            by_cases hyS : mid ∈ S
            · have hbV : endv ∈ V :=
                (hE_sub _ (hSub_tree hStep.1)).2
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self endv))
              exact ⟨mid, hyS, endv, hbV, hz, hStep.1⟩
            · exact ih_p hu hyS
        obtain ⟨a, haS, b, hbV, hbNotS, habE⟩ := hCross v₀ w hPath hv₀S hwNotS
        have habNotES : ({a, b} : Finset (Fin N)) ∉ E_S := by
          intro hMem
          exact hbNotS (hES_sub _ hMem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        refine ⟨insert b S, insert ({a, b} : Finset (Fin N)) E_S,
          Finset.mem_insert_of_mem hv₀S,
          Finset.insert_subset hbV hSV,
          Finset.insert_subset habE hEE, ?_,
          by rw [Finset.card_insert_of_notMem hbNotS, hScard],
          by rw [Finset.card_insert_of_notMem habNotES, hEcard]⟩
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he_old
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_insert_of_mem haS
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_insert_self b S
        · exact Finset.Subset.trans (hES_sub e he_old) (Finset.subset_insert b S)
    obtain ⟨S, E_S, _, _, hEE, _, _, hEcard⟩ := hGrow (V.card - 1) le_rfl
    have hVpos : 1 ≤ V.card := Finset.one_le_card.mpr ⟨v₀, hv₀⟩
    have hE_le : E_S.card ≤ E_tree.card := Finset.card_le_card hEE
    omega
  have hChi_eq1 :
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 1 :=
    le_antisymm hChi_le1 hChi_ge1
  have hDisk : IsCombDisk2 N tris :=
    ⟨hTris_ne, hTris_nodup, hCard3, hEdgeMult, hLinks, hSkelConn, hBdryNe, hBdryConn, hChi_eq1⟩
  have hStep3 : IsNullhomotopicLoopIn (annSurfCarrier D_rem) (compPolyLoop (cyc.map valD)) := by
    let X : Set R3 := annSurfCarrier D_rem
    have hTri_X : ∀ f ∈ tris, convexHull ℝ (valD '' (f : Set (Fin N))) ⊆ X := hTri_sub
    change IsNullhomotopicLoopIn X (compPolyLoop (cyc.map valD))
    clear P hNe hOri hConn hLen_P hNodup_P hBdry_D hChi_le
      hTris_ne hTris_nodup hCard3 hEdgeMult hLinks hSkelConn hBdryNe hBdryConn
      hChi_ge1 hChi_le1 hChi_eq1 hP_eq hTri_sub
    let P : List R3 := cyc.map valD
    let M : ℕ := cyc.length
    have hM3 : 3 ≤ M := hWalk.1
    have hM_ne : cyc.length ≠ 0 := by omega
    have hMP : P.length = M := List.length_map _
    have hP_ne : P.length ≠ 0 := by omega
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    let geom : (Fin N → ℝ) → R3 := fun w => ∑ j : Fin N, w j • valD j
    have hCont_geom : Continuous geom :=
      continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
    have hGeom_X : ∀ w ∈ surf2Carrier N tris, geom w ∈ X := by
      rintro w ⟨f, hf_tris, hw_nonneg, hw_sum1, hw_supp⟩
      have hSum_f : ∑ j ∈ f, w j = 1 := by
        rw [← hw_sum1]
        exact Finset.sum_subset (Finset.subset_univ f) (fun j _ hj => hw_supp j hj)
      have hGeom_f : geom w = ∑ j ∈ f, w j • valD j :=
        (Finset.sum_subset (Finset.subset_univ f)
          (fun j _ hj => by rw [hw_supp j hj, zero_smul])).symm
      rw [hGeom_f]
      exact hTri_X f hf_tris ((convex_convexHull ℝ (valD '' (f : Set (Fin N)))).sum_mem
        (fun j _ => hw_nonneg j) hSum_f
        (fun j hj => subset_convexHull ℝ _ ⟨j, hj, rfl⟩))
    have hPos_cyc : ∀ k : Fin cyc.length, valD (cyc[k.val]'k.isLt) = P[k.val]'(by omega) := by
      intro k
      simp [P]
    have hGeom_loop : ∀ τ ∈ Set.Icc (0 : ℝ) 1, geom (polyCycleLoop cyc τ) = compPolyLoop P τ := by
      intro τ hτ
      rcases lt_or_eq_of_le hτ.2 with hτ_lt | rfl
      · have hfl_τ : Int.floor τ = 0 :=
          Int.floor_eq_iff.mpr ⟨by simpa using hτ.1, by simpa using hτ_lt⟩
        have hdiv : ((P.length : ℝ) * τ) / (P.length : ℝ) = τ :=
          mul_div_cancel_left₀ τ (ne_of_gt (by rw [hMP]; exact hM_rpos))
        let s : ℝ := (M : ℝ) * τ
        have hs_nonneg : 0 ≤ s := mul_nonneg (Nat.cast_nonneg M) hτ.1
        have hs_lt : s < (M : ℝ) := by
          dsimp [s]
          calc (M : ℝ) * τ < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hτ_lt hM_rpos
            _ = (M : ℝ) := mul_one _
        have hfl_s_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_nonneg
        have hfl_s_lt : Int.floor s < (M : ℤ) := by
          rw [Int.floor_lt]
          exact_mod_cast hs_lt
        have hk_lt : (Int.floor s).toNat < M := by omega
        have hmin_eq : min (M - 1) (Int.floor s).toNat = (Int.floor s).toNat :=
          min_eq_right (by omega)
        have hPoly : polyCycleLoop cyc τ = fun j : Fin N =>
            (if j = cyc[(Int.floor s).toNat]'hk_lt then 1 - (s - ((Int.floor s).toNat : ℝ)) else 0) +
            (if j = cyc[((Int.floor s).toNat + 1) % M]'(Nat.mod_lt _ (by omega))
             then s - ((Int.floor s).toNat : ℝ) else 0) := by
          ext j
          simp only [polyCycleLoop, hM_ne, ↓reduceDIte, hfl_τ, Int.cast_zero, sub_zero]
          dsimp only [M, s] at hmin_eq ⊢
          simp only [hmin_eq]
        dsimp only [geom]
        rw [hPoly]
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [hPos_cyc ⟨(Int.floor s).toNat, hk_lt⟩,
          hPos_cyc ⟨((Int.floor s).toNat + 1) % M, Nat.mod_lt _ (by omega)⟩]
        unfold compPolyLoop plCurve
        simp only [hP_ne, ↓reduceDIte, hdiv, hfl_τ, Int.cast_zero, mul_zero, sub_zero]
        dsimp only [s] at hk_lt ⊢
        simp only [hMP, Nat.mod_eq_of_lt hk_lt]
      · have hfl_1 : Int.floor (1 : ℝ) = 1 := Int.floor_one
        have hPoly1 : polyCycleLoop cyc 1 = fun j : Fin N =>
            (if j = cyc[0]'(by omega) then (1 : ℝ) else 0) +
            (if j = cyc[1 % cyc.length]'(Nat.mod_lt _ (by omega)) then (0 : ℝ) else 0) := by
          ext j
          simp [polyCycleLoop, hM_ne, hfl_1]
        dsimp only [geom]
        rw [hPoly1]
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, one_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
        rw [hPos_cyc ⟨0, by omega⟩]
        unfold compPolyLoop plCurve
        simp [hP_ne, hfl_1]
    have hLoop01 : compPolyLoop P 0 = compPolyLoop P 1 := by
      have h01 : polyCycleLoop cyc 0 = polyCycleLoop cyc 1 := by
        ext j
        simp [polyCycleLoop, hM_ne]
      rw [← hGeom_loop 0 ⟨le_rfl, zero_le_one⟩, ← hGeom_loop 1 ⟨zero_le_one, le_rfl⟩, h01]
    have hPlSeg : ∀ (k : ℕ) (hk : k < M),
        ∀ s ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          plCurve P s =
            (1 - (s - (k : ℝ))) • (P[k]'(by omega)) +
            (s - (k : ℝ)) • (P[(k + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hMP.symm)) := by
      intro k hk s hs
      rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
      · have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg k) hs.1
        have hsM : s < (M : ℝ) :=
          lt_of_lt_of_le hs_lt (by exact_mod_cast (show k + 1 ≤ M by omega))
        have hfl_div : Int.floor (s / (M : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by simpa using div_nonneg hs0 (le_of_lt hM_rpos),
                 by simpa using (div_lt_one hM_rpos).mpr hsM⟩
        have hfl_s : Int.floor s = (k : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast hs.1,
            by simpa [Nat.cast_add, Nat.cast_one] using hs_lt⟩
        have hk_toNat : (Int.floor s).toNat = k := by rw [hfl_s]; rfl
        rw [plCurve, dif_neg hP_ne]
        dsimp only
        simp only [hMP, hfl_div, Int.cast_zero, mul_zero, sub_zero, hk_toNat, Nat.mod_eq_of_lt hk]
      · have hRHS :
            (1 - (((k + 1 : ℕ) : ℝ) - (k : ℝ))) • (P[k]'(by omega)) +
              (((k + 1 : ℕ) : ℝ) - (k : ℝ)) •
                (P[(k + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hMP.symm)) =
            P[(k + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hMP.symm) := by
          have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
          rw [hsub, sub_self, zero_smul, one_smul, zero_add]
        rw [hRHS]
        by_cases hk1 : k + 1 < M
        · have hsM : ((k + 1 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hk1
          have hfl_div : Int.floor (((k + 1 : ℕ) : ℝ) / (M : ℝ)) = 0 := by
            rw [Int.floor_eq_iff]
            exact ⟨by simpa using div_nonneg (Nat.cast_nonneg (k + 1)) (le_of_lt hM_rpos),
                   by simpa using (div_lt_one hM_rpos).mpr hsM⟩
          have hfl_s : Int.floor ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℤ) := Int.floor_natCast (k + 1)
          rw [plCurve, dif_neg hP_ne]
          dsimp only
          simp only [hMP, hfl_div, Int.cast_zero, mul_zero, sub_zero, hfl_s,
            Int.toNat_natCast, sub_self, one_smul, zero_smul, add_zero]
        · have hk1_eq : k + 1 = M := by omega
          have hP_ne0 : (P.length : ℝ) ≠ 0 := ne_of_gt (by rw [hMP]; exact hM_rpos)
          rw [plCurve, dif_neg hP_ne]
          dsimp only
          simp only [hk1_eq, ← hMP, div_self hP_ne0, Int.floor_one,
            Int.cast_one, mul_one, sub_self, Int.floor_zero, Int.toNat_zero, Nat.zero_mod,
            Nat.cast_zero, sub_zero, one_smul, zero_smul, add_zero, Nat.mod_self]
    have hCont_pl : ∀ (m : ℕ), 1 ≤ m → m ≤ M → ContinuousOn (plCurve P) (Set.Icc (0 : ℝ) (m : ℝ)) := by
      intro m hm1 hmM
      induction m with
      | zero => omega
      | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0
          have hCont_aff : Continuous (fun s : ℝ =>
              (1 - (s - (0 : ℝ))) • (P[0]'(by omega)) +
              (s - (0 : ℝ)) • (P[(0 + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hMP.symm))) :=
            (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
              ((continuous_id.sub continuous_const).smul continuous_const))
          exact hCont_aff.continuousOn.congr (fun s hs => by
            simpa using hPlSeg 0 (by omega) s (by simpa using hs))
        · have hd1 : 1 ≤ d := by omega
          have h1 : ContinuousOn (plCurve P) (Set.Icc (0 : ℝ) (d : ℝ)) := ih hd1 (by omega)
          have hCont_aff : Continuous (fun s : ℝ =>
              (1 - (s - (d : ℝ))) • (P[d]'(by omega)) +
              (s - (d : ℝ)) • (P[(d + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hMP.symm))) :=
            (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
              ((continuous_id.sub continuous_const).smul continuous_const))
          have h2 : ContinuousOn (plCurve P) (Set.Icc (d : ℝ) ((d + 1 : ℕ) : ℝ)) :=
            hCont_aff.continuousOn.congr (fun s hs => hPlSeg d (by omega) s hs)
          have hUnion : Set.Icc (0 : ℝ) (d : ℝ) ∪ Set.Icc (d : ℝ) ((d + 1 : ℕ) : ℝ) =
              Set.Icc (0 : ℝ) ((d + 1 : ℕ) : ℝ) :=
            Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg d) (by exact_mod_cast Nat.le_succ d)
          rw [← hUnion]
          exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
    have hCont_loop : ContinuousOn (compPolyLoop P) (Set.Icc (0 : ℝ) 1) := by
      refine (hCont_pl M (by omega) le_rfl).comp (continuous_const.mul continuous_id).continuousOn ?_
      intro t ht
      refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
      rw [hMP]
      calc (M : ℝ) * t ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _)
        _ = (M : ℝ) := mul_one _
    have hMaps_loop : ∀ τ ∈ Set.Icc (0 : ℝ) 1, compPolyLoop P τ ∈ X := by
      intro τ hτ
      rw [← hGeom_loop τ hτ]
      apply hGeom_X
      rcases lt_or_eq_of_le hτ.2 with hτ_lt | rfl
      · have hfl_τ : Int.floor τ = 0 :=
          Int.floor_eq_iff.mpr ⟨by simpa using hτ.1, by simpa using hτ_lt⟩
        let s : ℝ := (M : ℝ) * τ
        have hs_nonneg : 0 ≤ s := mul_nonneg (Nat.cast_nonneg M) hτ.1
        have hs_lt : s < (M : ℝ) := by
          dsimp [s]
          calc (M : ℝ) * τ < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hτ_lt hM_rpos
            _ = (M : ℝ) := mul_one _
        have hfl_s_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_nonneg
        have hfl_s_lt : Int.floor s < (M : ℤ) := by
          rw [Int.floor_lt]; exact_mod_cast hs_lt
        have hk_lt : (Int.floor s).toNat < M := by omega
        have hmin_eq : min (M - 1) (Int.floor s).toNat = (Int.floor s).toNat :=
          min_eq_right (by omega)
        have hk_int : (((Int.floor s).toNat : ℕ) : ℝ) = (Int.floor s : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_s_nonneg
        have hα0 : 0 ≤ s - ((Int.floor s).toNat : ℝ) := by
          rw [hk_int]; linarith [Int.floor_le s]
        have hα1 : s - ((Int.floor s).toNat : ℝ) ≤ 1 := by
          rw [hk_int]; linarith [Int.lt_floor_add_one s]
        have he_bdry := hWalk.2.2.2 ⟨(Int.floor s).toNat, hk_lt⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2 with ⟨_, f, hf_tris, hef⟩
        have ha_f : cyc[(Int.floor s).toNat]'hk_lt ∈ f :=
          hef (Finset.mem_insert_self _ _)
        have hb_f : cyc[((Int.floor s).toNat + 1) % M]'(Nat.mod_lt _ (by omega)) ∈ f :=
          hef (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hPoly : polyCycleLoop cyc τ = fun j : Fin N =>
            (if j = cyc[(Int.floor s).toNat]'hk_lt then 1 - (s - ((Int.floor s).toNat : ℝ)) else 0) +
            (if j = cyc[((Int.floor s).toNat + 1) % M]'(Nat.mod_lt _ (by omega))
             then s - ((Int.floor s).toNat : ℝ) else 0) := by
          ext j
          simp only [polyCycleLoop, hM_ne, ↓reduceDIte, hfl_τ, Int.cast_zero, sub_zero]
          dsimp only [M, s] at hmin_eq ⊢
          simp only [hmin_eq]
        refine ⟨f, hf_tris, ?_, ?_, ?_⟩
        · intro j
          rw [hPoly]
          dsimp only
          split_ifs <;> linarith
        · rw [hPoly, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        · intro j hj_not_f
          rw [hPoly]
          have hja : j ≠ cyc[(Int.floor s).toNat]'hk_lt := fun h => hj_not_f (h ▸ ha_f)
          have hjb : j ≠ cyc[((Int.floor s).toNat + 1) % M]'(Nat.mod_lt _ (by omega)) :=
            fun h => hj_not_f (h ▸ hb_f)
          simp [hja, hjb]
      · have hfl_1 : Int.floor (1 : ℝ) = 1 := Int.floor_one
        have he_bdry := hWalk.2.2.2 ⟨0, by omega⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2 with ⟨_, f, hf_tris, hef⟩
        have ha_f : cyc[0]'(by omega) ∈ f := hef (Finset.mem_insert_self _ _)
        have hPoly1 : polyCycleLoop cyc 1 = fun j : Fin N =>
            if j = cyc[0]'(by omega) then (1 : ℝ) else 0 := by
          ext j
          simp [polyCycleLoop, hM_ne, hfl_1]
        refine ⟨f, hf_tris, ?_, ?_, ?_⟩
        · intro j; rw [hPoly1]; dsimp only; split_ifs <;> norm_num
        · rw [hPoly1]; simp
        · intro j hj_not_f; rw [hPoly1]
          have hja : j ≠ cyc[0]'(by omega) := fun h => hj_not_f (h ▸ ha_f)
          simp [hja]
    have hSq1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), sqPerimParam 1 (8 * t) = (1, -1 + 8 * t) := by
      intro t ht
      have hfl : Int.floor ((8 * t) / 8) = 0 := by
        have : (8 * t) / 8 = t := by ring
        rw [this, Int.floor_eq_iff]
        norm_num
        exact ⟨ht.1, by linarith [ht.2]⟩
      unfold sqPerimParam
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
      dsimp only
      rw [show (8 : ℝ) * 1 = 8 by ring, hfl, Int.cast_zero, mul_zero, sub_zero]
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · rw [if_pos (by linarith)]
      · rw [if_neg (by norm_num), if_pos (by norm_num)]; norm_num
    have hSq2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), sqPerimParam 1 (8 * t) = (3 - 8 * t, 1) := by
      intro t ht
      have hfl : Int.floor ((8 * t) / 8) = 0 := by
        have : (8 * t) / 8 = t := by ring
        rw [this, Int.floor_eq_iff]
        norm_num
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      unfold sqPerimParam
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
      dsimp only
      rw [show (8 : ℝ) * 1 = 8 by ring, hfl, Int.cast_zero, mul_zero, sub_zero]
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · rw [if_neg (by linarith [ht.1]), if_pos (by linarith)]; ring_nf
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]; norm_num
    have hSq3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), sqPerimParam 1 (8 * t) = (-1, 5 - 8 * t) := by
      intro t ht
      have hfl : Int.floor ((8 * t) / 8) = 0 := by
        have : (8 * t) / 8 = t := by ring
        rw [this, Int.floor_eq_iff]
        norm_num
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      unfold sqPerimParam
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
      dsimp only
      rw [show (8 : ℝ) * 1 = 8 by ring, hfl, Int.cast_zero, mul_zero, sub_zero]
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_pos (by linarith)]; ring_nf
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]; norm_num
    have hSq4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, sqPerimParam 1 (8 * t) = (-7 + 8 * t, -1) := by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hfl : Int.floor ((8 * t) / 8) = 0 := by
          have : (8 * t) / 8 = t := by ring
          rw [this, Int.floor_eq_iff]
          norm_num
          exact ⟨by linarith [ht.1], by linarith⟩
        unfold sqPerimParam
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
        dsimp only
        rw [show (8 : ℝ) * 1 = 8 by ring, hfl, Int.cast_zero, mul_zero, sub_zero,
          if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1])]
        ring_nf
      · unfold sqPerimParam
        norm_num
    have hCont_sq12 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) (1 / 2)) := by
      have hc1 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc 0 (1 / 4)) :=
        (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr hSq1
      have hc2 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (1 / 4) (1 / 2)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn.congr hSq2
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      exact ContinuousOn.union_of_isClosed hc1 hc2 isClosed_Icc isClosed_Icc
    have hCont_sq34 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (1 / 2 : ℝ) 1) := by
      have hc3 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (1 / 2) (3 / 4)) :=
        (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr hSq3
      have hc4 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (3 / 4) 1) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn.congr hSq4
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)]
      exact ContinuousOn.union_of_isClosed hc3 hc4 isClosed_Icc isClosed_Icc
    have hCont_sq : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) 1) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact ContinuousOn.union_of_isClosed hCont_sq12 hCont_sq34 isClosed_Icc isClosed_Icc
    have hMaps_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) ∈ closedSquare2 1 := by
      intro t ht
      by_cases h1 : t ≤ 1 / 4
      · rw [hSq1 t ⟨ht.1, h1⟩]
        exact ⟨by norm_num, abs_le.mpr ⟨by linarith [ht.1], by linarith⟩⟩
      · by_cases h2 : t ≤ 1 / 2
        · rw [hSq2 t ⟨by linarith, h2⟩]
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
        · by_cases h3 : t ≤ 3 / 4
          · rw [hSq3 t ⟨by linarith, h3⟩]
            exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · rw [hSq4 t ⟨by linarith, ht.2⟩]
            exact ⟨abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩, by norm_num⟩
    have hSq01 : sqPerimParam 1 (8 * 0) = sqPerimParam 1 (8 * 1) := by
      rw [hSq1 0 ⟨le_rfl, by norm_num⟩, hSq4 1 ⟨by norm_num, le_rfl⟩]
      norm_num
    obtain ⟨_sqTris, Φ, θ, _hSq, hContΦ, _hInjΦ, hImgΦ, _hAffΦ, _hBdryΦ,
      hContθ, hθ0, hθ1, hθ_Icc, hΦ_perim⟩ := hDiskParam N tris cyc hDisk hWalk
    let q₀ : ℝ × ℝ := sqPerimParam 1 (8 * 0)
    have hq₀_mem : q₀ ∈ closedSquare2 1 := hMaps_sq 0 ⟨le_rfl, zero_le_one⟩
    let H₁ : ℝ × ℝ → R3 := fun p => compPolyLoop P ((1 - 2 * p.1) * p.2 + 2 * p.1 * θ p.2)
    let H₂ : ℝ × ℝ → R3 := fun p =>
      geom (Φ ((2 - 2 * p.1) • sqPerimParam 1 (8 * p.2) + (2 * p.1 - 1) • q₀))
    let H : ℝ × ℝ → R3 := fun p => if p.1 ≤ 1 / 2 then H₁ p else H₂ p
    let A₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let A₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hA₁_arg : ∀ p ∈ A₁, (1 - 2 * p.1) * p.2 + 2 * p.1 * θ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
      rcases hθ_Icc t ⟨ht0, ht1⟩ with ⟨hθ0', hθ1'⟩
      dsimp only
      exact ⟨by nlinarith, by nlinarith⟩
    have hA₂_arg : ∀ p ∈ A₂,
        (2 - 2 * p.1) • sqPerimParam 1 (8 * p.2) + (2 * p.1 - 1) • q₀ ∈ closedSquare2 1 := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have hqt := hMaps_sq t ht
      have ha0 : 0 ≤ 2 - 2 * s := by linarith [hs.2]
      have hb0 : 0 ≤ 2 * s - 1 := by linarith [hs.1]
      rcases abs_le.mp hqt.1 with ⟨hq1a, hq1b⟩
      rcases abs_le.mp hqt.2 with ⟨hq2a, hq2b⟩
      rcases abs_le.mp hq₀_mem.1 with ⟨h01a, h01b⟩
      rcases abs_le.mp hq₀_mem.2 with ⟨h02a, h02b⟩
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
        dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        nlinarith
    have hCont_H_A₁ : ContinuousOn H A₁ := by
      have hCont_arg : ContinuousOn (fun p : ℝ × ℝ => (1 - 2 * p.1) * p.2 + 2 * p.1 * θ p.2) A₁ :=
        (((continuous_const.sub (continuous_const.mul continuous_fst)).mul continuous_snd).continuousOn).add
          (((continuous_const.mul continuous_fst).continuousOn).mul
            (hContθ.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
      exact (hCont_loop.comp hCont_arg hA₁_arg).congr (fun p hp => by
        dsimp [H]; rw [if_pos hp.1.2])
    have hCont_H_A₂ : ContinuousOn H A₂ := by
      have hCont_arg : ContinuousOn
          (fun p : ℝ × ℝ => (2 - 2 * p.1) • sqPerimParam 1 (8 * p.2) + (2 * p.1 - 1) • q₀) A₂ :=
        (((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn).smul
          (hCont_sq.comp continuous_snd.continuousOn (fun _ hp => hp.2))).add
          (((continuous_const.mul continuous_fst).sub continuous_const).continuousOn.smul
            continuousOn_const)
      have hCont_H₂ : ContinuousOn H₂ A₂ :=
        hCont_geom.comp_continuousOn (hContΦ.comp hCont_arg hA₂_arg)
      refine hCont_H₂.congr (fun p hp => ?_)
      dsimp [H]
      split_ifs with hs_le
      · have hs_eq : p.1 = 1 / 2 := le_antisymm hs_le hp.1.1
        dsimp [H₁, H₂]
        rw [hs_eq]
        have h1 : (1 - 2 * (1 / 2 : ℝ)) * p.2 + 2 * (1 / 2 : ℝ) * θ p.2 = θ p.2 := by ring
        have h2 : ((2 - 2 * (1 / 2 : ℝ)) • sqPerimParam 1 (8 * p.2) +
            (2 * (1 / 2 : ℝ) - 1) • q₀) = sqPerimParam 1 (8 * p.2) := by
          ext <;> simp <;> ring
        rw [h1, h2, hΦ_perim p.2 hp.2, hGeom_loop (θ p.2) (hθ_Icc p.2 hp.2)]
      · rfl
    have hA_union : A₁ ∪ A₂ = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext ⟨s, t⟩
      simp only [A₁, A₂, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_total s (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
        · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · rw [← hA_union]
      exact ContinuousOn.union_of_isClosed hCont_H_A₁ hCont_H_A₂
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · intro s hs t ht
      dsimp [H]
      split_ifs with hs_le
      · exact hMaps_loop _ (hA₁_arg (s, t) ⟨⟨hs.1, hs_le⟩, ht⟩)
      · have hp_A₂ : (s, t) ∈ A₂ := ⟨⟨le_of_not_ge hs_le, hs.2⟩, ht⟩
        have hΦ_mem : Φ ((2 - 2 * s) • sqPerimParam 1 (8 * t) + (2 * s - 1) • q₀) ∈ surf2Carrier N tris := by
          rw [← hImgΦ]
          exact Set.mem_image_of_mem Φ (hA₂_arg (s, t) hp_A₂)
        exact hGeom_X _ hΦ_mem
    · intro t ht
      constructor
      · dsimp [H, H₁]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1; ring
      · dsimp [H, H₂]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
        have hq : (2 - 2 * (1 : ℝ)) • sqPerimParam 1 (8 * t) + (2 * (1 : ℝ) - 1) • q₀ = q₀ := by
          ext <;> simp <;> ring
        rw [hq]
        dsimp [q₀]
        rw [hΦ_perim 0 ⟨le_rfl, zero_le_one⟩, hθ0, hGeom_loop 0 ⟨le_rfl, zero_le_one⟩]
    · intro s hs
      dsimp [H]
      split_ifs with hs_le
      · dsimp [H₁]
        rw [hθ0, hθ1]
        have h0 : (1 - 2 * s) * 0 + 2 * s * 0 = 0 := by ring
        have h1 : (1 - 2 * s) * 1 + 2 * s * 1 = 1 := by ring
        rw [h0, h1, hLoop01]
      · dsimp [H₂]
        rw [hSq01]
  rwa [← hP_eq] at hStep3


theorem surgered_surface_component_and_sphere_exclusion (hPolar : Continuous (Function.uncurry modelTorusParam) ∧
      ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ z : Torus2, plTorusDist (modelTorusParam r z) = r) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z) ∧
      (∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
        0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u))
    (V_out O_sub : Set R3)
    (β_out β_in Φ_col : R3 → R3)
    (c r₀ r₃ : ℝ)
    (K_pre S K_rem D_pos D_neg : List AnnTri3)
    (P_pos P_neg : List R3)
    (hr₀_lo : 39 / 128 < r₀)
    (hr₀_r₃ : r₀ < r₃)
    (hr₃_hi : r₃ < 57 / 128)
    (hComp_V : IsCompact V_out)
    (hOpen_Osub : IsOpen O_sub)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hCont_βout : ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hCont_βin : ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hSurf_pre : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K_pre)
    (hSplit : IsSurgeredSurfSplit (annSubShell V_out O_sub Φ_col) Φ_col r₀ r₃
      K_pre S K_rem D_pos D_neg P_pos P_neg) :
    ∃ K' : List AnnTri3,
      IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K' ∧
      annNegTwoChi K' + 4 ≤ annNegTwoChi K_pre :=
by
  rcases hPolar with ⟨_hCont_param, hCont_proj, hDist_param, hProj_param, hParam_proj⟩
  let W_mid : Set R3 := annSubShell V_out O_sub Φ_col
  let K_surg : List AnnTri3 := K_rem ++ D_pos ++ D_neg
  rcases hSurf_pre with
    ⟨hc, hKpre_ne, hOri_pre, hConn_pre, _hSub_pre, hBdry_pre,
     ⟨δ_pre, hδ_pre_pos, hδ_pre_le, hCol_out_pre, hCol_in_pre⟩, hDet_pre⟩
  rcases hSplit with
    ⟨hOri_surg, hOri_rem, hOri_Dpos, hOri_Dneg,
     hChi_surg, hChi_Dpos, hChi_Dneg,
     hDpos_ne, hDneg_ne, hConn_Dpos, hConn_Dneg,
     hLen_Ppos, hNodup_Ppos, hPerm_Dpos,
     hLen_Pneg, hNodup_Pneg, hPerm_Dneg,
     hPerm_rem, _hDisj_D, _hInter_Dpos, _hInter_Dneg,
     hVerts_Dpos, hVerts_Dneg, _hVerts_disj,
     hClopen_reach, hClopen_S,
     hSub_surg, hBdry_surg, hCol_surg_eq, _hRad_D,
     hTri_surg_pre, hEss_Ppos, hEss_Pneg⟩

  
  have hPreconnDich : ∀ {X F₁ F₂ : Set R3},
      IsPreconnected X → IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ → X ⊆ F₁ ∪ F₂ →
      X ⊆ F₁ ∨ X ⊆ F₂ := by
    intro X F₁ F₂ hX hCl₁ hCl₂ hDisj hSub
    by_contra hNot
    rcases not_or.mp hNot with ⟨h1, h2⟩
    rcases Set.not_subset.mp h1 with ⟨x₂, hx₂X, hx₂_not1⟩
    rcases Set.not_subset.mp h2 with ⟨x₁, hx₁X, hx₁_not2⟩
    have hSubUV : X ⊆ F₂ᶜ ∪ F₁ᶜ := by
      intro x hx
      rcases hSub hx with hx1 | hx2
      · exact Or.inl (Set.disjoint_left.mp hDisj hx1)
      · exact Or.inr (Set.disjoint_right.mp hDisj hx2)
    have hNeU : (X ∩ F₂ᶜ).Nonempty := ⟨x₁, hx₁X, hx₁_not2⟩
    have hNeV : (X ∩ F₁ᶜ).Nonempty := ⟨x₂, hx₂X, hx₂_not1⟩
    obtain ⟨z, hzX, hzU, hzV⟩ :=
      hX F₂ᶜ F₁ᶜ (isOpen_compl_iff.mpr hCl₂) (isOpen_compl_iff.mpr hCl₁) hSubUV hNeU hNeV
    rcases hSub hzX with hz1 | hz2
    · exact hzV hz1
    · exact hzU hz2

  have hClosedCarrier : ∀ M : List AnnTri3, IsClosed (annSurfCarrier M) := by
    intro M
    induction M with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEq]
      exact isClosed_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hEq]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      exact (hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed.union ih

  have hBdrySub : ∀ M : List AnnTri3, annBdryCarrier M ⊆ annSurfCarrier M := by
    rintro M y ⟨e, he_bdry, hy_seg⟩
    have he_dir : e ∈ annDirEdges M := (List.mem_filter.mp he_bdry).1
    rcases List.mem_flatMap.mp he_dir with ⟨t, htM, he_t⟩
    refine ⟨t, htM, ?_⟩
    rw [← convexHull_pair] at hy_seg
    refine convexHull_mono ?_ hy_seg
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl <;>
    · rcases hz with rfl | rfl <;> simp

  
  have hBandProps : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 1 / 2 →
      let B := {u : R3 | u ∈ plTorusShell a b ∧ 0 ≤ u 0 ∧ u 1 = c}
      B.Nonempty ∧ IsCompact B ∧ IsPreconnected B := by
    intro a b ha hab hb B
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr hc
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs)
    let B_E : Set R3 := {u | 2 + a ≤ u 0 ∧ u 0 ≤ 2 + b ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -b ≤ u 2 ∧ u 2 ≤ b}
    let B_N : Set R3 := {u | 2 - b ≤ u 0 ∧ u 0 ≤ 2 + b ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ a ≤ u 2 ∧ u 2 ≤ b}
    let B_W : Set R3 := {u | 2 - b ≤ u 0 ∧ u 0 ≤ 2 - a ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -b ≤ u 2 ∧ u 2 ≤ b}
    let B_S : Set R3 := {u | 2 - b ≤ u 0 ∧ u 0 ≤ 2 + b ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -b ≤ u 2 ∧ u 2 ≤ -a}
    have hConvLo : ∀ {α β lo x y : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → lo ≤ x → lo ≤ y →
        lo ≤ α * x + β * y := by
      intro α β lo x y hα hβ hαβ hx hy
      calc lo = (α + β) * lo := by rw [hαβ, one_mul]
        _ = α * lo + β * lo := by ring
        _ ≤ α * x + β * y :=
          add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
    have hConvHi : ∀ {α β hi x y : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → x ≤ hi → y ≤ hi →
        α * x + β * y ≤ hi := by
      intro α β hi x y hα hβ hαβ hx hy
      calc α * x + β * y
          ≤ α * hi + β * hi :=
            add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
        _ = (α + β) * hi := by ring
        _ = hi := by rw [hαβ, one_mul]
    have hBoxConv : ∀ (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ),
        Convex ℝ {u : R3 | x₀ ≤ u 0 ∧ u 0 ≤ x₁ ∧ y₀ ≤ u 1 ∧ u 1 ≤ y₁ ∧ z₀ ≤ u 2 ∧ u 2 ≤ z₁} := by
      intro x₀ x₁ y₀ y₁ z₀ z₁ u hu v hv α β hα hβ hαβ
      rcases hu with ⟨hu0a, hu0b, hu1a, hu1b, hu2a, hu2b⟩
      rcases hv with ⟨hv0a, hv0b, hv1a, hv1b, hv2a, hv2b⟩
      exact ⟨hConvLo hα hβ hαβ hu0a hv0a, hConvHi hα hβ hαβ hu0b hv0b,
        hConvLo hα hβ hαβ hu1a hv1a, hConvHi hα hβ hαβ hu1b hv1b,
        hConvLo hα hβ hαβ hu2a hv2a, hConvHi hα hβ hαβ hu2b hv2b⟩
    have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (B_E ∪ B_N) := by
      refine hPE.union (BraidClosure.mkR3 (2 + b) c b) ?_ ?_ hPN
      · simp only [B_E, BraidClosure.mkR3, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      · simp only [B_N, BraidClosure.mkR3, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
      refine hEN.union (BraidClosure.mkR3 (2 - b) c b) ?_ ?_ hPW
      · right
        simp only [B_N, BraidClosure.mkR3, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      · simp only [B_W, BraidClosure.mkR3, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      refine hENW.union (BraidClosure.mkR3 (2 - b) c (-b)) ?_ ?_ hPS
      · right
        simp only [B_W, BraidClosure.mkR3, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      · simp only [B_S, BraidClosure.mkR3, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    have hEqBoxes : B = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext u
      simp only [B, plTorusShell, plTorusDist, B_E, B_N, B_W, B_S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨⟨hd_lo, hd_hi⟩, hu0_nonneg, hu1_eq⟩
        have h1 : |max (|u 0|) (|u 1|) - 2| ≤ b := le_trans (le_max_left _ _) hd_hi
        have h2 : |u 2| ≤ b := le_trans (le_max_right _ _) hd_hi
        have hm_lo : 2 - b ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
        have hu1_abs : |u 1| < 1 / 64 := by rwa [hu1_eq]
        have hm_eq : max (|u 0|) (|u 1|) = u 0 := by
          have h_ne1 : max (|u 0|) (|u 1|) = |u 0| := by
            rcases max_choice (|u 0|) (|u 1|) with h0 | h1'
            · exact h0
            · exfalso; linarith
          rw [h_ne1, abs_of_nonneg hu0_nonneg]
        rw [hm_eq] at h1 hd_lo
        rcases abs_le.mp h1 with ⟨hu0_lo, hu0_hi⟩
        rcases abs_le.mp h2 with ⟨hu2_lo, hu2_hi⟩
        rcases le_max_iff.mp hd_lo with h0_big | h2_big
        · rcases le_abs.mp h0_big with h0_pos | h0_neg
          · left; left; left
            exact ⟨by linarith, by linarith, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, hu2_hi⟩
          · left; right
            exact ⟨by linarith, by linarith, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, hu2_hi⟩
        · rcases le_abs.mp h2_big with h2_pos | h2_neg
          · left; left; right
            exact ⟨by linarith, by linarith, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, h2_pos, hu2_hi⟩
          · right
            exact ⟨by linarith, by linarith, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, by linarith⟩
      · intro hx
        have hCommon : 2 - b ≤ u 0 ∧ u 0 ≤ 2 + b ∧ u 1 = c ∧ -b ≤ u 2 ∧ u 2 ≤ b ∧
            a ≤ max (|u 0 - 2|) (|u 2|) := by
          rcases hx with ((hE | hN) | hW) | hS
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨by linarith, h0b, le_antisymm h1b h1a, h2a, h2b,
              le_trans (by linarith [le_abs_self (u 0 - 2)]) (le_max_left _ _)⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨h0a, h0b, le_antisymm h1b h1a, by linarith, h2b,
              le_trans (by linarith [le_abs_self (u 2)]) (le_max_right _ _)⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨h0a, by linarith, le_antisymm h1b h1a, h2a, h2b,
              le_trans (by linarith [neg_le_abs (u 0 - 2)]) (le_max_left _ _)⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨h0a, h0b, le_antisymm h1b h1a, h2a, by linarith,
              le_trans (by linarith [neg_le_abs (u 2)]) (le_max_right _ _)⟩
        rcases hCommon with ⟨hu0_lo, hu0_hi, hu1_eq, hu2_lo, hu2_hi, hd_lo⟩
        have hu0_pos : 0 ≤ u 0 := by linarith
        have hm_eq : max (|u 0|) (|u 1|) = u 0 := by
          rw [abs_of_nonneg hu0_pos, hu1_eq, max_eq_left]
          linarith
        rw [hm_eq]
        refine ⟨⟨hd_lo, max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hu2_lo, hu2_hi⟩)⟩,
          hu0_pos, hu1_eq⟩
    have hNe : B.Nonempty := by
      rw [hEqBoxes]
      refine ⟨BraidClosure.mkR3 (2 + b) c b, Or.inl (Or.inl (Or.inl ?_))⟩
      simp only [B_E, BraidClosure.mkR3, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    have hClosedCube3 : IsClosed (closedCube3 3) := by
      have hEqC : closedCube3 3 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 3} := by
        ext x; simp [closedCube3]
      rw [hEqC]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompCube3 : IsCompact (closedCube3 3) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 6) hClosedCube3 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 9 := by
        intro i
        have hi := hx i
        have h0 := abs_nonneg (x i)
        nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    have hClosedB : IsClosed B := by
      have hEqB : B = ({u : R3 | a ≤ plTorusDist u} ∩ {u : R3 | plTorusDist u ≤ b}) ∩
          ({u : R3 | 0 ≤ u 0} ∩ {u : R3 | u 1 = c}) := by
        ext u; simp [B, plTorusShell]; tauto
      rw [hEqB]
      exact ((isClosed_le continuous_const hCont_dist).inter
        (isClosed_le hCont_dist continuous_const)).inter
        ((isClosed_le continuous_const (hCont_coord 0)).inter
          (isClosed_eq (hCont_coord 1) continuous_const))
    have hCompB : IsCompact B := by
      refine IsCompact.of_isClosed_subset hCompCube3 hClosedB ?_
      intro u hu i
      rw [hEqBoxes] at hu
      have hBounds : 2 - b ≤ u 0 ∧ u 0 ≤ 2 + b ∧ u 1 = c ∧ -b ≤ u 2 ∧ u 2 ≤ b := by
        rcases hu with ((hE | hN) | hW) | hS
        · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨by linarith, h0b, le_antisymm h1b h1a, h2a, h2b⟩
        · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, h0b, le_antisymm h1b h1a, by linarith, h2b⟩
        · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, by linarith, le_antisymm h1b h1a, h2a, h2b⟩
        · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, h0b, le_antisymm h1b h1a, h2a, by linarith⟩
      rcases hBounds with ⟨h0a, h0b, h1c, h2a, h2b⟩
      fin_cases i
      · change |u 0| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |u 1| ≤ 3; rw [h1c]; linarith
      · change |u 2| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hNe, hCompB, ?_⟩
    rw [hEqBoxes]
    exact hENWS

  
  have hSliceBij : ∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
      Set.BijOn (fun u : R3 => (modelTorusProj u).2)
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} Set.univ := by
    intro r hr_lo hr_hi
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr hc
    let z₁_star : AddCircle (1 : ℝ) := QuotientAddGroup.mk (1 / 8 : ℝ)
    have hz₁_map : sqCircleMap z₁_star = (1, 0) := by
      have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
      have hmem : (1 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h1 : sqCircleMap z₁_star = sqPerimParam 1 (8 * (1 / 8 : ℝ)) :=
        AddCircle.liftIco_zero_coe_apply hmem
      rw [h1, show (8 : ℝ) * (1 / 8) = 1 by ring]
      unfold sqPerimParam
      have hfl : Int.floor ((1 : ℝ) / (8 * 1)) = 0 := by
        rw [Int.floor_eq_iff]; norm_num
      simp; norm_num
    have hSq1_abs : ∀ s : ℝ, |(sqPerimParam 1 s).1| ≤ 1 := by
      intro s
      unfold sqPerimParam
      have hr1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [hr1, ↓reduceIte, mul_one]
      set u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
      have hfl_le : (Int.floor (s / 8) : ℝ) ≤ s / 8 := Int.floor_le (s / 8)
      have hfl_lt : s / 8 < (Int.floor (s / 8) : ℝ) + 1 := Int.lt_floor_add_one (s / 8)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith
      have hu8 : u < 8 := by dsimp only [u]; linarith
      split_ifs with h2 h4 h6
      · simp
      · dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp
      · dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hCircle_abs : ∀ z₂ : AddCircle (1 : ℝ), |(sqCircleMap z₂).1| ≤ 1 := by
      intro z₂
      have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z₂
      let s : ℝ := x - (Int.floor x : ℝ)
      have hs_mem : s ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp only [s]; linarith [Int.floor_le x],
         by dsimp only [s]; linarith [Int.lt_floor_add_one x]⟩
      have hmk_eq : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk s := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨-Int.floor x, ?_⟩
        dsimp only [s]; ring
      rw [hmk_eq]
      have hlift : sqCircleMap (QuotientAddGroup.mk s) = sqPerimParam 1 (8 * s) :=
        AddCircle.liftIco_zero_coe_apply hs_mem
      rw [hlift]
      exact hSq1_abs (8 * s)
    let μ : AddCircle (1 : ℝ) → R3 :=
      fun z₂ => modelTorusParam r (z₁_star, z₂) + BraidClosure.mkR3 0 c 0
    have hμ_props : ∀ z₂ : AddCircle (1 : ℝ),
        μ z₂ ∈ {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} ∧
        (modelTorusProj (μ z₂)).2 = z₂ := by
      intro z₂
      let u₀ := modelTorusParam r (z₁_star, z₂)
      have hμ_eq : μ z₂ = u₀ + BraidClosure.mkR3 0 c 0 := rfl
      have hu₀_0 : u₀ 0 = 2 + r * (sqCircleMap z₂).1 := by
        dsimp [u₀, modelTorusParam]; rw [hz₁_map]; simp [BraidClosure.mkR3]
      have hu₀_1 : u₀ 1 = 0 := by
        dsimp [u₀, modelTorusParam]; rw [hz₁_map]; simp [BraidClosure.mkR3]
      have hu₀_2 : u₀ 2 = r * (sqCircleMap z₂).2 := by
        dsimp [u₀, modelTorusParam]; simp [BraidClosure.mkR3]
      have hq1 := abs_le.mp (hCircle_abs z₂)
      have hr_nonneg : 0 ≤ r := by linarith
      have hu₀_0_ge : 3 / 2 ≤ u₀ 0 := by
        rw [hu₀_0]
        nlinarith
      have hμ0 : (μ z₂) 0 = u₀ 0 := by rw [hμ_eq]; simp [BraidClosure.mkR3]
      have hμ1 : (μ z₂) 1 = c := by rw [hμ_eq]; simp [BraidClosure.mkR3, hu₀_1]
      have hμ2 : (μ z₂) 2 = u₀ 2 := by rw [hμ_eq]; simp [BraidClosure.mkR3]
      have hMax_μ : max (|(μ z₂) 0|) (|(μ z₂) 1|) = u₀ 0 := by
        rw [hμ0, hμ1, abs_of_nonneg (by linarith), max_eq_left]
        linarith
      have hMax_u₀ : max (|u₀ 0|) (|u₀ 1|) = u₀ 0 := by
        rw [hu₀_1, abs_zero, abs_of_nonneg (by linarith), max_eq_left]
        linarith
      have hDist_u₀ : plTorusDist u₀ = r :=
        hDist_param r ⟨by linarith, by linarith⟩ (z₁_star, z₂)
      have hDist_μ : plTorusDist (μ z₂) = r := by
        dsimp [plTorusDist] at hDist_u₀ ⊢
        rw [hMax_μ, hμ2, ← hMax_u₀]
        exact hDist_u₀
      have hProj_u₀ : modelTorusProj u₀ = (z₁_star, z₂) :=
        hProj_param r ⟨by linarith, by linarith⟩ (z₁_star, z₂)
      refine ⟨⟨hDist_μ, by rw [hμ0]; linarith, hμ1⟩, ?_⟩
      have hProj2_eq : (modelTorusProj (μ z₂)).2 = (modelTorusProj u₀).2 := by
        dsimp [modelTorusProj]
        rw [hMax_μ, hMax_u₀, hμ2, hDist_μ, hDist_u₀]
      rw [hProj2_eq, hProj_u₀]
    have hInv_μ : ∀ u ∈ {w : R3 | w ∈ plTorusBdry r ∧ 0 ≤ w 0 ∧ w 1 = c},
        μ ((modelTorusProj u).2) = u := by
      rintro u ⟨hu_bdry, hu0_nonneg, hu1_eq⟩
      have hd_r : plTorusDist u = r := hu_bdry
      have h1 : |max (|u 0|) (|u 1|) - 2| ≤ r := by
        rw [← hd_r]; exact le_max_left _ _
      have hm_lo : 2 - r ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
      have hu1_abs : |u 1| < 1 / 64 := by rwa [hu1_eq]
      have hMax_u : max (|u 0|) (|u 1|) = u 0 := by
        have h_ne1 : max (|u 0|) (|u 1|) = |u 0| := by
          rcases max_choice (|u 0|) (|u 1|) with h0 | h1'
          · exact h0
          · exfalso; linarith
        rw [h_ne1, abs_of_nonneg hu0_nonneg]
      have hu0_ge : 3 / 2 ≤ u 0 := by linarith
      have hu0_ne : u 0 ≠ 0 := by linarith
      let π_u : R3 := BraidClosure.mkR3 (u 0) 0 (u 2)
      have hπ0 : π_u 0 = u 0 := by simp [π_u, BraidClosure.mkR3]
      have hπ1 : π_u 1 = 0 := by simp [π_u, BraidClosure.mkR3]
      have hπ2 : π_u 2 = u 2 := by simp [π_u, BraidClosure.mkR3]
      have hMax_π : max (|π_u 0|) (|π_u 1|) = u 0 := by
        rw [hπ0, hπ1, abs_zero, abs_of_nonneg hu0_nonneg, max_eq_left hu0_nonneg]
      have hDist_π : plTorusDist π_u = r := by
        dsimp [plTorusDist] at hd_r ⊢
        rw [hMax_π, hπ2, ← hMax_u]
        exact hd_r
      have hπ_mem : π_u ∈ plSolidTorus (1 / 2) \ plCoreSquare := by
        refine ⟨show plTorusDist π_u ≤ 1 / 2 by linarith, ?_⟩
        rintro ⟨hm2, h2_0⟩
        have hd0 : plTorusDist π_u = 0 := by
          dsimp [plTorusDist]; rw [hm2, h2_0]; simp
        linarith
      have hLon_π : modelLonProj π_u = z₁_star := by
        dsimp [modelLonProj]
        rw [hMax_π, hπ0, hπ1, div_self hu0_ne, zero_div]
        unfold sqCircleInv sqPerimCoord
        simp; norm_num
        rfl
      have hProj2_π : (modelTorusProj π_u).2 = (modelTorusProj u).2 := by
        dsimp [modelTorusProj]
        rw [hMax_π, hMax_u, hπ2, hDist_π, hd_r]
      have hProj_π : modelTorusProj π_u = (z₁_star, (modelTorusProj u).2) :=
        Prod.ext hLon_π hProj2_π
      have hParam_π : modelTorusParam r (z₁_star, (modelTorusProj u).2) = π_u := by
        have h := (hParam_proj π_u hπ_mem).2
        rwa [hDist_π, hProj_π] at h
      dsimp [μ]
      rw [hParam_π]
      ext i
      fin_cases i
      · change (π_u + BraidClosure.mkR3 0 c 0) 0 = u 0; simp [π_u, BraidClosure.mkR3]
      · change (π_u + BraidClosure.mkR3 0 c 0) 1 = u 1; simp [π_u, BraidClosure.mkR3, hu1_eq]
      · change (π_u + BraidClosure.mkR3 0 c 0) 2 = u 2; simp [π_u, BraidClosure.mkR3]
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      dsimp only at hEq
      calc u₁ = μ ((modelTorusProj u₁).2) := (hInv_μ u₁ hu₁).symm
        _ = μ ((modelTorusProj u₂).2) := by rw [hEq]
        _ = u₂ := hInv_μ u₂ hu₂
    · intro z₂ _
      exact ⟨μ z₂, (hμ_props z₂).1, (hμ_props z₂).2⟩

  
  let B_out0 : Set R3 := {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}
  let B_in0 : Set R3 := {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}
  let A_out : Set R3 := β_out '' B_out0
  let A_in : Set R3 := β_in '' B_in0
  let ψ : R3 → AddCircle (1 : ℝ) := fun y => (modelTorusProj (Φ_col y)).2

  have hBdryEqShell : ∀ r : ℝ,
      {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} =
      {u : R3 | u ∈ plTorusShell r r ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    intro r; ext u
    simp only [plTorusBdry, plTorusShell, Set.mem_ofPred_eq]
    exact ⟨fun ⟨heq, h0, h1⟩ => ⟨⟨le_of_eq heq.symm, le_of_eq heq⟩, h0, h1⟩,
      fun ⟨⟨hlo, hhi⟩, h0, h1⟩ => ⟨le_antisymm hhi hlo, h0, h1⟩⟩

  have hBout0_props : B_out0.Nonempty ∧ IsCompact B_out0 ∧ IsPreconnected B_out0 := by
    change B_out0.Nonempty ∧ IsCompact B_out0 ∧ IsPreconnected B_out0
    rw [show B_out0 = {u : R3 | u ∈ plTorusShell (29 / 64) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} from
      hBdryEqShell (29 / 64)]
    exact hBandProps (29 / 64) (29 / 64) (by norm_num) le_rfl (by norm_num)

  have hBin0_props : B_in0.Nonempty ∧ IsCompact B_in0 ∧ IsPreconnected B_in0 := by
    rw [show B_in0 = {v : R3 | v ∈ plTorusShell (19 / 64) (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c} from
      hBdryEqShell (19 / 64)]
    exact hBandProps (19 / 64) (19 / 64) (by norm_num) le_rfl (by norm_num)

  have hSub_Bout0 : B_out0 ⊆ plTorusShell (7 / 16) (1 / 2) := by
    rintro u ⟨hu_eq, _, _⟩
    have hd : plTorusDist u = 29 / 64 := hu_eq
    exact ⟨by linarith, by linarith⟩

  have hSub_Bin0 : B_in0 ⊆ plTorusShell (1 / 4) (5 / 16) := by
    rintro v ⟨hv_eq, _, _⟩
    have hd : plTorusDist v = 19 / 64 := hv_eq
    exact ⟨by linarith, by linarith⟩

  have hNe_Aout : A_out.Nonempty := hBout0_props.1.image β_out
  have hClosed_Aout : IsClosed A_out :=
    (hBout0_props.2.1.image_of_continuousOn (hCont_βout.mono hSub_Bout0)).isClosed
  have hPre_Aout : IsPreconnected A_out :=
    hBout0_props.2.2.image β_out (hCont_βout.mono hSub_Bout0)

  have hNe_Ain : A_in.Nonempty := hBin0_props.1.image β_in
  have hClosed_Ain : IsClosed A_in :=
    (hBin0_props.2.1.image_of_continuousOn (hCont_βin.mono hSub_Bin0)).isClosed
  have hPre_Ain : IsPreconnected A_in :=
    hBin0_props.2.2.image β_in (hCont_βin.mono hSub_Bin0)

  have hDisj_A : Disjoint A_out A_in :=
    hDisj_β.mono (Set.image_mono hSub_Bout0) (Set.image_mono hSub_Bin0)

  have hBij_ψ_Aout : Set.BijOn ψ A_out Set.univ := by
    have hBij0 := hSliceBij (29 / 64) (by norm_num) (by norm_num)
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
      dsimp only [ψ] at hEq
      rw [hInv_βout u₁ (hSub_Bout0 hu₁), hInv_βout u₂ (hSub_Bout0 hu₂)] at hEq
      rw [hBij0.injOn hu₁ hu₂ hEq]
    · intro z hz
      obtain ⟨u, hu, huz⟩ := hBij0.surjOn hz
      refine ⟨β_out u, Set.mem_image_of_mem _ hu, ?_⟩
      dsimp only [ψ]
      rw [hInv_βout u (hSub_Bout0 hu)]
      exact huz

  have hBij_ψ_Ain : Set.BijOn ψ A_in Set.univ := by
    have hBij0 := hSliceBij (19 / 64) (by norm_num) (by norm_num)
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hEq
      dsimp only [ψ] at hEq
      rw [hInv_βin v₁ (hSub_Bin0 hv₁), hInv_βin v₂ (hSub_Bin0 hv₂)] at hEq
      rw [hBij0.injOn hv₁ hv₂ hEq]
    · intro z hz
      obtain ⟨v, hv, hvz⟩ := hBij0.surjOn hz
      refine ⟨β_in v, Set.mem_image_of_mem _ hv, ?_⟩
      dsimp only [ψ]
      rw [hInv_βin v (hSub_Bin0 hv)]
      exact hvz

  have hCont_ψ_W : ContinuousOn ψ (V_out \ O_sub) := by
    have hMaps_noncore : Set.MapsTo Φ_col (V_out \ O_sub) (plSolidTorus (1 / 2) \ plCoreSquare) := by
      intro y hy
      rcases hMaps_Φcol hy with ⟨hlo, hhi⟩
      refine ⟨hhi, ?_⟩
      rintro ⟨hm2, h2_0⟩
      have hd0 : plTorusDist (Φ_col y) = 0 := by
        dsimp [plTorusDist]; rw [hm2, h2_0]; simp
      linarith
    exact continuous_snd.comp_continuousOn (hCont_proj.comp hCont_Φcol hMaps_noncore)

  let δ'_col : ℝ := min δ_pre (min (r₀ - 39 / 128) (57 / 128 - r₃))
  have hδ'_pos : 0 < δ'_col :=
    lt_min hδ_pre_pos (lt_min (by linarith) (by linarith))
  have hδ'_le_pre : δ'_col ≤ δ_pre := min_le_left _ _
  have hδ'_le_256 : δ'_col ≤ 1 / 256 := le_trans hδ'_le_pre hδ_pre_le
  have hδ'_r₀ : 39 / 128 + δ'_col ≤ r₀ := by
    have h : δ'_col ≤ r₀ - 39 / 128 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hδ'_r₃ : r₃ ≤ 57 / 128 - δ'_col := by
    have h : δ'_col ≤ 57 / 128 - r₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith

  let B_col_out : Set R3 :=
    {u : R3 | u ∈ plTorusShell (57 / 128 - δ'_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}
  let B_col_in : Set R3 :=
    {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ'_col) ∧ 0 ≤ v 0 ∧ v 1 = c}
  let C_out' : Set R3 := β_out '' B_col_out
  let C_in' : Set R3 := β_in '' B_col_in

  have hSub_Bcol_out : B_col_out ⊆ plTorusShell (7 / 16) (1 / 2) := by
    rintro u ⟨⟨hlo, hhi⟩, _, _⟩
    exact ⟨by linarith, by linarith⟩
  have hSub_Bcol_in : B_col_in ⊆ plTorusShell (1 / 4) (5 / 16) := by
    rintro v ⟨⟨hlo, hhi⟩, _, _⟩
    exact ⟨by linarith, by linarith⟩

  have hPre_Cout' : IsPreconnected C_out' :=
    (hBandProps (57 / 128 - δ'_col) (29 / 64) (by linarith) (by linarith) (by norm_num)).2.2.image
      β_out (hCont_βout.mono hSub_Bcol_out)
  have hPre_Cin' : IsPreconnected C_in' :=
    (hBandProps (19 / 64) (39 / 128 + δ'_col) (by norm_num) (by linarith) (by linarith)).2.2.image
      β_in (hCont_βin.mono hSub_Bcol_in)

  have hAout_sub_Cout' : A_out ⊆ C_out' := by
    refine Set.image_mono ?_
    rintro u ⟨hu_eq, h0, h1⟩
    have hd : plTorusDist u = 29 / 64 := hu_eq
    exact ⟨⟨by linarith, by linarith⟩, h0, h1⟩

  have hAin_sub_Cin' : A_in ⊆ C_in' := by
    refine Set.image_mono ?_
    rintro v ⟨hv_eq, h0, h1⟩
    have hd : plTorusDist v = 19 / 64 := hv_eq
    exact ⟨⟨by linarith, by linarith⟩, h0, h1⟩

  have hCol_surg_out :
      {y : R3 | y ∈ annSurfCarrier K_surg ∧ 57 / 128 - δ'_col ≤ plTorusDist (Φ_col y)} = C_out' := by
    ext y
    constructor
    · rintro ⟨hy_surg, hr_ge⟩
      have hy_zone : y ∈ {z : R3 | z ∈ annSurfCarrier K_surg ∧
          (plTorusDist (Φ_col z) ≤ r₀ ∨ r₃ ≤ plTorusDist (Φ_col z))} :=
        ⟨hy_surg, Or.inr (le_trans hδ'_r₃ hr_ge)⟩
      rw [hCol_surg_eq] at hy_zone
      have hy_pre_col : y ∈ {z : R3 | z ∈ annSurfCarrier K_pre ∧ 57 / 128 - δ_pre ≤ plTorusDist (Φ_col z)} :=
        ⟨hy_zone.1, by linarith⟩
      rw [hCol_out_pre] at hy_pre_col
      rcases hy_pre_col with ⟨u, ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩, rfl⟩
      have hu_716 : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
      rw [hInv_βout u hu_716] at hr_ge
      exact ⟨u, ⟨⟨hr_ge, hu_hi⟩, hu0, hu1⟩, rfl⟩
    · rintro ⟨u, hu_mem, rfl⟩
      rcases hu_mem with ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩
      have hu_716 : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
      have hy_pre_col : β_out u ∈ {z : R3 | z ∈ annSurfCarrier K_pre ∧
          57 / 128 - δ_pre ≤ plTorusDist (Φ_col z)} := by
        rw [hCol_out_pre]
        exact ⟨u, ⟨⟨by linarith, hu_hi⟩, hu0, hu1⟩, rfl⟩
      have hΦ_eq : plTorusDist (Φ_col (β_out u)) = plTorusDist u := by
        rw [hInv_βout u hu_716]
      have hy_zone : β_out u ∈ {z : R3 | z ∈ annSurfCarrier K_pre ∧
          (plTorusDist (Φ_col z) ≤ r₀ ∨ r₃ ≤ plTorusDist (Φ_col z))} :=
        ⟨hy_pre_col.1, Or.inr (by linarith)⟩
      rw [← hCol_surg_eq] at hy_zone
      exact ⟨hy_zone.1, by linarith⟩

  have hCol_surg_in :
      {y : R3 | y ∈ annSurfCarrier K_surg ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ'_col} = C_in' := by
    ext y
    constructor
    · rintro ⟨hy_surg, hr_le⟩
      have hy_zone : y ∈ {z : R3 | z ∈ annSurfCarrier K_surg ∧
          (plTorusDist (Φ_col z) ≤ r₀ ∨ r₃ ≤ plTorusDist (Φ_col z))} :=
        ⟨hy_surg, Or.inl (le_trans hr_le hδ'_r₀)⟩
      rw [hCol_surg_eq] at hy_zone
      have hy_pre_col : y ∈ {z : R3 | z ∈ annSurfCarrier K_pre ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_pre} :=
        ⟨hy_zone.1, by linarith⟩
      rw [hCol_in_pre] at hy_pre_col
      rcases hy_pre_col with ⟨v, ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩, rfl⟩
      have hv_14 : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
      rw [hInv_βin v hv_14] at hr_le
      exact ⟨v, ⟨⟨hv_lo, hr_le⟩, hv0, hv1⟩, rfl⟩
    · rintro ⟨v, hv_mem, rfl⟩
      rcases hv_mem with ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩
      have hv_14 : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
      have hy_pre_col : β_in v ∈ {z : R3 | z ∈ annSurfCarrier K_pre ∧
          plTorusDist (Φ_col z) ≤ 39 / 128 + δ_pre} := by
        rw [hCol_in_pre]
        exact ⟨v, ⟨⟨hv_lo, by linarith⟩, hv0, hv1⟩, rfl⟩
      have hΦ_eq : plTorusDist (Φ_col (β_in v)) = plTorusDist v := by
        rw [hInv_βin v hv_14]
      have hy_zone : β_in v ∈ {z : R3 | z ∈ annSurfCarrier K_pre ∧
          (plTorusDist (Φ_col z) ≤ r₀ ∨ r₃ ≤ plTorusDist (Φ_col z))} :=
        ⟨hy_pre_col.1, Or.inl (by linarith)⟩
      rw [← hCol_surg_eq] at hy_zone
      exact ⟨hy_zone.1, by linarith⟩

  have hBdry_surg_A : annBdryCarrier K_surg = A_out ∪ A_in :=
    hBdry_surg.trans hBdry_pre

  
  rcases surgered_surf_at_most_two_components_and_remnant
      K_pre S K_rem D_pos D_neg P_pos P_neg
      hOri_surg hOri_rem hOri_Dpos hOri_Dneg
      hChi_Dpos hChi_Dneg hDpos_ne hDneg_ne
      hConn_Dpos hConn_Dneg
      hLen_Ppos hNodup_Ppos hPerm_Dpos
      hLen_Pneg hNodup_Pneg hPerm_Dneg
      hPerm_rem hVerts_Dpos hVerts_Dneg
      hClopen_reach hClopen_S hBdry_surg with
    hPre_surg |
    ⟨K_pos, K_neg, hSub_Kpos, hSub_Kneg, hKpos_ne, hKneg_ne,
     hOri_Kpos, hOri_Kneg, hConn_Kpos, hConn_Kneg,
     hDisj_K, hCarr_union, hBdry_union, hChi_add, hRem_pos, hRem_neg⟩
  · 
    have hKsurg_ne : K_surg ≠ [] := by
      intro hNil
      have h1 : (K_rem ++ D_pos) ++ D_neg = [] := hNil
      exact hDneg_ne (List.append_eq_nil_iff.mp h1).2
    refine ⟨K_surg, ?_, le_of_eq hChi_surg⟩
    refine ⟨hc, hKsurg_ne, hOri_surg, hPre_surg, hSub_surg, hBdry_surg_A,
      ⟨δ'_col, hδ'_pos, hδ'_le_256, hCol_surg_out, hCol_surg_in⟩, ?_⟩
    intro t ht hZone
    exact hDet_pre t (hTri_surg_pre t ht hZone) hZone
  · 
    have hCl_pos : IsClosed (annSurfCarrier K_pos) := hClosedCarrier K_pos
    have hCl_neg : IsClosed (annSurfCarrier K_neg) := hClosedCarrier K_neg
    have hBdry_Kpos_sub : annBdryCarrier K_pos ⊆ annSurfCarrier K_pos := hBdrySub K_pos
    have hBdry_Kneg_sub : annBdryCarrier K_neg ⊆ annSurfCarrier K_neg := hBdrySub K_neg
    have hDisj_bdry : Disjoint (annBdryCarrier K_pos) (annBdryCarrier K_neg) :=
      hDisj_K.mono hBdry_Kpos_sub hBdry_Kneg_sub
    have hA_union_bdry : A_out ∪ A_in = annBdryCarrier K_pos ∪ annBdryCarrier K_neg :=
      hBdry_surg_A.symm.trans hBdry_union

    have hSplitA : ∀ {A : Set R3}, IsPreconnected A → A ⊆ A_out ∪ A_in →
        A ⊆ annBdryCarrier K_pos ∨ A ⊆ annBdryCarrier K_neg := by
      intro A hPreA hASub
      have hASub_carr : A ⊆ annSurfCarrier K_pos ∪ annSurfCarrier K_neg := by
        intro x hx
        rcases hA_union_bdry ▸ hASub hx with hx1 | hx2
        · exact Or.inl (hBdry_Kpos_sub hx1)
        · exact Or.inr (hBdry_Kneg_sub hx2)
      rcases hPreconnDich hPreA hCl_pos hCl_neg hDisj_K hASub_carr with hInPos | hInNeg
      · left
        intro x hx
        rcases hA_union_bdry ▸ hASub hx with hx1 | hx2
        · exact hx1
        · exact False.elim (Set.disjoint_left.mp hDisj_K (hInPos hx) (hBdry_Kneg_sub hx2))
      · right
        intro x hx
        rcases hA_union_bdry ▸ hASub hx with hx1 | hx2
        · exact False.elim (Set.disjoint_left.mp hDisj_K (hBdry_Kpos_sub hx1) (hInNeg hx))
        · exact hx2

    have hCont_ψ_pos : ContinuousOn ψ (annSurfCarrier K_pos) := by
      refine hCont_ψ_W.mono ?_
      intro y hy
      have hy_surg : y ∈ annSurfCarrier K_surg := by rw [hCarr_union]; exact Or.inl hy
      exact (hSub_surg hy_surg).1

    have hFinishPair : ∀ (K₁ K₂ : List AnnTri3) (P₂ : List R3),
        (∀ t ∈ K₁, t ∈ K_surg) →
        K₁ ≠ [] →
        IsOrientedTriSurf2 K₁ →
        IsPreconnected (annSurfCarrier K₁) →
        IsClosed (annSurfCarrier K₁) →
        IsClosed (annSurfCarrier K₂) →
        Disjoint (annSurfCarrier K₁) (annSurfCarrier K₂) →
        annSurfCarrier K_surg = annSurfCarrier K₁ ∪ annSurfCarrier K₂ →
        annBdryCarrier K₁ = A_out ∪ A_in →
        annBdryCarrier K₂ = ∅ →
        annNegTwoChi K_surg = annNegTwoChi K₁ + annNegTwoChi K₂ →
        3 ≤ P₂.length →
        P₂.Nodup →
        ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P₂) →
        (annBdryCarrier K₂ = ∅ →
          ∃ D_rem : List AnnTri3,
            D_rem ≠ [] ∧
            IsOrientedTriSurf2 D_rem ∧
            (∀ u ∈ annSurfVerts D_rem, ∀ w ∈ annSurfVerts D_rem,
              Relation.ReflTransGen
                (fun x y => (x, y) ∈ annDirEdges D_rem ∨ (y, x) ∈ annDirEdges D_rem) u w) ∧
            (annBdryEdges D_rem).Perm (compRevCycEdges P₂) ∧
            annSurfCarrier D_rem ⊆ annSurfCarrier S ∧
            annNegTwoChi D_rem = annNegTwoChi K₂ + 2) →
        ∃ K' : List AnnTri3,
          IsCollarAlignedSurf W_mid β_out β_in Φ_col c K' ∧
          annNegTwoChi K' + 4 ≤ annNegTwoChi K_pre := by
      intro K₁ K₂ P₂ hSub₁ hK₁_ne hOri₁ hConn₁ hCl₁ hCl₂ hDisj₁₂ hUnion₁₂
        hBdry₁ hBdry₂ hChi₁₂ hLen₂ hNodup₂ hEss₂ hRem₂
      have hSub₁_Wmid : annSurfCarrier K₁ ⊆ W_mid := by
        intro y hy
        exact hSub_surg (by rw [hUnion₁₂]; exact Or.inl hy)
      have hCout'_sub_K₁ : C_out' ⊆ annSurfCarrier K₁ := by
        have hSub_all : C_out' ⊆ annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
          rw [← hUnion₁₂, ← hCol_surg_out]
          exact fun _ hy => hy.1
        rcases hPreconnDich hPre_Cout' hCl₁ hCl₂ hDisj₁₂ hSub_all with h1 | h2
        · exact h1
        · exfalso
          rcases hNe_Aout with ⟨x₀, hx₀⟩
          have hx₀_K₁ : x₀ ∈ annSurfCarrier K₁ :=
            hBdrySub K₁ (by rw [hBdry₁]; exact Or.inl hx₀)
          have hx₀_K₂ : x₀ ∈ annSurfCarrier K₂ := h2 (hAout_sub_Cout' hx₀)
          exact Set.disjoint_left.mp hDisj₁₂ hx₀_K₁ hx₀_K₂
      have hCin'_sub_K₁ : C_in' ⊆ annSurfCarrier K₁ := by
        have hSub_all : C_in' ⊆ annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
          rw [← hUnion₁₂, ← hCol_surg_in]
          exact fun _ hy => hy.1
        rcases hPreconnDich hPre_Cin' hCl₁ hCl₂ hDisj₁₂ hSub_all with h1 | h2
        · exact h1
        · exfalso
          rcases hNe_Ain with ⟨x₀, hx₀⟩
          have hx₀_K₁ : x₀ ∈ annSurfCarrier K₁ :=
            hBdrySub K₁ (by rw [hBdry₁]; exact Or.inr hx₀)
          have hx₀_K₂ : x₀ ∈ annSurfCarrier K₂ := h2 (hAin_sub_Cin' hx₀)
          exact Set.disjoint_left.mp hDisj₁₂ hx₀_K₁ hx₀_K₂
      have hCol₁_out :
          {y : R3 | y ∈ annSurfCarrier K₁ ∧ 57 / 128 - δ'_col ≤ plTorusDist (Φ_col y)} = C_out' := by
        apply Set.Subset.antisymm
        · intro y ⟨hy₁, hr⟩
          rw [← hCol_surg_out]
          exact ⟨by rw [hUnion₁₂]; exact Or.inl hy₁, hr⟩
        · intro y hyC
          have hy_surg : y ∈ {z : R3 | z ∈ annSurfCarrier K_surg ∧
              57 / 128 - δ'_col ≤ plTorusDist (Φ_col z)} := by
            rwa [hCol_surg_out]
          exact ⟨hCout'_sub_K₁ hyC, hy_surg.2⟩
      have hCol₁_in :
          {y : R3 | y ∈ annSurfCarrier K₁ ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ'_col} = C_in' := by
        apply Set.Subset.antisymm
        · intro y ⟨hy₁, hr⟩
          rw [← hCol_surg_in]
          exact ⟨by rw [hUnion₁₂]; exact Or.inl hy₁, hr⟩
        · intro y hyC
          have hy_surg : y ∈ {z : R3 | z ∈ annSurfCarrier K_surg ∧
              plTorusDist (Φ_col z) ≤ 39 / 128 + δ'_col} := by
            rwa [hCol_surg_in]
          exact ⟨hCin'_sub_K₁ hyC, hy_surg.2⟩
      have hSurf₁ : IsCollarAlignedSurf W_mid β_out β_in Φ_col c K₁ := by
        refine ⟨hc, hK₁_ne, hOri₁, hConn₁, hSub₁_Wmid, hBdry₁,
          ⟨δ'_col, hδ'_pos, hδ'_le_256, hCol₁_out, hCol₁_in⟩, ?_⟩
        intro t ht hZone
        exact hDet_pre t (hTri_surg_pre t (hSub₁ t ht) hZone) hZone
      
      have hChi_eq : annNegTwoChi K₁ + annNegTwoChi K₂ + 4 = annNegTwoChi K_pre := by
        rw [← hChi₁₂]
        exact hChi_surg
      obtain ⟨g_pre, hg_pre⟩ :=
        oriented_tri_surf_bdry_cycles_and_genus_parity K_pre A_out A_in
          hKpre_ne hOri_pre hConn_pre hClosed_Aout hClosed_Ain hNe_Aout hNe_Ain
          hPre_Aout hPre_Ain hDisj_A hBdry_pre
      obtain ⟨g₁, hg₁⟩ :=
        oriented_tri_surf_bdry_cycles_and_genus_parity K₁ A_out A_in
          hK₁_ne hOri₁ hConn₁ hClosed_Aout hClosed_Ain hNe_Aout hNe_Ain
          hPre_Aout hPre_Ain hDisj_A hBdry₁
      have hChi_K₂_nonneg : 0 ≤ annNegTwoChi K₂ := by
        by_contra hNeg
        have hK₂_le_neg4 : annNegTwoChi K₂ ≤ -4 := by omega
        obtain ⟨D_rem, hDrem_ne, hOri_Drem, hConn_Drem, hPerm_Drem, hSub_Drem_S, hChi_Drem⟩ :=
          hRem₂ hBdry₂
        have hDrem_le_neg2 : annNegTwoChi D_rem ≤ -2 := by omega
        have hNull_Drem : IsNullhomotopicLoopIn (annSurfCarrier D_rem) (compPolyLoop P₂) :=
          single_bdry_remnant_le_neg_two_contracts_bdry_loop
            comb_disk2_square_pl_param D_rem P₂
            hDrem_ne hOri_Drem hConn_Drem hLen₂ hNodup₂ hPerm_Drem hDrem_le_neg2
        rcases hNull_Drem with ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
        exact hEss₂ ⟨H, hCont_H, fun s hs t ht => hSub_Drem_S (hMaps_H s hs t ht), hEnd_H, hPer_H⟩
      exact ⟨K₁, hSurf₁, by omega⟩

    rcases hSplitA hPre_Aout Set.subset_union_left with hOut_pos | hOut_neg
    · rcases hSplitA hPre_Ain Set.subset_union_right with hIn_pos | hIn_neg
      · 
        have hBdry_pos_eq : annBdryCarrier K_pos = A_out ∪ A_in := by
          apply Set.Subset.antisymm
          · rw [hA_union_bdry]; exact Set.subset_union_left
          · exact Set.union_subset hOut_pos hIn_pos
        have hBdry_neg_empty : annBdryCarrier K_neg = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          have hx_u : x ∈ A_out ∪ A_in := by rw [hA_union_bdry]; exact Or.inr hx
          have hx_pos : x ∈ annBdryCarrier K_pos := by rwa [hBdry_pos_eq]
          exact Set.disjoint_left.mp hDisj_bdry hx_pos hx
        exact hFinishPair K_pos K_neg P_neg
          hSub_Kpos hKpos_ne hOri_Kpos hConn_Kpos hCl_pos hCl_neg hDisj_K hCarr_union
          hBdry_pos_eq hBdry_neg_empty hChi_add hLen_Pneg hNodup_Pneg hEss_Pneg hRem_neg
      · 
        exfalso
        have hBdry_pos_out : annBdryCarrier K_pos = A_out := by
          apply Set.Subset.antisymm
          · intro x hx
            have hx_u : x ∈ A_out ∪ A_in := by rw [hA_union_bdry]; exact Or.inl hx
            rcases hx_u with hx_out | hx_in
            · exact hx_out
            · exact False.elim (Set.disjoint_left.mp hDisj_bdry hx (hIn_neg hx_in))
          · exact hOut_pos
        exact no_single_bdry_surf_retract_to_addCircle K_pos A_out ψ
          hKpos_ne hOri_Kpos hClosed_Aout hNe_Aout hPre_Aout hBdry_pos_out hCont_ψ_pos hBij_ψ_Aout
    · rcases hSplitA hPre_Ain Set.subset_union_right with hIn_pos | hIn_neg
      · 
        exfalso
        have hBdry_pos_in : annBdryCarrier K_pos = A_in := by
          apply Set.Subset.antisymm
          · intro x hx
            have hx_u : x ∈ A_out ∪ A_in := by rw [hA_union_bdry]; exact Or.inl hx
            rcases hx_u with hx_out | hx_in
            · exact False.elim (Set.disjoint_left.mp hDisj_bdry hx (hOut_neg hx_out))
            · exact hx_in
          · exact hIn_pos
        exact no_single_bdry_surf_retract_to_addCircle K_pos A_in ψ
          hKpos_ne hOri_Kpos hClosed_Ain hNe_Ain hPre_Ain hBdry_pos_in hCont_ψ_pos hBij_ψ_Ain
      · 
        have hBdry_neg_eq : annBdryCarrier K_neg = A_out ∪ A_in := by
          apply Set.Subset.antisymm
          · rw [hA_union_bdry]; exact Set.subset_union_right
          · exact Set.union_subset hOut_neg hIn_neg
        have hBdry_pos_empty : annBdryCarrier K_pos = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          have hx_u : x ∈ A_out ∪ A_in := by rw [hA_union_bdry]; exact Or.inl hx
          have hx_neg : x ∈ annBdryCarrier K_neg := by rwa [hBdry_neg_eq]
          exact Set.disjoint_left.mp hDisj_bdry hx hx_neg
        exact hFinishPair K_neg K_pos P_pos
          hSub_Kneg hKneg_ne hOri_Kneg hConn_Kneg hCl_neg hCl_pos hDisj_K.symm
          (by rw [hCarr_union, Set.union_comm])
          hBdry_neg_eq hBdry_pos_empty (by linarith) hLen_Ppos hNodup_Ppos hEss_Ppos hRem_pos

