import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part83
import Submission.ConwayDiagram.TorusShell.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem proper_piecewise_affine_retraction_approximation (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in Φ_ret J_inc : R3 → R3)
    (K₂ : ℝ × R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hCont_ret : ContinuousOn Φ_ret (V_out \ O_sub))
    (hMaps_ret : Set.MapsTo Φ_ret (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hProp_out : ∀ y ∈ V_out \ O_sub, Φ_ret y ∈ plTorusBdry (1 / 2) ↔ y ∈ V_out \ O_in)
    (hProp_in : ∀ y ∈ V_out \ O_sub, Φ_ret y ∈ plTorusBdry (1 / 4) ↔ y ∈ N_in \ O_sub)
    (hInv_out : ∀ u ∈ plTorusBdry (1 / 2), Φ_ret (b_out u) = u)
    (hInv_in : ∀ v ∈ plTorusBdry (1 / 4), Φ_ret (b_in v) = v)
    (hCont_inc : ContinuousOn J_inc (plTorusShell (1 / 4) (1 / 2)))
    (hMaps_inc : Set.MapsTo J_inc (plTorusShell (1 / 4) (1 / 2)) (V_out \ O_sub))
    (hCont_K2 : ContinuousOn K₂ (Set.Icc (0 : ℝ) 1 ×ˢ (V_out \ O_sub)))
    (hMaps_K2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ V_out \ O_sub, K₂ (t, y) ∈ V_out \ O_sub)
    (hEnd_K2 : ∀ y ∈ V_out \ O_sub, K₂ (0, y) = J_inc (Φ_ret y) ∧ K₂ (1, y) = y) :
    ∃ Φ_PA : R3 → R3,
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_PA ∧
      Set.MapsTo Φ_PA (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 2) ↔ y ∈ V_out \ O_in) ∧
      (∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 4) ↔ y ∈ N_in \ O_sub) ∧
      (∀ u ∈ plTorusBdry (1 / 2), Φ_PA (b_out u) = u) ∧
      (∀ v ∈ plTorusBdry (1 / 4), Φ_PA (b_in v) = v) ∧
      IsPreconnected (V_out \ O_sub) ∧
      (∀ γ : ℝ → R3,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (V_out \ O_sub) →
        IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_PA ∘ γ) →
        IsNullhomotopicLoopIn (V_out \ O_sub) γ) :=
by
  classical
  
  let W : Set R3 := V_out \ O_sub
  let T_out : Set R3 := V_out \ O_in
  let T_in : Set R3 := N_in \ O_sub
  let C_out : Set R3 := b_out '' plTorusShell (1 / 2) (3 / 4)
  let S_std : Set R3 := plTorusShell (1 / 4) (1 / 2)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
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
  have hCompactTorus : ∀ r : ℝ, 0 ≤ r → IsCompact (plSolidTorus r) := by
    intro r _
    have hClosed : IsClosed (plSolidTorus r) :=
      isClosed_le hCont_dist continuous_const
    refine IsCompact.of_isClosed_subset (hCompactCube (2 + r)) hClosed ?_
    intro x hx i
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ r := hx
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ r := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ r := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 2 + r := by linarith [(abs_le.mp h1).2]
    fin_cases i
    · change |x 0| ≤ 2 + r; exact le_trans (le_max_left _ _) hm
    · change |x 1| ≤ 2 + r; exact le_trans (le_max_right _ _) hm
    · change |x 2| ≤ 2 + r; linarith
  have hCompactShell : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → IsCompact (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₂
    have hClosed : IsClosed (plTorusShell r₁ r₂) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactTorus r₂ hr₂) hClosed ?_
    intro x hx
    exact hx.2

  have hComp_S34 : IsCompact (plTorusShell (1 / 2) (3 / 4)) :=
    hCompactShell (1 / 2) (3 / 4) (by norm_num)
  have hComp_T14 : IsCompact (plSolidTorus (1 / 4)) :=
    hCompactTorus (1 / 4) (by norm_num)
  have hComp_Cout : IsCompact C_out :=
    hComp_S34.image_of_continuousOn hPA_out.1
  have hClosed_Cout : IsClosed C_out := hComp_Cout.isClosed
  have hComp_Nin : IsCompact N_in :=
    hImg_in ▸ hComp_T14.image_of_continuousOn hPA_in.1
  have hClosed_Nin : IsClosed N_in := hComp_Nin.isClosed
  have hComp_CN : IsCompact (C_out ∪ N_in) := hComp_Cout.union hComp_Nin
  have hComp_W : IsCompact W := hComp_V.diff hOpen_Osub

  let u_out0 : R3 := BraidClosure.mkR3 (5 / 2) 0 0
  have hu_out0_bdry : u_out0 ∈ plTorusBdry (1 / 2) := by
    change max (|max (|u_out0 0|) (|u_out0 1|) - 2|) (|u_out0 2|) = 1 / 2
    simp [u_out0, BraidClosure.mkR3]
    norm_num
  have hSub_bdry12_34 : plTorusBdry (1 / 2) ⊆ plTorusShell (1 / 2) (3 / 4) := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨le_of_eq hd.symm, by linarith⟩
  have hSub_bdry14_14 : plTorusBdry (1 / 4) ⊆ plSolidTorus (1 / 4) :=
    fun _ hv => le_of_eq hv
  have hSub_bdry12_12 : plTorusBdry (1 / 2) ⊆ S_std := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨by linarith, le_of_eq hd⟩
  have hSub_bdry14_12 : plTorusBdry (1 / 4) ⊆ S_std := by
    intro v hv
    have hd : plTorusDist v = 1 / 4 := hv
    exact ⟨le_of_eq hd.symm, by linarith⟩

  let v_in0 : R3 := BraidClosure.mkR3 (9 / 4) 0 0
  have hv_in0_bdry : v_in0 ∈ plTorusBdry (1 / 4) := by
    change max (|max (|v_in0 0|) (|v_in0 1|) - 2|) (|v_in0 2|) = 1 / 4
    simp [v_in0, BraidClosure.mkR3]
    norm_num

  have hSub_Osub_Oin : O_sub ⊆ O_in := Set.Subset.trans hSub_Osub hSub_Nin
  have hSub_Tout_W : T_out ⊆ W :=
    fun _ hy => ⟨hy.1, fun hsub => hy.2 (hSub_Osub_Oin hsub)⟩
  have hSub_Tin_W : T_in ⊆ W :=
    fun _ hy => ⟨hSub_Oin (hSub_Nin hy.1), hy.2⟩

  have hNonempty_Cout : C_out.Nonempty :=
    ⟨b_out u_out0, Set.mem_image_of_mem _ (hSub_bdry12_34 hu_out0_bdry)⟩
  have hNonempty_Nin : N_in.Nonempty :=
    ⟨b_in v_in0, hImg_in ▸ Set.mem_image_of_mem _ (hSub_bdry14_14 hv_in0_bdry)⟩
  have hNonempty_CN : (C_out ∪ N_in).Nonempty :=
    hNonempty_Cout.mono Set.subset_union_left
  have hNonempty_W : W.Nonempty := by
    refine ⟨b_out u_out0, hSub_Tout_W ?_⟩
    dsimp only [T_out]
    rw [hBdry_out]
    exact Set.mem_image_of_mem _ hu_out0_bdry

  have hDisj_CN : Disjoint C_out N_in := by
    rw [Set.disjoint_left]
    rintro y ⟨u, hu_34, rfl⟩ hy_Nin
    have hy_Oin : b_out u ∈ O_in := hSub_Nin hy_Nin
    have hy_Vout : b_out u ∈ V_out := hSub_Oin hy_Oin
    by_cases hu_bdry : u ∈ plTorusBdry (1 / 2)
    · have hy_Tout : b_out u ∈ V_out \ O_in := by
        rw [hBdry_out]
        exact Set.mem_image_of_mem _ hu_bdry
      exact hy_Tout.2 hy_Oin
    · exact Set.disjoint_left.mp hDisj_out hy_Vout
        (Set.mem_image_of_mem _ ⟨hu_34, hu_bdry⟩)
  have hDisj_intCN : Disjoint (interior C_out) (interior N_in) :=
    hDisj_CN.mono interior_subset interior_subset

  have hInter_out : W ∩ C_out = T_out := by
    ext y
    constructor
    · rintro ⟨hy_W, ⟨u, hu_34, rfl⟩⟩
      by_cases hu_bdry : u ∈ plTorusBdry (1 / 2)
      · rw [show T_out = V_out \ O_in from rfl, hBdry_out]
        exact Set.mem_image_of_mem _ hu_bdry
      · exfalso
        exact Set.disjoint_left.mp hDisj_out hy_W.1
          (Set.mem_image_of_mem _ ⟨hu_34, hu_bdry⟩)
    · intro hy_Tout
      refine ⟨hSub_Tout_W hy_Tout, ?_⟩
      have hy_img : y ∈ b_out '' plTorusBdry (1 / 2) := hBdry_out ▸ hy_Tout
      exact Set.image_mono hSub_bdry12_34 hy_img

  have hInter_in : W ∩ N_in = T_in := by
    ext y
    constructor
    · rintro ⟨⟨_, hy_nsub⟩, hy_Nin⟩
      exact ⟨hy_Nin, hy_nsub⟩
    · intro hy_Tin
      exact ⟨hSub_Tin_W hy_Tin, hy_Tin.1⟩

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx
      rw [hP₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx
      rw [hP₂.2.2]
      exact ⟨H, h2, hx⟩

  have hMax_lip : ∀ x₁ y₁ x₂ y₂ : ℝ,
      |max x₁ y₁ - max x₂ y₂| ≤ max (|x₁ - x₂|) (|y₁ - y₂|) := by
    intro x₁ y₁ x₂ y₂
    have h1 : |x₁ - x₂| ≤ max (|x₁ - x₂|) (|y₁ - y₂|) := le_max_left _ _
    have h2 : |y₁ - y₂| ≤ max (|x₁ - x₂|) (|y₁ - y₂|) := le_max_right _ _
    rcases abs_le.mp h1 with ⟨h1a, h1b⟩
    rcases abs_le.mp h2 with ⟨h2a, h2b⟩
    refine abs_le.mpr ?_
    rcases le_total x₁ y₁ with hxy₁ | hxy₁ <;> rcases le_total x₂ y₂ with hxy₂ | hxy₂
    · rw [max_eq_right hxy₁, max_eq_right hxy₂]; constructor <;> linarith
    · rw [max_eq_right hxy₁, max_eq_left hxy₂]; constructor <;> linarith
    · rw [max_eq_left hxy₁, max_eq_right hxy₂]; constructor <;> linarith
    · rw [max_eq_left hxy₁, max_eq_left hxy₂]; constructor <;> linarith

  have hDist_lip : ∀ a b : R3,
      |plTorusDist a - plTorusDist b| ≤
        max (|a 0 - b 0|) (max (|a 1 - b 1|) (|a 2 - b 2|)) := by
    intro a b
    let Ma : ℝ := max (|a 0|) (|a 1|)
    let Mb : ℝ := max (|b 0|) (|b 1|)
    have hM : |Ma - Mb| ≤ max (|a 0 - b 0|) (|a 1 - b 1|) := by
      calc |Ma - Mb|
          ≤ max (abs (|a 0| - |b 0|)) (abs (|a 1| - |b 1|)) := hMax_lip _ _ _ _
        _ ≤ max (|a 0 - b 0|) (|a 1 - b 1|) :=
            max_le_max (abs_abs_sub_abs_le (a 0) (b 0)) (abs_abs_sub_abs_le (a 1) (b 1))
    have hRad : abs (|Ma - 2| - |Mb - 2|) ≤ |Ma - Mb| := by
      calc abs (|Ma - 2| - |Mb - 2|)
          ≤ |(Ma - 2) - (Mb - 2)| := abs_abs_sub_abs_le _ _
        _ = |Ma - Mb| := by ring_nf
    calc |plTorusDist a - plTorusDist b|
        = |max (|Ma - 2|) (|a 2|) - max (|Mb - 2|) (|b 2|)| := rfl
      _ ≤ max (abs (|Ma - 2| - |Mb - 2|)) (abs (|a 2| - |b 2|)) := hMax_lip _ _ _ _
      _ ≤ max (|Ma - Mb|) (|a 2 - b 2|) :=
          max_le_max hRad (abs_abs_sub_abs_le (a 2) (b 2))
      _ ≤ max (max (|a 0 - b 0|) (|a 1 - b 1|)) (|a 2 - b 2|) :=
          max_le_max hM le_rfl
      _ = max (|a 0 - b 0|) (max (|a 1 - b 1|) (|a 2 - b 2|)) := max_assoc _ _ _

  
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec, hMcShane⟩ :=
    global_pa_lattice_and_mcshane_approx
  obtain ⟨hCollarInv, hFarkasDom⟩ :=
    farkas_pa_extension_and_collar_inverse
  obtain ⟨hSnap_shell, hSnap_id, hSnap_cont⟩ :=
    snap_shell_identities_and_continuity

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    have h := hGPA_aff 0 c
    simpa only [inner_zero_left, zero_add] using h
  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.2
  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    have h := hGPA_smul (-1) f hf
    simpa only [neg_one_mul] using h
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) (-f x)) := by
      funext x
      exact abs_eq_max_neg
    rw [hEq]
    exact hGPA_max hf (hGPA_neg hf)
  have hGPA_plScale : ∀ {fM fM' ft : R3 → ℝ},
      IsGlobalPA fM → IsGlobalPA fM' → IsGlobalPA ft →
      IsGlobalPA (fun x => plScaleCoord (fM x) (fM' x) (ft x)) := by
    intro fM fM' ft hM hM' ht
    unfold plScaleCoord
    have htp := hGPA_max (hGPA_const 0) ht
    have htm := hGPA_max (hGPA_const 0) (hGPA_neg ht)
    have hL := hGPA_max (hGPA_const 0)
      (hGPA_min (hGPA_smul 4 _ htp) (hGPA_sub (hGPA_add htp hM') hM))
    have hR := hGPA_max (hGPA_const 0)
      (hGPA_min (hGPA_smul 4 _ htm) (hGPA_sub (hGPA_add htm hM') hM))
    exact hGPA_sub hL hR

  have hCellDist : ∀ H : PolyCell3,
      IsGlobalPA (cellDist H) ∧
      (∀ x : R3, 0 ≤ cellDist H x) ∧
      (∀ x : R3, cellDist H x = 0 ↔ x ∈ polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      refine ⟨hGPA_const 0, fun _ => le_rfl, fun x => ?_⟩
      simp [cellDist, polyCellSet]
    | cons p ps ih =>
      have hp_aff : IsGlobalPA (fun x : R3 => inner ℝ p.1 x - p.2) := by
        have h := hGPA_aff p.1 (-p.2)
        simpa only [sub_eq_add_neg] using h
      have hGPA_cons : IsGlobalPA (cellDist (p :: ps)) :=
        hGPA_max hp_aff ih.1
      refine ⟨hGPA_cons, fun x => le_trans (ih.2.1 x) (le_max_right _ _), fun x => ?_⟩
      change max (inner ℝ p.1 x - p.2) (cellDist ps x) = 0 ↔ x ∈ polyCellSet (p :: ps)
      constructor
      · intro h0 q hq
        have hp_le : inner ℝ p.1 x - p.2 ≤ 0 := by
          linarith [le_max_left (inner ℝ p.1 x - p.2) (cellDist ps x)]
        have hps_le : cellDist ps x ≤ 0 := by
          linarith [le_max_right (inner ℝ p.1 x - p.2) (cellDist ps x)]
        have hps_zero : cellDist ps x = 0 := le_antisymm hps_le (ih.2.1 x)
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · linarith
        · exact (ih.2.2 x).mp hps_zero q hq_ps
      · intro hx
        have hp_le : inner ℝ p.1 x - p.2 ≤ 0 := by
          linarith [hx p List.mem_cons_self]
        have hps_mem : x ∈ polyCellSet ps :=
          fun q hq => hx q (List.mem_cons_of_mem _ hq)
        rw [(ih.2.2 x).mpr hps_mem]
        exact max_eq_right hp_le

  have hFoldMin : ∀ {α : Type} (g : α → R3 → ℝ) (a₀ : α) (as : List α),
      (∀ a ∈ a₀ :: as, IsGlobalPA (g a)) →
      let m : R3 → ℝ := as.foldr (fun a acc x => min (g a x) (acc x)) (g a₀)
      IsGlobalPA m ∧
      (∀ x : R3, ∀ a ∈ a₀ :: as, m x ≤ g a x) ∧
      (∀ x : R3, ∃ a ∈ a₀ :: as, m x = g a x) := by
    intro α g a₀ as
    induction as with
    | nil =>
      intro hg
      refine ⟨hg a₀ List.mem_cons_self, ?_, ?_⟩
      · intro x a ha
        rcases List.mem_singleton.mp ha with rfl
        exact le_rfl
      · intro x
        exact ⟨a₀, List.mem_cons_self, rfl⟩
    | cons a₁ tail ih =>
      intro hg
      have hg_sub : ∀ a ∈ a₀ :: tail, IsGlobalPA (g a) := by
        intro a ha
        rcases List.mem_cons.mp ha with ha_eq | htail
        · rw [ha_eq]
          exact hg a₀ List.mem_cons_self
        · exact hg a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail))
      obtain ⟨hGPA_tail, hLe_tail, hEx_tail⟩ := ih hg_sub
      have ha₁_mem : a₁ ∈ a₀ :: a₁ :: tail :=
        List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨hGPA_min (hg a₁ ha₁_mem) hGPA_tail, ?_, ?_⟩
      · intro x a ha
        change min (g a₁ x) (tail.foldr (fun b acc y => min (g b y) (acc y)) (g a₀) x) ≤ g a x
        rcases List.mem_cons.mp ha with ha_eq | ha_rest
        · rw [ha_eq]
          exact le_trans (min_le_right _ _) (hLe_tail x a₀ List.mem_cons_self)
        · rcases List.mem_cons.mp ha_rest with rfl | ha_tail
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _)
              (hLe_tail x a (List.mem_cons_of_mem _ ha_tail))
      · intro x
        let m_tail := tail.foldr (fun b acc y => min (g b y) (acc y)) (g a₀)
        change ∃ a ∈ a₀ :: a₁ :: tail, min (g a₁ x) (m_tail x) = g a x
        rcases min_choice (g a₁ x) (m_tail x) with hmin₁ | hmin₂
        · exact ⟨a₁, ha₁_mem, hmin₁⟩
        · obtain ⟨a, ha, ha_eq⟩ := hEx_tail x
          have ha_full : a ∈ a₀ :: a₁ :: tail := by
            rcases List.mem_cons.mp ha with rfl | htail
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)
          exact ⟨a, ha_full, hmin₂.trans ha_eq⟩

  have hPenaltyExt : ∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ (d_K f₀ f₁ f₂ : R3 → ℝ),
        IsGlobalPA d_K ∧ IsGlobalPA f₀ ∧ IsGlobalPA f₁ ∧ IsGlobalPA f₂ ∧
        (∀ x : R3, 0 ≤ d_K x) ∧
        (∀ x : R3, d_K x = 0 ↔ x ∈ K) ∧
        (∀ y ∈ K, BraidClosure.mkR3 (f₀ y) (f₁ y) (f₂ y) = F y) := by
    intro K F hComp_K hNe_K hPA_F
    obtain ⟨cells_b, M, w, c, hNe_cells, _, hK_eq, hFarkas⟩ :=
      hFarkasDom K F hComp_K hNe_K hPA_F
    cases cells_b with
    | nil => exact absurd rfl hNe_cells
    | cons H_hd H_tl =>
      let d_K : R3 → ℝ :=
        H_tl.foldr (fun H acc x => min (cellDist H x) (acc x)) (cellDist H_hd)
      obtain ⟨hGPA_dK, hLe_dK, hEx_dK⟩ :=
        hFoldMin cellDist H_hd H_tl (fun H _ => (hCellDist H).1)
      let g_pen : Fin 3 → PolyCell3 → R3 → ℝ :=
        fun i H x => inner ℝ (w i H) x + c i H + M * cellDist H x
      have hGPA_gpen : ∀ (i : Fin 3) (H : PolyCell3), IsGlobalPA (g_pen i H) :=
        fun i H => hGPA_add (hGPA_aff (w i H) (c i H)) (hGPA_smul M _ (hCellDist H).1)
      let f_ext : Fin 3 → R3 → ℝ :=
        fun i => H_tl.foldr (fun H acc x => min (g_pen i H x) (acc x)) (g_pen i H_hd)
      have hFold_f : ∀ i : Fin 3,
          IsGlobalPA (f_ext i) ∧
          (∀ x : R3, ∀ H ∈ H_hd :: H_tl, f_ext i x ≤ g_pen i H x) ∧
          (∀ x : R3, ∃ H ∈ H_hd :: H_tl, f_ext i x = g_pen i H x) :=
        fun i => hFoldMin (g_pen i) H_hd H_tl (fun H _ => hGPA_gpen i H)
      refine ⟨d_K, f_ext 0, f_ext 1, f_ext 2,
        hGPA_dK, (hFold_f 0).1, (hFold_f 1).1, (hFold_f 2).1, ?_, ?_, ?_⟩
      · intro x
        obtain ⟨H, _, hEq⟩ := hEx_dK x
        dsimp only [d_K]
        rw [hEq]
        exact (hCellDist H).2.1 x
      · intro x
        constructor
        · intro hd0
          obtain ⟨H, hH, hEq⟩ := hEx_dK x
          have hcd0 : cellDist H x = 0 := hEq.symm.trans hd0
          rw [hK_eq]
          exact ⟨H, hH, ((hCellDist H).2.2 x).mp hcd0⟩
        · intro hxK
          rw [hK_eq] at hxK
          rcases hxK with ⟨H, hH, hxH⟩
          have hcd0 : cellDist H x = 0 := ((hCellDist H).2.2 x).mpr hxH
          have hle : d_K x ≤ 0 := hcd0 ▸ hLe_dK x H hH
          obtain ⟨H', _, hEq'⟩ := hEx_dK x
          have hge : 0 ≤ d_K x := by
            dsimp only [d_K]
            rw [hEq']
            exact (hCellDist H').2.1 x
          exact le_antisymm hle hge
      · intro y hyK
        have hCoord : ∀ i : Fin 3, f_ext i y = F y i := by
          intro i
          obtain ⟨hDom, H₀, hH₀, hcd0, hEq0⟩ := hFarkas i y hyK
          obtain ⟨H₁, hH₁, hEx₁⟩ := (hFold_f i).2.2 y
          have hlo : F y i ≤ f_ext i y := hEx₁ ▸ hDom H₁ hH₁
          have hhi : f_ext i y ≤ F y i := by
            calc f_ext i y
                ≤ g_pen i H₀ y := (hFold_f i).2.1 y H₀ hH₀
              _ = inner ℝ (w i H₀) y + c i H₀ + M * 0 := by rw [← hcd0]
              _ = F y i := by rw [mul_zero, add_zero, hEq0]
          exact le_antisymm hhi hlo
        ext i
        fin_cases i
        · exact hCoord 0
        · exact hCoord 1
        · exact hCoord 2

  obtain ⟨B_out_inv, hPA_out_inv, hLeft_out_inv, _⟩ :=
    hCollarInv (plTorusShell (1 / 2) (3 / 4)) b_out hComp_S34 hPA_out hInj_out
  obtain ⟨B_in_inv, hPA_in_inv_raw, hLeft_in_inv, _⟩ :=
    hCollarInv (plSolidTorus (1 / 4)) b_in hComp_T14 hPA_in hInj_in
  have hPA_in_inv : IsPiecewiseAffineMapOn N_in B_in_inv := by
    rwa [hImg_in] at hPA_in_inv_raw

  let B_bdry : R3 → R3 := fun y =>
    if y ∈ C_out then B_out_inv y else B_in_inv y
  have hEq_Bbdry_out : Set.EqOn B_bdry B_out_inv C_out := by
    intro y hy
    dsimp only [B_bdry]
    simp only [hy, ↓reduceIte]
  have hEq_Bbdry_in : Set.EqOn B_bdry B_in_inv N_in := by
    intro y hy
    have hnot : y ∉ C_out := fun hc => Set.disjoint_left.mp hDisj_CN hc hy
    dsimp only [B_bdry]
    simp only [hnot, ↓reduceIte]
  have hPA_Bbdry : IsPiecewiseAffineMapOn (C_out ∪ N_in) B_bdry :=
    hPastePA hClosed_Cout hClosed_Nin hDisj_intCN
      hPA_out_inv hPA_in_inv hEq_Bbdry_out hEq_Bbdry_in

  obtain ⟨d_out, _, _, _, hGPA_dout, _, _, _, hNonneg_dout, hZero_dout, _⟩ :=
    hPenaltyExt C_out B_out_inv hComp_Cout hNonempty_Cout hPA_out_inv
  obtain ⟨d_in, _, _, _, hGPA_din, _, _, _, hNonneg_din, hZero_din, _⟩ :=
    hPenaltyExt N_in B_in_inv hComp_Nin hNonempty_Nin hPA_in_inv
  obtain ⟨_, b₀, b₁, b₂, _, hGPA_b0, hGPA_b1, hGPA_b2, _, _, hEq_Bhat_CN⟩ :=
    hPenaltyExt (C_out ∪ N_in) B_bdry hComp_CN hNonempty_CN hPA_Bbdry

  let B_hat : R3 → R3 := fun x => BraidClosure.mkR3 (b₀ x) (b₁ x) (b₂ x)
  have hBhat_out_bdry : ∀ u ∈ plTorusBdry (1 / 2), B_hat (b_out u) = u := by
    intro u hu
    have hu_34 : u ∈ plTorusShell (1 / 2) (3 / 4) := hSub_bdry12_34 hu
    have hy_Cout : b_out u ∈ C_out := Set.mem_image_of_mem _ hu_34
    rw [show B_hat (b_out u) = BraidClosure.mkR3 (b₀ (b_out u)) (b₁ (b_out u)) (b₂ (b_out u)) from rfl,
      hEq_Bhat_CN (b_out u) (Or.inl hy_Cout),
      hEq_Bbdry_out hy_Cout,
      hLeft_out_inv u hu_34]
  have hBhat_in_bdry : ∀ v ∈ plTorusBdry (1 / 4), B_hat (b_in v) = v := by
    intro v hv
    have hv_14 : v ∈ plSolidTorus (1 / 4) := hSub_bdry14_14 hv
    have hy_Nin : b_in v ∈ N_in := hImg_in ▸ Set.mem_image_of_mem _ hv_14
    rw [show B_hat (b_in v) = BraidClosure.mkR3 (b₀ (b_in v)) (b₁ (b_in v)) (b₂ (b_in v)) from rfl,
      hEq_Bhat_CN (b_in v) (Or.inr hy_Nin),
      hEq_Bbdry_in hy_Nin,
      hLeft_in_inv v hv_14]
  have hBhat_eq_ret : ∀ y ∈ T_out ∪ T_in, B_hat y = Φ_ret y := by
    rintro y (hy_out | hy_in)
    · rw [show T_out = V_out \ O_in from rfl, hBdry_out] at hy_out
      rcases hy_out with ⟨u, hu, rfl⟩
      rw [hBhat_out_bdry u hu, hInv_out u hu]
    · rw [show T_in = N_in \ O_sub from rfl, hBdry_in] at hy_in
      rcases hy_in with ⟨v, hv, rfl⟩
      rw [hBhat_in_bdry v hv, hInv_in v hv]

  let d_bdry : R3 → ℝ := fun x => min (d_out x) (d_in x)
  have hGPA_dbdry : IsGlobalPA d_bdry := hGPA_min hGPA_dout hGPA_din
  have hNonneg_dbdry : ∀ x : R3, 0 ≤ d_bdry x :=
    fun x => le_min (hNonneg_dout x) (hNonneg_din x)
  have hZero_dbdry_W : ∀ y ∈ W, d_bdry y = 0 ↔ y ∈ T_out ∪ T_in := by
    intro y hyW
    constructor
    · intro hd0
      rcases min_choice (d_out y) (d_in y) with h1 | h2
      · have h0 : d_out y = 0 := h1.symm.trans hd0
        have hy_Cout : y ∈ C_out := (hZero_dout y).mp h0
        have hy_Tout : y ∈ T_out := hInter_out ▸ ⟨hyW, hy_Cout⟩
        exact Or.inl hy_Tout
      · have h0 : d_in y = 0 := h2.symm.trans hd0
        have hy_Nin : y ∈ N_in := (hZero_din y).mp h0
        have hy_Tin : y ∈ T_in := hInter_in ▸ ⟨hyW, hy_Nin⟩
        exact Or.inr hy_Tin
    · rintro (hy_Tout | hy_Tin)
      · have hy_Cout : y ∈ C_out := (hInter_out.symm ▸ hy_Tout).2
        have h0 : d_out y = 0 := (hZero_dout y).mpr hy_Cout
        exact le_antisymm (h0 ▸ min_le_left _ _) (hNonneg_dbdry y)
      · have hy_Nin : y ∈ N_in := (hInter_in.symm ▸ hy_Tin).2
        have h0 : d_in y = 0 := (hZero_din y).mpr hy_Nin
        exact le_antisymm (h0 ▸ min_le_right _ _) (hNonneg_dbdry y)

  let err_bdry : R3 → ℝ := fun y =>
    max (|b₀ y - Φ_ret y 0|) (max (|b₁ y - Φ_ret y 1|) (|b₂ y - Φ_ret y 2|))
  have hCont_err : ContinuousOn err_bdry W := by
    have hc0 : ContinuousOn (fun y => |b₀ y - Φ_ret y 0|) W :=
      (hGPA_b0.1.continuousOn.sub ((hCont_coord 0).comp_continuousOn hCont_ret)).abs
    have hc1 : ContinuousOn (fun y => |b₁ y - Φ_ret y 1|) W :=
      (hGPA_b1.1.continuousOn.sub ((hCont_coord 1).comp_continuousOn hCont_ret)).abs
    have hc2 : ContinuousOn (fun y => |b₂ y - Φ_ret y 2|) W :=
      (hGPA_b2.1.continuousOn.sub ((hCont_coord 2).comp_continuousOn hCont_ret)).abs
    have hc12 : ContinuousOn (fun y => max (|b₁ y - Φ_ret y 1|) (|b₂ y - Φ_ret y 2|)) W :=
      (continuous_fst.max continuous_snd).comp_continuousOn (hc1.prodMk hc2)
    exact (continuous_fst.max continuous_snd).comp_continuousOn (hc0.prodMk hc12)

  let K_far : Set R3 := {y ∈ W | (1 / 64 : ℝ) ≤ err_bdry y}
  have hComp_Kfar : IsCompact K_far := by
    have : CompactSpace W := isCompact_iff_compactSpace.mp hComp_W
    let S_sub : Set W := {z : W | (1 / 64 : ℝ) ≤ err_bdry z.val}
    have hCont_sub : Continuous (fun z : W => err_bdry z.val) :=
      hCont_err.comp_continuous continuous_subtype_val (fun z => z.2)
    have hClosed_sub : IsClosed S_sub := isClosed_le continuous_const hCont_sub
    have hEq_Kfar : K_far = Subtype.val '' S_sub := by
      ext y
      simp only [K_far, S_sub, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨hyW, herr⟩
        exact ⟨y, hyW, herr, rfl⟩
      · rintro ⟨z, hzW, herr, rfl⟩
        exact ⟨hzW, herr⟩
    rw [hEq_Kfar]
    exact hClosed_sub.isCompact.image continuous_subtype_val

  have hExists_μ₀ : ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ y ∈ W, d_bdry y < μ₀ → err_bdry y < 1 / 64 := by
    by_cases hNe_far : K_far.Nonempty
    · obtain ⟨y_min, hy_min, hMin⟩ :=
        hComp_Kfar.exists_isMinOn hNe_far hGPA_dbdry.1.continuousOn
      have hMin' : ∀ y ∈ K_far, d_bdry y_min ≤ d_bdry y := isMinOn_iff.mp hMin
      have hPos_min : 0 < d_bdry y_min := by
        rcases lt_or_eq_of_le (hNonneg_dbdry y_min) with hpos | hzero
        · exact hpos
        · exfalso
          have hy_bdry : y_min ∈ T_out ∪ T_in :=
            (hZero_dbdry_W y_min hy_min.1).mp hzero.symm
          have hBeq : B_hat y_min = Φ_ret y_min := hBhat_eq_ret y_min hy_bdry
          have hb0 : b₀ y_min = Φ_ret y_min 0 := congrArg (fun v : R3 => v 0) hBeq
          have hb1 : b₁ y_min = Φ_ret y_min 1 := congrArg (fun v : R3 => v 1) hBeq
          have hb2 : b₂ y_min = Φ_ret y_min 2 := congrArg (fun v : R3 => v 2) hBeq
          have herr0 : err_bdry y_min = 0 := by
            dsimp only [err_bdry]
            simp [hb0, hb1, hb2]
          have hge : (1 / 64 : ℝ) ≤ err_bdry y_min := hy_min.2
          linarith
      refine ⟨d_bdry y_min, hPos_min, ?_⟩
      intro y hyW hd_lt
      by_contra hge
      have hy_far : y ∈ K_far := ⟨hyW, not_lt.mp hge⟩
      linarith [hMin' y hy_far]
    · refine ⟨1, by norm_num, ?_⟩
      intro y hyW _
      by_contra hge
      exact hNe_far ⟨y, hyW, not_lt.mp hge⟩
  obtain ⟨μ₀, hμ₀_pos, hμ₀_margin⟩ := hExists_μ₀

  obtain ⟨ψ₀, ψ₁, ψ₂, hGPA_ψ0, hGPA_ψ1, hGPA_ψ2, hClose_ψ⟩ :=
    hMcShane W Φ_ret (1 / 64) hComp_W hCont_ret (by norm_num)

  let diff_ψb : R3 → ℝ := fun x =>
    max (|ψ₀ x - b₀ x|) (max (|ψ₁ x - b₁ x|) (|ψ₂ x - b₂ x|))
  have hCont_diff : Continuous diff_ψb :=
    (hGPA_ψ0.1.sub hGPA_b0.1).abs.max
      ((hGPA_ψ1.1.sub hGPA_b1.1).abs.max (hGPA_ψ2.1.sub hGPA_b2.1).abs)
  obtain ⟨y_max, _, hMax_diff⟩ :=
    hComp_W.exists_isMaxOn hNonempty_W hCont_diff.continuousOn
  have hMax_diff' : ∀ y ∈ W, diff_ψb y ≤ diff_ψb y_max := isMaxOn_iff.mp hMax_diff
  let M_diff : ℝ := max 0 (diff_ψb y_max)
  have hMdiff_nonneg : 0 ≤ M_diff := le_max_left _ _
  have hMdiff_bound : ∀ y ∈ W, diff_ψb y ≤ M_diff :=
    fun y hy => le_trans (hMax_diff' y hy) (le_max_right _ _)

  let C_lip : ℝ := 2 * (M_diff + 1) / μ₀
  have hClip_pos : 0 < C_lip := div_pos (by linarith) hμ₀_pos
  have hClip_nonneg : 0 ≤ C_lip := le_of_lt hClip_pos

  let clampFn : (R3 → ℝ) → (R3 → ℝ) → R3 → ℝ := fun bk ψk x =>
    max (bk x - C_lip * d_bdry x) (min (bk x + C_lip * d_bdry x) (ψk x))
  let u₀ : R3 → ℝ := clampFn b₀ ψ₀
  let u₁ : R3 → ℝ := clampFn b₁ ψ₁
  let u₂ : R3 → ℝ := clampFn b₂ ψ₂
  have hGPA_clamp : ∀ {bk ψk : R3 → ℝ}, IsGlobalPA bk → IsGlobalPA ψk →
      IsGlobalPA (clampFn bk ψk) := fun hbk hψk =>
    hGPA_max (hGPA_sub hbk (hGPA_smul C_lip _ hGPA_dbdry))
      (hGPA_min (hGPA_add hbk (hGPA_smul C_lip _ hGPA_dbdry)) hψk)
  have hGPA_u0 : IsGlobalPA u₀ := hGPA_clamp hGPA_b0 hGPA_ψ0
  have hGPA_u1 : IsGlobalPA u₁ := hGPA_clamp hGPA_b1 hGPA_ψ1
  have hGPA_u2 : IsGlobalPA u₂ := hGPA_clamp hGPA_b2 hGPA_ψ2

  let Φ_raw : R3 → R3 := fun x => BraidClosure.mkR3 (u₀ x) (u₁ x) (u₂ x)

  have hClamp_zero : ∀ b ψ : ℝ, max (b - 0) (min (b + 0) ψ) = b := by
    intro b ψ
    rw [sub_zero, add_zero]
    exact max_eq_left (min_le_left b ψ)
  have hClamp_between : ∀ (b ψ r : ℝ), 0 ≤ r →
      min b ψ ≤ max (b - r) (min (b + r) ψ) ∧
      max (b - r) (min (b + r) ψ) ≤ max b ψ := by
    intro b ψ r hr
    refine ⟨?_, ?_⟩
    · rcases le_total (b + r) ψ with hle | hge
      · rw [min_eq_left hle]
        exact le_trans (min_le_left b ψ) (le_trans (by linarith) (le_max_right _ _))
      · rw [min_eq_right hge]
        exact le_trans (min_le_right b ψ) (le_max_right _ _)
    · refine max_le (le_trans (by linarith) (le_max_left b ψ)) ?_
      exact le_trans (min_le_right _ _) (le_max_right b ψ)
  have hClamp_far : ∀ (b ψ r : ℝ), |ψ - b| ≤ r →
      max (b - r) (min (b + r) ψ) = ψ := by
    intro b ψ r hle
    rcases abs_le.mp hle with ⟨hlo, hhi⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

  have hRaw_bdry : ∀ y ∈ T_out ∪ T_in, Φ_raw y = B_hat y := by
    intro y hy
    have hyW : y ∈ W := by
      rcases hy with h1 | h2
      · exact hSub_Tout_W h1
      · exact hSub_Tin_W h2
    have hd0 : d_bdry y = 0 := (hZero_dbdry_W y hyW).mpr hy
    ext i
    fin_cases i
    · change max (b₀ y - C_lip * d_bdry y) (min (b₀ y + C_lip * d_bdry y) (ψ₀ y)) = b₀ y
      rw [hd0, mul_zero]; exact hClamp_zero _ _
    · change max (b₁ y - C_lip * d_bdry y) (min (b₁ y + C_lip * d_bdry y) (ψ₁ y)) = b₁ y
      rw [hd0, mul_zero]; exact hClamp_zero _ _
    · change max (b₂ y - C_lip * d_bdry y) (min (b₂ y + C_lip * d_bdry y) (ψ₂ y)) = b₂ y
      rw [hd0, mul_zero]; exact hClamp_zero _ _

  have hRaw_close : ∀ y ∈ W, ∀ i : Fin 3, |Φ_raw y i - Φ_ret y i| < 1 / 64 := by
    intro y hyW i
    have hψ0_err : |ψ₀ y - Φ_ret y 0| < 1 / 64 := hClose_ψ y hyW 0
    have hψ1_err : |ψ₁ y - Φ_ret y 1| < 1 / 64 := hClose_ψ y hyW 1
    have hψ2_err : |ψ₂ y - Φ_ret y 2| < 1 / 64 := hClose_ψ y hyW 2
    have hr_nonneg : 0 ≤ C_lip * d_bdry y := mul_nonneg hClip_nonneg (hNonneg_dbdry y)
    have hCoord : ∀ (b ψ φ : ℝ), |ψ - φ| < 1 / 64 → |ψ - b| ≤ M_diff →
        (d_bdry y < μ₀ → |b - φ| < 1 / 64) →
        |max (b - C_lip * d_bdry y) (min (b + C_lip * d_bdry y) ψ) - φ| < 1 / 64 := by
      intro b ψ φ hψφ hψb hbφ_near
      by_cases hnear : d_bdry y < μ₀ / 2
      · have hd_lt : d_bdry y < μ₀ := by linarith
        have hbφ : |b - φ| < 1 / 64 := hbφ_near hd_lt
        obtain ⟨hlo_c, hhi_c⟩ := hClamp_between b ψ (C_lip * d_bdry y) hr_nonneg
        rcases abs_lt.mp hbφ with ⟨hb_lo, hb_hi⟩
        rcases abs_lt.mp hψφ with ⟨hψ_lo, hψ_hi⟩
        have hmin_gt : φ - 1 / 64 < min b ψ := lt_min (by linarith) (by linarith)
        have hmax_lt : max b ψ < φ + 1 / 64 := max_lt (by linarith) (by linarith)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hd_ge : μ₀ / 2 ≤ d_bdry y := not_lt.mp hnear
        have hprod_ge : M_diff + 1 ≤ C_lip * d_bdry y := by
          have hμ_ne : μ₀ ≠ 0 := ne_of_gt hμ₀_pos
          calc M_diff + 1
              = (2 * (M_diff + 1) / μ₀) * (μ₀ / 2) := by field_simp [hμ_ne]
            _ ≤ C_lip * d_bdry y := mul_le_mul_of_nonneg_left hd_ge hClip_nonneg
        rw [hClamp_far b ψ (C_lip * d_bdry y) (by linarith)]
        exact hψφ
    have hdiff_le : diff_ψb y ≤ M_diff := hMdiff_bound y hyW
    have hd0_le : |ψ₀ y - b₀ y| ≤ M_diff := le_trans (le_max_left _ _) hdiff_le
    have hd1_le : |ψ₁ y - b₁ y| ≤ M_diff :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdiff_le)
    have hd2_le : |ψ₂ y - b₂ y| ≤ M_diff :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdiff_le)
    fin_cases i
    · exact hCoord (b₀ y) (ψ₀ y) (Φ_ret y 0) hψ0_err hd0_le
        (fun hd => lt_of_le_of_lt (le_max_left _ _) (hμ₀_margin y hyW hd))
    · exact hCoord (b₁ y) (ψ₁ y) (Φ_ret y 1) hψ1_err hd1_le
        (fun hd => lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
          (hμ₀_margin y hyW hd))
    · exact hCoord (b₂ y) (ψ₂ y) (Φ_ret y 2) hψ2_err hd2_le
        (fun hd => lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
          (hμ₀_margin y hyW hd))

  let r_raw : R3 → ℝ := fun x => plTorusDist (Φ_raw x)
  have hGPA_rraw : IsGlobalPA r_raw := by
    have hM := hGPA_max (hGPA_abs hGPA_u0) (hGPA_abs hGPA_u1)
    exact hGPA_max (hGPA_abs (hGPA_sub hM (hGPA_const 2))) (hGPA_abs hGPA_u2)
  have hRaw_dist_close : ∀ y ∈ W, |r_raw y - plTorusDist (Φ_ret y)| < 1 / 64 := by
    intro y hyW
    have hlip := hDist_lip (Φ_raw y) (Φ_ret y)
    have h0 := hRaw_close y hyW 0
    have h1 := hRaw_close y hyW 1
    have h2 := hRaw_close y hyW 2
    exact lt_of_le_of_lt hlip (max_lt h0 (max_lt h1 h2))
  have hRaw_in_shell18 : ∀ y ∈ W, Φ_raw y ∈ plTorusShell (1 / 8) (5 / 8) := by
    intro y hyW
    obtain ⟨hret_lo, hret_hi⟩ := hMaps_ret hyW
    rcases abs_lt.mp (hRaw_dist_close y hyW) with ⟨hd_lo, hd_hi⟩
    exact ⟨by linarith, by linarith⟩

  let δ_out : R3 → ℝ := fun x => min (1 / 128 : ℝ) (d_out x)
  let δ_in : R3 → ℝ := fun x => min (1 / 128 : ℝ) (d_in x)
  let ρ_PA : R3 → ℝ := fun x =>
    max ((1 / 4 : ℝ) + δ_in x) (min ((1 / 2 : ℝ) - δ_out x) (r_raw x))
  have hGPA_δout : IsGlobalPA δ_out := hGPA_min (hGPA_const (1 / 128)) hGPA_dout
  have hGPA_δin : IsGlobalPA δ_in := hGPA_min (hGPA_const (1 / 128)) hGPA_din
  have hGPA_ρ : IsGlobalPA ρ_PA :=
    hGPA_max (hGPA_add (hGPA_const (1 / 4)) hGPA_δin)
      (hGPA_min (hGPA_sub (hGPA_const (1 / 2)) hGPA_δout) hGPA_rraw)

  have hδout_bounds : ∀ x : R3, 0 ≤ δ_out x ∧ δ_out x ≤ 1 / 128 :=
    fun x => ⟨le_min (by norm_num) (hNonneg_dout x), min_le_left _ _⟩
  have hδin_bounds : ∀ x : R3, 0 ≤ δ_in x ∧ δ_in x ≤ 1 / 128 :=
    fun x => ⟨le_min (by norm_num) (hNonneg_din x), min_le_left _ _⟩
  have hδout_zero_iff : ∀ x : R3, δ_out x = 0 ↔ x ∈ C_out := by
    intro x
    constructor
    · intro h0
      rcases min_choice (1 / 128 : ℝ) (d_out x) with hc | hd
      · linarith
      · exact (hZero_dout x).mp (hd.symm.trans h0)
    · intro hx
      dsimp only [δ_out]
      rw [(hZero_dout x).mpr hx]
      exact min_eq_right (by norm_num)
  have hδin_zero_iff : ∀ x : R3, δ_in x = 0 ↔ x ∈ N_in := by
    intro x
    constructor
    · intro h0
      rcases min_choice (1 / 128 : ℝ) (d_in x) with hc | hd
      · linarith
      · exact (hZero_din x).mp (hd.symm.trans h0)
    · intro hx
      dsimp only [δ_in]
      rw [(hZero_din x).mpr hx]
      exact min_eq_right (by norm_num)

  have hρ_Icc : ∀ x : R3, ρ_PA x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    intro x
    obtain ⟨hdo0, hdo1⟩ := hδout_bounds x
    obtain ⟨hdi0, hdi1⟩ := hδin_bounds x
    refine ⟨le_trans (by linarith) (le_max_left _ _), ?_⟩
    exact max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))

  let Φ_PA : R3 → R3 := fun x => snapShell (Φ_raw x) (ρ_PA x)

  have hPA_Φ : IsPiecewiseAffineMapOn W Φ_PA := by
    let M_fn : R3 → ℝ := fun x => max (|u₀ x|) (|u₁ x|)
    let w₁_fn : R3 → ℝ := fun x => M_fn x - 2
    let w₂_fn : R3 → ℝ := u₂
    let d_fn : R3 → ℝ := fun x => max (|w₁_fn x|) (|w₂_fn x|)
    let w₁'_fn : R3 → ℝ := fun x => plScaleCoord (d_fn x) (ρ_PA x) (w₁_fn x)
    let w₂'_fn : R3 → ℝ := fun x => plScaleCoord (d_fn x) (ρ_PA x) (w₂_fn x)
    let M'_fn : R3 → ℝ := fun x => 2 + w₁'_fn x
    let φ₀ : R3 → ℝ := fun x => plScaleCoord (M_fn x) (M'_fn x) (u₀ x)
    let φ₁ : R3 → ℝ := fun x => plScaleCoord (M_fn x) (M'_fn x) (u₁ x)
    let φ₂ : R3 → ℝ := w₂'_fn
    have hGPA_M : IsGlobalPA M_fn := hGPA_max (hGPA_abs hGPA_u0) (hGPA_abs hGPA_u1)
    have hGPA_w1 : IsGlobalPA w₁_fn := hGPA_sub hGPA_M (hGPA_const 2)
    have hGPA_d : IsGlobalPA d_fn := hGPA_max (hGPA_abs hGPA_w1) (hGPA_abs hGPA_u2)
    have hGPA_w1' : IsGlobalPA w₁'_fn := hGPA_plScale hGPA_d hGPA_ρ hGPA_w1
    have hGPA_w2' : IsGlobalPA w₂'_fn := hGPA_plScale hGPA_d hGPA_ρ hGPA_u2
    have hGPA_M' : IsGlobalPA M'_fn := hGPA_add (hGPA_const 2) hGPA_w1'
    have hGPA_φ0 : IsGlobalPA φ₀ := hGPA_plScale hGPA_M hGPA_M' hGPA_u0
    have hGPA_φ1 : IsGlobalPA φ₁ := hGPA_plScale hGPA_M hGPA_M' hGPA_u1
    exact hGPA_vec W cells_W φ₀ φ₁ φ₂ hPart_W hGPA_φ0 hGPA_φ1 hGPA_w2'

  have hDist_Φ : ∀ y ∈ W, plTorusDist (Φ_PA y) = ρ_PA y :=
    fun y hyW => (hSnap_shell (Φ_raw y) (hRaw_in_shell18 y hyW) (ρ_PA y) (hρ_Icc y)).1

  have hMaps_Φ : Set.MapsTo Φ_PA W S_std := by
    intro y hyW
    change 1 / 4 ≤ plTorusDist (Φ_PA y) ∧ plTorusDist (Φ_PA y) ≤ 1 / 2
    rw [hDist_Φ y hyW]
    exact hρ_Icc y

  have hProp_out_Φ : ∀ y ∈ W, Φ_PA y ∈ plTorusBdry (1 / 2) ↔ y ∈ T_out := by
    intro y hyW
    change plTorusDist (Φ_PA y) = 1 / 2 ↔ y ∈ T_out
    rw [hDist_Φ y hyW]
    obtain ⟨hdo0, _⟩ := hδout_bounds y
    obtain ⟨_, hdi1⟩ := hδin_bounds y
    constructor
    · intro hρ_eq
      have hlo_lt : (1 / 4 : ℝ) + δ_in y < 1 / 2 := by linarith
      have hmin_eq : min ((1 / 2 : ℝ) - δ_out y) (r_raw y) = 1 / 2 := by
        rcases max_choice ((1 / 4 : ℝ) + δ_in y)
            (min ((1 / 2 : ℝ) - δ_out y) (r_raw y)) with h1 | h2
        · linarith
        · exact h2.symm.trans hρ_eq
      have hle_half : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - δ_out y := by
        have hle := min_le_left ((1 / 2 : ℝ) - δ_out y) (r_raw y)
        linarith
      have hδ0 : δ_out y = 0 := by linarith
      have hy_Cout : y ∈ C_out := (hδout_zero_iff y).mp hδ0
      exact hInter_out ▸ ⟨hyW, hy_Cout⟩
    · intro hy_Tout
      have hy_Cout : y ∈ C_out := (hInter_out.symm ▸ hy_Tout).2
      have hδ0 : δ_out y = 0 := (hδout_zero_iff y).mpr hy_Cout
      have hRaw_eq : Φ_raw y = Φ_ret y :=
        (hRaw_bdry y (Or.inl hy_Tout)).trans (hBhat_eq_ret y (Or.inl hy_Tout))
      have hr_eq : r_raw y = 1 / 2 := by
        dsimp only [r_raw]
        rw [hRaw_eq]
        exact (hProp_out y hyW).mpr hy_Tout
      dsimp only [ρ_PA]
      rw [hδ0, sub_zero, hr_eq, min_self]
      exact max_eq_right (by linarith)

  have hProp_in_Φ : ∀ y ∈ W, Φ_PA y ∈ plTorusBdry (1 / 4) ↔ y ∈ T_in := by
    intro y hyW
    change plTorusDist (Φ_PA y) = 1 / 4 ↔ y ∈ T_in
    rw [hDist_Φ y hyW]
    obtain ⟨_, hdo1⟩ := hδout_bounds y
    obtain ⟨hdi0, _⟩ := hδin_bounds y
    constructor
    · intro hρ_eq
      have hle_qtr : (1 / 4 : ℝ) + δ_in y ≤ 1 / 4 := by
        have hle : (1 / 4 : ℝ) + δ_in y ≤ ρ_PA y := le_max_left _ _
        linarith
      have hδ0 : δ_in y = 0 := by linarith
      have hy_Nin : y ∈ N_in := (hδin_zero_iff y).mp hδ0
      exact hInter_in ▸ ⟨hyW, hy_Nin⟩
    · intro hy_Tin
      have hy_Nin : y ∈ N_in := (hInter_in.symm ▸ hy_Tin).2
      have hδ0 : δ_in y = 0 := (hδin_zero_iff y).mpr hy_Nin
      have hRaw_eq : Φ_raw y = Φ_ret y :=
        (hRaw_bdry y (Or.inr hy_Tin)).trans (hBhat_eq_ret y (Or.inr hy_Tin))
      have hr_eq : r_raw y = 1 / 4 := by
        dsimp only [r_raw]
        rw [hRaw_eq]
        exact (hProp_in y hyW).mpr hy_Tin
      dsimp only [ρ_PA]
      rw [hδ0, add_zero, hr_eq, min_eq_right (by linarith), max_self]

  have hInv_out_Φ : ∀ u ∈ plTorusBdry (1 / 2), Φ_PA (b_out u) = u := by
    intro u hu
    have hy_Tout : b_out u ∈ T_out := by
      rw [show T_out = V_out \ O_in from rfl, hBdry_out]
      exact Set.mem_image_of_mem _ hu
    have hyW : b_out u ∈ W := hSub_Tout_W hy_Tout
    have hρ_eq : ρ_PA (b_out u) = plTorusDist u := by
      have hbdry : Φ_PA (b_out u) ∈ plTorusBdry (1 / 2) :=
        (hProp_out_Φ (b_out u) hyW).mpr hy_Tout
      have h1 : plTorusDist (Φ_PA (b_out u)) = 1 / 2 := hbdry
      have h2 : plTorusDist u = 1 / 2 := hu
      rw [← hDist_Φ (b_out u) hyW, h1, h2]
    have hRaw_u : Φ_raw (b_out u) = u :=
      (hRaw_bdry (b_out u) (Or.inl hy_Tout)).trans (hBhat_out_bdry u hu)
    dsimp only [Φ_PA]
    rw [hRaw_u, hρ_eq]
    exact hSnap_id u (hSub_bdry12_12 hu)

  have hInv_in_Φ : ∀ v ∈ plTorusBdry (1 / 4), Φ_PA (b_in v) = v := by
    intro v hv
    have hy_Tin : b_in v ∈ T_in := by
      rw [show T_in = N_in \ O_sub from rfl, hBdry_in]
      exact Set.mem_image_of_mem _ hv
    have hyW : b_in v ∈ W := hSub_Tin_W hy_Tin
    have hρ_eq : ρ_PA (b_in v) = plTorusDist v := by
      have hbdry : Φ_PA (b_in v) ∈ plTorusBdry (1 / 4) :=
        (hProp_in_Φ (b_in v) hyW).mpr hy_Tin
      have h1 : plTorusDist (Φ_PA (b_in v)) = 1 / 4 := hbdry
      have h2 : plTorusDist v = 1 / 4 := hv
      rw [← hDist_Φ (b_in v) hyW, h1, h2]
    have hRaw_v : Φ_raw (b_in v) = v :=
      (hRaw_bdry (b_in v) (Or.inr hy_Tin)).trans (hBhat_in_bdry v hv)
    dsimp only [Φ_PA]
    rw [hRaw_v, hρ_eq]
    exact hSnap_id v (hSub_bdry14_12 hv)

  have hClose_Φ : ∀ y ∈ W, ∀ i : Fin 3, |Φ_PA y i - Φ_ret y i| < 1 / 16 := by
    intro y hyW i
    obtain ⟨hret_lo, hret_hi⟩ := hMaps_ret hyW
    rcases abs_lt.mp (hRaw_dist_close y hyW) with ⟨hrr_lo, hrr_hi⟩
    obtain ⟨_, hdo1⟩ := hδout_bounds y
    obtain ⟨_, hdi1⟩ := hδin_bounds y
    have hρ_diff : |ρ_PA y - r_raw y| < 3 / 128 := by
      have hhi : ρ_PA y < r_raw y + 3 / 128 :=
        max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hlo : r_raw y - 3 / 128 < ρ_PA y :=
        lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right _ _)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsnap_lip : |Φ_PA y i - Φ_raw y i| ≤ |ρ_PA y - r_raw y| :=
      (hSnap_shell (Φ_raw y) (hRaw_in_shell18 y hyW) (ρ_PA y) (hρ_Icc y)).2 i
    have hraw_i : |Φ_raw y i - Φ_ret y i| < 1 / 64 := hRaw_close y hyW i
    have htri : |Φ_PA y i - Φ_ret y i| ≤ |Φ_PA y i - Φ_raw y i| + |Φ_raw y i - Φ_ret y i| := by
      calc |Φ_PA y i - Φ_ret y i|
          = |(Φ_PA y i - Φ_raw y i) + (Φ_raw y i - Φ_ret y i)| := by ring_nf
        _ ≤ |Φ_PA y i - Φ_raw y i| + |Φ_raw y i - Φ_ret y i| := abs_add_le _ _
    linarith

  let L_lin : ℝ × R3 → R3 := fun p => (1 - p.1) • Φ_ret p.2 + p.1 • Φ_PA p.2
  let r_hom : ℝ × R3 → ℝ := fun p =>
    max (1 / 4 : ℝ) (min (1 / 2 : ℝ) (plTorusDist (L_lin p)))
  let L_hom : ℝ × R3 → R3 := fun p => snapShell (L_lin p) (r_hom p)

  have hCont_Llin : ContinuousOn L_lin (Set.Icc (0 : ℝ) 1 ×ˢ W) := by
    have hmaps_snd : Set.MapsTo Prod.snd (Set.Icc (0 : ℝ) 1 ×ˢ W) W := fun _ hp => hp.2
    have h1 : ContinuousOn (fun p : ℝ × R3 => Φ_ret p.2) (Set.Icc (0 : ℝ) 1 ×ˢ W) :=
      hCont_ret.comp continuous_snd.continuousOn hmaps_snd
    have h2 : ContinuousOn (fun p : ℝ × R3 => Φ_PA p.2) (Set.Icc (0 : ℝ) 1 ×ˢ W) :=
      hPA_Φ.1.comp continuous_snd.continuousOn hmaps_snd
    exact ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
      (continuous_fst.continuousOn.smul h2)

  have hCont_Lhom : ContinuousOn L_hom (Set.Icc (0 : ℝ) 1 ×ˢ W) := by
    have hCont_min : ContinuousOn (fun p : ℝ × R3 => min (1 / 2 : ℝ) (plTorusDist (L_lin p)))
        (Set.Icc (0 : ℝ) 1 ×ˢ W) :=
      (continuous_fst.min continuous_snd).comp_continuousOn
        (continuousOn_const.prodMk (hCont_dist.comp_continuousOn hCont_Llin))
    have hCont_rhom : ContinuousOn r_hom (Set.Icc (0 : ℝ) 1 ×ˢ W) :=
      (continuous_fst.max continuous_snd).comp_continuousOn
        (continuousOn_const.prodMk hCont_min)
    exact hSnap_cont.comp_continuousOn (hCont_Llin.prodMk hCont_rhom)

  have hrhom_Icc : ∀ p : ℝ × R3, r_hom p ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    intro p
    refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

  have hLlin_shell18 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ W,
      L_lin (s, y) ∈ plTorusShell (1 / 8) (5 / 8) := by
    intro s hs y hyW
    rcases hs with ⟨hs0, hs1⟩
    have hCoord_le : ∀ i : Fin 3, |L_lin (s, y) i - Φ_ret y i| ≤ 1 / 16 := by
      intro i
      have hEq : L_lin (s, y) i - Φ_ret y i = s * (Φ_PA y i - Φ_ret y i) := by
        dsimp only [L_lin]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hEq, abs_mul, abs_of_nonneg hs0]
      have hlt : |Φ_PA y i - Φ_ret y i| ≤ 1 / 16 := le_of_lt (hClose_Φ y hyW i)
      nlinarith [abs_nonneg (Φ_PA y i - Φ_ret y i)]
    have hdlip : |plTorusDist (L_lin (s, y)) - plTorusDist (Φ_ret y)| ≤ 1 / 16 :=
      le_trans (hDist_lip (L_lin (s, y)) (Φ_ret y))
        (max_le (hCoord_le 0) (max_le (hCoord_le 1) (hCoord_le 2)))
    obtain ⟨hret_lo, hret_hi⟩ := hMaps_ret hyW
    rcases abs_le.mp hdlip with ⟨hd_lo, hd_hi⟩
    exact ⟨by linarith, by linarith⟩

  have hMaps_Lhom : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ W, L_hom (s, y) ∈ S_std := by
    intro s hs y hyW
    change 1 / 4 ≤ plTorusDist (L_hom (s, y)) ∧ plTorusDist (L_hom (s, y)) ≤ 1 / 2
    rw [(hSnap_shell (L_lin (s, y)) (hLlin_shell18 s hs y hyW)
      (r_hom (s, y)) (hrhom_Icc (s, y))).1]
    exact hrhom_Icc (s, y)

  have hEnd_Lhom : ∀ y ∈ W, L_hom (0, y) = Φ_ret y ∧ L_hom (1, y) = Φ_PA y := by
    intro y hyW
    refine ⟨?_, ?_⟩
    · have hL0 : L_lin (0, y) = Φ_ret y := by
        dsimp only [L_lin]
        simp
      obtain ⟨hlo, hhi⟩ := hMaps_ret hyW
      have hr0 : r_hom (0, y) = plTorusDist (Φ_ret y) := by
        dsimp only [r_hom]
        rw [hL0, min_eq_right hhi, max_eq_right hlo]
      dsimp only [L_hom]
      rw [hL0, hr0]
      exact hSnap_id (Φ_ret y) (hMaps_ret hyW)
    · have hL1 : L_lin (1, y) = Φ_PA y := by
        dsimp only [L_lin]
        simp
      obtain ⟨hlo, hhi⟩ := hMaps_Φ hyW
      have hr1 : r_hom (1, y) = plTorusDist (Φ_PA y) := by
        dsimp only [r_hom]
        rw [hL1, min_eq_right hhi, max_eq_right hlo]
      dsimp only [L_hom]
      rw [hL1, hr1]
      exact hSnap_id (Φ_PA y) (hMaps_Φ hyW)

  obtain ⟨hPreconn_W, hLoopReflect_Φ⟩ :=
    shell_preconnected_and_homotopy_loop_reflection W Φ_ret Φ_PA J_inc K₂ L_hom
      hMaps_ret hCont_inc hMaps_inc hCont_K2 hMaps_K2 hEnd_K2
      hCont_Lhom hMaps_Lhom hEnd_Lhom

  exact ⟨Φ_PA, hPA_Φ, hMaps_Φ, hProp_out_Φ, hProp_in_Φ,
    hInv_out_Φ, hInv_in_Φ, hPreconn_W, hLoopReflect_Φ⟩


theorem wall_crossing_jacobian_sign_constancy : (∀ {r₁ r₂ : ℝ} (b : R3 → R3),
      0 < r₁ → r₁ < r₂ → r₂ < 1 →
      IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) b →
      Set.InjOn b (plTorusShell r₁ r₂) →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ HasOrientedPAOn σ (plTorusShell r₁ r₂) b) ∧
    (∀ b : R3 → R3,
      IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b →
      Set.InjOn b (plSolidTorus (1 / 4)) →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ HasOrientedPAOn σ (plSolidTorus (1 / 4)) b) :=
by
  classical
  
  have hAffSub : ∀ (A : R3 →ᵃ[ℝ] R3) (x y : R3), A x - A y = A.linear (x - y) := by
    intro A x y
    have hx : A x = A.linear x + A 0 := congr_fun (AffineMap.decomp A) x
    have hy : A y = A.linear y + A 0 := congr_fun (AffineMap.decomp A) y
    rw [hx, hy, map_sub]
    abel
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hConvexCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hy' : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hInnerSmulLeft : ∀ (a : ℝ) (u w : R3), inner ℝ (a • u) w = a * inner ℝ u w := by
    intro a u w
    calc inner ℝ (a • u) w = inner ℝ w (a • u) := real_inner_comm w (a • u)
      _ = a * inner ℝ w u := by rw [inner_smul_right]
      _ = a * inner ℝ u w := by rw [real_inner_comm u w]
  have hPlaneEmptyInt : ∀ (m : R3) (d : ℝ), m ≠ 0 →
      IsClosed {x : R3 | inner ℝ m x = d} ∧ interior {x : R3 | inner ℝ m x = d} = ∅ := by
    intro m d hm
    refine ⟨isClosed_eq (continuous_const.inner continuous_id) continuous_const, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨U_int, hU_sub, hU_open, hxU⟩ := mem_interior.mp hx
    obtain ⟨ε, hε, hBall_U⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have hBall : Metric.ball x ε ⊆ {z : R3 | inner ℝ m z = d} := Set.Subset.trans hBall_U hU_sub
    have hx_eq : inner ℝ m x = d := hBall (Metric.mem_ball_self hε)
    have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
    have hm_ne : ‖m‖ ≠ 0 := ne_of_gt hm_pos
    let t : ℝ := ε / (2 * ‖m‖)
    have ht_pos : 0 < t := div_pos hε (by linarith)
    let y : R3 := x + t • m
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x = t • m := by dsimp [y]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hmul : t * ‖m‖ = ε / 2 := by
        dsimp [t]
        field_simp [hm_ne]
      linarith
    have hy_eq : inner ℝ m y = d := hBall hy_ball
    have hy_val : inner ℝ m y = d + t * ‖m‖ ^ 2 := by
      dsimp [y]
      rw [inner_add_right, inner_smul_right, hx_eq, real_inner_self_eq_norm_sq]
    have hpos_prod : 0 < t * ‖m‖ ^ 2 := mul_pos ht_pos (pow_pos hm_pos 2)
    linarith
  have hAvoidEmptyInt : ∀ (Fs : List (Set R3)),
      (∀ S ∈ Fs, IsClosed S ∧ interior S = ∅) →
      ∀ {U : Set R3}, IsOpen U → U.Nonempty →
      ∃ y ∈ U, ∀ S ∈ Fs, y ∉ S := by
    intro Fs
    induction Fs with
    | nil =>
      intro _ U _ ⟨y, hy⟩
      exact ⟨y, hy, fun _ h => absurd h List.not_mem_nil⟩
    | cons S₀ rest ih =>
      intro hFs U hOpenU hNeU
      have hS₀ := hFs S₀ List.mem_cons_self
      have hOpenDiff : IsOpen (U \ S₀) := hOpenU.sdiff hS₀.1
      have hNeDiff : (U \ S₀).Nonempty := by
        by_contra hEmpty
        have hSub : U ⊆ S₀ := fun y hyU => by_contra fun hyS => hEmpty ⟨y, hyU, hyS⟩
        have hSubInt : U ⊆ interior S₀ := interior_maximal hSub hOpenU
        rw [hS₀.2, Set.subset_empty_iff] at hSubInt
        exact hNeU.ne_empty hSubInt
      obtain ⟨y, ⟨hyU, hyNotS₀⟩, hyRest⟩ :=
        ih (fun S hS => hFs S (List.mem_cons_of_mem _ hS)) hOpenDiff hNeDiff
      refine ⟨y, hyU, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hMem
      · exact hyNotS₀
      · exact hyRest S hMem

  
  have hStep2_dichotomy : ∀ {X B U₀ U₁ : Set R3} {b : R3 → R3},
      IsPiecewiseAffineMapOn X b →
      IsOpen B → Convex ℝ B → B ⊆ X →
      IsOpen U₀ → U₀.Nonempty → U₀ ⊆ B →
      IsOpen U₁ → U₁.Nonempty → U₁ ⊆ B →
      ∃ p₀ ∈ U₀, ∃ p₁ ∈ U₁, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let z := p₀ + t • (p₁ - p₀)
        ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball z ρ ⊆ B ∧
          ((∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn b A (Metric.ball z ρ)) ∨
           (∃ (ν : R3) (A_neg A_pos : R3 →ᵃ[ℝ] R3),
             ν ≠ 0 ∧
             (∀ x ∈ Metric.ball z ρ, inner ℝ ν (x - z) ≤ 0 → b x = A_neg x) ∧
             (∀ x ∈ Metric.ball z ρ, 0 ≤ inner ℝ ν (x - z) → b x = A_pos x))) := by
    intro X B U₀ U₁ b ⟨_, cells, hPart, hAff⟩ hOpenB hConvB hSubBX
      hOpenU₀ hNeU₀ hSubU₀ hOpenU₁ hNeU₁ hSubU₁
    let planes_nz : List (R3 × ℝ) := cells.flatten.filter (fun p => decide (p.1 ≠ 0))
    have hPlanesNz_ne : ∀ p ∈ planes_nz, p.1 ≠ 0 := by
      intro p hp
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    have hMemPlanesNz : ∀ {H : PolyCell3} {p : R3 × ℝ},
        H ∈ cells → p ∈ H → p.1 ≠ 0 → p ∈ planes_nz := by
      intro H p hH hp hp_ne
      exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H, hH, hp⟩, decide_eq_true hp_ne⟩
    have hSingleCell : ∀ {V : Set R3},
        Convex ℝ V → V.Nonempty → V ⊆ X →
        (∀ p ∈ planes_nz, ∀ x ∈ V, inner ℝ p.1 x ≠ p.2) →
        ∃ H₀ ∈ cells, V ⊆ polyCellSet H₀ := by
      intro V hConvV ⟨x₀, hx₀⟩ hSubVX hAvoidV
      have hx₀_X : x₀ ∈ X := hSubVX hx₀
      rw [hPart.2.2] at hx₀_X
      rcases hx₀_X with ⟨H₀, hH₀, hx₀_cell⟩
      refine ⟨H₀, hH₀, fun y hy p hp => ?_⟩
      by_cases hp0 : p.1 = 0
      · have hx₀_p : inner ℝ p.1 x₀ ≤ p.2 := hx₀_cell p hp
        rw [hp0, inner_zero_left] at hx₀_p ⊢
        exact hx₀_p
      · have hp_nz : p ∈ planes_nz := hMemPlanesNz hH₀ hp hp0
        have ha_le : inner ℝ p.1 x₀ ≤ p.2 := hx₀_cell p hp
        have ha_ne : inner ℝ p.1 x₀ ≠ p.2 := hAvoidV p hp_nz x₀ hx₀
        have ha_lt : inner ℝ p.1 x₀ < p.2 := lt_of_le_of_ne ha_le ha_ne
        by_contra hc_not_le
        have hc_gt : p.2 < inner ℝ p.1 y := not_le.mp hc_not_le
        let a : ℝ := inner ℝ p.1 x₀
        let c : ℝ := inner ℝ p.1 y
        have hca_pos : 0 < c - a := by dsimp [a, c]; linarith
        have hca_ne : c - a ≠ 0 := ne_of_gt hca_pos
        let s : ℝ := (p.2 - a) / (c - a)
        have hs_nonneg : 0 ≤ s := div_nonneg (by dsimp [a]; linarith) (le_of_lt hca_pos)
        have h1s_nonneg : 0 ≤ 1 - s := by
          have hle1 : s ≤ 1 := (div_le_one hca_pos).mpr (by dsimp [a, c]; linarith)
          linarith
        have hw_mem : (1 - s) • x₀ + s • y ∈ V :=
          hConvV hx₀ hy h1s_nonneg hs_nonneg (by ring)
        have hw_eq : inner ℝ p.1 ((1 - s) • x₀ + s • y) = p.2 := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          change (1 - s) * a + s * c = p.2
          have hcalc : (1 - s) * a + s * c = a + s * (c - a) := by ring
          rw [hcalc]
          dsimp [s]
          rw [div_mul_cancel₀ _ hca_ne]
          ring
        exact hAvoidV p hp_nz _ hw_mem hw_eq
    let Fs₀ : List (Set R3) := planes_nz.map (fun p => {x : R3 | inner ℝ p.1 x = p.2})
    have hFs₀ : ∀ S ∈ Fs₀, IsClosed S ∧ interior S = ∅ := by
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact hPlaneEmptyInt p.1 p.2 (hPlanesNz_ne p hp)
    obtain ⟨p₀, hp₀_U₀, hp₀_avoid⟩ := hAvoidEmptyInt Fs₀ hFs₀ hOpenU₀ hNeU₀
    have hα_ne : ∀ p ∈ planes_nz, inner ℝ p.1 p₀ - p.2 ≠ 0 := by
      intro p hp hsub
      have heq : inner ℝ p.1 p₀ = p.2 := sub_eq_zero.mp hsub
      exact hp₀_avoid {x : R3 | inner ℝ p.1 x = p.2} (List.mem_map.mpr ⟨p, hp, rfl⟩) heq
    let α_val : R3 × ℝ → ℝ := fun p => inner ℝ p.1 p₀ - p.2
    let m_vec : (R3 × ℝ) → (R3 × ℝ) → R3 :=
      fun p q => (α_val q) • p.1 - (α_val p) • q.1
    let allPairs : List ((R3 × ℝ) × (R3 × ℝ)) :=
      planes_nz.flatMap (fun p => planes_nz.map (fun q => (p, q)))
    let pairs_nz : List ((R3 × ℝ) × (R3 × ℝ)) :=
      allPairs.filter (fun pq => decide (m_vec pq.1 pq.2 ≠ 0))
    let Fs₁ : List (Set R3) :=
      pairs_nz.map (fun pq => {x : R3 | inner ℝ (m_vec pq.1 pq.2) x = inner ℝ (m_vec pq.1 pq.2) p₀})
    have hFs₁ : ∀ S ∈ Fs₁, IsClosed S ∧ interior S = ∅ := by
      intro S hS
      rcases List.mem_map.mp hS with ⟨pq, hpq, rfl⟩
      exact hPlaneEmptyInt _ _ (of_decide_eq_true (List.mem_filter.mp hpq).2)
    obtain ⟨p₁, hp₁_U₁, hp₁_avoid⟩ := hAvoidEmptyInt Fs₁ hFs₁ hOpenU₁ hNeU₁
    refine ⟨p₀, hp₀_U₀, p₁, hp₁_U₁, fun t ht => ?_⟩
    intro z
    have hz_conv : z = (1 - t) • p₀ + t • p₁ := by
      dsimp [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hz_B : z ∈ B := by
      rw [hz_conv]
      exact hConvB (hSubU₀ hp₀_U₀) (hSubU₁ hp₁_U₁) (by linarith [ht.2]) ht.1 (by ring)
    have hCoincide : ∀ p ∈ planes_nz, ∀ q ∈ planes_nz,
        inner ℝ p.1 z = p.2 → inner ℝ q.1 z = q.2 →
        ∀ x : R3, inner ℝ p.1 x = p.2 ↔ inner ℝ q.1 x = q.2 := by
      intro p hp q hq hpz hqz
      have ht_ne : t ≠ 0 := by
        intro ht0
        have hzp₀ : z = p₀ := by dsimp [z]; rw [ht0, zero_smul, add_zero]
        rw [hzp₀] at hpz
        exact hα_ne p hp (sub_eq_zero.mpr hpz)
      have hp_rel : t * inner ℝ p.1 (p₁ - p₀) = -(α_val p) := by
        have h1 : inner ℝ p.1 p₀ + t * inner ℝ p.1 (p₁ - p₀) = p.2 := by
          simpa [z, inner_add_right, inner_smul_right] using hpz
        dsimp [α_val]
        linarith
      have hq_rel : t * inner ℝ q.1 (p₁ - p₀) = -(α_val q) := by
        have h1 : inner ℝ q.1 p₀ + t * inner ℝ q.1 (p₁ - p₀) = q.2 := by
          simpa [z, inner_add_right, inner_smul_right] using hqz
        dsimp [α_val]
        linarith
      have hm_inner : ∀ (u v : R3) (a c : ℝ) (w : R3),
          inner ℝ (a • u - c • v) w = a * inner ℝ u w - c * inner ℝ v w := by
        intro u v a c w
        rw [inner_sub_left, hInnerSmulLeft, hInnerSmulLeft]
      have hm_prod0 : t * inner ℝ (m_vec p q) (p₁ - p₀) = 0 := by
        dsimp [m_vec]
        rw [hm_inner]
        calc t * (α_val q * inner ℝ p.1 (p₁ - p₀) - α_val p * inner ℝ q.1 (p₁ - p₀))
            = α_val q * (t * inner ℝ p.1 (p₁ - p₀)) - α_val p * (t * inner ℝ q.1 (p₁ - p₀)) := by ring
          _ = α_val q * (-(α_val p)) - α_val p * (-(α_val q)) := by rw [hp_rel, hq_rel]
          _ = 0 := by ring
      have hm_diff0 : inner ℝ (m_vec p q) (p₁ - p₀) = 0 :=
        (mul_eq_zero.mp hm_prod0).resolve_left ht_ne
      have hm_eq_p : inner ℝ (m_vec p q) p₁ = inner ℝ (m_vec p q) p₀ := by
        rw [inner_sub_right] at hm_diff0
        linarith
      have hm_zero : m_vec p q = 0 := by
        by_contra hm_ne
        have hpq_all : (p, q) ∈ allPairs :=
          List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
        have hpq_nz : (p, q) ∈ pairs_nz :=
          List.mem_filter.mpr ⟨hpq_all, decide_eq_true hm_ne⟩
        exact hp₁_avoid _ (List.mem_map.mpr ⟨(p, q), hpq_nz, rfl⟩) hm_eq_p
      have hvec_eq : (α_val q) • p.1 = (α_val p) • q.1 := sub_eq_zero.mp hm_zero
      have hval_eq : α_val q * p.2 = α_val p * q.2 := by
        have h1 : inner ℝ ((α_val q) • p.1) z = inner ℝ ((α_val p) • q.1) z := by rw [hvec_eq]
        rw [hInnerSmulLeft, hpz, hInnerSmulLeft, hqz] at h1
        exact h1
      intro x
      have hx_scale : α_val q * (inner ℝ p.1 x - p.2) = α_val p * (inner ℝ q.1 x - q.2) := by
        have h1 : inner ℝ ((α_val q) • p.1) x = inner ℝ ((α_val p) • q.1) x := by rw [hvec_eq]
        rw [hInnerSmulLeft, hInnerSmulLeft] at h1
        linarith
      have hαp_ne : α_val p ≠ 0 := hα_ne p hp
      have hαq_ne : α_val q ≠ 0 := hα_ne q hq
      constructor
      · intro hpx
        rw [hpx, sub_self, mul_zero] at hx_scale
        exact sub_eq_zero.mp ((mul_eq_zero.mp hx_scale.symm).resolve_left hαp_ne)
      · intro hqx
        rw [hqx, sub_self, mul_zero] at hx_scale
        exact sub_eq_zero.mp ((mul_eq_zero.mp hx_scale).resolve_left hαq_ne)
    obtain ⟨ρ_B, hρ_B, hBall_B⟩ := Metric.isOpen_iff.mp hOpenB z hz_B
    have hClearRadius : ∀ L : List (R3 × ℝ), (∀ q ∈ L, q.1 ≠ 0) →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ_B ∧
          ∀ q ∈ L, inner ℝ q.1 z ≠ q.2 → ∀ x ∈ Metric.ball z ρ, inner ℝ q.1 x ≠ q.2 := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨ρ_B, hρ_B, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
      | cons q₀ rest ih =>
        intro hL
        obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hρ₁_clear⟩ :=
          ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        by_cases hqz : inner ℝ q₀.1 z = q₀.2
        · refine ⟨ρ₁, hρ₁_pos, hρ₁_le, fun q hq hne x hx => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hMem
          · exact absurd hqz hne
          · exact hρ₁_clear q hMem hne x hx
        · have hq₀_ne : q₀.1 ≠ 0 := hL q₀ List.mem_cons_self
          have hnorm_pos : 0 < ‖q₀.1‖ := norm_pos_iff.mpr hq₀_ne
          let d : ℝ := |inner ℝ q₀.1 z - q₀.2|
          have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hqz)
          let r₀ : ℝ := d / (2 * ‖q₀.1‖)
          have hr₀_pos : 0 < r₀ := div_pos hd_pos (by linarith)
          let ρ : ℝ := min ρ₁ r₀
          refine ⟨ρ, lt_min hρ₁_pos hr₀_pos, le_trans (min_le_left _ _) hρ₁_le,
            fun q hq hne x hx => ?_⟩
          rcases List.mem_cons.mp hq with hq_eq | hMem
          · rw [hq_eq]
            intro hqx
            have hx_lt : ‖x - z‖ < r₀ := by
              have h1 : dist x z < ρ := Metric.mem_ball.mp hx
              rw [dist_eq_norm] at h1
              exact lt_of_lt_of_le h1 (min_le_right _ _)
            have hcs : |inner ℝ q₀.1 (x - z)| ≤ ‖q₀.1‖ * ‖x - z‖ :=
              abs_real_inner_le_norm q₀.1 (x - z)
            have hprod_lt : ‖q₀.1‖ * ‖x - z‖ < d / 2 := by
              have hmul := mul_lt_mul_of_pos_left hx_lt hnorm_pos
              have hsimp : ‖q₀.1‖ * r₀ = d / 2 := by
                dsimp [r₀]
                field_simp [ne_of_gt hnorm_pos]
              linarith
            have hdiff_eq : |inner ℝ q₀.1 (x - z)| = d := by
              rw [inner_sub_right, hqx, abs_sub_comm]
            linarith
          · exact hρ₁_clear q hMem hne x
              (Metric.ball_subset_ball (min_le_left _ _) hx)
    obtain ⟨ρ, hρ_pos, hρ_le, hρ_clear⟩ := hClearRadius planes_nz hPlanesNz_ne
    have hBall_sub_B : Metric.ball z ρ ⊆ B :=
      Set.Subset.trans (Metric.ball_subset_ball hρ_le) hBall_B
    have hBall_sub_X : Metric.ball z ρ ⊆ X := Set.Subset.trans hBall_sub_B hSubBX
    refine ⟨ρ, hρ_pos, hBall_sub_B, ?_⟩
    by_cases hHit : ∃ p_hit ∈ planes_nz, inner ℝ p_hit.1 z = p_hit.2
    · right
      rcases hHit with ⟨p_hit, hp_hit_mem, hp_hit_eq⟩
      let ν : R3 := p_hit.1
      have hν_ne : ν ≠ 0 := hPlanesNz_ne p_hit hp_hit_mem
      have hHalfBall : ∀ μ : R3, μ ≠ 0 →
          (∀ q ∈ planes_nz, ∀ x ∈ Metric.ball z ρ, inner ℝ μ (x - z) < 0 → inner ℝ q.1 x ≠ q.2) →
          ∃ A : R3 →ᵃ[ℝ] R3, ∀ x ∈ Metric.ball z ρ, inner ℝ μ (x - z) ≤ 0 → b x = A x := by
        intro μ hμ_ne hAvoidHalf
        let U_μ : Set R3 := {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ μ (x - z) < 0}
        have hConvU : Convex ℝ U_μ := by
          intro x hx y hy a c ha hc hac
          refine ⟨(convex_ball z ρ) hx.1 hy.1 ha hc hac, ?_⟩
          have hsub : (a • x + c • y) - z = a • (x - z) + c • (y - z) := by
            have hz_ac : z = a • z + c • z := by rw [← add_smul, hac, one_smul]
            rw [smul_sub, smul_sub]
            conv_lhs => rw [hz_ac]
            abel
          rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hc1 : c = 1 := by linarith
            rw [zero_mul, zero_add, hc1, one_mul]
            exact hy.2
          · have h1 : a * inner ℝ μ (x - z) < 0 := mul_neg_of_pos_of_neg ha_pos hx.2
            have h2 : c * inner ℝ μ (y - z) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hc (le_of_lt hy.2)
            linarith
        have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
        let s_in : ℝ := ρ / (2 * ‖μ‖)
        have hs_in_pos : 0 < s_in := div_pos hρ_pos (by linarith)
        let x_in : R3 := z - s_in • μ
        have hx_in_mem : x_in ∈ U_μ := by
          have hsub : x_in - z = -(s_in • μ) := by dsimp [x_in]; abel
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, norm_smul,
                Real.norm_of_nonneg (le_of_lt hs_in_pos)]
            have hmul : s_in * ‖μ‖ = ρ / 2 := by
              dsimp [s_in]
              field_simp [ne_of_gt hμ_pos]
            linarith
          · rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
            have hpos_prod : 0 < s_in * ‖μ‖ ^ 2 := mul_pos hs_in_pos (pow_pos hμ_pos 2)
            linarith
        obtain ⟨H_μ, hH_μ, hSub_U_H⟩ := hSingleCell hConvU ⟨x_in, hx_in_mem⟩
          (fun x hx => hBall_sub_X hx.1)
          (fun q hq x hx => hAvoidHalf q hq x hx.1 hx.2)
        obtain ⟨A_μ, hA_μ⟩ := hAff H_μ hH_μ
        refine ⟨A_μ, fun x hx_ball hx_le => hA_μ ?_⟩
        have hx_clos : x ∈ closure U_μ := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let θ : ℝ := min (1 / 2) (ε / (2 * (‖x_in - x‖ + 1)))
          have hdenom_pos : 0 < 2 * (‖x_in - x‖ + 1) := by linarith [norm_nonneg (x_in - x)]
          have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε hdenom_pos)
          have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
          have hθ_le2 : θ ≤ ε / (2 * (‖x_in - x‖ + 1)) := min_le_right _ _
          let w : R3 := (1 - θ) • x + θ • x_in
          have hVecConvSub : ∀ (u v q : R3) (s : ℝ),
              ((1 - s) • u + s • v) - q = (1 - s) • (u - q) + s • (v - q) := by
            intro u v q s
            have hq : q = (1 - s) • q + s • q := by
              rw [← add_smul, show 1 - s + s = 1 by ring, one_smul]
            rw [smul_sub, smul_sub]
            conv_lhs => rw [hq]
            abel
          have hVecDiff : ∀ (u v : R3) (s : ℝ),
              u - ((1 - s) • u + s • v) = s • (u - v) := by
            intro u v s
            rw [sub_smul, one_smul, smul_sub]
            abel
          have hw_U : w ∈ U_μ := by
            refine ⟨(convex_ball z ρ) hx_ball hx_in_mem.1 (by linarith) (le_of_lt hθ_pos) (by ring), ?_⟩
            have hsub : w - z = (1 - θ) • (x - z) + θ • (x_in - z) := hVecConvSub x x_in z θ
            rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
            have h1 : (1 - θ) * inner ℝ μ (x - z) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hx_le
            have h2 : θ * inner ℝ μ (x_in - z) < 0 :=
              mul_neg_of_pos_of_neg hθ_pos hx_in_mem.2
            linarith
          refine ⟨w, hw_U, ?_⟩
          rw [dist_eq_norm]
          have hdiff : x - w = θ • (x - x_in) := hVecDiff x x_in θ
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos), norm_sub_rev]
          have h1n_pos : 0 < ‖x_in - x‖ + 1 := by linarith [norm_nonneg (x_in - x)]
          have hbound : θ * (‖x_in - x‖ + 1) ≤ ε / 2 := by
            have hmul : θ * (‖x_in - x‖ + 1) ≤
                (ε / (2 * (‖x_in - x‖ + 1))) * (‖x_in - x‖ + 1) :=
              mul_le_mul_of_nonneg_right hθ_le2 (le_of_lt h1n_pos)
            have hsimp : (ε / (2 * (‖x_in - x‖ + 1))) * (‖x_in - x‖ + 1) = ε / 2 := by
              field_simp [ne_of_gt h1n_pos]
            linarith
          nlinarith [norm_nonneg (x_in - x)]
        exact closure_minimal hSub_U_H (hClosedCell H_μ) hx_clos
      have hPlaneiff : ∀ q ∈ planes_nz, ∀ x ∈ Metric.ball z ρ,
          inner ℝ q.1 x = q.2 → inner ℝ ν (x - z) = 0 := by
        intro q hq x hx hqx
        have hqz : inner ℝ q.1 z = q.2 := by
          by_contra hq_ne
          exact hρ_clear q hq hq_ne x hx hqx
        have hpx : inner ℝ p_hit.1 x = p_hit.2 :=
          (hCoincide p_hit hp_hit_mem q hq hp_hit_eq hqz x).mpr hqx
        dsimp [ν]
        rw [inner_sub_right, hpx, hp_hit_eq, sub_self]
      obtain ⟨A_neg, hA_neg⟩ := hHalfBall ν hν_ne (fun q hq x hx hlt hqx => by
        have h0 := hPlaneiff q hq x hx hqx
        linarith)
      obtain ⟨A_pos, hA_pos⟩ := hHalfBall (-ν) (neg_ne_zero.mpr hν_ne) (fun q hq x hx hlt hqx => by
        have h0 := hPlaneiff q hq x hx hqx
        rw [inner_neg_left] at hlt
        linarith)
      refine ⟨ν, A_neg, A_pos, hν_ne, hA_neg, fun x hx hge => hA_pos x hx ?_⟩
      rw [inner_neg_left]
      linarith
    · left
      have hNoHit : ∀ q ∈ planes_nz, ∀ x ∈ Metric.ball z ρ, inner ℝ q.1 x ≠ q.2 := by
        intro q hq x hx
        have hqz : inner ℝ q.1 z ≠ q.2 := fun hqz => hHit ⟨q, hq, hqz⟩
        exact hρ_clear q hq hqz x hx
      obtain ⟨H₀, hH₀, hSubBall⟩ :=
        hSingleCell (convex_ball z ρ) ⟨z, Metric.mem_ball_self hρ_pos⟩ hBall_sub_X hNoHit
      obtain ⟨A₀, hA₀⟩ := hAff H₀ hH₀
      exact ⟨A₀, hA₀.mono hSubBall⟩

  
  have hAffUnique : ∀ {U : Set R3} {A₀ A₁ : R3 →ᵃ[ℝ] R3},
      IsOpen U → U.Nonempty → Set.EqOn A₀ A₁ U → A₀.linear = A₁.linear := by
    intro U A₀ A₁ hOpenU ⟨x₀, hx₀⟩ hEq
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenU x₀ hx₀
    have hx₀_eq : A₀ x₀ = A₁ x₀ := hEq hx₀
    ext v
    let s : ℝ := ε / (2 * (‖v‖ + 1))
    have hden_pos : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
    have hs_pos : 0 < s := div_pos hε (by linarith)
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    let y : R3 := x₀ + s • v
    have hy_U : y ∈ U := by
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x₀ = s • v := by dsimp [y]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
      have hmul : s * (‖v‖ + 1) = ε / 2 := by
        dsimp [s]
        field_simp [ne_of_gt hden_pos]
      nlinarith [norm_nonneg v]
    have hy_eq : A₀ y = A₁ y := hEq hy_U
    have hlin_eq : s • A₀.linear v = s • A₁.linear v := by
      have hsub : y - x₀ = s • v := by dsimp [y]; abel
      calc s • A₀.linear v
          = A₀.linear (y - x₀) := by rw [hsub, map_smul]
        _ = A₀ y - A₀ x₀ := (hAffSub A₀ y x₀).symm
        _ = A₁ y - A₁ x₀ := by rw [hy_eq, hx₀_eq]
        _ = A₁.linear (y - x₀) := hAffSub A₁ y x₀
        _ = s • A₁.linear v := by rw [hsub, map_smul]
    have hv_eq : A₀.linear v = A₁.linear v := by
      calc A₀.linear v = s⁻¹ • (s • A₀.linear v) := (inv_smul_smul₀ hs_ne _).symm
        _ = s⁻¹ • (s • A₁.linear v) := by rw [hlin_eq]
        _ = A₁.linear v := inv_smul_smul₀ hs_ne _
    exact congr_fun (congr_arg WithLp.ofLp hv_eq) _

  have hAffDetNe : ∀ {X U : Set R3} {b : R3 → R3} {A : R3 →ᵃ[ℝ] R3},
      Set.InjOn b X → IsOpen U → U.Nonempty → U ⊆ X → Set.EqOn b A U →
      Function.Injective A.linear ∧ LinearMap.det A.linear ≠ 0 := by
    intro X U b A hInj hOpenU ⟨x₀, hx₀⟩ hSubUX hEq
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenU x₀ hx₀
    have hKer : LinearMap.ker A.linear = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv0 : A.linear v = 0 := LinearMap.mem_ker.mp hv
      let s : ℝ := ε / (2 * (‖v‖ + 1))
      have hden_pos : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
      have hs_pos : 0 < s := div_pos hε (by linarith)
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let y : R3 := x₀ + s • v
      have hy_U : y ∈ U := by
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x₀ = s • v := by dsimp [y]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        have hmul : s * (‖v‖ + 1) = ε / 2 := by
          dsimp [s]
          field_simp [ne_of_gt hden_pos]
        nlinarith [norm_nonneg v]
      have hAy : A y = A x₀ := by
        have hsub : y - x₀ = s • v := by dsimp [y]; abel
        have hdiff : A y - A x₀ = 0 := by
          rw [hAffSub A y x₀, hsub, map_smul, hv0, smul_zero]
        exact sub_eq_zero.mp hdiff
      have hby : b y = b x₀ := by rw [hEq hy_U, hEq hx₀, hAy]
      have hyx₀ : y = x₀ := hInj (hSubUX hy_U) (hSubUX hx₀) hby
      have hsv0 : s • v = 0 := by
        have hsub : y - x₀ = s • v := by dsimp [y]; abel
        rw [← hsub, hyx₀, sub_self]
      exact (smul_eq_zero.mp hsv0).resolve_left hs_ne
    have hInjL : Function.Injective A.linear := LinearMap.ker_eq_bot.mp hKer
    have hUnitL : IsUnit A.linear := (LinearMap.isUnit_iff_ker_eq_bot A.linear).mpr hKer
    have hUnitDet : IsUnit (LinearMap.det A.linear) :=
      (LinearMap.isUnit_iff_isUnit_det A.linear).mp hUnitL
    exact ⟨hInjL, isUnit_iff_ne_zero.mp hUnitDet⟩

  have hWallCross : ∀ {X : Set R3} {b : R3 → R3} {z : R3} {ρ : ℝ} {ν : R3}
      {A_neg A_pos : R3 →ᵃ[ℝ] R3},
      Set.InjOn b X → 0 < ρ → Metric.ball z ρ ⊆ X → ν ≠ 0 →
      (∀ x ∈ Metric.ball z ρ, inner ℝ ν (x - z) ≤ 0 → b x = A_neg x) →
      (∀ x ∈ Metric.ball z ρ, 0 ≤ inner ℝ ν (x - z) → b x = A_pos x) →
      0 < LinearMap.det A_neg.linear * LinearMap.det A_pos.linear := by
    intro X b z ρ ν A_neg A_pos hInj hρ hBallX hν hNeg hPos
    have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
    have hν_sq_pos : 0 < ‖ν‖ ^ 2 := pow_pos hν_pos 2
    have hν_sq_ne : ‖ν‖ ^ 2 ≠ 0 := ne_of_gt hν_sq_pos
    let s₀ : ℝ := ρ / (2 * ‖ν‖)
    have hs₀_pos : 0 < s₀ := div_pos hρ (by linarith)
    let U_neg : Set R3 := Metric.ball z ρ ∩ {x : R3 | inner ℝ ν (x - z) < 0}
    let U_pos : Set R3 := Metric.ball z ρ ∩ {x : R3 | 0 < inner ℝ ν (x - z)}
    have hOpen_neg : IsOpen U_neg :=
      Metric.isOpen_ball.inter
        (isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
    have hOpen_pos : IsOpen U_pos :=
      Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const)))
    have hNe_neg : U_neg.Nonempty := by
      refine ⟨z - s₀ • ν, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show (z - s₀ • ν) - z = -(s₀ • ν) by abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        have hmul : s₀ * ‖ν‖ = ρ / 2 := by dsimp [s₀]; field_simp [ne_of_gt hν_pos]
        linarith
      · change inner ℝ ν ((z - s₀ • ν) - z) < 0
        rw [show (z - s₀ • ν) - z = -(s₀ • ν) by abel, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq]
        have hprod : 0 < s₀ * ‖ν‖ ^ 2 := mul_pos hs₀_pos hν_sq_pos
        linarith
    have hNe_pos : U_pos.Nonempty := by
      refine ⟨z + s₀ • ν, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show (z + s₀ • ν) - z = s₀ • ν by abel,
            norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        have hmul : s₀ * ‖ν‖ = ρ / 2 := by dsimp [s₀]; field_simp [ne_of_gt hν_pos]
        linarith
      · change 0 < inner ℝ ν ((z + s₀ • ν) - z)
        rw [show (z + s₀ • ν) - z = s₀ • ν by abel, inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_pos hs₀_pos hν_sq_pos
    obtain ⟨hInj_neg, hDet_neg⟩ := hAffDetNe hInj hOpen_neg hNe_neg
      (Set.Subset.trans Set.inter_subset_left hBallX)
      (fun x hx => hNeg x hx.1 (le_of_lt hx.2))
    obtain ⟨_, hDet_pos⟩ := hAffDetNe hInj hOpen_pos hNe_pos
      (Set.Subset.trans Set.inter_subset_left hBallX)
      (fun x hx => hPos x hx.1 (le_of_lt hx.2))
    let e_neg : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A_neg.linear hInj_neg
    let M : R3 →ₗ[ℝ] R3 := e_neg.symm.toLinearMap.comp A_pos.linear
    have hComp_neg_M : A_neg.linear.comp M = A_pos.linear :=
      LinearMap.ext fun x => e_neg.apply_symm_apply (A_pos.linear x)
    have hDet_rel : LinearMap.det A_pos.linear = LinearMap.det A_neg.linear * LinearMap.det M := by
      rw [← hComp_neg_M, LinearMap.det_comp]
    have hDet_M_ne : LinearMap.det M ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDet_rel
      exact hDet_pos hDet_rel
    have hz_ball : z ∈ Metric.ball z ρ := Metric.mem_ball_self hρ
    have hz_eq : A_neg z = A_pos z := by
      have h0 : inner ℝ ν (z - z) = 0 := by rw [sub_self, inner_zero_right]
      have h1 : b z = A_neg z := hNeg z hz_ball (le_of_eq h0)
      have h2 : b z = A_pos z := hPos z hz_ball (le_of_eq h0.symm)
      exact h1.symm.trans h2
    have hM_perp : ∀ w : R3, inner ℝ ν w = 0 → M w = w := by
      intro w hw
      let s : ℝ := ρ / (2 * (‖w‖ + 1))
      have hden_pos : 0 < ‖w‖ + 1 := by linarith [norm_nonneg w]
      have hs_pos : 0 < s := div_pos hρ (by linarith)
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let y : R3 := z + s • w
      have hy_sub : y - z = s • w := by dsimp [y]; abel
      have hy_ball : y ∈ Metric.ball z ρ := by
        rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        have hmul : s * (‖w‖ + 1) = ρ / 2 := by dsimp [s]; field_simp [ne_of_gt hden_pos]
        nlinarith [norm_nonneg w]
      have hy_inner : inner ℝ ν (y - z) = 0 := by
        rw [hy_sub, inner_smul_right, hw, mul_zero]
      have hy_eq : A_neg y = A_pos y :=
        (hNeg y hy_ball (le_of_eq hy_inner)).symm.trans (hPos y hy_ball (le_of_eq hy_inner.symm))
      have hlin_s : s • A_neg.linear w = s • A_pos.linear w := by
        calc s • A_neg.linear w
            = A_neg.linear (y - z) := by rw [hy_sub, map_smul]
          _ = A_neg y - A_neg z := (hAffSub A_neg y z).symm
          _ = A_pos y - A_pos z := by rw [hy_eq, hz_eq]
          _ = A_pos.linear (y - z) := hAffSub A_pos y z
          _ = s • A_pos.linear w := by rw [hy_sub, map_smul]
      have hlin_w : A_pos.linear w = A_neg.linear w := by
        calc A_pos.linear w = s⁻¹ • (s • A_pos.linear w) := (inv_smul_smul₀ hs_ne _).symm
          _ = s⁻¹ • (s • A_neg.linear w) := by rw [hlin_s]
          _ = A_neg.linear w := inv_smul_smul₀ hs_ne _
      change e_neg.symm (A_pos.linear w) = w
      rw [hlin_w]
      exact e_neg.symm_apply_apply w
    have hInner_pos : 0 < inner ℝ ν (M ν) := by
      by_contra h_not_pos
      have h_le : inner ℝ ν (M ν) ≤ 0 := not_lt.mp h_not_pos
      let D : ℝ := ‖ν‖ + ‖M ν‖ + 1
      have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg ν, norm_nonneg (M ν)]
      let η : ℝ := ρ / (2 * D)
      have hη_pos : 0 < η := div_pos hρ (by linarith)
      have hη_ne : η ≠ 0 := ne_of_gt hη_pos
      have hηD : η * D = ρ / 2 := by dsimp [η]; field_simp [ne_of_gt hD_pos]
      let x_pos : R3 := z + η • ν
      let x_neg : R3 := z + η • (M ν)
      have hx_pos_ball : x_pos ∈ Metric.ball z ρ := by
        rw [Metric.mem_ball, dist_eq_norm, show x_pos - z = η • ν by dsimp [x_pos]; abel,
            norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        have hle : ‖ν‖ < D := by dsimp [D]; linarith [norm_nonneg (M ν)]
        nlinarith [mul_lt_mul_of_pos_left hle hη_pos]
      have hx_neg_ball : x_neg ∈ Metric.ball z ρ := by
        rw [Metric.mem_ball, dist_eq_norm, show x_neg - z = η • (M ν) by dsimp [x_neg]; abel,
            norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        have hle : ‖M ν‖ < D := by dsimp [D]; linarith [norm_nonneg ν]
        nlinarith [mul_lt_mul_of_pos_left hle hη_pos]
      have hb_pos : b x_pos = A_pos z + η • A_pos.linear ν := by
        have hsub : x_pos - z = η • ν := by dsimp [x_pos]; abel
        have hge : 0 ≤ inner ℝ ν (x_pos - z) := by
          rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq]
          exact mul_nonneg (le_of_lt hη_pos) (le_of_lt hν_sq_pos)
        rw [hPos x_pos hx_pos_ball hge]
        have hdiff := hAffSub A_pos x_pos z
        rw [hsub, map_smul] at hdiff
        calc A_pos x_pos = A_pos z + (A_pos x_pos - A_pos z) := by abel
          _ = A_pos z + η • A_pos.linear ν := by rw [hdiff]
      have hb_neg : b x_neg = A_neg z + η • A_neg.linear (M ν) := by
        have hsub : x_neg - z = η • (M ν) := by dsimp [x_neg]; abel
        have hle' : inner ℝ ν (x_neg - z) ≤ 0 := by
          rw [hsub, inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hη_pos) h_le
        rw [hNeg x_neg hx_neg_ball hle']
        have hdiff := hAffSub A_neg x_neg z
        rw [hsub, map_smul] at hdiff
        calc A_neg x_neg = A_neg z + (A_neg x_neg - A_neg z) := by abel
          _ = A_neg z + η • A_neg.linear (M ν) := by rw [hdiff]
      have hAM : A_neg.linear (M ν) = A_pos.linear ν :=
        LinearMap.congr_fun hComp_neg_M ν
      have hb_eq : b x_neg = b x_pos := by rw [hb_neg, hb_pos, hz_eq, hAM]
      have hx_eq : x_neg = x_pos :=
        hInj (hBallX hx_neg_ball) (hBallX hx_pos_ball) hb_eq
      have hη_vec : η • (M ν) = η • ν := by
        calc η • (M ν) = x_neg - z := by dsimp [x_neg]; abel
          _ = x_pos - z := by rw [hx_eq]
          _ = η • ν := by dsimp [x_pos]; abel
      have hMν_eq : M ν = ν := by
        calc M ν = η⁻¹ • (η • (M ν)) := (inv_smul_smul₀ hη_ne _).symm
          _ = η⁻¹ • (η • ν) := by rw [hη_vec]
          _ = ν := inv_smul_smul₀ hη_ne _
      rw [hMν_eq, real_inner_self_eq_norm_sq] at h_le
      linarith
    let α : ℝ := inner ℝ ν (M ν) / ‖ν‖ ^ 2
    have hα_pos : 0 < α := div_pos hInner_pos hν_sq_pos
    let γ : ℝ := Real.sqrt α
    have hγ_pos : 0 < γ := Real.sqrt_pos_of_pos hα_pos
    have hγ1_ne : γ + 1 ≠ 0 := by linarith
    have hγ_sq : γ * γ = α := by
      have hsq : γ ^ 2 = α := Real.sq_sqrt (le_of_lt hα_pos)
      linarith [show γ * γ = γ ^ 2 by ring]
    let u : R3 := M ν - α • ν
    have hu_perp : inner ℝ ν u = 0 := by
      dsimp [u, α]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hν_sq_ne, sub_self]
    have hMu : M u = u := hM_perp u hu_perp
    let v_N : R3 := (γ - 1) • ν + (1 / (γ + 1)) • u
    let N : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => x + (inner ℝ ν x / ‖ν‖ ^ 2) • v_N
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add]
    }
    have hN_perp : ∀ w : R3, inner ℝ ν w = 0 → N w = w := by
      intro w hw
      change w + (inner ℝ ν w / ‖ν‖ ^ 2) • v_N = w
      rw [hw, zero_div, zero_smul, add_zero]
    have hNu : N u = u := hN_perp u hu_perp
    have hNν : N ν = γ • ν + (1 / (γ + 1)) • u := by
      change ν + (inner ℝ ν ν / ‖ν‖ ^ 2) • v_N = γ • ν + (1 / (γ + 1)) • u
      rw [real_inner_self_eq_norm_sq, div_self hν_sq_ne, one_smul]
      dsimp [v_N]
      rw [← add_assoc, show ν + (γ - 1) • ν = (1 + (γ - 1)) • ν by rw [add_smul, one_smul],
          show 1 + (γ - 1) = γ by ring]
    have hNNν : N (N ν) = M ν := by
      rw [hNν, map_add, map_smul, map_smul, hNν, hNu, smul_add, smul_smul, smul_smul,
          add_assoc, ← add_smul, hγ_sq]
      have hcoeff : γ * (1 / (γ + 1)) + 1 / (γ + 1) = 1 := by
        field_simp [hγ1_ne]
      rw [hcoeff, one_smul]
      dsimp [u]
      abel
    have hM_eq_NN : M = N.comp N := by
      apply LinearMap.ext
      intro x
      let c : ℝ := inner ℝ ν x / ‖ν‖ ^ 2
      let w : R3 := x - c • ν
      have hw_perp : inner ℝ ν w = 0 := by
        dsimp [w, c]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hν_sq_ne, sub_self]
      have hx_decomp : x = c • ν + w := by dsimp [w]; abel
      calc M x = M (c • ν + w) := by rw [← hx_decomp]
        _ = c • M ν + M w := by rw [map_add, map_smul]
        _ = c • N (N ν) + N (N w) := by rw [hNNν, hM_perp w hw_perp, hN_perp w hw_perp, hN_perp w hw_perp]
        _ = N (N (c • ν + w)) := by rw [map_add, map_add, map_smul, map_smul]
        _ = (N.comp N) x := by rw [← hx_decomp]; rfl
    have hDet_M_sq : LinearMap.det M = LinearMap.det N * LinearMap.det N := by
      rw [hM_eq_NN, LinearMap.det_comp]
    have hDet_N_ne : LinearMap.det N ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDet_M_sq
      exact hDet_M_ne hDet_M_sq
    have hDet_M_pos : 0 < LinearMap.det M := by
      rw [hDet_M_sq]
      exact mul_self_pos.mpr hDet_N_ne
    have hDet_neg_sq : 0 < LinearMap.det A_neg.linear * LinearMap.det A_neg.linear :=
      mul_self_pos.mpr hDet_neg
    rw [hDet_rel, ← mul_assoc]
    exact mul_pos hDet_neg_sq hDet_M_pos

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_max01 : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    ((hCont_coord 0).abs).max ((hCont_coord 1).abs)
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact ((hCont_max01.sub continuous_const).abs).max ((hCont_coord 2).abs)

  let openBox : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set R3 :=
    fun a₀ b₀ a₁ b₁ a₂ b₂ =>
      {x : R3 | a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁ ∧ a₂ < x 2 ∧ x 2 < b₂}
  have hOpenBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ, IsOpen (openBox a₀ b₀ a₁ b₁ a₂ b₂) := by
    intro a₀ b₀ a₁ b₁ a₂ b₂
    exact (isOpen_lt continuous_const (hCont_coord 0)).inter
      ((isOpen_lt (hCont_coord 0) continuous_const).inter
        ((isOpen_lt continuous_const (hCont_coord 1)).inter
          ((isOpen_lt (hCont_coord 1) continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 2)).inter
              (isOpen_lt (hCont_coord 2) continuous_const)))))
  have hConvLtLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a < c → a < d →
      a < α * c + β * d := by
    intro α β a c d hα hβ hαβ hc hd
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [zero_mul, zero_add, hβ1, one_mul]
      exact hd
    · calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ < α * c + β * d :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hα_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
  have hConvLtHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c < b → d < b →
      α * c + β * d < b := by
    intro α β b c d hα hβ hαβ hc hd
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [zero_mul, zero_add, hβ1, one_mul]
      exact hd
    · calc α * c + β * d
          < α * b + β * b :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
  have hConvexBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ, Convex ℝ (openBox a₀ b₀ a₁ b₁ a₂ b₂) := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hConvLtLo hα hβ hαβ hx0a hy0a, hConvLtHi hα hβ hαβ hx0b hy0b,
      hConvLtLo hα hβ hαβ hx1a hy1a, hConvLtHi hα hβ hαβ hx1b hy1b,
      hConvLtLo hα hβ hαβ hx2a hy2a, hConvLtHi hα hβ hαβ hx2b hy2b⟩

  let openRing : ℝ → ℝ → ℝ → ℝ → Set R3 :=
    fun a b z₀ z₁ =>
      {x : R3 | a < max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) < b ∧ z₀ < x 2 ∧ x 2 < z₁}
  have hOpenRing : ∀ a b z₀ z₁ : ℝ, IsOpen (openRing a b z₀ z₁) := by
    intro a b z₀ z₁
    exact (isOpen_lt continuous_const hCont_max01).inter
      ((isOpen_lt hCont_max01 continuous_const).inter
        ((isOpen_lt continuous_const (hCont_coord 2)).inter
          (isOpen_lt (hCont_coord 2) continuous_const)))
  have hElimRing : ∀ {O : Set R3} {P : Set R3 → Prop},
      (∀ B : Set R3, IsOpen B → Convex ℝ B → B ⊆ O → P B) →
      (∀ Ω₁ Ω₂ : Set R3, IsOpen Ω₁ → IsOpen Ω₂ → Ω₁ ⊆ O → Ω₂ ⊆ O →
        (Ω₁ ∩ Ω₂).Nonempty → P Ω₁ → P Ω₂ → P (Ω₁ ∪ Ω₂)) →
      ∀ a b z₀ z₁ : ℝ, 0 < a → a < b → z₀ < z₁ → openRing a b z₀ z₁ ⊆ O →
      P (openRing a b z₀ z₁) := by
    intro O P hBase hUnion a b z₀ z₁ ha hab hz hSubO
    let B_E := openBox a b (-b) b z₀ z₁
    let B_N := openBox (-b) b a b z₀ z₁
    let B_W := openBox (-b) (-a) (-b) b z₀ z₁
    let B_S := openBox (-b) b (-b) (-a) z₀ z₁
    have hEqBoxes : openRing a b z₀ z₁ = ((B_E ∪ B_N) ∪ B_W) ∪ B_S := by
      ext x
      simp only [openRing, B_E, B_N, B_W, B_S, openBox, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hm_lo, hm_hi, hz_lo, hz_hi⟩
        have hx0_abs : |x 0| < b := lt_of_le_of_lt (le_max_left _ _) hm_hi
        have hx1_abs : |x 1| < b := lt_of_le_of_lt (le_max_right _ _) hm_hi
        obtain ⟨hx0_lo, hx0_hi⟩ := abs_lt.mp hx0_abs
        obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1_abs
        rcases lt_max_iff.mp hm_lo with h0_big | h1_big
        · rcases lt_abs.mp h0_big with h0_pos | h0_neg
          · left; left; left; exact ⟨h0_pos, hx0_hi, hx1_lo, hx1_hi, hz_lo, hz_hi⟩
          · left; right; exact ⟨hx0_lo, by linarith, hx1_lo, hx1_hi, hz_lo, hz_hi⟩
        · rcases lt_abs.mp h1_big with h1_pos | h1_neg
          · left; left; right; exact ⟨hx0_lo, hx0_hi, h1_pos, hx1_hi, hz_lo, hz_hi⟩
          · right; exact ⟨hx0_lo, hx0_hi, hx1_lo, by linarith, hz_lo, hz_hi⟩
      · rintro (((hE | hN) | hW) | hS)
        · rcases hE with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le h0a (le_abs_self _)) (le_max_left _ _),
            max_lt (abs_lt.mpr ⟨by linarith, h0b⟩) (abs_lt.mpr ⟨h1a, h1b⟩), hza, hzb⟩
        · rcases hN with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le h1a (le_abs_self _)) (le_max_right _ _),
            max_lt (abs_lt.mpr ⟨h0a, h0b⟩) (abs_lt.mpr ⟨by linarith, h1b⟩), hza, hzb⟩
        · rcases hW with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (neg_le_abs _)) (le_max_left _ _),
            max_lt (abs_lt.mpr ⟨h0a, by linarith⟩) (abs_lt.mpr ⟨h1a, h1b⟩), hza, hzb⟩
        · rcases hS with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (neg_le_abs _)) (le_max_right _ _),
            max_lt (abs_lt.mpr ⟨h0a, h0b⟩) (abs_lt.mpr ⟨h1a, by linarith⟩), hza, hzb⟩
    have hSubAll : ((B_E ∪ B_N) ∪ B_W) ∪ B_S ⊆ O := by rw [← hEqBoxes]; exact hSubO
    have hSubE : B_E ⊆ O := fun _ hx => hSubAll (Or.inl (Or.inl (Or.inl hx)))
    have hSubN : B_N ⊆ O := fun _ hx => hSubAll (Or.inl (Or.inl (Or.inr hx)))
    have hSubW : B_W ⊆ O := fun _ hx => hSubAll (Or.inl (Or.inr hx))
    have hSubS : B_S ⊆ O := fun _ hx => hSubAll (Or.inr hx)
    have hOE : IsOpen B_E := hOpenBox _ _ _ _ _ _
    have hON : IsOpen B_N := hOpenBox _ _ _ _ _ _
    have hOW : IsOpen B_W := hOpenBox _ _ _ _ _ _
    have hOS : IsOpen B_S := hOpenBox _ _ _ _ _ _
    have hPE : P B_E := hBase B_E hOE (hConvexBox _ _ _ _ _ _) hSubE
    have hPN : P B_N := hBase B_N hON (hConvexBox _ _ _ _ _ _) hSubN
    have hPW : P B_W := hBase B_W hOW (hConvexBox _ _ _ _ _ _) hSubW
    have hPS : P B_S := hBase B_S hOS (hConvexBox _ _ _ _ _ _) hSubS
    let m : ℝ := (a + b) / 2
    let z_m : ℝ := (z₀ + z₁) / 2
    have hNe1 : (B_E ∩ B_N).Nonempty := by
      refine ⟨BraidClosure.mkR3 m m z_m, ?_, ?_⟩
      · change a < m ∧ m < b ∧ -b < m ∧ m < b ∧ z₀ < z_m ∧ z_m < z₁
        dsimp [m, z_m]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · change -b < m ∧ m < b ∧ a < m ∧ m < b ∧ z₀ < z_m ∧ z_m < z₁
        dsimp [m, z_m]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPEN : P (B_E ∪ B_N) := hUnion B_E B_N hOE hON hSubE hSubN hNe1 hPE hPN
    have hNe2 : ((B_E ∪ B_N) ∩ B_W).Nonempty := by
      refine ⟨BraidClosure.mkR3 (-m) m z_m, Or.inr ?_, ?_⟩
      · change -b < -m ∧ -m < b ∧ a < m ∧ m < b ∧ z₀ < z_m ∧ z_m < z₁
        dsimp [m, z_m]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · change -b < -m ∧ -m < -a ∧ -b < m ∧ m < b ∧ z₀ < z_m ∧ z_m < z₁
        dsimp [m, z_m]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPENW : P ((B_E ∪ B_N) ∪ B_W) :=
      hUnion (B_E ∪ B_N) B_W (hOE.union hON) hOW (Set.union_subset hSubE hSubN) hSubW hNe2 hPEN hPW
    have hNe3 : (((B_E ∪ B_N) ∪ B_W) ∩ B_S).Nonempty := by
      refine ⟨BraidClosure.mkR3 (-m) (-m) z_m, Or.inr ?_, ?_⟩
      · change -b < -m ∧ -m < -a ∧ -b < -m ∧ -m < b ∧ z₀ < z_m ∧ z_m < z₁
        dsimp [m, z_m]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · change -b < -m ∧ -m < b ∧ -b < -m ∧ -m < -a ∧ z₀ < z_m ∧ z_m < z₁
        dsimp [m, z_m]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPENWS : P (((B_E ∪ B_N) ∪ B_W) ∪ B_S) :=
      hUnion ((B_E ∪ B_N) ∪ B_W) B_S ((hOE.union hON).union hOW) hOS
        (Set.union_subset (Set.union_subset hSubE hSubN) hSubW) hSubS hNe3 hPENW hPS
    rwa [hEqBoxes]

  let radialScale : R3 → ℝ → R3 := fun u lam =>
    let M : ℝ := max (|u 0|) (|u 1|)
    let c : ℝ := (2 + lam * (M - 2)) / M
    BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)
  have hRadialBound : ∀ (u : R3) (lam : ℝ),
      plTorusDist u < 1 → lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
      plTorusDist (radialScale u lam) = lam * plTorusDist u ∧
      dist u (radialScale u lam) ≤ 2 * |lam - 1| := by
    intro u lam hu hlam
    let M : ℝ := max (|u 0|) (|u 1|)
    have h1 : |M - 2| < 1 := lt_of_le_of_lt (le_max_left _ _) hu
    have h2 : |u 2| < 1 := lt_of_le_of_lt (le_max_right _ _) hu
    obtain ⟨hM2_lo, hM2_hi⟩ := abs_lt.mp h1
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    rcases hlam with ⟨hlam_lo, hlam_hi⟩
    have hlam_nonneg : 0 ≤ lam := by linarith
    have hnum_pos : 0 < 2 + lam * (M - 2) := by nlinarith
    let c : ℝ := (2 + lam * (M - 2)) / M
    have hc_pos : 0 < c := div_pos hnum_pos hM_pos
    have hr0 : (radialScale u lam) 0 = c * u 0 := rfl
    have hr1 : (radialScale u lam) 1 = c * u 1 := rfl
    have hr2 : (radialScale u lam) 2 = lam * u 2 := rfl
    have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
      dsimp [c, M]
      exact div_mul_cancel₀ _ hM_ne
    have hdist_torus : plTorusDist (radialScale u lam) = lam * plTorusDist u := by
      dsimp [plTorusDist]
      rw [hr0, hr1, hr2, hmax_c, show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
          abs_mul, abs_mul, abs_of_nonneg hlam_nonneg, ← mul_max_of_nonneg _ _ hlam_nonneg]
    refine ⟨hdist_torus, ?_⟩
    rw [dist_comm, dist_eq_norm]
    let w : R3 := radialScale u lam - u
    have hc_sub : c - 1 = ((lam - 1) * (M - 2)) / M := by
      dsimp [c]
      field_simp [hM_ne]
      ring
    have hw_coord01 : ∀ i : Fin 3, (i = 0 ∨ i = 1) → |w i| ≤ |lam - 1| := by
      intro i hi
      have hui_le : |u i| ≤ M := by
        rcases hi with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hwi_eq : w i = (c - 1) * u i := by
        rcases hi with rfl | rfl
        · change c * u 0 - u 0 = (c - 1) * u 0; ring
        · change c * u 1 - u 1 = (c - 1) * u 1; ring
      rw [hwi_eq, hc_sub, div_mul_eq_mul_div, abs_div, abs_mul, abs_mul, abs_of_pos hM_pos]
      refine (div_le_iff₀ hM_pos).mpr ?_
      have hprod1 : |M - 2| * |u i| ≤ 1 * M :=
        mul_le_mul (le_of_lt h1) hui_le (abs_nonneg _) zero_le_one
      calc |lam - 1| * |M - 2| * |u i|
          = |lam - 1| * (|M - 2| * |u i|) := by ring
        _ ≤ |lam - 1| * (1 * M) := mul_le_mul_of_nonneg_left hprod1 (abs_nonneg _)
        _ = |lam - 1| * M := by ring
    have hw0 : |w 0| ≤ |lam - 1| := hw_coord01 0 (Or.inl rfl)
    have hw1 : |w 1| ≤ |lam - 1| := hw_coord01 1 (Or.inr rfl)
    have hw2 : |w 2| ≤ |lam - 1| := by
      have hw2_eq : w 2 = (lam - 1) * u 2 := by
        change lam * u 2 - u 2 = (lam - 1) * u 2; ring
      rw [hw2_eq, abs_mul]
      calc |lam - 1| * |u 2| ≤ |lam - 1| * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg _)
        _ = |lam - 1| := mul_one _
    have hsq0 : |w 0| ^ 2 ≤ |lam - 1| ^ 2 := by nlinarith [abs_nonneg (w 0)]
    have hsq1 : |w 1| ^ 2 ≤ |lam - 1| ^ 2 := by nlinarith [abs_nonneg (w 1)]
    have hsq2 : |w 2| ^ 2 ≤ |lam - 1| ^ 2 := by nlinarith [abs_nonneg (w 2)]
    have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
    rw [Fin.sum_univ_three] at hnorm_sq
    have hd0 : ‖w.ofLp 0‖ ^ 2 = |w 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hd1 : ‖w.ofLp 1‖ ^ 2 = |w 1| ^ 2 := by simp [Real.norm_eq_abs]
    have hd2 : ‖w.ofLp 2‖ ^ 2 = |w 2| ^ 2 := by simp [Real.norm_eq_abs]
    have h2abs : 0 ≤ 2 * |lam - 1| := by linarith [abs_nonneg (lam - 1)]
    nlinarith [norm_nonneg w]

  
  have hOrientedOfCover : ∀ (X O : Set R3) (b : R3 → R3),
      IsPiecewiseAffineMapOn X b →
      Set.InjOn b X →
      IsOpen O → O.Nonempty → O ⊆ X → X ⊆ closure O →
      (∀ P : Set R3 → Prop,
        (∀ B : Set R3, IsOpen B → Convex ℝ B → B ⊆ O → P B) →
        (∀ Ω₁ Ω₂ : Set R3, IsOpen Ω₁ → IsOpen Ω₂ → Ω₁ ⊆ O → Ω₂ ⊆ O →
          (Ω₁ ∩ Ω₂).Nonempty → P Ω₁ → P Ω₂ → P (Ω₁ ∪ Ω₂)) →
        P O) →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ HasOrientedPAOn σ X b := by
    intro X O b hPA hInj hOpenO _ hSubOX hClosOX hElim
    obtain ⟨hCont, cells, hPart, hAff⟩ := hPA
    have hPA' : IsPiecewiseAffineMapOn X b := ⟨hCont, cells, hPart, hAff⟩
    have hClosIntCell : ∀ H ∈ cells, polyCellSet H = closure (interior (polyCellSet H)) := by
      intro H hH
      rw [(hConvexCell H).closure_interior_eq_closure_of_nonempty_interior (hPart.1 H hH),
          (hClosedCell H).closure_eq]
    have hSubAffInOpen : ∀ {V : Set R3}, IsOpen V → V.Nonempty → V ⊆ X →
        ∃ (W : Set R3) (A : R3 →ᵃ[ℝ] R3),
          IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ Set.EqOn b A W := by
      intro V hOpenV ⟨x, hx⟩ hSubVX
      have hxX : x ∈ X := hSubVX hx
      rw [hPart.2.2] at hxX
      rcases hxX with ⟨H, hH, hxH⟩
      rw [hClosIntCell H hH] at hxH
      obtain ⟨y, hyV, hyInt⟩ := mem_closure_iff.mp hxH V hOpenV hx
      obtain ⟨A, hA⟩ := hAff H hH
      exact ⟨V ∩ interior (polyCellSet H), A, hOpenV.inter isOpen_interior, ⟨y, hyV, hyInt⟩,
        Set.inter_subset_left,
        hA.mono (Set.Subset.trans Set.inter_subset_right interior_subset)⟩
    let P : Set R3 → Prop := fun Ω =>
      ∀ (A₀ A₁ : R3 →ᵃ[ℝ] R3) (U₀ U₁ : Set R3),
        IsOpen U₀ → U₀.Nonempty → U₀ ⊆ Ω → Set.EqOn b A₀ U₀ →
        IsOpen U₁ → U₁.Nonempty → U₁ ⊆ Ω → Set.EqOn b A₁ U₁ →
        0 < LinearMap.det A₀.linear * LinearMap.det A₁.linear
    have hBase : ∀ B : Set R3, IsOpen B → Convex ℝ B → B ⊆ O → P B := by
      intro B hOpenB hConvB hSubBO A₀ A₁ U₀ U₁
        hOpenU₀ hNeU₀ hSubU₀ hEq₀ hOpenU₁ hNeU₁ hSubU₁ hEq₁
      have hSubBX : B ⊆ X := Set.Subset.trans hSubBO hSubOX
      obtain ⟨p₀, hp₀, p₁, hp₁, hDich⟩ :=
        hStep2_dichotomy hPA' hOpenB hConvB hSubBX hOpenU₀ hNeU₀ hSubU₀ hOpenU₁ hNeU₁ hSubU₁
      let γ : ℝ → R3 := fun t => p₀ + t • (p₁ - p₀)
      let S_sgn : ℝ → Set ℝ := fun ε =>
        {t : ℝ | ∃ r : ℝ, 0 < r ∧ Metric.ball (γ t) r ⊆ B ∧
          ∀ (A : R3 →ᵃ[ℝ] R3) (W : Set R3),
            IsOpen W → W.Nonempty → W ⊆ Metric.ball (γ t) r → Set.EqOn b A W →
            0 < ε * LinearMap.det A.linear}
      have hOpenS : ∀ ε : ℝ, IsOpen (S_sgn ε) := by
        intro ε
        rw [Metric.isOpen_iff]
        rintro t₀ ⟨r₀, hr₀, hBall₀, hProp₀⟩
        let D : ℝ := ‖p₁ - p₀‖ + 1
        have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg (p₁ - p₀)]
        let δ : ℝ := r₀ / (2 * D)
        have hδ_pos : 0 < δ := div_pos hr₀ (by linarith)
        have hδD : δ * D = r₀ / 2 := by dsimp [δ]; field_simp [ne_of_gt hD_pos]
        refine ⟨δ, hδ_pos, fun t ht => ?_⟩
        have ht_lt : |t - t₀| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at ht
        have hBallSub : Metric.ball (γ t) (r₀ / 2) ⊆ Metric.ball (γ t₀) r₀ := by
          intro x hx
          have hx_lt : dist x (γ t) < r₀ / 2 := Metric.mem_ball.mp hx
          have hγ_dist : dist (γ t) (γ t₀) < r₀ / 2 := by
            rw [dist_eq_norm]
            have hsub : γ t - γ t₀ = (t - t₀) • (p₁ - p₀) := by
              dsimp [γ]; rw [sub_smul]; abel
            rw [hsub, norm_smul, Real.norm_eq_abs]
            have h1 : |t - t₀| * ‖p₁ - p₀‖ ≤ |t - t₀| * D :=
              mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) (abs_nonneg _)
            have h2 : |t - t₀| * D < δ * D := mul_lt_mul_of_pos_right ht_lt hD_pos
            linarith
          rw [Metric.mem_ball]
          linarith [dist_triangle x (γ t) (γ t₀)]
        refine ⟨r₀ / 2, by linarith, Set.Subset.trans hBallSub hBall₀,
          fun A W hOW hNeW hSubW hEqW =>
            hProp₀ A W hOW hNeW (Set.Subset.trans hSubW hBallSub) hEqW⟩
      have hDisjS : Disjoint (S_sgn 1) (S_sgn (-1)) := by
        rw [Set.disjoint_left]
        rintro t ⟨r₁, hr₁, hB₁, hP₁⟩ ⟨r₂, hr₂, _, hP₂⟩
        let r : ℝ := min r₁ r₂
        have hr : 0 < r := lt_min hr₁ hr₂
        have hSubX : Metric.ball (γ t) r ⊆ X :=
          Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _))
            (Set.Subset.trans hB₁ hSubBX)
        obtain ⟨W, A, hOW, hNeW, hSubW, hEqW⟩ :=
          hSubAffInOpen Metric.isOpen_ball ⟨γ t, Metric.mem_ball_self hr⟩ hSubX
        have h1 : 0 < (1 : ℝ) * LinearMap.det A.linear :=
          hP₁ A W hOW hNeW
            (Set.Subset.trans hSubW (Metric.ball_subset_ball (min_le_left _ _))) hEqW
        have h2 : 0 < (-1 : ℝ) * LinearMap.det A.linear :=
          hP₂ A W hOW hNeW
            (Set.Subset.trans hSubW (Metric.ball_subset_ball (min_le_right _ _))) hEqW
        linarith
      have hCoverS : Set.Icc (0 : ℝ) 1 ⊆ S_sgn 1 ∪ S_sgn (-1) := by
        intro t ht
        obtain ⟨ρ, hρ, hBallB, hCases⟩ := hDich t ht
        have hBallX : Metric.ball (γ t) ρ ⊆ X := Set.Subset.trans hBallB hSubBX
        rcases hCases with ⟨A_ball, hEq_ball⟩ | ⟨ν, A_neg, A_pos, hν, hEq_neg, hEq_pos⟩
        · obtain ⟨_, hDetNe⟩ := hAffDetNe hInj Metric.isOpen_ball
            ⟨γ t, Metric.mem_ball_self hρ⟩ hBallX hEq_ball
          rcases lt_or_gt_of_ne hDetNe with hNeg | hPos
          · right
            refine ⟨ρ, hρ, hBallB, fun A W hOW hNeW hSubW hEqW => ?_⟩
            have hLinEq : A.linear = A_ball.linear :=
              hAffUnique hOW hNeW (hEqW.symm.trans (hEq_ball.mono hSubW))
            rw [hLinEq]
            linarith
          · left
            refine ⟨ρ, hρ, hBallB, fun A W hOW hNeW hSubW hEqW => ?_⟩
            have hLinEq : A.linear = A_ball.linear :=
              hAffUnique hOW hNeW (hEqW.symm.trans (hEq_ball.mono hSubW))
            rw [hLinEq]
            linarith
        · have hProdPos : 0 < LinearMap.det A_neg.linear * LinearMap.det A_pos.linear :=
            hWallCross hInj hρ hBallX hν hEq_neg hEq_pos
          have hDetNegNe : LinearMap.det A_neg.linear ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hProdPos; exact lt_irrefl 0 hProdPos
          let ε : ℝ := if 0 < LinearMap.det A_neg.linear then 1 else -1
          have hε_cases : ε = 1 ∨ ε = -1 := by
            dsimp [ε]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hε_neg : 0 < ε * LinearMap.det A_neg.linear := by
            dsimp [ε]
            split_ifs with hgt
            · linarith
            · have hlt : LinearMap.det A_neg.linear < 0 :=
                lt_of_le_of_ne (not_lt.mp hgt) hDetNegNe
              linarith
          have hε_pos : 0 < ε * LinearMap.det A_pos.linear := by
            rcases hε_cases with h1 | hm1
            · rw [h1] at hε_neg ⊢; nlinarith
            · rw [hm1] at hε_neg ⊢; nlinarith
          have hMemε : t ∈ S_sgn ε := by
            refine ⟨ρ, hρ, hBallB, fun A W hOW hNeW hSubW hEqW => ?_⟩
            have hNotSubWall : ¬ (W ⊆ {x : R3 | inner ℝ ν x = inner ℝ ν (γ t)}) := by
              intro hSubWall
              have hEmpty := (hPlaneEmptyInt ν (inner ℝ ν (γ t)) hν).2
              have hWInt : W ⊆ interior {x : R3 | inner ℝ ν x = inner ℝ ν (γ t)} :=
                interior_maximal hSubWall hOW
              rw [hEmpty, Set.subset_empty_iff] at hWInt
              exact hNeW.ne_empty hWInt
            have hExOff : ∃ w₀ ∈ W, inner ℝ ν (w₀ - γ t) ≠ 0 := by
              by_contra hAll0
              apply hNotSubWall
              intro w hw
              have h0 : inner ℝ ν (w - γ t) = 0 := by
                by_contra hne
                exact hAll0 ⟨w, hw, hne⟩
              rw [inner_sub_right] at h0
              exact sub_eq_zero.mp h0
            obtain ⟨w₀, hw₀W, hw₀_ne⟩ := hExOff
            rcases lt_or_gt_of_ne hw₀_ne with hw₀_lt | hw₀_gt
            · let W' : Set R3 := W ∩ {x : R3 | inner ℝ ν (x - γ t) < 0}
              have hOW' : IsOpen W' :=
                hOW.inter (isOpen_lt
                  (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
              have hEqW' : Set.EqOn A A_neg W' := fun x hx =>
                (hEqW hx.1).symm.trans (hEq_neg x (hSubW hx.1) (le_of_lt hx.2))
              have hLinEq : A.linear = A_neg.linear := hAffUnique hOW' ⟨w₀, hw₀W, hw₀_lt⟩ hEqW'
              rwa [hLinEq]
            · let W' : Set R3 := W ∩ {x : R3 | 0 < inner ℝ ν (x - γ t)}
              have hOW' : IsOpen W' :=
                hOW.inter (isOpen_lt continuous_const
                  (continuous_const.inner (continuous_id.sub continuous_const)))
              have hEqW' : Set.EqOn A A_pos W' := fun x hx =>
                (hEqW hx.1).symm.trans (hEq_pos x (hSubW hx.1) (le_of_lt hx.2))
              have hLinEq : A.linear = A_pos.linear := hAffUnique hOW' ⟨w₀, hw₀W, hw₀_gt⟩ hEqW'
              rwa [hLinEq]
          rcases hε_cases with h1 | hm1
          · left; rwa [← h1]
          · right; rwa [← hm1]
      have hUniformSgn : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Set.Icc (0 : ℝ) 1 ⊆ S_sgn ε := by
        have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        rcases hCoverS h0_mem with h0_pos | h0_neg
        · exact ⟨1, Or.inl rfl,
            isPreconnected_Icc.subset_left_of_subset_union (hOpenS 1) (hOpenS (-1))
              hDisjS hCoverS ⟨0, h0_mem, h0_pos⟩⟩
        · refine ⟨-1, Or.inr rfl, ?_⟩
          have hCoverSwap : Set.Icc (0 : ℝ) 1 ⊆ S_sgn (-1) ∪ S_sgn 1 := by
            rw [Set.union_comm]; exact hCoverS
          exact isPreconnected_Icc.subset_left_of_subset_union (hOpenS (-1)) (hOpenS 1)
            hDisjS.symm hCoverSwap ⟨0, h0_mem, h0_neg⟩
      obtain ⟨ε, hε, hSubIcc⟩ := hUniformSgn
      obtain ⟨r₀, hr₀, _, hProp₀⟩ := hSubIcc ⟨le_rfl, zero_le_one⟩
      obtain ⟨r₁, hr₁, _, hProp₁⟩ := hSubIcc ⟨zero_le_one, le_rfl⟩
      have hγ0 : γ 0 = p₀ := by dsimp [γ]; rw [zero_smul, add_zero]
      have hγ1 : γ 1 = p₁ := by dsimp [γ]; rw [one_smul]; abel
      let W₀ : Set R3 := U₀ ∩ Metric.ball (γ 0) r₀
      have h0_det : 0 < ε * LinearMap.det A₀.linear :=
        hProp₀ A₀ W₀ (hOpenU₀.inter Metric.isOpen_ball)
          ⟨p₀, hp₀, by rw [hγ0]; exact Metric.mem_ball_self hr₀⟩
          Set.inter_subset_right (hEq₀.mono Set.inter_subset_left)
      let W₁ : Set R3 := U₁ ∩ Metric.ball (γ 1) r₁
      have h1_det : 0 < ε * LinearMap.det A₁.linear :=
        hProp₁ A₁ W₁ (hOpenU₁.inter Metric.isOpen_ball)
          ⟨p₁, hp₁, by rw [hγ1]; exact Metric.mem_ball_self hr₁⟩
          Set.inter_subset_right (hEq₁.mono Set.inter_subset_left)
      have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hmul := mul_pos h0_det h1_det
      calc 0 < (ε * LinearMap.det A₀.linear) * (ε * LinearMap.det A₁.linear) := hmul
        _ = (ε * ε) * (LinearMap.det A₀.linear * LinearMap.det A₁.linear) := by ring
        _ = LinearMap.det A₀.linear * LinearMap.det A₁.linear := by rw [hε_sq, one_mul]
    have hUnion : ∀ Ω₁ Ω₂ : Set R3, IsOpen Ω₁ → IsOpen Ω₂ → Ω₁ ⊆ O → Ω₂ ⊆ O →
        (Ω₁ ∩ Ω₂).Nonempty → P Ω₁ → P Ω₂ → P (Ω₁ ∪ Ω₂) := by
      intro Ω₁ Ω₂ hO₁ hO₂ hSub₁ hSub₂ hNe₁₂ hP₁ hP₂
        A₀ A₁ U₀ U₁ hOU₀ hNeU₀ hSubU₀ hEq₀ hOU₁ hNeU₁ hSubU₁ hEq₁
      obtain ⟨W_m, A_m, hOWm, hNeWm, hSubWm, hEqWm⟩ :=
        hSubAffInOpen (hO₁.inter hO₂) hNe₁₂
          (Set.Subset.trans Set.inter_subset_left (Set.Subset.trans hSub₁ hSubOX))
      have hWm_X : W_m ⊆ X :=
        Set.Subset.trans hSubWm
          (Set.Subset.trans Set.inter_subset_left (Set.Subset.trans hSub₁ hSubOX))
      obtain ⟨_, hDetAm⟩ := hAffDetNe hInj hOWm hNeWm hWm_X hEqWm
      have hLink : ∀ (A : R3 →ᵃ[ℝ] R3) (U : Set R3),
          IsOpen U → U.Nonempty → U ⊆ Ω₁ ∪ Ω₂ → Set.EqOn b A U →
          0 < LinearMap.det A.linear * LinearMap.det A_m.linear := by
        intro A U hOU ⟨u, hu⟩ hSubU hEqU
        rcases hSubU hu with hu₁ | hu₂
        · exact hP₁ A A_m (U ∩ Ω₁) W_m (hOU.inter hO₁) ⟨u, hu, hu₁⟩
            Set.inter_subset_right (hEqU.mono Set.inter_subset_left)
            hOWm hNeWm (Set.Subset.trans hSubWm Set.inter_subset_left) hEqWm
        · exact hP₂ A A_m (U ∩ Ω₂) W_m (hOU.inter hO₂) ⟨u, hu, hu₂⟩
            Set.inter_subset_right (hEqU.mono Set.inter_subset_left)
            hOWm hNeWm (Set.Subset.trans hSubWm Set.inter_subset_right) hEqWm
      have h0m := hLink A₀ U₀ hOU₀ hNeU₀ hSubU₀ hEq₀
      have h1m := hLink A₁ U₁ hOU₁ hNeU₁ hSubU₁ hEq₁
      have hm_sq : 0 < LinearMap.det A_m.linear * LinearMap.det A_m.linear :=
        mul_self_pos.mpr hDetAm
      nlinarith [mul_pos h0m h1m]
    have hPO : P O := hElim P hBase hUnion
    have hCellMeetO : ∀ H ∈ cells, (interior (polyCellSet H) ∩ O).Nonempty := by
      intro H hH
      obtain ⟨x, hxInt⟩ := hPart.1 H hH
      have hxX : x ∈ X := by
        rw [hPart.2.2]
        exact ⟨H, hH, interior_subset hxInt⟩
      exact mem_closure_iff.mp (hClosOX hxX) (interior (polyCellSet H)) isOpen_interior hxInt
    cases cells with
    | nil =>
      exact ⟨1, Or.inl rfl, hCont, [], hPart, fun _ h => absurd h List.not_mem_nil⟩
    | cons H₀ rest =>
      obtain ⟨A₀, hEq₀⟩ := hAff H₀ List.mem_cons_self
      let U_H₀ : Set R3 := interior (polyCellSet H₀) ∩ O
      have hOU₀ : IsOpen U_H₀ := isOpen_interior.inter hOpenO
      have hNeU₀ : U_H₀.Nonempty := hCellMeetO H₀ List.mem_cons_self
      have hEqU₀ : Set.EqOn b A₀ U_H₀ :=
        hEq₀.mono (Set.Subset.trans Set.inter_subset_left interior_subset)
      obtain ⟨_, hDetA₀⟩ := hAffDetNe hInj hOU₀ hNeU₀
        (Set.Subset.trans Set.inter_subset_right hSubOX) hEqU₀
      let σ : ℝ := if 0 < LinearMap.det A₀.linear then 1 else -1
      have hσ : σ = 1 ∨ σ = -1 := by
        dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hσ_A₀ : 0 < σ * LinearMap.det A₀.linear := by
        dsimp [σ]
        split_ifs with hgt
        · linarith
        · have hlt : LinearMap.det A₀.linear < 0 := lt_of_le_of_ne (not_lt.mp hgt) hDetA₀
          linarith
      refine ⟨σ, hσ, hCont, H₀ :: rest, hPart, fun H hH => ?_⟩
      obtain ⟨A_H, hEq_H⟩ := hAff H hH
      let U_H : Set R3 := interior (polyCellSet H) ∩ O
      have hProd : 0 < LinearMap.det A₀.linear * LinearMap.det A_H.linear :=
        hPO A₀ A_H U_H₀ U_H hOU₀ hNeU₀ Set.inter_subset_right hEqU₀
          (isOpen_interior.inter hOpenO) (hCellMeetO H hH) Set.inter_subset_right
          (hEq_H.mono (Set.Subset.trans Set.inter_subset_left interior_subset))
      have hσ_H : 0 < σ * LinearMap.det A_H.linear := by
        rcases hσ with h1 | hm1
        · rw [h1] at hσ_A₀ ⊢; nlinarith
        · rw [hm1] at hσ_A₀ ⊢; nlinarith
      exact ⟨A_H, hσ_H, hEq_H⟩

  
  refine ⟨?_, ?_⟩
  · 
    intro r₁ r₂ b hr₁ hr₁₂ hr₂ hPA hInj
    let O_shell : Set R3 := {x : R3 | r₁ < plTorusDist x ∧ plTorusDist x < r₂}
    have hOpen_Oshell : IsOpen O_shell :=
      (isOpen_lt continuous_const hCont_dist).inter (isOpen_lt hCont_dist continuous_const)
    let r_m : ℝ := (r₁ + r₂) / 2
    have hNe_Oshell : O_shell.Nonempty := by
      refine ⟨BraidClosure.mkR3 (2 + r_m) 0 0, ?_⟩
      have hd : plTorusDist (BraidClosure.mkR3 (2 + r_m) 0 0) = r_m := by
        change max (|max (|2 + r_m|) (|(0 : ℝ)|) - 2|) (|(0 : ℝ)|) = r_m
        have hpos : 0 < 2 + r_m := by dsimp [r_m]; linarith
        have hrm_pos : 0 < r_m := by dsimp [r_m]; linarith
        rw [abs_zero, abs_of_pos hpos, max_eq_left (le_of_lt hpos),
            show 2 + r_m - 2 = r_m by ring, abs_of_pos hrm_pos, max_eq_left (le_of_lt hrm_pos)]
      change r₁ < plTorusDist _ ∧ plTorusDist _ < r₂
      rw [hd]
      dsimp [r_m]
      exact ⟨by linarith, by linarith⟩
    have hSub_Oshell : O_shell ⊆ plTorusShell r₁ r₂ :=
      fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hClos_Oshell : plTorusShell r₁ r₂ ⊆ closure O_shell := by
      intro u ⟨hu_lo, hu_hi⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hu_lt1 : plTorusDist u < 1 := lt_of_le_of_lt hu_hi hr₂
      rcases lt_or_eq_of_le hu_lo with hgt | heq_lo
      · rcases lt_or_eq_of_le hu_hi with hlt | heq_hi
        · exact ⟨u, ⟨hgt, hlt⟩, by rw [dist_self]; exact hε⟩
        · have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
          let δ : ℝ := min (ε / 4) (min (1 / 4) ((r₂ - r₁) / (2 * r₂)))
          have hδ_pos : 0 < δ :=
            lt_min (by linarith) (lt_min (by norm_num) (div_pos (by linarith) (by linarith)))
          have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
          have hδ_le2 : δ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hδ_le3 : δ ≤ (r₂ - r₁) / (2 * r₂) := le_trans (min_le_right _ _) (min_le_right _ _)
          have hδ_r₂ : δ * r₂ ≤ (r₂ - r₁) / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hδ_le3 (le_of_lt hr₂_pos)
            have hsimp : ((r₂ - r₁) / (2 * r₂)) * r₂ = (r₂ - r₁) / 2 := by
              field_simp [ne_of_gt hr₂_pos]
            linarith
          let lam : ℝ := 1 - δ
          have hlam_mem : lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
          obtain ⟨hd_scale, hdist_scale⟩ := hRadialBound u lam hu_lt1 hlam_mem
          refine ⟨radialScale u lam, ?_, ?_⟩
          · change r₁ < plTorusDist _ ∧ plTorusDist _ < r₂
            rw [hd_scale, heq_hi]
            dsimp [lam]
            exact ⟨by nlinarith, by nlinarith⟩
          · have habs : |lam - 1| = δ := by
              rw [show lam - 1 = -δ by dsimp [lam]; ring, abs_neg, abs_of_pos hδ_pos]
            rw [habs] at hdist_scale
            linarith
      · let δ : ℝ := min (ε / 4) (min (1 / 4) ((r₂ - r₁) / (2 * r₁)))
        have hδ_pos : 0 < δ :=
          lt_min (by linarith) (lt_min (by norm_num) (div_pos (by linarith) (by linarith)))
        have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
        have hδ_le2 : δ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ_le3 : δ ≤ (r₂ - r₁) / (2 * r₁) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hδ_r₁ : δ * r₁ ≤ (r₂ - r₁) / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hδ_le3 (le_of_lt hr₁)
          have hsimp : ((r₂ - r₁) / (2 * r₁)) * r₁ = (r₂ - r₁) / 2 := by
            field_simp [ne_of_gt hr₁]
          linarith
        let lam : ℝ := 1 + δ
        have hlam_mem : lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
        obtain ⟨hd_scale, hdist_scale⟩ := hRadialBound u lam hu_lt1 hlam_mem
        refine ⟨radialScale u lam, ?_, ?_⟩
        · change r₁ < plTorusDist _ ∧ plTorusDist _ < r₂
          rw [hd_scale, ← heq_lo]
          dsimp [lam]
          exact ⟨by nlinarith, by nlinarith⟩
        · have habs : |lam - 1| = δ := by
            rw [show lam - 1 = δ by dsimp [lam]; ring, abs_of_pos hδ_pos]
          rw [habs] at hdist_scale
          linarith
    refine hOrientedOfCover (plTorusShell r₁ r₂) O_shell b hPA hInj
      hOpen_Oshell hNe_Oshell hSub_Oshell hClos_Oshell (fun P hBase hUnion => ?_)
    let R_out := openRing (2 + r₁) (2 + r₂) (-r₂) r₂
    let R_top := openRing (2 - r₂) (2 + r₂) r₁ r₂
    let R_in  := openRing (2 - r₂) (2 - r₁) (-r₂) r₂
    let R_bot := openRing (2 - r₂) (2 + r₂) (-r₂) (-r₁)
    have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
    have hEqRings : O_shell = ((R_out ∪ R_top) ∪ R_in) ∪ R_bot := by
      ext x
      simp only [O_shell, plTorusDist, R_out, R_top, R_in, R_bot, openRing,
        Set.mem_ofPred_eq, Set.mem_union]
      let M : ℝ := max (|x 0|) (|x 1|)
      change (r₁ < max (|M - 2|) (|x 2|) ∧ max (|M - 2|) (|x 2|) < r₂) ↔
        (((2 + r₁ < M ∧ M < 2 + r₂ ∧ -r₂ < x 2 ∧ x 2 < r₂) ∨
          (2 - r₂ < M ∧ M < 2 + r₂ ∧ r₁ < x 2 ∧ x 2 < r₂)) ∨
          (2 - r₂ < M ∧ M < 2 - r₁ ∧ -r₂ < x 2 ∧ x 2 < r₂)) ∨
          (2 - r₂ < M ∧ M < 2 + r₂ ∧ -r₂ < x 2 ∧ x 2 < -r₁)
      constructor
      · rintro ⟨hd_lo, hd_hi⟩
        obtain ⟨hM_hi', hx2_hi'⟩ := max_lt_iff.mp hd_hi
        obtain ⟨hM_lo, hM_hi⟩ := abs_lt.mp hM_hi'
        obtain ⟨hx2_lo, hx2_hi⟩ := abs_lt.mp hx2_hi'
        rcases lt_max_iff.mp hd_lo with hM_big | hx2_big
        · rcases lt_abs.mp hM_big with hM_pos | hM_neg
          · left; left; left; exact ⟨by linarith, by linarith, hx2_lo, hx2_hi⟩
          · left; right; exact ⟨by linarith, by linarith, hx2_lo, hx2_hi⟩
        · rcases lt_abs.mp hx2_big with hx2_pos | hx2_neg
          · left; left; right; exact ⟨by linarith, by linarith, hx2_pos, hx2_hi⟩
          · right; exact ⟨by linarith, by linarith, hx2_lo, by linarith⟩
      · rintro (((hOut | hTop) | hIn) | hBot)
        · rcases hOut with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_abs_self _)) (le_max_left _ _),
            max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨hza, hzb⟩)⟩
        · rcases hTop with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le hza (le_abs_self _)) (le_max_right _ _),
            max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, hzb⟩)⟩
        · rcases hIn with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (neg_le_abs _)) (le_max_left _ _),
            max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨hza, hzb⟩)⟩
        · rcases hBot with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (neg_le_abs _)) (le_max_right _ _),
            max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨hza, by linarith⟩)⟩
    have hSubAll : ((R_out ∪ R_top) ∪ R_in) ∪ R_bot ⊆ O_shell := by
      rw [← hEqRings]
    have hSubOut : R_out ⊆ O_shell := fun _ hx => hSubAll (Or.inl (Or.inl (Or.inl hx)))
    have hSubTop : R_top ⊆ O_shell := fun _ hx => hSubAll (Or.inl (Or.inl (Or.inr hx)))
    have hSubIn  : R_in ⊆ O_shell  := fun _ hx => hSubAll (Or.inl (Or.inr hx))
    have hSubBot : R_bot ⊆ O_shell := fun _ hx => hSubAll (Or.inr hx)
    have hOOut : IsOpen R_out := hOpenRing _ _ _ _
    have hOTop : IsOpen R_top := hOpenRing _ _ _ _
    have hOIn  : IsOpen R_in  := hOpenRing _ _ _ _
    have hOBot : IsOpen R_bot := hOpenRing _ _ _ _
    have hPOut : P R_out :=
      hElimRing hBase hUnion (2 + r₁) (2 + r₂) (-r₂) r₂ (by linarith) (by linarith) (by linarith) hSubOut
    have hPTop : P R_top :=
      hElimRing hBase hUnion (2 - r₂) (2 + r₂) r₁ r₂ (by linarith) (by linarith) hr₁₂ hSubTop
    have hPIn : P R_in :=
      hElimRing hBase hUnion (2 - r₂) (2 - r₁) (-r₂) r₂ (by linarith) (by linarith) (by linarith) hSubIn
    have hPBot : P R_bot :=
      hElimRing hBase hUnion (2 - r₂) (2 + r₂) (-r₂) (-r₁) (by linarith) (by linarith) (by linarith) hSubBot
    have hMaxPos : ∀ x₀ z₀ : ℝ, 0 < x₀ →
        max (|(BraidClosure.mkR3 x₀ 0 z₀) 0|) (|(BraidClosure.mkR3 x₀ 0 z₀) 1|) = x₀ := by
      intro x₀ z₀ hx₀
      change max (|x₀|) (|(0 : ℝ)|) = x₀
      rw [abs_zero, abs_of_pos hx₀, max_eq_left (le_of_lt hx₀)]
    have hNeR1 : (R_out ∩ R_top).Nonempty := by
      refine ⟨BraidClosure.mkR3 (2 + r_m) 0 r_m, ?_, ?_⟩
      · dsimp [R_out, openRing]
        rw [hMaxPos (2 + r_m) r_m (by dsimp [r_m]; linarith)]
        change 2 + r₁ < 2 + r_m ∧ 2 + r_m < 2 + r₂ ∧ -r₂ < r_m ∧ r_m < r₂
        dsimp [r_m]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · dsimp [R_top, openRing]
        rw [hMaxPos (2 + r_m) r_m (by dsimp [r_m]; linarith)]
        change 2 - r₂ < 2 + r_m ∧ 2 + r_m < 2 + r₂ ∧ r₁ < r_m ∧ r_m < r₂
        dsimp [r_m]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hP12 : P (R_out ∪ R_top) :=
      hUnion R_out R_top hOOut hOTop hSubOut hSubTop hNeR1 hPOut hPTop
    have hNeR2 : ((R_out ∪ R_top) ∩ R_in).Nonempty := by
      refine ⟨BraidClosure.mkR3 (2 - r_m) 0 r_m, Or.inr ?_, ?_⟩
      · dsimp [R_top, openRing]
        rw [hMaxPos (2 - r_m) r_m (by dsimp [r_m]; linarith)]
        change 2 - r₂ < 2 - r_m ∧ 2 - r_m < 2 + r₂ ∧ r₁ < r_m ∧ r_m < r₂
        dsimp [r_m]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · dsimp [R_in, openRing]
        rw [hMaxPos (2 - r_m) r_m (by dsimp [r_m]; linarith)]
        change 2 - r₂ < 2 - r_m ∧ 2 - r_m < 2 - r₁ ∧ -r₂ < r_m ∧ r_m < r₂
        dsimp [r_m]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hP123 : P ((R_out ∪ R_top) ∪ R_in) :=
      hUnion (R_out ∪ R_top) R_in (hOOut.union hOTop) hOIn
        (Set.union_subset hSubOut hSubTop) hSubIn hNeR2 hP12 hPIn
    have hNeR3 : (((R_out ∪ R_top) ∪ R_in) ∩ R_bot).Nonempty := by
      refine ⟨BraidClosure.mkR3 (2 + r_m) 0 (-r_m), Or.inl (Or.inl ?_), ?_⟩
      · dsimp [R_out, openRing]
        rw [hMaxPos (2 + r_m) (-r_m) (by dsimp [r_m]; linarith)]
        change 2 + r₁ < 2 + r_m ∧ 2 + r_m < 2 + r₂ ∧ -r₂ < -r_m ∧ -r_m < r₂
        dsimp [r_m]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · dsimp [R_bot, openRing]
        rw [hMaxPos (2 + r_m) (-r_m) (by dsimp [r_m]; linarith)]
        change 2 - r₂ < 2 + r_m ∧ 2 + r_m < 2 + r₂ ∧ -r₂ < -r_m ∧ -r_m < -r₁
        dsimp [r_m]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hP1234 : P (((R_out ∪ R_top) ∪ R_in) ∪ R_bot) :=
      hUnion ((R_out ∪ R_top) ∪ R_in) R_bot ((hOOut.union hOTop).union hOIn) hOBot
        (Set.union_subset (Set.union_subset hSubOut hSubTop) hSubIn) hSubBot hNeR3 hP123 hPBot
    rwa [hEqRings]
  · 
    intro b hPA hInj
    let O_torus : Set R3 := plOpenSolidTorus (1 / 4)
    have hOpen_Otorus : IsOpen O_torus := isOpen_lt hCont_dist continuous_const
    have hNe_Otorus : O_torus.Nonempty := by
      refine ⟨BraidClosure.mkR3 2 0 0, ?_⟩
      change max (|max (|(2 : ℝ)|) (|(0 : ℝ)|) - 2|) (|(0 : ℝ)|) < 1 / 4
      norm_num
    have hSub_Otorus : O_torus ⊆ plSolidTorus (1 / 4) :=
      fun _ (hx : plTorusDist _ < 1 / 4) => le_of_lt hx
    have hClos_Otorus : plSolidTorus (1 / 4) ⊆ closure O_torus := by
      intro u hu
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hu_lt1 : plTorusDist u < 1 := lt_of_le_of_lt hu (by norm_num)
      rcases lt_or_eq_of_le (show plTorusDist u ≤ 1 / 4 from hu) with hlt | heq
      · exact ⟨u, hlt, by rw [dist_self]; exact hε⟩
      · let δ : ℝ := min (ε / 4) (1 / 4)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
        have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
        have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
        let lam : ℝ := 1 - δ
        have hlam_mem : lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
          ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
        obtain ⟨hd_scale, hdist_scale⟩ := hRadialBound u lam hu_lt1 hlam_mem
        refine ⟨radialScale u lam, ?_, ?_⟩
        · change plTorusDist _ < 1 / 4
          rw [hd_scale, heq]
          dsimp [lam]
          linarith
        · have habs : |lam - 1| = δ := by
            rw [show lam - 1 = -δ by dsimp [lam]; ring, abs_neg, abs_of_pos hδ_pos]
          rw [habs] at hdist_scale
          linarith
    refine hOrientedOfCover (plSolidTorus (1 / 4)) O_torus b hPA hInj
      hOpen_Otorus hNe_Otorus hSub_Otorus hClos_Otorus (fun P hBase hUnion => ?_)
    have hEqRing : O_torus = openRing (7 / 4) (9 / 4) (-(1 / 4)) (1 / 4) := by
      ext x
      simp only [O_torus, plOpenSolidTorus, plTorusDist, openRing, Set.mem_ofPred_eq]
      let M : ℝ := max (|x 0|) (|x 1|)
      change max (|M - 2|) (|x 2|) < 1 / 4 ↔
        7 / 4 < M ∧ M < 9 / 4 ∧ -(1 / 4) < x 2 ∧ x 2 < 1 / 4
      constructor
      · intro hlt
        obtain ⟨hM, hx2⟩ := max_lt_iff.mp hlt
        obtain ⟨hM1, hM2⟩ := abs_lt.mp hM
        obtain ⟨hz1, hz2⟩ := abs_lt.mp hx2
        exact ⟨by linarith, by linarith, hz1, hz2⟩
      · rintro ⟨hM1, hM2, hz1, hz2⟩
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨hz1, hz2⟩)
    rw [hEqRing]
    exact hElimRing hBase hUnion (7 / 4) (9 / 4) (-(1 / 4)) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by rw [← hEqRing])

