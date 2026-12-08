import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part86
import Submission.ConwayDiagram.TorusShell.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pasted_shell_orientation_inheritance (hTK : OrientedPAShellToolkitProp)
    (σ : ℝ) (b_ext γ_int : R3 → R3)
    (hσ : σ = 1 ∨ σ = -1)
    (hOri_ext : HasOrientedPAOn σ (plTorusShell (1 / 2) (5 / 8)) b_ext)
    (hInj_ext : Set.InjOn b_ext (plTorusShell (1 / 2) (5 / 8)))
    (hPA_int : IsPiecewiseAffineMapOn (plTorusShell (3 / 8) (1 / 2)) γ_int)
    (hInj_int : Set.InjOn γ_int (plTorusShell (3 / 8) (1 / 2)))
    (hAgree : ∀ u ∈ plTorusBdry (1 / 2), γ_int u = b_ext u)
    (hDisj : Disjoint (γ_int '' plTorusShell (3 / 8) (1 / 2))
      (b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2)))) :
    HasOrientedPAOn σ (plTorusShell (3 / 8) (1 / 2)) γ_int :=
by
  classical
  let S₁ : Set R3 := plTorusShell (3 / 8) (1 / 2)
  let S₂ : Set R3 := plTorusShell (1 / 2) (5 / 8)
  let S_union : Set R3 := plTorusShell (3 / 8) (5 / 8)
  let B_half : Set R3 := plTorusBdry (1 / 2)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hClosed_S₁ : IsClosed S₁ :=
    (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
  have hClosed_S₂ : IsClosed S₂ :=
    (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
  have hComp_S₂ : IsCompact S₂ := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 6) hClosed_S₂ ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ 5 / 8 := hx.2
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ 5 / 8 := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ 5 / 8 := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 21 / 8 := by linarith [(abs_le.mp h1).2]
    have hx0 : |x 0| ≤ 21 / 8 := le_trans (le_max_left _ _) hm
    have hx1 : |x 1| ≤ 21 / 8 := le_trans (le_max_right _ _) hm
    have hsq0 : |x 0| ^ 2 ≤ (21 / 8 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (21 / 8 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  have hSub_bdry_S₁ : B_half ⊆ S₁ := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨by linarith, le_of_eq hd⟩

  have hUnion_S : S_union = S₁ ∪ S₂ := by
    ext u
    simp only [S_union, S₁, S₂, plTorusShell, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hu
      rcases le_total (plTorusDist u) (1 / 2) with hle | hge
      · exact Or.inl ⟨hu.1, hle⟩
      · exact Or.inr ⟨hge, hu.2⟩
    · rintro (hu₁ | hu₂)
      · exact ⟨hu₁.1, by linarith [hu₁.2]⟩
      · exact ⟨by linarith [hu₂.1], hu₂.2⟩

  have hDisj_int : Disjoint (interior S₁) (interior S₂) := by
    rw [Set.disjoint_left]
    intro u hu₁_int hu₂_int
    have hu₁ : u ∈ S₁ := interior_subset hu₁_int
    have hu₂ : u ∈ S₂ := interior_subset hu₂_int
    have hd : plTorusDist u = 1 / 2 := le_antisymm hu₁.2 hu₂.1
    let M : ℝ := max (|u 0|) (|u 1|)
    have h1 : |M - 2| ≤ 1 / 2 := by
      have hd' : max (|M - 2|) (|u 2|) = 1 / 2 := hd
      linarith [le_max_left (|M - 2|) (|u 2|)]
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp h1).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    let g : ℝ → R3 := fun lam =>
      let c : ℝ := (2 + lam * (M - 2)) / M
      BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)
    have hg1 : g 1 = u := by
      ext i
      have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
        rw [show 2 + (1 : ℝ) * (M - 2) = M by ring, div_self hM_ne]
      fin_cases i
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
      · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
    have hg_cont : Continuous g := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [g, BraidClosure.mkR3]
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact continuous_id.mul continuous_const
    have hg_dist : ∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        plTorusDist (g lam) = lam * (1 / 2) := by
      intro lam hlam
      rcases hlam with ⟨hlam_lo, hlam_hi⟩
      have hlam_nonneg : 0 ≤ lam := by linarith
      have hnum_pos : 0 < 2 + lam * (M - 2) := by
        have hM2_lo : -(1 / 2 : ℝ) ≤ M - 2 := by linarith [(abs_le.mp h1).1]
        nlinarith
      have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
      have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
      let c : ℝ := (2 + lam * (M - 2)) / M
      have hr0 : (g lam) 0 = c * u 0 := rfl
      have hr1 : (g lam) 1 = c * u 1 := rfl
      have hr2 : (g lam) 2 = lam * u 2 := rfl
      have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c, M]
        exact div_mul_cancel₀ _ hM_ne
      dsimp only [plTorusDist]
      rw [hr0, hr1, hr2, hmax_c]
      rw [show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg]
      have hd_eq : max (|M - 2|) (|u 2|) = 1 / 2 := hd
      rw [hd_eq]
    have hNhds : g ⁻¹' (interior S₁) ∈ nhds (1 : ℝ) := by
      refine hg_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      rwa [hg1]
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    have hInBall : (1 : ℝ) + δ ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) + δ - 1 = δ by ring, abs_of_pos hδ_pos]
      linarith
    have hInS₁ : g (1 + δ) ∈ S₁ := interior_subset (hBall hInBall)
    have hle_half : plTorusDist (g (1 + δ)) ≤ 1 / 2 := hInS₁.2
    have hdist_val : plTorusDist (g (1 + δ)) = (1 + δ) * (1 / 2) :=
      hg_dist (1 + δ) ⟨by linarith, by linarith⟩
    linarith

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
      have hi_len : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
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

  have hOriToPA : ∀ {τ : ℝ} {X : Set R3} {F : R3 → R3},
      HasOrientedPAOn τ X F → IsPiecewiseAffineMapOn X F := by
    rintro τ X F ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩

  have hOriCongr : ∀ {τ : ℝ} {X : Set R3} {F G : R3 → R3},
      HasOrientedPAOn τ X F → Set.EqOn G F X → HasOrientedPAOn τ X G := by
    rintro τ X F G ⟨hCont, cells, hPart, hAff⟩ hEq
    refine ⟨hCont.congr hEq, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hDet, hEqF⟩ := hAff H hH
    refine ⟨A, hDet, (hEq.mono ?_).trans hEqF⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  let B_hat : R3 → R3 := fun u => if u ∈ S₁ then γ_int u else b_ext u
  have hEq_B1 : Set.EqOn B_hat γ_int S₁ := by
    intro u hu
    dsimp only [B_hat]
    simp only [hu, ↓reduceIte]
  have hEq_B2 : Set.EqOn B_hat b_ext S₂ := by
    intro u hu
    by_cases hu₁ : u ∈ S₁
    · dsimp only [B_hat]
      simp only [hu₁, ↓reduceIte]
      have hu_bdry : u ∈ B_half := le_antisymm hu₁.2 hu.1
      exact hAgree u hu_bdry
    · dsimp only [B_hat]
      simp only [hu₁, ↓reduceIte]

  have hPA_ext : IsPiecewiseAffineMapOn S₂ b_ext := hOriToPA hOri_ext
  obtain ⟨hCont₁, cells₁, hPart₁, hAff₁⟩ := hPA_int
  obtain ⟨hCont₂, cells₂, hPart₂, hAff₂⟩ := hPA_ext
  have hPA_Bhat : IsPiecewiseAffineMapOn S_union B_hat := by
    rw [hUnion_S]
    refine ⟨(hCont₁.congr hEq_B1).union_of_isClosed (hCont₂.congr hEq_B2) hClosed_S₁ hClosed_S₂,
      cells₁ ++ cells₂, hAppendPart hPart₁ hPart₂ hDisj_int, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hAff₁ H h1
      refine ⟨A, (hEq_B1.mono ?_).trans hA⟩
      intro x hx
      dsimp only [S₁]
      rw [hPart₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hAff₂ H h2
      refine ⟨A, (hEq_B2.mono ?_).trans hA⟩
      intro x hx
      rw [hPart₂.2.2]
      exact ⟨H, h2, hx⟩

  have hInj_Bhat : Set.InjOn B_hat S_union := by
    intro u₁ hu₁ u₂ hu₂ hBeq
    have hu₁_un : u₁ ∈ S₁ ∪ S₂ := hUnion_S ▸ hu₁
    have hu₂_un : u₂ ∈ S₁ ∪ S₂ := hUnion_S ▸ hu₂
    by_cases h1 : u₁ ∈ S₁ <;> by_cases h2 : u₂ ∈ S₁
    · rw [hEq_B1 h1, hEq_B1 h2] at hBeq
      exact hInj_int h1 h2 hBeq
    · exfalso
      have hu₂_S₂ : u₂ ∈ S₂ := by
        rcases hu₂_un with h_in | h_out
        · exact absurd h_in h2
        · exact h_out
      have hu₂_not_bdry : u₂ ∉ B_half := fun hb => h2 (hSub_bdry_S₁ hb)
      rw [hEq_B1 h1, hEq_B2 hu₂_S₂] at hBeq
      exact Set.disjoint_left.mp hDisj
        (Set.mem_image_of_mem γ_int h1)
        ⟨u₂, ⟨hu₂_S₂, hu₂_not_bdry⟩, hBeq.symm⟩
    · exfalso
      have hu₁_S₂ : u₁ ∈ S₂ := by
        rcases hu₁_un with h_in | h_out
        · exact absurd h_in h1
        · exact h_out
      have hu₁_not_bdry : u₁ ∉ B_half := fun hb => h1 (hSub_bdry_S₁ hb)
      rw [hEq_B2 hu₁_S₂, hEq_B1 h2] at hBeq
      exact Set.disjoint_left.mp hDisj
        (Set.mem_image_of_mem γ_int h2)
        ⟨u₁, ⟨hu₁_S₂, hu₁_not_bdry⟩, hBeq⟩
    · have hu₁_S₂ : u₁ ∈ S₂ := by
        rcases hu₁_un with h_in | h_out
        · exact absurd h_in h1
        · exact h_out
      have hu₂_S₂ : u₂ ∈ S₂ := by
        rcases hu₂_un with h_in | h_out
        · exact absurd h_in h2
        · exact h_out
      rw [hEq_B2 hu₁_S₂, hEq_B2 hu₂_S₂] at hBeq
      exact hInj_ext hu₁_S₂ hu₂_S₂ hBeq

  obtain ⟨hOriComp, hOriInv, _, hOriRestShell, _, hConstShell, _, _⟩ := id hTK
  obtain ⟨σ_hat, hσ_hat, hOri_Bhat⟩ :=
    @hConstShell (3 / 8) (5 / 8) B_hat (by norm_num) (by norm_num) (by norm_num) hPA_Bhat hInj_Bhat
  have hOri_Bhat_S₂ : HasOrientedPAOn σ_hat S₂ B_hat :=
    @hOriRestShell σ_hat (3 / 8) (5 / 8) (1 / 2) (5 / 8) B_hat
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) hOri_Bhat
  have hOri_Bhat_S₁ : HasOrientedPAOn σ_hat S₁ B_hat :=
    @hOriRestShell σ_hat (3 / 8) (5 / 8) (3 / 8) (1 / 2) B_hat
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) hOri_Bhat
  have hOri_ext_hat : HasOrientedPAOn σ_hat S₂ b_ext :=
    hOriCongr hOri_Bhat_S₂ hEq_B2.symm
  obtain ⟨b_ext_inv, hOri_inv, _, hLeft_ext, _⟩ :=
    hOriInv hσ hComp_S₂ hOri_ext hInj_ext
  have hOri_id : HasOrientedPAOn (σ_hat * σ) S₂ (fun x => b_ext_inv (b_ext x)) :=
    hOriComp hOri_ext_hat hOri_inv (Set.mapsTo_image b_ext S₂)

  obtain ⟨_, cells_id, hPart_id, hAff_id⟩ := hOri_id
  let u₀ : R3 := BraidClosure.mkR3 (5 / 2) 0 0
  have hu₀_S₂ : u₀ ∈ S₂ := by
    change (1 / 2 : ℝ) ≤ max (|max (|(BraidClosure.mkR3 (5 / 2) 0 0) 0|)
      (|(BraidClosure.mkR3 (5 / 2) 0 0) 1|) - 2|) (|(BraidClosure.mkR3 (5 / 2) 0 0) 2|) ∧
      max (|max (|(BraidClosure.mkR3 (5 / 2) 0 0) 0|)
        (|(BraidClosure.mkR3 (5 / 2) 0 0) 1|) - 2|) (|(BraidClosure.mkR3 (5 / 2) 0 0) 2|) ≤ 5 / 8
    simp [BraidClosure.mkR3]
    norm_num
  have hu₀_cell : u₀ ∈ {x : R3 | ∃ H ∈ cells_id, x ∈ polyCellSet H} := by
    rwa [← hPart_id.2.2]
  obtain ⟨H₀, hH₀, _⟩ := hu₀_cell
  have hSub_H₀ : polyCellSet H₀ ⊆ S₂ := by
    intro x hx
    rw [hPart_id.2.2]
    exact ⟨H₀, hH₀, hx⟩
  obtain ⟨p, hp_int⟩ := hPart_id.1 H₀ hH₀
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
  obtain ⟨A, hDet_pos, hEq_A⟩ := hAff_id H₀ hH₀
  have hBallId : ∀ x ∈ Metric.ball p ε, A x = x := by
    intro x hx
    have hx_H₀ : x ∈ polyCellSet H₀ := interior_subset (hBall hx)
    exact (hEq_A hx_H₀).symm.trans (hLeft_ext x (hSub_H₀ hx_H₀))
  have hAp : A p = p := hBallId p (Metric.mem_ball_self hε)
  have hLinId : A.linear = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hdenom_pos : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    have hdenom_ne : 2 * (‖v‖ + 1) ≠ 0 := ne_of_gt hdenom_pos
    let t : ℝ := ε / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := div_pos hε hdenom_pos
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have htv_lt : t * ‖v‖ < ε := by
      have hmul : t * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε hdenom_ne
      nlinarith [norm_nonneg v]
    have h_in_ball : t • v + p ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos)]
      exact htv_lt
    have hAtvp : A (t • v + p) = t • v + p := hBallId (t • v + p) h_in_ball
    have hAff_expand : A (t • v + p) = t • A.linear v + p := by
      have hmv := AffineMap.map_vadd A p (t • v)
      simp only [vadd_eq_add, LinearMap.map_smul] at hmv
      rw [hAp] at hmv
      exact hmv
    have h_smul_eq : t • A.linear v = t • v :=
      add_right_cancel (hAff_expand.symm.trans hAtvp)
    calc A.linear v
        = t⁻¹ • (t • A.linear v) := (inv_smul_smul₀ ht_ne (A.linear v)).symm
      _ = t⁻¹ • (t • v) := by rw [h_smul_eq]
      _ = v := inv_smul_smul₀ ht_ne v
  rw [hLinId, LinearMap.det_id, mul_one] at hDet_pos
  have hSignEq : σ_hat = σ := by
    rcases hσ_hat with rfl | rfl <;> rcases hσ with rfl | rfl <;> linarith
  rw [hSignEq] at hOri_Bhat_S₁
  exact hOriCongr hOri_Bhat_S₁ hEq_B1.symm


theorem connelly_pl_internal_collar_from_external (hTK : OrientedPAShellToolkitProp)
    (M O_sup : Set R3) (cells_M : List PolyCell3) (σ : ℝ) (b_ext : R3 → R3)
    (hComp_M : IsCompact M)
    (hOpen_Osup : IsOpen O_sup)
    (hPart_M : IsPolyCellPartition M cells_M)
    (hσ : σ = 1 ∨ σ = -1)
    (hOri_ext : HasOrientedPAOn σ (plTorusShell (1 / 2) (5 / 8)) b_ext)
    (hInj_ext : Set.InjOn b_ext (plTorusShell (1 / 2) (5 / 8)))
    (hBdry_ext : O_sup ∩ (M \ interior M) = b_ext '' plTorusBdry (1 / 2))
    (hDisj_ext : Disjoint M (b_ext '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2))))
    (hCharts : HasSmallCubeBdryChartsOn M O_sup (b_ext '' plTorusBdry (1 / 2))) :
    ∃ γ_int : R3 → R3,
      HasOrientedPAOn σ (plTorusShell (3 / 8) (1 / 2)) γ_int ∧
      Set.InjOn γ_int (plTorusShell (3 / 8) (1 / 2)) ∧
      γ_int '' plTorusShell (3 / 8) (1 / 2) ⊆ M ∩ O_sup ∧
      (∀ u ∈ plTorusBdry (1 / 2), γ_int u = b_ext u) ∧
      (∀ u ∈ plTorusShell (3 / 8) (1 / 2), γ_int u ∈ M \ interior M ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ r_cut ∈ Set.Ico (3 / 8 : ℝ) (1 / 2),
        IsCompact (M \ (γ_int '' {u : R3 | u ∈ plTorusShell (3 / 8) (1 / 2) ∧ r_cut < plTorusDist u}))) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hComp_Torus : ∀ r : ℝ, 0 ≤ r → IsCompact (plSolidTorus r) := by
    intro r hr
    have hClosed : IsClosed (plSolidTorus r) := isClosed_le hCont_dist continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * (2 + r))) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ r := hx
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ r := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ r := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 2 + r := by linarith [(abs_le.mp h1).2]
    have hx0 : |x 0| ≤ 2 + r := le_trans (le_max_left _ _) hm
    have hx1 : |x 1| ≤ 2 + r := le_trans (le_max_right _ _) hm
    have hx2 : |x 2| ≤ 2 + r := by linarith
    have hsq0 : |x 0| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]
  have hComp_Shell : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → IsCompact (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₂
    have hClosed : IsClosed (plTorusShell r₁ r₂) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    exact IsCompact.of_isClosed_subset (hComp_Torus r₂ hr₂) hClosed (fun _ hx => hx.2)
  have hOriToPA : ∀ {τ : ℝ} {X : Set R3} {F : R3 → R3},
      HasOrientedPAOn τ X F → IsPiecewiseAffineMapOn X F := by
    rintro τ X F ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩

  obtain ⟨_, hOriInv, _, _, _, _, _,
      ρ_bdry, _, _, _, hRescalePos, _, _,
      π_base, η_ht, P_ext, hPA_π, hPA_η_vec, hMaps_π, hMaps_η, hη_bdry,
      hPext_props, hPext_id, hPext_ends, hPext_pull⟩ := id hTK

  let S_ext : Set R3 := plTorusShell (1 / 2) (5 / 8)
  let S_int : Set R3 := plTorusShell (3 / 8) (1 / 2)
  let B_half : Set R3 := plTorusBdry (1 / 2)
  let C_ext : Set R3 := b_ext '' S_ext
  let T : Set R3 := b_ext '' B_half

  have hSub_bdry_ext : B_half ⊆ S_ext := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨le_of_eq hd.symm, by linarith⟩
  have hSub_bdry_int : B_half ⊆ S_int := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨by linarith, le_of_eq hd⟩

  have hPA_ext : IsPiecewiseAffineMapOn S_ext b_ext := hOriToPA hOri_ext
  have hComp_Sext : IsCompact S_ext := hComp_Shell (1 / 2) (5 / 8) (by norm_num)
  have hComp_Cext : IsCompact C_ext := hComp_Sext.image_of_continuousOn hPA_ext.1

  obtain ⟨b_ext_inv, hOri_ext_inv, hMaps_inv, hLeft_ext, hRight_ext⟩ :=
    hOriInv hσ hComp_Sext hOri_ext hInj_ext
  have hPA_inv : IsPiecewiseAffineMapOn C_ext b_ext_inv := hOriToPA hOri_ext_inv

  have hCont_η : ContinuousOn η_ht S_ext := by
    have hComp0 : ContinuousOn (fun w : R3 => (BraidClosure.mkR3 (η_ht w) 0 0) 0) S_ext :=
      (hCont_coord 0).comp_continuousOn hPA_η_vec.1
    refine hComp0.congr ?_
    intro w _
    simp [BraidClosure.mkR3]

  have hZero_η : ∀ w ∈ S_ext, η_ht w = 0 ↔ w ∈ B_half :=
    fun w hw => (hη_bdry w hw).1
  have hPext_zero : ∀ u ∈ B_half, P_ext (u, 0) = u :=
    fun u hu => (hPext_ends u hu).1

  obtain ⟨Sup_sh, Sdown_sh, _, _, hPL_Sup, hDist_Sup_raw, _, hSup_hi, _⟩ :=
    hRescalePos (3 / 8) (1 / 2) (1 / 2) (5 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDist_Sup : ∀ u ∈ S_int, plTorusDist (Sup_sh u) = plTorusDist u + 1 / 8 := by
    intro u hu
    rw [hDist_Sup_raw u hu]
    ring

  have hT_sub_MO : T ⊆ M ∩ O_sup := by
    intro y hy
    dsimp only [T, B_half] at hy
    rw [← hBdry_ext] at hy
    exact ⟨hy.2.1, hy.1⟩
  have hT_sub_bdryM : T ⊆ M \ interior M := by
    intro y hy
    dsimp only [T, B_half] at hy
    rw [← hBdry_ext] at hy
    exact hy.2
  have hMC_eq_T : M ∩ C_ext = T := by
    ext y
    constructor
    · rintro ⟨hyM, u, huS, rfl⟩
      by_cases huB : u ∈ B_half
      · exact Set.mem_image_of_mem _ huB
      · exfalso
        exact Set.disjoint_left.mp hDisj_ext hyM (Set.mem_image_of_mem _ ⟨huS, huB⟩)
    · intro hyT
      exact ⟨(hT_sub_MO hyT).1, Set.image_mono hSub_bdry_ext hyT⟩

  
  obtain ⟨hGPA_aff, _, hGPA_bin, hGPA_toPA, _⟩ := global_pa_lattice_and_mcshane_approx
  have hPAComp := piecewise_affine_and_global_pl_homeo_comp.1
  have hGPA : GlobalPAExtAndClampProp := global_pa_extension_comp_and_cutoff

  obtain ⟨charts, hValidCharts, hCoverCharts⟩ :=
    collar_column_chart_cover_exists hTK hGPA M O_sup b_ext b_ext_inv π_base η_ht P_ext
      hComp_M hPA_ext hInj_ext hPA_inv hMaps_inv hLeft_ext hRight_ext
      hBdry_ext hDisj_ext hCharts hPA_π hMaps_π hCont_η hMaps_η hZero_η
      hPext_props hPext_id hPext_zero hPext_pull

  
  have hComp_MC : IsCompact (M ∪ C_ext) := hComp_M.union hComp_Cext
  have hBlister_sub : ∀ Φ : R3 → ℝ, collarBlisterSet M b_ext π_base η_ht Φ ⊆ M ∪ C_ext := by
    intro Φ y hy
    rcases hy with hyM | ⟨w, hwS, _, rfl⟩
    · exact Or.inl hyM
    · exact Or.inr (Set.mem_image_of_mem _ hwS)

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInner_e : ∀ x : R3,
      inner ℝ e₀ x = x 0 ∧ inner ℝ e₁ x = x 1 ∧ inner ℝ e₂ x = x 2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e₀, e₁, e₂, BraidClosure.mkR3]

  have hGPA_zero : IsGlobalPA (fun _ : R3 => (0 : ℝ)) := by
    have h0 := hGPA_aff 0 0
    have hEq : (fun x : R3 => inner ℝ (0 : R3) x + 0) = (fun _ : R3 => (0 : ℝ)) := by
      funext x
      simp
    rwa [hEq] at h0

  have hGPA_id : IsGlobalPAVec (fun x : R3 => x) := by
    intro i
    fin_cases i
    · have h := hGPA_aff e₀ 0
      have hEq : (fun x : R3 => inner ℝ e₀ x + 0) = (fun x : R3 => x 0) := by
        funext x; rw [(hInner_e x).1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₁ 0
      have hEq : (fun x : R3 => inner ℝ e₁ x + 0) = (fun x : R3 => x 1) := by
        funext x; rw [(hInner_e x).2.1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₂ 0
      have hEq : (fun x : R3 => inner ℝ e₂ x + 0) = (fun x : R3 => x 2) := by
        funext x; rw [(hInner_e x).2.2, add_zero]
      rwa [hEq] at h

  have hChain : ∀ L : List CollarColumnChart,
      (∀ ch ∈ L, ValidCollarColumnChart M O_sup C_ext T b_ext b_ext_inv P_ext ch) →
      ∃ (Φ_L : R3 → ℝ) (G_L G_inv_L : R3 → R3),
        IsGlobalPA Φ_L ∧
        (∀ y : R3, 0 ≤ Φ_L y ∧ Φ_L y ≤ 1 / 2) ∧
        (∀ ch ∈ L, ∀ y : R3, ch.hat y ≤ Φ_L y) ∧
        IsGlobalPAVec G_L ∧
        IsGlobalPAVec G_inv_L ∧
        Set.BijOn G_L M (collarBlisterSet M b_ext π_base η_ht Φ_L) ∧
        (∀ y ∈ M, G_inv_L (G_L y) = y) ∧
        (∀ z ∈ collarBlisterSet M b_ext π_base η_ht Φ_L, G_L (G_inv_L z) = z) ∧
        (∀ y ∈ M \ O_sup, G_L y = y) ∧
        (∀ b ∈ T, G_L b = b_ext (P_ext (b_ext_inv b, Φ_L b))) := by
    intro L
    induction L with
    | nil =>
      intro _
      have hBlister0 : collarBlisterSet M b_ext π_base η_ht (fun _ => 0) = M := by
        ext y
        constructor
        · rintro (hyM | ⟨w, hwS, hle0, rfl⟩)
          · exact hyM
          · have hge0 : 0 ≤ η_ht w := (hMaps_η hwS).1
            have hEq0 : η_ht w = 0 := le_antisymm hle0 hge0
            have hwB : w ∈ B_half := (hZero_η w hwS).mp hEq0
            exact (hT_sub_MO (Set.mem_image_of_mem _ hwB)).1
        · intro hyM
          exact Or.inl hyM
      refine ⟨fun _ => 0, fun x => x, fun x => x,
        hGPA_zero,
        fun _ => ⟨le_rfl, by norm_num⟩,
        (by intro ch hch; cases hch),
        hGPA_id,
        hGPA_id,
        (by rw [hBlister0]; exact Set.bijOn_id M),
        fun _ _ => rfl,
        fun _ _ => rfl,
        fun _ _ => rfl,
        ?_⟩
      rintro b ⟨u, huB, rfl⟩
      rw [hLeft_ext u (hSub_bdry_ext huB), hPext_zero u huB]
    | cons ch L' ih =>
      intro hValL
      have hVal_ch : ValidCollarColumnChart M O_sup C_ext T b_ext b_ext_inv P_ext ch :=
        hValL ch List.mem_cons_self
      obtain ⟨Φ_prev, G_prev, G_inv_prev,
          hPA_Φprev, hBd_Φprev, hDom_prev,
          hGPA_Gprev, hGPA_Ginv_prev,
          hBij_prev, hLeft_prev, hRight_prev, hFix_prev, hCeil_prev⟩ :=
        ih (fun c hc => hValL c (List.mem_cons_of_mem _ hc))
      obtain ⟨G_step, G_step_inv,
          hGPA_Gstep, hGPA_Gstep_inv,
          hBij_step, hLeft_step, hRight_step, hFix_step, hCeil_step⟩ :=
        connelly_single_step_column_push hGPA M O_sup b_ext b_ext_inv π_base η_ht Φ_prev P_ext ch
          hComp_M hPA_ext.1 hInj_ext hMaps_inv hLeft_ext hRight_ext
          hBdry_ext hDisj_ext hMaps_π hMaps_η hZero_η hPext_props hPext_id
          hVal_ch hPA_Φprev hBd_Φprev
      let Φ_next : R3 → ℝ := fun y => max (Φ_prev y) (ch.hat y)
      let X_prev : Set R3 := collarBlisterSet M b_ext π_base η_ht Φ_prev
      let X_next : Set R3 := collarBlisterSet M b_ext π_base η_ht Φ_next
      have hPA_hat : IsGlobalPA ch.hat := hVal_ch.2.2.2.1
      have hBd_hat : ∀ y : R3, 0 ≤ ch.hat y ∧ ch.hat y ≤ 1 / 2 := hVal_ch.2.2.2.2.1
      have hPA_Φnext : IsGlobalPA Φ_next :=
        (hGPA_bin Φ_prev ch.hat hPA_Φprev hPA_hat).2.2.1
      obtain ⟨G_L, hGPA_GL, hGL_eq⟩ := hGPA.2.1 M G_prev G_step hComp_M hGPA_Gprev hGPA_Gstep
      obtain ⟨G_inv_L, hGPA_GinvL, hGinvL_eq⟩ :=
        hGPA.2.1 (M ∪ C_ext) G_step_inv G_inv_prev hComp_MC hGPA_Gstep_inv hGPA_Ginv_prev
      refine ⟨Φ_next, G_L, G_inv_L,
        hPA_Φnext,
        fun y => ⟨le_trans (hBd_Φprev y).1 (le_max_left _ _),
          max_le (hBd_Φprev y).2 (hBd_hat y).2⟩,
        ?_,
        hGPA_GL,
        hGPA_GinvL,
        (hBij_step.comp hBij_prev).congr (fun y hy => (hGL_eq y hy).symm),
        ?_, ?_, ?_, ?_⟩
      · intro c hc y
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact le_max_right _ _
        · exact le_trans (hDom_prev c hc' y) (le_max_left _ _)
      · intro y hyM
        have hx_prev : G_prev y ∈ X_prev := hBij_prev.mapsTo hyM
        have hz_next : G_step (G_prev y) ∈ X_next := hBij_step.mapsTo hx_prev
        have hz_MC : G_L y ∈ M ∪ C_ext := by
          rw [hGL_eq y hyM]
          exact hBlister_sub Φ_next hz_next
        rw [hGinvL_eq (G_L y) hz_MC, hGL_eq y hyM,
          hLeft_step (G_prev y) hx_prev, hLeft_prev y hyM]
      · intro z hz_next
        have hz_MC : z ∈ M ∪ C_ext := hBlister_sub Φ_next hz_next
        rcases hBij_step.surjOn hz_next with ⟨x, hx_prev, rfl⟩
        have hStepInv : G_step_inv (G_step x) = x := hLeft_step x hx_prev
        rcases hBij_prev.surjOn hx_prev with ⟨y, hyM, rfl⟩
        have hPrevInv : G_inv_prev (G_prev y) = y := hLeft_prev y hyM
        have hInvEq : G_inv_L (G_step (G_prev y)) = y := by
          rw [hGinvL_eq _ hz_MC, hStepInv, hPrevInv]
        rw [hInvEq, hGL_eq y hyM]
      · intro y hyMO
        rw [hGL_eq y hyMO.1, hFix_prev y hyMO, hFix_step y hyMO]
      · intro b hbT
        have hbM : b ∈ M := (hT_sub_MO hbT).1
        rw [hGL_eq b hbM, hCeil_prev b hbT, hCeil_step b hbT]

  obtain ⟨Φ_tot, G_tot, G_inv_tot,
      _, hBd_Φtot, hDom_tot,
      _, hGPA_Ginv_tot,
      hBij_tot_raw, hLeft_tot, hRight_tot_raw, hFix_tot, hCeil_tot⟩ :=
    hChain charts hValidCharts

  have hΦtot_half : ∀ b ∈ T, Φ_tot b = 1 / 2 := by
    intro b hbT
    obtain ⟨ch, hch, hhat_eq⟩ := hCoverCharts b hbT
    have hge : 1 / 2 ≤ Φ_tot b := by
      rw [← hhat_eq]
      exact hDom_tot ch hch b
    exact le_antisymm (hBd_Φtot b).2 hge

  have hBlister_tot : collarBlisterSet M b_ext π_base η_ht Φ_tot = M ∪ C_ext := by
    refine Set.Subset.antisymm (hBlister_sub Φ_tot) ?_
    rintro y (hyM | ⟨w, hwS, rfl⟩)
    · exact Or.inl hyM
    · right
      refine ⟨w, hwS, ?_, rfl⟩
      have hbT : b_ext (π_base w) ∈ T := Set.mem_image_of_mem _ (hMaps_π hwS)
      rw [hΦtot_half _ hbT]
      exact (hMaps_η hwS).2

  have hBij_tot : Set.BijOn G_tot M (M ∪ C_ext) := by
    rwa [hBlister_tot] at hBij_tot_raw
  have hRight_tot : ∀ z ∈ M ∪ C_ext, G_tot (G_inv_tot z) = z := by
    rwa [hBlister_tot] at hRight_tot_raw

  have hMaps_Ginv : Set.MapsTo G_inv_tot (M ∪ C_ext) M := by
    intro z hz
    rcases hBij_tot.surjOn hz with ⟨y, hyM, rfl⟩
    rw [hLeft_tot y hyM]
    exact hyM
  have hInj_Ginv : Set.InjOn G_inv_tot (M ∪ C_ext) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    calc z₁ = G_tot (G_inv_tot z₁) := (hRight_tot z₁ hz₁).symm
      _ = G_tot (G_inv_tot z₂) := by rw [hEq]
      _ = z₂ := hRight_tot z₂ hz₂

  
  let γ_int : R3 → R3 := fun u => G_inv_tot (b_ext (Sup_sh u))

  have hMaps_Sup : Set.MapsTo Sup_sh S_int S_ext := hPL_Sup.2.2.1
  have hInj_Sup : Set.InjOn Sup_sh S_int := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Sdown_sh (Sup_sh u₁) := (hPL_Sup.2.2.2.2.1 u₁ hu₁).symm
      _ = Sdown_sh (Sup_sh u₂) := by rw [hEq]
      _ = u₂ := hPL_Sup.2.2.2.2.1 u₂ hu₂

  have hInj_γ : Set.InjOn γ_int S_int := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hw₁ : b_ext (Sup_sh u₁) ∈ M ∪ C_ext := Or.inr (Set.mem_image_of_mem _ (hMaps_Sup hu₁))
    have hw₂ : b_ext (Sup_sh u₂) ∈ M ∪ C_ext := Or.inr (Set.mem_image_of_mem _ (hMaps_Sup hu₂))
    have hbEq : b_ext (Sup_sh u₁) = b_ext (Sup_sh u₂) := hInj_Ginv hw₁ hw₂ hEq
    exact hInj_Sup hu₁ hu₂ (hInj_ext (hMaps_Sup hu₁) (hMaps_Sup hu₂) hbEq)

  have hImg_γ : γ_int '' S_int ⊆ M ∩ O_sup := by
    rintro y ⟨u, hu, rfl⟩
    have hwC : b_ext (Sup_sh u) ∈ C_ext := Set.mem_image_of_mem _ (hMaps_Sup hu)
    have hyM : γ_int u ∈ M := hMaps_Ginv (Or.inr hwC)
    refine ⟨hyM, ?_⟩
    by_contra hyNotO
    have hFix : G_tot (γ_int u) = γ_int u := hFix_tot (γ_int u) ⟨hyM, hyNotO⟩
    have hG_eq : G_tot (γ_int u) = b_ext (Sup_sh u) := hRight_tot _ (Or.inr hwC)
    have hyC : γ_int u ∈ C_ext := by
      rw [← hFix, hG_eq]
      exact hwC
    have hyT : γ_int u ∈ T := by
      rw [← hMC_eq_T]
      exact ⟨hyM, hyC⟩
    exact hyNotO (hT_sub_MO hyT).2

  have hBdry_γ : ∀ u ∈ B_half, γ_int u = b_ext u := by
    intro u huB
    have hbT : b_ext u ∈ T := Set.mem_image_of_mem _ huB
    have hbM : b_ext u ∈ M := (hT_sub_MO hbT).1
    have hG_b : G_tot (b_ext u) = b_ext (Sup_sh u) := by
      rw [hCeil_tot (b_ext u) hbT, hΦtot_half (b_ext u) hbT,
        hLeft_ext u (hSub_bdry_ext huB), (hPext_ends u huB).2, hSup_hi u huB]
    dsimp only [γ_int]
    rw [← hG_b]
    exact hLeft_tot (b_ext u) hbM

  have hProp_γ : ∀ u ∈ S_int, γ_int u ∈ M \ interior M ↔ u ∈ B_half := by
    intro u hu
    constructor
    · intro hyBdryM
      have hyO : γ_int u ∈ O_sup := (hImg_γ (Set.mem_image_of_mem _ hu)).2
      have hyT : γ_int u ∈ b_ext '' B_half := by
        dsimp only [B_half]
        rw [← hBdry_ext]
        exact ⟨hyO, hyBdryM⟩
      rcases hyT with ⟨v, hvB, hEq⟩
      have hγEq : γ_int v = γ_int u := (hBdry_γ v hvB).trans hEq
      have hvu : v = u := hInj_γ (hSub_bdry_int hvB) hu hγEq
      rwa [← hvu]
    · intro huB
      rw [hBdry_γ u huB]
      exact hT_sub_bdryM (Set.mem_image_of_mem _ huB)

  
  obtain ⟨B_norm, hB_norm⟩ := hComp_Cext.isBounded.exists_norm_le
  let R : ℝ := max B_norm 0 + 1
  have hR_pos : 0 < R := by
    dsimp only [R]
    linarith [le_max_right B_norm 0]
  have hCext_sub_cube : C_ext ⊆ closedCube3 R := by
    intro z hz i
    have hnorm : ‖z‖ ≤ B_norm := hB_norm z hz
    have hcoord : |z i| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hBM : B_norm ≤ max B_norm 0 := le_max_left B_norm 0
    dsimp only [R]
    linarith

  let cubeCell : PolyCell3 :=
    [(e₀, R), (-e₀, R), (e₁, R), (-e₁, R), (e₂, R), (-e₂, R)]
  have hCubeCellSet : polyCellSet cubeCell = closedCube3 R := by
    ext x
    simp only [polyCellSet, cubeCell, closedCube3, Set.mem_setOf_eq, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, inner_neg_left,
      (hInner_e x).1, (hInner_e x).2.1, (hInner_e x).2.2]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| ≤ R; exact abs_le.mpr ⟨by linarith, h0p⟩
      · change |x 1| ≤ R; exact abs_le.mpr ⟨by linarith, h1p⟩
      · change |x 2| ≤ R; exact abs_le.mpr ⟨by linarith, h2p⟩
    · intro hx
      rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
      rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
      exact ⟨h0b, by linarith, h1b, by linarith, h2b, by linarith⟩

  have hOpenCubeR : IsOpen (openCube3 R) := by
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hPart_cubeR : IsPolyCellPartition (closedCube3 R) [cubeCell] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hCubeCellSet]
      have hOpenSub : openCube3 R ⊆ closedCube3 R := fun x hx i => le_of_lt (hx i)
      refine ⟨0, interior_maximal hOpenSub hOpenCubeR ?_⟩
      intro i
      simp [hR_pos]
    · intro i j hij
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
    · ext x
      simp [hCubeCellSet]

  have hPA_Ginv_cube : IsPiecewiseAffineMapOn (closedCube3 R) G_inv_tot := by
    have hRaw := hGPA_toPA (closedCube3 R) [cubeCell]
      (fun z => G_inv_tot z 0) (fun z => G_inv_tot z 1) (fun z => G_inv_tot z 2)
      hPart_cubeR (hGPA_Ginv_tot 0) (hGPA_Ginv_tot 1) (hGPA_Ginv_tot 2)
    have hFunEq :
        (fun z : R3 => BraidClosure.mkR3 (G_inv_tot z 0) (G_inv_tot z 1) (G_inv_tot z 2)) =
          G_inv_tot := by
      funext z
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [BraidClosure.mkR3]
    rwa [hFunEq] at hRaw

  have hPA_bSup : IsPiecewiseAffineMapOn S_int (fun u => b_ext (Sup_sh u)) :=
    hPAComp S_int S_ext Sup_sh b_ext hPL_Sup.1 hInj_Sup hMaps_Sup hPA_ext
  have hInj_bSup : Set.InjOn (fun u => b_ext (Sup_sh u)) S_int :=
    fun u₁ hu₁ u₂ hu₂ hEq => hInj_Sup hu₁ hu₂ (hInj_ext (hMaps_Sup hu₁) (hMaps_Sup hu₂) hEq)
  have hMaps_bSup : Set.MapsTo (fun u => b_ext (Sup_sh u)) S_int (closedCube3 R) :=
    fun u hu => hCext_sub_cube (Set.mem_image_of_mem _ (hMaps_Sup hu))
  have hPA_γ : IsPiecewiseAffineMapOn S_int γ_int :=
    hPAComp S_int (closedCube3 R) (fun u => b_ext (Sup_sh u)) G_inv_tot
      hPA_bSup hInj_bSup hMaps_bSup hPA_Ginv_cube

  have hDisj_γ_ext : Disjoint (γ_int '' S_int) (b_ext '' (S_ext \ B_half)) :=
    hDisj_ext.mono_left (Set.Subset.trans hImg_γ Set.inter_subset_left)

  have hOri_γ : HasOrientedPAOn σ S_int γ_int :=
    pasted_shell_orientation_inheritance hTK σ b_ext γ_int
      hσ hOri_ext hInj_ext hPA_γ hInj_γ hBdry_γ hDisj_γ_ext

  
  have hCont_Ginv : Continuous G_inv_tot := by
    have hFunEq :
        G_inv_tot = (fun z : R3 => WithLp.toLp 2 (fun i : Fin 3 => G_inv_tot z i)) := by
      funext z
      exact PiLp.ext fun _ => rfl
    rw [hFunEq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (hGPA_Ginv_tot i).1)

  refine ⟨γ_int, hOri_γ, hInj_γ, hImg_γ, hBdry_γ, hProp_γ, ?_⟩
  intro r_cut hr_cut
  let r' : ℝ := r_cut + 1 / 8
  let E : Set R3 := b_ext '' {w : R3 | w ∈ S_ext ∧ r' < plTorusDist w}

  have hShiftImg :
      γ_int '' {u : R3 | u ∈ S_int ∧ r_cut < plTorusDist u} = G_inv_tot '' E := by
    ext y
    constructor
    · rintro ⟨u, ⟨huS, hgt⟩, rfl⟩
      refine ⟨b_ext (Sup_sh u), ⟨Sup_sh u, ⟨hMaps_Sup huS, ?_⟩, rfl⟩, rfl⟩
      rw [hDist_Sup u huS]
      dsimp only [r']
      linarith
    · rintro ⟨_, ⟨w, ⟨hwS, hgt⟩, rfl⟩, rfl⟩
      let u : R3 := Sdown_sh w
      have huS : u ∈ S_int := hPL_Sup.2.2.2.1 hwS
      have hSupu : Sup_sh u = w := hPL_Sup.2.2.2.2.2 w hwS
      refine ⟨u, ⟨huS, ?_⟩, ?_⟩
      · have hd := hDist_Sup u huS
        rw [hSupu] at hd
        dsimp only [r'] at hgt
        linarith
      · dsimp only [γ_int]
        rw [hSupu]

  have hDisj_ME : Disjoint M E := by
    rw [Set.disjoint_left]
    rintro y hyM ⟨w, ⟨hwS, hgt⟩, rfl⟩
    have hwNotB : w ∉ B_half := by
      intro hwB
      have hd : plTorusDist w = 1 / 2 := hwB
      dsimp only [r'] at hgt
      linarith [hr_cut.1]
    exact Set.disjoint_left.mp hDisj_ext hyM (Set.mem_image_of_mem _ ⟨hwS, hwNotB⟩)

  have hSub_r'_ext : plTorusShell (1 / 2) r' ⊆ S_ext := by
    intro w hw
    exact ⟨hw.1, by dsimp only [r'] at hw; linarith [hw.2, hr_cut.2]⟩

  have hDiff_MCE : (M ∪ C_ext) \ E = M ∪ (b_ext '' plTorusShell (1 / 2) r') := by
    ext z
    constructor
    · rintro ⟨hzMC, hzNotE⟩
      rcases hzMC with hzM | ⟨w, hwS, rfl⟩
      · exact Or.inl hzM
      · right
        refine Set.mem_image_of_mem _ ⟨hwS.1, ?_⟩
        by_contra hnotle
        exact hzNotE (Set.mem_image_of_mem _ ⟨hwS, not_le.mp hnotle⟩)
    · rintro (hzM | ⟨w, hw_r', rfl⟩)
      · exact ⟨Or.inl hzM, Set.disjoint_left.mp hDisj_ME hzM⟩
      · refine ⟨Or.inr (Set.mem_image_of_mem _ (hSub_r'_ext hw_r')), ?_⟩
        rintro ⟨w', ⟨hw'S, hgt⟩, hEq⟩
        have hww' : w' = w := hInj_ext hw'S (hSub_r'_ext hw_r') hEq
        rw [hww'] at hgt
        linarith [hw_r'.2]

  have hRemEq :
      M \ (G_inv_tot '' E) = G_inv_tot '' ((M ∪ C_ext) \ E) := by
    ext y
    constructor
    · rintro ⟨hyM, hyNotImg⟩
      refine ⟨G_tot y, ⟨hBij_tot.mapsTo hyM, ?_⟩, hLeft_tot y hyM⟩
      intro hzE
      exact hyNotImg ⟨G_tot y, hzE, hLeft_tot y hyM⟩
    · rintro ⟨z, ⟨hzMC, hzNotE⟩, rfl⟩
      refine ⟨hMaps_Ginv hzMC, ?_⟩
      rintro ⟨z', hz'E, hEq⟩
      have hz'MC : z' ∈ M ∪ C_ext := by
        rcases hz'E with ⟨w', ⟨hw'S, _⟩, rfl⟩
        exact Or.inr (Set.mem_image_of_mem _ hw'S)
      have hzz' : z' = z := hInj_Ginv hz'MC hzMC hEq
      rw [hzz'] at hz'E
      exact hzNotE hz'E

  rw [hShiftImg, hRemEq, hDiff_MCE]
  have hComp_r' : IsCompact (b_ext '' plTorusShell (1 / 2) r') :=
    (hComp_Shell (1 / 2) r' (by dsimp only [r']; linarith [hr_cut.1])).image_of_continuousOn
      (hPA_ext.1.mono hSub_r'_ext)
  exact (hComp_M.union hComp_r').image hCont_Ginv


theorem shell_retraction_1d_sign_match (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3) (σ_out σ_in : ℝ) (b_out b_in Φ_PA : R3 → R3)
    (hComp_W : IsCompact (V_out \ O_sub))
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub))
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hσ_out : σ_out = 1 ∨ σ_out = -1)
    (hσ_in : σ_in = 1 ∨ σ_in = -1)
    (hOri_out : HasOrientedPAOn σ_out (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hOri_in : HasOrientedPAOn σ_in (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hOpenTorus_in : b_in '' plOpenSolidTorus (1 / 4) ⊆ O_sub)
    (hPA_Φ : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_PA)
    (hMaps_Φ : Set.MapsTo Φ_PA (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hProp_out_Φ : ∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 2) ↔ y ∈ V_out \ O_in)
    (hProp_in_Φ : ∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 4) ↔ y ∈ N_in \ O_sub)
    (hInv_out_Φ : ∀ u ∈ plTorusBdry (1 / 2), Φ_PA (b_out u) = u)
    (hInv_in_Φ : ∀ v ∈ plTorusBdry (1 / 4), Φ_PA (b_in v) = v) :
    σ_out = σ_in :=
by
  classical
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let affCoordGrad : (R3 →ᵃ[ℝ] R3) → Fin 3 → R3 := fun A k =>
    BraidClosure.mkR3 (A.linear e₀ k) (A.linear e₁ k) (A.linear e₂ k)
  let affFiberDir : (R3 →ᵃ[ℝ] R3) → R3 := fun A =>
    crossR3 (affCoordGrad A 1) (affCoordGrad A 2)

  
  have inner_eq_coords : ∀ u v : R3,
      inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [Real.ringHom_apply, mul_comm]

  have aff_apply_eq : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3), A y = A.linear y + A 0 := by
    intro A y
    have h : y = y +ᵥ (0 : R3) := by simp
    conv_lhs => rw [h]
    rw [AffineMap.map_vadd]
    rfl

  have lin_coord_eq : ∀ (A : R3 →ᵃ[ℝ] R3) (u : R3) (k : Fin 3),
      A.linear u k = inner ℝ (affCoordGrad A k) u := by
    intro A u k
    have hu : u = (u 0) • e₀ + (u 1) • e₁ + (u 2) • e₂ := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    rw [inner_eq_coords]
    conv_lhs => rw [hu]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, affCoordGrad]
    have c0 : (BraidClosure.mkR3 (A.linear e₀ k) (A.linear e₁ k) (A.linear e₂ k)) 0 =
        A.linear e₀ k := rfl
    have c1 : (BraidClosure.mkR3 (A.linear e₀ k) (A.linear e₁ k) (A.linear e₂ k)) 1 =
        A.linear e₁ k := rfl
    have c2 : (BraidClosure.mkR3 (A.linear e₀ k) (A.linear e₁ k) (A.linear e₂ k)) 2 =
        A.linear e₂ k := rfl
    rw [c0, c1, c2]
    ring

  have aff_coord_eq : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3) (k : Fin 3),
      A y k = inner ℝ (affCoordGrad A k) y + A 0 k := by
    intro A y k
    rw [aff_apply_eq, PiLp.add_apply, lin_coord_eq]

  have id_baccab : ∀ a b c : R3,
      crossR3 a (crossR3 b c) = (inner ℝ a c) • b - (inner ℝ a b) • c := by
    intro a b c
    rw [inner_eq_coords a c, inner_eq_coords a b]
    ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have id_orth_line : ∀ u₁ u₂ z : R3,
      let d := crossR3 u₁ u₂
      (inner ℝ d d) • z - (inner ℝ d z) • d =
        crossR3 d ((inner ℝ u₂ z) • u₁ - (inner ℝ u₁ z) • u₂) := by
    intro u₁ u₂ z d
    rw [inner_eq_coords d d, inner_eq_coords d z, inner_eq_coords u₂ z, inner_eq_coords u₁ z]
    ext i; fin_cases i <;> simp [d, crossR3, BraidClosure.mkR3] <;> ring

  have id_two_planes : ∀ (n_p n_q : R3) (β_p β_q : ℝ),
      let d := crossR3 n_p n_q
      let w := crossR3 (β_p • n_q - β_q • n_p) d
      inner ℝ n_p w = β_p * inner ℝ d d ∧ inner ℝ n_q w = β_q * inner ℝ d d := by
    intro n_p n_q β_p β_q d w
    rw [inner_eq_coords n_p w, inner_eq_coords n_q w, inner_eq_coords d d]
    constructor <;> simp [w, d, crossR3, BraidClosure.mkR3] <;> ring

  have id_cramer : ∀ u₀ u₁ u₂ z : R3,
      (inner ℝ (crossR3 u₁ u₂) z) • u₀ +
      (inner ℝ (crossR3 u₂ u₀) z) • u₁ +
      (inner ℝ (crossR3 u₀ u₁) z) • u₂ =
        (det3Vec u₀ u₁ u₂) • z := by
    intro u₀ u₁ u₂ z
    rw [inner_eq_coords _ z, inner_eq_coords _ z, inner_eq_coords _ z]
    ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3, det3Vec] <;> ring

  have id_binet : ∀ ν w₁ w₂ u₀ u₁ u₂ : R3,
      inner ℝ ν (crossR3 w₁ w₂) * det3Vec u₀ u₁ u₂ =
        inner ℝ ν u₀ * (inner ℝ w₁ u₁ * inner ℝ w₂ u₂ - inner ℝ w₁ u₂ * inner ℝ w₂ u₁) -
        inner ℝ ν u₁ * (inner ℝ w₁ u₀ * inner ℝ w₂ u₂ - inner ℝ w₁ u₂ * inner ℝ w₂ u₀) +
        inner ℝ ν u₂ * (inner ℝ w₁ u₀ * inner ℝ w₂ u₁ - inner ℝ w₁ u₁ * inner ℝ w₂ u₀) := by
    intro ν w₁ w₂ u₀ u₁ u₂
    repeat rw [inner_eq_coords]
    simp only [crossR3, det3Vec]
    change (ν 0 * (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1) +
            ν 1 * (w₁ 2 * w₂ 0 - w₁ 0 * w₂ 2) +
            ν 2 * (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0)) * _ = _
    ring

  have det_eq_det3Vec : ∀ L : R3 →ₗ[ℝ] R3,
      LinearMap.det L = det3Vec (L e₀) (L e₁) (L e₂) := by
    intro L
    let b : Module.Basis (Fin 3) ℝ R3 := PiLp.basisFun 2 ℝ (Fin 3)
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    have hb0 : b 0 = e₀ := by ext i; fin_cases i <;> simp [b, e₀, PiLp.basisFun_apply, BraidClosure.mkR3]
    have hb1 : b 1 = e₁ := by ext i; fin_cases i <;> simp [b, e₁, PiLp.basisFun_apply, BraidClosure.mkR3]
    have hb2 : b 2 = e₂ := by ext i; fin_cases i <;> simp [b, e₂, PiLp.basisFun_apply, BraidClosure.mkR3]
    simp only [LinearMap.toMatrix_apply, hb0, hb1, hb2, b, PiLp.basisFun_repr, det3Vec]
    ring

  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = ∑ i : Fin 3, ‖e₀.ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ e₀
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖e₀.ofLp 0‖ ^ 2 = 1 := by simp [e₀, BraidClosure.mkR3]
    have h1 : ‖e₀.ofLp 1‖ ^ 2 = 0 := by simp [e₀, BraidClosure.mkR3]
    have h2 : ‖e₀.ofLp 2‖ ^ 2 = 0 := by simp [e₀, BraidClosure.mkR3]
    nlinarith [norm_nonneg e₀]

  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = ∑ i : Fin 3, ‖e₁.ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ e₁
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖e₁.ofLp 0‖ ^ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
    have h1 : ‖e₁.ofLp 1‖ ^ 2 = 1 := by simp [e₁, BraidClosure.mkR3]
    have h2 : ‖e₁.ofLp 2‖ ^ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
    nlinarith [norm_nonneg e₁]

  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = ∑ i : Fin 3, ‖e₂.ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ e₂
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖e₂.ofLp 0‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
    have h1 : ‖e₂.ofLp 1‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
    have h2 : ‖e₂.ofLp 2‖ ^ 2 = 1 := by simp [e₂, BraidClosure.mkR3]
    nlinarith [norm_nonneg e₂]

  
  let cleanCell : PolyCell3 → PolyCell3 := fun H =>
    H.filter (fun p => decide (p.1 ≠ 0))

  have cleanCell_set_eq : ∀ (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty → polyCellSet (cleanCell H) = polyCellSet H := by
    intro H ⟨y₀, hy₀_int⟩
    have hy₀ : y₀ ∈ polyCellSet H := interior_subset hy₀_int
    ext x
    simp only [polyCellSet, cleanCell, List.mem_filter, decide_eq_true_eq]
    change (∀ p, p ∈ H ∧ p.1 ≠ 0 → inner ℝ p.1 x ≤ p.2) ↔ (∀ p ∈ H, inner ℝ p.1 x ≤ p.2)
    constructor
    · intro hx p hp
      by_cases hp0 : p.1 = 0
      · have h0 : (0 : ℝ) ≤ p.2 := by
          have := hy₀ p hp
          simpa [hp0] using this
        simpa [hp0] using h0
      · exact hx p ⟨hp, hp0⟩
    · intro hx p hp
      exact hx p hp.1

  have cleanPartition : ∀ {X : Set R3} {cells_raw : List PolyCell3},
      IsPolyCellPartition X cells_raw →
      IsPolyCellPartition X (cells_raw.map cleanCell) ∧
      (∀ H ∈ cells_raw.map cleanCell, ∀ p ∈ H, p.1 ≠ 0) ∧
      (∀ i : Fin cells_raw.length,
        polyCellSet ((cells_raw.map cleanCell)[i.val]'(by simpa using i.isLt)) =
          polyCellSet (cells_raw[i.val]'i.isLt)) := by
    intro X cells_raw hPart
    have hIdxEq : ∀ i : Fin cells_raw.length,
        polyCellSet ((cells_raw.map cleanCell)[i.val]'(by simpa using i.isLt)) =
          polyCellSet (cells_raw[i.val]'i.isLt) := by
      intro i
      rw [List.getElem_map]
      exact cleanCell_set_eq _ (hPart.1 _ (List.getElem_mem _))
    refine ⟨⟨?_, ?_, ?_⟩, ?_, hIdxEq⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨H₀, hH₀, rfl⟩
      rw [cleanCell_set_eq H₀ (hPart.1 H₀ hH₀)]
      exact hPart.1 H₀ hH₀
    · intro i j hij
      have hi' : i.val < cells_raw.length := by simpa using i.isLt
      have hj' : j.val < cells_raw.length := by simpa using j.isLt
      have hij' : (⟨i.val, hi'⟩ : Fin cells_raw.length) ≠ ⟨j.val, hj'⟩ := by
        intro h; exact hij (Fin.ext (Fin.mk.inj h))
      change Disjoint
        (interior (polyCellSet ((cells_raw.map cleanCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells_raw.map cleanCell)[j.val]'j.isLt)))
      rw [hIdxEq ⟨i.val, hi'⟩, hIdxEq ⟨j.val, hj'⟩]
      exact hPart.2.1 ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hij'
    · rw [hPart.2.2]
      ext x
      constructor
      · rintro ⟨H₀, hH₀, hx⟩
        refine ⟨cleanCell H₀, List.mem_map.mpr ⟨H₀, hH₀, rfl⟩, ?_⟩
        rwa [cleanCell_set_eq H₀ (hPart.1 H₀ hH₀)]
      · rintro ⟨H, hH, hx⟩
        rcases List.mem_map.mp hH with ⟨H₀, hH₀, rfl⟩
        rw [cleanCell_set_eq H₀ (hPart.1 H₀ hH₀)] at hx
        exact ⟨H₀, hH₀, hx⟩
    · intro H hH p hp
      rcases List.mem_map.mp hH with ⟨H₀, _, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hp).2

  have polyCellSet_isClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [this]; exact isClosed_univ
    | cons p ps ih =>
      have : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [this]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have polyCellSet_interior_eq : ∀ H : PolyCell3, (∀ p ∈ H, p.1 ≠ 0) →
      interior (polyCellSet H) = {y : R3 | ∀ p ∈ H, inner ℝ p.1 y < p.2} := by
    intro H hnez
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy p hp
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy)
      have hp_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr (hnez p hp)
      let δ : ℝ := r / (2 * ‖p.1‖)
      have hδ_pos : 0 < δ := div_pos hr (by positivity)
      have hmem : y + δ • p.1 ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
        have : δ * ‖p.1‖ = r / 2 := by dsimp [δ]; field_simp [hp_norm.ne']
        linarith
      have hle : inner ℝ p.1 (y + δ • p.1) ≤ p.2 := (interior_subset (hball hmem)) p hp
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < δ * ‖p.1‖ ^ 2 := by positivity
      linarith
    · have hOpen : IsOpen {y : R3 | ∀ p ∈ H, inner ℝ p.1 y < p.2} := by
        clear hnez
        induction H with
        | nil =>
          have : {y : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 y < p.2} = Set.univ := by ext y; simp
          rw [this]; exact isOpen_univ
        | cons q qs ih =>
          have : {y : R3 | ∀ p ∈ q :: qs, inner ℝ p.1 y < p.2} =
              {y : R3 | inner ℝ q.1 y < q.2} ∩ {y : R3 | ∀ p ∈ qs, inner ℝ p.1 y < p.2} := by
            ext y; simp
          rw [this]
          exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
      exact interior_maximal (fun y hy p hp => le_of_lt (hy p hp)) hOpen

  let planeClearance : R3 → List (R3 × ℝ) → ℝ := fun y_star L =>
    L.foldr (fun p acc =>
      if inner ℝ p.1 y_star = p.2 then acc
      else min (|inner ℝ p.1 y_star - p.2| / (2 * ‖p.1‖)) acc) 1

  have planeClearance_props : ∀ (y_star : R3) (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      0 < planeClearance y_star L ∧
      ∀ p ∈ L, inner ℝ p.1 y_star ≠ p.2 →
        planeClearance y_star L ≤ |inner ℝ p.1 y_star - p.2| / (2 * ‖p.1‖) := by
    intro y_star L hnez
    induction L with
    | nil =>
      refine ⟨zero_lt_one, ?_⟩
      intro p hp; cases hp
    | cons q qs ih =>
      obtain ⟨ih_pos, ih_le⟩ := ih (fun p hp => hnez p (List.mem_cons_of_mem _ hp))
      have hq_norm : 0 < ‖q.1‖ := norm_pos_iff.mpr (hnez q List.mem_cons_self)
      have hfold : planeClearance y_star (q :: qs) =
          if inner ℝ q.1 y_star = q.2 then planeClearance y_star qs
          else min (|inner ℝ q.1 y_star - q.2| / (2 * ‖q.1‖)) (planeClearance y_star qs) := rfl
      rw [hfold]
      split_ifs with hEq
      · refine ⟨ih_pos, ?_⟩
        intro p hp hp_ne
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact absurd hEq hp_ne
        · exact ih_le p hmem hp_ne
      · have hdiff : 0 < |inner ℝ q.1 y_star - q.2| := abs_pos.mpr (sub_ne_zero.mpr hEq)
        have hterm : 0 < |inner ℝ q.1 y_star - q.2| / (2 * ‖q.1‖) := div_pos hdiff (by positivity)
        refine ⟨lt_min hterm ih_pos, ?_⟩
        intro p hp hp_ne
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih_le p hmem hp_ne)

  have hHalfBall : ∀ (all_planes : List (R3 × ℝ)) (y_star ν₀ : R3),
      (∀ p ∈ all_planes, p.1 ≠ 0) →
      ‖ν₀‖ = 1 →
      (∀ p ∈ all_planes, inner ℝ p.1 y_star = p.2 → crossR3 p.1 ν₀ = 0) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ H : PolyCell3,
        (∀ p ∈ H, p ∈ all_planes) →
        (interior (polyCellSet H)).Nonempty →
        (y_star ∉ polyCellSet H → Disjoint (polyCellSet H) (Metric.ball y_star ε)) ∧
        (y_star ∈ interior (polyCellSet H) → Metric.ball y_star ε ⊆ interior (polyCellSet H)) ∧
        (y_star ∈ polyCellSet H \ interior (polyCellSet H) →
          (polyCellSet H ∩ Metric.ball y_star ε =
              {y : R3 | y ∈ Metric.ball y_star ε ∧ inner ℝ ν₀ y ≤ inner ℝ ν₀ y_star} ∧
            {y : R3 | y ∈ Metric.ball y_star ε ∧ inner ℝ ν₀ y < inner ℝ ν₀ y_star} ⊆
              interior (polyCellSet H)) ∨
          (polyCellSet H ∩ Metric.ball y_star ε =
              {y : R3 | y ∈ Metric.ball y_star ε ∧ inner ℝ ν₀ y_star ≤ inner ℝ ν₀ y} ∧
            {y : R3 | y ∈ Metric.ball y_star ε ∧ inner ℝ ν₀ y_star < inner ℝ ν₀ y} ⊆
              interior (polyCellSet H))) := by
    intro all_planes y_star ν₀ hnez hν₀ hpar
    obtain ⟨hε_pos, hε_le⟩ := planeClearance_props y_star all_planes hnez
    refine ⟨planeClearance y_star all_planes, hε_pos, ?_⟩
    intro H hH_sub hH_int
    have hH_nez : ∀ p ∈ H, p.1 ≠ 0 := fun p hp => hnez p (hH_sub p hp)
    have hIntEq := polyCellSet_interior_eq H hH_nez
    have hOff : ∀ p ∈ all_planes, inner ℝ p.1 y_star ≠ p.2 →
        ∀ y ∈ Metric.ball y_star (planeClearance y_star all_planes),
          |inner ℝ p.1 y - inner ℝ p.1 y_star| < |inner ℝ p.1 y_star - p.2| / 2 := by
      intro p hp hp_ne y hy
      have hp_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr (hnez p hp)
      have hy_dist : ‖y - y_star‖ < planeClearance y_star all_planes := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcs : |inner ℝ p.1 (y - y_star)| ≤ ‖p.1‖ * ‖y - y_star‖ :=
        abs_real_inner_le_norm p.1 (y - y_star)
      rw [inner_sub_right] at hcs
      have hlt : ‖p.1‖ * ‖y - y_star‖ < ‖p.1‖ * (|inner ℝ p.1 y_star - p.2| / (2 * ‖p.1‖)) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hy_dist (hε_le p hp hp_ne)) hp_norm
      have hsimp : ‖p.1‖ * (|inner ℝ p.1 y_star - p.2| / (2 * ‖p.1‖)) =
          |inner ℝ p.1 y_star - p.2| / 2 := by
        field_simp [hp_norm.ne']
      linarith
    have hAct : ∀ p ∈ all_planes, inner ℝ p.1 y_star = p.2 →
        p.1 = (inner ℝ ν₀ p.1) • ν₀ ∧ inner ℝ ν₀ p.1 ≠ 0 := by
      intro p hp hEq
      have hc := hpar p hp hEq
      have hb := id_baccab ν₀ p.1 ν₀
      rw [hc, show crossR3 ν₀ 0 = 0 by ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3],
          real_inner_self_eq_norm_sq, hν₀, one_pow, one_smul] at hb
      have hp_eq : p.1 = (inner ℝ ν₀ p.1) • ν₀ := sub_eq_zero.mp hb.symm
      refine ⟨hp_eq, ?_⟩
      intro h0
      rw [h0, zero_smul] at hp_eq
      exact hnez p hp hp_eq
    refine ⟨?_, ?_, ?_⟩
    · intro hnot
      rw [Set.disjoint_left]
      intro y hy_cell hy_ball
      apply hnot
      intro p hp
      by_contra hp_gt
      push_neg at hp_gt
      have habs := abs_lt.mp (hOff p (hH_sub p hp) (ne_of_gt hp_gt) y hy_ball)
      rw [abs_of_pos (by linarith)] at habs
      linarith [hy_cell p hp]
    · intro hy_int y hy_ball
      rw [hIntEq] at hy_int ⊢
      intro p hp
      have hlt_star : inner ℝ p.1 y_star < p.2 := hy_int p hp
      have habs := abs_lt.mp (hOff p (hH_sub p hp) (ne_of_lt hlt_star) y hy_ball)
      rw [abs_of_neg (by linarith)] at habs
      linarith
    · rintro ⟨hy_cell, hy_not_int⟩
      rw [hIntEq] at hy_not_int
      change ¬ ∀ p ∈ H, inner ℝ p.1 y_star < p.2 at hy_not_int
      push_neg at hy_not_int
      obtain ⟨p₀, hp₀_H, hp₀_ge⟩ := hy_not_int
      have hp₀_eq : inner ℝ p₀.1 y_star = p₀.2 := le_antisymm (hy_cell p₀ hp₀_H) hp₀_ge
      obtain ⟨z_int, hz_int⟩ := hH_int
      rw [hIntEq] at hz_int
      change ∀ p ∈ H, inner ℝ p.1 z_int < p.2 at hz_int
      obtain ⟨_, hlam0_ne⟩ := hAct p₀ (hH_sub p₀ hp₀_H) hp₀_eq
      have hProd : ∀ q ∈ H, inner ℝ q.1 y_star = q.2 →
          (inner ℝ ν₀ q.1) * (inner ℝ ν₀ z_int - inner ℝ ν₀ y_star) < 0 := by
        intro q hq hq_eq
        obtain ⟨hq_vec, _⟩ := hAct q (hH_sub q hq) hq_eq
        have hzq : inner ℝ q.1 z_int < q.2 := hz_int q hq
        have hdiff : inner ℝ q.1 z_int - inner ℝ q.1 y_star < 0 := by linarith
        rw [← inner_sub_right, hq_vec, inner_smul_left] at hdiff
        simpa [Real.ringHom_apply, inner_sub_right] using hdiff
      have hSameSign : ∀ q ∈ H, inner ℝ q.1 y_star = q.2 → ∀ y : R3,
          inner ℝ q.1 y - inner ℝ q.1 y_star =
            (inner ℝ ν₀ q.1) * (inner ℝ ν₀ y - inner ℝ ν₀ y_star) := by
        intro q hq hq_eq y
        obtain ⟨hq_vec, _⟩ := hAct q (hH_sub q hq) hq_eq
        conv_lhs => rw [← inner_sub_right, hq_vec, inner_smul_left]
        simp [Real.ringHom_apply, inner_sub_right]
      have hProd₀ := hProd p₀ hp₀_H hp₀_eq
      rcases lt_or_gt_of_ne hlam0_ne with hlam0_neg | hlam0_pos
      · right
        have hz_gt : 0 < inner ℝ ν₀ z_int - inner ℝ ν₀ y_star := by nlinarith
        have hAllNeg : ∀ q ∈ H, inner ℝ q.1 y_star = q.2 → inner ℝ ν₀ q.1 < 0 := by
          intro q hq hq_eq; have hPq := hProd q hq hq_eq; nlinarith
        refine ⟨?_, ?_⟩
        · ext y; constructor
          · rintro ⟨hyH, hyB⟩
            refine ⟨hyB, ?_⟩
            have hp₀_y : inner ℝ p₀.1 y ≤ p₀.2 := hyH p₀ hp₀_H
            have hsub := hSameSign p₀ hp₀_H hp₀_eq y
            nlinarith
          · rintro ⟨hyB, hν_le⟩
            refine ⟨?_, hyB⟩
            intro q hq
            rcases lt_or_eq_of_le (hy_cell q hq) with hq_lt | hq_eq
            · have habs := abs_lt.mp (hOff q (hH_sub q hq) (ne_of_lt hq_lt) y hyB)
              rw [abs_of_neg (by linarith)] at habs; linarith
            · have hlamq := hAllNeg q hq hq_eq
              have hsub := hSameSign q hq hq_eq y; nlinarith
        · intro y ⟨hyB, hν_lt⟩
          rw [hIntEq]; intro q hq
          rcases lt_or_eq_of_le (hy_cell q hq) with hq_lt | hq_eq
          · have habs := abs_lt.mp (hOff q (hH_sub q hq) (ne_of_lt hq_lt) y hyB)
            rw [abs_of_neg (by linarith)] at habs; linarith
          · have hlamq := hAllNeg q hq hq_eq
            have hsub := hSameSign q hq hq_eq y; nlinarith
      · left
        have hz_lt : inner ℝ ν₀ z_int - inner ℝ ν₀ y_star < 0 := by nlinarith
        have hAllPos : ∀ q ∈ H, inner ℝ q.1 y_star = q.2 → 0 < inner ℝ ν₀ q.1 := by
          intro q hq hq_eq; have hPq := hProd q hq hq_eq; nlinarith
        refine ⟨?_, ?_⟩
        · ext y; constructor
          · rintro ⟨hyH, hyB⟩
            refine ⟨hyB, ?_⟩
            have hp₀_y : inner ℝ p₀.1 y ≤ p₀.2 := hyH p₀ hp₀_H
            have hsub := hSameSign p₀ hp₀_H hp₀_eq y
            nlinarith
          · rintro ⟨hyB, hν_le⟩
            refine ⟨?_, hyB⟩
            intro q hq
            rcases lt_or_eq_of_le (hy_cell q hq) with hq_lt | hq_eq
            · have habs := abs_lt.mp (hOff q (hH_sub q hq) (ne_of_lt hq_lt) y hyB)
              rw [abs_of_neg (by linarith)] at habs; linarith
            · have hlamq := hAllPos q hq hq_eq
              have hsub := hSameSign q hq hq_eq y; nlinarith
        · intro y ⟨hyB, hν_lt⟩
          rw [hIntEq]; intro q hq
          rcases lt_or_eq_of_le (hy_cell q hq) with hq_lt | hq_eq
          · have habs := abs_lt.mp (hOff q (hH_sub q hq) (ne_of_lt hq_lt) y hyB)
            rw [abs_of_neg (by linarith)] at habs; linarith
          · have hlamq := hAllPos q hq hq_eq
            have hsub := hSameSign q hq hq_eq y; nlinarith

  
  have exists_real_in_Ioo_not_mem : ∀ (a b : ℝ), a < b → ∀ (S : List ℝ),
      ∃ x ∈ Set.Ioo a b, x ∉ S := by
    intro a b hab S
    let N : ℕ := S.length + 1
    let f : Fin N → ℝ := fun k => a + ((k.val : ℝ) + 1) / ((N : ℝ) + 1) * (b - a)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hf_mem : ∀ k : Fin N, f k ∈ Set.Ioo a b := by
      intro k
      have hk_pos : (0 : ℝ) < (k.val : ℝ) + 1 := by positivity
      have hk_lt : (k.val : ℝ) + 1 < (N : ℝ) + 1 := by
        have : k.val < N := k.isLt
        exact_mod_cast Nat.add_lt_add_right this 1
      have hdiv_pos : 0 < ((k.val : ℝ) + 1) / ((N : ℝ) + 1) := div_pos hk_pos hN_pos
      have hdiv_lt : ((k.val : ℝ) + 1) / ((N : ℝ) + 1) < 1 := (div_lt_one hN_pos).mpr hk_lt
      refine ⟨by dsimp [f]; nlinarith, by dsimp [f]; nlinarith⟩
    have hf_inj : Set.InjOn f ↑(Finset.univ : Finset (Fin N)) := by
      intro k₁ _ k₂ _ heq
      dsimp [f] at heq
      have hmul : ((k₁.val : ℝ) + 1) / ((N : ℝ) + 1) = ((k₂.val : ℝ) + 1) / ((N : ℝ) + 1) :=
        mul_right_cancel₀ hba_pos.ne' (add_left_cancel heq)
      have hnum : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 :=
        (div_left_inj' hN_pos.ne').mp hmul
      exact Fin.ext (Nat.cast_injective (by linarith : (k₁.val : ℝ) = (k₂.val : ℝ)))
    by_contra hAll
    push_neg at hAll
    have hMaps : Set.MapsTo f ↑(Finset.univ : Finset (Fin N)) ↑S.toFinset :=
      fun k _ => List.mem_toFinset.mpr (hAll (f k) (hf_mem k))
    have hcard1 := Finset.card_le_card_of_injOn f hMaps hf_inj
    have hcard2 := List.toFinset_card_le S
    rw [Finset.card_univ, Fintype.card_fin] at hcard1
    dsimp [N] at hcard1
    omega

  have exists_pair_avoiding_lines : ∀ (lines : List (ℝ × ℝ × ℝ)),
      (∀ q ∈ lines, q.1 ≠ 0 ∨ q.2.1 ≠ 0) →
      ∃ c ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16),
        ∃ d ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16),
          ∀ q ∈ lines, q.1 * c + q.2.1 * d ≠ q.2.2 := by
    intro lines hvalid
    let Sc : List ℝ :=
      (lines.filter (fun q => decide (q.2.1 = 0))).map (fun q => q.2.2 / q.1)
    obtain ⟨c, hc_mem, hc_not⟩ := exists_real_in_Ioo_not_mem (-1 / 16) (1 / 16) (by norm_num) Sc
    let Sd : List ℝ :=
      (lines.filter (fun q => decide (q.2.1 ≠ 0))).map (fun q => (q.2.2 - q.1 * c) / q.2.1)
    obtain ⟨d, hd_mem, hd_not⟩ := exists_real_in_Ioo_not_mem (-1 / 16) (1 / 16) (by norm_num) Sd
    refine ⟨c, hc_mem, d, hd_mem, ?_⟩
    intro q hq hEq
    by_cases hq2 : q.2.1 = 0
    · rcases hvalid q hq with hq1 | hq2'
      · have hc_eq : c = q.2.2 / q.1 := by
          rw [hq2, zero_mul, add_zero] at hEq
          exact eq_div_of_mul_eq hq1 (by linarith)
        exact hc_not (hc_eq ▸ List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hq2⟩, rfl⟩)
      · exact absurd hq2 hq2'
    · have hd_eq : d = (q.2.2 - q.1 * c) / q.2.1 := eq_div_of_mul_eq hq2 (by linarith)
      exact hd_not (hd_eq ▸ List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hq2⟩, rfl⟩)

  have exists_int_lines : ∀ (As : List (R3 →ᵃ[ℝ] R3)) (all_planes : List (R3 × ℝ)),
      ∃ int_lines : List (ℝ × ℝ × ℝ),
        (∀ q ∈ int_lines, q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧
        ∀ c d : ℝ, (∀ q ∈ int_lines, q.1 * c + q.2.1 * d ≠ q.2.2) →
          ∀ A ∈ As, ∀ y : R3, A y 1 = c → A y 2 = d →
            affFiberDir A ≠ 0 ∧
            ∀ p ∈ all_planes, ∀ q ∈ all_planes,
              inner ℝ p.1 y = p.2 → inner ℝ q.1 y = q.2 → crossR3 p.1 q.1 = 0 := by
    intro As all_planes
    let fam1 : (R3 →ᵃ[ℝ] R3) → ℝ × ℝ × ℝ := fun A =>
      let w₁ := affCoordGrad A 1
      let w₂ := affCoordGrad A 2
      if w₁ = 0 then (1, 0, A 0 1)
      else
        let α := inner ℝ w₁ w₂
        let β := -inner ℝ w₁ w₁
        (α, β, α * (A 0 1) + β * (A 0 2))
    let fam2Pair : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) → List (ℝ × ℝ × ℝ) := fun A p q =>
      let dpq := crossR3 p.1 q.1
      if dpq = 0 then []
      else
        let ypq := (inner ℝ dpq dpq)⁻¹ • crossR3 (p.2 • q.1 - q.2 • p.1) dpq
        let ξ₁ := inner ℝ (affCoordGrad A 1) dpq
        let ξ₂ := inner ℝ (affCoordGrad A 2) dpq
        if ξ₁ = 0 ∧ ξ₂ = 0 then [(1, 0, A ypq 1)]
        else [(-ξ₂, ξ₁, -ξ₂ * (A ypq 1) + ξ₁ * (A ypq 2))]
    let int_lines : List (ℝ × ℝ × ℝ) :=
      As.map fam1 ++
      As.flatMap (fun A => all_planes.flatMap (fun p => all_planes.flatMap (fun q => fam2Pair A p q)))
    refine ⟨int_lines, ?_, ?_⟩
    · intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨A, _, rfl⟩
        dsimp [fam1]; split_ifs with hw₁
        · exact Or.inl one_ne_zero
        · have hpos : 0 < inner ℝ (affCoordGrad A 1) (affCoordGrad A 1) := by
            rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw₁)
          exact Or.inr (neg_ne_zero.mpr hpos.ne')
      · rcases List.mem_flatMap.mp h2 with ⟨A, _, h2a⟩
        rcases List.mem_flatMap.mp h2a with ⟨p, _, h2b⟩
        rcases List.mem_flatMap.mp h2b with ⟨q, _, h2c⟩
        dsimp [fam2Pair] at h2c
        split_ifs at h2c with hdpq hξ
        · cases h2c
        · rcases List.mem_singleton.mp h2c with rfl; exact Or.inl one_ne_zero
        · rcases List.mem_singleton.mp h2c with rfl
          by_contra hboth; push_neg at hboth
          exact hξ ⟨hboth.2, neg_eq_zero.mp hboth.1⟩
    · intro c d havoid A hA y hy1 hy2
      refine ⟨?_, ?_⟩
      · intro hdir0
        have hmem1 : fam1 A ∈ int_lines :=
          List.mem_append_left _ (List.mem_map.mpr ⟨A, hA, rfl⟩)
        have hne1 := havoid (fam1 A) hmem1
        dsimp [fam1] at hne1
        split_ifs at hne1 with hw₁
        · dsimp only at hne1
          have hc_eq : c = A 0 1 := by
            rw [← hy1, aff_coord_eq, hw₁, inner_zero_left, zero_add]
          exact hne1 (by linarith)
        · dsimp only at hne1
          have hb := id_baccab (affCoordGrad A 1) (affCoordGrad A 1) (affCoordGrad A 2)
          change crossR3 (affCoordGrad A 1) (affCoordGrad A 2) = 0 at hdir0
          rw [hdir0, show crossR3 (affCoordGrad A 1) 0 = 0 by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]] at hb
          have hcomb : (inner ℝ (affCoordGrad A 1) (affCoordGrad A 2)) • affCoordGrad A 1 -
              (inner ℝ (affCoordGrad A 1) (affCoordGrad A 1)) • affCoordGrad A 2 = 0 := hb.symm
          have hiy : inner ℝ ((inner ℝ (affCoordGrad A 1) (affCoordGrad A 2)) • affCoordGrad A 1 -
              (inner ℝ (affCoordGrad A 1) (affCoordGrad A 1)) • affCoordGrad A 2) y = 0 := by
            rw [hcomb, inner_zero_left]
          rw [inner_sub_left, inner_smul_left, inner_smul_left] at hiy
          simp only [Real.ringHom_apply] at hiy
          have hc1 := aff_coord_eq A y 1
          have hc2 := aff_coord_eq A y 2
          rw [hy1] at hc1; rw [hy2] at hc2
          apply hne1
          rw [hc1, hc2]
          linear_combination hiy
      · intro p hp q hq hpy hqy
        by_contra hdpq_ne
        let dpq := crossR3 p.1 q.1
        have hdd_pos : 0 < inner ℝ dpq dpq := by
          rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hdpq_ne)
        let ypq := (inner ℝ dpq dpq)⁻¹ • crossR3 (p.2 • q.1 - q.2 • p.1) dpq
        obtain ⟨hwp, hwq⟩ := id_two_planes p.1 q.1 p.2 q.2
        have hypq_p : inner ℝ p.1 ypq = p.2 := by
          dsimp [ypq]; rw [inner_smul_right, hwp]; dsimp [dpq] at hdd_pos ⊢; field_simp [hdd_pos.ne']
        have hypq_q : inner ℝ q.1 ypq = q.2 := by
          dsimp [ypq]; rw [inner_smul_right, hwq]; dsimp [dpq] at hdd_pos ⊢; field_simp [hdd_pos.ne']
        let z := y - ypq
        have hzp : inner ℝ p.1 z = 0 := by rw [inner_sub_right, hpy, hypq_p, sub_self]
        have hzq : inner ℝ q.1 z = 0 := by rw [inner_sub_right, hqy, hypq_q, sub_self]
        have horth := id_orth_line p.1 q.1 z
        dsimp only at horth
        change (inner ℝ dpq dpq) • z - (inner ℝ dpq z) • dpq =
          crossR3 dpq ((inner ℝ q.1 z) • p.1 - (inner ℝ p.1 z) • q.1) at horth
        rw [hzq, hzp, zero_smul, zero_smul, sub_zero,
            show crossR3 dpq 0 = 0 by ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]] at horth
        let t : ℝ := inner ℝ dpq z / inner ℝ dpq dpq
        have hz_eq : z = t • dpq := by
          have h1 : (inner ℝ dpq dpq) • z = (inner ℝ dpq z) • dpq := sub_eq_zero.mp horth
          calc z = (inner ℝ dpq dpq)⁻¹ • ((inner ℝ dpq dpq) • z) := by
                rw [smul_smul, inv_mul_cancel₀ hdd_pos.ne', one_smul]
            _ = (inner ℝ dpq dpq)⁻¹ • ((inner ℝ dpq z) • dpq) := by rw [h1]
            _ = t • dpq := by rw [smul_smul]; dsimp [t]; ring_nf
        have hy_eq : y = ypq + t • dpq := sub_eq_iff_eq_add'.mp hz_eq
        have hAy1 : c = A ypq 1 + t * inner ℝ (affCoordGrad A 1) dpq := by
          rw [← hy1, hy_eq, aff_coord_eq A (ypq + t • dpq) 1, aff_coord_eq A ypq 1]
          simp only [inner_add_right, inner_smul_right]; ring
        have hAy2 : d = A ypq 2 + t * inner ℝ (affCoordGrad A 2) dpq := by
          rw [← hy2, hy_eq, aff_coord_eq A (ypq + t • dpq) 2, aff_coord_eq A ypq 2]
          simp only [inner_add_right, inner_smul_right]; ring
        have hsub_mem : ∀ l ∈ fam2Pair A p q, l ∈ int_lines :=
          fun l hl => List.mem_append_right _
            (List.mem_flatMap.mpr ⟨A, hA,
              List.mem_flatMap.mpr ⟨p, hp,
                List.mem_flatMap.mpr ⟨q, hq, hl⟩⟩⟩)
        by_cases hξ : inner ℝ (affCoordGrad A 1) dpq = 0 ∧ inner ℝ (affCoordGrad A 2) dpq = 0
        · have hmemL : (1, 0, A ypq 1) ∈ fam2Pair A p q := by
            dsimp only [fam2Pair, dpq, ypq] at *
            rw [if_neg hdpq_ne, if_pos hξ]
            exact List.mem_singleton_self _
          have hne := havoid _ (hsub_mem _ hmemL)
          rw [hξ.1] at hAy1
          exact hne (by dsimp; linarith)
        · have hmemL : (-inner ℝ (affCoordGrad A 2) dpq, inner ℝ (affCoordGrad A 1) dpq,
              -inner ℝ (affCoordGrad A 2) dpq * (A ypq 1) +
              inner ℝ (affCoordGrad A 1) dpq * (A ypq 2)) ∈ fam2Pair A p q := by
            dsimp only [fam2Pair, dpq, ypq] at *
            rw [if_neg hdpq_ne, if_neg hξ]
            exact List.mem_singleton_self _
          have hne := havoid _ (hsub_mem _ hmemL)
          apply hne; dsimp; rw [hAy1, hAy2]; ring

  
  have hWallCancel : ∀ (y_star ν₀ : R3) (ε : ℝ) (A_minus A_plus : R3 →ᵃ[ℝ] R3),
      ‖ν₀‖ = 1 → 0 < ε →
      Set.EqOn A_minus A_plus {y : R3 | y ∈ Metric.ball y_star ε ∧ inner ℝ ν₀ y = inner ℝ ν₀ y_star} →
      inner ℝ ν₀ (affFiberDir A_minus) + inner ℝ (-ν₀) (affFiberDir A_plus) = 0 := by
    intro y_star ν₀ ε A_minus A_plus hν₀ hε hEq
    have h_ystar : A_minus y_star = A_plus y_star := hEq ⟨Metric.mem_ball_self hε, rfl⟩
    have hGradRel : ∀ k : Fin 3,
        affCoordGrad A_plus k =
          affCoordGrad A_minus k + (inner ℝ ν₀ (affCoordGrad A_plus k - affCoordGrad A_minus k)) • ν₀ := by
      intro k
      let u := affCoordGrad A_plus k - affCoordGrad A_minus k
      let z := u - (inner ℝ ν₀ u) • ν₀
      suffices hz : z = 0 by
        have hu : u = (inner ℝ ν₀ u) • ν₀ := sub_eq_zero.mp hz
        exact eq_add_of_sub_eq' hu
      by_contra hz_ne
      have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hνz : inner ℝ ν₀ z = 0 := by
        dsimp [z]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₀, one_pow, mul_one, sub_self]
      let τ : ℝ := ε / (2 * ‖z‖)
      have hτ_pos : 0 < τ := div_pos hε (by positivity)
      have hy_mem : y_star + τ • z ∈ Metric.ball y_star ε ∧
          inner ℝ ν₀ (y_star + τ • z) = inner ℝ ν₀ y_star := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ_pos.le]
          have : τ * ‖z‖ = ε / 2 := by dsimp [τ]; field_simp [hz_norm.ne']
          linarith
        · rw [inner_add_right, inner_smul_right, hνz, mul_zero, add_zero]
      have hEq_τ := congr_arg (fun v : R3 => v k) (hEq hy_mem)
      have hEq_0 := congr_arg (fun v : R3 => v k) h_ystar
      rw [aff_coord_eq A_minus (y_star + τ • z) k, aff_coord_eq A_plus (y_star + τ • z) k,
          inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at hEq_τ
      rw [aff_coord_eq A_minus y_star k, aff_coord_eq A_plus y_star k] at hEq_0
      have hτ_diff : τ * inner ℝ u z = 0 := by dsimp [u]; rw [inner_sub_left]; linarith
      have huz : inner ℝ u z = 0 := (mul_eq_zero.mp hτ_diff).resolve_left hτ_pos.ne'
      have hzz : inner ℝ z z = 0 := by
        calc inner ℝ z z = inner ℝ u z - inner ℝ ν₀ u * inner ℝ ν₀ z := by
              dsimp [z]; rw [inner_sub_left, inner_smul_left]; simp [Real.ringHom_apply]
          _ = 0 := by rw [huz, hνz, mul_zero, sub_zero]
      rw [real_inner_self_eq_norm_sq] at hzz
      linarith [sq_pos_of_pos hz_norm]
    let α₁ := inner ℝ ν₀ (affCoordGrad A_plus 1 - affCoordGrad A_minus 1)
    let α₂ := inner ℝ ν₀ (affCoordGrad A_plus 2 - affCoordGrad A_minus 2)
    have hw1 : affCoordGrad A_plus 1 = affCoordGrad A_minus 1 + α₁ • ν₀ := hGradRel 1
    have hw2 : affCoordGrad A_plus 2 = affCoordGrad A_minus 2 + α₂ • ν₀ := hGradRel 2
    dsimp only [affFiberDir]
    rw [hw1, hw2, inner_eq_coords, inner_eq_coords]
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossR3, BraidClosure.mkR3]
    simp
    ring

  have hSegStructure : ∀ (H : PolyCell3) (all_planes : List (R3 × ℝ))
      (A : R3 →ᵃ[ℝ] R3) (c d : ℝ),
      (∀ p ∈ all_planes, p.1 ≠ 0) →
      (∀ p ∈ H, p ∈ all_planes) →
      IsCompact (polyCellSet H) →
      (interior (polyCellSet H)).Nonempty →
      c ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16) →
      d ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16) →
      Set.MapsTo A (polyCellSet H) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ y : R3, A y 1 = c → A y 2 = d →
        affFiberDir A ≠ 0 ∧
        ∀ p ∈ all_planes, ∀ q ∈ all_planes,
          inner ℝ p.1 y = p.2 → inner ℝ q.1 y = q.2 → crossR3 p.1 q.1 = 0) →
      (∃ y₀ ∈ polyCellSet H, A y₀ 1 = c ∧ A y₀ 2 = d ∧ 2 < A y₀ 0) →
      let S : Set R3 := {y : R3 | y ∈ polyCellSet H ∧ A y 1 = c ∧ A y 2 = d ∧ 2 < A y 0}
      ∃ y_in y_out : R3,
        y_in ∈ S ∧ y_out ∈ S ∧ y_in ≠ y_out ∧
        S ∩ (polyCellSet H \ interior (polyCellSet H)) = {y_in, y_out} ∧
        (∀ (ν : R3) (ε : ℝ), ‖ν‖ = 1 → 0 < ε →
          polyCellSet H ∩ Metric.ball y_in ε =
            {y : R3 | y ∈ Metric.ball y_in ε ∧ inner ℝ ν y ≤ inner ℝ ν y_in} →
          inner ℝ ν (affFiberDir A) < 0) ∧
        (∀ (ν : R3) (ε : ℝ), ‖ν‖ = 1 → 0 < ε →
          polyCellSet H ∩ Metric.ball y_out ε =
            {y : R3 | y ∈ Metric.ball y_out ε ∧ inner ℝ ν y ≤ inner ℝ ν y_out} →
          0 < inner ℝ ν (affFiberDir A)) := by
    intro H all_planes A c d hnez hH_sub hComp hInt_ne hc hd hMaps hGen hHit S
    obtain ⟨y₀, hy₀_H, hy₀_1, hy₀_2, hy₀_0⟩ := hHit
    have hv_ne : affFiberDir A ≠ 0 := (hGen y₀ hy₀_1 hy₀_2).1
    let v : R3 := affFiberDir A
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hvv_pos : 0 < inner ℝ v v := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hv_norm
    have hConv_H : ∀ x₁ ∈ polyCellSet H, ∀ x₂ ∈ polyCellSet H, ∀ α β : ℝ,
        0 ≤ α → 0 ≤ β → α + β = 1 → α • x₁ + β • x₂ ∈ polyCellSet H := by
      intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc α * inner ℝ p.1 x₁ + β * inner ℝ p.1 x₂
          ≤ α * p.2 + β * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx₁ p hp) hα)
              (mul_le_mul_of_nonneg_left (hx₂ p hp) hβ)
        _ = (α + β) * p.2 := by ring
        _ = p.2 := by rw [hαβ, one_mul]
    have hc_abs : |c| < 1 / 16 := abs_lt.mpr ⟨by linarith [hc.1], hc.2⟩
    have hd_abs : |d| < 1 / 16 := abs_lt.mpr ⟨by linarith [hd.1], hd.2⟩
    have hClopen : ∀ y ∈ polyCellSet H, A y 1 = c → A y 2 = d → 2 < A y 0 := by
      intro y hyH hy1 hy2
      have hNoTwo : ∀ z ∈ polyCellSet H, A z 1 = c → A z 2 = d → A z 0 ≠ 2 := by
        intro z hzH hz1 hz2 hEq2
        have hsh : 1 / 4 ≤ plTorusDist (A z) := (hMaps hzH).1
        dsimp [plTorusDist] at hsh
        rw [hEq2, hz1, hz2] at hsh
        have hmax2 : max (|(2 : ℝ)|) (|c|) = 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact max_eq_left (by linarith)
        rw [hmax2, sub_self, abs_zero] at hsh
        have : max (0 : ℝ) (|d|) = |d| := max_eq_right (abs_nonneg d)
        linarith
      by_contra hle2; push_neg at hle2
      have hlt2 : A y 0 < 2 := lt_of_le_of_ne hle2 (hNoTwo y hyH hy1 hy2)
      let θ : ℝ := (A y₀ 0 - 2) / (A y₀ 0 - A y 0)
      have hden_pos : 0 < A y₀ 0 - A y 0 := by linarith
      have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
      have hθ_lt : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
      let ym : R3 := (1 - θ) • y₀ + θ • y
      have hym_H : ym ∈ polyCellSet H :=
        hConv_H y₀ hy₀_H y hyH (1 - θ) θ (by linarith) hθ_pos.le (by ring)
      have hAff_comb : ∀ k : Fin 3, A ym k = (1 - θ) * (A y₀ k) + θ * (A y k) := by
        intro k
        rw [aff_coord_eq A ym k, aff_coord_eq A y₀ k, aff_coord_eq A y k]
        dsimp [ym]; rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
      have hym_1 : A ym 1 = c := by rw [hAff_comb 1, hy₀_1, hy1]; ring
      have hym_2 : A ym 2 = d := by rw [hAff_comb 2, hy₀_2, hy2]; ring
      have hym_0 : A ym 0 = 2 := by
        rw [hAff_comb 0]; dsimp [θ]; field_simp [hden_pos.ne']; ring
      exact hNoTwo ym hym_H hym_1 hym_2 hym_0
    have hw1_v : inner ℝ (affCoordGrad A 1) v = 0 := by
      rw [inner_eq_coords]; simp [v, affFiberDir, crossR3, BraidClosure.mkR3]; ring
    have hw2_v : inner ℝ (affCoordGrad A 2) v = 0 := by
      rw [inner_eq_coords]; simp [v, affFiberDir, crossR3, BraidClosure.mkR3]; ring
    let T : Set ℝ := {t : ℝ | y₀ + t • v ∈ polyCellSet H}
    have hLine_S : ∀ y : R3, y ∈ S ↔ ∃ t ∈ T, y = y₀ + t • v := by
      intro y; constructor
      · rintro ⟨hyH, hy1, hy2, _⟩
        let z := y - y₀
        have hz1 : inner ℝ (affCoordGrad A 1) z = 0 := by
          have h1 := aff_coord_eq A y 1
          have h0 := aff_coord_eq A y₀ 1
          dsimp [z]; rw [inner_sub_right]; linarith
        have hz2 : inner ℝ (affCoordGrad A 2) z = 0 := by
          have h1 := aff_coord_eq A y 2
          have h0 := aff_coord_eq A y₀ 2
          dsimp [z]; rw [inner_sub_right]; linarith
        have horth := id_orth_line (affCoordGrad A 1) (affCoordGrad A 2) z
        dsimp only at horth
        change (inner ℝ v v) • z - (inner ℝ v z) • v =
          crossR3 v ((inner ℝ (affCoordGrad A 2) z) • affCoordGrad A 1 -
                     (inner ℝ (affCoordGrad A 1) z) • affCoordGrad A 2) at horth
        rw [hz2, hz1, zero_smul, zero_smul, sub_zero,
            show crossR3 v 0 = 0 by ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]] at horth
        let t : ℝ := inner ℝ v z / inner ℝ v v
        have hz_eq : z = t • v := by
          have h1 : (inner ℝ v v) • z = (inner ℝ v z) • v := sub_eq_zero.mp horth
          calc z = (inner ℝ v v)⁻¹ • ((inner ℝ v v) • z) := by
                rw [smul_smul, inv_mul_cancel₀ hvv_pos.ne', one_smul]
            _ = (inner ℝ v v)⁻¹ • ((inner ℝ v z) • v) := by rw [h1]
            _ = t • v := by rw [smul_smul]; dsimp [t]; ring_nf
        have hy_eq : y = y₀ + t • v := sub_eq_iff_eq_add'.mp hz_eq
        exact ⟨t, by dsimp [T]; rwa [← hy_eq], hy_eq⟩
      · rintro ⟨t, ht, rfl⟩
        have h1 : A (y₀ + t • v) 1 = c := by
          rw [aff_coord_eq A (y₀ + t • v) 1, inner_add_right, inner_smul_right, hw1_v]
          linarith [aff_coord_eq A y₀ 1]
        have h2 : A (y₀ + t • v) 2 = d := by
          rw [aff_coord_eq A (y₀ + t • v) 2, inner_add_right, inner_smul_right, hw2_v]
          linarith [aff_coord_eq A y₀ 2]
        exact ⟨ht, h1, h2, hClopen (y₀ + t • v) ht h1 h2⟩
    obtain ⟨y_max, _, hy_max⟩ := hComp.exists_isMaxOn ⟨y₀, hy₀_H⟩ continuous_norm.continuousOn
    have hy_max' : ∀ y ∈ polyCellSet H, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
    let B_T : ℝ := (‖y_max‖ + ‖y₀‖) / ‖v‖
    have hClosed_T : IsClosed T :=
      hComp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hSub_T : T ⊆ Set.Icc (-B_T) B_T := by
      intro t ht
      have hnorm_sum : ‖y₀ + t • v‖ ≤ ‖y_max‖ := hy_max' _ ht
      have htv : ‖t • v‖ ≤ ‖y_max‖ + ‖y₀‖ := by
        have htri : ‖t • v‖ ≤ ‖y₀ + t • v‖ + ‖y₀‖ := by
          calc ‖t • v‖ = ‖(y₀ + t • v) - y₀‖ := by rw [add_sub_cancel_left]
            _ ≤ ‖y₀ + t • v‖ + ‖y₀‖ := norm_sub_le _ _
        linarith
      rw [norm_smul, Real.norm_eq_abs] at htv
      exact abs_le.mp ((le_div_iff₀ hv_norm).mpr htv)
    have hComp_T : IsCompact T := IsCompact.of_isClosed_subset isCompact_Icc hClosed_T hSub_T
    have h0_mem : (0 : ℝ) ∈ T := by dsimp [T]; simpa using hy₀_H
    obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hComp_T.exists_isMinOn ⟨0, h0_mem⟩ continuousOn_id
    obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := hComp_T.exists_isMaxOn ⟨0, h0_mem⟩ continuousOn_id
    have ht_min : ∀ t ∈ T, t_min ≤ t := isMinOn_iff.mp ht_min_le
    have ht_max : ∀ t ∈ T, t ≤ t_max := isMaxOn_iff.mp ht_max_ge
    let y_in : R3 := y₀ + t_min • v
    let y_out : R3 := y₀ + t_max • v
    have hy_in_S : y_in ∈ S := (hLine_S y_in).mpr ⟨t_min, ht_min_mem, rfl⟩
    have hy_out_S : y_out ∈ S := (hLine_S y_out).mpr ⟨t_max, ht_max_mem, rfl⟩
    have hy_in_not_int : y_in ∉ interior (polyCellSet H) := by
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      let δ : ℝ := r / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hr (by positivity)
      have hmem : y₀ + (t_min - δ) • v ∈ Metric.ball y_in r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y₀ + (t_min - δ) • v - y_in = -(δ • v) := by dsimp [y_in]; rw [sub_smul]; abel
        rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have : δ * ‖v‖ = r / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
        linarith
      have ht_mem : t_min - δ ∈ T :=
        show y₀ + (t_min - δ) • v ∈ polyCellSet H from interior_subset (hball hmem)
      linarith [ht_min (t_min - δ) ht_mem]
    have hy_out_not_int : y_out ∉ interior (polyCellSet H) := by
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      let δ : ℝ := r / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hr (by positivity)
      have hmem : y₀ + (t_max + δ) • v ∈ Metric.ball y_out r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y₀ + (t_max + δ) • v - y_out = δ • v := by dsimp [y_out]; rw [add_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have : δ * ‖v‖ = r / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
        linarith
      have ht_mem : t_max + δ ∈ T :=
        show y₀ + (t_max + δ) • v ∈ polyCellSet H from interior_subset (hball hmem)
      linarith [ht_max (t_max + δ) ht_mem]
    have hH_nez : ∀ p ∈ H, p.1 ≠ 0 := fun p hp => hnez p (hH_sub p hp)
    have hIntEq := polyCellSet_interior_eq H hH_nez
    have hNonTang : ∀ t_s ∈ T, ∀ p₀ ∈ H, inner ℝ p₀.1 (y₀ + t_s • v) = p₀.2 →
        inner ℝ p₀.1 v ≠ 0 := by
      intro t_s _ p₀ hp₀ hp₀_act h_tang
      have hp₀_out : inner ℝ p₀.1 y_out = p₀.2 := by
        dsimp [y_out]
        have : y₀ + t_max • v = (y₀ + t_s • v) + (t_max - t_s) • v := by rw [sub_smul]; abel
        rw [this, inner_add_right, inner_smul_right, hp₀_act, h_tang, mul_zero, add_zero]
      have hp₀_norm : 0 < ‖p₀.1‖ := norm_pos_iff.mpr (hH_nez p₀ hp₀)
      let ν_s : R3 := (‖p₀.1‖⁻¹) • p₀.1
      have hν_s_norm : ‖ν_s‖ = 1 := by
        dsimp [ν_s]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp₀_norm), inv_mul_cancel₀ hp₀_norm.ne']
      have hpar_out : ∀ p ∈ all_planes, inner ℝ p.1 y_out = p.2 → crossR3 p.1 ν_s = 0 := by
        intro p hp hp_eq
        have hc0 := (hGen y_out hy_out_S.2.1 hy_out_S.2.2.1).2 p hp p₀ (hH_sub p₀ hp₀) hp_eq hp₀_out
        have hsmul : crossR3 p.1 ν_s = (‖p₀.1‖⁻¹) • crossR3 p.1 p₀.1 := by
          ext m; fin_cases m <;> simp [ν_s, crossR3, BraidClosure.mkR3] <;> ring
        rw [hsmul, hc0, smul_zero]
      obtain ⟨ε_c, hε_c, hHB⟩ := hHalfBall all_planes y_out ν_s hnez hν_s_norm hpar_out
      have hCases := (hHB H hH_sub hInt_ne).2.2 ⟨hy_out_S.1, hy_out_not_int⟩
      let δ : ℝ := ε_c / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hε_c (by positivity)
      have h_in_ball : y₀ + (t_max + δ) • v ∈ Metric.ball y_out ε_c := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y₀ + (t_max + δ) • v - y_out = δ • v := by dsimp [y_out]; rw [add_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have : δ * ‖v‖ = ε_c / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
        linarith
      have hν_eq : inner ℝ ν_s (y₀ + (t_max + δ) • v) = inner ℝ ν_s y_out := by
        have h1 : y₀ + (t_max + δ) • v = y_out + δ • v := by dsimp [y_out]; rw [add_smul]; abel
        have h2 : inner ℝ ν_s v = 0 := by dsimp [ν_s]; rw [inner_smul_left, h_tang, mul_zero]
        rw [h1, inner_add_right, inner_smul_right, h2, mul_zero, add_zero]
      have h_in_H : y₀ + (t_max + δ) • v ∈ polyCellSet H := by
        rcases hCases with ⟨hEqB, _⟩ | ⟨hEqB, _⟩
        · have : y₀ + (t_max + δ) • v ∈ polyCellSet H ∩ Metric.ball y_out ε_c := by
            rw [hEqB]; exact ⟨h_in_ball, le_of_eq hν_eq⟩
          exact this.1
        · have : y₀ + (t_max + δ) • v ∈ polyCellSet H ∩ Metric.ball y_out ε_c := by
            rw [hEqB]; exact ⟨h_in_ball, le_of_eq hν_eq.symm⟩
          exact this.1
      linarith [ht_max (t_max + δ) h_in_H]
    have hy_ne : y_in ≠ y_out := by
      have h_not_all : ¬ ∀ p ∈ H, inner ℝ p.1 y_out < p.2 := by
        intro hall; apply hy_out_not_int; rw [hIntEq]; exact hall
      push_neg at h_not_all
      obtain ⟨p₀, hp₀, hp₀_ge⟩ := h_not_all
      have hp₀_out : inner ℝ p₀.1 y_out = p₀.2 := le_antisymm (hy_out_S.1 p₀ hp₀) hp₀_ge
      have hp₀_v_ne : inner ℝ p₀.1 v ≠ 0 := hNonTang t_max ht_max_mem p₀ hp₀ hp₀_out
      have hp₀_norm : 0 < ‖p₀.1‖ := norm_pos_iff.mpr (hH_nez p₀ hp₀)
      let ν_s : R3 := (‖p₀.1‖⁻¹) • p₀.1
      have hν_s_norm : ‖ν_s‖ = 1 := by
        dsimp [ν_s]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp₀_norm), inv_mul_cancel₀ hp₀_norm.ne']
      have hν_v_ne : inner ℝ ν_s v ≠ 0 := by
        dsimp [ν_s]; rw [inner_smul_left]; simp only [Real.ringHom_apply]
        exact mul_ne_zero (inv_ne_zero hp₀_norm.ne') hp₀_v_ne
      have hpar_out : ∀ p ∈ all_planes, inner ℝ p.1 y_out = p.2 → crossR3 p.1 ν_s = 0 := by
        intro p hp hp_eq
        have hc0 := (hGen y_out hy_out_S.2.1 hy_out_S.2.2.1).2 p hp p₀ (hH_sub p₀ hp₀) hp_eq hp₀_out
        have hsmul : crossR3 p.1 ν_s = (‖p₀.1‖⁻¹) • crossR3 p.1 p₀.1 := by
          ext m; fin_cases m <;> simp [ν_s, crossR3, BraidClosure.mkR3] <;> ring
        rw [hsmul, hc0, smul_zero]
      obtain ⟨ε_c, hε_c, hHB⟩ := hHalfBall all_planes y_out ν_s hnez hν_s_norm hpar_out
      have hCases := (hHB H hH_sub hInt_ne).2.2 ⟨hy_out_S.1, hy_out_not_int⟩
      let δ : ℝ := ε_c / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hε_c (by positivity)
      have h_plus_ball : y₀ + (t_max + δ) • v ∈ Metric.ball y_out ε_c := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y₀ + (t_max + δ) • v - y_out = δ • v := by dsimp [y_out]; rw [add_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have : δ * ‖v‖ = ε_c / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
        linarith
      have h_minus_ball : y₀ + (t_max - δ) • v ∈ Metric.ball y_out ε_c := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y₀ + (t_max - δ) • v - y_out = -(δ • v) := by dsimp [y_out]; rw [sub_smul]; abel
        rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have : δ * ‖v‖ = ε_c / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
        linarith
      have h_plus_not_H : y₀ + (t_max + δ) • v ∉ polyCellSet H :=
        fun hmem => by linarith [ht_max (t_max + δ) hmem]
      have h_minus_H : y₀ + (t_max - δ) • v ∈ polyCellSet H := by
        have hexp1 : inner ℝ ν_s (y₀ + (t_max + δ) • v) = inner ℝ ν_s y_out + δ * inner ℝ ν_s v := by
          have : y₀ + (t_max + δ) • v = y_out + δ • v := by dsimp [y_out]; rw [add_smul]; abel
          rw [this, inner_add_right, inner_smul_right]
        have hexp2 : inner ℝ ν_s (y₀ + (t_max - δ) • v) = inner ℝ ν_s y_out - δ * inner ℝ ν_s v := by
          have : y₀ + (t_max - δ) • v = y_out - δ • v := by dsimp [y_out]; rw [sub_smul]; abel
          rw [this, inner_sub_right, inner_smul_right]
        rcases hCases with ⟨hEqB, _⟩ | ⟨hEqB, _⟩
        · have hgt : inner ℝ ν_s y_out < inner ℝ ν_s (y₀ + (t_max + δ) • v) := by
            by_contra hle; push_neg at hle; apply h_plus_not_H
            have : y₀ + (t_max + δ) • v ∈ polyCellSet H ∩ Metric.ball y_out ε_c := by
              rw [hEqB]; exact ⟨h_plus_ball, hle⟩
            exact this.1
          have : y₀ + (t_max - δ) • v ∈ polyCellSet H ∩ Metric.ball y_out ε_c := by
            rw [hEqB]; exact ⟨h_minus_ball, by linarith⟩
          exact this.1
        · have hlt : inner ℝ ν_s (y₀ + (t_max + δ) • v) < inner ℝ ν_s y_out := by
            by_contra hge; push_neg at hge; apply h_plus_not_H
            have : y₀ + (t_max + δ) • v ∈ polyCellSet H ∩ Metric.ball y_out ε_c := by
              rw [hEqB]; exact ⟨h_plus_ball, hge⟩
            exact this.1
          have : y₀ + (t_max - δ) • v ∈ polyCellSet H ∩ Metric.ball y_out ε_c := by
            rw [hEqB]; exact ⟨h_minus_ball, by linarith⟩
          exact this.1
      have ht_lt : t_min < t_max := by linarith [ht_min (t_max - δ) h_minus_H]
      intro heq
      have hsub : (t_max - t_min) • v = 0 := by
        calc (t_max - t_min) • v = y_out - y_in := by dsimp [y_in, y_out]; rw [sub_smul]; abel
          _ = 0 := by rw [heq, sub_self]
      rcases smul_eq_zero.mp hsub with ht0 | hv0
      · linarith
      · exact hv_ne hv0
    refine ⟨y_in, y_out, hy_in_S, hy_out_S, hy_ne, ?_, ?_, ?_⟩
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyS, hyH, hyNotInt⟩
        obtain ⟨t_s, ht_s, rfl⟩ := (hLine_S y).mp hyS
        rw [hIntEq] at hyNotInt
        change ¬ ∀ p ∈ H, inner ℝ p.1 (y₀ + t_s • v) < p.2 at hyNotInt
        push_neg at hyNotInt
        obtain ⟨p₀, hp₀, hp₀_ge⟩ := hyNotInt
        have hp₀_eq : inner ℝ p₀.1 (y₀ + t_s • v) = p₀.2 := le_antisymm (hyH p₀ hp₀) hp₀_ge
        rcases lt_or_gt_of_ne (hNonTang t_s ht_s p₀ hp₀ hp₀_eq) with hneg | hpos
        · left
          have hle_all : ∀ t ∈ T, t_s ≤ t := by
            intro t ht
            have h1 : inner ℝ p₀.1 (y₀ + t • v) ≤ p₀.2 := ht p₀ hp₀
            have h2 : inner ℝ p₀.1 (y₀ + t • v) = p₀.2 + (t - t_s) * inner ℝ p₀.1 v := by
              have : y₀ + t • v = (y₀ + t_s • v) + (t - t_s) • v := by rw [sub_smul]; abel
              rw [this, inner_add_right, inner_smul_right, hp₀_eq]
            nlinarith
          have hts_eq : t_s = t_min := le_antisymm (hle_all t_min ht_min_mem) (ht_min t_s ht_s)
          dsimp [y_in]; rw [hts_eq]
        · right
          have hge_all : ∀ t ∈ T, t ≤ t_s := by
            intro t ht
            have h1 : inner ℝ p₀.1 (y₀ + t • v) ≤ p₀.2 := ht p₀ hp₀
            have h2 : inner ℝ p₀.1 (y₀ + t • v) = p₀.2 + (t - t_s) * inner ℝ p₀.1 v := by
              have : y₀ + t • v = (y₀ + t_s • v) + (t - t_s) • v := by rw [sub_smul]; abel
              rw [this, inner_add_right, inner_smul_right, hp₀_eq]
            nlinarith
          have hts_eq : t_s = t_max := le_antisymm (ht_max t_s ht_s) (hge_all t_max ht_max_mem)
          dsimp [y_out]; rw [hts_eq]
      · rintro (rfl | rfl)
        · exact ⟨hy_in_S, hy_in_S.1, hy_in_not_int⟩
        · exact ⟨hy_out_S, hy_out_S.1, hy_out_not_int⟩
    · intro ν ε _ hε hBallEq
      let δ : ℝ := ε / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have h_ball : y₀ + (t_min - δ) • v ∈ Metric.ball y_in ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y₀ + (t_min - δ) • v - y_in = -(δ • v) := by dsimp [y_in]; rw [sub_smul]; abel
        rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
        linarith
      have h_not_H : y₀ + (t_min - δ) • v ∉ polyCellSet H :=
        fun hmem => by linarith [ht_min (t_min - δ) hmem]
      have hgt : inner ℝ ν y_in < inner ℝ ν (y₀ + (t_min - δ) • v) := by
        by_contra hle; push_neg at hle; apply h_not_H
        have : y₀ + (t_min - δ) • v ∈ polyCellSet H ∩ Metric.ball y_in ε := by
          rw [hBallEq]; exact ⟨h_ball, hle⟩
        exact this.1
      have hexp : inner ℝ ν (y₀ + (t_min - δ) • v) = inner ℝ ν y_in - δ * inner ℝ ν v := by
        have : y₀ + (t_min - δ) • v = y_in - δ • v := by dsimp [y_in]; rw [sub_smul]; abel
        rw [this, inner_sub_right, inner_smul_right]
      nlinarith
    · intro ν ε _ hε hBallEq
      let δ : ℝ := ε / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have h_ball : y₀ + (t_max + δ) • v ∈ Metric.ball y_out ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y₀ + (t_max + δ) • v - y_out = δ • v := by dsimp [y_out]; rw [add_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp [hv_norm.ne']
        linarith
      have h_not_H : y₀ + (t_max + δ) • v ∉ polyCellSet H :=
        fun hmem => by linarith [ht_max (t_max + δ) hmem]
      have hgt : inner ℝ ν y_out < inner ℝ ν (y₀ + (t_max + δ) • v) := by
        by_contra hle; push_neg at hle; apply h_not_H
        have : y₀ + (t_max + δ) • v ∈ polyCellSet H ∩ Metric.ball y_out ε := by
          rw [hBallEq]; exact ⟨h_ball, hle⟩
        exact this.1
      have hexp : inner ℝ ν (y₀ + (t_max + δ) • v) = inner ℝ ν y_out + δ * inner ℝ ν v := by
        have : y₀ + (t_max + δ) • v = y_out + δ • v := by dsimp [y_out]; rw [add_smul]; abel
        rw [this, inner_add_right, inner_smul_right]
      nlinarith

  
  have east_ball_torus_dist : ∀ {r_star c d : ℝ}, 1 / 4 ≤ r_star →
      c ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16) →
      d ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16) →
      ∀ {u : R3}, u ∈ Metric.ball (BraidClosure.mkR3 (2 + r_star) c d) (1 / 16) →
        plTorusDist u = u 0 - 2 ∧ |u 0 - (2 + r_star)| < 1 / 16 := by
    intro r_star c d hr hc hd u hu
    have hnorm : ‖u - BraidClosure.mkR3 (2 + r_star) c d‖ < 1 / 16 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hc0 : |u 0 - (2 + r_star)| < 1 / 16 := by
      have hle : |(u - BraidClosure.mkR3 (2 + r_star) c d) 0| ≤
          ‖u - BraidClosure.mkR3 (2 + r_star) c d‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - BraidClosure.mkR3 (2 + r_star) c d) 0
      have heq : (u - BraidClosure.mkR3 (2 + r_star) c d) 0 = u 0 - (2 + r_star) := rfl
      rw [heq] at hle; exact lt_of_le_of_lt hle hnorm
    have hc1 : |u 1 - c| < 1 / 16 := by
      have hle : |(u - BraidClosure.mkR3 (2 + r_star) c d) 1| ≤
          ‖u - BraidClosure.mkR3 (2 + r_star) c d‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - BraidClosure.mkR3 (2 + r_star) c d) 1
      have heq : (u - BraidClosure.mkR3 (2 + r_star) c d) 1 = u 1 - c := rfl
      rw [heq] at hle; exact lt_of_le_of_lt hle hnorm
    have hc2 : |u 2 - d| < 1 / 16 := by
      have hle : |(u - BraidClosure.mkR3 (2 + r_star) c d) 2| ≤
          ‖u - BraidClosure.mkR3 (2 + r_star) c d‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - BraidClosure.mkR3 (2 + r_star) c d) 2
      have heq : (u - BraidClosure.mkR3 (2 + r_star) c d) 2 = u 2 - d := rfl
      rw [heq] at hle; exact lt_of_le_of_lt hle hnorm
    have hu0_lo : 17 / 8 < u 0 := by linarith [(abs_lt.mp hc0).1]
    have hu1_abs : |u 1| < 1 / 8 := by
      have := abs_lt.mp hc1
      exact abs_lt.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hu2_abs : |u 2| < 1 / 8 := by
      have := abs_lt.mp hc2
      exact abs_lt.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
    refine ⟨?_, hc0⟩
    dsimp [plTorusDist]
    rw [abs_of_pos (by linarith : 0 < u 0),
        max_eq_left (by linarith : |u 1| ≤ u 0),
        abs_of_pos (by linarith : 0 < u 0 - 2),
        max_eq_left (by linarith : |u 2| ≤ u 0 - 2)]

  have norm_mkR3_lt_of_coords : ∀ {x y z δ : ℝ}, 0 < δ →
      |x| < δ / 2 → |y| < δ / 2 → |z| < δ / 2 → ‖BraidClosure.mkR3 x y z‖ < δ := by
    intro x y z δ hδ hx hy hz
    have hsq : ‖BraidClosure.mkR3 x y z‖ ^ 2 =
        ∑ i : Fin 3, ‖(BraidClosure.mkR3 x y z).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 _ (BraidClosure.mkR3 x y z)
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖(BraidClosure.mkR3 x y z).ofLp 0‖ ^ 2 = |x| ^ 2 := by
      simp [BraidClosure.mkR3, Real.norm_eq_abs]
    have h1 : ‖(BraidClosure.mkR3 x y z).ofLp 1‖ ^ 2 = |y| ^ 2 := by
      simp [BraidClosure.mkR3, Real.norm_eq_abs]
    have h2 : ‖(BraidClosure.mkR3 x y z).ofLp 2‖ ^ 2 = |z| ^ 2 := by
      simp [BraidClosure.mkR3, Real.norm_eq_abs]
    rw [h0, h1, h2] at hsq
    have sx : |x| ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_nonneg x]
    have sy : |y| ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_nonneg y]
    have sz : |z| ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_nonneg z]
    nlinarith [norm_nonneg (BraidClosure.mkR3 x y z)]

  have unified_collar_halfball : ∀ (X_dom : Set R3) (b_col : R3 → R3)
      (all_planes_Φ : List (R3 × ℝ)) (cells_col : List PolyCell3)
      (B_col : Fin cells_col.length → (R3 →ᵃ[ℝ] R3))
      (σ s_dir r_star c d : ℝ),
      (σ = 1 ∨ σ = -1) →
      (s_dir = 1 ∨ s_dir = -1) →
      IsPolyCellPartition X_dom cells_col →
      (∀ H ∈ cells_col, ∀ p ∈ H, p.1 ≠ 0) →
      (∀ k : Fin cells_col.length,
        0 < σ * LinearMap.det (B_col k).linear ∧
        Set.EqOn b_col (B_col k) (polyCellSet cells_col[k])) →
      (∀ u ∈ Metric.ball (BraidClosure.mkR3 (2 + r_star) c d) (1 / 16),
        0 ≤ s_dir * (u 0 - (2 + r_star)) → u ∈ X_dom) →
      (∀ u ∈ Metric.ball (BraidClosure.mkR3 (2 + r_star) c d) (1 / 16),
        0 < s_dir * (u 0 - (2 + r_star)) → b_col u ∉ V_out \ O_sub) →
      (∀ u ∈ Metric.ball (BraidClosure.mkR3 (2 + r_star) c d) (1 / 16),
        u 0 = 2 + r_star → Φ_PA (b_col u) = u) →
      (∀ p ∈ cells_col.flatten, (p.1 1 ≠ 0 ∨ p.1 2 ≠ 0) →
        inner ℝ p.1 (BraidClosure.mkR3 (2 + r_star) c d) ≠ p.2) →
      (∀ k : Fin cells_col.length, ∀ p ∈ all_planes_Φ,
        (inner ℝ p.1 ((B_col k).linear e₁) ≠ 0 ∨
         inner ℝ p.1 ((B_col k).linear e₂) ≠ 0) →
        inner ℝ p.1 (B_col k (BraidClosure.mkR3 (2 + r_star) c d)) ≠ p.2) →
      let u_star := BraidClosure.mkR3 (2 + r_star) c d
      let y_star := b_col u_star
      ∃ (ν : R3) (ε_col : ℝ),
        ‖ν‖ = 1 ∧ 0 < ε_col ∧
        Disjoint (V_out \ O_sub)
          {y : R3 | y ∈ Metric.ball y_star ε_col ∧ inner ℝ ν y_star < inner ℝ ν y} ∧
        (∀ p ∈ all_planes_Φ, inner ℝ p.1 y_star = p.2 → crossR3 p.1 ν = 0) ∧
        ∀ (A : R3 →ᵃ[ℝ] R3) (r : ℝ), 0 < r →
          Set.EqOn Φ_PA A {y : R3 | y ∈ Metric.ball y_star r ∧ inner ℝ ν y = inner ℝ ν y_star} →
          0 < (s_dir * σ) * inner ℝ ν (affFiberDir A) := by
    intro X_dom b_col all_planes_Φ cells_col B_col σ s_dir r_star c d
      hσ hs_dir hPart_col hCol_nez hB_col hDom_ge hExt_gt hInv_bdry hAvoid_dom hAvoid_pull
      u_star y_star
    have hs_abs : |s_dir| = 1 := by rcases hs_dir with rfl | rfl <;> norm_num
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hs_sq : s_dir * s_dir = 1 := by rcases hs_dir with rfl | rfl <;> norm_num
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let all_col_planes := cells_col.flatten
    have hall_col_nez : ∀ p ∈ all_col_planes, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_flatten.mp hp with ⟨H, hH, hpH⟩
      exact hCol_nez H hH p hpH
    have hpar_e0 : ∀ p ∈ all_col_planes, inner ℝ p.1 u_star = p.2 → crossR3 p.1 e₀ = 0 := by
      intro p hp hp_eq
      have h12 : p.1 1 = 0 ∧ p.1 2 = 0 := by
        by_contra hnot; push_neg at hnot
        have hor : p.1 1 ≠ 0 ∨ p.1 2 ≠ 0 := by
          by_cases h1 : p.1 1 = 0
          · exact Or.inr (hnot h1)
          · exact Or.inl h1
        exact hAvoid_dom p hp hor hp_eq
      ext i; fin_cases i <;> simp [e₀, crossR3, BraidClosure.mkR3, h12.1, h12.2]
    obtain ⟨ε_u, hε_u, hHB_u⟩ := hHalfBall all_col_planes u_star e₀ hall_col_nez he₀_norm hpar_e0
    let δ : ℝ := min ε_u (1 / 16)
    have hδ_pos : 0 < δ := lt_min hε_u (by norm_num)
    have hδ_le_εu : δ ≤ ε_u := min_le_left _ _
    have hδ_le_16 : δ ≤ 1 / 16 := min_le_right _ _
    let u_test : R3 := u_star + (s_dir * (δ / 2)) • e₀
    have hu_test_ball16 : u_test ∈ Metric.ball u_star (1 / 16) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
          Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos (by positivity)]
      linarith
    have hu_test_ball_εu : u_test ∈ Metric.ball u_star ε_u := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
          Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos (by positivity)]
      linarith
    have hu_test_sdir : s_dir * (u_test 0 - (2 + r_star)) = δ / 2 := by
      have h0 : u_test 0 = (2 + r_star) + s_dir * (δ / 2) := by
        dsimp [u_test, u_star, e₀, BraidClosure.mkR3]; simp
      rw [h0]
      linear_combination (δ / 2) * hs_sq
    have hu_test_X : u_test ∈ X_dom :=
      hDom_ge u_test hu_test_ball16 (by rw [hu_test_sdir]; positivity)
    rw [hPart_col.2.2] at hu_test_X
    rcases hu_test_X with ⟨H_col, hH_col_mem, hu_test_H⟩
    obtain ⟨k_col, hk_col_lt, rfl⟩ := List.mem_iff_getElem.mp hH_col_mem
    let idx_col : Fin cells_col.length := ⟨k_col, hk_col_lt⟩
    have hH_sub_all : ∀ p ∈ cells_col[idx_col], p ∈ all_col_planes :=
      fun p hp => List.mem_flatten.mpr ⟨cells_col[idx_col], List.getElem_mem _, hp⟩
    have hHB_idx := hHB_u (cells_col[idx_col]) hH_sub_all (hPart_col.1 _ (List.getElem_mem _))
    have hHalf_in_cell : ∀ u ∈ Metric.ball u_star δ,
        0 ≤ s_dir * (u 0 - (2 + r_star)) → u ∈ polyCellSet (cells_col[idx_col]) := by
      have hu_star_in : u_star ∈ polyCellSet (cells_col[idx_col]) := by
        by_contra hnot
        exact Set.disjoint_left.mp (hHB_idx.1 hnot) hu_test_H hu_test_ball_εu
      intro u hu_ballδ hu_ge
      have hu_ball_εu : u ∈ Metric.ball u_star ε_u := Metric.ball_subset_ball hδ_le_εu hu_ballδ
      by_cases hint : u_star ∈ interior (polyCellSet (cells_col[idx_col]))
      · exact interior_subset (hHB_idx.2.1 hint hu_ball_εu)
      · have hCases := hHB_idx.2.2 ⟨hu_star_in, hint⟩
        have he0_inner : ∀ w : R3, inner ℝ e₀ w = w 0 := by
          intro w; rw [inner_eq_coords]; simp [e₀, BraidClosure.mkR3]
        have hu_star_0 : u_star 0 = 2 + r_star := rfl
        rcases hCases with ⟨hEqB, _⟩ | ⟨hEqB, _⟩
        · have htest_le : inner ℝ e₀ u_test ≤ inner ℝ e₀ u_star := by
            have : u_test ∈ polyCellSet (cells_col[idx_col]) ∩ Metric.ball u_star ε_u :=
              ⟨hu_test_H, hu_test_ball_εu⟩
            rw [hEqB] at this; exact this.2
          rw [he0_inner, he0_inner, hu_star_0] at htest_le
          have hs_neg : s_dir = -1 := by
            rcases hs_dir with h1 | hm1
            · exfalso; rw [h1] at hu_test_sdir; linarith
            · exact hm1
          rw [hs_neg] at hu_ge
          have : u ∈ polyCellSet (cells_col[idx_col]) ∩ Metric.ball u_star ε_u := by
            rw [hEqB]; refine ⟨hu_ball_εu, ?_⟩
            rw [he0_inner, he0_inner, hu_star_0]; linarith
          exact this.1
        · have htest_ge : inner ℝ e₀ u_star ≤ inner ℝ e₀ u_test := by
            have : u_test ∈ polyCellSet (cells_col[idx_col]) ∩ Metric.ball u_star ε_u :=
              ⟨hu_test_H, hu_test_ball_εu⟩
            rw [hEqB] at this; exact this.2
          rw [he0_inner, he0_inner, hu_star_0] at htest_ge
          have hs_pos : s_dir = 1 := by
            rcases hs_dir with h1 | hm1
            · exact h1
            · exfalso; rw [hm1] at hu_test_sdir; linarith
          rw [hs_pos] at hu_ge
          have : u ∈ polyCellSet (cells_col[idx_col]) ∩ Metric.ball u_star ε_u := by
            rw [hEqB]; refine ⟨hu_ball_εu, ?_⟩
            rw [he0_inner, he0_inner, hu_star_0]; linarith
          exact this.1
    let B := B_col idx_col
    let L := B.linear
    obtain ⟨hDet_pos, hEqOn_B⟩ := hB_col idx_col
    have hy_star_eq : y_star = B u_star :=
      hEqOn_B (hHalf_in_cell u_star (Metric.mem_ball_self hδ_pos) (by simp [u_star, BraidClosure.mkR3]))
    let Δ : ℝ := det3Vec (L e₀) (L e₁) (L e₂)
    have hDet_eq : LinearMap.det L = Δ := det_eq_det3Vec L
    rw [hDet_eq] at hDet_pos
    have hΔ_ne : Δ ≠ 0 := by intro h0; rw [h0, mul_zero] at hDet_pos; exact lt_irrefl 0 hDet_pos
    have hΔ_abs_pos : 0 < |Δ| := abs_pos.mpr hΔ_ne
    let η : R3 := crossR3 (L e₁) (L e₂)
    have hΔ_inner : Δ = inner ℝ (L e₀) η := by
      rw [inner_eq_coords]; simp [Δ, η, det3Vec, crossR3, BraidClosure.mkR3]; ring
    have hη_ne : η ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hΔ_inner; exact hΔ_ne hΔ_inner
    have hη_norm : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
    let ν : R3 := ((s_dir * σ) / ‖η‖) • η
    have hν_norm : ‖ν‖ = 1 := by
      dsimp [ν]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hs_abs, hσ_abs, mul_one,
          abs_of_pos hη_norm, one_div_mul_cancel hη_norm.ne']
    have hν_e1 : inner ℝ ν (L e₁) = 0 := by
      dsimp [ν]; rw [inner_smul_left]
      have : inner ℝ η (L e₁) = 0 := by rw [inner_eq_coords]; simp [η, crossR3, BraidClosure.mkR3]; ring
      simp [this]
    have hν_e2 : inner ℝ ν (L e₂) = 0 := by
      dsimp [ν]; rw [inner_smul_left]
      have : inner ℝ η (L e₂) = 0 := by rw [inner_eq_coords]; simp [η, crossR3, BraidClosure.mkR3]; ring
      simp [this]
    have hν_e0 : inner ℝ ν (L e₀) = ((s_dir * σ) * Δ) / ‖η‖ := by
      dsimp [ν]; rw [inner_smul_left, real_inner_comm (L e₀) η, ← hΔ_inner]
      simp [Real.ringHom_apply, div_mul_eq_mul_div]
    have hs_ν_e0_pos : 0 < s_dir * inner ℝ ν (L e₀) := by
      rw [hν_e0]
      have hnum : s_dir * (((s_dir * σ) * Δ) / ‖η‖) = (σ * Δ) / ‖η‖ := by
        calc s_dir * (((s_dir * σ) * Δ) / ‖η‖)
            = ((s_dir * s_dir) * (σ * Δ)) / ‖η‖ := by ring
          _ = (σ * Δ) / ‖η‖ := by rw [hs_sq, one_mul]
      rw [hnum]; exact div_pos hDet_pos hη_norm
    let c₀ : R3 := crossR3 (L e₁) (L e₂)
    let c₁ : R3 := crossR3 (L e₂) (L e₀)
    let c₂ : R3 := crossR3 (L e₀) (L e₁)
    let M_cr : ℝ := 1 + ‖c₀‖ + ‖c₁‖ + ‖c₂‖
    have hM_cr_pos : 0 < M_cr := by
      dsimp [M_cr]; linarith [norm_nonneg c₀, norm_nonneg c₁, norm_nonneg c₂]
    let ε_col : ℝ := (δ * |Δ|) / (2 * M_cr)
    have hε_col_pos : 0 < ε_col := div_pos (mul_pos hδ_pos hΔ_abs_pos) (by positivity)
    refine ⟨ν, ε_col, hν_norm, hε_col_pos, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro y hyW ⟨hy_ball, hν_gt⟩
      let z : R3 := y - y_star
      have hz_norm : ‖z‖ < ε_col := by simpa [z, Metric.mem_ball, dist_eq_norm] using hy_ball
      let w_inv : R3 :=
        BraidClosure.mkR3 (inner ℝ c₀ z / Δ) (inner ℝ c₁ z / Δ) (inner ℝ c₂ z / Δ)
      have hw_inv_norm : ‖w_inv‖ < δ := by
        have hcoord : ∀ ci : R3, ‖ci‖ ≤ M_cr → |inner ℝ ci z / Δ| < δ / 2 := by
          intro ci hci
          rw [abs_div]
          have hcs : |inner ℝ ci z| ≤ ‖ci‖ * ‖z‖ := abs_real_inner_le_norm ci z
          have hlt1 : ‖ci‖ * ‖z‖ ≤ M_cr * ‖z‖ := mul_le_mul_of_nonneg_right hci (norm_nonneg z)
          have hlt2 : M_cr * ‖z‖ < M_cr * ε_col := mul_lt_mul_of_pos_left hz_norm hM_cr_pos
          have heq : (M_cr * ε_col) / |Δ| = δ / 2 := by
            dsimp [ε_col]; field_simp [hM_cr_pos.ne', hΔ_abs_pos.ne']
          exact (div_lt_iff₀ hΔ_abs_pos).mpr (by
            calc |inner ℝ ci z| < M_cr * ε_col := lt_of_le_of_lt (le_trans hcs hlt1) hlt2
              _ = (δ / 2) * |Δ| := by rw [← heq, div_mul_cancel₀ _ hΔ_abs_pos.ne'])
        exact norm_mkR3_lt_of_coords hδ_pos
          (hcoord c₀ (by dsimp [M_cr]; linarith [norm_nonneg c₁, norm_nonneg c₂]))
          (hcoord c₁ (by dsimp [M_cr]; linarith [norm_nonneg c₀, norm_nonneg c₂]))
          (hcoord c₂ (by dsimp [M_cr]; linarith [norm_nonneg c₀, norm_nonneg c₁]))
      let u : R3 := u_star + w_inv
      have hu_ballδ : u ∈ Metric.ball u_star δ := by
        simpa [u, Metric.mem_ball, dist_eq_norm] using hw_inv_norm
      have hLw : L w_inv = z := by
        have hw_dec : w_inv =
            (inner ℝ c₀ z / Δ) • e₀ + (inner ℝ c₁ z / Δ) • e₁ + (inner ℝ c₂ z / Δ) • e₂ := by
          ext i; fin_cases i <;> simp [w_inv, e₀, e₁, e₂, BraidClosure.mkR3]
        rw [hw_dec, map_add, map_add, map_smul, map_smul, map_smul]
        have hcr := id_cramer (L e₀) (L e₁) (L e₂) z
        change (inner ℝ c₀ z) • L e₀ + (inner ℝ c₁ z) • L e₁ + (inner ℝ c₂ z) • L e₂ = Δ • z at hcr
        calc (inner ℝ c₀ z / Δ) • L e₀ + (inner ℝ c₁ z / Δ) • L e₁ + (inner ℝ c₂ z / Δ) • L e₂
            = Δ⁻¹ • ((inner ℝ c₀ z) • L e₀ + (inner ℝ c₁ z) • L e₁ + (inner ℝ c₂ z) • L e₂) := by
              simp only [smul_add, smul_smul, div_eq_inv_mul]
          _ = Δ⁻¹ • (Δ • z) := by rw [hcr]
          _ = z := by rw [smul_smul, inv_mul_cancel₀ hΔ_ne, one_smul]
      have hBu : B u = y := by
        rw [aff_apply_eq B u, show u = u_star + w_inv from rfl, map_add, add_right_comm,
            ← aff_apply_eq B u_star, ← hy_star_eq, hLw]
        dsimp [z]; abel
      have hν_diff : inner ℝ ν z = (u 0 - (2 + r_star)) * inner ℝ ν (L e₀) := by
        have hw0 : w_inv 0 = u 0 - (2 + r_star) := by
          dsimp [u, u_star]; simp [BraidClosure.mkR3]
        have hw_dec : w_inv = (w_inv 0) • e₀ + (w_inv 1) • e₁ + (w_inv 2) • e₂ := by
          ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
        rw [← hLw, hw_dec, map_add, map_add, map_smul, map_smul, map_smul,
            inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hν_e1, hν_e2, hw0]
        ring
      have hz_pos : 0 < inner ℝ ν z := by dsimp [z]; rw [inner_sub_right]; linarith
      have hu_sdir_pos : 0 < s_dir * (u 0 - (2 + r_star)) := by
        have hprod : (s_dir * (u 0 - (2 + r_star))) * (s_dir * inner ℝ ν (L e₀)) = inner ℝ ν z := by
          rw [hν_diff]
          calc (s_dir * (u 0 - (2 + r_star))) * (s_dir * inner ℝ ν (L e₀))
              = (s_dir * s_dir) * ((u 0 - (2 + r_star)) * inner ℝ ν (L e₀)) := by ring
            _ = (u 0 - (2 + r_star)) * inner ℝ ν (L e₀) := by rw [hs_sq, one_mul]
        nlinarith
      have hu_in_cell : u ∈ polyCellSet (cells_col[idx_col]) :=
        hHalf_in_cell u hu_ballδ hu_sdir_pos.le
      have hb_eq : b_col u = y := (hEqOn_B hu_in_cell).trans hBu
      exact hExt_gt u (Metric.ball_subset_ball hδ_le_16 hu_ballδ) hu_sdir_pos (hb_eq.symm ▸ hyW)
    · intro p hp hp_eq
      rw [hy_star_eq] at hp_eq
      have h12 : inner ℝ p.1 (L e₁) = 0 ∧ inner ℝ p.1 (L e₂) = 0 := by
        by_contra hnot; push_neg at hnot
        have hor : inner ℝ p.1 (L e₁) ≠ 0 ∨ inner ℝ p.1 (L e₂) ≠ 0 := by
          by_cases h1 : inner ℝ p.1 (L e₁) = 0
          · exact Or.inr (hnot h1)
          · exact Or.inl h1
        exact hAvoid_pull idx_col p hp hor hp_eq
      have horth := id_orth_line (L e₁) (L e₂) p.1
      dsimp only at horth
      change (inner ℝ η η) • p.1 - (inner ℝ η p.1) • η =
        crossR3 η ((inner ℝ (L e₂) p.1) • L e₁ - (inner ℝ (L e₁) p.1) • L e₂) at horth
      rw [real_inner_comm p.1 (L e₂), real_inner_comm p.1 (L e₁), h12.1, h12.2,
          zero_smul, zero_smul, sub_zero,
          show crossR3 η 0 = 0 by ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]] at horth
      have hηη_pos : 0 < inner ℝ η η := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hη_norm
      have hp_col : p.1 = (inner ℝ η p.1 / inner ℝ η η) • η := by
        have h1 : (inner ℝ η η) • p.1 = (inner ℝ η p.1) • η := sub_eq_zero.mp horth
        calc p.1 = (inner ℝ η η)⁻¹ • ((inner ℝ η η) • p.1) := by
              rw [smul_smul, inv_mul_cancel₀ hηη_pos.ne', one_smul]
          _ = (inner ℝ η η)⁻¹ • ((inner ℝ η p.1) • η) := by rw [h1]
          _ = (inner ℝ η p.1 / inner ℝ η η) • η := by rw [smul_smul]; ring_nf
      rw [hp_col]; dsimp [ν]
      ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    · intro A r hr hEqA
      let M_L : ℝ := 1 + ‖L e₁‖ + ‖L e₂‖
      have hM_L_pos : 0 < M_L := by dsimp [M_L]; linarith [norm_nonneg (L e₁), norm_nonneg (L e₂)]
      let τ : ℝ := min (δ / 2) (r / (2 * M_L))
      have hτ_pos : 0 < τ := lt_min (by positivity) (div_pos hr (by positivity))
      have hτ_lt_δ : τ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ_le_r : τ ≤ r / (2 * M_L) := min_le_right _ _
      have hy0_eq : A y_star = u_star := by
        have h0_mem : y_star ∈ {y : R3 | y ∈ Metric.ball y_star r ∧ inner ℝ ν y = inner ℝ ν y_star} :=
          ⟨Metric.mem_ball_self hr, rfl⟩
        rw [← hEqA h0_mem]
        exact hInv_bdry u_star (Metric.mem_ball_self (by norm_num)) rfl
      have hTang : ∀ (ej : R3), ‖ej‖ = 1 → ej 0 = 0 → ‖L ej‖ < M_L →
          inner ℝ ν (L ej) = 0 → A.linear (L ej) = ej := by
        intro ej hej_norm hej0 hLej_lt hν_ej
        let uj : R3 := u_star + τ • ej
        have huj_ballδ : uj ∈ Metric.ball u_star δ := by
          rw [Metric.mem_ball, dist_eq_norm]; dsimp [uj]
          rw [add_sub_cancel_left, norm_smul, hej_norm, mul_one, Real.norm_eq_abs, abs_of_pos hτ_pos]
          exact hτ_lt_δ
        have huj_0 : uj 0 = 2 + r_star := by dsimp [uj, u_star]; simp [BraidClosure.mkR3, hej0]
        have huj_cell : uj ∈ polyCellSet (cells_col[idx_col]) :=
          hHalf_in_cell uj huj_ballδ (by rw [huj_0]; simp)
        have hb_uj : b_col uj = y_star + τ • L ej := by
          rw [hEqOn_B huj_cell, aff_apply_eq B uj]; dsimp [uj]
          rw [map_add, map_smul, add_right_comm, ← aff_apply_eq B u_star, ← hy_star_eq]
        have hyj_mem : y_star + τ • L ej ∈
            {y : R3 | y ∈ Metric.ball y_star r ∧ inner ℝ ν y = inner ℝ ν y_star} := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos hτ_pos]
            have h1 : τ * ‖L ej‖ ≤ τ * M_L := mul_le_mul_of_nonneg_left hLej_lt.le hτ_pos.le
            have h2 : τ * M_L ≤ (r / (2 * M_L)) * M_L :=
              mul_le_mul_of_nonneg_right hτ_le_r hM_L_pos.le
            have h3 : (r / (2 * M_L)) * M_L = r / 2 := by field_simp [hM_L_pos.ne']
            linarith
          · rw [inner_add_right, inner_smul_right, hν_ej, mul_zero, add_zero]
        have hA_uj : A (y_star + τ • L ej) = uj := by
          rw [← hEqA hyj_mem, ← hb_uj]
          exact hInv_bdry uj (Metric.ball_subset_ball hδ_le_16 huj_ballδ) huj_0
        have hsub : τ • A.linear (L ej) = τ • ej := by
          calc τ • A.linear (L ej)
              = A (y_star + τ • L ej) - A y_star := by
                rw [aff_apply_eq A (y_star + τ • L ej), aff_apply_eq A y_star, map_add, map_smul]; abel
            _ = uj - u_star := by rw [hA_uj, hy0_eq]
            _ = τ • ej := by dsimp [uj]; abel
        calc A.linear (L ej) = τ⁻¹ • (τ • A.linear (L ej)) := by
              rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
          _ = τ⁻¹ • (τ • ej) := by rw [hsub]
          _ = ej := by rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
      have hAL_e1 : A.linear (L e₁) = e₁ :=
        hTang e₁ he₁_norm rfl (by dsimp [M_L]; linarith [norm_nonneg (L e₂)]) hν_e1
      have hAL_e2 : A.linear (L e₂) = e₂ :=
        hTang e₂ he₂_norm rfl (by dsimp [M_L]; linarith [norm_nonneg (L e₁)]) hν_e2
      have hw1_u1 : inner ℝ (affCoordGrad A 1) (L e₁) = 1 := by
        rw [← lin_coord_eq A (L e₁) 1, hAL_e1]; rfl
      have hw1_u2 : inner ℝ (affCoordGrad A 1) (L e₂) = 0 := by
        rw [← lin_coord_eq A (L e₂) 1, hAL_e2]; rfl
      have hw2_u1 : inner ℝ (affCoordGrad A 2) (L e₁) = 0 := by
        rw [← lin_coord_eq A (L e₁) 2, hAL_e1]; rfl
      have hw2_u2 : inner ℝ (affCoordGrad A 2) (L e₂) = 1 := by
        rw [← lin_coord_eq A (L e₂) 2, hAL_e2]; rfl
      have hbinet := id_binet ν (affCoordGrad A 1) (affCoordGrad A 2) (L e₀) (L e₁) (L e₂)
      change inner ℝ ν (affFiberDir A) * Δ =
        inner ℝ ν (L e₀) * (inner ℝ (affCoordGrad A 1) (L e₁) * inner ℝ (affCoordGrad A 2) (L e₂) -
                            inner ℝ (affCoordGrad A 1) (L e₂) * inner ℝ (affCoordGrad A 2) (L e₁)) -
        inner ℝ ν (L e₁) * (inner ℝ (affCoordGrad A 1) (L e₀) * inner ℝ (affCoordGrad A 2) (L e₂) -
                            inner ℝ (affCoordGrad A 1) (L e₂) * inner ℝ (affCoordGrad A 2) (L e₀)) +
        inner ℝ ν (L e₂) * (inner ℝ (affCoordGrad A 1) (L e₀) * inner ℝ (affCoordGrad A 2) (L e₁) -
                            inner ℝ (affCoordGrad A 1) (L e₁) * inner ℝ (affCoordGrad A 2) (L e₀)) at hbinet
      rw [hw1_u1, hw1_u2, hw2_u1, hw2_u2, hν_e1, hν_e2] at hbinet
      have hprod_eq : inner ℝ ν (affFiberDir A) * Δ = ((s_dir * σ) / ‖η‖) * Δ := by
        calc inner ℝ ν (affFiberDir A) * Δ = inner ℝ ν (L e₀) := by linarith
          _ = ((s_dir * σ) * Δ) / ‖η‖ := hν_e0
          _ = ((s_dir * σ) / ‖η‖) * Δ := by ring
      have hval : inner ℝ ν (affFiberDir A) = (s_dir * σ) / ‖η‖ :=
        mul_right_cancel₀ hΔ_ne hprod_eq
      rw [hval]
      have h1 : (s_dir * σ) * ((s_dir * σ) / ‖η‖) = 1 / ‖η‖ := by
        calc (s_dir * σ) * ((s_dir * σ) / ‖η‖)
            = ((s_dir * s_dir) * (σ * σ)) / ‖η‖ := by ring
          _ = 1 / ‖η‖ := by rw [hs_sq, hσ_sq, mul_one]
      rw [h1]
      exact div_pos zero_lt_one hη_norm

  
  let W : Set R3 := V_out \ O_sub
  obtain ⟨cells_raw_Φ, hPart_raw_Φ, hAff_raw_Φ⟩ := hPA_Φ.2
  obtain ⟨hPart_Φ, hnez_Φ, hIdx_Φ⟩ := cleanPartition hPart_raw_Φ
  let cells_Φ : List PolyCell3 := cells_raw_Φ.map cleanCell
  have hAff_ex_Φ : ∀ i : Fin cells_Φ.length,
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_PA A (polyCellSet cells_Φ[i]) := by
    intro i
    have hi_raw : i.val < cells_raw_Φ.length := by simpa [cells_Φ] using i.isLt
    obtain ⟨A, hA⟩ := hAff_raw_Φ (cells_raw_Φ[i.val]'hi_raw) (List.getElem_mem _)
    refine ⟨A, ?_⟩
    change Set.EqOn Φ_PA A (polyCellSet ((cells_raw_Φ.map cleanCell)[i.val]'i.isLt))
    rw [hIdx_Φ ⟨i.val, hi_raw⟩]
    exact hA
  let A_cell : Fin cells_Φ.length → (R3 →ᵃ[ℝ] R3) := fun i => (hAff_ex_Φ i).choose
  have hAff_Φ : ∀ i : Fin cells_Φ.length, Set.EqOn Φ_PA (A_cell i) (polyCellSet cells_Φ[i]) :=
    fun i => (hAff_ex_Φ i).choose_spec

  obtain ⟨cells_raw_out, hPart_raw_out, hAff_raw_out⟩ := hOri_out.2
  obtain ⟨hPart_out, hnez_out, hIdx_out⟩ := cleanPartition hPart_raw_out
  let cells_out : List PolyCell3 := cells_raw_out.map cleanCell
  have hAff_ex_out : ∀ k : Fin cells_out.length,
      ∃ B : R3 →ᵃ[ℝ] R3, 0 < σ_out * LinearMap.det B.linear ∧
        Set.EqOn b_out B (polyCellSet cells_out[k]) := by
    intro k
    have hk_raw : k.val < cells_raw_out.length := by simpa [cells_out] using k.isLt
    obtain ⟨B, hDet, hEq⟩ := hAff_raw_out (cells_raw_out[k.val]'hk_raw) (List.getElem_mem _)
    refine ⟨B, hDet, ?_⟩
    change Set.EqOn b_out B (polyCellSet ((cells_raw_out.map cleanCell)[k.val]'k.isLt))
    rw [hIdx_out ⟨k.val, hk_raw⟩]
    exact hEq
  let B_out : Fin cells_out.length → (R3 →ᵃ[ℝ] R3) := fun k => (hAff_ex_out k).choose
  have hB_out : ∀ k : Fin cells_out.length,
      0 < σ_out * LinearMap.det (B_out k).linear ∧
      Set.EqOn b_out (B_out k) (polyCellSet cells_out[k]) :=
    fun k => (hAff_ex_out k).choose_spec

  obtain ⟨cells_raw_in, hPart_raw_in, hAff_raw_in⟩ := hOri_in.2
  obtain ⟨hPart_in, hnez_in, hIdx_in⟩ := cleanPartition hPart_raw_in
  let cells_in : List PolyCell3 := cells_raw_in.map cleanCell
  have hAff_ex_in : ∀ k : Fin cells_in.length,
      ∃ B : R3 →ᵃ[ℝ] R3, 0 < σ_in * LinearMap.det B.linear ∧
        Set.EqOn b_in B (polyCellSet cells_in[k]) := by
    intro k
    have hk_raw : k.val < cells_raw_in.length := by simpa [cells_in] using k.isLt
    obtain ⟨B, hDet, hEq⟩ := hAff_raw_in (cells_raw_in[k.val]'hk_raw) (List.getElem_mem _)
    refine ⟨B, hDet, ?_⟩
    change Set.EqOn b_in B (polyCellSet ((cells_raw_in.map cleanCell)[k.val]'k.isLt))
    rw [hIdx_in ⟨k.val, hk_raw⟩]
    exact hEq
  let B_in : Fin cells_in.length → (R3 →ᵃ[ℝ] R3) := fun k => (hAff_ex_in k).choose
  have hB_in : ∀ k : Fin cells_in.length,
      0 < σ_in * LinearMap.det (B_in k).linear ∧
      Set.EqOn b_in (B_in k) (polyCellSet cells_in[k]) :=
    fun k => (hAff_ex_in k).choose_spec

  have hCollarLines : ∀ (cells_col : List PolyCell3)
      (B_col : Fin cells_col.length → (R3 →ᵃ[ℝ] R3)) (r_star : ℝ),
      ∃ col_lines : List (ℝ × ℝ × ℝ),
        (∀ q ∈ col_lines, q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧
        ∀ c d : ℝ, (∀ q ∈ col_lines, q.1 * c + q.2.1 * d ≠ q.2.2) →
          (∀ p ∈ cells_col.flatten, (p.1 1 ≠ 0 ∨ p.1 2 ≠ 0) →
            inner ℝ p.1 (BraidClosure.mkR3 (2 + r_star) c d) ≠ p.2) ∧
          (∀ k : Fin cells_col.length, ∀ p ∈ cells_Φ.flatten,
            (inner ℝ p.1 ((B_col k).linear e₁) ≠ 0 ∨
             inner ℝ p.1 ((B_col k).linear e₂) ≠ 0) →
            inner ℝ p.1 (B_col k (BraidClosure.mkR3 (2 + r_star) c d)) ≠ p.2) := by
    intro cells_col B_col r_star
    let domLines : List (ℝ × ℝ × ℝ) :=
      (cells_col.flatten.filter (fun p => decide (p.1 1 ≠ 0 ∨ p.1 2 ≠ 0))).map
        (fun p => (p.1 1, p.1 2, p.2 - (2 + r_star) * p.1 0))
    let u₀_base : R3 := BraidClosure.mkR3 (2 + r_star) 0 0
    let pullPair : Fin cells_col.length → (R3 × ℝ) → List (ℝ × ℝ × ℝ) := fun k p =>
      let α₁ := inner ℝ p.1 ((B_col k).linear e₁)
      let α₂ := inner ℝ p.1 ((B_col k).linear e₂)
      if α₁ ≠ 0 ∨ α₂ ≠ 0 then [(α₁, α₂, p.2 - inner ℝ p.1 (B_col k u₀_base))] else []
    let pullLines : List (ℝ × ℝ × ℝ) :=
      (List.finRange cells_col.length).flatMap (fun k =>
        cells_Φ.flatten.flatMap (fun p => pullPair k p))
    refine ⟨domLines ++ pullLines, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨p, hp_f, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hp_f).2
      · rcases List.mem_flatMap.mp h2 with ⟨k, _, h2a⟩
        rcases List.mem_flatMap.mp h2a with ⟨p, _, h2b⟩
        dsimp [pullPair] at h2b
        split_ifs at h2b with hor
        · rcases List.mem_singleton.mp h2b with rfl; exact hor
        · cases h2b
    · intro c d havoid
      refine ⟨?_, ?_⟩
      · intro p hp hor hp_eq
        have hmem : (p.1 1, p.1 2, p.2 - (2 + r_star) * p.1 0) ∈ domLines ++ pullLines :=
          List.mem_append_left _ (List.mem_map.mpr
            ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hor⟩, rfl⟩)
        have hne := havoid _ hmem
        dsimp only at hne
        rw [inner_eq_coords] at hp_eq
        simp only [BraidClosure.mkR3, WithLp.ofLp_toLp] at hp_eq
        change p.1 0 * (2 + r_star) + p.1 1 * c + p.1 2 * d = p.2 at hp_eq
        exact hne (by linarith)
      · intro k p hp hor hp_eq
        have hmem_pair : (inner ℝ p.1 ((B_col k).linear e₁), inner ℝ p.1 ((B_col k).linear e₂),
            p.2 - inner ℝ p.1 (B_col k u₀_base)) ∈ pullPair k p := by
          dsimp only [pullPair]; rw [if_pos hor]; exact List.mem_singleton_self _
        have hmem : (inner ℝ p.1 ((B_col k).linear e₁), inner ℝ p.1 ((B_col k).linear e₂),
            p.2 - inner ℝ p.1 (B_col k u₀_base)) ∈ domLines ++ pullLines :=
          List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
              List.mem_flatMap.mpr ⟨p, hp, hmem_pair⟩⟩)
        have hne := havoid _ hmem
        dsimp only at hne
        have hu_split : BraidClosure.mkR3 (2 + r_star) c d = u₀_base + c • e₁ + d • e₂ := by
          ext m; fin_cases m <;> simp [u₀_base, e₁, e₂, BraidClosure.mkR3]
        have hB_split : B_col k (BraidClosure.mkR3 (2 + r_star) c d) =
            B_col k u₀_base + c • (B_col k).linear e₁ + d • (B_col k).linear e₂ := by
          rw [hu_split, aff_apply_eq (B_col k), aff_apply_eq (B_col k) u₀_base,
              map_add, map_add, map_smul, map_smul]
          abel
        rw [hB_split, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at hp_eq
        exact hne (by linarith)

  obtain ⟨int_lines, hValid_int, hAvoid_int_imp⟩ :=
    exists_int_lines (List.ofFn A_cell) cells_Φ.flatten
  obtain ⟨out_lines, hValid_out, hAvoid_out_imp⟩ :=
    hCollarLines cells_out B_out (1 / 2)
  obtain ⟨in_lines, hValid_in, hAvoid_in_imp⟩ :=
    hCollarLines cells_in B_in (1 / 4)

  have hValid_all : ∀ q ∈ int_lines ++ out_lines ++ in_lines, q.1 ≠ 0 ∨ q.2.1 ≠ 0 := by
    intro q hq
    rcases List.mem_append.mp hq with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hValid_int q h1
      · exact hValid_out q h2
    · exact hValid_in q h3

  obtain ⟨c, hc, d, hd, hAvoid_all⟩ :=
    exists_pair_avoiding_lines (int_lines ++ out_lines ++ in_lines) hValid_all

  have hGen : ∀ i : Fin cells_Φ.length, ∀ y : R3,
      A_cell i y 1 = c → A_cell i y 2 = d →
        affFiberDir (A_cell i) ≠ 0 ∧
        ∀ p ∈ cells_Φ.flatten, ∀ q ∈ cells_Φ.flatten,
          inner ℝ p.1 y = p.2 → inner ℝ q.1 y = q.2 → crossR3 p.1 q.1 = 0 := by
    intro i y hy1 hy2
    exact hAvoid_int_imp c d
      (fun q hq => hAvoid_all q (List.mem_append_left _ (List.mem_append_left _ hq)))
      (A_cell i) (List.mem_ofFn.mpr ⟨i, rfl⟩) y hy1 hy2

  obtain ⟨hAvoid_dom_out, hAvoid_pull_out⟩ :=
    hAvoid_out_imp c d (fun q hq => hAvoid_all q (List.mem_append_left _ (List.mem_append_right _ hq)))
  obtain ⟨hAvoid_dom_in, hAvoid_pull_in⟩ :=
    hAvoid_in_imp c d (fun q hq => hAvoid_all q (List.mem_append_right _ hq))

  have hall_Φ_nez : ∀ p ∈ cells_Φ.flatten, p.1 ≠ 0 := by
    intro p hp
    rcases List.mem_flatten.mp hp with ⟨H, hH, hpH⟩
    exact hnez_Φ H hH p hpH

  let u_out : R3 := BraidClosure.mkR3 (2 + 1 / 2) c d
  let v_in : R3 := BraidClosure.mkR3 (2 + 1 / 4) c d
  let y_out_star : R3 := b_out u_out
  let y_in_star : R3 := b_in v_in

  have hu_out_bdry : u_out ∈ plTorusBdry (1 / 2) := by
    obtain ⟨hdist, _⟩ := east_ball_torus_dist (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hc hd
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16))
    change plTorusDist (BraidClosure.mkR3 (2 + 1 / 2) c d) = 1 / 2
    rw [hdist]
    have h0 : (BraidClosure.mkR3 (2 + 1 / 2) c d) 0 = 2 + 1 / 2 := rfl
    rw [h0]; norm_num

  have hv_in_bdry : v_in ∈ plTorusBdry (1 / 4) := by
    obtain ⟨hdist, _⟩ := east_ball_torus_dist (le_refl (1 / 4)) hc hd
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16))
    change plTorusDist (BraidClosure.mkR3 (2 + 1 / 4) c d) = 1 / 4
    rw [hdist]
    have h0 : (BraidClosure.mkR3 (2 + 1 / 4) c d) 0 = 2 + 1 / 4 := rfl
    rw [h0]; norm_num

  have hy_out_fr : y_out_star ∈ W \ interior W := by
    dsimp only [W]; rw [hFr_W]; left; rw [hBdry_out]
    exact Set.mem_image_of_mem _ hu_out_bdry

  have hy_out_fib : Φ_PA y_out_star 1 = c ∧ Φ_PA y_out_star 2 = d ∧ 2 < Φ_PA y_out_star 0 := by
    have hinv : Φ_PA y_out_star = u_out := hInv_out_Φ u_out hu_out_bdry
    rw [hinv]
    have h0 : u_out 0 = 2 + 1 / 2 := rfl
    have h1 : u_out 1 = c := rfl
    have h2 : u_out 2 = d := rfl
    exact ⟨h1, h2, by linarith⟩

  have hy_in_fr : y_in_star ∈ W \ interior W := by
    dsimp only [W]; rw [hFr_W]; right; rw [hBdry_in]
    exact Set.mem_image_of_mem _ hv_in_bdry

  have hy_in_fib : Φ_PA y_in_star 1 = c ∧ Φ_PA y_in_star 2 = d ∧ 2 < Φ_PA y_in_star 0 := by
    have hinv : Φ_PA y_in_star = v_in := hInv_in_Φ v_in hv_in_bdry
    rw [hinv]
    have h0 : v_in 0 = 2 + 1 / 4 := rfl
    have h1 : v_in 1 = c := rfl
    have h2 : v_in 2 = d := rfl
    exact ⟨h1, h2, by linarith⟩

  have hFr_only : ∀ y ∈ W \ interior W,
      Φ_PA y 1 = c → Φ_PA y 2 = d → 2 < Φ_PA y 0 → y = y_out_star ∨ y = y_in_star := by
    intro y hy_fr hy1 hy2 hy0
    have hc_abs : |c| < 1 / 16 := abs_lt.mpr ⟨by linarith [hc.1], hc.2⟩
    have hd_abs : |d| < 1 / 16 := abs_lt.mpr ⟨by linarith [hd.1], hd.2⟩
    dsimp only [W] at hy_fr
    rw [hFr_W] at hy_fr
    rcases hy_fr with hy_out_set | hy_in_set
    · left
      rw [hBdry_out] at hy_out_set
      rcases hy_out_set with ⟨u, hu_bdry, rfl⟩
      have hinv := hInv_out_Φ u hu_bdry
      rw [hinv] at hy1 hy2 hy0
      have hdist : plTorusDist u = 1 / 2 := hu_bdry
      dsimp [plTorusDist] at hdist
      rw [hy1, hy2, abs_of_pos (by linarith : 0 < u 0),
          max_eq_left (by linarith : |c| ≤ u 0),
          abs_of_pos (by linarith : 0 < u 0 - 2)] at hdist
      have hu0_eq : u 0 - 2 = 1 / 2 := by
        rcases max_choice (u 0 - 2) (|d|) with h1 | h2
        · linarith
        · linarith
      have hu_eq : u = u_out := by
        ext m; fin_cases m
        · change u 0 = 2 + 1 / 2; linarith
        · exact hy1
        · exact hy2
      dsimp [y_out_star]; rw [hu_eq]
    · right
      rw [hBdry_in] at hy_in_set
      rcases hy_in_set with ⟨v, hv_bdry, rfl⟩
      have hinv := hInv_in_Φ v hv_bdry
      rw [hinv] at hy1 hy2 hy0
      have hdist : plTorusDist v = 1 / 4 := hv_bdry
      dsimp [plTorusDist] at hdist
      rw [hy1, hy2, abs_of_pos (by linarith : 0 < v 0),
          max_eq_left (by linarith : |c| ≤ v 0),
          abs_of_pos (by linarith : 0 < v 0 - 2)] at hdist
      have hv0_eq : v 0 - 2 = 1 / 4 := by
        rcases max_choice (v 0 - 2) (|d|) with h1 | h2
        · linarith
        · linarith
      have hv_eq : v = v_in := by
        ext m; fin_cases m
        · change v 0 = 2 + 1 / 4; linarith
        · exact hy1
        · exact hy2
      dsimp [y_in_star]; rw [hv_eq]

  obtain ⟨ν_out, ε_out, hCol_out⟩ :=
    unified_collar_halfball (plTorusShell (1 / 2) (3 / 4)) b_out cells_Φ.flatten
      cells_out B_out σ_out 1 (1 / 2) c d
      hσ_out (Or.inl rfl) hPart_out hnez_out hB_out
      (fun u hu hge => by
        obtain ⟨hdist, hc0⟩ := east_ball_torus_dist (by norm_num) hc hd hu
        have hc0_hi := (abs_lt.mp hc0).2
        exact ⟨by rw [hdist]; linarith, by rw [hdist]; linarith⟩)
      (fun u hu hgt hyW => by
        obtain ⟨hdist, hc0⟩ := east_ball_torus_dist (by norm_num) hc hd hu
        have hc0_hi := (abs_lt.mp hc0).2
        have hu_sh : u ∈ plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2) :=
          ⟨⟨by rw [hdist]; linarith, by rw [hdist]; linarith⟩,
           by change plTorusDist u ≠ 1 / 2; rw [hdist]; linarith⟩
        exact Set.disjoint_left.mp hDisj_out hyW.1 (Set.mem_image_of_mem _ hu_sh))
      (fun u hu hu0 => by
        obtain ⟨hdist, _⟩ := east_ball_torus_dist (by norm_num) hc hd hu
        exact hInv_out_Φ u (by change plTorusDist u = 1 / 2; rw [hdist, hu0]; ring))
      hAvoid_dom_out hAvoid_pull_out
  rw [one_mul] at hCol_out

  obtain ⟨ν_in, ε_in, hCol_in⟩ :=
    unified_collar_halfball (plSolidTorus (1 / 4)) b_in cells_Φ.flatten
      cells_in B_in σ_in (-1) (1 / 4) c d
      hσ_in (Or.inr rfl) hPart_in hnez_in hB_in
      (fun v hv hge => by
        obtain ⟨hdist, _⟩ := east_ball_torus_dist (le_refl _) hc hd hv
        change plTorusDist v ≤ 1 / 4; rw [hdist]; linarith)
      (fun v hv hgt hyW => by
        obtain ⟨hdist, _⟩ := east_ball_torus_dist (le_refl _) hc hd hv
        have hv_open : v ∈ plOpenSolidTorus (1 / 4) := by
          change plTorusDist v < 1 / 4; rw [hdist]; linarith
        exact hyW.2 (hOpenTorus_in (Set.mem_image_of_mem _ hv_open)))
      (fun v hv hv0 => by
        obtain ⟨hdist, _⟩ := east_ball_torus_dist (le_refl _) hc hd hv
        exact hInv_in_Φ v (by change plTorusDist v = 1 / 4; rw [hdist, hv0]; ring))
      hAvoid_dom_in hAvoid_pull_in
  rw [neg_one_mul] at hCol_in

  let K_cell : Fin cells_Φ.length → Set R3 := fun i => polyCellSet cells_Φ[i]
  let S_cell : Fin cells_Φ.length → Set R3 := fun i =>
    {y : R3 | y ∈ K_cell i ∧ A_cell i y 1 = c ∧ A_cell i y 2 = d ∧ 2 < A_cell i y 0}
  have hK_sub_W : ∀ i : Fin cells_Φ.length, K_cell i ⊆ W := by
    intro i y hy; dsimp only [W]; rw [hPart_Φ.2.2]
    exact ⟨cells_Φ[i], List.getElem_mem _, hy⟩
  have hCell_sub_flat : ∀ i : Fin cells_Φ.length, ∀ p ∈ cells_Φ[i], p ∈ cells_Φ.flatten :=
    fun i p hp => List.mem_flatten.mpr ⟨cells_Φ[i], List.getElem_mem _, hp⟩

  have hSeg : ∀ i : Fin cells_Φ.length, (S_cell i).Nonempty →
      ∃ y_in y_out : R3,
        y_in ∈ S_cell i ∧ y_out ∈ S_cell i ∧ y_in ≠ y_out ∧
        S_cell i ∩ (K_cell i \ interior (K_cell i)) = {y_in, y_out} ∧
        (∀ (ν : R3) (ε : ℝ), ‖ν‖ = 1 → 0 < ε →
          K_cell i ∩ Metric.ball y_in ε =
            {y : R3 | y ∈ Metric.ball y_in ε ∧ inner ℝ ν y ≤ inner ℝ ν y_in} →
          inner ℝ ν (affFiberDir (A_cell i)) < 0) ∧
        (∀ (ν : R3) (ε : ℝ), ‖ν‖ = 1 → 0 < ε →
          K_cell i ∩ Metric.ball y_out ε =
            {y : R3 | y ∈ Metric.ball y_out ε ∧ inner ℝ ν y ≤ inner ℝ ν y_out} →
          0 < inner ℝ ν (affFiberDir (A_cell i))) := by
    intro i ⟨y₀, hy₀⟩
    have hComp_Ki : IsCompact (K_cell i) :=
      IsCompact.of_isClosed_subset hComp_W (polyCellSet_isClosed _) (hK_sub_W i)
    have hMaps_Ai : Set.MapsTo (A_cell i) (K_cell i) (plTorusShell (1 / 4) (1 / 2)) := by
      intro y hy
      rw [← hAff_Φ i hy]
      exact hMaps_Φ (hK_sub_W i hy)
    exact hSegStructure (cells_Φ[i]) cells_Φ.flatten (A_cell i) c d
      hall_Φ_nez (hCell_sub_flat i) hComp_Ki (hPart_Φ.1 _ (List.getElem_mem _))
      hc hd hMaps_Ai (hGen i) ⟨y₀, hy₀.1, hy₀.2.1, hy₀.2.2.1, hy₀.2.2.2⟩

  let I_hit : Finset (Fin cells_Φ.length) :=
    Finset.univ.filter (fun i => (S_cell i).Nonempty)
  have hMem_Ihit : ∀ i : Fin cells_Φ.length, i ∈ I_hit ↔ (S_cell i).Nonempty := by
    intro i; simp [I_hit]
  let yIn : Fin cells_Φ.length → R3 := fun i =>
    if h : (S_cell i).Nonempty then (hSeg i h).choose else 0
  let yOut : Fin cells_Φ.length → R3 := fun i =>
    if h : (S_cell i).Nonempty then (hSeg i h).choose_spec.choose else 0
  have hyInOut_props : ∀ {i : Fin cells_Φ.length}, i ∈ I_hit →
      yIn i ∈ S_cell i ∧ yOut i ∈ S_cell i ∧ yIn i ≠ yOut i ∧
      S_cell i ∩ (K_cell i \ interior (K_cell i)) = {yIn i, yOut i} ∧
      (∀ (ν : R3) (ε : ℝ), ‖ν‖ = 1 → 0 < ε →
        K_cell i ∩ Metric.ball (yIn i) ε =
          {y : R3 | y ∈ Metric.ball (yIn i) ε ∧ inner ℝ ν y ≤ inner ℝ ν (yIn i)} →
        inner ℝ ν (affFiberDir (A_cell i)) < 0) ∧
      (∀ (ν : R3) (ε : ℝ), ‖ν‖ = 1 → 0 < ε →
        K_cell i ∩ Metric.ball (yOut i) ε =
          {y : R3 | y ∈ Metric.ball (yOut i) ε ∧ inner ℝ ν y ≤ inner ℝ ν (yOut i)} →
        0 < inner ℝ ν (affFiberDir (A_cell i))) := by
    intro i hi
    have hne : (S_cell i).Nonempty := (hMem_Ihit i).mp hi
    dsimp only [yIn, yOut]
    rw [dif_pos hne, dif_pos hne]
    exact (hSeg i hne).choose_spec.choose_spec

  have hBdryPolarity : ∀ (y_s ν_s : R3) (ε_s τ_s : ℝ),
      y_s ∈ W \ interior W →
      (Φ_PA y_s 1 = c ∧ Φ_PA y_s 2 = d ∧ 2 < Φ_PA y_s 0) →
      (τ_s = 1 ∨ τ_s = -1) →
      ‖ν_s‖ = 1 → 0 < ε_s →
      Disjoint W {y : R3 | y ∈ Metric.ball y_s ε_s ∧ inner ℝ ν_s y_s < inner ℝ ν_s y} →
      (∀ p ∈ cells_Φ.flatten, inner ℝ p.1 y_s = p.2 → crossR3 p.1 ν_s = 0) →
      (∀ (A : R3 →ᵃ[ℝ] R3) (r : ℝ), 0 < r →
        Set.EqOn Φ_PA A {y : R3 | y ∈ Metric.ball y_s r ∧ inner ℝ ν_s y = inner ℝ ν_s y_s} →
        0 < τ_s * inner ℝ ν_s (affFiberDir A)) →
      ∃ i_s ∈ I_hit,
        (∀ k : Fin cells_Φ.length, y_s ∈ K_cell k ↔ k = i_s) ∧
        y_s = (if τ_s = 1 then yOut i_s else yIn i_s) := by
    intro y_s ν_s ε_s τ_s hy_fr hy_fib hτ_s hν_s hε_s hDisj_s hPar_s hSign_s
    obtain ⟨ε_c, hε_c, hHB_s⟩ := hHalfBall cells_Φ.flatten y_s ν_s hall_Φ_nez hν_s hPar_s
    let r : ℝ := min ε_s ε_c
    have hr_pos : 0 < r := lt_min hε_s hε_c
    have hr_le_s : r ≤ ε_s := min_le_left _ _
    have hr_le_c : r ≤ ε_c := min_le_right _ _
    have hy_W : y_s ∈ W := hy_fr.1
    dsimp only [W] at hy_W
    rw [hPart_Φ.2.2] at hy_W
    rcases hy_W with ⟨H_s, hH_s_mem, hy_Hs⟩
    obtain ⟨k_s, hk_s_lt, rfl⟩ := List.mem_iff_getElem.mp hH_s_mem
    let i_s : Fin cells_Φ.length := ⟨k_s, hk_s_lt⟩
    have hCell_at_ys : ∀ k : Fin cells_Φ.length, y_s ∈ K_cell k →
        y_s ∉ interior (K_cell k) ∧
        K_cell k ∩ Metric.ball y_s r =
          {y : R3 | y ∈ Metric.ball y_s r ∧ inner ℝ ν_s y ≤ inner ℝ ν_s y_s} ∧
        y_s - (r / 2) • ν_s ∈ interior (K_cell k) := by
      intro k hy_k
      have hnot_int : y_s ∉ interior (K_cell k) :=
        fun hint => hy_fr.2 (interior_mono (hK_sub_W k) hint)
      have hCases := (hHB_s (cells_Φ[k]) (hCell_sub_flat k)
        (hPart_Φ.1 _ (List.getElem_mem _))).2.2 ⟨hy_k, hnot_int⟩
      rcases hCases with ⟨hEqB, hIntB⟩ | ⟨hEqB, _⟩
      · refine ⟨hnot_int, ?_, ?_⟩
        · ext y; constructor
          · rintro ⟨hyK, hyBr⟩
            have hyBc : y ∈ Metric.ball y_s ε_c := Metric.ball_subset_ball hr_le_c hyBr
            have h1 : y ∈ K_cell k ∩ Metric.ball y_s ε_c := ⟨hyK, hyBc⟩
            rw [hEqB] at h1; exact ⟨hyBr, h1.2⟩
          · rintro ⟨hyBr, hle⟩
            have hyBc : y ∈ Metric.ball y_s ε_c := Metric.ball_subset_ball hr_le_c hyBr
            have h1 : y ∈ K_cell k ∩ Metric.ball y_s ε_c := by rw [hEqB]; exact ⟨hyBc, hle⟩
            exact ⟨h1.1, hyBr⟩
        · apply hIntB; refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                hν_s, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
            linarith
          · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν_s, one_pow, mul_one]
            linarith
      · exfalso
        let y_plus : R3 := y_s + (r / 2) • ν_s
        have hyp_c : y_plus ∈ Metric.ball y_s ε_c := by
          rw [Metric.mem_ball, dist_eq_norm]; dsimp [y_plus]
          rw [add_sub_cancel_left, norm_smul, hν_s, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
          linarith
        have hyp_s : y_plus ∈ Metric.ball y_s ε_s := by
          rw [Metric.mem_ball, dist_eq_norm]; dsimp [y_plus]
          rw [add_sub_cancel_left, norm_smul, hν_s, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
          linarith
        have hyp_gt : inner ℝ ν_s y_s < inner ℝ ν_s y_plus := by
          dsimp [y_plus]
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν_s, one_pow, mul_one]
          linarith
        have hyp_K : y_plus ∈ K_cell k := by
          have : y_plus ∈ K_cell k ∩ Metric.ball y_s ε_c := by rw [hEqB]; exact ⟨hyp_c, hyp_gt.le⟩
          exact this.1
        exact Set.disjoint_left.mp hDisj_s (hK_sub_W k hyp_K) ⟨hyp_s, hyp_gt⟩
    obtain ⟨hnot_int_is, hBall_is, hInt_pt_is⟩ := hCell_at_ys i_s hy_Hs
    have hy_S_is : y_s ∈ S_cell i_s := by
      have hA_eq : A_cell i_s y_s = Φ_PA y_s := (hAff_Φ i_s hy_Hs).symm
      exact ⟨hy_Hs, by rw [hA_eq]; exact hy_fib.1, by rw [hA_eq]; exact hy_fib.2.1,
             by rw [hA_eq]; exact hy_fib.2.2⟩
    have his_hit : i_s ∈ I_hit := (hMem_Ihit i_s).mpr ⟨y_s, hy_S_is⟩
    obtain ⟨_, _, _, hEnds_is, hIn_neg, hOut_pos⟩ := hyInOut_props his_hit
    have hy_end : y_s = yIn i_s ∨ y_s = yOut i_s := by
      have : y_s ∈ S_cell i_s ∩ (K_cell i_s \ interior (K_cell i_s)) := ⟨hy_S_is, hy_Hs, hnot_int_is⟩
      rw [hEnds_is] at this; exact this
    have hEqOn_disk : Set.EqOn Φ_PA (A_cell i_s)
        {y : R3 | y ∈ Metric.ball y_s r ∧ inner ℝ ν_s y = inner ℝ ν_s y_s} := by
      intro y ⟨hyBr, hyEq⟩
      apply hAff_Φ i_s
      have : y ∈ K_cell i_s ∩ Metric.ball y_s r := by rw [hBall_is]; exact ⟨hyBr, hyEq.le⟩
      exact this.1
    have hSign_is := hSign_s (A_cell i_s) r hr_pos hEqOn_disk
    refine ⟨i_s, his_hit, ?_, ?_⟩
    · intro k; constructor
      · intro hy_k
        obtain ⟨_, _, hInt_pt_k⟩ := hCell_at_ys k hy_k
        by_contra hne
        exact Set.disjoint_left.mp (hPart_Φ.2.1 k i_s hne) hInt_pt_k hInt_pt_is
      · rintro rfl; exact hy_Hs
    · rcases hτ_s with rfl | rfl
      · rw [if_pos rfl]
        rcases hy_end with heq_in | heq_out
        · exfalso; rw [heq_in] at hBall_is
          linarith [hIn_neg ν_s r hν_s hr_pos hBall_is]
        · exact heq_out
      · rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
        rcases hy_end with heq_in | heq_out
        · exact heq_in
        · exfalso; rw [heq_out] at hBall_is
          linarith [hOut_pos ν_s r hν_s hr_pos hBall_is]

  have hIntPartner : ∀ (i : Fin cells_Φ.length) (τ_s : ℝ),
      i ∈ I_hit → (τ_s = 1 ∨ τ_s = -1) →
      let y_neg := if τ_s = 1 then yIn i else yOut i
      y_neg ∈ interior W →
      ∃ j ∈ I_hit, j ≠ i ∧
        (if τ_s = 1 then yOut j else yIn j) = y_neg ∧
        (∀ k : Fin cells_Φ.length, y_neg ∈ K_cell k ↔ k = i ∨ k = j) := by
    intro i τ_s hi hτ_s y_neg hy_intW
    obtain ⟨hyIn_S, hyOut_S, _, hEnds_i, hIn_neg_i, hOut_pos_i⟩ := hyInOut_props hi
    have hy_neg_S : y_neg ∈ S_cell i := by dsimp [y_neg]; split_ifs <;> assumption
    have hy_neg_fr : y_neg ∈ K_cell i \ interior (K_cell i) := by
      have hmem : y_neg ∈ ({yIn i, yOut i} : Set R3) := by
        dsimp [y_neg]; split_ifs with h1
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [← hEnds_i] at hmem; exact hmem.2
    have hH_nez_i : ∀ p ∈ cells_Φ[i], p.1 ≠ 0 := hnez_Φ _ (List.getElem_mem _)
    have h_not_all : ¬ ∀ p ∈ cells_Φ[i], inner ℝ p.1 y_neg < p.2 := by
      intro hall; apply hy_neg_fr.2; rw [polyCellSet_interior_eq _ hH_nez_i]; exact hall
    push_neg at h_not_all
    obtain ⟨p₀, hp₀_mem, hp₀_ge⟩ := h_not_all
    have hp₀_eq : inner ℝ p₀.1 y_neg = p₀.2 := le_antisymm (hy_neg_fr.1 p₀ hp₀_mem) hp₀_ge
    have hp₀_norm : 0 < ‖p₀.1‖ := norm_pos_iff.mpr (hH_nez_i p₀ hp₀_mem)
    let ν_raw : R3 := (‖p₀.1‖⁻¹) • p₀.1
    have hν_raw_norm : ‖ν_raw‖ = 1 := by
      dsimp [ν_raw]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp₀_norm), inv_mul_cancel₀ hp₀_norm.ne']
    have hPar_raw : ∀ p ∈ cells_Φ.flatten, inner ℝ p.1 y_neg = p.2 → crossR3 p.1 ν_raw = 0 := by
      intro p hp hp_eq
      have hc0 := (hGen i y_neg hy_neg_S.2.1 hy_neg_S.2.2.1).2 p hp p₀
        (hCell_sub_flat i p₀ hp₀_mem) hp_eq hp₀_eq
      have hsmul : crossR3 p.1 ν_raw = (‖p₀.1‖⁻¹) • crossR3 p.1 p₀.1 := by
        ext m; fin_cases m <;> simp [ν_raw, crossR3, BraidClosure.mkR3] <;> ring
      rw [hsmul, hc0, smul_zero]
    obtain ⟨ε₁, hε₁, hHB_raw⟩ := hHalfBall cells_Φ.flatten y_neg ν_raw hall_Φ_nez hν_raw_norm hPar_raw
    obtain ⟨ε₂, hε₂, hBall_intW⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_intW)
    let ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁ hε₂
    have hε_le1 : ε ≤ ε₁ := min_le_left _ _
    have hε_le2 : ε ≤ ε₂ := min_le_right _ _
    have hCases_i := (hHB_raw (cells_Φ[i]) (hCell_sub_flat i)
      (hPart_Φ.1 _ (List.getElem_mem _))).2.2 hy_neg_fr
    have hOrient_i : ∃ ν₀ : R3, ‖ν₀‖ = 1 ∧
        (∀ p ∈ cells_Φ.flatten, inner ℝ p.1 y_neg = p.2 → crossR3 p.1 ν₀ = 0) ∧
        K_cell i ∩ Metric.ball y_neg ε =
          {y : R3 | y ∈ Metric.ball y_neg ε ∧ inner ℝ ν₀ y ≤ inner ℝ ν₀ y_neg} ∧
        {y : R3 | y ∈ Metric.ball y_neg ε ∧ inner ℝ ν₀ y < inner ℝ ν₀ y_neg} ⊆ interior (K_cell i) := by
      rcases hCases_i with ⟨hEqB, hIntB⟩ | ⟨hEqB, hIntB⟩
      · refine ⟨ν_raw, hν_raw_norm, hPar_raw, ?_, ?_⟩
        · ext y; constructor
          · rintro ⟨hyK, hyB⟩
            have h1 : y ∈ K_cell i ∩ Metric.ball y_neg ε₁ := ⟨hyK, Metric.ball_subset_ball hε_le1 hyB⟩
            rw [hEqB] at h1; exact ⟨hyB, h1.2⟩
          · rintro ⟨hyB, hle⟩
            have h1 : y ∈ K_cell i ∩ Metric.ball y_neg ε₁ := by
              rw [hEqB]; exact ⟨Metric.ball_subset_ball hε_le1 hyB, hle⟩
            exact ⟨h1.1, hyB⟩
        · intro y ⟨hyB, hlt⟩
          exact hIntB ⟨Metric.ball_subset_ball hε_le1 hyB, hlt⟩
      · refine ⟨-ν_raw, by rw [norm_neg]; exact hν_raw_norm, ?_, ?_, ?_⟩
        · intro p hp hp_eq
          have hc0 := hPar_raw p hp hp_eq
          have hneg : crossR3 p.1 (-ν_raw) = -crossR3 p.1 ν_raw := by
            ext m; fin_cases m <;> simp [crossR3, BraidClosure.mkR3] <;> ring
          rw [hneg, hc0, neg_zero]
        · ext y; constructor
          · rintro ⟨hyK, hyB⟩
            have h1 : y ∈ K_cell i ∩ Metric.ball y_neg ε₁ := ⟨hyK, Metric.ball_subset_ball hε_le1 hyB⟩
            rw [hEqB] at h1
            refine ⟨hyB, ?_⟩; rw [inner_neg_left, inner_neg_left]; linarith [h1.2]
          · rintro ⟨hyB, hle⟩
            rw [inner_neg_left, inner_neg_left] at hle
            have h1 : y ∈ K_cell i ∩ Metric.ball y_neg ε₁ := by
              rw [hEqB]; exact ⟨Metric.ball_subset_ball hε_le1 hyB, by linarith⟩
            exact ⟨h1.1, hyB⟩
        · intro y ⟨hyB, hlt⟩
          rw [inner_neg_left, inner_neg_left] at hlt
          exact hIntB ⟨Metric.ball_subset_ball hε_le1 hyB, by linarith⟩
    obtain ⟨ν₀, hν₀_norm, hPar_ν₀, hBall_i, hOpen_i⟩ := hOrient_i
    obtain ⟨ε₃, hε₃, hHB_ν₀⟩ := hHalfBall cells_Φ.flatten y_neg ν₀ hall_Φ_nez hν₀_norm hPar_ν₀
    let r : ℝ := min ε ε₃
    have hr_pos : 0 < r := lt_min hε_pos hε₃
    have hr_le_ε : r ≤ ε := min_le_left _ _
    have hr_le_3 : r ≤ ε₃ := min_le_right _ _
    have hBall_i_r : K_cell i ∩ Metric.ball y_neg r =
        {y : R3 | y ∈ Metric.ball y_neg r ∧ inner ℝ ν₀ y ≤ inner ℝ ν₀ y_neg} := by
      ext y; constructor
      · rintro ⟨hyK, hyBr⟩
        have h1 : y ∈ K_cell i ∩ Metric.ball y_neg ε := ⟨hyK, Metric.ball_subset_ball hr_le_ε hyBr⟩
        rw [hBall_i] at h1; exact ⟨hyBr, h1.2⟩
      · rintro ⟨hyBr, hle⟩
        have h1 : y ∈ K_cell i ∩ Metric.ball y_neg ε := by
          rw [hBall_i]; exact ⟨Metric.ball_subset_ball hr_le_ε hyBr, hle⟩
        exact ⟨h1.1, hyBr⟩
    let y_minus : R3 := y_neg - (r / 2) • ν₀
    let y_plus : R3 := y_neg + (r / 2) • ν₀
    have hym_r : y_minus ∈ Metric.ball y_neg r := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [y_minus]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, hν₀_norm, mul_one,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hyp_r : y_plus ∈ Metric.ball y_neg r := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [y_plus]
      rw [add_sub_cancel_left, norm_smul, hν₀_norm, mul_one,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hym_lt : inner ℝ ν₀ y_minus < inner ℝ ν₀ y_neg := by
      dsimp [y_minus]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₀_norm, one_pow, mul_one]
      linarith
    have hyp_gt : inner ℝ ν₀ y_neg < inner ℝ ν₀ y_plus := by
      dsimp [y_plus]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₀_norm, one_pow, mul_one]
      linarith
    have hym_int_i : y_minus ∈ interior (K_cell i) :=
      hOpen_i ⟨Metric.ball_subset_ball hr_le_ε hym_r, hym_lt⟩
    have hyp_W : y_plus ∈ W :=
      interior_subset (hBall_intW (Metric.ball_subset_ball (le_trans hr_le_ε hε_le2) hyp_r))
    dsimp only [W] at hyp_W
    rw [hPart_Φ.2.2] at hyp_W
    rcases hyp_W with ⟨H_j, hH_j_mem, hyp_Hj⟩
    obtain ⟨k_j, hk_j_lt, rfl⟩ := List.mem_iff_getElem.mp hH_j_mem
    let j : Fin cells_Φ.length := ⟨k_j, hk_j_lt⟩
    have hHB_j := hHB_ν₀ (cells_Φ[j]) (hCell_sub_flat j) (hPart_Φ.1 _ (List.getElem_mem _))
    have hy_neg_Kj : y_neg ∈ K_cell j := by
      by_contra hnot
      exact Set.disjoint_left.mp (hHB_j.1 hnot) hyp_Hj (Metric.ball_subset_ball hr_le_3 hyp_r)
    have hji : j ≠ i := by
      intro heq
      have hyp_Kj : y_plus ∈ K_cell j := hyp_Hj
      rw [heq] at hyp_Kj
      have h1 : y_plus ∈ K_cell i ∩ Metric.ball y_neg r := ⟨hyp_Kj, hyp_r⟩
      rw [hBall_i_r] at h1
      linarith [h1.2]
    have hy_neg_not_int_j : y_neg ∉ interior (K_cell j) := by
      intro hint
      have hym_int_j : y_minus ∈ interior (K_cell j) :=
        hHB_j.2.1 hint (Metric.ball_subset_ball hr_le_3 hym_r)
      exact Set.disjoint_left.mp (hPart_Φ.2.1 j i hji) hym_int_j hym_int_i
    have hBall_j_r : K_cell j ∩ Metric.ball y_neg r =
        {y : R3 | y ∈ Metric.ball y_neg r ∧ inner ℝ (-ν₀) y ≤ inner ℝ (-ν₀) y_neg} ∧
        y_plus ∈ interior (K_cell j) := by
      rcases hHB_j.2.2 ⟨hy_neg_Kj, hy_neg_not_int_j⟩ with ⟨hEqB, _⟩ | ⟨hEqB, hIntB⟩
      · exfalso
        have h1 : y_plus ∈ K_cell j ∩ Metric.ball y_neg ε₃ :=
          ⟨hyp_Hj, Metric.ball_subset_ball hr_le_3 hyp_r⟩
        rw [hEqB] at h1; linarith [h1.2]
      · refine ⟨?_, hIntB ⟨Metric.ball_subset_ball hr_le_3 hyp_r, hyp_gt⟩⟩
        ext y; constructor
        · rintro ⟨hyK, hyBr⟩
          have h1 : y ∈ K_cell j ∩ Metric.ball y_neg ε₃ := ⟨hyK, Metric.ball_subset_ball hr_le_3 hyBr⟩
          rw [hEqB] at h1
          refine ⟨hyBr, ?_⟩; rw [inner_neg_left, inner_neg_left]; linarith [h1.2]
        · rintro ⟨hyBr, hle⟩
          rw [inner_neg_left, inner_neg_left] at hle
          have h1 : y ∈ K_cell j ∩ Metric.ball y_neg ε₃ := by
            rw [hEqB]; exact ⟨Metric.ball_subset_ball hr_le_3 hyBr, by linarith⟩
          exact ⟨h1.1, hyBr⟩
    obtain ⟨hBall_jr_eq, hyp_int_j⟩ := hBall_j_r
    have hTwoCells : ∀ k : Fin cells_Φ.length, y_neg ∈ K_cell k ↔ k = i ∨ k = j := by
      intro k; constructor
      · intro hy_k
        have hHB_k := hHB_ν₀ (cells_Φ[k]) (hCell_sub_flat k) (hPart_Φ.1 _ (List.getElem_mem _))
        by_cases hint_k : y_neg ∈ interior (K_cell k)
        · left
          have hym_int_k := hHB_k.2.1 hint_k (Metric.ball_subset_ball hr_le_3 hym_r)
          by_contra hki
          exact Set.disjoint_left.mp (hPart_Φ.2.1 k i hki) hym_int_k hym_int_i
        · rcases hHB_k.2.2 ⟨hy_k, hint_k⟩ with ⟨_, hIntB⟩ | ⟨_, hIntB⟩
          · left
            have hym_int_k := hIntB ⟨Metric.ball_subset_ball hr_le_3 hym_r, hym_lt⟩
            by_contra hki
            exact Set.disjoint_left.mp (hPart_Φ.2.1 k i hki) hym_int_k hym_int_i
          · right
            have hyp_int_k := hIntB ⟨Metric.ball_subset_ball hr_le_3 hyp_r, hyp_gt⟩
            by_contra hkj
            exact Set.disjoint_left.mp (hPart_Φ.2.1 k j hkj) hyp_int_k hyp_int_j
      · rintro (rfl | rfl)
        · exact hy_neg_fr.1
        · exact hy_neg_Kj
    have hAj_eq_Ai_pt : A_cell j y_neg = A_cell i y_neg :=
      (hAff_Φ j hy_neg_Kj).symm.trans (hAff_Φ i hy_neg_fr.1)
    have hy_neg_Sj : y_neg ∈ S_cell j :=
      ⟨hy_neg_Kj, by rw [hAj_eq_Ai_pt]; exact hy_neg_S.2.1,
       by rw [hAj_eq_Ai_pt]; exact hy_neg_S.2.2.1,
       by rw [hAj_eq_Ai_pt]; exact hy_neg_S.2.2.2⟩
    have hj_hit : j ∈ I_hit := (hMem_Ihit j).mpr ⟨y_neg, hy_neg_Sj⟩
    obtain ⟨_, _, _, hEnds_j, hIn_neg_j, hOut_pos_j⟩ := hyInOut_props hj_hit
    have hy_end_j : y_neg = yIn j ∨ y_neg = yOut j := by
      have : y_neg ∈ S_cell j ∩ (K_cell j \ interior (K_cell j)) :=
        ⟨hy_neg_Sj, hy_neg_Kj, hy_neg_not_int_j⟩
      rw [hEnds_j] at this; exact this
    have hEqOn_wall : Set.EqOn (A_cell i) (A_cell j)
        {y : R3 | y ∈ Metric.ball y_neg r ∧ inner ℝ ν₀ y = inner ℝ ν₀ y_neg} := by
      intro y ⟨hyBr, hyEq⟩
      have hy_Ki : y ∈ K_cell i := by
        have : y ∈ K_cell i ∩ Metric.ball y_neg r := by rw [hBall_i_r]; exact ⟨hyBr, hyEq.le⟩
        exact this.1
      have hy_Kj : y ∈ K_cell j := by
        have : y ∈ K_cell j ∩ Metric.ball y_neg r := by
          rw [hBall_jr_eq]; refine ⟨hyBr, ?_⟩; rw [inner_neg_left, inner_neg_left, hyEq]
        exact this.1
      exact (hAff_Φ i hy_Ki).symm.trans (hAff_Φ j hy_Kj)
    have hSum0 := hWallCancel y_neg ν₀ r (A_cell i) (A_cell j) hν₀_norm hr_pos hEqOn_wall
    have hneg_ν₀_norm : ‖-ν₀‖ = 1 := by rw [norm_neg]; exact hν₀_norm
    refine ⟨j, hj_hit, hji, ?_, hTwoCells⟩
    rcases hτ_s with rfl | rfl
    · rw [if_pos rfl]
      have hy_neg_def : y_neg = yIn i := if_pos rfl
      have h_i_lt : inner ℝ ν₀ (affFiberDir (A_cell i)) < 0 := by
        rw [hy_neg_def] at hBall_i_r
        exact hIn_neg_i ν₀ r hν₀_norm hr_pos hBall_i_r
      have h_j_gt : 0 < inner ℝ (-ν₀) (affFiberDir (A_cell j)) := by linarith
      rcases hy_end_j with heq_in | heq_out
      · exfalso; rw [heq_in] at hBall_jr_eq
        linarith [hIn_neg_j (-ν₀) r hneg_ν₀_norm hr_pos hBall_jr_eq]
      · exact heq_out.symm
    · rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
      have hy_neg_def : y_neg = yOut i := if_neg (by norm_num : (-1 : ℝ) ≠ 1)
      have h_i_gt : 0 < inner ℝ ν₀ (affFiberDir (A_cell i)) := by
        rw [hy_neg_def] at hBall_i_r
        exact hOut_pos_i ν₀ r hν₀_norm hr_pos hBall_i_r
      have h_j_lt : inner ℝ (-ν₀) (affFiberDir (A_cell j)) < 0 := by linarith
      rcases hy_end_j with heq_in | heq_out
      · exact heq_in.symm
      · exfalso; rw [heq_out] at hBall_jr_eq
        linarith [hOut_pos_j (-ν₀) r hneg_ν₀_norm hr_pos hBall_jr_eq]

  by_contra hNe_σ
  let τ₀ : ℝ := σ_out
  have hτ₀ : τ₀ = 1 ∨ τ₀ = -1 := hσ_out
  have hNeg_σin_eq : -σ_in = τ₀ := by
    dsimp [τ₀]
    rcases hσ_out with rfl | rfl <;> rcases hσ_in with rfl | rfl
    · exact absurd rfl hNe_σ
    · norm_num
    · norm_num
    · exact absurd rfl hNe_σ
  obtain ⟨i₀, hi₀_hit, hi₀_uniq, hy_out_end⟩ :=
    hBdryPolarity y_out_star ν_out ε_out τ₀ hy_out_fr hy_out_fib hτ₀
      hCol_out.1 hCol_out.2.1 hCol_out.2.2.1 hCol_out.2.2.2.1 hCol_out.2.2.2.2
  have hSign_in' : ∀ (A : R3 →ᵃ[ℝ] R3) (r : ℝ), 0 < r →
      Set.EqOn Φ_PA A {y : R3 | y ∈ Metric.ball y_in_star r ∧ inner ℝ ν_in y = inner ℝ ν_in y_in_star} →
      0 < τ₀ * inner ℝ ν_in (affFiberDir A) := by
    rw [← hNeg_σin_eq]
    exact hCol_in.2.2.2.2
  obtain ⟨i₁, hi₁_hit, hi₁_uniq, hy_in_end⟩ :=
    hBdryPolarity y_in_star ν_in ε_in τ₀ hy_in_fr hy_in_fib hτ₀
      hCol_in.1 hCol_in.2.1 hCol_in.2.2.1 hCol_in.2.2.2.1 hSign_in'
  let endPos : Fin cells_Φ.length → R3 := fun i => if τ₀ = 1 then yOut i else yIn i
  let endNeg : Fin cells_Φ.length → R3 := fun i => if τ₀ = 1 then yIn i else yOut i
  have hEnd_ne : ∀ {i : Fin cells_Φ.length}, i ∈ I_hit → endNeg i ≠ endPos i := by
    intro i hi
    have hne := (hyInOut_props hi).2.2.1
    dsimp [endNeg, endPos]
    rcases hτ₀ with h1 | hm1
    · rw [if_pos h1, if_pos h1]; exact hne
    · rw [if_neg (by linarith), if_neg (by linarith)]; exact hne.symm
  have hEndNeg_S : ∀ {i : Fin cells_Φ.length}, i ∈ I_hit → endNeg i ∈ S_cell i := by
    intro i hi
    obtain ⟨h1, h2, _⟩ := hyInOut_props hi
    dsimp [endNeg]; split_ifs <;> assumption
  have hEndNeg_intW : ∀ {i : Fin cells_Φ.length}, i ∈ I_hit → endNeg i ∈ interior W := by
    intro i hi
    by_contra hnot_int
    have hSi := hEndNeg_S hi
    have hW : endNeg i ∈ W := hK_sub_W i hSi.1
    have hA_eq : Φ_PA (endNeg i) = A_cell i (endNeg i) := hAff_Φ i hSi.1
    have hor := hFr_only (endNeg i) ⟨hW, hnot_int⟩
      (by rw [hA_eq]; exact hSi.2.1)
      (by rw [hA_eq]; exact hSi.2.2.1)
      (by rw [hA_eq]; exact hSi.2.2.2)
    rcases hor with heq_out | heq_in
    · have hi_eq : i = i₀ := (hi₀_uniq i).mp (heq_out ▸ hSi.1)
      rw [hi_eq] at heq_out
      exact hEnd_ne hi₀_hit (heq_out.trans hy_out_end)
    · have hi_eq : i = i₁ := (hi₁_uniq i).mp (heq_in ▸ hSi.1)
      rw [hi_eq] at heq_in
      exact hEnd_ne hi₁_hit (heq_in.trans hy_in_end)
  let partner : Fin cells_Φ.length → Fin cells_Φ.length := fun i =>
    if hi : i ∈ I_hit then
      (hIntPartner i τ₀ hi hτ₀ (hEndNeg_intW hi)).choose
    else i
  have hPartner_props : ∀ {i : Fin cells_Φ.length}, i ∈ I_hit →
      partner i ∈ I_hit ∧ partner i ≠ i ∧
      endPos (partner i) = endNeg i ∧
      (∀ k : Fin cells_Φ.length, endNeg i ∈ K_cell k ↔ k = i ∨ k = partner i) := by
    intro i hi
    dsimp only [partner]
    rw [dif_pos hi]
    exact (hIntPartner i τ₀ hi hτ₀ (hEndNeg_intW hi)).choose_spec
  have hMaps_p : Set.MapsTo partner ↑I_hit ↑(I_hit.erase i₀) := by
    intro i hi
    have hi' : i ∈ I_hit := hi
    obtain ⟨hp_hit, _, hp_end, _⟩ := hPartner_props hi'
    rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨hp_hit, ?_⟩
    intro hp_eq
    have : y_out_star ∈ interior W := by
      rw [hy_out_end]
      change endPos i₀ ∈ interior W
      rw [← hp_eq, hp_end]
      exact hEndNeg_intW hi'
    exact hy_out_fr.2 this
  have hInj_p : Set.InjOn partner ↑I_hit := by
    intro i₁' hi₁' i₂' hi₂' hp_eq
    obtain ⟨_, _, hp_end₁, hp_two₁⟩ := hPartner_props hi₁'
    obtain ⟨_, hp_ne₂, hp_end₂, _⟩ := hPartner_props hi₂'
    have hneg_eq : endNeg i₂' = endNeg i₁' := by
      rw [← hp_end₂, ← hp_eq, hp_end₁]
    have hmem_K2 : endNeg i₁' ∈ K_cell i₂' := hneg_eq ▸ (hEndNeg_S hi₂').1
    rcases (hp_two₁ i₂').mp hmem_K2 with rfl | h_eq_p
    · rfl
    · exfalso
      exact hp_ne₂ (hp_eq.symm.trans h_eq_p.symm)
  have hle : I_hit.card ≤ (I_hit.erase i₀).card :=
    Finset.card_le_card_of_injOn partner hMaps_p hInj_p
  have hlt : (I_hit.erase i₀).card < I_hit.card :=
    Finset.card_erase_lt_of_mem hi₀_hit
  omega


theorem collar_straightened_retraction_and_loop_reflect (hTK : OrientedPAShellToolkitProp)
    (W : Set R3) (cells_W : List PolyCell3) (β_out0 β_in0 Φ_PA : R3 → R3)
    (hComp_W : IsCompact W)
    (hPart_W : IsPolyCellPartition W cells_W)
    (hPA_βout0 : IsPiecewiseAffineMapOn (plTorusShell (3 / 8) (1 / 2)) β_out0)
    (hInj_βout0 : Set.InjOn β_out0 (plTorusShell (3 / 8) (1 / 2)))
    (hMaps_βout0 : Set.MapsTo β_out0 (plTorusShell (3 / 8) (1 / 2)) W)
    (hProp_βout0 : ∀ u ∈ plTorusShell (3 / 8) (1 / 2),
      β_out0 u ∈ W \ interior W ↔ u ∈ plTorusBdry (1 / 2))
    (hRem_βout0 : ∀ r_cut ∈ Set.Ico (3 / 8 : ℝ) (1 / 2),
      IsCompact (W \ (β_out0 '' {u : R3 | u ∈ plTorusShell (3 / 8) (1 / 2) ∧ r_cut < plTorusDist u})))
    (hPA_βin0 : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (3 / 8)) β_in0)
    (hInj_βin0 : Set.InjOn β_in0 (plTorusShell (1 / 4) (3 / 8)))
    (hMaps_βin0 : Set.MapsTo β_in0 (plTorusShell (1 / 4) (3 / 8)) W)
    (hProp_βin0 : ∀ v ∈ plTorusShell (1 / 4) (3 / 8),
      β_in0 v ∈ W \ interior W ↔ v ∈ plTorusBdry (1 / 4))
    (hRem_βin0 : ∀ r_cut ∈ Set.Ioc (1 / 4 : ℝ) (3 / 8),
      IsCompact (W \ (β_in0 '' {v : R3 | v ∈ plTorusShell (1 / 4) (3 / 8) ∧ plTorusDist v < r_cut})))
    (hDisj_β0 : Disjoint (β_out0 '' plTorusShell (3 / 8) (1 / 2))
      (β_in0 '' plTorusShell (1 / 4) (3 / 8)))
    (hPA_Φ : IsPiecewiseAffineMapOn W Φ_PA)
    (hMaps_Φ : Set.MapsTo Φ_PA W (plTorusShell (1 / 4) (1 / 2)))
    (hInv_out_Φ : ∀ u ∈ plTorusBdry (1 / 2), Φ_PA (β_out0 u) = u)
    (hInv_in_Φ : ∀ v ∈ plTorusBdry (1 / 4), Φ_PA (β_in0 v) = v)
    (hLoopReflect : ∀ γ : ℝ → R3,
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) W →
      IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_PA ∘ γ) →
      IsNullhomotopicLoopIn W γ) :
    ∃ Φ_col : R3 → R3,
      IsPiecewiseAffineMapOn W Φ_col ∧
      Set.MapsTo Φ_col W (plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out0 u) = u) ∧
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in0 v) = v) ∧
      (∀ y ∈ W,
        y ∉ β_out0 '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
        y ∉ β_in0 '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
        Φ_col y ∈ plTorusShell (5 / 16) (7 / 16)) ∧
      (∀ γ : ℝ → R3,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) W →
        IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_col ∘ γ) →
        IsNullhomotopicLoopIn W γ) :=
by
  classical
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_eta : ∀ v : R3, BraidClosure.mkR3 (v 0) (v 1) (v 2) = v := by
    intro v
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hOriToPA : ∀ {σ : ℝ} {X : Set R3} {F : R3 → R3},
      HasOrientedPAOn σ X F → IsPiecewiseAffineMapOn X F := by
    rintro σ X F ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩
  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X F → Set.EqOn G F X → IsPiecewiseAffineMapOn X G := by
    rintro X F G ⟨hCont, cells, hPart, hAff⟩ hEq
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hEqA⟩ := hAff H hH
    refine ⟨A, fun x hx => ?_⟩
    have hxX : x ∈ X := by
      rw [hPart.2.2]
      exact ⟨H, hH, hx⟩
    exact (hEq hxX).trans (hEqA hx)

  
  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ → IsClosed X₂ → Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ → IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ → Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨_, cells₁, hP₁, hAff₁⟩ := hPA₁
    obtain ⟨_, cells₂, hP₂, hAff₂⟩ := hPA₂
    have hSub₁ : ∀ H ∈ cells₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ cells₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨hCont, cells₁ ++ cells₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      change Disjoint (interior (polyCellSet ((cells₁ ++ cells₂)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells₁ ++ cells₂)[j.val]'j.isLt)))
      by_cases hi : i.val < cells₁.length
      · by_cases hj : j.val < cells₁.length
        · rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj_iff.mp h)))
        · have hj_ge : cells₁.length ≤ j.val := Nat.le_of_not_lt hj
          rw [List.getElem_append_left hi, List.getElem_append_right hj_ge]
          exact hDisj.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
            (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · have hi_ge : cells₁.length ≤ i.val := Nat.le_of_not_lt hi
        by_cases hj : j.val < cells₁.length
        · rw [List.getElem_append_right hi_ge, List.getElem_append_left hj]
          exact hDisj.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
            (interior_mono (hSub₁ _ (List.getElem_mem _)))
        · have hj_ge : cells₁.length ≤ j.val := Nat.le_of_not_lt hj
          rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge]
          have hi_lt : i.val < cells₁.length + cells₂.length := by
            simpa only [List.length_append] using i.isLt
          have hj_lt : j.val < cells₁.length + cells₂.length := by
            simpa only [List.length_append] using j.isLt
          exact hP₂.2.1 ⟨i.val - cells₁.length, by omega⟩ ⟨j.val - cells₁.length, by omega⟩ (by
            intro h; apply hij; ext; have := Fin.mk.inj_iff.mp h; omega)
    · ext x
      simp only [Set.mem_union, hP₁.2.2, hP₂.2.2, Set.mem_ofPred_eq, List.mem_append]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · obtain ⟨A, hA⟩ := hAff₁ H h1
        exact ⟨A, fun x hx => (hEq₁ (hSub₁ H h1 hx)).trans (hA hx)⟩
      · obtain ⟨A, hA⟩ := hAff₂ H h2
        exact ⟨A, fun x hx => (hEq₂ (hSub₂ H h2 hx)).trans (hA hx)⟩

  have hCompPA : ∀ {X Y : Set R3} {F G : R3 → R3},
      IsCompact X → IsCompact Y →
      IsPiecewiseAffineMapOn X F → Set.MapsTo F X Y → IsPiecewiseAffineMapOn Y G →
      IsPiecewiseAffineMapOn X (fun x => G (F x)) := by
    intro X Y F G _ _ hPAF hMaps hPAG
    have hPolyClosed : ∀ C : PolyCell3, IsClosed (polyCellSet C) := by
      intro C
      induction C with
      | nil =>
          have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
          rw [hEq]; exact isClosed_univ
      | cons p ps ih =>
          have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
            ext x; simp [polyCellSet]
          rw [hEq]
          exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hPolyConvex : ∀ C : PolyCell3, Convex ℝ (polyCellSet C) := by
      intro C x hx y hy a b ha hb hab p hp
      dsimp only [polyCellSet, Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hIntStrict : ∀ C : PolyCell3, (∀ p ∈ C, p.1 ≠ 0) →
        interior (polyCellSet C) = {x : R3 | ∀ p ∈ C, inner ℝ p.1 x < p.2} := by
      intro C hNe
      have hOpenStrict : IsOpen {x : R3 | ∀ p ∈ C, inner ℝ p.1 x < p.2} := by
        clear hNe
        induction C with
        | nil =>
            have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
              ext x; simp
            rw [hEq]; exact isOpen_univ
        | cons p ps ih =>
            have hEq : {x : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 x < q.2} =
                {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
              ext x; simp
            rw [hEq]
            exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
      apply Set.Subset.antisymm
      · intro x hx p hp
        obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hBall : Metric.ball x ε ⊆ polyCellSet C := Set.Subset.trans hB interior_subset
        have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr (hNe p hp)
        let δ : ℝ := ε / (2 * ‖p.1‖)
        have hδ_pos : 0 < δ := div_pos hε (by linarith)
        have hz_ball : x + δ • p.1 ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hmul : δ * ‖p.1‖ = ε / 2 := by dsimp only [δ]; field_simp [ne_of_gt hp_pos]
          linarith
        have hz_cell : inner ℝ p.1 (x + δ • p.1) ≤ p.2 := hBall hz_ball p hp
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hz_cell
        have hsq_pos : 0 < δ * ‖p.1‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hp_pos)
        linarith
      · exact interior_maximal (fun x hx p hp => le_of_lt (hx p hp)) hOpenStrict
    have hOpenDenseAvoid : ∀ L : List (R3 × ℝ), (∀ p ∈ L, p.1 ≠ 0) →
        IsOpen {w : R3 | ∀ p ∈ L, inner ℝ p.1 w ≠ p.2} ∧
        Dense {w : R3 | ∀ p ∈ L, inner ℝ p.1 w ≠ p.2} := by
      intro L hNe
      induction L with
      | nil =>
          have hEq : {w : R3 | ∀ p ∈ ([] : List (R3 × ℝ)), inner ℝ p.1 w ≠ p.2} = Set.univ := by
            ext w; simp
          rw [hEq]; exact ⟨isOpen_univ, dense_univ⟩
      | cons p ps ih =>
          have hEq : {w : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 w ≠ q.2} =
              {w : R3 | inner ℝ p.1 w ≠ p.2} ∩ {w : R3 | ∀ q ∈ ps, inner ℝ q.1 w ≠ q.2} := by
            ext w; simp
          rw [hEq]
          obtain ⟨hO_ps, hD_ps⟩ := ih (fun q hq => hNe q (List.mem_cons_of_mem p hq))
          have hO_p : IsOpen {w : R3 | inner ℝ p.1 w ≠ p.2} :=
            isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
          have hD_p : Dense {w : R3 | inner ℝ p.1 w ≠ p.2} := by
            rw [Metric.dense_iff]
            intro x r hr
            by_cases hx : inner ℝ p.1 x = p.2
            · have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr (hNe p List.mem_cons_self)
              let δ : ℝ := r / (2 * ‖p.1‖)
              have hδ_pos : 0 < δ := div_pos hr (by linarith)
              refine ⟨x + δ • p.1, ?_, ?_⟩
              · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  Real.norm_of_nonneg (le_of_lt hδ_pos)]
                have hmul : δ * ‖p.1‖ = r / 2 := by dsimp only [δ]; field_simp [ne_of_gt hp_pos]
                linarith
              · change inner ℝ p.1 (x + δ • p.1) ≠ p.2
                rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
                have hsq_pos : 0 < δ * ‖p.1‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hp_pos)
                linarith
            · exact ⟨x, Metric.mem_ball_self hr, hx⟩
          exact ⟨hO_p.inter hO_ps, hD_p.inter_of_isOpen_left hD_ps hO_p⟩
    have hAllBool : ∀ n : ℕ, (allBoolLists n).Nodup ∧
        (∀ σ : List Bool, σ ∈ allBoolLists n ↔ σ.length = n) := by
      intro n
      induction n with
      | zero =>
          refine ⟨by simp [allBoolLists], fun σ => ?_⟩
          simp [allBoolLists, List.length_eq_zero_iff]
      | succ k ih =>
          obtain ⟨hNodup, hMem⟩ := ih
          have hInjF : Function.Injective (fun bs : List Bool => false :: bs) :=
            fun _ _ h => List.cons.inj h |>.2
          have hInjT : Function.Injective (fun bs : List Bool => true :: bs) :=
            fun _ _ h => List.cons.inj h |>.2
          refine ⟨?_, ?_⟩
          · dsimp only [allBoolLists]
            refine List.nodup_append.mpr ⟨hNodup.map hInjF, hNodup.map hInjT, ?_⟩
            intro x hxF y hyT hxy
            rcases List.mem_map.mp hxF with ⟨a, _, rfl⟩
            rcases List.mem_map.mp hyT with ⟨b, _, rfl⟩
            cases hxy
          · intro σ
            dsimp only [allBoolLists]
            rw [List.mem_append, List.mem_map, List.mem_map]
            constructor
            · rintro (⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩) <;> simp [(hMem bs).mp hbs]
            · intro hlen
              cases σ with
              | nil => simp at hlen
              | cons b bs =>
                  have hbs : bs ∈ allBoolLists k := (hMem bs).mpr (by simpa using hlen)
                  cases b
                  · exact Or.inl ⟨bs, hbs, rfl⟩
                  · exact Or.inr ⟨bs, hbs, rfl⟩
    let signPlane : Bool → R3 × ℝ → R3 × ℝ := fun b p =>
      match b with
      | true => p
      | false => (-p.1, -p.2)
    have hClosedUnionList : ∀ L : List PolyCell3,
        IsClosed {x : R3 | ∃ C ∈ L, x ∈ polyCellSet C} := by
      intro L
      induction L with
      | nil =>
          have hEq : {x : R3 | ∃ C ∈ ([] : List PolyCell3), x ∈ polyCellSet C} = ∅ := by
            ext x; simp
          rw [hEq]; exact isClosed_empty
      | cons C Cs ih =>
          have hEq : {x : R3 | ∃ C' ∈ C :: Cs, x ∈ polyCellSet C'} =
              polyCellSet C ∪ {x : R3 | ∃ C' ∈ Cs, x ∈ polyCellSet C'} := by
            ext x; simp
          rw [hEq]; exact (hPolyClosed C).union ih
    have hTransferGen : ∀ (P_list H : PolyCell3) (σ : List Bool) (z : R3),
        (∀ p ∈ P_list, p.1 ≠ 0) →
        (∀ p ∈ H, p.1 ≠ 0 → p ∈ P_list) →
        σ.length = P_list.length →
        z ∈ interior (polyCellSet (List.zipWith signPlane σ P_list)) →
        z ∈ polyCellSet H →
        polyCellSet (List.zipWith signPlane σ P_list) ⊆ polyCellSet H := by
      intro P_list H σ z hP_ne hH_in hσ_len hz_int hz_H x hx p hp
      have hSub_ne : ∀ q ∈ List.zipWith signPlane σ P_list, q.1 ≠ 0 := by
        intro q hq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        rw [List.getElem_zipWith]
        have hk_p : k < P_list.length := by
          rw [List.length_zipWith] at hk
          exact lt_of_lt_of_le hk (min_le_right _ _)
        have hp_ne : (P_list[k]'hk_p).1 ≠ 0 := hP_ne _ (List.getElem_mem _)
        cases σ[k]'(lt_of_lt_of_le (by rwa [List.length_zipWith] at hk) (min_le_left _ _))
        · exact neg_ne_zero.mpr hp_ne
        · exact hp_ne
      by_cases hp0 : p.1 = 0
      · have hz_le : inner ℝ p.1 z ≤ p.2 := hz_H p hp
        simpa only [hp0, inner_zero_left] using hz_le
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hH_in p hp hp0)
        have hk_zip : k < (List.zipWith signPlane σ P_list).length := by
          rw [List.length_zipWith, hσ_len, min_self]; exact hk
        have hStrict_z : ∀ q ∈ List.zipWith signPlane σ P_list, inner ℝ q.1 z < q.2 := by
          rwa [hIntStrict _ hSub_ne] at hz_int
        have hq_mem : (List.zipWith signPlane σ P_list)[k]'hk_zip ∈ List.zipWith signPlane σ P_list :=
          List.getElem_mem _
        have hz_strict := hStrict_z _ hq_mem
        have hx_le := hx _ hq_mem
        have hGet : (List.zipWith signPlane σ P_list)[k]'hk_zip =
            signPlane (σ[k]'(by omega)) (P_list[k]'hk) := List.getElem_zipWith
        rw [hGet] at hz_strict hx_le
        have hz_H_le : inner ℝ (P_list[k]'hk).1 z ≤ (P_list[k]'hk).2 := hz_H _ hp
        cases hbit : σ[k]'(by omega)
        · rw [hbit] at hz_strict
          dsimp only [signPlane] at hz_strict
          rw [inner_neg_left] at hz_strict
          linarith
        · rw [hbit] at hx_le
          exact hx_le
    have hGlueList : ∀ (L : List PolyCell3) (E : R3 → R3),
        (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
        (∀ i j : Fin L.length, i ≠ j →
          Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j]))) →
        (∀ H ∈ L, IsPiecewiseAffineMapOn (polyCellSet H) E) →
        IsPiecewiseAffineMapOn {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} E := by
      intro L E hNeInt hPairDisj hEach
      induction L with
      | nil =>
          have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
            ext x; simp
          rw [hEq]
          exact ⟨continuousOn_empty _, [], ⟨by simp, fun i => Fin.elim0 i, by simp⟩, by simp⟩
      | cons H₀ Ls ih =>
          have hEqUnion : {x : R3 | ∃ H ∈ H₀ :: Ls, x ∈ polyCellSet H} =
              polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ Ls, x ∈ polyCellSet H} := by
            ext x; simp
          rw [hEqUnion]
          have hPA_tail : IsPiecewiseAffineMapOn {x : R3 | ∃ H ∈ Ls, x ∈ polyCellSet H} E := by
            refine ih (fun H hH => hNeInt H (List.mem_cons_of_mem H₀ hH)) ?_
              (fun H hH => hEach H (List.mem_cons_of_mem H₀ hH))
            intro i j hij
            have h := hPairDisj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
              ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
              (fun heq => hij (Fin.ext (Nat.succ.inj (Fin.mk.inj_iff.mp heq))))
            simpa using h
          have hDisj0 : Disjoint (interior (polyCellSet H₀))
              (interior {x : R3 | ∃ H ∈ Ls, x ∈ polyCellSet H}) := by
            refine Disjoint.mono_right interior_subset ?_
            rw [Set.disjoint_left]
            rintro x hx0 ⟨H', hH'_mem, hxH'⟩
            obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hH'_mem
            have hDisj_m : Disjoint (interior (polyCellSet H₀))
                (interior (polyCellSet (Ls[m]'hm))) := by
              have h := hPairDisj ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, Nat.succ_lt_succ hm⟩
                (fun heq => Nat.zero_ne_add_one m (Fin.mk.inj_iff.mp heq))
              simpa using h
            have hClH' : closure (interior (polyCellSet (Ls[m]'hm))) = polyCellSet (Ls[m]'hm) := by
              rw [(hPolyConvex _).closure_interior_eq_closure_of_nonempty_interior
                  (hNeInt _ (List.mem_cons_of_mem H₀ (List.getElem_mem _))),
                (hPolyClosed _).closure_eq]
            rw [← hClH'] at hxH'
            obtain ⟨z, hz_in0, hz_inm⟩ :=
              mem_closure_iff.mp hxH' (interior (polyCellSet H₀)) isOpen_interior hx0
            exact Set.disjoint_left.mp hDisj_m hz_in0 hz_inm
          exact hPastePA (hPolyClosed H₀) (hClosedUnionList Ls) hDisj0
            (hEach H₀ List.mem_cons_self) hPA_tail (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨_, cells_X, hPart_X, hAff_F⟩ := hPAF
    obtain ⟨hContG, cells_Y, hPart_Y, hAff_G⟩ := hPAG
    rw [hPart_X.2.2]
    refine hGlueList cells_X (fun x => G (F x)) hPart_X.1 hPart_X.2.1 ?_
    intro H hH_mem
    obtain ⟨A, hEqA⟩ := hAff_F H hH_mem
    have hSub_HX : polyCellSet H ⊆ X := by
      intro x hx; rw [hPart_X.2.2]; exact ⟨H, hH_mem, hx⟩
    have hMaps_AH : Set.MapsTo A (polyCellSet H) Y := by
      intro x hx
      rw [← hEqA hx]
      exact hMaps (hSub_HX hx)
    have hCont_cell : ContinuousOn (fun x => G (F x)) (polyCellSet H) := by
      refine (hContG.comp (AffineMap.continuous_of_finiteDimensional A).continuousOn
        hMaps_AH).congr ?_
      intro x hx
      change G (F x) = G (A x)
      rw [hEqA hx]
    let pullPlane : R3 × ℝ → R3 × ℝ :=
      fun q => (LinearMap.adjoint A.linear q.1, q.2 - inner ℝ q.1 (A 0))
    have hPull_iff : ∀ (q : R3 × ℝ) (z : R3),
        inner ℝ (pullPlane q).1 z ≤ (pullPlane q).2 ↔ inner ℝ q.1 (A z) ≤ q.2 := by
      intro q z
      have hAz : A z = A.linear z + A 0 := by
        have hv := A.linear_apply_vsub z 0
        simp only [vsub_eq_sub, sub_zero] at hv
        calc A z = (A z - A 0) + A 0 := by abel
          _ = A.linear z + A 0 := by rw [hv]
      dsimp only [pullPlane]
      rw [LinearMap.adjoint_inner_left, hAz, inner_add_right]
      constructor <;> intro h <;> linarith
    let P_H : PolyCell3 :=
      (H ++ (cells_Y.flatten.map pullPlane)).filter
        (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
    have hPH_ne : ∀ p ∈ P_H, p.1 ≠ 0 := by
      intro p hp; simpa using (List.mem_filter.mp hp).2
    let subCell : List Bool → PolyCell3 := fun σ => List.zipWith signPlane σ P_H
    have hSubCell_ne : ∀ σ : List Bool, ∀ q ∈ subCell σ, q.1 ≠ 0 := by
      intro σ q hq
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [List.getElem_zipWith]
      have hk_p : k < P_H.length := by
        rw [List.length_zipWith] at hk
        exact lt_of_lt_of_le hk (min_le_right _ _)
      have hp_ne : (P_H[k]'hk_p).1 ≠ 0 := hPH_ne _ (List.getElem_mem _)
      cases σ[k]'(lt_of_lt_of_le (by rwa [List.length_zipWith] at hk) (min_le_left _ _))
      · exact neg_ne_zero.mpr hp_ne
      · exact hp_ne
    let validH : List (List Bool) :=
      (allBoolLists P_H.length).filter (fun σ =>
        @decide (∃ w, w ∈ interior (polyCellSet (subCell σ)) ∧ w ∈ interior (polyCellSet H))
          (Classical.propDecidable _))
    let cells_H : List PolyCell3 := validH.map subCell
    have hSub_subCell : ∀ σ ∈ validH, polyCellSet (subCell σ) ⊆ polyCellSet H := by
      intro σ hσ
      have hf := List.mem_filter.mp hσ
      have hσ_len : σ.length = P_H.length := (hAllBool P_H.length).2 σ |>.mp hf.1
      have hw_ex : ∃ w, w ∈ interior (polyCellSet (subCell σ)) ∧ w ∈ interior (polyCellSet H) := by
        simpa using hf.2
      obtain ⟨w, hw_int, hw_intH⟩ := hw_ex
      exact hTransferGen P_H H σ w hPH_ne
        (fun p hp hp0 => List.mem_filter.mpr ⟨List.mem_append_left _ hp, by simpa using hp0⟩)
        hσ_len hw_int (interior_subset hw_intH)
    refine ⟨hCont_cell, cells_H, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨σ, hσ, rfl⟩
      have hw_ex : ∃ w, w ∈ interior (polyCellSet (subCell σ)) ∧ w ∈ interior (polyCellSet H) := by
        simpa using (List.mem_filter.mp hσ).2
      obtain ⟨w, hw_int, _⟩ := hw_ex
      exact ⟨w, hw_int⟩
    · intro i j hij
      have hi_v : i.val < validH.length := by simpa only [cells_H, List.length_map] using i.isLt
      have hj_v : j.val < validH.length := by simpa only [cells_H, List.length_map] using j.isLt
      change Disjoint (interior (polyCellSet ((validH.map subCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((validH.map subCell)[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      set σ₁ := validH[i.val]'hi_v
      set σ₂ := validH[j.val]'hj_v
      have hNodup_v : validH.Nodup := ((hAllBool P_H.length).1).filter _
      have hσ_ne : σ₁ ≠ σ₂ :=
        (List.Nodup.getElem_inj_iff hNodup_v).not.mpr (Fin.val_ne_of_ne hij)
      have hlen₁ : σ₁.length = P_H.length :=
        (hAllBool P_H.length).2 σ₁ |>.mp (List.mem_filter.mp (List.getElem_mem _)).1
      have hlen₂ : σ₂.length = P_H.length :=
        (hAllBool P_H.length).2 σ₂ |>.mp (List.mem_filter.mp (List.getElem_mem _)).1
      have hExDiff : ∃ k : ℕ, ∃ hk : k < P_H.length,
          (σ₁[k]'(by omega)) ≠ (σ₂[k]'(by omega)) := by
        by_contra hNoDiff
        apply hσ_ne
        exact List.ext_getElem (by omega) (fun k hk1 hk2 => by
          by_contra hne; exact hNoDiff ⟨k, by omega, hne⟩)
      obtain ⟨k, hk, hBitNe⟩ := hExDiff
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [hIntStrict _ (hSubCell_ne σ₁)] at hx₁
      rw [hIntStrict _ (hSubCell_ne σ₂)] at hx₂
      have hk₁ : k < (subCell σ₁).length := by
        dsimp only [subCell]; rw [List.length_zipWith, hlen₁, min_self]; exact hk
      have hk₂ : k < (subCell σ₂).length := by
        dsimp only [subCell]; rw [List.length_zipWith, hlen₂, min_self]; exact hk
      have hs₁ := hx₁ _ (List.getElem_mem hk₁)
      have hs₂ := hx₂ _ (List.getElem_mem hk₂)
      have hg₁ : (subCell σ₁)[k]'hk₁ = signPlane (σ₁[k]'(by omega)) (P_H[k]'hk) := List.getElem_zipWith
      have hg₂ : (subCell σ₂)[k]'hk₂ = signPlane (σ₂[k]'(by omega)) (P_H[k]'hk) := List.getElem_zipWith
      rw [hg₁] at hs₁
      rw [hg₂] at hs₂
      cases hb₁ : σ₁[k]'(by omega) <;> cases hb₂ : σ₂[k]'(by omega)
      · exact hBitNe (hb₁.trans hb₂.symm)
      · rw [hb₁] at hs₁; rw [hb₂] at hs₂
        dsimp only [signPlane] at hs₁ hs₂; rw [inner_neg_left] at hs₁; linarith
      · rw [hb₁] at hs₁; rw [hb₂] at hs₂
        dsimp only [signPlane] at hs₁ hs₂; rw [inner_neg_left] at hs₂; linarith
      · exact hBitNe (hb₁.trans hb₂.symm)
    · let U_sub : Set R3 := {x : R3 | ∃ C ∈ cells_H, x ∈ polyCellSet C}
      have hCl_Usub : IsClosed U_sub := hClosedUnionList cells_H
      have hUsub_le : U_sub ⊆ polyCellSet H := by
        rintro x ⟨C, hC, hx⟩
        rcases List.mem_map.mp hC with ⟨σ, hσ, rfl⟩
        exact hSub_subCell σ hσ hx
      have hAvoid_sub : interior (polyCellSet H) ∩
          {w : R3 | ∀ p ∈ P_H, inner ℝ p.1 w ≠ p.2} ⊆ U_sub := by
        rintro w ⟨hw_intH, hw_av⟩
        let σ : List Bool :=
          P_H.map (fun p => @decide (inner ℝ p.1 w ≤ p.2) (Classical.propDecidable _))
        have hσ_len : σ.length = P_H.length := List.length_map _
        have hw_int : w ∈ interior (polyCellSet (subCell σ)) := by
          rw [hIntStrict _ (hSubCell_ne σ)]
          intro q hq
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          have hk_p : k < P_H.length := by
            dsimp only [subCell] at hk
            rw [List.length_zipWith, hσ_len, min_self] at hk
            exact hk
          rw [List.getElem_zipWith]
          have hσ_k : σ[k]'(by omega) =
              @decide (inner ℝ (P_H[k]'hk_p).1 w ≤ (P_H[k]'hk_p).2)
                (Classical.propDecidable _) := List.getElem_map _
          rw [hσ_k]
          have hne_k : inner ℝ (P_H[k]'hk_p).1 w ≠ (P_H[k]'hk_p).2 := hw_av _ (List.getElem_mem _)
          by_cases hle : inner ℝ (P_H[k]'hk_p).1 w ≤ (P_H[k]'hk_p).2
          · rw [decide_eq_true hle]; dsimp only [signPlane]; exact lt_of_le_of_ne hle hne_k
          · rw [decide_eq_false hle]; dsimp only [signPlane]; rw [inner_neg_left]
            linarith [not_le.mp hle]
        have hσ_val : σ ∈ validH := by
          refine List.mem_filter.mpr ⟨(hAllBool P_H.length).2 σ |>.mpr hσ_len, ?_⟩
          simpa using ⟨w, hw_int, hw_intH⟩
        exact ⟨subCell σ, List.mem_map.mpr ⟨σ, hσ_val, rfl⟩, interior_subset hw_int⟩
      obtain ⟨_, hDense_PH⟩ := hOpenDenseAvoid P_H hPH_ne
      have hInt_sub : interior (polyCellSet H) ⊆ U_sub :=
        Set.Subset.trans (hDense_PH.open_subset_closure_inter isOpen_interior)
          (closure_minimal hAvoid_sub hCl_Usub)
      have hClEq_H : closure (interior (polyCellSet H)) = polyCellSet H := by
        rw [(hPolyConvex H).closure_interior_eq_closure_of_nonempty_interior (hPart_X.1 H hH_mem),
          (hPolyClosed H).closure_eq]
      refine Set.Subset.antisymm ?_ hUsub_le
      rw [← hClEq_H]
      exact closure_minimal hInt_sub hCl_Usub
    · intro C hC
      rcases List.mem_map.mp hC with ⟨σ, hσ, rfl⟩
      have hf := List.mem_filter.mp hσ
      have hσ_len : σ.length = P_H.length := (hAllBool P_H.length).2 σ |>.mp hf.1
      have hw_ex : ∃ w, w ∈ interior (polyCellSet (subCell σ)) ∧ w ∈ interior (polyCellSet H) := by
        simpa using hf.2
      obtain ⟨w, hw_int, hw_intH⟩ := hw_ex
      have hAw_Y : A w ∈ Y := hMaps_AH (interior_subset hw_intH)
      rw [hPart_Y.2.2] at hAw_Y
      obtain ⟨K₀, hK₀_mem, hAw_K₀⟩ := hAw_Y
      obtain ⟨B₀, hEqB₀⟩ := hAff_G K₀ hK₀_mem
      have hw_pbK : w ∈ polyCellSet (K₀.map pullPlane) := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact (hPull_iff q w).mpr (hAw_K₀ q hq)
      have hSub_pbK : polyCellSet (subCell σ) ⊆ polyCellSet (K₀.map pullPlane) := by
        refine hTransferGen P_H (K₀.map pullPlane) σ w hPH_ne ?_ hσ_len hw_int hw_pbK
        intro p hp hp0
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact List.mem_filter.mpr ⟨List.mem_append_right _
          (List.mem_map.mpr ⟨q, List.mem_flatten.mpr ⟨K₀, hK₀_mem, hq⟩, rfl⟩), by simpa using hp0⟩
      refine ⟨B₀.comp A, fun x hx => ?_⟩
      have hx_H : x ∈ polyCellSet H := hSub_subCell σ hσ hx
      have hAx_K₀ : A x ∈ polyCellSet K₀ := by
        intro q hq
        exact (hPull_iff q x).mp (hSub_pbK hx (pullPlane q) (List.mem_map.mpr ⟨q, hq, rfl⟩))
      change G (F x) = B₀ (A x)
      rw [hEqA hx_H]
      exact hEqB₀ hAx_K₀

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hComp_Shell : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → IsCompact (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₂
    have hClosed : IsClosed (plTorusShell r₁ r₂) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * (2 + r₂))) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ r₂ := hx.2
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ r₂ := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ r₂ := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 2 + r₂ := by linarith [(abs_le.mp h1).2]
    have hx0 : |x 0| ≤ 2 + r₂ := le_trans (le_max_left _ _) hm
    have hx1 : |x 1| ≤ 2 + r₂ := le_trans (le_max_right _ _) hm
    have hx2 : |x 2| ≤ 2 + r₂ := by linarith
    have hsq0 : |x 0| ^ 2 ≤ (2 + r₂) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (2 + r₂) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (2 + r₂) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  obtain ⟨_, hOriInv, _, hOriRestShell, _, hConstShell, _,
      ρ_bdry, hρ_id, hρ_comp, hρ_maps, hRescalePos, _, hProjShell, _⟩ := hTK

  obtain ⟨σ_out, hσ_out, hOri_βout0⟩ :=
    hConstShell β_out0 (by norm_num) (by norm_num) (by norm_num) hPA_βout0 hInj_βout0
  obtain ⟨β_out_inv, _, _, hLeft_βout, _⟩ :=
    hOriInv hσ_out (hComp_Shell (3 / 8) (1 / 2) (by norm_num)) hOri_βout0 hInj_βout0
  have hSubInv_out : ∀ {r₁ r₂ : ℝ}, 3 / 8 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 / 2 →
      IsPiecewiseAffineMapOn (β_out0 '' plTorusShell r₁ r₂) β_out_inv ∧
      Set.MapsTo β_out_inv (β_out0 '' plTorusShell r₁ r₂) (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hSub : plTorusShell r₁ r₂ ⊆ plTorusShell (3 / 8) (1 / 2) :=
      fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hOri_sub := hOriRestShell (by norm_num) hr₁ hr₁₂ hr₂ (by norm_num) hOri_βout0
    obtain ⟨inv_sub, hOri_inv, _, hLeft_sub, _⟩ :=
      hOriInv hσ_out (hComp_Shell r₁ r₂ (by linarith)) hOri_sub (hInj_βout0.mono hSub)
    refine ⟨hPA_congr (hOriToPA hOri_inv) ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [hLeft_βout u (hSub hu), hLeft_sub u hu]
    · rintro _ ⟨u, hu, rfl⟩
      rw [hLeft_βout u (hSub hu)]
      exact hu

  obtain ⟨σ_in, hσ_in, hOri_βin0⟩ :=
    hConstShell β_in0 (by norm_num) (by norm_num) (by norm_num) hPA_βin0 hInj_βin0
  obtain ⟨β_in_inv, _, _, hLeft_βin, _⟩ :=
    hOriInv hσ_in (hComp_Shell (1 / 4) (3 / 8) (by norm_num)) hOri_βin0 hInj_βin0
  have hSubInv_in : ∀ {r₁ r₂ : ℝ}, 1 / 4 ≤ r₁ → r₁ < r₂ → r₂ ≤ 3 / 8 →
      IsPiecewiseAffineMapOn (β_in0 '' plTorusShell r₁ r₂) β_in_inv ∧
      Set.MapsTo β_in_inv (β_in0 '' plTorusShell r₁ r₂) (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hSub : plTorusShell r₁ r₂ ⊆ plTorusShell (1 / 4) (3 / 8) :=
      fun _ hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hOri_sub := hOriRestShell (by norm_num) hr₁ hr₁₂ hr₂ (by norm_num) hOri_βin0
    obtain ⟨inv_sub, hOri_inv, _, hLeft_sub, _⟩ :=
      hOriInv hσ_in (hComp_Shell r₁ r₂ (by linarith)) hOri_sub (hInj_βin0.mono hSub)
    refine ⟨hPA_congr (hOriToPA hOri_inv) ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [hLeft_βin v (hSub hv), hLeft_sub v hv]
    · rintro _ ⟨v, hv, rfl⟩
      rw [hLeft_βin v (hSub hv)]
      exact hv

  obtain ⟨hPA_inv_out1, hMaps_inv_out1⟩ :=
    hSubInv_out (r₁ := 7 / 16) (r₂ := 1 / 2) (by norm_num) (by norm_num) le_rfl
  obtain ⟨hPA_inv_out2, hMaps_inv_out2⟩ :=
    hSubInv_out (r₁ := 13 / 32) (r₂ := 7 / 16) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨_, cells_Dout, hPart_Dout, _⟩, _⟩ :=
    hSubInv_out (r₁ := 13 / 32) (r₂ := 1 / 2) (by norm_num) (by norm_num) le_rfl
  obtain ⟨hPA_inv_in1, hMaps_inv_in1⟩ :=
    hSubInv_in (r₁ := 1 / 4) (r₂ := 5 / 16) le_rfl (by norm_num) (by norm_num)
  obtain ⟨hPA_inv_in2, hMaps_inv_in2⟩ :=
    hSubInv_in (r₁ := 5 / 16) (r₂ := 11 / 32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨_, cells_Din, hPart_Din, _⟩, _⟩ :=
    hSubInv_in (r₁ := 1 / 4) (r₂ := 11 / 32) le_rfl (by norm_num) (by norm_num)

  obtain ⟨𝒮_out, _, _, _, hPL_Sout, _, hLo_Sout, hHi_Sout, hSeg_Sout⟩ :=
    hRescalePos (13 / 32) (7 / 16) (13 / 32) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨𝒮_in, _, _, _, hPL_Sin, _, hLo_Sin, hHi_Sin, hSeg_Sin⟩ :=
    hRescalePos (5 / 16) (11 / 32) (1 / 4) (11 / 32)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ℛ, _, _, _, hPL_R, _, hLo_R, hHi_R, hSeg_R⟩ :=
    hRescalePos (1 / 4) (1 / 2) (5 / 16) (7 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, π_hi_out, _, hPA_πhi, _, hMaps_πhi, _, _, _, hRho_πhi, hSeg_proj_out⟩ :=
    hProjShell (7 / 16) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨π_lo_in, _, hPA_πlo, _, hMaps_πlo, _, _, _, hRho_πlo, _, hSeg_proj_in⟩ :=
    hProjShell (1 / 4) (5 / 16) (by norm_num) (by norm_num) (by norm_num)

  
  let C_out1 : Set R3 := β_out0 '' plTorusShell (7 / 16) (1 / 2)
  let C_out2 : Set R3 := β_out0 '' plTorusShell (13 / 32) (7 / 16)
  let D_out : Set R3 := β_out0 '' plTorusShell (13 / 32) (1 / 2)
  let O_out_cut : Set R3 :=
    β_out0 '' {u : R3 | u ∈ plTorusShell (3 / 8) (1 / 2) ∧ 13 / 32 < plTorusDist u}
  let C_in1 : Set R3 := β_in0 '' plTorusShell (1 / 4) (5 / 16)
  let C_in2 : Set R3 := β_in0 '' plTorusShell (5 / 16) (11 / 32)
  let D_in : Set R3 := β_in0 '' plTorusShell (1 / 4) (11 / 32)
  let O_in_cut : Set R3 :=
    β_in0 '' {v : R3 | v ∈ plTorusShell (1 / 4) (3 / 8) ∧ plTorusDist v < 11 / 32}
  let W_core : Set R3 := (W \ O_out_cut) ∩ (W \ O_in_cut)

  have hSub_716_12 : plTorusShell (7 / 16) (1 / 2) ⊆ plTorusShell (3 / 8) (1 / 2) :=
    fun _ hu => ⟨by linarith [hu.1], hu.2⟩
  have hSub_1332_716 : plTorusShell (13 / 32) (7 / 16) ⊆ plTorusShell (3 / 8) (1 / 2) :=
    fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hSub_1332_12 : plTorusShell (13 / 32) (1 / 2) ⊆ plTorusShell (3 / 8) (1 / 2) :=
    fun _ hu => ⟨by linarith [hu.1], hu.2⟩
  have hSub_14_516 : plTorusShell (1 / 4) (5 / 16) ⊆ plTorusShell (1 / 4) (3 / 8) :=
    fun _ hv => ⟨hv.1, by linarith [hv.2]⟩
  have hSub_516_1132 : plTorusShell (5 / 16) (11 / 32) ⊆ plTorusShell (1 / 4) (3 / 8) :=
    fun _ hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hSub_14_1132 : plTorusShell (1 / 4) (11 / 32) ⊆ plTorusShell (1 / 4) (3 / 8) :=
    fun _ hv => ⟨hv.1, by linarith [hv.2]⟩

  have hComp_Cout1 : IsCompact C_out1 :=
    (hComp_Shell (7 / 16) (1 / 2) (by norm_num)).image_of_continuousOn
      (hPA_βout0.1.mono hSub_716_12)
  have hComp_Cout2 : IsCompact C_out2 :=
    (hComp_Shell (13 / 32) (7 / 16) (by norm_num)).image_of_continuousOn
      (hPA_βout0.1.mono hSub_1332_716)
  have hComp_Dout : IsCompact D_out :=
    (hComp_Shell (13 / 32) (1 / 2) (by norm_num)).image_of_continuousOn
      (hPA_βout0.1.mono hSub_1332_12)
  have hComp_Cin1 : IsCompact C_in1 :=
    (hComp_Shell (1 / 4) (5 / 16) (by norm_num)).image_of_continuousOn
      (hPA_βin0.1.mono hSub_14_516)
  have hComp_Cin2 : IsCompact C_in2 :=
    (hComp_Shell (5 / 16) (11 / 32) (by norm_num)).image_of_continuousOn
      (hPA_βin0.1.mono hSub_516_1132)
  have hComp_Din : IsCompact D_in :=
    (hComp_Shell (1 / 4) (11 / 32) (by norm_num)).image_of_continuousOn
      (hPA_βin0.1.mono hSub_14_1132)
  have hCl_Cout1 : IsClosed C_out1 := hComp_Cout1.isClosed
  have hCl_Cout2 : IsClosed C_out2 := hComp_Cout2.isClosed
  have hCl_Dout : IsClosed D_out := hComp_Dout.isClosed
  have hCl_Cin1 : IsClosed C_in1 := hComp_Cin1.isClosed
  have hCl_Cin2 : IsClosed C_in2 := hComp_Cin2.isClosed
  have hCl_Din : IsClosed D_in := hComp_Din.isClosed
  have hCl_Wcore : IsClosed W_core :=
    (hRem_βout0 (13 / 32) ⟨by norm_num, by norm_num⟩).isClosed.inter
      (hRem_βin0 (11 / 32) ⟨by norm_num, by norm_num⟩).isClosed
  have hComp_Wcore : IsCompact W_core :=
    IsCompact.of_isClosed_subset hComp_W hCl_Wcore (fun _ hy => hy.1.1)

  have hUnion_W : W = (C_out1 ∪ ((C_out2 ∪ W_core) ∪ C_in2)) ∪ C_in1 := by
    ext y
    constructor
    · intro hy
      by_cases hOut : y ∈ O_out_cut
      · rcases hOut with ⟨u, ⟨hu_sh, hu_gt⟩, rfl⟩
        by_cases hu_716 : 7 / 16 ≤ plTorusDist u
        · exact Or.inl (Or.inl ⟨u, ⟨hu_716, hu_sh.2⟩, rfl⟩)
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨u, ⟨by linarith, by linarith⟩, rfl⟩)))
      · by_cases hIn : y ∈ O_in_cut
        · rcases hIn with ⟨v, ⟨hv_sh, hv_lt⟩, rfl⟩
          by_cases hv_516 : plTorusDist v ≤ 5 / 16
          · exact Or.inr ⟨v, ⟨hv_sh.1, hv_516⟩, rfl⟩
          · exact Or.inl (Or.inr (Or.inr ⟨v, ⟨by linarith, by linarith⟩, rfl⟩))
        · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨hy, hOut⟩, ⟨hy, hIn⟩⟩)))
    · rintro ((hy | ((hy | hy) | hy)) | hy)
      · rcases hy with ⟨u, hu, rfl⟩; exact hMaps_βout0 (hSub_716_12 hu)
      · rcases hy with ⟨u, hu, rfl⟩; exact hMaps_βout0 (hSub_1332_716 hu)
      · exact hy.1.1
      · rcases hy with ⟨v, hv, rfl⟩; exact hMaps_βin0 (hSub_516_1132 hv)
      · rcases hy with ⟨v, hv, rfl⟩; exact hMaps_βin0 (hSub_14_516 hv)

  have hMemIntBall : ∀ {S : Set R3} {x : R3}, x ∈ interior S →
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ S := by
    intro S x hx
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    exact ⟨ε, hε, Set.Subset.trans hB interior_subset⟩

  let radialScale : R3 → ℝ → R3 := fun u lam =>
    let M : ℝ := max (|u 0|) (|u 1|)
    let c : ℝ := (2 + lam * (M - 2)) / M
    BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)
  have hRad_cont : ∀ u : R3, Continuous (radialScale u) := by
    intro u
    dsimp only [radialScale, BraidClosure.mkR3]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp
    · exact ((continuous_const.add (continuous_id.mul continuous_const)).div_const _).mul
        continuous_const
    · exact ((continuous_const.add (continuous_id.mul continuous_const)).div_const _).mul
        continuous_const
    · exact continuous_id.mul continuous_const
  have hMaxMul : ∀ {k a b : ℝ}, 0 ≤ k → max (k * a) (k * b) = k * max a b := by
    intro k a b hk
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab hk)]
    · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba hk)]
  have hRad_one : ∀ u : R3, plTorusDist u ≤ 1 / 2 → radialScale u 1 = u := by
    intro u hu
    have hm1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu
    have hM_pos : 0 < max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm1).1]
    have hc1 : (2 + 1 * (max (|u 0|) (|u 1|) - 2)) / max (|u 0|) (|u 1|) = 1 := by
      have hnum : 2 + 1 * (max (|u 0|) (|u 1|) - 2) = max (|u 0|) (|u 1|) := by ring
      rw [hnum, div_self (ne_of_gt hM_pos)]
    dsimp only [radialScale]
    rw [hc1, one_mul, one_mul, one_mul, hMkR3_eta]
  have hRad_dist : ∀ u : R3, plTorusDist u ≤ 1 / 2 →
      ∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        plTorusDist (radialScale u lam) = lam * plTorusDist u := by
    intro u hu lam hlam
    set M : ℝ := max (|u 0|) (|u 1|)
    have hm_abs : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu
    rcases abs_le.mp hm_abs with ⟨hm_lo, hm_hi⟩
    have hM_pos : 0 < M := by linarith
    have hnum_pos : 0 < 2 + lam * (M - 2) := by nlinarith [hlam.1, hlam.2]
    set c : ℝ := (2 + lam * (M - 2)) / M
    have hc_pos : 0 < c := div_pos hnum_pos hM_pos
    have hlam_pos : 0 < lam := by linarith [hlam.1]
    have h0 : |(radialScale u lam) 0| = c * |u 0| := by
      change |(BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)) 0| = c * |u 0|
      rw [hMkR3_0, abs_mul, abs_of_pos hc_pos]
    have h1 : |(radialScale u lam) 1| = c * |u 1| := by
      change |(BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)) 1| = c * |u 1|
      rw [hMkR3_1, abs_mul, abs_of_pos hc_pos]
    have h2 : |(radialScale u lam) 2| = lam * |u 2| := by
      change |(BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)) 2| = lam * |u 2|
      rw [hMkR3_2, abs_mul, abs_of_pos hlam_pos]
    have hmax01 : max (|(radialScale u lam) 0|) (|(radialScale u lam) 1|) = 2 + lam * (M - 2) := by
      rw [h0, h1, hMaxMul (le_of_lt hc_pos)]
      exact div_mul_cancel₀ _ (ne_of_gt hM_pos)
    unfold plTorusDist
    rw [hmax01, h2]
    have hsub : (2 + lam * (M - 2)) - 2 = lam * (M - 2) := by ring
    rw [hsub, abs_mul, abs_of_pos hlam_pos, hMaxMul (le_of_lt hlam_pos)]

  have hPerturb_out : ∀ u : R3, 13 / 32 ≤ plTorusDist u → plTorusDist u ≤ 7 / 16 →
      ∀ ε : ℝ, 0 < ε →
        (∃ u' ∈ plTorusShell (3 / 8) (1 / 2),
          3 / 8 < plTorusDist u' ∧ plTorusDist u' < plTorusDist u ∧
          dist (β_out0 u') (β_out0 u) < ε) ∧
        (∃ u' ∈ plTorusShell (3 / 8) (1 / 2),
          plTorusDist u < plTorusDist u' ∧ plTorusDist u' < 1 / 2 ∧
          dist (β_out0 u') (β_out0 u) < ε) := by
    intro u hu_lo hu_hi ε hε
    have hu_half : plTorusDist u ≤ 1 / 2 := by linarith
    have hMaps_lam : Set.MapsTo (radialScale u) (Set.Icc (15 / 16 : ℝ) (17 / 16))
        (plTorusShell (3 / 8) (1 / 2)) := by
      intro lam hlam
      have hDist := hRad_dist u hu_half lam ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
      exact ⟨by rw [hDist]; nlinarith [hlam.1], by rw [hDist]; nlinarith [hlam.2]⟩
    have hContAt : ContinuousAt (fun lam => β_out0 (radialScale u lam)) 1 :=
      (hPA_βout0.1.comp (hRad_cont u).continuousOn hMaps_lam).continuousAt
        (Icc_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨δ₀, hδ₀, hClose⟩ := Metric.continuousAt_iff.mp hContAt ε hε
    let s : ℝ := min (1 / 32) (δ₀ / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
    have hs_le : s ≤ 1 / 32 := min_le_left _ _
    have hs_lt_δ : s < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨⟨radialScale u (1 - s), hMaps_lam ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩,
      ⟨radialScale u (1 + s), hMaps_lam ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩⟩
    · rw [hRad_dist u hu_half (1 - s) ⟨by linarith, by linarith⟩]; nlinarith
    · rw [hRad_dist u hu_half (1 - s) ⟨by linarith, by linarith⟩]; nlinarith
    · have hc := hClose (show dist (1 - s) 1 < δ₀ by
        rw [Real.dist_eq, show (1 - s) - 1 = -s by ring, abs_neg, abs_of_pos hs_pos]; exact hs_lt_δ)
      rwa [hRad_one u hu_half] at hc
    · rw [hRad_dist u hu_half (1 + s) ⟨by linarith, by linarith⟩]; nlinarith
    · rw [hRad_dist u hu_half (1 + s) ⟨by linarith, by linarith⟩]; nlinarith
    · have hc := hClose (show dist (1 + s) 1 < δ₀ by
        rw [Real.dist_eq, show (1 + s) - 1 = s by ring, abs_of_pos hs_pos]; exact hs_lt_δ)
      rwa [hRad_one u hu_half] at hc

  have hPerturb_in : ∀ v : R3, 5 / 16 ≤ plTorusDist v → plTorusDist v ≤ 11 / 32 →
      ∀ ε : ℝ, 0 < ε →
        (∃ v' ∈ plTorusShell (1 / 4) (3 / 8),
          1 / 4 < plTorusDist v' ∧ plTorusDist v' < plTorusDist v ∧
          dist (β_in0 v') (β_in0 v) < ε) ∧
        (∃ v' ∈ plTorusShell (1 / 4) (3 / 8),
          plTorusDist v < plTorusDist v' ∧ plTorusDist v' < 3 / 8 ∧
          dist (β_in0 v') (β_in0 v) < ε) := by
    intro v hv_lo hv_hi ε hε
    have hv_half : plTorusDist v ≤ 1 / 2 := by linarith
    have hMaps_lam : Set.MapsTo (radialScale v) (Set.Icc (15 / 16 : ℝ) (17 / 16))
        (plTorusShell (1 / 4) (3 / 8)) := by
      intro lam hlam
      have hDist := hRad_dist v hv_half lam ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
      exact ⟨by rw [hDist]; nlinarith [hlam.1], by rw [hDist]; nlinarith [hlam.2]⟩
    have hContAt : ContinuousAt (fun lam => β_in0 (radialScale v lam)) 1 :=
      (hPA_βin0.1.comp (hRad_cont v).continuousOn hMaps_lam).continuousAt
        (Icc_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨δ₀, hδ₀, hClose⟩ := Metric.continuousAt_iff.mp hContAt ε hε
    let s : ℝ := min (1 / 32) (δ₀ / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
    have hs_le : s ≤ 1 / 32 := min_le_left _ _
    have hs_lt_δ : s < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨⟨radialScale v (1 - s), hMaps_lam ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩,
      ⟨radialScale v (1 + s), hMaps_lam ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩⟩
    · rw [hRad_dist v hv_half (1 - s) ⟨by linarith, by linarith⟩]; nlinarith
    · rw [hRad_dist v hv_half (1 - s) ⟨by linarith, by linarith⟩]; nlinarith
    · have hc := hClose (show dist (1 - s) 1 < δ₀ by
        rw [Real.dist_eq, show (1 - s) - 1 = -s by ring, abs_neg, abs_of_pos hs_pos]; exact hs_lt_δ)
      rwa [hRad_one v hv_half] at hc
    · rw [hRad_dist v hv_half (1 + s) ⟨by linarith, by linarith⟩]; nlinarith
    · rw [hRad_dist v hv_half (1 + s) ⟨by linarith, by linarith⟩]; nlinarith
    · have hc := hClose (show dist (1 + s) 1 < δ₀ by
        rw [Real.dist_eq, show (1 + s) - 1 = s by ring, abs_of_pos hs_pos]; exact hs_lt_δ)
      rwa [hRad_one v hv_half] at hc

  have hPolyClosed : ∀ C : PolyCell3, IsClosed (polyCellSet C) := by
    intro C
    induction C with
    | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
        have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hPolyConvex : ∀ C : PolyCell3, Convex ℝ (polyCellSet C) := by
    intro C x hx y hy a b ha hb hab p hp
    dsimp only [polyCellSet, Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hIntStrict : ∀ C : PolyCell3, (∀ p ∈ C, p.1 ≠ 0) →
      interior (polyCellSet C) = {x : R3 | ∀ p ∈ C, inner ℝ p.1 x < p.2} := by
    intro C hNe
    have hOpenStrict : IsOpen {x : R3 | ∀ p ∈ C, inner ℝ p.1 x < p.2} := by
      clear hNe
      induction C with
      | nil =>
          have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
            ext x; simp
          rw [hEq]; exact isOpen_univ
      | cons p ps ih =>
          have hEq : {x : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 x < q.2} =
              {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
            ext x; simp
          rw [hEq]
          exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
    apply Set.Subset.antisymm
    · intro x hx p hp
      obtain ⟨ε, hε, hBall⟩ := hMemIntBall hx
      have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr (hNe p hp)
      let δ : ℝ := ε / (2 * ‖p.1‖)
      have hδ_pos : 0 < δ := div_pos hε (by linarith)
      have hz_ball : x + δ • p.1 ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hmul : δ * ‖p.1‖ = ε / 2 := by
          dsimp only [δ]; field_simp [ne_of_gt hp_pos]
        linarith
      have hz_cell : inner ℝ p.1 (x + δ • p.1) ≤ p.2 := hBall hz_ball p hp
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hz_cell
      have hsq_pos : 0 < δ * ‖p.1‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hp_pos)
      linarith
    · exact interior_maximal (fun x hx p hp => le_of_lt (hx p hp)) hOpenStrict

  have hOpenDenseAvoid : ∀ L : List (R3 × ℝ), (∀ p ∈ L, p.1 ≠ 0) →
      IsOpen {w : R3 | ∀ p ∈ L, inner ℝ p.1 w ≠ p.2} ∧
      Dense {w : R3 | ∀ p ∈ L, inner ℝ p.1 w ≠ p.2} := by
    intro L hNe
    induction L with
    | nil =>
        have hEq : {w : R3 | ∀ p ∈ ([] : List (R3 × ℝ)), inner ℝ p.1 w ≠ p.2} = Set.univ := by
          ext w; simp
        rw [hEq]; exact ⟨isOpen_univ, dense_univ⟩
    | cons p ps ih =>
        have hEq : {w : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 w ≠ q.2} =
            {w : R3 | inner ℝ p.1 w ≠ p.2} ∩ {w : R3 | ∀ q ∈ ps, inner ℝ q.1 w ≠ q.2} := by
          ext w; simp
        rw [hEq]
        obtain ⟨hO_ps, hD_ps⟩ := ih (fun q hq => hNe q (List.mem_cons_of_mem p hq))
        have hO_p : IsOpen {w : R3 | inner ℝ p.1 w ≠ p.2} :=
          isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
        have hD_p : Dense {w : R3 | inner ℝ p.1 w ≠ p.2} := by
          rw [Metric.dense_iff]
          intro x r hr
          by_cases hx : inner ℝ p.1 x = p.2
          · have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr (hNe p List.mem_cons_self)
            let δ : ℝ := r / (2 * ‖p.1‖)
            have hδ_pos : 0 < δ := div_pos hr (by linarith)
            refine ⟨x + δ • p.1, ?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (le_of_lt hδ_pos)]
              have hmul : δ * ‖p.1‖ = r / 2 := by dsimp only [δ]; field_simp [ne_of_gt hp_pos]
              linarith
            · change inner ℝ p.1 (x + δ • p.1) ≠ p.2
              rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
              have hsq_pos : 0 < δ * ‖p.1‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hp_pos)
              linarith
          · exact ⟨x, Metric.mem_ball_self hr, hx⟩
        exact ⟨hO_p.inter hO_ps, hD_p.inter_of_isOpen_left hD_ps hO_p⟩

  let U_core : Set R3 := interior W \ (D_out ∪ D_in)
  have hOpen_Ucore : IsOpen U_core := isOpen_interior.sdiff (hCl_Dout.union hCl_Din)
  have hWcore_sub_cl : W_core ⊆ closure U_core := by
    intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hy_Dout : y ∈ D_out
    · rcases hy_Dout with ⟨u, hu_D, rfl⟩
      have hu_not_gt : ¬ (13 / 32 < plTorusDist u) := fun hgt =>
        hy.1.2 ⟨u, ⟨hSub_1332_12 hu_D, hgt⟩, rfl⟩
      have hu_eq : plTorusDist u = 13 / 32 := le_antisymm (not_lt.mp hu_not_gt) hu_D.1
      obtain ⟨⟨u', hu'_sh, hu'_lo, hu'_lt, hdist⟩, _⟩ :=
        hPerturb_out u (by linarith) (by linarith) ε hε
      refine ⟨β_out0 u', ⟨?_, ?_⟩, by rwa [dist_comm]⟩
      · by_contra hNotInt
        have hBdry : u' ∈ plTorusBdry (1 / 2) :=
          (hProp_βout0 u' hu'_sh).mp ⟨hMaps_βout0 hu'_sh, hNotInt⟩
        change plTorusDist u' = 1 / 2 at hBdry
        linarith
      · rintro (⟨u'', hu''_D, hEq⟩ | hIn_D)
        · have hu'_eq : u' = u'' := hInj_βout0 hu'_sh (hSub_1332_12 hu''_D) hEq.symm
          linarith [hu''_D.1, hu'_eq ▸ hu'_lt]
        · rcases hIn_D with ⟨v'', hv''_D, hEq⟩
          exact Set.disjoint_left.mp hDisj_β0 ⟨u', hu'_sh, rfl⟩
            ⟨v'', hSub_14_1132 hv''_D, hEq⟩
    · by_cases hy_Din : y ∈ D_in
      · rcases hy_Din with ⟨v, hv_D, rfl⟩
        have hv_not_lt : ¬ (plTorusDist v < 11 / 32) := fun hlt =>
          hy.2.2 ⟨v, ⟨hSub_14_1132 hv_D, hlt⟩, rfl⟩
        have hv_eq : plTorusDist v = 11 / 32 := le_antisymm hv_D.2 (not_lt.mp hv_not_lt)
        obtain ⟨_, ⟨v', hv'_sh, hv'_gt, hv'_hi, hdist⟩⟩ :=
          hPerturb_in v (by linarith) (by linarith) ε hε
        refine ⟨β_in0 v', ⟨?_, ?_⟩, by rwa [dist_comm]⟩
        · by_contra hNotInt
          have hBdry : v' ∈ plTorusBdry (1 / 4) :=
            (hProp_βin0 v' hv'_sh).mp ⟨hMaps_βin0 hv'_sh, hNotInt⟩
          change plTorusDist v' = 1 / 4 at hBdry
          linarith
        · rintro (hOut_D | ⟨v'', hv''_D, hEq⟩)
          · rcases hOut_D with ⟨u'', hu''_D, hEq⟩
            exact Set.disjoint_left.mp hDisj_β0 ⟨u'', hSub_1332_12 hu''_D, hEq⟩
              ⟨v', hv'_sh, rfl⟩
          · have hv'_eq : v' = v'' := hInj_βin0 hv'_sh (hSub_14_1132 hv''_D) hEq.symm
            linarith [hv''_D.2, hv'_eq ▸ hv'_gt]
      · have hy_compl : y ∈ (D_out ∪ D_in)ᶜ := fun h => h.elim hy_Dout hy_Din
        obtain ⟨ε₁, hε₁, hBall_compl⟩ :=
          Metric.isOpen_iff.mp (hCl_Dout.union hCl_Din).isOpen_compl y hy_compl
        have hy_W : y ∈ W := hy.1.1
        rw [hPart_W.2.2] at hy_W
        obtain ⟨H, hH_mem, hy_H⟩ := hy_W
        obtain ⟨x₀, hx₀_int⟩ := hPart_W.1 H hH_mem
        have hSub_HW : polyCellSet H ⊆ W := by
          intro z hz; rw [hPart_W.2.2]; exact ⟨H, hH_mem, hz⟩
        let r : ℝ := min ε ε₁
        have hr_pos : 0 < r := lt_min hε hε₁
        let t : ℝ := min (1 / 2) (r / (2 * (‖x₀ - y‖ + 1)))
        have hden_pos : 0 < 2 * (‖x₀ - y‖ + 1) := by linarith [norm_nonneg (x₀ - y)]
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos hden_pos)
        have ht_le : t ≤ 1 / 2 := min_le_left _ _
        let z : R3 := (1 - t) • y + t • x₀
        have hz_intH : z ∈ interior (polyCellSet H) :=
          (hPolyConvex H).combo_self_interior_mem_interior hy_H hx₀_int
            (by linarith) ht_pos (by ring)
        have hdist_yz : dist y z < r := by
          have hsub : y - z = t • (y - x₀) := by
            dsimp only [z]; module
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), norm_sub_rev]
          have ht_bound : t ≤ r / (2 * (‖x₀ - y‖ + 1)) := min_le_right _ _
          have hmul_le : t * ‖x₀ - y‖ ≤ (r / (2 * (‖x₀ - y‖ + 1))) * (‖x₀ - y‖ + 1) := by
            calc t * ‖x₀ - y‖
                ≤ (r / (2 * (‖x₀ - y‖ + 1))) * ‖x₀ - y‖ :=
                  mul_le_mul_of_nonneg_right ht_bound (norm_nonneg _)
              _ ≤ (r / (2 * (‖x₀ - y‖ + 1))) * (‖x₀ - y‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos hr_pos hden_pos))
          have hsimp : (r / (2 * (‖x₀ - y‖ + 1))) * (‖x₀ - y‖ + 1) = r / 2 := by
            have hne : ‖x₀ - y‖ + 1 ≠ 0 := by linarith [norm_nonneg (x₀ - y)]
            field_simp [hne]
          linarith
        have hz_not_D : z ∉ D_out ∪ D_in := by
          apply hBall_compl
          rw [Metric.mem_ball, dist_comm]
          exact lt_of_lt_of_le hdist_yz (min_le_right _ _)
        exact ⟨z, ⟨interior_mono hSub_HW hz_intH, hz_not_D⟩,
          lt_of_lt_of_le hdist_yz (min_le_left _ _)⟩

  have hAllBool : ∀ n : ℕ, (allBoolLists n).Nodup ∧
      (∀ σ : List Bool, σ ∈ allBoolLists n ↔ σ.length = n) := by
    intro n
    induction n with
    | zero =>
        refine ⟨by simp [allBoolLists], fun σ => ?_⟩
        simp [allBoolLists, List.length_eq_zero_iff]
    | succ k ih =>
        obtain ⟨hNodup, hMem⟩ := ih
        have hInjF : Function.Injective (fun bs : List Bool => false :: bs) :=
          fun _ _ h => List.cons.inj h |>.2
        have hInjT : Function.Injective (fun bs : List Bool => true :: bs) :=
          fun _ _ h => List.cons.inj h |>.2
        refine ⟨?_, ?_⟩
        · dsimp only [allBoolLists]
          refine List.nodup_append.mpr ⟨hNodup.map hInjF, hNodup.map hInjT, ?_⟩
          intro x hxF y hyT hxy
          rcases List.mem_map.mp hxF with ⟨a, _, rfl⟩
          rcases List.mem_map.mp hyT with ⟨b, _, rfl⟩
          cases hxy
        · intro σ
          dsimp only [allBoolLists]
          rw [List.mem_append, List.mem_map, List.mem_map]
          constructor
          · rintro (⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩) <;> simp [(hMem bs).mp hbs]
          · intro hlen
            cases σ with
            | nil => simp at hlen
            | cons b bs =>
                have hbs : bs ∈ allBoolLists k := (hMem bs).mpr (by simpa using hlen)
                cases b
                · exact Or.inl ⟨bs, hbs, rfl⟩
                · exact Or.inr ⟨bs, hbs, rfl⟩

  let signPlane : Bool → R3 × ℝ → R3 × ℝ := fun b p =>
    match b with
    | true => p
    | false => (-p.1, -p.2)
  let planes : List (R3 × ℝ) :=
    ((cells_W ++ cells_Dout ++ cells_Din).flatten).filter
      (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
  have hPlanes_ne : ∀ p ∈ planes, p.1 ≠ 0 := by
    intro p hp
    have h := (List.mem_filter.mp hp).2
    simpa using h
  let chamberCell : List Bool → PolyCell3 := fun σ => List.zipWith signPlane σ planes
  have hChamber_ne : ∀ σ : List Bool, ∀ q ∈ chamberCell σ, q.1 ≠ 0 := by
    intro σ q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.getElem_zipWith]
    have hk_p : k < planes.length := by
      rw [List.length_zipWith] at hk
      exact lt_of_lt_of_le hk (min_le_right _ _)
    have hp_ne : (planes[k]'hk_p).1 ≠ 0 := hPlanes_ne _ (List.getElem_mem _)
    cases σ[k]'(lt_of_lt_of_le (by rwa [List.length_zipWith] at hk) (min_le_left _ _))
    · exact neg_ne_zero.mpr hp_ne
    · exact hp_ne
  have hTransferCell : ∀ (H : PolyCell3) (σ : List Bool) (z : R3),
      (∀ p ∈ H, p.1 ≠ 0 → p ∈ planes) →
      σ.length = planes.length →
      z ∈ interior (polyCellSet (chamberCell σ)) →
      z ∈ polyCellSet H →
      polyCellSet (chamberCell σ) ⊆ polyCellSet H := by
    intro H σ z hH_in hσ_len hz_int hz_H x hx p hp
    by_cases hp0 : p.1 = 0
    · have hz_le : inner ℝ p.1 z ≤ p.2 := hz_H p hp
      simpa only [hp0, inner_zero_left] using hz_le
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hH_in p hp hp0)
      have hk_zip : k < (chamberCell σ).length := by
        dsimp only [chamberCell]
        rw [List.length_zipWith, hσ_len, min_self]
        exact hk
      have hStrict_z : ∀ q ∈ chamberCell σ, inner ℝ q.1 z < q.2 := by
        rwa [hIntStrict (chamberCell σ) (hChamber_ne σ)] at hz_int
      have hq_mem : (chamberCell σ)[k]'hk_zip ∈ chamberCell σ := List.getElem_mem _
      have hz_strict := hStrict_z _ hq_mem
      have hx_le := hx _ hq_mem
      have hGet : (chamberCell σ)[k]'hk_zip =
          signPlane (σ[k]'(by omega)) (planes[k]'hk) := List.getElem_zipWith
      rw [hGet] at hz_strict hx_le
      have hz_H_le : inner ℝ (planes[k]'hk).1 z ≤ (planes[k]'hk).2 := hz_H _ hp
      cases hbit : σ[k]'(by omega)
      · rw [hbit] at hz_strict
        dsimp only [signPlane] at hz_strict
        rw [inner_neg_left] at hz_strict
        linarith
      · rw [hbit] at hx_le
        exact hx_le

  let validSigs : List (List Bool) :=
    (allBoolLists planes.length).filter (fun σ =>
      @decide (∃ w, w ∈ interior (polyCellSet (chamberCell σ)) ∧ w ∈ U_core)
        (Classical.propDecidable _))
  let cells_core : List PolyCell3 := validSigs.map chamberCell
  have hPart_core : IsPolyCellPartition W_core cells_core := by
    have hSub_chamber : ∀ σ ∈ validSigs, polyCellSet (chamberCell σ) ⊆ W_core := by
      intro σ hσ
      have hf := List.mem_filter.mp hσ
      have hσ_len : σ.length = planes.length := (hAllBool planes.length).2 σ |>.mp hf.1
      have hw_ex : ∃ w, w ∈ interior (polyCellSet (chamberCell σ)) ∧ w ∈ U_core := by
        simpa using hf.2
      obtain ⟨w, hw_int, hw_U⟩ := hw_ex
      have hw_W : w ∈ W := interior_subset hw_U.1
      rw [hPart_W.2.2] at hw_W
      obtain ⟨H_W, hHW_mem, hw_HW⟩ := hw_W
      have hSubW : polyCellSet (chamberCell σ) ⊆ W := by
        refine Set.Subset.trans (hTransferCell H_W σ w ?_ hσ_len hw_int hw_HW) ?_
        · intro p hp hp0
          exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H_W,
            List.mem_append_left _ (List.mem_append_left _ hHW_mem), hp⟩, by simpa using hp0⟩
        · intro z hz; rw [hPart_W.2.2]; exact ⟨H_W, hHW_mem, hz⟩
      have hIntSub : interior (polyCellSet (chamberCell σ)) ⊆ W_core := by
        intro q hq_int
        have hq_W : q ∈ W := hSubW (interior_subset hq_int)
        have hq_not_Dout : q ∉ D_out := by
          intro hq_D
          dsimp only [D_out] at hq_D
          rw [hPart_Dout.2.2] at hq_D
          obtain ⟨H_D, hHD_mem, hq_HD⟩ := hq_D
          have hw_HD : w ∈ polyCellSet H_D :=
            hTransferCell H_D σ q (fun p hp hp0 =>
              List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H_D,
                List.mem_append_left _ (List.mem_append_right _ hHD_mem), hp⟩,
                by simpa using hp0⟩) hσ_len hq_int hq_HD (interior_subset hw_int)
          have hw_Dout : w ∈ D_out := by
            dsimp only [D_out]; rw [hPart_Dout.2.2]; exact ⟨H_D, hHD_mem, hw_HD⟩
          exact hw_U.2 (Or.inl hw_Dout)
        have hq_not_Din : q ∉ D_in := by
          intro hq_D
          dsimp only [D_in] at hq_D
          rw [hPart_Din.2.2] at hq_D
          obtain ⟨H_D, hHD_mem, hq_HD⟩ := hq_D
          have hw_HD : w ∈ polyCellSet H_D :=
            hTransferCell H_D σ q (fun p hp hp0 =>
              List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H_D,
                List.mem_append_right _ hHD_mem, hp⟩,
                by simpa using hp0⟩) hσ_len hq_int hq_HD (interior_subset hw_int)
          have hw_Din : w ∈ D_in := by
            dsimp only [D_in]; rw [hPart_Din.2.2]; exact ⟨H_D, hHD_mem, hw_HD⟩
          exact hw_U.2 (Or.inr hw_Din)
        refine ⟨⟨hq_W, fun ⟨u, ⟨hu_sh, hu_gt⟩, hEq⟩ => hq_not_Dout ⟨u, ⟨le_of_lt hu_gt, hu_sh.2⟩, hEq⟩⟩,
          ⟨hq_W, fun ⟨v, ⟨hv_sh, hv_lt⟩, hEq⟩ => hq_not_Din ⟨v, ⟨hv_sh.1, le_of_lt hv_lt⟩, hEq⟩⟩⟩
      have hClEq : closure (interior (polyCellSet (chamberCell σ))) = polyCellSet (chamberCell σ) := by
        rw [(hPolyConvex _).closure_interior_eq_closure_of_nonempty_interior ⟨w, hw_int⟩,
          (hPolyClosed _).closure_eq]
      rw [← hClEq]
      exact closure_minimal hIntSub hCl_Wcore
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨σ, hσ, rfl⟩
      have h := (List.mem_filter.mp hσ).2
      have hw_ex : ∃ w, w ∈ interior (polyCellSet (chamberCell σ)) ∧ w ∈ U_core := by
        simpa using h
      obtain ⟨w, hw_int, _⟩ := hw_ex
      exact ⟨w, hw_int⟩
    · intro i j hij
      have hi_v : i.val < validSigs.length := by simpa only [cells_core, List.length_map] using i.isLt
      have hj_v : j.val < validSigs.length := by simpa only [cells_core, List.length_map] using j.isLt
      change Disjoint (interior (polyCellSet ((validSigs.map chamberCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((validSigs.map chamberCell)[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      set σ₁ := validSigs[i.val]'hi_v
      set σ₂ := validSigs[j.val]'hj_v
      have hNodup_v : validSigs.Nodup := ((hAllBool planes.length).1).filter _
      have hσ_ne : σ₁ ≠ σ₂ :=
        (List.Nodup.getElem_inj_iff hNodup_v).not.mpr (Fin.val_ne_of_ne hij)
      have hlen₁ : σ₁.length = planes.length :=
        (hAllBool planes.length).2 σ₁ |>.mp (List.mem_filter.mp (List.getElem_mem _)).1
      have hlen₂ : σ₂.length = planes.length :=
        (hAllBool planes.length).2 σ₂ |>.mp (List.mem_filter.mp (List.getElem_mem _)).1
      have hExDiff : ∃ k : ℕ, ∃ hk : k < planes.length,
          (σ₁[k]'(by omega)) ≠ (σ₂[k]'(by omega)) := by
        by_contra hNoDiff
        apply hσ_ne
        exact List.ext_getElem (by omega) (fun k hk1 hk2 => by
          by_contra hne
          exact hNoDiff ⟨k, by omega, hne⟩)
      obtain ⟨k, hk, hBitNe⟩ := hExDiff
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [hIntStrict _ (hChamber_ne σ₁)] at hx₁
      rw [hIntStrict _ (hChamber_ne σ₂)] at hx₂
      have hk₁ : k < (chamberCell σ₁).length := by
        dsimp only [chamberCell]; rw [List.length_zipWith, hlen₁, min_self]; exact hk
      have hk₂ : k < (chamberCell σ₂).length := by
        dsimp only [chamberCell]; rw [List.length_zipWith, hlen₂, min_self]; exact hk
      have hs₁ := hx₁ _ (List.getElem_mem hk₁)
      have hs₂ := hx₂ _ (List.getElem_mem hk₂)
      have hg₁ : (chamberCell σ₁)[k]'hk₁ = signPlane (σ₁[k]'(by omega)) (planes[k]'hk) :=
        List.getElem_zipWith
      have hg₂ : (chamberCell σ₂)[k]'hk₂ = signPlane (σ₂[k]'(by omega)) (planes[k]'hk) :=
        List.getElem_zipWith
      rw [hg₁] at hs₁
      rw [hg₂] at hs₂
      cases hb₁ : σ₁[k]'(by omega) <;> cases hb₂ : σ₂[k]'(by omega)
      · exact hBitNe (hb₁.trans hb₂.symm)
      · rw [hb₁] at hs₁; rw [hb₂] at hs₂
        dsimp only [signPlane] at hs₁ hs₂; rw [inner_neg_left] at hs₁; linarith
      · rw [hb₁] at hs₁; rw [hb₂] at hs₂
        dsimp only [signPlane] at hs₁ hs₂; rw [inner_neg_left] at hs₂; linarith
      · exact hBitNe (hb₁.trans hb₂.symm)
    · let U_union : Set R3 := {x : R3 | ∃ C ∈ cells_core, x ∈ polyCellSet C}
      have hClosed_Union : IsClosed U_union := by
        have hClosedList : ∀ L : List PolyCell3,
            IsClosed {x : R3 | ∃ C ∈ L, x ∈ polyCellSet C} := by
          intro L
          induction L with
          | nil =>
              have hEq : {x : R3 | ∃ C ∈ ([] : List PolyCell3), x ∈ polyCellSet C} = ∅ := by
                ext x; simp
              rw [hEq]; exact isClosed_empty
          | cons C Cs ih =>
              have hEq : {x : R3 | ∃ C' ∈ C :: Cs, x ∈ polyCellSet C'} =
                  polyCellSet C ∪ {x : R3 | ∃ C' ∈ Cs, x ∈ polyCellSet C'} := by
                ext x; simp
              rw [hEq]; exact (hPolyClosed C).union ih
        exact hClosedList cells_core
      have hSub_Union : U_union ⊆ W_core := by
        rintro x ⟨C, hC, hx⟩
        rcases List.mem_map.mp hC with ⟨σ, hσ, rfl⟩
        exact hSub_chamber σ hσ hx
      have hAvoid_sub : U_core ∩ {w : R3 | ∀ p ∈ planes, inner ℝ p.1 w ≠ p.2} ⊆ U_union := by
        rintro w ⟨hw_U, hw_av⟩
        let σ : List Bool :=
          planes.map (fun p => @decide (inner ℝ p.1 w ≤ p.2) (Classical.propDecidable _))
        have hσ_len : σ.length = planes.length := List.length_map _
        have hw_int : w ∈ interior (polyCellSet (chamberCell σ)) := by
          rw [hIntStrict _ (hChamber_ne σ)]
          intro q hq
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
          have hk_p : k < planes.length := by
            dsimp only [chamberCell] at hk
            rw [List.length_zipWith, hσ_len, min_self] at hk
            exact hk
          rw [List.getElem_zipWith]
          have hσ_k : σ[k]'(by omega) =
              @decide (inner ℝ (planes[k]'hk_p).1 w ≤ (planes[k]'hk_p).2)
                (Classical.propDecidable _) := List.getElem_map _
          rw [hσ_k]
          have hne_k : inner ℝ (planes[k]'hk_p).1 w ≠ (planes[k]'hk_p).2 :=
            hw_av _ (List.getElem_mem _)
          by_cases hle : inner ℝ (planes[k]'hk_p).1 w ≤ (planes[k]'hk_p).2
          · rw [decide_eq_true hle]
            dsimp only [signPlane]
            exact lt_of_le_of_ne hle hne_k
          · rw [decide_eq_false hle]
            dsimp only [signPlane]
            rw [inner_neg_left]
            linarith [not_le.mp hle]
        have hσ_valid : σ ∈ validSigs := by
          refine List.mem_filter.mpr ⟨(hAllBool planes.length).2 σ |>.mpr hσ_len, ?_⟩
          simpa using ⟨w, hw_int, hw_U⟩
        exact ⟨chamberCell σ, List.mem_map.mpr ⟨σ, hσ_valid, rfl⟩, interior_subset hw_int⟩
      obtain ⟨_, hDense_av⟩ := hOpenDenseAvoid planes hPlanes_ne
      have hUcore_sub : U_core ⊆ U_union :=
        Set.Subset.trans (hDense_av.open_subset_closure_inter hOpen_Ucore)
          (closure_minimal hAvoid_sub hClosed_Union)
      exact Set.Subset.antisymm
        (Set.Subset.trans hWcore_sub_cl (closure_minimal hUcore_sub hClosed_Union)) hSub_Union

  have hDisj1 : Disjoint (interior C_out2) (interior W_core) := by
    rw [Set.disjoint_left]
    intro y hy_out2 hy_core
    rcases interior_subset hy_out2 with ⟨u, hu, rfl⟩
    have hy_in_core : β_out0 u ∈ W_core := interior_subset hy_core
    have hu_not_gt : ¬ (13 / 32 < plTorusDist u) := fun hgt =>
      hy_in_core.1.2 ⟨u, ⟨hSub_1332_716 hu, hgt⟩, rfl⟩
    have _ : plTorusDist u = 13 / 32 := le_antisymm (not_lt.mp hu_not_gt) hu.1
    obtain ⟨ε, hε, hBall⟩ := hMemIntBall hy_core
    obtain ⟨_, ⟨u', hu'_sh, hu'_gt, _, hdist⟩⟩ := hPerturb_out u hu.1 hu.2 ε hε
    have hu'_core : β_out0 u' ∈ W_core := hBall hdist
    exact hu'_core.1.2 ⟨u', ⟨hu'_sh, by linarith⟩, rfl⟩
  have hDisj2 : Disjoint (interior (C_out2 ∪ W_core)) (interior C_in2) := by
    rw [Set.disjoint_right]
    intro y hy_in2 hy_union
    rcases interior_subset hy_in2 with ⟨v, hv, rfl⟩
    have hy_not_out2 : β_in0 v ∉ C_out2 := fun ⟨u, hu, hEq⟩ =>
      Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_1332_716 hu, hEq⟩ ⟨v, hSub_516_1132 hv, rfl⟩
    have hy_in_core : β_in0 v ∈ W_core :=
      (interior_subset hy_union).resolve_left hy_not_out2
    have hv_not_lt : ¬ (plTorusDist v < 11 / 32) := fun hlt =>
      hy_in_core.2.2 ⟨v, ⟨hSub_516_1132 hv, hlt⟩, rfl⟩
    have _ : plTorusDist v = 11 / 32 := le_antisymm hv.2 (not_lt.mp hv_not_lt)
    obtain ⟨ε, hε, hBall⟩ := hMemIntBall hy_union
    obtain ⟨⟨v', hv'_sh, _, hv'_lt, hdist⟩, _⟩ := hPerturb_in v hv.1 hv.2 ε hε
    rcases hBall hdist with ⟨u', hu', hEq⟩ | hv'_core
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u', hSub_1332_716 hu', hEq⟩ ⟨v', hv'_sh, rfl⟩
    · exact hv'_core.2.2 ⟨v', ⟨hv'_sh, by linarith⟩, rfl⟩
  let W_mid : Set R3 := (C_out2 ∪ W_core) ∪ C_in2
  have hDisj3 : Disjoint (interior C_out1) (interior W_mid) := by
    rw [Set.disjoint_left]
    intro y hy_out1 hy_mid
    rcases interior_subset hy_out1 with ⟨u, hu, rfl⟩
    have hy_not_in2 : β_out0 u ∉ C_in2 := fun ⟨v, hv, hEq⟩ =>
      Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_716_12 hu, rfl⟩ ⟨v, hSub_516_1132 hv, hEq⟩
    have hy_not_core : β_out0 u ∉ W_core := fun hc =>
      hc.1.2 ⟨u, ⟨hSub_716_12 hu, by linarith [hu.1]⟩, rfl⟩
    have hy_in_out2 : β_out0 u ∈ C_out2 :=
      ((interior_subset hy_mid).resolve_right hy_not_in2).resolve_right hy_not_core
    rcases hy_in_out2 with ⟨u₂, hu₂, hEq₂⟩
    have hu_eq2 : u₂ = u := hInj_βout0 (hSub_1332_716 hu₂) (hSub_716_12 hu) hEq₂
    have hu_bdry : plTorusDist u = 7 / 16 := le_antisymm (hu_eq2 ▸ hu₂.2) hu.1
    obtain ⟨ε, hε, hBall⟩ := hMemIntBall hy_mid
    obtain ⟨_, ⟨u', hu'_sh, hu'_gt, _, hdist⟩⟩ :=
      hPerturb_out u (by linarith) (by linarith) ε hε
    rcases hBall hdist with (⟨u'', hu'', hEq''⟩ | hu'_core) | ⟨v'', hv'', hEq''⟩
    · have hu'_eq : u'' = u' := hInj_βout0 (hSub_1332_716 hu'') hu'_sh hEq''
      linarith [hu''.2, hu'_eq ▸ hu'_gt]
    · exact hu'_core.1.2 ⟨u', ⟨hu'_sh, by linarith⟩, rfl⟩
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u', hu'_sh, rfl⟩ ⟨v'', hSub_516_1132 hv'', hEq''⟩
  have hDisj4 : Disjoint (interior (C_out1 ∪ W_mid)) (interior C_in1) := by
    rw [Set.disjoint_right]
    intro y hy_in1 hy_big
    rcases interior_subset hy_in1 with ⟨v, hv, rfl⟩
    have hy_not_out1 : β_in0 v ∉ C_out1 := fun ⟨u, hu, hEq⟩ =>
      Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_716_12 hu, hEq⟩ ⟨v, hSub_14_516 hv, rfl⟩
    have hy_not_out2 : β_in0 v ∉ C_out2 := fun ⟨u, hu, hEq⟩ =>
      Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_1332_716 hu, hEq⟩ ⟨v, hSub_14_516 hv, rfl⟩
    have hy_not_core : β_in0 v ∉ W_core := fun hc =>
      hc.2.2 ⟨v, ⟨hSub_14_516 hv, by linarith [hv.2]⟩, rfl⟩
    have hy_in_in2 : β_in0 v ∈ C_in2 := by
      rcases interior_subset hy_big with h1 | ((h2 | h3) | h4)
      · exact absurd h1 hy_not_out1
      · exact absurd h2 hy_not_out2
      · exact absurd h3 hy_not_core
      · exact h4
    rcases hy_in_in2 with ⟨v₂, hv₂, hEq₂⟩
    have hv_eq2 : v₂ = v := hInj_βin0 (hSub_516_1132 hv₂) (hSub_14_516 hv) hEq₂
    have hv_bdry : plTorusDist v = 5 / 16 := le_antisymm hv.2 (hv_eq2 ▸ hv₂.1)
    obtain ⟨ε, hε, hBall⟩ := hMemIntBall hy_big
    obtain ⟨⟨v', hv'_sh, _, hv'_lt, hdist⟩, _⟩ :=
      hPerturb_in v (by linarith) (by linarith) ε hε
    rcases hBall hdist with ⟨u'', hu'', hEq''⟩ | ((⟨u'', hu'', hEq''⟩ | hv'_core) | ⟨v'', hv'', hEq''⟩)
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u'', hSub_716_12 hu'', hEq''⟩ ⟨v', hv'_sh, rfl⟩
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u'', hSub_1332_716 hu'', hEq''⟩ ⟨v', hv'_sh, rfl⟩
    · exact hv'_core.2.2 ⟨v', ⟨hv'_sh, by linarith⟩, rfl⟩
    · have hv'_eq : v'' = v' := hInj_βin0 (hSub_516_1132 hv'') hv'_sh hEq''
      linarith [hv''.1, hv'_eq ▸ hv'_lt]

  
  have hDisj_out_in_any : ∀ {y : R3},
      (y ∈ C_out1 ∨ y ∈ C_out2) → (y ∈ C_in1 ∨ y ∈ C_in2) → False := by
    rintro y (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) (⟨v, hv, hEq⟩ | ⟨v, hv, hEq⟩)
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_716_12 hu, rfl⟩ ⟨v, hSub_14_516 hv, hEq⟩
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_716_12 hu, rfl⟩ ⟨v, hSub_516_1132 hv, hEq⟩
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_1332_716 hu, rfl⟩ ⟨v, hSub_14_516 hv, hEq⟩
    · exact Set.disjoint_left.mp hDisj_β0 ⟨u, hSub_1332_716 hu, rfl⟩ ⟨v, hSub_516_1132 hv, hEq⟩

  let Θ_push : R3 → R3 := fun y =>
    if y ∈ C_out2 then β_out0 (𝒮_out (β_out_inv y))
    else if y ∈ C_in2 then β_in0 (𝒮_in (β_in_inv y))
    else y

  have hΘ_out2 : Set.EqOn Θ_push (fun y => β_out0 (𝒮_out (β_out_inv y))) C_out2 := by
    intro y hy; dsimp only [Θ_push]; simp only [hy, ↓reduceIte]
  have hΘ_in2 : Set.EqOn Θ_push (fun y => β_in0 (𝒮_in (β_in_inv y))) C_in2 := by
    intro y hy
    have hnot_out2 : y ∉ C_out2 := fun ho => hDisj_out_in_any (Or.inr ho) (Or.inr hy)
    dsimp only [Θ_push]
    simp only [hnot_out2, hy, ↓reduceIte]
  have hΘ_core : Set.EqOn Θ_push (fun y => y) W_core := by
    intro y hy
    dsimp only [Θ_push]
    split_ifs with ho2 hi2
    · rcases ho2 with ⟨u, hu, rfl⟩
      have hnot_gt : ¬ (13 / 32 < plTorusDist u) := fun hgt =>
        hy.1.2 ⟨u, ⟨hSub_1332_716 hu, hgt⟩, rfl⟩
      have hu_bdry : u ∈ plTorusBdry (13 / 32) := le_antisymm (not_lt.mp hnot_gt) hu.1
      rw [hLeft_βout u (hSub_1332_716 hu), hLo_Sout u hu_bdry,
        hρ_id (13 / 32) ⟨by norm_num, by norm_num⟩ u hu_bdry]
    · rcases hi2 with ⟨v, hv, rfl⟩
      have hnot_lt : ¬ (plTorusDist v < 11 / 32) := fun hlt =>
        hy.2.2 ⟨v, ⟨hSub_516_1132 hv, hlt⟩, rfl⟩
      have hv_bdry : v ∈ plTorusBdry (11 / 32) := le_antisymm hv.2 (not_lt.mp hnot_lt)
      rw [hLeft_βin v (hSub_516_1132 hv), hHi_Sin v hv_bdry,
        hρ_id (11 / 32) ⟨by norm_num, by norm_num⟩ v hv_bdry]
    · rfl

  have hPA_βout_1332 : IsPiecewiseAffineMapOn (plTorusShell (13 / 32) (1 / 2)) β_out0 :=
    hOriToPA (hOriRestShell (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) hOri_βout0)
  have hPA_βin_1132 : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (11 / 32)) β_in0 :=
    hOriToPA (hOriRestShell (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) hOri_βin0)

  have hPA_Θ_out2 : IsPiecewiseAffineMapOn C_out2 (fun y => β_out0 (𝒮_out (β_out_inv y))) :=
    hCompPA hComp_Cout2 (hComp_Shell (13 / 32) (1 / 2) (by norm_num))
      (hCompPA hComp_Cout2 (hComp_Shell (13 / 32) (7 / 16) (by norm_num))
        hPA_inv_out2 hMaps_inv_out2 hPL_Sout.1)
      (hPL_Sout.2.2.1.comp hMaps_inv_out2) hPA_βout_1332
  have hPA_Θ_in2 : IsPiecewiseAffineMapOn C_in2 (fun y => β_in0 (𝒮_in (β_in_inv y))) :=
    hCompPA hComp_Cin2 (hComp_Shell (1 / 4) (11 / 32) (by norm_num))
      (hCompPA hComp_Cin2 (hComp_Shell (5 / 16) (11 / 32) (by norm_num))
        hPA_inv_in2 hMaps_inv_in2 hPL_Sin.1)
      (hPL_Sin.2.2.1.comp hMaps_inv_in2) hPA_βin_1132
  have hPA_id_core : IsPiecewiseAffineMapOn W_core (fun y => y) :=
    ⟨continuousOn_id, cells_core, hPart_core, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩

  have hPA_Θ_12 : IsPiecewiseAffineMapOn (C_out2 ∪ W_core) Θ_push :=
    hPastePA hCl_Cout2 hCl_Wcore hDisj1 hPA_Θ_out2 hPA_id_core hΘ_out2 hΘ_core
  have hPA_Θ : IsPiecewiseAffineMapOn W_mid Θ_push :=
    hPastePA (hCl_Cout2.union hCl_Wcore) hCl_Cin2 hDisj2 hPA_Θ_12 hPA_Θ_in2
      (fun _ _ => rfl) hΘ_in2

  have hMaps_Θ : Set.MapsTo Θ_push W_mid W := by
    rintro y ((hy | hy) | hy)
    · rw [hΘ_out2 hy]
      exact hMaps_βout0 (hSub_1332_12 (hPL_Sout.2.2.1 (hMaps_inv_out2 hy)))
    · rw [hΘ_core hy]
      exact hy.1.1
    · rw [hΘ_in2 hy]
      exact hMaps_βin0 (hSub_14_1132 (hPL_Sin.2.2.1 (hMaps_inv_in2 hy)))

  have hComp_Wmid : IsCompact W_mid := (hComp_Cout2.union hComp_Wcore).union hComp_Cin2
  have hCl_Wmid : IsClosed W_mid := hComp_Wmid.isClosed
  have hPA_mid : IsPiecewiseAffineMapOn W_mid (fun y => ℛ (Φ_PA (Θ_push y))) :=
    hCompPA hComp_Wmid (hComp_Shell (1 / 4) (1 / 2) (by norm_num))
      (hCompPA hComp_Wmid hComp_W hPA_Θ hMaps_Θ hPA_Φ)
      (hMaps_Φ.comp hMaps_Θ) hPL_R.1

  let Φ_col : R3 → R3 := fun y =>
    if y ∈ C_out1 then β_out_inv y
    else if y ∈ C_in1 then β_in_inv y
    else ℛ (Φ_PA (Θ_push y))

  have hΦ_out1 : Set.EqOn Φ_col β_out_inv C_out1 := by
    intro y hy; dsimp only [Φ_col]; simp only [hy, ↓reduceIte]
  have hΦ_in1 : Set.EqOn Φ_col β_in_inv C_in1 := by
    intro y hy
    have hnot_out1 : y ∉ C_out1 := fun ho => hDisj_out_in_any (Or.inl ho) (Or.inl hy)
    dsimp only [Φ_col]
    simp only [hnot_out1, hy, ↓reduceIte]
  have hΦ_mid : Set.EqOn Φ_col (fun y => ℛ (Φ_PA (Θ_push y))) W_mid := by
    intro y hy_mid
    dsimp only [Φ_col]
    split_ifs with ho1 hi1
    · rcases ho1 with ⟨u, hu1, rfl⟩
      have hnot_in2 : β_out0 u ∉ C_in2 := fun hi2 => hDisj_out_in_any (Or.inl ⟨u, hu1, rfl⟩) (Or.inr hi2)
      have hnot_core : β_out0 u ∉ W_core := fun hc =>
        hc.1.2 ⟨u, ⟨hSub_716_12 hu1, by linarith [hu1.1]⟩, rfl⟩
      have ho2 : β_out0 u ∈ C_out2 := (hy_mid.resolve_right hnot_in2).resolve_right hnot_core
      rcases ho2 with ⟨u₂, hu2, hEq⟩
      have hu_eq : u₂ = u := hInj_βout0 (hSub_1332_716 hu2) (hSub_716_12 hu1) hEq
      have hu_bdry : u ∈ plTorusBdry (7 / 16) := le_antisymm (hu_eq ▸ hu2.2) hu1.1
      have hρ_u : ρ_bdry (7 / 16) (1 / 2) u ∈ plTorusBdry (1 / 2) :=
        hρ_maps (7 / 16) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ hu_bdry
      rw [hLeft_βout u (hSub_716_12 hu1), hΘ_out2 ⟨u, hu_eq ▸ hu2, rfl⟩]
      dsimp only
      rw [hLeft_βout u (hSub_716_12 hu1), hHi_Sout u hu_bdry, hInv_out_Φ _ hρ_u,
        hHi_R _ hρ_u,
        hρ_comp (7 / 16) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
          (7 / 16) ⟨by norm_num, by norm_num⟩ u hu_bdry,
        hρ_id (7 / 16) ⟨by norm_num, by norm_num⟩ u hu_bdry]
    · rcases hi1 with ⟨v, hv1, rfl⟩
      have hnot_out2 : β_in0 v ∉ C_out2 := fun ho2 =>
        hDisj_out_in_any (Or.inr ho2) (Or.inl ⟨v, hv1, rfl⟩)
      have hnot_core : β_in0 v ∉ W_core := fun hc =>
        hc.2.2 ⟨v, ⟨hSub_14_516 hv1, by linarith [hv1.2]⟩, rfl⟩
      have hi2 : β_in0 v ∈ C_in2 := by
        rcases hy_mid with (h2 | h3) | h4
        · exact absurd h2 hnot_out2
        · exact absurd h3 hnot_core
        · exact h4
      rcases hi2 with ⟨v₂, hv2, hEq⟩
      have hv_eq : v₂ = v := hInj_βin0 (hSub_516_1132 hv2) (hSub_14_516 hv1) hEq
      have hv_bdry : v ∈ plTorusBdry (5 / 16) := le_antisymm hv1.2 (hv_eq ▸ hv2.1)
      have hρ_v : ρ_bdry (5 / 16) (1 / 4) v ∈ plTorusBdry (1 / 4) :=
        hρ_maps (5 / 16) ⟨by norm_num, by norm_num⟩ (1 / 4) ⟨by norm_num, by norm_num⟩ hv_bdry
      rw [hLeft_βin v (hSub_14_516 hv1), hΘ_in2 ⟨v, hv_eq ▸ hv2, rfl⟩]
      dsimp only
      rw [hLeft_βin v (hSub_14_516 hv1), hLo_Sin v hv_bdry, hInv_in_Φ _ hρ_v,
        hLo_R _ hρ_v,
        hρ_comp (5 / 16) ⟨by norm_num, by norm_num⟩ (1 / 4) ⟨by norm_num, by norm_num⟩
          (5 / 16) ⟨by norm_num, by norm_num⟩ v hv_bdry,
        hρ_id (5 / 16) ⟨by norm_num, by norm_num⟩ v hv_bdry]
    · rfl

  have hPA_Φ_1mid : IsPiecewiseAffineMapOn (C_out1 ∪ W_mid) Φ_col :=
    hPastePA hCl_Cout1 hCl_Wmid hDisj3 hPA_inv_out1 hPA_mid hΦ_out1 hΦ_mid
  have hPA_Φcol : IsPiecewiseAffineMapOn W Φ_col := by
    rw [hUnion_W]
    exact hPastePA (hCl_Cout1.union hCl_Wmid) hCl_Cin1 hDisj4 hPA_Φ_1mid hPA_inv_in1
      (fun _ _ => rfl) hΦ_in1

  have hMaps_Φcol : Set.MapsTo Φ_col W (plTorusShell (1 / 4) (1 / 2)) := by
    intro y hy
    rw [hUnion_W] at hy
    rcases hy with (hy | hy) | hy
    · rw [hΦ_out1 hy]
      have hu := hMaps_inv_out1 hy
      exact ⟨by linarith [hu.1], hu.2⟩
    · rw [hΦ_mid hy]
      have hw := hPL_R.2.2.1 (hMaps_Φ (hMaps_Θ hy))
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rw [hΦ_in1 hy]
      have hv := hMaps_inv_in1 hy
      exact ⟨hv.1, by linarith [hv.2]⟩

  have hInv_col_out : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out0 u) = u := by
    intro u hu
    rw [hΦ_out1 ⟨u, hu, rfl⟩, hLeft_βout u (hSub_716_12 hu)]
  have hInv_col_in : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in0 v) = v := by
    intro v hv
    rw [hΦ_in1 ⟨v, hv, rfl⟩, hLeft_βin v (hSub_14_516 hv)]
  have hMid_Φcol : ∀ y ∈ W,
      y ∉ β_out0 '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in0 '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16) := by
    intro y hy hNoOut hNoIn
    rw [hUnion_W] at hy
    rcases hy with (hy1 | hymid) | hyin1
    · rcases hy1 with ⟨u, hu, rfl⟩
      rw [hInv_col_out u hu]
      have hnot_gt : ¬ (7 / 16 < plTorusDist u) := fun hgt => hNoOut ⟨u, ⟨hu, hgt⟩, rfl⟩
      have hu_eq : plTorusDist u = 7 / 16 := le_antisymm (not_lt.mp hnot_gt) hu.1
      exact ⟨by linarith, by linarith⟩
    · rw [hΦ_mid hymid]
      exact hPL_R.2.2.1 (hMaps_Φ (hMaps_Θ hymid))
    · rcases hyin1 with ⟨v, hv, rfl⟩
      rw [hInv_col_in v hv]
      have hnot_lt : ¬ (plTorusDist v < 5 / 16) := fun hlt => hNoIn ⟨v, ⟨hv, hlt⟩, rfl⟩
      have hv_eq : plTorusDist v = 5 / 16 := le_antisymm hv.2 (not_lt.mp hnot_lt)
      exact ⟨by linarith, by linarith⟩

  
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let D_slide : ℝ × R3 → R3 := fun p =>
    let s := p.1
    let y := p.2
    if y ∈ C_out1 then
      β_out0 ((1 - s) • β_out_inv y + s • π_hi_out (β_out_inv y))
    else if y ∈ C_out2 then
      β_out0 ((1 - s) • β_out_inv y + s • 𝒮_out (β_out_inv y))
    else if y ∈ C_in2 then
      β_in0 ((1 - s) • β_in_inv y + s • 𝒮_in (β_in_inv y))
    else if y ∈ C_in1 then
      β_in0 ((1 - s) • β_in_inv y + s • π_lo_in (β_in_inv y))
    else y

  have hD_out1 : Set.EqOn D_slide
      (fun p : ℝ × R3 => β_out0 ((1 - p.1) • β_out_inv p.2 + p.1 • π_hi_out (β_out_inv p.2)))
      (I ×ˢ C_out1) := by
    intro p hp; dsimp only [D_slide]; simp only [hp.2, ↓reduceIte]
  have hD_out2 : Set.EqOn D_slide
      (fun p : ℝ × R3 => β_out0 ((1 - p.1) • β_out_inv p.2 + p.1 • 𝒮_out (β_out_inv p.2)))
      (I ×ˢ C_out2) := by
    rintro ⟨s, y⟩ ⟨_, hy2⟩
    dsimp only [D_slide]
    split_ifs with hy1
    · rcases hy1 with ⟨u₁, hu₁, rfl⟩
      rcases hy2 with ⟨u₂, hu₂, hEq⟩
      have hu_eq : u₂ = u₁ := hInj_βout0 (hSub_1332_716 hu₂) (hSub_716_12 hu₁) hEq
      have hu_bdry : u₁ ∈ plTorusBdry (7 / 16) := le_antisymm (hu_eq ▸ hu₂.2) hu₁.1
      rw [hLeft_βout u₁ (hSub_716_12 hu₁), hRho_πhi u₁ hu_bdry, ← hHi_Sout u₁ hu_bdry]
    · rfl
  have hD_core : Set.EqOn D_slide (fun p : ℝ × R3 => p.2) (I ×ˢ W_core) := by
    rintro ⟨s, y⟩ ⟨_, hyc⟩
    dsimp only [D_slide]
    split_ifs with ho1 ho2 hi2 hi1
    · rcases ho1 with ⟨u, hu, rfl⟩
      exact absurd (⟨u, ⟨hSub_716_12 hu, by linarith [hu.1]⟩, rfl⟩ : β_out0 u ∈ O_out_cut) hyc.1.2
    · rcases ho2 with ⟨u, hu, rfl⟩
      have hnot_gt : ¬ (13 / 32 < plTorusDist u) := fun hgt =>
        hyc.1.2 ⟨u, ⟨hSub_1332_716 hu, hgt⟩, rfl⟩
      have hu_bdry : u ∈ plTorusBdry (13 / 32) := le_antisymm (not_lt.mp hnot_gt) hu.1
      rw [hLeft_βout u (hSub_1332_716 hu), hLo_Sout u hu_bdry,
        hρ_id (13 / 32) ⟨by norm_num, by norm_num⟩ u hu_bdry,
        show (1 - s) • u + s • u = u by module]
    · rcases hi2 with ⟨v, hv, rfl⟩
      have hnot_lt : ¬ (plTorusDist v < 11 / 32) := fun hlt =>
        hyc.2.2 ⟨v, ⟨hSub_516_1132 hv, hlt⟩, rfl⟩
      have hv_bdry : v ∈ plTorusBdry (11 / 32) := le_antisymm hv.2 (not_lt.mp hnot_lt)
      rw [hLeft_βin v (hSub_516_1132 hv), hHi_Sin v hv_bdry,
        hρ_id (11 / 32) ⟨by norm_num, by norm_num⟩ v hv_bdry,
        show (1 - s) • v + s • v = v by module]
    · rcases hi1 with ⟨v, hv, rfl⟩
      exact absurd (⟨v, ⟨hSub_14_516 hv, by linarith [hv.2]⟩, rfl⟩ : β_in0 v ∈ O_in_cut) hyc.2.2
    · rfl
  have hD_in2 : Set.EqOn D_slide
      (fun p : ℝ × R3 => β_in0 ((1 - p.1) • β_in_inv p.2 + p.1 • 𝒮_in (β_in_inv p.2)))
      (I ×ˢ C_in2) := by
    rintro ⟨s, y⟩ ⟨_, hy2⟩
    have hno1 : y ∉ C_out1 := fun ho1 => hDisj_out_in_any (Or.inl ho1) (Or.inr hy2)
    have hno2 : y ∉ C_out2 := fun ho2 => hDisj_out_in_any (Or.inr ho2) (Or.inr hy2)
    dsimp only [D_slide]
    simp only [hno1, hno2, hy2, ↓reduceIte]
  have hD_in1 : Set.EqOn D_slide
      (fun p : ℝ × R3 => β_in0 ((1 - p.1) • β_in_inv p.2 + p.1 • π_lo_in (β_in_inv p.2)))
      (I ×ˢ C_in1) := by
    rintro ⟨s, y⟩ ⟨_, hy1⟩
    have hno1 : y ∉ C_out1 := fun ho1 => hDisj_out_in_any (Or.inl ho1) (Or.inl hy1)
    have hno2 : y ∉ C_out2 := fun ho2 => hDisj_out_in_any (Or.inr ho2) (Or.inl hy1)
    dsimp only [D_slide]
    simp only [hno1, hno2, ↓reduceIte]
    split_ifs with hy2
    · rcases hy1 with ⟨v₁, hv₁, rfl⟩
      rcases hy2 with ⟨v₂, hv₂, hEq⟩
      have hv_eq : v₂ = v₁ := hInj_βin0 (hSub_516_1132 hv₂) (hSub_14_516 hv₁) hEq
      have hv_bdry : v₁ ∈ plTorusBdry (5 / 16) := le_antisymm hv₁.2 (hv_eq ▸ hv₂.1)
      rw [hLeft_βin v₁ (hSub_14_516 hv₁), hLo_Sin v₁ hv_bdry, ← hRho_πlo v₁ hv_bdry]
    · rfl

  have hProdUnion : ∀ (A B : Set R3), I ×ˢ (A ∪ B) = (I ×ˢ A) ∪ (I ×ˢ B) := by
    intro A B; ext ⟨s, y⟩; simp

  have hCont_D_out1 : ContinuousOn D_slide (I ×ˢ C_out1) := by
    have h1 : ContinuousOn (fun p : ℝ × R3 => β_out_inv p.2) (I ×ˢ C_out1) :=
      hPA_inv_out1.1.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have h2 : ContinuousOn (fun p : ℝ × R3 => π_hi_out (β_out_inv p.2)) (I ×ˢ C_out1) :=
      hPA_πhi.1.comp h1 (fun _ hp => hMaps_inv_out1 hp.2)
    have hseg : ContinuousOn
        (fun p : ℝ × R3 => (1 - p.1) • β_out_inv p.2 + p.1 • π_hi_out (β_out_inv p.2))
        (I ×ˢ C_out1) :=
      ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
        (continuous_fst.continuousOn.smul h2)
    refine (hPA_βout0.1.comp hseg ?_).congr hD_out1
    intro p hp
    exact hSub_716_12 ((hSeg_proj_out _ (hMaps_inv_out1 hp.2) p.1 hp.1).2)
  have hCont_D_out2 : ContinuousOn D_slide (I ×ˢ C_out2) := by
    have h1 : ContinuousOn (fun p : ℝ × R3 => β_out_inv p.2) (I ×ˢ C_out2) :=
      hPA_inv_out2.1.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have h2 : ContinuousOn (fun p : ℝ × R3 => 𝒮_out (β_out_inv p.2)) (I ×ˢ C_out2) :=
      hPL_Sout.1.1.comp h1 (fun _ hp => hMaps_inv_out2 hp.2)
    have hseg : ContinuousOn
        (fun p : ℝ × R3 => (1 - p.1) • β_out_inv p.2 + p.1 • 𝒮_out (β_out_inv p.2))
        (I ×ˢ C_out2) :=
      ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
        (continuous_fst.continuousOn.smul h2)
    refine (hPA_βout0.1.comp hseg ?_).congr hD_out2
    intro p hp
    have hs := hSeg_Sout _ (hMaps_inv_out2 hp.2) p.1 hp.1
    have hmin : min (13 / 32 : ℝ) (13 / 32) = 13 / 32 := min_self _
    have hmax : max (7 / 16 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
    rw [hmin, hmax] at hs
    exact hSub_1332_12 hs
  have hCont_D_core : ContinuousOn D_slide (I ×ˢ W_core) :=
    continuous_snd.continuousOn.congr hD_core
  have hCont_D_in2 : ContinuousOn D_slide (I ×ˢ C_in2) := by
    have h1 : ContinuousOn (fun p : ℝ × R3 => β_in_inv p.2) (I ×ˢ C_in2) :=
      hPA_inv_in2.1.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have h2 : ContinuousOn (fun p : ℝ × R3 => 𝒮_in (β_in_inv p.2)) (I ×ˢ C_in2) :=
      hPL_Sin.1.1.comp h1 (fun _ hp => hMaps_inv_in2 hp.2)
    have hseg : ContinuousOn
        (fun p : ℝ × R3 => (1 - p.1) • β_in_inv p.2 + p.1 • 𝒮_in (β_in_inv p.2))
        (I ×ˢ C_in2) :=
      ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
        (continuous_fst.continuousOn.smul h2)
    refine (hPA_βin0.1.comp hseg ?_).congr hD_in2
    intro p hp
    have hs := hSeg_Sin _ (hMaps_inv_in2 hp.2) p.1 hp.1
    have hmin : min (5 / 16 : ℝ) (1 / 4) = 1 / 4 := min_eq_right (by norm_num)
    have hmax : max (11 / 32 : ℝ) (11 / 32) = 11 / 32 := max_self _
    rw [hmin, hmax] at hs
    exact hSub_14_1132 hs
  have hCont_D_in1 : ContinuousOn D_slide (I ×ˢ C_in1) := by
    have h1 : ContinuousOn (fun p : ℝ × R3 => β_in_inv p.2) (I ×ˢ C_in1) :=
      hPA_inv_in1.1.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have h2 : ContinuousOn (fun p : ℝ × R3 => π_lo_in (β_in_inv p.2)) (I ×ˢ C_in1) :=
      hPA_πlo.1.comp h1 (fun _ hp => hMaps_inv_in1 hp.2)
    have hseg : ContinuousOn
        (fun p : ℝ × R3 => (1 - p.1) • β_in_inv p.2 + p.1 • π_lo_in (β_in_inv p.2))
        (I ×ˢ C_in1) :=
      ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
        (continuous_fst.continuousOn.smul h2)
    refine (hPA_βin0.1.comp hseg ?_).congr hD_in1
    intro p hp
    exact hSub_14_516 ((hSeg_proj_in _ (hMaps_inv_in1 hp.2) p.1 hp.1).1)

  have hCont_D : ContinuousOn D_slide (I ×ˢ W) := by
    have hc1 : ContinuousOn D_slide (I ×ˢ (C_out2 ∪ W_core)) := by
      rw [hProdUnion]
      exact hCont_D_out2.union_of_isClosed hCont_D_core
        (isClosed_Icc.prod hCl_Cout2) (isClosed_Icc.prod hCl_Wcore)
    have hc2 : ContinuousOn D_slide (I ×ˢ W_mid) := by
      dsimp only [W_mid]; rw [hProdUnion]
      exact hc1.union_of_isClosed hCont_D_in2
        (isClosed_Icc.prod (hCl_Cout2.union hCl_Wcore)) (isClosed_Icc.prod hCl_Cin2)
    have hc3 : ContinuousOn D_slide (I ×ˢ (C_out1 ∪ W_mid)) := by
      rw [hProdUnion]
      exact hCont_D_out1.union_of_isClosed hc2
        (isClosed_Icc.prod hCl_Cout1) (isClosed_Icc.prod hCl_Wmid)
    rw [hUnion_W, hProdUnion]
    exact hc3.union_of_isClosed hCont_D_in1
      (isClosed_Icc.prod (hCl_Cout1.union hCl_Wmid)) (isClosed_Icc.prod hCl_Cin1)

  have hMaps_D : Set.MapsTo D_slide (I ×ˢ W) W := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    rw [hUnion_W] at hy
    rcases hy with (hy | ((hy | hy) | hy)) | hy
    · rw [hD_out1 ⟨hs, hy⟩]
      exact hMaps_βout0 (hSub_716_12 ((hSeg_proj_out _ (hMaps_inv_out1 hy) s hs).2))
    · rw [hD_out2 ⟨hs, hy⟩]
      have hseg := hSeg_Sout _ (hMaps_inv_out2 hy) s hs
      rw [show min (13 / 32 : ℝ) (13 / 32) = 13 / 32 from min_self _,
          show max (7 / 16 : ℝ) (1 / 2) = 1 / 2 from max_eq_right (by norm_num)] at hseg
      exact hMaps_βout0 (hSub_1332_12 hseg)
    · rw [hD_core ⟨hs, hy⟩]; exact hy.1.1
    · rw [hD_in2 ⟨hs, hy⟩]
      have hseg := hSeg_Sin _ (hMaps_inv_in2 hy) s hs
      rw [show min (5 / 16 : ℝ) (1 / 4) = 1 / 4 from min_eq_right (by norm_num),
          show max (11 / 32 : ℝ) (11 / 32) = 11 / 32 from max_self _] at hseg
      exact hMaps_βin0 (hSub_14_1132 hseg)
    · rw [hD_in1 ⟨hs, hy⟩]
      exact hMaps_βin0 (hSub_14_516 ((hSeg_proj_in _ (hMaps_inv_in1 hy) s hs).1))

  have hD_zero : ∀ y ∈ W, D_slide (0, y) = y := by
    intro y hy
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    rw [hUnion_W] at hy
    rcases hy with (hy | ((hy | hy) | hy)) | hy
    · rw [hD_out1 ⟨h0, hy⟩]; dsimp only
      rcases hy with ⟨u, hu, rfl⟩
      rw [hLeft_βout u (hSub_716_12 hu)]; simp
    · rw [hD_out2 ⟨h0, hy⟩]; dsimp only
      rcases hy with ⟨u, hu, rfl⟩
      rw [hLeft_βout u (hSub_1332_716 hu)]; simp
    · exact hD_core ⟨h0, hy⟩
    · rw [hD_in2 ⟨h0, hy⟩]; dsimp only
      rcases hy with ⟨v, hv, rfl⟩
      rw [hLeft_βin v (hSub_516_1132 hv)]; simp
    · rw [hD_in1 ⟨h0, hy⟩]; dsimp only
      rcases hy with ⟨v, hv, rfl⟩
      rw [hLeft_βin v (hSub_14_516 hv)]; simp

  have hD_one_mid : ∀ y ∈ W_mid, D_slide (1, y) = Θ_push y := by
    intro y hy
    have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    rcases hy with (hy | hy) | hy
    · rw [hD_out2 ⟨h1, hy⟩, hΘ_out2 hy]; simp
    · rw [hD_core ⟨h1, hy⟩, hΘ_core hy]
    · rw [hD_in2 ⟨h1, hy⟩, hΘ_in2 hy]; simp

  let L_hom : ℝ × R3 → R3 := fun p =>
    if p.1 ≤ 1 / 2 then Φ_PA (D_slide (2 * p.1, p.2))
    else (2 - 2 * p.1) • Φ_PA (D_slide (1, p.2)) + (2 * p.1 - 1) • Φ_col p.2

  have hCont_L : ContinuousOn L_hom (I ×ˢ W) := by
    have hCl_W : IsClosed W := hComp_W.isClosed
    have hSplit : I ×ˢ W = (Set.Icc (0 : ℝ) (1 / 2) ×ˢ W) ∪ (Set.Icc (1 / 2 : ℝ) 1 ×ˢ W) := by
      ext ⟨s, y⟩
      simp only [I, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, hy⟩
        by_cases h : s ≤ 1 / 2
        · exact Or.inl ⟨⟨hs0, h⟩, hy⟩
        · exact Or.inr ⟨⟨by linarith, hs1⟩, hy⟩
      · rintro (⟨⟨hs0, hs1⟩, hy⟩ | ⟨⟨hs0, hs1⟩, hy⟩)
        · exact ⟨⟨hs0, by linarith⟩, hy⟩
        · exact ⟨⟨by linarith, hs1⟩, hy⟩
    have hL1 : ContinuousOn L_hom (Set.Icc (0 : ℝ) (1 / 2) ×ˢ W) := by
      have hMap1 : Set.MapsTo (fun p : ℝ × R3 => (2 * p.1, p.2))
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ W) (I ×ˢ W) :=
        fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
      have hCont1 : ContinuousOn (fun p : ℝ × R3 => Φ_PA (D_slide (2 * p.1, p.2)))
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ W) :=
        hPA_Φ.1.comp (hCont_D.comp
          ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn hMap1)
          (hMaps_D.comp hMap1)
      exact hCont1.congr (fun p hp => by dsimp only [L_hom]; simp only [hp.1.2, ↓reduceIte])
    have hL2 : ContinuousOn L_hom (Set.Icc (1 / 2 : ℝ) 1 ×ˢ W) := by
      have hMap2 : Set.MapsTo (fun p : ℝ × R3 => ((1 : ℝ), p.2))
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ W) (I ×ˢ W) :=
        fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hp.2⟩
      have hContD1 : ContinuousOn (fun p : ℝ × R3 => Φ_PA (D_slide (1, p.2)))
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ W) :=
        hPA_Φ.1.comp (hCont_D.comp (continuous_const.prodMk continuous_snd).continuousOn hMap2)
          (hMaps_D.comp hMap2)
      have hContCol : ContinuousOn (fun p : ℝ × R3 => Φ_col p.2)
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ W) :=
        hPA_Φcol.1.comp continuous_snd.continuousOn (fun _ hp => hp.2)
      have hCont2 : ContinuousOn
          (fun p : ℝ × R3 =>
            (2 - 2 * p.1) • Φ_PA (D_slide (1, p.2)) + (2 * p.1 - 1) • Φ_col p.2)
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ W) :=
        ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul hContD1).add
          (((continuous_const.mul continuous_fst).sub continuous_const).continuousOn.smul hContCol)
      refine hCont2.congr (fun p hp => ?_)
      dsimp only [L_hom]
      split_ifs with hle
      · have hs : p.1 = 1 / 2 := le_antisymm hle hp.1.1
        rw [hs]; norm_num
      · rfl
    rw [hSplit]
    exact hL1.union_of_isClosed hL2 (isClosed_Icc.prod hCl_W) (isClosed_Icc.prod hCl_W)

  have hMaps_L : ∀ s ∈ I, ∀ y ∈ W, L_hom (s, y) ∈ plTorusShell (1 / 4) (1 / 2) := by
    intro s hs y hy
    dsimp only [L_hom]
    split_ifs with hle
    · exact hMaps_Φ (hMaps_D ⟨⟨by linarith [hs.1], by linarith⟩, hy⟩)
    · have h1_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
      let τ : ℝ := 2 * s - 1
      have hτ : τ ∈ I := ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; linarith [hs.2]⟩
      let t : ℝ := 1 - τ
      have ht : t ∈ I := ⟨by dsimp only [t]; linarith [hτ.2], by dsimp only [t]; linarith [hτ.1]⟩
      have hCoef : 2 - 2 * s = 1 - τ := by dsimp only [τ]; ring
      rw [hUnion_W] at hy
      rcases hy with (hy1 | hymid) | hyin1
      · rw [hD_out1 ⟨h1_I, hy1⟩, hΦ_out1 hy1]
        dsimp only
        set u := β_out_inv y
        have hu : u ∈ plTorusShell (7 / 16) (1 / 2) := hMaps_inv_out1 hy1
        have hSimp : (1 - (1 : ℝ)) • u + (1 : ℝ) • π_hi_out u = π_hi_out u := by simp
        rw [hSimp, hInv_out_Φ (π_hi_out u) (hMaps_πhi hu)]
        have hEqSeg : (2 - 2 * s) • π_hi_out u + (2 * s - 1) • u =
            (1 - t) • u + t • π_hi_out u := by
          dsimp only [t, τ]; module
        rw [hEqSeg]
        have hIn := (hSeg_proj_out u hu t ht).2
        exact ⟨by linarith [hIn.1], hIn.2⟩
      · rw [hD_one_mid y hymid, hΦ_mid hymid, hCoef]
        have hw : Φ_PA (Θ_push y) ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φ (hMaps_Θ hymid)
        have hIn := hSeg_R (Φ_PA (Θ_push y)) hw τ hτ
        have hmin : min (1 / 4 : ℝ) (5 / 16) = 1 / 4 := min_eq_left (by norm_num)
        have hmax : max (1 / 2 : ℝ) (7 / 16) = 1 / 2 := max_eq_left (by norm_num)
        rwa [hmin, hmax] at hIn
      · rw [hD_in1 ⟨h1_I, hyin1⟩, hΦ_in1 hyin1]
        dsimp only
        set v := β_in_inv y
        have hv : v ∈ plTorusShell (1 / 4) (5 / 16) := hMaps_inv_in1 hyin1
        have hSimp : (1 - (1 : ℝ)) • v + (1 : ℝ) • π_lo_in v = π_lo_in v := by simp
        rw [hSimp, hInv_in_Φ (π_lo_in v) (hMaps_πlo hv)]
        have hEqSeg : (2 - 2 * s) • π_lo_in v + (2 * s - 1) • v =
            (1 - t) • v + t • π_lo_in v := by
          dsimp only [t, τ]; module
        rw [hEqSeg]
        have hIn := (hSeg_proj_in v hv t ht).1
        exact ⟨hIn.1, by linarith [hIn.2]⟩

  have hL_zero : ∀ y ∈ W, L_hom (0, y) = Φ_PA y := by
    intro y hy
    dsimp only [L_hom]
    have h0le : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h0le, ↓reduceIte, mul_zero, hD_zero y hy]
  have hL_one : ∀ y : R3, L_hom (1, y) = Φ_col y := by
    intro y
    dsimp only [L_hom]
    have h1nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [h1nle, ↓reduceIte]
    norm_num

  refine ⟨Φ_col, hPA_Φcol, hMaps_Φcol, hInv_col_out, hInv_col_in, hMid_Φcol, ?_⟩
  intro γ hCont_γ hClosed_γ hMaps_γ hNull_col
  obtain ⟨H_col, hCont_Hc, hMaps_Hc, hEnd_Hc, hLoop_Hc⟩ := hNull_col
  have hγ0_W : γ 0 ∈ W := hMaps_γ ⟨le_rfl, zero_le_one⟩

  let H_PA : ℝ × ℝ → R3 := fun q =>
    if q.1 ≤ 1 / 4 then L_hom (4 * q.1, γ q.2)
    else if q.1 ≤ 3 / 4 then H_col (2 * q.1 - 1 / 2, q.2)
    else L_hom (4 - 4 * q.1, γ 0)

  have hCont_HPA : ContinuousOn H_PA (I ×ˢ I) := by
    have hSplit1 : I ×ˢ I =
        (Set.Icc (0 : ℝ) (1 / 4) ×ˢ I) ∪
          ((Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ I) ∪ (Set.Icc (3 / 4 : ℝ) 1 ×ˢ I)) := by
      ext ⟨s, t⟩
      simp only [I, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        by_cases h1 : s ≤ 1 / 4
        · exact Or.inl ⟨⟨hs0, h1⟩, ht⟩
        · by_cases h2 : s ≤ 3 / 4
          · exact Or.inr (Or.inl ⟨⟨by linarith, h2⟩, ht⟩)
          · exact Or.inr (Or.inr ⟨⟨by linarith, hs1⟩, ht⟩)
      · rintro (⟨⟨hs0, hs1⟩, ht⟩ | (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩))
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
    have hC1 : ContinuousOn H_PA (Set.Icc (0 : ℝ) (1 / 4) ×ˢ I) := by
      have hM1 : Set.MapsTo (fun q : ℝ × ℝ => (4 * q.1, γ q.2))
          (Set.Icc (0 : ℝ) (1 / 4) ×ˢ I) (I ×ˢ W) :=
        fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hMaps_γ hq.2⟩
      have hCont1 : ContinuousOn (fun q : ℝ × ℝ => L_hom (4 * q.1, γ q.2))
          (Set.Icc (0 : ℝ) (1 / 4) ×ˢ I) :=
        hCont_L.comp (((continuous_const.mul continuous_fst).continuousOn).prodMk
          (hCont_γ.comp continuous_snd.continuousOn (fun _ hq => hq.2))) hM1
      exact hCont1.congr (fun q hq => by dsimp only [H_PA]; simp only [hq.1.2, ↓reduceIte])
    have hC2 : ContinuousOn H_PA (Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ I) := by
      have hM2 : Set.MapsTo (fun q : ℝ × ℝ => (2 * q.1 - 1 / 2, q.2))
          (Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ I) (I ×ˢ I) :=
        fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
      have hCont2 : ContinuousOn (fun q : ℝ × ℝ => H_col (2 * q.1 - 1 / 2, q.2))
          (Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ I) :=
        hCont_Hc.comp
          (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd).continuousOn
          hM2
      refine hCont2.congr (fun q hq => ?_)
      dsimp only [H_PA]
      split_ifs with hle1 hle2
      · have hs : q.1 = 1 / 4 := le_antisymm hle1 hq.1.1
        rw [hs]
        norm_num
        rw [hL_one (γ q.2)]
        exact ((hEnd_Hc q.2 hq.2).1).symm
      · rfl
      · exact absurd hq.1.2 hle2
    have hC3 : ContinuousOn H_PA (Set.Icc (3 / 4 : ℝ) 1 ×ˢ I) := by
      have hM3 : Set.MapsTo (fun q : ℝ × ℝ => (4 - 4 * q.1, γ 0))
          (Set.Icc (3 / 4 : ℝ) 1 ×ˢ I) (I ×ˢ W) :=
        fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hγ0_W⟩
      have hCont3 : ContinuousOn (fun q : ℝ × ℝ => L_hom (4 - 4 * q.1, γ 0))
          (Set.Icc (3 / 4 : ℝ) 1 ×ˢ I) :=
        hCont_L.comp
          ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_const).continuousOn
          hM3
      refine hCont3.congr (fun q hq => ?_)
      dsimp only [H_PA]
      have hnot1 : ¬ (q.1 ≤ 1 / 4) := by linarith [hq.1.1]
      simp only [hnot1, ↓reduceIte]
      split_ifs with hle2
      · have hs : q.1 = 3 / 4 := le_antisymm hle2 hq.1.1
        rw [hs]
        norm_num
        rw [hL_one (γ 0)]
        exact (hEnd_Hc q.2 hq.2).2
      · rfl
    have hC23 : ContinuousOn H_PA
        ((Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ I) ∪ (Set.Icc (3 / 4 : ℝ) 1 ×ˢ I)) :=
      hC2.union_of_isClosed hC3 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    rw [hSplit1]
    exact hC1.union_of_isClosed hC23 (isClosed_Icc.prod isClosed_Icc)
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))

  apply hLoopReflect γ hCont_γ hClosed_γ hMaps_γ
  refine ⟨H_PA, hCont_HPA, ?_, ?_, ?_⟩
  · intro s hs t ht
    dsimp only [H_PA]
    split_ifs with h1 h2
    · exact hMaps_L (4 * s) ⟨by linarith [hs.1], by linarith⟩ (γ t) (hMaps_γ ht)
    · exact hMaps_Hc (2 * s - 1 / 2) ⟨by linarith, by linarith⟩ t ht
    · exact hMaps_L (4 - 4 * s) ⟨by linarith [hs.2], by linarith⟩ (γ 0) hγ0_W
  · intro t ht
    constructor
    · dsimp only [H_PA]
      have h0le : (0 : ℝ) ≤ 1 / 4 := by norm_num
      simp only [h0le, ↓reduceIte, mul_zero, hL_zero (γ t) (hMaps_γ ht)]
      rfl
    · dsimp only [H_PA]
      have h1a : ¬ ((1 : ℝ) ≤ 1 / 4) := by norm_num
      have h1b : ¬ ((1 : ℝ) ≤ 3 / 4) := by norm_num
      simp only [h1a, h1b, ↓reduceIte]
      have h4 : (4 : ℝ) - 4 * 1 = 0 := by norm_num
      rw [h4, hL_zero (γ 0) hγ0_W]
      rfl
  · intro s hs
    dsimp only [H_PA]
    split_ifs with h1 h2
    · rw [hClosed_γ]
    · exact hLoop_Hc (2 * s - 1 / 2) ⟨by linarith, by linarith⟩
    · rfl


theorem shell_internal_collars_and_orientation_match (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in Φ_PA : R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub))
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hPreconn_W : IsPreconnected (V_out \ O_sub))
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hPA_Φ : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_PA)
    (hMaps_Φ : Set.MapsTo Φ_PA (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hProp_out_Φ : ∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 2) ↔ y ∈ V_out \ O_in)
    (hProp_in_Φ : ∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 4) ↔ y ∈ N_in \ O_sub)
    (hInv_out_Φ : ∀ u ∈ plTorusBdry (1 / 2), Φ_PA (b_out u) = u)
    (hInv_in_Φ : ∀ v ∈ plTorusBdry (1 / 4), Φ_PA (b_in v) = v)
    (hLoopReflect : ∀ γ : ℝ → R3,
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (V_out \ O_sub) →
      IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_PA ∘ γ) →
      IsNullhomotopicLoopIn (V_out \ O_sub) γ) :
    ∃ (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3),
      (σ_ori = 1 ∨ σ_ori = -1) ∧
      IsPLManifoldWithBdry3 (V_out \ O_sub) ∧
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out ∧
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) ∧
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) ∧
      (∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u) ∧
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in) ∧
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in ∧
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) ∧
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) ∧
      (∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v) ∧
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4)) ∧
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in) ∧
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) ∧
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col ∧
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) ∧
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) ∧
      (∀ y ∈ V_out \ O_sub,
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
        Φ_col y ∈ plTorusShell (5 / 16) (7 / 16)) ∧
      (∀ γ : ℝ → R3,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (V_out \ O_sub) →
        IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_col ∘ γ) →
        IsNullhomotopicLoopIn (V_out \ O_sub) γ) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hComp_Torus : ∀ r : ℝ, 0 ≤ r → IsCompact (plSolidTorus r) := by
    intro r hr
    have hClosed : IsClosed (plSolidTorus r) :=
      isClosed_le hCont_dist continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * (2 + r))) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ r := hx
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ r := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ r := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 2 + r := by linarith [(abs_le.mp h1).2]
    have hx0 : |x 0| ≤ 2 + r := le_trans (le_max_left _ _) hm
    have hx1 : |x 1| ≤ 2 + r := le_trans (le_max_right _ _) hm
    have hx2 : |x 2| ≤ 2 + r := by linarith
    have hsq0 : |x 0| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]
  have hComp_Shell : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → IsCompact (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₂
    have hClosed : IsClosed (plTorusShell r₁ r₂) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    exact IsCompact.of_isClosed_subset (hComp_Torus r₂ hr₂) hClosed (fun _ hx => hx.2)
  have hComp_W : IsCompact (V_out \ O_sub) := hComp_V.diff hOpen_Osub
  have hComp_Nin : IsCompact N_in := by
    rw [← hImg_in]
    exact (hComp_Torus (1 / 4) (by norm_num)).image_of_continuousOn hPA_in.1
  have hClosed_Nin : IsClosed N_in := hComp_Nin.isClosed
  have hOpen_Nin_c : IsOpen (N_inᶜ) := hClosed_Nin.isOpen_compl
  have hOpenTorus_in : b_in '' plOpenSolidTorus (1 / 4) ⊆ O_sub := by
    rintro y ⟨w, hw, rfl⟩
    have hd_lt : plTorusDist w < 1 / 4 := hw
    have hw_sol : w ∈ plSolidTorus (1 / 4) := le_of_lt hd_lt
    have hy_Nin : b_in w ∈ N_in := by
      rw [← hImg_in]
      exact Set.mem_image_of_mem _ hw_sol
    by_contra hy_not_sub
    have hy_bdry : b_in w ∈ N_in \ O_sub := ⟨hy_Nin, hy_not_sub⟩
    rw [hBdry_in] at hy_bdry
    rcases hy_bdry with ⟨v, hv, hEq⟩
    have hd_eq : plTorusDist v = 1 / 4 := hv
    have hv_sol : v ∈ plSolidTorus (1 / 4) := le_of_eq hd_eq
    have hwv : w = v := hInj_in hw_sol hv_sol hEq.symm
    rw [hwv, hd_eq] at hd_lt
    linarith
  have hBdry_iso_out :
      N_inᶜ ∩ ((V_out \ O_sub) \ interior (V_out \ O_sub)) = V_out \ O_in := by
    rw [hFr_W]
    ext y
    constructor
    · rintro ⟨hy_not_Nin, hy_out | hy_in⟩
      · exact hy_out
      · exact absurd hy_in.1 hy_not_Nin
    · intro hy_out
      exact ⟨fun hy_Nin => hy_out.2 (hSub_Nin hy_Nin), Or.inl hy_out⟩
  have hBdry_iso_in :
      O_in ∩ ((V_out \ O_sub) \ interior (V_out \ O_sub)) = N_in \ O_sub := by
    rw [hFr_W]
    ext y
    constructor
    · rintro ⟨hy_Oin, hy_out | hy_in⟩
      · exact absurd hy_Oin hy_out.2
      · exact hy_in
    · intro hy_in
      exact ⟨hSub_Nin hy_in.1, Or.inr hy_in⟩
  have hOriToPA : ∀ {σ : ℝ} {X : Set R3} {F : R3 → R3},
      HasOrientedPAOn σ X F → IsPiecewiseAffineMapOn X F := by
    rintro σ X F ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩

  
  have hTK : OrientedPAShellToolkitProp := oriented_pa_and_model_shell_toolkit
  obtain ⟨hOriComp, _, _, hOriRestShell, hOriRestTorus, hConstShell, hConstTorus,
      ρ_bdry, hρ_id, hρ_comp, hρ_maps, _, hRescaleNeg, _, _⟩ := id hTK
  obtain ⟨σ_out, hσ_out, hOri_out34⟩ :=
    hConstShell b_out (by norm_num) (by norm_num) (by norm_num) hPA_out hInj_out
  obtain ⟨σ_in, hσ_in, hOri_in14⟩ := hConstTorus b_in hPA_in hInj_in
  have hSignEq : σ_out = σ_in :=
    shell_retraction_1d_sign_match V_out O_in N_in O_sub cells_W σ_out σ_in b_out b_in Φ_PA
      hComp_W hInt_W hFr_W hPart_W hσ_out hσ_in
      hOri_out34 hInj_out hBdry_out hDisj_out
      hOri_in14 hInj_in hImg_in hBdry_in hOpenTorus_in
      hPA_Φ hMaps_Φ hProp_out_Φ hProp_in_Φ hInv_out_Φ hInv_in_Φ
  let σ_ori : ℝ := σ_out
  have hσ_ori : σ_ori = 1 ∨ σ_ori = -1 := hσ_out
  have hOri_in14' : HasOrientedPAOn σ_ori (plSolidTorus (1 / 4)) b_in := by
    dsimp only [σ_ori]
    rwa [hSignEq]

  
  have hSub_58_34 : plTorusShell (1 / 2) (5 / 8) ⊆ plTorusShell (1 / 2) (3 / 4) :=
    fun _ hu => ⟨hu.1, by linarith [hu.2]⟩
  have hOri_out58 : HasOrientedPAOn σ_ori (plTorusShell (1 / 2) (5 / 8)) b_out :=
    hOriRestShell (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) hOri_out34
  have hPA_out58 : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) b_out :=
    hOriToPA hOri_out58
  have hInj_out58 : Set.InjOn b_out (plTorusShell (1 / 2) (5 / 8)) :=
    hInj_out.mono hSub_58_34
  have hBdry_ext_out :
      N_inᶜ ∩ ((V_out \ O_sub) \ interior (V_out \ O_sub)) = b_out '' plTorusBdry (1 / 2) :=
    hBdry_iso_out.trans hBdry_out
  have hDisj_ext_out :
      Disjoint (V_out \ O_sub) (b_out '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2))) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨u, hu, rfl⟩
    exact Set.disjoint_left.mp hDisj_out hy.1 (Set.mem_image_of_mem _ ⟨hSub_58_34 hu.1, hu.2⟩)

  obtain ⟨ℱ₁, ℱ₁_inv, hOri_ℱ₁, _, hPL_ℱ₁, hDist_ℱ₁, hℱ₁_lo, _⟩ :=
    hRescaleNeg (1 / 2) (5 / 8) (1 / 8) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b_ext_in : R3 → R3 := fun u => b_in (ℱ₁ u)
  have hOri_in18 : HasOrientedPAOn σ_ori (plTorusShell (1 / 8) (1 / 4)) b_in :=
    hOriRestTorus hOri_in14'
  have hOri_ext_in : HasOrientedPAOn (-σ_ori) (plTorusShell (1 / 2) (5 / 8)) b_ext_in := by
    have hRaw := hOriComp hOri_ℱ₁ hOri_in18 hPL_ℱ₁.2.2.1
    simpa only [neg_one_mul] using hRaw
  have hPA_ext_in : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) b_ext_in :=
    hOriToPA hOri_ext_in
  have hInj_ext_in : Set.InjOn b_ext_in (plTorusShell (1 / 2) (5 / 8)) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hℱ₁_u₁ : ℱ₁ u₁ ∈ plSolidTorus (1 / 4) := (hPL_ℱ₁.2.2.1 hu₁).2
    have hℱ₁_u₂ : ℱ₁ u₂ ∈ plSolidTorus (1 / 4) := (hPL_ℱ₁.2.2.1 hu₂).2
    have hℱeq : ℱ₁ u₁ = ℱ₁ u₂ := hInj_in hℱ₁_u₁ hℱ₁_u₂ hEq
    calc u₁ = ℱ₁_inv (ℱ₁ u₁) := (hPL_ℱ₁.2.2.2.2.1 u₁ hu₁).symm
      _ = ℱ₁_inv (ℱ₁ u₂) := by rw [hℱeq]
      _ = u₂ := hPL_ℱ₁.2.2.2.2.1 u₂ hu₂
  have hImg_ℱ₁_bdry : ℱ₁ '' plTorusBdry (1 / 2) = plTorusBdry (1 / 4) := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hℱ₁_lo u hu]
      exact hρ_maps (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 4) ⟨by norm_num, by norm_num⟩ hu
    · intro hv
      let u : R3 := ρ_bdry (1 / 4) (1 / 2) v
      have hu : u ∈ plTorusBdry (1 / 2) :=
        hρ_maps (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ hv
      refine ⟨u, hu, ?_⟩
      rw [hℱ₁_lo u hu]
      dsimp only [u]
      rw [hρ_comp (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
        (1 / 4) ⟨by norm_num, by norm_num⟩ v hv,
        hρ_id (1 / 4) ⟨by norm_num, by norm_num⟩ v hv]
  have hBdry_ext_in_eq : b_ext_in '' plTorusBdry (1 / 2) = N_in \ O_sub := by
    dsimp only [b_ext_in]
    rw [← Set.image_image, hImg_ℱ₁_bdry, ← hBdry_in]
  have hBdry_ext_in :
      O_in ∩ ((V_out \ O_sub) \ interior (V_out \ O_sub)) = b_ext_in '' plTorusBdry (1 / 2) :=
    hBdry_iso_in.trans hBdry_ext_in_eq.symm
  have hDisj_ext_in :
      Disjoint (V_out \ O_sub)
        (b_ext_in '' (plTorusShell (1 / 2) (5 / 8) \ plTorusBdry (1 / 2))) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨u, ⟨hu_shell, hu_not_bdry⟩, rfl⟩
    have hu_gt : 1 / 2 < plTorusDist u := lt_of_le_of_ne hu_shell.1 (Ne.symm hu_not_bdry)
    have hDist : plTorusDist (ℱ₁ u) < 1 / 4 := by
      rw [hDist_ℱ₁ u hu_shell]
      linarith
    exact hy.2 (hOpenTorus_in (Set.mem_image_of_mem _ hDist))

  
  have hCharts_out :
      HasSmallCubeBdryChartsOn (V_out \ O_sub) (N_inᶜ) (b_out '' plTorusBdry (1 / 2)) :=
    external_collared_torus_bdry_charts (V_out \ O_sub) (N_inᶜ) cells_W b_out
      hComp_W hOpen_Nin_c hPart_W hPA_out58 hInj_out58 hBdry_ext_out hDisj_ext_out
  have hCharts_in :
      HasSmallCubeBdryChartsOn (V_out \ O_sub) O_in (b_ext_in '' plTorusBdry (1 / 2)) :=
    external_collared_torus_bdry_charts (V_out \ O_sub) O_in cells_W b_ext_in
      hComp_W hOpen_Oin hPart_W hPA_ext_in hInj_ext_in hBdry_ext_in hDisj_ext_in
  have hOpenCubeAt : ∀ (y₀ : R3) {ρ : ℝ}, 0 < ρ →
      y₀ ∈ interior {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} := by
    intro y₀ ρ hρ
    refine mem_interior.mpr ⟨{y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ},
      fun y hy i => le_of_lt (hy i), ?_, ?_⟩
    · have hEq : {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} =
          ⋂ i : Fin 3, {y : R3 | |y i - y₀ i| < ρ} := by
        ext y; simp
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
    · intro i
      simp [hρ]
  have hMan_W : IsPLManifoldWithBdry3 (V_out \ O_sub) := by
    intro y₀ hy₀
    rw [hFr_W] at hy₀
    rcases hy₀ with hy₀_out | hy₀_in
    · rw [hBdry_out] at hy₀_out
      obtain ⟨ρ, φ, φ_inv, hρ, _, _, hPL, _, _, hInter⟩ :=
        hCharts_out y₀ hy₀_out 1 zero_lt_one
      exact ⟨{y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}, φ, φ_inv, hOpenCubeAt y₀ hρ, hPL, hInter⟩
    · rw [← hBdry_ext_in_eq] at hy₀_in
      obtain ⟨ρ, φ, φ_inv, hρ, _, _, hPL, _, _, hInter⟩ :=
        hCharts_in y₀ hy₀_in 1 zero_lt_one
      exact ⟨{y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}, φ, φ_inv, hOpenCubeAt y₀ hρ, hPL, hInter⟩

  
  obtain ⟨β_out0, hOri_βout0, hInj_βout0, hImg_βout0, hEq_βout0, hProp_βout0, hRem_βout0⟩ :=
    connelly_pl_internal_collar_from_external hTK (V_out \ O_sub) (N_inᶜ) cells_W σ_ori b_out
      hComp_W hOpen_Nin_c hPart_W hσ_ori hOri_out58 hInj_out58
      hBdry_ext_out hDisj_ext_out hCharts_out

  let K_out : Set R3 := β_out0 '' plTorusShell (3 / 8) (1 / 2)
  have hClosed_Kout : IsClosed K_out :=
    ((hComp_Shell (3 / 8) (1 / 2) (by norm_num)).image_of_continuousOn hOri_βout0.1).isClosed
  let O_sup_in : Set R3 := O_in \ K_out
  have hOpen_Osup_in : IsOpen O_sup_in := hOpen_Oin.sdiff hClosed_Kout
  have hNin_sub_Osup_in : N_in ⊆ O_sup_in := by
    intro y hy
    exact ⟨hSub_Nin hy, fun hy_K => (hImg_βout0 hy_K).2 hy⟩
  have hBdry_ext_in' :
      O_sup_in ∩ ((V_out \ O_sub) \ interior (V_out \ O_sub)) = b_ext_in '' plTorusBdry (1 / 2) := by
    rw [hFr_W, hBdry_ext_in_eq]
    ext y
    constructor
    · rintro ⟨hy_sup, hy_out | hy_in⟩
      · exact absurd hy_sup.1 hy_out.2
      · exact hy_in
    · intro hy_in
      exact ⟨hNin_sub_Osup_in hy_in.1, Or.inr hy_in⟩
  have hCharts_in' :
      HasSmallCubeBdryChartsOn (V_out \ O_sub) O_sup_in (b_ext_in '' plTorusBdry (1 / 2)) := by
    intro y₀ hy₀ R₀ hR₀
    have hy₀_Nin : y₀ ∈ N_in \ O_sub := by rwa [← hBdry_ext_in_eq]
    have hy₀_sup : y₀ ∈ O_sup_in := hNin_sub_Osup_in hy₀_Nin.1
    obtain ⟨ε, hε, hBall_sup⟩ := Metric.isOpen_iff.mp hOpen_Osup_in y₀ hy₀_sup
    obtain ⟨ρ, φ, φ_inv, hρ, hρ_lt, _, hPL, hφ0, hφ_open, hInter⟩ :=
      hCharts_in y₀ hy₀ (min R₀ (ε / 3)) (lt_min hR₀ (by linarith))
    have hρ_R₀ : ρ < R₀ := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_ε : ρ < ε / 3 := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    refine ⟨ρ, φ, φ_inv, hρ, hρ_R₀, ?_, hPL, hφ0, hφ_open, hInter⟩
    intro y hy
    apply hBall_sup
    rw [Metric.mem_ball, dist_eq_norm]
    have h0 : |y 0 - y₀ 0| ≤ ρ := hy 0
    have h1 : |y 1 - y₀ 1| ≤ ρ := hy 1
    have h2 : |y 2 - y₀ 2| ≤ ρ := hy 2
    have hsq0 : |y 0 - y₀ 0| ^ 2 ≤ ρ ^ 2 := by nlinarith [abs_nonneg (y 0 - y₀ 0)]
    have hsq1 : |y 1 - y₀ 1| ^ 2 ≤ ρ ^ 2 := by nlinarith [abs_nonneg (y 1 - y₀ 1)]
    have hsq2 : |y 2 - y₀ 2| ^ 2 ≤ ρ ^ 2 := by nlinarith [abs_nonneg (y 2 - y₀ 2)]
    have hnorm_sq : ‖y - y₀‖ ^ 2 = ∑ i : Fin 3, ‖(y - y₀).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - y₀)
    rw [Fin.sum_univ_three] at hnorm_sq
    have hd0 : ‖(y - y₀).ofLp 0‖ ^ 2 = |y 0 - y₀ 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hd1 : ‖(y - y₀).ofLp 1‖ ^ 2 = |y 1 - y₀ 1| ^ 2 := by simp [Real.norm_eq_abs]
    have hd2 : ‖(y - y₀).ofLp 2‖ ^ 2 = |y 2 - y₀ 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hnorm_le : ‖y - y₀‖ ≤ 2 * ρ := by nlinarith [norm_nonneg (y - y₀)]
    linarith

  have hNegσ : -σ_ori = 1 ∨ -σ_ori = -1 := by
    rcases hσ_ori with h1 | hm1
    · right; linarith
    · left; linarith
  obtain ⟨γ_int_in, hOri_γin, hInj_γin, hImg_γin, hEq_γin, hProp_γin, hRem_γin⟩ :=
    connelly_pl_internal_collar_from_external hTK (V_out \ O_sub) O_sup_in cells_W (-σ_ori) b_ext_in
      hComp_W hOpen_Osup_in hPart_W hNegσ hOri_ext_in hInj_ext_in
      hBdry_ext_in' hDisj_ext_in hCharts_in'

  obtain ⟨ℱ₂, ℱ₂_inv, hOri_ℱ₂, _, hPL_ℱ₂, hDist_ℱ₂, hℱ₂_lo, _⟩ :=
    hRescaleNeg (1 / 4) (3 / 8) (3 / 8) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let β_in0 : R3 → R3 := fun v => γ_int_in (ℱ₂ v)
  have hOri_βin0 : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (3 / 8)) β_in0 := by
    have hRaw := hOriComp hOri_ℱ₂ hOri_γin hPL_ℱ₂.2.2.1
    have hMul : (-1 : ℝ) * (-σ_ori) = σ_ori := by ring
    rwa [hMul] at hRaw
  have hInj_βin0 : Set.InjOn β_in0 (plTorusShell (1 / 4) (3 / 8)) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    have hℱeq : ℱ₂ v₁ = ℱ₂ v₂ := hInj_γin (hPL_ℱ₂.2.2.1 hv₁) (hPL_ℱ₂.2.2.1 hv₂) hEq
    calc v₁ = ℱ₂_inv (ℱ₂ v₁) := (hPL_ℱ₂.2.2.2.2.1 v₁ hv₁).symm
      _ = ℱ₂_inv (ℱ₂ v₂) := by rw [hℱeq]
      _ = v₂ := hPL_ℱ₂.2.2.2.2.1 v₂ hv₂
  have hImg_βin0 : β_in0 '' plTorusShell (1 / 4) (3 / 8) ⊆ (V_out \ O_sub) ∩ O_sup_in := by
    rintro y ⟨v, hv, rfl⟩
    exact hImg_γin (Set.mem_image_of_mem _ (hPL_ℱ₂.2.2.1 hv))
  have hEq_βin0 : ∀ v ∈ plTorusBdry (1 / 4), β_in0 v = b_in v := by
    intro v hv
    dsimp only [β_in0]
    have hℱ₂v_bdry : ℱ₂ v ∈ plTorusBdry (1 / 2) := by
      rw [hℱ₂_lo v hv]
      exact hρ_maps (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ hv
    rw [hEq_γin (ℱ₂ v) hℱ₂v_bdry]
    dsimp only [b_ext_in]
    rw [hℱ₁_lo (ℱ₂ v) hℱ₂v_bdry, hℱ₂_lo v hv,
      hρ_comp (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
        (1 / 4) ⟨by norm_num, by norm_num⟩ v hv,
      hρ_id (1 / 4) ⟨by norm_num, by norm_num⟩ v hv]
  have hProp_βin0 : ∀ v ∈ plTorusShell (1 / 4) (3 / 8),
      β_in0 v ∈ (V_out \ O_sub) \ interior (V_out \ O_sub) ↔ v ∈ plTorusBdry (1 / 4) := by
    intro v hv
    dsimp only [β_in0]
    rw [hProp_γin (ℱ₂ v) (hPL_ℱ₂.2.2.1 hv)]
    change plTorusDist (ℱ₂ v) = 1 / 2 ↔ plTorusDist v = 1 / 4
    rw [hDist_ℱ₂ v hv]
    constructor <;> intro h <;> linarith
  have hRem_βin0 : ∀ r_cut ∈ Set.Ioc (1 / 4 : ℝ) (3 / 8),
      IsCompact ((V_out \ O_sub) \
        (β_in0 '' {v : R3 | v ∈ plTorusShell (1 / 4) (3 / 8) ∧ plTorusDist v < r_cut})) := by
    intro r_cut hr_cut
    have hSetEq :
        β_in0 '' {v : R3 | v ∈ plTorusShell (1 / 4) (3 / 8) ∧ plTorusDist v < r_cut} =
          γ_int_in '' {u : R3 | u ∈ plTorusShell (3 / 8) (1 / 2) ∧ 3 / 4 - r_cut < plTorusDist u} := by
      ext y
      constructor
      · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩
        refine ⟨ℱ₂ v, ⟨hPL_ℱ₂.2.2.1 hv, ?_⟩, rfl⟩
        rw [hDist_ℱ₂ v hv]
        linarith
      · rintro ⟨u, ⟨hu, hgt⟩, rfl⟩
        let v : R3 := ℱ₂_inv u
        have hv : v ∈ plTorusShell (1 / 4) (3 / 8) := hPL_ℱ₂.2.2.2.1 hu
        have hℱv : ℱ₂ v = u := hPL_ℱ₂.2.2.2.2.2 u hu
        refine ⟨v, ⟨hv, ?_⟩, ?_⟩
        · have hDist_v := hDist_ℱ₂ v hv
          rw [hℱv] at hDist_v
          linarith
        · dsimp only [β_in0]
          rw [hℱv]
    rw [hSetEq]
    exact hRem_γin (3 / 4 - r_cut) ⟨by linarith [hr_cut.2], by linarith [hr_cut.1]⟩
  have hDisj_β0 : Disjoint (β_out0 '' plTorusShell (3 / 8) (1 / 2))
      (β_in0 '' plTorusShell (1 / 4) (3 / 8)) := by
    rw [Set.disjoint_left]
    intro y hy_out hy_in
    exact (hImg_βin0 hy_in).2.2 hy_out

  
  have hMaps_βout0 : Set.MapsTo β_out0 (plTorusShell (3 / 8) (1 / 2)) (V_out \ O_sub) :=
    fun _ hu => (hImg_βout0 (Set.mem_image_of_mem _ hu)).1
  have hMaps_βin0 : Set.MapsTo β_in0 (plTorusShell (1 / 4) (3 / 8)) (V_out \ O_sub) :=
    fun _ hv => (hImg_βin0 (Set.mem_image_of_mem _ hv)).1
  have hInv_out_β0 : ∀ u ∈ plTorusBdry (1 / 2), Φ_PA (β_out0 u) = u := by
    intro u hu
    rw [hEq_βout0 u hu]
    exact hInv_out_Φ u hu
  have hInv_in_β0 : ∀ v ∈ plTorusBdry (1 / 4), Φ_PA (β_in0 v) = v := by
    intro v hv
    rw [hEq_βin0 v hv]
    exact hInv_in_Φ v hv

  obtain ⟨Φ_col, hPA_Φcol, hMaps_Φcol, hInv_βout, hInv_βin, hMid_Φcol, hLoopReflect_col⟩ :=
    collar_straightened_retraction_and_loop_reflect hTK (V_out \ O_sub) cells_W
      β_out0 β_in0 Φ_PA
      hComp_W hPart_W
      (hOriToPA hOri_βout0) hInj_βout0 hMaps_βout0 hProp_βout0 hRem_βout0
      (hOriToPA hOri_βin0) hInj_βin0 hMaps_βin0 hProp_βin0 hRem_βin0
      hDisj_β0 hPA_Φ hMaps_Φ hInv_out_β0 hInv_in_β0 hLoopReflect

  have hSub_716 : plTorusShell (7 / 16) (1 / 2) ⊆ plTorusShell (3 / 8) (1 / 2) :=
    fun _ hu => ⟨by linarith [hu.1], hu.2⟩
  have hSub_516 : plTorusShell (1 / 4) (5 / 16) ⊆ plTorusShell (1 / 4) (3 / 8) :=
    fun _ hv => ⟨hv.1, by linarith [hv.2]⟩

  refine ⟨σ_ori, β_out0, β_in0, Φ_col,
    hσ_ori,
    hMan_W,
    hOriRestShell (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) hOri_βout0,
    hInj_βout0.mono hSub_716,
    hMaps_βout0.mono_left hSub_716,
    hEq_βout0,
    ?_,
    fun u hu => (hImg_βout0 (Set.mem_image_of_mem _ (hSub_716 hu))).2,
    hOriRestShell (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) hOri_βin0,
    hInj_βin0.mono hSub_516,
    hMaps_βin0.mono_left hSub_516,
    hEq_βin0,
    ?_,
    fun v hv => (hImg_βin0 (Set.mem_image_of_mem _ (hSub_516 hv))).2.1,
    hDisj_β0.mono (Set.image_mono hSub_716) (Set.image_mono hSub_516),
    hPA_Φcol,
    hMaps_Φcol,
    hInv_βout,
    hInv_βin,
    hMid_Φcol,
    hLoopReflect_col⟩
  · intro u hu
    have hNotNin : β_out0 u ∈ N_inᶜ :=
      (hImg_βout0 (Set.mem_image_of_mem _ (hSub_716 hu))).2
    rw [← hBdry_iso_out]
    constructor
    · intro h
      exact (hProp_βout0 u (hSub_716 hu)).mp h.2
    · intro hbdry
      exact ⟨hNotNin, (hProp_βout0 u (hSub_716 hu)).mpr hbdry⟩
  · intro v hv
    have hInOin : β_in0 v ∈ O_in :=
      (hImg_βin0 (Set.mem_image_of_mem _ (hSub_516 hv))).2.1
    rw [← hBdry_iso_in]
    constructor
    · intro h
      exact (hProp_βin0 v (hSub_516 hv)).mp h.2
    · intro hbdry
      exact ⟨hInOin, (hProp_βin0 v (hSub_516 hv)).mpr hbdry⟩

