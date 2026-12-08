import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part92
import Submission.ConwayDiagram.TorusShell.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem shell_framing_twist_homotopy_alignment (Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : R3 → R3)
    (hPL₁ : IsPLHomeoOn (plSolidTorus 1) (Ψ₁ '' plSolidTorus 1) Ψ₁ Ψ₁_inv)
    (hOpen₁ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ₁ '' plOpenSolidTorus r))
    (hPL₂ : IsPLHomeoOn (plSolidTorus 1) (Ψ₂ '' plSolidTorus 1) Ψ₂ Ψ₂_inv)
    (hOpen₂ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ₂ '' plOpenSolidTorus r))
    (δ₀ : ℝ) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (H_mid H_mid_inv : R3 → R3)
    (hCont_H : Continuous H_mid)
    (hCont_Hinv : Continuous H_mid_inv)
    (hLeft_H : ∀ x : R3, H_mid_inv (H_mid x) = x)
    (hRight_H : ∀ y : R3, H_mid (H_mid_inv y) = y)
    (hCore_H : H_mid '' (Ψ₁ '' plCoreSquare) = Ψ₂ '' plCoreSquare)
    (hNest_in : H_mid '' (Ψ₁ '' plSolidTorus δ₀) ⊆ Ψ₂ '' plOpenSolidTorus (1 / 4))
    (hNest_out : Ψ₂ '' plSolidTorus (1 / 4) ⊆ H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2))) :
    ∃ (ε₁ ε₂ m : ℤ) (Φ_ret J_inc : R3 → R3) (K₁ K₂ : ℝ × R3 → R3),
      (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₂ = 1 ∨ ε₂ = -1) ∧
      (∀ B : Set R3, ContractibleSpace B →
        B ⊆ H_mid '' (Ψ₁ '' plSolidTorus (1 / 2)) →
        ¬ (Ψ₂ '' plSolidTorus (1 / 4) ⊆ B)) ∧
      ContinuousOn Φ_ret
        ((H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4))) ∧
      Set.MapsTo Φ_ret
        ((H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)))
        (plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ y ∈ (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)),
        Φ_ret y ∈ plTorusBdry (1 / 2) ↔ y ∈ H_mid '' (Ψ₁ '' plTorusBdry (1 / 2))) ∧
      (∀ y ∈ (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)),
        Φ_ret y ∈ plTorusBdry (1 / 4) ↔ y ∈ Ψ₂ '' plTorusBdry (1 / 4)) ∧
      (∀ u ∈ plTorusBdry (1 / 2), Φ_ret (H_mid (Ψ₁ u)) = u) ∧
      (∀ v ∈ plTorusBdry (1 / 4), Φ_ret (Ψ₂ (modelTorusTwist ε₁ ε₂ m v)) = v) ∧
      ContinuousOn J_inc (plTorusShell (1 / 4) (1 / 2)) ∧
      Set.MapsTo J_inc (plTorusShell (1 / 4) (1 / 2))
        ((H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4))) ∧
      ContinuousOn K₁ (Set.Icc (0 : ℝ) 1 ×ˢ plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        K₁ (t, u) ∈ plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        K₁ (0, u) = Φ_ret (J_inc u) ∧ K₁ (1, u) = u) ∧
      ContinuousOn K₂
        (Set.Icc (0 : ℝ) 1 ×ˢ
          ((H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ y ∈ (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)),
          K₂ (t, y) ∈
            (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4))) ∧
      (∀ y ∈ (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)),
        K₂ (0, y) = J_inc (Φ_ret y) ∧ K₂ (1, y) = y) :=
by
  classical
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hTorus_nonneg : ∀ u : R3, 0 ≤ plTorusDist u :=
    fun u => le_trans (abs_nonneg _) (le_max_left _ _)
  have hCore_iff : ∀ u : R3, u ∈ plCoreSquare ↔ plTorusDist u = 0 := by
    intro u
    dsimp only [plCoreSquare, plTorusDist]
    change (max (|u 0|) (|u 1|) = 2 ∧ u 2 = 0) ↔
      max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = 0
    constructor
    · rintro ⟨hm, h2⟩
      simp [hm, h2]
    · intro hd
      have hnonneg1 : 0 ≤ |max (|u 0|) (|u 1|) - 2| := abs_nonneg _
      have hnonneg2 : 0 ≤ |u 2| := abs_nonneg _
      have hle1 : |max (|u 0|) (|u 1|) - 2| ≤ 0 := by
        linarith [le_max_left (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have hle2 : |u 2| ≤ 0 := by
        linarith [le_max_right (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have heq1 : |max (|u 0|) (|u 1|) - 2| = 0 := le_antisymm hle1 hnonneg1
      have heq2 : |u 2| = 0 := le_antisymm hle2 hnonneg2
      exact ⟨by linarith [abs_eq_zero.mp heq1], abs_eq_zero.mp heq2⟩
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
  have hTorusMono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → plSolidTorus r₁ ⊆ plSolidTorus r₂ :=
    fun hle _ hu => le_trans hu hle
  have hOpenSubTorus : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → plOpenSolidTorus r₁ ⊆ plSolidTorus r₂ :=
    fun hle _ hu => le_trans (le_of_lt hu) hle
  have hCore_sub_torus : ∀ r : ℝ, 0 ≤ r → plCoreSquare ⊆ plSolidTorus r := by
    intro r hr u hu
    change plTorusDist u ≤ r
    rw [(hCore_iff u).mp hu]
    exact hr

  
  let α : R3 → R3 := fun u => H_mid (Ψ₁ u)
  let α_inv : R3 → R3 := fun y => Ψ₁_inv (H_mid_inv y)
  have hImg_α : ∀ S : Set R3, H_mid '' (Ψ₁ '' S) = α '' S := by
    intro S
    dsimp only [α]
    exact Set.image_image H_mid Ψ₁ S
  have hα_cont : ContinuousOn α (plSolidTorus 1) :=
    hCont_H.comp_continuousOn hPL₁.1.1
  have hα_left : ∀ u ∈ plSolidTorus 1, α_inv (α u) = u := by
    intro u hu
    dsimp only [α, α_inv]
    rw [hLeft_H, hPL₁.2.2.2.2.1 u hu]
  have hMaps_Hinv : Set.MapsTo H_mid_inv (α '' plSolidTorus 1) (Ψ₁ '' plSolidTorus 1) := by
    rintro y ⟨u, hu, rfl⟩
    dsimp only [α]
    rw [hLeft_H]
    exact Set.mem_image_of_mem _ hu
  have hαinv_cont : ContinuousOn α_inv (α '' plSolidTorus 1) :=
    hPL₁.2.1.1.comp hCont_Hinv.continuousOn hMaps_Hinv
  have hα_right : ∀ y ∈ α '' plSolidTorus 1, α (α_inv y) = y := by
    rintro y ⟨u, hu, rfl⟩
    rw [hα_left u hu]

  let O_in : Set R3 := H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2))
  have hOin_eq : O_in = H_mid_inv ⁻¹' (Ψ₁ '' plOpenSolidTorus (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, hLeft_H x]
      exact hx
    · intro hy
      exact ⟨H_mid_inv y, hy, hRight_H y⟩
  have hOpen_Oin : IsOpen O_in := by
    rw [hOin_eq]
    exact (hOpen₁ (1 / 2) ⟨by norm_num, by norm_num⟩).preimage hCont_Hinv

  let K_bad : Set R3 := (Ψ₂ '' plSolidTorus (3 / 8)) \ O_in
  have hSub_38_1 : plSolidTorus (3 / 8) ⊆ plSolidTorus 1 := hTorusMono (by norm_num)
  have hCompact_Kbad : IsCompact K_bad :=
    ((hCompactTorus (3 / 8) (by norm_num)).image_of_continuousOn
      (hPL₂.1.1.mono hSub_38_1)).diff hOpen_Oin
  have hExists_rcol : ∃ r_col ∈ Set.Ioo (1 / 4 : ℝ) (3 / 8),
      Ψ₂ '' plSolidTorus r_col ⊆ O_in := by
    by_cases hne : K_bad.Nonempty
    · have hCont_g : ContinuousOn (fun y : R3 => plTorusDist (Ψ₂_inv y)) K_bad := by
        refine hCont_dist.comp_continuousOn (hPL₂.2.1.1.mono ?_)
        intro y hy
        exact Set.image_mono hSub_38_1 hy.1
      obtain ⟨y_min, hy_min, hMin⟩ := hCompact_Kbad.exists_isMinOn hne hCont_g
      have hMin' : ∀ y ∈ K_bad, plTorusDist (Ψ₂_inv y_min) ≤ plTorusDist (Ψ₂_inv y) :=
        isMinOn_iff.mp hMin
      rcases hy_min.1 with ⟨v_min, hv_min, rfl⟩
      have hv_inv : Ψ₂_inv (Ψ₂ v_min) = v_min := hPL₂.2.2.2.2.1 v_min (hSub_38_1 hv_min)
      have hv_gt : 1 / 4 < plTorusDist v_min := by
        by_contra hle
        have hv_14 : v_min ∈ plSolidTorus (1 / 4) := not_lt.mp hle
        exact hy_min.2 (hNest_out (Set.mem_image_of_mem _ hv_14))
      have hv_le : plTorusDist v_min ≤ 3 / 8 := hv_min
      refine ⟨(1 / 4 + plTorusDist v_min) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rintro y ⟨v, hv, rfl⟩
      by_contra hny
      have hv_col : plTorusDist v ≤ (1 / 4 + plTorusDist v_min) / 2 := hv
      have hv_38 : v ∈ plSolidTorus (3 / 8) := show plTorusDist v ≤ 3 / 8 by linarith
      have hy_bad : Ψ₂ v ∈ K_bad := ⟨Set.mem_image_of_mem _ hv_38, hny⟩
      have hle_min : plTorusDist (Ψ₂_inv (Ψ₂ v_min)) ≤ plTorusDist (Ψ₂_inv (Ψ₂ v)) :=
        hMin' (Ψ₂ v) hy_bad
      have hv_inv' : Ψ₂_inv (Ψ₂ v) = v := hPL₂.2.2.2.2.1 v (hSub_38_1 hv_38)
      rw [hv_inv, hv_inv'] at hle_min
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨5 / 16, ⟨by norm_num, by norm_num⟩, ?_⟩
      rintro y ⟨v, hv, rfl⟩
      by_contra hny
      have hv_38 : v ∈ plSolidTorus (3 / 8) := hTorusMono (by norm_num) hv
      have hy_bad : Ψ₂ v ∈ K_bad := ⟨Set.mem_image_of_mem _ hv_38, hny⟩
      rw [hne] at hy_bad
      exact hy_bad
  obtain ⟨r_col, hr_col38, hSub_col⟩ := hExists_rcol
  have hr_col : r_col ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := ⟨hr_col38.1, by linarith [hr_col38.2]⟩
  have hSub_col_1 : plSolidTorus r_col ⊆ plSolidTorus 1 :=
    hTorusMono (by linarith [hr_col38.2])
  have hSub_12_1 : plSolidTorus (1 / 2) ⊆ plSolidTorus 1 := hTorusMono (by norm_num)
  have hSub_open12_1 : plOpenSolidTorus (1 / 2) ⊆ plSolidTorus 1 :=
    hOpenSubTorus (by norm_num)

  let f : R3 → R3 := fun v => α_inv (Ψ₂ v)
  let f_inv : R3 → R3 := fun u => Ψ₂_inv (α u)
  have hα_f : ∀ v ∈ plSolidTorus r_col, f v ∈ plOpenSolidTorus (1 / 2) ∧ α (f v) = Ψ₂ v := by
    intro v hv
    have hy_in : Ψ₂ v ∈ α '' plOpenSolidTorus (1 / 2) := by
      rw [← hImg_α]
      exact hSub_col (Set.mem_image_of_mem _ hv)
    rcases hy_in with ⟨u, hu, hu_eq⟩
    have hf_eq : f v = u := by
      dsimp only [f]
      rw [← hu_eq, hα_left u (hSub_open12_1 hu)]
    exact ⟨hf_eq ▸ hu, by rw [hf_eq, hu_eq]⟩
  have hf_maps : Set.MapsTo f (plSolidTorus r_col) (plOpenSolidTorus (1 / 2)) :=
    fun v hv => (hα_f v hv).1
  have hf_cont : ContinuousOn f (plSolidTorus r_col) := by
    refine hαinv_cont.comp (hPL₂.1.1.mono hSub_col_1) ?_
    intro v hv
    have hy_in : Ψ₂ v ∈ α '' plOpenSolidTorus (1 / 2) := by
      rw [← hImg_α]
      exact hSub_col (Set.mem_image_of_mem _ hv)
    exact Set.image_mono hSub_open12_1 hy_in
  have hfinv_cont : ContinuousOn f_inv (f '' plSolidTorus r_col) := by
    have hMaps_α_f : Set.MapsTo α (f '' plSolidTorus r_col) (Ψ₂ '' plSolidTorus 1) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [(hα_f v hv).2]
      exact Set.mem_image_of_mem _ (hSub_col_1 hv)
    have hSub_img_1 : f '' plSolidTorus r_col ⊆ plSolidTorus 1 := by
      rintro _ ⟨v, hv, rfl⟩
      exact hSub_open12_1 (hf_maps hv)
    exact hPL₂.2.1.1.comp (hα_cont.mono hSub_img_1) hMaps_α_f
  have hf_left : ∀ v ∈ plSolidTorus r_col, f_inv (f v) = v := by
    intro v hv
    dsimp only [f_inv]
    rw [(hα_f v hv).2, hPL₂.2.2.2.2.1 v (hSub_col_1 hv)]
  have hf_core : f '' plCoreSquare = plCoreSquare := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hy : Ψ₂ v ∈ α '' plCoreSquare := by
        rw [← hImg_α, hCore_H]
        exact Set.mem_image_of_mem _ hv
      rcases hy with ⟨c, hc, hc_eq⟩
      dsimp only [f]
      rw [← hc_eq, hα_left c (hCore_sub_torus 1 (by norm_num) hc)]
      exact hc
    · intro hu
      have hy : α u ∈ Ψ₂ '' plCoreSquare := by
        rw [← hCore_H, hImg_α]
        exact Set.mem_image_of_mem _ hu
      rcases hy with ⟨v, hv, hv_eq⟩
      refine ⟨v, hv, ?_⟩
      dsimp only [f]
      rw [hv_eq, hα_left u (hCore_sub_torus 1 (by norm_num) hu)]
  have hf_nest_in : plSolidTorus δ₀ ⊆ f '' plOpenSolidTorus (1 / 4) := by
    intro u hu
    have hu_1 : u ∈ plSolidTorus 1 := hTorusMono (by linarith [hδ₀.2]) hu
    have hy : α u ∈ Ψ₂ '' plOpenSolidTorus (1 / 4) := by
      refine hNest_in ?_
      rw [hImg_α]
      exact Set.mem_image_of_mem _ hu
    rcases hy with ⟨v, hv, hv_eq⟩
    refine ⟨v, hv, ?_⟩
    dsimp only [f]
    rw [hv_eq, hα_left u hu_1]
  have hf_punc : ∀ v ∈ plSolidTorus r_col, 0 < plTorusDist v →
      f v ∈ plSolidTorus (1 / 2) \ plCoreSquare := by
    intro v hv hpos
    refine ⟨hOpenSubTorus le_rfl (hf_maps hv), ?_⟩
    intro hcore
    rw [← hf_core] at hcore
    rcases hcore with ⟨c, hc, hc_eq⟩
    have hc_col : c ∈ plSolidTorus r_col :=
      hCore_sub_torus r_col (by linarith [hr_col38.1]) hc
    have hvc : v = c := by
      calc v = f_inv (f v) := (hf_left v hv).symm
        _ = f_inv (f c) := by rw [← hc_eq]
        _ = c := hf_left c hc_col
    rw [hvc, (hCore_iff c).mp hc] at hpos
    linarith
  have hf_open : ∀ r : ℝ, 0 < r → r ≤ r_col → IsOpen (f '' plOpenSolidTorus r) := by
    intro r hr0 hr_le
    have hEq : f '' plOpenSolidTorus r =
        plOpenSolidTorus (1 / 2) ∩ α ⁻¹' (Ψ₂ '' plOpenSolidTorus r) := by
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv_col : v ∈ plSolidTorus r_col := hOpenSubTorus hr_le hv
        exact ⟨(hα_f v hv_col).1, by rw [Set.mem_preimage, (hα_f v hv_col).2]; exact Set.mem_image_of_mem _ hv⟩
      · rintro ⟨hu_open, v, hv, hv_eq⟩
        refine ⟨v, hv, ?_⟩
        dsimp only [f]
        rw [hv_eq, hα_left u (hSub_open12_1 hu_open)]
    rw [hEq]
    exact (hα_cont.mono hSub_open12_1).isOpen_inter_preimage
      (isOpen_lt hCont_dist continuous_const)
      (hOpen₂ r ⟨hr0, by linarith [hr_col38.2]⟩)
  have hf_open14 : IsOpen (f '' plOpenSolidTorus (1 / 4)) :=
    hf_open (1 / 4) (by norm_num) (le_of_lt hr_col.1)
  have hf_open_col : IsOpen (f '' plOpenSolidTorus r_col) :=
    hf_open r_col (by linarith [hr_col.1]) le_rfl

  
  obtain ⟨hCont_param, hCont_lon, hCont_proj, hDist_param, hProj_param,
      hParam_proj, hParam_zero, hCore_noncontr⟩ :=
    model_torus_polar_coords_and_core_noncontractible

  have hNoBallSep : ∀ B : Set R3, ContractibleSpace B →
      B ⊆ H_mid '' (Ψ₁ '' plSolidTorus (1 / 2)) →
      ¬ (Ψ₂ '' plSolidTorus (1 / 4) ⊆ B) := by
    intro B hContrB hB_sub hN_sub
    have hB_α12 : B ⊆ α '' plSolidTorus (1 / 2) := by rwa [← hImg_α]
    have hB_α1 : B ⊆ α '' plSolidTorus 1 :=
      Set.Subset.trans hB_α12 (Set.image_mono hSub_12_1)
    let B₀ : Set R3 := α_inv '' B
    have hB₀_sub : B₀ ⊆ plSolidTorus (1 / 2) := by
      rintro _ ⟨y, hy, rfl⟩
      rcases hB_α12 hy with ⟨u, hu, rfl⟩
      rwa [hα_left u (hSub_12_1 hu)]
    have hB₀_sub1 : B₀ ⊆ plSolidTorus 1 := Set.Subset.trans hB₀_sub hSub_12_1
    have hα_maps_B₀ : ∀ u ∈ B₀, α u ∈ B := by
      rintro _ ⟨y, hy, rfl⟩
      rwa [hα_right y (hB_α1 hy)]
    let e_B : B₀ ≃ₜ B := {
      toFun := fun u => ⟨α u.1, hα_maps_B₀ u.1 u.2⟩
      invFun := fun y => ⟨α_inv y.1, Set.mem_image_of_mem _ y.2⟩
      left_inv := fun u => Subtype.ext (hα_left u.1 (hB₀_sub1 u.2))
      right_inv := fun y => Subtype.ext (hα_right y.1 (hB_α1 y.2))
      continuous_toFun :=
        Continuous.subtype_mk
          ((hα_cont.mono hB₀_sub1).comp_continuous continuous_subtype_val (fun u => u.2)) _
      continuous_invFun :=
        Continuous.subtype_mk
          ((hαinv_cont.mono hB_α1).comp_continuous continuous_subtype_val (fun y => y.2)) _
    }
    have hContr_B₀ : ContractibleSpace B₀ := e_B.contractibleSpace
    have hCore_sub_B₀ : plCoreSquare ⊆ B₀ := by
      intro c hc
      have hαc_core : α c ∈ Ψ₂ '' plCoreSquare := by
        rw [← hCore_H, hImg_α]
        exact Set.mem_image_of_mem _ hc
      have hαc_B : α c ∈ B :=
        hN_sub (Set.image_mono (hCore_sub_torus (1 / 4) (by norm_num)) hαc_core)
      have hc_eq : α_inv (α c) = c := hα_left c (hCore_sub_torus 1 (by norm_num) hc)
      exact hc_eq ▸ Set.mem_image_of_mem α_inv hαc_B
    exact hCore_noncontr B₀ hContr_B₀ hB₀_sub hCore_sub_B₀

  
  obtain ⟨hDeg_ex, hDeg_comp, hDeg_id, hDeg_mer, hDeg_null⟩ :=
    torus2_covering_degree_and_nullhomotopy

  let g₂ : Torus2 → Torus2 := fun z => modelTorusProj (f (modelTorusParam (1 / 4) z))
  have hCont_p14 : Continuous (fun z : Torus2 => modelTorusParam (1 / 4) z) :=
    hCont_param.comp (continuous_const.prodMk continuous_id)
  have hDist_p14 : ∀ z : Torus2, plTorusDist (modelTorusParam (1 / 4) z) = 1 / 4 :=
    fun z => hDist_param (1 / 4) ⟨by norm_num, by norm_num⟩ z
  have hMem_p14_col : ∀ z : Torus2, modelTorusParam (1 / 4) z ∈ plSolidTorus r_col := by
    intro z
    change plTorusDist (modelTorusParam (1 / 4) z) ≤ r_col
    rw [hDist_p14 z]
    exact le_of_lt hr_col.1
  have hCont_fp14 : Continuous (fun z : Torus2 => f (modelTorusParam (1 / 4) z)) :=
    hf_cont.comp_continuous hCont_p14 hMem_p14_col
  have hCont_g₂ : Continuous g₂ :=
    hCont_proj.comp_continuous hCont_fp14
      (fun z => hf_punc _ (hMem_p14_col z) (by rw [hDist_p14 z]; norm_num))

  let v_in : Torus2 → R3 := fun z => f_inv (modelTorusParam δ₀ z)
  have hCont_pδ₀ : Continuous (fun z : Torus2 => modelTorusParam δ₀ z) :=
    hCont_param.comp (continuous_const.prodMk continuous_id)
  have hDist_pδ₀ : ∀ z : Torus2, plTorusDist (modelTorusParam δ₀ z) = δ₀ :=
    fun z => hDist_param δ₀ ⟨le_of_lt hδ₀.1, by linarith [hδ₀.2]⟩ z
  have hvin_props : ∀ z : Torus2,
      modelTorusParam δ₀ z ∈ f '' plOpenSolidTorus (1 / 4) ∧
      v_in z ∈ plOpenSolidTorus (1 / 4) ∧
      0 < plTorusDist (v_in z) ∧
      f (v_in z) = modelTorusParam δ₀ z := by
    intro z
    have hmem_δ₀ : modelTorusParam δ₀ z ∈ plSolidTorus δ₀ :=
      le_of_eq (hDist_pδ₀ z)
    have hmem_img : modelTorusParam δ₀ z ∈ f '' plOpenSolidTorus (1 / 4) :=
      hf_nest_in hmem_δ₀
    rcases hmem_img with ⟨w, hw, hw_eq⟩
    have hw_col : w ∈ plSolidTorus r_col := hOpenSubTorus (le_of_lt hr_col.1) hw
    have hvin_eq : v_in z = w := by
      dsimp only [v_in]
      rw [← hw_eq, hf_left w hw_col]
    have hfv_eq : f (v_in z) = modelTorusParam δ₀ z := by rw [hvin_eq, hw_eq]
    have hpos_v : 0 < plTorusDist (v_in z) := by
      rcases lt_or_eq_of_le (hTorus_nonneg (v_in z)) with hpos | hzero
      · exact hpos
      · exfalso
        have hv_core : v_in z ∈ plCoreSquare := (hCore_iff _).mpr hzero.symm
        have hp_core : modelTorusParam δ₀ z ∈ plCoreSquare := by
          rw [← hfv_eq, ← hf_core]
          exact Set.mem_image_of_mem _ hv_core
        have hδ_zero : δ₀ = 0 := by
          rw [← hDist_pδ₀ z]
          exact (hCore_iff _).mp hp_core
        linarith [hδ₀.1]
    exact ⟨⟨w, hw, hw_eq⟩, hvin_eq ▸ hw, hpos_v, hfv_eq⟩
  have hCont_vin : Continuous v_in := by
    refine hfinv_cont.comp_continuous hCont_pδ₀ ?_
    intro z
    exact Set.image_mono (hOpenSubTorus (le_of_lt hr_col.1)) (hvin_props z).1
  have hMem_vin_punc : ∀ z : Torus2, v_in z ∈ plSolidTorus (1 / 2) \ plCoreSquare := by
    intro z
    refine ⟨hOpenSubTorus (by norm_num) (hvin_props z).2.1, ?_⟩
    intro hc
    have h0 : plTorusDist (v_in z) = 0 := (hCore_iff _).mp hc
    linarith [(hvin_props z).2.2.1]
  let g₁ : Torus2 → Torus2 := fun z => modelTorusProj (v_in z)
  have hCont_g₁ : Continuous g₁ := hCont_proj.comp_continuous hCont_vin hMem_vin_punc

  obtain ⟨b₁₁, b₁₂, b₂₁, b₂₂, hDeg_g₂⟩ := hDeg_ex g₂ hCont_g₂
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, hDeg_g₁⟩ := hDeg_ex g₁ hCont_g₁
  have hDeg_g₂g₁ := hDeg_comp g₂ g₁ b₁₁ b₁₂ b₂₁ b₂₂ a₁₁ a₁₂ a₂₁ a₂₂ hDeg_g₂ hDeg_g₁

  let r_H : ℝ × Torus2 → ℝ :=
    fun p => (1 - p.1) * plTorusDist (v_in p.2) + p.1 * (1 / 4)
  let inner_H : ℝ × Torus2 → R3 :=
    fun p => modelTorusParam (r_H p) (g₁ p.2)
  let H₂₁ : ℝ × Torus2 → Torus2 :=
    fun p => modelTorusProj (f (inner_H p))
  have hCont_rH : Continuous r_H :=
    ((continuous_const.sub continuous_fst).mul
      (hCont_dist.comp (hCont_vin.comp continuous_snd))).add
      (continuous_fst.mul continuous_const)
  have hCont_innerH : Continuous inner_H :=
    hCont_param.comp (hCont_rH.prodMk (hCont_g₁.comp continuous_snd))
  have hrH_bounds : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus2),
      0 < r_H p ∧ r_H p ≤ 1 / 4 := by
    rintro ⟨t, z⟩ ⟨⟨ht0, ht1⟩, _⟩
    have hv_pos : 0 < plTorusDist (v_in z) := (hvin_props z).2.2.1
    have hv_lt : plTorusDist (v_in z) < 1 / 4 := (hvin_props z).2.1
    dsimp only [r_H]
    refine ⟨?_, ?_⟩
    · have h1t : 0 ≤ 1 - t := by linarith
      have hmin : plTorusDist (v_in z) ≤ (1 - t) * plTorusDist (v_in z) + t * (1 / 4) := by
        nlinarith
      linarith
    · have h1t : 0 ≤ 1 - t := by linarith
      nlinarith
  have hInnerH_col : Set.MapsTo inner_H
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus2)) (plSolidTorus r_col) := by
    intro p hp
    rcases hrH_bounds p hp with ⟨hp_pos, hp_le⟩
    change plTorusDist (inner_H p) ≤ r_col
    dsimp only [inner_H]
    rw [hDist_param (r_H p) ⟨le_of_lt hp_pos, by linarith⟩ (g₁ p.2)]
    linarith [hr_col.1]
  have hCont_fInnerH : ContinuousOn (fun p => f (inner_H p))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus2)) :=
    hf_cont.comp hCont_innerH.continuousOn hInnerH_col
  have hCont_H₂₁ : ContinuousOn H₂₁ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Torus2)) := by
    refine hCont_proj.comp hCont_fInnerH ?_
    intro p hp
    rcases hrH_bounds p hp with ⟨hp_pos, hp_le⟩
    refine hf_punc (inner_H p) (hInnerH_col hp) ?_
    dsimp only [inner_H]
    rw [hDist_param (r_H p) ⟨le_of_lt hp_pos, by linarith⟩ (g₁ p.2)]
    exact hp_pos
  have hH₂₁_0 : ∀ z : Torus2, H₂₁ (0, z) = z := by
    intro z
    dsimp only [H₂₁, inner_H, r_H, g₁]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [(hParam_proj (v_in z) (hMem_vin_punc z)).2, (hvin_props z).2.2.2,
      hProj_param δ₀ ⟨hδ₀.1, by linarith [hδ₀.2]⟩ z]
  have hH₂₁_1 : ∀ z : Torus2, H₂₁ (1, z) = (g₂ ∘ g₁) z := by
    intro z
    dsimp only [H₂₁, inner_H, r_H, g₂, Function.comp_apply]
    simp only [sub_self, zero_mul, zero_add, one_mul]
  obtain ⟨hMat11, hMat12, _, hMat22⟩ :=
    hDeg_id (g₂ ∘ g₁) H₂₁
      (b₁₁ * a₁₁ + b₁₂ * a₂₁) (b₁₁ * a₁₂ + b₁₂ * a₂₂)
      (b₂₁ * a₁₁ + b₂₂ * a₂₁) (b₂₁ * a₁₂ + b₂₂ * a₂₂)
      hCont_H₂₁ hH₂₁_0 hH₂₁_1 hDeg_g₂g₁

  let inner_K : ℝ × AddCircle (1 : ℝ) → R3 :=
    fun p => modelTorusParam (p.1 * (1 / 4)) (0, p.2)
  let K_mer : ℝ × AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    fun p => modelLonProj (f (inner_K p))
  have hCont_innerK : Continuous inner_K :=
    hCont_param.comp ((continuous_fst.mul continuous_const).prodMk
      (continuous_const.prodMk continuous_snd))
  have hInnerK_col : Set.MapsTo inner_K
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) (plSolidTorus r_col) := by
    rintro ⟨t, z₂⟩ ⟨⟨ht0, ht1⟩, _⟩
    change plTorusDist (modelTorusParam (t * (1 / 4)) (0, z₂)) ≤ r_col
    rw [hDist_param (t * (1 / 4)) ⟨by linarith, by linarith⟩ (0, z₂)]
    linarith [hr_col.1]
  have hCont_Kmer : ContinuousOn K_mer
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) := by
    refine hCont_lon.comp (hf_cont.comp hCont_innerK.continuousOn hInnerK_col) ?_
    intro p hp
    exact hOpenSubTorus le_rfl (hf_maps (hInnerK_col hp))
  have hKmer_0 : ∀ z₂ : AddCircle (1 : ℝ), K_mer (0, z₂) = K_mer (0, 0) := by
    intro z₂
    dsimp only [K_mer, inner_K]
    simp only [zero_mul]
    rw [(hParam_zero 0 z₂).1]
  have hKmer_1 : ∀ z₂ : AddCircle (1 : ℝ), K_mer (1, z₂) = (g₂ (0, z₂)).1 := by
    intro z₂
    dsimp only [K_mer, inner_K, g₂, modelTorusProj]
    rw [one_mul]
  have hb₁₂ : b₁₂ = 0 :=
    hDeg_mer g₂ K_mer b₁₁ b₁₂ b₂₁ b₂₂ hCont_Kmer hKmer_0 hKmer_1 hDeg_g₂

  rw [hb₁₂, zero_mul, add_zero] at hMat11 hMat12
  have hε₁ : b₁₁ = 1 ∨ b₁₁ = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hMat11
  have hb₁₁_ne : b₁₁ ≠ 0 := by rcases hε₁ with h | h <;> omega
  have ha₁₂ : a₁₂ = 0 := (mul_eq_zero.mp hMat12).resolve_left hb₁₁_ne
  rw [ha₁₂, mul_zero, zero_add] at hMat22
  have hε₂ : b₂₂ = 1 ∨ b₂₂ = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hMat22

  
  let ε₁ : ℤ := b₁₁
  let ε₂ : ℤ := b₂₂
  let m : ℤ := -b₂₂ * b₂₁
  obtain ⟨hTw_left, hTw_right, hTw_dist, hTwinv_dist,
      T_tilde, T_inv_tilde, hCont_Tt, hCont_Tit, hLift_T, hLift_Ti,
      hShift_Tx, hShift_Ty, hShift_Tix, hShift_Tiy⟩ :=
    model_torus_twist_bdry_lift_and_inv ε₁ ε₂ m hε₁ hε₂

  let τ_tw : Torus2 → Torus2 :=
    fun z => modelTorusProj (modelTorusTwist ε₁ ε₂ m (modelTorusParam (1 / 4) z))
  have hDeg_τ : HasTorusDeg τ_tw ε₁ 0 (ε₁ * m) ε₂ := by
    refine ⟨T_tilde, hCont_Tt, ?_, hShift_Tx, ?_⟩
    · intro x y
      dsimp only [τ_tw]
      rw [← hLift_T x y, hProj_param (1 / 4) ⟨by norm_num, by norm_num⟩ _]
    · intro x y
      rw [hShift_Ty x y]
      simp
  have hDeg_g₂τ_raw := hDeg_comp g₂ τ_tw b₁₁ b₁₂ b₂₁ b₂₂ ε₁ 0 (ε₁ * m) ε₂ hDeg_g₂ hDeg_τ
  have hc11 : b₁₁ * ε₁ + b₁₂ * (ε₁ * m) = 1 := by
    dsimp only [ε₁]
    rw [hb₁₂]
    rcases hε₁ with h | h <;> rw [h] <;> norm_num
  have hc12 : b₁₁ * 0 + b₁₂ * ε₂ = 0 := by rw [hb₁₂]; ring
  have hc21 : b₂₁ * ε₁ + b₂₂ * (ε₁ * m) = 0 := by
    dsimp only [ε₁, m]
    rcases hε₁ with h1 | h1 <;> rcases hε₂ with h2 | h2 <;> rw [h1, h2] <;> ring
  have hc22 : b₂₁ * 0 + b₂₂ * ε₂ = 1 := by
    dsimp only [ε₂]
    rcases hε₂ with h | h <;> rw [h] <;> norm_num
  rw [hc11, hc12, hc21, hc22] at hDeg_g₂τ_raw
  obtain ⟨H_tw, hCont_Htw, hHtw_0, hHtw_1_raw⟩ := hDeg_null (g₂ ∘ τ_tw) hDeg_g₂τ_raw
  have hHtw_1 : ∀ z : Torus2,
      H_tw (1, z) = modelTorusProj (f (modelTorusTwist ε₁ ε₂ m (modelTorusParam (1 / 4) z))) := by
    intro z
    rw [hHtw_1_raw z]
    dsimp only [Function.comp_apply, g₂, τ_tw]
    let w := modelTorusTwist ε₁ ε₂ m (modelTorusParam (1 / 4) z)
    have hw_dist : plTorusDist w = 1 / 4 := by
      dsimp only [w]
      rw [hTw_dist, hDist_p14 z]
    have hw_punc : w ∈ plSolidTorus (1 / 2) \ plCoreSquare := by
      refine ⟨show plTorusDist w ≤ 1 / 2 by linarith, ?_⟩
      intro hc
      rw [(hCore_iff w).mp hc] at hw_dist
      norm_num at hw_dist
    have hw_eq : modelTorusParam (1 / 4) (modelTorusProj w) = w := by
      rw [← hw_dist]
      exact (hParam_proj w hw_punc).2
    change modelTorusProj (f (modelTorusParam (1 / 4) (modelTorusProj w))) = modelTorusProj (f w)
    rw [hw_eq]

  
  have hMk_add_int : ∀ (a : ℝ) (k : ℤ),
      (QuotientAddGroup.mk (a + (k : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk a := by
    intro a k
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
    simp only [zsmul_eq_mul, Int.cast_neg]
    ring
  have hMk_eq_int : ∀ {a b : ℝ},
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b →
      ∃ k : ℤ, a = b + (k : ℝ) := by
    intro a b hEq
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hEq)
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul] at hn
    push_cast
    linarith
  have hShift_Tix_int : ∀ (m₁ : ℤ) (x y : ℝ),
      T_inv_tilde (x + (m₁ : ℝ), y) =
        ((T_inv_tilde (x, y)).1 + (m₁ : ℝ) * (ε₁ : ℝ),
         (T_inv_tilde (x, y)).2 - (m₁ : ℝ) * ((ε₂ * m : ℤ) : ℝ)) := by
    intro m₁
    refine Int.induction_on m₁ ?_ ?_ ?_
    · intro x y
      simp
    · intro i ih x y
      push_cast at ih ⊢
      rw [show x + ((i : ℝ) + 1) = (x + (i : ℝ)) + 1 by ring, hShift_Tix, ih]
      ext <;> dsimp <;> push_cast <;> ring
    · intro i ih x y
      have hstep := hShift_Tix (x + ((-i - 1 : ℤ) : ℝ)) y
      have harg : x + ((-i - 1 : ℤ) : ℝ) + 1 = x + ((-i : ℤ) : ℝ) := by push_cast; ring
      rw [harg, ih] at hstep
      have hfst := congr_arg Prod.fst hstep
      have hsnd := congr_arg Prod.snd hstep
      dsimp only at hfst hsnd
      ext <;> dsimp
      · push_cast at hfst ⊢; linarith
      · push_cast at hsnd ⊢; linarith
  have hShift_Tiy_int : ∀ (m₂ : ℤ) (x y : ℝ),
      T_inv_tilde (x, y + (m₂ : ℝ)) =
        ((T_inv_tilde (x, y)).1, (T_inv_tilde (x, y)).2 + (m₂ : ℝ) * (ε₂ : ℝ)) := by
    intro m₂
    refine Int.induction_on m₂ ?_ ?_ ?_
    · intro x y
      simp
    · intro i ih x y
      push_cast at ih ⊢
      rw [show y + ((i : ℝ) + 1) = (y + (i : ℝ)) + 1 by ring, hShift_Tiy, ih]
      ext <;> dsimp
      ring
    · intro i ih x y
      have hstep := hShift_Tiy x (y + ((-i - 1 : ℤ) : ℝ))
      have harg : y + ((-i - 1 : ℤ) : ℝ) + 1 = y + ((-i : ℤ) : ℝ) := by push_cast; ring
      rw [harg, ih] at hstep
      have hfst := congr_arg Prod.fst hstep
      have hsnd := congr_arg Prod.snd hstep
      dsimp only at hfst hsnd
      ext <;> dsimp
      · exact hfst.symm
      · push_cast at hsnd ⊢; linarith

  let q₁ : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hOQ₁ : IsOpenQuotientMap q₁ :=
    ⟨QuotientAddGroup.mk_surjective, AddCircle.continuous_mk' (1 : ℝ),
      QuotientAddGroup.isOpenMap_coe⟩
  let q₂ : ℝ × ℝ → Torus2 := Prod.map q₁ q₁
  have hOQ₂ : IsOpenQuotientMap q₂ := hOQ₁.prodMap hOQ₁
  let sec₂ : Torus2 → ℝ × ℝ := Function.surjInv hOQ₂.surjective
  let T_inv_hat : Torus2 → Torus2 := fun z => q₂ (T_inv_tilde (sec₂ z))
  have hTinv_hat_comp : ∀ p : ℝ × ℝ, T_inv_hat (q₂ p) = q₂ (T_inv_tilde p) := by
    rintro ⟨x, y⟩
    have hsec : q₂ (sec₂ (q₂ (x, y))) = q₂ (x, y) :=
      Function.surjInv_eq hOQ₂.surjective (q₂ (x, y))
    obtain ⟨m₁, hm₁⟩ := hMk_eq_int (congr_arg Prod.fst hsec)
    obtain ⟨m₂, hm₂⟩ := hMk_eq_int (congr_arg Prod.snd hsec)
    have hsec_eq : sec₂ (q₂ (x, y)) = (x + (m₁ : ℝ), y + (m₂ : ℝ)) :=
      Prod.ext hm₁ hm₂
    dsimp only [T_inv_hat]
    rw [hsec_eq]
    have hxy : T_inv_tilde (x + (m₁ : ℝ), y + (m₂ : ℝ)) =
        ((T_inv_tilde (x, y)).1 + ((m₁ * ε₁ : ℤ) : ℝ),
         (T_inv_tilde (x, y)).2 + ((m₂ * ε₂ - m₁ * (ε₂ * m) : ℤ) : ℝ)) := by
      rw [hShift_Tiy_int m₂ (x + (m₁ : ℝ)) y, hShift_Tix_int m₁ x y]
      ext <;> dsimp <;> push_cast <;> ring
    rw [hxy]
    exact Prod.ext (hMk_add_int _ _) (hMk_add_int _ _)
  have hCont_Tinv_hat : Continuous T_inv_hat := by
    rw [hOQ₂.isQuotientMap.continuous_iff]
    have hEqComp : T_inv_hat ∘ q₂ = q₂ ∘ T_inv_tilde := funext hTinv_hat_comp
    rw [hEqComp]
    exact hOQ₂.continuous.comp hCont_Tit

  have hSub_bdry14_punc : plTorusBdry (1 / 4) ⊆ plSolidTorus (1 / 2) \ plCoreSquare := by
    intro v hv
    have hv_eq : plTorusDist v = 1 / 4 := hv
    refine ⟨by change plTorusDist v ≤ 1 / 2; linarith, ?_⟩
    intro hc
    rw [(hCore_iff v).mp hc] at hv_eq
    norm_num at hv_eq
  have hTwinv_cont : ContinuousOn (modelTorusTwistInv ε₁ ε₂ m) (plTorusBdry (1 / 4)) := by
    have hCont_model : ContinuousOn
        (fun v : R3 => modelTorusParam (1 / 4) (T_inv_hat (modelTorusProj v)))
        (plTorusBdry (1 / 4)) :=
      (hCont_p14.comp hCont_Tinv_hat).comp_continuousOn (hCont_proj.mono hSub_bdry14_punc)
    refine hCont_model.congr ?_
    intro v hv
    obtain ⟨⟨x, y⟩, hxy⟩ := hOQ₂.surjective (modelTorusProj v)
    have hv_param : v = modelTorusParam (1 / 4) (q₂ (x, y)) := by
      have hv_eq := (hParam_proj v (hSub_bdry14_punc hv)).2
      have hd : plTorusDist v = 1 / 4 := hv
      rw [hd, ← hxy] at hv_eq
      exact hv_eq.symm
    calc modelTorusTwistInv ε₁ ε₂ m v
        = modelTorusTwistInv ε₁ ε₂ m (modelTorusParam (1 / 4) (q₂ (x, y))) := by
            rw [← hv_param]
      _ = modelTorusParam (1 / 4) (q₂ (T_inv_tilde (x, y))) := (hLift_Ti x y).symm
      _ = modelTorusParam (1 / 4) (T_inv_hat (q₂ (x, y))) := by rw [hTinv_hat_comp (x, y)]
      _ = modelTorusParam (1 / 4) (T_inv_hat (modelTorusProj v)) := by rw [hxy]

  have hTw_maps : Set.MapsTo (modelTorusTwist ε₁ ε₂ m)
      (plTorusBdry (1 / 4)) (plTorusBdry (1 / 4)) := by
    intro v hv
    change plTorusDist (modelTorusTwist ε₁ ε₂ m v) = 1 / 4
    rw [hTw_dist v]
    exact hv
  have hTwinv_maps : Set.MapsTo (modelTorusTwistInv ε₁ ε₂ m)
      (plTorusBdry (1 / 4)) (plTorusBdry (1 / 4)) := by
    intro v hv
    change plTorusDist (modelTorusTwistInv ε₁ ε₂ m v) = 1 / 4
    rw [hTwinv_dist v]
    exact hv

  
  obtain ⟨Φ₀, J₀, K₁₀, K₂₀, hCont_Φ₀, hMaps_Φ₀, hProp_out₀, hProp_in₀,
      hInv_out₀, hInv_in₀, hCont_J₀, hMaps_J₀, hCont_K₁₀, hMaps_K₁₀, hEnd_K₁₀,
      hCont_K₂₀, hMaps_K₂₀, hEnd_K₂₀⟩ :=
    collar_pasted_shell_homotopy_equiv hCont_param hCont_proj hDist_param hProj_param hParam_proj
      r_col hr_col f f_inv (modelTorusTwist ε₁ ε₂ m) (modelTorusTwistInv ε₁ ε₂ m)
      hf_cont hfinv_cont hf_maps hf_left hf_core hf_open14 hf_open_col
      hTwinv_cont hTw_maps hTwinv_maps
      (fun v _ => hTw_left v) (fun v _ => hTw_right v)
      H_tw hCont_Htw hHtw_0 hHtw_1

  let W₀ : Set R3 := plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4))
  let W_shell : Set R3 :=
    (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4))
  have hSub_W₀_1 : W₀ ⊆ plSolidTorus 1 := fun _ hu => hSub_12_1 hu.1
  have hSub_Wsh_α1 : W_shell ⊆ α '' plSolidTorus 1 := by
    intro y hy
    have hy12 : y ∈ α '' plSolidTorus (1 / 2) := by
      rw [← hImg_α]
      exact hy.1
    exact Set.image_mono hSub_12_1 hy12
  have hMaps_α_W : Set.MapsTo α W₀ W_shell := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [hImg_α]
      exact Set.mem_image_of_mem _ hu.1
    · rintro ⟨v, hv, hv_eq⟩
      apply hu.2
      refine ⟨v, hv, ?_⟩
      dsimp only [f]
      rw [hv_eq, hα_left u (hSub_W₀_1 hu)]
  have hMaps_αinv_W : Set.MapsTo α_inv W_shell W₀ := by
    intro y hy
    have hy12 : y ∈ α '' plSolidTorus (1 / 2) := by
      rw [← hImg_α]
      exact hy.1
    rcases hy12 with ⟨u, hu, rfl⟩
    rw [hα_left u (hSub_12_1 hu)]
    refine ⟨hu, ?_⟩
    rintro ⟨v, hv, rfl⟩
    apply hy.2
    have hv_col : v ∈ plSolidTorus r_col := hOpenSubTorus (le_of_lt hr_col.1) hv
    rw [(hα_f v hv_col).2]
    exact Set.mem_image_of_mem _ hv

  let Φ_ret : R3 → R3 := fun y => Φ₀ (α_inv y)
  let J_inc : R3 → R3 := fun u => α (J₀ u)
  let K₁ : ℝ × R3 → R3 := K₁₀
  let K₂ : ℝ × R3 → R3 := fun p => α (K₂₀ (p.1, α_inv p.2))

  refine ⟨ε₁, ε₂, m, Φ_ret, J_inc, K₁, K₂, hε₁, hε₂, hNoBallSep,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCont_K₁₀, hMaps_K₁₀, ?_, ?_, ?_, ?_⟩
  · 
    exact hCont_Φ₀.comp (hαinv_cont.mono hSub_Wsh_α1) hMaps_αinv_W
  · 
    exact hMaps_Φ₀.comp hMaps_αinv_W
  · 
    intro y hy
    rw [hProp_out₀ (α_inv y) (hMaps_αinv_W hy)]
    constructor
    · intro hbdry
      rw [hImg_α, ← hα_right y (hSub_Wsh_α1 hy)]
      exact Set.mem_image_of_mem _ hbdry
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu_1 : u ∈ plSolidTorus 1 := by
        change plTorusDist u ≤ 1
        have heq : plTorusDist u = 1 / 2 := hu
        linarith
      change α_inv (α u) ∈ plTorusBdry (1 / 2)
      rwa [hα_left u hu_1]
  · 
    intro y hy
    rw [hProp_in₀ (α_inv y) (hMaps_αinv_W hy)]
    constructor
    · rintro ⟨v, hv, hv_eq⟩
      have hv_col : v ∈ plSolidTorus r_col := by
        change plTorusDist v ≤ r_col
        have heq : plTorusDist v = 1 / 4 := hv
        linarith [hr_col.1]
      rw [← hα_right y (hSub_Wsh_α1 hy), ← hv_eq, (hα_f v hv_col).2]
      exact Set.mem_image_of_mem _ hv
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
  · 
    intro u hu
    have hu_1 : u ∈ plSolidTorus 1 := by
      change plTorusDist u ≤ 1
      have heq : plTorusDist u = 1 / 2 := hu
      linarith
    change Φ₀ (α_inv (α u)) = u
    rw [hα_left u hu_1]
    exact hInv_out₀ u hu
  · 
    intro v hv
    dsimp only [Φ_ret]
    exact hInv_in₀ v hv
  · 
    exact (hα_cont.mono hSub_W₀_1).comp hCont_J₀ hMaps_J₀
  · 
    exact hMaps_α_W.comp hMaps_J₀
  · 
    intro u hu
    obtain ⟨h0, h1⟩ := hEnd_K₁₀ u hu
    refine ⟨?_, h1⟩
    dsimp only [K₁, Φ_ret, J_inc]
    rw [hα_left (J₀ u) (hSub_W₀_1 (hMaps_J₀ hu))]
    exact h0
  · 
    let step_K₂ : ℝ × R3 → ℝ × R3 := fun p => (p.1, α_inv p.2)
    have hCont_step : ContinuousOn step_K₂ (Set.Icc (0 : ℝ) 1 ×ˢ W_shell) :=
      continuousOn_fst.prodMk
        ((hαinv_cont.mono hSub_Wsh_α1).comp continuousOn_snd (fun _ hp => hp.2))
    have hMaps_step : Set.MapsTo step_K₂
        (Set.Icc (0 : ℝ) 1 ×ˢ W_shell) (Set.Icc (0 : ℝ) 1 ×ˢ W₀) :=
      fun _ hp => ⟨hp.1, hMaps_αinv_W hp.2⟩
    have hCont_mid : ContinuousOn (fun p : ℝ × R3 => K₂₀ (step_K₂ p))
        (Set.Icc (0 : ℝ) 1 ×ˢ W_shell) :=
      hCont_K₂₀.comp hCont_step hMaps_step
    exact (hα_cont.mono hSub_W₀_1).comp hCont_mid
      (fun p hp => hMaps_K₂₀ p.1 hp.1 (α_inv p.2) (hMaps_αinv_W hp.2))
  · 
    intro t ht y hy
    exact hMaps_α_W (hMaps_K₂₀ t ht (α_inv y) (hMaps_αinv_W hy))
  · 
    intro y hy
    obtain ⟨h0, h1⟩ := hEnd_K₂₀ (α_inv y) (hMaps_αinv_W hy)
    refine ⟨?_, ?_⟩
    · dsimp only [K₂, J_inc, Φ_ret]
      rw [h0]
    · dsimp only [K₂]
      rw [h1]
      exact hα_right y (hSub_Wsh_α1 hy)


theorem shell_poly_partition_and_collar_pullback (R : ℝ) (hR : 0 < R)
    (Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : R3 → R3)
    (hPL₁ : IsPLHomeoOn (plSolidTorus 1) (Ψ₁ '' plSolidTorus 1) Ψ₁ Ψ₁_inv)
    (hSubCube₁ : Ψ₁ '' plSolidTorus 1 ⊆ openCube3 R)
    (hOpen₁ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ₁ '' plOpenSolidTorus r))
    (hPL₂ : IsPLHomeoOn (plSolidTorus 1) (Ψ₂ '' plSolidTorus 1) Ψ₂ Ψ₂_inv)
    (hOpen₂ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ₂ '' plOpenSolidTorus r))
    (H_mid H_mid_inv : R3 → R3)
    (hCont_H : Continuous H_mid)
    (hCont_Hinv : Continuous H_mid_inv)
    (hLeft_H : ∀ x : R3, H_mid_inv (H_mid x) = x)
    (hRight_H : ∀ y : R3, H_mid (H_mid_inv y) = y)
    (hNest_out : Ψ₂ '' plSolidTorus (1 / 4) ⊆ H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2)))
    (hPA_ext : IsPiecewiseAffineMapOn (closedCube3 R \ (Ψ₁ '' plOpenSolidTorus (1 / 2))) H_mid) :
    IsPLHomeoOn (plSolidTorus 1) ((fun x => x) '' plSolidTorus 1) (fun x => x) (fun x => x) ∧
    IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) (fun u => H_mid (Ψ₁ u)) ∧
    Set.InjOn (fun u => H_mid (Ψ₁ u)) (plTorusShell (1 / 2) (3 / 4)) ∧
    interior (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) = H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2)) ∧
    interior (Ψ₂ '' plSolidTorus (1 / 4)) = Ψ₂ '' plOpenSolidTorus (1 / 4) ∧
    (∃ cells_W : List PolyCell3,
      IsPolyCellPartition
        ((H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4))) cells_W) ∧
    (∀ G : R3 → R3,
      IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (1 / 2)) G →
      IsPiecewiseAffineMapOn (Ψ₁ '' plTorusShell (1 / 4) (1 / 2)) (fun x => G (Ψ₁_inv x))) :=
by
  classical
  have _ := hR
  
  
  
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨h1, h2⟩ p (hp | hp)
      · exact h1 p hp
      · exact h2 p hp

  have hUnionClosed : ∀ L : List PolyCell3, IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons H Ls ih =>
      have hEq : {x : R3 | ∃ K ∈ (H :: Ls), x ∈ polyCellSet K} =
          polyCellSet H ∪ {x : R3 | ∃ K ∈ Ls, x ∈ polyCellSet K} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (hCellClosed H).union ih

  have hEmptyIntUnion : ∀ {A B : Set R3},
      IsClosed A → interior A = ∅ → interior B = ∅ → interior (A ∪ B) = ∅ := by
    intro A B hCA hIA hIB
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hNotSubA : ¬ interior (A ∪ B) ⊆ A := by
      intro hSub
      have hzA : z ∈ interior A := interior_maximal hSub isOpen_interior hz
      rw [hIA] at hzA; exact hzA
    rcases Set.not_subset.mp hNotSubA with ⟨w, hw_int, hw_notA⟩
    have hw_subB : interior (A ∪ B) \ A ⊆ B := by
      intro u hu
      rcases interior_subset hu.1 with huA | huB
      · exact False.elim (hu.2 huA)
      · exact huB
    have hwB : w ∈ interior B :=
      interior_maximal hw_subB (isOpen_interior.sdiff hCA) ⟨hw_int, hw_notA⟩
    rw [hIB] at hwB; exact hwB

  have hEmptyCellsUnion : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L hL
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq, interior_empty]
    | cons H Ls ih =>
      have hEq : {x : R3 | ∃ K ∈ (H :: Ls), x ∈ polyCellSet K} =
          polyCellSet H ∪ {x : R3 | ∃ K ∈ Ls, x ∈ polyCellSet K} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact hEmptyIntUnion (hCellClosed H) (hL H List.mem_cons_self)
        (ih (fun K hK => hL K (List.mem_cons_of_mem _ hK)))

  have hPartRegClosed : ∀ {X : Set R3} {cells : List PolyCell3},
      IsPolyCellPartition X cells → X ⊆ closure (interior X) := by
    intro X cells hPart x hx
    have hx' : x ∈ {z : R3 | ∃ H ∈ cells, z ∈ polyCellSet H} := hPart.2.2 ▸ hx
    rcases hx' with ⟨H, hH, hxH⟩
    have hSubH : polyCellSet H ⊆ X := by
      intro z hz; rw [hPart.2.2]; exact ⟨H, hH, hz⟩
    have hClEq : closure (interior (polyCellSet H)) = polyCellSet H := by
      rw [(hCellConvex H).closure_interior_eq_closure_of_nonempty_interior (hPart.1 H hH),
          (hCellClosed H).closure_eq]
    exact closure_mono (interior_mono hSubH) (hClEq.symm ▸ hxH)

  have hFilterNonemptyEq : ∀ {X : Set R3} (L : List PolyCell3),
      X ⊆ closure (interior X) →
      X = {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      X = {x : R3 | ∃ H ∈ L.filter (fun H => decide (interior (polyCellSet H)).Nonempty),
            x ∈ polyCellSet H} := by
    intro X L hReg hXEq
    let L_pos := L.filter (fun H => decide (interior (polyCellSet H)).Nonempty)
    let L_zero := L.filter (fun H => !decide (interior (polyCellSet H)).Nonempty)
    let U_pos : Set R3 := {x : R3 | ∃ H ∈ L_pos, x ∈ polyCellSet H}
    let U_zero : Set R3 := {x : R3 | ∃ H ∈ L_zero, x ∈ polyCellSet H}
    have hClosedPos : IsClosed U_pos := hUnionClosed L_pos
    have hZeroInt : interior U_zero = ∅ := by
      refine hEmptyCellsUnion L_zero ?_
      intro H hH
      have hNot : ¬ (interior (polyCellSet H)).Nonempty := by
        simpa [L_zero] using (List.mem_filter.mp hH).2
      exact Set.not_nonempty_iff_eq_empty.mp hNot
    have hPosSubX : U_pos ⊆ X := by
      rintro x ⟨H, hH, hxH⟩
      rw [hXEq]
      exact ⟨H, List.mem_of_mem_filter hH, hxH⟩
    have hIntXSubPos : interior X ⊆ U_pos := by
      intro z hz
      by_contra hz_not
      have hG_sub : interior X \ U_pos ⊆ U_zero := by
        intro u ⟨hu_int, hu_not⟩
        have huX : u ∈ {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := hXEq ▸ interior_subset hu_int
        rcases huX with ⟨H, hH, huH⟩
        by_cases hne : (interior (polyCellSet H)).Nonempty
        · exact False.elim (hu_not ⟨H, List.mem_filter.mpr ⟨hH, decide_eq_true hne⟩, huH⟩)
        · exact ⟨H, List.mem_filter.mpr ⟨hH, by simp [hne]⟩, huH⟩
      have hz_zero : z ∈ interior U_zero :=
        interior_maximal hG_sub (isOpen_interior.sdiff hClosedPos) ⟨hz, hz_not⟩
      rw [hZeroInt] at hz_zero
      exact hz_zero
    exact Set.Subset.antisymm (hReg.trans (closure_minimal hIntXSubPos hClosedPos)) hPosSubX

  have hPairwiseToFin : ∀ {L : List PolyCell3},
      L.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPW i j hij
    have hGet := List.pairwise_iff_getElem.mp hPW
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hGet i.val j.val i.isLt j.isLt hlt
    · exact (hGet j.val i.val j.isLt i.isLt hgt).symm

  
  
  
  have hStrictOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2} := by
    intro H
    induction H with
    | nil =>
      have hEq : {x : R3 | ∀ q ∈ ([] : PolyCell3), inner ℝ q.1 x < q.2} = Set.univ := by
        ext x; simp
      rw [hEq]; exact isOpen_univ
    | cons p ps ih =>
      have hEq : {x : R3 | ∀ q ∈ (p :: ps), inner ℝ q.1 x < q.2} =
          {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
        ext x; simp
      rw [hEq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  have hStrictIntEq : ∀ H : PolyCell3, (∀ q ∈ H, q.1 ≠ 0) →
      interior (polyCellSet H) = {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2} := by
    intro H hNz
    refine Set.Subset.antisymm ?_
      (interior_maximal (fun x hx q hq => le_of_lt (hx q hq)) (hStrictOpen H))
    intro x hx q hq
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hnorm : 0 < ‖q.1‖ := norm_pos_iff.mpr (hNz q hq)
    have hnorm_ne : ‖q.1‖ ≠ 0 := ne_of_gt hnorm
    let t : ℝ := ε / (2 * ‖q.1‖)
    have ht : 0 < t := div_pos hε (by linarith)
    have hInBall : x + t • q.1 ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht)]
      have hmul : t * ‖q.1‖ = ε / 2 := by
        dsimp only [t]
        field_simp [hnorm_ne]
      linarith
    have hle : inner ℝ q.1 (x + t • q.1) ≤ q.2 := interior_subset (hBall hInBall) q hq
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < t * ‖q.1‖ ^ 2 := mul_pos ht (sq_pos_of_pos hnorm)
    linarith

  have hSepDisj : ∀ (n : R3) (c : ℝ) (S₁ S₂ : Set R3),
      n ≠ 0 →
      (∀ x ∈ S₁, inner ℝ n x ≤ c) →
      (∀ x ∈ S₂, c ≤ inner ℝ n x) →
      Disjoint (interior S₁) (interior S₂) := by
    intro n c S₁ S₂ hn hS₁ hS₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂
    have hnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hnorm_ne : ‖n‖ ≠ 0 := ne_of_gt hnorm
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    let t : ℝ := ε / (2 * ‖n‖)
    have ht : 0 < t := div_pos hε (by linarith)
    have htn : t * ‖n‖ = ε / 2 := by
      dsimp only [t]
      field_simp [hnorm_ne]
    have hIn₁ : x + t • n ∈ Metric.ball x ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht), htn]
      linarith [min_le_left ε₁ ε₂]
    have hIn₂ : x - t • n ∈ Metric.ball x ε₂ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht), htn]
      linarith [min_le_right ε₁ ε₂]
    have h1 : inner ℝ n (x + t • n) ≤ c := hS₁ _ (interior_subset (hB₁ hIn₁))
    have h2 : c ≤ inner ℝ n (x - t • n) := hS₂ _ (interior_subset (hB₂ hIn₂))
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have hpos : 0 < t * ‖n‖ ^ 2 := mul_pos ht (sq_pos_of_pos hnorm)
    linarith

  let planesOfCells : List PolyCell3 → List (R3 × ℝ) := fun cells =>
    cells.flatten.filter (fun p => decide (p.1 ≠ 0))

  have hPlanesOfCells : ∀ (K : Set R3) (cells_K : List PolyCell3),
      IsPolyCellPartition K cells_K →
      (∀ p ∈ planesOfCells cells_K, p.1 ≠ 0) ∧
      (∀ y ∈ K \ interior K, ∃ p ∈ planesOfCells cells_K, inner ℝ p.1 y = p.2) := by
    intro K cells_K hPart
    refine ⟨?_, ?_⟩
    · intro p hp
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    · rintro y ⟨hyK, hy_not_int⟩
      have hy' : y ∈ {z : R3 | ∃ H ∈ cells_K, z ∈ polyCellSet H} := hPart.2.2 ▸ hyK
      rcases hy' with ⟨H, hH, hyH⟩
      let H_nz : PolyCell3 := H.filter (fun p => decide (p.1 ≠ 0))
      have hEqCell : polyCellSet H_nz = polyCellSet H := by
        ext x
        constructor
        · intro hx p hp
          by_cases hp0 : p.1 = 0
          · have hy_p : inner ℝ p.1 y ≤ p.2 := hyH p hp
            rw [hp0, inner_zero_left] at hy_p ⊢
            exact hy_p
          · exact hx p (List.mem_filter.mpr ⟨hp, decide_eq_true hp0⟩)
        · intro hx p hp
          exact hx p (List.mem_of_mem_filter hp)
      have hSubK : polyCellSet H ⊆ K := by
        intro z hz; rw [hPart.2.2]; exact ⟨H, hH, hz⟩
      have hy_not_Hnz : y ∉ interior (polyCellSet H_nz) := by
        intro hy_int
        rw [hEqCell] at hy_int
        exact hy_not_int (interior_mono hSubK hy_int)
      have hNzH : ∀ q ∈ H_nz, q.1 ≠ 0 :=
        fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2
      rw [hStrictIntEq H_nz hNzH] at hy_not_Hnz
      simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hy_not_Hnz
      rcases hy_not_Hnz with ⟨p, hp_nz, hp_ge⟩
      have hp_H : p ∈ H := List.mem_of_mem_filter hp_nz
      have hp_le : inner ℝ p.1 y ≤ p.2 := hyH p hp_H
      refine ⟨p, List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H, hH, hp_H⟩,
        (List.mem_filter.mp hp_nz).2⟩, le_antisymm hp_le hp_ge⟩

  let splitPlanes : List (R3 × ℝ) → List PolyCell3 := fun ps =>
    ps.foldr
      (fun p acc => acc.map (fun H => (p.1, p.2) :: H) ++ acc.map (fun H => (-p.1, -p.2) :: H))
      [[]]

  have hSplitProps : ∀ (ps : List (R3 × ℝ)), (∀ p ∈ ps, p.1 ≠ 0) →
      (∀ H ∈ splitPlanes ps, ∀ q ∈ H, q.1 ≠ 0) ∧
      (splitPlanes ps).Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) ∧
      (∀ H ∈ splitPlanes ps, ∀ p ∈ ps, (p.1, p.2) ∈ H ∨ (-p.1, -p.2) ∈ H) ∧
      (∀ z : R3, (∀ p ∈ ps, inner ℝ p.1 z ≠ p.2) →
        ∃ H ∈ splitPlanes ps, ∀ q ∈ H, inner ℝ q.1 z < q.2) := by
    intro ps hNz
    induction ps with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro H hH q hq
        simp only [splitPlanes, List.foldr_nil, List.mem_singleton] at hH
        subst hH; nomatch hq
      · simp [splitPlanes]
      · intro _ _ _ hp; nomatch hp
      · intro z _
        exact ⟨[], by simp [splitPlanes], fun _ hq => nomatch hq⟩
    | cons p ps ih =>
      have hp_nz : p.1 ≠ 0 := hNz p List.mem_cons_self
      obtain ⟨ih_nz, ih_pw, ih_mem, ih_cov⟩ :=
        ih (fun q hq => hNz q (List.mem_cons_of_mem _ hq))
      have hSubCons : ∀ (r : R3 × ℝ) (H₀ : PolyCell3),
          polyCellSet (r :: H₀) ⊆ polyCellSet H₀ :=
        fun r H₀ x hx q hq => hx q (List.mem_cons_of_mem _ hq)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro H hH q hq
        simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map] at hH
        rcases hH with ⟨H₀, hH₀, rfl⟩ | ⟨H₀, hH₀, rfl⟩
        · rcases List.mem_cons.mp hq with rfl | hq₀
          · exact hp_nz
          · exact ih_nz H₀ hH₀ q hq₀
        · rcases List.mem_cons.mp hq with rfl | hq₀
          · exact neg_ne_zero.mpr hp_nz
          · exact ih_nz H₀ hH₀ q hq₀
      · change List.Pairwise _
          ((splitPlanes ps).map (fun H => (p.1, p.2) :: H) ++
           (splitPlanes ps).map (fun H => (-p.1, -p.2) :: H))
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · refine ih_pw.map _ ?_
          intro A B hDisj
          exact hDisj.mono (interior_mono (hSubCons _ A)) (interior_mono (hSubCons _ B))
        · refine ih_pw.map _ ?_
          intro A B hDisj
          exact hDisj.mono (interior_mono (hSubCons _ A)) (interior_mono (hSubCons _ B))
        · intro H₁ hH₁ H₂ hH₂
          rcases List.mem_map.mp hH₁ with ⟨A, _, rfl⟩
          rcases List.mem_map.mp hH₂ with ⟨B, _, rfl⟩
          refine hSepDisj p.1 p.2 _ _ hp_nz
            (fun x hx => hx (p.1, p.2) List.mem_cons_self) ?_
          intro x hx
          have hneg : inner ℝ (-p.1) x ≤ -p.2 := hx (-p.1, -p.2) List.mem_cons_self
          rw [inner_neg_left] at hneg
          linarith
      · intro H hH r hr
        simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map] at hH
        rcases hH with ⟨H₀, hH₀, rfl⟩ | ⟨H₀, hH₀, rfl⟩
        · rcases List.mem_cons.mp hr with rfl | hr₀
          · exact Or.inl List.mem_cons_self
          · rcases ih_mem H₀ hH₀ r hr₀ with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr (List.mem_cons_of_mem _ h2)
        · rcases List.mem_cons.mp hr with rfl | hr₀
          · exact Or.inr List.mem_cons_self
          · rcases ih_mem H₀ hH₀ r hr₀ with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro z hz
        obtain ⟨H₀, hH₀, hz₀⟩ := ih_cov z (fun q hq => hz q (List.mem_cons_of_mem _ hq))
        rcases lt_or_gt_of_ne (hz p List.mem_cons_self) with hlt | hgt
        · refine ⟨(p.1, p.2) :: H₀, ?_, ?_⟩
          · simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map]
            exact Or.inl ⟨H₀, hH₀, rfl⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq₀
            · exact hlt
            · exact hz₀ q hq₀
        · refine ⟨(-p.1, -p.2) :: H₀, ?_, ?_⟩
          · simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map]
            exact Or.inr ⟨H₀, hH₀, rfl⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq₀
            · rw [inner_neg_left]; linarith
            · exact hz₀ q hq₀

  have hChamberPartition : ∀ (W : Set R3) (planes : List (R3 × ℝ)),
      IsClosed W →
      W ⊆ closure (interior W) →
      (∀ p ∈ planes, p.1 ≠ 0) →
      (∀ y ∈ frontier W, ∃ p ∈ planes, inner ℝ p.1 y = p.2) →
      ∃ cells_W : List PolyCell3, IsPolyCellPartition W cells_W := by
    intro W planes hClosedW hRegW hNz hFront
    obtain ⟨hChNz, hChPW, hChMem, hChCov⟩ := hSplitProps planes hNz
    let cells_W : List PolyCell3 :=
      (splitPlanes planes).filter
        (fun H => decide (interior (polyCellSet H) ∩ interior W).Nonempty)
    refine ⟨cells_W, ?_, ?_, ?_⟩
    · intro H hH
      have hInter : (interior (polyCellSet H) ∩ interior W).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hH).2
      exact hInter.mono Set.inter_subset_left
    · exact hPairwiseToFin (hChPW.filter _)
    · let U_keep : Set R3 := {x : R3 | ∃ H ∈ cells_W, x ∈ polyCellSet H}
      have hSubW : U_keep ⊆ W := by
        rintro x ⟨H, hH, hxH⟩
        have hH_all : H ∈ splitPlanes planes := List.mem_of_mem_filter hH
        have hInter : (interior (polyCellSet H) ∩ interior W).Nonempty :=
          of_decide_eq_true (List.mem_filter.mp hH).2
        let U_H : Set R3 := interior (polyCellSet H)
        have hPreconn : IsPreconnected U_H := (hCellConvex H).interior.isPreconnected
        have hAvoidFront : ∀ z ∈ U_H, z ∉ frontier W := by
          intro z hz hzf
          obtain ⟨p, hp, hp_eq⟩ := hFront z hzf
          have hz_strict : ∀ q ∈ H, inner ℝ q.1 z < q.2 := by
            have hz' : z ∈ interior (polyCellSet H) := hz
            rwa [hStrictIntEq H (hChNz H hH_all)] at hz'
          rcases hChMem H hH_all p hp with hp_pos | hp_neg
          · linarith [hz_strict (p.1, p.2) hp_pos]
          · have hneg := hz_strict (-p.1, -p.2) hp_neg
            rw [inner_neg_left] at hneg
            linarith
        have hUnion : U_H ⊆ interior W ∪ (closure W)ᶜ := by
          intro z hz
          by_cases hcl : z ∈ closure W
          · left
            by_contra hnint
            exact hAvoidFront z hz ⟨hcl, hnint⟩
          · exact Or.inr hcl
        have hDisjW : Disjoint (interior W) (closure W)ᶜ := by
          rw [Set.disjoint_left]
          intro z hz hnc
          exact hnc (subset_closure (interior_subset hz))
        have hUH_sub : U_H ⊆ W :=
          (hPreconn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
            hDisjW hUnion hInter).trans interior_subset
        have hClEq : closure U_H = polyCellSet H := by
          rw [(hCellConvex H).closure_interior_eq_closure_of_nonempty_interior
              (hInter.mono Set.inter_subset_left),
              (hCellClosed H).closure_eq]
        exact closure_minimal hUH_sub hClosedW (hClEq.symm ▸ hxH)
      have hClosedKeep : IsClosed U_keep := hUnionClosed cells_W
      let planeCells : List PolyCell3 :=
        planes.map (fun p => [(p.1, p.2), (-p.1, -p.2)])
      have hPlaneIntEmpty : interior {x : R3 | ∃ H ∈ planeCells, x ∈ polyCellSet H} = ∅ := by
        refine hEmptyCellsUnion planeCells ?_
        intro H hH
        rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
        have hp_nz : p.1 ≠ 0 := hNz p hp
        have hNz2 : ∀ q ∈ ([(p.1, p.2), (-p.1, -p.2)] : PolyCell3), q.1 ≠ 0 := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact hp_nz
          · rcases List.mem_singleton.mp hq2 with rfl
            exact neg_ne_zero.mpr hp_nz
        rw [hStrictIntEq _ hNz2]
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        have h1 : inner ℝ p.1 z < p.2 := hz (p.1, p.2) List.mem_cons_self
        have h2 : inner ℝ (-p.1) z < -p.2 :=
          hz (-p.1, -p.2) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        rw [inner_neg_left] at h2
        linarith
      have hIntW_sub : interior W ⊆ U_keep := by
        intro z hz
        by_contra hz_not
        let G_open : Set R3 := interior W \ U_keep
        have hOpenG : IsOpen G_open := isOpen_interior.sdiff hClosedKeep
        have hzG : z ∈ G_open := ⟨hz, hz_not⟩
        have hNotSubPlanes : ¬ G_open ⊆ {x : R3 | ∃ H ∈ planeCells, x ∈ polyCellSet H} := by
          intro hSubP
          have hzP : z ∈ interior {x : R3 | ∃ H ∈ planeCells, x ∈ polyCellSet H} :=
            interior_maximal hSubP hOpenG hzG
          rw [hPlaneIntEmpty] at hzP
          exact hzP
        rcases Set.not_subset.mp hNotSubPlanes with ⟨z', hz'G, hz'notP⟩
        have hz'off : ∀ p ∈ planes, inner ℝ p.1 z' ≠ p.2 := by
          intro p hp hp_eq
          refine hz'notP ⟨[(p.1, p.2), (-p.1, -p.2)], List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact le_of_eq hp_eq
          · rcases List.mem_singleton.mp hq2 with rfl
            rw [inner_neg_left]; linarith
        obtain ⟨H, hH_all, hz'strict⟩ := hChCov z' hz'off
        have hz'intH : z' ∈ interior (polyCellSet H) := by
          rw [hStrictIntEq H (hChNz H hH_all)]
          exact hz'strict
        have hInter_ne : (interior (polyCellSet H) ∩ interior W).Nonempty := ⟨z', hz'intH, hz'G.1⟩
        have hH_keep : H ∈ cells_W := List.mem_filter.mpr ⟨hH_all, decide_eq_true hInter_ne⟩
        exact hz'G.2 ⟨H, hH_keep, interior_subset hz'intH⟩
      exact Set.Subset.antisymm (hRegW.trans (closure_minimal hIntW_sub hClosedKeep)) hSubW

  
  
  
  have hAffineUpgrade : ∀ (S : Set R3) (A : R3 →ᵃ[ℝ] R3),
      (interior S).Nonempty →
      Set.InjOn A S →
      ∃ (A_inv : R3 →ᵃ[ℝ] R3) (h_hom : R3 ≃ₜ R3),
        (∀ x, h_hom x = A x) ∧ (∀ y, h_hom.symm y = A_inv y) := by
    intro S A ⟨x₀, hx₀⟩ hInjA
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hInjLin : Function.Injective A.linear := by
      intro v₁ v₂ hLv
      by_contra hne
      let v : R3 := v₁ - v₂
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hv_norm_ne : ‖v‖ ≠ 0 := ne_of_gt hv_norm
      let t : ℝ := δ / (2 * ‖v‖)
      have ht : 0 < t := div_pos hδ (by linarith)
      have hx₀_S : x₀ ∈ S := interior_subset (hBall (Metric.mem_ball_self hδ))
      have hx₁_S : t • v + x₀ ∈ S := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht)]
        have htv : t * ‖v‖ = δ / 2 := by
          dsimp only [t]
          field_simp [hv_norm_ne]
        linarith
      have hA_eq : A (t • v + x₀) = A x₀ := by
        have h1 : A (t • v + x₀) = A.linear (t • v) + A x₀ := by
          simpa using A.map_vadd x₀ (t • v)
        have h2 : A.linear (t • v) = 0 := by
          rw [map_smul, show v = v₁ - v₂ from rfl, map_sub, hLv, sub_self, smul_zero]
        rw [h1, h2, zero_add]
      have hEqPts : t • v + x₀ = x₀ := hInjA hx₁_S hx₀_S hA_eq
      have htv0 : t • v = 0 := by
        calc t • v = (t • v + x₀) - x₀ := (add_sub_cancel_right _ _).symm
          _ = x₀ - x₀ := by rw [hEqPts]
          _ = 0 := sub_self x₀
      rcases smul_eq_zero.mp htv0 with ht0 | hv0
      · linarith
      · exact hv_ne hv0
    let e_lin : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInjLin
    have he : ∀ x : R3, e_lin x = A.linear x := fun _ => rfl
    let A_inv : R3 →ᵃ[ℝ] R3 :=
      e_lin.symm.toAffineMap - AffineMap.const ℝ R3 (e_lin.symm (A 0))
    have hA_eq : ∀ x : R3, A x = e_lin x + A 0 := by
      intro x
      simpa [he] using A.map_vadd 0 x
    have hAinv_eq : ∀ y : R3, A_inv y = e_lin.symm (y - A 0) := by
      intro y
      change e_lin.symm y - e_lin.symm (A 0) = e_lin.symm (y - A 0)
      rw [map_sub]
    have hLeft : Function.LeftInverse A_inv A := by
      intro x
      rw [hAinv_eq, hA_eq, add_sub_cancel_right, e_lin.symm_apply_apply]
    have hRight : Function.RightInverse A_inv A := by
      intro y
      rw [hA_eq, hAinv_eq, e_lin.apply_symm_apply, sub_add_cancel]
    exact ⟨A_inv, {
      toFun := A
      invFun := A_inv
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := A.continuous_of_finiteDimensional
      continuous_invFun := A_inv.continuous_of_finiteDimensional
    }, fun _ => rfl, fun _ => rfl⟩

  let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun B K =>
    K.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))

  have hPullbackCellSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
      polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
    intro B K
    ext x
    simp only [polyCellSet, pullbackCell, List.mem_map, Set.mem_ofPred_eq, Set.mem_preimage]
    have hBx : B x = B.linear x + B 0 := by simpa using B.map_vadd 0 x
    constructor
    · intro h p hp
      have hp' := h (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)) ⟨p, hp, rfl⟩
      dsimp only at hp'
      rw [LinearMap.adjoint_inner_left] at hp'
      rw [hBx, inner_add_right]
      linarith
    · rintro h _ ⟨p, hp, rfl⟩
      dsimp only
      rw [LinearMap.adjoint_inner_left]
      have hp' : inner ℝ p.1 (B x) ≤ p.2 := h p hp
      rw [hBx, inner_add_right] at hp'
      linarith

  have hPairListPW : ∀ (n m : ℕ),
      ((List.finRange n).flatMap (fun i => (List.finRange m).map (fun j => (i, j)))).Pairwise
        (· ≠ ·) := by
    intro n m
    have hAux : ∀ (L : List (Fin n)), L.Pairwise (· ≠ ·) →
        (L.flatMap (fun i => (List.finRange m).map (fun j => (i, j)))).Pairwise (· ≠ ·) := by
      intro L hLPW
      induction L with
      | nil => simp
      | cons i Ls ih =>
        rcases List.pairwise_cons.mp hLPW with ⟨hi_ne, hLsPW⟩
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hLsPW, ?_⟩
        · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange m)).map _ ?_
          intro j₁ j₂ hj hEq
          exact hj (Prod.mk.inj hEq).2
        · intro p₁ hp₁ p₂ hp₂ hEq
          rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hp₂ with ⟨i₂, hi₂, hp₂'⟩
          rcases List.mem_map.mp hp₂' with ⟨_, _, rfl⟩
          exact hi_ne i₂ hi₂ (Prod.mk.inj hEq).1
    exact hAux (List.finRange n) (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n))

  have hPAComp : ∀ (X Y : Set R3) (F G : R3 → R3),
      IsPiecewiseAffineMapOn X F →
      Set.InjOn F X →
      Set.MapsTo F X Y →
      IsPiecewiseAffineMapOn Y G →
      IsPiecewiseAffineMapOn X (fun x => G (F x)) := by
    intro X Y F G ⟨hContF, cells_X, hPart_X, hAff_X⟩ hInjF hMaps ⟨hContG, cells_Y, hPart_Y, hAff_Y⟩
    have hSubX : ∀ i : Fin cells_X.length, polyCellSet cells_X[i] ⊆ X := by
      intro i x hx; rw [hPart_X.2.2]; exact ⟨cells_X[i], List.getElem_mem _, hx⟩
    let A : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) := fun i =>
      Classical.choose (hAff_X cells_X[i] (List.getElem_mem _))
    have hEqA : ∀ i : Fin cells_X.length, Set.EqOn F (A i) (polyCellSet cells_X[i]) :=
      fun i => Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem _))
    have hUpg : ∀ i : Fin cells_X.length,
        ∃ (A_inv : R3 →ᵃ[ℝ] R3) (h_hom : R3 ≃ₜ R3),
          (∀ x, h_hom x = A i x) ∧ (∀ y, h_hom.symm y = A_inv y) := by
      intro i
      exact hAffineUpgrade (polyCellSet cells_X[i]) (A i)
        (hPart_X.1 cells_X[i] (List.getElem_mem _))
        ((hInjF.mono (hSubX i)).congr (hEqA i))
    let h_hom : Fin cells_X.length → (R3 ≃ₜ R3) :=
      fun i => Classical.choose (Classical.choose_spec (hUpg i))
    have hh_eq : ∀ (i : Fin cells_X.length) (x : R3), h_hom i x = A i x :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hUpg i))).1
    let B : Fin cells_Y.length → (R3 →ᵃ[ℝ] R3) := fun j =>
      Classical.choose (hAff_Y cells_Y[j] (List.getElem_mem _))
    have hEqB : ∀ j : Fin cells_Y.length, Set.EqOn G (B j) (polyCellSet cells_Y[j]) :=
      fun j => Classical.choose_spec (hAff_Y cells_Y[j] (List.getElem_mem _))
    let pairs : List (Fin cells_X.length × Fin cells_Y.length) :=
      (List.finRange cells_X.length).flatMap
        (fun i => (List.finRange cells_Y.length).map (fun j => (i, j)))
    let rawCell : Fin cells_X.length × Fin cells_Y.length → PolyCell3 :=
      fun p => cells_X[p.1] ++ pullbackCell (A p.1) cells_Y[p.2]
    have hRawSet : ∀ p : Fin cells_X.length × Fin cells_Y.length,
        polyCellSet (rawCell p) =
          polyCellSet cells_X[p.1] ∩ (h_hom p.1) ⁻¹' polyCellSet cells_Y[p.2] := by
      intro p
      rw [hCellAppend, hPullbackCellSet]
      ext x
      simp [hh_eq p.1]
    have hRawPW : (pairs.map rawCell).Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) := by
      refine (hPairListPW cells_X.length cells_Y.length).map rawCell ?_
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun h => hne (congrArg _ h)
        have hSubInt : ∀ j : Fin cells_Y.length,
            interior (polyCellSet (rawCell (i₁, j))) ⊆
              (h_hom i₁) ⁻¹' interior (polyCellSet cells_Y[j]) := by
          intro j
          rw [hRawSet (i₁, j)]
          dsimp only
          rw [(h_hom i₁).preimage_interior]
          exact interior_mono Set.inter_subset_right
        exact ((hPart_Y.2.1 j₁ j₂ hj).preimage (h_hom i₁)).mono (hSubInt j₁) (hSubInt j₂)
      · exact (hPart_X.2.1 i₁ i₂ hi).mono
          (interior_mono (by rw [hRawSet]; exact Set.inter_subset_left))
          (interior_mono (by rw [hRawSet]; exact Set.inter_subset_left))
    have hUnfiltUnion : X = {x : R3 | ∃ H ∈ pairs.map rawCell, x ∈ polyCellSet H} := by
      ext x
      constructor
      · intro hx
        have hxX : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := hPart_X.2.2 ▸ hx
        rcases hxX with ⟨H, hH, hxH⟩
        obtain ⟨i_val, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH
        let i : Fin cells_X.length := ⟨i_val, hi_lt⟩
        have hFx_eq : F x = h_hom i x := (hEqA i hxH).trans (hh_eq i x).symm
        have hFxY : F x ∈ {z : R3 | ∃ K ∈ cells_Y, z ∈ polyCellSet K} :=
          hPart_Y.2.2 ▸ hMaps hx
        rcases hFxY with ⟨K, hK, hFxK⟩
        obtain ⟨j_val, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hK
        let j : Fin cells_Y.length := ⟨j_val, hj_lt⟩
        have hp_mem : (i, j) ∈ pairs := by
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        refine ⟨rawCell (i, j), List.mem_map.mpr ⟨(i, j), hp_mem, rfl⟩, ?_⟩
        rw [hRawSet (i, j)]
        exact ⟨hxH, by simpa [hFx_eq] using hFxK⟩
      · rintro ⟨H, hH_mem, hxP⟩
        rcases List.mem_map.mp hH_mem with ⟨p, _, rfl⟩
        rw [hRawSet p] at hxP
        exact hSubX p.1 hxP.1
    let keepPred : PolyCell3 → Bool := fun H => decide (interior (polyCellSet H)).Nonempty
    let good_pairs := pairs.filter (keepPred ∘ rawCell)
    let cells_comp := good_pairs.map rawCell
    have hCompEqFilter : cells_comp = (pairs.map rawCell).filter keepPred :=
      List.filter_map.symm
    refine ⟨hContG.comp hContF hMaps, cells_comp, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rw [hCompEqFilter] at hH
      exact of_decide_eq_true (List.mem_filter.mp hH).2
    · have hPW_comp : cells_comp.Pairwise
          (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) := by
        rw [hCompEqFilter]
        exact hRawPW.filter _
      exact hPairwiseToFin hPW_comp
    · rw [hCompEqFilter]
      exact hFilterNonemptyEq (pairs.map rawCell) (hPartRegClosed hPart_X) hUnfiltUnion
    · intro H hH
      rcases List.mem_map.mp hH with ⟨p, _, rfl⟩
      refine ⟨(B p.2).comp (A p.1), ?_⟩
      intro x hx
      rw [hRawSet p] at hx
      have hFx : F x = A p.1 x := hEqA p.1 hx.1
      have hAx_mem : A p.1 x ∈ polyCellSet cells_Y[p.2] := by
        simpa [hh_eq p.1] using hx.2
      change G (F x) = B p.2 (A p.1 x)
      rw [hFx, hEqB p.2 hAx_mem]

  have hRestrictPA : ∀ (A B : Set R3) (cells_A : List PolyCell3) (φ : R3 → R3),
      A ⊆ B →
      IsPolyCellPartition A cells_A →
      IsPiecewiseAffineMapOn B φ →
      IsPiecewiseAffineMapOn A φ := by
    intro A B cells_A φ hSub hPartA hPAB
    have hPA_id : IsPiecewiseAffineMapOn A (fun x => x) :=
      ⟨continuousOn_id, cells_A, hPartA, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩
    exact hPAComp A B (fun x => x) φ hPA_id (fun _ _ _ _ h => h) hSub hPAB

  have hPAImagePart : ∀ (X : Set R3) (F : R3 → R3),
      IsPiecewiseAffineMapOn X F →
      Set.InjOn F X →
      ∃ cells_img : List PolyCell3, IsPolyCellPartition (F '' X) cells_img := by
    intro X F ⟨_, cells_X, hPart_X, hAff_X⟩ hInjF
    have hSubX : ∀ i : Fin cells_X.length, polyCellSet cells_X[i] ⊆ X := by
      intro i x hx; rw [hPart_X.2.2]; exact ⟨cells_X[i], List.getElem_mem _, hx⟩
    let A : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) := fun i =>
      Classical.choose (hAff_X cells_X[i] (List.getElem_mem _))
    have hEqA : ∀ i : Fin cells_X.length, Set.EqOn F (A i) (polyCellSet cells_X[i]) :=
      fun i => Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem _))
    have hUpg : ∀ i : Fin cells_X.length,
        ∃ (A_inv : R3 →ᵃ[ℝ] R3) (h_hom : R3 ≃ₜ R3),
          (∀ x, h_hom x = A i x) ∧ (∀ y, h_hom.symm y = A_inv y) := by
      intro i
      exact hAffineUpgrade (polyCellSet cells_X[i]) (A i)
        (hPart_X.1 cells_X[i] (List.getElem_mem _))
        ((hInjF.mono (hSubX i)).congr (hEqA i))
    let A_inv : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hUpg i)
    let h_hom : Fin cells_X.length → (R3 ≃ₜ R3) :=
      fun i => Classical.choose (Classical.choose_spec (hUpg i))
    have hh_eq : ∀ (i : Fin cells_X.length) (x : R3), h_hom i x = A i x :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hUpg i))).1
    have hh_symm : ∀ (i : Fin cells_X.length) (y : R3), (h_hom i).symm y = A_inv i y :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hUpg i))).2
    let imgCell : Fin cells_X.length → PolyCell3 :=
      fun i => pullbackCell (A_inv i) cells_X[i]
    have hImgSet : ∀ i : Fin cells_X.length,
        polyCellSet (imgCell i) = F '' polyCellSet cells_X[i] := by
      intro i
      rw [hPullbackCellSet]
      have hPre : (A_inv i) ⁻¹' polyCellSet cells_X[i] = (h_hom i) '' polyCellSet cells_X[i] := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image, ← hh_symm i y]
        constructor
        · intro hy; exact ⟨(h_hom i).symm y, hy, (h_hom i).apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx
      have hEqHom : Set.EqOn (h_hom i) F (polyCellSet cells_X[i]) :=
        fun x hx => (hh_eq i x).trans (hEqA i hx).symm
      rw [hPre, hEqHom.image_eq]
    have hImgInt : ∀ i : Fin cells_X.length,
        interior (polyCellSet (imgCell i)) = F '' interior (polyCellSet cells_X[i]) := by
      intro i
      have hEqHom : Set.EqOn F (h_hom i) (polyCellSet cells_X[i]) :=
        fun x hx => (hEqA i hx).trans (hh_eq i x).symm
      rw [hImgSet i, hEqHom.image_eq, ← (h_hom i).image_interior,
          (hEqHom.symm.mono interior_subset).image_eq]
    let cells_img : List PolyCell3 := List.ofFn imgCell
    refine ⟨cells_img, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_ofFn.mp hH with ⟨i, rfl⟩
      rw [hImgInt i]
      exact (hPart_X.1 cells_X[i] (List.getElem_mem _)).image F
    · intro i j hij
      have hi_len : i.val < cells_X.length := by simpa [cells_img] using i.isLt
      have hj_len : j.val < cells_X.length := by simpa [cells_img] using j.isLt
      let i' : Fin cells_X.length := ⟨i.val, hi_len⟩
      let j' : Fin cells_X.length := ⟨j.val, hj_len⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      change Disjoint (interior (polyCellSet (cells_img[i.val]'i.isLt)))
        (interior (polyCellSet (cells_img[j.val]'j.isLt)))
      simp only [cells_img, List.getElem_ofFn]
      rw [hImgInt i', hImgInt j', Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEqF⟩
      have hx_eq : x₁ = x₂ :=
        hInjF (hSubX i' (interior_subset hx₁)) (hSubX j' (interior_subset hx₂)) hEqF.symm
      exact Set.disjoint_left.mp (hPart_X.2.1 i' j' hij') hx₁ (hx_eq ▸ hx₂)
    · ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, cells_img, List.mem_ofFn]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := hPart_X.2.2 ▸ hx
        rcases hx' with ⟨H, hH, hxH⟩
        obtain ⟨i_val, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH
        let i : Fin cells_X.length := ⟨i_val, hi_lt⟩
        refine ⟨imgCell i, ⟨i, rfl⟩, ?_⟩
        rw [hImgSet i]
        exact Set.mem_image_of_mem F hxH
      · rintro ⟨_, ⟨i, rfl⟩, hy⟩
        rw [hImgSet i] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, hSubX i hx, rfl⟩

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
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
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hCompactTorus : ∀ r : ℝ, 0 ≤ r → IsCompact (plSolidTorus r) := by
    intro r hr
    have hClosed : IsClosed (plSolidTorus r) := isClosed_le hCont_dist continuous_const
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

  have hRadialBdry : ∀ (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → ∀ (f : R3 → R3),
      ContinuousOn f (plSolidTorus 1) →
      Set.InjOn f (plSolidTorus 1) →
      IsOpen (f '' plOpenSolidTorus r) →
      interior (f '' plSolidTorus r) = f '' plOpenSolidTorus r ∧
      (∀ u ∈ plTorusBdry r, ∀ U : Set R3, U ∈ nhds (f u) →
        (∃ u_in ∈ plOpenSolidTorus r, f u_in ∈ U) ∧
        (∃ u_out ∈ plSolidTorus 1, r < plTorusDist u_out ∧ f u_out ∈ U)) := by
    intro r ⟨hr_pos, hr_lt1⟩ f hCont_f hInj_f hOpen_r
    have hBdryProps : ∀ u ∈ plTorusBdry r, ∀ U : Set R3, U ∈ nhds (f u) →
        (∃ u_in ∈ plOpenSolidTorus r, f u_in ∈ U) ∧
        (∃ u_out ∈ plSolidTorus 1, r < plTorusDist u_out ∧ f u_out ∈ U) := by
      intro u hu U hU
      have hu_dist : plTorusDist u = r := hu
      let M : ℝ := max (|u 0|) (|u 1|)
      have hM_abs : |M - 2| ≤ r := by
        have hle : |M - 2| ≤ plTorusDist u := le_max_left _ _
        rwa [hu_dist] at hle
      have hM_gt1 : 1 < M := by linarith [(abs_le.mp hM_abs).1]
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let γ : ℝ → R3 := fun lam =>
        BraidClosure.mkR3 (((2 + lam * (M - 2)) / M) * u 0)
          (((2 + lam * (M - 2)) / M) * u 1) (lam * u 2)
      let lam_hi : ℝ := min (3 / 2) ((1 + r) / (2 * r))
      have h1_lt_hi : 1 < lam_hi := by
        refine lt_min (by norm_num) ?_
        rw [lt_div_iff₀ (by linarith)]
        linarith
      have hγ1 : γ 1 = u := by
        have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
          rw [show 2 + (1 : ℝ) * (M - 2) = M by ring, div_self hM_ne]
        ext i
        fin_cases i
        · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
        · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
        · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
      have hCont_γ : Continuous γ := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [γ, BraidClosure.mkR3]
        · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
            continuous_const)
        · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
            continuous_const)
        · exact continuous_id.mul continuous_const
      have hγ_Icc : ∀ lam ∈ Set.Icc (1 / 2 : ℝ) lam_hi,
          plTorusDist (γ lam) = lam * r ∧ γ lam ∈ plSolidTorus 1 := by
        intro lam ⟨hlam_lo, hlam_hi⟩
        have hlam_nonneg : 0 ≤ lam := by linarith
        have hlam_le32 : lam ≤ 3 / 2 := le_trans hlam_hi (min_le_left _ _)
        have hlam_ler : lam ≤ (1 + r) / (2 * r) := le_trans hlam_hi (min_le_right _ _)
        have hnum_pos : 0 < 2 + lam * (M - 2) := by nlinarith [(abs_le.mp hM_abs).1]
        let c : ℝ := (2 + lam * (M - 2)) / M
        have hc_pos : 0 < c := div_pos hnum_pos hM_pos
        have hr0 : (γ lam) 0 = c * u 0 := rfl
        have hr1 : (γ lam) 1 = c * u 1 := rfl
        have hr2 : (γ lam) 2 = lam * u 2 := rfl
        have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
          rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
          exact div_mul_cancel₀ _ hM_ne
        have hdist_eq : plTorusDist (γ lam) = lam * r := by
          dsimp only [plTorusDist]
          rw [hr0, hr1, hr2, hmax_c, show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
              abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
              ← mul_max_of_nonneg _ _ hlam_nonneg, ← hu_dist]
          rfl
        refine ⟨hdist_eq, ?_⟩
        change plTorusDist (γ lam) ≤ 1
        rw [hdist_eq]
        have hmul_le : lam * (2 * r) ≤ 1 + r := (le_div_iff₀ (by linarith)).mp hlam_ler
        linarith
      have hContAt : ContinuousAt (fun lam : ℝ => f (γ lam)) 1 :=
        (hCont_f.comp hCont_γ.continuousOn (fun lam hlam => (hγ_Icc lam hlam).2)).continuousAt
          (Icc_mem_nhds (by norm_num) h1_lt_hi)
      have hPreNhds : (fun lam : ℝ => f (γ lam)) ⁻¹' U ∈ nhds (1 : ℝ) := by
        refine hContAt.preimage_mem_nhds ?_
        rwa [hγ1]
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hPreNhds
      refine ⟨?_, ?_⟩
      · let δ_in : ℝ := min (ε / 2) (1 / 4)
        have hδ_pos : 0 < δ_in := lt_min (by linarith) (by norm_num)
        have hδ_le1 : δ_in ≤ ε / 2 := min_le_left _ _
        have hδ_le2 : δ_in ≤ 1 / 4 := min_le_right _ _
        have hIcc_in : 1 - δ_in ∈ Set.Icc (1 / 2 : ℝ) lam_hi := ⟨by linarith, by linarith⟩
        have hBall_in : 1 - δ_in ∈ Metric.ball (1 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - δ_in - 1 = -δ_in by ring,
              abs_neg, abs_of_pos hδ_pos]
          linarith
        refine ⟨γ (1 - δ_in), ?_, hBall hBall_in⟩
        change plTorusDist (γ (1 - δ_in)) < r
        rw [(hγ_Icc (1 - δ_in) hIcc_in).1]
        nlinarith
      · let δ_out : ℝ := min (ε / 2) ((lam_hi - 1) / 2)
        have hδ_pos : 0 < δ_out := lt_min (by linarith) (by linarith)
        have hδ_le1 : δ_out ≤ ε / 2 := min_le_left _ _
        have hδ_le2 : δ_out ≤ (lam_hi - 1) / 2 := min_le_right _ _
        have hIcc_out : 1 + δ_out ∈ Set.Icc (1 / 2 : ℝ) lam_hi := ⟨by linarith, by linarith⟩
        have hBall_out : 1 + δ_out ∈ Metric.ball (1 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) + δ_out - 1 = δ_out by ring,
              abs_of_pos hδ_pos]
          linarith
        refine ⟨γ (1 + δ_out), (hγ_Icc (1 + δ_out) hIcc_out).2, ?_, hBall hBall_out⟩
        rw [(hγ_Icc (1 + δ_out) hIcc_out).1]
        nlinarith
    refine ⟨?_, hBdryProps⟩
    refine Set.Subset.antisymm ?_
      (interior_maximal (Set.image_mono (fun _ (hu : plTorusDist _ < r) =>
        show plTorusDist _ ≤ r from le_of_lt hu)) hOpen_r)
    intro y hy
    rcases interior_subset hy with ⟨u, hu, rfl⟩
    have hu_le : plTorusDist u ≤ r := hu
    rcases lt_or_eq_of_le hu_le with hlt | heq
    · exact Set.mem_image_of_mem f hlt
    · exfalso
      obtain ⟨u_out, hu_out1, hu_gt, hf_out⟩ :=
        (hBdryProps u heq (interior (f '' plSolidTorus r)) (isOpen_interior.mem_nhds hy)).2
      rcases interior_subset hf_out with ⟨w, hw, hw_eq⟩
      have hw1 : w ∈ plSolidTorus 1 := show plTorusDist w ≤ 1 by
        have hw_le : plTorusDist w ≤ r := hw
        linarith
      have hwu : w = u_out := hInj_f hw1 hu_out1 hw_eq
      have hw_le : plTorusDist w ≤ r := hw
      rw [hwu] at hw_le
      linarith

  have hShellReg : ∀ (r₁ r₂ : ℝ),
      r₁ ∈ Set.Ioo (0 : ℝ) 1 → r₂ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (f₁ f₂ : R3 → R3),
      ContinuousOn f₁ (plSolidTorus 1) → Set.InjOn f₁ (plSolidTorus 1) →
      IsOpen (f₁ '' plOpenSolidTorus r₂) →
      ContinuousOn f₂ (plSolidTorus 1) → Set.InjOn f₂ (plSolidTorus 1) →
      IsOpen (f₂ '' plOpenSolidTorus r₁) →
      f₂ '' plSolidTorus r₁ ⊆ f₁ '' plOpenSolidTorus r₂ →
      let W := (f₁ '' plSolidTorus r₂) \ (f₂ '' plOpenSolidTorus r₁)
      IsClosed W ∧
      W ⊆ closure (interior W) ∧
      frontier W ⊆ f₁ '' plTorusBdry r₂ ∪ f₂ '' plTorusBdry r₁ := by
    intro r₁ r₂ hr₁ hr₂ f₁ f₂ hCont₁ hInj₁ hOp₁ hCont₂ hInj₂ hOp₂ hNest
    let V_out := f₁ '' plSolidTorus r₂
    let O_in := f₁ '' plOpenSolidTorus r₂
    let N_in := f₂ '' plSolidTorus r₁
    let O_sub := f₂ '' plOpenSolidTorus r₁
    let W := V_out \ O_sub
    obtain ⟨hInt_V, hRad₁⟩ := hRadialBdry r₂ hr₂ f₁ hCont₁ hInj₁ hOp₁
    obtain ⟨_, hRad₂⟩ := hRadialBdry r₁ hr₁ f₂ hCont₂ hInj₂ hOp₂
    have hSub_r₂_1 : plSolidTorus r₂ ⊆ plSolidTorus 1 :=
      fun _ hu => le_trans hu (le_of_lt hr₂.2)
    have hSub_r₁_1 : plSolidTorus r₁ ⊆ plSolidTorus 1 :=
      fun _ hu => le_trans hu (le_of_lt hr₁.2)
    have hClosed_V : IsClosed V_out :=
      ((hCompactTorus r₂ (le_of_lt hr₂.1)).image_of_continuousOn (hCont₁.mono hSub_r₂_1)).isClosed
    have hClosed_N : IsClosed N_in :=
      ((hCompactTorus r₁ (le_of_lt hr₁.1)).image_of_continuousOn (hCont₂.mono hSub_r₁_1)).isClosed
    have hClosed_W : IsClosed W := hClosed_V.sdiff hOp₂
    have hInt_W : interior W = O_in \ N_in := by
      refine Set.Subset.antisymm ?_ ?_
      · intro y hy
        have hyV : y ∈ interior V_out := interior_mono Set.sdiff_subset hy
        rw [hInt_V] at hyV
        refine ⟨hyV, ?_⟩
        intro hyN
        have hyW : y ∈ W := interior_subset hy
        rcases hyN with ⟨v, hv, rfl⟩
        have hv_le : plTorusDist v ≤ r₁ := hv
        rcases lt_or_eq_of_le hv_le with hlt | heq
        · exact hyW.2 (Set.mem_image_of_mem f₂ hlt)
        · obtain ⟨v_in, hv_in, hfv_in⟩ :=
            (hRad₂ v heq (interior W) (isOpen_interior.mem_nhds hy)).1
          exact (interior_subset hfv_in).2 (Set.mem_image_of_mem f₂ hv_in)
      · refine interior_maximal ?_ (hOp₁.sdiff hClosed_N)
        rintro y ⟨hy_in, hy_not_N⟩
        exact ⟨Set.image_mono (fun _ (hu : plTorusDist _ < r₂) =>
            show plTorusDist _ ≤ r₂ from le_of_lt hu) hy_in,
          fun hy_sub => hy_not_N (Set.image_mono (fun _ (hu : plTorusDist _ < r₁) =>
            show plTorusDist _ ≤ r₁ from le_of_lt hu) hy_sub)⟩
    have hReg_W : W ⊆ closure (interior W) := by
      intro y hy
      rw [hInt_W, mem_closure_iff_nhds]
      intro G hG
      by_cases hy_in : y ∈ O_in
      · by_cases hy_N : y ∈ N_in
        · rcases hy_N with ⟨v, hv, rfl⟩
          have hv_le : plTorusDist v ≤ r₁ := hv
          rcases lt_or_eq_of_le hv_le with hlt | heq
          · exact False.elim (hy.2 (Set.mem_image_of_mem f₂ hlt))
          · have hGO : G ∩ O_in ∈ nhds (f₂ v) :=
              Filter.inter_mem hG (hOp₁.mem_nhds hy_in)
            obtain ⟨v_out, hv_out1, hv_gt, hfv_out⟩ := (hRad₂ v heq (G ∩ O_in) hGO).2
            refine ⟨f₂ v_out, hfv_out.1, hfv_out.2, ?_⟩
            rintro ⟨w, hw, hw_eq⟩
            have hwu : w = v_out := hInj₂ (hSub_r₁_1 hw) hv_out1 hw_eq
            have hw_le : plTorusDist w ≤ r₁ := hw
            rw [hwu] at hw_le
            linarith
        · exact ⟨y, mem_of_mem_nhds hG, hy_in, hy_N⟩
      · have hy_not_N : y ∈ N_inᶜ := fun hyN => hy_in (hNest hyN)
        rcases hy.1 with ⟨u, hu, rfl⟩
        have hu_le : plTorusDist u ≤ r₂ := hu
        rcases lt_or_eq_of_le hu_le with hlt | heq
        · exact False.elim (hy_in (Set.mem_image_of_mem f₁ hlt))
        · have hGN : G ∩ N_inᶜ ∈ nhds (f₁ u) :=
            Filter.inter_mem hG (hClosed_N.isOpen_compl.mem_nhds hy_not_N)
          obtain ⟨u_in, hu_in, hfu_in⟩ := (hRad₁ u heq (G ∩ N_inᶜ) hGN).1
          exact ⟨f₁ u_in, hfu_in.1, Set.mem_image_of_mem f₁ hu_in, hfu_in.2⟩
    have hFront_W : frontier W ⊆ f₁ '' plTorusBdry r₂ ∪ f₂ '' plTorusBdry r₁ := by
      intro y hy
      change y ∈ closure W \ interior W at hy
      rw [hClosed_W.closure_eq, hInt_W] at hy
      rcases hy with ⟨hyW, hy_not_int⟩
      by_cases hy_in : y ∈ O_in
      · right
        have hyN : y ∈ N_in := by
          by_contra hnotN
          exact hy_not_int ⟨hy_in, hnotN⟩
        rcases hyN with ⟨v, hv, rfl⟩
        have hv_le : plTorusDist v ≤ r₁ := hv
        rcases lt_or_eq_of_le hv_le with hlt | heq
        · exact False.elim (hyW.2 (Set.mem_image_of_mem f₂ hlt))
        · exact Set.mem_image_of_mem f₂ heq
      · left
        rcases hyW.1 with ⟨u, hu, rfl⟩
        have hu_le : plTorusDist u ≤ r₂ := hu
        rcases lt_or_eq_of_le hu_le with hlt | heq
        · exact False.elim (hy_in (Set.mem_image_of_mem f₁ hlt))
        · exact Set.mem_image_of_mem f₁ heq
    exact ⟨hClosed_W, hReg_W, hFront_W⟩

  
  
  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have he₀_nz : e₀ ≠ 0 := by
    intro h; have h0 : e₀ 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h
    simp [e₀, BraidClosure.mkR3] at h0
  have he₁_nz : e₁ ≠ 0 := by
    intro h; have h1 : e₁ 1 = (0 : R3) 1 := congrArg (fun v : R3 => v 1) h
    simp [e₁, BraidClosure.mkR3] at h1
  have he₂_nz : e₂ ≠ 0 := by
    intro h; have h2 : e₂ 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h
    simp [e₂, BraidClosure.mkR3] at h2
  have hInner_e₀ : ∀ x : R3, inner ℝ e₀ x = x 0 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, BraidClosure.mkR3]
  have hInner_e₁ : ∀ x : R3, inner ℝ e₁ x = x 1 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
  have hInner_e₂ : ∀ x : R3, inner ℝ e₂ x = x 2 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₂, BraidClosure.mkR3]

  let torusBdryPlanes : ℝ → List (R3 × ℝ) := fun r =>
    [(e₀, 2 + r), (e₀, -(2 + r)), (e₀, 2 - r), (e₀, -(2 - r)),
     (e₁, 2 + r), (e₁, -(2 + r)), (e₁, 2 - r), (e₁, -(2 - r)),
     (e₂, r), (e₂, -r)]

  have hTorusBdryPlanes : ∀ r : ℝ,
      (∀ p ∈ torusBdryPlanes r, p.1 ≠ 0) ∧
      (∀ x ∈ plTorusBdry r, ∃ p ∈ torusBdryPlanes r, inner ℝ p.1 x = p.2) := by
    intro r
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [torusBdryPlanes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact he₀_nz | exact he₁_nz | exact he₂_nz
    · intro x hx
      have hMaxEq : ∀ (c : ℝ), max (|x 0|) (|x 1|) = c →
          ∃ p ∈ ([(e₀, c), (e₀, -c), (e₁, c), (e₁, -c)] : List (R3 × ℝ)),
            inner ℝ p.1 x = p.2 := by
        intro c hc
        rcases max_choice (|x 0|) (|x 1|) with h0 | h1
        · rw [h0] at hc
          rcases abs_choice (x 0) with ha | hb
          · exact ⟨(e₀, c), by simp, by rw [hInner_e₀]; linarith⟩
          · exact ⟨(e₀, -c), by simp, by rw [hInner_e₀]; linarith⟩
        · rw [h1] at hc
          rcases abs_choice (x 1) with ha | hb
          · exact ⟨(e₁, c), by simp, by rw [hInner_e₁]; linarith⟩
          · exact ⟨(e₁, -c), by simp, by rw [hInner_e₁]; linarith⟩
      change max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) = r at hx
      rcases max_choice (|max (|x 0|) (|x 1|) - 2|) (|x 2|) with hm | hz
      · rw [hm] at hx
        rcases abs_choice (max (|x 0|) (|x 1|) - 2) with hp | hn
        · obtain ⟨p, hp_mem, hp_eq⟩ := hMaxEq (2 + r) (by linarith)
          refine ⟨p, ?_, hp_eq⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
          rcases hp_mem with rfl | rfl | rfl | rfl <;> simp [torusBdryPlanes]
        · obtain ⟨p, hp_mem, hp_eq⟩ := hMaxEq (2 - r) (by linarith)
          refine ⟨p, ?_, hp_eq⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
          rcases hp_mem with rfl | rfl | rfl | rfl <;> simp [torusBdryPlanes]
      · rw [hz] at hx
        rcases abs_choice (x 2) with hp | hn
        · exact ⟨(e₂, r), by simp [torusBdryPlanes], by rw [hInner_e₂]; linarith⟩
        · exact ⟨(e₂, -r), by simp [torusBdryPlanes], by rw [hInner_e₂]; linarith⟩

  have hOpenModel : ∀ r : ℝ, IsOpen (plOpenSolidTorus r) :=
    fun r => isOpen_lt hCont_dist continuous_const

  have hModelTorusPart : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∃ cells : List PolyCell3, IsPolyCellPartition (plSolidTorus r) cells := by
    intro r hr
    have hClosed : IsClosed (plSolidTorus r) := isClosed_le hCont_dist continuous_const
    obtain ⟨hInt_id, hRad_id⟩ := hRadialBdry r hr (fun x => x) continuousOn_id
      (fun _ _ _ _ h => h) (by simpa only [Set.image_id'] using hOpenModel r)
    simp only [Set.image_id'] at hInt_id hRad_id
    have hReg : plSolidTorus r ⊆ closure (interior (plSolidTorus r)) := by
      rw [hInt_id]
      intro u hu
      rw [mem_closure_iff_nhds]
      intro G hG
      have hu_le : plTorusDist u ≤ r := hu
      rcases lt_or_eq_of_le hu_le with hlt | heq
      · exact ⟨u, mem_of_mem_nhds hG, hlt⟩
      · obtain ⟨u_in, hu_in, hGu⟩ := (hRad_id u heq G hG).1
        exact ⟨u_in, hGu, hu_in⟩
    obtain ⟨hNzP, hCovP⟩ := hTorusBdryPlanes r
    refine hChamberPartition (plSolidTorus r) (torusBdryPlanes r) hClosed hReg hNzP ?_
    intro y hy
    change y ∈ closure (plSolidTorus r) \ interior (plSolidTorus r) at hy
    rw [hClosed.closure_eq, hInt_id] at hy
    have hy_le : plTorusDist y ≤ r := hy.1
    have hy_ge : r ≤ plTorusDist y := not_lt.mp hy.2
    exact hCovP y (le_antisymm hy_le hy_ge)

  have hModelShellPart : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, r₁ < r₂ →
      ∃ cells : List PolyCell3, IsPolyCellPartition (plTorusShell r₁ r₂) cells := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hShellEq : plTorusShell r₁ r₂ =
        ((fun x => x) '' plSolidTorus r₂) \ ((fun x => x) '' plOpenSolidTorus r₁) := by
      ext u
      simp only [plTorusShell, plSolidTorus, plOpenSolidTorus, Set.image_id',
        Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      exact and_comm
    obtain ⟨hClosedS, hRegS, hFrontS⟩ :=
      hShellReg r₁ r₂ hr₁ hr₂ (fun x => x) (fun x => x)
        continuousOn_id (fun _ _ _ _ h => h) (by simpa only [Set.image_id'] using hOpenModel r₂)
        continuousOn_id (fun _ _ _ _ h => h) (by simpa only [Set.image_id'] using hOpenModel r₁)
        (by simp only [Set.image_id']; exact fun u (hu : plTorusDist u ≤ r₁) =>
          show plTorusDist u < r₂ from lt_of_le_of_lt hu hlt)
    rw [← hShellEq] at hClosedS hRegS hFrontS
    simp only [Set.image_id'] at hFrontS
    obtain ⟨hNz₁, hCov₁⟩ := hTorusBdryPlanes r₁
    obtain ⟨hNz₂, hCov₂⟩ := hTorusBdryPlanes r₂
    refine hChamberPartition (plTorusShell r₁ r₂)
      (torusBdryPlanes r₂ ++ torusBdryPlanes r₁) hClosedS hRegS
      (fun p hp => (List.mem_append.mp hp).elim (hNz₂ p) (hNz₁ p)) ?_
    intro y hy
    rcases hFrontS hy with hy₂ | hy₁
    · obtain ⟨p, hp, hpeq⟩ := hCov₂ y hy₂
      exact ⟨p, List.mem_append_left _ hp, hpeq⟩
    · obtain ⟨p, hp, hpeq⟩ := hCov₁ y hy₁
      exact ⟨p, List.mem_append_right _ hp, hpeq⟩

  
  have hInj_H : Function.Injective H_mid := Function.LeftInverse.injective hLeft_H
  have hInj_Ψ₁ : Set.InjOn Ψ₁ (plSolidTorus 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ₁_inv (Ψ₁ u₁) := (hPL₁.2.2.2.2.1 u₁ hu₁).symm
      _ = Ψ₁_inv (Ψ₁ u₂) := by rw [hEq]
      _ = u₂ := hPL₁.2.2.2.2.1 u₂ hu₂
  have hInj_Ψ₂ : Set.InjOn Ψ₂ (plSolidTorus 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ₂_inv (Ψ₂ u₁) := (hPL₂.2.2.2.2.1 u₁ hu₁).symm
      _ = Ψ₂_inv (Ψ₂ u₂) := by rw [hEq]
      _ = u₂ := hPL₂.2.2.2.2.1 u₂ hu₂

  have hSub_14_1 : plSolidTorus (1 / 4) ⊆ plSolidTorus 1 :=
    fun _ (hu : plTorusDist _ ≤ 1 / 4) => show plTorusDist _ ≤ 1 by linarith
  have hSub_S12_1 : plTorusShell (1 / 4) (1 / 2) ⊆ plSolidTorus 1 :=
    fun _ hu => show plTorusDist _ ≤ 1 from le_trans hu.2 (by norm_num)
  have hSub_S34_1 : plTorusShell (1 / 2) (3 / 4) ⊆ plSolidTorus 1 :=
    fun _ hu => show plTorusDist _ ≤ 1 from le_trans hu.2 (by norm_num)

  
  have hConj1 :
      IsPLHomeoOn (plSolidTorus 1) ((fun x => x) '' plSolidTorus 1) (fun x => x) (fun x => x) := by
    obtain ⟨cells₁, hPart₁, _⟩ := hPL₁.1.2
    have hPA_id : IsPiecewiseAffineMapOn (plSolidTorus 1) (fun x => x) :=
      ⟨continuousOn_id, cells₁, hPart₁, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩
    refine ⟨hPA_id, ?_, fun x hx => Set.mem_image_of_mem _ hx, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · simpa only [Set.image_id'] using hPA_id
    · rw [Set.image_id']; exact fun x hx => hx

  
  let f₁ : R3 → R3 := fun u => H_mid (Ψ₁ u)
  have hInj_f₁ : Set.InjOn f₁ (plSolidTorus 1) :=
    fun u₁ hu₁ u₂ hu₂ hEq => hInj_Ψ₁ hu₁ hu₂ (hInj_H hEq)
  have hConj3 : Set.InjOn f₁ (plTorusShell (1 / 2) (3 / 4)) :=
    hInj_f₁.mono hSub_S34_1

  
  obtain ⟨cells_S34, hPart_S34⟩ :=
    hModelShellPart (1 / 2) ⟨by norm_num, by norm_num⟩ (3 / 4) ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have hPA_Ψ₁_S34 : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) Ψ₁ :=
    hRestrictPA _ _ cells_S34 Ψ₁ hSub_S34_1 hPart_S34 hPL₁.1
  have hMaps_Ψ₁_ext :
      Set.MapsTo Ψ₁ (plTorusShell (1 / 2) (3 / 4))
        (closedCube3 R \ (Ψ₁ '' plOpenSolidTorus (1 / 2))) := by
    intro u hu
    refine ⟨fun i => le_of_lt (hSubCube₁ (Set.mem_image_of_mem Ψ₁ (hSub_S34_1 hu)) i), ?_⟩
    rintro ⟨w, hw, hEq⟩
    have hw_lt : plTorusDist w < 1 / 2 := hw
    have hw1 : w ∈ plSolidTorus 1 := show plTorusDist w ≤ 1 by linarith
    have hwu : w = u := hInj_Ψ₁ hw1 (hSub_S34_1 hu) hEq
    have hu_ge : 1 / 2 ≤ plTorusDist u := hu.1
    rw [hwu] at hw_lt
    linarith
  have hConj2 : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) f₁ :=
    hPAComp _ _ Ψ₁ H_mid hPA_Ψ₁_S34 (hInj_Ψ₁.mono hSub_S34_1) hMaps_Ψ₁_ext hPA_ext

  
  have hCont_f₁ : ContinuousOn f₁ (plSolidTorus 1) := hCont_H.comp_continuousOn hPL₁.1.1
  have hf₁_img : ∀ S : Set R3, f₁ '' S = H_mid '' (Ψ₁ '' S) :=
    fun S => (Set.image_image H_mid Ψ₁ S).symm
  have hOpen_Oin : IsOpen (f₁ '' plOpenSolidTorus (1 / 2)) := by
    have hEqPre : f₁ '' plOpenSolidTorus (1 / 2) =
        H_mid_inv ⁻¹' (Ψ₁ '' plOpenSolidTorus (1 / 2)) := by
      rw [hf₁_img]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Set.mem_preimage, hLeft_H x]
        exact hx
      · intro hy
        exact ⟨H_mid_inv y, hy, hRight_H y⟩
    rw [hEqPre]
    exact (hOpen₁ (1 / 2) ⟨by norm_num, by norm_num⟩).preimage hCont_Hinv
  have hOpen_Osub : IsOpen (Ψ₂ '' plOpenSolidTorus (1 / 4)) :=
    hOpen₂ (1 / 4) ⟨by norm_num, by norm_num⟩

  obtain ⟨hInt_f₁_raw, hRad_f₁⟩ :=
    hRadialBdry (1 / 2) ⟨by norm_num, by norm_num⟩ f₁ hCont_f₁ hInj_f₁ hOpen_Oin
  have hConj4 :
      interior (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) =
        H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2)) := by
    simpa only [hf₁_img] using hInt_f₁_raw

  obtain ⟨hConj5, _⟩ :=
    hRadialBdry (1 / 4) ⟨by norm_num, by norm_num⟩ Ψ₂ hPL₂.1.1 hInj_Ψ₂ hOpen_Osub

  
  have hConj6 : ∃ cells_W : List PolyCell3,
      IsPolyCellPartition
        ((H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4))) cells_W := by
    let C_out : Set R3 := f₁ '' plTorusShell (1 / 2) (3 / 4)
    let N_in : Set R3 := Ψ₂ '' plSolidTorus (1 / 4)
    obtain ⟨cells_Cout, hPart_Cout⟩ := hPAImagePart _ f₁ hConj2 hConj3
    obtain ⟨hNz_Cout, hCov_Cout⟩ := hPlanesOfCells C_out cells_Cout hPart_Cout
    obtain ⟨cells_T14, hPart_T14⟩ := hModelTorusPart (1 / 4) ⟨by norm_num, by norm_num⟩
    have hPA_Ψ₂_T14 : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) Ψ₂ :=
      hRestrictPA _ _ cells_T14 Ψ₂ hSub_14_1 hPart_T14 hPL₂.1
    obtain ⟨cells_Nin, hPart_Nin⟩ := hPAImagePart _ Ψ₂ hPA_Ψ₂_T14 (hInj_Ψ₂.mono hSub_14_1)
    obtain ⟨hNz_Nin, hCov_Nin⟩ := hPlanesOfCells N_in cells_Nin hPart_Nin
    have hNest_f₁ : Ψ₂ '' plSolidTorus (1 / 4) ⊆ f₁ '' plOpenSolidTorus (1 / 2) := by
      rwa [hf₁_img]
    obtain ⟨hClosed_W, hReg_W, hFront_W⟩ :=
      hShellReg (1 / 4) (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        f₁ Ψ₂ hCont_f₁ hInj_f₁ hOpen_Oin hPL₂.1.1 hInj_Ψ₂ hOpen_Osub hNest_f₁
    rw [hf₁_img (plSolidTorus (1 / 2))] at hClosed_W hReg_W hFront_W
    refine hChamberPartition _ (planesOfCells cells_Cout ++ planesOfCells cells_Nin)
      hClosed_W hReg_W
      (fun p hp => (List.mem_append.mp hp).elim (hNz_Cout p) (hNz_Nin p)) ?_
    intro y hy
    rcases hFront_W hy with ⟨u, hu_bdry, rfl⟩ | ⟨v, hv_bdry, rfl⟩
    · have hu_S34 : u ∈ plTorusShell (1 / 2) (3 / 4) := by
        have hEq : plTorusDist u = 1 / 2 := hu_bdry
        exact ⟨le_of_eq hEq.symm, by linarith⟩
      have hy_Cout : f₁ u ∈ C_out \ interior C_out := by
        refine ⟨Set.mem_image_of_mem f₁ hu_S34, ?_⟩
        intro hy_int
        obtain ⟨u_in, hu_in, hfu_in⟩ :=
          (hRad_f₁ u hu_bdry (interior C_out) (isOpen_interior.mem_nhds hy_int)).1
        rcases interior_subset hfu_in with ⟨w, hw_S34, hw_eq⟩
        have hu_in1 : u_in ∈ plSolidTorus 1 := show plTorusDist u_in ≤ 1 by
          have hlt : plTorusDist u_in < 1 / 2 := hu_in
          linarith
        have hwu : w = u_in := hInj_f₁ (hSub_S34_1 hw_S34) hu_in1 hw_eq
        have hw_ge : 1 / 2 ≤ plTorusDist w := hw_S34.1
        have hu_lt : plTorusDist u_in < 1 / 2 := hu_in
        rw [hwu] at hw_ge
        linarith
      obtain ⟨p, hp, hpeq⟩ := hCov_Cout (f₁ u) hy_Cout
      exact ⟨p, List.mem_append_left _ hp, hpeq⟩
    · have hv_eq : plTorusDist v = 1 / 4 := hv_bdry
      have hv_T14 : v ∈ plSolidTorus (1 / 4) := le_of_eq hv_eq
      have hy_Nin : Ψ₂ v ∈ N_in \ interior N_in := by
        refine ⟨Set.mem_image_of_mem Ψ₂ hv_T14, ?_⟩
        dsimp only [N_in]
        rw [hConj5]
        rintro ⟨w, hw, hw_eq⟩
        have hw_lt : plTorusDist w < 1 / 4 := hw
        have hw1 : w ∈ plSolidTorus 1 := show plTorusDist w ≤ 1 by linarith
        have hwv : w = v := hInj_Ψ₂ hw1 (hSub_14_1 hv_T14) hw_eq
        rw [hwv, hv_eq] at hw_lt
        linarith
      obtain ⟨p, hp, hpeq⟩ := hCov_Nin (Ψ₂ v) hy_Nin
      exact ⟨p, List.mem_append_right _ hp, hpeq⟩

  
  have hConj7 : ∀ G : R3 → R3,
      IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (1 / 2)) G →
      IsPiecewiseAffineMapOn (Ψ₁ '' plTorusShell (1 / 4) (1 / 2)) (fun x => G (Ψ₁_inv x)) := by
    obtain ⟨cells_S12, hPart_S12⟩ :=
      hModelShellPart (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
        (by norm_num)
    have hPA_Ψ₁_S12 : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (1 / 2)) Ψ₁ :=
      hRestrictPA _ _ cells_S12 Ψ₁ hSub_S12_1 hPart_S12 hPL₁.1
    let X_shell : Set R3 := Ψ₁ '' plTorusShell (1 / 4) (1 / 2)
    obtain ⟨cells_Xshell, hPart_Xshell⟩ :=
      hPAImagePart _ Ψ₁ hPA_Ψ₁_S12 (hInj_Ψ₁.mono hSub_S12_1)
    have hPA_inv : IsPiecewiseAffineMapOn X_shell Ψ₁_inv :=
      hRestrictPA X_shell (Ψ₁ '' plSolidTorus 1) cells_Xshell Ψ₁_inv
        (Set.image_mono hSub_S12_1) hPart_Xshell hPL₁.2.1
    have hInj_inv : Set.InjOn Ψ₁_inv X_shell := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hx₁' : x₁ ∈ Ψ₁ '' plSolidTorus 1 := Set.image_mono hSub_S12_1 hx₁
      have hx₂' : x₂ ∈ Ψ₁ '' plSolidTorus 1 := Set.image_mono hSub_S12_1 hx₂
      calc x₁ = Ψ₁ (Ψ₁_inv x₁) := (hPL₁.2.2.2.2.2 x₁ hx₁').symm
        _ = Ψ₁ (Ψ₁_inv x₂) := by rw [hEq]
        _ = x₂ := hPL₁.2.2.2.2.2 x₂ hx₂'
    have hMaps_inv : Set.MapsTo Ψ₁_inv X_shell (plTorusShell (1 / 4) (1 / 2)) := by
      rintro _ ⟨u, hu, rfl⟩
      rwa [hPL₁.2.2.2.2.1 u (hSub_S12_1 hu)]
    intro G hPA_G
    exact hPAComp X_shell (plTorusShell (1 / 4) (1 / 2)) Ψ₁_inv G
      hPA_inv hInj_inv hMaps_inv hPA_G

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7⟩


theorem model_shell_three_piece_charts : plTorusShell (1 / 4) (1 / 2) = shellPieceAnn ∪ shellPieceTube ∧
    shellPieceTube = shellPieceDisk ∪ shellPieceBall ∧
    Disjoint (interior shellPieceAnn) (interior shellPieceTube) ∧
    Disjoint (interior shellPieceDisk) (interior shellPieceBall) ∧
    Disjoint (interior (plTorusShell (1 / 2) (3 / 4))) (interior (plSolidTorus (1 / 4))) ∧
    Disjoint (interior (plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)))
      (interior shellPieceAnn) ∧
    Disjoint
      (interior ((plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)) ∪ shellPieceAnn))
      (interior shellPieceDisk) ∧
    plSolidTorus (3 / 4) \ interior shellPieceBall =
      ((plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)) ∪ shellPieceAnn) ∪ shellPieceDisk ∧
    shellPieceBall \ interior shellPieceBall =
      ((shellPieceBall ∩ plTorusBdry (1 / 2)) ∪ (shellPieceBall ∩ plTorusBdry (1 / 4))) ∪
      ((shellPieceAnn ∩ shellPieceBall) ∪ (shellPieceDisk ∩ shellPieceBall)) ∧
    ∃ Ψ_ball Ψ_ball_inv : R3 → R3,
      IsPLHomeoOn (closedCube3 1) shellPieceBall Ψ_ball Ψ_ball_inv ∧
      Ψ_ball '' plCubeBdry 1 = shellPieceBall \ interior shellPieceBall ∧
      (∀ B_ext : R3 → R3,
        IsPiecewiseAffineMapOn (plSolidTorus (3 / 4) \ interior shellPieceBall) B_ext →
        IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) (fun x => B_ext (Ψ_ball x))) ∧
      (∀ G_cube : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) G_cube →
        IsPiecewiseAffineMapOn shellPieceBall (fun u => G_cube (Ψ_ball_inv u))) :=
by
  classical
  let openShellPieceBall : Set R3 :=
    {u : R3 | 1 / 4 < plTorusDist u ∧ plTorusDist u < 1 / 2 ∧
      (u 0 < 0 ∨ 1 / 4 < |u 1|) ∧
      (1 / 8 < |max (|u 0|) (|u 1|) - 2| ∨ u 2 < 0)}
  let midBox3 : Set R3 :=
    {y : R3 | |y 0| ≤ 9 / 8 ∧ |y 1| ≤ 9 / 16 ∧ |y 2| ≤ 9 / 16}

  
  
  
  have hPart1 :
      plTorusShell (1 / 4) (1 / 2) = shellPieceAnn ∪ shellPieceTube ∧
      shellPieceTube = shellPieceDisk ∪ shellPieceBall ∧
      Disjoint (interior shellPieceAnn) (interior shellPieceTube) ∧
      Disjoint (interior shellPieceDisk) (interior shellPieceBall) ∧
      Disjoint (interior (plTorusShell (1 / 2) (3 / 4))) (interior (plSolidTorus (1 / 4))) ∧
      Disjoint (interior (plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)))
        (interior shellPieceAnn) ∧
      Disjoint
        (interior ((plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)) ∪ shellPieceAnn))
        (interior shellPieceDisk) ∧
      plSolidTorus (3 / 4) \ interior shellPieceBall =
        ((plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)) ∪ shellPieceAnn) ∪ shellPieceDisk ∧
      shellPieceBall \ interior shellPieceBall =
        ((shellPieceBall ∩ plTorusBdry (1 / 2)) ∪ (shellPieceBall ∩ plTorusBdry (1 / 4))) ∪
        ((shellPieceAnn ∩ shellPieceBall) ∪ (shellPieceDisk ∩ shellPieceBall)) ∧
      interior shellPieceBall = openShellPieceBall := by
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_rad : Continuous (fun x : R3 => |max (|x 0|) (|x 1|) - 2|) :=
      (((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact hCont_rad.max (hCont_coord 2).abs
    have hContMkR3 : ∀ {f₀ f₁ f₂ : ℝ → ℝ},
        Continuous f₀ → Continuous f₁ → Continuous f₂ →
        Continuous (fun t : ℝ => BraidClosure.mkR3 (f₀ t) (f₁ t) (f₂ t)) := by
      intro f₀ f₁ f₂ hc₀ hc₁ hc₂
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hc₀
      · exact hc₁
      · exact hc₂
    have hCurvePerturb : ∀ {S : Set R3} {x : R3}, x ∈ interior S → ∀ γ : ℝ → R3,
        Continuous γ → γ 0 = x → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8), γ δ ∈ S ∧ γ (-δ) ∈ S := by
      intro S x hx γ hCont h0
      have hNhds : γ ⁻¹' (interior S) ∈ nhds (0 : ℝ) :=
        hCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (h0.symm ▸ hx))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 16)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_lt : δ < 1 / 8 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hδ_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, ?_, ?_⟩
      · refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact hδ_eps
      · refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
        exact hδ_eps
    have hShellStrict : ∀ {S : Set R3}, S ⊆ plTorusShell (1 / 4) (1 / 2) →
        ∀ u ∈ interior S, 1 / 4 < plTorusDist u ∧ plTorusDist u < 1 / 2 := by
      intro S hSub u hu_int
      have hu_sh : u ∈ plTorusShell (1 / 4) (1 / 2) := hSub (interior_subset hu_int)
      let M : ℝ := max (|u 0|) (|u 1|)
      have hM_rad : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu_sh.2
      have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1]
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let γ : ℝ → R3 := fun t =>
        let c := (2 + (1 + t) * (M - 2)) / M
        BraidClosure.mkR3 (c * u 0) (c * u 1) ((1 + t) * u 2)
      have hγ_cont : Continuous γ :=
        hContMkR3
          ((((continuous_const.add ((continuous_const.add continuous_id).mul continuous_const)).div_const M).mul continuous_const))
          ((((continuous_const.add ((continuous_const.add continuous_id).mul continuous_const)).div_const M).mul continuous_const))
          ((continuous_const.add continuous_id).mul continuous_const)
      have hγ_0 : γ 0 = u := by
        have hc0 : (2 + (1 + (0 : ℝ)) * (M - 2)) / M = 1 := by
          rw [show 2 + (1 + (0 : ℝ)) * (M - 2) = M by ring, div_self hM_ne]
        ext i
        fin_cases i
        · change ((2 + (1 + (0 : ℝ)) * (M - 2)) / M) * u 0 = u 0; rw [hc0, one_mul]
        · change ((2 + (1 + (0 : ℝ)) * (M - 2)) / M) * u 1 = u 1; rw [hc0, one_mul]
        · change (1 + (0 : ℝ)) * u 2 = u 2; ring
      have hγ_dist : ∀ t : ℝ, |t| < 1 / 8 → plTorusDist (γ t) = (1 + t) * plTorusDist u := by
        intro t ht
        rcases abs_lt.mp ht with ⟨ht_lo, ht_hi⟩
        have h1t_pos : 0 < 1 + t := by linarith
        have h1t_nn : 0 ≤ 1 + t := le_of_lt h1t_pos
        have hnum_pos : 0 < 2 + (1 + t) * (M - 2) := by
          have hM2_lo : -(1 / 2 : ℝ) ≤ M - 2 := (abs_le.mp hM_rad).1
          nlinarith
        have hc_pos : 0 < (2 + (1 + t) * (M - 2)) / M := div_pos hnum_pos hM_pos
        have hc_nn : 0 ≤ (2 + (1 + t) * (M - 2)) / M := le_of_lt hc_pos
        let c := (2 + (1 + t) * (M - 2)) / M
        have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + (1 + t) * (M - 2) := by
          rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nn]
          exact div_mul_cancel₀ _ hM_ne
        dsimp only [plTorusDist]
        change max (|max (|c * u 0|) (|c * u 1|) - 2|) (|(1 + t) * u 2|) = (1 + t) * plTorusDist u
        rw [hmax_c, show 2 + (1 + t) * (M - 2) - 2 = (1 + t) * (M - 2) by ring,
          abs_mul, abs_mul, abs_of_pos h1t_pos, ← mul_max_of_nonneg _ _ h1t_nn]
        rfl
      obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hγ_pos, hγ_neg⟩ := hCurvePerturb hu_int γ hγ_cont hγ_0
      have hd_pos : 1 / 4 ≤ plTorusDist (γ (-δ)) := (hSub hγ_neg).1
      have hd_hi : plTorusDist (γ δ) ≤ 1 / 2 := (hSub hγ_pos).2
      rw [hγ_dist (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_lt)] at hd_pos
      rw [hγ_dist δ (by rw [abs_of_pos hδ_pos]; exact hδ_lt)] at hd_hi
      have hu_d_lo : 1 / 4 ≤ plTorusDist u := hu_sh.1
      exact ⟨by nlinarith, by nlinarith⟩
    have hIntAnn : ∀ u ∈ interior shellPieceAnn,
        1 / 4 < plTorusDist u ∧ plTorusDist u < 1 / 2 ∧ 0 < u 0 ∧ |u 1| < 1 / 4 := by
      intro u hu_int
      have hu_ann : u ∈ shellPieceAnn := interior_subset hu_int
      obtain ⟨hd_lo, hd_hi⟩ := hShellStrict (fun _ hx => hx.1) u hu_int
      let γ₁ : ℝ → R3 := fun t => BraidClosure.mkR3 (u 0) (u 1 + t) (u 2)
      have hγ₁_cont : Continuous γ₁ :=
        hContMkR3 continuous_const (continuous_const.add continuous_id) continuous_const
      have hγ₁_0 : γ₁ 0 = u := by
        ext i; fin_cases i <;> simp [γ₁, BraidClosure.mkR3]
      obtain ⟨δ, ⟨hδ_pos, _⟩, hpos, hneg⟩ := hCurvePerturb hu_int γ₁ hγ₁_cont hγ₁_0
      have h1_pos : |u 1 + δ| ≤ 1 / 4 := hpos.2.2
      have h1_neg : |u 1 + (-δ)| ≤ 1 / 4 := hneg.2.2
      have hu1_lt : |u 1| < 1 / 4 :=
        abs_lt.mpr ⟨by linarith [(abs_le.mp h1_neg).1], by linarith [(abs_le.mp h1_pos).2]⟩
      have hM_rad : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu_ann.1.2
      have hM_lo : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hM_rad).1]
      have hu0_abs : 3 / 2 ≤ |u 0| := by
        rcases le_max_iff.mp hM_lo with h0 | h1
        · exact h0
        · linarith [abs_lt.mp hu1_lt]
      have hu0_pos : 0 < u 0 := by
        rw [abs_of_nonneg hu_ann.2.1] at hu0_abs
        linarith
      exact ⟨hd_lo, hd_hi, hu0_pos, hu1_lt⟩
    have hIntTubeSub : ∀ {S : Set R3}, S ⊆ shellPieceTube →
        ∀ u ∈ interior S, u 0 < 0 ∨ 1 / 4 < |u 1| := by
      intro S hSub u hu_int
      by_contra hnot
      push_neg at hnot
      rcases hnot with ⟨hu0_nn, hu1_le⟩
      have hu_tube : u ∈ shellPieceTube := hSub (interior_subset hu_int)
      have hM_rad : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu_tube.1.2
      have hM_lo : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hM_rad).1]
      have hu0_abs : 3 / 2 ≤ |u 0| := by
        rcases le_max_iff.mp hM_lo with h0 | h1
        · exact h0
        · linarith
      have hu0_pos : 0 < u 0 := by
        rw [abs_of_nonneg hu0_nn] at hu0_abs
        linarith
      have hu1_ge : 1 / 4 ≤ |u 1| := by
        rcases hu_tube.2 with h0 | h1
        · linarith
        · exact h1
      have hu1_eq : |u 1| = 1 / 4 := le_antisymm hu1_le hu1_ge
      let γ₁ : ℝ → R3 := fun t => BraidClosure.mkR3 (u 0) (u 1 + t) (u 2)
      have hγ₁_cont : Continuous γ₁ :=
        hContMkR3 continuous_const (continuous_const.add continuous_id) continuous_const
      have hγ₁_0 : γ₁ 0 = u := by
        ext i; fin_cases i <;> simp [γ₁, BraidClosure.mkR3]
      obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hpos, hneg⟩ := hCurvePerturb hu_int γ₁ hγ₁_cont hγ₁_0
      rcases le_or_gt 0 (u 1) with hu1_nn | hu1_neg
      · have hu1_val : u 1 = 1 / 4 := by rw [abs_of_nonneg hu1_nn] at hu1_eq; exact hu1_eq
        have h_t := (hSub hneg).2
        change u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1 + (-δ)| at h_t
        rw [hu1_val, abs_of_pos (by linarith)] at h_t
        rcases h_t with h0 | h1 <;> linarith
      · have hu1_val : u 1 = -(1 / 4) := by rw [abs_of_neg hu1_neg] at hu1_eq; linarith
        have h_t := (hSub hpos).2
        change u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1 + δ| at h_t
        rw [hu1_val, abs_of_neg (by linarith)] at h_t
        rcases h_t with h0 | h1 <;> linarith
    have hRadPerturbM : ∀ {S : Set R3} {u : R3}, u ∈ interior S → plTorusDist u ≤ 1 / 2 →
        ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 8),
          ∃ u_pos u_neg : R3, u_pos ∈ S ∧ u_neg ∈ S ∧
            max (|u_pos 0|) (|u_pos 1|) = max (|u 0|) (|u 1|) + δ ∧ u_pos 2 = u 2 ∧
            max (|u_neg 0|) (|u_neg 1|) = max (|u 0|) (|u 1|) - δ ∧ u_neg 2 = u 2 := by
      intro S u hu_int hd_le
      let M : ℝ := max (|u 0|) (|u 1|)
      have hM_rad : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd_le
      have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1]
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let γ : ℝ → R3 := fun t =>
        BraidClosure.mkR3 (((M + t) / M) * u 0) (((M + t) / M) * u 1) (u 2)
      have hγ_cont : Continuous γ :=
        hContMkR3
          ((((continuous_const.add continuous_id).div_const M).mul continuous_const))
          ((((continuous_const.add continuous_id).div_const M).mul continuous_const))
          continuous_const
      have hγ_0 : γ 0 = u := by
        have hc0 : (M + (0 : ℝ)) / M = 1 := by rw [add_zero, div_self hM_ne]
        ext i
        fin_cases i
        · change ((M + (0 : ℝ)) / M) * u 0 = u 0; rw [hc0, one_mul]
        · change ((M + (0 : ℝ)) / M) * u 1 = u 1; rw [hc0, one_mul]
        · rfl
      have hγ_M : ∀ t : ℝ, |t| < 1 / 8 → max (|(γ t) 0|) (|(γ t) 1|) = M + t := by
        intro t ht
        have hMt_pos : 0 < M + t := by linarith [(abs_lt.mp ht).1]
        have hc_pos : 0 < (M + t) / M := div_pos hMt_pos hM_pos
        change max (|((M + t) / M) * u 0|) (|((M + t) / M) * u 1|) = M + t
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
        exact div_mul_cancel₀ _ hM_ne
      obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hpos, hneg⟩ := hCurvePerturb hu_int γ hγ_cont hγ_0
      refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, γ δ, γ (-δ), hpos, hneg,
        hγ_M δ (by rw [abs_of_pos hδ_pos]; exact hδ_lt), rfl, ?_, rfl⟩
      simpa [sub_eq_add_neg] using hγ_M (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_lt)
    have hIntDisk : ∀ u ∈ interior shellPieceDisk,
        1 / 4 < plTorusDist u ∧ plTorusDist u < 1 / 2 ∧
        (u 0 < 0 ∨ 1 / 4 < |u 1|) ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8 ∧ 0 < u 2 := by
      intro u hu_int
      have hu_disk : u ∈ shellPieceDisk := interior_subset hu_int
      obtain ⟨hd_lo, hd_hi⟩ := hShellStrict (fun _ hx => hx.1.1) u hu_int
      have htube := hIntTubeSub (fun _ hx => hx.1) u hu_int
      have hu2_abs : 1 / 4 < |u 2| := by
        rcases lt_max_iff.mp hd_lo with h1 | h2
        · linarith [hu_disk.2.1]
        · exact h2
      have hu2_pos : 0 < u 2 := by
        rw [abs_of_nonneg hu_disk.2.2] at hu2_abs
        linarith
      obtain ⟨δ, ⟨hδ_pos, _⟩, u_pos, u_neg, hpos, hneg, hM_pos, _, hM_neg, _⟩ :=
        hRadPerturbM hu_int hu_disk.1.1.2
      have h1 := (abs_le.mp hpos.2.1).2
      have h2 := (abs_le.mp hneg.2.1).1
      rw [hM_pos] at h1
      rw [hM_neg] at h2
      exact ⟨hd_lo, hd_hi, htube, abs_lt.mpr ⟨by linarith, by linarith⟩, hu2_pos⟩
    have hIntBallEq : interior shellPieceBall = openShellPieceBall := by
      apply Set.Subset.antisymm
      · intro u hu_int
        have hu_ball : u ∈ shellPieceBall := interior_subset hu_int
        obtain ⟨hd_lo, hd_hi⟩ := hShellStrict (fun _ hx => hx.1.1) u hu_int
        have htube := hIntTubeSub (fun _ hx => hx.1) u hu_int
        refine ⟨hd_lo, hd_hi, htube, ?_⟩
        by_contra hnot
        push_neg at hnot
        rcases hnot with ⟨hM_le, hu2_nn⟩
        have hu2_abs : 1 / 4 < |u 2| := by
          rcases lt_max_iff.mp hd_lo with h1 | h2
          · linarith
          · exact h2
        have hu2_pos : 0 < u 2 := by
          rw [abs_of_nonneg hu2_nn] at hu2_abs
          linarith
        have hM_ge : 1 / 8 ≤ |max (|u 0|) (|u 1|) - 2| := by
          rcases hu_ball.2 with h1 | h2
          · exact h1
          · linarith
        have hM_eq : |max (|u 0|) (|u 1|) - 2| = 1 / 8 := le_antisymm hM_le hM_ge
        obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, u_pos, u_neg, hpos, hneg, hMp, hu2p, hMn, hu2n⟩ :=
          hRadPerturbM hu_int hu_ball.1.1.2
        rcases le_or_gt 0 (max (|u 0|) (|u 1|) - 2) with h_sgn | h_sgn
        · have hval : max (|u 0|) (|u 1|) - 2 = 1 / 8 := by
            rw [abs_of_nonneg h_sgn] at hM_eq; exact hM_eq
          rcases hneg.2 with h1 | h2
          · rw [hMn, show max (|u 0|) (|u 1|) - δ - 2 = 1 / 8 - δ by linarith,
              abs_of_pos (by linarith)] at h1
            linarith
          · linarith [hu2n]
        · have hval : max (|u 0|) (|u 1|) - 2 = -(1 / 8) := by
            rw [abs_of_neg h_sgn] at hM_eq; linarith
          rcases hpos.2 with h1 | h2
          · rw [hMp, show max (|u 0|) (|u 1|) + δ - 2 = -(1 / 8) + δ by linarith,
              abs_of_neg (by linarith)] at h1
            linarith
          · linarith [hu2p]
      · refine interior_maximal ?_ ?_
        · intro u hu
          rcases hu with ⟨hd1, hd2, ht, hb⟩
          refine ⟨⟨⟨le_of_lt hd1, le_of_lt hd2⟩, ?_⟩, ?_⟩
          · rcases ht with h0 | h1
            · exact Or.inl (le_of_lt h0)
            · exact Or.inr (le_of_lt h1)
          · rcases hb with h1 | h2
            · exact Or.inl (le_of_lt h1)
            · exact Or.inr (le_of_lt h2)
        · exact (isOpen_lt continuous_const hCont_dist).inter
            ((isOpen_lt hCont_dist continuous_const).inter
              (((isOpen_lt (hCont_coord 0) continuous_const).union
                (isOpen_lt continuous_const (hCont_coord 1).abs)).inter
                ((isOpen_lt continuous_const hCont_rad).union
                  (isOpen_lt (hCont_coord 2) continuous_const))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hIntBallEq⟩
    · ext u
      constructor
      · intro hu
        rcases le_total 0 (u 0) with h0 | h0
        · rcases le_total (|u 1|) (1 / 4) with h1 | h1
          · exact Or.inl ⟨hu, h0, h1⟩
          · exact Or.inr ⟨hu, Or.inr h1⟩
        · exact Or.inr ⟨hu, Or.inl h0⟩
      · rintro (h | h) <;> exact h.1
    · ext u
      constructor
      · intro hu
        rcases le_total (|max (|u 0|) (|u 1|) - 2|) (1 / 8) with h1 | h1
        · rcases le_total 0 (u 2) with h2 | h2
          · exact Or.inl ⟨hu, h1, h2⟩
          · exact Or.inr ⟨hu, Or.inr h2⟩
        · exact Or.inr ⟨hu, Or.inl h1⟩
      · rintro (h | h) <;> exact h.1
    · refine Disjoint.mono_right interior_subset (Set.disjoint_left.mpr ?_)
      intro u hu_ann hu_tube
      obtain ⟨_, _, hu0, hu1⟩ := hIntAnn u hu_ann
      rcases hu_tube.2 with h0 | h1 <;> linarith
    · refine Disjoint.mono_right interior_subset (Set.disjoint_left.mpr ?_)
      intro u hu_disk hu_ball
      obtain ⟨_, _, _, hM, hu2⟩ := hIntDisk u hu_disk
      rcases hu_ball.2 with h1 | h2 <;> linarith
    · refine (Set.disjoint_left.mpr ?_).mono interior_subset interior_subset
      intro u h34 h14
      have h1 : 1 / 2 ≤ plTorusDist u := h34.1
      have h2 : plTorusDist u ≤ 1 / 4 := h14
      linarith
    · refine Disjoint.mono_left interior_subset (Set.disjoint_left.mpr ?_)
      intro u hu_ext hu_ann
      obtain ⟨hd1, hd2, _, _⟩ := hIntAnn u hu_ann
      rcases hu_ext with h34 | h14
      · have h1 : 1 / 2 ≤ plTorusDist u := h34.1; linarith
      · have h2 : plTorusDist u ≤ 1 / 4 := h14; linarith
    · refine Disjoint.mono_left interior_subset (Set.disjoint_left.mpr ?_)
      intro u hu_ext hu_disk
      obtain ⟨hd1, hd2, htube, _, _⟩ := hIntDisk u hu_disk
      rcases hu_ext with (h34 | h14) | hA
      · have h1 : 1 / 2 ≤ plTorusDist u := h34.1; linarith
      · have h2 : plTorusDist u ≤ 1 / 4 := h14; linarith
      · rcases htube with h0 | h1
        · linarith [hA.2.1]
        · linarith [hA.2.2]
    · rw [hIntBallEq]
      ext u
      constructor
      · rintro ⟨hd34, hnot⟩
        have hd_hi : plTorusDist u ≤ 3 / 4 := hd34
        by_cases hge12 : 1 / 2 ≤ plTorusDist u
        · exact Or.inl (Or.inl (Or.inl ⟨hge12, hd_hi⟩))
        · by_cases hle14 : plTorusDist u ≤ 1 / 4
          · exact Or.inl (Or.inl (Or.inr hle14))
          · push_neg at hge12 hle14
            have hsh : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨le_of_lt hle14, le_of_lt hge12⟩
            by_cases hann : 0 ≤ u 0 ∧ |u 1| ≤ 1 / 4
            · exact Or.inl (Or.inr ⟨hsh, hann.1, hann.2⟩)
            · have htube_strict : u 0 < 0 ∨ 1 / 4 < |u 1| := by
                by_contra hn; push_neg at hn; exact hann hn
              have htube : u ∈ shellPieceTube := by
                refine ⟨hsh, ?_⟩
                rcases htube_strict with h0 | h1
                · exact Or.inl (le_of_lt h0)
                · exact Or.inr (le_of_lt h1)
              have hdisk_cond : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 8 ∧ 0 ≤ u 2 := by
                by_contra hn
                have hb : 1 / 8 < |max (|u 0|) (|u 1|) - 2| ∨ u 2 < 0 := by
                  by_contra hn2; push_neg at hn2; exact hn hn2
                exact hnot ⟨hle14, hge12, htube_strict, hb⟩
              exact Or.inr ⟨htube, hdisk_cond.1, hdisk_cond.2⟩
      · rintro (((h34 | h14) | hA) | hD)
        · refine ⟨h34.2, fun h => ?_⟩
          have h1 : 1 / 2 ≤ plTorusDist u := h34.1; linarith [h.2.1]
        · refine ⟨le_trans (show plTorusDist u ≤ 1 / 4 from h14) (by norm_num), fun h => ?_⟩
          have h1 : plTorusDist u ≤ 1 / 4 := h14; linarith [h.1]
        · refine ⟨le_trans (show plTorusDist u ≤ 1 / 2 from hA.1.2) (by norm_num), fun h => ?_⟩
          rcases h.2.2.1 with h0 | h1
          · linarith [hA.2.1]
          · linarith [hA.2.2]
        · refine ⟨le_trans (show plTorusDist u ≤ 1 / 2 from hD.1.1.2) (by norm_num), fun h => ?_⟩
          rcases h.2.2.2 with h1 | h2
          · linarith [hD.2.1]
          · linarith [hD.2.2]
    · rw [hIntBallEq]
      ext u
      constructor
      · rintro ⟨hu_ball, hnot⟩
        rcases eq_or_lt_of_le hu_ball.1.1.2 with hd12 | hd_lt12
        · exact Or.inl (Or.inl ⟨hu_ball, hd12⟩)
        · rcases eq_or_lt_of_le hu_ball.1.1.1 with hd14 | hd_gt14
          · exact Or.inl (Or.inr ⟨hu_ball, hd14.symm⟩)
          · by_cases hann : 0 ≤ u 0 ∧ |u 1| ≤ 1 / 4
            · exact Or.inr (Or.inl ⟨⟨hu_ball.1.1, hann.1, hann.2⟩, hu_ball⟩)
            · have htube_strict : u 0 < 0 ∨ 1 / 4 < |u 1| := by
                by_contra hn; push_neg at hn; exact hann hn
              have hdisk_cond : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 8 ∧ 0 ≤ u 2 := by
                by_contra hn
                have hb : 1 / 8 < |max (|u 0|) (|u 1|) - 2| ∨ u 2 < 0 := by
                  by_contra hn2; push_neg at hn2; exact hn hn2
                exact hnot ⟨hd_gt14, hd_lt12, htube_strict, hb⟩
              exact Or.inr (Or.inr ⟨⟨hu_ball.1, hdisk_cond.1, hdisk_cond.2⟩, hu_ball⟩)
      · rintro ((⟨hb, h12⟩ | ⟨hb, h14⟩) | (⟨hA, hb⟩ | ⟨hD, hb⟩))
        · refine ⟨hb, fun h => ?_⟩
          have hd : plTorusDist u = 1 / 2 := h12; linarith [h.2.1]
        · refine ⟨hb, fun h => ?_⟩
          have hd : plTorusDist u = 1 / 4 := h14; linarith [h.1]
        · refine ⟨hb, fun h => ?_⟩
          rcases h.2.2.1 with h0 | h1
          · linarith [hA.2.1]
          · linarith [hA.2.2]
        · refine ⟨hb, fun h => ?_⟩
          rcases h.2.2.2 with h1 | h2
          · linarith [hD.2.1]
          · linarith [hD.2.2]

  
  
  
  have hPart2 :
      (∀ (X Y : Set R3) (F G : R3 → R3),
        IsPiecewiseAffineMapOn X F →
        Set.InjOn F X →
        Set.MapsTo F X Y →
        IsPiecewiseAffineMapOn Y G →
        IsPiecewiseAffineMapOn X (fun x => G (F x))) ∧
      (∀ (A B : Set R3) (cells_A : List PolyCell3) (F : R3 → R3),
        A ⊆ B →
        IsPolyCellPartition A cells_A →
        IsPiecewiseAffineMapOn B F →
        IsPiecewiseAffineMapOn A F) ∧
      (∀ (X Y : Set R3) (F F_inv : R3 → R3),
        IsCompact X →
        IsPiecewiseAffineMapOn X F →
        Set.MapsTo F X Y →
        Set.MapsTo F_inv Y X →
        (∀ x ∈ X, F_inv (F x) = x) →
        (∀ y ∈ Y, F (F_inv y) = y) →
        IsPLHomeoOn X Y F F_inv) ∧
      (IsCompact (closedCube3 1) ∧
        ∃ cells_c1 cells_col : List PolyCell3,
          IsPolyCellPartition (closedCube3 1) cells_c1 ∧
          IsPolyCellPartition (closedCube3 (9 / 8) \ openCube3 1) cells_col) := by
    have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
        inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
      intro a b c x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x.ofLp 0 * a + x.ofLp 1 * b + x.ofLp 2 * c = a * x 0 + b * x 1 + c * x 2
      ring
    have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons p tl ih =>
        have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hPolyConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hPolyAppend : ∀ H₁ H₂ : PolyCell3,
        polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
      intro H₁ H₂
      ext x
      simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
        fun ⟨h₁, h₂⟩ p hp => hp.elim (h₁ p) (h₂ p)⟩
    have hStrictCellOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
      intro H
      induction H with
      | nil =>
        have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
          ext x; simp
        rw [hEq]; exact isOpen_univ
      | cons p tl ih =>
        have hEq : {x : R3 | ∀ q ∈ p :: tl, inner ℝ q.1 x < q.2} =
            {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ tl, inner ℝ q.1 x < q.2} := by
          ext x
          simp only [List.mem_cons, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff]
        change IsOpen {x : R3 | ∀ q ∈ p :: tl, inner ℝ q.1 x < q.2}
        rw [hEq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
    have hStrictCellInt : ∀ (H : PolyCell3) (x₀ : R3),
        (∀ p ∈ H, inner ℝ p.1 x₀ < p.2) → x₀ ∈ interior (polyCellSet H) := by
      intro H x₀ hx₀
      have hSub : {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} ⊆ polyCellSet H :=
        fun x hx p hp => le_of_lt (hx p hp)
      exact interior_maximal hSub (hStrictCellOpen H) hx₀
    have hSepDisj : ∀ {S₁ S₂ : Set R3} (v : R3) (c : ℝ),
        v ≠ 0 → (∀ x ∈ S₁, inner ℝ v x ≤ c) → (∀ x ∈ S₂, c ≤ inner ℝ v x) →
        Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ v c hv h₁ h₂
      have hv_pos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
      refine Disjoint.mono_right interior_subset (Set.disjoint_left.mpr ?_)
      intro x hx₁ hx₂
      let γ : ℝ → R3 := fun t => x + t • v
      have hγ_cont : Continuous γ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hγ_0 : γ 0 = x := by simp [γ]
      have hNhds : γ ⁻¹' (interior S₁) ∈ nhds (0 : ℝ) :=
        hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hγ_0.symm ▸ hx₁))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      have hMem : γ (ε / 2) ∈ S₁ := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hle1 : inner ℝ v (x + (ε / 2) • v) ≤ c := h₁ _ hMem
      rw [inner_add_right, inner_smul_right] at hle1
      have hge2 : c ≤ inner ℝ v x := h₂ x hx₂
      nlinarith
    let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun B K =>
      K.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))
    have hPullbackSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
        polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
      intro B K
      ext x
      simp only [polyCellSet, pullbackCell, Set.mem_ofPred_eq, Set.mem_preimage, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hBx : B x = B.linear x + B 0 := by
        simpa [vadd_eq_add, add_comm] using B.map_vadd 0 x
      rw [hBx]
      refine forall_congr' fun p => imp_congr_right fun _ => ?_
      rw [LinearMap.adjoint_inner_left, inner_add_right]
      constructor <;> intro h <;> linarith
    have hInjAffHomeo : ∀ {S : Set R3} (A : R3 →ᵃ[ℝ] R3),
        (interior S).Nonempty → Set.InjOn A S →
        ∃ (A_inv : R3 →ᵃ[ℝ] R3) (h_hom : R3 ≃ₜ R3),
          (∀ x, h_hom x = A x) ∧
          (∀ y, h_hom.symm y = A_inv y) ∧
          (∀ x, A_inv (A x) = x) ∧
          (∀ y, A (A_inv y) = y) := by
      intro S A ⟨x₀, hx₀⟩ hInj
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
      have hAx : ∀ z : R3, A z = A.linear z + A 0 := fun z => by
        simpa [vadd_eq_add, add_comm] using A.map_vadd 0 z
      have hInjLin : Function.Injective A.linear := by
        intro u v huv
        by_contra hne
        have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
        have hw_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr hw_ne
        let t : ℝ := ε / (2 * ‖u - v‖)
        have ht_pos : 0 < t := div_pos hε (by linarith)
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        have hx₀_S : x₀ ∈ S := interior_subset hx₀
        have hxt_S : x₀ + t • (u - v) ∈ S := by
          refine interior_subset (hBall ?_)
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖u - v‖ = ε / 2 := by
            dsimp [t]
            field_simp [ne_of_gt hw_pos]
          linarith
        have hA_eq : A (x₀ + t • (u - v)) = A x₀ := by
          rw [hAx (x₀ + t • (u - v)), hAx x₀, map_add, map_smul, map_sub, huv, sub_self,
            smul_zero, add_zero]
        have hEqPt : x₀ + t • (u - v) = x₀ := hInj hxt_S hx₀_S hA_eq
        have hsmul0 : t • (u - v) = 0 := by
          simpa using congrArg (fun z => z - x₀) hEqPt
        rcases smul_eq_zero.mp hsmul0 with ht0 | hw0
        · exact ht_ne ht0
        · exact hw_ne hw0
      let e_lin : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInjLin
      have he_apply : ∀ z : R3, e_lin z = A.linear z := fun _ => rfl
      let A_inv : R3 →ᵃ[ℝ] R3 := {
        toFun := fun y => e_lin.symm (y - A 0)
        linear := e_lin.symm.toLinearMap
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, LinearEquiv.coe_toLinearMap, add_sub_assoc, map_add]
      }
      have hLeft : ∀ x : R3, A_inv (A x) = x := by
        intro x
        change e_lin.symm (A x - A 0) = x
        rw [hAx x, add_sub_cancel_right, ← he_apply x, e_lin.symm_apply_apply]
      have hRight : ∀ y : R3, A (A_inv y) = y := by
        intro y
        rw [hAx (A_inv y), ← he_apply (A_inv y)]
        change e_lin (e_lin.symm (y - A 0)) + A 0 = y
        rw [e_lin.apply_symm_apply, sub_add_cancel]
      let h_hom : R3 ≃ₜ R3 := {
        toFun := A
        invFun := A_inv
        left_inv := hLeft
        right_inv := hRight
        continuous_toFun := A.continuous_of_finiteDimensional
        continuous_invFun := A_inv.continuous_of_finiteDimensional
      }
      exact ⟨A_inv, h_hom, fun _ => rfl, fun _ => rfl, hLeft, hRight⟩
    have hEmptyIntUnion : ∀ {α : Type} (L : List α) (f : α → PolyCell3),
        (∀ a ∈ L, interior (polyCellSet (f a)) = ∅) →
        interior {x : R3 | ∃ a ∈ L, x ∈ polyCellSet (f a)} = ∅ := by
      intro α L f hEmpty
      induction L with
      | nil =>
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ polyCellSet (f a)} = ∅ := by
          ext x; simp
        rw [hEq, interior_empty]
      | cons a tl ih =>
        have hInt_a : interior (polyCellSet (f a)) = ∅ := hEmpty a List.mem_cons_self
        have hInt_tl : interior {x : R3 | ∃ b ∈ tl, x ∈ polyCellSet (f b)} = ∅ :=
          ih (fun b hb => hEmpty b (List.mem_cons_of_mem _ hb))
        let U := interior {x : R3 | ∃ b ∈ a :: tl, x ∈ polyCellSet (f b)}
        have hSub_diff : U \ polyCellSet (f a) ⊆ {x : R3 | ∃ b ∈ tl, x ∈ polyCellSet (f b)} := by
          intro x ⟨hxU, hx_not_a⟩
          rcases interior_subset hxU with ⟨b, hb, hxb⟩
          rcases List.mem_cons.mp hb with rfl | hbtl
          · exact absurd hxb hx_not_a
          · exact ⟨b, hbtl, hxb⟩
        have hDiff_empty : U \ polyCellSet (f a) = ∅ := by
          have hSubInt := interior_maximal hSub_diff (isOpen_interior.sdiff (hPolyClosed (f a)))
          rwa [hInt_tl, Set.subset_empty_iff] at hSubInt
        have hU_sub_a : U ⊆ polyCellSet (f a) := Set.sdiff_eq_empty.mp hDiff_empty
        have hU_sub_int : U ⊆ interior (polyCellSet (f a)) := interior_maximal hU_sub_a isOpen_interior
        rwa [hInt_a, Set.subset_empty_iff] at hU_sub_int
    have hClosedCellUnion : ∀ {α : Type} (L : List α) (f : α → PolyCell3),
        IsClosed {x : R3 | ∃ a ∈ L, x ∈ polyCellSet (f a)} := by
      intro α L f
      induction L with
      | nil =>
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ polyCellSet (f a)} = ∅ := by ext x; simp
        rw [hEq]; exact isClosed_empty
      | cons a tl ih =>
        have hEq : {x : R3 | ∃ b ∈ a :: tl, x ∈ polyCellSet (f b)} =
            polyCellSet (f a) ∪ {x : R3 | ∃ b ∈ tl, x ∈ polyCellSet (f b)} := by
          ext x; simp [or_and_right, exists_or]
        rw [hEq]
        exact (hPolyClosed (f a)).union ih
    have hPAComp : ∀ (X Y : Set R3) (F G : R3 → R3),
        IsPiecewiseAffineMapOn X F →
        Set.InjOn F X →
        Set.MapsTo F X Y →
        IsPiecewiseAffineMapOn Y G →
        IsPiecewiseAffineMapOn X (fun x => G (F x)) := by
      intro X Y F G hPA_F hInjF hMaps hPA_G
      have hCont : ContinuousOn (fun x => G (F x)) X := hPA_G.1.comp hPA_F.1 hMaps
      obtain ⟨cells_X, hPart_X, hAff_X⟩ := hPA_F.2
      obtain ⟨cells_Y, hPart_Y, hAff_Y⟩ := hPA_G.2
      let m := cells_X.length
      let n := cells_Y.length
      have hSub_X : ∀ i : Fin m, polyCellSet cells_X[i] ⊆ X := by
        intro i x hx
        rw [hPart_X.2.2]
        exact ⟨cells_X[i], List.getElem_mem _, hx⟩
      let A : Fin m → (R3 →ᵃ[ℝ] R3) := fun i =>
        Classical.choose (hAff_X cells_X[i] (List.getElem_mem _))
      have hEq_A : ∀ i : Fin m, Set.EqOn F (A i) (polyCellSet cells_X[i]) := fun i =>
        Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem _))
      let B : Fin n → (R3 →ᵃ[ℝ] R3) := fun j =>
        Classical.choose (hAff_Y cells_Y[j] (List.getElem_mem _))
      have hEq_B : ∀ j : Fin n, Set.EqOn G (B j) (polyCellSet cells_Y[j]) := fun j =>
        Classical.choose_spec (hAff_Y cells_Y[j] (List.getElem_mem _))
      have hHomeo_A : ∀ i : Fin m, ∃ h_hom : R3 ≃ₜ R3, ∀ x, h_hom x = A i x := by
        intro i
        have hInj_Ai : Set.InjOn (A i) (polyCellSet cells_X[i]) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          refine hInjF (hSub_X i hx₁) (hSub_X i hx₂) ?_
          rw [hEq_A i hx₁, hEq_A i hx₂, hEq]
        obtain ⟨_, h_hom, hh, _, _, _⟩ :=
          hInjAffHomeo (A i) (hPart_X.1 cells_X[i] (List.getElem_mem _)) hInj_Ai
        exact ⟨h_hom, hh⟩
      let rawCell : Fin m × Fin n → PolyCell3 := fun p =>
        cells_X[p.1] ++ pullbackCell (A p.1) cells_Y[p.2]
      have hRawSet : ∀ p : Fin m × Fin n,
          polyCellSet (rawCell p) = polyCellSet cells_X[p.1] ∩ ((A p.1) ⁻¹' polyCellSet cells_Y[p.2]) := by
        intro p
        rw [hPolyAppend, hPullbackSet]
      let allPairs : List (Fin m × Fin n) := List.finRange m ×ˢ List.finRange n
      have hNodupAll : allPairs.Nodup :=
        (List.nodup_finRange m).product (List.nodup_finRange n)
      let keepPred : Fin m × Fin n → Bool := fun p =>
        @decide (interior (polyCellSet (rawCell p))).Nonempty (Classical.propDecidable _)
      let keptPairs : List (Fin m × Fin n) := allPairs.filter keepPred
      have hNodupKept : keptPairs.Nodup := hNodupAll.filter keepPred
      let cells_comp : List PolyCell3 := keptPairs.map rawCell
      refine ⟨hCont, cells_comp, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro C hC
        rcases List.mem_map.mp hC with ⟨p, hp_kept, rfl⟩
        have hk : keepPred p = true := (List.mem_filter.mp hp_kept).2
        exact @of_decide_eq_true _ (Classical.propDecidable _) hk
      · intro u v huv
        have hlen : cells_comp.length = keptPairs.length := List.length_map _
        let u' : Fin keptPairs.length := ⟨u.val, hlen ▸ u.isLt⟩
        let v' : Fin keptPairs.length := ⟨v.val, hlen ▸ v.isLt⟩
        have huv' : u'.val ≠ v'.val := fun h => huv (Fin.ext h)
        have hp_ne : keptPairs[u'.val]'u'.isLt ≠ keptPairs[v'.val]'v'.isLt := by
          intro hEq
          exact huv' ((hNodupKept.getElem_inj_iff).mp hEq)
        let p₁ := keptPairs[u'.val]'u'.isLt
        let p₂ := keptPairs[v'.val]'v'.isLt
        change Disjoint (interior (polyCellSet ((keptPairs.map rawCell)[u.val]'u.isLt)))
          (interior (polyCellSet ((keptPairs.map rawCell)[v.val]'v.isLt)))
        rw [List.getElem_map, List.getElem_map]
        change Disjoint (interior (polyCellSet (rawCell p₁))) (interior (polyCellSet (rawCell p₂)))
        by_cases hi : p₁.1 = p₂.1
        · have hj : p₁.2 ≠ p₂.2 := fun hj => hp_ne (Prod.ext hi hj)
          obtain ⟨h_hom, hh_eq⟩ := hHomeo_A p₁.1
          have hEqHom : (h_hom : R3 → R3) = A p₁.1 := funext hh_eq
          have hSub1 : interior (polyCellSet (rawCell p₁)) ⊆
              h_hom ⁻¹' interior (polyCellSet cells_Y[p₁.2]) := by
            rw [h_hom.preimage_interior, hEqHom, hRawSet]
            exact interior_mono Set.inter_subset_right
          have hSub2 : interior (polyCellSet (rawCell p₂)) ⊆
              h_hom ⁻¹' interior (polyCellSet cells_Y[p₂.2]) := by
            rw [h_hom.preimage_interior, hEqHom, hi, hRawSet]
            exact interior_mono Set.inter_subset_right
          exact (Disjoint.preimage h_hom (hPart_Y.2.1 p₁.2 p₂.2 hj)).mono hSub1 hSub2
        · exact (hPart_X.2.1 p₁.1 p₂.1 hi).mono
            (interior_mono (by rw [hRawSet]; exact Set.inter_subset_left))
            (interior_mono (by rw [hRawSet]; exact Set.inter_subset_left))
      · apply Set.Subset.antisymm
        · let zeroPairs := allPairs.filter (fun p => !keepPred p)
          let U_pos : Set R3 := {x : R3 | ∃ p ∈ keptPairs, x ∈ polyCellSet (rawCell p)}
          let U_zero : Set R3 := {x : R3 | ∃ p ∈ zeroPairs, x ∈ polyCellSet (rawCell p)}
          have hX_cov : X ⊆ U_pos ∪ U_zero := by
            intro x hx
            have hx_set : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := by
              rwa [← hPart_X.2.2]
            rcases hx_set with ⟨H, hH_mem, hxH⟩
            obtain ⟨i_nat, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH_mem
            let i : Fin m := ⟨i_nat, hi_lt⟩
            have hFx_Y : F x ∈ Y := hMaps hx
            rw [hPart_Y.2.2] at hFx_Y
            rcases hFx_Y with ⟨K, hK_mem, hFxK⟩
            obtain ⟨j_nat, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hK_mem
            let j : Fin n := ⟨j_nat, hj_lt⟩
            have hp_all : (i, j) ∈ allPairs :=
              List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩
            have hx_raw : x ∈ polyCellSet (rawCell (i, j)) := by
              rw [hRawSet]
              refine ⟨hxH, ?_⟩
              change A i x ∈ polyCellSet cells_Y[j]
              rwa [← hEq_A i hxH]
            by_cases hk : keepPred (i, j) = true
            · exact Or.inl ⟨(i, j), List.mem_filter.mpr ⟨hp_all, hk⟩, hx_raw⟩
            · have hnk : (!keepPred (i, j)) = true := by
                cases hval : keepPred (i, j)
                · rfl
                · exact absurd hval hk
              exact Or.inr ⟨(i, j), List.mem_filter.mpr ⟨hp_all, hnk⟩, hx_raw⟩
          have hIntZero : interior U_zero = ∅ := by
            refine hEmptyIntUnion zeroPairs rawCell ?_
            intro p hp
            have hnk : (!keepPred p) = true := (List.mem_filter.mp hp).2
            have hk_false : keepPred p = false := by
              cases hval : keepPred p
              · rfl
              · rw [hval] at hnk; contradiction
            have hnot_ne : ¬ (interior (polyCellSet (rawCell p))).Nonempty := by
              intro hne
              have htrue : keepPred p = true := @decide_eq_true _ (Classical.propDecidable _) hne
              rw [htrue] at hk_false; contradiction
            exact Set.not_nonempty_iff_eq_empty.mp hnot_ne
          have hClosedPos : IsClosed U_pos := hClosedCellUnion keptPairs rawCell
          have hIntX_sub : interior X ⊆ U_pos := by
            have hDiffSub : interior X \ U_pos ⊆ U_zero := by
              intro z ⟨hz_int, hz_not_pos⟩
              rcases hX_cov (interior_subset hz_int) with hz_pos | hz_zero
              · exact absurd hz_pos hz_not_pos
              · exact hz_zero
            have hDiffEmpty : interior X \ U_pos = ∅ := by
              have hSub := interior_maximal hDiffSub (isOpen_interior.sdiff hClosedPos)
              rwa [hIntZero, Set.subset_empty_iff] at hSub
            exact Set.sdiff_eq_empty.mp hDiffEmpty
          intro x hx
          have hx_set : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := by
            rwa [← hPart_X.2.2]
          rcases hx_set with ⟨H, hH_mem, hxH⟩
          obtain ⟨i_nat, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH_mem
          let i : Fin m := ⟨i_nat, hi_lt⟩
          have hClEq : closure (interior (polyCellSet cells_X[i])) = closure (polyCellSet cells_X[i]) :=
            (hPolyConvex cells_X[i]).closure_interior_eq_closure_of_nonempty_interior
              (hPart_X.1 cells_X[i] (List.getElem_mem _))
          have hx_cl : x ∈ closure (interior (polyCellSet cells_X[i])) := by
            rw [hClEq, (hPolyClosed cells_X[i]).closure_eq]
            exact hxH
          have hx_pos : x ∈ U_pos :=
            closure_minimal
              (Set.Subset.trans (interior_mono (hSub_X i)) hIntX_sub)
              hClosedPos hx_cl
          rcases hx_pos with ⟨p, hp_kept, hxp⟩
          exact ⟨rawCell p, List.mem_map.mpr ⟨p, hp_kept, rfl⟩, hxp⟩
        · rintro x ⟨C, hC, hxC⟩
          rcases List.mem_map.mp hC with ⟨p, _, rfl⟩
          rw [hRawSet] at hxC
          exact hSub_X p.1 hxC.1
      · intro C hC
        rcases List.mem_map.mp hC with ⟨p, _, rfl⟩
        refine ⟨(B p.2).comp (A p.1), ?_⟩
        intro x hx
        rw [hRawSet] at hx
        change G (F x) = B p.2 (A p.1 x)
        rw [hEq_A p.1 hx.1, hEq_B p.2 hx.2]
    have hPARestrict : ∀ (A B : Set R3) (cells_A : List PolyCell3) (F : R3 → R3),
        A ⊆ B →
        IsPolyCellPartition A cells_A →
        IsPiecewiseAffineMapOn B F →
        IsPiecewiseAffineMapOn A F := by
      intro A B cells_A F hSub hPartA hPA_B
      have hPA_id : IsPiecewiseAffineMapOn A (fun x => x) :=
        ⟨continuousOn_id, cells_A, hPartA, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩
      exact hPAComp A B (fun x => x) F hPA_id (fun _ _ _ _ h => h) hSub hPA_B
    have hCompactPLHomeo : ∀ (X Y : Set R3) (F F_inv : R3 → R3),
        IsCompact X →
        IsPiecewiseAffineMapOn X F →
        Set.MapsTo F X Y →
        Set.MapsTo F_inv Y X →
        (∀ x ∈ X, F_inv (F x) = x) →
        (∀ y ∈ Y, F (F_inv y) = y) →
        IsPLHomeoOn X Y F F_inv := by
      intro X Y F F_inv hCompX hPA_F hMapsF hMapsInv hLeft hRight
      have hInjF : Set.InjOn F X := by
        intro x₁ hx₁ x₂ hx₂ hEq
        calc x₁ = F_inv (F x₁) := (hLeft x₁ hx₁).symm
          _ = F_inv (F x₂) := by rw [hEq]
          _ = x₂ := hLeft x₂ hx₂
      have : CompactSpace ↑X := isCompact_iff_compactSpace.mp hCompX
      let e : ↑X ≃ ↑Y := {
        toFun := fun x => ⟨F x.1, hMapsF x.2⟩
        invFun := fun y => ⟨F_inv y.1, hMapsInv y.2⟩
        left_inv := fun x => Subtype.ext (hLeft x.1 x.2)
        right_inv := fun y => Subtype.ext (hRight y.1 y.2)
      }
      have he_cont : Continuous e := by
        have hRestr : Continuous (X.domRestrict F) :=
          continuousOn_iff_continuous_domRestrict.mp hPA_F.1
        exact hRestr.subtype_mk (fun x => hMapsF x.2)
      let hHomeoSub : ↑X ≃ₜ ↑Y := he_cont.homeoOfEquivCompactToT2
      have hContInv : ContinuousOn F_inv Y := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_subtype_val.comp hHomeoSub.symm.continuous
      obtain ⟨cells_X, hPart_X, hAff_X⟩ := hPA_F.2
      let m := cells_X.length
      have hSub_X : ∀ i : Fin m, polyCellSet cells_X[i] ⊆ X := by
        intro i x hx
        rw [hPart_X.2.2]
        exact ⟨cells_X[i], List.getElem_mem _, hx⟩
      let A : Fin m → (R3 →ᵃ[ℝ] R3) := fun i =>
        Classical.choose (hAff_X cells_X[i] (List.getElem_mem _))
      have hEq_A : ∀ i : Fin m, Set.EqOn F (A i) (polyCellSet cells_X[i]) := fun i =>
        Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem _))
      have hInvData : ∀ i : Fin m,
          ∃ (A_inv : R3 →ᵃ[ℝ] R3) (h_hom : R3 ≃ₜ R3),
            (∀ x, h_hom x = A i x) ∧
            (∀ y, h_hom.symm y = A_inv y) ∧
            (∀ x, A_inv (A i x) = x) ∧
            (∀ y, A i (A_inv y) = y) := by
        intro i
        have hInj_Ai : Set.InjOn (A i) (polyCellSet cells_X[i]) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          refine hInjF (hSub_X i hx₁) (hSub_X i hx₂) ?_
          rw [hEq_A i hx₁, hEq_A i hx₂, hEq]
        exact hInjAffHomeo (A i) (hPart_X.1 cells_X[i] (List.getElem_mem _)) hInj_Ai
      let A_inv : Fin m → (R3 →ᵃ[ℝ] R3) := fun i => Classical.choose (hInvData i)
      let imgCell : Fin m → PolyCell3 := fun i => pullbackCell (A_inv i) cells_X[i]
      have hImgCellProps : ∀ i : Fin m,
          polyCellSet (imgCell i) = F '' polyCellSet cells_X[i] ∧
          interior (polyCellSet (imgCell i)) = F '' interior (polyCellSet cells_X[i]) ∧
          ∀ x, A_inv i (A i x) = x := by
        intro i
        obtain ⟨h_hom, hh_A, hh_Ainv, hL_A, hR_A⟩ := Classical.choose_spec (hInvData i)
        have hSetEq : polyCellSet (imgCell i) = (A i) '' polyCellSet cells_X[i] := by
          rw [hPullbackSet]
          ext y
          constructor
          · intro hy
            exact ⟨A_inv i y, hy, hR_A y⟩
          · rintro ⟨x, hx, rfl⟩
            change A_inv i (A i x) ∈ polyCellSet cells_X[i]
            rwa [hL_A x]
        have hSetEqF : polyCellSet (imgCell i) = F '' polyCellSet cells_X[i] := by
          rw [hSetEq, (hEq_A i).image_eq]
        have hIntEq : interior (polyCellSet (imgCell i)) = F '' interior (polyCellSet cells_X[i]) := by
          have hHomImg : polyCellSet (imgCell i) = h_hom '' polyCellSet cells_X[i] := by
            rw [hSetEq]
            exact Set.image_congr (fun x _ => (hh_A x).symm)
          rw [hHomImg, ← h_hom.image_interior]
          refine Set.image_congr fun x hx => ?_
          rw [hh_A x, (hEq_A i (interior_subset hx)).symm]
        exact ⟨hSetEqF, hIntEq, hL_A⟩
      let cells_Y : List PolyCell3 := (List.finRange m).map imgCell
      refine ⟨hPA_F, ⟨hContInv, cells_Y, ⟨?_, ?_, ?_⟩, ?_⟩, hMapsF, hMapsInv, hLeft, hRight⟩
      · intro K hK
        rcases List.mem_map.mp hK with ⟨i, _, rfl⟩
        rw [(hImgCellProps i).2.1]
        exact (hPart_X.1 cells_X[i] (List.getElem_mem _)).image F
      · intro u v huv
        have hlen : cells_Y.length = m := by simp [cells_Y]
        let i : Fin m := ⟨u.val, hlen ▸ u.isLt⟩
        let j : Fin m := ⟨v.val, hlen ▸ v.isLt⟩
        have hij : i ≠ j := fun h => huv (Fin.ext (Fin.mk.inj h))
        have hu_eq : cells_Y[u] = imgCell i := by simp [cells_Y, i]
        have hv_eq : cells_Y[v] = imgCell j := by simp [cells_Y, j]
        rw [hu_eq, hv_eq, (hImgCellProps i).2.1, (hImgCellProps j).2.1, Set.disjoint_left]
        rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        have hx_eq : x₁ = x₂ :=
          hInjF (hSub_X i (interior_subset hx₁)) (hSub_X j (interior_subset hx₂)) hEq.symm
        rw [hx_eq] at hx₁
        exact Set.disjoint_left.mp (hPart_X.2.1 i j hij) hx₁ hx₂
      · apply Set.Subset.antisymm
        · intro y hy
          have hxX : F_inv y ∈ X := hMapsInv hy
          have hx_set : F_inv y ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := by
            rwa [← hPart_X.2.2]
          rcases hx_set with ⟨H, hH_mem, hxH⟩
          obtain ⟨i_nat, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH_mem
          let i : Fin m := ⟨i_nat, hi_lt⟩
          refine ⟨imgCell i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
          rw [(hImgCellProps i).1]
          exact ⟨F_inv y, hxH, hRight y hy⟩
        · rintro y ⟨K, hK, hyK⟩
          rcases List.mem_map.mp hK with ⟨i, _, rfl⟩
          rw [(hImgCellProps i).1] at hyK
          rcases hyK with ⟨x, hx, rfl⟩
          exact hMapsF (hSub_X i hx)
      · intro K hK
        rcases List.mem_map.mp hK with ⟨i, _, rfl⟩
        refine ⟨A_inv i, ?_⟩
        rw [(hImgCellProps i).1]
        rintro y ⟨x, hx, rfl⟩
        rw [hLeft x (hSub_X i hx), hEq_A i hx, (hImgCellProps i).2.2 x]
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCompC1 : IsCompact (closedCube3 1) := by
      have hClosed : IsClosed (closedCube3 1) := by
        have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
          ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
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
      have hs0 := hsq 0; have hs1 := hsq 1; have hs2 := hsq 2
      have hnn : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    let boxCell : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PolyCell3 := fun a₀ b₀ a₁ b₁ a₂ b₂ =>
      [(BraidClosure.mkR3 1 0 0, b₀), (BraidClosure.mkR3 (-1) 0 0, -a₀),
       (BraidClosure.mkR3 0 1 0, b₁), (BraidClosure.mkR3 0 (-1) 0, -a₁),
       (BraidClosure.mkR3 0 0 1, b₂), (BraidClosure.mkR3 0 0 (-1), -a₂)]
    have hBoxMem : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (x : R3),
        x ∈ polyCellSet (boxCell a₀ b₀ a₁ b₁ a₂ b₂) ↔
          a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂ := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ x
      simp only [polyCellSet, boxCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hInnerMkR3]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hBoxInt : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
        a₀ < b₀ → a₁ < b₁ → a₂ < b₂ →
        (interior (polyCellSet (boxCell a₀ b₀ a₁ b₁ a₂ b₂))).Nonempty := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ h0 h1 h2
      let x₀ := BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
      refine ⟨x₀, hStrictCellInt _ x₀ ?_⟩
      simp only [boxCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hInnerMkR3]
      have hx0 : x₀ 0 = (a₀ + b₀) / 2 := rfl
      have hx1 : x₀ 1 = (a₁ + b₁) / 2 := rfl
      have hx2 : x₀ 2 = (a₂ + b₂) / 2 := rfl
      rw [hx0, hx1, hx2]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hSinglePart : ∀ H : PolyCell3, (interior (polyCellSet H)).Nonempty →
        IsPolyCellPartition (polyCellSet H) [H] := by
      intro H hInt
      refine ⟨?_, ?_, ?_⟩
      · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact hInt
      · intro i j hij
        exfalso
        have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact hij (Fin.ext (hi.trans hj.symm))
      · ext x; simp
    have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
        IsPolyCellPartition X₁ L₁ →
        IsPolyCellPartition X₂ L₂ →
        Disjoint (interior X₁) (interior X₂) →
        IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
      intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
      have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by
        rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
      have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by
        rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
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
          exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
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
          have hi2 : i.val - L₁.length < L₂.length := by
            have : i.val < L₁.length + L₂.length := by simpa using i.isLt
            omega
          have hj2 : j.val - L₁.length < L₂.length := by
            have : j.val < L₁.length + L₂.length := by simpa using j.isLt
            omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
          intro h
          have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [Set.mem_union, List.mem_append, hP₁.2.2, hP₂.2.2, Set.mem_ofPred_eq]
        exact ⟨fun h => h.elim (fun ⟨H, hH, hx⟩ => ⟨H, Or.inl hH, hx⟩)
            (fun ⟨H, hH, hx⟩ => ⟨H, Or.inr hH, hx⟩),
          fun ⟨H, hH, hx⟩ => hH.elim (fun h1 => Or.inl ⟨H, h1, hx⟩)
            (fun h2 => Or.inr ⟨H, h2, hx⟩)⟩
    have hCubeEq : closedCube3 1 = polyCellSet (boxCell (-1) 1 (-1) 1 (-1) 1) := by
      ext x
      simp only [closedCube3, Set.mem_ofPred_eq, hBoxMem]
      constructor
      · intro hx
        rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
        exact ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
        fin_cases i
        · exact abs_le.mpr ⟨h0a, h0b⟩
        · exact abs_le.mpr ⟨h1a, h1b⟩
        · exact abs_le.mpr ⟨h2a, h2b⟩
    have hPart_c1 : IsPolyCellPartition (closedCube3 1) [boxCell (-1) 1 (-1) 1 (-1) 1] := by
      rw [hCubeEq]
      exact hSinglePart _ (hBoxInt (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num))
    let cB₀ := boxCell 1 (9 / 8) (-(9 / 8)) (9 / 8) (-(9 / 8)) (9 / 8)
    let cB₁ := boxCell (-(9 / 8)) (-1) (-(9 / 8)) (9 / 8) (-(9 / 8)) (9 / 8)
    let cB₂ := boxCell (-1) 1 1 (9 / 8) (-(9 / 8)) (9 / 8)
    let cB₃ := boxCell (-1) 1 (-(9 / 8)) (-1) (-(9 / 8)) (9 / 8)
    let cB₄ := boxCell (-1) 1 (-1) 1 1 (9 / 8)
    let cB₅ := boxCell (-1) 1 (-1) 1 (-(9 / 8)) (-1)
    let cells_col : List PolyCell3 := [cB₀, cB₁, cB₂, cB₃, cB₄, cB₅]
    have hv0_ne : BraidClosure.mkR3 1 0 0 ≠ 0 := by
      intro h; have : (BraidClosure.mkR3 1 0 0) 0 = (0 : R3) 0 := congrArg (fun z => z 0) h
      change (1 : ℝ) = 0 at this; norm_num at this
    have hv1_ne : BraidClosure.mkR3 0 1 0 ≠ 0 := by
      intro h; have : (BraidClosure.mkR3 0 1 0) 1 = (0 : R3) 1 := congrArg (fun z => z 1) h
      change (1 : ℝ) = 0 at this; norm_num at this
    have hv2_ne : BraidClosure.mkR3 0 0 1 ≠ 0 := by
      intro h; have : (BraidClosure.mkR3 0 0 1) 2 = (0 : R3) 2 := congrArg (fun z => z 2) h
      change (1 : ℝ) = 0 at this; norm_num at this
    have hSepCoord0 : ∀ {S₁ S₂ : Set R3} (c : ℝ),
        (∀ x ∈ S₁, x 0 ≤ c) → (∀ x ∈ S₂, c ≤ x 0) → Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ c h1 h2
      refine hSepDisj (BraidClosure.mkR3 1 0 0) c hv0_ne ?_ ?_
      · intro x hx; rw [hInnerMkR3]; linarith [h1 x hx]
      · intro x hx; rw [hInnerMkR3]; linarith [h2 x hx]
    have hSepCoord1 : ∀ {S₁ S₂ : Set R3} (c : ℝ),
        (∀ x ∈ S₁, x 1 ≤ c) → (∀ x ∈ S₂, c ≤ x 1) → Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ c h1 h2
      refine hSepDisj (BraidClosure.mkR3 0 1 0) c hv1_ne ?_ ?_
      · intro x hx; rw [hInnerMkR3]; linarith [h1 x hx]
      · intro x hx; rw [hInnerMkR3]; linarith [h2 x hx]
    have hSepCoord2 : ∀ {S₁ S₂ : Set R3} (c : ℝ),
        (∀ x ∈ S₁, x 2 ≤ c) → (∀ x ∈ S₂, c ≤ x 2) → Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ c h1 h2
      refine hSepDisj (BraidClosure.mkR3 0 0 1) c hv2_ne ?_ ?_
      · intro x hx; rw [hInnerMkR3]; linarith [h1 x hx]
      · intro x hx; rw [hInnerMkR3]; linarith [h2 x hx]
    have hP0 := hSinglePart cB₀ (hBoxInt _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have hP1 := hSinglePart cB₁ (hBoxInt _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have hP2 := hSinglePart cB₂ (hBoxInt _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have hP3 := hSinglePart cB₃ (hBoxInt _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have hP4 := hSinglePart cB₄ (hBoxInt _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have hP5 := hSinglePart cB₅ (hBoxInt _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have hP45 := hAppendPart hP4 hP5
      ((hSepCoord2 0
        (fun x hx => by linarith [((hBoxMem _ _ _ _ _ _ x).mp hx).2.2.2.2.2])
        (fun x hx => by linarith [((hBoxMem _ _ _ _ _ _ x).mp hx).2.2.2.2.1])).symm)
    have hP345 := hAppendPart hP3 hP45
      (hSepCoord1 (-1)
        (fun x hx => ((hBoxMem _ _ _ _ _ _ x).mp hx).2.2.2.1)
        (fun x hx => hx.elim (fun h => ((hBoxMem _ _ _ _ _ _ x).mp h).2.2.1)
          (fun h => ((hBoxMem _ _ _ _ _ _ x).mp h).2.2.1)))
    have hP2345 := hAppendPart hP2 hP345
      ((hSepCoord1 1
        (fun x hx => hx.elim (fun h => by linarith [((hBoxMem _ _ _ _ _ _ x).mp h).2.2.2.1])
          (fun h => h.elim (fun h4 => ((hBoxMem _ _ _ _ _ _ x).mp h4).2.2.2.1)
            (fun h5 => ((hBoxMem _ _ _ _ _ _ x).mp h5).2.2.2.1)))
        (fun x hx => ((hBoxMem _ _ _ _ _ _ x).mp hx).2.2.1)).symm)
    have hP12345 := hAppendPart hP1 hP2345
      (hSepCoord0 (-1)
        (fun x hx => ((hBoxMem _ _ _ _ _ _ x).mp hx).2.1)
        (fun x hx => hx.elim (fun h2 => ((hBoxMem _ _ _ _ _ _ x).mp h2).1)
          (fun h => h.elim (fun h3 => ((hBoxMem _ _ _ _ _ _ x).mp h3).1)
            (fun h => h.elim (fun h4 => ((hBoxMem _ _ _ _ _ _ x).mp h4).1)
              (fun h5 => ((hBoxMem _ _ _ _ _ _ x).mp h5).1)))))
    have hP012345 := hAppendPart hP0 hP12345
      ((hSepCoord0 1
        (fun x hx => hx.elim (fun h1 => by linarith [((hBoxMem _ _ _ _ _ _ x).mp h1).2.1])
          (fun h => h.elim (fun h2 => ((hBoxMem _ _ _ _ _ _ x).mp h2).2.1)
            (fun h => h.elim (fun h3 => ((hBoxMem _ _ _ _ _ _ x).mp h3).2.1)
              (fun h => h.elim (fun h4 => ((hBoxMem _ _ _ _ _ _ x).mp h4).2.1)
                (fun h5 => ((hBoxMem _ _ _ _ _ _ x).mp h5).2.1)))))
        (fun x hx => ((hBoxMem _ _ _ _ _ _ x).mp hx).1)).symm)
    have hColUnionEq : closedCube3 (9 / 8) \ openCube3 1 =
        polyCellSet cB₀ ∪ (polyCellSet cB₁ ∪ (polyCellSet cB₂ ∪
          (polyCellSet cB₃ ∪ (polyCellSet cB₄ ∪ polyCellSet cB₅)))) := by
      ext x
      simp only [closedCube3, openCube3, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union,
        hBoxMem, cB₀, cB₁, cB₂, cB₃, cB₄, cB₅]
      constructor
      · rintro ⟨hc98, hnot1⟩
        rcases abs_le.mp (hc98 0) with ⟨hx0a, hx0b⟩
        rcases abs_le.mp (hc98 1) with ⟨hx1a, hx1b⟩
        rcases abs_le.mp (hc98 2) with ⟨hx2a, hx2b⟩
        by_cases h0_hi : 1 ≤ x 0
        · exact Or.inl ⟨h0_hi, hx0b, hx1a, hx1b, hx2a, hx2b⟩
        · by_cases h0_lo : x 0 ≤ -1
          · exact Or.inr (Or.inl ⟨hx0a, h0_lo, hx1a, hx1b, hx2a, hx2b⟩)
          · push_neg at h0_hi h0_lo
            by_cases h1_hi : 1 ≤ x 1
            · exact Or.inr (Or.inr (Or.inl ⟨le_of_lt h0_lo, le_of_lt h0_hi, h1_hi, hx1b, hx2a, hx2b⟩))
            · by_cases h1_lo : x 1 ≤ -1
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_lt h0_lo, le_of_lt h0_hi, hx1a, h1_lo, hx2a, hx2b⟩)))
              · push_neg at h1_hi h1_lo
                by_cases h2_hi : 1 ≤ x 2
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨le_of_lt h0_lo, le_of_lt h0_hi, le_of_lt h1_lo, le_of_lt h1_hi, h2_hi, hx2b⟩))))
                · have h2_lo : x 2 ≤ -1 := by
                    by_contra hn; push_neg at hn
                    refine hnot1 fun i => ?_
                    fin_cases i
                    · exact abs_lt.mpr ⟨h0_lo, h0_hi⟩
                    · exact abs_lt.mpr ⟨h1_lo, h1_hi⟩
                    · exact abs_lt.mpr ⟨hn, not_le.mp h2_hi⟩
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨le_of_lt h0_lo, le_of_lt h0_hi, le_of_lt h1_lo, le_of_lt h1_hi, hx2a, h2_lo⟩))))
      · intro h
        have hBounds : -(9 / 8) ≤ x 0 ∧ x 0 ≤ 9 / 8 ∧ -(9 / 8) ≤ x 1 ∧ x 1 ≤ 9 / 8 ∧
            -(9 / 8) ≤ x 2 ∧ x 2 ≤ 9 / 8 ∧ (1 ≤ |x 0| ∨ 1 ≤ |x 1| ∨ 1 ≤ |x 2|) := by
          rcases h with h0 | h1 | h2 | h3 | h4 | h5
          · exact ⟨by linarith, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2,
              Or.inl (le_trans h0.1 (le_abs_self _))⟩
          · exact ⟨h1.1, by linarith, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
              Or.inl (le_trans (by linarith [h1.2.1]) (neg_le_abs _))⟩
          · exact ⟨by linarith, by linarith, by linarith, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2,
              Or.inr (Or.inl (le_trans h2.2.2.1 (le_abs_self _)))⟩
          · exact ⟨by linarith, by linarith, h3.2.2.1, by linarith, h3.2.2.2.2.1, h3.2.2.2.2.2,
              Or.inr (Or.inl (le_trans (by linarith [h3.2.2.2.1]) (neg_le_abs _)))⟩
          · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h4.2.2.2.2.2,
              Or.inr (Or.inr (le_trans h4.2.2.2.2.1 (le_abs_self _)))⟩
          · exact ⟨by linarith, by linarith, by linarith, by linarith, h5.2.2.2.2.1, by linarith,
              Or.inr (Or.inr (le_trans (by linarith [h5.2.2.2.2.2]) (neg_le_abs _)))⟩
        refine ⟨fun i => ?_, fun ho => ?_⟩
        · fin_cases i
          · exact abs_le.mpr ⟨hBounds.1, hBounds.2.1⟩
          · exact abs_le.mpr ⟨hBounds.2.2.1, hBounds.2.2.2.1⟩
          · exact abs_le.mpr ⟨hBounds.2.2.2.2.1, hBounds.2.2.2.2.2.1⟩
        · rcases hBounds.2.2.2.2.2.2 with c0 | c1 | c2
          · linarith [ho 0]
          · linarith [ho 1]
          · linarith [ho 2]
    have hPart_col : IsPolyCellPartition (closedCube3 (9 / 8) \ openCube3 1) cells_col := by
      rw [hColUnionEq]
      exact hP012345
    exact ⟨hPAComp, hPARestrict, hCompactPLHomeo, hCompC1,
      ⟨[boxCell (-1) 1 (-1) 1 (-1) 1], cells_col, hPart_c1, hPart_col⟩⟩

  
  
  
  have hPart3 :
      ∃ (Φ_C Φ_lon Ψ_ball Ψ_ball_inv : R3 → R3),
        (∀ x : R3, Ψ_ball x = Φ_lon (Φ_C x)) ∧
        IsPiecewiseAffineMapOn (closedCube3 (9 / 8)) Φ_C ∧
        Set.MapsTo Φ_C (closedCube3 (9 / 8)) midBox3 ∧
        IsPiecewiseAffineMapOn midBox3 Φ_lon ∧
        (∀ x ∈ closedCube3 (9 / 8), Ψ_ball_inv (Ψ_ball x) = x) ∧
        Set.MapsTo Ψ_ball (closedCube3 1) shellPieceBall ∧
        Set.MapsTo Ψ_ball_inv shellPieceBall (closedCube3 1) ∧
        (∀ u ∈ shellPieceBall, Ψ_ball (Ψ_ball_inv u) = u) ∧
        (∀ x ∈ closedCube3 1, x ∈ openCube3 1 ↔ Ψ_ball x ∈ openShellPieceBall) ∧
        (∀ x ∈ closedCube3 (9 / 8) \ openCube3 1,
          Ψ_ball x ∈ plSolidTorus (3 / 4) ∧ Ψ_ball x ∉ openShellPieceBall) := by
    have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
        inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
      intro a b c x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x.ofLp 0 * a + x.ofLp 1 * b + x.ofLp 2 * c = a * x 0 + b * x 1 + c * x 2
      ring
    have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons p tl ih =>
        have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hStrictCellOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
      intro H
      induction H with
      | nil =>
        have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
          ext x; simp
        rw [hEq]; exact isOpen_univ
      | cons p tl ih =>
        have hEq : {x : R3 | ∀ q ∈ p :: tl, inner ℝ q.1 x < q.2} =
            {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ tl, inner ℝ q.1 x < q.2} := by
          ext x
          simp only [List.mem_cons, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff]
        change IsOpen {x : R3 | ∀ q ∈ p :: tl, inner ℝ q.1 x < q.2}
        rw [hEq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
    have hStrictCellInt : ∀ (H : PolyCell3) (x₀ : R3),
        (∀ p ∈ H, inner ℝ p.1 x₀ < p.2) → x₀ ∈ interior (polyCellSet H) := by
      intro H x₀ hx₀
      have hSub : {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} ⊆ polyCellSet H :=
        fun x hx p hp => le_of_lt (hx p hp)
      exact interior_maximal hSub (hStrictCellOpen H) hx₀
    have hSepDisj : ∀ {S₁ S₂ : Set R3} (v : R3) (c : ℝ),
        v ≠ 0 → (∀ x ∈ S₁, inner ℝ v x ≤ c) → (∀ x ∈ S₂, c ≤ inner ℝ v x) →
        Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ v c hv h₁ h₂
      have hv_pos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
      refine Disjoint.mono_right interior_subset (Set.disjoint_left.mpr ?_)
      intro x hx₁ hx₂
      let γ : ℝ → R3 := fun t => x + t • v
      have hγ_cont : Continuous γ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hγ_0 : γ 0 = x := by simp [γ]
      have hNhds : γ ⁻¹' (interior S₁) ∈ nhds (0 : ℝ) :=
        hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hγ_0.symm ▸ hx₁))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      have hMem : γ (ε / 2) ∈ S₁ := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hle1 : inner ℝ v (x + (ε / 2) • v) ≤ c := h₁ _ hMem
      rw [inner_add_right, inner_smul_right] at hle1
      have hge2 : c ≤ inner ℝ v x := h₂ x hx₂
      nlinarith
    have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
        IsPolyCellPartition X₁ L₁ →
        IsPolyCellPartition X₂ L₂ →
        Disjoint (interior X₁) (interior X₂) →
        IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
      intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
      have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by
        rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
      have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by
        rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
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
          exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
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
          have hi2 : i.val - L₁.length < L₂.length := by
            have : i.val < L₁.length + L₂.length := by simpa using i.isLt
            omega
          have hj2 : j.val - L₁.length < L₂.length := by
            have : j.val < L₁.length + L₂.length := by simpa using j.isLt
            omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
          intro h
          have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [Set.mem_union, List.mem_append, hP₁.2.2, hP₂.2.2, Set.mem_ofPred_eq]
        exact ⟨fun h => h.elim (fun ⟨H, hH, hx⟩ => ⟨H, Or.inl hH, hx⟩)
            (fun ⟨H, hH, hx⟩ => ⟨H, Or.inr hH, hx⟩),
          fun ⟨H, hH, hx⟩ => hH.elim (fun h1 => Or.inl ⟨H, h1, hx⟩)
            (fun h2 => Or.inr ⟨H, h2, hx⟩)⟩
    have hSinglePA : ∀ {F : R3 → R3} (H : PolyCell3) (A : R3 →ᵃ[ℝ] R3),
        (interior (polyCellSet H)).Nonempty →
        Set.EqOn F A (polyCellSet H) →
        IsPiecewiseAffineMapOn (polyCellSet H) F := by
      intro F H A hInt hEq
      refine ⟨A.continuous_of_finiteDimensional.continuousOn.congr hEq, [H], ⟨?_, ?_, ?_⟩, ?_⟩
      · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact hInt
      · intro i j hij
        exfalso
        have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact hij (Fin.ext (hi.trans hj.symm))
      · ext x; simp
      · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact ⟨A, hEq⟩
    have hUnionPA : ∀ {X₁ X₂ : Set R3} {F : R3 → R3},
        IsClosed X₁ → IsClosed X₂ →
        Disjoint (interior X₁) (interior X₂) →
        IsPiecewiseAffineMapOn X₁ F →
        IsPiecewiseAffineMapOn X₂ F →
        IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
      intro X₁ X₂ F hCl₁ hCl₂ hDisj hPA₁ hPA₂
      obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
      obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
      refine ⟨hPA₁.1.union_of_isClosed hPA₂.1 hCl₁ hCl₂, L₁ ++ L₂,
        hAppendPart hP₁ hP₂ hDisj, ?_⟩
      intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hA₁ H h1
      · exact hA₂ H h2
    let mkAff3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) :=
      fun a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ =>
        let e₀ := BraidClosure.mkR3 1 0 0
        let e₁ := BraidClosure.mkR3 0 1 0
        let e₂ := BraidClosure.mkR3 0 0 1
        let L₀ := a₀ • (inscribedProjR3 0).toLinearMap + b₀ • (inscribedProjR3 1).toLinearMap +
          c₀ • (inscribedProjR3 2).toLinearMap
        let L₁ := a₁ • (inscribedProjR3 0).toLinearMap + b₁ • (inscribedProjR3 1).toLinearMap +
          c₁ • (inscribedProjR3 2).toLinearMap
        let L₂ := a₂ • (inscribedProjR3 0).toLinearMap + b₂ • (inscribedProjR3 1).toLinearMap +
          c₂ • (inscribedProjR3 2).toLinearMap
        (L₀.smulRight e₀ + L₁.smulRight e₁ + L₂.smulRight e₂).toAffineMap +
          AffineMap.const ℝ R3 (BraidClosure.mkR3 d₀ d₁ d₂)
    have hMkAff3Eval : ∀ (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) (x : R3),
        mkAff3 a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ x =
          BraidClosure.mkR3 (a₀ * x 0 + b₀ * x 1 + c₀ * x 2 + d₀)
            (a₁ * x 0 + b₁ * x 1 + c₁ * x 2 + d₁)
            (a₂ * x 0 + b₂ * x 1 + c₂ * x 2 + d₂) := by
      intro a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ x
      ext i
      fin_cases i <;> simp [mkAff3, BraidClosure.mkR3, inscribedProjR3]
    let mkAffXY : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) :=
      fun a₀ b₀ d₀ a₁ b₁ d₁ => mkAff3 a₀ b₀ 0 d₀ a₁ b₁ 0 d₁ 0 0 1 0
    have hMkAffXYEval : ∀ (a₀ b₀ d₀ a₁ b₁ d₁ : ℝ) (x : R3),
        mkAffXY a₀ b₀ d₀ a₁ b₁ d₁ x =
          BraidClosure.mkR3 (a₀ * x 0 + b₀ * x 1 + d₀) (a₁ * x 0 + b₁ * x 1 + d₁) (x 2) := by
      intro a₀ b₀ d₀ a₁ b₁ d₁ x
      rw [hMkAff3Eval]
      simp
    let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun B K =>
      K.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))
    have hPullbackSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
        polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
      intro B K
      ext x
      simp only [polyCellSet, pullbackCell, Set.mem_ofPred_eq, Set.mem_preimage, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hBx : B x = B.linear x + B 0 := by
        simpa [vadd_eq_add, add_comm] using B.map_vadd 0 x
      rw [hBx]
      refine forall_congr' fun p => imp_congr_right fun _ => ?_
      rw [LinearMap.adjoint_inner_left, inner_add_right]
      constructor <;> intro h <;> linarith
    have hPullbackAffHomeo : ∀ {X Ω : Set R3} {Φ_core : R3 → R3}
        (e e_inv π : R3 →ᵃ[ℝ] R3),
        (∀ x, e_inv (e x) = x) →
        (∀ y, e (e_inv y) = y) →
        X = e ⁻¹' Ω →
        IsPiecewiseAffineMapOn Ω Φ_core →
        IsPiecewiseAffineMapOn X (fun x => π (Φ_core (e x))) := by
      intro X Ω Φ_core e e_inv π hLeft hRight hXEq hPA_Ω
      let h_hom : R3 ≃ₜ R3 := {
        toFun := e
        invFun := e_inv
        left_inv := hLeft
        right_inv := hRight
        continuous_toFun := e.continuous_of_finiteDimensional
        continuous_invFun := e_inv.continuous_of_finiteDimensional
      }
      have hHomEq : (h_hom : R3 → R3) = e := rfl
      have hMaps : Set.MapsTo e X Ω := by rw [hXEq]; exact fun _ h => h
      have hCont : ContinuousOn (fun x => π (Φ_core (e x))) X :=
        π.continuous_of_finiteDimensional.comp_continuousOn
          (hPA_Ω.1.comp e.continuous_of_finiteDimensional.continuousOn hMaps)
      obtain ⟨cells_Ω, hPart_Ω, hAff_Ω⟩ := hPA_Ω.2
      let cells_X := cells_Ω.map (pullbackCell e)
      refine ⟨hCont, cells_X, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        rw [hPullbackSet, ← hHomEq, ← h_hom.preimage_interior, hHomEq]
        rcases hPart_Ω.1 K hK with ⟨y₀, hy₀⟩
        refine ⟨e_inv y₀, ?_⟩
        rw [Set.mem_preimage, hRight y₀]
        exact hy₀
      · intro i j hij
        have hlen : cells_X.length = cells_Ω.length := List.length_map _
        let i' : Fin cells_Ω.length := ⟨i.val, hlen ▸ i.isLt⟩
        let j' : Fin cells_Ω.length := ⟨j.val, hlen ▸ j.isLt⟩
        have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
        change Disjoint (interior (polyCellSet ((cells_Ω.map (pullbackCell e))[i.val]'i.isLt)))
          (interior (polyCellSet ((cells_Ω.map (pullbackCell e))[j.val]'j.isLt)))
        rw [List.getElem_map, List.getElem_map, hPullbackSet, hPullbackSet,
          ← hHomEq, ← h_hom.preimage_interior, ← h_hom.preimage_interior]
        exact Disjoint.preimage h_hom (hPart_Ω.2.1 i' j' hij')
      · rw [hXEq, hPart_Ω.2.2]
        ext x
        simp only [cells_X, Set.mem_preimage, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨K, hK, hxK⟩
          exact ⟨pullbackCell e K, ⟨K, hK, rfl⟩, by rwa [hPullbackSet]⟩
        · rintro ⟨_, ⟨K, hK, rfl⟩, hxK⟩
          rw [hPullbackSet] at hxK
          exact ⟨K, hK, hxK⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        obtain ⟨A, hA⟩ := hAff_Ω K hK
        refine ⟨π.comp (A.comp e), ?_⟩
        intro x hx
        rw [hPullbackSet] at hx
        change π (Φ_core (e x)) = π (A (e x))
        rw [hA hx]
    let fwd1D : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun α β a₀ b₀ a₁ b₁ =>
      if α ≤ β then (1 - β) * a₀ + (β - α) * a₁ + α * b₁
      else (1 - α) * a₀ + (α - β) * b₀ + β * b₁
    let inv1D : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun w β a₀ b₀ a₁ b₁ =>
      let w_diag := (1 - β) * a₀ + β * b₁
      if w ≤ w_diag then (w - ((1 - β) * a₀ + β * a₁)) / (b₁ - a₁)
      else β + (w - w_diag) / (b₀ - a₀)
    have hFwdHi : ∀ (α β a₀ b₀ a₁ b₁ : ℝ), α ≤ β →
        fwd1D α β a₀ b₀ a₁ b₁ = (1 - β) * a₀ + (β - α) * a₁ + α * b₁ := by
      intro α β a₀ b₀ a₁ b₁ h
      dsimp [fwd1D]; simp [h]
    have hFwdLo : ∀ (α β a₀ b₀ a₁ b₁ : ℝ), β ≤ α →
        fwd1D α β a₀ b₀ a₁ b₁ = (1 - α) * a₀ + (α - β) * b₀ + β * b₁ := by
      intro α β a₀ b₀ a₁ b₁ h
      dsimp [fwd1D]
      by_cases hle : α ≤ β
      · have heq : α = β := le_antisymm hle h
        subst heq; simp
      · simp [hle]
    have h1D_left : ∀ {a₀ b₀ a₁ b₁ : ℝ}, a₀ < b₀ → a₁ < b₁ → ∀ α β : ℝ,
        inv1D (fwd1D α β a₀ b₀ a₁ b₁) β a₀ b₀ a₁ b₁ = α := by
      intro a₀ b₀ a₁ b₁ ha hb α β
      have hba₀ : b₀ - a₀ ≠ 0 := ne_of_gt (sub_pos.mpr ha)
      have hba₁ : b₁ - a₁ ≠ 0 := ne_of_gt (sub_pos.mpr hb)
      by_cases h : α ≤ β
      · rw [hFwdHi α β a₀ b₀ a₁ b₁ h]
        have hw_le : (1 - β) * a₀ + (β - α) * a₁ + α * b₁ ≤ (1 - β) * a₀ + β * b₁ := by nlinarith
        dsimp only [inv1D]
        rw [if_pos hw_le]
        field_simp [hba₁]; ring
      · have hgt : β < α := not_le.mp h
        rw [hFwdLo α β a₀ b₀ a₁ b₁ (le_of_lt hgt)]
        have hw_gt : ¬ ((1 - α) * a₀ + (α - β) * b₀ + β * b₁ ≤ (1 - β) * a₀ + β * b₁) := by
          intro hle; nlinarith
        dsimp only [inv1D]
        rw [if_neg hw_gt]
        field_simp [hba₀]; ring
    have h1D_right : ∀ {a₀ b₀ a₁ b₁ : ℝ}, a₀ < b₀ → a₁ < b₁ → ∀ w β : ℝ,
        fwd1D (inv1D w β a₀ b₀ a₁ b₁) β a₀ b₀ a₁ b₁ = w := by
      intro a₀ b₀ a₁ b₁ ha hb w β
      have hba₀_pos : 0 < b₀ - a₀ := sub_pos.mpr ha
      have hba₁_pos : 0 < b₁ - a₁ := sub_pos.mpr hb
      have hba₀ : b₀ - a₀ ≠ 0 := ne_of_gt hba₀_pos
      have hba₁ : b₁ - a₁ ≠ 0 := ne_of_gt hba₁_pos
      by_cases h : w ≤ (1 - β) * a₀ + β * b₁
      · dsimp only [inv1D]
        rw [if_pos h]
        have hα_le : (w - ((1 - β) * a₀ + β * a₁)) / (b₁ - a₁) ≤ β := by
          rw [div_le_iff₀ hba₁_pos]; linarith
        rw [hFwdHi _ β a₀ b₀ a₁ b₁ hα_le]
        field_simp [hba₁]; ring
      · have hw_gt : (1 - β) * a₀ + β * b₁ < w := not_le.mp h
        dsimp only [inv1D]
        rw [if_neg h]
        have hα_ge : β ≤ β + (w - ((1 - β) * a₀ + β * b₁)) / (b₀ - a₀) := by
          have hpos : 0 < (w - ((1 - β) * a₀ + β * b₁)) / (b₀ - a₀) :=
            div_pos (by linarith) hba₀_pos
          linarith
        rw [hFwdLo _ β a₀ b₀ a₁ b₁ hα_ge]
        field_simp [hba₀]; ring
    have h1D_mono : ∀ {a₀ b₀ a₁ b₁ : ℝ}, a₀ < b₀ → a₁ < b₁ → ∀ β : ℝ,
        StrictMono (fun α => fwd1D α β a₀ b₀ a₁ b₁) := by
      intro a₀ b₀ a₁ b₁ ha hb β x y hxy
      dsimp only
      by_cases hy : y ≤ β
      · rw [hFwdHi x β a₀ b₀ a₁ b₁ (le_trans (le_of_lt hxy) hy), hFwdHi y β a₀ b₀ a₁ b₁ hy]
        nlinarith
      · by_cases hx : β ≤ x
        · rw [hFwdLo x β a₀ b₀ a₁ b₁ hx, hFwdLo y β a₀ b₀ a₁ b₁ (le_trans hx (le_of_lt hxy))]
          nlinarith
        · have hx_lt : x < β := not_le.mp hx
          have hy_gt : β < y := not_le.mp hy
          rw [hFwdHi x β a₀ b₀ a₁ b₁ (le_of_lt hx_lt), hFwdLo y β a₀ b₀ a₁ b₁ (le_of_lt hy_gt)]
          have h1 : (1 - β) * a₀ + (β - x) * a₁ + x * b₁ < (1 - β) * a₀ + β * b₁ := by nlinarith
          have h2 : (1 - β) * a₀ + β * b₁ < (1 - y) * a₀ + (y - β) * b₀ + β * b₁ := by nlinarith
          linarith
    have h1D_at0 : ∀ {β : ℝ} (a₀ b₀ a₁ b₁ : ℝ), 0 ≤ β →
        fwd1D 0 β a₀ b₀ a₁ b₁ = (1 - β) * a₀ + β * a₁ := by
      intro β a₀ b₀ a₁ b₁ hβ
      rw [hFwdHi 0 β a₀ b₀ a₁ b₁ hβ]; ring
    have h1D_at1 : ∀ {β : ℝ} (a₀ b₀ a₁ b₁ : ℝ), β ≤ 1 →
        fwd1D 1 β a₀ b₀ a₁ b₁ = (1 - β) * b₀ + β * b₁ := by
      intro β a₀ b₀ a₁ b₁ hβ
      rw [hFwdLo 1 β a₀ b₀ a₁ b₁ hβ]; ring
    let cStrip : ℝ → ℝ → ℝ × ℝ := fun t r =>
      let β := (16 * r - 3) / 21
      if t ≤ -1 then (1 / 8 + (1 / 2) * (t + 1), r)
      else if t ≤ -(3 / 5) then
        (fwd1D ((5 * t + 5) / 2) β (1 / 8) (3 / 16) (1 / 8) (3 / 2), r)
      else if t ≤ -(1 / 5) then
        (r, -fwd1D ((5 * t + 3) / 2) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2))
      else if t ≤ 1 / 5 then
        (-fwd1D ((5 * t + 1) / 2) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2), -r)
      else if t ≤ 3 / 5 then
        (-r, fwd1D ((5 * t - 1) / 2) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2))
      else if t ≤ 1 then
        (fwd1D ((5 * t - 3) / 2) β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8)), r)
      else (-(1 / 8) + (1 / 2) * (t - 1), r)
    let cStripInv : ℝ → ℝ → ℝ × ℝ := fun w₁ w₂ =>
      let r := max (|w₁|) (|w₂|)
      let β := (16 * r - 3) / 21
      if w₂ = r ∧ 0 ≤ w₁ then
        if w₁ ≤ 1 / 8 then (-1 + 2 * (w₁ - 1 / 8), r)
        else ((2 * inv1D w₁ β (1 / 8) (3 / 16) (1 / 8) (3 / 2) - 5) / 5, r)
      else if w₁ = r then
        ((2 * inv1D (-w₂) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) - 3) / 5, r)
      else if w₂ = -r then
        ((2 * inv1D (-w₁) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) - 1) / 5, r)
      else if w₁ = -r then
        ((2 * inv1D w₂ β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) + 1) / 5, r)
      else
        if -(1 / 8) ≤ w₁ then (1 + 2 * (w₁ + 1 / 8), r)
        else ((2 * inv1D w₁ β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8)) + 3) / 5, r)
    have hStripFormulas : ∀ (t r : ℝ), 3 / 16 ≤ r → r ≤ 3 / 2 →
        let β := (16 * r - 3) / 21
        (t ≤ -1 → cStrip t r = ((1 / 2) * t + 5 / 8, r)) ∧
        (-1 ≤ t → t ≤ -(3 / 5) →
          cStrip t r = (fwd1D ((5 * t + 5) / 2) β (1 / 8) (3 / 16) (1 / 8) (3 / 2), r)) ∧
        (-(3 / 5) ≤ t → t ≤ -(1 / 5) →
          cStrip t r = (r, -fwd1D ((5 * t + 3) / 2) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2))) ∧
        (-(1 / 5) ≤ t → t ≤ 1 / 5 →
          cStrip t r = (-fwd1D ((5 * t + 1) / 2) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2), -r)) ∧
        (1 / 5 ≤ t → t ≤ 3 / 5 →
          cStrip t r = (-r, fwd1D ((5 * t - 1) / 2) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2))) ∧
        (3 / 5 ≤ t → t ≤ 1 →
          cStrip t r = (fwd1D ((5 * t - 3) / 2) β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8)), r)) ∧
        (1 ≤ t → cStrip t r = ((1 / 2) * t - 5 / 8, r)) := by
      intro t r hr_lo hr_hi
      let β := (16 * r - 3) / 21
      have hβ0 : 0 ≤ β := by dsimp [β]; linarith
      have hβ1 : β ≤ 1 := by dsimp [β]; linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ht
        dsimp only [cStrip]; rw [if_pos ht]; ext <;> simp <;> ring
      · intro ht1 ht2
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · dsimp only [cStrip]; rw [if_pos le_rfl]
          rw [show (5 * (-1 : ℝ) + 5) / 2 = 0 by ring, h1D_at0 _ _ _ _ hβ0]
          ext <;> simp <;> ring
        · dsimp only [cStrip]; rw [if_neg (not_le.mpr hgt), if_pos ht2]
      · intro ht1 ht2
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · dsimp only [cStrip]
          rw [if_neg (by norm_num), if_pos le_rfl]
          rw [show (5 * (-(3 / 5 : ℝ)) + 5) / 2 = 1 by ring,
            show (5 * (-(3 / 5 : ℝ)) + 3) / 2 = 0 by ring,
            h1D_at1 _ _ _ _ hβ1, h1D_at0 _ _ _ _ hβ0]
          ext <;> simp [β] <;> ring
        · dsimp only [cStrip]
          rw [if_neg (by linarith), if_neg (not_le.mpr hgt), if_pos ht2]
      · intro ht1 ht2
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · dsimp only [cStrip]
          rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]
          rw [show (5 * (-(1 / 5 : ℝ)) + 3) / 2 = 1 by ring,
            show (5 * (-(1 / 5 : ℝ)) + 1) / 2 = 0 by ring,
            h1D_at1 _ _ _ _ hβ1, h1D_at0 _ _ _ _ hβ0]
          ext <;> simp [β] <;> ring
        · dsimp only [cStrip]
          rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hgt), if_pos ht2]
      · intro ht1 ht2
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · dsimp only [cStrip]
          rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]
          rw [show (5 * (1 / 5 : ℝ) + 1) / 2 = 1 by ring,
            show (5 * (1 / 5 : ℝ) - 1) / 2 = 0 by ring,
            h1D_at1 _ _ _ _ hβ1, h1D_at0 _ _ _ _ hβ0]
          ext <;> simp [β] <;> ring
        · dsimp only [cStrip]
          rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            if_neg (not_le.mpr hgt), if_pos ht2]
      · intro ht1 ht2
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · dsimp only [cStrip]
          rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_pos le_rfl]
          rw [show (5 * (3 / 5 : ℝ) - 1) / 2 = 1 by ring,
            show (5 * (3 / 5 : ℝ) - 3) / 2 = 0 by ring,
            h1D_at1 _ _ _ _ hβ1, h1D_at0 _ _ _ _ hβ0]
          ext <;> simp [β] <;> ring
        · dsimp only [cStrip]
          rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_neg (not_le.mpr hgt), if_pos ht2]
      · intro ht1
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · dsimp only [cStrip]
          rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]
          rw [show (5 * (1 : ℝ) - 3) / 2 = 1 by ring, h1D_at1 _ _ _ _ hβ1]
          ext <;> simp <;> ring
        · dsimp only [cStrip]
          rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hgt)]
          ext <;> simp <;> ring
    let Φ_core : R3 → R3 := fun p =>
      let w := cStrip (p 0) (p 1)
      BraidClosure.mkR3 w.1 w.2 (p 2)
    let boxCell : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PolyCell3 := fun a₀ b₀ a₁ b₁ a₂ b₂ =>
      [(BraidClosure.mkR3 1 0 0, b₀), (BraidClosure.mkR3 (-1) 0 0, -a₀),
       (BraidClosure.mkR3 0 1 0, b₁), (BraidClosure.mkR3 0 (-1) 0, -a₁),
       (BraidClosure.mkR3 0 0 1, b₂), (BraidClosure.mkR3 0 0 (-1), -a₂)]
    have hBoxMem : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (x : R3),
        x ∈ polyCellSet (boxCell a₀ b₀ a₁ b₁ a₂ b₂) ↔
          a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂ := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ x
      simp only [polyCellSet, boxCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hInnerMkR3]
      constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hv0_ne : BraidClosure.mkR3 1 0 0 ≠ 0 := by
      intro h; have : (BraidClosure.mkR3 1 0 0) 0 = (0 : R3) 0 := congrArg (fun z => z 0) h
      change (1 : ℝ) = 0 at this; norm_num at this
    have hvDiag_ne : BraidClosure.mkR3 105 (-32) 0 ≠ 0 := by
      intro h; have : (BraidClosure.mkR3 105 (-32) 0) 0 = (0 : R3) 0 := congrArg (fun z => z 0) h
      change (105 : ℝ) = 0 at this; norm_num at this
    have hSepCoord0 : ∀ {S₁ S₂ : Set R3} (c : ℝ),
        (∀ x ∈ S₁, x 0 ≤ c) → (∀ x ∈ S₂, c ≤ x 0) → Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ c h1 h2
      refine hSepDisj (BraidClosure.mkR3 1 0 0) c hv0_ne ?_ ?_
      · intro x hx; rw [hInnerMkR3]; linarith [h1 x hx]
      · intro x hx; rw [hInnerMkR3]; linarith [h2 x hx]
    have hCorePA : ∀ (r_lo r_hi Z : ℝ),
        3 / 16 ≤ r_lo → r_lo < r_hi → r_hi ≤ 3 / 2 → 0 < Z →
        IsPiecewiseAffineMapOn
          {p : R3 | -(9 / 8) ≤ p 0 ∧ p 0 ≤ 9 / 8 ∧ r_lo ≤ p 1 ∧ p 1 ≤ r_hi ∧ -Z ≤ p 2 ∧ p 2 ≤ Z}
          Φ_core := by
      intro r_lo r_hi Z hr_lo hr_lt hr_hi hZ
      let r_mid := (r_lo + r_hi) / 2
      have hrm_gt : 3 / 16 < r_mid := by dsimp [r_mid]; linarith
      have hrm_lt : r_mid < 3 / 2 := by dsimp [r_mid]; linarith
      let β_mid := (16 * r_mid - 3) / 21
      have hβm_pos : 0 < β_mid := by dsimp [β_mid]; linarith
      have hβm_lt1 : β_mid < 1 := by dsimp [β_mid]; linarith
      let cellHi : ℝ → PolyCell3 := fun u_m =>
        (BraidClosure.mkR3 105 (-32) 0, 105 * u_m - 6) :: boxCell u_m (u_m + 2 / 5) r_lo r_hi (-Z) Z
      let cellLo : ℝ → PolyCell3 := fun u_m =>
        (BraidClosure.mkR3 (-105) 32 0, 6 - 105 * u_m) :: boxCell u_m (u_m + 2 / 5) r_lo r_hi (-Z) Z
      have hCellHiMem : ∀ (u_m : ℝ) (p : R3), p ∈ polyCellSet (cellHi u_m) ↔
          u_m ≤ p 0 ∧ p 0 ≤ u_m + 2 / 5 ∧ r_lo ≤ p 1 ∧ p 1 ≤ r_hi ∧ -Z ≤ p 2 ∧ p 2 ≤ Z ∧
          (5 * (p 0 - u_m)) / 2 ≤ (16 * p 1 - 3) / 21 := by
        intro u_m p
        have hCons : polyCellSet (cellHi u_m) =
            {x : R3 | inner ℝ (BraidClosure.mkR3 105 (-32) 0) x ≤ 105 * u_m - 6} ∩
              polyCellSet (boxCell u_m (u_m + 2 / 5) r_lo r_hi (-Z) Z) := by
          ext x; simp [polyCellSet, cellHi]
        rw [hCons, Set.mem_inter_iff, Set.mem_ofPred_eq, hInnerMkR3, hBoxMem]
        constructor
        · rintro ⟨hd, b1, b2, b3, b4, b5, b6⟩
          exact ⟨b1, b2, b3, b4, b5, b6, by linarith⟩
        · rintro ⟨b1, b2, b3, b4, b5, b6, hd⟩
          exact ⟨by linarith, b1, b2, b3, b4, b5, b6⟩
      have hCellLoMem : ∀ (u_m : ℝ) (p : R3), p ∈ polyCellSet (cellLo u_m) ↔
          u_m ≤ p 0 ∧ p 0 ≤ u_m + 2 / 5 ∧ r_lo ≤ p 1 ∧ p 1 ≤ r_hi ∧ -Z ≤ p 2 ∧ p 2 ≤ Z ∧
          (16 * p 1 - 3) / 21 ≤ (5 * (p 0 - u_m)) / 2 := by
        intro u_m p
        have hCons : polyCellSet (cellLo u_m) =
            {x : R3 | inner ℝ (BraidClosure.mkR3 (-105) 32 0) x ≤ 6 - 105 * u_m} ∩
              polyCellSet (boxCell u_m (u_m + 2 / 5) r_lo r_hi (-Z) Z) := by
          ext x; simp [polyCellSet, cellLo]
        rw [hCons, Set.mem_inter_iff, Set.mem_ofPred_eq, hInnerMkR3, hBoxMem]
        constructor
        · rintro ⟨hd, b1, b2, b3, b4, b5, b6⟩
          exact ⟨b1, b2, b3, b4, b5, b6, by linarith⟩
        · rintro ⟨b1, b2, b3, b4, b5, b6, hd⟩
          exact ⟨by linarith, b1, b2, b3, b4, b5, b6⟩
      have hCellHiInt : ∀ u_m : ℝ, (interior (polyCellSet (cellHi u_m))).Nonempty := by
        intro u_m
        let p₀ := BraidClosure.mkR3 (u_m + (1 / 5) * β_mid) r_mid 0
        refine ⟨p₀, hStrictCellInt _ p₀ ?_⟩
        simp only [cellHi, boxCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInnerMkR3]
        have hp0 : p₀ 0 = u_m + (1 / 5) * β_mid := rfl
        have hp1 : p₀ 1 = r_mid := rfl
        have hp2 : p₀ 2 = 0 := rfl
        rw [hp0, hp1, hp2]
        exact ⟨by dsimp [β_mid]; linarith, by linarith, by linarith,
          by dsimp [r_mid]; linarith, by dsimp [r_mid]; linarith, by linarith, by linarith⟩
      have hCellLoInt : ∀ u_m : ℝ, (interior (polyCellSet (cellLo u_m))).Nonempty := by
        intro u_m
        let p₀ := BraidClosure.mkR3 (u_m + (1 + β_mid) / 5) r_mid 0
        refine ⟨p₀, hStrictCellInt _ p₀ ?_⟩
        simp only [cellLo, boxCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInnerMkR3]
        have hp0 : p₀ 0 = u_m + (1 + β_mid) / 5 := rfl
        have hp1 : p₀ 1 = r_mid := rfl
        have hp2 : p₀ 2 = 0 := rfl
        rw [hp0, hp1, hp2]
        exact ⟨by dsimp [β_mid]; linarith, by linarith, by linarith,
          by dsimp [r_mid]; linarith, by dsimp [r_mid]; linarith, by linarith, by linarith⟩
      have hBoxIntSimple : ∀ a₀ b₀ : ℝ, a₀ < b₀ →
          (interior (polyCellSet (boxCell a₀ b₀ r_lo r_hi (-Z) Z))).Nonempty := by
        intro a₀ b₀ hab
        let p₀ := BraidClosure.mkR3 ((a₀ + b₀) / 2) r_mid 0
        refine ⟨p₀, hStrictCellInt _ p₀ ?_⟩
        simp only [boxCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInnerMkR3]
        have hp0 : p₀ 0 = (a₀ + b₀) / 2 := rfl
        have hp1 : p₀ 1 = r_mid := rfl
        have hp2 : p₀ 2 = 0 := rfl
        rw [hp0, hp1, hp2]
        exact ⟨by linarith, by linarith, by dsimp [r_mid]; linarith,
          by dsimp [r_mid]; linarith, by linarith, by linarith⟩
      have hStripUnion : ∀ u_m : ℝ,
          polyCellSet (cellHi u_m) ∪ polyCellSet (cellLo u_m) =
            polyCellSet (boxCell u_m (u_m + 2 / 5) r_lo r_hi (-Z) Z) := by
        intro u_m; ext p
        rw [Set.mem_union, hCellHiMem, hCellLoMem, hBoxMem]
        constructor
        · rintro (h | h) <;> exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
        · rintro ⟨b1, b2, b3, b4, b5, b6⟩
          rcases le_total ((5 * (p 0 - u_m)) / 2) ((16 * p 1 - 3) / 21) with h | h
          · exact Or.inl ⟨b1, b2, b3, b4, b5, b6, h⟩
          · exact Or.inr ⟨b1, b2, b3, b4, b5, b6, h⟩
      have hStripDisj : ∀ u_m : ℝ,
          Disjoint (interior (polyCellSet (cellHi u_m))) (interior (polyCellSet (cellLo u_m))) := by
        intro u_m
        refine hSepDisj (BraidClosure.mkR3 105 (-32) 0) (105 * u_m - 6) hvDiag_ne ?_ ?_
        · intro p hp; rw [hInnerMkR3]; linarith [((hCellHiMem u_m p).mp hp).2.2.2.2.2.2]
        · intro p hp; rw [hInnerMkR3]; linarith [((hCellLoMem u_m p).mp hp).2.2.2.2.2.2]
      let B_endL := boxCell (-(9 / 8)) (-1) r_lo r_hi (-Z) Z
      let B_endR := boxCell 1 (9 / 8) r_lo r_hi (-Z) Z
      have hPA_0 : IsPiecewiseAffineMapOn (polyCellSet B_endL) Φ_core := by
        refine hSinglePA B_endL (mkAffXY (1 / 2) 0 (5 / 8) 0 1 0)
          (hBoxIntSimple _ _ (by norm_num)) ?_
        intro p hp
        rcases (hBoxMem _ _ _ _ _ _ p).mp hp with ⟨_, ht2, hr1, hr2, _, _⟩
        rw [hMkAffXYEval]
        dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).1 ht2]
        simp
      have hPA_11 : IsPiecewiseAffineMapOn (polyCellSet B_endR) Φ_core := by
        refine hSinglePA B_endR (mkAffXY (1 / 2) 0 (-(5 / 8)) 0 1 0)
          (hBoxIntSimple _ _ (by norm_num)) ?_
        intro p hp
        rcases (hBoxMem _ _ _ _ _ _ p).mp hp with ⟨ht1, _, hr1, hr2, _, _⟩
        rw [hMkAffXYEval]
        dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.2.2.2.2 ht1]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_1 : IsPiecewiseAffineMapOn (polyCellSet (cellHi (-1))) Φ_core := by
        refine hSinglePA _ (mkAffXY (55 / 16) 0 (57 / 16) 0 1 0) (hCellHiInt (-1)) ?_
        intro p hp
        rcases (hCellHiMem (-1) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.1 ht1
          (by linarith),
          hFwdHi _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_2 : IsPiecewiseAffineMapOn (polyCellSet (cellLo (-1))) Φ_core := by
        refine hSinglePA _ (mkAffXY (5 / 32) 1 (3 / 32) 0 1 0) (hCellLoInt (-1)) ?_
        intro p hp
        rcases (hCellLoMem (-1) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.1 ht1
          (by linarith),
          hFwdLo _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_3 : IsPiecewiseAffineMapOn (polyCellSet (cellHi (-(3 / 5)))) Φ_core := by
        refine hSinglePA _ (mkAffXY 0 1 0 (-(15 / 2)) 1 (-(9 / 2))) (hCellHiInt (-(3 / 5))) ?_
        intro p hp
        rcases (hCellHiMem (-(3 / 5)) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.1 ht1
          (by linarith),
          hFwdHi _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_4 : IsPiecewiseAffineMapOn (polyCellSet (cellLo (-(3 / 5)))) Φ_core := by
        refine hSinglePA _ (mkAffXY 0 1 0 (-(15 / 16)) (-1) (-(3 / 16))) (hCellLoInt (-(3 / 5))) ?_
        intro p hp
        rcases (hCellLoMem (-(3 / 5)) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.1 ht1
          (by linarith),
          hFwdLo _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_5 : IsPiecewiseAffineMapOn (polyCellSet (cellHi (-(1 / 5)))) Φ_core := by
        refine hSinglePA _ (mkAffXY (-(15 / 2)) 1 (-(3 / 2)) 0 (-1) 0) (hCellHiInt (-(1 / 5))) ?_
        intro p hp
        rcases (hCellHiMem (-(1 / 5)) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.2.1 ht1
          (by linarith),
          hFwdHi _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_6 : IsPiecewiseAffineMapOn (polyCellSet (cellLo (-(1 / 5)))) Φ_core := by
        refine hSinglePA _ (mkAffXY (-(15 / 16)) (-1) (3 / 16) 0 (-1) 0) (hCellLoInt (-(1 / 5))) ?_
        intro p hp
        rcases (hCellLoMem (-(1 / 5)) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.2.1 ht1
          (by linarith),
          hFwdLo _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_7 : IsPiecewiseAffineMapOn (polyCellSet (cellHi (1 / 5))) Φ_core := by
        refine hSinglePA _ (mkAffXY 0 (-1) 0 (15 / 2) (-1) (-(3 / 2))) (hCellHiInt (1 / 5)) ?_
        intro p hp
        rcases (hCellHiMem (1 / 5) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.2.2.1 ht1
          (by linarith),
          hFwdHi _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_8 : IsPiecewiseAffineMapOn (polyCellSet (cellLo (1 / 5))) Φ_core := by
        refine hSinglePA _ (mkAffXY 0 (-1) 0 (15 / 16) 1 (-(9 / 16))) (hCellLoInt (1 / 5)) ?_
        intro p hp
        rcases (hCellLoMem (1 / 5) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.2.2.1 ht1
          (by linarith),
          hFwdLo _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_9 : IsPiecewiseAffineMapOn (polyCellSet (cellHi (3 / 5))) Φ_core := by
        refine hSinglePA _ (mkAffXY (55 / 16) (-1) (-(33 / 16)) 0 1 0) (hCellHiInt (3 / 5)) ?_
        intro p hp
        rcases (hCellHiMem (3 / 5) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.2.2.2.1 ht1
          (by linarith),
          hFwdHi _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      have hPA_10 : IsPiecewiseAffineMapOn (polyCellSet (cellLo (3 / 5))) Φ_core := by
        refine hSinglePA _ (mkAffXY (5 / 32) 0 (-(9 / 32)) 0 1 0) (hCellLoInt (3 / 5)) ?_
        intro p hp
        rcases (hCellLoMem (3 / 5) p).mp hp with ⟨ht1, ht2, hr1, hr2, _, _, hd⟩
        rw [hMkAffXYEval]; dsimp only [Φ_core]
        rw [(hStripFormulas (p 0) (p 1) (le_trans hr_lo hr1) (le_trans hr2 hr_hi)).2.2.2.2.2.1 ht1
          (by linarith),
          hFwdLo _ _ _ _ _ _ (by linarith [hd])]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      let B_s0 := boxCell (-1) (-1 + 2 / 5) r_lo r_hi (-Z) Z
      let B_s1 := boxCell (-(3 / 5)) (-(3 / 5) + 2 / 5) r_lo r_hi (-Z) Z
      let B_s2 := boxCell (-(1 / 5)) (-(1 / 5) + 2 / 5) r_lo r_hi (-Z) Z
      let B_s3 := boxCell (1 / 5) (1 / 5 + 2 / 5) r_lo r_hi (-Z) Z
      let B_s4 := boxCell (3 / 5) (3 / 5 + 2 / 5) r_lo r_hi (-Z) Z
      have hPA_s0 : IsPiecewiseAffineMapOn (polyCellSet B_s0) Φ_core := by
        rw [← hStripUnion (-1)]
        exact hUnionPA (hPolyClosed _) (hPolyClosed _) (hStripDisj (-1)) hPA_1 hPA_2
      have hPA_s1 : IsPiecewiseAffineMapOn (polyCellSet B_s1) Φ_core := by
        rw [← hStripUnion (-(3 / 5))]
        exact hUnionPA (hPolyClosed _) (hPolyClosed _) (hStripDisj (-(3 / 5))) hPA_3 hPA_4
      have hPA_s2 : IsPiecewiseAffineMapOn (polyCellSet B_s2) Φ_core := by
        rw [← hStripUnion (-(1 / 5))]
        exact hUnionPA (hPolyClosed _) (hPolyClosed _) (hStripDisj (-(1 / 5))) hPA_5 hPA_6
      have hPA_s3 : IsPiecewiseAffineMapOn (polyCellSet B_s3) Φ_core := by
        rw [← hStripUnion (1 / 5)]
        exact hUnionPA (hPolyClosed _) (hPolyClosed _) (hStripDisj (1 / 5)) hPA_7 hPA_8
      have hPA_s4 : IsPiecewiseAffineMapOn (polyCellSet B_s4) Φ_core := by
        rw [← hStripUnion (3 / 5)]
        exact hUnionPA (hPolyClosed _) (hPolyClosed _) (hStripDisj (3 / 5)) hPA_9 hPA_10
      have hAdjBoxPA : ∀ (a b c : ℝ), a < b → b < c →
          IsPiecewiseAffineMapOn (polyCellSet (boxCell a b r_lo r_hi (-Z) Z)) Φ_core →
          IsPiecewiseAffineMapOn (polyCellSet (boxCell b c r_lo r_hi (-Z) Z)) Φ_core →
          IsPiecewiseAffineMapOn (polyCellSet (boxCell a c r_lo r_hi (-Z) Z)) Φ_core := by
        intro a b c hab hbc hPA_l hPA_r
        have hEq : polyCellSet (boxCell a c r_lo r_hi (-Z) Z) =
            polyCellSet (boxCell a b r_lo r_hi (-Z) Z) ∪
              polyCellSet (boxCell b c r_lo r_hi (-Z) Z) := by
          ext p; rw [Set.mem_union, hBoxMem, hBoxMem, hBoxMem]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, h6⟩
            rcases le_total (p 0) b with h | h
            · exact Or.inl ⟨h1, h, h3, h4, h5, h6⟩
            · exact Or.inr ⟨h, h2, h3, h4, h5, h6⟩
          · rintro (h | h)
            · exact ⟨h.1, by linarith [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
            · exact ⟨by linarith [h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        rw [hEq]
        refine hUnionPA (hPolyClosed _) (hPolyClosed _) (hSepCoord0 b ?_ ?_) hPA_l hPA_r
        · intro p hp; exact ((hBoxMem _ _ _ _ _ _ p).mp hp).2.1
        · intro p hp; exact ((hBoxMem _ _ _ _ _ _ p).mp hp).1
      have hEq_s0 : B_s0 = boxCell (-1) (-(3 / 5)) r_lo r_hi (-Z) Z := by dsimp [B_s0]; norm_num
      have hEq_s1 : B_s1 = boxCell (-(3 / 5)) (-(1 / 5)) r_lo r_hi (-Z) Z := by dsimp [B_s1]; norm_num
      have hEq_s2 : B_s2 = boxCell (-(1 / 5)) (1 / 5) r_lo r_hi (-Z) Z := by dsimp [B_s2]; norm_num
      have hEq_s3 : B_s3 = boxCell (1 / 5) (3 / 5) r_lo r_hi (-Z) Z := by dsimp [B_s3]; norm_num
      have hEq_s4 : B_s4 = boxCell (3 / 5) 1 r_lo r_hi (-Z) Z := by dsimp [B_s4]; norm_num
      rw [hEq_s0] at hPA_s0
      rw [hEq_s1] at hPA_s1
      rw [hEq_s2] at hPA_s2
      rw [hEq_s3] at hPA_s3
      rw [hEq_s4] at hPA_s4
      have hPA_u0 := hAdjBoxPA (-(9 / 8)) (-1) (-(3 / 5)) (by norm_num) (by norm_num) hPA_0 hPA_s0
      have hPA_u1 := hAdjBoxPA (-(9 / 8)) (-(3 / 5)) (-(1 / 5)) (by norm_num) (by norm_num) hPA_u0 hPA_s1
      have hPA_u2 := hAdjBoxPA (-(9 / 8)) (-(1 / 5)) (1 / 5) (by norm_num) (by norm_num) hPA_u1 hPA_s2
      have hPA_u3 := hAdjBoxPA (-(9 / 8)) (1 / 5) (3 / 5) (by norm_num) (by norm_num) hPA_u2 hPA_s3
      have hPA_u4 := hAdjBoxPA (-(9 / 8)) (3 / 5) 1 (by norm_num) (by norm_num) hPA_u3 hPA_s4
      have hPA_all := hAdjBoxPA (-(9 / 8)) 1 (9 / 8) (by norm_num) (by norm_num) hPA_u4 hPA_11
      have hDomEq :
          {p : R3 | -(9 / 8) ≤ p 0 ∧ p 0 ≤ 9 / 8 ∧ r_lo ≤ p 1 ∧ p 1 ≤ r_hi ∧ -Z ≤ p 2 ∧ p 2 ≤ Z} =
            polyCellSet (boxCell (-(9 / 8)) (9 / 8) r_lo r_hi (-Z) Z) := by
        ext p; rw [Set.mem_ofPred_eq, hBoxMem]
      rwa [hDomEq]
    have h2DBij : ∀ (t r : ℝ), -(9 / 8) ≤ t → t ≤ 9 / 8 → 3 / 16 ≤ r → r ≤ 3 / 2 →
        let w := cStrip t r
        max (|w.1|) (|w.2|) = r ∧
        cStripInv w.1 w.2 = (t, r) ∧
        (|t| ≤ 1 ↔ (1 / 8 ≤ |w.1| ∨ w.2 ≤ 0)) ∧
        (|t| < 1 ↔ (1 / 8 < |w.1| ∨ w.2 < 0)) := by
      intro t r ht_lo ht_hi hr_lo hr_hi
      let β := (16 * r - 3) / 21
      have hβ0 : 0 ≤ β := by dsimp [β]; linarith
      have hβ1 : β ≤ 1 := by dsimp [β]; linarith
      have hr_pos : 0 < r := by linarith
      have hEnd_sym_0 : fwd1D 0 β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) = -r := by
        rw [h1D_at0 _ _ _ _ hβ0]; dsimp [β]; ring
      have hEnd_sym_1 : fwd1D 1 β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) = r := by
        rw [h1D_at1 _ _ _ _ hβ1]; dsimp [β]; ring
      have hEnd_q0_0 : fwd1D 0 β (1 / 8) (3 / 16) (1 / 8) (3 / 2) = 1 / 8 := by
        rw [h1D_at0 _ _ _ _ hβ0]; ring
      have hEnd_q0_1 : fwd1D 1 β (1 / 8) (3 / 16) (1 / 8) (3 / 2) = r := by
        rw [h1D_at1 _ _ _ _ hβ1]; dsimp [β]; ring
      have hEnd_q4_0 : fwd1D 0 β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8)) = -r := by
        rw [h1D_at0 _ _ _ _ hβ0]; dsimp [β]; ring
      have hEnd_q4_1 : fwd1D 1 β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8)) = -(1 / 8) := by
        rw [h1D_at1 _ _ _ _ hβ1]; ring
      have hMono_sym := h1D_mono (show -(3 / 16 : ℝ) < 3 / 16 by norm_num)
        (show -(3 / 2 : ℝ) < 3 / 2 by norm_num) β
      have hMono_q0 := h1D_mono (show (1 / 8 : ℝ) < 3 / 16 by norm_num)
        (show (1 / 8 : ℝ) < 3 / 2 by norm_num) β
      have hMono_q4 := h1D_mono (show -(3 / 16 : ℝ) < -(1 / 8) by norm_num)
        (show -(3 / 2 : ℝ) < -(1 / 8) by norm_num) β
      by_cases hs0 : t ≤ -1
      · dsimp only [cStrip]; rw [if_pos hs0]
        let w₁ := 1 / 8 + (1 / 2) * (t + 1)
        have hw₁_lo : 1 / 16 ≤ w₁ := by dsimp [w₁]; linarith
        have hw₁_hi : w₁ ≤ 1 / 8 := by dsimp [w₁]; linarith
        have hw₁_nn : 0 ≤ w₁ := by linarith
        have hmax : max (|w₁|) (|r|) = r := by
          rw [abs_of_nonneg hw₁_nn, abs_of_pos hr_pos, max_eq_right (by linarith)]
        refine ⟨hmax, ?_, ?_, ?_⟩
        · dsimp only [cStripInv]
          rw [hmax, if_pos ⟨rfl, hw₁_nn⟩, if_pos hw₁_hi]
          ext <;> simp
        · rw [abs_of_nonneg hw₁_nn]
          constructor
          · intro ht_abs
            have ht_eq : t = -1 := by linarith [(abs_le.mp ht_abs).1]
            exact Or.inl (by dsimp [w₁]; linarith)
          · rintro (h1 | h2)
            · have ht_eq : t = -1 := by dsimp [w₁] at h1; linarith
              rw [ht_eq]; norm_num
            · linarith
        · rw [abs_of_nonneg hw₁_nn]
          constructor
          · intro ht_lt; linarith [(abs_lt.mp ht_lt).1]
          · rintro (h1 | h2) <;> linarith
      · by_cases hs1 : t ≤ -(3 / 5)
        · have ht_gt : -1 < t := not_le.mp hs0
          dsimp only [cStrip]; rw [if_neg hs0, if_pos hs1]
          let α := (5 * t + 5) / 2
          have hα0 : 0 < α := by dsimp [α]; linarith
          have hα1 : α ≤ 1 := by dsimp [α]; linarith
          let w₁ := fwd1D α β (1 / 8) (3 / 16) (1 / 8) (3 / 2)
          have hw₁_gt : 1 / 8 < w₁ := by rw [← hEnd_q0_0]; exact hMono_q0 hα0
          have hw₁_le : w₁ ≤ r := by rw [← hEnd_q0_1]; exact hMono_q0.monotone hα1
          have hw₁_nn : 0 ≤ w₁ := by linarith
          have hmax : max (|w₁|) (|r|) = r := by
            rw [abs_of_nonneg hw₁_nn, abs_of_pos hr_pos, max_eq_right hw₁_le]
          refine ⟨hmax, ?_, ?_, ?_⟩
          · dsimp only [cStripInv]
            rw [hmax, if_pos ⟨rfl, hw₁_nn⟩, if_neg (not_le.mpr hw₁_gt)]
            change ((2 * inv1D w₁ β (1 / 8) (3 / 16) (1 / 8) (3 / 2) - 5) / 5, r) = (t, r)
            rw [h1D_left (by norm_num) (by norm_num) α β]
            ext <;> simp [α] <;> ring
          · rw [abs_of_nonneg hw₁_nn]
            exact ⟨fun _ => Or.inl (le_of_lt hw₁_gt), fun _ => abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · rw [abs_of_nonneg hw₁_nn]
            exact ⟨fun _ => Or.inl hw₁_gt, fun _ => abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · by_cases hs2 : t ≤ -(1 / 5)
          · have ht_gt : -(3 / 5) < t := not_le.mp hs1
            dsimp only [cStrip]; rw [if_neg hs0, if_neg hs1, if_pos hs2]
            let α := (5 * t + 3) / 2
            have hα0 : 0 < α := by dsimp [α]; linarith
            have hα1 : α ≤ 1 := by dsimp [α]; linarith
            let u := fwd1D α β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2)
            have hu_gt : -r < u := by rw [← hEnd_sym_0]; exact hMono_sym hα0
            have hu_le : u ≤ r := by rw [← hEnd_sym_1]; exact hMono_sym.monotone hα1
            let w₂ := -u
            have hw₂_abs : |w₂| ≤ r := abs_le.mpr ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩
            have hmax : max (|r|) (|w₂|) = r := by
              rw [abs_of_pos hr_pos, max_eq_left hw₂_abs]
            have hw₂_ne_r : ¬ (w₂ = r ∧ 0 ≤ r) := by
              rintro ⟨heq, _⟩; dsimp [w₂] at heq; linarith
            refine ⟨hmax, ?_, ?_, ?_⟩
            · dsimp only [cStripInv]
              rw [hmax, if_neg hw₂_ne_r, if_pos rfl]
              change ((2 * inv1D (-w₂) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) - 3) / 5, r) = (t, r)
              rw [show -w₂ = u by ring, h1D_left (by norm_num) (by norm_num) α β]
              ext <;> simp [α] <;> ring
            · rw [abs_of_pos hr_pos]
              exact ⟨fun _ => Or.inl (by linarith), fun _ => abs_le.mpr ⟨by linarith, by linarith⟩⟩
            · rw [abs_of_pos hr_pos]
              exact ⟨fun _ => Or.inl (by linarith), fun _ => abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · by_cases hs3 : t ≤ 1 / 5
            · have ht_gt : -(1 / 5) < t := not_le.mp hs2
              dsimp only [cStrip]; rw [if_neg hs0, if_neg hs1, if_neg hs2, if_pos hs3]
              let α := (5 * t + 1) / 2
              have hα0 : 0 < α := by dsimp [α]; linarith
              have hα1 : α ≤ 1 := by dsimp [α]; linarith
              let u := fwd1D α β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2)
              have hu_gt : -r < u := by rw [← hEnd_sym_0]; exact hMono_sym hα0
              have hu_le : u ≤ r := by rw [← hEnd_sym_1]; exact hMono_sym.monotone hα1
              let w₁ := -u
              have hw₁_abs : |w₁| ≤ r := abs_le.mpr ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩
              have hmax : max (|w₁|) (|-r|) = r := by
                have hr_abs : |-r| = r := by rw [abs_neg, abs_of_pos hr_pos]
                rw [hr_abs, max_eq_right hw₁_abs]
              have hc1 : ¬ (-r = r ∧ 0 ≤ w₁) := by rintro ⟨h, _⟩; linarith
              have hc2 : w₁ ≠ r := by dsimp [w₁]; linarith
              refine ⟨hmax, ?_, ?_, ?_⟩
              · dsimp only [cStripInv]
                rw [hmax, if_neg hc1, if_neg hc2, if_pos rfl]
                change ((2 * inv1D (-w₁) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) - 1) / 5, r) = (t, r)
                rw [show -w₁ = u by ring, h1D_left (by norm_num) (by norm_num) α β]
                ext <;> simp [α] <;> ring
              · exact ⟨fun _ => Or.inr (by linarith), fun _ => abs_le.mpr ⟨by linarith, by linarith⟩⟩
              · exact ⟨fun _ => Or.inr (by linarith), fun _ => abs_lt.mpr ⟨by linarith, by linarith⟩⟩
            · by_cases hs4 : t ≤ 3 / 5
              · have ht_gt : 1 / 5 < t := not_le.mp hs3
                dsimp only [cStrip]; rw [if_neg hs0, if_neg hs1, if_neg hs2, if_neg hs3, if_pos hs4]
                let α := (5 * t - 1) / 2
                have hα0 : 0 < α := by dsimp [α]; linarith
                have hα1 : α ≤ 1 := by dsimp [α]; linarith
                let w₂ := fwd1D α β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2)
                have hw₂_gt : -r < w₂ := by rw [← hEnd_sym_0]; exact hMono_sym hα0
                have hw₂_le : w₂ ≤ r := by rw [← hEnd_sym_1]; exact hMono_sym.monotone hα1
                have hw₂_abs : |w₂| ≤ r := abs_le.mpr ⟨le_of_lt hw₂_gt, hw₂_le⟩
                have hmax : max (|-r|) (|w₂|) = r := by
                  rw [abs_neg, abs_of_pos hr_pos, max_eq_left hw₂_abs]
                have hc1 : ¬ (w₂ = r ∧ 0 ≤ -r) := by rintro ⟨_, h⟩; linarith
                have hc2 : -r ≠ r := by linarith
                have hc3 : w₂ ≠ -r := by linarith
                refine ⟨hmax, ?_, ?_, ?_⟩
                · dsimp only [cStripInv]
                  rw [hmax, if_neg hc1, if_neg hc2, if_neg hc3, if_pos rfl]
                  change ((2 * inv1D w₂ β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) + 1) / 5, r) = (t, r)
                  rw [h1D_left (by norm_num) (by norm_num) α β]
                  ext <;> simp [α] <;> ring
                · rw [abs_neg, abs_of_pos hr_pos]
                  exact ⟨fun _ => Or.inl (by linarith), fun _ => abs_le.mpr ⟨by linarith, by linarith⟩⟩
                · rw [abs_neg, abs_of_pos hr_pos]
                  exact ⟨fun _ => Or.inl (by linarith), fun _ => abs_lt.mpr ⟨by linarith, by linarith⟩⟩
              · by_cases hs5 : t ≤ 1
                · have ht_gt : 3 / 5 < t := not_le.mp hs4
                  dsimp only [cStrip]
                  rw [if_neg hs0, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4, if_pos hs5]
                  let α := (5 * t - 3) / 2
                  have hα0 : 0 < α := by dsimp [α]; linarith
                  have hα1 : α ≤ 1 := by dsimp [α]; linarith
                  let w₁ := fwd1D α β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8))
                  have hw₁_gt : -r < w₁ := by rw [← hEnd_q4_0]; exact hMono_q4 hα0
                  have hw₁_le : w₁ ≤ -(1 / 8) := by rw [← hEnd_q4_1]; exact hMono_q4.monotone hα1
                  have hw₁_neg : w₁ < 0 := by linarith
                  have hw₁_abs : |w₁| ≤ r := abs_le.mpr ⟨le_of_lt hw₁_gt, by linarith⟩
                  have hmax : max (|w₁|) (|r|) = r := by
                    rw [abs_of_pos hr_pos, max_eq_right hw₁_abs]
                  have hc1 : ¬ (r = r ∧ 0 ≤ w₁) := by rintro ⟨_, h⟩; linarith
                  have hc2 : w₁ ≠ r := by linarith
                  have hc3 : r ≠ -r := by linarith
                  have hc4 : w₁ ≠ -r := by linarith
                  refine ⟨hmax, ?_, ?_, ?_⟩
                  · dsimp only [cStripInv]
                    rw [hmax, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4]
                    rcases eq_or_lt_of_le hs5 with rfl | ht_lt1
                    · have hα_eq1 : α = 1 := by dsimp [α]; ring
                      have hw₁_eq : w₁ = -(1 / 8) := by dsimp [w₁]; rw [hα_eq1, hEnd_q4_1]
                      have hge18 : -(1 / 8) ≤ fwd1D ((5 * 1 - 3) / 2) β (-(3 / 16)) (-(1 / 8))
                          (-(3 / 2)) (-(1 / 8)) := by
                        change -(1 / 8) ≤ w₁; linarith [hw₁_eq]
                      rw [if_pos hge18]
                      change (1 + 2 * (w₁ + 1 / 8), r) = (1, r)
                      rw [hw₁_eq]
                      ext <;> simp
                    · have hα_lt1 : α < 1 := by dsimp [α]; linarith
                      have hw₁_lt : w₁ < -(1 / 8) := by rw [← hEnd_q4_1]; exact hMono_q4 hα_lt1
                      rw [if_neg (not_le.mpr hw₁_lt)]
                      change ((2 * inv1D w₁ β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8)) + 3) / 5, r) = (t, r)
                      rw [h1D_left (by norm_num) (by norm_num) α β]
                      ext <;> simp [α] <;> ring
                  · rw [abs_of_neg hw₁_neg]
                    exact ⟨fun _ => Or.inl (by linarith), fun _ => abs_le.mpr ⟨by linarith, hs5⟩⟩
                  · rw [abs_of_neg hw₁_neg]
                    constructor
                    · intro ht_abs
                      have ht_lt1 : t < 1 := (abs_lt.mp ht_abs).2
                      have hα_lt1 : α < 1 := by dsimp [α]; linarith
                      have hw₁_lt : w₁ < -(1 / 8) := by rw [← hEnd_q4_1]; exact hMono_q4 hα_lt1
                      exact Or.inl (by linarith)
                    · rintro (h1 | h2)
                      · have hw₁_lt : w₁ < -(1 / 8) := by linarith
                        have hα_lt1 : α < 1 := by
                          by_contra hn
                          have hge : 1 ≤ α := not_lt.mp hn
                          have : -(1 / 8) ≤ w₁ := by rw [← hEnd_q4_1]; exact hMono_q4.monotone hge
                          linarith
                        exact abs_lt.mpr ⟨by linarith, by dsimp [α] at hα_lt1; linarith⟩
                      · linarith
                · have ht_gt : 1 < t := not_le.mp hs5
                  dsimp only [cStrip]
                  rw [if_neg hs0, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4, if_neg hs5]
                  let w₁ := -(1 / 8) + (1 / 2) * (t - 1)
                  have hw₁_gt : -(1 / 8) < w₁ := by dsimp [w₁]; linarith
                  have hw₁_hi : w₁ ≤ -(1 / 16) := by dsimp [w₁]; linarith
                  have hw₁_neg : w₁ < 0 := by linarith
                  have hw₁_abs : |w₁| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
                  have hmax : max (|w₁|) (|r|) = r := by
                    rw [abs_of_pos hr_pos, max_eq_right hw₁_abs]
                  have hc1 : ¬ (r = r ∧ 0 ≤ w₁) := by rintro ⟨_, h⟩; linarith
                  have hc2 : w₁ ≠ r := by linarith
                  have hc3 : r ≠ -r := by linarith
                  have hc4 : w₁ ≠ -r := by linarith
                  refine ⟨hmax, ?_, ?_, ?_⟩
                  · dsimp only [cStripInv]
                    rw [hmax, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4,
                      if_pos (le_of_lt hw₁_gt)]
                    ext <;> simp
                  · rw [abs_of_neg hw₁_neg]
                    constructor
                    · intro ht_abs; linarith [(abs_le.mp ht_abs).2]
                    · rintro (h1 | h2) <;> linarith
                  · rw [abs_of_neg hw₁_neg]
                    constructor
                    · intro ht_abs; linarith [(abs_lt.mp ht_abs).2]
                    · rintro (h1 | h2) <;> linarith
    have h2DRight : ∀ (w₁ w₂ : ℝ),
        3 / 16 ≤ max (|w₁|) (|w₂|) → max (|w₁|) (|w₂|) ≤ 3 / 2 → (1 / 8 ≤ |w₁| ∨ w₂ ≤ 0) →
        let tr := cStripInv w₁ w₂
        |tr.1| ≤ 1 ∧ tr.2 = max (|w₁|) (|w₂|) ∧ cStrip tr.1 tr.2 = (w₁, w₂) := by
      intro w₁ w₂ hr_lo₀ hr_hi₀ hC
      let r := max (|w₁|) (|w₂|)
      have hr_lo : 3 / 16 ≤ r := hr_lo₀
      have hr_hi : r ≤ 3 / 2 := hr_hi₀
      have hr_pos : 0 < r := by linarith
      let β := (16 * r - 3) / 21
      have hβ0 : 0 ≤ β := by dsimp [β]; linarith
      have hβ1 : β ≤ 1 := by dsimp [β]; linarith
      have hw₁_abs : |w₁| ≤ r := le_max_left _ _
      have hw₂_abs : |w₂| ≤ r := le_max_right _ _
      have hMono_sym := h1D_mono (show -(3 / 16 : ℝ) < 3 / 16 by norm_num)
        (show -(3 / 2 : ℝ) < 3 / 2 by norm_num) β
      have hMono_q0 := h1D_mono (show (1 / 8 : ℝ) < 3 / 16 by norm_num)
        (show (1 / 8 : ℝ) < 3 / 2 by norm_num) β
      have hMono_q4 := h1D_mono (show -(3 / 16 : ℝ) < -(1 / 8) by norm_num)
        (show -(3 / 2 : ℝ) < -(1 / 8) by norm_num) β
      by_cases hc1 : w₂ = r ∧ 0 ≤ w₁
      · dsimp only [cStripInv]; rw [if_pos hc1]
        have hw₁_ge : 1 / 8 ≤ w₁ := by
          rcases hC with h1 | h2
          · rwa [abs_of_nonneg hc1.2] at h1
          · linarith [hc1.1]
        by_cases hw₁_le18 : w₁ ≤ 1 / 8
        · have hw₁_eq : w₁ = 1 / 8 := le_antisymm hw₁_le18 hw₁_ge
          rw [if_pos hw₁_le18]
          refine ⟨by rw [hw₁_eq]; simp, rfl, ?_⟩
          change cStrip (-1 + 2 * (w₁ - 1 / 8)) r = (w₁, w₂)
          rw [hw₁_eq, show (-1 : ℝ) + 2 * (1 / 8 - 1 / 8) = -1 by ring]
          dsimp only [cStrip]
          rw [if_pos le_rfl, hc1.1]
          ext <;> simp
        · have hw₁_gt18 : 1 / 8 < w₁ := not_le.mp hw₁_le18
          rw [if_neg hw₁_le18]
          let α := inv1D w₁ β (1 / 8) (3 / 16) (1 / 8) (3 / 2)
          have hFwd : fwd1D α β (1 / 8) (3 / 16) (1 / 8) (3 / 2) = w₁ :=
            h1D_right (by norm_num) (by norm_num) w₁ β
          have hα0 : 0 < α := hMono_q0.lt_iff_lt.mp (by rw [hFwd, h1D_at0 _ _ _ _ hβ0]; linarith)
          have hα1 : α ≤ 1 := hMono_q0.le_iff_le.mp
            (by rw [hFwd, h1D_at1 _ _ _ _ hβ1, show (1 - β) * (3 / 16) + β * (3 / 2) = r by dsimp [β]; ring]; exact (abs_le.mp hw₁_abs).2)
          let t := (2 * α - 5) / 5
          have ht_gt : -1 < t := by dsimp [t]; linarith
          have ht_le : t ≤ -(3 / 5) := by dsimp [t]; linarith
          refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl, ?_⟩
          change cStrip t r = (w₁, w₂)
          dsimp only [cStrip]
          rw [if_neg (not_le.mpr ht_gt), if_pos ht_le, show (5 * t + 5) / 2 = α by dsimp [t]; ring,
            hFwd, hc1.1]
      · by_cases hc2 : w₁ = r
        · dsimp only [cStripInv]; rw [if_neg hc1, if_pos hc2]
          have hw₂_ne : w₂ ≠ r := fun h => hc1 ⟨h, by linarith⟩
          have hw₂_lt : w₂ < r := lt_of_le_of_ne (abs_le.mp hw₂_abs).2 hw₂_ne
          have hw₂_ge : -r ≤ w₂ := (abs_le.mp hw₂_abs).1
          let α := inv1D (-w₂) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2)
          have hFwd : fwd1D α β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) = -w₂ :=
            h1D_right (by norm_num) (by norm_num) (-w₂) β
          have hα0 : 0 < α := hMono_sym.lt_iff_lt.mp
            (by rw [hFwd, h1D_at0 _ _ _ _ hβ0, show (1 - β) * (-(3 / 16)) + β * (-(3 / 2)) = -r by dsimp [β]; ring]; linarith)
          have hα1 : α ≤ 1 := hMono_sym.le_iff_le.mp
            (by rw [hFwd, h1D_at1 _ _ _ _ hβ1, show (1 - β) * (3 / 16) + β * (3 / 2) = r by dsimp [β]; ring]; linarith)
          let t := (2 * α - 3) / 5
          have ht_gt : -(3 / 5) < t := by dsimp [t]; linarith
          have ht_le : t ≤ -(1 / 5) := by dsimp [t]; linarith
          refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl, ?_⟩
          change cStrip t r = (w₁, w₂)
          dsimp only [cStrip]
          rw [if_neg (by linarith), if_neg (not_le.mpr ht_gt), if_pos ht_le,
            show (5 * t + 3) / 2 = α by dsimp [t]; ring, hFwd, neg_neg, hc2]
        · by_cases hc3 : w₂ = -r
          · dsimp only [cStripInv]; rw [if_neg hc1, if_neg hc2, if_pos hc3]
            have hw₁_lt : w₁ < r := lt_of_le_of_ne (abs_le.mp hw₁_abs).2 hc2
            have hw₁_ge : -r ≤ w₁ := (abs_le.mp hw₁_abs).1
            let α := inv1D (-w₁) β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2)
            have hFwd : fwd1D α β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) = -w₁ :=
              h1D_right (by norm_num) (by norm_num) (-w₁) β
            have hα0 : 0 < α := hMono_sym.lt_iff_lt.mp
              (by rw [hFwd, h1D_at0 _ _ _ _ hβ0, show (1 - β) * (-(3 / 16)) + β * (-(3 / 2)) = -r by dsimp [β]; ring]; linarith)
            have hα1 : α ≤ 1 := hMono_sym.le_iff_le.mp
              (by rw [hFwd, h1D_at1 _ _ _ _ hβ1, show (1 - β) * (3 / 16) + β * (3 / 2) = r by dsimp [β]; ring]; linarith)
            let t := (2 * α - 1) / 5
            have ht_gt : -(1 / 5) < t := by dsimp [t]; linarith
            have ht_le : t ≤ 1 / 5 := by dsimp [t]; linarith
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl, ?_⟩
            change cStrip t r = (w₁, w₂)
            dsimp only [cStrip]
            rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr ht_gt), if_pos ht_le,
              show (5 * t + 1) / 2 = α by dsimp [t]; ring, hFwd, neg_neg, hc3]
          · by_cases hc4 : w₁ = -r
            · dsimp only [cStripInv]; rw [if_neg hc1, if_neg hc2, if_neg hc3, if_pos hc4]
              have hw₂_gt : -r < w₂ := lt_of_le_of_ne (abs_le.mp hw₂_abs).1 (Ne.symm hc3)
              have hw₂_le : w₂ ≤ r := (abs_le.mp hw₂_abs).2
              let α := inv1D w₂ β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2)
              have hFwd : fwd1D α β (-(3 / 16)) (3 / 16) (-(3 / 2)) (3 / 2) = w₂ :=
                h1D_right (by norm_num) (by norm_num) w₂ β
              have hα0 : 0 < α := hMono_sym.lt_iff_lt.mp
                (by rw [hFwd, h1D_at0 _ _ _ _ hβ0, show (1 - β) * (-(3 / 16)) + β * (-(3 / 2)) = -r by dsimp [β]; ring]; linarith)
              have hα1 : α ≤ 1 := hMono_sym.le_iff_le.mp
                (by rw [hFwd, h1D_at1 _ _ _ _ hβ1, show (1 - β) * (3 / 16) + β * (3 / 2) = r by dsimp [β]; ring]; linarith)
              let t := (2 * α + 1) / 5
              have ht_gt : 1 / 5 < t := by dsimp [t]; linarith
              have ht_le : t ≤ 3 / 5 := by dsimp [t]; linarith
              refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl, ?_⟩
              change cStrip t r = (w₁, w₂)
              dsimp only [cStrip]
              rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
                if_neg (not_le.mpr ht_gt), if_pos ht_le,
                show (5 * t - 1) / 2 = α by dsimp [t]; ring, hFwd, hc4]
            · dsimp only [cStripInv]; rw [if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4]
              have hw₂_eq_r : w₂ = r := by
                rcases max_choice (|w₁|) (|w₂|) with hm | hm
                · rcases abs_choice w₁ with ha | ha
                  · exact absurd (ha.symm.trans hm.symm) hc2
                  · exact absurd (by linarith : w₁ = -r) hc4
                · rcases abs_choice w₂ with ha | ha
                  · exact ha.symm.trans hm.symm
                  · exact absurd (by linarith : w₂ = -r) hc3
              have hw₁_neg : w₁ < 0 := by
                by_contra hn; exact hc1 ⟨hw₂_eq_r, not_lt.mp hn⟩
              have hw₁_le18 : w₁ ≤ -(1 / 8) := by
                rcases hC with h1 | h2
                · rw [abs_of_neg hw₁_neg] at h1; linarith
                · linarith [hw₂_eq_r]
              have hw₁_gt_nr : -r < w₁ := lt_of_le_of_ne (abs_le.mp hw₁_abs).1 (Ne.symm hc4)
              by_cases hw₁_ge18 : -(1 / 8) ≤ w₁
              · have hw₁_eq : w₁ = -(1 / 8) := le_antisymm hw₁_le18 hw₁_ge18
                rw [if_pos hw₁_ge18]
                refine ⟨by rw [hw₁_eq]; simp, rfl, ?_⟩
                change cStrip (1 + 2 * (w₁ + 1 / 8)) r = (w₁, w₂)
                rw [hw₁_eq, show (1 : ℝ) + 2 * (-(1 / 8) + 1 / 8) = 1 by ring,
                  (hStripFormulas 1 r hr_lo hr_hi).2.2.2.2.2.2 le_rfl, hw₂_eq_r]
                ext
                · dsimp; norm_num
                · rfl
              · have hw₁_lt18 : w₁ < -(1 / 8) := not_le.mp hw₁_ge18
                rw [if_neg hw₁_ge18]
                let α := inv1D w₁ β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8))
                have hFwd : fwd1D α β (-(3 / 16)) (-(1 / 8)) (-(3 / 2)) (-(1 / 8)) = w₁ :=
                  h1D_right (by norm_num) (by norm_num) w₁ β
                have hα0 : 0 < α := hMono_q4.lt_iff_lt.mp
                  (by rw [hFwd, h1D_at0 _ _ _ _ hβ0, show (1 - β) * (-(3 / 16)) + β * (-(3 / 2)) = -r by dsimp [β]; ring]; exact hw₁_gt_nr)
                have hα1 : α < 1 := hMono_q4.lt_iff_lt.mp
                  (by rw [hFwd, h1D_at1 _ _ _ _ hβ1]; linarith [hw₁_lt18])
                let t := (2 * α + 3) / 5
                have ht_gt : 3 / 5 < t := by dsimp [t]; linarith
                have ht_le : t ≤ 1 := by dsimp [t]; linarith
                refine ⟨abs_le.mpr ⟨by linarith, ht_le⟩, rfl, ?_⟩
                change cStrip t r = (w₁, w₂)
                dsimp only [cStrip]
                rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
                  if_neg (by linarith), if_neg (not_le.mpr ht_gt), if_pos ht_le,
                  show (5 * t - 3) / 2 = α by dsimp [t]; ring, hFwd, hw₂_eq_r]
    let Φ_C : R3 → R3 := fun x =>
      let cw := cStrip (x 1) ((3 + x 2) / 8)
      BraidClosure.mkR3 (x 0) cw.1 cw.2
    let Φ_lon : R3 → R3 := fun y =>
      let lw := cStrip (y 0) (1 + (1 / 2) * y 1)
      BraidClosure.mkR3 (2 * lw.2) (2 * lw.1) (y 2)
    let Ψ_ball : R3 → R3 := fun x => Φ_lon (Φ_C x)
    let Ψ_ball_inv : R3 → R3 := fun u =>
      let sr := cStripInv ((1 / 2) * u 1) ((1 / 2) * u 0)
      let uc := cStripInv (2 * (sr.2 - 1)) (u 2)
      BraidClosure.mkR3 sr.1 uc.1 (8 * uc.2 - 3)
    let e_C := mkAff3 0 1 0 0 0 0 (1 / 8) (3 / 8) 1 0 0 0
    let e_C_inv := mkAff3 0 0 1 0 1 0 0 0 0 8 0 (-3)
    let π_C := mkAff3 0 0 1 0 1 0 0 0 0 1 0 0
    have he_C : ∀ x : R3, e_C x = BraidClosure.mkR3 (x 1) ((3 + x 2) / 8) (x 0) := by
      intro x; dsimp [e_C]; rw [hMkAff3Eval]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    have hπ_C : ∀ q : R3, π_C q = BraidClosure.mkR3 (q 2) (q 0) (q 1) := by
      intro q; dsimp [π_C]; rw [hMkAff3Eval]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hPA_ΦC : IsPiecewiseAffineMapOn (closedCube3 (9 / 8)) Φ_C := by
      have hPA_sub : IsPiecewiseAffineMapOn (closedCube3 (9 / 8))
          (fun x => π_C (Φ_core (e_C x))) := by
        refine hPullbackAffHomeo e_C e_C_inv π_C ?_ ?_ ?_
          (hCorePA (15 / 64) (33 / 64) (9 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        · intro x; rw [he_C x]; dsimp [e_C_inv]; rw [hMkAff3Eval]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        · intro y; rw [he_C (e_C_inv y)]; dsimp [e_C_inv]; rw [hMkAff3Eval]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        · ext x
          simp only [closedCube3, Set.mem_preimage, Set.mem_ofPred_eq, he_C]
          have he0 : (BraidClosure.mkR3 (x 1) ((3 + x 2) / 8) (x 0)) 0 = x 1 := rfl
          have he1 : (BraidClosure.mkR3 (x 1) ((3 + x 2) / 8) (x 0)) 1 = (3 + x 2) / 8 := rfl
          have he2 : (BraidClosure.mkR3 (x 1) ((3 + x 2) / 8) (x 0)) 2 = x 0 := rfl
          rw [he0, he1, he2]
          constructor
          · intro hx
            rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
            rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
            rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
            exact ⟨h1a, h1b, by linarith, by linarith, h0a, h0b⟩
          · rintro ⟨h1a, h1b, h2a, h2b, h0a, h0b⟩ i
            fin_cases i
            · exact abs_le.mpr ⟨h0a, h0b⟩
            · exact abs_le.mpr ⟨h1a, h1b⟩
            · change |x 2| ≤ 9 / 8
              exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hFunEq : Φ_C = fun x => π_C (Φ_core (e_C x)) := by
        funext x
        rw [he_C x, hπ_C]
        rfl
      rwa [hFunEq]
    let e_L := mkAff3 1 0 0 0 0 (1 / 2) 0 1 0 0 1 0
    let e_L_inv := mkAff3 1 0 0 0 0 2 0 (-2) 0 0 1 0
    let π_L := mkAff3 0 2 0 0 2 0 0 0 0 0 1 0
    have he_L : ∀ y : R3, e_L y = BraidClosure.mkR3 (y 0) (1 + (1 / 2) * y 1) (y 2) := by
      intro y; dsimp [e_L]; rw [hMkAff3Eval]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    have hπ_L : ∀ q : R3, π_L q = BraidClosure.mkR3 (2 * q 1) (2 * q 0) (q 2) := by
      intro q; dsimp [π_L]; rw [hMkAff3Eval]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hPA_Φlon : IsPiecewiseAffineMapOn midBox3 Φ_lon := by
      have hPA_sub : IsPiecewiseAffineMapOn midBox3 (fun y => π_L (Φ_core (e_L y))) := by
        refine hPullbackAffHomeo e_L e_L_inv π_L ?_ ?_ ?_
          (hCorePA (23 / 32) (41 / 32) (9 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        · intro y; rw [he_L y]; dsimp [e_L_inv]; rw [hMkAff3Eval]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        · intro p; rw [he_L (e_L_inv p)]; dsimp [e_L_inv]; rw [hMkAff3Eval]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        · ext y
          simp only [midBox3, Set.mem_preimage, Set.mem_ofPred_eq, he_L]
          have he0 : (BraidClosure.mkR3 (y 0) (1 + (1 / 2) * y 1) (y 2)) 0 = y 0 := rfl
          have he1 : (BraidClosure.mkR3 (y 0) (1 + (1 / 2) * y 1) (y 2)) 1 = 1 + (1 / 2) * y 1 := rfl
          have he2 : (BraidClosure.mkR3 (y 0) (1 + (1 / 2) * y 1) (y 2)) 2 = y 2 := rfl
          rw [he0, he1, he2]
          constructor
          · rintro ⟨h0, h1, h2⟩
            rcases abs_le.mp h0 with ⟨h0a, h0b⟩
            rcases abs_le.mp h1 with ⟨h1a, h1b⟩
            rcases abs_le.mp h2 with ⟨h2a, h2b⟩
            exact ⟨h0a, h0b, by linarith, by linarith, h2a, h2b⟩
          · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
              abs_le.mpr ⟨h2a, h2b⟩⟩
      have hFunEq : Φ_lon = fun y => π_L (Φ_core (e_L y)) := by
        funext y
        rw [he_L y, hπ_L]
        rfl
      rwa [hFunEq]
    have h3DMaster : ∀ x ∈ closedCube3 (9 / 8),
        let y := Ψ_ball x
        Φ_C x ∈ midBox3 ∧
        Ψ_ball_inv y = x ∧
        max (|y 0|) (|y 1|) = 2 + (cStrip (x 1) ((3 + x 2) / 8)).1 ∧
        plTorusDist y = (3 + x 2) / 8 ∧
        (|x 0| ≤ 1 ↔ (y 0 ≤ 0 ∨ 1 / 4 ≤ |y 1|)) ∧
        (|x 0| < 1 ↔ (y 0 < 0 ∨ 1 / 4 < |y 1|)) ∧
        (|x 1| ≤ 1 ↔ (1 / 8 ≤ |max (|y 0|) (|y 1|) - 2| ∨ y 2 ≤ 0)) ∧
        (|x 1| < 1 ↔ (1 / 8 < |max (|y 0|) (|y 1|) - 2| ∨ y 2 < 0)) := by
      intro x hx
      rcases abs_le.mp (hx 0) with ⟨hx0a, hx0b⟩
      rcases abs_le.mp (hx 1) with ⟨hx1a, hx1b⟩
      rcases abs_le.mp (hx 2) with ⟨hx2a, hx2b⟩
      let r_C := (3 + x 2) / 8
      have hrC_lo : 3 / 16 ≤ r_C := by dsimp [r_C]; linarith
      have hrC_hi : r_C ≤ 3 / 2 := by dsimp [r_C]; linarith
      have hrC_916 : r_C ≤ 9 / 16 := by dsimp [r_C]; linarith
      obtain ⟨hMaxC, hInvC, hLeC, hLtC⟩ := h2DBij (x 1) r_C hx1a hx1b hrC_lo hrC_hi
      let cw := cStrip (x 1) r_C
      have hcw1_abs : |cw.1| ≤ r_C := by rw [← hMaxC]; exact le_max_left _ _
      have hcw2_abs : |cw.2| ≤ r_C := by rw [← hMaxC]; exact le_max_right _ _
      have hMid : Φ_C x ∈ midBox3 :=
        ⟨hx 0, le_trans hcw1_abs hrC_916, le_trans hcw2_abs hrC_916⟩
      let r_L := 1 + (1 / 2) * cw.1
      have hrL_lo : 3 / 16 ≤ r_L := by
        dsimp [r_L]; linarith [(abs_le.mp (le_trans hcw1_abs hrC_916)).1]
      have hrL_hi : r_L ≤ 3 / 2 := by
        dsimp [r_L]; linarith [(abs_le.mp (le_trans hcw1_abs hrC_916)).2]
      obtain ⟨hMaxL, hInvL, hLeL, hLtL⟩ := h2DBij (x 0) r_L hx0a hx0b hrL_lo hrL_hi
      let lw := cStrip (x 0) r_L
      let y := Ψ_ball x
      have hy0 : y 0 = 2 * lw.2 := rfl
      have hy1 : y 1 = 2 * lw.1 := rfl
      have hy2 : y 2 = cw.2 := rfl
      have hMy : max (|y 0|) (|y 1|) = 2 + cw.1 := by
        rw [hy0, hy1, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
          ← mul_max_of_nonneg _ _ (by norm_num), max_comm, hMaxL]
        dsimp [r_L]; ring
      have hDistY : plTorusDist y = r_C := by
        dsimp only [plTorusDist]
        rw [hMy, hy2, show 2 + cw.1 - 2 = cw.1 by ring, hMaxC]
      have hLeftY : Ψ_ball_inv y = x := by
        dsimp only [Ψ_ball_inv]
        rw [hy0, hy1, hy2, show (1 / 2 : ℝ) * (2 * lw.1) = lw.1 by ring,
          show (1 / 2 : ℝ) * (2 * lw.2) = lw.2 by ring]
        change (let sr := cStripInv lw.1 lw.2
                let uc := cStripInv (2 * (sr.2 - 1)) cw.2
                BraidClosure.mkR3 sr.1 uc.1 (8 * uc.2 - 3)) = x
        rw [hInvL]
        dsimp only
        rw [show 2 * (r_L - 1) = cw.1 by dsimp [r_L]; ring]
        change (let uc := cStripInv cw.1 cw.2; BraidClosure.mkR3 (x 0) uc.1 (8 * uc.2 - 3)) = x
        rw [hInvC]
        dsimp only
        rw [show 8 * r_C - 3 = x 2 by dsimp [r_C]; ring]
        ext i; fin_cases i <;> rfl
      refine ⟨hMid, hLeftY, hMy, hDistY, ?_, ?_, ?_, ?_⟩
      · rw [hLeL, hy0, hy1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        constructor
        · rintro (h1 | h2)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        · rintro (h1 | h2)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
      · rw [hLtL, hy0, hy1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        constructor
        · rintro (h1 | h2)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        · rintro (h1 | h2)
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
      · rw [hLeC, hMy, hy2, show 2 + cw.1 - 2 = cw.1 by ring]
      · rw [hLtC, hMy, hy2, show 2 + cw.1 - 2 = cw.1 by ring]
    have hSub_1_98 : closedCube3 1 ⊆ closedCube3 (9 / 8) :=
      fun _ hx i => le_trans (hx i) (by norm_num)
    refine ⟨Φ_C, Φ_lon, Ψ_ball, Ψ_ball_inv, fun _ => rfl, hPA_ΦC,
      fun x hx => (h3DMaster x hx).1, hPA_Φlon, fun x hx => (h3DMaster x hx).2.1,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨_, _, _, hDist, hLe0, _, hLe1, _⟩ := h3DMaster x (hSub_1_98 hx)
      rcases abs_le.mp (hx 2) with ⟨hx2a, hx2b⟩
      exact ⟨⟨⟨by rw [hDist]; linarith, by rw [hDist]; linarith⟩, hLe0.mp (hx 0)⟩, hLe1.mp (hx 1)⟩
    · intro u hu
      let M := max (|u 0|) (|u 1|)
      have hd_lo : 1 / 4 ≤ plTorusDist u := hu.1.1.1
      have hd_hi : plTorusDist u ≤ 1 / 2 := hu.1.1.2
      have hM_rad : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd_hi
      have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1]
      have hM_hi : M ≤ 5 / 2 := by linarith [(abs_le.mp hM_rad).2]
      have hMaxHalf : max (|(1 / 2 : ℝ) * u 1|) (|(1 / 2 : ℝ) * u 0|) = (1 / 2) * M := by
        rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num),
          ← mul_max_of_nonneg _ _ (by norm_num), max_comm]
      have hCondL : 1 / 8 ≤ |(1 / 2 : ℝ) * u 1| ∨ (1 / 2 : ℝ) * u 0 ≤ 0 := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
        rcases hu.1.2 with h0 | h1
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      obtain ⟨hsr1, hsr2, _⟩ := h2DRight ((1 / 2) * u 1) ((1 / 2) * u 0)
        (by rw [hMaxHalf]; linarith) (by rw [hMaxHalf]; linarith) hCondL
      let sr := cStripInv ((1 / 2) * u 1) ((1 / 2) * u 0)
      have hsr2_eq : 2 * (sr.2 - 1) = M - 2 := by
        change 2 * ((cStripInv ((1 / 2) * u 1) ((1 / 2) * u 0)).2 - 1) = M - 2
        rw [hsr2, hMaxHalf]; ring
      obtain ⟨huc1, huc2, _⟩ := h2DRight (M - 2) (u 2)
        (by change 3 / 16 ≤ plTorusDist u; linarith)
        (by change plTorusDist u ≤ 3 / 2; linarith) hu.2
      dsimp only [Ψ_ball_inv]
      change BraidClosure.mkR3 sr.1 (cStripInv (2 * (sr.2 - 1)) (u 2)).1
        (8 * (cStripInv (2 * (sr.2 - 1)) (u 2)).2 - 3) ∈ closedCube3 1
      rw [hsr2_eq]
      intro i
      fin_cases i
      · exact hsr1
      · exact huc1
      · change |8 * (cStripInv (M - 2) (u 2)).2 - 3| ≤ 1
        rw [huc2]
        change |8 * plTorusDist u - 3| ≤ 1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro u hu
      let M := max (|u 0|) (|u 1|)
      have hd_lo : 1 / 4 ≤ plTorusDist u := hu.1.1.1
      have hd_hi : plTorusDist u ≤ 1 / 2 := hu.1.1.2
      have hM_rad : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd_hi
      have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1]
      have hM_hi : M ≤ 5 / 2 := by linarith [(abs_le.mp hM_rad).2]
      have hMaxHalf : max (|(1 / 2 : ℝ) * u 1|) (|(1 / 2 : ℝ) * u 0|) = (1 / 2) * M := by
        rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num),
          ← mul_max_of_nonneg _ _ (by norm_num), max_comm]
      have hCondL : 1 / 8 ≤ |(1 / 2 : ℝ) * u 1| ∨ (1 / 2 : ℝ) * u 0 ≤ 0 := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
        rcases hu.1.2 with h0 | h1
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      obtain ⟨_, hsr2, hsrEq⟩ := h2DRight ((1 / 2) * u 1) ((1 / 2) * u 0)
        (by rw [hMaxHalf]; linarith) (by rw [hMaxHalf]; linarith) hCondL
      have hsr2' : (cStripInv ((1 / 2) * u 1) ((1 / 2) * u 0)).2 = (1 / 2) * M :=
        hsr2.trans hMaxHalf
      have hsr_arg : 2 * ((cStripInv ((1 / 2) * u 1) ((1 / 2) * u 0)).2 - 1) = M - 2 := by
        rw [hsr2']; ring
      obtain ⟨_, huc2, hucEq⟩ := h2DRight (M - 2) (u 2)
        (by change 3 / 16 ≤ plTorusDist u; linarith)
        (by change plTorusDist u ≤ 3 / 2; linarith) hu.2
      dsimp only [Ψ_ball, Φ_lon, Φ_C, Ψ_ball_inv]
      rw [hsr_arg]
      let sr := cStripInv ((1 / 2) * u 1) ((1 / 2) * u 0)
      let uc := cStripInv (M - 2) (u 2)
      change (let cw := cStrip uc.1 ((3 + (8 * uc.2 - 3)) / 8)
              let lw := cStrip sr.1 (1 + (1 / 2) * cw.1)
              BraidClosure.mkR3 (2 * lw.2) (2 * lw.1) cw.2) = u
      rw [show (3 + (8 * uc.2 - 3)) / 8 = uc.2 by ring, hucEq]
      dsimp only
      rw [show 1 + (1 / 2) * (M - 2) = sr.2 by rw [hsr2']; ring, hsrEq]
      dsimp only
      rw [show (2 : ℝ) * ((1 / 2) * u 0) = u 0 by ring,
        show (2 : ℝ) * ((1 / 2) * u 1) = u 1 by ring]
      ext i; fin_cases i <;> rfl
    · intro x hx
      obtain ⟨_, _, _, hDist, _, hLt0, _, hLt1⟩ := h3DMaster x (hSub_1_98 hx)
      constructor
      · intro ho
        rcases abs_lt.mp (ho 2) with ⟨hx2a, hx2b⟩
        exact ⟨by rw [hDist]; linarith, by rw [hDist]; linarith, hLt0.mp (ho 0), hLt1.mp (ho 1)⟩
      · rintro ⟨hd1, hd2, ht, hb⟩ i
        fin_cases i
        · exact hLt0.mpr ht
        · exact hLt1.mpr hb
        · change |x 2| < 1
          rw [hDist] at hd1 hd2
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rintro x ⟨hx98, hnot1⟩
      obtain ⟨_, _, _, hDist, _, hLt0, _, hLt1⟩ := h3DMaster x hx98
      rcases abs_le.mp (hx98 2) with ⟨_, hx2b⟩
      refine ⟨show plTorusDist (Ψ_ball x) ≤ 3 / 4 by rw [hDist]; linarith, ?_⟩
      rintro ⟨hd1, hd2, ht, hb⟩
      refine hnot1 fun i => ?_
      fin_cases i
      · exact hLt0.mpr ht
      · exact hLt1.mpr hb
      · change |x 2| < 1
        rw [hDist] at hd1 hd2
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

  
  
  
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hIntBall⟩ := hPart1
  obtain ⟨hPAComp, hPARestrict, hCompactPLHomeo, hCompC1,
    ⟨cells_c1, cells_col, hPart_c1, hPart_col⟩⟩ := hPart2
  obtain ⟨Φ_C, Φ_lon, Ψ_ball, Ψ_ball_inv, hΨ_eq, hPA_ΦC, hMaps_ΦC, hPA_Φlon,
    hLeft98, hMaps_Ψ1, hMaps_Ψinv1, hRight1, hOpenIff, hCollarOut⟩ := hPart3
  have hSub_1_98 : closedCube3 1 ⊆ closedCube3 (9 / 8) :=
    fun _ hx i => le_trans (hx i) (by norm_num)
  have hInj_Ψ98 : Set.InjOn Ψ_ball (closedCube3 (9 / 8)) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = Ψ_ball_inv (Ψ_ball x₁) := (hLeft98 x₁ hx₁).symm
      _ = Ψ_ball_inv (Ψ_ball x₂) := by rw [hEq]
      _ = x₂ := hLeft98 x₂ hx₂
  have hInj_ΦC : Set.InjOn Φ_C (closedCube3 (9 / 8)) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    refine hInj_Ψ98 hx₁ hx₂ ?_
    rw [hΨ_eq x₁, hΨ_eq x₂, hEq]
  have hPA_Ψ98 : IsPiecewiseAffineMapOn (closedCube3 (9 / 8)) Ψ_ball := by
    have hComp := hPAComp (closedCube3 (9 / 8)) midBox3 Φ_C Φ_lon hPA_ΦC hInj_ΦC hMaps_ΦC hPA_Φlon
    rwa [show (fun x => Φ_lon (Φ_C x)) = Ψ_ball from funext (fun x => (hΨ_eq x).symm)] at hComp
  have hPA_Ψ1 : IsPiecewiseAffineMapOn (closedCube3 1) Ψ_ball :=
    hPARestrict (closedCube3 1) (closedCube3 (9 / 8)) cells_c1 Ψ_ball hSub_1_98 hPart_c1 hPA_Ψ98
  have hPA_Ψcol : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) Ψ_ball :=
    hPARestrict (closedCube3 (9 / 8) \ openCube3 1) (closedCube3 (9 / 8)) cells_col Ψ_ball
      Set.sdiff_subset hPart_col hPA_Ψ98
  have hLeft1 : ∀ x ∈ closedCube3 1, Ψ_ball_inv (Ψ_ball x) = x :=
    fun x hx => hLeft98 x (hSub_1_98 hx)
  have hPL_ball : IsPLHomeoOn (closedCube3 1) shellPieceBall Ψ_ball Ψ_ball_inv :=
    hCompactPLHomeo (closedCube3 1) shellPieceBall Ψ_ball Ψ_ball_inv
      hCompC1 hPA_Ψ1 hMaps_Ψ1 hMaps_Ψinv1 hLeft1 hRight1
  have hInj_Ψinv : Set.InjOn Ψ_ball_inv shellPieceBall := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ_ball (Ψ_ball_inv u₁) := (hRight1 u₁ hu₁).symm
      _ = Ψ_ball (Ψ_ball_inv u₂) := by rw [hEq]
      _ = u₂ := hRight1 u₂ hu₂
  refine ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, Ψ_ball, Ψ_ball_inv, hPL_ball, ?_, ?_, ?_⟩
  · rw [hIntBall]
    ext u
    constructor
    · rintro ⟨x, ⟨hx1, hx_not_open⟩, rfl⟩
      exact ⟨hMaps_Ψ1 hx1, fun ho => hx_not_open ((hOpenIff x hx1).mpr ho)⟩
    · rintro ⟨hu_ball, hu_not_open⟩
      refine ⟨Ψ_ball_inv u, ⟨hMaps_Ψinv1 hu_ball, ?_⟩, hRight1 u hu_ball⟩
      intro ho
      have h_in : Ψ_ball (Ψ_ball_inv u) ∈ openShellPieceBall :=
        (hOpenIff (Ψ_ball_inv u) (hMaps_Ψinv1 hu_ball)).mp ho
      rw [hRight1 u hu_ball] at h_in
      exact hu_not_open h_in
  · intro B_ext hPA_Bext
    have hMaps_col : Set.MapsTo Ψ_ball (closedCube3 (9 / 8) \ openCube3 1)
        (plSolidTorus (3 / 4) \ interior shellPieceBall) := by
      rw [hIntBall]
      exact fun x hx => hCollarOut x hx
    exact hPAComp (closedCube3 (9 / 8) \ openCube3 1)
      (plSolidTorus (3 / 4) \ interior shellPieceBall)
      Ψ_ball B_ext hPA_Ψcol (hInj_Ψ98.mono Set.sdiff_subset) hMaps_col hPA_Bext
  · intro G_cube hPA_Gcube
    exact hPAComp shellPieceBall (closedCube3 1) Ψ_ball_inv G_cube
      hPL_ball.2.1 hInj_Ψinv hMaps_Ψinv1 hPA_Gcube


theorem snap_shell_identities_and_continuity : (∀ u ∈ plTorusShell (1 / 8) (5 / 8), ∀ r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      plTorusDist (snapShell u r) = r ∧
      (∀ i : Fin 3, |(snapShell u r) i - u i| ≤ |r - plTorusDist u|)) ∧
    (∀ u ∈ plTorusShell (1 / 4) (1 / 2), snapShell u (plTorusDist u) = u) ∧
    Continuous (fun p : R3 × ℝ => snapShell p.1 p.2) :=
by
  have h_zero : ∀ M M' : ℝ, max (0 : ℝ) (min (4 * (0 : ℝ)) ((0 : ℝ) + M' - M)) = 0 := by
    intro M M'
    rw [mul_zero]
    exact max_eq_left (min_le_left 0 _)
  have h_nonneg : ∀ M M' t : ℝ, 0 ≤ t →
      plScaleCoord M M' t = max (0 : ℝ) (min (4 * t) (t + M' - M)) := by
    intro M M' t ht
    dsimp only [plScaleCoord]
    rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), h_zero M M', sub_zero]
  have h_neg : ∀ M M' t : ℝ, plScaleCoord M M' (-t) = -plScaleCoord M M' t := by
    intro M M' t
    dsimp only [plScaleCoord]
    rw [neg_neg]
    ring
  have h_self_nonneg : ∀ M t : ℝ, 0 ≤ t → plScaleCoord M M t = t := by
    intro M t ht
    rw [h_nonneg M M t ht, show t + M - M = t by ring,
      min_eq_right (by linarith : t ≤ 4 * t), max_eq_right ht]
  have h_self : ∀ M t : ℝ, plScaleCoord M M t = t := by
    intro M t
    rcases le_total 0 t with ht | ht
    · exact h_self_nonneg M t ht
    · have hnt : 0 ≤ -t := by linarith
      linarith [h_self_nonneg M (-t) hnt, h_neg M M t]
  have h_sub_le_nonneg : ∀ M M' t : ℝ, 0 ≤ t → |plScaleCoord M M' t - t| ≤ |M' - M| := by
    intro M M' t ht
    rw [h_nonneg M M' t ht]
    rcases le_total M' M with hMM | hMM
    · rw [abs_of_nonpos (by linarith : M' - M ≤ 0),
        min_eq_right (by linarith : t + M' - M ≤ 4 * t)]
      have hlo : t + M' - M ≤ max (0 : ℝ) (t + M' - M) := le_max_right _ _
      have hhi : max (0 : ℝ) (t + M' - M) ≤ t := max_le ht (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ M' - M)]
      have hmin_ge : t ≤ min (4 * t) (t + M' - M) := le_min (by linarith) (by linarith)
      rw [max_eq_right (le_trans ht hmin_ge)]
      have hmin_le : min (4 * t) (t + M' - M) ≤ t + M' - M := min_le_right _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_sub_le : ∀ M M' t : ℝ, |plScaleCoord M M' t - t| ≤ |M' - M| := by
    intro M M' t
    rcases le_total 0 t with ht | ht
    · exact h_sub_le_nonneg M M' t ht
    · have hnt : 0 ≤ -t := by linarith
      have heq : plScaleCoord M M' t - t = -(plScaleCoord M M' (-t) - (-t)) := by
        linarith [h_neg M M' t]
      rw [heq, abs_neg]
      exact h_sub_le_nonneg M M' (-t) hnt
  have h_abs_le_nonneg : ∀ M M' t : ℝ, 0 ≤ M' → 0 ≤ t → t ≤ M → |plScaleCoord M M' t| ≤ M' := by
    intro M M' t hM'0 ht htM
    rw [h_nonneg M M' t ht]
    have hy0 : 0 ≤ max (0 : ℝ) (min (4 * t) (t + M' - M)) := le_max_left _ _
    rw [abs_of_nonneg hy0]
    exact max_le hM'0 (le_trans (min_le_right _ _) (by linarith))
  have h_abs_le : ∀ M M' t : ℝ, 0 ≤ M' → |t| ≤ M → |plScaleCoord M M' t| ≤ M' := by
    intro M M' t hM'0 htM
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at htM
      exact h_abs_le_nonneg M M' t hM'0 ht htM
    · rw [abs_of_nonpos ht] at htM
      have hnt : 0 ≤ -t := by linarith
      have heq : plScaleCoord M M' t = -plScaleCoord M M' (-t) := by
        linarith [h_neg M M' t]
      rw [heq, abs_neg]
      exact h_abs_le_nonneg M M' (-t) hM'0 hnt htM
  have h_eval_top : ∀ M M' : ℝ, 0 ≤ M → 0 ≤ M' → M' ≤ 4 * M → plScaleCoord M M' M = M' := by
    intro M M' hM0 hM'0 hM'4
    rw [h_nonneg M M' M hM0, show M + M' - M = M' by ring,
      min_eq_right hM'4, max_eq_right hM'0]
  have h_abs_eq : ∀ M M' t : ℝ, 0 ≤ M' → M' ≤ 4 * M → |t| = M → |plScaleCoord M M' t| = M' := by
    intro M M' t hM'0 hM'4 htM
    have hM0 : 0 ≤ M := by linarith [abs_nonneg t]
    rcases le_total 0 t with ht | ht
    · have ht_eq : t = M := by linarith [abs_of_nonneg ht]
      rw [ht_eq, h_eval_top M M' hM0 hM'0 hM'4, abs_of_nonneg hM'0]
    · have ht_eq : t = -M := by linarith [abs_of_nonpos ht]
      rw [ht_eq, h_neg M M' M, h_eval_top M M' hM0 hM'0 hM'4, abs_neg, abs_of_nonneg hM'0]
  have h_max_abs : ∀ a b M' : ℝ, 0 ≤ M' → M' ≤ 4 * max (|a|) (|b|) →
      max (|plScaleCoord (max (|a|) (|b|)) M' a|)
        (|plScaleCoord (max (|a|) (|b|)) M' b|) = M' := by
    intro a b M' hM'0 hM'4
    let M := max (|a|) (|b|)
    have hle : max (|plScaleCoord M M' a|) (|plScaleCoord M M' b|) ≤ M' :=
      max_le (h_abs_le M M' a hM'0 (le_max_left _ _))
        (h_abs_le M M' b hM'0 (le_max_right _ _))
    have hge : M' ≤ max (|plScaleCoord M M' a|) (|plScaleCoord M M' b|) := by
      rcases max_choice (|a|) (|b|) with hMa | hMb
      · have heq : |plScaleCoord M M' a| = M' := h_abs_eq M M' a hM'0 hM'4 hMa.symm
        linarith [le_max_left (|plScaleCoord M M' a|) (|plScaleCoord M M' b|)]
      · have heq : |plScaleCoord M M' b| = M' := h_abs_eq M M' b hM'0 hM'4 hMb.symm
        linarith [le_max_right (|plScaleCoord M M' a|) (|plScaleCoord M M' b|)]
    exact le_antisymm hle hge
  refine ⟨?_, ?_, ?_⟩
  · intro u hu r hr
    rcases hu with ⟨hd_lo, hd_hi⟩
    rcases hr with ⟨hr_lo, hr_hi⟩
    let M : ℝ := max (|u 0|) (|u 1|)
    let w₁ : ℝ := M - 2
    let w₂ : ℝ := u 2
    let d : ℝ := max (|w₁|) (|w₂|)
    let w₁' : ℝ := plScaleCoord d r w₁
    let w₂' : ℝ := plScaleCoord d r w₂
    let M' : ℝ := 2 + w₁'
    have hd_eq : plTorusDist u = d := rfl
    rw [hd_eq] at hd_lo hd_hi
    have hs0 : (snapShell u r) 0 = plScaleCoord M M' (u 0) := rfl
    have hs1 : (snapShell u r) 1 = plScaleCoord M M' (u 1) := rfl
    have hs2 : (snapShell u r) 2 = w₂' := rfl
    have hw_max : max (|w₁'|) (|w₂'|) = r :=
      h_max_abs w₁ w₂ r (by linarith) (by linarith)
    have hw1'_abs : |w₁'| ≤ r := by
      linarith [le_max_left (|w₁'|) (|w₂'|)]
    rcases abs_le.mp hw1'_abs with ⟨hw1'_lo, hw1'_hi⟩
    have hw1_abs : |M - 2| ≤ d := le_max_left (|w₁|) (|w₂|)
    rcases abs_le.mp hw1_abs with ⟨hM2_lo, _⟩
    have hM'_nonneg : 0 ≤ M' := by dsimp only [M']; linarith
    have hM'_le_4M : M' ≤ 4 * M := by dsimp only [M']; linarith
    have hu_max : max (|plScaleCoord M M' (u 0)|) (|plScaleCoord M M' (u 1)|) = M' :=
      h_max_abs (u 0) (u 1) M' hM'_nonneg hM'_le_4M
    refine ⟨?_, ?_⟩
    · unfold plTorusDist
      rw [hs0, hs1, hs2, hu_max, show M' - 2 = w₁' by dsimp only [M']; ring]
      exact hw_max
    · intro i
      rw [hd_eq]
      have hw1_lip : |w₁' - w₁| ≤ |r - d| := h_sub_le d r w₁
      have hw2_lip : |w₂' - w₂| ≤ |r - d| := h_sub_le d r w₂
      have hM_lip : |M' - M| ≤ |r - d| := by
        have hdiff : M' - M = w₁' - w₁ := by dsimp only [M', w₁]; ring
        rw [hdiff]
        exact hw1_lip
      fin_cases i
      · exact le_trans (h_sub_le M M' (u 0)) hM_lip
      · exact le_trans (h_sub_le M M' (u 1)) hM_lip
      · exact hw2_lip
  · intro u _
    let M : ℝ := max (|u 0|) (|u 1|)
    let w₁ : ℝ := M - 2
    let w₂ : ℝ := u 2
    let d : ℝ := plTorusDist u
    have hw1' : plScaleCoord d d w₁ = w₁ := h_self d w₁
    have hw2' : plScaleCoord d d w₂ = w₂ := h_self d w₂
    have hM' : 2 + plScaleCoord d d w₁ = M := by rw [hw1']; dsimp only [w₁]; ring
    have hy0 : plScaleCoord M (2 + plScaleCoord d d w₁) (u 0) = u 0 := by
      rw [hM']; exact h_self M (u 0)
    have hy1 : plScaleCoord M (2 + plScaleCoord d d w₁) (u 1) = u 1 := by
      rw [hM']; exact h_self M (u 1)
    ext i
    fin_cases i
    · exact hy0
    · exact hy1
    · exact hw2'
  · have h_cont_scale : ∀ {fM fM' ft : R3 × ℝ → ℝ},
        Continuous fM → Continuous fM' → Continuous ft →
        Continuous (fun x => plScaleCoord (fM x) (fM' x) (ft x)) := by
      intro fM fM' ft hfM hfM' hft
      dsimp only [plScaleCoord]
      have htp : Continuous (fun x => max (0 : ℝ) (ft x)) := continuous_const.max hft
      have htm : Continuous (fun x => max (0 : ℝ) (-ft x)) := continuous_const.max hft.neg
      have hL : Continuous (fun x =>
          max (0 : ℝ) (min (4 * max (0 : ℝ) (ft x)) (max (0 : ℝ) (ft x) + fM' x - fM x))) :=
        continuous_const.max ((continuous_const.mul htp).min ((htp.add hfM').sub hfM))
      have hR : Continuous (fun x =>
          max (0 : ℝ) (min (4 * max (0 : ℝ) (-ft x)) (max (0 : ℝ) (-ft x) + fM' x - fM x))) :=
        continuous_const.max ((continuous_const.mul htm).min ((htm.add hfM').sub hfM))
      exact hL.sub hR
    have hu : ∀ i : Fin 3, Continuous (fun p : R3 × ℝ => p.1 i) :=
      fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_fst
    have hr : Continuous (fun p : R3 × ℝ => p.2) := continuous_snd
    have hM : Continuous (fun p : R3 × ℝ => max (|p.1 0|) (|p.1 1|)) :=
      (hu 0).abs.max (hu 1).abs
    have hw1 : Continuous (fun p : R3 × ℝ => max (|p.1 0|) (|p.1 1|) - 2) :=
      hM.sub continuous_const
    have hd : Continuous (fun p : R3 × ℝ => max (|max (|p.1 0|) (|p.1 1|) - 2|) (|p.1 2|)) :=
      hw1.abs.max (hu 2).abs
    have hw1' := h_cont_scale hd hr hw1
    have hw2' := h_cont_scale hd hr (hu 2)
    have hM' := (continuous_const : Continuous (fun _ : R3 × ℝ => (2 : ℝ))).add hw1'
    have hy0 := h_cont_scale hM hM' (hu 0)
    have hy1 := h_cont_scale hM hM' (hu 1)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [snapShell, BraidClosure.mkR3]
    · exact hy0
    · exact hy1
    · exact hw2'


theorem shell_preconnected_and_homotopy_loop_reflection : ∀ (W : Set R3) (Φ_ret Φ_PA J_inc : R3 → R3) (K₂ L_hom : ℝ × R3 → R3),
      Set.MapsTo Φ_ret W (plTorusShell (1 / 4) (1 / 2)) →
      ContinuousOn J_inc (plTorusShell (1 / 4) (1 / 2)) →
      Set.MapsTo J_inc (plTorusShell (1 / 4) (1 / 2)) W →
      ContinuousOn K₂ (Set.Icc (0 : ℝ) 1 ×ˢ W) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ W, K₂ (t, y) ∈ W) →
      (∀ y ∈ W, K₂ (0, y) = J_inc (Φ_ret y) ∧ K₂ (1, y) = y) →
      ContinuousOn L_hom (Set.Icc (0 : ℝ) 1 ×ˢ W) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ W, L_hom (s, y) ∈ plTorusShell (1 / 4) (1 / 2)) →
      (∀ y ∈ W, L_hom (0, y) = Φ_ret y ∧ L_hom (1, y) = Φ_PA y) →
      IsPreconnected W ∧
      (∀ γ : ℝ → R3,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) W →
        IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_PA ∘ γ) →
        IsNullhomotopicLoopIn W γ) :=
by
  classical
  intro W Φ_ret Φ_PA J_inc K₂ L_hom hMaps_ret hCont_inc hMaps_inc hCont_K2 hMaps_K2 hEnd_K2
    hCont_Lhom hMaps_Lhom hEnd_Lhom
  let S_std : Set R3 := plTorusShell (1 / 4) (1 / 2)
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
      a ≤ α * c + β * d := by
    intro α β a c d hα hβ hαβ hc hd
    calc a = (α + β) * a := by rw [hαβ, one_mul]
      _ = α * a + β * a := by ring
      _ ≤ α * c + β * d :=
        add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
  have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
      α * c + β * d ≤ b := by
    intro α β b c d hα hβ hαβ hc hd
    calc α * c + β * d
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]
  have hBoxPreconn : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      IsPreconnected {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    intro a₀ b₀ a₁ b₁ a₂ b₂
    refine Convex.isPreconnected ?_
    intro x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
      hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
      hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩
  let plRing : ℝ → ℝ → ℝ → ℝ → Set R3 := fun a b c d =>
    {x : R3 | a ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ b ∧ c ≤ x 2 ∧ x 2 ≤ d}
  have hmk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]
  have hRingPreconn : ∀ (a b c d : ℝ), 0 ≤ a → a ≤ b → c ≤ d →
      IsPreconnected (plRing a b c d) := by
    intro a b c d ha hab hcd
    let B_E : Set R3 := {x | a ≤ x 0 ∧ x 0 ≤ b ∧ -b ≤ x 1 ∧ x 1 ≤ b ∧ c ≤ x 2 ∧ x 2 ≤ d}
    let B_N : Set R3 := {x | -b ≤ x 0 ∧ x 0 ≤ b ∧ a ≤ x 1 ∧ x 1 ≤ b ∧ c ≤ x 2 ∧ x 2 ≤ d}
    let B_W : Set R3 := {x | -b ≤ x 0 ∧ x 0 ≤ -a ∧ -b ≤ x 1 ∧ x 1 ≤ b ∧ c ≤ x 2 ∧ x 2 ≤ d}
    let B_S : Set R3 := {x | -b ≤ x 0 ∧ x 0 ≤ b ∧ -b ≤ x 1 ∧ x 1 ≤ -a ∧ c ≤ x 2 ∧ x 2 ≤ d}
    have hPE : IsPreconnected B_E := hBoxPreconn a b (-b) b c d
    have hPN : IsPreconnected B_N := hBoxPreconn (-b) b a b c d
    have hPW : IsPreconnected B_W := hBoxPreconn (-b) (-a) (-b) b c d
    have hPS : IsPreconnected B_S := hBoxPreconn (-b) b (-b) (-a) c d
    have hEN : IsPreconnected (B_E ∪ B_N) := by
      refine IsPreconnected.union (BraidClosure.mkR3 b b c) ?_ ?_ hPE hPN
      · change a ≤ _ ∧ _ ≤ b ∧ -b ≤ _ ∧ _ ≤ b ∧ c ≤ _ ∧ _ ≤ d
        rw [hmk0, hmk1, hmk2]
        exact ⟨hab, le_rfl, by linarith, le_rfl, le_rfl, hcd⟩
      · change -b ≤ _ ∧ _ ≤ b ∧ a ≤ _ ∧ _ ≤ b ∧ c ≤ _ ∧ _ ≤ d
        rw [hmk0, hmk1, hmk2]
        exact ⟨by linarith, le_rfl, hab, le_rfl, le_rfl, hcd⟩
    have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
      refine IsPreconnected.union (BraidClosure.mkR3 (-b) b c) ?_ ?_ hEN hPW
      · right
        change -b ≤ _ ∧ _ ≤ b ∧ a ≤ _ ∧ _ ≤ b ∧ c ≤ _ ∧ _ ≤ d
        rw [hmk0, hmk1, hmk2]
        exact ⟨le_rfl, by linarith, hab, le_rfl, le_rfl, hcd⟩
      · change -b ≤ _ ∧ _ ≤ -a ∧ -b ≤ _ ∧ _ ≤ b ∧ c ≤ _ ∧ _ ≤ d
        rw [hmk0, hmk1, hmk2]
        exact ⟨le_rfl, by linarith, by linarith, le_rfl, le_rfl, hcd⟩
    have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      refine IsPreconnected.union (BraidClosure.mkR3 (-b) (-b) c) ?_ ?_ hENW hPS
      · right
        change -b ≤ _ ∧ _ ≤ -a ∧ -b ≤ _ ∧ _ ≤ b ∧ c ≤ _ ∧ _ ≤ d
        rw [hmk0, hmk1, hmk2]
        exact ⟨le_rfl, by linarith, le_rfl, by linarith, le_rfl, hcd⟩
      · change -b ≤ _ ∧ _ ≤ b ∧ -b ≤ _ ∧ _ ≤ -a ∧ c ≤ _ ∧ _ ≤ d
        rw [hmk0, hmk1, hmk2]
        exact ⟨le_rfl, by linarith, le_rfl, by linarith, le_rfl, hcd⟩
    have hEqRing : plRing a b c d = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨hm_lo, hm_hi, hx2_lo, hx2_hi⟩
        have hx0_abs : |x 0| ≤ b := le_trans (le_max_left _ _) hm_hi
        have hx1_abs : |x 1| ≤ b := le_trans (le_max_right _ _) hm_hi
        rcases abs_le.mp hx0_abs with ⟨hx0_lo, hx0_hi⟩
        rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
        rcases le_max_iff.mp hm_lo with h0_big | h1_big
        · rcases le_abs.mp h0_big with h0_pos | h0_neg
          · exact Or.inl (Or.inl (Or.inl ⟨h0_pos, hx0_hi, hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩))
          · exact Or.inl (Or.inr ⟨hx0_lo, by linarith, hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩)
        · rcases le_abs.mp h1_big with h1_pos | h1_neg
          · exact Or.inl (Or.inl (Or.inr ⟨hx0_lo, hx0_hi, h1_pos, hx1_hi, hx2_lo, hx2_hi⟩))
          · exact Or.inr ⟨hx0_lo, hx0_hi, hx1_lo, by linarith, hx2_lo, hx2_hi⟩
      · intro hx
        rcases hx with ((hE | hN) | hW) | hS
        · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨le_trans h0a (le_trans (le_abs_self (x 0)) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, h0b⟩) (abs_le.mpr ⟨h1a, h1b⟩), h2a, h2b⟩
        · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨le_trans h1a (le_trans (le_abs_self (x 1)) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨h0a, h0b⟩) (abs_le.mpr ⟨by linarith, h1b⟩), h2a, h2b⟩
        · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨le_trans (by linarith : a ≤ -x 0) (le_trans (neg_le_abs (x 0)) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨h0a, by linarith⟩) (abs_le.mpr ⟨h1a, h1b⟩), h2a, h2b⟩
        · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨le_trans (by linarith : a ≤ -x 1) (le_trans (neg_le_abs (x 1)) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨h0a, h0b⟩) (abs_le.mpr ⟨h1a, by linarith⟩), h2a, h2b⟩
    rw [hEqRing]
    exact hENWS
  have hPreconn_S : IsPreconnected S_std := by
    let R₁ : Set R3 := plRing (9 / 4) (5 / 2) (-(1 / 2)) (1 / 2)
    let R₂ : Set R3 := plRing (3 / 2) (5 / 2) (1 / 4) (1 / 2)
    let R₃ : Set R3 := plRing (3 / 2) (7 / 4) (-(1 / 2)) (1 / 2)
    let R₄ : Set R3 := plRing (3 / 2) (5 / 2) (-(1 / 2)) (-(1 / 4))
    have hPR₁ : IsPreconnected R₁ := hRingPreconn _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    have hPR₂ : IsPreconnected R₂ := hRingPreconn _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    have hPR₃ : IsPreconnected R₃ := hRingPreconn _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    have hPR₄ : IsPreconnected R₄ := hRingPreconn _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    have hPR12 : IsPreconnected (R₁ ∪ R₂) := by
      refine IsPreconnected.union (BraidClosure.mkR3 (5 / 2) 0 (1 / 2)) ?_ ?_ hPR₁ hPR₂
      · change 9 / 4 ≤ _ ∧ _ ≤ 5 / 2 ∧ -(1 / 2) ≤ _ ∧ _ ≤ 1 / 2
        rw [hmk0, hmk1, hmk2]; norm_num
      · change 3 / 2 ≤ _ ∧ _ ≤ 5 / 2 ∧ 1 / 4 ≤ _ ∧ _ ≤ 1 / 2
        rw [hmk0, hmk1, hmk2]; norm_num
    have hPR123 : IsPreconnected ((R₁ ∪ R₂) ∪ R₃) := by
      refine IsPreconnected.union (BraidClosure.mkR3 (3 / 2) 0 (1 / 2)) ?_ ?_ hPR12 hPR₃
      · right
        change 3 / 2 ≤ _ ∧ _ ≤ 5 / 2 ∧ 1 / 4 ≤ _ ∧ _ ≤ 1 / 2
        rw [hmk0, hmk1, hmk2]; norm_num
      · change 3 / 2 ≤ _ ∧ _ ≤ 7 / 4 ∧ -(1 / 2) ≤ _ ∧ _ ≤ 1 / 2
        rw [hmk0, hmk1, hmk2]; norm_num
    have hPR1234 : IsPreconnected (((R₁ ∪ R₂) ∪ R₃) ∪ R₄) := by
      refine IsPreconnected.union (BraidClosure.mkR3 (3 / 2) 0 (-(1 / 2))) ?_ ?_ hPR123 hPR₄
      · right
        change 3 / 2 ≤ _ ∧ _ ≤ 7 / 4 ∧ -(1 / 2) ≤ _ ∧ _ ≤ 1 / 2
        rw [hmk0, hmk1, hmk2]; norm_num
      · change 3 / 2 ≤ _ ∧ _ ≤ 5 / 2 ∧ -(1 / 2) ≤ _ ∧ _ ≤ -(1 / 4)
        rw [hmk0, hmk1, hmk2]; norm_num
    have hEqShell : S_std = (((R₁ ∪ R₂) ∪ R₃) ∪ R₄) := by
      ext x
      constructor
      · intro hx
        have hx_lo : 1 / 4 ≤ max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) := hx.1
        have hx_hi : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ 1 / 2 := hx.2
        have hrad_hi : |max (|x 0|) (|x 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hx_hi
        have hz_hi : |x 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hx_hi
        rcases abs_le.mp hrad_hi with ⟨hM_lo', hM_hi'⟩
        rcases abs_le.mp hz_hi with ⟨hz_lo, hz_hi'⟩
        have hM_lo : 3 / 2 ≤ max (|x 0|) (|x 1|) := by linarith
        have hM_hi : max (|x 0|) (|x 1|) ≤ 5 / 2 := by linarith
        rcases le_max_iff.mp hx_lo with hrad_big | hz_big
        · rcases le_abs.mp hrad_big with hrad_pos | hrad_neg
          · exact Or.inl (Or.inl (Or.inl ⟨by linarith, hM_hi, hz_lo, hz_hi'⟩))
          · exact Or.inl (Or.inr ⟨hM_lo, by linarith, hz_lo, hz_hi'⟩)
        · rcases le_abs.mp hz_big with hz_pos | hz_neg
          · exact Or.inl (Or.inl (Or.inr ⟨hM_lo, hM_hi, hz_pos, hz_hi'⟩))
          · exact Or.inr ⟨hM_lo, hM_hi, hz_lo, by linarith⟩
      · intro hx
        rcases hx with ((h1 | h2) | h3) | h4
        · rcases h1 with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨le_trans (by linarith : (1 / 4 : ℝ) ≤ max (|x 0|) (|x 1|) - 2)
              (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hza, hzb⟩)⟩
        · rcases h2 with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨le_trans hza (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, hzb⟩)⟩
        · rcases h3 with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨le_trans (by linarith : (1 / 4 : ℝ) ≤ -(max (|x 0|) (|x 1|) - 2))
              (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hza, hzb⟩)⟩
        · rcases h4 with ⟨hMa, hMb, hza, hzb⟩
          exact ⟨le_trans (by linarith : (1 / 4 : ℝ) ≤ -(x 2))
              (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hza, by linarith⟩)⟩
    rw [hEqShell]
    exact hPR1234
  let J_img : Set R3 := J_inc '' S_std
  have hPreconn_J : IsPreconnected J_img := hPreconn_S.image J_inc hCont_inc
  have hSub_JW : J_img ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩
    exact hMaps_inc hu
  have h0_I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have h1_I : (1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hLiftSub : ∀ (A B : Set R3), IsOpen A → IsOpen B →
      W ⊆ A ∪ B → W ∩ (A ∩ B) = ∅ → J_img ⊆ A → W ⊆ A := by
    intro A B hA hB hW_AB hW_disj hJA y hyW
    let α : ℝ → R3 := fun t => K₂ (t, y)
    have hCont_α : ContinuousOn α I :=
      hCont_K2.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hyW⟩)
    have hSub_PW : α '' I ⊆ W := by
      rintro _ ⟨t, ht, rfl⟩
      exact hMaps_K2 t ht y hyW
    have hPre_P : IsPreconnected (α '' I) := isPreconnected_Icc.image α hCont_α
    have hP_AB : α '' I ⊆ A ∪ B := Set.Subset.trans hSub_PW hW_AB
    have hP_disj : (α '' I) ∩ (A ∩ B) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hzP, hzAB⟩
      have hzW : z ∈ W ∩ (A ∩ B) := ⟨hSub_PW hzP, hzAB⟩
      rwa [hW_disj] at hzW
    rcases isPreconnected_iff_subset_of_disjoint.mp hPre_P A B hA hB hP_AB hP_disj with hPA | hPB
    · have hy_mem : y ∈ α '' I := ⟨1, h1_I, (hEnd_K2 y hyW).2⟩
      exact hPA hy_mem
    · exfalso
      have hz0_P : J_inc (Φ_ret y) ∈ α '' I := ⟨0, h0_I, (hEnd_K2 y hyW).1⟩
      have hz0_B : J_inc (Φ_ret y) ∈ B := hPB hz0_P
      have hz0_J : J_inc (Φ_ret y) ∈ J_img := Set.mem_image_of_mem J_inc (hMaps_ret hyW)
      have hz0_A : J_inc (Φ_ret y) ∈ A := hJA hz0_J
      have hz0_W : J_inc (Φ_ret y) ∈ W := hSub_JW hz0_J
      have hz0_inter : J_inc (Φ_ret y) ∈ W ∩ (A ∩ B) := ⟨hz0_W, hz0_A, hz0_B⟩
      rw [hW_disj] at hz0_inter
      exact hz0_inter
  have hPreconn_W : IsPreconnected W := by
    refine isPreconnected_iff_subset_of_disjoint.mpr ?_
    intro U V hU hV hW_UV hW_disj
    have hJ_UV : J_img ⊆ U ∪ V := Set.Subset.trans hSub_JW hW_UV
    have hJ_disj : J_img ∩ (U ∩ V) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hzJ, hzUV⟩
      have hzW : z ∈ W ∩ (U ∩ V) := ⟨hSub_JW hzJ, hzUV⟩
      rwa [hW_disj] at hzW
    rcases isPreconnected_iff_subset_of_disjoint.mp hPreconn_J U V hU hV hJ_UV hJ_disj with hJU | hJV
    · exact Or.inl (hLiftSub U V hU hV hW_UV hW_disj hJU)
    · have hW_VU : W ⊆ V ∪ U := by rwa [Set.union_comm]
      have hW_disj' : W ∩ (V ∩ U) = ∅ := by rwa [Set.inter_comm V U]
      exact Or.inr (hLiftSub V U hV hU hW_VU hW_disj' hJV)
  refine ⟨hPreconn_W, ?_⟩
  intro γ hCont_γ hLoop_γ hMaps_γ hNull_PA
  rcases hNull_PA with ⟨H_S, hCont_HS, hMaps_HS, hEnd_HS, hLoop_HS⟩
  have hy0 : γ 0 ∈ W := hMaps_γ h0_I
  let D₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 4) ×ˢ I
  let D₂ : Set (ℝ × ℝ) := Set.Icc (1 / 4 : ℝ) (1 / 2) ×ˢ I
  let D₃ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ I
  let D₄ : Set (ℝ × ℝ) := Set.Icc (3 / 4 : ℝ) (7 / 8) ×ˢ I
  let D₅ : Set (ℝ × ℝ) := Set.Icc (7 / 8 : ℝ) 1 ×ˢ I
  let F₁ : ℝ × ℝ → R3 := fun p => K₂ (1 - 4 * p.1, γ p.2)
  let F₂ : ℝ × ℝ → R3 := fun p => J_inc (L_hom (4 * p.1 - 1, γ p.2))
  let F₃ : ℝ × ℝ → R3 := fun p => J_inc (H_S (4 * p.1 - 2, p.2))
  let F₄ : ℝ × ℝ → R3 := fun p => J_inc (L_hom (7 - 8 * p.1, γ 0))
  let F₅ : ℝ × ℝ → R3 := fun p => K₂ (8 * p.1 - 7, γ 0)
  let H_W : ℝ × ℝ → R3 := fun p =>
    if p.1 ≤ 1 / 4 then F₁ p
    else if p.1 ≤ 1 / 2 then F₂ p
    else if p.1 ≤ 3 / 4 then F₃ p
    else if p.1 ≤ 7 / 8 then F₄ p
    else F₅ p
  have hSeam1 : ∀ t ∈ I, F₁ (1 / 4, t) = F₂ (1 / 4, t) := by
    intro t ht
    have hyt : γ t ∈ W := hMaps_γ ht
    dsimp only [F₁, F₂]
    rw [show (1 : ℝ) - 4 * (1 / 4) = 0 by norm_num,
        show (4 : ℝ) * (1 / 4) - 1 = 0 by norm_num,
        (hEnd_K2 (γ t) hyt).1,
        (hEnd_Lhom (γ t) hyt).1]
  have hSeam2 : ∀ t ∈ I, F₂ (1 / 2, t) = F₃ (1 / 2, t) := by
    intro t ht
    have hyt : γ t ∈ W := hMaps_γ ht
    dsimp only [F₂, F₃]
    rw [show (4 : ℝ) * (1 / 2) - 1 = 1 by norm_num,
        show (4 : ℝ) * (1 / 2) - 2 = 0 by norm_num,
        (hEnd_Lhom (γ t) hyt).2,
        (hEnd_HS t ht).1]
    rfl
  have hSeam3 : ∀ t ∈ I, F₃ (3 / 4, t) = F₄ (3 / 4, t) := by
    intro t ht
    dsimp only [F₃, F₄]
    rw [show (4 : ℝ) * (3 / 4) - 2 = 1 by norm_num,
        show (7 : ℝ) - 8 * (3 / 4) = 1 by norm_num,
        (hEnd_HS t ht).2,
        (hEnd_Lhom (γ 0) hy0).2]
    rfl
  have hSeam4 : ∀ t ∈ I, F₄ (7 / 8, t) = F₅ (7 / 8, t) := by
    intro t _
    dsimp only [F₄, F₅]
    rw [show (7 : ℝ) - 8 * (7 / 8) = 0 by norm_num,
        show (8 : ℝ) * (7 / 8) - 7 = 0 by norm_num,
        (hEnd_Lhom (γ 0) hy0).1,
        (hEnd_K2 (γ 0) hy0).1]
  have hEq_1 : Set.EqOn H_W F₁ D₁ := by
    rintro ⟨s, t⟩ ⟨⟨_, hs_hi⟩, _⟩
    dsimp only [H_W]
    simp only [hs_hi, ↓reduceIte]
  have hEq_2 : Set.EqOn H_W F₂ D₂ := by
    rintro ⟨s, t⟩ ⟨⟨hs_lo, hs_hi⟩, ht⟩
    by_cases h1 : s ≤ 1 / 4
    · have hs_eq : s = 1 / 4 := le_antisymm h1 hs_lo
      dsimp only [H_W]
      simp only [h1, ↓reduceIte]
      rw [hs_eq]
      exact hSeam1 t ht
    · dsimp only [H_W]
      simp only [h1, hs_hi, ↓reduceIte]
  have hEq_3 : Set.EqOn H_W F₃ D₃ := by
    rintro ⟨s, t⟩ ⟨⟨hs_lo, hs_hi⟩, ht⟩
    have hnot1 : ¬ (s ≤ 1 / 4) := by linarith
    by_cases h2 : s ≤ 1 / 2
    · have hs_eq : s = 1 / 2 := le_antisymm h2 hs_lo
      dsimp only [H_W]
      simp only [hnot1, h2, ↓reduceIte]
      rw [hs_eq]
      exact hSeam2 t ht
    · dsimp only [H_W]
      simp only [hnot1, h2, hs_hi, ↓reduceIte]
  have hEq_4 : Set.EqOn H_W F₄ D₄ := by
    rintro ⟨s, t⟩ ⟨⟨hs_lo, hs_hi⟩, ht⟩
    have hnot1 : ¬ (s ≤ 1 / 4) := by linarith
    have hnot2 : ¬ (s ≤ 1 / 2) := by linarith
    by_cases h3 : s ≤ 3 / 4
    · have hs_eq : s = 3 / 4 := le_antisymm h3 hs_lo
      dsimp only [H_W]
      simp only [hnot1, hnot2, h3, ↓reduceIte]
      rw [hs_eq]
      exact hSeam3 t ht
    · dsimp only [H_W]
      simp only [hnot1, hnot2, h3, hs_hi, ↓reduceIte]
  have hEq_5 : Set.EqOn H_W F₅ D₅ := by
    rintro ⟨s, t⟩ ⟨⟨hs_lo, _⟩, ht⟩
    have hnot1 : ¬ (s ≤ 1 / 4) := by linarith
    have hnot2 : ¬ (s ≤ 1 / 2) := by linarith
    have hnot3 : ¬ (s ≤ 3 / 4) := by linarith
    by_cases h4 : s ≤ 7 / 8
    · have hs_eq : s = 7 / 8 := le_antisymm h4 hs_lo
      dsimp only [H_W]
      simp only [hnot1, hnot2, hnot3, h4, ↓reduceIte]
      rw [hs_eq]
      exact hSeam4 t ht
    · dsimp only [H_W]
      simp only [hnot1, hnot2, hnot3, h4, ↓reduceIte]
  have hCont_γ_snd : ∀ S : Set ℝ, ContinuousOn (fun p : ℝ × ℝ => γ p.2) (S ×ˢ I) :=
    fun S => hCont_γ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hCont_F1 : ContinuousOn F₁ D₁ := by
    have hAff1 : Continuous (fun p : ℝ × ℝ => 1 - 4 * p.1) :=
      continuous_const.sub (continuous_const.mul continuous_fst)
    exact hCont_K2.comp (hAff1.continuousOn.prodMk (hCont_γ_snd _))
      (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hMaps_γ hp.2⟩)
  have hCont_F2 : ContinuousOn F₂ D₂ := by
    have hAff2 : Continuous (fun p : ℝ × ℝ => 4 * p.1 - 1) :=
      (continuous_const.mul continuous_fst).sub continuous_const
    have hInner2 : ContinuousOn (fun p : ℝ × ℝ => L_hom (4 * p.1 - 1, γ p.2)) D₂ :=
      hCont_Lhom.comp (hAff2.continuousOn.prodMk (hCont_γ_snd _))
        (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hMaps_γ hp.2⟩)
    exact hCont_inc.comp hInner2
      (fun p hp => hMaps_Lhom _ ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ _ (hMaps_γ hp.2))
  have hCont_F3 : ContinuousOn F₃ D₃ := by
    have hAff3 : Continuous (fun p : ℝ × ℝ => (4 * p.1 - 2, p.2)) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
    have hInner3 : ContinuousOn (fun p : ℝ × ℝ => H_S (4 * p.1 - 2, p.2)) D₃ :=
      hCont_HS.comp hAff3.continuousOn
        (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
    exact hCont_inc.comp hInner3
      (fun p hp => hMaps_HS _ ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ _ hp.2)
  have hCont_F4 : ContinuousOn F₄ D₄ := by
    have hAff4 : Continuous (fun p : ℝ × ℝ => (7 - 8 * p.1, γ 0)) :=
      (continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_const
    have hInner4 : ContinuousOn (fun p : ℝ × ℝ => L_hom (7 - 8 * p.1, γ 0)) D₄ :=
      hCont_Lhom.comp hAff4.continuousOn
        (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hy0⟩)
    exact hCont_inc.comp hInner4
      (fun p hp => hMaps_Lhom _ ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩ _ hy0)
  have hCont_F5 : ContinuousOn F₅ D₅ := by
    have hAff5 : Continuous (fun p : ℝ × ℝ => (8 * p.1 - 7, γ 0)) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_const
    exact hCont_K2.comp hAff5.continuousOn
      (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hy0⟩)
  have hCl1 : IsClosed D₁ := isClosed_Icc.prod isClosed_Icc
  have hCl2 : IsClosed D₂ := isClosed_Icc.prod isClosed_Icc
  have hCl3 : IsClosed D₃ := isClosed_Icc.prod isClosed_Icc
  have hCl4 : IsClosed D₄ := isClosed_Icc.prod isClosed_Icc
  have hCl5 : IsClosed D₅ := isClosed_Icc.prod isClosed_Icc
  have hCl12 : IsClosed (D₁ ∪ D₂) := hCl1.union hCl2
  have hCl123 : IsClosed ((D₁ ∪ D₂) ∪ D₃) := hCl12.union hCl3
  have hCl1234 : IsClosed (((D₁ ∪ D₂) ∪ D₃) ∪ D₄) := hCl123.union hCl4
  have hCont_HW12 : ContinuousOn H_W (D₁ ∪ D₂) :=
    (hCont_F1.congr hEq_1).union_of_isClosed (hCont_F2.congr hEq_2) hCl1 hCl2
  have hCont_HW123 : ContinuousOn H_W ((D₁ ∪ D₂) ∪ D₃) :=
    hCont_HW12.union_of_isClosed (hCont_F3.congr hEq_3) hCl12 hCl3
  have hCont_HW1234 : ContinuousOn H_W (((D₁ ∪ D₂) ∪ D₃) ∪ D₄) :=
    hCont_HW123.union_of_isClosed (hCont_F4.congr hEq_4) hCl123 hCl4
  have hCont_HW_union : ContinuousOn H_W ((((D₁ ∪ D₂) ∪ D₃) ∪ D₄) ∪ D₅) :=
    hCont_HW1234.union_of_isClosed (hCont_F5.congr hEq_5) hCl1234 hCl5
  have hUnion_D : ((((D₁ ∪ D₂) ∪ D₃) ∪ D₄) ∪ D₅) = I ×ˢ I := by
    ext ⟨s, t⟩
    constructor
    · rintro ((((h1 | h2) | h3) | h4) | h5)
      · exact ⟨⟨h1.1.1, by linarith [h1.1.2]⟩, h1.2⟩
      · exact ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩, h2.2⟩
      · exact ⟨⟨by linarith [h3.1.1], by linarith [h3.1.2]⟩, h3.2⟩
      · exact ⟨⟨by linarith [h4.1.1], by linarith [h4.1.2]⟩, h4.2⟩
      · exact ⟨⟨by linarith [h5.1.1], h5.1.2⟩, h5.2⟩
    · rintro ⟨⟨hs0, hs1⟩, ht⟩
      rcases le_total s (1 / 4) with h1 | h1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hs0, h1⟩, ht⟩)))
      · rcases le_total s (1 / 2) with h2 | h2
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, ht⟩)))
        · rcases le_total s (3 / 4) with h3 | h3
          · exact Or.inl (Or.inl (Or.inr ⟨⟨h2, h3⟩, ht⟩))
          · rcases le_total s (7 / 8) with h4 | h4
            · exact Or.inl (Or.inr ⟨⟨h3, h4⟩, ht⟩)
            · exact Or.inr ⟨⟨h4, hs1⟩, ht⟩
  have hCont_HW : ContinuousOn H_W (I ×ˢ I) := by
    rwa [hUnion_D] at hCont_HW_union
  refine ⟨H_W, hCont_HW, ?_, ?_, ?_⟩
  · intro s hs t ht
    have hmem : (s, t) ∈ ((((D₁ ∪ D₂) ∪ D₃) ∪ D₄) ∪ D₅) := by
      rw [hUnion_D]
      exact ⟨hs, ht⟩
    rcases hmem with ((((h1 | h2) | h3) | h4) | h5)
    · rw [hEq_1 h1]
      exact hMaps_K2 _ ⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩ _ (hMaps_γ h1.2)
    · rw [hEq_2 h2]
      exact hMaps_inc (hMaps_Lhom _ ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩ _ (hMaps_γ h2.2))
    · rw [hEq_3 h3]
      exact hMaps_inc (hMaps_HS _ ⟨by linarith [h3.1.1], by linarith [h3.1.2]⟩ _ h3.2)
    · rw [hEq_4 h4]
      exact hMaps_inc (hMaps_Lhom _ ⟨by linarith [h4.1.2], by linarith [h4.1.1]⟩ _ hy0)
    · rw [hEq_5 h5]
      exact hMaps_K2 _ ⟨by linarith [h5.1.1], by linarith [h5.1.2]⟩ _ hy0
  · intro t ht
    refine ⟨?_, ?_⟩
    · have h0_mem : ((0 : ℝ), t) ∈ D₁ := ⟨⟨by norm_num, by norm_num⟩, ht⟩
      rw [hEq_1 h0_mem]
      dsimp only [F₁]
      rw [show (1 : ℝ) - 4 * 0 = 1 by norm_num]
      exact (hEnd_K2 (γ t) (hMaps_γ ht)).2
    · have h1_mem : ((1 : ℝ), t) ∈ D₅ := ⟨⟨by norm_num, by norm_num⟩, ht⟩
      rw [hEq_5 h1_mem]
      dsimp only [F₅]
      rw [show (8 : ℝ) * 1 - 7 = 1 by norm_num]
      exact (hEnd_K2 (γ 0) hy0).2
  · intro s _
    by_cases h1 : s ≤ 1 / 4
    · dsimp only [H_W, F₁]
      simp only [h1, ↓reduceIte, hLoop_γ]
    · by_cases h2 : s ≤ 1 / 2
      · dsimp only [H_W, F₂]
        simp only [h1, h2, ↓reduceIte, hLoop_γ]
      · by_cases h3 : s ≤ 3 / 4
        · dsimp only [H_W, F₃]
          simp only [h1, h2, h3, ↓reduceIte]
          rw [hLoop_HS (4 * s - 2) ⟨by linarith, by linarith⟩]
        · by_cases h4 : s ≤ 7 / 8
          · dsimp only [H_W, F₄]
            simp only [h1, h2, h3, h4, ↓reduceIte]
          · dsimp only [H_W, F₅]
            simp only [h1, h2, h3, h4, ↓reduceIte]

