import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part02
import Submission.TraceSibling.Part25

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slide2_polar_uturn_normalization (B_sub R_in K_sum : Knot) (avoid : Set R3) (r_tube : ℝ)
    (τ₁ τ_sum : ℝ × (ℝ × ℝ) → R3)
    (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
    (hSimp_sub : IsSimplePoly slide2SubdivVerts)
    (hValid_sub : ValidRoundingRadius slide2SubdivVerts (1 / 1024 : ℝ))
    (hB_sub : B_sub.curve = smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ))
    (hRin : IsInnerRLongitude R_in)
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096)
    (hWit : IsRBGBandSumWitness B_sub (-2) R_in 0 K_sum 0 avoid
      τ₁ (slide2Tau2 r_tube) τ_sum 1 (slide2BetaBox r_tube)
      (slide2Delta1 r_tube) r_tube (Real.pi / 2) Real.pi (3 * Real.pi / 2)
      σ₁ σ₂ γ₁ γ₂) :
    ∃ (K_std : Knot) (Γ_norm : ℝ → ℝ → R3),
      K_std.curve = slide2StdCurve r_tube ∧
      IsSmoothKnotFamily Γ_norm ∧
      Set.range (Γ_norm 0) = Set.range K_sum.curve ∧
      Set.range (Γ_norm 1) = Set.range K_std.curve ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_norm t)) avoid :=
by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  
  rcases hWit with ⟨_hε, hβ_smooth, hβ_inj, hβ_det,
    hδ₁_pos, hδ₁_lt, hδ₂_pos, hδ₂_lt,
    _hθb_pos, _hθbc, _hθcd, _hθd_lt,
    hσ₁_smooth, hσ₂_smooth, hσ₁_deriv, hσ₁_0, hσ₁_b, hσ₂_deriv, hσ₂_c, hσ₂_d,
    _hγ₁_smooth, _hγ₂_smooth, _hγ₁_inj, _hγ₂_inj,
    hγ₁_b, hγ₁_c, hγ₂_d, hγ₂_2pi,
    hγ₁_box, hγ₂_box, _hγ₁_star, _hγ₂_star,
    hT₁, hT₂, hT_sum,
    _hDisj₁₂, hAv₁, hAv₂, hAvβ, _hDisjβ₂,
    hOv₁, hNonRe₁, hOv₂, hNonRe₂, hBranches⟩
  have hWit_copy : IsRBGBandSumWitness B_sub (-2) R_in 0 K_sum 0 avoid
      τ₁ (slide2Tau2 r_tube) τ_sum 1 (slide2BetaBox r_tube)
      (slide2Delta1 r_tube) r_tube (Real.pi / 2) Real.pi (3 * Real.pi / 2)
      σ₁ σ₂ γ₁ γ₂ :=
    ⟨_hε, hβ_smooth, hβ_inj, hβ_det,
      hδ₁_pos, hδ₁_lt, hδ₂_pos, hδ₂_lt,
      _hθb_pos, _hθbc, _hθcd, _hθd_lt,
      hσ₁_smooth, hσ₂_smooth, hσ₁_deriv, hσ₁_0, hσ₁_b, hσ₂_deriv, hσ₂_c, hσ₂_d,
      _hγ₁_smooth, _hγ₂_smooth, _hγ₁_inj, _hγ₂_inj,
      hγ₁_b, hγ₁_c, hγ₂_d, hγ₂_2pi,
      hγ₁_box, hγ₂_box, _hγ₁_star, _hγ₂_star,
      hT₁, hT₂, hT_sum,
      _hDisj₁₂, hAv₁, hAv₂, hAvβ, _hDisjβ₂,
      hOv₁, hNonRe₁, hOv₂, hNonRe₂, hBranches⟩
  have hw0 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    unfold openDisk2
    norm_num
  have hw_q : ((1 / 4 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    unfold openDisk2
    norm_num
  rcases hBranches (0, 0) hw0 with ⟨hBr1, _hBr2, hBr3, _hBr4⟩
  have hKsum_Q1 : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      K_sum.curve θ = τ₁ (σ₁ θ, (0, 0)) := by
    intro θ hθ
    rw [← hT_sum.2.2.1 θ, hBr1 θ hθ]
    norm_num
  have hKsum_Q3 : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
      K_sum.curve θ = slide2Tau2 r_tube (σ₂ θ, (1 / 4, 0)) := by
    intro θ hθ
    rw [← hT_sum.2.2.1 θ, hBr3 θ hθ]
    norm_num
  
  rcases slide2_std_uturn_and_sigma_calculus with ⟨hChi, hUStdPkg, hSigPkg⟩
  rcases hChi with ⟨_hChi_sm, hChi0, hChi1, _hChi_Icc, _hChi_sym, _hChi_pos⟩
  rcases hUStdPkg with ⟨hU_sm, hV_sm, hUV_left, hUV_right, hUV_mid, hUV_inj, hUV_star, hUV_polar⟩
  have hUV_star0 : ∀ s : ℝ,
      1 / 8 < (slide2UStd s + 1) * deriv slide2VStd s - slide2VStd s * deriv slide2UStd s := by
    intro s
    have h0 := hUV_star s 0 le_rfl
    simpa [add_zero] using h0
  obtain ⟨K_std, hK_std⟩ := slide2_std_curve_is_knot
    ⟨hU_sm, hV_sm, hUV_left, hUV_right, hUV_mid, hUV_inj, hUV_star0⟩
    hSigPkg B_sub R_in K_sum avoid r_tube τ₁ τ_sum σ₁ σ₂ γ₁ γ₂
    hB_sub hr_pos hr_le hWit_copy
  obtain ⟨κ, η, c₁, c₂, hκ_mem, hη_mem, hc₁_sm, hc₂_sm,
      hc₁_Ksum, hc₂_Ksum, hc₁_left, hc₁_mid_eq, hc₁_right,
      hc₂_left, hc₂_mid_eq, hc₂_right, hc₁_star, hc₂_star⟩ :=
    slide2_beta_box_seam_pullback_smooth hChi0 hChi1
      B_sub R_in K_sum avoid r_tube τ₁ τ_sum σ₁ σ₂ γ₁ γ₂
      hr_pos hr_le hWit_copy
  have hκ_pos : 0 < κ := hκ_mem.1
  have hκ_le : κ ≤ 1 / 8 := hκ_mem.2
  have hη_pos : 0 < η := hη_mem.1
  have hη_lt : η < Real.pi / 8 := hη_mem.2
  rcases hUV_polar κ hκ_mem with ⟨hΦ_den, _hΦ_sm, hΦ_mono, Ψ_inv, hΨ_sm, hΨ_left, hΨ_right⟩
  have hc₁_L : c₁ (Real.pi / 2) = (-1, -3 / 4) := by
    rw [hc₁_mid_eq (Real.pi / 2) ⟨le_rfl, by linarith⟩, hγ₁_b]
  have hc₁_R : c₁ Real.pi = (-1, 3 / 4) := by
    rw [hc₁_mid_eq Real.pi ⟨by linarith, le_rfl⟩, hγ₁_c]
  have hc₁_mid : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      (c₁ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (c₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro θ hθ
    rw [hc₁_mid_eq θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩]
    exact hγ₁_box θ hθ
  have hc₂_L : c₂ (3 * Real.pi / 2) = (-1, -3 / 4) := by
    rw [hc₂_mid_eq (3 * Real.pi / 2) ⟨le_rfl, by linarith⟩, hγ₂_d]
    norm_num
  have hc₂_R : c₂ (2 * Real.pi) = (-1, 3 / 4) := by
    rw [hc₂_mid_eq (2 * Real.pi) ⟨by linarith, le_rfl⟩, hγ₂_2pi]
    norm_num
  have hc₂_mid : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      (c₂ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (c₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro θ hθ
    rw [hc₂_mid_eq θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩]
    rcases hγ₂_box θ hθ with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨H₁, hH₁_sm, hH₁_col, hH₁_0, hH₁_1, hH₁_box, hH₁_inj, hH₁_imm⟩ :=
    planar_shifted_polar_uturn_homotopy
      ⟨hU_sm, hV_sm, hUV_left, hUV_right, hUV_mid⟩
      κ η (Real.pi / 2) Real.pi Ψ_inv c₁ hκ_mem hη_pos (by linarith)
      ⟨hΦ_den, hΦ_mono, hΨ_sm, hΨ_left, hΨ_right⟩
      hc₁_sm hc₁_left hc₁_L hc₁_mid hc₁_R hc₁_right hc₁_star
  obtain ⟨H₂, hH₂_sm, hH₂_col, hH₂_0, hH₂_1, hH₂_box, hH₂_inj, hH₂_imm⟩ :=
    planar_shifted_polar_uturn_homotopy
      ⟨hU_sm, hV_sm, hUV_left, hUV_right, hUV_mid⟩
      κ η (3 * Real.pi / 2) (2 * Real.pi) Ψ_inv c₂ hκ_mem hη_pos (by linarith)
      ⟨hΦ_den, hΦ_mono, hΨ_sm, hΨ_left, hΨ_right⟩
      hc₂_sm hc₂_left hc₂_L hc₂_mid hc₂_R hc₂_right hc₂_star
  
  let Γ_norm : ℝ → ℝ → R3 := fun t θ =>
    let u := θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)
    if u ≤ Real.pi / 2 then
      K_sum.curve u
    else if u ≤ Real.pi then
      slide2BetaBox r_tube ((H₁ t u).1, ((H₁ t u).2, 0))
    else if u ≤ 3 * Real.pi / 2 then
      K_sum.curve u
    else
      slide2BetaBox r_tube (-(H₂ t u).1, (-(H₂ t u).2, 0))
  
  have hFloorEq : ∀ (θ : ℝ) (k : ℤ),
      0 ≤ θ - 2 * Real.pi * (k : ℝ) →
      θ - 2 * Real.pi * (k : ℝ) < 2 * Real.pi →
      Int.floor (θ / (2 * Real.pi)) = k := by
    intro θ k hlo hhi
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ h2pi_pos]
      linarith
    · rw [div_lt_iff₀ h2pi_pos]
      linarith
  have hModBounds : ∀ θ : ℝ,
      let u := θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)
      0 ≤ u ∧ u < 2 * Real.pi := by
    intro θ
    dsimp only
    have hlo : (Int.floor (θ / (2 * Real.pi)) : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hhi : θ / (2 * Real.pi) < (Int.floor (θ / (2 * Real.pi)) : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 := (le_div_iff₀ h2pi_pos).mp hlo
    have h2 := (div_lt_iff₀ h2pi_pos).mp hhi
    exact ⟨by linarith, by linarith⟩
  have hModPer : ∀ θ : ℝ,
      (θ + 2 * Real.pi) - 2 * Real.pi * (Int.floor ((θ + 2 * Real.pi) / (2 * Real.pi)) : ℝ) =
        θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) := by
    intro θ
    have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp [ne_of_gt h2pi_pos]
    rw [hdiv, Int.floor_add_one]
    push_cast
    ring
  have hΓ_per : ∀ (t θ : ℝ), Γ_norm t (θ + 2 * Real.pi) = Γ_norm t θ := by
    intro t θ
    dsimp only [Γ_norm]
    rw [hModPer θ]
  have hKsum_per_int : ∀ (θ : ℝ) (k : ℤ),
      K_sum.curve (θ - 2 * Real.pi * (k : ℝ)) = K_sum.curve θ := by
    intro θ k
    have hPer : Function.Periodic K_sum.curve (2 * Real.pi) := K_sum.periodic
    have heq : θ - 2 * Real.pi * (k : ℝ) = θ - (k : ℝ) * (2 * Real.pi) := by ring
    rw [heq]
    exact hPer.sub_int_mul_eq k
  
  have hΓ_Q1 : ∀ (t : ℝ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
      Γ_norm t θ = K_sum.curve θ := by
    intro t θ hθ
    have hk0 : Int.floor (θ / (2 * Real.pi)) = 0 :=
      hFloorEq θ 0 (by simpa using hθ.1) (by simp; linarith [hθ.2])
    dsimp only [Γ_norm]
    rw [hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero, if_pos hθ.2]
  have hΓ_Q3 : ∀ (t : ℝ) (θ : ℝ), θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) →
      Γ_norm t θ = K_sum.curve θ := by
    intro t θ hθ
    have hk0 : Int.floor (θ / (2 * Real.pi)) = 0 :=
      hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
    dsimp only [Γ_norm]
    rw [hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [if_neg (by linarith [hθ.1])]
    by_cases hpi : θ ≤ Real.pi
    · have hθ_eq : θ = Real.pi := le_antisymm hpi hθ.1
      rw [if_pos hpi, hθ_eq]
      have hcol : H₁ t Real.pi = c₁ Real.pi :=
        hH₁_col t Real.pi (Or.inr ⟨le_rfl, by linarith⟩)
      rw [hcol, ← hc₁_Ksum Real.pi ⟨by linarith, by linarith⟩]
    · rw [if_neg hpi, if_pos hθ.2]
  
  have hH₁_in_box : ∀ (t u : ℝ), u ∈ Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η) →
      ((H₁ t u).1, ((H₁ t u).2, (0 : ℝ))) ∈ openBandBox3 := by
    intro t u hu
    unfold openBandBox3
    by_cases huL : u ≤ Real.pi / 2
    · have hcol := hH₁_col t u (Or.inl ⟨hu.1, huL⟩)
      have hc := hc₁_left u ⟨hu.1, huL⟩
      rw [hcol]
      exact ⟨⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, ⟨by linarith [hc.2], by linarith [hc.2]⟩,
        by norm_num⟩
    · by_cases huR : Real.pi ≤ u
      · have hcol := hH₁_col t u (Or.inr ⟨huR, hu.2⟩)
        have hc := hc₁_right u ⟨huR, hu.2⟩
        rw [hcol]
        exact ⟨⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩,
          ⟨by linarith [hc.2], by linarith [hc.2]⟩, by norm_num⟩
      · push_neg at huL huR
        have hb := hH₁_box t u ⟨huL, huR⟩
        exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
          ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩, by norm_num⟩
  have hH₂_in_box : ∀ (t w : ℝ), w ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) →
      (-(H₂ t w).1, (-(H₂ t w).2, (0 : ℝ))) ∈ openBandBox3 := by
    intro t w hw
    unfold openBandBox3
    by_cases hwL : w ≤ 3 * Real.pi / 2
    · have hcol := hH₂_col t w (Or.inl ⟨hw.1, hwL⟩)
      have hc := hc₂_left w ⟨hw.1, hwL⟩
      rw [hcol]
      exact ⟨⟨by linarith [hc.1.2], by linarith [hc.1.1]⟩, ⟨by linarith [hc.2], by linarith [hc.2]⟩,
        by norm_num⟩
    · by_cases hwR : 2 * Real.pi ≤ w
      · have hcol := hH₂_col t w (Or.inr ⟨hwR, hw.2⟩)
        have hc := hc₂_right w ⟨hwR, hw.2⟩
        rw [hcol]
        exact ⟨⟨by linarith [hc.1.2], by linarith [hc.1.1]⟩,
          ⟨by linarith [hc.2], by linarith [hc.2]⟩, by norm_num⟩
      · push_neg at hwL hwR
        have hb := hH₂_box t w ⟨hwL, hwR⟩
        exact ⟨⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩,
          ⟨by linarith [hb.2.2], by linarith [hb.2.1]⟩, by norm_num⟩
  
  have hβ_imm : ∀ (g : ℝ → ℝ × ℝ) (θ₀ : ℝ),
      DifferentiableAt ℝ g θ₀ →
      deriv g θ₀ ≠ (0, 0) →
      ((g θ₀).1, ((g θ₀).2, (0 : ℝ))) ∈ openBandBox3 →
      deriv (fun θ => slide2BetaBox r_tube ((g θ).1, ((g θ).2, 0))) θ₀ ≠ 0 := by
    intro g θ₀ hg hd hp
    let p : ℝ × (ℝ × ℝ) := ((g θ₀).1, ((g θ₀).2, 0))
    let L := fderiv ℝ (slide2BetaBox r_tube) p
    have hdet := hβ_det p hp
    have hβ_diff : DifferentiableAt ℝ (slide2BetaBox r_tube) p :=
      (hβ_smooth.differentiable (by decide)).differentiableAt
    have hg1 : HasDerivAt (fun θ => (g θ).1) (deriv g θ₀).1 θ₀ := hg.hasDerivAt.fst
    have hg2 : HasDerivAt (fun θ => (g θ).2) (deriv g θ₀).2 θ₀ := hg.hasDerivAt.snd
    have hg0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 θ₀ := hasDerivAt_const θ₀ 0
    have hEmb : HasDerivAt (fun θ => ((g θ).1, ((g θ).2, (0 : ℝ))))
        ((deriv g θ₀).1, ((deriv g θ₀).2, 0)) θ₀ :=
      hg1.prodMk (hg2.prodMk hg0)
    have hComp : HasDerivAt ((slide2BetaBox r_tube) ∘ fun θ => ((g θ).1, ((g θ).2, (0 : ℝ))))
        (L ((deriv g θ₀).1, ((deriv g θ₀).2, 0))) θ₀ :=
      HasFDerivAt.comp_hasDerivAt θ₀ hβ_diff.hasFDerivAt hEmb
    intro hZero
    have hL0 : L ((deriv g θ₀).1, ((deriv g θ₀).2, 0)) = 0 := by
      rw [← hComp.deriv]
      exact hZero
    have hVecEq : ((deriv g θ₀).1, ((deriv g θ₀).2, (0 : ℝ))) =
        (deriv g θ₀).1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
        (deriv g θ₀).2 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
      ext <;> simp
    rw [hVecEq, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul] at hL0
    change 0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) at hdet
    by_cases hd1 : (deriv g θ₀).1 = 0
    · have hd2 : (deriv g θ₀).2 ≠ 0 := by
        intro hd2
        apply hd
        exact Prod.ext hd1 hd2
      rw [hd1, zero_smul, zero_add] at hL0
      have hv2 : L (0, (1, 0)) = 0 := (smul_eq_zero.mp hL0).resolve_left hd2
      rw [hv2] at hdet
      unfold det3Vec at hdet
      simp at hdet
    · have hv1 : L (1, (0, 0)) = (-((deriv g θ₀).2 / (deriv g θ₀).1)) • L (0, (1, 0)) := by
        have h1 : (deriv g θ₀).1 • L (1, (0, 0)) = -((deriv g θ₀).2 • L (0, (1, 0))) :=
          eq_neg_of_add_eq_zero_left hL0
        have h2 := congrArg ((deriv g θ₀).1⁻¹ • ·) h1
        simp only [inv_smul_smul₀ hd1, smul_neg, smul_smul] at h2
        rw [h2, ← neg_smul]
        congr 1
        ring
      rw [hv1] at hdet
      unfold det3Vec at hdet
      simp only [PiLp.smul_apply, smul_eq_mul] at hdet
      linarith [show (-((deriv g θ₀).2 / (deriv g θ₀).1) * L (0, (1, 0)) 0) *
          (L (0, (1, 0)) 1 * L (0, (0, 1)) 2 - L (0, (1, 0)) 2 * L (0, (0, 1)) 1) -
        (-((deriv g θ₀).2 / (deriv g θ₀).1) * L (0, (1, 0)) 1) *
          (L (0, (1, 0)) 0 * L (0, (0, 1)) 2 - L (0, (1, 0)) 2 * L (0, (0, 1)) 0) +
        (-((deriv g θ₀).2 / (deriv g θ₀).1) * L (0, (1, 0)) 2) *
          (L (0, (1, 0)) 0 * L (0, (0, 1)) 1 - L (0, (1, 0)) 1 * L (0, (0, 1)) 0) = 0 by ring]
  
  have hStrip2Eq : ∀ (k : ℤ) (t θ : ℝ),
      let u := θ - 2 * Real.pi * (k : ℝ)
      u ∈ Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η) →
      Γ_norm t θ = slide2BetaBox r_tube ((H₁ t u).1, ((H₁ t u).2, 0)) := by
    intro k t θ u hu
    have hk : Int.floor (θ / (2 * Real.pi)) = k :=
      hFloorEq θ k (by linarith [hu.1]) (by linarith [hu.2])
    dsimp only [Γ_norm]
    rw [hk]
    change (if u ≤ Real.pi / 2 then K_sum.curve u
      else if u ≤ Real.pi then slide2BetaBox r_tube ((H₁ t u).1, ((H₁ t u).2, 0))
      else if u ≤ 3 * Real.pi / 2 then K_sum.curve u
      else slide2BetaBox r_tube (-(H₂ t u).1, (-(H₂ t u).2, 0))) = _
    by_cases h1 : u ≤ Real.pi / 2
    · rw [if_pos h1, hc₁_Ksum u hu, hH₁_col t u (Or.inl ⟨hu.1, h1⟩)]
    · rw [if_neg h1]
      by_cases h2 : u ≤ Real.pi
      · rw [if_pos h2]
      · rw [if_neg h2]
        push_neg at h2
        have h3 : u ≤ 3 * Real.pi / 2 := by linarith [hu.2]
        rw [if_pos h3, hc₁_Ksum u hu, hH₁_col t u (Or.inr ⟨le_of_lt h2, hu.2⟩)]
  have hStrip4Eq : ∀ (m : ℤ) (t θ : ℝ),
      let w := θ - 2 * Real.pi * (m : ℝ)
      w ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) →
      Γ_norm t θ = slide2BetaBox r_tube (-(H₂ t w).1, (-(H₂ t w).2, 0)) := by
    intro m t θ w hw
    by_cases hw2 : w < 2 * Real.pi
    · have hm : Int.floor (θ / (2 * Real.pi)) = m :=
        hFloorEq θ m (by linarith [hw.1]) hw2
      dsimp only [Γ_norm]
      rw [hm]
      have hn1 : ¬ (w ≤ Real.pi / 2) := by linarith [hw.1]
      have hn2 : ¬ (w ≤ Real.pi) := by linarith [hw.1]
      rw [if_neg hn1, if_neg hn2]
      by_cases hw3 : w ≤ 3 * Real.pi / 2
      · rw [if_pos hw3, hc₂_Ksum w hw, hH₂_col t w (Or.inl ⟨hw.1, hw3⟩)]
      · rw [if_neg hw3]
    · push_neg at hw2
      have hm1 : Int.floor (θ / (2 * Real.pi)) = m + 1 := by
        apply hFloorEq θ (m + 1)
        · push_cast
          linarith [hw2]
        · push_cast
          linarith [hw.2]
      dsimp only [Γ_norm]
      rw [hm1]
      have hu_eq : θ - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) = w - 2 * Real.pi := by
        push_cast
        dsimp [w]
        ring
      rw [hu_eq]
      have hu_le : w - 2 * Real.pi ≤ Real.pi / 2 := by linarith [hw.2]
      rw [if_pos hu_le]
      have hPer : Function.Periodic K_sum.curve (2 * Real.pi) := K_sum.periodic
      have hKper : K_sum.curve (w - 2 * Real.pi) = K_sum.curve w := by
        simpa using hPer.sub_eq w
      rw [hKper, hc₂_Ksum w hw, hH₂_col t w (Or.inr ⟨hw2, hw.2⟩)]
  
  have hΓ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ_norm) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t₀, θ₀⟩
    let k : ℤ := Int.floor (θ₀ / (2 * Real.pi))
    let u₀ : ℝ := θ₀ - 2 * Real.pi * (k : ℝ)
    have hu₀_bds : 0 ≤ u₀ ∧ u₀ < 2 * Real.pi := hModBounds θ₀
    by_cases hc4a : u₀ < η
    · 
      let m : ℤ := k - 1
      let w₀ : ℝ := θ₀ - 2 * Real.pi * (m : ℝ)
      have hw₀_eq : w₀ = u₀ + 2 * Real.pi := by
        dsimp [w₀, u₀, m]
        push_cast
        ring
      let F₄ : ℝ × ℝ → R3 := fun p =>
        let q := H₂ p.1 (p.2 - 2 * Real.pi * (m : ℝ))
        slide2BetaBox r_tube (-q.1, (-q.2, 0))
      have hw₀_mem : w₀ ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) :=
        ⟨by linarith [hu₀_bds.1, hw₀_eq], by linarith [hc4a, hw₀_eq]⟩
      have hH₂_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry H₂) (t₀, w₀) :=
        hH₂_sm.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw₀_mem⟩)
      have hShift : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (p.1, p.2 - 2 * Real.pi * (m : ℝ))) :=
        contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
      have hQ : ContDiffAt ℝ (⊤ : ℕ∞)
          ((Function.uncurry H₂) ∘ fun p : ℝ × ℝ => (p.1, p.2 - 2 * Real.pi * (m : ℝ)))
          (t₀, θ₀) :=
        hH₂_at.comp (t₀, θ₀) hShift.contDiffAt
      have hEmb : ContDiff ℝ (⊤ : ℕ∞)
          (fun q : ℝ × ℝ => slide2BetaBox r_tube (-q.1, (-q.2, 0))) :=
        hβ_smooth.comp (contDiff_fst.neg.prodMk (contDiff_snd.neg.prodMk contDiff_const))
      have hF₄_at : ContDiffAt ℝ (⊤ : ℕ∞) F₄ (t₀, θ₀) :=
        hEmb.contDiffAt.comp (t₀, θ₀) hQ
      refine hF₄_at.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (t₀, θ₀) ∈ Set.univ ×ˢ Set.Ioo (θ₀ - η) (θ₀ + η) from
          ⟨trivial, ⟨by linarith, by linarith⟩⟩)] with ⟨t, θ⟩ ⟨_, hθ_in⟩
      have hw_in : θ - 2 * Real.pi * (m : ℝ) ∈
          Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) := by
        have hdiff : (θ - 2 * Real.pi * (m : ℝ)) - w₀ = θ - θ₀ := by
          dsimp [w₀]; ring
        exact ⟨by linarith [hu₀_bds.1, hw₀_eq, hθ_in.1, hdiff],
          by linarith [hc4a, hw₀_eq, hθ_in.2, hdiff]⟩
      exact hStrip4Eq m t θ hw_in
    · push_neg at hc4a
      by_cases hc1 : u₀ < Real.pi / 2
      · 
        have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hη_pos hc4a
        let δ := min u₀ (Real.pi / 2 - u₀)
        have hδ_pos : 0 < δ := lt_min hu₀_pos (by linarith)
        have hδ_le1 : δ ≤ u₀ := min_le_left _ _
        have hδ_le2 : δ ≤ Real.pi / 2 - u₀ := min_le_right _ _
        have hK_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K_sum.curve p.2) (t₀, θ₀) :=
          (K_sum.smooth.comp contDiff_snd).contDiffAt
        refine hK_sm.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
          (show (t₀, θ₀) ∈ Set.univ ×ˢ Set.Ioo (θ₀ - δ) (θ₀ + δ) from
            ⟨trivial, ⟨by linarith, by linarith⟩⟩)] with ⟨t, θ⟩ ⟨_, hθ_in⟩
        have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
          dsimp [u₀]; ring
        have hu_lo : 0 ≤ θ - 2 * Real.pi * (k : ℝ) := by linarith [hθ_in.1, hδ_le1, hdiff]
        have hu_hi : θ - 2 * Real.pi * (k : ℝ) ≤ Real.pi / 2 := by
          linarith [hθ_in.2, hδ_le2, hdiff]
        have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
          hFloorEq θ k hu_lo (by linarith [hu_hi])
        change Γ_norm t θ = K_sum.curve θ
        dsimp only [Γ_norm]
        rw [hk_eq, if_pos hu_hi]
        exact hKsum_per_int θ k
      · push_neg at hc1
        by_cases hc2 : u₀ ≤ Real.pi
        · 
          let F₂ : ℝ × ℝ → R3 := fun p =>
            let q := H₁ p.1 (p.2 - 2 * Real.pi * (k : ℝ))
            slide2BetaBox r_tube (q.1, (q.2, 0))
          have hu₀_mem : u₀ ∈ Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η) :=
            ⟨by linarith, by linarith⟩
          have hH₁_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry H₁) (t₀, u₀) :=
            hH₁_sm.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hu₀_mem⟩)
          have hShift : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : ℝ × ℝ => (p.1, p.2 - 2 * Real.pi * (k : ℝ))) :=
            contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
          have hQ : ContDiffAt ℝ (⊤ : ℕ∞)
              ((Function.uncurry H₁) ∘ fun p : ℝ × ℝ => (p.1, p.2 - 2 * Real.pi * (k : ℝ)))
              (t₀, θ₀) :=
            hH₁_at.comp (t₀, θ₀) hShift.contDiffAt
          have hEmb : ContDiff ℝ (⊤ : ℕ∞)
              (fun q : ℝ × ℝ => slide2BetaBox r_tube (q.1, (q.2, 0))) :=
            hβ_smooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
          have hF₂_at : ContDiffAt ℝ (⊤ : ℕ∞) F₂ (t₀, θ₀) :=
            hEmb.contDiffAt.comp (t₀, θ₀) hQ
          refine hF₂_at.congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
            (show (t₀, θ₀) ∈ Set.univ ×ˢ Set.Ioo (θ₀ - η) (θ₀ + η) from
              ⟨trivial, ⟨by linarith, by linarith⟩⟩)] with ⟨t, θ⟩ ⟨_, hθ_in⟩
          have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
            dsimp [u₀]; ring
          have hu_in : θ - 2 * Real.pi * (k : ℝ) ∈
              Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η) :=
            ⟨by linarith [hc1, hθ_in.1, hdiff], by linarith [hc2, hθ_in.2, hdiff]⟩
          exact hStrip2Eq k t θ hu_in
        · push_neg at hc2
          by_cases hc3 : u₀ < 3 * Real.pi / 2
          · 
            let δ := min (u₀ - Real.pi) (3 * Real.pi / 2 - u₀)
            have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
            have hδ_le1 : δ ≤ u₀ - Real.pi := min_le_left _ _
            have hδ_le2 : δ ≤ 3 * Real.pi / 2 - u₀ := min_le_right _ _
            have hK_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K_sum.curve p.2) (t₀, θ₀) :=
              (K_sum.smooth.comp contDiff_snd).contDiffAt
            refine hK_sm.congr_of_eventuallyEq ?_
            filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
              (show (t₀, θ₀) ∈ Set.univ ×ˢ Set.Ioo (θ₀ - δ) (θ₀ + δ) from
                ⟨trivial, ⟨by linarith, by linarith⟩⟩)] with ⟨t, θ⟩ ⟨_, hθ_in⟩
            have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
              dsimp [u₀]; ring
            have hu_gt_pi : Real.pi < θ - 2 * Real.pi * (k : ℝ) := by
              linarith [hθ_in.1, hδ_le1, hdiff]
            have hu_le_3pi2 : θ - 2 * Real.pi * (k : ℝ) ≤ 3 * Real.pi / 2 := by
              linarith [hθ_in.2, hδ_le2, hdiff]
            have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
              hFloorEq θ k (by linarith [hu_gt_pi]) (by linarith [hu_le_3pi2])
            change Γ_norm t θ = K_sum.curve θ
            dsimp only [Γ_norm]
            rw [hk_eq, if_neg (by linarith [hu_gt_pi]), if_neg (by linarith [hu_gt_pi]),
              if_pos hu_le_3pi2]
            exact hKsum_per_int θ k
          · 
            push_neg at hc3
            let F₄ : ℝ × ℝ → R3 := fun p =>
              let q := H₂ p.1 (p.2 - 2 * Real.pi * (k : ℝ))
              slide2BetaBox r_tube (-q.1, (-q.2, 0))
            have hu₀_mem : u₀ ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) :=
              ⟨by linarith, by linarith [hu₀_bds.2]⟩
            have hH₂_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry H₂) (t₀, u₀) :=
              hH₂_sm.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hu₀_mem⟩)
            have hShift : ContDiff ℝ (⊤ : ℕ∞)
                (fun p : ℝ × ℝ => (p.1, p.2 - 2 * Real.pi * (k : ℝ))) :=
              contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
            have hQ : ContDiffAt ℝ (⊤ : ℕ∞)
                ((Function.uncurry H₂) ∘ fun p : ℝ × ℝ => (p.1, p.2 - 2 * Real.pi * (k : ℝ)))
                (t₀, θ₀) :=
              hH₂_at.comp (t₀, θ₀) hShift.contDiffAt
            have hEmb : ContDiff ℝ (⊤ : ℕ∞)
                (fun q : ℝ × ℝ => slide2BetaBox r_tube (-q.1, (-q.2, 0))) :=
              hβ_smooth.comp (contDiff_fst.neg.prodMk (contDiff_snd.neg.prodMk contDiff_const))
            have hF₄_at : ContDiffAt ℝ (⊤ : ℕ∞) F₄ (t₀, θ₀) :=
              hEmb.contDiffAt.comp (t₀, θ₀) hQ
            refine hF₄_at.congr_of_eventuallyEq ?_
            filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
              (show (t₀, θ₀) ∈ Set.univ ×ˢ Set.Ioo (θ₀ - η) (θ₀ + η) from
                ⟨trivial, ⟨by linarith, by linarith⟩⟩)] with ⟨t, θ⟩ ⟨_, hθ_in⟩
            have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
              dsimp [u₀]; ring
            have hw_in : θ - 2 * Real.pi * (k : ℝ) ∈
                Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) :=
              ⟨by linarith [hc3, hθ_in.1, hdiff], by linarith [hu₀_bds.2, hθ_in.2, hdiff]⟩
            exact hStrip4Eq k t θ hw_in
  
  have hΓ_imm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₀ : ℝ, deriv (Γ_norm t) θ₀ ≠ 0 := by
    intro t _ht θ₀
    let k : ℤ := Int.floor (θ₀ / (2 * Real.pi))
    let u₀ : ℝ := θ₀ - 2 * Real.pi * (k : ℝ)
    have hu₀_bds : 0 ≤ u₀ ∧ u₀ < 2 * Real.pi := hModBounds θ₀
    by_cases hc4a : u₀ < η
    · let m : ℤ := k - 1
      let w₀ : ℝ := θ₀ - 2 * Real.pi * (m : ℝ)
      have hw₀_eq : w₀ = u₀ + 2 * Real.pi := by
        dsimp [w₀, u₀, m]; push_cast; ring
      have hw₀_mem : w₀ ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) :=
        ⟨by linarith [hu₀_bds.1, hw₀_eq], by linarith [hc4a, hw₀_eq]⟩
      let g : ℝ → ℝ × ℝ := fun θ =>
        let q := H₂ t (θ - 2 * Real.pi * (m : ℝ))
        (-q.1, -q.2)
      have hEv : Γ_norm t =ᶠ[nhds θ₀] fun θ => slide2BetaBox r_tube ((g θ).1, ((g θ).2, 0)) := by
        filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - η < θ₀) (by linarith : θ₀ < θ₀ + η)]
          with θ hθ_in
        have hdiff : (θ - 2 * Real.pi * (m : ℝ)) - w₀ = θ - θ₀ := by
          dsimp [w₀]; ring
        exact hStrip4Eq m t θ ⟨by linarith [hw₀_mem.1, hθ_in.1, hdiff],
          by linarith [hw₀_mem.2, hθ_in.2, hdiff]⟩
      rw [hEv.deriv_eq]
      have hH₂_diff_w₀ : DifferentiableAt ℝ (H₂ t) w₀ := by
        have hAt : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry H₂) (t, w₀) :=
          hH₂_sm.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw₀_mem⟩)
        have hPair : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => (t, w)) w₀ :=
          contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt
        exact ((hAt.comp w₀ hPair).differentiableAt (by decide))
      have hShiftHd : HasDerivAt (fun θ : ℝ => θ - 2 * Real.pi * (m : ℝ)) 1 θ₀ := by
        simpa using (hasDerivAt_id θ₀).sub_const (2 * Real.pi * (m : ℝ))
      have hCompHd : HasDerivAt (fun θ => H₂ t (θ - 2 * Real.pi * (m : ℝ)))
          (deriv (H₂ t) w₀) θ₀ := by
        have h0 := HasDerivAt.scomp θ₀ hH₂_diff_w₀.hasDerivAt hShiftHd
        rw [one_smul] at h0
        exact h0
      have hc1_hd : HasDerivAt (fun θ => (H₂ t (θ - 2 * Real.pi * (m : ℝ))).1)
          (deriv (H₂ t) w₀).1 θ₀ := hCompHd.fst
      have hc2_hd : HasDerivAt (fun θ => (H₂ t (θ - 2 * Real.pi * (m : ℝ))).2)
          (deriv (H₂ t) w₀).2 θ₀ := hCompHd.snd
      have hgHd : HasDerivAt g (-(deriv (H₂ t) w₀).1, -(deriv (H₂ t) w₀).2) θ₀ :=
        hc1_hd.neg.prodMk hc2_hd.neg
      have hg_nz : deriv g θ₀ ≠ (0, 0) := by
        rw [hgHd.deriv]
        intro h0
        apply hH₂_imm t w₀ hw₀_mem
        exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h0))
          (neg_eq_zero.mp (congrArg Prod.snd h0))
      exact hβ_imm g θ₀ hgHd.differentiableAt hg_nz (hH₂_in_box t w₀ hw₀_mem)
    · push_neg at hc4a
      by_cases hc1 : u₀ < Real.pi / 2
      · let δ := min u₀ (Real.pi / 2 - u₀)
        have hδ_pos : 0 < δ := lt_min (lt_of_lt_of_le hη_pos hc4a) (by linarith)
        have hδ_le1 : δ ≤ u₀ := min_le_left _ _
        have hδ_le2 : δ ≤ Real.pi / 2 - u₀ := min_le_right _ _
        have hEv : Γ_norm t =ᶠ[nhds θ₀] K_sum.curve := by
          filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - δ < θ₀) (by linarith : θ₀ < θ₀ + δ)]
            with θ hθ_in
          have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
            dsimp [u₀]; ring
          have hu_lo : 0 ≤ θ - 2 * Real.pi * (k : ℝ) := by linarith [hθ_in.1, hδ_le1, hdiff]
          have hu_hi : θ - 2 * Real.pi * (k : ℝ) ≤ Real.pi / 2 := by
            linarith [hθ_in.2, hδ_le2, hdiff]
          have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
            hFloorEq θ k hu_lo (by linarith [hu_hi])
          dsimp only [Γ_norm]
          rw [hk_eq, if_pos hu_hi]
          exact hKsum_per_int θ k
        rw [hEv.deriv_eq]
        exact K_sum.immersion θ₀
      · push_neg at hc1
        by_cases hc2 : u₀ ≤ Real.pi
        · have hu₀_mem : u₀ ∈ Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η) :=
            ⟨by linarith, by linarith⟩
          let g : ℝ → ℝ × ℝ := fun θ => H₁ t (θ - 2 * Real.pi * (k : ℝ))
          have hEv : Γ_norm t =ᶠ[nhds θ₀]
              fun θ => slide2BetaBox r_tube ((g θ).1, ((g θ).2, 0)) := by
            filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - η < θ₀) (by linarith : θ₀ < θ₀ + η)]
              with θ hθ_in
            have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
              dsimp [u₀]; ring
            exact hStrip2Eq k t θ ⟨by linarith [hc1, hθ_in.1, hdiff],
              by linarith [hc2, hθ_in.2, hdiff]⟩
          rw [hEv.deriv_eq]
          have hH₁_diff_u₀ : DifferentiableAt ℝ (H₁ t) u₀ := by
            have hAt : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry H₁) (t, u₀) :=
              hH₁_sm.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hu₀_mem⟩)
            have hPair : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => (t, u)) u₀ :=
              contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt
            exact ((hAt.comp u₀ hPair).differentiableAt (by decide))
          have hShiftHd : HasDerivAt (fun θ : ℝ => θ - 2 * Real.pi * (k : ℝ)) 1 θ₀ := by
            simpa using (hasDerivAt_id θ₀).sub_const (2 * Real.pi * (k : ℝ))
          have hgHd : HasDerivAt g (deriv (H₁ t) u₀) θ₀ := by
            have h0 := HasDerivAt.scomp θ₀ hH₁_diff_u₀.hasDerivAt hShiftHd
            rw [one_smul] at h0
            exact h0
          have hg_nz : deriv g θ₀ ≠ (0, 0) := by
            rw [hgHd.deriv]
            exact hH₁_imm t u₀ hu₀_mem
          exact hβ_imm g θ₀ hgHd.differentiableAt hg_nz (hH₁_in_box t u₀ hu₀_mem)
        · push_neg at hc2
          by_cases hc3 : u₀ < 3 * Real.pi / 2
          · let δ := min (u₀ - Real.pi) (3 * Real.pi / 2 - u₀)
            have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
            have hδ_le1 : δ ≤ u₀ - Real.pi := min_le_left _ _
            have hδ_le2 : δ ≤ 3 * Real.pi / 2 - u₀ := min_le_right _ _
            have hEv : Γ_norm t =ᶠ[nhds θ₀] K_sum.curve := by
              filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - δ < θ₀) (by linarith : θ₀ < θ₀ + δ)]
                with θ hθ_in
              have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
                dsimp [u₀]; ring
              have hu_gt_pi : Real.pi < θ - 2 * Real.pi * (k : ℝ) := by
                linarith [hθ_in.1, hδ_le1, hdiff]
              have hu_le_3pi2 : θ - 2 * Real.pi * (k : ℝ) ≤ 3 * Real.pi / 2 := by
                linarith [hθ_in.2, hδ_le2, hdiff]
              have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
                hFloorEq θ k (by linarith [hu_gt_pi]) (by linarith [hu_le_3pi2])
              dsimp only [Γ_norm]
              rw [hk_eq, if_neg (by linarith [hu_gt_pi]), if_neg (by linarith [hu_gt_pi]),
                if_pos hu_le_3pi2]
              exact hKsum_per_int θ k
            rw [hEv.deriv_eq]
            exact K_sum.immersion θ₀
          · push_neg at hc3
            have hu₀_mem : u₀ ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η) :=
              ⟨by linarith, by linarith [hu₀_bds.2]⟩
            let g : ℝ → ℝ × ℝ := fun θ =>
              let q := H₂ t (θ - 2 * Real.pi * (k : ℝ))
              (-q.1, -q.2)
            have hEv : Γ_norm t =ᶠ[nhds θ₀]
                fun θ => slide2BetaBox r_tube ((g θ).1, ((g θ).2, 0)) := by
              filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - η < θ₀) (by linarith : θ₀ < θ₀ + η)]
                with θ hθ_in
              have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
                dsimp [u₀]; ring
              exact hStrip4Eq k t θ ⟨by linarith [hc3, hθ_in.1, hdiff],
                by linarith [hu₀_bds.2, hθ_in.2, hdiff]⟩
            rw [hEv.deriv_eq]
            have hH₂_diff_u₀ : DifferentiableAt ℝ (H₂ t) u₀ := by
              have hAt : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry H₂) (t, u₀) :=
                hH₂_sm.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hu₀_mem⟩)
              have hPair : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => (t, w)) u₀ :=
                contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt
              exact ((hAt.comp u₀ hPair).differentiableAt (by decide))
            have hShiftHd : HasDerivAt (fun θ : ℝ => θ - 2 * Real.pi * (k : ℝ)) 1 θ₀ := by
              simpa using (hasDerivAt_id θ₀).sub_const (2 * Real.pi * (k : ℝ))
            have hCompHd : HasDerivAt (fun θ => H₂ t (θ - 2 * Real.pi * (k : ℝ)))
                (deriv (H₂ t) u₀) θ₀ := by
              have h0 := HasDerivAt.scomp θ₀ hH₂_diff_u₀.hasDerivAt hShiftHd
              rw [one_smul] at h0
              exact h0
            have hc1_hd : HasDerivAt (fun θ => (H₂ t (θ - 2 * Real.pi * (k : ℝ))).1)
                (deriv (H₂ t) u₀).1 θ₀ := hCompHd.fst
            have hc2_hd : HasDerivAt (fun θ => (H₂ t (θ - 2 * Real.pi * (k : ℝ))).2)
                (deriv (H₂ t) u₀).2 θ₀ := hCompHd.snd
            have hgHd : HasDerivAt g (-(deriv (H₂ t) u₀).1, -(deriv (H₂ t) u₀).2) θ₀ :=
              hc1_hd.neg.prodMk hc2_hd.neg
            have hg_nz : deriv g θ₀ ≠ (0, 0) := by
              rw [hgHd.deriv]
              intro h0
              apply hH₂_imm t u₀ hu₀_mem
              exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h0))
                (neg_eq_zero.mp (congrArg Prod.snd h0))
            exact hβ_imm g θ₀ hgHd.differentiableAt hg_nz (hH₂_in_box t u₀ hu₀_mem)
  
  have hMonoImg : ∀ (g : ℝ → ℝ) (a b : ℝ),
      a ≤ b →
      ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, 0 < deriv g x) →
      g '' Set.Icc a b = Set.Icc (g a) (g b) ∧
      (∀ x ∈ Set.Icc a b, g x ∈ Set.Icc (g a) (g b)) := by
    intro g a b hab hg_cont hg_pos
    have hg_mono : StrictMonoOn g (Set.Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) hg_cont
        (fun x hx => hg_pos x (interior_subset hx))
    have h_maps : ∀ x ∈ Set.Icc a b, g x ∈ Set.Icc (g a) (g b) := by
      intro x hx
      exact ⟨hg_mono.monotoneOn ⟨le_rfl, hab⟩ hx hx.1,
        hg_mono.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩
    refine ⟨Set.Subset.antisymm ?_ (intermediate_value_Icc hab hg_cont), h_maps⟩
    rintro y ⟨x, hx, rfl⟩
    exact h_maps x hx
  have hσ₁_img_bds := hMonoImg σ₁ 0 (Real.pi / 2) (by linarith)
    hσ₁_smooth.continuous.continuousOn hσ₁_deriv
  rw [hσ₁_0, hσ₁_b] at hσ₁_img_bds
  have hσ₂_img_bds := hMonoImg σ₂ Real.pi (3 * Real.pi / 2) (by linarith)
    hσ₂_smooth.continuous.continuousOn hσ₂_deriv
  rw [hσ₂_c, hσ₂_d] at hσ₂_img_bds
  
  have hNoCross_Q13_Box : ∀ (θ_a : ℝ) (u_b v_b : ℝ),
      (θ_a ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∨ θ_a ∈ Set.Icc Real.pi (3 * Real.pi / 2)) →
      -1 < u_b → u_b < 1 → -3 / 4 ≤ v_b → v_b ≤ 3 / 4 →
      K_sum.curve θ_a ≠ slide2BetaBox r_tube (u_b, (v_b, 0)) := by
    intro θ_a u_b v_b hθ_a hub_lo hub_hi hvb_lo hvb_hi hEq
    have hp_open : (u_b, (v_b, (0 : ℝ))) ∈ openBandBox3 := by
      unfold openBandBox3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
    have hp_closed : slide2BetaBox r_tube (u_b, (v_b, 0)) ∈
        (slide2BetaBox r_tube) '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
      refine ⟨(u_b, (v_b, 0)), ?_, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
    rcases hθ_a with hQ1 | hQ3
    · rw [hKsum_Q1 θ_a hQ1] at hEq
      let s₁ := σ₁ θ_a
      have hs₁_mem : s₁ ∈ Set.Icc (slide2Delta1 r_tube) (2 * Real.pi - slide2Delta1 r_tube) :=
        hσ₁_img_bds.2 θ_a hQ1
      by_cases hs_mid : (3 / 2) * slide2Delta1 r_tube ≤ s₁ ∧
          s₁ ≤ 2 * Real.pi - (3 / 2) * slide2Delta1 r_tube
      · have hNot := hNonRe₁ s₁ hs_mid (0, 0) hw0
        simp only [mul_zero] at hNot
        exact hNot (hEq ▸ hp_closed)
      · by_cases hs_lo : s₁ < (3 / 2) * slide2Delta1 r_tube
        · have hov := hOv₁ s₁ ⟨by linarith [hs₁_mem.1], le_of_lt hs_lo⟩ (0, 0) hw0
          simp only [mul_zero, add_zero] at hov
          rw [hov] at hEq
          have hq_open : (s₁ / slide2Delta1 r_tube, (-3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            have hq1 : 1 ≤ s₁ / slide2Delta1 r_tube :=
              (one_le_div hδ₁_pos).mpr hs₁_mem.1
            have hq2 : s₁ / slide2Delta1 r_tube < 3 / 2 :=
              (div_lt_iff₀ hδ₁_pos).mpr (by linarith)
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : s₁ / slide2Delta1 r_tube = u_b := congrArg Prod.fst hinj
          have hq1 : 1 ≤ s₁ / slide2Delta1 r_tube :=
            (one_le_div hδ₁_pos).mpr hs₁_mem.1
          linarith
        · have hs_hi : 2 * Real.pi - (3 / 2) * slide2Delta1 r_tube < s₁ := by
            by_contra hle
            exact hs_mid ⟨not_lt.mp hs_lo, not_lt.mp hle⟩
          let s₁' := s₁ - 2 * Real.pi
          have hPer₁ : τ₁ (s₁, (0, 0)) = τ₁ (s₁', (0, 0)) := by
            have h := hT₁.2.1 s₁' (0, 0)
            have heq : s₁' + 2 * Real.pi = s₁ := by dsimp [s₁']; ring
            rw [heq] at h
            exact h
          rw [hPer₁] at hEq
          have hov := hOv₁ s₁' ⟨by dsimp [s₁']; linarith [hs_hi],
            by dsimp [s₁']; linarith [hs₁_mem.2]⟩ (0, 0) hw0
          simp only [mul_zero, add_zero] at hov
          rw [hov] at hEq
          have hq_hi : s₁' / slide2Delta1 r_tube ≤ -1 := by
            rw [div_le_iff₀ hδ₁_pos]
            dsimp [s₁']
            linarith [hs₁_mem.2]
          have hq_lo : -(3 / 2 : ℝ) < s₁' / slide2Delta1 r_tube := by
            rw [lt_div_iff₀ hδ₁_pos]
            dsimp [s₁']
            linarith [hs_hi]
          have hq_open : (s₁' / slide2Delta1 r_tube, (-3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : s₁' / slide2Delta1 r_tube = u_b := congrArg Prod.fst hinj
          linarith
    · rw [hKsum_Q3 θ_a hQ3] at hEq
      let s₂ := σ₂ θ_a
      have hs₂_mem : s₂ ∈ Set.Icc r_tube (2 * Real.pi - r_tube) :=
        hσ₂_img_bds.2 θ_a hQ3
      by_cases hs_mid : (3 / 2) * r_tube ≤ s₂ ∧ s₂ ≤ 2 * Real.pi - (3 / 2) * r_tube
      · have hNot := hNonRe₂ s₂ hs_mid (0, 0) hw0
        simp only [one_mul, mul_zero, add_zero] at hNot
        exact hNot (hEq ▸ hp_closed)
      · by_cases hs_lo : s₂ < (3 / 2) * r_tube
        · have hov := hOv₂ s₂ ⟨by linarith [hs₂_mem.1], le_of_lt hs_lo⟩ (0, 0) hw0
          simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
          rw [hov] at hEq
          have hq_hi : -s₂ / r_tube ≤ -1 := by
            rw [div_le_iff₀ hr_pos]
            linarith [hs₂_mem.1]
          have hq_lo : -(3 / 2 : ℝ) < -s₂ / r_tube := by
            rw [lt_div_iff₀ hr_pos]
            linarith [hs_lo]
          have hq_open : (-s₂ / r_tube, (3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : -s₂ / r_tube = u_b := congrArg Prod.fst hinj
          linarith
        · have hs_hi : 2 * Real.pi - (3 / 2) * r_tube < s₂ := by
            by_contra hle
            exact hs_mid ⟨not_lt.mp hs_lo, not_lt.mp hle⟩
          let s₂' := s₂ - 2 * Real.pi
          have hPer₂ : slide2Tau2 r_tube (s₂, (1 / 4, 0)) =
              slide2Tau2 r_tube (s₂', (1 / 4, 0)) := by
            have h := hT₂.2.1 s₂' (1 / 4, 0)
            have heq : s₂' + 2 * Real.pi = s₂ := by dsimp [s₂']; ring
            rw [heq] at h
            exact h
          rw [hPer₂] at hEq
          have hov := hOv₂ s₂' ⟨by dsimp [s₂']; linarith [hs_hi],
            by dsimp [s₂']; linarith [hs₂_mem.2]⟩ (0, 0) hw0
          simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
          rw [hov] at hEq
          have hq_lo : 1 ≤ -s₂' / r_tube := by
            rw [le_div_iff₀ hr_pos]
            dsimp [s₂']
            linarith [hs₂_mem.2]
          have hq_hi : -s₂' / r_tube < 3 / 2 := by
            rw [div_lt_iff₀ hr_pos]
            dsimp [s₂']
            linarith [hs_hi]
          have hq_open : (-s₂' / r_tube, (3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : -s₂' / r_tube = u_b := congrArg Prod.fst hinj
          linarith
  
  have hΓ_inj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (Γ_norm t) (Set.Ico 0 (2 * Real.pi)) := by
    intro t _ht θ₁ hθ₁ θ₂ hθ₂ hEq
    have hQ2_eval : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        Γ_norm t θ = slide2BetaBox r_tube ((H₁ t θ).1, ((H₁ t θ).2, 0)) := by
      intro θ hθ
      have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
      dsimp only [Γ_norm]
      rw [hk0]
      simp only [Int.cast_zero, mul_zero, sub_zero]
      rw [if_neg (by linarith [hθ.1]), if_pos (le_of_lt hθ.2)]
    have hQ4_eval : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        Γ_norm t θ = slide2BetaBox r_tube (-(H₂ t θ).1, (-(H₂ t θ).2, 0)) := by
      intro θ hθ
      have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
      dsimp only [Γ_norm]
      rw [hk0]
      simp only [Int.cast_zero, mul_zero, sub_zero]
      rw [if_neg (by linarith [hθ.1]), if_neg (by linarith [hθ.1]), if_neg (by linarith [hθ.1])]
    have hPart : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        (θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∨ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2)) ∨
        θ ∈ Set.Ioo (Real.pi / 2) Real.pi ∨
        θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
      intro θ hθ
      by_cases h1 : θ ≤ Real.pi / 2
      · exact Or.inl (Or.inl ⟨hθ.1, h1⟩)
      · by_cases h2 : θ < Real.pi
        · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
        · by_cases h3 : θ ≤ 3 * Real.pi / 2
          · exact Or.inl (Or.inr ⟨not_lt.mp h2, h3⟩)
          · exact Or.inr (Or.inr ⟨not_le.mp h3, hθ.2⟩)
    have hEval_Q13 : ∀ θ,
        (θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∨ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2)) →
        Γ_norm t θ = K_sum.curve θ := by
      rintro θ (hq1 | hq3)
      · exact hΓ_Q1 t θ hq1
      · exact hΓ_Q3 t θ hq3
    rcases hPart θ₁ hθ₁ with h1_13 | h1_2 | h1_4
    · rcases hPart θ₂ hθ₂ with h2_13 | h2_2 | h2_4
      · rw [hEval_Q13 θ₁ h1_13, hEval_Q13 θ₂ h2_13] at hEq
        exact K_sum.injOn hθ₁ hθ₂ hEq
      · rw [hEval_Q13 θ₁ h1_13, hQ2_eval θ₂ h2_2] at hEq
        have hb := hH₁_box t θ₂ h2_2
        exact False.elim (hNoCross_Q13_Box θ₁ (H₁ t θ₂).1 (H₁ t θ₂).2 h1_13
          hb.1.1 (by linarith [hb.1.2]) hb.2.1 hb.2.2 hEq)
      · rw [hEval_Q13 θ₁ h1_13, hQ4_eval θ₂ h2_4] at hEq
        have hb := hH₂_box t θ₂ h2_4
        exact False.elim (hNoCross_Q13_Box θ₁ (-(H₂ t θ₂).1) (-(H₂ t θ₂).2) h1_13
          (by linarith [hb.1.2]) (by linarith [hb.1.1])
          (by linarith [hb.2.2]) (by linarith [hb.2.1]) hEq)
    · rcases hPart θ₂ hθ₂ with h2_13 | h2_2 | h2_4
      · rw [hQ2_eval θ₁ h1_2, hEval_Q13 θ₂ h2_13] at hEq
        have hb := hH₁_box t θ₁ h1_2
        exact False.elim (hNoCross_Q13_Box θ₂ (H₁ t θ₁).1 (H₁ t θ₁).2 h2_13
          hb.1.1 (by linarith [hb.1.2]) hb.2.1 hb.2.2 hEq.symm)
      · rw [hQ2_eval θ₁ h1_2, hQ2_eval θ₂ h2_2] at hEq
        have hinj := hβ_inj
          (hH₁_in_box t θ₁ ⟨by linarith [h1_2.1], by linarith [h1_2.2]⟩)
          (hH₁_in_box t θ₂ ⟨by linarith [h2_2.1], by linarith [h2_2.2]⟩) hEq
        have hc1_eq : (H₁ t θ₁).1 = (H₁ t θ₂).1 :=
          congrArg (fun p : ℝ × (ℝ × ℝ) => p.1) hinj
        have hc2_eq : (H₁ t θ₁).2 = (H₁ t θ₂).2 :=
          congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.1) hinj
        have hH_eq : H₁ t θ₁ = H₁ t θ₂ := Prod.ext hc1_eq hc2_eq
        exact hH₁_inj t ⟨le_of_lt h1_2.1, le_of_lt h1_2.2⟩
          ⟨le_of_lt h2_2.1, le_of_lt h2_2.2⟩ hH_eq
      · rw [hQ2_eval θ₁ h1_2, hQ4_eval θ₂ h2_4] at hEq
        have hinj := hβ_inj
          (hH₁_in_box t θ₁ ⟨by linarith [h1_2.1], by linarith [h1_2.2]⟩)
          (hH₂_in_box t θ₂ ⟨by linarith [h2_4.1], by linarith [h2_4.2]⟩) hEq
        have hu_eq : (H₁ t θ₁).1 = -(H₂ t θ₂).1 := congrArg Prod.fst hinj
        have hb1 := hH₁_box t θ₁ h1_2
        have hb2 := hH₂_box t θ₂ h2_4
        linarith [hb1.1.2, hb2.1.2]
    · rcases hPart θ₂ hθ₂ with h2_13 | h2_2 | h2_4
      · rw [hQ4_eval θ₁ h1_4, hEval_Q13 θ₂ h2_13] at hEq
        have hb := hH₂_box t θ₁ h1_4
        exact False.elim (hNoCross_Q13_Box θ₂ (-(H₂ t θ₁).1) (-(H₂ t θ₁).2) h2_13
          (by linarith [hb.1.2]) (by linarith [hb.1.1])
          (by linarith [hb.2.2]) (by linarith [hb.2.1]) hEq.symm)
      · rw [hQ4_eval θ₁ h1_4, hQ2_eval θ₂ h2_2] at hEq
        have hinj := hβ_inj
          (hH₂_in_box t θ₁ ⟨by linarith [h1_4.1], by linarith [h1_4.2]⟩)
          (hH₁_in_box t θ₂ ⟨by linarith [h2_2.1], by linarith [h2_2.2]⟩) hEq
        have hu_eq : -(H₂ t θ₁).1 = (H₁ t θ₂).1 := congrArg Prod.fst hinj
        have hb1 := hH₂_box t θ₁ h1_4
        have hb2 := hH₁_box t θ₂ h2_2
        linarith [hb1.1.2, hb2.1.2]
      · rw [hQ4_eval θ₁ h1_4, hQ4_eval θ₂ h2_4] at hEq
        have hinj := hβ_inj
          (hH₂_in_box t θ₁ ⟨by linarith [h1_4.1], by linarith [h1_4.2]⟩)
          (hH₂_in_box t θ₂ ⟨by linarith [h2_4.1], by linarith [h2_4.2]⟩) hEq
        have hc1_eq : -(H₂ t θ₁).1 = -(H₂ t θ₂).1 := congrArg Prod.fst hinj
        have hc2_eq : -(H₂ t θ₁).2 = -(H₂ t θ₂).2 := congrArg (fun p => p.2.1) hinj
        have hH_eq : H₂ t θ₁ = H₂ t θ₂ := Prod.ext (neg_inj.mp hc1_eq) (neg_inj.mp hc2_eq)
        exact hH₂_inj t ⟨le_of_lt h1_4.1, le_of_lt h1_4.2⟩
          ⟨le_of_lt h2_4.1, le_of_lt h2_4.2⟩ hH_eq
  
  have hΓ_0_eq : Γ_norm 0 = K_sum.curve := by
    funext θ
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let u : ℝ := θ - 2 * Real.pi * (k : ℝ)
    have hu_bds : 0 ≤ u ∧ u < 2 * Real.pi := hModBounds θ
    have hKper : K_sum.curve u = K_sum.curve θ := hKsum_per_int θ k
    dsimp only [Γ_norm]
    change (if u ≤ Real.pi / 2 then K_sum.curve u
      else if u ≤ Real.pi then slide2BetaBox r_tube ((H₁ 0 u).1, ((H₁ 0 u).2, 0))
      else if u ≤ 3 * Real.pi / 2 then K_sum.curve u
      else slide2BetaBox r_tube (-(H₂ 0 u).1, (-(H₂ 0 u).2, 0))) = K_sum.curve θ
    by_cases h1 : u ≤ Real.pi / 2
    · rw [if_pos h1, hKper]
    · rw [if_neg h1]
      by_cases h2 : u ≤ Real.pi
      · rw [if_pos h2, hH₁_0 u ⟨not_le.mp h1 |> le_of_lt, h2⟩,
          ← hc₁_Ksum u ⟨by linarith, by linarith⟩, hKper]
      · rw [if_neg h2]
        by_cases h3 : u ≤ 3 * Real.pi / 2
        · rw [if_pos h3, hKper]
        · rw [if_neg h3, hH₂_0 u ⟨not_le.mp h3 |> le_of_lt, le_of_lt hu_bds.2⟩,
            ← hc₂_Ksum u ⟨by linarith, by linarith [hu_bds.2]⟩, hKper]
  
  have hPerRange : ∀ f : ℝ → R3, (∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ) →
      Set.range f = f '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro f hf
    apply Set.Subset.antisymm
    · rintro y ⟨θ, rfl⟩
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      let u : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hbds := hModBounds θ
      have hu_eq : u = θ - 2 * Real.pi * (k : ℝ) := by dsimp [u, k]; ring
      refine ⟨u, ⟨by linarith [hbds.1, hu_eq], by linarith [hbds.2, hu_eq]⟩, ?_⟩
      exact Function.Periodic.sub_int_mul_eq hf k
    · exact Set.image_subset_range f _
  
  have hRange_1 : Set.range (Γ_norm 1) = Set.range K_std.curve := by
    rw [hPerRange (Γ_norm 1) (hΓ_per 1), hPerRange K_std.curve K_std.periodic, hK_std]
    have hUnion4 : Set.Icc (0 : ℝ) (2 * Real.pi) =
        (Set.Icc (0 : ℝ) (Real.pi / 2) ∪ Set.Icc (Real.pi / 2) Real.pi) ∪
        (Set.Icc Real.pi (3 * Real.pi / 2) ∪ Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro hx
        by_cases h1 : x ≤ Real.pi / 2
        · exact Or.inl (Or.inl ⟨hx.1, h1⟩)
        · by_cases h2 : x ≤ Real.pi
          · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
          · by_cases h3 : x ≤ 3 * Real.pi / 2
            · exact Or.inr (Or.inl ⟨by linarith, h3⟩)
            · exact Or.inr (Or.inr ⟨by linarith, hx.2⟩)
      · rintro ((hx | hx) | (hx | hx)) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hUnion4, Set.image_union, Set.image_union, Set.image_union,
      Set.image_union, Set.image_union, Set.image_union]
    
    have hδ₁_lt_pi4 : slide2Delta1 r_tube < Real.pi / 4 := by
      unfold slide2Delta1 slide2SpdSub
      have h1 : (3 / 4 : ℝ) * r_tube / (31 / (128 * Real.pi)) =
          (96 / 31 : ℝ) * r_tube * Real.pi := by
        field_simp [ne_of_gt hpi_pos]
        ring
      rw [h1]
      nlinarith [hr_le, hpi_pos]
    have hr_lt_pi4 : r_tube < Real.pi / 4 := by linarith
    have hSig₁ := (hSigPkg (slide2Delta1 r_tube) ⟨hδ₁_pos, hδ₁_lt_pi4⟩).2.2.2.2
    have hSig₂ := (hSigPkg r_tube ⟨hr_pos, hr_lt_pi4⟩).2.2.2.2
    
    have hImg1 : (Γ_norm 1) '' Set.Icc (0 : ℝ) (Real.pi / 2) =
        (slide2StdCurve r_tube) '' Set.Icc (0 : ℝ) (Real.pi / 2) := by
      have hL : (Γ_norm 1) '' Set.Icc (0 : ℝ) (Real.pi / 2) =
          B_sub.curve '' (σ₁ '' Set.Icc (0 : ℝ) (Real.pi / 2)) := by
        rw [← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        change Γ_norm 1 θ = B_sub.curve (σ₁ θ)
        rw [hΓ_Q1 1 θ hθ, hKsum_Q1 θ hθ, hT₁.2.2.1 (σ₁ θ)]
      have hR : (slide2StdCurve r_tube) '' Set.Icc (0 : ℝ) (Real.pi / 2) =
          B_sub.curve '' ((slide2SigmaAux (slide2Delta1 r_tube)) ''
            Set.Icc (0 : ℝ) (Real.pi / 2)) := by
        rw [← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        have hk0 := hFloorEq θ 0 (by simpa using hθ.1) (by simp; linarith [hθ.2])
        dsimp only [slide2StdCurve]
        rw [hk0]
        simp only [Int.cast_zero, mul_zero, sub_zero, if_pos hθ.2, ← hB_sub]
        rfl
      rw [hL, hR, hσ₁_img_bds.1, hSig₁]
    
    have hImg2 : (Γ_norm 1) '' Set.Icc (Real.pi / 2) Real.pi =
        (slide2StdCurve r_tube) '' Set.Icc (Real.pi / 2) Real.pi := by
      let embPos : ℝ × ℝ → R3 := fun p => slide2BetaBox r_tube (p.1, (p.2, 0))
      have hL : (Γ_norm 1) '' Set.Icc (Real.pi / 2) Real.pi =
          embPos '' ((H₁ 1) '' Set.Icc (Real.pi / 2) Real.pi) := by
        rw [← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        have h := hStrip2Eq 0 1 θ ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩
        simpa [embPos] using h
      have hLin2 : (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - Real.pi / 2)) ''
          Set.Icc (Real.pi / 2) Real.pi = Set.Icc (-1 : ℝ) 1 := by
        have hpos : ∀ x ∈ Set.Icc (Real.pi / 2) Real.pi,
            0 < deriv (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - Real.pi / 2)) x := by
          intro x _
          have hd : HasDerivAt (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - Real.pi / 2))
              (4 / Real.pi) x := by
            simpa using (((hasDerivAt_id x).sub_const (Real.pi / 2)).const_mul
              (4 / Real.pi)).const_add (-1)
          rw [hd.deriv]
          positivity
        have himg := (hMonoImg (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - Real.pi / 2))
          (Real.pi / 2) Real.pi (by linarith) (by fun_prop) hpos).1
        have ha : -1 + (4 / Real.pi) * (Real.pi / 2 - Real.pi / 2) = -1 := by ring
        have hb : -1 + (4 / Real.pi) * (Real.pi - Real.pi / 2) = 1 := by
          field_simp [ne_of_gt hpi_pos]; ring
        rw [ha, hb] at himg
        exact himg
      have hR : (slide2StdCurve r_tube) '' Set.Icc (Real.pi / 2) Real.pi =
          embPos '' ((fun s => (slide2UStd s, slide2VStd s)) '' Set.Icc (-1 : ℝ) 1) := by
        rw [← hLin2, Set.image_image, ← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
        dsimp only [slide2StdCurve, embPos, Function.comp_apply]
        rw [hk0]
        simp only [Int.cast_zero, mul_zero, sub_zero]
        by_cases h1 : θ ≤ Real.pi / 2
        · have hθ_eq : θ = Real.pi / 2 := le_antisymm h1 hθ.1
          rw [if_pos h1, hθ_eq, ← hB_sub]
          have hsig_end : slide2SigmaAux (slide2Delta1 r_tube) (Real.pi / 2) =
              2 * Real.pi - slide2Delta1 r_tube := by
            rw [(hSigPkg (slide2Delta1 r_tube) ⟨hδ₁_pos, hδ₁_lt_pi4⟩).2.2.1 (Real.pi / 2)
              (by linarith)]
            ring
          rw [hsig_end]
          have hBper : B_sub.curve (2 * Real.pi - slide2Delta1 r_tube) =
              B_sub.curve (-slide2Delta1 r_tube) := by
            have h := B_sub.periodic (-slide2Delta1 r_tube)
            have heq : -slide2Delta1 r_tube + 2 * Real.pi =
                2 * Real.pi - slide2Delta1 r_tube := by ring
            rw [heq] at h
            exact h
          rw [hBper, ← hT₁.2.2.1 (-slide2Delta1 r_tube)]
          have hov := hOv₁ (-slide2Delta1 r_tube) ⟨by linarith, by linarith⟩ (0, 0) hw0
          simp only [mul_zero, add_zero, neg_div, div_self (ne_of_gt hδ₁_pos)] at hov
          rw [hov]
          have hs_eq : -1 + (4 / Real.pi) * (Real.pi / 2 - Real.pi / 2) = (-1 : ℝ) := by ring
          rw [hs_eq]
          rcases hUV_left (-1) (by norm_num) with ⟨hu, hv⟩
          have hu1 : slide2UStd (-1) = -1 := by linarith
          rw [hu1, hv]
          norm_num
        · rw [if_neg h1, if_pos hθ.2]
      rw [hL, hR, hH₁_1]
    
    have hImg3 : (Γ_norm 1) '' Set.Icc Real.pi (3 * Real.pi / 2) =
        (slide2StdCurve r_tube) '' Set.Icc Real.pi (3 * Real.pi / 2) := by
      let tau2Core : ℝ → R3 := fun s => slide2Tau2 r_tube (s, (1 / 4, 0))
      have hL : (Γ_norm 1) '' Set.Icc Real.pi (3 * Real.pi / 2) =
          tau2Core '' (σ₂ '' Set.Icc Real.pi (3 * Real.pi / 2)) := by
        rw [← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        change Γ_norm 1 θ = slide2Tau2 r_tube (σ₂ θ, (1 / 4, 0))
        rw [hΓ_Q3 1 θ hθ, hKsum_Q3 θ hθ]
      have hShiftImg : (fun θ : ℝ => slide2SigmaAux r_tube (θ - Real.pi)) ''
          Set.Icc Real.pi (3 * Real.pi / 2) = Set.Icc r_tube (2 * Real.pi - r_tube) := by
        have hSub : (fun θ : ℝ => θ - Real.pi) '' Set.Icc Real.pi (3 * Real.pi / 2) =
            Set.Icc (0 : ℝ) (Real.pi / 2) := by
          ext y
          simp only [Set.mem_image, Set.mem_Icc]
          constructor
          · rintro ⟨θ, hθ, rfl⟩
            exact ⟨by linarith, by linarith⟩
          · intro hy
            exact ⟨y + Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
        rw [← hSig₂, ← hSub, Set.image_image]
      have hR : (slide2StdCurve r_tube) '' Set.Icc Real.pi (3 * Real.pi / 2) =
          tau2Core '' ((fun θ : ℝ => slide2SigmaAux r_tube (θ - Real.pi)) ''
            Set.Icc Real.pi (3 * Real.pi / 2)) := by
        rw [← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
        dsimp only [slide2StdCurve, tau2Core, Function.comp_apply]
        rw [hk0]
        simp only [Int.cast_zero, mul_zero, sub_zero]
        rw [if_neg (by linarith [hθ.1])]
        by_cases hpi : θ ≤ Real.pi
        · have hθ_eq : θ = Real.pi := le_antisymm hpi hθ.1
          rw [if_pos hpi, hθ_eq]
          have hs_eq : -1 + (4 / Real.pi) * (Real.pi - Real.pi / 2) = (1 : ℝ) := by
            field_simp [ne_of_gt hpi_pos]; ring
          rw [hs_eq]
          rcases hUV_right 1 (by norm_num) with ⟨hu, hv⟩
          have hu1 : slide2UStd 1 = -1 := by linarith
          rw [hu1, hv]
          have hsig0 : slide2SigmaAux r_tube (Real.pi - Real.pi) = r_tube := by
            rw [sub_self, (hSigPkg r_tube ⟨hr_pos, hr_lt_pi4⟩).2.1 0 (by positivity)]
            ring
          rw [hsig0]
          have hov := hOv₂ r_tube ⟨by linarith, by linarith⟩ (0, 0) hw0
          simp only [one_mul, mul_zero, add_zero, sub_zero, neg_div,
            div_self (ne_of_gt hr_pos)] at hov
          exact hov.symm
        · rw [if_neg hpi, if_pos hθ.2]
      rw [hL, hR, hσ₂_img_bds.1, hShiftImg]
    
    have hImg4 : (Γ_norm 1) '' Set.Icc (3 * Real.pi / 2) (2 * Real.pi) =
        (slide2StdCurve r_tube) '' Set.Icc (3 * Real.pi / 2) (2 * Real.pi) := by
      let embNeg : ℝ × ℝ → R3 := fun p => slide2BetaBox r_tube (-p.1, (-p.2, 0))
      have hL : (Γ_norm 1) '' Set.Icc (3 * Real.pi / 2) (2 * Real.pi) =
          embNeg '' ((H₂ 1) '' Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
        rw [← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        have h := hStrip4Eq 0 1 θ ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩
        simpa [embNeg] using h
      have hLin4 : (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - 3 * Real.pi / 2)) ''
          Set.Icc (3 * Real.pi / 2) (2 * Real.pi) = Set.Icc (-1 : ℝ) 1 := by
        have hpos : ∀ x ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
            0 < deriv (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - 3 * Real.pi / 2)) x := by
          intro x _
          have hd : HasDerivAt (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - 3 * Real.pi / 2))
              (4 / Real.pi) x := by
            simpa using (((hasDerivAt_id x).sub_const (3 * Real.pi / 2)).const_mul
              (4 / Real.pi)).const_add (-1)
          rw [hd.deriv]
          positivity
        have himg := (hMonoImg (fun θ : ℝ => -1 + (4 / Real.pi) * (θ - 3 * Real.pi / 2))
          (3 * Real.pi / 2) (2 * Real.pi) (by linarith) (by fun_prop) hpos).1
        have ha : -1 + (4 / Real.pi) * (3 * Real.pi / 2 - 3 * Real.pi / 2) = -1 := by ring
        have hb : -1 + (4 / Real.pi) * (2 * Real.pi - 3 * Real.pi / 2) = 1 := by
          field_simp [ne_of_gt hpi_pos]; ring
        rw [ha, hb] at himg
        exact himg
      have hR : (slide2StdCurve r_tube) '' Set.Icc (3 * Real.pi / 2) (2 * Real.pi) =
          embNeg '' ((fun s => (slide2UStd s, slide2VStd s)) '' Set.Icc (-1 : ℝ) 1) := by
        rw [← hLin4, Set.image_image, ← Set.image_comp]
        apply Set.image_congr
        intro θ hθ
        by_cases h2pi : θ = 2 * Real.pi
        · rw [h2pi]
          have hPerStd : slide2StdCurve r_tube (2 * Real.pi) = slide2StdCurve r_tube 0 := by
            have h := K_std.periodic 0
            rw [zero_add, hK_std] at h
            exact h
          rw [hPerStd]
          have hk0 := hFloorEq 0 0 (by norm_num) (by simp; exact hpi_pos)
          dsimp only [slide2StdCurve, embNeg, Function.comp_apply]
          rw [hk0]
          simp only [Int.cast_zero, mul_zero, sub_zero]
          rw [if_pos (by positivity), ← hB_sub]
          have hsig0 : slide2SigmaAux (slide2Delta1 r_tube) 0 = slide2Delta1 r_tube := by
            rw [(hSigPkg (slide2Delta1 r_tube) ⟨hδ₁_pos, hδ₁_lt_pi4⟩).2.1 0 (by positivity)]
            ring
          rw [hsig0, ← hT₁.2.2.1 (slide2Delta1 r_tube)]
          have hov := hOv₁ (slide2Delta1 r_tube) ⟨by linarith, by linarith⟩ (0, 0) hw0
          simp only [mul_zero, add_zero, div_self (ne_of_gt hδ₁_pos)] at hov
          rw [hov]
          have hs_eq : -1 + (4 / Real.pi) * (2 * Real.pi - 3 * Real.pi / 2) = (1 : ℝ) := by
            field_simp [ne_of_gt hpi_pos]; ring
          rw [hs_eq]
          rcases hUV_right 1 (by norm_num) with ⟨hu, hv⟩
          have hu1 : -slide2UStd 1 = 1 := by linarith
          have hv1 : -slide2VStd 1 = -3 / 4 := by linarith
          rw [hu1, hv1]
        · have hlt2pi : θ < 2 * Real.pi := lt_of_le_of_ne hθ.2 h2pi
          have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; exact hlt2pi)
          dsimp only [slide2StdCurve, embNeg, Function.comp_apply]
          rw [hk0]
          simp only [Int.cast_zero, mul_zero, sub_zero]
          rw [if_neg (by linarith [hθ.1]), if_neg (by linarith [hθ.1])]
          by_cases h3pi2 : θ ≤ 3 * Real.pi / 2
          · have hθ_eq : θ = 3 * Real.pi / 2 := le_antisymm h3pi2 hθ.1
            rw [if_pos h3pi2, hθ_eq]
            have hsig_end : slide2SigmaAux r_tube (3 * Real.pi / 2 - Real.pi) =
                2 * Real.pi - r_tube := by
              rw [(hSigPkg r_tube ⟨hr_pos, hr_lt_pi4⟩).2.2.1 (3 * Real.pi / 2 - Real.pi)
                (by linarith)]
              ring
            rw [hsig_end]
            have hT2_per : slide2Tau2 r_tube (2 * Real.pi - r_tube, (1 / 4, 0)) =
                slide2Tau2 r_tube (-r_tube, (1 / 4, 0)) := by
              have h := hT₂.2.1 (-r_tube) (1 / 4, 0)
              have heq : -r_tube + 2 * Real.pi = 2 * Real.pi - r_tube := by ring
              rw [heq] at h
              exact h
            rw [hT2_per]
            have hov := hOv₂ (-r_tube) ⟨by linarith, by linarith⟩ (0, 0) hw0
            simp only [one_mul, mul_zero, add_zero, sub_zero, neg_neg,
              div_self (ne_of_gt hr_pos)] at hov
            rw [hov]
            have hs_eq : -1 + (4 / Real.pi) * (3 * Real.pi / 2 - 3 * Real.pi / 2) = (-1 : ℝ) := by
              ring
            rw [hs_eq]
            rcases hUV_left (-1) (by norm_num) with ⟨hu, hv⟩
            have hu1 : -slide2UStd (-1) = 1 := by linarith
            have hv1 : -slide2VStd (-1) = 3 / 4 := by linarith
            rw [hu1, hv1]
          · rw [if_neg h3pi2]
      rw [hL, hR, hH₂_1]
    rw [hImg1, hImg2, hImg3, hImg4]
  
  have hΓ_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_norm t)) avoid := by
    intro t _ht
    rw [Set.disjoint_left]
    rintro y ⟨θ, rfl⟩ hy_av
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let u : ℝ := θ - 2 * Real.pi * (k : ℝ)
    have hu_bds : 0 ≤ u ∧ u < 2 * Real.pi := hModBounds θ
    have hEqU : Γ_norm t θ = Γ_norm t u := by
      have hk0 : Int.floor (u / (2 * Real.pi)) = 0 :=
        hFloorEq u 0 (by simpa using hu_bds.1) (by simpa using hu_bds.2)
      dsimp only [Γ_norm]
      rw [hk0]
      simp only [Int.cast_zero, mul_zero, sub_zero]
      rfl
    rw [hEqU] at hy_av
    by_cases h1 : u ≤ Real.pi / 2
    · rw [hΓ_Q1 t u ⟨hu_bds.1, h1⟩, hKsum_Q1 u ⟨hu_bds.1, h1⟩] at hy_av
      exact Set.disjoint_left.mp hAv₁ ⟨(σ₁ u, (0, 0)), ⟨trivial, hw0⟩, rfl⟩ hy_av
    · by_cases h2 : u < Real.pi
      · have hk0 := hFloorEq u 0 (by simpa using hu_bds.1) (by simpa using hu_bds.2)
        have hval : Γ_norm t u = slide2BetaBox r_tube ((H₁ t u).1, ((H₁ t u).2, 0)) := by
          dsimp only [Γ_norm]
          rw [hk0]
          simp only [Int.cast_zero, mul_zero, sub_zero]
          rw [if_neg h1, if_pos (le_of_lt h2)]
        rw [hval] at hy_av
        exact Set.disjoint_left.mp hAvβ
          ⟨((H₁ t u).1, ((H₁ t u).2, 0)),
            hH₁_in_box t u ⟨by linarith, by linarith⟩, rfl⟩ hy_av
      · by_cases h3 : u ≤ 3 * Real.pi / 2
        · rw [hΓ_Q3 t u ⟨not_lt.mp h2, h3⟩, hKsum_Q3 u ⟨not_lt.mp h2, h3⟩] at hy_av
          exact Set.disjoint_left.mp hAv₂ ⟨(σ₂ u, (1 / 4, 0)), ⟨trivial, hw_q⟩, rfl⟩ hy_av
        · have hk0 := hFloorEq u 0 (by simpa using hu_bds.1) (by simpa using hu_bds.2)
          have hval : Γ_norm t u = slide2BetaBox r_tube (-(H₂ t u).1, (-(H₂ t u).2, 0)) := by
            dsimp only [Γ_norm]
            rw [hk0]
            simp only [Int.cast_zero, mul_zero, sub_zero]
            rw [if_neg h1, if_neg (by linarith), if_neg h3]
          rw [hval] at hy_av
          exact Set.disjoint_left.mp hAvβ
            ⟨(-(H₂ t u).1, (-(H₂ t u).2, 0)),
              hH₂_in_box t u ⟨by linarith, by linarith [hu_bds.2]⟩, rfl⟩ hy_av
  exact ⟨K_std, Γ_norm, hK_std, ⟨hΓ_smooth, fun t _ => hΓ_per t, hΓ_inj, hΓ_imm⟩,
    by rw [hΓ_0_eq], hRange_1, hΓ_disj⟩


theorem slide2_round_reparam_and_step_spec (r_tube : ℝ)
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096) :
    s2RndReparamSpec r_tube :=
by
  
  
  
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d4
    norm_num at h ⊢
    exact h
  have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    exact h

  have hContDiff_of_deriv : ∀ (f f' : ℝ → ℝ),
      (∀ x : ℝ, HasDerivAt f (f' x) x) →
      ContDiff ℝ (⊤ : ℕ∞) f' →
      ContDiff ℝ (⊤ : ℕ∞) f := by
    intro f f' hd hf'
    have hDiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
    have hDerivEq : deriv f = f' := funext fun x => (hd x).deriv
    rw [contDiff_infty]
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hDiff.continuous
    | succ n _ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hDiff, by simp, ?_⟩
      rw [hDerivEq]
      exact hf'.of_le (WithTop.coe_le_coe.mpr le_top)

  have hInt_const : ∀ (c a b : ℝ),
      intervalIntegral (fun _ => c) a b MeasureTheory.volume = (b - a) * c := by
    intro c a b
    rw [intervalIntegral.integral_const, smul_eq_mul]

  have hAdj3 : ∀ (f : ℝ → ℝ), Continuous f → ∀ (a b c d : ℝ),
      intervalIntegral f a d MeasureTheory.volume =
        intervalIntegral f a b MeasureTheory.volume +
        intervalIntegral f b c MeasureTheory.volume +
        intervalIntegral f c d MeasureTheory.volume := by
    intro f hf a b c d
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) a b)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) b c)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) a c)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) c d)
    linarith

  have hRefl_int01 : ∀ (f : ℝ → ℝ), Continuous f →
      (∀ x : ℝ, f x + f (1 - x) = 1) →
      intervalIntegral f 0 1 MeasureTheory.volume = 1 / 2 := by
    intro f hf hrefl
    have hsub : intervalIntegral (fun w => f (1 - w)) 0 1 MeasureTheory.volume =
        intervalIntegral f 0 1 MeasureTheory.volume := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) f 1
      have ha0 : (1 : ℝ) - 1 = 0 := sub_self 1
      have hb0 : (1 : ℝ) - 0 = 1 := sub_zero 1
      rw [ha0, hb0] at h
      exact h
    have hi1 : IntervalIntegrable f MeasureTheory.volume 0 1 :=
      hf.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun w => f (1 - w)) MeasureTheory.volume 0 1 :=
      (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    have hadd : intervalIntegral f 0 1 MeasureTheory.volume +
        intervalIntegral (fun w => f (1 - w)) 0 1 MeasureTheory.volume = 1 := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      have hcongr :
          intervalIntegral (fun w => f w + f (1 - w)) 0 1 MeasureTheory.volume =
          intervalIntegral (fun _ => (1 : ℝ)) 0 1 MeasureTheory.volume :=
        intervalIntegral.integral_congr (fun w _ => hrefl w)
      rw [hcongr, hInt_const]
      norm_num
    linarith

  
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_le0 : ∀ w : ℝ, w ≤ 0 → symmStep w = 0 := by
    intro w hw
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hw,
      Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 1 - w)]
    norm_num
  have hSymm_ge1 : ∀ w : ℝ, 1 ≤ w → symmStep w = 1 := by
    intro w hw
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hw,
      Real.smoothTransition.zero_of_nonpos (by linarith : 1 - w ≤ 0)]
    norm_num
  have hSymm_Icc : ∀ w : ℝ, 0 ≤ symmStep w ∧ symmStep w ≤ 1 := by
    intro w
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg w
    have h2 := Real.smoothTransition.le_one w
    have h3 := Real.smoothTransition.nonneg (1 - w)
    have h4 := Real.smoothTransition.le_one (1 - w)
    exact ⟨by linarith, by linarith⟩
  have hSymm_pos : ∀ w : ℝ, 0 < w → 0 < symmStep w := by
    intro w hw
    unfold symmStep
    have h1 := Real.smoothTransition.pos_of_pos hw
    have h2 := Real.smoothTransition.le_one (1 - w)
    linarith
  have hSymm_mono : Monotone symmStep := by
    intro a b hab
    unfold symmStep
    have h1 := Real.smoothTransition.monotone hab
    have h2 := Real.smoothTransition.monotone (by linarith : 1 - b ≤ 1 - a)
    linarith
  have hSymm_refl : ∀ w : ℝ, symmStep w + symmStep (1 - w) = 1 := by
    intro w
    unfold symmStep
    rw [sub_sub_cancel]
    ring
  have hSymm_one_sub : ∀ w : ℝ, symmStep (1 - w) = 1 - symmStep w := by
    intro w
    linarith [hSymm_refl w]
  have hSymm_half : symmStep (1 / 2) = 1 / 2 := by
    have h := hSymm_refl (1 / 2)
    norm_num at h
    linarith
  have hSymm_int : intervalIntegral symmStep 0 1 MeasureTheory.volume = 1 / 2 :=
    hRefl_int01 symmStep hSymm_sm.continuous hSymm_refl

  have hSymm_ramp_int : ∀ (a L : ℝ), L ≠ 0 →
      intervalIntegral (fun u => symmStep ((u - a) / L)) a (a + L) MeasureTheory.volume =
        (1 / 2) * L := by
    intro a L hL
    have hshift := intervalIntegral.integral_comp_sub_right
      (a := a) (b := a + L) (fun x => symmStep (x / L)) a
    have ha0 : a - a = 0 := sub_self a
    have hb0 : a + L - a = L := by ring
    rw [ha0, hb0] at hshift
    rw [hshift, intervalIntegral.integral_comp_div symmStep hL,
      zero_div, div_self hL, smul_eq_mul, hSymm_int]
    ring

  have hSymm_comp_ramp_int : ∀ (a L : ℝ), L ≠ 0 →
      intervalIntegral (fun u => 1 - symmStep ((u - a) / L)) a (a + L) MeasureTheory.volume =
        (1 / 2) * L := by
    intro a L hL
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume a (a + L) :=
      continuous_const.intervalIntegrable a (a + L)
    have hi2 : IntervalIntegrable (fun u => symmStep ((u - a) / L)) MeasureTheory.volume a (a + L) :=
      (hSymm_sm.continuous.comp ((continuous_id.sub continuous_const).div_const L)).intervalIntegrable a (a + L)
    rw [intervalIntegral.integral_sub hi1 hi2, hInt_const, hSymm_ramp_int a L hL]
    ring

  have hRamp_lerp_int : ∀ (a L c₁ c₂ : ℝ), L ≠ 0 →
      intervalIntegral
        (fun u => (1 - symmStep ((u - a) / L)) * c₁ + symmStep ((u - a) / L) * c₂)
        a (a + L) MeasureTheory.volume =
      (1 / 2) * L * c₁ + (1 / 2) * L * c₂ := by
    intro a L c₁ c₂ hL
    have hcr : IntervalIntegrable (fun u => symmStep ((u - a) / L)) MeasureTheory.volume a (a + L) :=
      (hSymm_sm.continuous.comp ((continuous_id.sub continuous_const).div_const L)).intervalIntegrable a (a + L)
    have hc1r : IntervalIntegrable (fun u => 1 - symmStep ((u - a) / L)) MeasureTheory.volume a (a + L) :=
      (continuous_const.sub
        (hSymm_sm.continuous.comp ((continuous_id.sub continuous_const).div_const L))).intervalIntegrable a (a + L)
    have hi1 : IntervalIntegrable (fun u => (1 - symmStep ((u - a) / L)) * c₁) MeasureTheory.volume a (a + L) :=
      hc1r.mul_const c₁
    have hi2 : IntervalIntegrable (fun u => symmStep ((u - a) / L) * c₂) MeasureTheory.volume a (a + L) :=
      hcr.mul_const c₂
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      hSymm_comp_ramp_int a L hL, hSymm_ramp_int a L hL]

  
  
  
  have heps_pos : (0 : ℝ) < s2RndEps := by unfold s2RndEps; norm_num
  have heps_nle : ¬ (s2RndEps ≤ 0) := not_le.mpr heps_pos
  have hSmoothAbs_eq : ∀ u : ℝ,
      smoothAbs s2RndEps u = s2RndEps * smoothAbsUnit (u / s2RndEps) := by
    intro u
    unfold smoothAbs
    simp only [heps_nle, ↓reduceIte]

  let ψA : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψA_sm : ContDiff ℝ (⊤ : ℕ∞) ψA :=
    (contDiff_const.mul (hSymm_sm.comp ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have hUnit_hd : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψA w) w := by
    intro w
    unfold smoothAbsUnit
    simpa [ψA] using ((hψA_sm.continuous.integral_hasStrictDerivAt (-1) w).hasDerivAt).const_add 1
  have hψA_odd : ∀ w : ℝ, ψA (-w) = -ψA w := by
    intro w
    dsimp [ψA]
    have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
    rw [harg, hSymm_one_sub]
    ring
  have hUnit_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let FEven : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hFE_hd : ∀ w : ℝ, HasDerivAt FEven 0 w := by
      intro w
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) w := (hasDerivAt_id w).neg
      have h2 := ((hUnit_hd (-w)).comp w h1).sub (hUnit_hd w)
      have h0 : ψA (-w) * (-1) - ψA w = 0 := by rw [hψA_odd w]; ring
      rw [h0] at h2
      exact h2
    have hFE_const : ∀ w : ℝ, FEven w = FEven 0 := fun w =>
      is_const_of_deriv_eq_zero (fun t => (hFE_hd t).differentiableAt)
        (fun t => (hFE_hd t).deriv) w 0
    intro w
    have hw := hFE_const w
    dsimp [FEven] at hw
    rw [neg_zero, sub_self] at hw
    linarith
  have hUnit_neg1 : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]
  have hUnit_one : smoothAbsUnit 1 = 1 := by
    have h := hUnit_even 1
    rw [hUnit_neg1] at h
    exact h.symm
  have hUnit_ge1 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
    intro w hw
    have hint0 : intervalIntegral ψA (-1) 1 MeasureTheory.volume = 0 := by
      have h1 := hUnit_one
      unfold smoothAbsUnit at h1
      change 1 + intervalIntegral ψA (-1) 1 MeasureTheory.volume = 1 at h1
      linarith
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hψA_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1 : ℝ) 1)
      (hψA_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 : ℝ) w)
    have htail : intervalIntegral ψA 1 w MeasureTheory.volume = w - 1 := by
      have hcongr : intervalIntegral ψA 1 w MeasureTheory.volume =
          intervalIntegral (fun _ => (1 : ℝ)) 1 w MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        dsimp [ψA]
        rw [hSymm_ge1 ((σ + 1) / 2) (by linarith [hσ.1])]
        norm_num
      rw [hcongr, hInt_const]
      ring
    unfold smoothAbsUnit
    change 1 + intervalIntegral ψA (-1) w MeasureTheory.volume = w
    linarith
  have hUnit_le_self : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
    let gUnit : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hg_hd : ∀ w : ℝ, HasDerivAt gUnit (1 - ψA w) w :=
      fun w => (hasDerivAt_id w).sub (hUnit_hd w)
    have hg_mono : Monotone gUnit := by
      apply monotone_of_deriv_nonneg (fun w => (hg_hd w).differentiableAt)
      intro w
      rw [(hg_hd w).deriv]
      dsimp [ψA]
      linarith [(hSymm_Icc ((w + 1) / 2)).2]
    intro w
    by_cases hw : w ≤ 1
    · have hle := hg_mono hw
      dsimp [gUnit] at hle
      rw [hUnit_one] at hle
      linarith
    · rw [hUnit_ge1 w (by linarith)]
  have hUnit_abs_le : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
    intro w
    rw [abs_le]
    refine ⟨?_, hUnit_le_self w⟩
    have h := hUnit_le_self (-w)
    rw [hUnit_even] at h
    linarith
  have hUnit_core_le1 : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hUnit_diff : Differentiable ℝ smoothAbsUnit := fun x => (hUnit_hd x).differentiableAt
    have hMono01 : MonotoneOn smoothAbsUnit (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hUnit_diff.continuous.continuousOn
        hUnit_diff.differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(hUnit_hd x).deriv]
      dsimp [ψA]
      have hm : symmStep (1 / 2) ≤ symmStep ((x + 1) / 2) := hSymm_mono (by linarith [hx.1])
      rw [hSymm_half] at hm
      linarith
    intro w hw
    have habs_le : smoothAbsUnit |w| ≤ 1 := by
      calc smoothAbsUnit |w| ≤ smoothAbsUnit 1 :=
            hMono01 ⟨abs_nonneg w, hw⟩ ⟨zero_le_one, le_rfl⟩ hw
        _ = 1 := hUnit_one
    rcases abs_cases w with ⟨h, _⟩ | ⟨h, _⟩
    · rwa [h] at habs_le
    · rwa [h, hUnit_even] at habs_le

  have hBlockA :
      (∀ u : ℝ, smoothAbs s2RndEps (-u) = smoothAbs s2RndEps u) ∧
      (∀ u : ℝ, s2RndEps ≤ u → smoothAbs s2RndEps u = u) ∧
      (∀ u : ℝ, |u| ≤ smoothAbs s2RndEps u) ∧
      (∀ u : ℝ, |u| ≤ s2RndEps → smoothAbs s2RndEps u ≤ s2RndEps) ∧
      (∀ u : ℝ, HasDerivAt (smoothAbs s2RndEps)
        (2 * symmStep ((u + s2RndEps) / (2 * s2RndEps)) - 1) u) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u
      rw [hSmoothAbs_eq (-u), hSmoothAbs_eq u, neg_div, hUnit_even]
    · intro u hu
      rw [hSmoothAbs_eq u, hUnit_ge1 (u / s2RndEps) ((one_le_div heps_pos).mpr hu),
        mul_div_cancel₀ u (ne_of_gt heps_pos)]
    · intro u
      rw [hSmoothAbs_eq u]
      have h := mul_le_mul_of_nonneg_left (hUnit_abs_le (u / s2RndEps)) (le_of_lt heps_pos)
      rw [abs_div, abs_of_pos heps_pos, mul_div_cancel₀ |u| (ne_of_gt heps_pos)] at h
      exact h
    · intro u hu
      rw [hSmoothAbs_eq u]
      have hw : |u / s2RndEps| ≤ 1 := by
        rw [abs_div, abs_of_pos heps_pos]
        exact (div_le_one heps_pos).mpr hu
      have h1 := mul_le_mul_of_nonneg_left (hUnit_core_le1 (u / s2RndEps) hw) (le_of_lt heps_pos)
      simpa using h1
    · intro u
      have hfn : smoothAbs s2RndEps = fun x => s2RndEps * smoothAbsUnit (x / s2RndEps) :=
        funext hSmoothAbs_eq
      rw [hfn]
      have h1 : HasDerivAt (fun x : ℝ => x / s2RndEps) (1 / s2RndEps) u := by
        simpa using (hasDerivAt_id u).div_const s2RndEps
      have h2 := ((hUnit_hd (u / s2RndEps)).comp u h1).const_mul s2RndEps
      have hval : s2RndEps * (ψA (u / s2RndEps) * (1 / s2RndEps)) =
          2 * symmStep ((u + s2RndEps) / (2 * s2RndEps)) - 1 := by
        dsimp [ψA]
        have harg : (u / s2RndEps + 1) / 2 = (u + s2RndEps) / (2 * s2RndEps) := by
          field_simp [ne_of_gt heps_pos]
        rw [harg]
        field_simp [ne_of_gt heps_pos]
      rw [hval] at h2
      exact h2

  
  
  
  have hPsi_sm : ContDiff ℝ (⊤ : ℕ∞) slide2Psi0 := by
    unfold slide2Psi0
    exact (hSymm_sm.comp (contDiff_const.mul contDiff_id)).mul
      (hSymm_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hPsi_le0 : ∀ u : ℝ, u ≤ 0 → slide2Psi0 u = 0 := by
    intro u hu
    unfold slide2Psi0
    rw [hSymm_le0 (4 * u) (by linarith), zero_mul]
  have hPsi_ge1 : ∀ u : ℝ, 1 ≤ u → slide2Psi0 u = 0 := by
    intro u hu
    unfold slide2Psi0
    rw [hSymm_le0 (4 * (1 - u)) (by linarith), mul_zero]
  have hPsi_Icc : ∀ u : ℝ, 0 ≤ slide2Psi0 u ∧ slide2Psi0 u ≤ 1 := by
    intro u
    unfold slide2Psi0
    have h1 := hSymm_Icc (4 * u)
    have h2 := hSymm_Icc (4 * (1 - u))
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  have hPsi_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < slide2Psi0 u := by
    intro u hu
    unfold slide2Psi0
    exact mul_pos (hSymm_pos (4 * u) (by linarith [hu.1]))
      (hSymm_pos (4 * (1 - u)) (by linarith [hu.2]))
  have hPsi_one : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), slide2Psi0 u = 1 := by
    intro u hu
    unfold slide2Psi0
    rw [hSymm_ge1 (4 * u) (by linarith [hu.1]),
      hSymm_ge1 (4 * (1 - u)) (by linarith [hu.2]), mul_one]
  have hPsi_sym : ∀ u : ℝ, slide2Psi0 (1 - u) = slide2Psi0 u := by
    intro u
    unfold slide2Psi0
    rw [sub_sub_cancel, mul_comm]
  have hPsi_int_q1 : intervalIntegral slide2Psi0 0 (1 / 4) MeasureTheory.volume = 1 / 8 := by
    have hcongr : intervalIntegral slide2Psi0 0 (1 / 4) MeasureTheory.volume =
        intervalIntegral (fun u => symmStep ((u - 0) / (1 / 4))) 0 (0 + 1 / 4) MeasureTheory.volume := by
      rw [zero_add]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
      unfold slide2Psi0
      rw [hSymm_ge1 (4 * (1 - u)) (by linarith [hu.2]), mul_one]
      congr 1
      ring
    rw [hcongr, hSymm_ramp_int 0 (1 / 4) (by norm_num)]
    norm_num
  have hPsi_int_mid : intervalIntegral slide2Psi0 (1 / 4) (3 / 4) MeasureTheory.volume = 1 / 2 := by
    have hcongr : intervalIntegral slide2Psi0 (1 / 4) (3 / 4) MeasureTheory.volume =
        intervalIntegral (fun _ => (1 : ℝ)) (1 / 4) (3 / 4) MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
      exact hPsi_one u hu
    rw [hcongr, hInt_const]
    norm_num
  have hPsi_int_q3 : intervalIntegral slide2Psi0 (3 / 4) 1 MeasureTheory.volume = 1 / 8 := by
    have hcongr : intervalIntegral slide2Psi0 (3 / 4) 1 MeasureTheory.volume =
        intervalIntegral (fun u => slide2Psi0 (1 - u)) (3 / 4) 1 MeasureTheory.volume :=
      intervalIntegral.integral_congr (fun u _ => (hPsi_sym u).symm)
    have hsub := intervalIntegral.integral_comp_sub_left (a := (3 / 4 : ℝ)) (b := 1) slide2Psi0 1
    have ha0 : (1 : ℝ) - 1 = 0 := sub_self 1
    have hb0 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [ha0, hb0] at hsub
    exact (hcongr.trans hsub).trans hPsi_int_q1
  have hPsi_int01 : intervalIntegral slide2Psi0 0 1 MeasureTheory.volume = 3 / 4 := by
    rw [hAdj3 slide2Psi0 hPsi_sm.continuous 0 (1 / 4) (3 / 4) 1,
      hPsi_int_q1, hPsi_int_mid, hPsi_int_q3]
    norm_num

  have hChi_hd : ∀ x : ℝ, HasDerivAt slide2ChiInt ((4 / 3) * slide2Psi0 x) x := by
    intro x
    unfold slide2ChiInt
    exact ((hPsi_sm.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (4 / 3 : ℝ)
  have hChi_sm : ContDiff ℝ (⊤ : ℕ∞) slide2ChiInt :=
    hContDiff_of_deriv slide2ChiInt (fun x => (4 / 3) * slide2Psi0 x) hChi_hd
      (contDiff_const.mul hPsi_sm)
  have hChi_qtr : slide2ChiInt (1 / 4) = 1 / 6 := by
    unfold slide2ChiInt
    rw [hPsi_int_q1]
    norm_num
  have hChi_le0 : ∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0 := by
    intro x hx
    unfold slide2ChiInt
    have hcongr : intervalIntegral slide2Psi0 0 x MeasureTheory.volume =
        intervalIntegral (fun _ => (0 : ℝ)) 0 x MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_ge hx] at hu
      exact hPsi_le0 u hu.2
    rw [hcongr, intervalIntegral.integral_zero, mul_zero]
  have hChi_ge1 : ∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1 := by
    intro x hx
    unfold slide2ChiInt
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1)
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 : ℝ) x)
    have htail : intervalIntegral slide2Psi0 1 x MeasureTheory.volume = 0 := by
      have hcongr : intervalIntegral slide2Psi0 1 x MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) 1 x MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hx] at hu
        exact hPsi_ge1 u hu.1
      rw [hcongr, intervalIntegral.integral_zero]
    rw [← hadj, hPsi_int01, htail]
    norm_num
  have hChi_mono : Monotone slide2ChiInt := by
    apply monotone_of_deriv_nonneg (fun x => (hChi_hd x).differentiableAt)
    intro x
    rw [(hChi_hd x).deriv]
    exact mul_nonneg (by norm_num) (hPsi_Icc x).1
  have hChi_Icc : ∀ x : ℝ, 0 ≤ slide2ChiInt x ∧ slide2ChiInt x ≤ 1 := by
    intro x
    constructor
    · by_cases hx : x ≤ 0
      · rw [hChi_le0 x hx]
      · calc (0 : ℝ) = slide2ChiInt 0 := (hChi_le0 0 le_rfl).symm
          _ ≤ slide2ChiInt x := hChi_mono (le_of_lt (not_le.mp hx))
    · by_cases hx : 1 ≤ x
      · rw [hChi_ge1 x hx]
      · calc slide2ChiInt x ≤ slide2ChiInt 1 := hChi_mono (le_of_lt (not_le.mp hx))
          _ = 1 := hChi_ge1 1 le_rfl
  have hChi_sym : ∀ x : ℝ, slide2ChiInt (1 - x) = 1 - slide2ChiInt x := by
    let HChi : ℝ → ℝ := fun x => slide2ChiInt (1 - x) + slide2ChiInt x
    have hH_hd : ∀ x : ℝ, HasDerivAt HChi 0 x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
        HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id x)
      have h2 := ((hChi_hd (1 - x)).comp x h1).add (hChi_hd x)
      have h0 : ((4 / 3) * slide2Psi0 (1 - x)) * (0 - 1) + (4 / 3) * slide2Psi0 x = 0 := by
        rw [hPsi_sym x]; ring
      rw [h0] at h2
      exact h2
    have hH_const : ∀ x : ℝ, HChi x = HChi 0 := fun x =>
      is_const_of_deriv_eq_zero (fun t => (hH_hd t).differentiableAt)
        (fun t => (hH_hd t).deriv) x 0
    intro x
    have hx := hH_const x
    dsimp [HChi] at hx
    rw [sub_zero, hChi_ge1 1 le_rfl, hChi_le0 0 le_rfl, add_zero] at hx
    linarith
  have hChi_deriv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv slide2ChiInt x := by
    intro x hx
    rw [(hChi_hd x).deriv]
    exact mul_pos (by norm_num) (hPsi_pos x hx)
  have hChi_deriv_bounds : ∀ x : ℝ, 0 ≤ deriv slide2ChiInt x ∧ deriv slide2ChiInt x ≤ 4 / 3 := by
    intro x
    rw [(hChi_hd x).deriv]
    have hp := hPsi_Icc x
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hChi_deriv_one : deriv slide2ChiInt 1 = 0 := by
    rw [(hChi_hd 1).deriv, hPsi_ge1 1 le_rfl, mul_zero]
  have hChi_half : slide2ChiInt (1 / 2) = 1 / 2 := by
    have h := hChi_sym (1 / 2)
    norm_num at h
    linarith

  
  have hV_sm : ContDiff ℝ (⊤ : ℕ∞) slide2VStd := by
    unfold slide2VStd
    exact contDiff_const.add (contDiff_const.mul (hChi_sm.comp (contDiff_id.add contDiff_const)))
  have hV_hd : ∀ s : ℝ, HasDerivAt slide2VStd (2 * slide2Psi0 (s + 1 / 2)) s := by
    intro s
    unfold slide2VStd
    have h1 : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 s :=
      (hasDerivAt_id s).add_const (1 / 2 : ℝ)
    have h2 := (((hChi_hd (s + 1 / 2)).comp s h1).const_mul (3 / 2 : ℝ)).const_add (-(3 / 4 : ℝ))
    have hval : (3 / 2 : ℝ) * (((4 / 3) * slide2Psi0 (s + 1 / 2)) * 1) =
        2 * slide2Psi0 (s + 1 / 2) := by ring
    rw [hval] at h2
    exact h2
  have hV_deriv_bounds : ∀ s : ℝ, 0 ≤ deriv slide2VStd s ∧ deriv slide2VStd s ≤ 2 := by
    intro s
    rw [(hV_hd s).deriv]
    have hp := hPsi_Icc (s + 1 / 2)
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hV_mono : Monotone slide2VStd := by
    apply monotone_of_deriv_nonneg (fun s => (hV_hd s).differentiableAt)
    intro s
    exact (hV_deriv_bounds s).1
  have hV_strictMono_core : StrictMonoOn slide2VStd (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-1 / 2) (1 / 2)) hV_sm.continuous.continuousOn
    rw [interior_Icc]
    intro s hs
    rw [(hV_hd s).deriv]
    exact mul_pos (by norm_num) (hPsi_pos (s + 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hV_left : ∀ s : ℝ, s ≤ -1 / 2 → slide2VStd s = -3 / 4 := by
    intro s hs
    unfold slide2VStd
    rw [hChi_le0 (s + 1 / 2) (by linarith)]
    norm_num
  have hV_right : ∀ s : ℝ, 1 / 2 ≤ s → slide2VStd s = 3 / 4 := by
    intro s hs
    unfold slide2VStd
    rw [hChi_ge1 (s + 1 / 2) (by linarith)]
    norm_num
  have hV_odd : ∀ s : ℝ, slide2VStd (-s) = -slide2VStd s := by
    intro s
    unfold slide2VStd
    have harg : -s + (1 / 2 : ℝ) = 1 - (s + 1 / 2) := by ring
    rw [harg, hChi_sym (s + 1 / 2)]
    ring
  have hV_neg_qtr : slide2VStd (-1 / 4) = -1 / 2 := by
    unfold slide2VStd
    have harg : (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 := by norm_num
    rw [harg, hChi_qtr]
    norm_num
  have hV_pos_qtr : slide2VStd (1 / 4) = 1 / 2 := by
    have h := hV_odd (1 / 4)
    have harg : -(1 / 4 : ℝ) = -1 / 4 := by norm_num
    rw [harg, hV_neg_qtr] at h
    linarith

  
  have hUVel_sm : ContDiff ℝ (⊤ : ℕ∞) slide2UVel := by
    unfold slide2UVel
    exact contDiff_const.mul
      ((contDiff_const.sub (hChi_sm.comp ((contDiff_const.mul contDiff_id).add contDiff_const))).sub
        (hChi_sm.comp (contDiff_const.mul contDiff_id)))
  have hUVel_odd : ∀ t : ℝ, slide2UVel (-t) = -slide2UVel t := by
    intro t
    unfold slide2UVel
    have h1 : 2 * (-t) + 1 = 1 - 2 * t := by ring
    have h2 : 2 * (-t) = 1 - (2 * t + 1) := by ring
    rw [h1, h2, hChi_sym (2 * t), hChi_sym (2 * t + 1)]
    ring
  have hUVel_left : ∀ t : ℝ, t ≤ -1 / 2 → slide2UVel t = 1 / 2 := by
    intro t ht
    unfold slide2UVel
    rw [hChi_le0 (2 * t + 1) (by linarith), hChi_le0 (2 * t) (by linarith)]
    norm_num
  have hUVel_nonneg_neg : ∀ t : ℝ, t ≤ 0 → 0 ≤ slide2UVel t := by
    intro t ht
    unfold slide2UVel
    rw [hChi_le0 (2 * t) (by linarith)]
    linarith [(hChi_Icc (2 * t + 1)).2]
  have hU_hd : ∀ s : ℝ, HasDerivAt slide2UStd (slide2UVel s) s := by
    intro s
    unfold slide2UStd
    simpa using ((hUVel_sm.continuous.integral_hasStrictDerivAt (-1) s).hasDerivAt).const_add (-1)
  have hU_sm : ContDiff ℝ (⊤ : ℕ∞) slide2UStd :=
    hContDiff_of_deriv slide2UStd slide2UVel hU_hd hUVel_sm
  have hU_even : ∀ s : ℝ, slide2UStd (-s) = slide2UStd s := by
    let GU : ℝ → ℝ := fun s => slide2UStd (-s) - slide2UStd s
    have hG_hd : ∀ s : ℝ, HasDerivAt GU 0 s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
      have h2 := ((hU_hd (-s)).comp s h1).sub (hU_hd s)
      have h0 : slide2UVel (-s) * (-1) - slide2UVel s = 0 := by rw [hUVel_odd s]; ring
      rw [h0] at h2
      exact h2
    have hG_const : ∀ s : ℝ, GU s = GU 0 := fun s =>
      is_const_of_deriv_eq_zero (fun t => (hG_hd t).differentiableAt)
        (fun t => (hG_hd t).deriv) s 0
    intro s
    have hs := hG_const s
    dsimp [GU] at hs
    rw [neg_zero, sub_self] at hs
    linarith
  have hU_left : ∀ s : ℝ, s ≤ -1 / 2 → slide2UStd s = -1 / 2 + (1 / 2) * s := by
    intro s hs
    unfold slide2UStd
    have hcongr : intervalIntegral slide2UVel (-1) s MeasureTheory.volume =
        intervalIntegral (fun _ => (1 / 2 : ℝ)) (-1) s MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht_le : t ≤ -1 / 2 := by
        rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      exact hUVel_left t ht_le
    rw [hcongr, hInt_const]
    ring
  have hU_right : ∀ s : ℝ, 1 / 2 ≤ s → slide2UStd s = -1 / 2 - (1 / 2) * s := by
    intro s hs
    rw [← hU_even s, hU_left (-s) (by linarith)]
    ring
  have hU_zero : slide2UStd 0 = -5 / 8 := by
    let fChiComp : ℝ → ℝ := fun x => 1 - slide2ChiInt x
    have hfC_cont : Continuous fChiComp := continuous_const.sub hChi_sm.continuous
    have hfC_int : intervalIntegral fChiComp 0 1 MeasureTheory.volume = 1 / 2 :=
      hRefl_int01 fChiComp hfC_cont (fun x => by dsimp [fChiComp]; rw [hChi_sym x]; ring)
    have hint1 : intervalIntegral slide2UVel (-1) (-1 / 2) MeasureTheory.volume = 1 / 4 := by
      have hcongr : intervalIntegral slide2UVel (-1) (-1 / 2) MeasureTheory.volume =
          intervalIntegral (fun _ => (1 / 2 : ℝ)) (-1) (-1 / 2) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2)] at ht
        exact hUVel_left t ht.2
      rw [hcongr, hInt_const]
      norm_num
    have hint2 : intervalIntegral slide2UVel (-1 / 2) 0 MeasureTheory.volume = 1 / 8 := by
      have hcongr : intervalIntegral slide2UVel (-1 / 2) 0 MeasureTheory.volume =
          intervalIntegral (fun t => (1 / 2 : ℝ) * fChiComp (2 * t + 1)) (-1 / 2) 0
            MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at ht
        unfold slide2UVel
        dsimp [fChiComp]
        rw [hChi_le0 (2 * t) (by linarith [ht.2]), sub_zero]
      have hmul := intervalIntegral.mul_integral_comp_mul_left
        (a := (-1 / 2 : ℝ)) (b := 0) (f := fun y => fChiComp (y + 1)) 2
      have ha0 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
      have hb0 : (2 : ℝ) * 0 = 0 := by norm_num
      rw [ha0, hb0] at hmul
      change 2 * intervalIntegral (fun t => fChiComp (2 * t + 1)) (-1 / 2) 0 MeasureTheory.volume =
        intervalIntegral (fun y => fChiComp (y + 1)) (-1) 0 MeasureTheory.volume at hmul
      have hadd := intervalIntegral.integral_comp_add_right (a := (-1 : ℝ)) (b := 0) fChiComp 1
      have ha1 : (-1 : ℝ) + 1 = 0 := by norm_num
      have hb1 : (0 : ℝ) + 1 = 1 := by norm_num
      rw [ha1, hb1] at hadd
      rw [hcongr, intervalIntegral.integral_const_mul]
      linarith [hmul, hadd, hfC_int]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hUVel_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1 : ℝ) (-1 / 2))
      (hUVel_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2 : ℝ) 0)
    unfold slide2UStd
    linarith [hadj, hint1, hint2]
  have hU_mono_neg : MonotoneOn slide2UStd (Set.Icc (-1 : ℝ) 0) := by
    have hU_diff : Differentiable ℝ slide2UStd := fun s => (hU_hd s).differentiableAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-1) 0) hU_diff.continuous.continuousOn
      hU_diff.differentiableOn
    rw [interior_Icc]
    intro t ht
    rw [(hU_hd t).deriv]
    exact hUVel_nonneg_neg t (le_of_lt ht.2)
  have hU_box : ∀ s ∈ Set.Icc (-1 : ℝ) 1, -1 ≤ slide2UStd s ∧ slide2UStd s ≤ -5 / 8 := by
    intro s hs
    have habs_le : |s| ≤ 1 := abs_le.mpr hs
    have habs_nn : 0 ≤ |s| := abs_nonneg s
    set r : ℝ := -|s|
    have hr_mem : r ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hr_eq : slide2UStd r = slide2UStd s := by
      dsimp [r]
      rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, hU_even s]
      · rw [h, neg_neg]
    have hlo : -1 ≤ slide2UStd r := by
      have h1 := hU_mono_neg ⟨le_rfl, by norm_num⟩ hr_mem hr_mem.1
      rw [hU_left (-1) (by norm_num)] at h1
      linarith
    have hhi : slide2UStd r ≤ -5 / 8 := by
      have h2 := hU_mono_neg hr_mem ⟨by norm_num, le_rfl⟩ hr_mem.2
      rwa [hU_zero] at h2
    rw [← hr_eq]
    exact ⟨hlo, hhi⟩
  have hU_deriv_left : ∀ s ∈ Set.Icc (-1 : ℝ) (-1 / 4), 1 / 4 ≤ deriv slide2UStd s := by
    intro s hs
    rw [(hU_hd s).deriv]
    unfold slide2UVel
    rw [hChi_le0 (2 * s) (by linarith [hs.2])]
    have hle : slide2ChiInt (2 * s + 1) ≤ 1 / 2 := by
      calc slide2ChiInt (2 * s + 1) ≤ slide2ChiInt (1 / 2) := hChi_mono (by linarith [hs.2])
        _ = 1 / 2 := hChi_half
    linarith

  have hBlockB :
      ContDiff ℝ (⊤ : ℕ∞) slide2ChiInt ∧
      ContDiff ℝ (⊤ : ℕ∞) slide2UStd ∧
      (∀ x : ℝ, slide2ChiInt (1 - x) = 1 - slide2ChiInt x) ∧
      (∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1) ∧
      (∀ x : ℝ, 0 ≤ slide2ChiInt x ∧ slide2ChiInt x ≤ 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv slide2ChiInt x) ∧
      (∀ x : ℝ, 0 ≤ deriv slide2ChiInt x ∧ deriv slide2ChiInt x ≤ 4 / 3) ∧
      deriv slide2ChiInt 1 = 0 ∧
      (∀ s : ℝ, slide2UStd (-s) = slide2UStd s ∧ slide2VStd (-s) = -slide2VStd s) ∧
      slide2VStd (-1 / 4) = -1 / 2 ∧
      slide2VStd (1 / 4) = 1 / 2 ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) (-1 / 2),
        slide2VStd s = -3 / 4 ∧ slide2UStd s = -1 / 2 + (1 / 2) * s) ∧
      (∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
        slide2VStd s = 3 / 4 ∧ slide2UStd s = -1 / 2 - (1 / 2) * s) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, -1 ≤ slide2UStd s ∧ slide2UStd s ≤ -5 / 8) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) (-1 / 4),
        -3 / 4 ≤ slide2VStd s ∧ slide2VStd s ≤ -1 / 2 ∧
        1 / 4 ≤ deriv slide2UStd s ∧ 0 ≤ deriv slide2VStd s ∧ deriv slide2VStd s ≤ 2) ∧
      (∀ s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
        -1 / 2 < slide2VStd s ∧ slide2VStd s < 1 / 2 ∧ 0 < deriv slide2VStd s) ∧
      (∀ s ∈ Set.Icc (1 / 4 : ℝ) 1,
        1 / 2 ≤ slide2VStd s ∧ slide2VStd s ≤ 3 / 4 ∧
        deriv slide2UStd s ≤ -1 / 4 ∧ 0 ≤ deriv slide2VStd s ∧ deriv slide2VStd s ≤ 2) := by
    refine ⟨hChi_sm, hU_sm, hChi_sym, hChi_le0, hChi_ge1, hChi_Icc, hChi_deriv_pos,
      hChi_deriv_bounds, hChi_deriv_one, fun s => ⟨hU_even s, hV_odd s⟩,
      hV_neg_qtr, hV_pos_qtr, ?_, ?_, hU_box, ?_, ?_, ?_⟩
    · intro s hs
      exact ⟨hV_left s hs.2, hU_left s hs.2⟩
    · intro s hs
      exact ⟨hV_right s hs.1, hU_right s hs.1⟩
    · intro s hs
      have hv_lo : -3 / 4 ≤ slide2VStd s := by
        calc (-3 / 4 : ℝ) = slide2VStd (-1) := (hV_left (-1) (by norm_num)).symm
          _ ≤ slide2VStd s := hV_mono hs.1
      have hv_hi : slide2VStd s ≤ -1 / 2 := by
        calc slide2VStd s ≤ slide2VStd (-1 / 4) := hV_mono hs.2
          _ = -1 / 2 := hV_neg_qtr
      exact ⟨hv_lo, hv_hi, hU_deriv_left s hs, (hV_deriv_bounds s).1, (hV_deriv_bounds s).2⟩
    · intro s hs
      have hlo : -1 / 2 < slide2VStd s := by
        calc (-1 / 2 : ℝ) = slide2VStd (-1 / 4) := hV_neg_qtr.symm
          _ < slide2VStd s := hV_strictMono_core (by norm_num) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.1
      have hhi : slide2VStd s < 1 / 2 := by
        calc slide2VStd s < slide2VStd (1 / 4) :=
              hV_strictMono_core ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by norm_num) hs.2
          _ = 1 / 2 := hV_pos_qtr
      have hdpos : 0 < deriv slide2VStd s := by
        rw [(hV_hd s).deriv]
        exact mul_pos (by norm_num) (hPsi_pos (s + 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact ⟨hlo, hhi, hdpos⟩
    · intro s hs
      have hv_lo : 1 / 2 ≤ slide2VStd s := by
        calc (1 / 2 : ℝ) = slide2VStd (1 / 4) := hV_pos_qtr.symm
          _ ≤ slide2VStd s := hV_mono hs.1
      have hv_hi : slide2VStd s ≤ 3 / 4 := by
        calc slide2VStd s ≤ slide2VStd 1 := hV_mono hs.2
          _ = 3 / 4 := hV_right 1 (by norm_num)
      have hdu_hi : deriv slide2UStd s ≤ -1 / 4 := by
        have hneg := hU_deriv_left (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [(hU_hd (-s)).deriv, hUVel_odd s] at hneg
        rw [(hU_hd s).deriv]
        linarith
      exact ⟨hv_lo, hv_hi, hdu_hi, (hV_deriv_bounds s).1, (hV_deriv_bounds s).2⟩

  
  
  
  have h3pi8_pos : (0 : ℝ) < 3 * Real.pi / 8 := by positivity
  have h9pi32_pos : (0 : ℝ) < 9 * Real.pi / 32 := by positivity
  have hBump_sm : ContDiff ℝ (⊤ : ℕ∞) slide2SigmaBump := by
    unfold slide2SigmaBump
    exact hPsi_sm.comp ((contDiff_id.sub contDiff_const).div_const (3 * Real.pi / 8))
  have hBump_Icc : ∀ θ : ℝ, 0 ≤ slide2SigmaBump θ ∧ slide2SigmaBump θ ≤ 1 :=
    fun θ => hPsi_Icc _
  have hBump_left : ∀ θ : ℝ, θ ≤ Real.pi / 16 → slide2SigmaBump θ = 0 := by
    intro θ hθ
    unfold slide2SigmaBump
    exact hPsi_le0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h3pi8_pos))
  have hBump_right : ∀ θ : ℝ, 7 * Real.pi / 16 ≤ θ → slide2SigmaBump θ = 0 := by
    intro θ hθ
    unfold slide2SigmaBump
    exact hPsi_ge1 _ ((one_le_div h3pi8_pos).mpr (by linarith))
  have hBump_refl : ∀ u : ℝ, slide2SigmaBump (Real.pi / 2 - u) = slide2SigmaBump u := by
    intro u
    unfold slide2SigmaBump
    have harg : (Real.pi / 2 - u - Real.pi / 16) / (3 * Real.pi / 8) =
        1 - (u - Real.pi / 16) / (3 * Real.pi / 8) := by
      field_simp [ne_of_gt hpi_pos]
      ring
    rw [harg, hPsi_sym]
  have hBump_int_core :
      intervalIntegral slide2SigmaBump (Real.pi / 16) (7 * Real.pi / 16) MeasureTheory.volume =
        9 * Real.pi / 32 := by
    unfold slide2SigmaBump
    have hshift := intervalIntegral.integral_comp_sub_right
      (a := Real.pi / 16) (b := 7 * Real.pi / 16)
      (fun x => slide2Psi0 (x / (3 * Real.pi / 8))) (Real.pi / 16)
    have ha0 : Real.pi / 16 - Real.pi / 16 = 0 := sub_self _
    have hb0 : 7 * Real.pi / 16 - Real.pi / 16 = 3 * Real.pi / 8 := by ring
    rw [ha0, hb0] at hshift
    rw [hshift, intervalIntegral.integral_comp_div slide2Psi0 (ne_of_gt h3pi8_pos),
      zero_div, div_self (ne_of_gt h3pi8_pos), smul_eq_mul, hPsi_int01]
    ring

  have hSig_hd : ∀ (δ u : ℝ),
      HasDerivAt (slide2SigmaAux δ)
        ((2 / Real.pi) * δ + ((2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)) * slide2SigmaBump u) u := by
    intro δ u
    unfold slide2SigmaAux
    have h1 : HasDerivAt (fun t : ℝ => δ + (2 / Real.pi) * δ * t) ((2 / Real.pi) * δ) u := by
      simpa using ((hasDerivAt_id u).const_mul ((2 / Real.pi) * δ)).const_add δ
    have h2 : HasDerivAt
        (fun t : ℝ => ((2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)) *
          intervalIntegral slide2SigmaBump 0 t MeasureTheory.volume)
        (((2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)) * slide2SigmaBump u) u :=
      ((hBump_sm.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul _
    exact h1.add h2

  have hSig_sm_any : ∀ δ : ℝ, ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux δ) := by
    intro δ
    exact hContDiff_of_deriv (slide2SigmaAux δ) _ (hSig_hd δ)
      (contDiff_const.add (contDiff_const.mul hBump_sm))

  have hSig_pkg : ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      slide2SigmaAux δ 0 = δ ∧
      slide2SigmaAux δ (Real.pi / 4) = Real.pi ∧
      (∀ u : ℝ, slide2SigmaAux δ (Real.pi / 2 - u) = 2 * Real.pi - slide2SigmaAux δ u) ∧
      (∀ u : ℝ, u ≤ Real.pi / 16 → slide2SigmaAux δ u = δ + (2 / Real.pi) * δ * u) ∧
      (∀ u : ℝ, 7 * Real.pi / 16 ≤ u →
        slide2SigmaAux δ u = 2 * Real.pi - δ + (2 / Real.pi) * δ * (u - Real.pi / 2)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        δ ≤ slide2SigmaAux δ u ∧ slide2SigmaAux δ u ≤ 2 * Real.pi - δ ∧
        (2 / Real.pi) * δ ≤ deriv (slide2SigmaAux δ) u) := by
    intro δ hδ
    let C : ℝ := (2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)
    have hC_pos : 0 < C := div_pos (by linarith [hpi_pos, hδ.2]) h9pi32_pos
    have hBump_int_left : ∀ θ : ℝ, θ ≤ Real.pi / 16 →
        intervalIntegral slide2SigmaBump 0 θ MeasureTheory.volume = 0 := by
      intro θ hθ
      have hcongr : intervalIntegral slide2SigmaBump 0 θ MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) 0 θ MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hu_le : u ≤ Real.pi / 16 := by
          rcases Set.mem_uIcc.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hpi_pos]
        exact hBump_left u hu_le
      rw [hcongr, intervalIntegral.integral_zero]
    have hSig_left : ∀ u : ℝ, u ≤ Real.pi / 16 →
        slide2SigmaAux δ u = δ + (2 / Real.pi) * δ * u := by
      intro u hu
      unfold slide2SigmaAux
      dsimp only
      rw [hBump_int_left u hu, mul_zero, add_zero]
    have hSig_right : ∀ u : ℝ, 7 * Real.pi / 16 ≤ u →
        slide2SigmaAux δ u = 2 * Real.pi - δ + (2 / Real.pi) * δ * (u - Real.pi / 2) := by
      intro u hu
      unfold slide2SigmaAux
      have htot := hAdj3 slide2SigmaBump hBump_sm.continuous 0 (Real.pi / 16) (7 * Real.pi / 16) u
      have htail : intervalIntegral slide2SigmaBump (7 * Real.pi / 16) u MeasureTheory.volume = 0 := by
        have hcongr :
            intervalIntegral slide2SigmaBump (7 * Real.pi / 16) u MeasureTheory.volume =
            intervalIntegral (fun _ => (0 : ℝ)) (7 * Real.pi / 16) u MeasureTheory.volume := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hu] at hx
          exact hBump_right x hx.1
        rw [hcongr, intervalIntegral.integral_zero]
      have hint_tot : intervalIntegral slide2SigmaBump 0 u MeasureTheory.volume = 9 * Real.pi / 32 := by
        linarith [htot, hBump_int_left (Real.pi / 16) le_rfl, hBump_int_core, htail]
      rw [hint_tot]
      have hC_mul : ((2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)) * (9 * Real.pi / 32) =
          2 * Real.pi - 3 * δ :=
        div_mul_cancel₀ _ (ne_of_gt h9pi32_pos)
      dsimp only
      rw [hC_mul]
      field_simp [ne_of_gt hpi_pos]
      ring
    have h0 : slide2SigmaAux δ 0 = δ := by
      rw [hSig_left 0 (by positivity)]; ring
    have hpi2 : slide2SigmaAux δ (Real.pi / 2) = 2 * Real.pi - δ := by
      rw [hSig_right (Real.pi / 2) (by linarith)]; ring
    have hRefl : ∀ u : ℝ, slide2SigmaAux δ (Real.pi / 2 - u) = 2 * Real.pi - slide2SigmaAux δ u := by
      let FSig : ℝ → ℝ := fun u => slide2SigmaAux δ (Real.pi / 2 - u) + slide2SigmaAux δ u
      have hF_hd : ∀ u : ℝ, HasDerivAt FSig 0 u := by
        intro u
        have h1 : HasDerivAt (fun t : ℝ => Real.pi / 2 - t) (0 - 1) u :=
          HasDerivAt.sub (hasDerivAt_const u (Real.pi / 2)) (hasDerivAt_id u)
        have h2 := ((hSig_hd δ (Real.pi / 2 - u)).comp u h1).add (hSig_hd δ u)
        have h0' : ((2 / Real.pi) * δ + C * slide2SigmaBump (Real.pi / 2 - u)) * (0 - 1) +
            ((2 / Real.pi) * δ + C * slide2SigmaBump u) = 0 := by
          rw [hBump_refl u]; ring
        change HasDerivAt FSig
          (((2 / Real.pi) * δ + C * slide2SigmaBump (Real.pi / 2 - u)) * (0 - 1) +
            ((2 / Real.pi) * δ + C * slide2SigmaBump u)) u at h2
        rw [h0'] at h2
        exact h2
      have hF_const : ∀ u : ℝ, FSig u = FSig 0 := fun u =>
        is_const_of_deriv_eq_zero (fun t => (hF_hd t).differentiableAt)
          (fun t => (hF_hd t).deriv) u 0
      intro u
      have hu := hF_const u
      dsimp [FSig] at hu
      rw [sub_zero, hpi2, h0] at hu
      linarith
    have hpi4 : slide2SigmaAux δ (Real.pi / 4) = Real.pi := by
      have hr := hRefl (Real.pi / 4)
      have harg : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      rw [harg] at hr
      linarith
    have hDeriv_lo : ∀ u : ℝ, (2 / Real.pi) * δ ≤ deriv (slide2SigmaAux δ) u := by
      intro u
      rw [(hSig_hd δ u).deriv]
      have hnn : 0 ≤ C * slide2SigmaBump u := mul_nonneg (le_of_lt hC_pos) (hBump_Icc u).1
      dsimp [C] at hnn
      linarith
    have hMono : Monotone (slide2SigmaAux δ) := by
      apply monotone_of_deriv_nonneg (fun u => (hSig_hd δ u).differentiableAt)
      intro u
      have hpos : 0 < (2 / Real.pi) * δ := mul_pos (by positivity) hδ.1
      linarith [hDeriv_lo u]
    refine ⟨h0, hpi4, hRefl, hSig_left, hSig_right, ?_⟩
    intro u hu
    exact ⟨by linarith [hMono hu.1, h0], by linarith [hMono hu.2, hpi2], hDeriv_lo u⟩

  have hDelta1_eq : slide2Delta1 r_tube = (96 / 31 : ℝ) * Real.pi * r_tube := by
    unfold slide2Delta1 slide2SpdSub
    field_simp [ne_of_gt hpi_pos]
    ring
  have hDelta1_Ioo : slide2Delta1 r_tube ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := by
    rw [hDelta1_eq]
    refine ⟨by positivity, ?_⟩
    nlinarith [hpi_pos, hr_le]
  have hr_Ioo : r_tube ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨hr_pos, by linarith [hr_le, hpi_gt]⟩

  have hBlockC :
      ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux (slide2Delta1 r_tube)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux r_tube) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 256 →
        slide2SigmaAux δ 0 = δ ∧
        slide2SigmaAux δ (Real.pi / 4) = Real.pi ∧
        (∀ u : ℝ, slide2SigmaAux δ (Real.pi / 2 - u) = 2 * Real.pi - slide2SigmaAux δ u) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 16),
          slide2SigmaAux δ u = δ + (2 / Real.pi) * δ * u) ∧
        (∀ u ∈ Set.Icc (7 * Real.pi / 16) (Real.pi / 2),
          slide2SigmaAux δ u = 2 * Real.pi - δ + (2 / Real.pi) * δ * (u - Real.pi / 2)) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          δ ≤ slide2SigmaAux δ u ∧ slide2SigmaAux δ u ≤ 2 * Real.pi - δ ∧
          (2 / Real.pi) * δ ≤ deriv (slide2SigmaAux δ) u)) := by
    refine ⟨hSig_sm_any _, hSig_sm_any _, ?_⟩
    intro δ hδ_pos hδ_le
    obtain ⟨h0, hpi4, hrefl, hleft, hright, hbds⟩ :=
      hSig_pkg δ ⟨hδ_pos, by linarith [hδ_le, hpi_gt]⟩
    exact ⟨h0, hpi4, hrefl, fun u hu => hleft u hu.2, fun u hu => hright u hu.1, hbds⟩

  
  
  
  have hq_pos : (0 : ℝ) < s2RndQ := by unfold s2RndQ; positivity
  have hq_ne : s2RndQ ≠ 0 := ne_of_gt hq_pos
  have hq_32 : 32 * s2RndQ = Real.pi / 16 := by unfold s2RndQ; ring
  have hq_128 : 128 * s2RndQ = Real.pi / 4 := by unfold s2RndQ; ring
  have hq_192 : 192 * s2RndQ = 3 * Real.pi / 8 := by unfold s2RndQ; ring
  have hq_224 : 224 * s2RndQ = 7 * Real.pi / 16 := by unfold s2RndQ; ring
  have hq_352 : 352 * s2RndQ = 11 * Real.pi / 16 := by unfold s2RndQ; ring
  have hq_416 : 416 * s2RndQ = 13 * Real.pi / 16 := by unfold s2RndQ; ring
  have hq_448 : 448 * s2RndQ = 7 * Real.pi / 8 := by unfold s2RndQ; ring
  have hq_512 : 512 * s2RndQ = Real.pi := by unfold s2RndQ; ring
  have hq_544 : 544 * s2RndQ = 17 * Real.pi / 16 := by unfold s2RndQ; ring
  have hq_640 : 640 * s2RndQ = 5 * Real.pi / 4 := by unfold s2RndQ; ring
  have hq_1024 : 1024 * s2RndQ = 2 * Real.pi := by unfold s2RndQ; ring
  have hq_1280 : 1280 * s2RndQ = 5 * Real.pi / 2 := by unfold s2RndQ; ring

  have hSymm_rat_lb : ∀ (x : ℝ), 1 / 2 < x → x < 1 →
      let d := (1 - x)⁻¹ - x⁻¹
      ((1 + d / 4) ^ 4) / ((1 + d / 4) ^ 4 + 1) ≤ symmStep x := by
    intro x hx1 hx2 d
    unfold symmStep
    have hx_pos : 0 < x := by linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have hx_nle : ¬ (x ≤ 0) := not_le.mpr hx_pos
    have h1x_nle : ¬ (1 - x ≤ 0) := not_le.mpr h1x_pos
    have hd_pos : 0 < d := by
      change 0 < (1 - x)⁻¹ - x⁻¹
      rw [inv_sub_inv (ne_of_gt h1x_pos) (ne_of_gt hx_pos)]
      exact div_pos (by linarith) (mul_pos h1x_pos hx_pos)
    have hgx : expNegInvGlue x = Real.exp (-x⁻¹) := by
      rw [expNegInvGlue.eq_def]
      simp only [hx_nle, ↓reduceIte]
    have hg1x : expNegInvGlue (1 - x) = Real.exp (-(1 - x)⁻¹) := by
      rw [expNegInvGlue.eq_def]
      simp only [h1x_nle, ↓reduceIte]
    have hstx : Real.smoothTransition x =
        Real.exp (-x⁻¹) / (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) := by
      rw [Real.smoothTransition.eq_def, hgx, hg1x]
    have hst1x : Real.smoothTransition (1 - x) =
        Real.exp (-(1 - x)⁻¹) / (Real.exp (-(1 - x)⁻¹) + Real.exp (-x⁻¹)) := by
      rw [Real.smoothTransition.eq_def, sub_sub_cancel, hg1x, hgx]
    have hexp_split : Real.exp (-x⁻¹) = Real.exp (-(1 - x)⁻¹) * Real.exp d := by
      rw [← Real.exp_add]
      congr 1
      dsimp [d]
      ring
    have hb_pos : 0 < Real.exp (-(1 - x)⁻¹) := Real.exp_pos _
    have hed_pos : 0 < Real.exp d := Real.exp_pos _
    have hsymm_eq : (Real.smoothTransition x + 1 - Real.smoothTransition (1 - x)) / 2 =
        Real.exp d / (Real.exp d + 1) := by
      rw [hstx, hst1x, hexp_split]
      field_simp [ne_of_gt hb_pos, ne_of_gt hed_pos]
      ring
    rw [hsymm_eq]
    have h1 : 1 + d / 4 ≤ Real.exp (d / 4) := by
      linarith [Real.add_one_le_exp (d / 4)]
    have h4 : (1 + d / 4) ^ 4 ≤ (Real.exp (d / 4)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have hexp4 : (Real.exp (d / 4)) ^ 4 = Real.exp d := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp4] at h4
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

  have hBump_arg_q : ∀ u : ℝ,
      slide2SigmaBump u = slide2Psi0 ((u - 32 * s2RndQ) / (192 * s2RndQ)) := by
    intro u
    unfold slide2SigmaBump
    rw [← hq_32, ← hq_192]

  have hBump_int_176 :
      intervalIntegral slide2SigmaBump 0 (176 * s2RndQ) MeasureTheory.volume = 120 * s2RndQ := by
    have hi1 : intervalIntegral slide2SigmaBump 0 (32 * s2RndQ) MeasureTheory.volume = 0 := by
      have hcongr : intervalIntegral slide2SigmaBump 0 (32 * s2RndQ) MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) 0 (32 * s2RndQ) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 32 * s2RndQ)] at hu
        exact hBump_left u (by linarith [hu.2, hq_32])
      rw [hcongr, intervalIntegral.integral_zero]
    have hi2 : intervalIntegral slide2SigmaBump (32 * s2RndQ) (80 * s2RndQ) MeasureTheory.volume =
        24 * s2RndQ := by
      have hcongr : intervalIntegral slide2SigmaBump (32 * s2RndQ) (80 * s2RndQ) MeasureTheory.volume =
          intervalIntegral (fun u => symmStep ((u - 32 * s2RndQ) / (48 * s2RndQ)))
            (32 * s2RndQ) (32 * s2RndQ + 48 * s2RndQ) MeasureTheory.volume := by
        have h80 : 32 * s2RndQ + 48 * s2RndQ = 80 * s2RndQ := by ring
        rw [h80]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 32 * s2RndQ ≤ 80 * s2RndQ)] at hu
        rw [hBump_arg_q u]
        unfold slide2Psi0
        have hw_hi : (u - 32 * s2RndQ) / (192 * s2RndQ) ≤ 1 / 4 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [hu.2])
        rw [hSymm_ge1 (4 * (1 - (u - 32 * s2RndQ) / (192 * s2RndQ))) (by linarith), mul_one]
        congr 1
        field_simp [hq_ne]
        ring
      rw [hcongr, hSymm_ramp_int (32 * s2RndQ) (48 * s2RndQ) (by positivity)]
      ring
    have hi3 : intervalIntegral slide2SigmaBump (80 * s2RndQ) (176 * s2RndQ) MeasureTheory.volume =
        96 * s2RndQ := by
      have hcongr : intervalIntegral slide2SigmaBump (80 * s2RndQ) (176 * s2RndQ) MeasureTheory.volume =
          intervalIntegral (fun _ => (1 : ℝ)) (80 * s2RndQ) (176 * s2RndQ) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 80 * s2RndQ ≤ 176 * s2RndQ)] at hu
        rw [hBump_arg_q u]
        exact hPsi_one _ ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [hu.1]),
          (div_le_iff₀ (by positivity)).mpr (by linarith [hu.2])⟩
      rw [hcongr, hInt_const]
      ring
    rw [hAdj3 slide2SigmaBump hBump_sm.continuous 0 (32 * s2RndQ) (80 * s2RndQ) (176 * s2RndQ),
      hi1, hi2, hi3]
    ring

  have hBump_fall_step : ∀ (a b c : ℝ),
      176 ≤ a → a ≤ b → b < 200 →
      c ≤ symmStep ((224 - b) / 48) →
      (b - a) * c * s2RndQ ≤
        intervalIntegral slide2SigmaBump (a * s2RndQ) (b * s2RndQ) MeasureTheory.volume := by
    intro a b c ha hab hb hc
    have hab_q : a * s2RndQ ≤ b * s2RndQ := mul_le_mul_of_nonneg_right hab (le_of_lt hq_pos)
    have hmono : intervalIntegral (fun _ => c) (a * s2RndQ) (b * s2RndQ) MeasureTheory.volume ≤
        intervalIntegral slide2SigmaBump (a * s2RndQ) (b * s2RndQ) MeasureTheory.volume :=
      intervalIntegral.integral_mono_on hab_q
        (continuous_const.intervalIntegrable (a * s2RndQ) (b * s2RndQ))
        (hBump_sm.continuous.intervalIntegrable (a * s2RndQ) (b * s2RndQ))
      (fun u hu => by
        rw [hBump_arg_q u]
        unfold slide2Psi0
        have hw_lo : 3 / 4 ≤ (u - 32 * s2RndQ) / (192 * s2RndQ) :=
          (le_div_iff₀ (by positivity)).mpr (by nlinarith [hu.1, ha, hq_pos])
        rw [hSymm_ge1 (4 * ((u - 32 * s2RndQ) / (192 * s2RndQ))) (by linarith), one_mul]
        have harg_eq : 4 * (1 - (u - 32 * s2RndQ) / (192 * s2RndQ)) =
            (224 * s2RndQ - u) / (48 * s2RndQ) := by
          field_simp [hq_ne]; ring
        rw [harg_eq]
        have harg_ge : (224 - b) / 48 ≤ (224 * s2RndQ - u) / (48 * s2RndQ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [hu.2, hq_pos]
        exact le_trans hc (hSymm_mono harg_ge))
    rw [hInt_const] at hmono
    linarith

  have hBump_int_193_lb :
      (1619 / 12 : ℝ) * s2RndQ ≤
        intervalIntegral slide2SigmaBump 0 (193 * s2RndQ) MeasureTheory.volume := by
    have hc1 : (23 / 24 : ℝ) ≤ symmStep ((224 - 184 : ℝ) / 48) := by
      have h := hSymm_rat_lb (5 / 6) (by norm_num) (by norm_num)
      dsimp only at h
      have hnum : ((224 - 184 : ℝ) / 48) = 5 / 6 := by norm_num
      rw [hnum]
      linarith [show (23 / 24 : ℝ) ≤
        ((1 + ((1 - (5 / 6 : ℝ))⁻¹ - (5 / 6 : ℝ)⁻¹) / 4) ^ 4) /
        (((1 + ((1 - (5 / 6 : ℝ))⁻¹ - (5 / 6 : ℝ)⁻¹) / 4) ^ 4) + 1) by norm_num]
    have hc2 : (5 / 6 : ℝ) ≤ symmStep ((224 - 190 : ℝ) / 48) := by
      have h := hSymm_rat_lb (17 / 24) (by norm_num) (by norm_num)
      dsimp only at h
      have hnum : ((224 - 190 : ℝ) / 48) = 17 / 24 := by norm_num
      rw [hnum]
      linarith [show (5 / 6 : ℝ) ≤
        ((1 + ((1 - (17 / 24 : ℝ))⁻¹ - (17 / 24 : ℝ)⁻¹) / 4) ^ 4) /
        (((1 + ((1 - (17 / 24 : ℝ))⁻¹ - (17 / 24 : ℝ)⁻¹) / 4) ^ 4) + 1) by norm_num]
    have hc3 : (3 / 4 : ℝ) ≤ symmStep ((224 - 193 : ℝ) / 48) := by
      have h := hSymm_rat_lb (31 / 48) (by norm_num) (by norm_num)
      dsimp only at h
      have hnum : ((224 - 193 : ℝ) / 48) = 31 / 48 := by norm_num
      rw [hnum]
      linarith [show (3 / 4 : ℝ) ≤
        ((1 + ((1 - (31 / 48 : ℝ))⁻¹ - (31 / 48 : ℝ)⁻¹) / 4) ^ 4) /
        (((1 + ((1 - (31 / 48 : ℝ))⁻¹ - (31 / 48 : ℝ)⁻¹) / 4) ^ 4) + 1) by norm_num]
    have hs1 := hBump_fall_step 176 184 (23 / 24) (by norm_num) (by norm_num) (by norm_num) hc1
    have hs2 := hBump_fall_step 184 190 (5 / 6) (by norm_num) (by norm_num) (by norm_num) hc2
    have hs3 := hBump_fall_step 190 193 (3 / 4) (by norm_num) (by norm_num) (by norm_num) hc3
    have hadj0 := intervalIntegral.integral_add_adjacent_intervals
      (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (176 * s2RndQ))
      (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (176 * s2RndQ) (193 * s2RndQ))
    have hadj_fall := hAdj3 slide2SigmaBump hBump_sm.continuous
      (176 * s2RndQ) (184 * s2RndQ) (190 * s2RndQ) (193 * s2RndQ)
    linarith [hadj0, hadj_fall, hBump_int_176, hs1, hs2, hs3]

  have hBump_int_194_ub :
      intervalIntegral slide2SigmaBump 0 (194 * s2RndQ) MeasureTheory.volume ≤ 138 * s2RndQ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (176 * s2RndQ))
      (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (176 * s2RndQ) (194 * s2RndQ))
    have htail : intervalIntegral slide2SigmaBump (176 * s2RndQ) (194 * s2RndQ) MeasureTheory.volume ≤
        18 * s2RndQ := by
      have hm : intervalIntegral slide2SigmaBump (176 * s2RndQ) (194 * s2RndQ) MeasureTheory.volume ≤
          intervalIntegral (fun _ => (1 : ℝ)) (176 * s2RndQ) (194 * s2RndQ) MeasureTheory.volume :=
        intervalIntegral.integral_mono_on (by linarith : 176 * s2RndQ ≤ 194 * s2RndQ)
          (hBump_sm.continuous.intervalIntegrable (176 * s2RndQ) (194 * s2RndQ))
          (continuous_const.intervalIntegrable (176 * s2RndQ) (194 * s2RndQ))
          (fun u _ => (hBump_Icc u).2)
      rw [hInt_const] at hm
      linarith
    linarith [hadj, hBump_int_176, htail]

  
  let c_bump : ℝ := (31 / (2 * Real.pi)) *
    ((2 * Real.pi - 3 * slide2Delta1 r_tube) / (9 * Real.pi / 32 : ℝ))
  have hc_bump_q : c_bump * s2RndQ = 31 / 144 - r_tube := by
    dsimp [c_bump]
    rw [hDelta1_eq]
    unfold s2RndQ
    field_simp [ne_of_gt hpi_pos]
    ring
  have hc_bump_pos : 0 < c_bump := by
    have hpos : 0 < c_bump * s2RndQ := by linarith [hc_bump_q, hr_le]
    exact (mul_pos_iff_of_pos_right hq_pos).mp hpos
  have hS47At_kq : ∀ k : ℝ,
      s2RndS47At r_tube (k * s2RndQ) =
        -1 + (48 + (3 / 16) * k) * r_tube +
          c_bump * intervalIntegral slide2SigmaBump 0 (k * s2RndQ) MeasureTheory.volume := by
    intro k
    unfold s2RndS47At slide2SigmaAux
    dsimp [c_bump]
    rw [hDelta1_eq]
    unfold s2RndQ
    field_simp [ne_of_gt hpi_pos]
    ring

  have h193_lo : 28 + 2 * s2RndEps < s2RndS47At r_tube (193 * s2RndQ) := by
    rw [hS47At_kq 193]
    have hm := mul_le_mul_of_nonneg_left hBump_int_193_lb (le_of_lt hc_bump_pos)
    have hmul_eq : c_bump * ((1619 / 12 : ℝ) * s2RndQ) = (31 / 144 - r_tube) * (1619 / 12) := by
      calc c_bump * ((1619 / 12 : ℝ) * s2RndQ) = (c_bump * s2RndQ) * (1619 / 12) := by ring
        _ = (31 / 144 - r_tube) * (1619 / 12) := by rw [hc_bump_q]
    rw [hmul_eq] at hm
    unfold s2RndEps
    linarith [hr_pos, hr_le, hm]

  have h194_lt_frac : s2RndS47At r_tube (194 * s2RndQ) < 689 / 24 := by
    rw [hS47At_kq 194]
    have hm := mul_le_mul_of_nonneg_left hBump_int_194_ub (le_of_lt hc_bump_pos)
    have hmul_eq : c_bump * (138 * s2RndQ) = (31 / 144 - r_tube) * 138 := by
      calc c_bump * (138 * s2RndQ) = (c_bump * s2RndQ) * 138 := by ring
        _ = (31 / 144 - r_tube) * 138 := by rw [hc_bump_q]
    rw [hmul_eq] at hm
    linarith [hr_pos, hm]

  have h194_hi : s2RndS47At r_tube (194 * s2RndQ) < 29 - s2RndEps := by
    unfold s2RndEps
    linarith [h194_lt_frac]

  have hJr1_ub : s2RndJr1 r_tube ≤ 31 / 288 := by
    unfold s2RndJr1
    have hGSh_sm : ContDiff ℝ (⊤ : ℕ∞) (s2RndGSh r_tube) := by
      unfold s2RndGSh
      exact contDiff_const.mul (contDiff_const.add
        (contDiff_const.mul (hBump_sm.add (hBump_sm.comp (contDiff_id.sub contDiff_const)))))
    have hInt1 : IntervalIntegrable
        (fun u => (1 - symmStep ((u - 194 * s2RndQ) / s2RndQ)) * s2RndGSh r_tube u)
        MeasureTheory.volume (194 * s2RndQ) (195 * s2RndQ) :=
      ((continuous_const.sub
        (hSymm_sm.continuous.comp ((continuous_id.sub continuous_const).div_const s2RndQ))).mul
          hGSh_sm.continuous).intervalIntegrable (194 * s2RndQ) (195 * s2RndQ)
    have hInt2 : IntervalIntegrable
        (fun u => (1 - symmStep ((u - 194 * s2RndQ) / s2RndQ)) * ((31 / 144 : ℝ) / s2RndQ))
        MeasureTheory.volume (194 * s2RndQ) (195 * s2RndQ) :=
      ((continuous_const.sub
        (hSymm_sm.continuous.comp ((continuous_id.sub continuous_const).div_const s2RndQ))).mul
          continuous_const).intervalIntegrable (194 * s2RndQ) (195 * s2RndQ)
    have hm := intervalIntegral.integral_mono_on (by linarith : 194 * s2RndQ ≤ 195 * s2RndQ)
      hInt1 hInt2 (fun u hu => by
        have hw_nn : 0 ≤ 1 - symmStep ((u - 194 * s2RndQ) / s2RndQ) := by
          linarith [(hSymm_Icc ((u - 194 * s2RndQ) / s2RndQ)).2]
        apply mul_le_mul_of_nonneg_left _ hw_nn
        have hb2 : slide2SigmaBump (u - 2 * Real.pi) = 0 :=
          hBump_left (u - 2 * Real.pi) (by linarith [hu.2, hq_1024, hq_32])
        have hg_le : s2RndGSh r_tube u ≤
            (31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube) + c_bump := by
          unfold s2RndGSh
          dsimp [c_bump]
          rw [hb2, add_zero]
          have hb1 := (hBump_Icc u).2
          have hmul_le : c_bump * slide2SigmaBump u ≤ c_bump * 1 :=
            mul_le_mul_of_nonneg_left hb1 (le_of_lt hc_bump_pos)
          dsimp [c_bump] at hmul_le
          linarith
        have hbase_q : ((31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube) + c_bump) * s2RndQ =
            31 / 144 - (13 / 16) * r_tube := by
          have h1 : (31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube) * s2RndQ =
              (3 / 16) * r_tube := by
            rw [hDelta1_eq]; unfold s2RndQ; field_simp [ne_of_gt hpi_pos]; ring
          calc ((31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube) + c_bump) * s2RndQ
              = (31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube) * s2RndQ + c_bump * s2RndQ := by ring
            _ = 31 / 144 - (13 / 16) * r_tube := by rw [h1, hc_bump_q]; ring
        have htop : (31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube) + c_bump ≤
            (31 / 144 : ℝ) / s2RndQ := by
          rw [le_div_iff₀ hq_pos, hbase_q]
          linarith [hr_pos]
        exact le_trans hg_le htop)
    have h195 : 195 * s2RndQ = 194 * s2RndQ + s2RndQ := by ring
    rw [intervalIntegral.integral_mul_const, h195, hSymm_comp_ramp_int (194 * s2RndQ) s2RndQ hq_ne] at hm
    have hrhs : (1 / 2) * s2RndQ * ((31 / 144 : ℝ) / s2RndQ) = 31 / 288 := by
      field_simp [hq_ne]; ring
    rw [h195]
    linarith [hm, hrhs]

  have hHalfQMN2 : (1 / 2) * s2RndQ * s2RndMN2 = 513 / 65536 := by
    unfold s2RndQ s2RndMN2 s2RndEps
    field_simp [ne_of_gt hpi_pos]
    ring

  have hMN1_pos : 0 < s2RndMN1 r_tube := by
    unfold s2RndMN1
    rw [hHalfQMN2]
    apply div_pos _ (by positivity)
    unfold s2RndEps
    linarith [h194_lt_frac, hJr1_ub]

  have hNC_eq : (1 / 2) * s2RndQ * s2RndMN2 + 127 * s2RndQ * s2RndMNeck =
      513 / 65536 + (127 / 16384 : ℝ) * Real.pi := by
    rw [hHalfQMN2]
    unfold s2RndQ s2RndMNeck
    ring

  have hCLoop_Ioo : s2RndCLoop r_tube ∈ Set.Ioo (25358 / 10000 : ℝ) (25363 / 10000 : ℝ) := by
    unfold s2RndCLoop
    dsimp only
    rw [hNC_eq]
    unfold s2RndEps
    have hden_pos : 0 < Real.pi - (575 / 512 : ℝ) * r_tube := by linarith [hpi_gt, hr_le]
    constructor
    · rw [lt_div_iff₀ hden_pos]
      linarith [hpi_gt, hpi_lt, hr_pos, hr_le]
    · rw [div_lt_iff₀ hden_pos]
      linarith [hpi_gt, hpi_lt, hr_pos, hr_le]

  
  
  
  have hGSh_sm : ContDiff ℝ (⊤ : ℕ∞) (s2RndGSh r_tube) := by
    unfold s2RndGSh
    exact contDiff_const.mul (contDiff_const.add
      (contDiff_const.mul (hBump_sm.add (hBump_sm.comp (contDiff_id.sub contDiff_const)))))
  have hGSh_pos : ∀ u : ℝ, 0 < s2RndGSh r_tube u := by
    intro u
    unfold s2RndGSh
    have hC1_pos : 0 < (2 * Real.pi - 3 * slide2Delta1 r_tube) / (9 * Real.pi / 32 : ℝ) :=
      div_pos (by linarith [hDelta1_Ioo.2, hpi_pos]) h9pi32_pos
    have hb_nn : 0 ≤ slide2SigmaBump u + slide2SigmaBump (u - 2 * Real.pi) :=
      add_nonneg (hBump_Icc u).1 (hBump_Icc (u - 2 * Real.pi)).1
    have hd_pos : 0 < (2 / Real.pi) * slide2Delta1 r_tube :=
      mul_pos (by positivity) hDelta1_Ioo.1
    exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg hd_pos (mul_nonneg (le_of_lt hC1_pos) hb_nn))

  have hGLoop_sm : ContDiff ℝ (⊤ : ℕ∞) (s2RndGLoop r_tube) := by
    unfold s2RndGLoop
    exact contDiff_const.mul (contDiff_const.add
      (contDiff_const.mul (hBump_sm.comp (contDiff_id.sub contDiff_const))))
  have hGLoop_pos : ∀ u : ℝ, 0 < s2RndGLoop r_tube u := by
    intro u
    unfold s2RndGLoop
    have hC2_pos : 0 < (2 * Real.pi - 3 * r_tube) / (9 * Real.pi / 32 : ℝ) :=
      div_pos (by linarith [hr_Ioo.2, hpi_pos]) h9pi32_pos
    have hd_pos : 0 < (2 / Real.pi) * r_tube := mul_pos (by positivity) hr_pos
    have hc_pos : 0 < s2RndCLoop r_tube := by linarith [hCLoop_Ioo.1]
    exact mul_pos hc_pos
      (add_pos_of_pos_of_nonneg hd_pos (mul_nonneg (le_of_lt hC2_pos) (hBump_Icc (u - Real.pi)).1))

  have hMN2_pos : 0 < s2RndMN2 := by
    unfold s2RndMN2 s2RndEps
    positivity
  have hMNeck_pos : 0 < s2RndMNeck := by
    unfold s2RndMNeck
    norm_num

  have hRamp_sm : ∀ a : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun u => symmStep ((u - a * s2RndQ) / s2RndQ)) :=
    fun a => hSymm_sm.comp ((contDiff_id.sub contDiff_const).div_const s2RndQ)
  have hSlopeFund_sm : ContDiff ℝ (⊤ : ℕ∞) (s2RndSlopeFund r_tube) := by
    unfold s2RndSlopeFund
    exact ((((((contDiff_const.sub (hRamp_sm 194)).add (hRamp_sm 1085)).mul hGSh_sm).add
      ((((hRamp_sm 194).sub (hRamp_sm 351)).add ((hRamp_sm 928).sub (hRamp_sm 1085))).mul contDiff_const)).add
      ((((hRamp_sm 351).sub (hRamp_sm 416)).add ((hRamp_sm 863).sub (hRamp_sm 928))).mul contDiff_const)).add
      ((((hRamp_sm 416).sub (hRamp_sm 543)).add ((hRamp_sm 736).sub (hRamp_sm 863))).mul contDiff_const)).add
      (((hRamp_sm 543).sub (hRamp_sm 736)).mul hGLoop_sm)

  have hRamp_mono_center : ∀ (a b u : ℝ), a ≤ b →
      symmStep ((u - b * s2RndQ) / s2RndQ) ≤ symmStep ((u - a * s2RndQ) / s2RndQ) := by
    intro a b u hab
    apply hSymm_mono
    rw [div_le_div_iff_of_pos_right hq_pos]
    nlinarith [hq_pos]

  have hSlopeFund_pos : ∀ u : ℝ, 0 < s2RndSlopeFund r_tube u := by
    intro u
    unfold s2RndSlopeFund
    set r₁ := symmStep ((u - 194 * s2RndQ) / s2RndQ)
    set tr₁ := symmStep ((u - 1085 * s2RndQ) / s2RndQ)
    set r₂ := symmStep ((u - 351 * s2RndQ) / s2RndQ)
    set tr₂ := symmStep ((u - 928 * s2RndQ) / s2RndQ)
    set r₃ := symmStep ((u - 416 * s2RndQ) / s2RndQ)
    set tr₃ := symmStep ((u - 863 * s2RndQ) / s2RndQ)
    set r₄ := symmStep ((u - 543 * s2RndQ) / s2RndQ)
    set tr₄ := symmStep ((u - 736 * s2RndQ) / s2RndQ)
    have h0_tr1 : 0 ≤ tr₁ := (hSymm_Icc _).1
    have h_r1_1 : r₁ ≤ 1 := (hSymm_Icc _).2
    have hc1 : tr₁ ≤ tr₂ := hRamp_mono_center 928 1085 u (by norm_num)
    have hc2 : tr₂ ≤ tr₃ := hRamp_mono_center 863 928 u (by norm_num)
    have hc3 : tr₃ ≤ tr₄ := hRamp_mono_center 736 863 u (by norm_num)
    have hc4 : tr₄ ≤ r₄ := hRamp_mono_center 543 736 u (by norm_num)
    have hc5 : r₄ ≤ r₃ := hRamp_mono_center 416 543 u (by norm_num)
    have hc6 : r₃ ≤ r₂ := hRamp_mono_center 351 416 u (by norm_num)
    have hc7 : r₂ ≤ r₁ := hRamp_mono_center 194 351 u (by norm_num)
    set w₁ := (1 - r₁) + tr₁
    set w₂ := (r₁ - r₂) + (tr₂ - tr₁)
    set w₃ := (r₂ - r₃) + (tr₃ - tr₂)
    set w₄ := (r₃ - r₄) + (tr₄ - tr₃)
    set w₅ := r₄ - tr₄
    have hw1 : 0 ≤ w₁ := by dsimp [w₁]; linarith
    have hw2 : 0 ≤ w₂ := by dsimp [w₂]; linarith
    have hw3 : 0 ≤ w₃ := by dsimp [w₃]; linarith
    have hw4 : 0 ≤ w₄ := by dsimp [w₄]; linarith
    have hw5 : 0 ≤ w₅ := by dsimp [w₅]; linarith
    have hw_sum : w₁ + w₂ + w₃ + w₄ + w₅ = 1 := by dsimp [w₁, w₂, w₃, w₄, w₅]; ring
    have hg1 := hGSh_pos u
    have hg2 := hMN1_pos
    have hg3 := hMN2_pos
    have hg4 := hMNeck_pos
    have hg5 := hGLoop_pos u
    have ht1 : 0 ≤ w₁ * s2RndGSh r_tube u := mul_nonneg hw1 (le_of_lt hg1)
    have ht2 : 0 ≤ w₂ * s2RndMN1 r_tube := mul_nonneg hw2 (le_of_lt hg2)
    have ht3 : 0 ≤ w₃ * s2RndMN2 := mul_nonneg hw3 (le_of_lt hg3)
    have ht4 : 0 ≤ w₄ * s2RndMNeck := mul_nonneg hw4 (le_of_lt hg4)
    have ht5 : 0 ≤ w₅ * s2RndGLoop r_tube u := mul_nonneg hw5 (le_of_lt hg5)
    have hcase : 1 / 5 ≤ w₁ ∨ 1 / 5 ≤ w₂ ∨ 1 / 5 ≤ w₃ ∨ 1 / 5 ≤ w₄ ∨ 1 / 5 ≤ w₅ := by
      by_contra h
      push Not at h
      linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hw_sum]
    rcases hcase with hc | hc | hc | hc | hc
    · have hp : 0 < w₁ * s2RndGSh r_tube u :=
        lt_of_lt_of_le (by positivity) (mul_le_mul_of_nonneg_right hc (le_of_lt hg1))
      linarith
    · have hp : 0 < w₂ * s2RndMN1 r_tube :=
        lt_of_lt_of_le (by positivity) (mul_le_mul_of_nonneg_right hc (le_of_lt hg2))
      linarith
    · have hp : 0 < w₃ * s2RndMN2 :=
        lt_of_lt_of_le (by positivity) (mul_le_mul_of_nonneg_right hc (le_of_lt hg3))
      linarith
    · have hp : 0 < w₄ * s2RndMNeck :=
        lt_of_lt_of_le (by positivity) (mul_le_mul_of_nonneg_right hc (le_of_lt hg4))
      linarith
    · have hp : 0 < w₅ * s2RndGLoop r_tube u :=
        lt_of_lt_of_le (by positivity) (mul_le_mul_of_nonneg_right hc (le_of_lt hg5))
      linarith

  have hRamp_zero : ∀ (a u : ℝ), u ≤ a * s2RndQ →
      symmStep ((u - a * s2RndQ) / s2RndQ) = 0 := by
    intro a u hu
    exact hSymm_le0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hq_pos))

  have hRamp_one : ∀ (a u : ℝ), (a + 1) * s2RndQ ≤ u →
      symmStep ((u - a * s2RndQ) / s2RndQ) = 1 := by
    intro a u hu
    exact hSymm_ge1 _ ((one_le_div hq_pos).mpr (by linarith))

  have hFloor_of_Ico : ∀ (θ : ℝ) (m : ℤ),
      128 * s2RndQ + 1024 * s2RndQ * (m : ℝ) ≤ θ →
      θ < 128 * s2RndQ + 1024 * s2RndQ * ((m : ℝ) + 1) →
      Int.floor ((θ - Real.pi / 4) / (2 * Real.pi)) = m := by
    intro θ m hlo hhi
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ h2pi_pos, ← hq_128, ← hq_1024]
      linarith
    · rw [div_lt_iff₀ h2pi_pos, ← hq_128, ← hq_1024]
      linarith

  
  let c_seam : ℝ := (31 / (2 * Real.pi)) *
    ((2 / Real.pi) * slide2Delta1 r_tube +
      (2 * Real.pi - 3 * slide2Delta1 r_tube) / (9 * Real.pi / 32 : ℝ))
  have hFund_seam_R : ∀ u ∈ Set.Ico (128 * s2RndQ) (160 * s2RndQ),
      s2RndSlopeFund r_tube u = c_seam := by
    intro u hu
    unfold s2RndSlopeFund
    rw [hRamp_zero 194 u (by linarith [hu.2]),
      hRamp_zero 1085 u (by linarith [hu.2]),
      hRamp_zero 351 u (by linarith [hu.2]),
      hRamp_zero 928 u (by linarith [hu.2]),
      hRamp_zero 416 u (by linarith [hu.2]),
      hRamp_zero 863 u (by linarith [hu.2]),
      hRamp_zero 543 u (by linarith [hu.2]),
      hRamp_zero 736 u (by linarith [hu.2])]
    have hb1 : slide2SigmaBump u = 1 := by
      rw [hBump_arg_q u]
      exact hPsi_one _ ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [hu.1]),
        (div_le_iff₀ (by positivity)).mpr (by linarith [hu.2])⟩
    have hb2 : slide2SigmaBump (u - 2 * Real.pi) = 0 :=
      hBump_left _ (by linarith [hu.2, hq_1024, hq_32])
    unfold s2RndGSh
    dsimp [c_seam]
    rw [hb1, hb2]
    ring

  have hFund_seam_L : ∀ u ∈ Set.Ioo (1120 * s2RndQ) (1152 * s2RndQ),
      s2RndSlopeFund r_tube u = c_seam := by
    intro u hu
    unfold s2RndSlopeFund
    rw [hRamp_one 194 u (by linarith [hu.1]),
      hRamp_one 1085 u (by linarith [hu.1]),
      hRamp_one 351 u (by linarith [hu.1]),
      hRamp_one 928 u (by linarith [hu.1]),
      hRamp_one 416 u (by linarith [hu.1]),
      hRamp_one 863 u (by linarith [hu.1]),
      hRamp_one 543 u (by linarith [hu.1]),
      hRamp_one 736 u (by linarith [hu.1])]
    have hb1 : slide2SigmaBump u = 0 :=
      hBump_right _ (by linarith [hu.1, hq_224])
    have hb2 : slide2SigmaBump (u - 2 * Real.pi) = 1 := by
      rw [hBump_arg_q (u - 2 * Real.pi)]
      exact hPsi_one _ ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [hu.1, hq_1024]),
        (div_le_iff₀ (by positivity)).mpr (by linarith [hu.2, hq_1024])⟩
    unfold s2RndGSh
    dsimp [c_seam]
    rw [hb1, hb2]
    ring

  have hSlopePer_sm : ContDiff ℝ (⊤ : ℕ∞) (s2RndSlopePer r_tube) := by
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    let m : ℤ := Int.floor ((θ₀ - Real.pi / 4) / (2 * Real.pi))
    have hm_lo : 128 * s2RndQ + 1024 * s2RndQ * (m : ℝ) ≤ θ₀ := by
      have h : (m : ℝ) * (2 * Real.pi) ≤ θ₀ - Real.pi / 4 :=
        (le_div_iff₀ h2pi_pos).mp (Int.floor_le ((θ₀ - Real.pi / 4) / (2 * Real.pi)))
      rw [← hq_128, ← hq_1024] at h
      linarith
    have hm_hi : θ₀ < 128 * s2RndQ + 1024 * s2RndQ * ((m : ℝ) + 1) := by
      have h : θ₀ - Real.pi / 4 < ((m : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one ((θ₀ - Real.pi / 4) / (2 * Real.pi)))
      rw [← hq_128, ← hq_1024] at h
      linarith
    by_cases hseam : θ₀ = 128 * s2RndQ + 1024 * s2RndQ * (m : ℝ)
    · have hEv : s2RndSlopePer r_tube =ᶠ[nhds θ₀] (fun _ => c_seam) := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (show θ₀ ∈ Set.Ioo (θ₀ - 32 * s2RndQ) (θ₀ + 32 * s2RndQ) from ⟨by linarith, by linarith⟩)]
          with θ hθ
        unfold s2RndSlopePer
        by_cases hlt : θ < θ₀
        · have hfl : Int.floor ((θ - Real.pi / 4) / (2 * Real.pi)) = m - 1 := by
            apply hFloor_of_Ico
            · push_cast; linarith [hθ.1, hseam]
            · push_cast; linarith [hlt, hseam]
          rw [hfl, ← hq_1024]
          apply hFund_seam_L
          push_cast
          exact ⟨by linarith [hθ.1, hseam], by linarith [hlt, hseam]⟩
        · have hge : θ₀ ≤ θ := not_lt.mp hlt
          have hfl : Int.floor ((θ - Real.pi / 4) / (2 * Real.pi)) = m :=
            hFloor_of_Ico θ m (by linarith) (by linarith [hθ.2, hseam])
          rw [hfl, ← hq_1024]
          exact hFund_seam_R _ ⟨by linarith [hge, hseam], by linarith [hθ.2, hseam]⟩
      exact contDiffAt_const.congr_of_eventuallyEq hEv
    · have hm_lt : 128 * s2RndQ + 1024 * s2RndQ * (m : ℝ) < θ₀ := lt_of_le_of_ne hm_lo (Ne.symm hseam)
      have hEv : s2RndSlopePer r_tube =ᶠ[nhds θ₀]
          (fun θ => s2RndSlopeFund r_tube (θ - 2 * Real.pi * (m : ℝ))) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hm_lt, hm_hi⟩] with θ hθ
        unfold s2RndSlopePer
        rw [hFloor_of_Ico θ m (le_of_lt hθ.1) hθ.2]
      exact ((hSlopeFund_sm.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hEv

  have hS47_hd : ∀ θ : ℝ, HasDerivAt (s2RndS47 r_tube) (s2RndSlopePer r_tube θ) θ := by
    intro θ
    unfold s2RndS47
    simpa using ((hSlopePer_sm.continuous.integral_hasStrictDerivAt (Real.pi / 4) θ).hasDerivAt).const_add (29 / 2)
  have hS47_sm : ContDiff ℝ (⊤ : ℕ∞) (s2RndS47 r_tube) :=
    hContDiff_of_deriv (s2RndS47 r_tube) (s2RndSlopePer r_tube) hS47_hd hSlopePer_sm
  have hS47_deriv_spec : ∀ θ : ℝ,
      s2RndSlopePer r_tube θ = deriv (s2RndS47 r_tube) θ ∧ 0 < deriv (s2RndS47 r_tube) θ := by
    intro θ
    rw [(hS47_hd θ).deriv]
    exact ⟨rfl, hSlopeFund_pos _⟩

  
  have hSlopePer_per : ∀ θ : ℝ, s2RndSlopePer r_tube (θ + 2 * Real.pi) = s2RndSlopePer r_tube θ := by
    intro θ
    unfold s2RndSlopePer
    have hdiv : (θ + 2 * Real.pi - Real.pi / 4) / (2 * Real.pi) =
        (θ - Real.pi / 4) / (2 * Real.pi) + 1 := by
      field_simp [ne_of_gt hpi_pos]; ring
    rw [hdiv, Int.floor_add_one]
    congr 1
    push_cast
    ring

  have hSlopeFund_refl : ∀ u : ℝ,
      s2RndSlopeFund r_tube (5 * Real.pi / 2 - u) = s2RndSlopeFund r_tube u := by
    intro u
    have hgsh_refl : s2RndGSh r_tube (5 * Real.pi / 2 - u) = s2RndGSh r_tube u := by
      unfold s2RndGSh
      dsimp only
      have ha2 : 5 * Real.pi / 2 - u - 2 * Real.pi = Real.pi / 2 - u := by ring
      have ha1 : 5 * Real.pi / 2 - u = Real.pi / 2 - (u - 2 * Real.pi) := by ring
      rw [ha2, ha1, hBump_refl (u - 2 * Real.pi), hBump_refl u, add_comm (slide2SigmaBump (u - 2 * Real.pi))]
    have hgloop_refl : s2RndGLoop r_tube (5 * Real.pi / 2 - u) = s2RndGLoop r_tube u := by
      unfold s2RndGLoop
      have ha : 5 * Real.pi / 2 - u - Real.pi = Real.pi / 2 - (u - Real.pi) := by ring
      rw [ha, hBump_refl (u - Real.pi)]
    have hramp_refl : ∀ (a b : ℝ), a + b = 1279 →
        symmStep ((5 * Real.pi / 2 - u - a * s2RndQ) / s2RndQ) =
          1 - symmStep ((u - b * s2RndQ) / s2RndQ) := by
      intro a b hab
      have harg : (5 * Real.pi / 2 - u - a * s2RndQ) / s2RndQ =
          1 - (u - b * s2RndQ) / s2RndQ := by
        rw [← hq_1280]
        field_simp [hq_ne]
        nlinarith [hab, hq_pos]
      rw [harg, hSymm_one_sub]
    unfold s2RndSlopeFund
    rw [hgsh_refl, hgloop_refl,
      hramp_refl 194 1085 (by norm_num), hramp_refl 1085 194 (by norm_num),
      hramp_refl 351 928 (by norm_num), hramp_refl 928 351 (by norm_num),
      hramp_refl 416 863 (by norm_num), hramp_refl 863 416 (by norm_num),
      hramp_refl 543 736 (by norm_num), hramp_refl 736 543 (by norm_num)]
    ring

  have hSlopePer_refl : ∀ θ : ℝ,
      s2RndSlopePer r_tube (5 * Real.pi / 2 - θ) = s2RndSlopePer r_tube θ := by
    intro θ
    unfold s2RndSlopePer
    set x : ℝ := (θ - Real.pi / 4) / (2 * Real.pi)
    set m : ℤ := Int.floor x
    have hdiv : (5 * Real.pi / 2 - θ - Real.pi / 4) / (2 * Real.pi) = 1 - x := by
      dsimp [x]
      field_simp [ne_of_gt hpi_pos]
      ring
    rw [hdiv]
    have hm_le : (m : ℝ) ≤ x := Int.floor_le x
    have hm_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
    by_cases heq : (m : ℝ) = x
    · have hθ : θ = Real.pi / 4 + 2 * Real.pi * (m : ℝ) := by
        have h := (div_eq_iff (ne_of_gt h2pi_pos)).mp heq.symm
        linarith
      have h1x : 1 - x = ((1 - m : ℤ) : ℝ) := by push_cast; linarith
      rw [h1x, Int.floor_intCast]
      congr 1
      push_cast
      linarith
    · have hlt : (m : ℝ) < x := lt_of_le_of_ne hm_le heq
      have hfl : Int.floor (1 - x) = -m := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      rw [hfl]
      have harg : 5 * Real.pi / 2 - θ - 2 * Real.pi * ((-m : ℤ) : ℝ) =
          5 * Real.pi / 2 - (θ - 2 * Real.pi * (m : ℝ)) := by
        push_cast; ring
      rw [harg]
      exact hSlopeFund_refl _

  
  have hS47_shared : ∀ θ ∈ Set.Icc (62 * s2RndQ) (194 * s2RndQ),
      s2RndS47 r_tube θ = s2RndS47At r_tube θ := by
    have hAt_hd : ∀ u ∈ Set.Icc (62 * s2RndQ) (194 * s2RndQ),
        HasDerivAt (s2RndS47At r_tube) (s2RndSlopePer r_tube u) u := by
      intro u hu
      have hd0 : HasDerivAt (s2RndS47At r_tube)
          ((31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube +
            ((2 * Real.pi - 3 * slide2Delta1 r_tube) / (9 * Real.pi / 32 : ℝ)) *
              slide2SigmaBump u)) u := by
        unfold s2RndS47At
        exact ((hSig_hd (slide2Delta1 r_tube) u).const_mul (31 / (2 * Real.pi))).sub_const 1
      have hper_eq : s2RndSlopePer r_tube u =
          (31 / (2 * Real.pi)) * ((2 / Real.pi) * slide2Delta1 r_tube +
            ((2 * Real.pi - 3 * slide2Delta1 r_tube) / (9 * Real.pi / 32 : ℝ)) *
              slide2SigmaBump u) := by
        unfold s2RndSlopePer
        by_cases hlt : u < 128 * s2RndQ
        · have hfl : Int.floor ((u - Real.pi / 4) / (2 * Real.pi)) = -1 := by
            apply hFloor_of_Ico
            · push_cast; linarith [hu.1]
            · push_cast; linarith [hlt]
          rw [hfl]
          set v : ℝ := u - 2 * Real.pi * ((-1 : ℤ) : ℝ)
          have hv_eq : v = u + 1024 * s2RndQ := by dsimp [v]; push_cast; linarith [hq_1024]
          unfold s2RndSlopeFund
          rw [hRamp_one 194 v (by linarith [hu.1, hv_eq]),
            hRamp_one 1085 v (by linarith [hu.1, hv_eq]),
            hRamp_one 351 v (by linarith [hu.1, hv_eq]),
            hRamp_one 928 v (by linarith [hu.1, hv_eq]),
            hRamp_one 416 v (by linarith [hu.1, hv_eq]),
            hRamp_one 863 v (by linarith [hu.1, hv_eq]),
            hRamp_one 543 v (by linarith [hu.1, hv_eq]),
            hRamp_one 736 v (by linarith [hu.1, hv_eq])]
          unfold s2RndGSh
          have hb1 : slide2SigmaBump v = 0 :=
            hBump_right v (by linarith [hu.1, hv_eq, hq_224])
          have hb2 : v - 2 * Real.pi = u := by dsimp [v]; push_cast; ring
          rw [hb1, hb2]
          ring
        · have hge : 128 * s2RndQ ≤ u := not_lt.mp hlt
          have hfl : Int.floor ((u - Real.pi / 4) / (2 * Real.pi)) = 0 := by
            apply hFloor_of_Ico
            · push_cast; linarith [hge]
            · push_cast; linarith [hu.2]
          rw [hfl]
          push_cast
          rw [mul_zero, sub_zero]
          unfold s2RndSlopeFund
          rw [hRamp_zero 194 u (by linarith [hu.2]),
            hRamp_zero 1085 u (by linarith [hu.2]),
            hRamp_zero 351 u (by linarith [hu.2]),
            hRamp_zero 928 u (by linarith [hu.2]),
            hRamp_zero 416 u (by linarith [hu.2]),
            hRamp_zero 863 u (by linarith [hu.2]),
            hRamp_zero 543 u (by linarith [hu.2]),
            hRamp_zero 736 u (by linarith [hu.2])]
          unfold s2RndGSh
          have hb2 : slide2SigmaBump (u - 2 * Real.pi) = 0 :=
            hBump_left _ (by linarith [hu.2, hq_1024, hq_32])
          rw [hb2]
          ring
      rwa [← hper_eq] at hd0
    have hAt_pi4 : s2RndS47At r_tube (Real.pi / 4) = 29 / 2 := by
      unfold s2RndS47At
      rw [(hSig_pkg (slide2Delta1 r_tube) hDelta1_Ioo).2.1]
      field_simp [ne_of_gt hpi_pos]
      ring
    intro θ hθ
    unfold s2RndS47
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := s2RndS47At r_tube) (f' := s2RndSlopePer r_tube) (a := Real.pi / 4) (b := θ)
      (fun u hu => hAt_hd u (by
        rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hθ.1, hq_128], by linarith [hθ.2, hq_128]⟩))
      (hSlopePer_sm.continuous.intervalIntegrable (Real.pi / 4) θ)
    rw [hftc, hAt_pi4]
    ring

  
  have hPer_fund_half : ∀ u ∈ Set.Icc (128 * s2RndQ) (640 * s2RndQ),
      s2RndSlopePer r_tube u =
        (1 - symmStep ((u - 194 * s2RndQ) / s2RndQ)) * s2RndGSh r_tube u +
        (symmStep ((u - 194 * s2RndQ) / s2RndQ) - symmStep ((u - 351 * s2RndQ) / s2RndQ)) * s2RndMN1 r_tube +
        (symmStep ((u - 351 * s2RndQ) / s2RndQ) - symmStep ((u - 416 * s2RndQ) / s2RndQ)) * s2RndMN2 +
        (symmStep ((u - 416 * s2RndQ) / s2RndQ) - symmStep ((u - 543 * s2RndQ) / s2RndQ)) * s2RndMNeck +
        symmStep ((u - 543 * s2RndQ) / s2RndQ) * s2RndGLoop r_tube u := by
    intro u hu
    unfold s2RndSlopePer
    have hfl : Int.floor ((u - Real.pi / 4) / (2 * Real.pi)) = 0 := by
      apply hFloor_of_Ico
      · push_cast; linarith [hu.1]
      · push_cast; linarith [hu.2]
    rw [hfl]
    push_cast
    rw [mul_zero, sub_zero]
    unfold s2RndSlopeFund
    rw [hRamp_zero 1085 u (by linarith [hu.2]),
      hRamp_zero 928 u (by linarith [hu.2]),
      hRamp_zero 863 u (by linarith [hu.2]),
      hRamp_zero 736 u (by linarith [hu.2])]
    ring

  
  have hS47_11pi16 : s2RndS47 r_tube (11 * Real.pi / 16) = 29 - s2RndEps := by
    have h194_eq : s2RndS47 r_tube (194 * s2RndQ) = s2RndS47At r_tube (194 * s2RndQ) :=
      hS47_shared (194 * s2RndQ) ⟨by linarith, le_rfl⟩
    have hadj0 := intervalIntegral.integral_add_adjacent_intervals
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 4) (194 * s2RndQ))
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (194 * s2RndQ) (352 * s2RndQ))
    have hadj_z1 := hAdj3 (s2RndSlopePer r_tube) hSlopePer_sm.continuous
      (194 * s2RndQ) (195 * s2RndQ) (351 * s2RndQ) (352 * s2RndQ)
    have hz1a : intervalIntegral (s2RndSlopePer r_tube) (194 * s2RndQ) (195 * s2RndQ) MeasureTheory.volume =
        s2RndJr1 r_tube + (1 / 2) * s2RndQ * s2RndMN1 r_tube := by
      have hcongr : intervalIntegral (s2RndSlopePer r_tube) (194 * s2RndQ) (195 * s2RndQ) MeasureTheory.volume =
          intervalIntegral
            (fun u => (1 - symmStep ((u - 194 * s2RndQ) / s2RndQ)) * s2RndGSh r_tube u +
              symmStep ((u - 194 * s2RndQ) / s2RndQ) * s2RndMN1 r_tube)
            (194 * s2RndQ) (195 * s2RndQ) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 194 * s2RndQ ≤ 195 * s2RndQ)] at hu
        rw [hPer_fund_half u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          hRamp_zero 351 u (by linarith [hu.2]),
          hRamp_zero 416 u (by linarith [hu.2]),
          hRamp_zero 543 u (by linarith [hu.2])]
        ring
      have hi1 : IntervalIntegrable
          (fun u => (1 - symmStep ((u - 194 * s2RndQ) / s2RndQ)) * s2RndGSh r_tube u)
          MeasureTheory.volume (194 * s2RndQ) (195 * s2RndQ) :=
        ((continuous_const.sub (hRamp_sm 194).continuous).mul hGSh_sm.continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun u => symmStep ((u - 194 * s2RndQ) / s2RndQ) * s2RndMN1 r_tube)
          MeasureTheory.volume (194 * s2RndQ) (195 * s2RndQ) :=
        ((hRamp_sm 194).continuous.mul continuous_const).intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_add hi1 hi2]
      change s2RndJr1 r_tube +
        intervalIntegral (fun u => symmStep ((u - 194 * s2RndQ) / s2RndQ) * s2RndMN1 r_tube)
          (194 * s2RndQ) (195 * s2RndQ) MeasureTheory.volume = _
      have h195 : 195 * s2RndQ = 194 * s2RndQ + s2RndQ := by ring
      rw [h195, intervalIntegral.integral_mul_const, hSymm_ramp_int (194 * s2RndQ) s2RndQ hq_ne]
    have hz1b : intervalIntegral (s2RndSlopePer r_tube) (195 * s2RndQ) (351 * s2RndQ) MeasureTheory.volume =
        156 * s2RndQ * s2RndMN1 r_tube := by
      have hcongr : intervalIntegral (s2RndSlopePer r_tube) (195 * s2RndQ) (351 * s2RndQ) MeasureTheory.volume =
          intervalIntegral (fun _ => s2RndMN1 r_tube) (195 * s2RndQ) (351 * s2RndQ) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 195 * s2RndQ ≤ 351 * s2RndQ)] at hu
        rw [hPer_fund_half u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          hRamp_one 194 u (by linarith [hu.1]),
          hRamp_zero 351 u (by linarith [hu.2]),
          hRamp_zero 416 u (by linarith [hu.2]),
          hRamp_zero 543 u (by linarith [hu.2])]
        ring
      rw [hcongr, hInt_const]
      ring
    have hz1c : intervalIntegral (s2RndSlopePer r_tube) (351 * s2RndQ) (352 * s2RndQ) MeasureTheory.volume =
        (1 / 2) * s2RndQ * s2RndMN1 r_tube + (1 / 2) * s2RndQ * s2RndMN2 := by
      have hcongr : intervalIntegral (s2RndSlopePer r_tube) (351 * s2RndQ) (352 * s2RndQ) MeasureTheory.volume =
          intervalIntegral
            (fun u => (1 - symmStep ((u - 351 * s2RndQ) / s2RndQ)) * s2RndMN1 r_tube +
              symmStep ((u - 351 * s2RndQ) / s2RndQ) * s2RndMN2)
            (351 * s2RndQ) (351 * s2RndQ + s2RndQ) MeasureTheory.volume := by
        have h352 : 351 * s2RndQ + s2RndQ = 352 * s2RndQ := by ring
        rw [h352]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 351 * s2RndQ ≤ 352 * s2RndQ)] at hu
        rw [hPer_fund_half u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          hRamp_one 194 u (by linarith [hu.1]),
          hRamp_zero 416 u (by linarith [hu.2]),
          hRamp_zero 543 u (by linarith [hu.2])]
        ring
      rw [hcongr, hRamp_lerp_int (351 * s2RndQ) s2RndQ _ _ hq_ne]
    have hmn1_cancel : 157 * s2RndQ * s2RndMN1 r_tube =
        (29 - s2RndEps) - s2RndS47At r_tube (194 * s2RndQ) -
          s2RndJr1 r_tube - (1 / 2) * s2RndQ * s2RndMN2 := by
      unfold s2RndMN1
      exact mul_div_cancel₀ _ (by positivity)
    rw [← hq_352]
    unfold s2RndS47 at h194_eq ⊢
    linarith [h194_eq, hadj0, hadj_z1, hz1a, hz1b, hz1c, hmn1_cancel]

  
  have hS47_13pi16 : s2RndS47 r_tube (13 * Real.pi / 16) = 30 + s2RndEps := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 4) (352 * s2RndQ))
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (352 * s2RndQ) (416 * s2RndQ))
    have hz2 : intervalIntegral (s2RndSlopePer r_tube) (352 * s2RndQ) (416 * s2RndQ) MeasureTheory.volume =
        1 + 2 * s2RndEps := by
      have hcongr : intervalIntegral (s2RndSlopePer r_tube) (352 * s2RndQ) (416 * s2RndQ) MeasureTheory.volume =
          intervalIntegral (fun _ => s2RndMN2) (352 * s2RndQ) (416 * s2RndQ) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 352 * s2RndQ ≤ 416 * s2RndQ)] at hu
        rw [hPer_fund_half u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          hRamp_one 194 u (by linarith [hu.1]),
          hRamp_one 351 u (by linarith [hu.1]),
          hRamp_zero 416 u (by linarith [hu.2]),
          hRamp_zero 543 u (by linarith [hu.2])]
        ring
      rw [hcongr, hInt_const]
      unfold s2RndQ s2RndMN2
      field_simp [ne_of_gt hpi_pos]
      ring
    have h11 := hS47_11pi16
    rw [← hq_352] at h11
    rw [← hq_416]
    unfold s2RndS47 at h11 ⊢
    linarith [h11, hadj, hz2]

  
  have hS47_neck_lo : ∀ θ ∈ Set.Icc (13 * Real.pi / 16) (7 * Real.pi / 8),
      s2RndMNeck ≤ deriv (s2RndS47 r_tube) θ := by
    have hneck_le_mn2 : s2RndMNeck ≤ s2RndMN2 := by
      unfold s2RndMNeck s2RndMN2 s2RndEps
      rw [le_div_iff₀ (by positivity)]
      linarith [hpi_lt]
    intro θ hθ
    rw [(hS47_hd θ).deriv]
    rw [hPer_fund_half θ ⟨by linarith [hθ.1, hq_416], by linarith [hθ.2, hq_448]⟩,
      hRamp_one 194 θ (by linarith [hθ.1, hq_416]),
      hRamp_one 351 θ (by linarith [hθ.1, hq_416]),
      hRamp_zero 543 θ (by linarith [hθ.2, hq_448])]
    have hr3 := hSymm_Icc ((θ - 416 * s2RndQ) / s2RndQ)
    nlinarith [hr3.1, hr3.2, hneck_le_mn2]

  
  have hS47_17pi16_eq : s2RndS47 r_tube (17 * Real.pi / 16) =
      (30 + s2RndEps) + ((1 / 2) * s2RndQ * s2RndMN2 + 127 * s2RndQ * s2RndMNeck) +
        (r_tube / 512) * s2RndCLoop r_tube := by
    have hadj0 := intervalIntegral.integral_add_adjacent_intervals
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 4) (416 * s2RndQ))
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (416 * s2RndQ) (544 * s2RndQ))
    have hadj_z3 := hAdj3 (s2RndSlopePer r_tube) hSlopePer_sm.continuous
      (416 * s2RndQ) (417 * s2RndQ) (543 * s2RndQ) (544 * s2RndQ)
    have hz3a : intervalIntegral (s2RndSlopePer r_tube) (416 * s2RndQ) (417 * s2RndQ) MeasureTheory.volume =
        (1 / 2) * s2RndQ * s2RndMN2 + (1 / 2) * s2RndQ * s2RndMNeck := by
      have hcongr : intervalIntegral (s2RndSlopePer r_tube) (416 * s2RndQ) (417 * s2RndQ) MeasureTheory.volume =
          intervalIntegral
            (fun u => (1 - symmStep ((u - 416 * s2RndQ) / s2RndQ)) * s2RndMN2 +
              symmStep ((u - 416 * s2RndQ) / s2RndQ) * s2RndMNeck)
            (416 * s2RndQ) (416 * s2RndQ + s2RndQ) MeasureTheory.volume := by
        have h417 : 416 * s2RndQ + s2RndQ = 417 * s2RndQ := by ring
        rw [h417]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 416 * s2RndQ ≤ 417 * s2RndQ)] at hu
        rw [hPer_fund_half u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          hRamp_one 194 u (by linarith [hu.1]),
          hRamp_one 351 u (by linarith [hu.1]),
          hRamp_zero 543 u (by linarith [hu.2])]
        ring
      rw [hcongr, hRamp_lerp_int (416 * s2RndQ) s2RndQ _ _ hq_ne]
    have hz3b : intervalIntegral (s2RndSlopePer r_tube) (417 * s2RndQ) (543 * s2RndQ) MeasureTheory.volume =
        126 * s2RndQ * s2RndMNeck := by
      have hcongr : intervalIntegral (s2RndSlopePer r_tube) (417 * s2RndQ) (543 * s2RndQ) MeasureTheory.volume =
          intervalIntegral (fun _ => s2RndMNeck) (417 * s2RndQ) (543 * s2RndQ) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 417 * s2RndQ ≤ 543 * s2RndQ)] at hu
        rw [hPer_fund_half u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          hRamp_one 194 u (by linarith [hu.1]),
          hRamp_one 351 u (by linarith [hu.1]),
          hRamp_one 416 u (by linarith [hu.1]),
          hRamp_zero 543 u (by linarith [hu.2])]
        ring
      rw [hcongr, hInt_const]
      ring
    have hz3c : intervalIntegral (s2RndSlopePer r_tube) (543 * s2RndQ) (544 * s2RndQ) MeasureTheory.volume =
        (1 / 2) * s2RndQ * s2RndMNeck + (r_tube / 512) * s2RndCLoop r_tube := by
      have hcongr : intervalIntegral (s2RndSlopePer r_tube) (543 * s2RndQ) (544 * s2RndQ) MeasureTheory.volume =
          intervalIntegral
            (fun u => (1 - symmStep ((u - 543 * s2RndQ) / s2RndQ)) * s2RndMNeck +
              symmStep ((u - 543 * s2RndQ) / s2RndQ) * (s2RndCLoop r_tube * ((2 / Real.pi) * r_tube)))
            (543 * s2RndQ) (543 * s2RndQ + s2RndQ) MeasureTheory.volume := by
        have h544 : 543 * s2RndQ + s2RndQ = 544 * s2RndQ := by ring
        rw [h544]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith : 543 * s2RndQ ≤ 544 * s2RndQ)] at hu
        rw [hPer_fund_half u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          hRamp_one 194 u (by linarith [hu.1]),
          hRamp_one 351 u (by linarith [hu.1]),
          hRamp_one 416 u (by linarith [hu.1])]
        unfold s2RndGLoop
        dsimp only
        have hb0 : slide2SigmaBump (u - Real.pi) = 0 :=
          hBump_left _ (by linarith [hu.2, hq_512, hq_32])
        rw [hb0, mul_zero, add_zero]
        ring
      rw [hcongr, hRamp_lerp_int (543 * s2RndQ) s2RndQ _ _ hq_ne]
      have htail_eq : (1 / 2) * s2RndQ * (s2RndCLoop r_tube * ((2 / Real.pi) * r_tube)) =
          (r_tube / 512) * s2RndCLoop r_tube := by
        unfold s2RndQ
        field_simp [ne_of_gt hpi_pos]
      linarith
    have h13 := hS47_13pi16
    rw [← hq_416] at h13
    rw [← hq_544]
    unfold s2RndS47 at h13 ⊢
    linarith [h13, hadj0, hadj_z3, hz3a, hz3b, hz3c]

  have hS47_17pi16_Ioo :
      s2RndS47 r_tube (17 * Real.pi / 16) ∈ Set.Ioo (30033 / 1000 : ℝ) (30034 / 1000 : ℝ) := by
    rw [hS47_17pi16_eq, hNC_eq]
    unfold s2RndEps
    have hrc_pos : 0 < (r_tube / 512) * s2RndCLoop r_tube :=
      mul_pos (by positivity) (by linarith [hCLoop_Ioo.1])
    have hrc_hi : (r_tube / 512) * s2RndCLoop r_tube ≤ ((1 / 4096 : ℝ) / 512) * (25363 / 10000) :=
      mul_le_mul (by linarith) (le_of_lt hCLoop_Ioo.2) (by linarith [hCLoop_Ioo.1]) (by norm_num)
    exact ⟨by linarith [hpi_gt, hrc_pos], by linarith [hpi_lt, hrc_hi]⟩

  
  have hS47_aff_loop : ∀ θ ∈ Set.Icc (17 * Real.pi / 16) (5 * Real.pi / 4),
      s2RndS47 r_tube θ =
        38 + s2RndCLoop r_tube * (slide2SigmaAux r_tube (θ - Real.pi) - Real.pi) := by
    intro θ hθ
    let F_loop : ℝ → ℝ := fun u => s2RndCLoop r_tube * slide2SigmaAux r_tube (u - Real.pi)
    have hF_hd : ∀ u : ℝ, HasDerivAt F_loop (s2RndGLoop r_tube u) u := by
      intro u
      dsimp [F_loop]
      have h1 : HasDerivAt (fun t : ℝ => t - Real.pi) 1 u := (hasDerivAt_id u).sub_const Real.pi
      have h2 := ((hSig_hd r_tube (u - Real.pi)).comp u h1).const_mul (s2RndCLoop r_tube)
      unfold s2RndGLoop
      simpa [mul_one] using h2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 4) (17 * Real.pi / 16))
      (hSlopePer_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (17 * Real.pi / 16) θ)
    have hcongr : intervalIntegral (s2RndSlopePer r_tube) (17 * Real.pi / 16) θ MeasureTheory.volume =
        intervalIntegral (s2RndGLoop r_tube) (17 * Real.pi / 16) θ MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hθ.1] at hu
      rw [hPer_fund_half u ⟨by linarith [hu.1, hq_544], by linarith [hu.2, hθ.2, hq_640]⟩,
        hRamp_one 194 u (by linarith [hu.1, hq_544]),
        hRamp_one 351 u (by linarith [hu.1, hq_544]),
        hRamp_one 416 u (by linarith [hu.1, hq_544]),
        hRamp_one 543 u (by linarith [hu.1, hq_544])]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F_loop) (f' := s2RndGLoop r_tube) (a := 17 * Real.pi / 16) (b := θ)
      (fun u _ => hF_hd u)
      (hGLoop_sm.continuous.intervalIntegrable (17 * Real.pi / 16) θ)
    have hsig_pi16 : slide2SigmaAux r_tube (17 * Real.pi / 16 - Real.pi) = (9 / 8) * r_tube := by
      have ha : 17 * Real.pi / 16 - Real.pi = Real.pi / 16 := by ring
      rw [ha, (hSig_pkg r_tube hr_Ioo).2.2.2.1 (Real.pi / 16) le_rfl]
      field_simp [ne_of_gt hpi_pos]
      ring
    have hcloop_cancel : s2RndCLoop r_tube * (Real.pi - (575 / 512 : ℝ) * r_tube) =
        (8 - s2RndEps) - ((1 / 2) * s2RndQ * s2RndMN2 + 127 * s2RndQ * s2RndMNeck) := by
      unfold s2RndCLoop
      have hden_ne : Real.pi - (575 / 512 : ℝ) * r_tube ≠ 0 :=
        ne_of_gt (by linarith [hpi_gt, hr_le])
      exact div_mul_cancel₀ _ hden_ne
    have h17 := hS47_17pi16_eq
    unfold s2RndS47 at h17 ⊢
    dsimp [F_loop] at hftc
    rw [hsig_pi16] at hftc
    have halg :
        ((30 + s2RndEps) + ((1 / 2) * s2RndQ * s2RndMN2 + 127 * s2RndQ * s2RndMNeck) +
          (r_tube / 512) * s2RndCLoop r_tube) +
        (s2RndCLoop r_tube * slide2SigmaAux r_tube (θ - Real.pi) -
          s2RndCLoop r_tube * ((9 / 8) * r_tube)) =
        30 + s2RndEps + ((1 / 2) * s2RndQ * s2RndMN2 + 127 * s2RndQ * s2RndMNeck) +
          s2RndCLoop r_tube * (Real.pi - (575 / 512 : ℝ) * r_tube) +
          s2RndCLoop r_tube * (slide2SigmaAux r_tube (θ - Real.pi) - Real.pi) := by
      ring
    linarith [h17, hadj, hcongr, hftc, hcloop_cancel, halg]

  have hS47_5pi4 : s2RndS47 r_tube (5 * Real.pi / 4) = 38 := by
    rw [hS47_aff_loop (5 * Real.pi / 4) ⟨by linarith, le_rfl⟩]
    have ha : 5 * Real.pi / 4 - Real.pi = Real.pi / 4 := by ring
    rw [ha, (hSig_pkg r_tube hr_Ioo).2.1, sub_self, mul_zero, add_zero]

  
  have hS47_refl : ∀ θ : ℝ, s2RndS47 r_tube (5 * Real.pi / 2 - θ) = 76 - s2RndS47 r_tube θ := by
    let HSym : ℝ → ℝ := fun θ => s2RndS47 r_tube (5 * Real.pi / 2 - θ) + s2RndS47 r_tube θ
    have hH_hd : ∀ θ : ℝ, HasDerivAt HSym 0 θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => 5 * Real.pi / 2 - t) (0 - 1) θ :=
        HasDerivAt.sub (hasDerivAt_const θ (5 * Real.pi / 2)) (hasDerivAt_id θ)
      have h2 := ((hS47_hd (5 * Real.pi / 2 - θ)).comp θ h1).add (hS47_hd θ)
      have h0 : s2RndSlopePer r_tube (5 * Real.pi / 2 - θ) * (0 - 1) +
          s2RndSlopePer r_tube θ = 0 := by
        rw [hSlopePer_refl θ]; ring
      rw [h0] at h2
      exact h2
    have hH_const : ∀ θ : ℝ, HSym θ = HSym (5 * Real.pi / 4) := fun θ =>
      is_const_of_deriv_eq_zero (fun t => (hH_hd t).differentiableAt)
        (fun t => (hH_hd t).deriv) θ (5 * Real.pi / 4)
    intro θ
    have h := hH_const θ
    dsimp [HSym] at h
    have ha : 5 * Real.pi / 2 - 5 * Real.pi / 4 = 5 * Real.pi / 4 := by ring
    rw [ha, hS47_5pi4] at h
    linarith

  have hS47_per : ∀ θ : ℝ, s2RndS47 r_tube (θ + 2 * Real.pi) = s2RndS47 r_tube θ + 47 := by
    let PPer : ℝ → ℝ := fun θ => s2RndS47 r_tube (θ + 2 * Real.pi) - s2RndS47 r_tube θ
    have hP_hd : ∀ θ : ℝ, HasDerivAt PPer 0 θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 θ :=
        (hasDerivAt_id θ).add_const (2 * Real.pi)
      have h2 := ((hS47_hd (θ + 2 * Real.pi)).comp θ h1).sub (hS47_hd θ)
      have h0 : s2RndSlopePer r_tube (θ + 2 * Real.pi) * 1 - s2RndSlopePer r_tube θ = 0 := by
        rw [hSlopePer_per θ]; ring
      rw [h0] at h2
      exact h2
    have hP_const : ∀ θ : ℝ, PPer θ = PPer (Real.pi / 4) := fun θ =>
      is_const_of_deriv_eq_zero (fun t => (hP_hd t).differentiableAt)
        (fun t => (hP_hd t).deriv) θ (Real.pi / 4)
    have hpi4_val : s2RndS47 r_tube (Real.pi / 4) = 29 / 2 := by
      unfold s2RndS47
      rw [intervalIntegral.integral_same, add_zero]
    have h9pi4_val : s2RndS47 r_tube (Real.pi / 4 + 2 * Real.pi) = 123 / 2 := by
      have ha : Real.pi / 4 + 2 * Real.pi = 5 * Real.pi / 2 - Real.pi / 4 := by ring
      rw [ha, hS47_refl (Real.pi / 4), hpi4_val]
      norm_num
    intro θ
    have h := hP_const θ
    dsimp [PPer] at h
    rw [h9pi4_val, hpi4_val] at h
    linarith

  exact ⟨hBlockA, hBlockB, hBlockC,
    ⟨hS47_sm, hS47_deriv_spec, hS47_per, hS47_refl, hS47_shared,
      h193_lo, h194_hi, hS47_11pi16, hS47_13pi16, hS47_5pi4,
      hS47_neck_lo, hS47_17pi16_Ioo, hCLoop_Ioo, hS47_aff_loop⟩⟩


theorem slide2_round_shared_arc_actenv_and_reflectY (r_tube : ℝ) (K_std B_rot : Knot)
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096)
    (hSpec : s2RndReparamSpec r_tube)
    (hK_std : K_std.curve = slide2StdCurve r_tube)
    (hB_rot : B_rot.curve = smoothCornerRound slide2AfterRotVerts (1 / 1024 : ℝ)) :
    (∀ θ ∈ Set.Ioo (62 * s2RndQ) (194 * s2RndQ),
      K_std.curve θ = B_rot.curve (s2RndAlpha r_tube θ)) ∧
    (∀ θ ∈ Set.Icc (63 * s2RndQ) (193 * s2RndQ),
      B_rot.curve (s2RndAlpha r_tube θ) ∉ s2RndActEnv r_tube) ∧
    (∀ t : ℝ, ∀ θ ∈ Set.Icc (193 * s2RndQ) (1087 * s2RndQ),
      s2RndFamily r_tube K_std B_rot t (5 * Real.pi / 2 - θ) =
        s2RndReflectY (s2RndFamily r_tube K_std B_rot t θ)) :=
by
  rcases hSpec with ⟨hBlockA, hBlockB, hBlockC, hBlockD⟩
  rcases hBlockA with ⟨hAbs_even, hAbs_ge, hAbs_le_self, hAbs_le_eps, _⟩
  have hChi_1 : ∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1 := hBlockB.2.2.2.2.1
  have hUV_symm : ∀ s : ℝ, slide2UStd (-s) = slide2UStd s ∧ slide2VStd (-s) = -slide2VStd s :=
    hBlockB.2.2.2.2.2.2.2.2.2.1
  have hUV_right : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      slide2VStd s = 3 / 4 ∧ slide2UStd s = -1 / 2 - (1 / 2) * s :=
    hBlockB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hBlockC with ⟨hSig1_sm, _, hSigAll⟩
  rcases hBlockD with ⟨_, hS47_deriv, hS47_per, hS47_symm, hS47_sh, hS47_193_lo, hS47_194_hi, _⟩

  have hEps_eq : s2RndEps = (1 / 1024 : ℝ) := rfl
  have hEps_pos : (0 : ℝ) < s2RndEps := by unfold s2RndEps; norm_num
  have hAbs_neg : ∀ u : ℝ, u ≤ -s2RndEps → smoothAbs s2RndEps u = -u := by
    intro u hu
    rw [← hAbs_even u, hAbs_ge (-u) (by linarith)]

  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hq_pos : (0 : ℝ) < s2RndQ := by unfold s2RndQ; positivity
  have hq_256 : 256 * s2RndQ = Real.pi / 2 := by unfold s2RndQ; ring
  have hq_512 : 512 * s2RndQ = Real.pi := by unfold s2RndQ; ring
  have hq_640 : 640 * s2RndQ = 5 * Real.pi / 4 := by unfold s2RndQ; ring
  have hq_768 : 768 * s2RndQ = 3 * Real.pi / 2 := by unfold s2RndQ; ring
  have hq_1024 : 1024 * s2RndQ = 2 * Real.pi := by unfold s2RndQ; ring
  have hq_1280 : 1280 * s2RndQ = 5 * Real.pi / 2 := by unfold s2RndQ; ring

  let δ₁ : ℝ := slide2Delta1 r_tube
  have hδ₁_val : δ₁ = (96 * Real.pi / 31) * r_tube := by
    change (3 / 4) * r_tube / (31 / (128 * Real.pi)) = (96 * Real.pi / 31) * r_tube
    field_simp [ne_of_gt hpi]
    ring
  have hδ₁_pos : 0 < δ₁ := by
    rw [hδ₁_val]
    positivity
  have hδ₁_le : δ₁ ≤ 1 / 256 := by
    rw [hδ₁_val]
    nlinarith [hr_pos, hr_le, hpi_lt4]
  have hr_le256 : r_tube ≤ 1 / 256 := by linarith
  have hSig1 := hSigAll δ₁ hδ₁_pos hδ₁_le
  have hSig2 := hSigAll r_tube hr_pos hr_le256
  have hSig1_mono : StrictMonoOn (slide2SigmaAux δ₁) (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hSig1_sm.continuous.continuousOn
    intro u hu
    have hu_mem : u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := interior_subset hu
    have hlo : (2 / Real.pi) * δ₁ ≤ deriv (slide2SigmaAux δ₁) u := (hSig1.2.2.2.2.2 u hu_mem).2.2
    have hpos : 0 < (2 / Real.pi) * δ₁ := by positivity
    linarith

  have hS47_mono : StrictMono (s2RndS47 r_tube) :=
    strictMono_of_deriv_pos (fun θ => (hS47_deriv θ).2)
  have hS47_62_gt : s2RndEps < s2RndS47 r_tube (62 * s2RndQ) := by
    have hArg : 5 * Real.pi / 2 - 62 * s2RndQ = 194 * s2RndQ + 2 * Real.pi := by linarith
    have hSym := hS47_symm (62 * s2RndQ)
    rw [hArg, hS47_per (194 * s2RndQ), hS47_sh (194 * s2RndQ) ⟨by linarith, le_rfl⟩] at hSym
    linarith
  have hS47_194_lt : s2RndS47 r_tube (194 * s2RndQ) < 29 - s2RndEps := by
    rw [hS47_sh (194 * s2RndQ) ⟨by linarith, le_rfl⟩]
    exact hS47_194_hi
  have hS47_193_eq : s2RndS47 r_tube (193 * s2RndQ) = s2RndS47At r_tube (193 * s2RndQ) :=
    hS47_sh (193 * s2RndQ) ⟨by linarith, by linarith⟩
  have hS47_63_eq : s2RndS47 r_tube (63 * s2RndQ) = 29 - s2RndS47At r_tube (193 * s2RndQ) := by
    have hArg : 5 * Real.pi / 2 - 63 * s2RndQ = 193 * s2RndQ + 2 * Real.pi := by linarith
    have hSym := hS47_symm (63 * s2RndQ)
    rw [hArg, hS47_per (193 * s2RndQ), hS47_193_eq] at hSym
    linarith
  have hYLim_lt : s2RndYLim r_tube < 2046 / 65536 := by
    unfold s2RndYLim
    rw [hEps_eq] at hS47_193_lo
    linarith

  let rotQ64 : List (ℤ × ℤ × ℤ) := b8AfterSlideQ64.drop 35 ++ b8AfterSlideQ64.take 35
  have hRot_eq : slide2AfterRotVerts = rotQ64.map q64ToR3 := by
    unfold slide2AfterRotVerts b8AfterSlideVerts
    rw [← List.map_drop, ← List.map_take, ← List.map_append]
  have hSub_len : slide2SubdivQ64.length = 31 := by decide
  have hRot_len : rotQ64.length = 47 := by decide

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hRefl_invol : ∀ p : R3, s2RndReflectY (s2RndReflectY p) = p := by
    intro p
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [s2RndReflectY, BraidClosure.mkR3]
  have hRefl_lin2 : ∀ (a b : ℝ) (p q : R3),
      s2RndReflectY (a • p + b • q) = a • s2RndReflectY p + b • s2RndReflectY q := by
    intro a b p q
    apply PiLp.ext
    intro i
    fin_cases i <;> (simp [s2RndReflectY, BraidClosure.mkR3]; try ring)
  have hRefl_lin3 : ∀ (a b c : ℝ) (p q r : R3),
      s2RndReflectY (a • p + b • q + c • r) =
        a • s2RndReflectY p + b • s2RndReflectY q + c • s2RndReflectY r := by
    intro a b c p q r
    apply PiLp.ext
    intro i
    fin_cases i <;> (simp [s2RndReflectY, BraidClosure.mkR3]; try ring)

  let zIdx : ℕ → ℤ → ℕ := fun n m => (m % (n : ℤ)).toNat
  let vQ64 : List (ℤ × ℤ × ℤ) → ℕ → ℤ → R3 := fun Q n m =>
    q64ToR3 (Q.getD (zIdx n m) (0, 0, 0))
  let reflZ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun q => (q.1, -q.2.1, q.2.2)

  have hRefl_q64 : ∀ q : ℤ × ℤ × ℤ, q64ToR3 (reflZ q) = s2RndReflectY (q64ToR3 q) := by
    intro q
    apply PiLp.ext
    intro i
    fin_cases i <;> (simp [q64ToR3, reflZ, s2RndReflectY, BraidClosure.mkR3]; try ring)

  have hzIdx_lt : ∀ (n : ℕ), 0 < n → ∀ k : ℤ, zIdx n k < n := by
    intro n hn k
    dsimp [zIdx]
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hnonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hnZ)
    have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hnZ
    omega

  have hzIdx_curr : ∀ (n : ℕ), 0 < n → ∀ k : ℤ, (zIdx n k) % n = zIdx n k :=
    fun n hn k => Nat.mod_eq_of_lt (hzIdx_lt n hn k)

  have hzIdx_next : ∀ (n : ℕ), 0 < n → ∀ k : ℤ, (zIdx n k + 1) % n = zIdx n (k + 1) := by
    intro n hn k
    dsimp [zIdx]
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hnonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hnZ)
    let idx : ℕ := (k % (n : ℤ)).toNat
    have hidx_cast : (idx : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hnonneg
    have hdiv : k % (n : ℤ) + (n : ℤ) * (k / (n : ℤ)) = k := Int.emod_add_mul_ediv k (n : ℤ)
    have hk1 : k + 1 = ((idx + 1 : ℕ) : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
      push_cast
      linarith
    have hmod : (k + 1) % (n : ℤ) = (((idx + 1) % n : ℕ) : ℤ) := by
      rw [hk1, Int.add_mul_emod_self_left, ← Int.natCast_emod]
    change (idx + 1) % n = ((k + 1) % (n : ℤ)).toNat
    rw [hmod, Int.toNat_natCast]

  have hzIdx_prev : ∀ (n : ℕ), 0 < n → ∀ k : ℤ, (zIdx n k + n - 1) % n = zIdx n (k - 1) := by
    intro n hn k
    have hlt : zIdx n k < n := hzIdx_lt n hn k
    dsimp [zIdx] at hlt ⊢
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hnonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hnZ)
    let idx : ℕ := (k % (n : ℤ)).toNat
    have hidx_lt : idx < n := hlt
    have hidx_cast : (idx : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hnonneg
    have hdiv : k % (n : ℤ) + (n : ℤ) * (k / (n : ℤ)) = k := Int.emod_add_mul_ediv k (n : ℤ)
    have hk1 : k - 1 = ((idx + n - 1 : ℕ) : ℤ) + (n : ℤ) * (k / (n : ℤ) - 1) := by
      have hge1 : 1 ≤ idx + n := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
      linarith
    have hmod : (k - 1) % (n : ℤ) = (((idx + n - 1) % n : ℕ) : ℤ) := by
      rw [hk1, Int.add_mul_emod_self_left, ← Int.natCast_emod]
    change (idx + n - 1) % n = ((k - 1) % (n : ℤ)).toNat
    rw [hmod, Int.toNat_natCast]

  have hSCR_bary : ∀ (Q : List (ℤ × ℤ × ℤ)) (n : ℕ), Q.length = n → 0 < n →
      ∀ (t s : ℝ), (n : ℝ) * t / (2 * Real.pi) = s →
        smoothCornerRound (Q.map q64ToR3) (1 / 1024 : ℝ) t =
          (1 - smoothAbs s2RndEps (s - (Int.floor (s + 1 / 2) : ℝ))) •
            vQ64 Q n (Int.floor (s + 1 / 2)) +
          ((smoothAbs s2RndEps (s - (Int.floor (s + 1 / 2) : ℝ)) -
              (s - (Int.floor (s + 1 / 2) : ℝ))) / 2) •
            vQ64 Q n (Int.floor (s + 1 / 2) - 1) +
          ((smoothAbs s2RndEps (s - (Int.floor (s + 1 / 2) : ℝ)) +
              (s - (Int.floor (s + 1 / 2) : ℝ))) / 2) •
            vQ64 Q n (Int.floor (s + 1 / 2) + 1) := by
    intro Q n hlen hn t s hs
    have hmap_ne : (Q.map q64ToR3).length ≠ 0 := by rw [List.length_map, hlen]; omega
    have hget : ∀ (m : ℕ) (hm : m < (Q.map q64ToR3).length),
        (Q.map q64ToR3)[m]'hm = q64ToR3 (Q.getD m (0, 0, 0)) := by
      intro m hm
      have hmQ : m < Q.length := by simpa using hm
      rw [List.getElem_map, ← List.getD_eq_getElem Q (0, 0, 0) hmQ]
    unfold smoothCornerRound
    rw [dif_neg hmap_ne]
    simp only [List.length_map, hlen, hs, hget]
    let k : ℤ := Int.floor (s + 1 / 2)
    let u : ℝ := s - (k : ℝ)
    change q64ToR3 (Q.getD ((zIdx n k) % n) (0, 0, 0)) +
        (u / 2) • ((q64ToR3 (Q.getD ((zIdx n k) % n) (0, 0, 0)) -
            q64ToR3 (Q.getD ((zIdx n k + n - 1) % n) (0, 0, 0))) +
          (q64ToR3 (Q.getD ((zIdx n k + 1) % n) (0, 0, 0)) -
            q64ToR3 (Q.getD ((zIdx n k) % n) (0, 0, 0)))) +
        (smoothAbs (1 / 1024 : ℝ) u / 2) •
          ((q64ToR3 (Q.getD ((zIdx n k + 1) % n) (0, 0, 0)) -
            q64ToR3 (Q.getD ((zIdx n k) % n) (0, 0, 0))) -
          (q64ToR3 (Q.getD ((zIdx n k) % n) (0, 0, 0)) -
            q64ToR3 (Q.getD ((zIdx n k + n - 1) % n) (0, 0, 0)))) =
      (1 - smoothAbs s2RndEps u) • vQ64 Q n k +
        ((smoothAbs s2RndEps u - u) / 2) • vQ64 Q n (k - 1) +
        ((smoothAbs s2RndEps u + u) / 2) • vQ64 Q n (k + 1)
    rw [hzIdx_curr n hn k, hzIdx_next n hn k, hzIdx_prev n hn k, ← hEps_eq]
    change vQ64 Q n k +
        (u / 2) • ((vQ64 Q n k - vQ64 Q n (k - 1)) + (vQ64 Q n (k + 1) - vQ64 Q n k)) +
        (smoothAbs s2RndEps u / 2) •
          ((vQ64 Q n (k + 1) - vQ64 Q n k) - (vQ64 Q n k - vQ64 Q n (k - 1))) = _
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hSCR_right : ∀ (Q : List (ℤ × ℤ × ℤ)) (n : ℕ), Q.length = n → 0 < n →
      ∀ (t s : ℝ), (n : ℝ) * t / (2 * Real.pi) = s →
        s2RndEps ≤ s - (Int.floor (s + 1 / 2) : ℝ) →
        smoothCornerRound (Q.map q64ToR3) (1 / 1024 : ℝ) t =
          (1 - (s - (Int.floor (s + 1 / 2) : ℝ))) • vQ64 Q n (Int.floor (s + 1 / 2)) +
          (s - (Int.floor (s + 1 / 2) : ℝ)) • vQ64 Q n (Int.floor (s + 1 / 2) + 1) := by
    intro Q n hlen hn t s hs hu
    rw [hSCR_bary Q n hlen hn t s hs, hAbs_ge _ hu]
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hSCR_left : ∀ (Q : List (ℤ × ℤ × ℤ)) (n : ℕ), Q.length = n → 0 < n →
      ∀ (t s : ℝ), (n : ℝ) * t / (2 * Real.pi) = s →
        s - (Int.floor (s + 1 / 2) : ℝ) ≤ -s2RndEps →
        smoothCornerRound (Q.map q64ToR3) (1 / 1024 : ℝ) t =
          (1 + (s - (Int.floor (s + 1 / 2) : ℝ))) • vQ64 Q n (Int.floor (s + 1 / 2)) +
          (-(s - (Int.floor (s + 1 / 2) : ℝ))) • vQ64 Q n (Int.floor (s + 1 / 2) - 1) := by
    intro Q n hlen hn t s hs hu
    rw [hSCR_bary Q n hlen hn t s hs, hAbs_neg _ hu]
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hSCR_reflectY : ∀ (Q : List (ℤ × ℤ × ℤ)) (n : ℕ) (M a b : ℤ),
      Q.length = n → 0 < n →
      (∀ j : ℤ, a ≤ j → j ≤ b →
        Q.getD (zIdx n (M - j)) (0, 0, 0) = reflZ (Q.getD (zIdx n j) (0, 0, 0))) →
      ∀ (t t' s : ℝ),
        (n : ℝ) * t / (2 * Real.pi) = s →
        (n : ℝ) * t' / (2 * Real.pi) = (M : ℝ) - s →
        (a : ℝ) + s2RndEps ≤ s →
        s ≤ (b : ℝ) - s2RndEps →
        smoothCornerRound (Q.map q64ToR3) (1 / 1024 : ℝ) t' =
          s2RndReflectY (smoothCornerRound (Q.map q64ToR3) (1 / 1024 : ℝ) t) := by
    intro Q n M a b hlen hn hSymQ t t' s hs hs' hsa hsb
    have hvSym : ∀ j : ℤ, a ≤ j → j ≤ b → vQ64 Q n (M - j) = s2RndReflectY (vQ64 Q n j) := by
      intro j hja hjb
      dsimp [vQ64]
      rw [hSymQ j hja hjb, hRefl_q64]
    have hab : a + 1 ≤ b := by
      have hlt : (a : ℝ) < (b : ℝ) := by linarith [hEps_pos]
      have hablt : a < b := Int.cast_lt.mp hlt
      omega
    let k : ℤ := Int.floor (s + 1 / 2)
    have hk_le : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hk_lt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have ha_le_k : a ≤ k := by
      have h1 : (a : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith [hEps_pos]
      have h2 : a < k + 1 := Int.cast_lt.mp h1
      omega
    have hk_le_b : k ≤ b := by
      have h1 : (k : ℝ) < ((b + 1 : ℤ) : ℝ) := by push_cast; linarith [hEps_pos]
      have h2 : k < b + 1 := Int.cast_lt.mp h1
      omega
    rcases le_iff_eq_or_lt.mp hk_le with hk_eq | hk_strict
    · have ha1_le_k : a + 1 ≤ k := by
        by_contra hnot
        have hka : k = a := by omega
        have hkeq : (k : ℝ) = (a : ℝ) := by exact_mod_cast hka
        linarith [hEps_pos]
      have hu_le : s - (k : ℝ) ≤ -s2RndEps := by
        rw [hEps_eq]
        linarith
      have hfl' : Int.floor (((M : ℝ) - s) + 1 / 2) = M - k + 1 := by
        have harg : ((M : ℝ) - s) + 1 / 2 = ((M - k + 1 : ℤ) : ℝ) := by
          push_cast
          linarith
        rw [harg, Int.floor_intCast]
      have hu'_le : ((M : ℝ) - s) - (Int.floor (((M : ℝ) - s) + 1 / 2) : ℝ) ≤ -s2RndEps := by
        rw [hfl', hEps_eq]
        push_cast
        linarith
      rw [hSCR_left Q n hlen hn t' ((M : ℝ) - s) hs' hu'_le,
          hSCR_left Q n hlen hn t s hs hu_le,
          hfl', hRefl_lin2]
      have hc1 : 1 + (((M : ℝ) - s) - ((M - k + 1 : ℤ) : ℝ)) = (1 / 2 : ℝ) := by
        push_cast; linarith
      have hc2 : -(((M : ℝ) - s) - ((M - k + 1 : ℤ) : ℝ)) = (1 / 2 : ℝ) := by
        push_cast; linarith
      have hc3 : 1 + (s - (k : ℝ)) = (1 / 2 : ℝ) := by linarith
      have hc4 : -(s - (k : ℝ)) = (1 / 2 : ℝ) := by linarith
      rw [hc1, hc2]
      have hIdx1 : M - k + 1 = M - (k - 1) := by omega
      have hIdx2 : M - k + 1 - 1 = M - k := by omega
      rw [hIdx2, hIdx1, hvSym (k - 1) (by omega) (by omega), hvSym k ha_le_k hk_le_b]
      change (1 / 2 : ℝ) • s2RndReflectY (vQ64 Q n (k - 1)) +
          (1 / 2 : ℝ) • s2RndReflectY (vQ64 Q n k) =
        (1 + (s - (k : ℝ))) • s2RndReflectY (vQ64 Q n k) +
          (-(s - (k : ℝ))) • s2RndReflectY (vQ64 Q n (k - 1))
      rw [hc3, hc4, add_comm]
    · have hfl' : Int.floor (((M : ℝ) - s) + 1 / 2) = M - k := by
        rw [Int.floor_eq_iff]
        constructor <;> (push_cast; linarith)
      by_cases hka : k = a
      · have hkeq : (k : ℝ) = (a : ℝ) := by exact_mod_cast hka
        have hu_ge : s2RndEps ≤ s - (k : ℝ) := by linarith
        have hu'_le : ((M : ℝ) - s) - (Int.floor (((M : ℝ) - s) + 1 / 2) : ℝ) ≤ -s2RndEps := by
          rw [hfl']
          push_cast
          linarith
        rw [hSCR_left Q n hlen hn t' ((M : ℝ) - s) hs' hu'_le,
            hSCR_right Q n hlen hn t s hs hu_ge,
            hfl', hRefl_lin2]
        have hIdx : M - k - 1 = M - (k + 1) := by omega
        rw [hIdx, hvSym k ha_le_k hk_le_b, hvSym (k + 1) (by omega) (by omega)]
        have hc1 : 1 + (((M : ℝ) - s) - ((M - k : ℤ) : ℝ)) = 1 - (s - (k : ℝ)) := by
          push_cast; ring
        have hc2 : -(((M : ℝ) - s) - ((M - k : ℤ) : ℝ)) = s - (k : ℝ) := by
          push_cast; ring
        rw [hc1, hc2]
      · by_cases hkb : k = b
        · have hkeq : (k : ℝ) = (b : ℝ) := by exact_mod_cast hkb
          have hu_le : s - (k : ℝ) ≤ -s2RndEps := by linarith
          have hu'_ge : s2RndEps ≤ ((M : ℝ) - s) - (Int.floor (((M : ℝ) - s) + 1 / 2) : ℝ) := by
            rw [hfl']
            push_cast
            linarith
          rw [hSCR_right Q n hlen hn t' ((M : ℝ) - s) hs' hu'_ge,
              hSCR_left Q n hlen hn t s hs hu_le,
              hfl', hRefl_lin2]
          have hIdx : M - k + 1 = M - (k - 1) := by omega
          rw [hIdx, hvSym k ha_le_k hk_le_b, hvSym (k - 1) (by omega) (by omega)]
          have hc1 : 1 - (((M : ℝ) - s) - ((M - k : ℤ) : ℝ)) = 1 + (s - (k : ℝ)) := by
            push_cast; ring
          have hc2 : ((M : ℝ) - s) - ((M - k : ℤ) : ℝ) = -(s - (k : ℝ)) := by
            push_cast; ring
          rw [hc1, hc2]
        · rw [hSCR_bary Q n hlen hn t' ((M : ℝ) - s) hs',
              hSCR_bary Q n hlen hn t s hs,
              hfl', hRefl_lin3]
          have hIdx1 : M - k - 1 = M - (k + 1) := by omega
          have hIdx2 : M - k + 1 = M - (k - 1) := by omega
          rw [hIdx1, hIdx2,
              hvSym k ha_le_k hk_le_b,
              hvSym (k - 1) (by omega) (by omega),
              hvSym (k + 1) (by omega) (by omega)]
          have hu_neg : ((M : ℝ) - s) - ((M - k : ℤ) : ℝ) = -(s - (k : ℝ)) := by
            push_cast; ring
          rw [hu_neg, hAbs_even]
          apply PiLp.ext
          intro i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring

  refine ⟨?_, ?_, ?_⟩
  · have hShBool : (List.range 30).all (fun m =>
        decide (slide2SubdivQ64.getD (zIdx 31 ((m : ℤ) + 1)) (0, 0, 0) =
          rotQ64.getD (zIdx 47 (m : ℤ)) (0, 0, 0))) = true := by decide
    have hShVerts : ∀ j : ℤ, 0 ≤ j → j ≤ 29 →
        vQ64 slide2SubdivQ64 31 (j + 1) = vQ64 rotQ64 47 j := by
      intro j hj0 hj29
      let m : ℕ := j.toNat
      have hm_cast : (m : ℤ) = j := Int.toNat_of_nonneg hj0
      have hm_lt : m < 30 := by omega
      have hdec := (List.all_eq_true.mp hShBool) m (List.mem_range.mpr hm_lt)
      have heq := of_decide_eq_true hdec
      rw [hm_cast] at heq
      dsimp [vQ64]
      rw [heq]
    intro θ hθ
    have hfl0 : Int.floor (θ / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [Int.cast_zero, le_div_iff₀ h2pi]
        linarith [hθ.1, hq_pos]
      · rw [Int.cast_zero, zero_add, div_lt_iff₀ h2pi]
        linarith [hθ.2, hq_pos, hq_1024]
    have hθ_le_pi2 : θ ≤ Real.pi / 2 := by linarith [hθ.2, hq_pos, hq_256]
    rw [hK_std, hB_rot, hRot_eq]
    unfold slide2StdCurve
    dsimp only
    rw [hfl0, Int.cast_zero, mul_zero, sub_zero, if_pos hθ_le_pi2]
    let s47 : ℝ := s2RndS47 r_tube θ
    have hs47_eq : s47 = s2RndS47At r_tube θ :=
      hS47_sh θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
    have hs47_lo : s2RndEps < s47 := lt_trans hS47_62_gt (hS47_mono hθ.1)
    have hs47_hi : s47 < 29 - s2RndEps := lt_trans (hS47_mono hθ.2) hS47_194_lt
    have hs_rot : (47 : ℝ) * s2RndAlpha r_tube θ / (2 * Real.pi) = s47 := by
      unfold s2RndAlpha
      dsimp [s47]
      field_simp [ne_of_gt hpi]
    have hs_sub : (31 : ℝ) * slide2SigmaAux δ₁ θ / (2 * Real.pi) = s47 + 1 := by
      rw [hs47_eq]
      unfold s2RndS47At
      change (31 : ℝ) * slide2SigmaAux δ₁ θ / (2 * Real.pi) =
        (31 / (2 * Real.pi)) * slide2SigmaAux δ₁ θ - 1 + 1
      ring
    let k : ℤ := Int.floor (s47 + 1 / 2)
    have hk_le : (k : ℝ) ≤ s47 + 1 / 2 := Int.floor_le (s47 + 1 / 2)
    have hk_lt : s47 + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s47 + 1 / 2)
    have hk0 : 0 ≤ k := by
      have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hEps_pos]
      have h2 : (-1 : ℤ) < k := by exact_mod_cast h1
      omega
    have hk29 : k ≤ 29 := by
      have h1 : (k : ℝ) < (30 : ℝ) := by linarith [hEps_pos]
      have h2 : k < 30 := by exact_mod_cast h1
      omega
    have hfl_sub : Int.floor ((s47 + 1) + 1 / 2) = k + 1 := by
      have harg : (s47 + 1) + 1 / 2 = (s47 + 1 / 2) + 1 := by ring
      rw [harg, Int.floor_add_one]
    have hu_sub : (s47 + 1) - (Int.floor ((s47 + 1) + 1 / 2) : ℝ) = s47 - (k : ℝ) := by
      rw [hfl_sub]
      push_cast
      ring
    unfold slide2SubdivVerts
    by_cases hk_eq0 : k = 0
    · have hk_r : (k : ℝ) = 0 := by exact_mod_cast hk_eq0
      have hu_ge : s2RndEps ≤ s47 - (k : ℝ) := by linarith
      have hu_ge_sub : s2RndEps ≤ (s47 + 1) - (Int.floor ((s47 + 1) + 1 / 2) : ℝ) := by
        rw [hu_sub]; exact hu_ge
      rw [hSCR_right slide2SubdivQ64 31 hSub_len (by decide) _ (s47 + 1) hs_sub hu_ge_sub,
          hSCR_right rotQ64 47 hRot_len (by decide) _ s47 hs_rot hu_ge,
          hu_sub, hfl_sub, hShVerts k hk0 hk29, hShVerts (k + 1) (by omega) (by omega)]
    · by_cases hk_eq29 : k = 29
      · have hk_r : (k : ℝ) = 29 := by exact_mod_cast hk_eq29
        have hu_le : s47 - (k : ℝ) ≤ -s2RndEps := by linarith
        have hu_le_sub : (s47 + 1) - (Int.floor ((s47 + 1) + 1 / 2) : ℝ) ≤ -s2RndEps := by
          rw [hu_sub]; exact hu_le
        have hprev_idx : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hSCR_left slide2SubdivQ64 31 hSub_len (by decide) _ (s47 + 1) hs_sub hu_le_sub,
            hSCR_left rotQ64 47 hRot_len (by decide) _ s47 hs_rot hu_le,
            hu_sub, hfl_sub, hprev_idx, hShVerts k hk0 hk29, hShVerts (k - 1) (by omega) (by omega)]
      · have hprev_idx : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hSCR_bary slide2SubdivQ64 31 hSub_len (by decide) _ (s47 + 1) hs_sub,
            hSCR_bary rotQ64 47 hRot_len (by decide) _ s47 hs_rot,
            hu_sub, hfl_sub, hprev_idx,
            hShVerts k hk0 hk29,
            hShVerts (k - 1) (by omega) (by omega),
            hShVerts (k + 1) (by omega) (by omega)]

  · let q65536ToR3 : ℤ × ℤ × ℤ → R3 := fun q =>
      BraidClosure.mkR3 ((q.1 : ℝ) / 65536) ((q.2.1 : ℝ) / 65536) ((q.2.2 : ℝ) / 65536)
    let scale1024 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun q =>
      (1024 * q.1, 1024 * q.2.1, 1024 * q.2.2)
    let mix1023 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun a b =>
      (1023 * a.1 + b.1, 1023 * a.2.1 + b.2.1, 1023 * a.2.2 + b.2.2)
    let excl3Z : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool := fun A B C =>
      (decide (8193 ≤ A.2.2) && decide (8193 ≤ B.2.2) && decide (8193 ≤ C.2.2)) ||
      (decide (A.2.2 ≤ -1025) && decide (B.2.2 ≤ -1025) && decide (C.2.2 ≤ -1025)) ||
      (decide (A.1 ≤ -56321) && decide (B.1 ≤ -56321) && decide (C.1 ≤ -56321)) ||
      (decide (A.1 * A.1 + A.2.1 * A.2.1 ≤ 44544 * 44544 - 1) &&
       decide (B.1 * B.1 + B.2.1 * B.2.1 ≤ 44544 * 44544 - 1) &&
       decide (C.1 * C.1 + C.2.1 * C.2.1 ≤ 44544 * 44544 - 1)) ||
      (decide (8192 ≤ A.2.2 ∧ A.1 ≤ 44031) &&
       decide (8192 ≤ B.2.2 ∧ B.1 ≤ 44031) &&
       decide (8192 ≤ C.2.2 ∧ C.1 ≤ 44031)) ||
      (decide (8192 ≤ A.2.2 ∧ 2046 ≤ A.2.1) &&
       decide (8192 ≤ B.2.2 ∧ 2046 ≤ B.2.1) &&
       decide (8192 ≤ C.2.2 ∧ 2046 ≤ C.2.1)) ||
      (decide (8192 ≤ A.2.2 ∧ A.2.1 ≤ -2046) &&
       decide (8192 ≤ B.2.2 ∧ B.2.1 ≤ -2046) &&
       decide (8192 ≤ C.2.2 ∧ C.2.1 ≤ -2046))

    have hConvLo : ∀ (α β γ a b c m : ℝ),
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        m ≤ a → m ≤ b → m ≤ c → m ≤ α * a + β * b + γ * c := by
      intro α β γ a b c m hα hβ hγ hsum ha hb hc
      have h1 := mul_le_mul_of_nonneg_left ha hα
      have h2 := mul_le_mul_of_nonneg_left hb hβ
      have h3 := mul_le_mul_of_nonneg_left hc hγ
      have hm : α * m + β * m + γ * m = m := by rw [← add_mul, ← add_mul, hsum, one_mul]
      linarith

    have hConvHi : ∀ (α β γ a b c m : ℝ),
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        a ≤ m → b ≤ m → c ≤ m → α * a + β * b + γ * c ≤ m := by
      intro α β γ a b c m hα hβ hγ hsum ha hb hc
      have h1 := mul_le_mul_of_nonneg_left ha hα
      have h2 := mul_le_mul_of_nonneg_left hb hβ
      have h3 := mul_le_mul_of_nonneg_left hc hγ
      have hm : α * m + β * m + γ * m = m := by rw [← add_mul, ← add_mul, hsum, one_mul]
      linarith

    have hSqNeg : ∀ x : ℝ, x ≤ -56321 → (56321 : ℝ) ^ 2 ≤ x ^ 2 := by
      intro x hx
      have hdiff : x ^ 2 - 56321 ^ 2 = (-x - 56321) * (-x + 56321) := by ring
      have hpos : 0 ≤ (-x - 56321) * (-x + 56321) :=
        mul_nonneg (by linarith) (by linarith)
      linarith

    have hExcl3_sound : ∀ (A B C : ℤ × ℤ × ℤ) (α β γ : ℝ) (p : R3),
        excl3Z A B C = true →
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        p = α • q65536ToR3 A + β • q65536ToR3 B + γ • q65536ToR3 C →
        p ∉ s2RndActEnv r_tube := by
      intro A B C α β γ p hExcl hα hβ hγ hsum hp hmem
      rcases hmem with ⟨⟨hSh_lo, hSh_hi, hSh_zlo, _⟩, hEnv⟩
      have hp0 : 65536 * p 0 = α * (A.1 : ℝ) + β * (B.1 : ℝ) + γ * (C.1 : ℝ) := by
        rw [hp]
        simp only [q65536ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
        ring
      have hp1 : 65536 * p 1 = α * (A.2.1 : ℝ) + β * (B.2.1 : ℝ) + γ * (C.2.1 : ℝ) := by
        rw [hp]
        simp only [q65536ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
        ring
      have hp2 : 65536 * p 2 = α * (A.2.2 : ℝ) + β * (B.2.2 : ℝ) + γ * (C.2.2 : ℝ) := by
        rw [hp]
        simp only [q65536ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
        ring
      dsimp [excl3Z] at hExcl
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hExcl
      rcases hExcl with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
      · rcases h1 with ⟨⟨hA, hB⟩, hC⟩
        have hAr : (8193 : ℝ) ≤ (A.2.2 : ℝ) := by exact_mod_cast hA
        have hBr : (8193 : ℝ) ≤ (B.2.2 : ℝ) := by exact_mod_cast hB
        have hCr : (8193 : ℝ) ≤ (C.2.2 : ℝ) := by exact_mod_cast hC
        have hz_gt : 8193 ≤ 65536 * p 2 := by
          rw [hp2]
          exact hConvLo α β γ _ _ _ 8193 hα hβ hγ hsum hAr hBr hCr
        rcases hEnv with ⟨_, hz_lt⟩ | ⟨hz_eq, _, _⟩ <;> linarith
      · rcases h2 with ⟨⟨hA, hB⟩, hC⟩
        have hAr : (A.2.2 : ℝ) ≤ -1025 := by exact_mod_cast hA
        have hBr : (B.2.2 : ℝ) ≤ -1025 := by exact_mod_cast hB
        have hCr : (C.2.2 : ℝ) ≤ -1025 := by exact_mod_cast hC
        have hz_lt : 65536 * p 2 ≤ -1025 := by
          rw [hp2]
          exact hConvHi α β γ _ _ _ (-1025) hα hβ hγ hsum hAr hBr hCr
        linarith
      · rcases h3 with ⟨⟨hA, hB⟩, hC⟩
        have hAr : (A.1 : ℝ) ≤ -56321 := by exact_mod_cast hA
        have hBr : (B.1 : ℝ) ≤ -56321 := by exact_mod_cast hB
        have hCr : (C.1 : ℝ) ≤ -56321 := by exact_mod_cast hC
        have hx_le : 65536 * p 0 ≤ -56321 := by
          rw [hp0]
          exact hConvHi α β γ _ _ _ (-56321) hα hβ hγ hsum hAr hBr hCr
        have hx_sq : (56321 : ℝ) ^ 2 ≤ (65536 * p 0) ^ 2 := hSqNeg _ hx_le
        have hy_sq : (0 : ℝ) ≤ (65536 * p 1) ^ 2 := sq_nonneg _
        have hsh_scaled : (65536 * p 0) ^ 2 + (65536 * p 1) ^ 2 ≤ (56320 : ℝ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hSh_hi (by norm_num : (0 : ℝ) ≤ 65536 ^ 2)
          have hlhs : (65536 : ℝ) ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) =
              (65536 * p 0) ^ 2 + (65536 * p 1) ^ 2 := by ring
          have hrhs : (65536 : ℝ) ^ 2 * (55 / 64 : ℝ) ^ 2 = (56320 : ℝ) ^ 2 := by norm_num
          rw [hlhs, hrhs] at hmul
          exact hmul
        linarith
      · rcases h4 with ⟨⟨hA, hB⟩, hC⟩
        have hAr : (A.1 : ℝ) ^ 2 + (A.2.1 : ℝ) ^ 2 ≤ 44544 ^ 2 - 1 := by
          have h0 : (A.1 * A.1 + A.2.1 * A.2.1 : ℤ) ≤ 44544 * 44544 - 1 := hA
          have h1 : ((A.1 * A.1 + A.2.1 * A.2.1 : ℤ) : ℝ) ≤ ((44544 * 44544 - 1 : ℤ) : ℝ) := by
            exact_mod_cast h0
          push_cast at h1
          linarith [show (A.1 : ℝ) ^ 2 + (A.2.1 : ℝ) ^ 2 = (A.1 : ℝ) * A.1 + (A.2.1 : ℝ) * A.2.1 by ring,
                    show (44544 : ℝ) ^ 2 - 1 = 44544 * 44544 - 1 by norm_num]
        have hBr : (B.1 : ℝ) ^ 2 + (B.2.1 : ℝ) ^ 2 ≤ 44544 ^ 2 - 1 := by
          have h1 : ((B.1 * B.1 + B.2.1 * B.2.1 : ℤ) : ℝ) ≤ ((44544 * 44544 - 1 : ℤ) : ℝ) := by
            exact_mod_cast hB
          push_cast at h1
          linarith [show (B.1 : ℝ) ^ 2 + (B.2.1 : ℝ) ^ 2 = (B.1 : ℝ) * B.1 + (B.2.1 : ℝ) * B.2.1 by ring,
                    show (44544 : ℝ) ^ 2 - 1 = 44544 * 44544 - 1 by norm_num]
        have hCr : (C.1 : ℝ) ^ 2 + (C.2.1 : ℝ) ^ 2 ≤ 44544 ^ 2 - 1 := by
          have h1 : ((C.1 * C.1 + C.2.1 * C.2.1 : ℤ) : ℝ) ≤ ((44544 * 44544 - 1 : ℤ) : ℝ) := by
            exact_mod_cast hC
          push_cast at h1
          linarith [show (C.1 : ℝ) ^ 2 + (C.2.1 : ℝ) ^ 2 = (C.1 : ℝ) * C.1 + (C.2.1 : ℝ) * C.2.1 by ring,
                    show (44544 : ℝ) ^ 2 - 1 = 44544 * 44544 - 1 by norm_num]
        have hId : (65536 * p 0) ^ 2 + (65536 * p 1) ^ 2 =
            (α + β + γ) * (α * ((A.1 : ℝ) ^ 2 + (A.2.1 : ℝ) ^ 2) +
              β * ((B.1 : ℝ) ^ 2 + (B.2.1 : ℝ) ^ 2) +
              γ * ((C.1 : ℝ) ^ 2 + (C.2.1 : ℝ) ^ 2)) -
            α * β * (((A.1 : ℝ) - (B.1 : ℝ)) ^ 2 + ((A.2.1 : ℝ) - (B.2.1 : ℝ)) ^ 2) -
            β * γ * (((B.1 : ℝ) - (C.1 : ℝ)) ^ 2 + ((B.2.1 : ℝ) - (C.2.1 : ℝ)) ^ 2) -
            γ * α * (((C.1 : ℝ) - (A.1 : ℝ)) ^ 2 + ((C.2.1 : ℝ) - (A.2.1 : ℝ)) ^ 2) := by
          rw [hp0, hp1]
          ring
        have hd1 : 0 ≤ α * β * (((A.1 : ℝ) - (B.1 : ℝ)) ^ 2 + ((A.2.1 : ℝ) - (B.2.1 : ℝ)) ^ 2) :=
          by positivity
        have hd2 : 0 ≤ β * γ * (((B.1 : ℝ) - (C.1 : ℝ)) ^ 2 + ((B.2.1 : ℝ) - (C.2.1 : ℝ)) ^ 2) :=
          by positivity
        have hd3 : 0 ≤ γ * α * (((C.1 : ℝ) - (A.1 : ℝ)) ^ 2 + ((C.2.1 : ℝ) - (A.2.1 : ℝ)) ^ 2) :=
          by positivity
        rw [hsum, one_mul] at hId
        have hlin_up := hConvHi α β γ _ _ _ ((44544 : ℝ) ^ 2 - 1) hα hβ hγ hsum hAr hBr hCr
        have hup : (65536 * p 0) ^ 2 + (65536 * p 1) ^ 2 ≤ 44544 ^ 2 - 1 := by
          linarith [hId, hd1, hd2, hd3, hlin_up]
        have hlo : (44544 : ℝ) ^ 2 ≤ (65536 * p 0) ^ 2 + (65536 * p 1) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hSh_lo (by norm_num : (0 : ℝ) ≤ 65536 ^ 2)
          have hlhs : (65536 : ℝ) ^ 2 * (87 / 128 : ℝ) ^ 2 = (44544 : ℝ) ^ 2 := by norm_num
          have hrhs : (65536 : ℝ) ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) =
              (65536 * p 0) ^ 2 + (65536 * p 1) ^ 2 := by ring
          rw [hlhs, hrhs] at hmul
          exact hmul
        linarith
      · rcases h5 with ⟨⟨⟨hAz, hAx⟩, ⟨hBz, hBx⟩⟩, ⟨hCz, hCx⟩⟩
        have hAzr : (8192 : ℝ) ≤ (A.2.2 : ℝ) := by exact_mod_cast hAz
        have hBzr : (8192 : ℝ) ≤ (B.2.2 : ℝ) := by exact_mod_cast hBz
        have hCzr : (8192 : ℝ) ≤ (C.2.2 : ℝ) := by exact_mod_cast hCz
        have hAxr : (A.1 : ℝ) ≤ 44031 := by exact_mod_cast hAx
        have hBxr : (B.1 : ℝ) ≤ 44031 := by exact_mod_cast hBx
        have hCxr : (C.1 : ℝ) ≤ 44031 := by exact_mod_cast hCx
        have hz_ge : 8192 ≤ 65536 * p 2 := by
          rw [hp2]; exact hConvLo α β γ _ _ _ 8192 hα hβ hγ hsum hAzr hBzr hCzr
        have hx_le : 65536 * p 0 ≤ 44031 := by
          rw [hp0]; exact hConvHi α β γ _ _ _ 44031 hα hβ hγ hsum hAxr hBxr hCxr
        rcases hEnv with ⟨_, hz_lt⟩ | ⟨_, hx_ge, _⟩ <;> linarith
      · rcases h6 with ⟨⟨⟨hAz, hAy⟩, ⟨hBz, hBy⟩⟩, ⟨hCz, hCy⟩⟩
        have hAzr : (8192 : ℝ) ≤ (A.2.2 : ℝ) := by exact_mod_cast hAz
        have hBzr : (8192 : ℝ) ≤ (B.2.2 : ℝ) := by exact_mod_cast hBz
        have hCzr : (8192 : ℝ) ≤ (C.2.2 : ℝ) := by exact_mod_cast hCz
        have hAyr : (2046 : ℝ) ≤ (A.2.1 : ℝ) := by exact_mod_cast hAy
        have hByr : (2046 : ℝ) ≤ (B.2.1 : ℝ) := by exact_mod_cast hBy
        have hCyr : (2046 : ℝ) ≤ (C.2.1 : ℝ) := by exact_mod_cast hCy
        have hz_ge : 8192 ≤ 65536 * p 2 := by
          rw [hp2]; exact hConvLo α β γ _ _ _ 8192 hα hβ hγ hsum hAzr hBzr hCzr
        have hy_ge : 2046 ≤ 65536 * p 1 := by
          rw [hp1]; exact hConvLo α β γ _ _ _ 2046 hα hβ hγ hsum hAyr hByr hCyr
        rcases hEnv with ⟨_, hz_lt⟩ | ⟨_, _, hy_abs⟩
        · linarith
        · linarith [le_abs_self (p 1), hYLim_lt]
      · rcases h7 with ⟨⟨⟨hAz, hAy⟩, ⟨hBz, hBy⟩⟩, ⟨hCz, hCy⟩⟩
        have hAzr : (8192 : ℝ) ≤ (A.2.2 : ℝ) := by exact_mod_cast hAz
        have hBzr : (8192 : ℝ) ≤ (B.2.2 : ℝ) := by exact_mod_cast hBz
        have hCzr : (8192 : ℝ) ≤ (C.2.2 : ℝ) := by exact_mod_cast hCz
        have hAyr : (A.2.1 : ℝ) ≤ -2046 := by exact_mod_cast hAy
        have hByr : (B.2.1 : ℝ) ≤ -2046 := by exact_mod_cast hBy
        have hCyr : (C.2.1 : ℝ) ≤ -2046 := by exact_mod_cast hCy
        have hz_ge : 8192 ≤ 65536 * p 2 := by
          rw [hp2]; exact hConvLo α β γ _ _ _ 8192 hα hβ hγ hsum hAzr hBzr hCzr
        have hy_le : 65536 * p 1 ≤ -2046 := by
          rw [hp1]; exact hConvHi α β γ _ _ _ (-2046) hα hβ hγ hsum hAyr hByr hCyr
        rcases hEnv with ⟨_, hz_lt⟩ | ⟨_, _, hy_abs⟩
        · linarith
        · linarith [neg_le_abs (p 1), hYLim_lt]

    have hCornerBool : (List.range 28).all (fun m =>
        let k : ℤ := (m : ℤ) + 1
        let qp := rotQ64.getD (zIdx 47 (k - 1)) (0, 0, 0)
        let qc := rotQ64.getD (zIdx 47 k) (0, 0, 0)
        let qn := rotQ64.getD (zIdx 47 (k + 1)) (0, 0, 0)
        excl3Z (mix1023 qc qp) (scale1024 qc) (mix1023 qc qn)) = true := by decide
    have hSegBool : (List.range 27).all (fun m =>
        let j : ℤ := (m : ℤ) + 1
        let qa := rotQ64.getD (zIdx 47 j) (0, 0, 0)
        let qb := rotQ64.getD (zIdx 47 (j + 1)) (0, 0, 0)
        excl3Z (mix1023 qa qb) (mix1023 qa qb) (mix1023 qb qa)) = true := by decide

    have hRot0 : rotQ64.getD (zIdx 47 0) (0, 0, 0) = (44, -1, 8) := by decide
    have hRot1 : rotQ64.getD (zIdx 47 1) (0, 0, 0) = (44, -2, 8) := by decide
    have hRot28 : rotQ64.getD (zIdx 47 28) (0, 0, 0) = (44, 2, 8) := by decide
    have hRot29 : rotQ64.getD (zIdx 47 29) (0, 0, 0) = (44, 1, 8) := by decide

    intro θ hθ
    rw [hB_rot, hRot_eq]
    let s : ℝ := s2RndS47 r_tube θ
    have hs_rot : (47 : ℝ) * s2RndAlpha r_tube θ / (2 * Real.pi) = s := by
      unfold s2RndAlpha
      dsimp [s]
      field_simp [ne_of_gt hpi]
    have hs_lo63 : 29 - s2RndS47At r_tube (193 * s2RndQ) ≤ s := by
      rw [← hS47_63_eq]
      exact hS47_mono.monotone hθ.1
    have hs_hi193 : s ≤ s2RndS47At r_tube (193 * s2RndQ) := by
      rw [← hS47_193_eq]
      exact hS47_mono.monotone hθ.2
    have hs_gt_eps : s2RndEps < s := by
      have h62_63 : 62 * s2RndQ < θ := by linarith [hθ.1, hq_pos]
      exact lt_trans hS47_62_gt (hS47_mono h62_63)
    have hs_lt_29 : s < 29 - s2RndEps := by
      have h193_194 : θ < 194 * s2RndQ := by linarith [hθ.2, hq_pos]
      exact lt_trans (hS47_mono h193_194) hS47_194_lt

    let k : ℤ := Int.floor (s + 1 / 2)
    have hk_le : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hk_lt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)

    by_cases hs_south : s ≤ 1 - s2RndEps
    · have hk0 : 0 ≤ k := by
        have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hEps_pos]
        have h2 : (-1 : ℤ) < k := by exact_mod_cast h1
        omega
      have hk1 : k ≤ 1 := by
        have h1 : (k : ℝ) < (2 : ℝ) := by linarith [hEps_pos]
        have h2 : k < 2 := by exact_mod_cast h1
        omega
      have hTailEq : smoothCornerRound (rotQ64.map q64ToR3) (1 / 1024 : ℝ) (s2RndAlpha r_tube θ) =
          (1 - s) • vQ64 rotQ64 47 0 + s • vQ64 rotQ64 47 1 := by
        have hko : k = 0 ∨ k = 1 := by omega
        rcases hko with hk_eq | hk_eq
        · have hu_ge : s2RndEps ≤ s - (Int.floor (s + 1 / 2) : ℝ) := by
            change s2RndEps ≤ s - (k : ℝ)
            rw [hk_eq]; simp [le_of_lt hs_gt_eps]
          rw [hSCR_right rotQ64 47 hRot_len (by decide) _ s hs_rot hu_ge]
          change (1 - (s - (k : ℝ))) • vQ64 rotQ64 47 k + (s - (k : ℝ)) • vQ64 rotQ64 47 (k + 1) = _
          rw [hk_eq]
          simp
        · have hu_le : s - (Int.floor (s + 1 / 2) : ℝ) ≤ -s2RndEps := by
            change s - (k : ℝ) ≤ -s2RndEps
            have hkr : (k : ℝ) = 1 := by exact_mod_cast hk_eq
            linarith
          rw [hSCR_left rotQ64 47 hRot_len (by decide) _ s hs_rot hu_le]
          change (1 + (s - (k : ℝ))) • vQ64 rotQ64 47 k + (-(s - (k : ℝ))) • vQ64 rotQ64 47 (k - 1) = _
          rw [hk_eq]
          norm_num
          rw [add_comm]
      rw [hTailEq]
      intro hmem
      let p : R3 := (1 - s) • vQ64 rotQ64 47 0 + s • vQ64 rotQ64 47 1
      change p ∈ s2RndActEnv r_tube at hmem
      have hp2 : p 2 = 1 / 8 := by
        dsimp [p, vQ64]
        rw [hRot0, hRot1]
        simp only [q64ToR3, hMk2]
        ring
      have hp1 : p 1 = -(1 + s) / 64 := by
        dsimp [p, vQ64]
        rw [hRot0, hRot1]
        simp only [q64ToR3, hMk1]
        ring
      rcases hmem.2 with ⟨_, hz_lt⟩ | ⟨_, _, hy_lt⟩
      · linarith
      · have hy_ge : s2RndYLim r_tube ≤ -p 1 := by
          rw [hp1]
          unfold s2RndYLim
          linarith
        linarith [neg_le_abs (p 1)]
    · push_neg at hs_south
      by_cases hs_north : 28 + s2RndEps ≤ s
      · have hk28 : 28 ≤ k := by
          have h1 : (27 : ℝ) < (k : ℝ) := by linarith [hEps_pos]
          have h2 : (27 : ℤ) < k := by exact_mod_cast h1
          omega
        have hk29 : k ≤ 29 := by
          have h1 : (k : ℝ) < (30 : ℝ) := by linarith [hEps_pos]
          have h2 : k < 30 := by exact_mod_cast h1
          omega
        have hTailEq : smoothCornerRound (rotQ64.map q64ToR3) (1 / 1024 : ℝ) (s2RndAlpha r_tube θ) =
            (29 - s) • vQ64 rotQ64 47 28 + (s - 28) • vQ64 rotQ64 47 29 := by
          have hko : k = 28 ∨ k = 29 := by omega
          rcases hko with hk_eq | hk_eq
          · have hu_ge : s2RndEps ≤ s - (Int.floor (s + 1 / 2) : ℝ) := by
              change s2RndEps ≤ s - (k : ℝ)
              have hkr : (k : ℝ) = 28 := by exact_mod_cast hk_eq
              linarith
            rw [hSCR_right rotQ64 47 hRot_len (by decide) _ s hs_rot hu_ge]
            change (1 - (s - (k : ℝ))) • vQ64 rotQ64 47 k + (s - (k : ℝ)) • vQ64 rotQ64 47 (k + 1) = _
            rw [hk_eq]
            norm_num
            have hc : (1 : ℝ) - (s - 28) = 29 - s := by ring
            rw [hc]
          · have hu_le : s - (Int.floor (s + 1 / 2) : ℝ) ≤ -s2RndEps := by
              change s - (k : ℝ) ≤ -s2RndEps
              have hkr : (k : ℝ) = 29 := by exact_mod_cast hk_eq
              linarith
            rw [hSCR_left rotQ64 47 hRot_len (by decide) _ s hs_rot hu_le]
            change (1 + (s - (k : ℝ))) • vQ64 rotQ64 47 k + (-(s - (k : ℝ))) • vQ64 rotQ64 47 (k - 1) = _
            rw [hk_eq]
            norm_num
            have hc1 : (1 : ℝ) + (s - 29) = s - 28 := by ring
            rw [hc1, add_comm]
        rw [hTailEq]
        intro hmem
        let p : R3 := (29 - s) • vQ64 rotQ64 47 28 + (s - 28) • vQ64 rotQ64 47 29
        change p ∈ s2RndActEnv r_tube at hmem
        have hp2 : p 2 = 1 / 8 := by
          dsimp [p, vQ64]
          rw [hRot28, hRot29]
          simp only [q64ToR3, hMk2]
          ring
        have hp1 : p 1 = (30 - s) / 64 := by
          dsimp [p, vQ64]
          rw [hRot28, hRot29]
          simp only [q64ToR3, hMk1]
          ring
        rcases hmem.2 with ⟨_, hz_lt⟩ | ⟨_, _, hy_lt⟩
        · linarith
        · have hy_ge : s2RndYLim r_tube ≤ p 1 := by
            rw [hp1]
            unfold s2RndYLim
            linarith
          linarith [le_abs_self (p 1)]
      · push_neg at hs_north
        have hk1 : 1 ≤ k := by
          have h1 : (0 : ℝ) < (k : ℝ) := by rw [hEps_eq] at hs_south; linarith
          have h2 : (0 : ℤ) < k := by exact_mod_cast h1
          omega
        have hk28 : k ≤ 28 := by
          have h1 : (k : ℝ) < (29 : ℝ) := by rw [hEps_eq] at hs_north; linarith
          have h2 : k < 29 := by exact_mod_cast h1
          omega
        let u : ℝ := s - (k : ℝ)
        let w : ℝ := smoothAbs s2RndEps u
        by_cases hu_abs : |u| ≤ s2RndEps
        · let m : ℕ := (k - 1).toNat
          have hm_cast : (m : ℤ) + 1 = k := by
            have hm0 : 0 ≤ k - 1 := by omega
            have hmc := Int.toNat_of_nonneg hm0
            dsimp [m]; omega
          have hm_lt : m < 28 := by omega
          have hExcl := (List.all_eq_true.mp hCornerBool) m (List.mem_range.mpr hm_lt)
          dsimp only at hExcl
          rw [hm_cast] at hExcl
          have hwu : |u| ≤ w := hAbs_le_self u
          have hw_le : w ≤ s2RndEps := hAbs_le_eps u hu_abs
          rcases abs_le.mp hwu with ⟨h_negw, h_posw⟩
          let α : ℝ := 512 * (w - u)
          let β : ℝ := 1 - 1024 * w
          let γ : ℝ := 512 * (w + u)
          have hα0 : 0 ≤ α := by dsimp [α]; linarith
          have hβ0 : 0 ≤ β := by dsimp [β]; rw [hEps_eq] at hw_le; linarith
          have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
          have hsum : α + β + γ = 1 := by dsimp [α, β, γ]; ring
          let qp := rotQ64.getD (zIdx 47 (k - 1)) (0, 0, 0)
          let qc := rotQ64.getD (zIdx 47 k) (0, 0, 0)
          let qn := rotQ64.getD (zIdx 47 (k + 1)) (0, 0, 0)
          have hp_eq : smoothCornerRound (rotQ64.map q64ToR3) (1 / 1024 : ℝ) (s2RndAlpha r_tube θ) =
              α • q65536ToR3 (mix1023 qc qp) +
              β • q65536ToR3 (scale1024 qc) +
              γ • q65536ToR3 (mix1023 qc qn) := by
            rw [hSCR_bary rotQ64 47 hRot_len (by decide) _ s hs_rot]
            change (1 - w) • q64ToR3 qc + ((w - u) / 2) • q64ToR3 qp +
                ((w + u) / 2) • q64ToR3 qn = _
            apply PiLp.ext
            intro i
            fin_cases i <;>
              (simp [α, β, γ, q64ToR3, q65536ToR3, mix1023, scale1024, BraidClosure.mkR3]; try ring)
          exact hExcl3_sound (mix1023 qc qp) (scale1024 qc) (mix1023 qc qn)
            α β γ _ hExcl hα0 hβ0 hγ0 hsum hp_eq
        · push_neg at hu_abs
          rcases lt_abs.mp hu_abs with hu_gt | hu_lt_neg
          · have hk27 : k ≤ 27 := by
              by_contra hnot
              have hkeq : k = 28 := by omega
              have hkr : (k : ℝ) = 28 := by exact_mod_cast hkeq
              dsimp [u] at hu_gt
              linarith
            let m : ℕ := (k - 1).toNat
            have hm_cast : (m : ℤ) + 1 = k := by
              have hm0 : 0 ≤ k - 1 := by omega
              have hmc := Int.toNat_of_nonneg hm0
              dsimp [m]; omega
            have hm_lt : m < 27 := by omega
            have hExcl := (List.all_eq_true.mp hSegBool) m (List.mem_range.mpr hm_lt)
            dsimp only at hExcl
            rw [hm_cast] at hExcl
            let lam : ℝ := (1024 * u - 1) / 1022
            have hlam0 : 0 ≤ lam := by
              dsimp [lam]
              rw [hEps_eq] at hu_gt
              linarith
            have hlam1 : lam ≤ 1 := by
              dsimp [lam, u]
              linarith
            have hu_ge : s2RndEps ≤ s - (Int.floor (s + 1 / 2) : ℝ) := le_of_lt hu_gt
            let qa := rotQ64.getD (zIdx 47 k) (0, 0, 0)
            let qb := rotQ64.getD (zIdx 47 (k + 1)) (0, 0, 0)
            have hp_eq : smoothCornerRound (rotQ64.map q64ToR3) (1 / 1024 : ℝ) (s2RndAlpha r_tube θ) =
                (1 - lam) • q65536ToR3 (mix1023 qa qb) +
                (0 : ℝ) • q65536ToR3 (mix1023 qa qb) +
                lam • q65536ToR3 (mix1023 qb qa) := by
              rw [hSCR_right rotQ64 47 hRot_len (by decide) _ s hs_rot hu_ge]
              change (1 - u) • q64ToR3 qa + u • q64ToR3 qb = _
              apply PiLp.ext
              intro i
              fin_cases i <;>
                (simp [lam, q64ToR3, q65536ToR3, mix1023, BraidClosure.mkR3]; try ring)
            exact hExcl3_sound (mix1023 qa qb) (mix1023 qa qb) (mix1023 qb qa)
              (1 - lam) 0 lam _ hExcl (by linarith) le_rfl hlam0 (by ring) hp_eq
          · have hk2 : 2 ≤ k := by
              by_contra hnot
              have hkeq : k = 1 := by omega
              have hkr : (k : ℝ) = 1 := by exact_mod_cast hkeq
              dsimp [u] at hu_lt_neg
              linarith
            let j : ℤ := k - 1
            let m : ℕ := (j - 1).toNat
            have hm_cast : (m : ℤ) + 1 = j := by
              have hm0 : 0 ≤ j - 1 := by dsimp [j]; omega
              have hmc := Int.toNat_of_nonneg hm0
              dsimp [m]; omega
            have hm_lt : m < 27 := by dsimp [m, j]; omega
            have hExcl := (List.all_eq_true.mp hSegBool) m (List.mem_range.mpr hm_lt)
            dsimp only at hExcl
            rw [hm_cast] at hExcl
            let lam : ℝ := (1024 * (1 + u) - 1) / 1022
            have hlam0 : 0 ≤ lam := by
              dsimp [lam, u]
              linarith
            have hlam1 : lam ≤ 1 := by
              dsimp [lam]
              rw [hEps_eq] at hu_lt_neg
              linarith
            have hu_le : s - (Int.floor (s + 1 / 2) : ℝ) ≤ -s2RndEps := by
              change u ≤ -s2RndEps; linarith
            let qa := rotQ64.getD (zIdx 47 j) (0, 0, 0)
            let qb := rotQ64.getD (zIdx 47 (j + 1)) (0, 0, 0)
            have hj1 : j + 1 = k := by dsimp [j]; omega
            have hp_eq : smoothCornerRound (rotQ64.map q64ToR3) (1 / 1024 : ℝ) (s2RndAlpha r_tube θ) =
                (1 - lam) • q65536ToR3 (mix1023 qa qb) +
                (0 : ℝ) • q65536ToR3 (mix1023 qa qb) +
                lam • q65536ToR3 (mix1023 qb qa) := by
              rw [hSCR_left rotQ64 47 hRot_len (by decide) _ s hs_rot hu_le]
              change (1 + u) • vQ64 rotQ64 47 k + (-u) • vQ64 rotQ64 47 j = _
              have hvk : vQ64 rotQ64 47 k = q64ToR3 qb := by
                dsimp [vQ64, qb]
                rw [hj1]
              have hvj : vQ64 rotQ64 47 j = q64ToR3 qa := rfl
              rw [hvk, hvj]
              apply PiLp.ext
              intro i
              fin_cases i <;>
                (simp [lam, q64ToR3, q65536ToR3, mix1023, BraidClosure.mkR3]; try ring)
            exact hExcl3_sound (mix1023 qa qb) (mix1023 qa qb) (mix1023 qb qa)
              (1 - lam) 0 lam _ hExcl (by linarith) le_rfl hlam0 (by ring) hp_eq

  · have hRotReflBool : (List.range 21).all (fun m =>
        let j : ℤ := 28 + (m : ℤ)
        decide (rotQ64.getD (zIdx 47 (76 - j)) (0, 0, 0) =
          reflZ (rotQ64.getD (zIdx 47 j) (0, 0, 0)))) = true := by decide
    have hRotReflQ : ∀ j : ℤ, 28 ≤ j → j ≤ 48 →
        rotQ64.getD (zIdx 47 (76 - j)) (0, 0, 0) =
          reflZ (rotQ64.getD (zIdx 47 j) (0, 0, 0)) := by
      intro j hj28 hj48
      let m : ℕ := (j - 28).toNat
      have hm_cast : 28 + (m : ℤ) = j := by
        have hm0 : 0 ≤ j - 28 := by omega
        have hmc := Int.toNat_of_nonneg hm0
        dsimp [m]; omega
      have hm_lt : m < 21 := by dsimp [m]; omega
      have hdec := (List.all_eq_true.mp hRotReflBool) m (List.mem_range.mpr hm_lt)
      have heq := of_decide_eq_true hdec
      rw [hm_cast] at heq
      exact heq

    have hB_refl : ∀ θ ∈ Set.Icc (193 * s2RndQ) (1087 * s2RndQ),
        B_rot.curve (s2RndAlpha r_tube (5 * Real.pi / 2 - θ)) =
          s2RndReflectY (B_rot.curve (s2RndAlpha r_tube θ)) := by
      intro θ hθ
      rw [hB_rot, hRot_eq]
      let s : ℝ := s2RndS47 r_tube θ
      have hs : (47 : ℝ) * s2RndAlpha r_tube θ / (2 * Real.pi) = s := by
        unfold s2RndAlpha; dsimp [s]; field_simp [ne_of_gt hpi]
      have hs' : (47 : ℝ) * s2RndAlpha r_tube (5 * Real.pi / 2 - θ) / (2 * Real.pi) =
          (76 : ℝ) - s := by
        unfold s2RndAlpha
        rw [hS47_symm θ]
        dsimp [s]
        field_simp [ne_of_gt hpi]
      have hs_lo : (28 : ℝ) + s2RndEps ≤ s := by
        have h1 : s2RndS47 r_tube (193 * s2RndQ) ≤ s := hS47_mono.monotone hθ.1
        rw [hS47_193_eq] at h1
        linarith [hEps_pos]
      have hs_hi : s ≤ (48 : ℝ) - s2RndEps := by
        have h1 : s ≤ s2RndS47 r_tube (1087 * s2RndQ) := hS47_mono.monotone hθ.2
        have hArg : 1087 * s2RndQ = 5 * Real.pi / 2 - 193 * s2RndQ := by linarith
        rw [hArg, hS47_symm (193 * s2RndQ), hS47_193_eq] at h1
        linarith [hEps_pos]
      exact hSCR_reflectY rotQ64 47 76 28 48 hRot_len (by decide) hRotReflQ _ _ s hs hs' hs_lo hs_hi

    have hSubReflBool : (List.range 4).all (fun m =>
        let j : ℤ := 29 + (m : ℤ)
        decide (slide2SubdivQ64.getD (zIdx 31 (31 - j)) (0, 0, 0) =
          reflZ (slide2SubdivQ64.getD (zIdx 31 j) (0, 0, 0)))) = true := by decide
    have hSubReflQ : ∀ j : ℤ, 29 ≤ j → j ≤ 32 →
        slide2SubdivQ64.getD (zIdx 31 (31 - j)) (0, 0, 0) =
          reflZ (slide2SubdivQ64.getD (zIdx 31 j) (0, 0, 0)) := by
      intro j hj29 hj32
      let m : ℕ := (j - 29).toNat
      have hm_cast : 29 + (m : ℤ) = j := by
        have hm0 : 0 ≤ j - 29 := by omega
        have hmc := Int.toNat_of_nonneg hm0
        dsimp [m]; omega
      have hm_lt : m < 4 := by dsimp [m]; omega
      have hdec := (List.all_eq_true.mp hSubReflBool) m (List.mem_range.mpr hm_lt)
      have heq := of_decide_eq_true hdec
      rw [hm_cast] at heq
      exact heq

    have hBeta_refl : ∀ u₀ v₀ : ℝ,
        slide2BetaBox r_tube (-u₀, (v₀, 0)) =
          s2RndReflectY (slide2BetaBox r_tube (u₀, (v₀, 0))) := by
      intro u₀ v₀
      apply PiLp.ext
      intro i
      have harg_neg : r_tube * (-u₀) = -(r_tube * u₀) := by ring
      fin_cases i <;>
        (simp [slide2BetaBox, s2RndReflectY, BraidClosure.mkR3, harg_neg, Real.cos_neg, Real.sin_neg];
         try ring)

    have hK_half : ∀ θ ∈ Set.Icc (193 * s2RndQ) (5 * Real.pi / 4),
        K_std.curve (5 * Real.pi / 2 - θ) = s2RndReflectY (K_std.curve θ) := by
      intro θ hθ
      rw [hK_std]
      have hfl0 : Int.floor (θ / (2 * Real.pi)) = 0 := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [Int.cast_zero, le_div_iff₀ h2pi]
          linarith [hθ.1, hq_pos]
        · rw [Int.cast_zero, zero_add, div_lt_iff₀ h2pi]
          linarith [hθ.2, hpi]
      by_cases hc1 : θ ≤ Real.pi / 2
      · have hfl1 : Int.floor ((5 * Real.pi / 2 - θ) / (2 * Real.pi)) = 1 := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [Int.cast_one, le_div_iff₀ h2pi]
            linarith
          · rw [Int.cast_one, div_lt_iff₀ h2pi]
            linarith [hθ.1, hq_pos, hq_1024]
        have hu'_eq : (5 * Real.pi / 2 - θ) - 2 * Real.pi * (1 : ℝ) = Real.pi / 2 - θ := by ring
        have hu'_le : Real.pi / 2 - θ ≤ Real.pi / 2 := by linarith [hθ.1, hq_pos]
        unfold slide2StdCurve
        dsimp only
        rw [hfl0, hfl1, Int.cast_zero, Int.cast_one, mul_zero, sub_zero, hu'_eq,
            if_pos hc1, if_pos hu'_le]
        unfold slide2SubdivVerts
        let t₀ : ℝ := slide2SigmaAux δ₁ θ
        let t₀' : ℝ := slide2SigmaAux δ₁ (Real.pi / 2 - θ)
        let s31 : ℝ := (31 : ℝ) * t₀ / (2 * Real.pi)
        have ht₀'_eq : t₀' = 2 * Real.pi - t₀ := hSig1.2.2.1 θ
        have hs31 : (31 : ℝ) * t₀ / (2 * Real.pi) = s31 := rfl
        have hs31' : (31 : ℝ) * t₀' / (2 * Real.pi) = (31 : ℝ) - s31 := by
          dsimp [s31]
          rw [ht₀'_eq]
          field_simp [ne_of_gt hpi]
        have hs31_lo : (29 : ℝ) + s2RndEps ≤ s31 := by
          have h193_mem : 193 * s2RndQ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
            ⟨by linarith [hq_pos], by linarith [hq_pos, hq_256]⟩
          have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
            ⟨by linarith [hθ.1, hq_pos], hc1⟩
          have hsig_ge : slide2SigmaAux δ₁ (193 * s2RndQ) ≤ t₀ :=
            hSig1_mono.monotoneOn h193_mem hθ_mem hθ.1
          have hmul : (31 / (2 * Real.pi)) * slide2SigmaAux δ₁ (193 * s2RndQ) ≤ s31 := by
            dsimp [s31]
            have h31_pos : (0 : ℝ) ≤ 31 / (2 * Real.pi) := by positivity
            have hmul' := mul_le_mul_of_nonneg_left hsig_ge h31_pos
            linarith [show (31 / (2 * Real.pi)) * t₀ = (31 : ℝ) * t₀ / (2 * Real.pi) by ring]
          have hAt : s2RndS47At r_tube (193 * s2RndQ) + 1 =
              (31 / (2 * Real.pi)) * slide2SigmaAux δ₁ (193 * s2RndQ) := by
            unfold s2RndS47At
            change (31 / (2 * Real.pi)) * slide2SigmaAux δ₁ (193 * s2RndQ) - 1 + 1 = _
            ring
          linarith [hS47_193_lo, hEps_pos]
        have hs31_hi : s31 ≤ (32 : ℝ) - s2RndEps := by
          have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
            ⟨by linarith [hθ.1, hq_pos], hc1⟩
          have hsig_ub : t₀ ≤ 2 * Real.pi - δ₁ := (hSig1.2.2.2.2.2 θ hθ_mem).2.1
          have ht₀_lt : t₀ < 2 * Real.pi := by linarith [hδ₁_pos]
          have hs31_lt31 : s31 < 31 := by
            dsimp [s31]
            rw [div_lt_iff₀ h2pi]
            linarith
          rw [hEps_eq]
          linarith
        exact hSCR_reflectY slide2SubdivQ64 31 31 29 32 hSub_len (by decide) hSubReflQ
          t₀ t₀' s31 hs31 hs31' hs31_lo hs31_hi
      · push_neg at hc1
        by_cases hc2 : θ < Real.pi
        · have hfl0' : Int.floor ((5 * Real.pi / 2 - θ) / (2 * Real.pi)) = 0 := by
            rw [Int.floor_eq_iff]
            constructor
            · rw [Int.cast_zero, le_div_iff₀ h2pi]; linarith
            · rw [Int.cast_zero, zero_add, div_lt_iff₀ h2pi]; linarith
          have hn1 : ¬ (θ ≤ Real.pi / 2) := not_le_of_gt hc1
          have hy2 : θ ≤ Real.pi := le_of_lt hc2
          have hn1' : ¬ (5 * Real.pi / 2 - θ ≤ Real.pi / 2) := by linarith
          have hn2' : ¬ (5 * Real.pi / 2 - θ ≤ Real.pi) := by linarith
          have hn3' : ¬ (5 * Real.pi / 2 - θ ≤ 3 * Real.pi / 2) := by linarith
          unfold slide2StdCurve
          dsimp only
          rw [hfl0, hfl0', Int.cast_zero, mul_zero, sub_zero, sub_zero,
              if_neg hn1, if_pos hy2, if_neg hn1', if_neg hn2', if_neg hn3']
          let s : ℝ := -1 + (4 / Real.pi) * (θ - Real.pi / 2)
          have hs'_eq : -1 + (4 / Real.pi) * ((5 * Real.pi / 2 - θ) - 3 * Real.pi / 2) = -s := by
            dsimp [s]
            field_simp [ne_of_gt hpi]
            ring
          change slide2BetaBox r_tube
              (-slide2UStd (-1 + (4 / Real.pi) * ((5 * Real.pi / 2 - θ) - 3 * Real.pi / 2)),
               (-slide2VStd (-1 + (4 / Real.pi) * ((5 * Real.pi / 2 - θ) - 3 * Real.pi / 2)), 0)) =
            s2RndReflectY (slide2BetaBox r_tube (slide2UStd s, (slide2VStd s, 0)))
          rw [hs'_eq, (hUV_symm s).1, (hUV_symm s).2, neg_neg]
          exact hBeta_refl (slide2UStd s) (slide2VStd s)
        · push_neg at hc2
          rcases eq_or_lt_of_le hc2 with rfl | hc3
          · have h3pi2 : 5 * Real.pi / 2 - Real.pi = 3 * Real.pi / 2 := by ring
            rw [h3pi2]
            have hfl_3pi2 : Int.floor ((3 * Real.pi / 2) / (2 * Real.pi)) = 0 := by
              rw [Int.floor_eq_iff]
              constructor
              · rw [Int.cast_zero, le_div_iff₀ h2pi]; linarith
              · rw [Int.cast_zero, zero_add, div_lt_iff₀ h2pi]; linarith
            have hn_pi : ¬ (Real.pi ≤ Real.pi / 2) := by linarith
            have hn1_3 : ¬ (3 * Real.pi / 2 ≤ Real.pi / 2) := by linarith
            have hn2_3 : ¬ (3 * Real.pi / 2 ≤ Real.pi) := by linarith
            unfold slide2StdCurve
            dsimp only
            rw [hfl0, hfl_3pi2, Int.cast_zero, mul_zero, sub_zero, sub_zero,
                if_neg hn_pi, if_pos le_rfl, if_neg hn1_3, if_neg hn2_3, if_pos le_rfl]
            have hs1 : -1 + (4 / Real.pi) * (Real.pi - Real.pi / 2) = 1 := by
              field_simp [ne_of_gt hpi]; ring
            have hsub_pi : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 - 0 := by ring
            have hsig_pi2 : slide2SigmaAux r_tube (3 * Real.pi / 2 - Real.pi) =
                2 * Real.pi - r_tube := by
              rw [hsub_pi, hSig2.2.2.1 0, hSig2.1]
            have h1_mem : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
            have hV1 : slide2VStd 1 = 3 / 4 := (hUV_right 1 h1_mem).1
            have hU1 : slide2UStd 1 = -1 := by
              rw [(hUV_right 1 h1_mem).2]; norm_num
            have hChi22 : slide2ChiInt (16 * (3 / 4 : ℝ) + 10) = 1 := hChi_1 _ (by norm_num)
            have hChi54 : slide2ChiInt ((3 / 4 : ℝ) + 1 / 2) = 1 := hChi_1 _ (by norm_num)
            change slide2Tau2 r_tube (slide2SigmaAux r_tube (3 * Real.pi / 2 - Real.pi), (1 / 4, 0)) =
              s2RndReflectY (slide2BetaBox r_tube
                (slide2UStd (-1 + (4 / Real.pi) * (Real.pi - Real.pi / 2)),
                 (slide2VStd (-1 + (4 / Real.pi) * (Real.pi - Real.pi / 2)), 0)))
            rw [hsig_pi2, hs1, hU1, hV1]
            unfold slide2Tau2 slide2BetaBox
            dsimp only
            rw [hChi22, hChi54]
            have hmr : r_tube * (-1 : ℝ) = -r_tube := by ring
            have hMk_eq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
                x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
                BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
              rintro _ _ _ _ _ _ rfl rfl rfl; rfl
            unfold s2RndReflectY
            rw [hMk0, hMk1, hMk2]
            apply hMk_eq
            · rw [Real.cos_two_pi_sub, hmr, Real.cos_neg]; ring
            · rw [Real.sin_two_pi_sub, hmr, Real.sin_neg]; ring
            · ring
          · have hfl0' : Int.floor ((5 * Real.pi / 2 - θ) / (2 * Real.pi)) = 0 := by
              rw [Int.floor_eq_iff]
              constructor
              · rw [Int.cast_zero, le_div_iff₀ h2pi]; linarith [hθ.2, hpi]
              · rw [Int.cast_zero, zero_add, div_lt_iff₀ h2pi]; linarith
            have hn1 : ¬ (θ ≤ Real.pi / 2) := by linarith
            have hn2 : ¬ (θ ≤ Real.pi) := not_le_of_gt hc3
            have hy3 : θ ≤ 3 * Real.pi / 2 := by linarith [hθ.2, hpi]
            have hn1' : ¬ (5 * Real.pi / 2 - θ ≤ Real.pi / 2) := by linarith [hθ.2, hpi]
            have hn2' : ¬ (5 * Real.pi / 2 - θ ≤ Real.pi) := by linarith [hθ.2, hpi]
            have hy3' : 5 * Real.pi / 2 - θ ≤ 3 * Real.pi / 2 := by linarith
            unfold slide2StdCurve
            dsimp only
            rw [hfl0, hfl0', Int.cast_zero, mul_zero, sub_zero, sub_zero,
                if_neg hn1, if_neg hn2, if_pos hy3,
                if_neg hn1', if_neg hn2', if_pos hy3']
            have harg_sub : (5 * Real.pi / 2 - θ) - Real.pi = Real.pi / 2 - (θ - Real.pi) := by
              ring
            have hsig_sym : slide2SigmaAux r_tube ((5 * Real.pi / 2 - θ) - Real.pi) =
                2 * Real.pi - slide2SigmaAux r_tube (θ - Real.pi) := by
              rw [harg_sub, hSig2.2.2.1 (θ - Real.pi)]
            change slide2Tau2 r_tube (slide2SigmaAux r_tube ((5 * Real.pi / 2 - θ) - Real.pi), (1 / 4, 0)) =
              s2RndReflectY (slide2Tau2 r_tube (slide2SigmaAux r_tube (θ - Real.pi), (1 / 4, 0)))
            rw [hsig_sym]
            apply PiLp.ext
            intro i
            fin_cases i <;>
              simp [slide2Tau2, s2RndReflectY, BraidClosure.mkR3,
                Real.cos_two_pi_sub, Real.sin_two_pi_sub]

    have hK_refl : ∀ θ ∈ Set.Icc (193 * s2RndQ) (1087 * s2RndQ),
        K_std.curve (5 * Real.pi / 2 - θ) = s2RndReflectY (K_std.curve θ) := by
      intro θ hθ
      by_cases hle : θ ≤ 5 * Real.pi / 4
      · exact hK_half θ ⟨hθ.1, hle⟩
      · push_neg at hle
        let θ' : ℝ := 5 * Real.pi / 2 - θ
        have hθ'_mem : θ' ∈ Set.Icc (193 * s2RndQ) (5 * Real.pi / 4) := by
          dsimp [θ']
          exact ⟨by linarith [hθ.2], by linarith⟩
        have h1 := hK_half θ' hθ'_mem
        have h_inv : 5 * Real.pi / 2 - θ' = θ := by dsimp [θ']; ring
        rw [h_inv] at h1
        have h2 := congrArg s2RndReflectY h1
        rw [hRefl_invol] at h2
        exact h2.symm

    intro t θ hθ
    unfold s2RndFamily
    rw [hK_refl θ hθ, hB_refl θ hθ, ← hRefl_lin2]


theorem slide2_round_north_collar_bridge_actenv (r_tube : ℝ) (K_std B_rot : Knot)
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096)
    (hSpec : s2RndReparamSpec r_tube)
    (hK_std : K_std.curve = slide2StdCurve r_tube)
    (hB_rot : B_rot.curve = smoothCornerRound slide2AfterRotVerts (1 / 1024 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let P := s2RndFamily r_tube K_std B_rot t
      (∀ θ ∈ Set.Ico (193 * s2RndQ) (13 * Real.pi / 16), deriv P θ ≠ 0) ∧
      Set.InjOn P (Set.Ioo (193 * s2RndQ) (13 * Real.pi / 16)) ∧
      (∀ θ ∈ Set.Ioo (193 * s2RndQ) (13 * Real.pi / 16),
        P θ ∈ s2RndActEnv r_tube ∧ 0 < (P θ) 2 ∧ 0 < (P θ) 1) :=
by
  
  have hSqShell1 : ∀ {x y : ℝ}, 87 / 128 ≤ x → x ≤ 45 / 64 → 0 ≤ y → y ≤ 2 / 64 →
      (87 / 128 : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (55 / 64 : ℝ) ^ 2 := by
    intro x y hx1 hx2 hy1 hy2
    constructor <;> nlinarith only [hx1, hx2, hy1, hy2]
  have hSqShell2 : ∀ {x y : ℝ}, 87 / 128 ≤ x → x ≤ 48 / 64 → 0 ≤ y → y ≤ 2 / 64 →
      (87 / 128 : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (55 / 64 : ℝ) ^ 2 := by
    intro x y hx1 hx2 hy1 hy2
    constructor <;> nlinarith only [hx1, hx2, hy1, hy2]
  have hLerpBd : ∀ {lam x y L U : ℝ}, 0 ≤ lam → lam ≤ 1 → L ≤ x → x ≤ U → L ≤ y → y ≤ U →
      L ≤ (1 - lam) * x + lam * y ∧ (1 - lam) * x + lam * y ≤ U := by
    intro lam x y L U h0 h1 hx1 hx2 hy1 hy2
    have hlo : 0 ≤ (1 - lam) * (x - L) + lam * (y - L) :=
      add_nonneg (mul_nonneg (by linarith only [h1]) (by linarith only [hx1]))
        (mul_nonneg h0 (by linarith only [hy1]))
    have hhi : 0 ≤ (1 - lam) * (U - x) + lam * (U - y) :=
      add_nonneg (mul_nonneg (by linarith only [h1]) (by linarith only [hx2]))
        (mul_nonneg h0 (by linarith only [hy2]))
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hAlg_Q2_N1 : ∀ (r u₀ v₀ u₀' v₀' c₁ dc₁ cos_w sin_w : ℝ),
      0 < r → r ≤ 1 / 4096 →
      -1 ≤ u₀ → u₀ ≤ -5 / 8 →
      -3 / 4 ≤ v₀ → v₀ ≤ -1 / 2 →
      1 / 4 ≤ u₀' → 0 ≤ v₀' → v₀' ≤ 2 →
      0 ≤ c₁ → c₁ ≤ 1 → 0 ≤ dc₁ →
      1 - (-r * u₀) ^ 2 / 2 ≤ cos_w → cos_w ≤ 1 →
      0 < sin_w → sin_w ≤ -r * u₀ →
      let Rv := (11 / 16 : ℝ) + 8 * r * (v₀ + 3 / 4)
      let w₀ := -r * u₀
      87 / 128 ≤ (1 - c₁) * Rv + c₁ * Rv * cos_w ∧
      (1 - c₁) * Rv + c₁ * Rv * cos_w ≤ 45 / 64 ∧
      -(16 * v₀' * dc₁) * ((3 / 4 : ℝ) * w₀ - Rv * sin_w) +
        ((1 - c₁) * (3 / 4 : ℝ) + c₁ * Rv * cos_w) * (-r * u₀') +
        c₁ * (8 * r * v₀') * sin_w < 0 := by
    intro r u₀ v₀ u₀' v₀' c₁ dc₁ cos_w sin_w hr1 hr2 hu_lo _hu_hi hv_lo hv_hi
      hu'_lo hv'_lo hv'_hi hc1_lo hc1_hi hdc1 hcos_lo hcos_hi hsin_pos hsin_le Rv w₀
    have hRv_lo : 11 / 16 ≤ Rv := by
      dsimp [Rv]
      have : 0 ≤ 8 * r * (v₀ + 3 / 4) :=
        mul_nonneg (by linarith only [hr1]) (by linarith only [hv_lo])
      linarith only [this]
    have hRv_hi : Rv ≤ 45 / 64 := by
      dsimp [Rv]
      have : 8 * r * (v₀ + 3 / 4) ≤ 8 * (1 / 4096) * (1 / 4) :=
        mul_le_mul (by linarith only [hr2]) (by linarith only [hv_hi])
          (by linarith only [hv_lo]) (by norm_num)
      linarith only [this]
    have hw_hi : w₀ ≤ r := by
      dsimp [w₀]
      have : r * (-1 - u₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr1) (by linarith only [hu_lo])
      linarith only [this]
    have hw_4096 : w₀ ≤ 1 / 4096 := le_trans hw_hi hr2
    have hw_sq : w₀ ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith only [hsin_pos, hsin_le, hw_4096]) hw_4096
    have hcos_87 : 87 / 88 ≤ cos_w := by linarith only [hcos_lo, hw_sq]
    have hrc_lo : 87 / 128 ≤ Rv * cos_w := by
      calc (87 / 128 : ℝ) = (11 / 16) * (87 / 88) := by norm_num
        _ ≤ Rv * cos_w := mul_le_mul hRv_lo hcos_87 (by norm_num) (by linarith only [hRv_lo])
    have hrc_hi : Rv * cos_w ≤ 45 / 64 := by
      calc Rv * cos_w ≤ (45 / 64) * 1 :=
            mul_le_mul hRv_hi hcos_hi (by linarith only [hcos_87]) (by norm_num)
        _ = 45 / 64 := by norm_num
    have hx_lo : 87 / 128 ≤ (1 - c₁) * Rv + c₁ * Rv * cos_w := by
      have h1 : 0 ≤ (1 - c₁) * (Rv - 87 / 128) :=
        mul_nonneg (by linarith only [hc1_hi]) (by linarith only [hRv_lo])
      have h2 : 0 ≤ c₁ * (Rv * cos_w - 87 / 128) :=
        mul_nonneg hc1_lo (by linarith only [hrc_lo])
      linarith only [h1, h2]
    have hx_hi : (1 - c₁) * Rv + c₁ * Rv * cos_w ≤ 45 / 64 := by
      have h1 : 0 ≤ (1 - c₁) * (45 / 64 - Rv) :=
        mul_nonneg (by linarith only [hc1_hi]) (by linarith only [hRv_hi])
      have h2 : 0 ≤ c₁ * (45 / 64 - Rv * cos_w) :=
        mul_nonneg hc1_lo (by linarith only [hrc_hi])
      linarith only [h1, h2]
    have hT1 : -(16 * v₀' * dc₁) * ((3 / 4 : ℝ) * w₀ - Rv * sin_w) ≤ 0 := by
      have ha : 0 ≤ 16 * v₀' * dc₁ := mul_nonneg (by linarith only [hv'_lo]) hdc1
      have hb : Rv * sin_w ≤ (45 / 64) * sin_w :=
        mul_le_mul_of_nonneg_right hRv_hi (le_of_lt hsin_pos)
      have hc : 0 ≤ (3 / 4 : ℝ) * w₀ - Rv * sin_w := by
        dsimp [w₀]; linarith only [hb, hsin_le, hsin_pos]
      have hd : 0 ≤ (16 * v₀' * dc₁) * ((3 / 4 : ℝ) * w₀ - Rv * sin_w) := mul_nonneg ha hc
      linarith only [hd]
    have hT2 : ((1 - c₁) * (3 / 4 : ℝ) + c₁ * Rv * cos_w) * (-r * u₀') ≤ -(11 / 128 : ℝ) * r := by
      have hcoef : 11 / 32 ≤ (1 - c₁) * (3 / 4 : ℝ) + c₁ * Rv * cos_w := by
        have h1 : 0 ≤ (1 - c₁) * (3 / 4 - 11 / 32) :=
          mul_nonneg (by linarith only [hc1_hi]) (by norm_num)
        have h2 : 0 ≤ c₁ * (Rv * cos_w - 11 / 32) :=
          mul_nonneg hc1_lo (by linarith only [hrc_lo])
        linarith only [h1, h2]
      have hru' : (1 / 4 : ℝ) * r ≤ r * u₀' := by
        calc (1 / 4 : ℝ) * r = r * (1 / 4) := by ring
          _ ≤ r * u₀' := mul_le_mul_of_nonneg_left hu'_lo (le_of_lt hr1)
      have hprod : (11 / 32 : ℝ) * ((1 / 4 : ℝ) * r) ≤
          ((1 - c₁) * (3 / 4 : ℝ) + c₁ * Rv * cos_w) * (r * u₀') :=
        mul_le_mul hcoef hru' (by positivity) (by linarith only [hcoef])
      linarith only [hprod]
    have hT3 : c₁ * (8 * r * v₀') * sin_w ≤ (1 / 256 : ℝ) * r := by
      have h1 : c₁ * (8 * r * v₀') ≤ 1 * (8 * r * 2) :=
        mul_le_mul hc1_hi (mul_le_mul_of_nonneg_left hv'_hi (by positivity))
          (by positivity) zero_le_one
      have h2 : c₁ * (8 * r * v₀') * sin_w ≤ (16 * r) * (1 / 4096) :=
        mul_le_mul (by linarith only [h1]) (le_trans hsin_le hw_4096)
          (le_of_lt hsin_pos) (by positivity)
      linarith only [h2]
    exact ⟨hx_lo, hx_hi, by linarith only [hT1, hT2, hT3, hr1]⟩
  have hAlg_Q2_N2 : ∀ (r u₀ v₀ c₂ cos_w sin_w : ℝ),
      0 < r → r ≤ 1 / 4096 →
      -1 ≤ u₀ → u₀ ≤ -5 / 8 →
      -1 / 2 < v₀ → v₀ < 1 / 2 →
      0 < c₂ → c₂ < 1 →
      1 - (-r * u₀) ^ 2 / 2 ≤ cos_w → cos_w ≤ 1 →
      0 < sin_w → sin_w ≤ -r * u₀ →
      let R₁ := (11 / 16 : ℝ) + 8 * r * (v₀ + 3 / 4)
      let R₂ := (3 / 4 : ℝ) - 8 * r * (1 - v₀)
      let Rv := (1 - c₂) * R₁ + c₂ * R₂
      87 / 128 < Rv * cos_w ∧ Rv * cos_w < 48 / 64 ∧
      0 < Rv * sin_w ∧ Rv * sin_w < 2 / 64 := by
    intro r u₀ v₀ c₂ cos_w sin_w hr1 hr2 hu_lo _hu_hi hv_lo hv_hi
      hc2_lo hc2_hi hcos_lo hcos_hi hsin_pos hsin_le R₁ R₂ Rv
    have hR1_lo : 11 / 16 < R₁ := by
      dsimp [R₁]
      have : 0 < 8 * r * (v₀ + 3 / 4) := mul_pos (by positivity) (by linarith only [hv_lo])
      linarith only [this]
    have hR1_hi : R₁ < 3 / 4 := by
      dsimp [R₁]
      have : 8 * r * (v₀ + 3 / 4) < 8 * (1 / 4096) * (5 / 4) := by
        calc 8 * r * (v₀ + 3 / 4) < 8 * r * (5 / 4) :=
              mul_lt_mul_of_pos_left (by linarith only [hv_hi]) (by positivity)
          _ ≤ 8 * (1 / 4096) * (5 / 4) :=
              mul_le_mul_of_nonneg_right (by linarith only [hr2]) (by norm_num)
      linarith only [this]
    have hR2_lo : 11 / 16 < R₂ := by
      dsimp [R₂]
      have : 8 * r * (1 - v₀) < 8 * (1 / 4096) * (3 / 2) := by
        calc 8 * r * (1 - v₀) < 8 * r * (3 / 2) :=
              mul_lt_mul_of_pos_left (by linarith only [hv_lo]) (by positivity)
          _ ≤ 8 * (1 / 4096) * (3 / 2) :=
              mul_le_mul_of_nonneg_right (by linarith only [hr2]) (by norm_num)
      linarith only [this]
    have hR2_hi : R₂ < 3 / 4 := by
      dsimp [R₂]
      have : 0 < 8 * r * (1 - v₀) := mul_pos (by positivity) (by linarith only [hv_hi])
      linarith only [this]
    have hRv_lo : 11 / 16 < Rv := by
      dsimp [Rv]
      have h1 : 0 < (1 - c₂) * (R₁ - 11 / 16) :=
        mul_pos (by linarith only [hc2_hi]) (by linarith only [hR1_lo])
      have h2 : 0 < c₂ * (R₂ - 11 / 16) := mul_pos hc2_lo (by linarith only [hR2_lo])
      linarith only [h1, h2]
    have hRv_hi : Rv < 3 / 4 := by
      dsimp [Rv]
      have h1 : 0 < (1 - c₂) * (3 / 4 - R₁) :=
        mul_pos (by linarith only [hc2_hi]) (by linarith only [hR1_hi])
      have h2 : 0 < c₂ * (3 / 4 - R₂) := mul_pos hc2_lo (by linarith only [hR2_hi])
      linarith only [h1, h2]
    let w₀ := -r * u₀
    have hw_4096 : w₀ ≤ 1 / 4096 := by
      have : r * (-1 - u₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr1) (by linarith only [hu_lo])
      linarith only [this, hr2]
    have hw_sq : w₀ ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith only [hsin_pos, hsin_le, hw_4096]) hw_4096
    have hcos_87 : 87 / 88 < cos_w := by linarith only [hcos_lo, hw_sq]
    refine ⟨?_, ?_, mul_pos (by linarith only [hRv_lo]) hsin_pos, ?_⟩
    · calc (87 / 128 : ℝ) = (11 / 16) * (87 / 88) := by norm_num
        _ < Rv * cos_w := mul_lt_mul'' hRv_lo hcos_87 (by norm_num) (by norm_num)
    · calc Rv * cos_w ≤ Rv * 1 := mul_le_mul_of_nonneg_left hcos_hi (by linarith only [hRv_lo])
        _ < 48 / 64 := by linarith only [hRv_hi]
    · have h1 : Rv * sin_w ≤ (3 / 4) * (1 / 4096) :=
        mul_le_mul (le_of_lt hRv_hi) (le_trans hsin_le hw_4096) (le_of_lt hsin_pos) (by norm_num)
      linarith only [h1]

  
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have heps_val : s2RndEps = 1 / 1024 := rfl
  have heps_pos : (0 : ℝ) < s2RndEps := by rw [heps_val]; norm_num
  have hq_pos : (0 : ℝ) < s2RndQ := by unfold s2RndQ; positivity
  have hq_224 : 224 * s2RndQ = 7 * Real.pi / 16 := by unfold s2RndQ; ring
  have hq_256 : 256 * s2RndQ = Real.pi / 2 := by unfold s2RndQ; ring
  have hq_288 : 288 * s2RndQ = 9 * Real.pi / 16 := by unfold s2RndQ; ring
  have hq_352 : 352 * s2RndQ = 11 * Real.pi / 16 := by unfold s2RndQ; ring
  have hq_416 : 416 * s2RndQ = 13 * Real.pi / 16 := by unfold s2RndQ; ring
  let δ₁ : ℝ := slide2Delta1 r_tube
  have hδ₁_eq : δ₁ = (96 * Real.pi / 31) * r_tube := by
    dsimp [δ₁]
    unfold slide2Delta1 slide2SpdSub
    field_simp [hpi_ne]
    ring
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_eq]; positivity
  have hδ₁_le : δ₁ ≤ 1 / 256 := by rw [hδ₁_eq]; nlinarith

  rcases hSpec with ⟨hSpecA, hSpecB, hSpecC, hSpecD⟩
  rcases hSpecA with ⟨hAbs_even, hAbs_ge, hAbs_lo, hAbs_hi, hAbs_deriv⟩
  rcases hSpecB with ⟨hChi_sm, hU_sm, hChi_symm, hChi_le0, hChi_ge1, hChi_Icc,
    hChi_dpos, hChi_dbd, hChi_d1, _, hV_m14, _, hUV_left, _, hU_bd,
    hV_left_bd, hV_mid_bd, _⟩
  rcases hSpecC with ⟨hSig1_sm, _, hSig_props⟩
  rcases hSpecD with ⟨hS47_sm, hS47_d, _, _, hS47_sh, hS47_193_lo, _, hS47_352, hS47_416, _⟩

  have hSmDeriv : ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun hφ x => ((hφ.differentiable (by decide)).differentiableAt).hasDerivAt
  have hHasDerivCongr : ∀ {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x : ℝ},
      HasDerivAt f₁ d₁ x → (∀ u, f₁ u = f₂ u) → d₁ = d₂ → HasDerivAt f₂ d₂ x := by
    intro f₁ f₂ d₁ d₂ x hd hf hd_eq
    rw [← funext hf, ← hd_eq]
    exact hd
  have hComp1D : ∀ {g f : ℝ → ℝ} {g' f' x : ℝ},
      HasDerivAt f f' x → HasDerivAt g g' (f x) →
      HasDerivAt (fun u => g (f u)) (g' * f') x := by
    intro g f g' f' x hf hg
    exact hHasDerivCongr (hg.scomp x hf) (fun _ => rfl) (by rw [smul_eq_mul, mul_comm])
  have hV_sm : ContDiff ℝ (⊤ : ℕ∞) slide2VStd := by
    unfold slide2VStd
    exact contDiff_const.add (contDiff_const.mul (hChi_sm.comp (contDiff_id.add contDiff_const)))
  have hS47_dpos : ∀ θ : ℝ, 0 < deriv (s2RndS47 r_tube) θ := fun θ => (hS47_d θ).2
  have hS47_mono : StrictMono (s2RndS47 r_tube) := strictMono_of_deriv_pos hS47_dpos

  have hSymm_Icc : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymm_symm : ∀ x : ℝ, 1 - symmStep x = symmStep (1 - x) := by
    intro x; unfold symmStep; ring
  have hSymm0 : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero,
      Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm1 : symmStep 1 = 1 := by
    have h := hSymm_symm 0
    rw [hSymm0, sub_zero] at h
    exact h.symm
  have hSymm_pos : ∀ x : ℝ, 0 < x → 0 < symmStep x := by
    intro x hx
    unfold symmStep
    have h1 : 0 < Real.smoothTransition x := Real.smoothTransition.pos_of_pos hx
    have h2 : Real.smoothTransition (1 - x) ≤ 1 := Real.smoothTransition.le_one (1 - x)
    linarith

  have hAbs_le_neg : ∀ u : ℝ, u ≤ -s2RndEps → smoothAbs s2RndEps u = -u := by
    intro u hu
    rw [← hAbs_even u, hAbs_ge (-u) (by linarith)]
  let g_abs : ℝ → ℝ := fun u => smoothAbs s2RndEps u - u
  let h_abs : ℝ → ℝ := fun u => smoothAbs s2RndEps u + u
  have hh_eq_g : ∀ u : ℝ, h_abs u = g_abs (-u) := by
    intro u; dsimp [h_abs, g_abs]; rw [hAbs_even u]; ring
  have hg_nonneg : ∀ u : ℝ, 0 ≤ g_abs u := by
    intro u; dsimp [g_abs]; have := hAbs_lo u; have := le_abs_self u; linarith
  have hh_nonneg : ∀ u : ℝ, 0 ≤ h_abs u := by
    intro u; rw [hh_eq_g u]; exact hg_nonneg (-u)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g_abs (-2 * symmStep ((s2RndEps - u) / (2 * s2RndEps))) u := by
    intro u
    have hd := (hAbs_deriv u).sub (hasDerivAt_id u)
    have hval : 2 * symmStep ((u + s2RndEps) / (2 * s2RndEps)) - 1 - 1 =
        -2 * symmStep ((s2RndEps - u) / (2 * s2RndEps)) := by
      have heq : 1 - (u + s2RndEps) / (2 * s2RndEps) = (s2RndEps - u) / (2 * s2RndEps) := by
        rw [heps_val]; ring
      rw [← heq, ← hSymm_symm]
      ring
    exact hHasDerivCongr hd (fun _ => rfl) hval
  have hh_deriv : ∀ u : ℝ,
      HasDerivAt h_abs (2 * symmStep ((u + s2RndEps) / (2 * s2RndEps))) u := by
    intro u
    exact hHasDerivCongr ((hAbs_deriv u).add (hasDerivAt_id u)) (fun _ => rfl) (by ring)
  have hg_cont : Continuous g_abs :=
    continuous_iff_continuousAt.mpr (fun u => (hg_deriv u).differentiableAt.continuousAt)
  have hg_pos : ∀ u : ℝ, u < s2RndEps → 0 < g_abs u := by
    intro u hu
    have hanti : StrictAntiOn g_abs (Set.Icc u s2RndEps) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc u s2RndEps) hg_cont.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x).deriv]
      have harg : 0 < (s2RndEps - x) / (2 * s2RndEps) :=
        div_pos (by linarith [hx.2]) (by positivity)
      have hs := hSymm_pos _ harg
      linarith
    have hge0 : g_abs s2RndEps = 0 := by
      dsimp [g_abs]; rw [hAbs_ge s2RndEps le_rfl]; ring
    rw [← hge0]
    exact hanti ⟨le_rfl, le_of_lt hu⟩ ⟨le_of_lt hu, le_rfl⟩ hu
  have hh_pos : ∀ u : ℝ, -s2RndEps < u → 0 < h_abs u := by
    intro u hu
    rw [hh_eq_g u]
    exact hg_pos (-u) (by linarith)

  have hChi_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < slide2ChiInt x ∧ slide2ChiInt x < 1 := by
    intro x hx
    have hmono : StrictMonoOn slide2ChiInt (Set.Icc (0 : ℝ) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hChi_sm.continuous.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      exact hChi_dpos y hy
    have h0 : slide2ChiInt 0 = 0 := hChi_le0 0 le_rfl
    have h1 : slide2ChiInt 1 = 1 := hChi_ge1 1 le_rfl
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact ⟨h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ hx_mem hx.1,
      h1 ▸ hmono hx_mem ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have hChi_deriv_le0 : ∀ x : ℝ, x ≤ 0 → deriv slide2ChiInt x = 0 := by
    intro x hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · have hEv : slide2ChiInt =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        exact hChi_le0 y (le_of_lt hy)
      rw [hEv.deriv_eq, deriv_const]
    · have hfn : (fun u : ℝ => slide2ChiInt (1 - u)) = (fun u : ℝ => 1 - slide2ChiInt u) :=
        funext hChi_symm
      have hd := congrArg (fun f => deriv f 0) hfn
      rw [deriv_comp_const_sub slide2ChiInt 1 0, sub_zero, hChi_d1, neg_zero] at hd
      have hrhs : deriv (fun u : ℝ => 1 - slide2ChiInt u) 0 = -deriv slide2ChiInt 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hSmDeriv hChi_sm 0)).deriv.trans (zero_sub _)
      rw [hrhs] at hd
      linarith

  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hq64_0 : ∀ a b c : ℤ, (q64ToR3 (a, b, c)) 0 = (a : ℝ) / 64 := by
    intro a b c; simp [q64ToR3, BraidClosure.mkR3]
  have hq64_1 : ∀ a b c : ℤ, (q64ToR3 (a, b, c)) 1 = (b : ℝ) / 64 := by
    intro a b c; simp [q64ToR3, BraidClosure.mkR3]
  have hq64_2 : ∀ a b c : ℤ, (q64ToR3 (a, b, c)) 2 = (c : ℝ) / 64 := by
    intro a b c; simp [q64ToR3, BraidClosure.mkR3]
  have hCoordDeriv : ∀ (F : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) F →
      ∀ (i : Fin 3) (θ : ℝ), (deriv F θ) i = deriv (fun u => (F u) i) θ := by
    intro F hF i θ
    have hF_d : DifferentiableAt ℝ F θ := (hF.differentiable (by decide)).differentiableAt
    change inscribedProjR3 i (deriv F θ) = deriv ((inscribedProjR3 i) ∘ F) θ
    exact (HasFDerivAt.comp_hasDerivAt θ (inscribedProjR3 i).hasFDerivAt hF_d.hasDerivAt).deriv.symm

  
  have hGetEq : ∀ (L : List R3) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro L i j hi _ rfl; rfl
  have hSCR_local : ∀ (V : List R3) (n : ℕ) (_hn : 0 < n) (hLen : V.length = n)
      (t s : ℝ) (k i_p i_c i_n : ℕ)
      (hp : i_p < V.length) (hc : i_c < V.length) (hnx : i_n < V.length),
      (n : ℝ) * t / (2 * Real.pi) = s →
      (k : ℝ) ≤ s + 1 / 2 →
      s + 1 / 2 < (k : ℝ) + 1 →
      (k % n + n - 1) % n = i_p →
      k % n = i_c →
      (k % n + 1) % n = i_n →
      smoothCornerRound V (1 / 1024 : ℝ) t =
        V[i_c]'hc + ((s - (k : ℝ)) / 2) • ((V[i_c]'hc - V[i_p]'hp) + (V[i_n]'hnx - V[i_c]'hc)) +
          (smoothAbs s2RndEps (s - (k : ℝ)) / 2) •
            ((V[i_n]'hnx - V[i_c]'hc) - (V[i_c]'hc - V[i_p]'hp)) := by
    intro V n _ hLen t s k i_p i_c i_n hp hc hnx hs hk_lo hk_hi hip hic hin
    have hV_ne : V.length ≠ 0 := by omega
    have hs' : (V.length : ℝ) * t / (2 * Real.pi) = s := by rw [hLen]; exact hs
    have hfl : Int.floor ((V.length : ℝ) * t / (2 * Real.pi) + 1 / 2) = (k : ℤ) := by
      rw [hs']
      exact Int.floor_eq_iff.mpr ⟨hk_lo, hk_hi⟩
    let idx0 : ℕ := (Int.floor ((V.length : ℝ) * t / (2 * Real.pi) + 1 / 2) % (V.length : ℤ)).toNat
    have hidx0 : idx0 = k % n := by
      dsimp [idx0]
      rw [hfl, hLen, ← Int.natCast_mod]
      exact Int.toNat_natCast _
    have eq_p : (idx0 + V.length - 1) % V.length = i_p := by rw [hidx0, hLen]; exact hip
    have eq_c : idx0 % V.length = i_c := by rw [hidx0, hLen, Nat.mod_mod]; exact hic
    have eq_n : (idx0 + 1) % V.length = i_n := by rw [hidx0, hLen]; exact hin
    unfold smoothCornerRound
    rw [dif_neg hV_ne]
    dsimp only []
    rw [hGetEq V _ i_p _ hp eq_p, hGetEq V _ i_c _ hc eq_c, hGetEq V _ i_n _ hnx eq_n]
    rw [hfl, hs', Int.cast_natCast, ← heps_val]
  have hSCR_edge : ∀ (V : List R3) (n : ℕ) (hn : 0 < n) (hLen : V.length = n)
      (t s : ℝ) (m : ℕ) (hm1 : m + 1 < n)
      (hm_lt : m < V.length) (hm1_lt : m + 1 < V.length),
      (n : ℝ) * t / (2 * Real.pi) = s →
      (m : ℝ) + s2RndEps < s →
      s < (m : ℝ) + 1 - s2RndEps →
      smoothCornerRound V (1 / 1024 : ℝ) t =
        V[m]'hm_lt + (s - (m : ℝ)) • (V[m + 1]'hm1_lt - V[m]'hm_lt) := by
    intro V n hn hLen t s m hm1 hm_lt hm1_lt hs hs_lo hs_hi
    have hm_n : m < n := by omega
    by_cases hmid : s < (m : ℝ) + 1 / 2
    · have hip_lt : (m + n - 1) % n < V.length := by rw [hLen]; exact Nat.mod_lt _ hn
      have hloc := hSCR_local V n hn hLen t s m ((m + n - 1) % n) m (m + 1)
        hip_lt hm_lt hm1_lt hs
        (by rw [heps_val] at hs_lo; linarith)
        (by linarith)
        (by rw [Nat.mod_eq_of_lt hm_n])
        (Nat.mod_eq_of_lt hm_n)
        (by rw [Nat.mod_eq_of_lt hm_n, Nat.mod_eq_of_lt hm1])
      rw [hloc, hAbs_ge (s - (m : ℝ)) (by linarith)]
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · push_neg at hmid
      have hin_lt : (m + 2) % n < V.length := by rw [hLen]; exact Nat.mod_lt _ hn
      have hloc := hSCR_local V n hn hLen t s (m + 1) m (m + 1) ((m + 2) % n)
        hm_lt hm1_lt hin_lt hs
        (by push_cast; linarith)
        (by rw [heps_val] at hs_hi; push_cast; linarith)
        (by
          rw [Nat.mod_eq_of_lt hm1]
          have hsub : m + 1 + n - 1 = m + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hm_n])
        (Nat.mod_eq_of_lt hm1)
        (by rw [Nat.mod_eq_of_lt hm1])
      rw [hloc, hAbs_le_neg (s - ((m + 1 : ℕ) : ℝ)) (by push_cast; linarith)]
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring

  
  let s47 : ℝ → ℝ := s2RndS47 r_tube
  let G : ℝ → R3 := fun u => B_rot.curve (s2RndAlpha r_tube u)
  have hAlpha_sm : ContDiff ℝ (⊤ : ℕ∞) (s2RndAlpha r_tube) := by
    unfold s2RndAlpha; exact contDiff_const.mul hS47_sm
  have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G := B_rot.smooth.comp hAlpha_sm
  have hAlpha_s : ∀ u : ℝ, (47 : ℝ) * s2RndAlpha r_tube u / (2 * Real.pi) = s47 u := by
    intro u; dsimp [s47]; unfold s2RndAlpha; field_simp [hpi_ne]

  obtain ⟨hG_E28, hG_C29, hG_E29, hG_C30⟩ :
      (∀ u : ℝ, 28 + s2RndEps < s47 u → s47 u < 29 - s2RndEps →
        (G u) 0 = 11 / 16 ∧ (G u) 1 = (30 - s47 u) / 64 ∧ (G u) 2 = 1 / 8) ∧
      (∀ u : ℝ, (57 / 2 : ℝ) < s47 u → s47 u < 59 / 2 →
        let w := s47 u - 29
        (G u) 0 = (44 + 2 * h_abs w) / 64 ∧
        (G u) 1 = (1 + (1 / 2 : ℝ) * g_abs w) / 64 ∧
        (G u) 2 = 1 / 8 - h_abs w / 16) ∧
      (∀ u : ℝ, 29 + s2RndEps < s47 u → s47 u < 30 - s2RndEps →
        (G u) 0 = (44 + 4 * (s47 u - 29)) / 64 ∧
        (G u) 1 = 1 / 64 ∧
        (G u) 2 = (30 - s47 u) / 8) ∧
      (∀ u : ℝ, (59 / 2 : ℝ) < s47 u → s47 u < 61 / 2 →
        let w := s47 u - 30
        (G u) 0 = (48 - 4 * smoothAbs s2RndEps w) / 64 ∧
        (G u) 1 = (1 + 9 * h_abs w) / 64 ∧
        (G u) 2 = g_abs w / 16) := by
    let rotQ64 : List (ℤ × ℤ × ℤ) := b8AfterSlideQ64.drop 35 ++ b8AfterSlideQ64.take 35
    let V_rot : List R3 := rotQ64.map q64ToR3
    have hRot_eq : slide2AfterRotVerts = V_rot := by
      dsimp [V_rot, rotQ64]
      unfold slide2AfterRotVerts b8AfterSlideVerts
      rw [← List.map_drop, ← List.map_take, ← List.map_append]
    have hLen_rotQ : rotQ64.length = 47 := by decide
    have hLen_Vrot : V_rot.length = 47 := by
      dsimp [V_rot]; rw [List.length_map, hLen_rotQ]
    have hrot28 : V_rot[28]'(by omega) = q64ToR3 (44, 2, 8) := by
      dsimp [V_rot]; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : rotQ64[28]'(by decide) = (44, 2, 8))
    have hrot29 : V_rot[29]'(by omega) = q64ToR3 (44, 1, 8) := by
      dsimp [V_rot]; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : rotQ64[29]'(by decide) = (44, 1, 8))
    have hrot30 : V_rot[30]'(by omega) = q64ToR3 (48, 1, 0) := by
      dsimp [V_rot]; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : rotQ64[30]'(by decide) = (48, 1, 0))
    have hrot31 : V_rot[31]'(by omega) = q64ToR3 (44, 19, 0) := by
      dsimp [V_rot]; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : rotQ64[31]'(by decide) = (44, 19, 0))
    have hG_scr : ∀ u : ℝ, G u = smoothCornerRound V_rot (1 / 1024 : ℝ) (s2RndAlpha r_tube u) := by
      intro u; dsimp [G]; rw [hB_rot, hRot_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hlo hhi
      have heq := (hG_scr u).trans
        (hSCR_edge V_rot 47 (by decide) hLen_Vrot (s2RndAlpha r_tube u) (s47 u) 28 (by decide)
          (by omega) (by omega) (hAlpha_s u) (by norm_num at hlo ⊢; exact hlo)
          (by norm_num at hhi ⊢; exact hhi))
      rw [hrot28, hrot29] at heq
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg (fun p : R3 => p 0) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_0] at h0
        linarith
      · have h1 := congrArg (fun p : R3 => p 1) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_1] at h1
        linarith
      · have h2 := congrArg (fun p : R3 => p 2) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_2] at h2
        linarith
    · intro u hlo hhi
      have heq := (hG_scr u).trans
        (hSCR_local V_rot 47 (by decide) hLen_Vrot (s2RndAlpha r_tube u) (s47 u) 29 28 29 30
          (by omega) (by omega) (by omega) (hAlpha_s u)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num) (by norm_num) (by norm_num))
      rw [hrot28, hrot29, hrot30] at heq
      dsimp only []
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg (fun p : R3 => p 0) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_0] at h0
        rw [h0]; dsimp [h_abs]; push_cast; ring
      · have h1 := congrArg (fun p : R3 => p 1) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_1] at h1
        rw [h1]; dsimp [g_abs]; push_cast; ring
      · have h2 := congrArg (fun p : R3 => p 2) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_2] at h2
        rw [h2]; dsimp [h_abs]; push_cast; ring
    · intro u hlo hhi
      have heq := (hG_scr u).trans
        (hSCR_edge V_rot 47 (by decide) hLen_Vrot (s2RndAlpha r_tube u) (s47 u) 29 (by decide)
          (by omega) (by omega) (hAlpha_s u) (by norm_num at hlo ⊢; exact hlo)
          (by norm_num at hhi ⊢; exact hhi))
      rw [hrot29, hrot30] at heq
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg (fun p : R3 => p 0) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_0] at h0
        rw [h0]; push_cast; ring
      · have h1 := congrArg (fun p : R3 => p 1) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_1] at h1
        linarith
      · have h2 := congrArg (fun p : R3 => p 2) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_2] at h2
        rw [h2]; push_cast; ring
    · intro u hlo hhi
      have heq := (hG_scr u).trans
        (hSCR_local V_rot 47 (by decide) hLen_Vrot (s2RndAlpha r_tube u) (s47 u) 30 29 30 31
          (by omega) (by omega) (by omega) (hAlpha_s u)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num) (by norm_num) (by norm_num))
      rw [hrot29, hrot30, hrot31] at heq
      dsimp only []
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg (fun p : R3 => p 0) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_0] at h0
        rw [h0]; push_cast; ring
      · have h1 := congrArg (fun p : R3 => p 1) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_1] at h1
        rw [h1]; dsimp [h_abs]; push_cast; ring
      · have h2 := congrArg (fun p : R3 => p 2) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_2] at h2
        rw [h2]; dsimp [g_abs]; push_cast; ring

  have hs47_193_eq : s47 (193 * s2RndQ) = s2RndS47At r_tube (193 * s2RndQ) :=
    hS47_sh (193 * s2RndQ) ⟨by linarith, by linarith⟩
  have hG_N1 : ∀ θ ∈ Set.Icc (193 * s2RndQ) (11 * Real.pi / 16),
      (G θ) 0 = 11 / 16 ∧
      (G θ) 1 = (30 - s47 θ) / 64 ∧
      (G θ) 2 = 1 / 8 ∧
      deriv (fun u => (G u) 1) θ < 0 := by
    intro θ hθ
    have hs_lo : 28 + 2 * s2RndEps < s47 θ := by
      have hle := hS47_mono.monotone hθ.1
      dsimp [s47] at hs47_193_eq ⊢
      linarith
    rcases lt_or_eq_of_le hθ.2 with hlt | rfl
    · have hs_hi : s47 θ < 29 - s2RndEps := by
        have := hS47_mono hlt
        dsimp [s47]; linarith [hS47_352]
      obtain ⟨hc0, hc1, hc2⟩ := hG_E28 θ (by linarith) hs_hi
      have hOpen : IsOpen (s47 ⁻¹' Set.Ioo (28 + s2RndEps) (29 - s2RndEps)) :=
        isOpen_Ioo.preimage hS47_sm.continuous
      have hEv : (fun u => (G u) 1) =ᶠ[nhds θ] (fun u => (30 - s47 u) / 64) := by
        filter_upwards [hOpen.mem_nhds ⟨by linarith, hs_hi⟩] with u hu
        exact (hG_E28 u hu.1 hu.2).2.1
      have hd : HasDerivAt (fun u => (30 - s47 u) / 64) (-deriv s47 θ / 64) θ :=
        hHasDerivCongr
          (((hasDerivAt_const θ (30 : ℝ)).sub (hSmDeriv hS47_sm θ)).div_const 64)
          (fun _ => rfl) (by ring)
      refine ⟨hc0, hc1, hc2, ?_⟩
      rw [hEv.deriv_eq, hd.deriv]
      have hdpos := hS47_dpos θ
      dsimp [s47]; linarith
    · have hs_eq : s47 (11 * Real.pi / 16) = 29 - s2RndEps := hS47_352
      obtain ⟨hc0, hc1, hc2⟩ :=
        hG_C29 (11 * Real.pi / 16) (by rw [hs_eq, heps_val]; norm_num)
          (by rw [hs_eq, heps_val]; norm_num)
      have hw_eq : s47 (11 * Real.pi / 16) - 29 = -s2RndEps := by linarith
      have hh_w : h_abs (s47 (11 * Real.pi / 16) - 29) = 0 := by
        rw [hw_eq]; dsimp [h_abs]; rw [hAbs_le_neg (-s2RndEps) le_rfl]; ring
      have hg_w : g_abs (s47 (11 * Real.pi / 16) - 29) = 2 * s2RndEps := by
        rw [hw_eq]; dsimp [g_abs]; rw [hAbs_le_neg (-s2RndEps) le_rfl]; ring
      have hOpen : IsOpen (s47 ⁻¹' Set.Ioo (57 / 2 : ℝ) (59 / 2)) :=
        isOpen_Ioo.preimage hS47_sm.continuous
      have hMem : 11 * Real.pi / 16 ∈ s47 ⁻¹' Set.Ioo (57 / 2 : ℝ) (59 / 2) := by
        change (57 / 2 : ℝ) < s47 (11 * Real.pi / 16) ∧ s47 (11 * Real.pi / 16) < 59 / 2
        rw [hs_eq, heps_val]; norm_num
      have hEv : (fun u => (G u) 1) =ᶠ[nhds (11 * Real.pi / 16)]
          (fun u => (1 + (1 / 2 : ℝ) * g_abs (s47 u - 29)) / 64) := by
        filter_upwards [hOpen.mem_nhds hMem] with u hu
        exact (hG_C29 u hu.1 hu.2).2.1
      let θ₀ : ℝ := 11 * Real.pi / 16
      have hd_g : HasDerivAt (fun u => g_abs (s47 u - 29)) (-2 * deriv s47 θ₀) θ₀ := by
        have hd_in : HasDerivAt (fun u => s47 u - 29) (deriv s47 θ₀) θ₀ :=
          (hSmDeriv hS47_sm θ₀).sub_const 29
        refine hHasDerivCongr (hComp1D hd_in (hg_deriv (s47 θ₀ - 29))) (fun _ => rfl) ?_
        have h1 : (s2RndEps - (s47 θ₀ - 29)) / (2 * s2RndEps) = 1 := by
          dsimp [θ₀]; rw [hw_eq, heps_val]; norm_num
        rw [h1, hSymm1]
        ring
      have hd_tot : HasDerivAt (fun u => (1 + (1 / 2 : ℝ) * g_abs (s47 u - 29)) / 64)
          (-deriv s47 θ₀ / 64) θ₀ :=
        hHasDerivCongr
          (((hasDerivAt_const θ₀ (1 : ℝ)).add (hd_g.const_mul (1 / 2 : ℝ))).div_const 64)
          (fun _ => rfl) (by ring)
      refine ⟨by rw [hc0, hh_w]; norm_num, by rw [hc1, hg_w, hs_eq]; ring,
        by rw [hc2, hh_w]; ring, ?_⟩
      change deriv (fun u => (G u) 1) θ₀ < 0
      rw [hEv.deriv_eq, hd_tot.deriv]
      have hdpos := hS47_dpos θ₀
      dsimp [s47]; linarith

  have hG_N2 : ∀ θ ∈ Set.Ioo (11 * Real.pi / 16) (13 * Real.pi / 16),
      87 / 128 < (G θ) 0 ∧ (G θ) 0 ≤ 48 / 64 ∧
      0 < (G θ) 1 ∧ (G θ) 1 < 2 / 64 ∧
      0 < (G θ) 2 ∧ (G θ) 2 < 1 / 8 ∧
      deriv (fun u => (G u) 2) θ < 0 := by
    intro θ hθ
    have hs_lo : 29 - s2RndEps < s47 θ := by
      have := hS47_mono hθ.1; dsimp [s47]; linarith [hS47_352]
    have hs_hi : s47 θ < 30 + s2RndEps := by
      have := hS47_mono hθ.2; dsimp [s47]; linarith [hS47_416]
    by_cases hA : s47 θ ≤ 29 + s2RndEps
    · let w₀ := s47 θ - 29
      have hw_abs : |w₀| ≤ s2RndEps := abs_le.mpr ⟨by dsimp [w₀]; linarith, by dsimp [w₀]; linarith⟩
      have habs_le : smoothAbs s2RndEps w₀ ≤ s2RndEps := hAbs_hi w₀ hw_abs
      have hh_gt : 0 < h_abs w₀ := hh_pos w₀ (by dsimp [w₀]; linarith)
      have hh_le : h_abs w₀ ≤ 2 * s2RndEps := by dsimp [h_abs, w₀] at habs_le ⊢; linarith
      have hg_ge : 0 ≤ g_abs w₀ := hg_nonneg w₀
      have hg_lt : g_abs w₀ < 2 * s2RndEps := by dsimp [g_abs, w₀] at habs_le ⊢; linarith
      obtain ⟨hc0, hc1, hc2⟩ := hG_C29 θ (by rw [heps_val] at hs_lo; linarith)
        (by rw [heps_val] at hA; linarith)
      have hOpen : IsOpen (s47 ⁻¹' Set.Ioo (57 / 2 : ℝ) (59 / 2)) :=
        isOpen_Ioo.preimage hS47_sm.continuous
      have hMem : θ ∈ s47 ⁻¹' Set.Ioo (57 / 2 : ℝ) (59 / 2) :=
        ⟨by rw [heps_val] at hs_lo; linarith, by rw [heps_val] at hA; linarith⟩
      have hEv : (fun u => (G u) 2) =ᶠ[nhds θ] (fun u => 1 / 8 - h_abs (s47 u - 29) / 16) := by
        filter_upwards [hOpen.mem_nhds hMem] with u hu
        exact (hG_C29 u hu.1 hu.2).2.2
      let tau := symmStep ((w₀ + s2RndEps) / (2 * s2RndEps))
      have htau_pos : 0 < tau :=
        hSymm_pos _ (div_pos (by dsimp [w₀]; linarith) (by positivity))
      have hd_in : HasDerivAt (fun u => s47 u - 29) (deriv s47 θ) θ :=
        (hSmDeriv hS47_sm θ).sub_const 29
      have hd_h : HasDerivAt (fun u => h_abs (s47 u - 29)) (2 * tau * deriv s47 θ) θ :=
        hHasDerivCongr (hComp1D hd_in (hh_deriv (s47 θ - 29)))
          (fun _ => rfl) (by dsimp [tau, w₀])
      have hd_z : HasDerivAt (fun u => 1 / 8 - h_abs (s47 u - 29) / 16)
          (-(1 / 8 : ℝ) * tau * deriv s47 θ) θ :=
        hHasDerivCongr ((hasDerivAt_const θ (1 / 8 : ℝ)).sub (hd_h.div_const 16))
          (fun _ => rfl) (by ring)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hc0]; linarith
      · rw [hc0]; rw [heps_val] at hh_le; linarith
      · rw [hc1]; linarith
      · rw [hc1]; rw [heps_val] at hg_lt; linarith
      · rw [hc2]; rw [heps_val] at hh_le; linarith
      · rw [hc2]; linarith
      · rw [hEv.deriv_eq, hd_z.deriv]
        have hdpos : 0 < deriv s47 θ := hS47_dpos θ
        have hpos : 0 < (1 / 8 : ℝ) * tau * deriv s47 θ := by positivity
        linarith only [hpos]
    · push_neg at hA
      by_cases hB : s47 θ < 30 - s2RndEps
      · obtain ⟨hc0, hc1, hc2⟩ := hG_E29 θ hA hB
        have hOpen : IsOpen (s47 ⁻¹' Set.Ioo (29 + s2RndEps) (30 - s2RndEps)) :=
          isOpen_Ioo.preimage hS47_sm.continuous
        have hEv : (fun u => (G u) 2) =ᶠ[nhds θ] (fun u => (30 - s47 u) / 8) := by
          filter_upwards [hOpen.mem_nhds ⟨hA, hB⟩] with u hu
          exact (hG_E29 u hu.1 hu.2).2.2
        have hd_z : HasDerivAt (fun u => (30 - s47 u) / 8) (-deriv s47 θ / 8) θ :=
          hHasDerivCongr
            (((hasDerivAt_const θ (30 : ℝ)).sub (hSmDeriv hS47_sm θ)).div_const 8)
            (fun _ => rfl) (by ring)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc0]; rw [heps_val] at hA; linarith
        · rw [hc0]; rw [heps_val] at hB; linarith
        · rw [hc1]; norm_num
        · rw [hc1]; norm_num
        · rw [hc2]; rw [heps_val] at hB; linarith
        · rw [hc2]; rw [heps_val] at hA; linarith
        · rw [hEv.deriv_eq, hd_z.deriv]
          have hdpos : 0 < deriv s47 θ := hS47_dpos θ
          linarith only [hdpos]
      · push_neg at hB
        let w₀ := s47 θ - 30
        have hw_abs : |w₀| ≤ s2RndEps :=
          abs_le.mpr ⟨by dsimp [w₀]; linarith, by dsimp [w₀]; linarith⟩
        have habs_le : smoothAbs s2RndEps w₀ ≤ s2RndEps := hAbs_hi w₀ hw_abs
        have habs_ge : 0 ≤ smoothAbs s2RndEps w₀ := le_trans (abs_nonneg w₀) (hAbs_lo w₀)
        have hh_ge : 0 ≤ h_abs w₀ := hh_nonneg w₀
        have hh_lt : h_abs w₀ < 2 * s2RndEps := by dsimp [h_abs, w₀] at habs_le ⊢; linarith
        have hg_gt : 0 < g_abs w₀ := hg_pos w₀ (by dsimp [w₀]; linarith)
        have hg_le : g_abs w₀ ≤ 2 * s2RndEps := by dsimp [g_abs, w₀] at habs_le ⊢; linarith
        obtain ⟨hc0, hc1, hc2⟩ := hG_C30 θ (by rw [heps_val] at hB; linarith)
          (by rw [heps_val] at hs_hi; linarith)
        have hOpen : IsOpen (s47 ⁻¹' Set.Ioo (59 / 2 : ℝ) (61 / 2)) :=
          isOpen_Ioo.preimage hS47_sm.continuous
        have hMem : θ ∈ s47 ⁻¹' Set.Ioo (59 / 2 : ℝ) (61 / 2) :=
          ⟨by rw [heps_val] at hB; linarith, by rw [heps_val] at hs_hi; linarith⟩
        have hEv : (fun u => (G u) 2) =ᶠ[nhds θ] (fun u => g_abs (s47 u - 30) / 16) := by
          filter_upwards [hOpen.mem_nhds hMem] with u hu
          exact (hG_C30 u hu.1 hu.2).2.2
        let tau := symmStep ((s2RndEps - w₀) / (2 * s2RndEps))
        have htau_pos : 0 < tau :=
          hSymm_pos _ (div_pos (by dsimp [w₀]; linarith) (by positivity))
        have hd_in : HasDerivAt (fun u => s47 u - 30) (deriv s47 θ) θ :=
          (hSmDeriv hS47_sm θ).sub_const 30
        have hd_g : HasDerivAt (fun u => g_abs (s47 u - 30)) (-2 * tau * deriv s47 θ) θ :=
          hHasDerivCongr (hComp1D hd_in (hg_deriv (s47 θ - 30)))
            (fun _ => rfl) (by dsimp [tau, w₀])
        have hd_z : HasDerivAt (fun u => g_abs (s47 u - 30) / 16)
            (-(1 / 8 : ℝ) * tau * deriv s47 θ) θ :=
          hHasDerivCongr (hd_g.div_const 16) (fun _ => rfl) (by ring)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc0]; rw [heps_val] at habs_le; linarith
        · rw [hc0]; linarith
        · rw [hc1]; linarith
        · rw [hc1]; rw [heps_val] at hh_lt; linarith
        · rw [hc2]; linarith
        · rw [hc2]; rw [heps_val] at hg_le; linarith
        · rw [hEv.deriv_eq, hd_z.deriv]
          have hdpos : 0 < deriv s47 θ := hS47_dpos θ
          have hpos : 0 < (1 / 8 : ℝ) * tau * deriv s47 θ := by positivity
          linarith only [hpos]

  
  have hFloor0 : ∀ u ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      u - 2 * Real.pi * (Int.floor (u / (2 * Real.pi)) : ℝ) = u := by
    intro u hu
    have hfl : Int.floor (u / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
      exact ⟨le_of_lt (div_pos hu.1 h2pi), (div_lt_one h2pi).mpr hu.2⟩
    rw [hfl, Int.cast_zero, mul_zero, sub_zero]

  have hSub_line : ∀ σ : ℝ,
      let s31 := (31 : ℝ) * σ / (2 * Real.pi)
      29 + s2RndEps < s31 → s31 < 63 / 2 →
      (smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) σ) 0 = 11 / 16 ∧
      (smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) σ) 1 = (31 - s31) / 64 ∧
      (smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) σ) 2 = 1 / 8 := by
    have hLen_subQ : slide2SubdivQ64.length = 31 := by decide
    have hLen_sub : slide2SubdivVerts.length = 31 := by
      unfold slide2SubdivVerts; rw [List.length_map, hLen_subQ]
    have hsub0 : slide2SubdivVerts[0]'(by omega) = q64ToR3 (44, 0, 8) := by
      unfold slide2SubdivVerts; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : slide2SubdivQ64[0]'(by decide) = (44, 0, 8))
    have hsub1 : slide2SubdivVerts[1]'(by omega) = q64ToR3 (44, -1, 8) := by
      unfold slide2SubdivVerts; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : slide2SubdivQ64[1]'(by decide) = (44, -1, 8))
    have hsub29 : slide2SubdivVerts[29]'(by omega) = q64ToR3 (44, 2, 8) := by
      unfold slide2SubdivVerts; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : slide2SubdivQ64[29]'(by decide) = (44, 2, 8))
    have hsub30 : slide2SubdivVerts[30]'(by omega) = q64ToR3 (44, 1, 8) := by
      unfold slide2SubdivVerts; rw [List.getElem_map]
      exact congrArg q64ToR3 (by decide : slide2SubdivQ64[30]'(by decide) = (44, 1, 8))
    intro σ s31 hlo hhi
    by_cases h1 : s31 < 59 / 2
    · have heq := hSCR_edge slide2SubdivVerts 31 (by decide) hLen_sub σ s31 29 (by decide)
        (by omega) (by omega) rfl (by norm_num at hlo ⊢; exact hlo)
        (by rw [heps_val]; norm_num; linarith)
      rw [hsub29, hsub30] at heq
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg (fun p : R3 => p 0) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_0] at h0
        linarith
      · have h1' := congrArg (fun p : R3 => p 1) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_1] at h1'
        linarith
      · have h2 := congrArg (fun p : R3 => p 2) heq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_2] at h2
        linarith
    · push_neg at h1
      by_cases h2 : s31 < 61 / 2
      · have heq := hSCR_local slide2SubdivVerts 31 (by decide) hLen_sub σ s31 30 29 30 0
          (by omega) (by omega) (by omega) rfl
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num) (by norm_num) (by norm_num)
        rw [hsub29, hsub30, hsub0] at heq
        refine ⟨?_, ?_, ?_⟩
        · have c0 := congrArg (fun p : R3 => p 0) heq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_0] at c0
          rw [c0]; push_cast; ring
        · have c1 := congrArg (fun p : R3 => p 1) heq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_1] at c1
          rw [c1]; push_cast; ring
        · have c2 := congrArg (fun p : R3 => p 2) heq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_2] at c2
          rw [c2]; push_cast; ring
      · push_neg at h2
        have heq := hSCR_local slide2SubdivVerts 31 (by decide) hLen_sub σ s31 31 30 0 1
          (by omega) (by omega) (by omega) rfl
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num) (by norm_num) (by norm_num)
        rw [hsub30, hsub0, hsub1] at heq
        refine ⟨?_, ?_, ?_⟩
        · have c0 := congrArg (fun p : R3 => p 0) heq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_0] at c0
          rw [c0]; push_cast; ring
        · have c1 := congrArg (fun p : R3 => p 1) heq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_1] at c1
          rw [c1]; push_cast; ring
        · have c2 := congrArg (fun p : R3 => p 2) heq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq64_2] at c2
          rw [c2]; push_cast; ring

  have hSig1_p := hSig_props δ₁ hδ₁_pos hδ₁_le
  have hSig1_rcol : ∀ u ∈ Set.Icc (7 * Real.pi / 16) (Real.pi / 2),
      slide2SigmaAux δ₁ u = 2 * Real.pi - δ₁ + (2 / Real.pi) * δ₁ * (u - Real.pi / 2) :=
    hSig1_p.2.2.2.2.1
  have hSig1_bd : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      δ₁ ≤ slide2SigmaAux δ₁ u ∧ slide2SigmaAux δ₁ u ≤ 2 * Real.pi - δ₁ ∧
      (2 / Real.pi) * δ₁ ≤ deriv (slide2SigmaAux δ₁) u :=
    hSig1_p.2.2.2.2.2
  have hSig1_mono : StrictMonoOn (slide2SigmaAux δ₁) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hSig1_sm.continuous.continuousOn
    intro u hu
    have hd := (hSig1_bd u (interior_subset hu)).2.2
    have hpos : 0 < (2 / Real.pi) * δ₁ := by positivity
    linarith
  let s31_fn : ℝ → ℝ := fun u => (31 / (2 * Real.pi)) * slide2SigmaAux δ₁ u
  have hs31_sm : ContDiff ℝ (⊤ : ℕ∞) s31_fn := contDiff_const.mul hSig1_sm
  have hs31_193 : s31_fn (193 * s2RndQ) = s2RndS47At r_tube (193 * s2RndQ) + 1 := by
    dsimp [s31_fn, δ₁]; unfold s2RndS47At; ring
  have hs31_Q1_range : ∀ u ∈ Set.Icc (193 * s2RndQ) (Real.pi / 2),
      29 + s2RndEps < s31_fn u ∧ s31_fn u < 63 / 2 := by
    intro u hu
    have h193_Icc : 193 * s2RndQ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hu.1], hu.2⟩
    have hsig_ge : slide2SigmaAux δ₁ (193 * s2RndQ) ≤ slide2SigmaAux δ₁ u :=
      hSig1_mono.monotoneOn h193_Icc hu_Icc hu.1
    have hsig_le : slide2SigmaAux δ₁ u ≤ 2 * Real.pi - δ₁ := (hSig1_bd u hu_Icc).2.1
    have hc_pos : (0 : ℝ) < 31 / (2 * Real.pi) := by positivity
    have hlo : s31_fn (193 * s2RndQ) ≤ s31_fn u :=
      mul_le_mul_of_nonneg_left hsig_ge (le_of_lt hc_pos)
    have hhi : s31_fn u ≤ (31 / (2 * Real.pi)) * (2 * Real.pi - δ₁) :=
      mul_le_mul_of_nonneg_left hsig_le (le_of_lt hc_pos)
    have hhi_eq : (31 / (2 * Real.pi)) * (2 * Real.pi - δ₁) = 31 - 48 * r_tube := by
      rw [hδ₁_eq]; field_simp [hpi_ne]; ring
    exact ⟨by linarith [hs31_193, hS47_193_lo], by linarith⟩

  have hKstd_Q1_val : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      K_std.curve u = smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) (slide2SigmaAux δ₁ u) := by
    intro u hu
    rw [hK_std]
    unfold slide2StdCurve
    rw [hFloor0 u ⟨hu.1, by linarith [hu.2]⟩, if_pos (le_of_lt hu.2)]
  have hKstd_pi2_val : K_std.curve (Real.pi / 2) =
      smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) (slide2SigmaAux δ₁ (Real.pi / 2)) := by
    rw [hK_std]
    unfold slide2StdCurve
    rw [hFloor0 (Real.pi / 2) ⟨by positivity, by linarith⟩, if_pos le_rfl]

  let c1_fn : ℝ → ℝ := fun s => slide2ChiInt (16 * slide2VStd s + 10)
  let c2_fn : ℝ → ℝ := fun s => slide2ChiInt (slide2VStd s + 1 / 2)
  let R1_fn : ℝ → ℝ := fun s => (11 / 16 : ℝ) + 8 * r_tube * (slide2VStd s + 3 / 4)
  let R2_fn : ℝ → ℝ := fun s => (3 / 4 : ℝ) - 8 * r_tube * (1 - slide2VStd s)
  let Rv_fn : ℝ → ℝ := fun s => (1 - c2_fn s) * R1_fn s + c2_fn s * R2_fn s
  let w_fn : ℝ → ℝ := fun s => -r_tube * slide2UStd s
  let Yq2_fn : ℝ → ℝ := fun s =>
    (1 - c1_fn s) * ((3 / 4 : ℝ) * w_fn s) + c1_fn s * (Rv_fn s * Real.sin (w_fn s))
  let s_of_u : ℝ → ℝ := fun u => -1 + (4 / Real.pi) * (u - Real.pi / 2)

  have hKstd_Q2 : ∀ u ∈ Set.Ioo (Real.pi / 2) Real.pi,
      let s := s_of_u u
      (K_std.curve u) 0 = (1 - c1_fn s) * Rv_fn s + c1_fn s * Rv_fn s * Real.cos (w_fn s) ∧
      (K_std.curve u) 1 = Yq2_fn s ∧
      (K_std.curve u) 2 = (1 / 8 : ℝ) * (1 - c2_fn s) := by
    intro u hu s
    have hcurve : K_std.curve u =
        slide2BetaBox r_tube (slide2UStd s, (slide2VStd s, 0)) := by
      rw [hK_std]
      unfold slide2StdCurve
      rw [hFloor0 u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        if_neg (not_le.mpr hu.1), if_pos (le_of_lt hu.2)]
    rw [hcurve]
    unfold slide2BetaBox
    dsimp only []
    have hw_neg : r_tube * slide2UStd s = -w_fn s := by dsimp [w_fn]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hmk0, hw_neg, Real.cos_neg]; dsimp [Rv_fn, R1_fn, R2_fn, c1_fn, c2_fn]; ring
    · rw [hmk1, hw_neg, Real.sin_neg]; dsimp [Yq2_fn, Rv_fn, R1_fn, R2_fn, c1_fn, c2_fn, w_fn]; ring
    · rw [hmk2]; dsimp [c2_fn]; ring

  have hK_193_y : (K_std.curve (193 * s2RndQ)) 1 = s2RndYLim r_tube := by
    rw [hKstd_Q1_val (193 * s2RndQ) ⟨by linarith, by linarith⟩]
    have hsub := hSub_line (slide2SigmaAux δ₁ (193 * s2RndQ))
      (by have := (hs31_Q1_range (193 * s2RndQ) ⟨le_rfl, by linarith⟩).1; dsimp [s31_fn] at this; linarith [show 31 * slide2SigmaAux δ₁ (193 * s2RndQ) / (2 * Real.pi) = (31 / (2 * Real.pi)) * slide2SigmaAux δ₁ (193 * s2RndQ) by ring])
      (by have := (hs31_Q1_range (193 * s2RndQ) ⟨le_rfl, by linarith⟩).2; dsimp [s31_fn] at this; linarith [show 31 * slide2SigmaAux δ₁ (193 * s2RndQ) / (2 * Real.pi) = (31 / (2 * Real.pi)) * slide2SigmaAux δ₁ (193 * s2RndQ) by ring])
    rw [hsub.2.1]
    unfold s2RndYLim
    have heq31 : (31 : ℝ) * slide2SigmaAux δ₁ (193 * s2RndQ) / (2 * Real.pi) = s31_fn (193 * s2RndQ) := by
      dsimp [s31_fn]; ring
    rw [heq31, hs31_193]
    ring

  have hK_352_ypos : 0 < (K_std.curve (11 * Real.pi / 16)) 1 := by
    have hmem : 11 * Real.pi / 16 ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by linarith, by linarith⟩
    rw [(hKstd_Q2 (11 * Real.pi / 16) hmem).2.1]
    have hs_eq : s_of_u (11 * Real.pi / 16) = -1 / 4 := by
      dsimp [s_of_u]; field_simp [hpi_ne]; ring
    rw [hs_eq]
    dsimp [Yq2_fn]
    have hc1_eq : c1_fn (-1 / 4) = 1 := by
      dsimp [c1_fn]; rw [hV_m14]; exact hChi_ge1 _ (by norm_num)
    have hc2_eq : c2_fn (-1 / 4) = 0 := by
      dsimp [c2_fn]; rw [hV_m14]; exact hChi_le0 _ (by norm_num)
    have hu_bd := hU_bd (-1 / 4) ⟨by norm_num, by norm_num⟩
    have hw_pos : 0 < w_fn (-1 / 4) := by
      dsimp [w_fn]
      exact mul_pos_of_neg_of_neg (by linarith only [hr_pos]) (by linarith only [hu_bd.2])
    have hw_hi : w_fn (-1 / 4) ≤ r_tube := by
      dsimp [w_fn]
      have : r_tube * (-1 - slide2UStd (-1 / 4)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr_pos) (by linarith only [hu_bd.1])
      linarith only [this]
    have hw_lt_pi : w_fn (-1 / 4) < Real.pi := by linarith only [hw_hi, hr_le, hpi_gt3]
    have hsin_pos : 0 < Real.sin (w_fn (-1 / 4)) := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt_pi
    have hRv_pos : 0 < Rv_fn (-1 / 4) := by
      dsimp [Rv_fn, R1_fn]; rw [hc2_eq, hV_m14]; linarith only [hr_pos]
    rw [hc1_eq]
    have hp : 0 < Rv_fn (-1 / 4) * Real.sin (w_fn (-1 / 4)) := mul_pos hRv_pos hsin_pos
    linarith only [hp]

  have hK_N1 : ∀ θ ∈ Set.Icc (193 * s2RndQ) (11 * Real.pi / 16),
      87 / 128 ≤ (K_std.curve θ) 0 ∧ (K_std.curve θ) 0 ≤ 45 / 64 ∧
      (K_std.curve θ) 2 = 1 / 8 ∧
      deriv (fun u => (K_std.curve u) 1) θ < 0 := by
    intro θ hθ
    by_cases hq1 : θ ≤ Real.pi / 2
    · 
      have hs31_eq : ∀ u : ℝ, (31 : ℝ) * slide2SigmaAux δ₁ u / (2 * Real.pi) = s31_fn u := by
        intro u; dsimp [s31_fn]; ring
      have hValQ1 : ∀ u ∈ Set.Icc (193 * s2RndQ) (Real.pi / 2),
          (K_std.curve u) 0 = 11 / 16 ∧
          (K_std.curve u) 1 = (31 - s31_fn u) / 64 ∧
          (K_std.curve u) 2 = 1 / 8 := by
        intro u hu
        have hscr_u : K_std.curve u =
            smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) (slide2SigmaAux δ₁ u) := by
          rcases lt_or_eq_of_le hu.2 with hlt | rfl
          · exact hKstd_Q1_val u ⟨by linarith [hu.1], hlt⟩
          · exact hKstd_pi2_val
        rw [hscr_u]
        have hrng := hs31_Q1_range u hu
        have hsub := hSub_line (slide2SigmaAux δ₁ u) (by rw [hs31_eq]; exact hrng.1)
          (by rw [hs31_eq]; exact hrng.2)
        rw [hs31_eq] at hsub
        exact hsub
      obtain ⟨hc0, _, hc2⟩ := hValQ1 θ ⟨hθ.1, hq1⟩
      refine ⟨by rw [hc0]; norm_num, by rw [hc0]; norm_num, hc2, ?_⟩
      rcases lt_or_eq_of_le hq1 with hlt_pi2 | rfl
      · 
        let U_open : Set ℝ := Set.Ioo (0 : ℝ) (Real.pi / 2) ∩
          (s31_fn ⁻¹' Set.Ioo (29 + s2RndEps) (63 / 2))
        have hU_open : IsOpen U_open :=
          isOpen_Ioo.inter (isOpen_Ioo.preimage hs31_sm.continuous)
        have hθ_U : θ ∈ U_open :=
          ⟨⟨by linarith [hθ.1], hlt_pi2⟩, hs31_Q1_range θ ⟨hθ.1, hq1⟩⟩
        have hEv : (fun u => (K_std.curve u) 1) =ᶠ[nhds θ] (fun u => (31 - s31_fn u) / 64) := by
          filter_upwards [hU_open.mem_nhds hθ_U] with u hu
          rw [hKstd_Q1_val u hu.1]
          have hsub := hSub_line (slide2SigmaAux δ₁ u) (by rw [hs31_eq]; exact hu.2.1)
            (by rw [hs31_eq]; exact hu.2.2)
          rw [hs31_eq] at hsub
          exact hsub.2.1
        have hd_sig := hSmDeriv hSig1_sm θ
        have hd_y : HasDerivAt (fun u => (31 - s31_fn u) / 64)
            (-(31 / (128 * Real.pi)) * deriv (slide2SigmaAux δ₁) θ) θ :=
          hHasDerivCongr
            (((hasDerivAt_const θ (31 : ℝ)).sub
              (hd_sig.const_mul (31 / (2 * Real.pi)))).div_const 64)
            (fun _ => rfl) (by ring)
        rw [hEv.deriv_eq, hd_y.deriv]
        have hsig_dpos : (2 / Real.pi) * δ₁ ≤ deriv (slide2SigmaAux δ₁) θ :=
          (hSig1_bd θ ⟨by linarith [hθ.1], le_of_lt hlt_pi2⟩).2.2
        have hc1_pos : (0 : ℝ) < 31 / (128 * Real.pi) := by positivity
        have hc2_pos : (0 : ℝ) < (2 / Real.pi) * δ₁ := by positivity
        have hprod_pos : 0 < (31 / (128 * Real.pi)) * deriv (slide2SigmaAux δ₁) θ :=
          mul_pos hc1_pos (lt_of_lt_of_le hc2_pos hsig_dpos)
        linarith only [hprod_pos]
      · 
        have hEv : (fun u => (K_std.curve u) 1) =ᶠ[nhds (Real.pi / 2)]
            (fun u => (3 / 4 : ℝ) * r_tube - (3 / (2 * Real.pi)) * r_tube * (u - Real.pi / 2)) := by
          filter_upwards [isOpen_Ioo.mem_nhds
            (show Real.pi / 2 ∈ Set.Ioo (7 * Real.pi / 16) (9 * Real.pi / 16) from
              ⟨by linarith, by linarith⟩)] with u hu
          by_cases hle : u ≤ Real.pi / 2
          · rw [(hValQ1 u ⟨by linarith [hu.1], hle⟩).2.1]
            dsimp [s31_fn]
            rw [hSig1_rcol u ⟨le_of_lt hu.1, hle⟩, hδ₁_eq]
            field_simp [hpi_ne]
            ring
          · push_neg at hle
            rw [(hKstd_Q2 u ⟨hle, by linarith [hu.2]⟩).2.1]
            have hs_mem : s_of_u u ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
              dsimp [s_of_u]
              constructor
              · have : 0 ≤ (4 / Real.pi) * (u - Real.pi / 2) :=
                  mul_nonneg (by positivity) (by linarith)
                linarith
              · have hlt_u : u - Real.pi / 2 < Real.pi / 16 := by linarith [hu.2]
                have hmul : (4 / Real.pi) * (u - Real.pi / 2) < (4 / Real.pi) * (Real.pi / 16) :=
                  mul_lt_mul_of_pos_left hlt_u (by positivity)
                have hsimp : (4 / Real.pi) * (Real.pi / 16) = 1 / 4 := by field_simp [hpi_ne]; ring
                linarith
            obtain ⟨hv_eq, hu_eq⟩ := hUV_left (s_of_u u) hs_mem
            dsimp [Yq2_fn, c1_fn, w_fn]
            rw [hv_eq, hChi_le0 _ (by norm_num), hu_eq]
            dsimp [s_of_u]
            field_simp [hpi_ne]
            ring
        have hd_seam : HasDerivAt
            (fun u => (3 / 4 : ℝ) * r_tube - (3 / (2 * Real.pi)) * r_tube * (u - Real.pi / 2))
            (-(3 / (2 * Real.pi)) * r_tube) (Real.pi / 2) :=
          hHasDerivCongr
            ((hasDerivAt_const (Real.pi / 2) ((3 / 4 : ℝ) * r_tube)).sub
              (((hasDerivAt_id (Real.pi / 2)).sub_const (Real.pi / 2)).const_mul
                ((3 / (2 * Real.pi)) * r_tube)))
            (fun _ => rfl) (by ring)
        rw [hEv.deriv_eq, hd_seam.deriv]
        have hpos : 0 < (3 / (2 * Real.pi)) * r_tube := by positivity
        linarith only [hpos]
    · 
      push_neg at hq1
      have hθ_Q2 : θ ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨hq1, by linarith [hθ.2]⟩
      obtain ⟨hc0_eq, _, hc2_eq⟩ := hKstd_Q2 θ hθ_Q2
      let s₀ : ℝ := s_of_u θ
      have hs₀_Icc : s₀ ∈ Set.Icc (-1 : ℝ) (-1 / 4) := by
        dsimp [s₀, s_of_u]
        constructor
        · have : 0 < (4 / Real.pi) * (θ - Real.pi / 2) := mul_pos (by positivity) (by linarith)
          linarith
        · have hle_u : θ - Real.pi / 2 ≤ 3 * Real.pi / 16 := by linarith [hθ.2]
          have hmul : (4 / Real.pi) * (θ - Real.pi / 2) ≤ (4 / Real.pi) * (3 * Real.pi / 16) :=
            mul_le_mul_of_nonneg_left hle_u (by positivity)
          have hsimp : (4 / Real.pi) * (3 * Real.pi / 16) = 3 / 4 := by field_simp [hpi_ne]; ring
          linarith
      obtain ⟨hv_lo, hv_hi, hu'_lo, hv'_lo, hv'_hi⟩ := hV_left_bd s₀ hs₀_Icc
      have hu_bd := hU_bd s₀ ⟨hs₀_Icc.1, by linarith [hs₀_Icc.2]⟩
      have hc2_0 : c2_fn s₀ = 0 := hChi_le0 _ (by linarith only [hv_hi])
      have hc1_bd : 0 ≤ c1_fn s₀ ∧ c1_fn s₀ ≤ 1 := hChi_Icc _
      have hRv_eq : Rv_fn s₀ = R1_fn s₀ := by dsimp [Rv_fn]; rw [hc2_0]; ring
      have hw_pos : 0 < w_fn s₀ := by
        dsimp [w_fn]
        exact mul_pos_of_neg_of_neg (by linarith only [hr_pos]) (by linarith only [hu_bd.2])
      have hw_hi : w_fn s₀ ≤ r_tube := by
        dsimp [w_fn]
        have : r_tube * (-1 - slide2UStd s₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr_pos) (by linarith only [hu_bd.1])
        linarith only [this]
      have hw_lt_pi : w_fn s₀ < Real.pi := by linarith only [hw_hi, hr_le, hpi_gt3]
      have hsin_pos : 0 < Real.sin (w_fn s₀) := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt_pi
      have hsin_le : Real.sin (w_fn s₀) ≤ w_fn s₀ := Real.sin_le (le_of_lt hw_pos)
      obtain ⟨halg_xlo, halg_xhi, halg_dy⟩ := hAlg_Q2_N1
        r_tube (slide2UStd s₀) (slide2VStd s₀) (deriv slide2UStd s₀) (deriv slide2VStd s₀)
        (c1_fn s₀) (deriv slide2ChiInt (16 * slide2VStd s₀ + 10))
        (Real.cos (w_fn s₀)) (Real.sin (w_fn s₀))
        hr_pos hr_le hu_bd.1 hu_bd.2 hv_lo hv_hi hu'_lo hv'_lo hv'_hi
        hc1_bd.1 hc1_bd.2 (hChi_dbd _).1
        (Real.one_sub_sq_div_two_le_cos (x := w_fn s₀)) (Real.cos_le_one _)
        hsin_pos hsin_le
      refine ⟨?_, ?_, by rw [hc2_eq]; change (1 / 8 : ℝ) * (1 - c2_fn s₀) = 1 / 8; rw [hc2_0]; ring, ?_⟩
      · rw [hc0_eq]
        change 87 / 128 ≤ (1 - c1_fn s₀) * Rv_fn s₀ + c1_fn s₀ * Rv_fn s₀ * Real.cos (w_fn s₀)
        rw [hRv_eq]
        exact halg_xlo
      · rw [hc0_eq]
        change (1 - c1_fn s₀) * Rv_fn s₀ + c1_fn s₀ * Rv_fn s₀ * Real.cos (w_fn s₀) ≤ 45 / 64
        rw [hRv_eq]
        exact halg_xhi
      · 
        have hEv : (fun u => (K_std.curve u) 1) =ᶠ[nhds θ] (fun u => Yq2_fn (s_of_u u)) := by
          filter_upwards [isOpen_Ioo.mem_nhds hθ_Q2] with u hu
          exact (hKstd_Q2 u hu).2.1
        have hd_U := hSmDeriv hU_sm s₀
        have hd_V := hSmDeriv hV_sm s₀
        have hd_16V : HasDerivAt (fun s => 16 * slide2VStd s + 10) (16 * deriv slide2VStd s₀) s₀ :=
          (hd_V.const_mul 16).add_const 10
        have hd_c1 : HasDerivAt c1_fn
            (16 * deriv slide2VStd s₀ * deriv slide2ChiInt (16 * slide2VStd s₀ + 10)) s₀ :=
          hHasDerivCongr
            (hComp1D hd_16V (hSmDeriv hChi_sm (16 * slide2VStd s₀ + 10)))
            (fun _ => rfl) (by ring)
        have hd_Vp : HasDerivAt (fun s => slide2VStd s + 1 / 2) (deriv slide2VStd s₀) s₀ :=
          hd_V.add_const (1 / 2)
        have hd_c2 : HasDerivAt c2_fn 0 s₀ :=
          hHasDerivCongr
            (hComp1D hd_Vp (hSmDeriv hChi_sm (slide2VStd s₀ + 1 / 2)))
            (fun _ => rfl) (by rw [hChi_deriv_le0 _ (by linarith only [hv_hi]), zero_mul])
        have hd_R1 : HasDerivAt R1_fn (8 * r_tube * deriv slide2VStd s₀) s₀ :=
          hHasDerivCongr
            ((hasDerivAt_const s₀ (11 / 16 : ℝ)).add
              ((hd_V.add_const (3 / 4)).const_mul (8 * r_tube)))
            (fun _ => rfl) (by ring)
        have hd_R2 : HasDerivAt R2_fn (8 * r_tube * deriv slide2VStd s₀) s₀ :=
          hHasDerivCongr
            ((hasDerivAt_const s₀ (3 / 4 : ℝ)).sub
              (((hasDerivAt_const s₀ (1 : ℝ)).sub hd_V).const_mul (8 * r_tube)))
            (fun _ => rfl) (by ring)
        have hd_Rv : HasDerivAt Rv_fn (8 * r_tube * deriv slide2VStd s₀) s₀ :=
          hHasDerivCongr
            ((((hasDerivAt_const s₀ (1 : ℝ)).sub hd_c2).mul hd_R1).add (hd_c2.mul hd_R2))
            (fun _ => rfl) (by simp only [Pi.sub_apply]; rw [hc2_0]; ring)
        have hd_w : HasDerivAt w_fn (-r_tube * deriv slide2UStd s₀) s₀ :=
          hd_U.const_mul (-r_tube)
        have hd_sin_w : HasDerivAt (fun s => Real.sin (w_fn s))
            (Real.cos (w_fn s₀) * (-r_tube * deriv slide2UStd s₀)) s₀ :=
          hComp1D hd_w (Real.hasDerivAt_sin (w_fn s₀))
        let dY_s₀ : ℝ :=
          -(16 * deriv slide2VStd s₀ * deriv slide2ChiInt (16 * slide2VStd s₀ + 10)) *
              ((3 / 4 : ℝ) * w_fn s₀ - Rv_fn s₀ * Real.sin (w_fn s₀)) +
            ((1 - c1_fn s₀) * (3 / 4 : ℝ) + c1_fn s₀ * Rv_fn s₀ * Real.cos (w_fn s₀)) *
              (-r_tube * deriv slide2UStd s₀) +
            c1_fn s₀ * (8 * r_tube * deriv slide2VStd s₀) * Real.sin (w_fn s₀)
        have hd_Yq2 : HasDerivAt Yq2_fn dY_s₀ s₀ :=
          hHasDerivCongr
            ((((hasDerivAt_const s₀ (1 : ℝ)).sub hd_c1).mul (hd_w.const_mul (3 / 4))).add
              (hd_c1.mul (hd_Rv.mul hd_sin_w)))
            (fun _ => rfl) (by simp only [Pi.sub_apply]; dsimp [dY_s₀]; ring)
        have hd_s_u : HasDerivAt s_of_u (4 / Real.pi) θ :=
          hHasDerivCongr
            ((hasDerivAt_const θ (-1 : ℝ)).add
              (((hasDerivAt_id θ).sub_const (Real.pi / 2)).const_mul (4 / Real.pi)))
            (fun _ => rfl) (by ring)
        have hd_comp : HasDerivAt (fun u => Yq2_fn (s_of_u u)) ((4 / Real.pi) * dY_s₀) θ :=
          hHasDerivCongr (hComp1D hd_s_u hd_Yq2) (fun _ => rfl) (by ring)
        have hdY_neg : dY_s₀ < 0 := by
          dsimp [dY_s₀]
          rw [hRv_eq]
          exact halg_dy
        rw [hEv.deriv_eq, hd_comp.deriv]
        exact mul_neg_of_pos_of_neg (by positivity) hdY_neg

  have hK_N2 : ∀ θ ∈ Set.Ioo (11 * Real.pi / 16) (13 * Real.pi / 16),
      87 / 128 < (K_std.curve θ) 0 ∧ (K_std.curve θ) 0 < 48 / 64 ∧
      0 < (K_std.curve θ) 1 ∧ (K_std.curve θ) 1 < 2 / 64 ∧
      0 < (K_std.curve θ) 2 ∧ (K_std.curve θ) 2 < 1 / 8 ∧
      deriv (fun u => (K_std.curve u) 2) θ < 0 := by
    intro θ hθ
    have hθ_Q2 : θ ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    obtain ⟨hc0_eq, hc1_eq, hc2_eq⟩ := hKstd_Q2 θ hθ_Q2
    let s₀ : ℝ := s_of_u θ
    have hs₀_Ioo : s₀ ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
      dsimp [s₀, s_of_u]
      constructor
      · have hgt : 3 * Real.pi / 16 < θ - Real.pi / 2 := by linarith [hθ.1]
        have hmul : (4 / Real.pi) * (3 * Real.pi / 16) < (4 / Real.pi) * (θ - Real.pi / 2) :=
          mul_lt_mul_of_pos_left hgt (by positivity)
        have hsimp : (4 / Real.pi) * (3 * Real.pi / 16) = 3 / 4 := by field_simp [hpi_ne]; ring
        linarith
      · have hlt : θ - Real.pi / 2 < 5 * Real.pi / 16 := by linarith [hθ.2]
        have hmul : (4 / Real.pi) * (θ - Real.pi / 2) < (4 / Real.pi) * (5 * Real.pi / 16) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        have hsimp : (4 / Real.pi) * (5 * Real.pi / 16) = 5 / 4 := by field_simp [hpi_ne]; ring
        linarith
    obtain ⟨hv_lo, hv_hi, hv'_pos⟩ := hV_mid_bd s₀ hs₀_Ioo
    have hu_bd := hU_bd s₀ ⟨by linarith [hs₀_Ioo.1], by linarith [hs₀_Ioo.2]⟩
    have hc1_1 : c1_fn s₀ = 1 := hChi_ge1 _ (by linarith only [hv_lo])
    have hc2_Ioo : 0 < c2_fn s₀ ∧ c2_fn s₀ < 1 :=
      hChi_Ioo (slide2VStd s₀ + 1 / 2) ⟨by linarith only [hv_lo], by linarith only [hv_hi]⟩
    have hw_pos : 0 < w_fn s₀ := by
      dsimp [w_fn]
      exact mul_pos_of_neg_of_neg (by linarith only [hr_pos]) (by linarith only [hu_bd.2])
    have hw_hi : w_fn s₀ ≤ r_tube := by
      dsimp [w_fn]
      have : r_tube * (-1 - slide2UStd s₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr_pos) (by linarith only [hu_bd.1])
      linarith only [this]
    have hw_lt_pi : w_fn s₀ < Real.pi := by linarith only [hw_hi, hr_le, hpi_gt3]
    have hsin_pos : 0 < Real.sin (w_fn s₀) := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt_pi
    have hsin_le : Real.sin (w_fn s₀) ≤ w_fn s₀ := Real.sin_le (le_of_lt hw_pos)
    obtain ⟨halg_xlo, halg_xhi, halg_ylo, halg_yhi⟩ := hAlg_Q2_N2
      r_tube (slide2UStd s₀) (slide2VStd s₀) (c2_fn s₀)
      (Real.cos (w_fn s₀)) (Real.sin (w_fn s₀))
      hr_pos hr_le hu_bd.1 hu_bd.2 hv_lo hv_hi hc2_Ioo.1 hc2_Ioo.2
      (Real.one_sub_sq_div_two_le_cos (x := w_fn s₀)) (Real.cos_le_one _)
      hsin_pos hsin_le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc0_eq]; change 87 / 128 < (1 - c1_fn s₀) * Rv_fn s₀ + c1_fn s₀ * Rv_fn s₀ * Real.cos (w_fn s₀)
      rw [hc1_1, sub_self, zero_mul, zero_add, one_mul]; exact halg_xlo
    · rw [hc0_eq]; change (1 - c1_fn s₀) * Rv_fn s₀ + c1_fn s₀ * Rv_fn s₀ * Real.cos (w_fn s₀) < 48 / 64
      rw [hc1_1, sub_self, zero_mul, zero_add, one_mul]; exact halg_xhi
    · rw [hc1_eq]; dsimp [Yq2_fn]; rw [hc1_1, sub_self, zero_mul, zero_add, one_mul]; exact halg_ylo
    · rw [hc1_eq]; dsimp [Yq2_fn]; rw [hc1_1, sub_self, zero_mul, zero_add, one_mul]; exact halg_yhi
    · rw [hc2_eq]; change 0 < (1 / 8 : ℝ) * (1 - c2_fn s₀); linarith only [hc2_Ioo.2]
    · rw [hc2_eq]; change (1 / 8 : ℝ) * (1 - c2_fn s₀) < 1 / 8; linarith only [hc2_Ioo.1]
    · have hEv : (fun u => (K_std.curve u) 2) =ᶠ[nhds θ]
          (fun u => (1 / 8 : ℝ) * (1 - c2_fn (s_of_u u))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ_Q2] with u hu
        exact (hKstd_Q2 u hu).2.2
      have hd_s_u : HasDerivAt s_of_u (4 / Real.pi) θ :=
        hHasDerivCongr
          ((hasDerivAt_const θ (-1 : ℝ)).add
            (((hasDerivAt_id θ).sub_const (Real.pi / 2)).const_mul (4 / Real.pi)))
          (fun _ => rfl) (by ring)
      have hd_V := hSmDeriv hV_sm s₀
      have hd_Vp : HasDerivAt (fun s => slide2VStd s + 1 / 2) (deriv slide2VStd s₀) s₀ :=
        hd_V.add_const (1 / 2)
      have hd_c2 : HasDerivAt c2_fn
          (deriv slide2ChiInt (slide2VStd s₀ + 1 / 2) * deriv slide2VStd s₀) s₀ :=
        hComp1D hd_Vp (hSmDeriv hChi_sm (slide2VStd s₀ + 1 / 2))
      have hd_c2_u : HasDerivAt (fun u => c2_fn (s_of_u u))
          ((deriv slide2ChiInt (slide2VStd s₀ + 1 / 2) * deriv slide2VStd s₀) * (4 / Real.pi)) θ :=
        hComp1D hd_s_u hd_c2
      have hd_z : HasDerivAt (fun u => (1 / 8 : ℝ) * (1 - c2_fn (s_of_u u)))
          (-(1 / (2 * Real.pi)) * deriv slide2ChiInt (slide2VStd s₀ + 1 / 2) * deriv slide2VStd s₀) θ :=
        hHasDerivCongr
          (((hasDerivAt_const θ (1 : ℝ)).sub hd_c2_u).const_mul (1 / 8 : ℝ))
          (fun _ => rfl) (by ring)
      rw [hEv.deriv_eq, hd_z.deriv]
      have hchi_d : 0 < deriv slide2ChiInt (slide2VStd s₀ + 1 / 2) :=
        hChi_dpos _ ⟨by linarith only [hv_lo], by linarith only [hv_hi]⟩
      have hpos : 0 < (1 / (2 * Real.pi)) * deriv slide2ChiInt (slide2VStd s₀ + 1 / 2) *
          deriv slide2VStd s₀ :=
        mul_pos (mul_pos (by positivity) hchi_d) hv'_pos
      linarith only [hpos]

  
  intro t _ht
  intro P
  let lam : ℝ := symmStep t
  have hlam : 0 ≤ lam ∧ lam ≤ 1 := hSymm_Icc t
  have hConvNeg : ∀ {a b : ℝ}, a < 0 → b < 0 → (1 - lam) * a + lam * b < 0 := by
    intro a b ha hb
    by_cases h0 : lam = 0
    · rw [h0]; linarith only [ha]
    · have hpos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm h0)
      have h1 : (1 - lam) * a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hlam.2]) (le_of_lt ha)
      have h2 : lam * b < 0 := mul_neg_of_pos_of_neg hpos hb
      linarith only [h1, h2]
  have hConvPos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - lam) * a + lam * b := by
    intro a b ha hb
    by_cases h0 : lam = 0
    · rw [h0]; linarith only [ha]
    · have hpos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm h0)
      have h1 : 0 ≤ (1 - lam) * a := mul_nonneg (by linarith only [hlam.2]) (le_of_lt ha)
      have h2 : 0 < lam * b := mul_pos hpos hb
      linarith only [h1, h2]
  have hConvLt : ∀ {a b U : ℝ}, a < U → b < U → (1 - lam) * a + lam * b < U := by
    intro a b U ha hb
    have hneg := hConvNeg (sub_neg.mpr ha) (sub_neg.mpr hb)
    linarith only [hneg]
  have hConvGt : ∀ {a b L : ℝ}, L < a → L < b → L < (1 - lam) * a + lam * b := by
    intro a b L ha hb
    have hpos := hConvPos (sub_pos.mpr ha) (sub_pos.mpr hb)
    linarith only [hpos]

  have hP_sm : ContDiff ℝ (⊤ : ℕ∞) P := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun u => (1 - lam) • K_std.curve u + lam • G u)
    exact ((contDiff_const (c := 1 - lam)).smul K_std.smooth).add
      ((contDiff_const (c := lam)).smul hG_sm)
  have hP_coord : ∀ (i : Fin 3) (u : ℝ), (P u) i = (1 - lam) * (K_std.curve u) i + lam * (G u) i := by
    intro i u
    change ((1 - lam) • K_std.curve u + lam • G u) i = _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hP_deriv_coord : ∀ (i : Fin 3) (θ : ℝ),
      deriv (fun u => (P u) i) θ =
        (1 - lam) * deriv (fun u => (K_std.curve u) i) θ + lam * deriv (fun u => (G u) i) θ := by
    intro i θ
    have hfk_sm : ContDiff ℝ (⊤ : ℕ∞) (fun u => (K_std.curve u) i) :=
      (inscribedProjR3 i).contDiff.comp K_std.smooth
    have hfg_sm : ContDiff ℝ (⊤ : ℕ∞) (fun u => (G u) i) :=
      (inscribedProjR3 i).contDiff.comp hG_sm
    have hfn : (fun u => (P u) i) =
        (fun u => (1 - lam) * (K_std.curve u) i + lam * (G u) i) :=
      funext (hP_coord i)
    rw [hfn]
    exact (((hSmDeriv hfk_sm θ).const_mul (1 - lam)).add
      ((hSmDeriv hfg_sm θ).const_mul lam)).deriv
  have hPY_sm : ContDiff ℝ (⊤ : ℕ∞) (fun u => (P u) 1) :=
    (inscribedProjR3 1).contDiff.comp hP_sm
  have hPZ_sm : ContDiff ℝ (⊤ : ℕ∞) (fun u => (P u) 2) :=
    (inscribedProjR3 2).contDiff.comp hP_sm

  have hPY_deriv_N1 : ∀ θ ∈ Set.Icc (193 * s2RndQ) (11 * Real.pi / 16),
      deriv (fun u => (P u) 1) θ < 0 := by
    intro θ hθ
    rw [hP_deriv_coord 1 θ]
    exact hConvNeg (hK_N1 θ hθ).2.2.2 (hG_N1 θ hθ).2.2.2
  have hPZ_deriv_N2 : ∀ θ ∈ Set.Ioo (11 * Real.pi / 16) (13 * Real.pi / 16),
      deriv (fun u => (P u) 2) θ < 0 := by
    intro θ hθ
    rw [hP_deriv_coord 2 θ]
    exact hConvNeg (hK_N2 θ hθ).2.2.2.2.2.2 (hG_N2 θ hθ).2.2.2.2.2.2

  have hAntiY : StrictAntiOn (fun u => (P u) 1) (Set.Icc (193 * s2RndQ) (11 * Real.pi / 16)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hPY_sm.continuous.continuousOn
      (fun u hu => hPY_deriv_N1 u (interior_subset hu))
  have hAntiZ : StrictAntiOn (fun u => (P u) 2) (Set.Ioo (11 * Real.pi / 16) (13 * Real.pi / 16)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) hPZ_sm.continuous.continuousOn
      (fun u hu => hPZ_deriv_N2 u (interior_subset hu))

  have hP_193_y : (P (193 * s2RndQ)) 1 = s2RndYLim r_tube := by
    rw [hP_coord 1, hK_193_y, (hG_N1 (193 * s2RndQ) ⟨le_rfl, by linarith⟩).2.1, hs47_193_eq]
    unfold s2RndYLim
    ring
  have hYlim_hi : s2RndYLim r_tube < 2 / 64 := by
    unfold s2RndYLim; linarith only [hS47_193_lo, heps_pos]
  have hP_352_ypos : 0 < (P (11 * Real.pi / 16)) 1 := by
    rw [hP_coord 1]
    have hG_352 : 0 < (G (11 * Real.pi / 16)) 1 := by
      rw [(hG_N1 (11 * Real.pi / 16) ⟨by linarith, le_rfl⟩).2.1]
      dsimp [s47]; rw [hS47_352, heps_val]; norm_num
    exact hConvPos hK_352_ypos hG_352

  have hP_N1_z : ∀ θ ∈ Set.Icc (193 * s2RndQ) (11 * Real.pi / 16), (P θ) 2 = 1 / 8 := by
    intro θ hθ
    rw [hP_coord 2, (hK_N1 θ hθ).2.2.1, (hG_N1 θ hθ).2.2.1]
    ring

  have hN1_act : ∀ θ ∈ Set.Ioc (193 * s2RndQ) (11 * Real.pi / 16),
      P θ ∈ s2RndActEnv r_tube ∧ 0 < (P θ) 2 ∧ 0 < (P θ) 1 := by
    intro θ hθ
    have hθ_Icc : θ ∈ Set.Icc (193 * s2RndQ) (11 * Real.pi / 16) := ⟨le_of_lt hθ.1, hθ.2⟩
    have hy_lo : (P (11 * Real.pi / 16)) 1 ≤ (P θ) 1 :=
      hAntiY.antitoneOn hθ_Icc ⟨by linarith, le_rfl⟩ hθ.2
    have hy_pos : 0 < (P θ) 1 := lt_of_lt_of_le hP_352_ypos hy_lo
    have hy_lt_lim : (P θ) 1 < s2RndYLim r_tube := by
      rw [← hP_193_y]
      exact hAntiY ⟨le_rfl, by linarith⟩ hθ_Icc hθ.1
    have hy_hi : (P θ) 1 < 2 / 64 := lt_trans hy_lt_lim hYlim_hi
    obtain ⟨hk0_lo, hk0_hi, _, _⟩ := hK_N1 θ hθ_Icc
    have hg0 : (G θ) 0 = 11 / 16 := (hG_N1 θ hθ_Icc).1
    obtain ⟨hx_lo, hx_hi⟩ : 87 / 128 ≤ (P θ) 0 ∧ (P θ) 0 ≤ 45 / 64 := by
      rw [hP_coord 0, hg0]
      exact hLerpBd hlam.1 hlam.2 hk0_lo hk0_hi (by norm_num) (by norm_num)
    obtain ⟨hr_lo, hr_hi⟩ := hSqShell1 hx_lo hx_hi (le_of_lt hy_pos) (le_of_lt hy_hi)
    have hz : (P θ) 2 = 1 / 8 := hP_N1_z θ hθ_Icc
    refine ⟨⟨⟨hr_lo, hr_hi, by linarith only [hz], by linarith only [hz]⟩,
      Or.inr ⟨hz, by linarith only [hx_lo], ?_⟩⟩, by linarith only [hz], hy_pos⟩
    rw [abs_of_pos hy_pos]
    exact hy_lt_lim

  have hN2_act : ∀ θ ∈ Set.Ioo (11 * Real.pi / 16) (13 * Real.pi / 16),
      P θ ∈ s2RndActEnv r_tube ∧ 0 < (P θ) 2 ∧ (P θ) 2 < 1 / 8 ∧ 0 < (P θ) 1 := by
    intro θ hθ
    obtain ⟨hk0_lo, hk0_hi, hk1_lo, hk1_hi, hk2_lo, hk2_hi, _⟩ := hK_N2 θ hθ
    obtain ⟨hg0_lo, hg0_hi, hg1_lo, hg1_hi, hg2_lo, hg2_hi, _⟩ := hG_N2 θ hθ
    have hx_lo : 87 / 128 < (P θ) 0 := by rw [hP_coord 0]; exact hConvGt hk0_lo hg0_lo
    have hx_hi : (P θ) 0 ≤ 48 / 64 := by
      rw [hP_coord 0]
      exact (hLerpBd hlam.1 hlam.2 (le_of_lt hk0_lo) (le_of_lt hk0_hi) (le_of_lt hg0_lo) hg0_hi).2
    have hy_lo : 0 < (P θ) 1 := by rw [hP_coord 1]; exact hConvPos hk1_lo hg1_lo
    have hy_hi : (P θ) 1 < 2 / 64 := by rw [hP_coord 1]; exact hConvLt hk1_hi hg1_hi
    have hz_lo : 0 < (P θ) 2 := by rw [hP_coord 2]; exact hConvPos hk2_lo hg2_lo
    have hz_hi : (P θ) 2 < 1 / 8 := by rw [hP_coord 2]; exact hConvLt hk2_hi hg2_hi
    obtain ⟨hr_lo, hr_hi⟩ := hSqShell2 (le_of_lt hx_lo) hx_hi (le_of_lt hy_lo) (le_of_lt hy_hi)
    exact ⟨⟨⟨hr_lo, hr_hi, by linarith only [hz_lo], by linarith only [hz_hi]⟩,
      Or.inl ⟨le_of_lt hz_lo, hz_hi⟩⟩, hz_lo, hz_hi, hy_lo⟩

  refine ⟨?_, ?_, ?_⟩
  · 
    intro θ hθ h0
    by_cases h : θ ≤ 11 * Real.pi / 16
    · have hneg := hPY_deriv_N1 θ ⟨hθ.1, h⟩
      rw [← hCoordDeriv P hP_sm 1 θ, h0, PiLp.zero_apply] at hneg
      linarith only [hneg]
    · push_neg at h
      have hneg := hPZ_deriv_N2 θ ⟨h, hθ.2⟩
      rw [← hCoordDeriv P hP_sm 2 θ, h0, PiLp.zero_apply] at hneg
      linarith only [hneg]
  · 
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    by_cases h1 : θ₁ ≤ 11 * Real.pi / 16 <;> by_cases h2 : θ₂ ≤ 11 * Real.pi / 16
    · exact hAntiY.injOn ⟨le_of_lt hθ₁.1, h1⟩ ⟨le_of_lt hθ₂.1, h2⟩
        (congrArg (fun p : R3 => p 1) hEq)
    · push_neg at h2
      have hz1 := hP_N1_z θ₁ ⟨le_of_lt hθ₁.1, h1⟩
      have hz2 := (hN2_act θ₂ ⟨h2, hθ₂.2⟩).2.2.1
      have hzEq := congrArg (fun p : R3 => p 2) hEq
      linarith only [hz1, hz2, hzEq]
    · push_neg at h1
      have hz1 := (hN2_act θ₁ ⟨h1, hθ₁.2⟩).2.2.1
      have hz2 := hP_N1_z θ₂ ⟨le_of_lt hθ₂.1, h2⟩
      have hzEq := congrArg (fun p : R3 => p 2) hEq
      linarith only [hz1, hz2, hzEq]
    · push_neg at h1 h2
      exact hAntiZ.injOn ⟨h1, hθ₁.2⟩ ⟨h2, hθ₂.2⟩
        (congrArg (fun p : R3 => p 2) hEq)
  · 
    intro θ hθ
    by_cases h : θ ≤ 11 * Real.pi / 16
    · exact hN1_act θ ⟨hθ.1, h⟩
    · push_neg at h
      obtain ⟨henv, hz_pos, _, hy_pos⟩ := hN2_act θ ⟨h, hθ.2⟩
      exact ⟨henv, hz_pos, hy_pos⟩

