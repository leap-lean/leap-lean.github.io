import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_collar_matched_band_tube_geometry : ∀ (K₁ K₂ : Knot) (m₁ m₂ : ℤ) (ε : ℝ) (avoid : Set R3)
      (τ₁ τ₂ β_box : ℝ × (ℝ × ℝ) → R3) (δ₁ δ₂ : ℝ),
      (ε = 1 ∨ ε = -1) →
      IsFramedTube K₁ m₁ τ₁ →
      IsFramedTube K₂ m₂ τ₂ →
      ContDiff ℝ (⊤ : ℕ∞) β_box →
      Set.InjOn β_box openBandBox3 →
      (∀ p ∈ openBandBox3,
        let L := fderiv ℝ β_box p
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) →
      0 < δ₁ → δ₁ < Real.pi / 2 →
      0 < δ₂ → δ₂ < Real.pi / 2 →
      Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
        (τ₂ '' Set.prod Set.univ (openDisk2 1)) →
      Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) avoid →
      Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) avoid →
      Disjoint (β_box '' openBandBox3) avoid →
      Disjoint (β_box '' openBandBox3)
        (τ₂ '' Set.prod Set.univ (openDisk2 (1 / 16))) →
      (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        τ₁ (θ, w) = β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) →
      (∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
      (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
        τ₂ (ε * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε * w.2)) =
          β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) →
      (∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
        τ₂ (ε * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2)) ∉
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
      ∃ (K_sum : Knot) (τ_sum : ℝ × (ℝ × ℝ) → R3) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
        ContDiff ℝ (⊤ : ℕ∞) σ₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) σ₂ ∧
        (∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv σ₁ θ) ∧
        σ₁ 0 = δ₁ ∧
        σ₁ (Real.pi / 2) = 2 * Real.pi - δ₁ ∧
        (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv σ₂ θ) ∧
        σ₂ Real.pi = δ₂ ∧
        σ₂ (3 * Real.pi / 2) = 2 * Real.pi - δ₂ ∧
        ContDiff ℝ (⊤ : ℕ∞) γ₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) γ₂ ∧
        Set.InjOn γ₁ (Set.Icc (Real.pi / 2) Real.pi) ∧
        Set.InjOn γ₂ (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) ∧
        γ₁ (Real.pi / 2) = (-1, -3 / 4) ∧
        γ₁ Real.pi = (-1, 3 / 4) ∧
        γ₂ (3 * Real.pi / 2) = (1, 3 / 4) ∧
        γ₂ (2 * Real.pi) = (1, -3 / 4) ∧
        (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
          (γ₁ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (γ₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
        (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
          (γ₂ θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧ (γ₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
        (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
          0 < ((γ₁ θ).1 + 1) * (deriv γ₁ θ).2 - (γ₁ θ).2 * (deriv γ₁ θ).1) ∧
        (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
          0 < ((γ₂ θ).1 - 1) * (deriv γ₂ θ).2 - (γ₂ θ).2 * (deriv γ₂ θ).1) ∧
        ContDiff ℝ (⊤ : ℕ∞) τ_sum ∧
        (∀ θ w, τ_sum (θ + 2 * Real.pi, w) = τ_sum (θ, w)) ∧
        (∀ θ, τ_sum (θ, (0, 0)) = K_sum.curve θ) ∧
        Set.InjOn τ_sum (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
        (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
          let L := fderiv ℝ τ_sum (θ, w)
          0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
        (∀ w ∈ openDisk2 1,
          (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
            τ_sum (θ, w) = τ₁ (σ₁ θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
          (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
            let d := deriv γ₁ θ
            let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
            τ_sum (θ, w) =
              β_box ((γ₁ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
                ((γ₁ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
          (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
            τ_sum (θ, w) =
              τ₂ (ε * σ₂ θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2))) ∧
          (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
            let d := deriv γ₂ θ
            let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
            τ_sum (θ, w) =
              β_box ((γ₂ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
                ((γ₂ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)))) :=
by
  
  have h_s1 :
      ∃ (v₀ : ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
        1 < v₀ ∧
        v₀ * (Real.pi / 32) ≤ 1 / 6 ∧
        ContDiff ℝ (⊤ : ℕ∞) γ₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) γ₂ ∧
        (∀ θ : ℝ, (deriv γ₁ θ).1 ^ 2 + (deriv γ₁ θ).2 ^ 2 = v₀ ^ 2) ∧
        (∀ θ : ℝ, (deriv γ₂ θ).1 ^ 2 + (deriv γ₂ θ).2 ^ 2 = v₀ ^ 2) ∧
        (∀ s ∈ Set.Icc (-(Real.pi / 32)) (Real.pi / 32),
          γ₁ (Real.pi / 2 + s) = (-1 + v₀ * s, -3 / 4) ∧
          γ₁ (Real.pi + s) = (-1 - v₀ * s, 3 / 4) ∧
          γ₂ (3 * Real.pi / 2 + s) = (1 - v₀ * s, 3 / 4) ∧
          γ₂ (2 * Real.pi + s) = (1 + v₀ * s, -3 / 4)) ∧
        Set.InjOn γ₁ (Set.Icc (Real.pi / 2) Real.pi) ∧
        Set.InjOn γ₂ (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) ∧
        (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
          (γ₁ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (γ₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
        (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
          (γ₂ θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧ (γ₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
        (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
          0 < ((γ₁ θ).1 + 1) * (deriv γ₁ θ).2 - (γ₁ θ).2 * (deriv γ₁ θ).1) ∧
        (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
          0 < ((γ₂ θ).1 - 1) * (deriv γ₂ θ).2 - (γ₂ θ).2 * (deriv γ₂ θ).1) ∧
        (let ρ₁ := fun p : ℝ × ℝ =>
          ((γ₁ p.1).1 - (1 / 16) * p.2 * ((deriv γ₁ p.1).2 / v₀),
           (γ₁ p.1).2 + (1 / 16) * p.2 * ((deriv γ₁ p.1).1 / v₀))
         let ρ₂ := fun p : ℝ × ℝ =>
          ((γ₂ p.1).1 - (1 / 16) * p.2 * ((deriv γ₂ p.1).2 / v₀),
           (γ₂ p.1).2 + (1 / 16) * p.2 * ((deriv γ₂ p.1).1 / v₀))
         Set.InjOn ρ₁ (Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1)) ∧
         Set.InjOn ρ₂ (Set.prod (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) (Set.Ioo (-1 : ℝ) 1)) ∧
         (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           (ρ₁ (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-3 / 16) ∧ (ρ₁ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
         (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           (ρ₂ (θ, w₁)).1 ∈ Set.Ioo (3 / 16 : ℝ) 1 ∧ (ρ₂ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
         (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           let J := fderiv ℝ ρ₁ (θ, w₁)
           0 < (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1) ∧
         (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           let J := fderiv ℝ ρ₂ (θ, w₁)
           0 < (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hST_sm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((hST_sm.add contDiff_const).sub
        (hST_sm.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hSymm_bds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x
      have h0a := Real.smoothTransition.nonneg x
      have h0b := Real.smoothTransition.le_one x
      have h1a := Real.smoothTransition.nonneg (1 - x)
      have h1b := Real.smoothTransition.le_one (1 - x)
      unfold symmStep
      exact ⟨by linarith, by linarith⟩
    have hSymm_symm : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
      intro x
      unfold symmStep
      have h1 : 1 - (1 - x) = x := by ring
      rw [h1]
      ring
    let ω : ℝ → ℝ := fun t => symmStep (4 * t) - symmStep (4 * t - 3)
    have hω_sm : ContDiff ℝ (⊤ : ℕ∞) ω :=
      (hSymm_sm.comp (contDiff_const.mul contDiff_id)).sub
        (hSymm_sm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    have hω_zero_le : ∀ t : ℝ, t ≤ 0 → ω t = 0 := by
      intro t ht; dsimp [ω]
      rw [hSymm_zero _ (by linarith), hSymm_zero _ (by linarith), sub_self]
    have hω_zero_ge : ∀ t : ℝ, 1 ≤ t → ω t = 0 := by
      intro t ht; dsimp [ω]
      rw [hSymm_one _ (by linarith), hSymm_one _ (by linarith), sub_self]
    have hω_bds : ∀ t : ℝ, 0 ≤ ω t ∧ ω t ≤ 1 := by
      intro t; dsimp [ω]
      rcases le_total t (3 / 4) with ht | ht
      · rw [hSymm_zero (4 * t - 3) (by linarith), sub_zero]; exact hSymm_bds _
      · rw [hSymm_one (4 * t) (by linarith)]
        have hb := hSymm_bds (4 * t - 3)
        exact ⟨by linarith, by linarith⟩
    have hω_symm : ∀ t : ℝ, ω (1 - t) = ω t := by
      intro t; dsimp [ω]
      have h1 : 4 * (1 - t) = 1 - (4 * t - 3) := by ring
      have h2 : 4 * (1 - t) - 3 = 1 - 4 * t := by ring
      rw [h2, h1, hSymm_symm, hSymm_symm]; ring
    have hω_int : intervalIntegral ω 0 1 MeasureTheory.volume = 3 / 4 := by
      let g1 : ℝ → ℝ := fun t => symmStep (4 * t)
      let g2 : ℝ → ℝ := fun t => symmStep (4 * t - 3)
      have hg1_cont : Continuous g1 := (hSymm_sm.comp (contDiff_const.mul contDiff_id)).continuous
      have hg2_cont : Continuous g2 :=
        (hSymm_sm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).continuous
      change intervalIntegral (fun t => g1 t - g2 t) 0 1 MeasureTheory.volume = 3 / 4
      rw [intervalIntegral.integral_sub (hg1_cont.intervalIntegrable 0 1)
        (hg2_cont.intervalIntegrable 0 1)]
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hg1_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 4))
        (hg1_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 4) 1)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hg2_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (3 / 4))
        (hg2_cont.intervalIntegrable (μ := MeasureTheory.volume) (3 / 4) 1)
      have hc1 : intervalIntegral g1 (1 / 4) 1 MeasureTheory.volume = 3 / 4 := by
        have hcongr : Set.EqOn g1 (fun _ => (1 : ℝ)) (Set.uIcc (1 / 4) 1) := by
          rw [Set.uIcc_of_le (by norm_num)]
          intro t ht; exact hSymm_one (4 * t) (by linarith [ht.1])
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      have hc2 : intervalIntegral g2 0 (3 / 4) MeasureTheory.volume = 0 := by
        have hcongr : Set.EqOn g2 (fun _ => (0 : ℝ)) (Set.uIcc 0 (3 / 4)) := by
          rw [Set.uIcc_of_le (by norm_num)]
          intro t ht; exact hSymm_zero (4 * t - 3) (by linarith [ht.2])
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have hshift : intervalIntegral g2 (3 / 4) 1 MeasureTheory.volume =
          intervalIntegral g1 0 (1 / 4) MeasureTheory.volume := by
        have htr := intervalIntegral.integral_comp_add_right g2 (3 / 4 : ℝ) (a := (0 : ℝ)) (b := (1 / 4 : ℝ))
        have ha0 : (0 : ℝ) + 3 / 4 = 3 / 4 := by norm_num
        have hb0 : (1 / 4 : ℝ) + 3 / 4 = 1 := by norm_num
        rw [ha0, hb0] at htr
        rw [← htr]
        congr 1; funext t; dsimp [g1, g2]; congr 1; ring
      linarith
    let τ_step : ℝ → ℝ := fun x => (4 / 3 : ℝ) * intervalIntegral ω 0 x MeasureTheory.volume
    have hτ_hasDeriv : ∀ x : ℝ, HasDerivAt τ_step ((4 / 3 : ℝ) * ω x) x := fun x =>
      (intervalIntegral.integral_hasDerivAt_right
        (hω_sm.continuous.intervalIntegrable 0 x)
        (hω_sm.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
        hω_sm.continuous.continuousAt).const_mul (4 / 3 : ℝ)
    have hτ_diff : Differentiable ℝ τ_step := fun x => (hτ_hasDeriv x).differentiableAt
    have hτ_deriv : deriv τ_step = fun x => (4 / 3 : ℝ) * ω x :=
      funext fun x => (hτ_hasDeriv x).deriv
    have hτ_sm : ContDiff ℝ (⊤ : ℕ∞) τ_step := by
      rw [contDiff_infty]; intro n
      induction n with
      | zero => exact contDiff_zero.mpr hτ_diff.continuous
      | succ n _ =>
          change ContDiff ℝ ((n : WithTop ℕ∞) + 1) τ_step
          rw [contDiff_succ_iff_deriv]
          refine ⟨hτ_diff, by simp, ?_⟩
          rw [hτ_deriv]
          exact (contDiff_const.mul hω_sm).of_le (by exact_mod_cast le_top)
    have hτ_zero : ∀ x : ℝ, x ≤ 0 → τ_step x = 0 := by
      intro x hx; dsimp [τ_step]
      have hcongr : Set.EqOn ω (fun _ => (0 : ℝ)) (Set.uIcc 0 x) := by
        rw [Set.uIcc_of_ge hx]; exact fun t ht => hω_zero_le t ht.2
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]
    have hτ_one : ∀ x : ℝ, 1 ≤ x → τ_step x = 1 := by
      intro x hx; dsimp [τ_step]
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 1 x)
      have hc : intervalIntegral ω 1 x MeasureTheory.volume = 0 := by
        have hcongr : Set.EqOn ω (fun _ => (0 : ℝ)) (Set.uIcc 1 x) := by
          rw [Set.uIcc_of_le hx]; exact fun t ht => hω_zero_ge t ht.1
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [← hs, hω_int, hc, add_zero]; norm_num
    have hτ_sub : ∀ x y : ℝ, x ≤ y →
        0 ≤ τ_step y - τ_step x ∧ τ_step y - τ_step x ≤ (4 / 3 : ℝ) * (y - x) := by
      intro x y hxy
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
        (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) x y)
      have hdiff : τ_step y - τ_step x = (4 / 3 : ℝ) * intervalIntegral ω x y MeasureTheory.volume := by
        dsimp [τ_step]; linarith
      rw [hdiff]
      have hlo : 0 ≤ intervalIntegral ω x y MeasureTheory.volume :=
        intervalIntegral.integral_nonneg hxy (fun t _ => (hω_bds t).1)
      have hhi : intervalIntegral ω x y MeasureTheory.volume ≤ y - x := by
        calc intervalIntegral ω x y MeasureTheory.volume
            ≤ intervalIntegral (fun _ => (1 : ℝ)) x y MeasureTheory.volume :=
              intervalIntegral.integral_mono_on hxy (hω_sm.continuous.intervalIntegrable x y)
                intervalIntegrable_const (fun t _ => (hω_bds t).2)
          _ = y - x := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact ⟨by linarith, by linarith⟩
    have hτ_bds : ∀ x : ℝ, 0 ≤ τ_step x ∧ τ_step x ≤ 1 := by
      intro x
      rcases le_total x 0 with hx0 | hx0
      · rw [hτ_zero x hx0]; norm_num
      · rcases le_total 1 x with hx1 | hx1
        · rw [hτ_one x hx1]; norm_num
        · have h0 := (hτ_sub 0 x hx0).1
          have h1 := (hτ_sub x 1 hx1).1
          rw [hτ_zero 0 le_rfl] at h0
          rw [hτ_one 1 le_rfl] at h1
          exact ⟨by linarith, by linarith⟩
    have hτ_symm : ∀ x : ℝ, τ_step (1 - x) = 1 - τ_step x := by
      intro x; dsimp [τ_step]
      have hcomp := intervalIntegral.integral_comp_sub_left ω (1 : ℝ) (a := (0 : ℝ)) (b := 1 - x)
      have ha1 : (1 : ℝ) - (1 - x) = x := by ring
      have hb1 : (1 : ℝ) - 0 = 1 := by ring
      rw [ha1, hb1] at hcomp
      have hfun : (fun t => ω (1 - t)) = ω := funext hω_symm
      rw [hfun] at hcomp
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
        (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) x 1)
      linarith [hω_int, hs, hcomp]

    let a : ℝ := Real.pi / 32
    let b : ℝ := 7 * Real.pi / 64
    let w_tr : ℝ := 5 * Real.pi / 64
    have hw_pos : 0 < w_tr := by dsimp [w_tr]; linarith
    have hw_ne : w_tr ≠ 0 := ne_of_gt hw_pos
    have hba : b - a = w_tr := by dsimp [a, b, w_tr]; ring
    let α : ℝ → ℝ := fun s =>
      (Real.pi / 2) * τ_step ((s - a) / w_tr) +
        (Real.pi / 2) * τ_step ((s - (Real.pi / 2 - b)) / w_tr)
    have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α :=
      (contDiff_const.mul (hτ_sm.comp ((contDiff_id.sub contDiff_const).div_const w_tr))).add
        (contDiff_const.mul (hτ_sm.comp ((contDiff_id.sub contDiff_const).div_const w_tr)))
    have hα_zero : ∀ s : ℝ, s ≤ a → α s = 0 := by
      intro s hs; dsimp [α]
      rw [hτ_zero _ (div_nonpos_of_nonpos_of_nonneg (by dsimp [a, b] at *; linarith) (le_of_lt hw_pos)),
        hτ_zero _ (div_nonpos_of_nonpos_of_nonneg (by dsimp [a, b] at *; linarith) (le_of_lt hw_pos))]
      ring
    have hα_mid : ∀ s ∈ Set.Icc b (Real.pi / 2 - b), α s = Real.pi / 2 := by
      intro s hs; dsimp [α]
      rw [hτ_one ((s - a) / w_tr) ((one_le_div hw_pos).mpr (by linarith [hs.1, hba])),
        hτ_zero ((s - (Real.pi / 2 - b)) / w_tr)
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (le_of_lt hw_pos))]
      ring
    have hα_pi : ∀ s : ℝ, Real.pi / 2 - a ≤ s → α s = Real.pi := by
      intro s hs; dsimp [α]
      rw [hτ_one _ ((one_le_div hw_pos).mpr (by dsimp [a, b, w_tr] at *; linarith)),
        hτ_one _ ((one_le_div hw_pos).mpr (by linarith [hs, hba]))]
      ring
    have hα_bds : ∀ s : ℝ, 0 ≤ α s ∧ α s ≤ Real.pi := by
      intro s; dsimp [α]
      have h1 := hτ_bds ((s - a) / w_tr)
      have h2 := hτ_bds ((s - (Real.pi / 2 - b)) / w_tr)
      exact ⟨by nlinarith, by nlinarith⟩
    have hα_le_pi2 : ∀ s : ℝ, s ≤ Real.pi / 2 - b → α s ≤ Real.pi / 2 := by
      intro s hs; dsimp [α]
      rw [hτ_zero ((s - (Real.pi / 2 - b)) / w_tr)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hw_pos))]
      have h1 := (hτ_bds ((s - a) / w_tr)).2
      nlinarith
    have hα_ge_pi2 : ∀ s : ℝ, b ≤ s → Real.pi / 2 ≤ α s := by
      intro s hs; dsimp [α]
      rw [hτ_one ((s - a) / w_tr) ((one_le_div hw_pos).mpr (by linarith [hba]))]
      have h2 := (hτ_bds ((s - (Real.pi / 2 - b)) / w_tr)).1
      nlinarith
    have hα_symm : ∀ s : ℝ, α (Real.pi / 2 - s) = Real.pi - α s := by
      intro s; dsimp [α]
      have h1 : (Real.pi / 2 - s - a) / w_tr = 1 - (s - (Real.pi / 2 - b)) / w_tr := by
        dsimp [a, b, w_tr]; field_simp [ne_of_gt hpi]; ring
      have h2 : (Real.pi / 2 - s - (Real.pi / 2 - b)) / w_tr = 1 - (s - a) / w_tr := by
        dsimp [a, b, w_tr]; field_simp [ne_of_gt hpi]; ring
      rw [h1, h2, hτ_symm, hτ_symm]; ring
    have hα_hasDeriv : ∀ s : ℝ, HasDerivAt α
        ((32 / 5 : ℝ) * ((4 / 3 : ℝ) * ω ((s - a) / w_tr) +
          (4 / 3 : ℝ) * ω ((s - (Real.pi / 2 - b)) / w_tr))) s := by
      intro s
      have hd1 : HasDerivAt (fun u => (u - a) / w_tr) (1 / w_tr) s := by
        simpa using ((hasDerivAt_id s).sub_const a).div_const w_tr
      have hd2 : HasDerivAt (fun u => (u - (Real.pi / 2 - b)) / w_tr) (1 / w_tr) s := by
        simpa using ((hasDerivAt_id s).sub_const (Real.pi / 2 - b)).div_const w_tr
      have hc1 := ((hτ_hasDeriv ((s - a) / w_tr)).comp s hd1).const_mul (Real.pi / 2)
      have hc2 := ((hτ_hasDeriv ((s - (Real.pi / 2 - b)) / w_tr)).comp s hd2).const_mul (Real.pi / 2)
      have hadd := hc1.add hc2
      have hval : (Real.pi / 2) * ((4 / 3 : ℝ) * ω ((s - a) / w_tr) * (1 / w_tr)) +
          (Real.pi / 2) * ((4 / 3 : ℝ) * ω ((s - (Real.pi / 2 - b)) / w_tr) * (1 / w_tr)) =
          (32 / 5 : ℝ) * ((4 / 3 : ℝ) * ω ((s - a) / w_tr) +
            (4 / 3 : ℝ) * ω ((s - (Real.pi / 2 - b)) / w_tr)) := by
        have hsc : (Real.pi / 2) * (1 / w_tr) = 32 / 5 := by
          dsimp [w_tr]; field_simp [ne_of_gt hpi]; ring
        linear_combination ((4 / 3 : ℝ) * ω ((s - a) / w_tr) +
          (4 / 3 : ℝ) * ω ((s - (Real.pi / 2 - b)) / w_tr)) * hsc
      rw [hval] at hadd
      exact hadd
    have hα_deriv_bds : ∀ s : ℝ, 0 ≤ deriv α s ∧ deriv α s ≤ 128 / 15 := by
      intro s
      rw [(hα_hasDeriv s).deriv]
      rcases le_total s b with hs | hs
      · rw [hω_zero_le ((s - (Real.pi / 2 - b)) / w_tr)
          (div_nonpos_of_nonpos_of_nonneg (by dsimp [b] at *; linarith) (le_of_lt hw_pos))]
        have hb1 := hω_bds ((s - a) / w_tr)
        exact ⟨by linarith, by linarith⟩
      · rw [hω_zero_ge ((s - a) / w_tr) ((one_le_div hw_pos).mpr (by linarith [hba]))]
        have hb2 := hω_bds ((s - (Real.pi / 2 - b)) / w_tr)
        exact ⟨by linarith, by linarith⟩
    have hα_lip : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
        0 ≤ α s₂ - α s₁ ∧ α s₂ - α s₁ ≤ (128 / 15 : ℝ) * (s₂ - s₁) := by
      have hsc : (Real.pi / 2) * ((4 / 3 : ℝ) / w_tr) = 128 / 15 := by
        dsimp [w_tr]; field_simp [ne_of_gt hpi]; ring
      have h_le_b : ∀ x y : ℝ, x ≤ y → y ≤ b →
          0 ≤ α y - α x ∧ α y - α x ≤ (128 / 15 : ℝ) * (y - x) := by
        intro x y hxy hyb
        have hz_x : τ_step ((x - (Real.pi / 2 - b)) / w_tr) = 0 :=
          hτ_zero _ (div_nonpos_of_nonpos_of_nonneg (by dsimp [b] at *; linarith) (le_of_lt hw_pos))
        have hz_y : τ_step ((y - (Real.pi / 2 - b)) / w_tr) = 0 :=
          hτ_zero _ (div_nonpos_of_nonpos_of_nonneg (by dsimp [b] at *; linarith) (le_of_lt hw_pos))
        have hsub := hτ_sub ((x - a) / w_tr) ((y - a) / w_tr)
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt hw_pos))
        have heq : α y - α x = (Real.pi / 2) * (τ_step ((y - a) / w_tr) - τ_step ((x - a) / w_tr)) := by
          dsimp [α]; rw [hz_x, hz_y]; ring
        rw [heq]
        refine ⟨by nlinarith [hsub.1], ?_⟩
        have hmul : (Real.pi / 2) * ((4 / 3 : ℝ) * (((y - a) / w_tr) - ((x - a) / w_tr))) =
            (128 / 15 : ℝ) * (y - x) := by
          linear_combination (y - x) * hsc
        nlinarith [hsub.2, hmul]
      have h_ge_b : ∀ x y : ℝ, b ≤ x → x ≤ y →
          0 ≤ α y - α x ∧ α y - α x ≤ (128 / 15 : ℝ) * (y - x) := by
        intro x y hbx hxy
        have ho_x : τ_step ((x - a) / w_tr) = 1 :=
          hτ_one _ ((one_le_div hw_pos).mpr (by linarith [hba]))
        have ho_y : τ_step ((y - a) / w_tr) = 1 :=
          hτ_one _ ((one_le_div hw_pos).mpr (by linarith [hba]))
        have hsub := hτ_sub ((x - (Real.pi / 2 - b)) / w_tr) ((y - (Real.pi / 2 - b)) / w_tr)
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt hw_pos))
        have heq : α y - α x = (Real.pi / 2) *
            (τ_step ((y - (Real.pi / 2 - b)) / w_tr) - τ_step ((x - (Real.pi / 2 - b)) / w_tr)) := by
          dsimp [α]; rw [ho_x, ho_y]; ring
        rw [heq]
        refine ⟨by nlinarith [hsub.1], ?_⟩
        have hmul : (Real.pi / 2) * ((4 / 3 : ℝ) *
            (((y - (Real.pi / 2 - b)) / w_tr) - ((x - (Real.pi / 2 - b)) / w_tr))) =
            (128 / 15 : ℝ) * (y - x) := by
          linear_combination (y - x) * hsc
        nlinarith [hsub.2, hmul]
      intro s₁ s₂ hs
      rcases le_total s₂ b with h2b | h2b
      · exact h_le_b s₁ s₂ hs h2b
      · rcases le_total b s₁ with h1b | h1b
        · exact h_ge_b s₁ s₂ h1b hs
        · have hA := h_le_b s₁ b h1b le_rfl
          have hB := h_ge_b b s₂ le_rfl h2b
          exact ⟨by linarith, by linarith⟩

    let f_cos : ℝ → ℝ := fun u => Real.cos (α u)
    let f_sin : ℝ → ℝ := fun u => Real.sin (α u)
    have hf_cos_sm : ContDiff ℝ (⊤ : ℕ∞) f_cos := Real.contDiff_cos.comp hα_sm
    have hf_sin_sm : ContDiff ℝ (⊤ : ℕ∞) f_sin := Real.contDiff_sin.comp hα_sm
    have hf_sin_bds : ∀ u : ℝ, 0 ≤ f_sin u ∧ f_sin u ≤ 1 := by
      intro u; dsimp [f_sin]
      refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (hα_bds u).1 (hα_bds u).2, ?_⟩
      nlinarith [sq_nonneg (Real.cos (α u)), Real.cos_sq_add_sin_sq (α u)]
    have hf_cos_bds : ∀ u : ℝ, -1 ≤ f_cos u ∧ f_cos u ≤ 1 := by
      intro u; dsimp [f_cos]
      have hcs := Real.cos_sq_add_sin_sq (α u)
      have hs2 := sq_nonneg (Real.sin (α u))
      exact ⟨by nlinarith, by nlinarith⟩
    let I_sin : ℝ := intervalIntegral f_sin 0 (Real.pi / 2) MeasureTheory.volume
    have hI_sin_ge : 9 * Real.pi / 32 ≤ I_sin := by
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) b (Real.pi / 2))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) b (Real.pi / 2 - b))
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2 - b) (Real.pi / 2))
      have hn1 : 0 ≤ intervalIntegral f_sin 0 b MeasureTheory.volume :=
        intervalIntegral.integral_nonneg (by dsimp [b]; linarith) (fun u _ => (hf_sin_bds u).1)
      have hn3 : 0 ≤ intervalIntegral f_sin (Real.pi / 2 - b) (Real.pi / 2) MeasureTheory.volume :=
        intervalIntegral.integral_nonneg (by dsimp [b]; linarith) (fun u _ => (hf_sin_bds u).1)
      have hm2 : intervalIntegral f_sin b (Real.pi / 2 - b) MeasureTheory.volume = 9 * Real.pi / 32 := by
        have hcongr : Set.EqOn f_sin (fun _ => (1 : ℝ)) (Set.uIcc b (Real.pi / 2 - b)) := by
          rw [Set.uIcc_of_le (by dsimp [b]; linarith)]
          intro u hu; dsimp [f_sin]; rw [hα_mid u hu, Real.sin_pi_div_two]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        dsimp [b]; ring
      dsimp [I_sin]; linarith
    have hI_sin_le : I_sin ≤ 15 * Real.pi / 32 := by
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) a (Real.pi / 2))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) a (Real.pi / 2 - a))
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2 - a) (Real.pi / 2))
      have hz1 : intervalIntegral f_sin 0 a MeasureTheory.volume = 0 := by
        have hcongr : Set.EqOn f_sin (fun _ => (0 : ℝ)) (Set.uIcc 0 a) := by
          rw [Set.uIcc_of_le (by dsimp [a]; linarith)]
          intro u hu; dsimp [f_sin]; rw [hα_zero u hu.2, Real.sin_zero]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have hz3 : intervalIntegral f_sin (Real.pi / 2 - a) (Real.pi / 2) MeasureTheory.volume = 0 := by
        have hcongr : Set.EqOn f_sin (fun _ => (0 : ℝ)) (Set.uIcc (Real.pi / 2 - a) (Real.pi / 2)) := by
          rw [Set.uIcc_of_le (by dsimp [a]; linarith)]
          intro u hu; dsimp [f_sin]; rw [hα_pi u hu.1, Real.sin_pi]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have hm2 : intervalIntegral f_sin a (Real.pi / 2 - a) MeasureTheory.volume ≤ 15 * Real.pi / 32 := by
        calc intervalIntegral f_sin a (Real.pi / 2 - a) MeasureTheory.volume
            ≤ intervalIntegral (fun _ => (1 : ℝ)) a (Real.pi / 2 - a) MeasureTheory.volume :=
              intervalIntegral.integral_mono_on (by dsimp [a]; linarith)
                (hf_sin_sm.continuous.intervalIntegrable _ _) intervalIntegrable_const
                (fun u _ => (hf_sin_bds u).2)
          _ = 14 * Real.pi / 32 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [a]; ring
          _ ≤ 15 * Real.pi / 32 := by linarith
      dsimp [I_sin]; linarith
    have hI_sin_pos : 0 < I_sin := by linarith
    have hI_sin_ne : I_sin ≠ 0 := ne_of_gt hI_sin_pos
    let v₀ : ℝ := (3 / 2 : ℝ) / I_sin
    have hv₀_gt1 : 1 < v₀ := by
      dsimp [v₀]
      rw [one_lt_div hI_sin_pos]
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
    have hv₀_pos : 0 < v₀ := by linarith
    have hv₀_ne : v₀ ≠ 0 := ne_of_gt hv₀_pos
    have hv₀_col : v₀ * (Real.pi / 32) ≤ 1 / 6 := by
      dsimp [v₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ hI_sin_pos]
      linarith
    have hv₀_a_ge : 1 / 10 ≤ v₀ * a := by
      dsimp [v₀, a]
      rw [div_mul_eq_mul_div, le_div_iff₀ hI_sin_pos]
      linarith
    have hv₀_pi_le : v₀ * Real.pi ≤ 16 / 3 := by
      dsimp [v₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ hI_sin_pos]
      linarith
    have hI_cos_zero : intervalIntegral f_cos 0 (Real.pi / 2) MeasureTheory.volume = 0 := by
      have hc := intervalIntegral.integral_comp_sub_left f_cos (Real.pi / 2)
        (a := (0 : ℝ)) (b := Real.pi / 2)
      have ha0 : Real.pi / 2 - Real.pi / 2 = 0 := by ring
      have hb0 : Real.pi / 2 - 0 = Real.pi / 2 := by ring
      rw [ha0, hb0] at hc
      have hfun : (fun u => f_cos (Real.pi / 2 - u)) = fun u => -f_cos u := by
        funext u; dsimp [f_cos]; rw [hα_symm u, Real.cos_pi_sub]
      rw [hfun, intervalIntegral.integral_neg] at hc
      linarith [hc]

    let x₁ : ℝ → ℝ := fun s => -1 + v₀ * intervalIntegral f_cos 0 s MeasureTheory.volume
    let y₁ : ℝ → ℝ := fun s => -3 / 4 + v₀ * intervalIntegral f_sin 0 s MeasureTheory.volume
    have hx₁_hasDeriv : ∀ s : ℝ, HasDerivAt x₁ (v₀ * f_cos s) s := fun s =>
      ((intervalIntegral.integral_hasDerivAt_right
        (hf_cos_sm.continuous.intervalIntegrable 0 s)
        (hf_cos_sm.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
        hf_cos_sm.continuous.continuousAt).const_mul v₀).const_add (-1)
    have hy₁_hasDeriv : ∀ s : ℝ, HasDerivAt y₁ (v₀ * f_sin s) s := fun s =>
      ((intervalIntegral.integral_hasDerivAt_right
        (hf_sin_sm.continuous.intervalIntegrable 0 s)
        (hf_sin_sm.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
        hf_sin_sm.continuous.continuousAt).const_mul v₀).const_add (-3 / 4)
    have hx₁_diff : Differentiable ℝ x₁ := fun s => (hx₁_hasDeriv s).differentiableAt
    have hy₁_diff : Differentiable ℝ y₁ := fun s => (hy₁_hasDeriv s).differentiableAt
    have hx₁_sm : ContDiff ℝ (⊤ : ℕ∞) x₁ := by
      rw [contDiff_infty]; intro n; induction n with
      | zero => exact contDiff_zero.mpr hx₁_diff.continuous
      | succ n _ =>
          change ContDiff ℝ ((n : WithTop ℕ∞) + 1) x₁
          rw [contDiff_succ_iff_deriv]
          refine ⟨hx₁_diff, by simp, ?_⟩
          have hd : deriv x₁ = fun s => v₀ * f_cos s := funext fun s => (hx₁_hasDeriv s).deriv
          rw [hd]; exact (contDiff_const.mul hf_cos_sm).of_le (by exact_mod_cast le_top)
    have hy₁_sm : ContDiff ℝ (⊤ : ℕ∞) y₁ := by
      rw [contDiff_infty]; intro n; induction n with
      | zero => exact contDiff_zero.mpr hy₁_diff.continuous
      | succ n _ =>
          change ContDiff ℝ ((n : WithTop ℕ∞) + 1) y₁
          rw [contDiff_succ_iff_deriv]
          refine ⟨hy₁_diff, by simp, ?_⟩
          have hd : deriv y₁ = fun s => v₀ * f_sin s := funext fun s => (hy₁_hasDeriv s).deriv
          rw [hd]; exact (contDiff_const.mul hf_sin_sm).of_le (by exact_mod_cast le_top)
    have hx₁_symm : ∀ s : ℝ, x₁ (Real.pi / 2 - s) = x₁ s := by
      intro s; dsimp [x₁]
      have hc := intervalIntegral.integral_comp_sub_left f_cos (Real.pi / 2) (a := (0 : ℝ)) (b := s)
      have hb0 : Real.pi / 2 - 0 = Real.pi / 2 := by ring
      rw [hb0] at hc
      have hfun : (fun u => f_cos (Real.pi / 2 - u)) = fun u => -f_cos u := by
        funext u; dsimp [f_cos]; rw [hα_symm u, Real.cos_pi_sub]
      rw [hfun, intervalIntegral.integral_neg] at hc
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2 - s))
        (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2 - s) (Real.pi / 2))
      have hint_eq : intervalIntegral f_cos 0 (Real.pi / 2 - s) MeasureTheory.volume =
          intervalIntegral f_cos 0 s MeasureTheory.volume := by linarith [hI_cos_zero, hs, hc]
      rw [hint_eq]
    have hy₁_symm : ∀ s : ℝ, y₁ (Real.pi / 2 - s) = -y₁ s := by
      intro s; dsimp [y₁]
      have hc := intervalIntegral.integral_comp_sub_left f_sin (Real.pi / 2) (a := (0 : ℝ)) (b := s)
      have hb0 : Real.pi / 2 - 0 = Real.pi / 2 := by ring
      rw [hb0] at hc
      have hfun : (fun u => f_sin (Real.pi / 2 - u)) = f_sin := by
        funext u; dsimp [f_sin]; rw [hα_symm u, Real.sin_pi_sub]
      rw [hfun] at hc
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2 - s))
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2 - s) (Real.pi / 2))
      have hint_eq : intervalIntegral f_sin 0 (Real.pi / 2 - s) MeasureTheory.volume =
          I_sin - intervalIntegral f_sin 0 s MeasureTheory.volume := by
        dsimp [I_sin] at *; linarith [hs, hc]
      have hvI : v₀ * I_sin = 3 / 2 := div_mul_cancel₀ (3 / 2) hI_sin_ne
      rw [hint_eq]; linear_combination hvI

    let γ₁ : ℝ → ℝ × ℝ := fun θ => (x₁ (θ - Real.pi / 2), y₁ (θ - Real.pi / 2))
    let γ₂ : ℝ → ℝ × ℝ := fun θ => -γ₁ (θ - Real.pi)
    have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ :=
      (hx₁_sm.comp (contDiff_id.sub contDiff_const)).prodMk
        (hy₁_sm.comp (contDiff_id.sub contDiff_const))
    have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      (hγ₁_sm.comp (contDiff_id.sub contDiff_const)).neg
    have hγ₁_deriv : ∀ θ : ℝ,
        deriv γ₁ θ = (v₀ * f_cos (θ - Real.pi / 2), v₀ * f_sin (θ - Real.pi / 2)) := by
      intro θ
      have hsh : HasFDerivAt (fun t : ℝ => t - Real.pi / 2) (ContinuousLinearMap.id ℝ ℝ) θ :=
        (hasFDerivAt_id θ).sub_const (Real.pi / 2)
      have hx := (hx₁_hasDeriv (θ - Real.pi / 2)).comp_hasFDerivAt θ hsh
      have hy := (hy₁_hasDeriv (θ - Real.pi / 2)).comp_hasFDerivAt θ hsh
      simpa using ((hx.prodMk hy).hasDerivAt).deriv
    have hγ₂_deriv : ∀ θ : ℝ, deriv γ₂ θ = -deriv γ₁ (θ - Real.pi) := by
      intro θ
      change deriv (-(fun t => γ₁ (t - Real.pi))) θ = -deriv γ₁ (θ - Real.pi)
      rw [deriv.neg, deriv_comp_sub_const]
    have hγ₁_spd : ∀ θ : ℝ, (deriv γ₁ θ).1 ^ 2 + (deriv γ₁ θ).2 ^ 2 = v₀ ^ 2 := by
      intro θ; rw [hγ₁_deriv θ]
      dsimp [f_cos, f_sin]
      linear_combination (v₀ ^ 2) * Real.cos_sq_add_sin_sq (α (θ - Real.pi / 2))
    have hγ₂_spd : ∀ θ : ℝ, (deriv γ₂ θ).1 ^ 2 + (deriv γ₂ θ).2 ^ 2 = v₀ ^ 2 := by
      intro θ; rw [hγ₂_deriv θ]
      simpa using hγ₁_spd (θ - Real.pi)

    have hx₁_col0 : ∀ s ∈ Set.Icc (-a) a, x₁ s = -1 + v₀ * s ∧ y₁ s = -3 / 4 := by
      intro s hs
      have h_le_a : ∀ u ∈ Set.uIcc 0 s, u ≤ a := by
        intro u hu
        rcases le_total 0 s with hs0 | hs0
        · rw [Set.uIcc_of_le hs0] at hu; linarith [hu.2, hs.2]
        · rw [Set.uIcc_of_ge hs0] at hu; dsimp [a]; linarith [hu.2, hpi]
      have hc_cos : Set.EqOn f_cos (fun _ => (1 : ℝ)) (Set.uIcc 0 s) := by
        intro u hu; dsimp [f_cos]; rw [hα_zero u (h_le_a u hu), Real.cos_zero]
      have hc_sin : Set.EqOn f_sin (fun _ => (0 : ℝ)) (Set.uIcc 0 s) := by
        intro u hu; dsimp [f_sin]; rw [hα_zero u (h_le_a u hu), Real.sin_zero]
      dsimp [x₁, y₁]
      rw [intervalIntegral.integral_congr hc_cos, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_congr hc_sin, intervalIntegral.integral_zero]
      exact ⟨by ring, by ring⟩
    have hγ_col : ∀ s ∈ Set.Icc (-a) a,
        γ₁ (Real.pi / 2 + s) = (-1 + v₀ * s, -3 / 4) ∧
        γ₁ (Real.pi + s) = (-1 - v₀ * s, 3 / 4) ∧
        γ₂ (3 * Real.pi / 2 + s) = (1 - v₀ * s, 3 / 4) ∧
        γ₂ (2 * Real.pi + s) = (1 + v₀ * s, -3 / 4) := by
      intro s hs
      have hms : -s ∈ Set.Icc (-a) a := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hc0 := hx₁_col0 s hs
      have hcm := hx₁_col0 (-s) hms
      have h1 : γ₁ (Real.pi / 2 + s) = (-1 + v₀ * s, -3 / 4) := by
        dsimp [γ₁]
        have hsub : Real.pi / 2 + s - Real.pi / 2 = s := by ring
        rw [hsub, hc0.1, hc0.2]
      have h2 : γ₁ (Real.pi + s) = (-1 - v₀ * s, 3 / 4) := by
        dsimp [γ₁]
        have hsub : Real.pi + s - Real.pi / 2 = Real.pi / 2 - (-s) := by ring
        rw [hsub, hx₁_symm (-s), hy₁_symm (-s), hcm.1, hcm.2]
        ext <;> ring
      refine ⟨h1, h2, ?_, ?_⟩
      · dsimp [γ₂]
        have hsub : 3 * Real.pi / 2 + s - Real.pi = Real.pi / 2 + s := by ring
        rw [hsub, h1]; ext <;> simp <;> ring
      · dsimp [γ₂]
        have hsub : 2 * Real.pi + s - Real.pi = Real.pi + s := by ring
        rw [hsub, h2]; ext <;> simp <;> ring

    have hx₁_mono_half : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → s₂ ≤ Real.pi / 2 - b → x₁ s₁ ≤ x₁ s₂ := by
      intro s₁ s₂ hs12 hs2
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 s₁)
        (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) s₁ s₂)
      have hnn : 0 ≤ intervalIntegral f_cos s₁ s₂ MeasureTheory.volume := by
        apply intervalIntegral.integral_nonneg hs12
        intro u hu
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hα_bds u).1], hα_le_pi2 u (by linarith [hu.2])⟩
      dsimp [x₁]; nlinarith
    have hx₁_const_mid : ∀ s ∈ Set.Icc b (Real.pi / 2 - b), x₁ s = x₁ b := by
      intro s hs
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
        (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) b s)
      have hz : intervalIntegral f_cos b s MeasureTheory.volume = 0 := by
        have hcongr : Set.EqOn f_cos (fun _ => (0 : ℝ)) (Set.uIcc b s) := by
          rw [Set.uIcc_of_le hs.1]
          intro u hu; dsimp [f_cos]
          rw [hα_mid u ⟨hu.1, le_trans hu.2 hs.2⟩, Real.cos_pi_div_two]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      dsimp [x₁]; rw [← hsp, hz, add_zero]
    have hx₁_b_le : x₁ b ≤ -5 / 12 := by
      have h_int : intervalIntegral f_cos 0 b MeasureTheory.volume ≤ b := by
        calc intervalIntegral f_cos 0 b MeasureTheory.volume
            ≤ intervalIntegral (fun _ => (1 : ℝ)) 0 b MeasureTheory.volume :=
              intervalIntegral.integral_mono_on (by dsimp [b]; linarith)
                (hf_cos_sm.continuous.intervalIntegrable 0 b) intervalIntegrable_const
                (fun u _ => (hf_cos_bds u).2)
          _ = b := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hvb : v₀ * b ≤ 7 / 12 := by
        have heq : v₀ * b = (7 / 64 : ℝ) * (v₀ * Real.pi) := by dsimp [b]; ring
        linarith [hv₀_pi_le]
      dsimp [x₁]; nlinarith
    have hx₁_mid_ge : ∀ s ∈ Set.Icc a (Real.pi / 2 - a), -9 / 10 ≤ x₁ s := by
      intro s hs
      have hxa : -9 / 10 ≤ x₁ a := by
        have ha_mem : a ∈ Set.Icc (-a) a := ⟨by dsimp [a]; linarith, le_rfl⟩
        rw [(hx₁_col0 a ha_mem).1]; linarith [hv₀_a_ge]
      rcases le_total s (Real.pi / 4) with hs4 | hs4
      · exact le_trans hxa (hx₁_mono_half a s hs.1 (by dsimp [b]; linarith))
      · rw [← hx₁_symm s]
        exact le_trans hxa (hx₁_mono_half a (Real.pi / 2 - s) (by linarith [hs.2]) (by dsimp [b]; linarith))
    have hx₁_ioo : ∀ s ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), -1 < x₁ s ∧ x₁ s ≤ -5 / 12 := by
      intro s hs
      have h_lo : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 4), -1 < x₁ t := by
        intro t ht
        rcases le_total t a with hta | hta
        · have ht_mem : t ∈ Set.Icc (-a) a := ⟨by dsimp [a]; linarith [ht.1], hta⟩
          rw [(hx₁_col0 t ht_mem).1]; nlinarith [ht.1, hv₀_pos]
        · have hge := hx₁_mid_ge t ⟨hta, by dsimp [a]; linarith [ht.2]⟩
          linarith
      have h_up : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4), x₁ t ≤ -5 / 12 := by
        intro t ht
        rcases le_total t b with htb | htb
        · exact le_trans (hx₁_mono_half t b htb (by dsimp [b]; linarith)) hx₁_b_le
        · rw [hx₁_const_mid t ⟨htb, by dsimp [b]; linarith [ht.2]⟩]; exact hx₁_b_le
      rcases le_total s (Real.pi / 4) with hs4 | hs4
      · exact ⟨h_lo s ⟨hs.1, hs4⟩, h_up s ⟨le_of_lt hs.1, hs4⟩⟩
      · rw [← hx₁_symm s]
        exact ⟨h_lo (Real.pi / 2 - s) ⟨by linarith [hs.2], by linarith⟩,
          h_up (Real.pi / 2 - s) ⟨by linarith [hs.2], by linarith⟩⟩
    have hy₁_mono : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → y₁ s₁ ≤ y₁ s₂ := by
      intro s₁ s₂ hs12
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 s₁)
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) s₁ s₂)
      have hnn : 0 ≤ intervalIntegral f_sin s₁ s₂ MeasureTheory.volume :=
        intervalIntegral.integral_nonneg hs12 (fun u _ => (hf_sin_bds u).1)
      dsimp [y₁]; nlinarith
    have hy₁_b_le : y₁ b ≤ -1 / 3 := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
        (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) a b)
      have hz : intervalIntegral f_sin 0 a MeasureTheory.volume = 0 := by
        have hcongr : Set.EqOn f_sin (fun _ => (0 : ℝ)) (Set.uIcc 0 a) := by
          rw [Set.uIcc_of_le (by dsimp [a]; linarith)]
          intro u hu; dsimp [f_sin]; rw [hα_zero u hu.2, Real.sin_zero]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have hhi : intervalIntegral f_sin a b MeasureTheory.volume ≤ b - a := by
        calc intervalIntegral f_sin a b MeasureTheory.volume
            ≤ intervalIntegral (fun _ => (1 : ℝ)) a b MeasureTheory.volume :=
              intervalIntegral.integral_mono_on (by dsimp [a, b]; linarith)
                (hf_sin_sm.continuous.intervalIntegrable a b) intervalIntegrable_const
                (fun u _ => (hf_sin_bds u).2)
          _ = b - a := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hvba : v₀ * (b - a) ≤ 5 / 12 := by
        have heq : v₀ * (b - a) = (5 / 64 : ℝ) * (v₀ * Real.pi) := by dsimp [a, b]; ring
        linarith [hv₀_pi_le]
      dsimp [y₁]; rw [← hsp, hz, zero_add]; nlinarith
    have hy₁_icc : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2), y₁ s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro s hs
      have hy0 : y₁ 0 = -3 / 4 := (hx₁_col0 0 ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩).2
      have hypi2 : y₁ (Real.pi / 2) = 3 / 4 := by
        have hsym := hy₁_symm 0
        have hsub : Real.pi / 2 - 0 = Real.pi / 2 := by ring
        rw [hsub, hy0] at hsym; linarith
      exact ⟨by rw [← hy0]; exact hy₁_mono 0 s hs.1, by rw [← hypi2]; exact hy₁_mono s (Real.pi / 2) hs.2⟩

    have hγ₁_star : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        0 < ((γ₁ θ).1 + 1) * (deriv γ₁ θ).2 - (γ₁ θ).2 * (deriv γ₁ θ).1 := by
      have hS_half : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
          0 < (x₁ s + 1) * (v₀ * f_sin s) - y₁ s * (v₀ * f_cos s) := by
        intro s hs
        rcases le_total s a with hsa | hsa
        · have hs_mem : s ∈ Set.Icc (-a) a := ⟨by dsimp [a]; linarith [hs.1], hsa⟩
          rw [(hx₁_col0 s hs_mem).2]
          dsimp [f_sin, f_cos]
          rw [hα_zero s hsa, Real.sin_zero, Real.cos_zero]
          nlinarith
        · rcases le_total s b with hsb | hsb
          · have hx_ge : 1 / 10 ≤ x₁ s + 1 := by
              have h := hx₁_mid_ge s ⟨hsa, by dsimp [a]; linarith [hs.2]⟩; linarith
            have hy_le : y₁ s ≤ -1 / 3 := le_trans (hy₁_mono s b hsb) hy₁_b_le
            have hsin_nn : 0 ≤ f_sin s := (hf_sin_bds s).1
            have hsin_le : f_sin s ≤ 1 := (hf_sin_bds s).2
            have hcos_nn : 0 ≤ f_cos s :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hα_bds s).1],
                hα_le_pi2 s (by dsimp [b] at *; linarith)⟩
            have hcos_le : f_cos s ≤ 1 := (hf_cos_bds s).2
            have hcs : 1 ≤ f_sin s + f_cos s := by
              have hsq := Real.cos_sq_add_sin_sq (α s)
              dsimp [f_sin, f_cos] at *
              nlinarith
            have hfac : (x₁ s + 1) * (v₀ * f_sin s) - y₁ s * (v₀ * f_cos s) =
                v₀ * ((x₁ s + 1) * f_sin s + (-y₁ s) * f_cos s) := by ring
            rw [hfac]
            exact mul_pos hv₀_pos (by nlinarith)
          · have hs_mid : s ∈ Set.Icc b (Real.pi / 2 - b) := ⟨hsb, by dsimp [b]; linarith [hs.2]⟩
            have hx_ge : 1 / 10 ≤ x₁ s + 1 := by
              have h := hx₁_mid_ge s ⟨by dsimp [a, b] at *; linarith, by dsimp [a]; linarith [hs.2]⟩
              linarith
            dsimp [f_sin, f_cos]
            rw [hα_mid s hs_mid, Real.sin_pi_div_two, Real.cos_pi_div_two]
            nlinarith [hv₀_pos]
      intro θ hθ
      rw [hγ₁_deriv θ]
      dsimp [γ₁]
      let s := θ - Real.pi / 2
      change 0 < (x₁ s + 1) * (v₀ * f_sin s) - y₁ s * (v₀ * f_cos s)
      rcases le_total s (Real.pi / 4) with hs4 | hs4
      · exact hS_half s ⟨by dsimp [s]; linarith [hθ.1], hs4⟩
      · have hsym_eq : (x₁ s + 1) * (v₀ * f_sin s) - y₁ s * (v₀ * f_cos s) =
            (x₁ (Real.pi / 2 - s) + 1) * (v₀ * f_sin (Real.pi / 2 - s)) -
              y₁ (Real.pi / 2 - s) * (v₀ * f_cos (Real.pi / 2 - s)) := by
          rw [hx₁_symm s, hy₁_symm s]
          dsimp [f_sin, f_cos]
          rw [hα_symm s, Real.sin_pi_sub, Real.cos_pi_sub]
          ring
        rw [hsym_eq]
        exact hS_half (Real.pi / 2 - s) ⟨by dsimp [s]; linarith [hθ.2], by linarith⟩
    have hγ₂_star : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        0 < ((γ₂ θ).1 - 1) * (deriv γ₂ θ).2 - (γ₂ θ).2 * (deriv γ₂ θ).1 := by
      intro θ hθ
      rw [hγ₂_deriv θ]
      dsimp [γ₂]
      have hmem : θ - Real.pi ∈ Set.Icc (Real.pi / 2) Real.pi :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have h1 := hγ₁_star (θ - Real.pi) hmem
      linarith [show (-(γ₁ (θ - Real.pi)).1 - 1) * (-(deriv γ₁ (θ - Real.pi)).2) -
          (-(γ₁ (θ - Real.pi)).2) * (-(deriv γ₁ (θ - Real.pi)).1) =
        ((γ₁ (θ - Real.pi)).1 + 1) * (deriv γ₁ (θ - Real.pi)).2 -
          (γ₁ (θ - Real.pi)).2 * (deriv γ₁ (θ - Real.pi)).1 by ring]

    let ρ₁ : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((γ₁ p.1).1 - (1 / 16) * p.2 * ((deriv γ₁ p.1).2 / v₀),
       (γ₁ p.1).2 + (1 / 16) * p.2 * ((deriv γ₁ p.1).1 / v₀))
    let ρ₂ : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((γ₂ p.1).1 - (1 / 16) * p.2 * ((deriv γ₂ p.1).2 / v₀),
       (γ₂ p.1).2 + (1 / 16) * p.2 * ((deriv γ₂ p.1).1 / v₀))
    have hρ₁_eq : ∀ p : ℝ × ℝ, ρ₁ p =
        (x₁ (p.1 - Real.pi / 2) - (1 / 16) * p.2 * f_sin (p.1 - Real.pi / 2),
         y₁ (p.1 - Real.pi / 2) + (1 / 16) * p.2 * f_cos (p.1 - Real.pi / 2)) := by
      intro p; dsimp [ρ₁, γ₁]
      rw [hγ₁_deriv p.1]
      ext <;> simp [mul_div_cancel_left₀ _ hv₀_ne]
    have hρ₂_eq : ∀ p : ℝ × ℝ, ρ₂ p = -ρ₁ (p.1 - Real.pi, p.2) := by
      intro p; dsimp [ρ₂, ρ₁, γ₂]
      rw [hγ₂_deriv p.1]
      ext <;> simp <;> ring

    have hρ₁_box : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        (ρ₁ (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-3 / 16) ∧
        (ρ₁ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) := by
      intro θ hθ w₁ hw₁
      rw [hρ₁_eq (θ, w₁)]
      let s := θ - Real.pi / 2
      have hs_ioo : s ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by dsimp [s]; linarith [hθ.1], by dsimp [s]; linarith [hθ.2]⟩
      have hx_bd := hx₁_ioo s hs_ioo
      have hy_bd := hy₁_icc s ⟨le_of_lt hs_ioo.1, le_of_lt hs_ioo.2⟩
      have hsin_bd := hf_sin_bds s
      have hcos_bd := hf_cos_bds s
      refine ⟨⟨?_, by nlinarith [hw₁.1, hw₁.2, hsin_bd.1, hsin_bd.2, hx_bd.2]⟩,
        ⟨by nlinarith [hw₁.1, hw₁.2, hcos_bd.1, hcos_bd.2, hy_bd.1],
         by nlinarith [hw₁.1, hw₁.2, hcos_bd.1, hcos_bd.2, hy_bd.2]⟩⟩
      rcases le_total s a with hsa | hsa
      · dsimp [f_sin]; rw [hα_zero s hsa, Real.sin_zero]; linarith [hx_bd.1]
      · rcases le_total (Real.pi / 2 - a) s with hs_hi | hs_hi
        · dsimp [f_sin]; rw [hα_pi s hs_hi, Real.sin_pi]; linarith [hx_bd.1]
        · have hx_m := hx₁_mid_ge s ⟨hsa, hs_hi⟩
          nlinarith [hw₁.1, hw₁.2, hsin_bd.1, hsin_bd.2, hx_m]
    have hρ₂_box : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        (ρ₂ (θ, w₁)).1 ∈ Set.Ioo (3 / 16 : ℝ) 1 ∧
        (ρ₂ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) := by
      intro θ hθ w₁ hw₁
      rw [hρ₂_eq (θ, w₁)]
      have hb := hρ₁_box (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ w₁ hw₁
      exact ⟨⟨by simp; linarith [hb.1.2], by simp; linarith [hb.1.1]⟩,
        ⟨by simp; linarith [hb.2.2], by simp; linarith [hb.2.1]⟩⟩

    have hρ₁_hasFDeriv : ∀ θ w₁ : ℝ,
        let s := θ - Real.pi / 2
        HasFDerivAt ρ₁
          ((((v₀ - (1 / 16) * w₁ * deriv α s) * f_cos s) • ContinuousLinearMap.fst ℝ ℝ ℝ -
              ((1 / 16) * f_sin s) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (((v₀ - (1 / 16) * w₁ * deriv α s) * f_sin s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              ((1 / 16) * f_cos s) • ContinuousLinearMap.snd ℝ ℝ ℝ))
          (θ, w₁) := by
      intro θ w₁
      let p : ℝ × ℝ := (θ, w₁)
      let s : ℝ := θ - Real.pi / 2
      have hfun : ρ₁ = fun q : ℝ × ℝ =>
          (x₁ (q.1 - Real.pi / 2) - (1 / 16) * q.2 * f_sin (q.1 - Real.pi / 2),
           y₁ (q.1 - Real.pi / 2) + (1 / 16) * q.2 * f_cos (q.1 - Real.pi / 2)) := funext hρ₁_eq
      rw [hfun]
      have hp1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 - Real.pi / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hasFDerivAt_fst (p := p)).sub_const (Real.pi / 2)
      have hp2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hasFDerivAt_snd (p := p)
      have hα_d : HasDerivAt α (deriv α s) s := (hα_hasDeriv s).differentiableAt.hasDerivAt
      have hx := (hx₁_hasDeriv s).comp_hasFDerivAt p hp1
      have hy := (hy₁_hasDeriv s).comp_hasFDerivAt p hp1
      have hsin : HasFDerivAt (fun q : ℝ × ℝ => f_sin (q.1 - Real.pi / 2))
          ((f_cos s * deriv α s) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        dsimp [f_sin, f_cos]
        exact ((Real.hasDerivAt_sin (α s)).comp s hα_d).comp_hasFDerivAt p hp1
      have hcos : HasFDerivAt (fun q : ℝ × ℝ => f_cos (q.1 - Real.pi / 2))
          ((-f_sin s * deriv α s) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        dsimp [f_sin, f_cos]
        exact ((Real.hasDerivAt_cos (α s)).comp s hα_d).comp_hasFDerivAt p hp1
      have hc1 := hx.sub ((hp2.const_mul (1 / 16 : ℝ)).mul hsin)
      have hc2 := hy.add ((hp2.const_mul (1 / 16 : ℝ)).mul hcos)
      have hraw := hc1.prodMk hc2
      have hclm_eq :
          ((v₀ * f_cos s) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            ((1 / 16 * p.2) • (f_cos s * deriv α s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              f_sin (p.1 - Real.pi / 2) • (1 / 16 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          ((v₀ * f_sin s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((1 / 16 * p.2) • (-f_sin s * deriv α s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              f_cos (p.1 - Real.pi / 2) • (1 / 16 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
          (((v₀ - (1 / 16) * w₁ * deriv α s) * f_cos s) • ContinuousLinearMap.fst ℝ ℝ ℝ -
              ((1 / 16) * f_sin s) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (((v₀ - (1 / 16) * w₁ * deriv α s) * f_sin s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              ((1 / 16) * f_cos s) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        ext ⟨u, v⟩ <;> simp [p, s] <;> ring
      rw [hclm_eq] at hraw
      exact hraw
    have hρ₁_det : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        let J := fderiv ℝ ρ₁ (θ, w₁)
        0 < (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1 := by
      intro θ _ w₁ hw₁
      dsimp only
      rw [(hρ₁_hasFDeriv θ w₁).fderiv]
      let s := θ - Real.pi / 2
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      change 0 <
        ((v₀ - 1 / 16 * w₁ * deriv α s) * f_cos s * 1 - 1 / 16 * f_sin s * 0) *
          ((v₀ - 1 / 16 * w₁ * deriv α s) * f_sin s * 0 + 1 / 16 * f_cos s * 1) -
        ((v₀ - 1 / 16 * w₁ * deriv α s) * f_sin s * 1 + 1 / 16 * f_cos s * 0) *
          ((v₀ - 1 / 16 * w₁ * deriv α s) * f_cos s * 0 - 1 / 16 * f_sin s * 1)
      have halg :
        ((v₀ - 1 / 16 * w₁ * deriv α s) * f_cos s * 1 - 1 / 16 * f_sin s * 0) *
          ((v₀ - 1 / 16 * w₁ * deriv α s) * f_sin s * 0 + 1 / 16 * f_cos s * 1) -
        ((v₀ - 1 / 16 * w₁ * deriv α s) * f_sin s * 1 + 1 / 16 * f_cos s * 0) *
          ((v₀ - 1 / 16 * w₁ * deriv α s) * f_cos s * 0 - 1 / 16 * f_sin s * 1) =
          (1 / 16) * (v₀ - (1 / 16) * w₁ * deriv α s) * (f_cos s ^ 2 + f_sin s ^ 2) := by ring
      rw [halg]
      have hcs : f_cos s ^ 2 + f_sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq (α s)
      rw [hcs, mul_one]
      have hd_bd := hα_deriv_bds s
      nlinarith [hv₀_gt1, hw₁.1, hw₁.2, hd_bd.1, hd_bd.2]
    have hρ₂_det : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        let J := fderiv ℝ ρ₂ (θ, w₁)
        0 < (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1 := by
      intro θ hθ w₁ hw₁
      dsimp only
      have hfun : ρ₂ = (fun z : ℝ × ℝ => -z) ∘ ρ₁ ∘ (fun q : ℝ × ℝ => (q.1 - Real.pi, q.2)) := by
        funext q; exact hρ₂_eq q
      have hsh : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - Real.pi, q.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (θ, w₁) := by
        have hf1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 - Real.pi) (ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, w₁) :=
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ, w₁))).sub_const Real.pi
        have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, w₁) :=
          hasFDerivAt_snd (𝕜 := ℝ) (p := (θ, w₁))
        have hr := hf1.prodMk hf2
        have heq_id : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
            ContinuousLinearMap.id ℝ (ℝ × ℝ) := by ext ⟨u, v⟩ <;> simp
        rw [heq_id] at hr
        exact hr
      have hneg : HasFDerivAt (fun z : ℝ × ℝ => -z)
          (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (ρ₁ (θ - Real.pi, w₁)) :=
        (hasFDerivAt_id _).neg
      have hcomp := hneg.comp (θ, w₁) ((hρ₁_hasFDeriv (θ - Real.pi) w₁).comp (θ, w₁) hsh)
      rw [← hfun] at hcomp
      rw [hcomp.fderiv]
      have hd1 := hρ₁_det (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ w₁ hw₁
      dsimp only at hd1
      rw [(hρ₁_hasFDeriv (θ - Real.pi) w₁).fderiv] at hd1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.neg_apply, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
      exact hd1

    have hρ₁_lt : ∀ s₁ s₂ w₁ w₁' : ℝ,
        0 ≤ s₁ → s₁ < s₂ → s₂ ≤ Real.pi / 2 →
        w₁ ∈ Set.Ioo (-1 : ℝ) 1 → w₁' ∈ Set.Ioo (-1 : ℝ) 1 →
        ρ₁ (Real.pi / 2 + s₁, w₁) ≠ ρ₁ (Real.pi / 2 + s₂, w₁') := by
      intro s₁ s₂ w₁ w₁' hs₁0 hs12 hs₂pi hw₁ hw₁' heq
      rw [hρ₁_eq, hρ₁_eq] at heq
      have hsub1 : Real.pi / 2 + s₁ - Real.pi / 2 = s₁ := by ring
      have hsub2 : Real.pi / 2 + s₂ - Real.pi / 2 = s₂ := by ring
      rw [hsub1, hsub2] at heq
      have hx_eq : x₁ s₂ - x₁ s₁ = (1 / 16) * w₁' * f_sin s₂ - (1 / 16) * w₁ * f_sin s₁ := by
        have h := congrArg Prod.fst heq; dsimp at h; linarith
      have hy_eq : y₁ s₂ - y₁ s₁ = (1 / 16) * w₁ * f_cos s₁ - (1 / 16) * w₁' * f_cos s₂ := by
        have h := congrArg Prod.snd heq; dsimp at h; linarith
      by_cases hfar : s₁ ≤ b ∧ Real.pi / 2 - b ≤ s₂
      · have hy1_le : y₁ s₁ ≤ -1 / 3 := le_trans (hy₁_mono s₁ b hfar.1) hy₁_b_le
        have hy2_ge : 1 / 3 ≤ y₁ s₂ := by
          have hsym := hy₁_symm s₂
          have hle := le_trans (hy₁_mono (Real.pi / 2 - s₂) b (by linarith [hfar.2])) hy₁_b_le
          linarith
        have hc1 := hf_cos_bds s₁
        have hc2 := hf_cos_bds s₂
        nlinarith [hy_eq, hw₁.1, hw₁.2, hw₁'.1, hw₁'.2, hc1.1, hc1.2, hc2.1, hc2.2]
      · have hΔα_pi2 : α s₂ - α s₁ ≤ Real.pi / 2 := by
          by_cases h1 : s₁ ≤ b
          · have h2 : s₂ < Real.pi / 2 - b := lt_of_not_ge (fun hge => hfar ⟨h1, hge⟩)
            linarith [hα_le_pi2 s₂ (le_of_lt h2), (hα_bds s₁).1]
          · have h1' : b ≤ s₁ := le_of_not_ge h1
            linarith [(hα_bds s₂).2, hα_ge_pi2 s₁ h1']
        have hlip12 := hα_lip s₁ s₂ (le_of_lt hs12)
        let α_mid : ℝ := (α s₁ + α s₂) / 2
        let Δ : ℝ := (α s₂ - α s₁) / 2
        have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; linarith [hlip12.1]
        have hΔ_le : Δ ≤ Real.pi / 4 := by dsimp [Δ]; linarith
        let g_proj : ℝ → ℝ := fun u => Real.cos (α u - α_mid)
        have hg_cont : Continuous g_proj :=
          Real.continuous_cos.comp (hα_sm.continuous.sub continuous_const)
        have hx_diff : x₁ s₂ - x₁ s₁ = v₀ * intervalIntegral f_cos s₁ s₂ MeasureTheory.volume := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 s₁)
            (hf_cos_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) s₁ s₂)
          dsimp [x₁]; rw [← hsp]; ring
        have hy_diff : y₁ s₂ - y₁ s₁ = v₀ * intervalIntegral f_sin s₁ s₂ MeasureTheory.volume := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 s₁)
            (hf_sin_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) s₁ s₂)
          dsimp [y₁]; rw [← hsp]; ring
        have hLHS_eq : (x₁ s₂ - x₁ s₁) * Real.cos α_mid + (y₁ s₂ - y₁ s₁) * Real.sin α_mid =
            v₀ * intervalIntegral g_proj s₁ s₂ MeasureTheory.volume := by
          rw [hx_diff, hy_diff]
          have hlin : (fun u => f_cos u * Real.cos α_mid + f_sin u * Real.sin α_mid) = g_proj := by
            funext u; dsimp [f_cos, f_sin, g_proj]; rw [Real.cos_sub]
          rw [← hlin]
          have hi1 : IntervalIntegrable (fun u => f_cos u * Real.cos α_mid) MeasureTheory.volume s₁ s₂ :=
            (hf_cos_sm.continuous.intervalIntegrable s₁ s₂).mul_const (Real.cos α_mid)
          have hi2 : IntervalIntegrable (fun u => f_sin u * Real.sin α_mid) MeasureTheory.volume s₁ s₂ :=
            (hf_sin_sm.continuous.intervalIntegrable s₁ s₂).mul_const (Real.sin α_mid)
          rw [intervalIntegral.integral_add hi1 hi2,
            intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
          ring
        have hsqrt_gt : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
          have hsq : (7 / 10 : ℝ) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
            rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        have hLHS_gt : (7 / 10 : ℝ) * (s₂ - s₁) <
            v₀ * intervalIntegral g_proj s₁ s₂ MeasureTheory.volume := by
          have hint_ge : (7 / 10 : ℝ) * (s₂ - s₁) ≤
              intervalIntegral g_proj s₁ s₂ MeasureTheory.volume := by
            calc (7 / 10 : ℝ) * (s₂ - s₁)
                = intervalIntegral (fun _ => (7 / 10 : ℝ)) s₁ s₂ MeasureTheory.volume := by
                    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
              _ ≤ intervalIntegral g_proj s₁ s₂ MeasureTheory.volume := by
                  apply intervalIntegral.integral_mono_on (le_of_lt hs12)
                    intervalIntegrable_const (hg_cont.intervalIntegrable s₁ s₂)
                  intro u hu
                  have hu1 : α s₁ ≤ α u := by linarith [(hα_lip s₁ u hu.1).1]
                  have hu2 : α u ≤ α s₂ := by linarith [(hα_lip u s₂ hu.2).1]
                  have habs : |α u - α_mid| ≤ Real.pi / 4 := by
                    rw [abs_le]; dsimp [α_mid]; exact ⟨by linarith, by linarith⟩
                  have hcos_ge := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (α u - α_mid))
                    (by linarith) habs
                  rw [Real.cos_abs, Real.cos_pi_div_four] at hcos_ge
                  dsimp [g_proj]; linarith
          nlinarith [hv₀_gt1, hs12]
        have hRHS_eq : ((1 / 16) * w₁' * f_sin s₂ - (1 / 16) * w₁ * f_sin s₁) * Real.cos α_mid +
            ((1 / 16) * w₁ * f_cos s₁ - (1 / 16) * w₁' * f_cos s₂) * Real.sin α_mid =
            ((w₁ + w₁') / 16) * Real.sin Δ := by
          have hsum : ((w₁ + w₁') / 16) * Real.sin Δ =
              (w₁ / 16) * Real.sin (α_mid - α s₁) + (w₁' / 16) * Real.sin (α s₂ - α_mid) := by
            have h1 : α_mid - α s₁ = Δ := by dsimp [α_mid, Δ]; ring
            have h2 : α s₂ - α_mid = Δ := by dsimp [α_mid, Δ]; ring
            rw [h1, h2]; ring
          rw [hsum, Real.sin_sub, Real.sin_sub]
          dsimp [f_sin, f_cos]; ring
        have hRHS_le : ((w₁ + w₁') / 16) * Real.sin Δ ≤ (8 / 15 : ℝ) * (s₂ - s₁) := by
          have hsin_nn : 0 ≤ Real.sin Δ :=
            Real.sin_nonneg_of_nonneg_of_le_pi hΔ_nn (by linarith)
          have hsin_le : Real.sin Δ ≤ Δ := Real.sin_le hΔ_nn
          have hw_sum : (w₁ + w₁') / 16 ≤ 1 / 8 := by linarith [hw₁.2, hw₁'.2]
          have h1 : ((w₁ + w₁') / 16) * Real.sin Δ ≤ (1 / 8) * Δ := by
            nlinarith
          have h2 : (1 / 8) * Δ = (α s₂ - α s₁) / 16 := by dsimp [Δ]; ring
          linarith [hlip12.2]
        have htot : (x₁ s₂ - x₁ s₁) * Real.cos α_mid + (y₁ s₂ - y₁ s₁) * Real.sin α_mid =
            ((w₁ + w₁') / 16) * Real.sin Δ := by
          rw [hx_eq, hy_eq]; exact hRHS_eq
        rw [hLHS_eq] at htot
        linarith
    have hρ₁_inj : Set.InjOn ρ₁ (Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1)) := by
      rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ heq
      rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
      · exfalso
        have he1 : θ₁ = Real.pi / 2 + (θ₁ - Real.pi / 2) := by ring
        have he2 : θ₂ = Real.pi / 2 + (θ₂ - Real.pi / 2) := by ring
        rw [he1, he2] at heq
        exact hρ₁_lt (θ₁ - Real.pi / 2) (θ₂ - Real.pi / 2) w₁ w₂
          (by linarith [hθ₁.1]) (by linarith) (by linarith [hθ₂.2]) hw₁ hw₂ heq
      · congr 1
        rw [hρ₁_eq, hρ₁_eq] at heq
        let s := θ₁ - Real.pi / 2
        have h1 : (w₁ - w₂) * f_sin s = 0 := by
          have h := congrArg Prod.fst heq; dsimp at h; linarith
        have h2 : (w₁ - w₂) * f_cos s = 0 := by
          have h := congrArg Prod.snd heq; dsimp at h; linarith
        have hcs : f_cos s ^ 2 + f_sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq (α s)
        have hsq : (w₁ - w₂) ^ 2 = 0 := by
          calc (w₁ - w₂) ^ 2 = (w₁ - w₂) ^ 2 * (f_cos s ^ 2 + f_sin s ^ 2) := by rw [hcs, mul_one]
            _ = ((w₁ - w₂) * f_cos s) ^ 2 + ((w₁ - w₂) * f_sin s) ^ 2 := by ring
            _ = 0 := by rw [h1, h2]; ring
        nlinarith
      · exfalso
        have he1 : θ₁ = Real.pi / 2 + (θ₁ - Real.pi / 2) := by ring
        have he2 : θ₂ = Real.pi / 2 + (θ₂ - Real.pi / 2) := by ring
        rw [he1, he2] at heq
        exact hρ₁_lt (θ₂ - Real.pi / 2) (θ₁ - Real.pi / 2) w₂ w₁
          (by linarith [hθ₂.1]) (by linarith) (by linarith [hθ₁.2]) hw₂ hw₁ heq.symm
    have hρ₂_inj : Set.InjOn ρ₂ (Set.prod (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) (Set.Ioo (-1 : ℝ) 1)) := by
      rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ heq
      rw [hρ₂_eq, hρ₂_eq, neg_inj] at heq
      dsimp only at hθ₁ hw₁ hθ₂ hw₂ heq
      have hp := @hρ₁_inj (θ₁ - Real.pi, w₁) ⟨⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩, hw₁⟩
        (θ₂ - Real.pi, w₂) ⟨⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩, hw₂⟩ heq
      apply Prod.ext
      · have h := (Prod.mk.inj hp).1; linarith
      · exact (Prod.mk.inj hp).2
    have hγ₁_inj : Set.InjOn γ₁ (Set.Icc (Real.pi / 2) Real.pi) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hr : ρ₁ (θ₁, 0) = ρ₁ (θ₂, 0) := by dsimp [ρ₁]; simp [heq]
      exact congrArg Prod.fst (hρ₁_inj ⟨hθ₁, h0⟩ ⟨hθ₂, h0⟩ hr)
    have hγ₂_inj : Set.InjOn γ₂ (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      dsimp [γ₂] at heq
      rw [neg_inj] at heq
      have hp := hγ₁_inj ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
        ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩ heq
      linarith
    have hγ₁_int : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        (γ₁ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (γ₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro θ hθ; dsimp [γ₁]
      have hx := hx₁_ioo (θ - Real.pi / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hy := hy₁_icc (θ - Real.pi / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, hy⟩
    have hγ₂_int : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        (γ₂ θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧ (γ₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro θ hθ; dsimp [γ₂]
      have hb := hγ₁_int (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact ⟨⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩,
        ⟨by linarith [hb.2.2], by linarith [hb.2.1]⟩⟩

    exact ⟨v₀, γ₁, γ₂, hv₀_gt1, hv₀_col, hγ₁_sm, hγ₂_sm, hγ₁_spd, hγ₂_spd, hγ_col,
      hγ₁_inj, hγ₂_inj, hγ₁_int, hγ₂_int, hγ₁_star, hγ₂_star,
      hρ₁_inj, hρ₂_inj, hρ₁_box, hρ₂_box, hρ₁_det, hρ₂_det⟩

  
  have h_s2 :
      ∀ (δ₁ δ₂ v₀ : ℝ),
        0 < δ₁ → δ₁ < Real.pi / 2 →
        0 < δ₂ → δ₂ < Real.pi / 2 →
        0 < v₀ → v₀ * (Real.pi / 32) ≤ 1 / 6 →
        ∃ (σ₁ σ₂ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) σ₁ ∧
          ContDiff ℝ (⊤ : ℕ∞) σ₂ ∧
          (∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv σ₁ θ) ∧
          σ₁ 0 = δ₁ ∧
          σ₁ (Real.pi / 2) = 2 * Real.pi - δ₁ ∧
          (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv σ₂ θ) ∧
          σ₂ Real.pi = δ₂ ∧
          σ₂ (3 * Real.pi / 2) = 2 * Real.pi - δ₂ ∧
          (∀ s ∈ Set.Icc (-(Real.pi / 32)) (Real.pi / 32),
            σ₁ s = δ₁ + δ₁ * v₀ * s ∧
            σ₁ (Real.pi / 2 + s) = 2 * Real.pi - δ₁ + δ₁ * v₀ * s ∧
            σ₂ (Real.pi + s) = δ₂ + δ₂ * v₀ * s ∧
            σ₂ (3 * Real.pi / 2 + s) = 2 * Real.pi - δ₂ + δ₂ * v₀ * s) := by
    clear h_s1
    intro δ₁ δ₂ v₀ hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt hv₀_pos hv₀_col
    have hST_smooth : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((hST_smooth.add contDiff_const).sub
        (hST_smooth.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hSymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x
      have h0a := Real.smoothTransition.nonneg x
      have h0b := Real.smoothTransition.le_one x
      have h1a := Real.smoothTransition.nonneg (1 - x)
      have h1b := Real.smoothTransition.le_one (1 - x)
      unfold symmStep
      exact ⟨by linarith, by linarith⟩
    let a : ℝ := Real.pi / 32
    have ha_pos : 0 < a := by dsimp [a]; linarith [Real.pi_pos]
    let ψ_mid : ℝ → ℝ := fun u => symmStep ((u - a) / a) - symmStep ((u - 14 * a) / a)
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_mid :=
      (hSymm_smooth.comp ((contDiff_id.sub contDiff_const).div_const a)).sub
        (hSymm_smooth.comp ((contDiff_id.sub contDiff_const).div_const a))
    have hψ_zero_left : ∀ u : ℝ, u ≤ a → ψ_mid u = 0 := by
      intro u hu
      dsimp [ψ_mid]
      rw [hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt ha_pos)),
        hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt ha_pos)), sub_self]
    have hψ_zero_right : ∀ u : ℝ, 15 * a ≤ u → ψ_mid u = 0 := by
      intro u hu
      dsimp [ψ_mid]
      rw [hSymm_one _ ((one_le_div ha_pos).mpr (by linarith)),
        hSymm_one _ ((one_le_div ha_pos).mpr (by linarith)), sub_self]
    have hψ_one_mid : ∀ u ∈ Set.Icc (2 * a) (14 * a), ψ_mid u = 1 := by
      intro u hu
      dsimp [ψ_mid]
      rw [hSymm_one _ ((one_le_div ha_pos).mpr (by linarith [hu.1])),
        hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (le_of_lt ha_pos)), sub_zero]
    have hψ_bounds : ∀ u : ℝ, 0 ≤ ψ_mid u ∧ ψ_mid u ≤ 1 := by
      intro u
      dsimp [ψ_mid]
      rcases le_total u (14 * a) with hu | hu
      · rw [hSymm_zero ((u - 14 * a) / a)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt ha_pos)), sub_zero]
        exact hSymm_bounds _
      · rw [hSymm_one ((u - a) / a) ((one_le_div ha_pos).mpr (by linarith))]
        have hb := hSymm_bounds ((u - 14 * a) / a)
        exact ⟨by linarith, by linarith⟩
    let I_mid : ℝ := intervalIntegral ψ_mid 0 (Real.pi / 2) MeasureTheory.volume
    have h16a : Real.pi / 2 = 16 * a := by dsimp [a]; ring
    have hI_mid_ge : 12 * a ≤ I_mid := by
      have hint1 : IntervalIntegrable ψ_mid MeasureTheory.volume 0 (2 * a) :=
        hψ_smooth.continuous.intervalIntegrable 0 (2 * a)
      have hint2 : IntervalIntegrable ψ_mid MeasureTheory.volume (2 * a) (14 * a) :=
        hψ_smooth.continuous.intervalIntegrable (2 * a) (14 * a)
      have hint3 : IntervalIntegrable ψ_mid MeasureTheory.volume (14 * a) (Real.pi / 2) :=
        hψ_smooth.continuous.intervalIntegrable (14 * a) (Real.pi / 2)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint1
        (hψ_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (2 * a) (Real.pi / 2))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint2 hint3
      have h_nonneg1 : 0 ≤ intervalIntegral ψ_mid 0 (2 * a) MeasureTheory.volume :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => (hψ_bounds u).1)
      have h_nonneg3 : 0 ≤ intervalIntegral ψ_mid (14 * a) (Real.pi / 2) MeasureTheory.volume :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => (hψ_bounds u).1)
      have h_eq2 : intervalIntegral ψ_mid (2 * a) (14 * a) MeasureTheory.volume = 12 * a := by
        have hcongr : Set.EqOn ψ_mid (fun _ => (1 : ℝ)) (Set.uIcc (2 * a) (14 * a)) := by
          rw [Set.uIcc_of_le (by linarith)]
          exact fun u hu => hψ_one_mid u hu
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      dsimp [I_mid]
      linarith
    have hI_mid_pos : 0 < I_mid := by linarith
    have hI_mid_ne : I_mid ≠ 0 := ne_of_gt hI_mid_pos
    let mkSigma : ℝ → ℝ → ℝ := fun δ θ =>
      let C_δ := ((2 * Real.pi - 2 * δ) - δ * v₀ * (Real.pi / 2 - I_mid)) / I_mid
      δ + intervalIntegral (fun u => (1 - ψ_mid u) * (δ * v₀) + ψ_mid u * C_δ) 0 θ MeasureTheory.volume
    have h_univ : ∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 →
        ContDiff ℝ (⊤ : ℕ∞) (mkSigma δ) ∧
        (∀ θ : ℝ, 0 < deriv (mkSigma δ) θ) ∧
        mkSigma δ 0 = δ ∧
        mkSigma δ (Real.pi / 2) = 2 * Real.pi - δ ∧
        (∀ s ∈ Set.Icc (-a) a,
          mkSigma δ s = δ + δ * v₀ * s ∧
          mkSigma δ (Real.pi / 2 + s) = 2 * Real.pi - δ + δ * v₀ * s) := by
      intro δ hδ_pos hδ_lt
      let C_δ : ℝ := ((2 * Real.pi - 2 * δ) - δ * v₀ * (Real.pi / 2 - I_mid)) / I_mid
      have hrem_le : δ * v₀ * (Real.pi / 2 - I_mid) ≤ (2 / 3) * δ := by
        have h1 : Real.pi / 2 - I_mid ≤ 4 * a := by linarith
        have h2 : δ * v₀ * (Real.pi / 2 - I_mid) ≤ δ * v₀ * (4 * a) := by
          nlinarith [mul_pos hδ_pos hv₀_pos]
        have h3 : δ * v₀ * (4 * a) = 4 * δ * (v₀ * a) := by ring
        have h4 : v₀ * a ≤ 1 / 6 := hv₀_col
        nlinarith
      have hC_pos : 0 < C_δ := by
        apply div_pos _ hI_mid_pos
        linarith [Real.pi_pos]
      let g : ℝ → ℝ := fun u => (1 - ψ_mid u) * (δ * v₀) + ψ_mid u * C_δ
      have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
        ((contDiff_const.sub hψ_smooth).mul contDiff_const).add (hψ_smooth.mul contDiff_const)
      have hg_pos : ∀ u : ℝ, 0 < g u := by
        intro u
        have hb := hψ_bounds u
        have hdv_pos : 0 < δ * v₀ := mul_pos hδ_pos hv₀_pos
        dsimp [g]
        rcases le_total (δ * v₀) C_δ with hle | hle
        · nlinarith [hb.1, hb.2]
        · nlinarith [hb.1, hb.2]
      let G : ℝ → ℝ := fun θ => intervalIntegral g 0 θ MeasureTheory.volume
      have hG_hasDeriv : ∀ θ : ℝ, HasDerivAt G (g θ) θ := fun θ =>
        intervalIntegral.integral_hasDerivAt_right
          (hg_smooth.continuous.intervalIntegrable 0 θ)
          (hg_smooth.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
          hg_smooth.continuous.continuousAt
      have hmk_hasDeriv : ∀ θ : ℝ, HasDerivAt (mkSigma δ) (g θ) θ := by
        intro θ
        change HasDerivAt (fun x => δ + G x) (g θ) θ
        simpa using (hG_hasDeriv θ).const_add δ
      have hmk_diff : Differentiable ℝ (mkSigma δ) := fun θ => (hmk_hasDeriv θ).differentiableAt
      have hmk_deriv : deriv (mkSigma δ) = g := funext fun θ => (hmk_hasDeriv θ).deriv
      have hmk_smooth : ContDiff ℝ (⊤ : ℕ∞) (mkSigma δ) := by
        rw [contDiff_infty]
        intro n
        induction n with
        | zero => exact contDiff_zero.mpr hmk_diff.continuous
        | succ n _ =>
            change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (mkSigma δ)
            rw [contDiff_succ_iff_deriv]
            refine ⟨hmk_diff, by simp, ?_⟩
            rw [hmk_deriv]
            exact hg_smooth.of_le (by exact_mod_cast le_top)
      have hmk_0 : mkSigma δ 0 = δ := by
        show δ + intervalIntegral g 0 0 MeasureTheory.volume = δ
        rw [intervalIntegral.integral_same, add_zero]
      have hmk_pi2 : mkSigma δ (Real.pi / 2) = 2 * Real.pi - δ := by
        show δ + intervalIntegral g 0 (Real.pi / 2) MeasureTheory.volume = 2 * Real.pi - δ
        have hg_eq : g = fun u => δ * v₀ + (C_δ - δ * v₀) * ψ_mid u := by
          funext u; dsimp [g]; ring
        rw [hg_eq, intervalIntegral.integral_add
          (intervalIntegrable_const)
          ((hψ_smooth.continuous.intervalIntegrable 0 (Real.pi / 2)).const_mul _),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul]
        change δ + (Real.pi / 2 * (δ * v₀) + (C_δ - δ * v₀) * I_mid) = 2 * Real.pi - δ
        have hC_mul : C_δ * I_mid = (2 * Real.pi - 2 * δ) - δ * v₀ * (Real.pi / 2 - I_mid) :=
          div_mul_cancel₀ _ hI_mid_ne
        linarith
      have hmk_col : ∀ s ∈ Set.Icc (-a) a,
          mkSigma δ s = δ + δ * v₀ * s ∧
          mkSigma δ (Real.pi / 2 + s) = 2 * Real.pi - δ + δ * v₀ * s := by
        intro s hs
        constructor
        · show δ + intervalIntegral g 0 s MeasureTheory.volume = δ + δ * v₀ * s
          have hcongr : Set.EqOn g (fun _ => δ * v₀) (Set.uIcc 0 s) := by
            intro u hu
            have hua : u ≤ a := by
              rcases le_total 0 s with hs0 | hs0
              · rw [Set.uIcc_of_le hs0] at hu; linarith [hu.2, hs.2]
              · rw [Set.uIcc_of_ge hs0] at hu; linarith [hu.2, ha_pos]
            dsimp [g]
            rw [hψ_zero_left u hua]
            ring
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
          ring
        · show δ + intervalIntegral g 0 (Real.pi / 2 + s) MeasureTheory.volume =
              2 * Real.pi - δ + δ * v₀ * s
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
            (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) (Real.pi / 2 + s))
          have hcongr : Set.EqOn g (fun _ => δ * v₀) (Set.uIcc (Real.pi / 2) (Real.pi / 2 + s)) := by
            intro u hu
            have hu15 : 15 * a ≤ u := by
              rcases le_total 0 s with hs0 | hs0
              · rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1, h16a]
              · rw [Set.uIcc_of_ge (by linarith)] at hu; linarith [hu.1, hs.1, h16a]
            dsimp [g]
            rw [hψ_zero_right u hu15]
            ring
          rw [← hsplit, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
            smul_eq_mul]
          have hbase : δ + intervalIntegral g 0 (Real.pi / 2) MeasureTheory.volume =
              2 * Real.pi - δ := hmk_pi2
          linarith
      exact ⟨hmk_smooth, fun θ => by rw [hmk_deriv]; exact hg_pos θ, hmk_0, hmk_pi2, hmk_col⟩
    obtain ⟨hσ₁_sm, hσ₁_pos, hσ₁_0, hσ₁_pi2, hσ₁_col⟩ := h_univ δ₁ hδ₁_pos hδ₁_lt
    obtain ⟨hσ₂_sm, hσ₂_pos, hσ₂_0, hσ₂_pi2, hσ₂_col⟩ := h_univ δ₂ hδ₂_pos hδ₂_lt
    refine ⟨mkSigma δ₁, fun θ => mkSigma δ₂ (θ - Real.pi), hσ₁_sm,
      hσ₂_sm.comp (contDiff_id.sub contDiff_const),
      fun θ _ => hσ₁_pos θ, hσ₁_0, hσ₁_pi2, ?_, ?_, ?_, ?_⟩
    · intro θ _
      rw [deriv_comp_sub_const]
      exact hσ₂_pos (θ - Real.pi)
    · simp [hσ₂_0]
    · dsimp only
      have hsub : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
      rw [hsub, hσ₂_pi2]
    · intro s hs
      obtain ⟨hc1a, hc1b⟩ := hσ₁_col s hs
      obtain ⟨hc2a, hc2b⟩ := hσ₂_col s hs
      refine ⟨hc1a, hc1b, ?_, ?_⟩
      · dsimp only
        have hsub : Real.pi + s - Real.pi = s := by ring
        rw [hsub, hc2a]
      · dsimp only
        have hsub : 3 * Real.pi / 2 + s - Real.pi = Real.pi / 2 + s := by ring
        rw [hsub, hc2b]

  
  have h_s3 :
      ∀ (K₁ K₂ : Knot) (m₁ m₂ : ℤ) (ε : ℝ)
        (τ₁ τ₂ β_box : ℝ × (ℝ × ℝ) → R3) (δ₁ δ₂ v₀ : ℝ)
        (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
        (ε = 1 ∨ ε = -1) →
        IsFramedTube K₁ m₁ τ₁ →
        IsFramedTube K₂ m₂ τ₂ →
        ContDiff ℝ (⊤ : ℕ∞) β_box →
        (∀ p ∈ openBandBox3,
          let L := fderiv ℝ β_box p
          0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) →
        0 < δ₁ → δ₁ < Real.pi / 2 →
        0 < δ₂ → δ₂ < Real.pi / 2 →
        0 < v₀ → v₀ * (Real.pi / 32) ≤ 1 / 6 →
        (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
          τ₁ (θ, w) = β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) →
        (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
          τ₂ (ε * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε * w.2)) =
            β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) →
        ContDiff ℝ (⊤ : ℕ∞) σ₁ →
        ContDiff ℝ (⊤ : ℕ∞) σ₂ →
        (∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv σ₁ θ) →
        (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv σ₂ θ) →
        (∀ s ∈ Set.Icc (-(Real.pi / 32)) (Real.pi / 32),
          σ₁ s = δ₁ + δ₁ * v₀ * s ∧
          σ₁ (Real.pi / 2 + s) = 2 * Real.pi - δ₁ + δ₁ * v₀ * s ∧
          σ₂ (Real.pi + s) = δ₂ + δ₂ * v₀ * s ∧
          σ₂ (3 * Real.pi / 2 + s) = 2 * Real.pi - δ₂ + δ₂ * v₀ * s) →
        ContDiff ℝ (⊤ : ℕ∞) γ₁ →
        ContDiff ℝ (⊤ : ℕ∞) γ₂ →
        (∀ θ : ℝ, (deriv γ₁ θ).1 ^ 2 + (deriv γ₁ θ).2 ^ 2 = v₀ ^ 2) →
        (∀ θ : ℝ, (deriv γ₂ θ).1 ^ 2 + (deriv γ₂ θ).2 ^ 2 = v₀ ^ 2) →
        (∀ s ∈ Set.Icc (-(Real.pi / 32)) (Real.pi / 32),
          γ₁ (Real.pi / 2 + s) = (-1 + v₀ * s, -3 / 4) ∧
          γ₁ (Real.pi + s) = (-1 - v₀ * s, 3 / 4) ∧
          γ₂ (3 * Real.pi / 2 + s) = (1 - v₀ * s, 3 / 4) ∧
          γ₂ (2 * Real.pi + s) = (1 + v₀ * s, -3 / 4)) →
        (let ρ₁ := fun p : ℝ × ℝ =>
          ((γ₁ p.1).1 - (1 / 16) * p.2 * ((deriv γ₁ p.1).2 / v₀),
           (γ₁ p.1).2 + (1 / 16) * p.2 * ((deriv γ₁ p.1).1 / v₀))
         let ρ₂ := fun p : ℝ × ℝ =>
          ((γ₂ p.1).1 - (1 / 16) * p.2 * ((deriv γ₂ p.1).2 / v₀),
           (γ₂ p.1).2 + (1 / 16) * p.2 * ((deriv γ₂ p.1).1 / v₀))
         (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           (ρ₁ (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-3 / 16) ∧ (ρ₁ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
         (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           (ρ₂ (θ, w₁)).1 ∈ Set.Ioo (3 / 16 : ℝ) 1 ∧ (ρ₂ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
         (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           let J := fderiv ℝ ρ₁ (θ, w₁)
           0 < (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1) ∧
         (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           let J := fderiv ℝ ρ₂ (θ, w₁)
           0 < (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1)) →
        ∃ τ_sum : ℝ × (ℝ × ℝ) → R3,
          ContDiff ℝ (⊤ : ℕ∞) τ_sum ∧
          (∀ θ w, τ_sum (θ + 2 * Real.pi, w) = τ_sum (θ, w)) ∧
          (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
            let L := fderiv ℝ τ_sum (θ, w)
            0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
          (∀ w ∈ openDisk2 1,
            (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
              τ_sum (θ, w) = τ₁ (σ₁ θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
            (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
              let d := deriv γ₁ θ
              let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
              τ_sum (θ, w) =
                β_box ((γ₁ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
                  ((γ₁ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
            (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
              τ_sum (θ, w) =
                τ₂ (ε * σ₂ θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2))) ∧
            (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
              let d := deriv γ₂ θ
              let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
              τ_sum (θ, w) =
                β_box ((γ₂ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
                  ((γ₂ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)))) := by
    clear h_s1 h_s2
    intro K₁ K₂ m₁ m₂ ε τ₁ τ₂ β_box δ₁ δ₂ v₀ σ₁ σ₂ γ₁ γ₂
      hε hT₁ hT₂ hβ_sm hβ_det hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt hv₀_pos hv₀_col
      hOv₁ hOv₂ hσ₁_sm hσ₂_sm hσ₁_deriv hσ₂_deriv hσ_col
      hγ₁_sm hγ₂_sm hγ₁_spd hγ₂_spd hγ_col hRibbons
    obtain ⟨hρ₁_box, hρ₂_box, hρ₁_det, hρ₂_det⟩ := hRibbons
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi
    have hv₀_ne : v₀ ≠ 0 := ne_of_gt hv₀_pos
    have hδ₁_ne : δ₁ ≠ 0 := ne_of_gt hδ₁_pos
    have hδ₂_ne : δ₂ ≠ 0 := ne_of_gt hδ₂_pos
    have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    let a : ℝ := Real.pi / 32
    have ha_pos : 0 < a := by dsimp [a]; linarith

    have hClamp_sm : ContDiff ℝ (⊤ : ℕ∞) frame6ClampDisk := by
      let sc : ℝ × ℝ → ℝ := fun w => 1 - Real.smoothTransition (2 * (w.1 ^ 2 + w.2 ^ 2 - 1))
      have hsc : ContDiff ℝ (⊤ : ℕ∞) sc :=
        contDiff_const.sub (Real.smoothTransition.contDiff.comp
          (contDiff_const.mul (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const)))
      exact (hsc.mul contDiff_fst).prodMk (hsc.mul contDiff_snd)
    have hClamp_id : ∀ w ∈ openDisk2 1, frame6ClampDisk w = w := by
      intro w hw
      change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
      unfold frame6ClampDisk; dsimp only
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      ext <;> ring
    have hClamp_half_disk : ∀ w : ℝ × ℝ,
        ((1 / 2) * (frame6ClampDisk w).1, (1 / 2) * (frame6ClampDisk w).2) ∈ openDisk2 1 := by
      intro w
      show ((1 / 2) * (frame6ClampDisk w).1) ^ 2 + ((1 / 2) * (frame6ClampDisk w).2) ^ 2 < 1 ^ 2
      unfold frame6ClampDisk; dsimp only
      let t := Real.smoothTransition (2 * (w.1 ^ 2 + w.2 ^ 2 - 1))
      rcases lt_or_ge (w.1 ^ 2 + w.2 ^ 2) (3 / 2) with hlt | hge
      · have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
        have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
        have htsq : (1 - t) ^ 2 ≤ 1 := by nlinarith
        have hws : 0 ≤ w.1 ^ 2 + w.2 ^ 2 := by positivity
        have heq : ((1 / 2) * ((1 - t) * w.1)) ^ 2 + ((1 / 2) * ((1 - t) * w.2)) ^ 2 =
            (1 / 4) * (1 - t) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
        rw [heq]; nlinarith
      · have ht1 : t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        change ((1 / 2) * ((1 - t) * w.1)) ^ 2 + ((1 / 2) * ((1 - t) * w.2)) ^ 2 < 1 ^ 2
        rw [ht1]; norm_num

    have hdγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv γ₁) := by
      rw [contDiff_infty]; intro n
      have h1 : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) γ₁ :=
        hγ₁_sm.of_le (by exact_mod_cast le_top)
      exact h1.deriv'
    have hdγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv γ₂) := by
      rw [contDiff_infty]; intro n
      have h1 : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) γ₂ :=
        hγ₂_sm.of_le (by exact_mod_cast le_top)
      exact h1.deriv'
    let ρ₁ : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((γ₁ p.1).1 - (1 / 16) * p.2 * ((deriv γ₁ p.1).2 / v₀),
       (γ₁ p.1).2 + (1 / 16) * p.2 * ((deriv γ₁ p.1).1 / v₀))
    let ρ₂ : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((γ₂ p.1).1 - (1 / 16) * p.2 * ((deriv γ₂ p.1).2 / v₀),
       (γ₂ p.1).2 + (1 / 16) * p.2 * ((deriv γ₂ p.1).1 / v₀))
    change ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (ρ₁ (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-3 / 16) ∧
      (ρ₁ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) at hρ₁_box
    change ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (ρ₂ (θ, w₁)).1 ∈ Set.Ioo (3 / 16 : ℝ) 1 ∧
      (ρ₂ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) at hρ₂_box
    have hρ₁_sm : ContDiff ℝ (⊤ : ℕ∞) ρ₁ :=
      ((contDiff_fst.comp (hγ₁_sm.comp contDiff_fst)).sub
        ((contDiff_const.mul contDiff_snd).mul
          ((contDiff_snd.comp (hdγ₁_sm.comp contDiff_fst)).div_const v₀))).prodMk
      ((contDiff_snd.comp (hγ₁_sm.comp contDiff_fst)).add
        ((contDiff_const.mul contDiff_snd).mul
          ((contDiff_fst.comp (hdγ₁_sm.comp contDiff_fst)).div_const v₀)))
    have hρ₂_sm : ContDiff ℝ (⊤ : ℕ∞) ρ₂ :=
      ((contDiff_fst.comp (hγ₂_sm.comp contDiff_fst)).sub
        ((contDiff_const.mul contDiff_snd).mul
          ((contDiff_snd.comp (hdγ₂_sm.comp contDiff_fst)).div_const v₀))).prodMk
      ((contDiff_snd.comp (hγ₂_sm.comp contDiff_fst)).add
        ((contDiff_const.mul contDiff_snd).mul
          ((contDiff_fst.comp (hdγ₂_sm.comp contDiff_fst)).div_const v₀)))

    let B₁ : ℝ × (ℝ × ℝ) → R3 := fun p =>
      let wc := frame6ClampDisk p.2
      τ₁ (σ₁ p.1, ((1 / 2) * wc.1, (1 / 2) * wc.2))
    let B₂ : ℝ × (ℝ × ℝ) → R3 := fun p =>
      let wc := frame6ClampDisk p.2
      let r := ρ₁ (p.1, wc.1)
      β_box (r.1, (r.2, (1 / 16) * wc.2))
    let B₃ : ℝ × (ℝ × ℝ) → R3 := fun p =>
      let wc := frame6ClampDisk p.2
      τ₂ (ε * σ₂ p.1, (1 / 4 + (1 / 16) * wc.1, (1 / 16) * ε * wc.2))
    let B₄ : ℝ × (ℝ × ℝ) → R3 := fun p =>
      let wc := frame6ClampDisk p.2
      let r := ρ₂ (p.1, wc.1)
      β_box (r.1, (r.2, (1 / 16) * wc.2))

    have hwc_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => frame6ClampDisk p.2) :=
      hClamp_sm.comp contDiff_snd
    have hB₁_sm : ContDiff ℝ (⊤ : ℕ∞) B₁ :=
      hT₁.1.comp ((hσ₁_sm.comp contDiff_fst).prodMk
        ((contDiff_const.mul (contDiff_fst.comp hwc_sm)).prodMk
         (contDiff_const.mul (contDiff_snd.comp hwc_sm))))
    have hB₂_sm : ContDiff ℝ (⊤ : ℕ∞) B₂ := by
      have hr_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => ρ₁ (p.1, (frame6ClampDisk p.2).1)) :=
        hρ₁_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp hwc_sm))
      exact hβ_sm.comp ((contDiff_fst.comp hr_sm).prodMk
        ((contDiff_snd.comp hr_sm).prodMk (contDiff_const.mul (contDiff_snd.comp hwc_sm))))
    have hB₃_sm : ContDiff ℝ (⊤ : ℕ∞) B₃ :=
      hT₂.1.comp ((contDiff_const.mul (hσ₂_sm.comp contDiff_fst)).prodMk
        ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp hwc_sm))).prodMk
         (contDiff_const.mul (contDiff_snd.comp hwc_sm))))
    have hB₄_sm : ContDiff ℝ (⊤ : ℕ∞) B₄ := by
      have hr_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => ρ₂ (p.1, (frame6ClampDisk p.2).1)) :=
        hρ₂_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp hwc_sm))
      exact hβ_sm.comp ((contDiff_fst.comp hr_sm).prodMk
        ((contDiff_snd.comp hr_sm).prodMk (contDiff_const.mul (contDiff_snd.comp hwc_sm))))

    let τ_base : ℝ × (ℝ × ℝ) → R3 := fun p =>
      if p.1 ≤ Real.pi / 2 then B₁ p
      else if p.1 ≤ Real.pi then B₂ p
      else if p.1 ≤ 3 * Real.pi / 2 then B₃ p
      else B₄ p
    let τ_sum : ℝ × (ℝ × ℝ) → R3 := fun p =>
      τ_base (p.1 - 2 * Real.pi * (Int.floor (p.1 / (2 * Real.pi)) : ℝ), p.2)

    have hτ_per : ∀ θ w, τ_sum (θ + 2 * Real.pi, w) = τ_sum (θ, w) := by
      intro θ w
      have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        field_simp [h2pi_ne]
      dsimp [τ_sum]
      congr 1; apply Prod.ext
      · dsimp; rw [hdiv, Int.floor_add_one]; push_cast; ring
      · rfl

    have h_aff_deriv : ∀ (f : ℝ → ℝ × ℝ) (c c₁ sgn c₂ s : ℝ),
        s ∈ Set.Ioo (-a) a →
        (∀ u ∈ Set.Icc (-a) a, f (c + u) = (c₁ + sgn * v₀ * u, c₂)) →
        deriv f (c + s) = (sgn * v₀, 0) := by
      intro f c c₁ sgn c₂ s hs haff
      let t₀ := c + s
      have hev : f =ᶠ[nhds t₀] (fun t => (c₁ + sgn * v₀ * (t - c), c₂)) := by
        apply Filter.eventuallyEq_of_mem
          (isOpen_Ioo.mem_nhds (s := Set.Ioo (c - a) (c + a))
            ⟨by dsimp [t₀]; linarith [hs.1], by dsimp [t₀]; linarith [hs.2]⟩)
        intro t ht
        have hmem : t - c ∈ Set.Icc (-a) a := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have heq := haff (t - c) hmem
        have hadd : c + (t - c) = t := by ring
        rw [hadd] at heq; exact heq
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => c₁ + sgn * v₀ * (t - c)) (sgn * v₀) t₀ := by
        simpa using (((hasDerivAt_id t₀).sub_const c).const_mul (sgn * v₀)).const_add c₁
      have h2 : HasDerivAt (fun _ : ℝ => c₂) 0 t₀ := hasDerivAt_const t₀ c₂
      simpa using ((h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt).deriv

    have hdγ₁_s1 : ∀ s ∈ Set.Ioo (-a) a, deriv γ₁ (Real.pi / 2 + s) = (v₀, 0) := by
      intro s hs
      have h := h_aff_deriv γ₁ (Real.pi / 2) (-1) 1 (-3 / 4) s hs
        (fun u hu => by simpa [one_mul] using (hγ_col u hu).1)
      simpa [one_mul] using h
    have hdγ₁_s2 : ∀ s ∈ Set.Ioo (-a) a, deriv γ₁ (Real.pi + s) = (-v₀, 0) := by
      intro s hs
      have h := h_aff_deriv γ₁ Real.pi (-1) (-1) (3 / 4) s hs
        (fun u hu => by convert (hγ_col u hu).2.1 using 2; ring)
      simpa using h
    have hdγ₂_s3 : ∀ s ∈ Set.Ioo (-a) a, deriv γ₂ (3 * Real.pi / 2 + s) = (-v₀, 0) := by
      intro s hs
      have h := h_aff_deriv γ₂ (3 * Real.pi / 2) 1 (-1) (3 / 4) s hs
        (fun u hu => by convert (hγ_col u hu).2.2.1 using 2; ring)
      simpa using h
    have hdγ₂_s4 : ∀ s ∈ Set.Ioo (-a) a, deriv γ₂ (2 * Real.pi + s) = (v₀, 0) := by
      intro s hs
      have h := h_aff_deriv γ₂ (2 * Real.pi) 1 1 (-3 / 4) s hs
        (fun u hu => by simpa [one_mul] using (hγ_col u hu).2.2.2)
      simpa [one_mul] using h

    have h_vs_bd : ∀ s ∈ Set.Ioo (-a) a, -(1 / 6 : ℝ) < v₀ * s ∧ v₀ * s < 1 / 6 := by
      intro s hs
      have hsa : -(Real.pi / 32) < s ∧ s < Real.pi / 32 := hs
      exact ⟨by nlinarith [hsa.1, hv₀_pos, hv₀_col], by nlinarith [hsa.2, hv₀_pos, hv₀_col]⟩

    have hSeam1 : ∀ s ∈ Set.Ioo (-a) a, ∀ w : ℝ × ℝ,
        B₁ (Real.pi / 2 + s, w) = B₂ (Real.pi / 2 + s, w) := by
      intro s hs w
      have hs_icc : s ∈ Set.Icc (-a) a := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hvb := h_vs_bd s hs
      let wc := frame6ClampDisk w
      let wh := ((1 / 2) * wc.1, (1 / 2) * wc.2)
      have hwh : wh ∈ openDisk2 1 := hClamp_half_disk w
      dsimp [B₁, B₂, ρ₁]
      rw [(hσ_col s hs_icc).2.1, (hγ_col s hs_icc).1, hdγ₁_s1 s hs]
      have hper : τ₁ (2 * Real.pi - δ₁ + δ₁ * v₀ * s, wh) = τ₁ (-δ₁ + δ₁ * v₀ * s, wh) := by
        have harg : 2 * Real.pi - δ₁ + δ₁ * v₀ * s = (-δ₁ + δ₁ * v₀ * s) + 2 * Real.pi := by ring
        rw [harg, hT₁.2.1]
      rw [hper, hOv₁ (-δ₁ + δ₁ * v₀ * s)
        ⟨by nlinarith [hδ₁_pos, hvb.1], by nlinarith [hδ₁_pos, hvb.2]⟩ wh hwh]
      congr 1; apply Prod.ext
      · dsimp; field_simp [hδ₁_ne, hv₀_ne]; ring
      · apply Prod.ext <;> (dsimp [wh]; field_simp [hv₀_ne]; ring)

    have hSeam2 : ∀ s ∈ Set.Ioo (-a) a, ∀ w : ℝ × ℝ,
        B₂ (Real.pi + s, w) = B₃ (Real.pi + s, w) := by
      intro s hs w
      have hs_icc : s ∈ Set.Icc (-a) a := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hvb := h_vs_bd s hs
      let wc := frame6ClampDisk w
      let wh := ((1 / 2) * wc.1, (1 / 2) * wc.2)
      have hwh : wh ∈ openDisk2 1 := hClamp_half_disk w
      dsimp [B₂, B₃, ρ₁]
      rw [(hσ_col s hs_icc).2.2.1, (hγ_col s hs_icc).2.1, hdγ₁_s2 s hs]
      have hw_eq : (1 / 4 + (1 / 16) * wc.1, (1 / 16) * ε * wc.2) =
          (1 / 4 + (1 / 8) * wh.1, (1 / 8) * ε * wh.2) := by ext <;> (dsimp [wh]; ring)
      rw [hw_eq, hOv₂ (δ₂ + δ₂ * v₀ * s)
        ⟨by nlinarith [hδ₂_pos, hvb.1], by nlinarith [hδ₂_pos, hvb.2]⟩ wh hwh]
      congr 1; apply Prod.ext
      · dsimp; field_simp [hδ₂_ne, hv₀_ne]; ring
      · apply Prod.ext <;> (dsimp [wh]; field_simp [hv₀_ne]; ring)

    have hSeam3 : ∀ s ∈ Set.Ioo (-a) a, ∀ w : ℝ × ℝ,
        B₃ (3 * Real.pi / 2 + s, w) = B₄ (3 * Real.pi / 2 + s, w) := by
      intro s hs w
      have hs_icc : s ∈ Set.Icc (-a) a := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hvb := h_vs_bd s hs
      let wc := frame6ClampDisk w
      let wh := ((1 / 2) * wc.1, (1 / 2) * wc.2)
      have hwh : wh ∈ openDisk2 1 := hClamp_half_disk w
      dsimp [B₃, B₄, ρ₂]
      rw [(hσ_col s hs_icc).2.2.2, (hγ_col s hs_icc).2.2.1, hdγ₂_s3 s hs]
      have hw_eq : (1 / 4 + (1 / 16) * wc.1, (1 / 16) * ε * wc.2) =
          (1 / 4 + (1 / 8) * wh.1, (1 / 8) * ε * wh.2) := by ext <;> (dsimp [wh]; ring)
      have hper : τ₂ (ε * (2 * Real.pi - δ₂ + δ₂ * v₀ * s), (1 / 4 + (1 / 8) * wh.1, (1 / 8) * ε * wh.2)) =
          τ₂ (ε * (-δ₂ + δ₂ * v₀ * s), (1 / 4 + (1 / 8) * wh.1, (1 / 8) * ε * wh.2)) := by
        rcases hε with rfl | rfl
        · have harg : 1 * (2 * Real.pi - δ₂ + δ₂ * v₀ * s) =
              (1 * (-δ₂ + δ₂ * v₀ * s)) + 2 * Real.pi := by ring
          rw [harg, hT₂.2.1]
        · have harg : (-1) * (-δ₂ + δ₂ * v₀ * s) =
              ((-1) * (2 * Real.pi - δ₂ + δ₂ * v₀ * s)) + 2 * Real.pi := by ring
          rw [harg, hT₂.2.1]
      rw [hw_eq, hper, hOv₂ (-δ₂ + δ₂ * v₀ * s)
        ⟨by nlinarith [hδ₂_pos, hvb.1], by nlinarith [hδ₂_pos, hvb.2]⟩ wh hwh]
      congr 1; apply Prod.ext
      · dsimp; field_simp [hδ₂_ne, hv₀_ne]; ring
      · apply Prod.ext <;> (dsimp [wh]; field_simp [hv₀_ne]; ring)

    have hSeam4 : ∀ s ∈ Set.Ioo (-a) a, ∀ w : ℝ × ℝ,
        B₁ (s, w) = B₄ (2 * Real.pi + s, w) := by
      intro s hs w
      have hs_icc : s ∈ Set.Icc (-a) a := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hvb := h_vs_bd s hs
      let wc := frame6ClampDisk w
      let wh := ((1 / 2) * wc.1, (1 / 2) * wc.2)
      have hwh : wh ∈ openDisk2 1 := hClamp_half_disk w
      dsimp [B₁, B₄, ρ₂]
      rw [(hσ_col s hs_icc).1, (hγ_col s hs_icc).2.2.2, hdγ₂_s4 s hs]
      rw [hOv₁ (δ₁ + δ₁ * v₀ * s)
        ⟨by nlinarith [hδ₁_pos, hvb.1], by nlinarith [hδ₁_pos, hvb.2]⟩ wh hwh]
      congr 1; apply Prod.ext
      · dsimp; field_simp [hδ₁_ne, hv₀_ne]; ring
      · apply Prod.ext <;> (dsimp [wh]; field_simp [hv₀_ne]; ring)

    have hfloor_in : ∀ (k : ℤ) (θ : ℝ),
        2 * Real.pi * (k : ℝ) ≤ θ → θ < 2 * Real.pi * (k : ℝ) + 2 * Real.pi →
        Int.floor (θ / (2 * Real.pi)) = k := by
      intro k θ hlo hhi
      rw [Int.floor_eq_iff]
      exact ⟨(le_div_iff₀ h2pi).mpr (by linarith), (div_lt_iff₀ h2pi).mpr (by linarith)⟩

    have hNhds1 : ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ),
        θ ∈ Set.Ioo (2 * Real.pi * (k : ℝ) - a) (2 * Real.pi * (k : ℝ) + Real.pi / 2 + a) →
        τ_sum (θ, w) = B₁ (θ - 2 * Real.pi * (k : ℝ), w) := by
      intro k θ w hθ
      let v := θ - 2 * Real.pi * (k : ℝ)
      rcases lt_or_ge v 0 with hv | hv
      · have hfl : Int.floor (θ / (2 * Real.pi)) = k - 1 := by
          apply hfloor_in (k - 1) θ
          · push_cast; dsimp [a] at hθ; linarith [hθ.1]
          · push_cast; dsimp [v] at hv; linarith
        dsimp [τ_sum]; rw [hfl]
        have hu : θ - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) = 2 * Real.pi + v := by push_cast; dsimp [v]; ring
        rw [hu]; dsimp [τ_base]
        have hn1 : ¬ (2 * Real.pi + v ≤ Real.pi / 2) := by dsimp [v, a] at *; linarith [hθ.1]
        have hn2 : ¬ (2 * Real.pi + v ≤ Real.pi) := by dsimp [v, a] at *; linarith [hθ.1]
        have hn3 : ¬ (2 * Real.pi + v ≤ 3 * Real.pi / 2) := by dsimp [v, a] at *; linarith [hθ.1]
        rw [if_neg hn1, if_neg hn2, if_neg hn3]
        exact (hSeam4 v ⟨by dsimp [v]; linarith [hθ.1], by linarith⟩ w).symm
      · have hfl : Int.floor (θ / (2 * Real.pi)) = k :=
          hfloor_in k θ (by dsimp [v] at hv; linarith) (by dsimp [a] at hθ; linarith [hθ.2])
        dsimp [τ_sum]; rw [hfl]
        change τ_base (v, w) = B₁ (v, w); dsimp [τ_base]
        by_cases hv1 : v ≤ Real.pi / 2
        · rw [if_pos hv1]
        · have hv2 : v ≤ Real.pi := by dsimp [v, a] at *; linarith [hθ.2]
          rw [if_neg hv1, if_pos hv2]
          have heq_v : v = Real.pi / 2 + (v - Real.pi / 2) := by ring
          rw [heq_v]
          exact (hSeam1 (v - Real.pi / 2) ⟨by linarith, by dsimp [v] at *; linarith [hθ.2]⟩ w).symm

    have hNhds2 : ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ),
        θ ∈ Set.Ioo (2 * Real.pi * (k : ℝ) + Real.pi / 2 - a) (2 * Real.pi * (k : ℝ) + Real.pi + a) →
        τ_sum (θ, w) = B₂ (θ - 2 * Real.pi * (k : ℝ), w) := by
      intro k θ w hθ
      let v := θ - 2 * Real.pi * (k : ℝ)
      have hfl : Int.floor (θ / (2 * Real.pi)) = k :=
        hfloor_in k θ (by dsimp [a] at hθ; linarith [hθ.1]) (by dsimp [a] at hθ; linarith [hθ.2])
      dsimp [τ_sum]; rw [hfl]
      change τ_base (v, w) = B₂ (v, w); dsimp [τ_base]
      by_cases hv1 : v ≤ Real.pi / 2
      · rw [if_pos hv1]
        have heq_v : v = Real.pi / 2 + (v - Real.pi / 2) := by ring
        rw [heq_v]
        exact hSeam1 (v - Real.pi / 2) ⟨by dsimp [v] at *; linarith [hθ.1], by linarith⟩ w
      · rw [if_neg hv1]
        by_cases hv2 : v ≤ Real.pi
        · rw [if_pos hv2]
        · have hv3 : v ≤ 3 * Real.pi / 2 := by dsimp [v, a] at *; linarith [hθ.2]
          rw [if_neg hv2, if_pos hv3]
          have heq_v : v = Real.pi + (v - Real.pi) := by ring
          rw [heq_v]
          exact (hSeam2 (v - Real.pi) ⟨by linarith, by dsimp [v] at *; linarith [hθ.2]⟩ w).symm

    have hNhds3 : ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ),
        θ ∈ Set.Ioo (2 * Real.pi * (k : ℝ) + Real.pi - a)
          (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2 + a) →
        τ_sum (θ, w) = B₃ (θ - 2 * Real.pi * (k : ℝ), w) := by
      intro k θ w hθ
      let v := θ - 2 * Real.pi * (k : ℝ)
      have hfl : Int.floor (θ / (2 * Real.pi)) = k :=
        hfloor_in k θ (by dsimp [a] at hθ; linarith [hθ.1]) (by dsimp [a] at hθ; linarith [hθ.2])
      dsimp [τ_sum]; rw [hfl]
      change τ_base (v, w) = B₃ (v, w); dsimp [τ_base]
      have hn1 : ¬ (v ≤ Real.pi / 2) := by dsimp [v, a] at *; linarith [hθ.1]
      rw [if_neg hn1]
      by_cases hv2 : v ≤ Real.pi
      · rw [if_pos hv2]
        have heq_v : v = Real.pi + (v - Real.pi) := by ring
        rw [heq_v]
        exact hSeam2 (v - Real.pi) ⟨by dsimp [v] at *; linarith [hθ.1], by linarith⟩ w
      · rw [if_neg hv2]
        by_cases hv3 : v ≤ 3 * Real.pi / 2
        · rw [if_pos hv3]
        · rw [if_neg hv3]
          have heq_v : v = 3 * Real.pi / 2 + (v - 3 * Real.pi / 2) := by ring
          rw [heq_v]
          exact (hSeam3 (v - 3 * Real.pi / 2)
            ⟨by linarith, by dsimp [v] at *; linarith [hθ.2]⟩ w).symm

    have hNhds4 : ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ),
        θ ∈ Set.Ioo (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2 - a)
          (2 * Real.pi * (k : ℝ) + 2 * Real.pi) →
        τ_sum (θ, w) = B₄ (θ - 2 * Real.pi * (k : ℝ), w) := by
      intro k θ w hθ
      let v := θ - 2 * Real.pi * (k : ℝ)
      have hfl : Int.floor (θ / (2 * Real.pi)) = k :=
        hfloor_in k θ (by dsimp [a] at hθ; linarith [hθ.1]) hθ.2
      dsimp [τ_sum]; rw [hfl]
      change τ_base (v, w) = B₄ (v, w); dsimp [τ_base]
      have hn1 : ¬ (v ≤ Real.pi / 2) := by dsimp [v, a] at *; linarith [hθ.1]
      have hn2 : ¬ (v ≤ Real.pi) := by dsimp [v, a] at *; linarith [hθ.1]
      rw [if_neg hn1, if_neg hn2]
      by_cases hv3 : v ≤ 3 * Real.pi / 2
      · rw [if_pos hv3]
        have heq_v : v = 3 * Real.pi / 2 + (v - 3 * Real.pi / 2) := by ring
        rw [heq_v]
        exact hSeam3 (v - 3 * Real.pi / 2) ⟨by dsimp [v] at *; linarith [hθ.1], by linarith⟩ w
      · rw [if_neg hv3]

    have hτ_sm : ContDiff ℝ (⊤ : ℕ∞) τ_sum := by
      rw [contDiff_iff_contDiffAt]
      rintro ⟨θ₀, w₀⟩
      let k₀ : ℤ := Int.floor (θ₀ / (2 * Real.pi))
      let u₀ : ℝ := θ₀ - 2 * Real.pi * (k₀ : ℝ)
      have hu₀_lo : 0 ≤ u₀ := by
        have h := (le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * Real.pi)))
        dsimp [u₀]; linarith
      have hu₀_hi : u₀ < 2 * Real.pi := by
        have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))
        dsimp [u₀]; linarith
      have hsh_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (p.1 - 2 * Real.pi * (k₀ : ℝ), p.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      by_cases hc1 : u₀ ≤ Real.pi / 2
      · apply ((hB₁_sm.comp hsh_sm).contDiffAt (x := (θ₀, w₀))).congr_of_eventuallyEq
        apply Filter.eventuallyEq_of_mem
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds
            (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) - a)
              (2 * Real.pi * (k₀ : ℝ) + Real.pi / 2 + a)) Set.univ)
            ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, trivial⟩)
        rintro ⟨θ, w⟩ ⟨hθ, _⟩; exact hNhds1 k₀ θ w hθ
      · by_cases hc2 : u₀ ≤ Real.pi
        · apply ((hB₂_sm.comp hsh_sm).contDiffAt (x := (θ₀, w₀))).congr_of_eventuallyEq
          apply Filter.eventuallyEq_of_mem
            ((isOpen_Ioo.prod isOpen_univ).mem_nhds
              (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) + Real.pi / 2 - a)
                (2 * Real.pi * (k₀ : ℝ) + Real.pi + a)) Set.univ)
              ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, trivial⟩)
          rintro ⟨θ, w⟩ ⟨hθ, _⟩; exact hNhds2 k₀ θ w hθ
        · by_cases hc3 : u₀ ≤ 3 * Real.pi / 2
          · apply ((hB₃_sm.comp hsh_sm).contDiffAt (x := (θ₀, w₀))).congr_of_eventuallyEq
            apply Filter.eventuallyEq_of_mem
              ((isOpen_Ioo.prod isOpen_univ).mem_nhds
                (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) + Real.pi - a)
                  (2 * Real.pi * (k₀ : ℝ) + 3 * Real.pi / 2 + a)) Set.univ)
                ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, trivial⟩)
            rintro ⟨θ, w⟩ ⟨hθ, _⟩; exact hNhds3 k₀ θ w hθ
          · apply ((hB₄_sm.comp hsh_sm).contDiffAt (x := (θ₀, w₀))).congr_of_eventuallyEq
            apply Filter.eventuallyEq_of_mem
              ((isOpen_Ioo.prod isOpen_univ).mem_nhds
                (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) + 3 * Real.pi / 2 - a)
                  (2 * Real.pi * (k₀ : ℝ) + 2 * Real.pi)) Set.univ)
                ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, trivial⟩)
            rintro ⟨θ, w⟩ ⟨hθ, _⟩; exact hNhds4 k₀ θ w hθ

    have hspd1 : ∀ θ : ℝ, Real.sqrt ((deriv γ₁ θ).1 ^ 2 + (deriv γ₁ θ).2 ^ 2) = v₀ := by
      intro θ; rw [hγ₁_spd θ, Real.sqrt_sq (le_of_lt hv₀_pos)]
    have hspd2 : ∀ θ : ℝ, Real.sqrt ((deriv γ₂ θ).1 ^ 2 + (deriv γ₂ θ).2 ^ 2) = v₀ := by
      intro θ; rw [hγ₂_spd θ, Real.sqrt_sq (le_of_lt hv₀_pos)]

    have hBranches : ∀ w ∈ openDisk2 1,
        (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
          τ_sum (θ, w) = τ₁ (σ₁ θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
        (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
          let d := deriv γ₁ θ
          let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
          τ_sum (θ, w) =
            β_box ((γ₁ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
              ((γ₁ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
        (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
          τ_sum (θ, w) =
            τ₂ (ε * σ₂ θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2))) ∧
        (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
          let d := deriv γ₂ θ
          let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
          τ_sum (θ, w) =
            β_box ((γ₂ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
              ((γ₂ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) := by
      intro w hw
      have hcl := hClamp_id w hw
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro θ hθ
        have h := hNhds1 0 θ w ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩
        simp only [Int.cast_zero, mul_zero, sub_zero] at h
        rw [h]; dsimp [B₁]; rw [hcl]
      · intro θ hθ
        dsimp only
        rw [hspd1 θ]
        have h := hNhds2 0 θ w ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩
        simp only [Int.cast_zero, mul_zero, sub_zero] at h
        rw [h]; dsimp [B₂, ρ₁]; rw [hcl]
      · intro θ hθ
        have h := hNhds3 0 θ w ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩
        simp only [Int.cast_zero, mul_zero, sub_zero] at h
        rw [h]; dsimp [B₃]; rw [hcl]
      · intro θ hθ
        dsimp only
        rw [hspd2 θ]
        rcases lt_or_eq_of_le hθ.2 with hlt | rfl
        · have h := hNhds4 0 θ w ⟨by simp; linarith [hθ.1], by simpa using hlt⟩
          simp only [Int.cast_zero, mul_zero, sub_zero] at h
          rw [h]; dsimp [B₄, ρ₂]; rw [hcl]
        · have hper0 : τ_sum (2 * Real.pi, w) = τ_sum (0, w) := by
            simpa using hτ_per 0 w
          have h0 := hNhds1 0 0 w ⟨by simp; linarith, by simp; linarith⟩
          simp only [Int.cast_zero, mul_zero, sub_zero] at h0
          have hs4 := hSeam4 0 ⟨by linarith, by linarith⟩ w
          simp only [add_zero] at hs4
          rw [hper0, h0, hs4]; dsimp [B₄, ρ₂]; rw [hcl]

    have hOpenDisk : IsOpen (openDisk2 1) :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hdet_diag : ∀ (c₁ c₂ c₃ : ℝ) (u v w : R3),
        det3Vec (c₁ • u) (c₂ • v) (c₃ • w) = (c₁ * c₂ * c₃) * det3Vec u v w := by
      intro c₁ c₂ c₃ u v w; unfold det3Vec; simp; ring
    have hdet_block2 : ∀ (a₁₁ a₂₁ a₁₂ a₂₂ c₃ : ℝ) (u v w : R3),
        det3Vec (a₁₁ • u + a₂₁ • v) (a₁₂ • u + a₂₂ • v) (c₃ • w) =
          c₃ * (a₁₁ * a₂₂ - a₂₁ * a₁₂) * det3Vec u v w := by
      intro a₁₁ a₂₁ a₁₂ a₂₂ c₃ u v w; unfold det3Vec; simp; ring

    have hτ_det : ∀ θ₀ : ℝ, ∀ w₀ ∈ openDisk2 1,
        let L := fderiv ℝ τ_sum (θ₀, w₀)
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      intro θ₀ w₀ hw₀
      dsimp only
      have hw₀_1 : w₀.1 ∈ Set.Ioo (-1 : ℝ) 1 := by
        change w₀.1 ^ 2 + w₀.2 ^ 2 < 1 ^ 2 at hw₀
        exact ⟨by nlinarith [sq_nonneg w₀.2], by nlinarith [sq_nonneg w₀.2]⟩
      have hw₀_2 : w₀.2 ∈ Set.Ioo (-1 : ℝ) 1 := by
        change w₀.1 ^ 2 + w₀.2 ^ 2 < 1 ^ 2 at hw₀
        exact ⟨by nlinarith [sq_nonneg w₀.1], by nlinarith [sq_nonneg w₀.1]⟩
      let k₀ : ℤ := Int.floor (θ₀ / (2 * Real.pi))
      let u₀ : ℝ := θ₀ - 2 * Real.pi * (k₀ : ℝ)
      have hu₀_lo : 0 ≤ u₀ := by
        have h := (le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * Real.pi)))
        dsimp [u₀]; linarith
      have hu₀_hi : u₀ < 2 * Real.pi := by
        have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))
        dsimp [u₀]; linarith
      have hp1_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.1 - 2 * Real.pi * (k₀ : ℝ))
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (θ₀, w₀) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ₀, w₀))).sub_const _
      have hsnd_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2)
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (θ₀, w₀) :=
        hasFDerivAt_snd (𝕜 := ℝ) (p := (θ₀, w₀))
      have hw1_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (θ₀, w₀) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := w₀)).comp (θ₀, w₀) hsnd_fd
      have hw2_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (θ₀, w₀) :=
        (hasFDerivAt_snd (𝕜 := ℝ) (p := w₀)).comp (θ₀, w₀) hsnd_fd

      by_cases hc1 : u₀ ≤ Real.pi / 2
      · let g₁ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
          (σ₁ (p.1 - 2 * Real.pi * (k₀ : ℝ)), ((1 / 2) * p.2.1, (1 / 2) * p.2.2))
        have hev : τ_sum =ᶠ[nhds (θ₀, w₀)] (τ₁ ∘ g₁) := by
          apply Filter.eventuallyEq_of_mem
            ((isOpen_Ioo.prod hOpenDisk).mem_nhds
              (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) - a)
                (2 * Real.pi * (k₀ : ℝ) + Real.pi / 2 + a)) (openDisk2 1))
              ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, hw₀⟩)
          rintro ⟨θ, w⟩ ⟨hθ, hw⟩
          rw [hNhds1 k₀ θ w hθ]; dsimp [B₁, g₁]; rw [hClamp_id w hw]
        rw [hev.fderiv_eq]
        let wh₀ : ℝ × ℝ := ((1 / 2) * w₀.1, (1 / 2) * w₀.2)
        have hwh₀ : wh₀ ∈ openDisk2 1 := by
          change w₀.1 ^ 2 + w₀.2 ^ 2 < 1 ^ 2 at hw₀
          show ((1 / 2) * w₀.1) ^ 2 + ((1 / 2) * w₀.2) ^ 2 < 1 ^ 2
          nlinarith
        have hσ₁_d : HasDerivAt σ₁ (deriv σ₁ u₀) u₀ :=
          ((hσ₁_sm.differentiable (by decide)).differentiableAt).hasDerivAt
        let A₁ : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
          ((deriv σ₁ u₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
            (((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
             ((1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        have hg₁_fd : HasFDerivAt g₁ A₁ (θ₀, w₀) :=
          (hσ₁_d.comp_hasFDerivAt (θ₀, w₀) hp1_fd).prodMk
            ((hw1_fd.const_mul (1 / 2 : ℝ)).prodMk (hw2_fd.const_mul (1 / 2 : ℝ)))
        have hτ₁_fd : HasFDerivAt τ₁ (fderiv ℝ τ₁ (g₁ (θ₀, w₀))) (g₁ (θ₀, w₀)) :=
          ((hT₁.1.differentiable (by decide)).differentiableAt).hasFDerivAt
        rw [(hτ₁_fd.comp (θ₀, w₀) hg₁_fd).fderiv]
        let M := fderiv ℝ τ₁ (g₁ (θ₀, w₀))
        have he1 : (M.comp A₁) (1, (0, 0)) = (deriv σ₁ u₀) • M (1, (0, 0)) := by
          simp only [A₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', smul_eq_mul]
          rw [← map_smul]; congr 1; ext <;> simp
        have he2 : (M.comp A₁) (0, (1, 0)) = (1 / 2 : ℝ) • M (0, (1, 0)) := by
          simp only [A₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', smul_eq_mul]
          rw [← map_smul]; congr 1; ext <;> simp
        have he3 : (M.comp A₁) (0, (0, 1)) = (1 / 2 : ℝ) • M (0, (0, 1)) := by
          simp only [A₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', smul_eq_mul]
          rw [← map_smul]; congr 1; ext <;> simp
        rw [he1, he2, he3, hdet_diag]
        have hd_pos := hσ₁_deriv u₀ ⟨hu₀_lo, hc1⟩
        have hM_pos := hT₁.2.2.2.2.1 (σ₁ u₀) wh₀ hwh₀
        dsimp only at hM_pos
        change 0 < (deriv σ₁ u₀ * (1 / 2) * (1 / 2)) *
          det3Vec (M (1, (0, 0))) (M (0, (1, 0))) (M (0, (0, 1)))
        exact mul_pos (by linarith) hM_pos

      · by_cases hc2 : u₀ ≤ Real.pi
        · let g₂ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
            let r := ρ₁ (p.1 - 2 * Real.pi * (k₀ : ℝ), p.2.1)
            (r.1, (r.2, (1 / 16) * p.2.2))
          have hev : τ_sum =ᶠ[nhds (θ₀, w₀)] (β_box ∘ g₂) := by
            apply Filter.eventuallyEq_of_mem
              ((isOpen_Ioo.prod hOpenDisk).mem_nhds
                (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) + Real.pi / 2 - a)
                  (2 * Real.pi * (k₀ : ℝ) + Real.pi + a)) (openDisk2 1))
                ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, hw₀⟩)
            rintro ⟨θ, w⟩ ⟨hθ, hw⟩
            rw [hNhds2 k₀ θ w hθ]; dsimp [B₂, g₂]; rw [hClamp_id w hw]
          rw [hev.fderiv_eq]
          have hg₂_mem : g₂ (θ₀, w₀) ∈ openBandBox3 := by
            change (ρ₁ (u₀, w₀.1)).1 ∈ Set.Ioo (-2 : ℝ) 2 ∧
              (ρ₁ (u₀, w₀.1)).2 ∈ Set.Ioo (-15 / 16 : ℝ) (15 / 16) ∧
              (1 / 16) * w₀.2 ∈ Set.Ioo (-1 : ℝ) 1
            refine ⟨?_, ?_, ⟨by linarith [hw₀_2.1], by linarith [hw₀_2.2]⟩⟩
            · rcases lt_or_eq_of_le hc2 with hlt | heq_pi
              · have hb := (hρ₁_box u₀ ⟨by linarith, hlt⟩ w₀.1 hw₀_1).1
                exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
              · dsimp [ρ₁]; rw [heq_pi]
                have h0_icc : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
                have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, by linarith⟩
                have hg := (hγ_col 0 h0_icc).2.1; simp only [add_zero, mul_zero, sub_zero] at hg
                have hd := hdγ₁_s2 0 h0_ioo; simp only [add_zero] at hd
                rw [hg, hd]; norm_num
            · rcases lt_or_eq_of_le hc2 with hlt | heq_pi
              · have hb := (hρ₁_box u₀ ⟨by linarith, hlt⟩ w₀.1 hw₀_1).2
                exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
              · dsimp [ρ₁]; rw [heq_pi]
                have h0_icc : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
                have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, by linarith⟩
                have hg := (hγ_col 0 h0_icc).2.1; simp only [add_zero, mul_zero, sub_zero] at hg
                have hd := hdγ₁_s2 0 h0_ioo; simp only [add_zero] at hd
                rw [hg, hd]; dsimp
                have hv : -v₀ / v₀ = -1 := by field_simp [hv₀_ne]
                rw [hv]
                exact ⟨by nlinarith [hw₀_1.1, hw₀_1.2], by nlinarith [hw₀_1.1, hw₀_1.2]⟩
          let J := fderiv ℝ ρ₁ (u₀, w₀.1)
          let π₁₂ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          have hρ_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => ρ₁ (p.1 - 2 * Real.pi * (k₀ : ℝ), p.2.1))
              (J.comp π₁₂) (θ₀, w₀) :=
            (((hρ₁_sm.differentiable (by decide)).differentiableAt).hasFDerivAt).comp (θ₀, w₀)
              (hp1_fd.prodMk hw1_fd)
          let A₂ : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (J.comp π₁₂)).prod
              (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (J.comp π₁₂)).prod
                ((1 / 16 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
          have hg₂_fd : HasFDerivAt g₂ A₂ (θ₀, w₀) :=
            ((hasFDerivAt_fst (𝕜 := ℝ) (p := ρ₁ (u₀, w₀.1))).comp (θ₀, w₀) hρ_fd).prodMk
              (((hasFDerivAt_snd (𝕜 := ℝ) (p := ρ₁ (u₀, w₀.1))).comp (θ₀, w₀) hρ_fd).prodMk
                (hw2_fd.const_mul (1 / 16 : ℝ)))
          have hβ_fd : HasFDerivAt β_box (fderiv ℝ β_box (g₂ (θ₀, w₀))) (g₂ (θ₀, w₀)) :=
            ((hβ_sm.differentiable (by decide)).differentiableAt).hasFDerivAt
          rw [(hβ_fd.comp (θ₀, w₀) hg₂_fd).fderiv]
          let M := fderiv ℝ β_box (g₂ (θ₀, w₀))
          have he1 : (M.comp A₂) (1, (0, 0)) =
              (J (1, 0)).1 • M (1, (0, 0)) + (J (1, 0)).2 • M (0, (1, 0)) := by
            simp only [A₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', π₁₂, smul_eq_mul, mul_zero]
            rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
          have he2 : (M.comp A₂) (0, (1, 0)) =
              (J (0, 1)).1 • M (1, (0, 0)) + (J (0, 1)).2 • M (0, (1, 0)) := by
            simp only [A₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', π₁₂, smul_eq_mul, mul_zero]
            rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
          have he3 : (M.comp A₂) (0, (0, 1)) = (1 / 16 : ℝ) • M (0, (0, 1)) := by
            simp only [A₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', π₁₂, smul_eq_mul, mul_one]
            have hJ0 : J (0, 0) = (0, 0) := map_zero J
            rw [hJ0]
            rw [← map_smul]; congr 1; ext <;> simp
          rw [he1, he2, he3, hdet_block2]
          have hJ_pos := hρ₁_det u₀ ⟨by linarith, hc2⟩ w₀.1 hw₀_1
          dsimp only at hJ_pos
          have hM_pos := hβ_det (g₂ (θ₀, w₀)) hg₂_mem
          dsimp only at hM_pos
          exact mul_pos (mul_pos (by norm_num) hJ_pos) hM_pos

        · by_cases hc3 : u₀ ≤ 3 * Real.pi / 2
          · let g₃ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
              (ε * σ₂ (p.1 - 2 * Real.pi * (k₀ : ℝ)),
                (1 / 4 + (1 / 16) * p.2.1, (1 / 16) * ε * p.2.2))
            have hev : τ_sum =ᶠ[nhds (θ₀, w₀)] (τ₂ ∘ g₃) := by
              apply Filter.eventuallyEq_of_mem
                ((isOpen_Ioo.prod hOpenDisk).mem_nhds
                  (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) + Real.pi - a)
                    (2 * Real.pi * (k₀ : ℝ) + 3 * Real.pi / 2 + a)) (openDisk2 1))
                  ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, hw₀⟩)
              rintro ⟨θ, w⟩ ⟨hθ, hw⟩
              rw [hNhds3 k₀ θ w hθ]; dsimp [B₃, g₃]; rw [hClamp_id w hw]
            rw [hev.fderiv_eq]
            let w₂_pt : ℝ × ℝ := (1 / 4 + (1 / 16) * w₀.1, (1 / 16) * ε * w₀.2)
            have hw₂_mem : w₂_pt ∈ openDisk2 1 := by
              show (1 / 4 + (1 / 16) * w₀.1) ^ 2 + ((1 / 16) * ε * w₀.2) ^ 2 < 1 ^ 2
              have he2 : ((1 / 16) * ε * w₀.2) ^ 2 = (1 / 256) * w₀.2 ^ 2 := by
                calc ((1 / 16) * ε * w₀.2) ^ 2 = (1 / 256) * ε ^ 2 * w₀.2 ^ 2 := by ring
                  _ = (1 / 256) * w₀.2 ^ 2 := by rw [hε_sq]; ring
              rw [he2]
              nlinarith [hw₀_1.1, hw₀_1.2, hw₀_2.1, hw₀_2.2, sq_nonneg w₀.1, sq_nonneg w₀.2]
            have hσ₂_d : HasDerivAt σ₂ (deriv σ₂ u₀) u₀ :=
              ((hσ₂_sm.differentiable (by decide)).differentiableAt).hasDerivAt
            let A₃ : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
              ((ε * deriv σ₂ u₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
                (((1 / 16 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
                 (((1 / 16) * ε : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
            have hg₃_fd : HasFDerivAt g₃ A₃ (θ₀, w₀) :=
              ((hσ₂_d.const_mul ε).comp_hasFDerivAt (θ₀, w₀) hp1_fd).prodMk
                (((hw1_fd.const_mul (1 / 16 : ℝ)).const_add (1 / 4 : ℝ)).prodMk
                  (hw2_fd.const_mul ((1 / 16) * ε : ℝ)))
            have hτ₂_fd : HasFDerivAt τ₂ (fderiv ℝ τ₂ (g₃ (θ₀, w₀))) (g₃ (θ₀, w₀)) :=
              ((hT₂.1.differentiable (by decide)).differentiableAt).hasFDerivAt
            rw [(hτ₂_fd.comp (θ₀, w₀) hg₃_fd).fderiv]
            let M := fderiv ℝ τ₂ (g₃ (θ₀, w₀))
            have he1 : (M.comp A₃) (1, (0, 0)) = (ε * deriv σ₂ u₀) • M (1, (0, 0)) := by
              simp only [A₃, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd', smul_eq_mul]
              rw [← map_smul]; congr 1; ext <;> simp
            have he2 : (M.comp A₃) (0, (1, 0)) = (1 / 16 : ℝ) • M (0, (1, 0)) := by
              simp only [A₃, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd', smul_eq_mul]
              rw [← map_smul]; congr 1; ext <;> simp
            have he3 : (M.comp A₃) (0, (0, 1)) = ((1 / 16) * ε : ℝ) • M (0, (0, 1)) := by
              simp only [A₃, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd', smul_eq_mul]
              rw [← map_smul]; congr 1; ext <;> simp
            rw [he1, he2, he3, hdet_diag]
            have hsc : (ε * deriv σ₂ u₀) * (1 / 16) * ((1 / 16) * ε) =
                (1 / 256) * ε ^ 2 * deriv σ₂ u₀ := by ring
            rw [hsc, hε_sq, mul_one]
            have hd_pos := hσ₂_deriv u₀ ⟨by linarith, hc3⟩
            have hM_pos := hT₂.2.2.2.2.1 (ε * σ₂ u₀) w₂_pt hw₂_mem
            dsimp only at hM_pos
            exact mul_pos (by linarith) hM_pos

          · let g₄ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
              let r := ρ₂ (p.1 - 2 * Real.pi * (k₀ : ℝ), p.2.1)
              (r.1, (r.2, (1 / 16) * p.2.2))
            have hev : τ_sum =ᶠ[nhds (θ₀, w₀)] (β_box ∘ g₄) := by
              apply Filter.eventuallyEq_of_mem
                ((isOpen_Ioo.prod hOpenDisk).mem_nhds
                  (s := Set.prod (Set.Ioo (2 * Real.pi * (k₀ : ℝ) + 3 * Real.pi / 2 - a)
                    (2 * Real.pi * (k₀ : ℝ) + 2 * Real.pi)) (openDisk2 1))
                  ⟨⟨by dsimp [u₀] at *; linarith, by dsimp [u₀] at *; linarith⟩, hw₀⟩)
              rintro ⟨θ, w⟩ ⟨hθ, hw⟩
              rw [hNhds4 k₀ θ w hθ]; dsimp [B₄, g₄]; rw [hClamp_id w hw]
            rw [hev.fderiv_eq]
            have hg₄_mem : g₄ (θ₀, w₀) ∈ openBandBox3 := by
              change (ρ₂ (u₀, w₀.1)).1 ∈ Set.Ioo (-2 : ℝ) 2 ∧
                (ρ₂ (u₀, w₀.1)).2 ∈ Set.Ioo (-15 / 16 : ℝ) (15 / 16) ∧
                (1 / 16) * w₀.2 ∈ Set.Ioo (-1 : ℝ) 1
              have hb := hρ₂_box u₀ ⟨by linarith, hu₀_hi⟩ w₀.1 hw₀_1
              exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
                ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩,
                ⟨by linarith [hw₀_2.1], by linarith [hw₀_2.2]⟩⟩
            let J := fderiv ℝ ρ₂ (u₀, w₀.1)
            let π₁₂ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
              (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
                ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
            have hρ_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => ρ₂ (p.1 - 2 * Real.pi * (k₀ : ℝ), p.2.1))
                (J.comp π₁₂) (θ₀, w₀) :=
              (((hρ₂_sm.differentiable (by decide)).differentiableAt).hasFDerivAt).comp (θ₀, w₀)
                (hp1_fd.prodMk hw1_fd)
            let A₄ : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (J.comp π₁₂)).prod
                (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (J.comp π₁₂)).prod
                  ((1 / 16 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
            have hg₄_fd : HasFDerivAt g₄ A₄ (θ₀, w₀) :=
              ((hasFDerivAt_fst (𝕜 := ℝ) (p := ρ₂ (u₀, w₀.1))).comp (θ₀, w₀) hρ_fd).prodMk
                (((hasFDerivAt_snd (𝕜 := ℝ) (p := ρ₂ (u₀, w₀.1))).comp (θ₀, w₀) hρ_fd).prodMk
                  (hw2_fd.const_mul (1 / 16 : ℝ)))
            have hβ_fd : HasFDerivAt β_box (fderiv ℝ β_box (g₄ (θ₀, w₀))) (g₄ (θ₀, w₀)) :=
              ((hβ_sm.differentiable (by decide)).differentiableAt).hasFDerivAt
            rw [(hβ_fd.comp (θ₀, w₀) hg₄_fd).fderiv]
            let M := fderiv ℝ β_box (g₄ (θ₀, w₀))
            have he1 : (M.comp A₄) (1, (0, 0)) =
                (J (1, 0)).1 • M (1, (0, 0)) + (J (1, 0)).2 • M (0, (1, 0)) := by
              simp only [A₄, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd', π₁₂, smul_eq_mul, mul_zero]
              rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
            have he2 : (M.comp A₄) (0, (1, 0)) =
                (J (0, 1)).1 • M (1, (0, 0)) + (J (0, 1)).2 • M (0, (1, 0)) := by
              simp only [A₄, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd', π₁₂, smul_eq_mul, mul_zero]
              rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
            have he3 : (M.comp A₄) (0, (0, 1)) = (1 / 16 : ℝ) • M (0, (0, 1)) := by
              simp only [A₄, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd', π₁₂, smul_eq_mul, mul_one]
              have hJ0 : J (0, 0) = (0, 0) := map_zero J
              rw [hJ0]
              rw [← map_smul]; congr 1; ext <;> simp
            rw [he1, he2, he3, hdet_block2]
            have hJ_pos := hρ₂_det u₀ ⟨by linarith, le_of_lt hu₀_hi⟩ w₀.1 hw₀_1
            dsimp only at hJ_pos
            have hM_pos := hβ_det (g₄ (θ₀, w₀)) hg₄_mem
            dsimp only at hM_pos
            exact mul_pos (mul_pos (by norm_num) hJ_pos) hM_pos

    exact ⟨τ_sum, hτ_sm, hτ_per, hτ_det, hBranches⟩

  
  have h_s4 :
      ∀ (K₁ K₂ : Knot) (m₁ m₂ : ℤ) (ε : ℝ)
        (τ₁ τ₂ τ_sum β_box : ℝ × (ℝ × ℝ) → R3) (δ₁ δ₂ v₀ : ℝ)
        (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
        (ε = 1 ∨ ε = -1) →
        IsFramedTube K₁ m₁ τ₁ →
        IsFramedTube K₂ m₂ τ₂ →
        Set.InjOn β_box openBandBox3 →
        0 < δ₁ → δ₁ < Real.pi / 2 →
        0 < δ₂ → δ₂ < Real.pi / 2 →
        0 < v₀ →
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
          (τ₂ '' Set.prod Set.univ (openDisk2 1)) →
        (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
          τ₁ (θ, w) = β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) →
        (∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
          τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
            β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
              (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
        (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
          τ₂ (ε * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε * w.2)) =
            β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) →
        (∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
          τ₂ (ε * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2)) ∉
            β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
              (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
        ContDiff ℝ (⊤ : ℕ∞) σ₁ →
        ContDiff ℝ (⊤ : ℕ∞) σ₂ →
        (∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv σ₁ θ) →
        σ₁ 0 = δ₁ →
        σ₁ (Real.pi / 2) = 2 * Real.pi - δ₁ →
        (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv σ₂ θ) →
        σ₂ Real.pi = δ₂ →
        σ₂ (3 * Real.pi / 2) = 2 * Real.pi - δ₂ →
        (∀ θ : ℝ, (deriv γ₁ θ).1 ^ 2 + (deriv γ₁ θ).2 ^ 2 = v₀ ^ 2) →
        (∀ θ : ℝ, (deriv γ₂ θ).1 ^ 2 + (deriv γ₂ θ).2 ^ 2 = v₀ ^ 2) →
        (∀ s ∈ Set.Icc (-(Real.pi / 32)) (Real.pi / 32),
          γ₁ (Real.pi / 2 + s) = (-1 + v₀ * s, -3 / 4) ∧
          γ₁ (Real.pi + s) = (-1 - v₀ * s, 3 / 4) ∧
          γ₂ (3 * Real.pi / 2 + s) = (1 - v₀ * s, 3 / 4) ∧
          γ₂ (2 * Real.pi + s) = (1 + v₀ * s, -3 / 4)) →
        (let ρ₁ := fun p : ℝ × ℝ =>
          ((γ₁ p.1).1 - (1 / 16) * p.2 * ((deriv γ₁ p.1).2 / v₀),
           (γ₁ p.1).2 + (1 / 16) * p.2 * ((deriv γ₁ p.1).1 / v₀))
         let ρ₂ := fun p : ℝ × ℝ =>
          ((γ₂ p.1).1 - (1 / 16) * p.2 * ((deriv γ₂ p.1).2 / v₀),
           (γ₂ p.1).2 + (1 / 16) * p.2 * ((deriv γ₂ p.1).1 / v₀))
         Set.InjOn ρ₁ (Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1)) ∧
         Set.InjOn ρ₂ (Set.prod (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) (Set.Ioo (-1 : ℝ) 1)) ∧
         (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           (ρ₁ (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-3 / 16) ∧ (ρ₁ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
         (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
           (ρ₂ (θ, w₁)).1 ∈ Set.Ioo (3 / 16 : ℝ) 1 ∧ (ρ₂ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8))) →
        ContDiff ℝ (⊤ : ℕ∞) τ_sum →
        (∀ θ w, τ_sum (θ + 2 * Real.pi, w) = τ_sum (θ, w)) →
        (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
          let L := fderiv ℝ τ_sum (θ, w)
          0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) →
        (∀ w ∈ openDisk2 1,
          (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
            τ_sum (θ, w) = τ₁ (σ₁ θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
          (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
            let d := deriv γ₁ θ
            let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
            τ_sum (θ, w) =
              β_box ((γ₁ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
                ((γ₁ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
          (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
            τ_sum (θ, w) =
              τ₂ (ε * σ₂ θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2))) ∧
          (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
            let d := deriv γ₂ θ
            let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
            τ_sum (θ, w) =
              β_box ((γ₂ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
                ((γ₂ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)))) →
        Set.InjOn τ_sum (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
        ∃ K_sum : Knot, ∀ θ, τ_sum (θ, (0, 0)) = K_sum.curve θ := by
    clear h_s1 h_s2 h_s3
    intro K₁ K₂ m₁ m₂ ε τ₁ τ₂ τ_sum β_box δ₁ δ₂ v₀ σ₁ σ₂ γ₁ γ₂
      hε hT₁ hT₂ hβ_inj hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt hv₀_pos hDisj₁₂
      hOv₁ hNonRe₁ hOv₂ hNonRe₂
      hσ₁_sm hσ₂_sm hσ₁_deriv hσ₁_0 hσ₁_end hσ₂_deriv hσ₂_pi hσ₂_end
      hγ₁_spd hγ₂_spd hγ_col hRibbons
      hτ_sm hτ_per hτ_det hBranches
    obtain ⟨hρ₁_inj, hρ₂_inj, hρ₁_box, hρ₂_box⟩ := hRibbons
    have hpi : 0 < Real.pi := Real.pi_pos
    have hv₀_ne : v₀ ≠ 0 := ne_of_gt hv₀_pos
    have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num

    have hw_coords : ∀ w ∈ openDisk2 1,
        w.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ w.2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro w hw; change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
      exact ⟨⟨by nlinarith [sq_nonneg w.2], by nlinarith [sq_nonneg w.2]⟩,
        ⟨by nlinarith [sq_nonneg w.1], by nlinarith [sq_nonneg w.1]⟩⟩
    have hw_half : ∀ w ∈ openDisk2 1, ((1 / 2) * w.1, (1 / 2) * w.2) ∈ openDisk2 1 := by
      intro w hw; change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
      show ((1 / 2) * w.1) ^ 2 + ((1 / 2) * w.2) ^ 2 < 1 ^ 2; nlinarith
    have hw_off2 : ∀ w ∈ openDisk2 1,
        (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2) ∈ openDisk2 1 := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := hw_coords w hw
      show (1 / 4 + (1 / 16) * w.1) ^ 2 + ((1 / 16) * ε * w.2) ^ 2 < 1 ^ 2
      have he2 : ((1 / 16) * ε * w.2) ^ 2 = (1 / 256) * w.2 ^ 2 := by
        calc ((1 / 16) * ε * w.2) ^ 2 = (1 / 256) * ε ^ 2 * w.2 ^ 2 := by ring
          _ = (1 / 256) * w.2 ^ 2 := by rw [hε_sq]; ring
      rw [he2]; nlinarith [hw1.1, hw1.2, hw2.1, hw2.2, sq_nonneg w.1, sq_nonneg w.2]

    have hσ₁_smono : StrictMonoOn σ₁ (Set.Icc 0 (Real.pi / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hσ₁_sm.continuous.continuousOn
      intro x hx; rw [interior_Icc] at hx
      exact hσ₁_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hσ₂_smono : StrictMonoOn σ₂ (Set.Icc Real.pi (3 * Real.pi / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc Real.pi (3 * Real.pi / 2))
        hσ₂_sm.continuous.continuousOn
      intro x hx; rw [interior_Icc] at hx
      exact hσ₂_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩

    let a : ℝ := Real.pi / 32
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hdγ₁_pi2 : deriv γ₁ (Real.pi / 2) = (v₀, 0) := by
      have hev : γ₁ =ᶠ[nhds (Real.pi / 2)] (fun t => (-1 + v₀ * (t - Real.pi / 2), (-3 / 4 : ℝ))) := by
        apply Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (s := Set.Ioo (Real.pi / 2 - a) (Real.pi / 2 + a))
          ⟨by linarith, by linarith⟩)
        intro t ht
        have h := (hγ_col (t - Real.pi / 2) ⟨by dsimp [a] at ht; linarith [ht.1], by dsimp [a] at ht; linarith [ht.2]⟩).1
        have hadd : Real.pi / 2 + (t - Real.pi / 2) = t := by ring
        rw [hadd] at h; exact h
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => -1 + v₀ * (t - Real.pi / 2)) v₀ (Real.pi / 2) := by
        simpa using (((hasDerivAt_id (Real.pi / 2)).sub_const (Real.pi / 2)).const_mul v₀).const_add (-1)
      have h2 : HasDerivAt (fun _ : ℝ => (-3 / 4 : ℝ)) 0 (Real.pi / 2) :=
        hasDerivAt_const (Real.pi / 2) (-3 / 4)
      simpa using ((h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt).deriv
    have hdγ₂_3pi2 : deriv γ₂ (3 * Real.pi / 2) = (-v₀, 0) := by
      have hev : γ₂ =ᶠ[nhds (3 * Real.pi / 2)]
          (fun t => (1 - v₀ * (t - 3 * Real.pi / 2), (3 / 4 : ℝ))) := by
        apply Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds
          (s := Set.Ioo (3 * Real.pi / 2 - a) (3 * Real.pi / 2 + a)) ⟨by linarith, by linarith⟩)
        intro t ht
        have h := (hγ_col (t - 3 * Real.pi / 2) ⟨by dsimp [a] at ht; linarith [ht.1], by dsimp [a] at ht; linarith [ht.2]⟩).2.2.1
        have hadd : 3 * Real.pi / 2 + (t - 3 * Real.pi / 2) = t := by ring
        rw [hadd] at h; exact h
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => 1 - v₀ * (t - 3 * Real.pi / 2)) (-v₀) (3 * Real.pi / 2) := by
        have hid : HasDerivAt (fun t : ℝ => 1 + (-v₀) * (t - 3 * Real.pi / 2)) (-v₀) (3 * Real.pi / 2) := by
          simpa using (((hasDerivAt_id (3 * Real.pi / 2)).sub_const (3 * Real.pi / 2)).const_mul (-v₀)).const_add 1
        convert hid using 1; funext t; ring
      have h2 : HasDerivAt (fun _ : ℝ => (3 / 4 : ℝ)) 0 (3 * Real.pi / 2) :=
        hasDerivAt_const (3 * Real.pi / 2) (3 / 4)
      simpa using ((h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt).deriv

    let ρ₁ : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((γ₁ p.1).1 - (1 / 16) * p.2 * ((deriv γ₁ p.1).2 / v₀),
       (γ₁ p.1).2 + (1 / 16) * p.2 * ((deriv γ₁ p.1).1 / v₀))
    let ρ₂ : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((γ₂ p.1).1 - (1 / 16) * p.2 * ((deriv γ₂ p.1).2 / v₀),
       (γ₂ p.1).2 + (1 / 16) * p.2 * ((deriv γ₂ p.1).1 / v₀))
    change Set.InjOn ρ₁ (Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1)) at hρ₁_inj
    change Set.InjOn ρ₂ (Set.prod (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) (Set.Ioo (-1 : ℝ) 1)) at hρ₂_inj
    change ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (ρ₁ (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-3 / 16) ∧
      (ρ₁ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) at hρ₁_box
    change ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (ρ₂ (θ, w₁)).1 ∈ Set.Ioo (3 / 16 : ℝ) 1 ∧
      (ρ₂ (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) at hρ₂_box
    let B_closed : Set (ℝ × (ℝ × ℝ)) :=
      Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))
    have hB_sub_open : B_closed ⊆ openBandBox3 := by
      rintro ⟨u, v, z⟩ ⟨hu, hv, hz⟩
      exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
        ⟨by linarith [hv.1], by linarith [hv.2]⟩,
        ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

    let q₂ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
      ((ρ₁ (p.1, p.2.1)).1, ((ρ₁ (p.1, p.2.1)).2, (1 / 16) * p.2.2))
    let q₄ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
      ((ρ₂ (p.1, p.2.1)).1, ((ρ₂ (p.1, p.2.1)).2, (1 / 16) * p.2.2))

    have hQ₂_char : ∀ θ ∈ Set.Ico (Real.pi / 2) Real.pi, ∀ w ∈ openDisk2 1,
        τ_sum (θ, w) = β_box (q₂ (θ, w)) ∧
        q₂ (θ, w) ∈ B_closed ∧
        -1 ≤ (q₂ (θ, w)).1 ∧ (q₂ (θ, w)).1 < -3 / 16 ∧
        ((q₂ (θ, w)).1 = -1 → (q₂ (θ, w)).2.1 < -11 / 16) := by
      intro θ hθ w hw
      obtain ⟨hw1, hw2⟩ := hw_coords w hw
      have hbr := (hBranches w hw).2.1 θ ⟨hθ.1, le_of_lt hθ.2⟩
      dsimp only at hbr
      rw [hγ₁_spd θ, Real.sqrt_sq (le_of_lt hv₀_pos)] at hbr
      refine ⟨hbr, ?_⟩
      rcases eq_or_lt_of_le hθ.1 with heq_lo | hgt_lo
      · rw [← heq_lo]
        have hg0 : γ₁ (Real.pi / 2) = (-1, -3 / 4) := by
          have h := (hγ_col 0 ⟨by linarith, by linarith⟩).1
          simpa using h
        have hq : q₂ (Real.pi / 2, w) = (-1, (-3 / 4 + (1 / 16) * w.1, (1 / 16) * w.2)) := by
          dsimp [q₂, ρ₁]; rw [hg0, hdγ₁_pi2]
          apply Prod.ext
          · dsimp; ring
          · apply Prod.ext
            · dsimp; field_simp [hv₀_ne]
            · rfl
        rw [hq]
        refine ⟨⟨by norm_num, ⟨by linarith [hw1.1], by linarith [hw1.2]⟩,
          ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩, le_rfl, by norm_num, ?_⟩
        intro _; dsimp; linarith [hw1.2]
      · have hb := hρ₁_box θ ⟨hgt_lo, hθ.2⟩ w.1 hw1
        dsimp only [q₂]
        refine ⟨⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
          ⟨le_of_lt hb.2.1, le_of_lt hb.2.2⟩,
          ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩,
          le_of_lt hb.1.1, hb.1.2, ?_⟩
        intro hu1; exfalso; linarith [hb.1.1]

    have hQ₄_char : ∀ θ ∈ Set.Ico (3 * Real.pi / 2) (2 * Real.pi), ∀ w ∈ openDisk2 1,
        τ_sum (θ, w) = β_box (q₄ (θ, w)) ∧
        q₄ (θ, w) ∈ B_closed ∧
        3 / 16 < (q₄ (θ, w)).1 ∧ (q₄ (θ, w)).1 ≤ 1 ∧
        ((q₄ (θ, w)).1 = 1 → 11 / 16 < (q₄ (θ, w)).2.1) := by
      intro θ hθ w hw
      obtain ⟨hw1, hw2⟩ := hw_coords w hw
      have hbr := (hBranches w hw).2.2.2 θ ⟨hθ.1, le_of_lt hθ.2⟩
      dsimp only at hbr
      rw [hγ₂_spd θ, Real.sqrt_sq (le_of_lt hv₀_pos)] at hbr
      refine ⟨hbr, ?_⟩
      rcases eq_or_lt_of_le hθ.1 with heq_lo | hgt_lo
      · rw [← heq_lo]
        have hg0 : γ₂ (3 * Real.pi / 2) = (1, 3 / 4) := by
          have h := (hγ_col 0 ⟨by linarith, by linarith⟩).2.2.1
          simpa using h
        have hq : q₄ (3 * Real.pi / 2, w) = (1, (3 / 4 - (1 / 16) * w.1, (1 / 16) * w.2)) := by
          dsimp [q₄, ρ₂]; rw [hg0, hdγ₂_3pi2]
          apply Prod.ext
          · dsimp; ring
          · apply Prod.ext
            · dsimp; field_simp [hv₀_ne]; ring
            · rfl
        rw [hq]
        refine ⟨⟨by norm_num, ⟨by linarith [hw1.2], by linarith [hw1.1]⟩,
          ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩, by norm_num, le_rfl, ?_⟩
        intro _; dsimp; linarith [hw1.2]
      · have hb := hρ₂_box θ ⟨hgt_lo, hθ.2⟩ w.1 hw1
        dsimp only [q₄]
        refine ⟨⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
          ⟨le_of_lt hb.2.1, le_of_lt hb.2.2⟩,
          ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩,
          hb.1.1, le_of_lt hb.1.2, ?_⟩
        intro hu1; exfalso; linarith [hb.1.2]

    have hDisj_Q1_box : ∀ θ₁ ∈ Set.Ico (0 : ℝ) (Real.pi / 2), ∀ w₁ ∈ openDisk2 1,
        ∀ p ∈ B_closed, -1 ≤ p.1 → p.1 ≤ 1 → (p.1 = 1 → 0 < p.2.1) →
        τ_sum (θ₁, w₁) ≠ β_box p := by
      intro θ₁ hθ₁ w₁ hw₁ p hpB hp_lo hp_hi hp_tip heq
      obtain ⟨hw1_1, hw1_2⟩ := hw_coords w₁ hw₁
      have hwh₁ : ((1 / 2) * w₁.1, (1 / 2) * w₁.2) ∈ openDisk2 1 := hw_half w₁ hw₁
      rw [(hBranches w₁ hw₁).1 θ₁ ⟨hθ₁.1, le_of_lt hθ₁.2⟩] at heq
      have hσ_lo : δ₁ ≤ σ₁ θ₁ := by
        rw [← hσ₁_0]
        exact hσ₁_smono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hθ₁.1, le_of_lt hθ₁.2⟩ hθ₁.1
      have hσ_hi : σ₁ θ₁ < 2 * Real.pi - δ₁ := by
        rw [← hσ₁_end]
        exact hσ₁_smono ⟨hθ₁.1, le_of_lt hθ₁.2⟩ ⟨by linarith, le_rfl⟩ hθ₁.2
      rcases le_or_gt (σ₁ θ₁) ((3 / 2) * δ₁) with hcol_L | hgt_L
      · rw [hOv₁ (σ₁ θ₁) ⟨by linarith, hcol_L⟩ _ hwh₁] at heq
        let p₁ : ℝ × (ℝ × ℝ) := (σ₁ θ₁ / δ₁, (-3 / 4 + (1 / 8) * ((1 / 2) * w₁.1), (1 / 8) * ((1 / 2) * w₁.2)))
        have hu1_lo : 1 ≤ p₁.1 := (one_le_div hδ₁_pos).mpr hσ_lo
        have hu1_hi : p₁.1 ≤ 3 / 2 := (div_le_iff₀ hδ₁_pos).mpr (by linarith)
        have hp₁_open : p₁ ∈ openBandBox3 :=
          ⟨⟨by linarith, by linarith⟩,
           ⟨by dsimp [p₁]; linarith [hw1_1.1], by dsimp [p₁]; linarith [hw1_1.2]⟩,
           ⟨by dsimp [p₁]; linarith [hw1_2.1], by dsimp [p₁]; linarith [hw1_2.2]⟩⟩
        have hpeq := hβ_inj hp₁_open (hB_sub_open hpB) heq
        have hp1_eq : p.1 = 1 := by
          have h := congrArg Prod.fst hpeq; linarith
        have hv_pos := hp_tip hp1_eq
        have hv_eq : p₁.2.1 = p.2.1 := congrArg (fun x => x.2.1) hpeq
        dsimp [p₁] at hv_eq; linarith [hw1_1.2]
      · rcases lt_or_ge (σ₁ θ₁) (2 * Real.pi - (3 / 2) * δ₁) with hmid | hcol_R
        · exact hNonRe₁ (σ₁ θ₁) ⟨le_of_lt hgt_L, le_of_lt hmid⟩ w₁ hw₁ ⟨p, hpB, heq.symm⟩
        · let φ := σ₁ θ₁ - 2 * Real.pi
          have hper : τ₁ (σ₁ θ₁, ((1 / 2) * w₁.1, (1 / 2) * w₁.2)) =
              τ₁ (φ, ((1 / 2) * w₁.1, (1 / 2) * w₁.2)) := by
            have harg : σ₁ θ₁ = φ + 2 * Real.pi := by dsimp [φ]; ring
            rw [harg, hT₁.2.1]
          rw [hper, hOv₁ φ ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩ _ hwh₁] at heq
          let p₁ : ℝ × (ℝ × ℝ) := (φ / δ₁, (-3 / 4 + (1 / 8) * ((1 / 2) * w₁.1), (1 / 8) * ((1 / 2) * w₁.2)))
          have hu1_lo : -3 / 2 ≤ p₁.1 := (le_div_iff₀ hδ₁_pos).mpr (by dsimp [φ]; linarith)
          have hu1_hi : p₁.1 < -1 := (div_lt_iff₀ hδ₁_pos).mpr (by dsimp [φ]; linarith)
          have hp₁_open : p₁ ∈ openBandBox3 :=
            ⟨⟨by linarith, by linarith⟩,
             ⟨by dsimp [p₁]; linarith [hw1_1.1], by dsimp [p₁]; linarith [hw1_1.2]⟩,
             ⟨by dsimp [p₁]; linarith [hw1_2.1], by dsimp [p₁]; linarith [hw1_2.2]⟩⟩
          have hpeq := hβ_inj hp₁_open (hB_sub_open hpB) heq
          have h := congrArg Prod.fst hpeq
          linarith

    have hDisj_Q3_box : ∀ θ₃ ∈ Set.Ico Real.pi (3 * Real.pi / 2), ∀ w₃ ∈ openDisk2 1,
        ∀ p ∈ B_closed, -1 ≤ p.1 → p.1 ≤ 1 → (p.1 = -1 → p.2.1 < 0) →
        τ_sum (θ₃, w₃) ≠ β_box p := by
      intro θ₃ hθ₃ w₃ hw₃ p hpB hp_lo hp_hi hp_tip heq
      obtain ⟨hw3_1, hw3_2⟩ := hw_coords w₃ hw₃
      let wh₃ : ℝ × ℝ := ((1 / 2) * w₃.1, (1 / 2) * w₃.2)
      have hwh₃ : wh₃ ∈ openDisk2 1 := hw_half w₃ hw₃
      have hw3_eq : (1 / 4 + (1 / 16) * w₃.1, (1 / 16) * ε * w₃.2) =
          (1 / 4 + (1 / 8) * wh₃.1, (1 / 8) * ε * wh₃.2) := by ext <;> (dsimp [wh₃]; ring)
      rw [(hBranches w₃ hw₃).2.2.1 θ₃ ⟨hθ₃.1, le_of_lt hθ₃.2⟩] at heq
      have hσ_lo : δ₂ ≤ σ₂ θ₃ := by
        rw [← hσ₂_pi]
        exact hσ₂_smono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hθ₃.1, le_of_lt hθ₃.2⟩ hθ₃.1
      have hσ_hi : σ₂ θ₃ < 2 * Real.pi - δ₂ := by
        rw [← hσ₂_end]
        exact hσ₂_smono ⟨hθ₃.1, le_of_lt hθ₃.2⟩ ⟨by linarith, le_rfl⟩ hθ₃.2
      rcases le_or_gt (σ₂ θ₃) ((3 / 2) * δ₂) with hcol_L | hgt_L
      · rw [hw3_eq, hOv₂ (σ₂ θ₃) ⟨by linarith, hcol_L⟩ wh₃ hwh₃] at heq
        let p₃ : ℝ × (ℝ × ℝ) := (-σ₂ θ₃ / δ₂, (3 / 4 - (1 / 8) * wh₃.1, (1 / 8) * wh₃.2))
        have hu3_lo : -3 / 2 ≤ p₃.1 := (le_div_iff₀ hδ₂_pos).mpr (by linarith)
        have hu3_hi : p₃.1 ≤ -1 := (div_le_iff₀ hδ₂_pos).mpr (by linarith)
        have hp₃_open : p₃ ∈ openBandBox3 :=
          ⟨⟨by linarith, by linarith⟩,
           ⟨by dsimp [p₃, wh₃]; linarith [hw3_1.2], by dsimp [p₃, wh₃]; linarith [hw3_1.1]⟩,
           ⟨by dsimp [p₃, wh₃]; linarith [hw3_2.1], by dsimp [p₃, wh₃]; linarith [hw3_2.2]⟩⟩
        have hpeq := hβ_inj hp₃_open (hB_sub_open hpB) heq
        have hp1_eq : p.1 = -1 := by
          have h := congrArg Prod.fst hpeq; linarith
        have hv_neg := hp_tip hp1_eq
        have hv_eq : p₃.2.1 = p.2.1 := congrArg (fun x => x.2.1) hpeq
        dsimp [p₃, wh₃] at hv_eq; linarith [hw3_1.2]
      · rcases lt_or_ge (σ₂ θ₃) (2 * Real.pi - (3 / 2) * δ₂) with hmid | hcol_R
        · exact hNonRe₂ (σ₂ θ₃) ⟨le_of_lt hgt_L, le_of_lt hmid⟩ w₃ hw₃ ⟨p, hpB, heq.symm⟩
        · let φ := σ₂ θ₃ - 2 * Real.pi
          have hper : τ₂ (ε * σ₂ θ₃, (1 / 4 + (1 / 8) * wh₃.1, (1 / 8) * ε * wh₃.2)) =
              τ₂ (ε * φ, (1 / 4 + (1 / 8) * wh₃.1, (1 / 8) * ε * wh₃.2)) := by
            rcases hε with rfl | rfl
            · have harg : 1 * σ₂ θ₃ = 1 * φ + 2 * Real.pi := by dsimp [φ]; ring
              rw [harg, hT₂.2.1]
            · have harg : (-1) * φ = (-1) * σ₂ θ₃ + 2 * Real.pi := by dsimp [φ]; ring
              rw [harg, hT₂.2.1]
          rw [hw3_eq, hper, hOv₂ φ ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩ wh₃ hwh₃] at heq
          let p₃ : ℝ × (ℝ × ℝ) := (-φ / δ₂, (3 / 4 - (1 / 8) * wh₃.1, (1 / 8) * wh₃.2))
          have hu3_lo : 1 < p₃.1 := (lt_div_iff₀ hδ₂_pos).mpr (by dsimp [φ]; linarith)
          have hu3_hi : p₃.1 ≤ 3 / 2 := (div_le_iff₀ hδ₂_pos).mpr (by dsimp [φ]; linarith)
          have hp₃_open : p₃ ∈ openBandBox3 :=
            ⟨⟨by linarith, by linarith⟩,
             ⟨by dsimp [p₃, wh₃]; linarith [hw3_1.2], by dsimp [p₃, wh₃]; linarith [hw3_1.1]⟩,
             ⟨by dsimp [p₃, wh₃]; linarith [hw3_2.1], by dsimp [p₃, wh₃]; linarith [hw3_2.2]⟩⟩
          have hpeq := hβ_inj hp₃_open (hB_sub_open hpB) heq
          have h := congrArg Prod.fst hpeq
          linarith

    let S := Set.prod (Set.Ico (0 : ℝ) (2 * Real.pi)) (openDisk2 1)
    have hInj_ord : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 ≤ p₂.1 → τ_sum p₁ = τ_sum p₂ → p₁ = p₂ := by
      rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ hle heq
      by_cases h1_q1 : θ₁ < Real.pi / 2
      · by_cases h2_q1 : θ₂ < Real.pi / 2
        · rw [(hBranches w₁ hw₁).1 θ₁ ⟨hθ₁.1, le_of_lt h1_q1⟩,
            (hBranches w₂ hw₂).1 θ₂ ⟨hθ₂.1, le_of_lt h2_q1⟩] at heq
          have hs1 : σ₁ θ₁ ∈ Set.Ico 0 (2 * Real.pi) := by
            have hlo : δ₁ ≤ σ₁ θ₁ := by
              rw [← hσ₁_0]
              exact hσ₁_smono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hθ₁.1, le_of_lt h1_q1⟩ hθ₁.1
            have hhi : σ₁ θ₁ < 2 * Real.pi - δ₁ := by
              rw [← hσ₁_end]
              exact hσ₁_smono ⟨hθ₁.1, le_of_lt h1_q1⟩ ⟨by linarith, le_rfl⟩ h1_q1
            exact ⟨by linarith, by linarith⟩
          have hs2 : σ₁ θ₂ ∈ Set.Ico 0 (2 * Real.pi) := by
            have hlo : δ₁ ≤ σ₁ θ₂ := by
              rw [← hσ₁_0]
              exact hσ₁_smono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hθ₂.1, le_of_lt h2_q1⟩ hθ₂.1
            have hhi : σ₁ θ₂ < 2 * Real.pi - δ₁ := by
              rw [← hσ₁_end]
              exact hσ₁_smono ⟨hθ₂.1, le_of_lt h2_q1⟩ ⟨by linarith, le_rfl⟩ h2_q1
            exact ⟨by linarith, by linarith⟩
          have hinj := hT₁.2.2.2.1 ⟨hs1, hw_half w₁ hw₁⟩ ⟨hs2, hw_half w₂ hw₂⟩ heq
          have hθ_eq : θ₁ = θ₂ :=
            hσ₁_smono.injOn ⟨hθ₁.1, le_of_lt h1_q1⟩ ⟨hθ₂.1, le_of_lt h2_q1⟩ (congrArg Prod.fst hinj)
          have hw_eq : w₁ = w₂ := by
            have hw_h := congrArg Prod.snd hinj
            ext
            · have h := congrArg Prod.fst hw_h; dsimp at h; linarith
            · have h := congrArg Prod.snd hw_h; dsimp at h; linarith
          exact Prod.ext hθ_eq hw_eq
        · by_cases h2_q2 : θ₂ < Real.pi
          · exfalso
            obtain ⟨hq_eq, hq_B, hq_lo, hq_hi, _⟩ := hQ₂_char θ₂ ⟨le_of_not_gt h2_q1, h2_q2⟩ w₂ hw₂
            rw [hq_eq] at heq
            exact hDisj_Q1_box θ₁ ⟨hθ₁.1, h1_q1⟩ w₁ hw₁ (q₂ (θ₂, w₂)) hq_B hq_lo
              (by linarith) (fun h1 => by exfalso; linarith) heq
          · by_cases h2_q3 : θ₂ < 3 * Real.pi / 2
            · exfalso
              rw [(hBranches w₁ hw₁).1 θ₁ ⟨hθ₁.1, le_of_lt h1_q1⟩,
                (hBranches w₂ hw₂).2.2.1 θ₂ ⟨le_of_not_gt h2_q2, le_of_lt h2_q3⟩] at heq
              exact Set.disjoint_left.mp hDisj₁₂
                ⟨(σ₁ θ₁, ((1 / 2) * w₁.1, (1 / 2) * w₁.2)), ⟨trivial, hw_half w₁ hw₁⟩, rfl⟩
                ⟨(ε * σ₂ θ₂, (1 / 4 + (1 / 16) * w₂.1, (1 / 16) * ε * w₂.2)),
                  ⟨trivial, hw_off2 w₂ hw₂⟩, heq.symm⟩
            · exfalso
              obtain ⟨hq_eq, hq_B, hq_lo, hq_hi, hq_tip⟩ :=
                hQ₄_char θ₂ ⟨le_of_not_gt h2_q3, hθ₂.2⟩ w₂ hw₂
              rw [hq_eq] at heq
              exact hDisj_Q1_box θ₁ ⟨hθ₁.1, h1_q1⟩ w₁ hw₁ (q₄ (θ₂, w₂)) hq_B
                (by linarith) hq_hi (fun h1 => by linarith [hq_tip h1]) heq
      · by_cases h1_q2 : θ₁ < Real.pi
        · obtain ⟨hq1_eq, hq1_B, hq1_lo, hq1_hi, hq1_tip⟩ :=
            hQ₂_char θ₁ ⟨le_of_not_gt h1_q1, h1_q2⟩ w₁ hw₁
          by_cases h2_q2 : θ₂ < Real.pi
          · obtain ⟨hq2_eq, hq2_B, _, _, _⟩ :=
              hQ₂_char θ₂ ⟨by linarith [le_of_not_gt h1_q1], h2_q2⟩ w₂ hw₂
            rw [hq1_eq, hq2_eq] at heq
            have hq_eq := hβ_inj (hB_sub_open hq1_B) (hB_sub_open hq2_B) heq
            have hr_eq : ρ₁ (θ₁, w₁.1) = ρ₁ (θ₂, w₂.1) := by
              apply Prod.ext
              · exact congrArg (fun x : ℝ × (ℝ × ℝ) => x.1) hq_eq
              · exact congrArg (fun x : ℝ × (ℝ × ℝ) => x.2.1) hq_eq
            have hpair := hρ₁_inj ⟨⟨le_of_not_gt h1_q1, le_of_lt h1_q2⟩, (hw_coords w₁ hw₁).1⟩
              ⟨⟨by linarith [le_of_not_gt h1_q1], le_of_lt h2_q2⟩, (hw_coords w₂ hw₂).1⟩ hr_eq
            have hθ_eq : θ₁ = θ₂ := congrArg Prod.fst hpair
            have hw1_eq : w₁.1 = w₂.1 := congrArg Prod.snd hpair
            have hw2_eq : w₁.2 = w₂.2 := by
              have hz := congrArg (fun x => x.2.2) hq_eq; dsimp [q₂] at hz; linarith
            exact Prod.ext hθ_eq (Prod.ext hw1_eq hw2_eq)
          · by_cases h2_q3 : θ₂ < 3 * Real.pi / 2
            · exfalso
              rw [hq1_eq] at heq
              exact hDisj_Q3_box θ₂ ⟨le_of_not_gt h2_q2, h2_q3⟩ w₂ hw₂ (q₂ (θ₁, w₁)) hq1_B
                hq1_lo (by linarith) (fun hm1 => by linarith [hq1_tip hm1]) heq.symm
            · exfalso
              obtain ⟨hq2_eq, hq2_B, hq2_lo, _, _⟩ :=
                hQ₄_char θ₂ ⟨le_of_not_gt h2_q3, hθ₂.2⟩ w₂ hw₂
              rw [hq1_eq, hq2_eq] at heq
              have h := congrArg Prod.fst (hβ_inj (hB_sub_open hq1_B) (hB_sub_open hq2_B) heq)
              linarith
        · by_cases h1_q3 : θ₁ < 3 * Real.pi / 2
          · by_cases h2_q3 : θ₂ < 3 * Real.pi / 2
            · rw [(hBranches w₁ hw₁).2.2.1 θ₁ ⟨le_of_not_gt h1_q2, le_of_lt h1_q3⟩,
                (hBranches w₂ hw₂).2.2.1 θ₂ ⟨by linarith [le_of_not_gt h1_q2], le_of_lt h2_q3⟩] at heq
              have hσ1_lo : δ₂ ≤ σ₂ θ₁ := by
                rw [← hσ₂_pi]
                exact hσ₂_smono.monotoneOn ⟨le_rfl, by linarith⟩
                  ⟨le_of_not_gt h1_q2, le_of_lt h1_q3⟩ (le_of_not_gt h1_q2)
              have hσ1_hi : σ₂ θ₁ < 2 * Real.pi - δ₂ := by
                rw [← hσ₂_end]
                exact hσ₂_smono ⟨le_of_not_gt h1_q2, le_of_lt h1_q3⟩ ⟨by linarith, le_rfl⟩ h1_q3
              have hσ2_lo : δ₂ ≤ σ₂ θ₂ := by
                rw [← hσ₂_pi]
                exact hσ₂_smono.monotoneOn ⟨le_rfl, by linarith⟩
                  ⟨by linarith [le_of_not_gt h1_q2], le_of_lt h2_q3⟩ (by linarith [le_of_not_gt h1_q2])
              have hσ2_hi : σ₂ θ₂ < 2 * Real.pi - δ₂ := by
                rw [← hσ₂_end]
                exact hσ₂_smono ⟨by linarith [le_of_not_gt h1_q2], le_of_lt h2_q3⟩ ⟨by linarith, le_rfl⟩ h2_q3
              have hpair_eq : σ₂ θ₁ = σ₂ θ₂ ∧
                  (1 / 4 + (1 / 16) * w₁.1, (1 / 16) * ε * w₁.2) =
                    (1 / 4 + (1 / 16) * w₂.1, (1 / 16) * ε * w₂.2) := by
                rcases hε with rfl | rfl
                · simp only [one_mul] at heq
                  have hinj := hT₂.2.2.2.1
                    ⟨⟨by linarith, by linarith⟩, by simpa [one_mul] using hw_off2 w₁ hw₁⟩
                    ⟨⟨by linarith, by linarith⟩, by simpa [one_mul] using hw_off2 w₂ hw₂⟩ heq
                  exact ⟨congrArg Prod.fst hinj, by simpa [one_mul] using congrArg Prod.snd hinj⟩
                · have hp1 := hT₂.2.1 ((-1) * σ₂ θ₁)
                    (1 / 4 + (1 / 16) * w₁.1, (1 / 16) * (-1) * w₁.2)
                  have hp2 := hT₂.2.1 ((-1) * σ₂ θ₂)
                    (1 / 4 + (1 / 16) * w₂.1, (1 / 16) * (-1) * w₂.2)
                  rw [← hp1, ← hp2] at heq
                  have hinj := hT₂.2.2.2.1
                    ⟨⟨by linarith, by linarith⟩, hw_off2 w₁ hw₁⟩
                    ⟨⟨by linarith, by linarith⟩, hw_off2 w₂ hw₂⟩ heq
                  have hf := congrArg Prod.fst hinj; dsimp at hf
                  exact ⟨by linarith, congrArg Prod.snd hinj⟩
              have hθ_eq : θ₁ = θ₂ :=
                hσ₂_smono.injOn ⟨le_of_not_gt h1_q2, le_of_lt h1_q3⟩
                  ⟨by linarith [le_of_not_gt h1_q2], le_of_lt h2_q3⟩ hpair_eq.1
              have hw_eq : w₁ = w₂ := by
                ext
                · have h := congrArg Prod.fst hpair_eq.2; dsimp at h; linarith
                · have h := congrArg Prod.snd hpair_eq.2; dsimp at h
                  have hmul : ε * w₁.2 = ε * w₂.2 := by linarith
                  exact mul_left_cancel₀ hε_ne hmul
              exact Prod.ext hθ_eq hw_eq
            · exfalso
              obtain ⟨hq2_eq, hq2_B, hq2_lo, hq2_hi, _⟩ :=
                hQ₄_char θ₂ ⟨le_of_not_gt h2_q3, hθ₂.2⟩ w₂ hw₂
              rw [hq2_eq] at heq
              exact hDisj_Q3_box θ₁ ⟨le_of_not_gt h1_q2, h1_q3⟩ w₁ hw₁ (q₄ (θ₂, w₂)) hq2_B
                (by linarith) hq2_hi (fun hm1 => by exfalso; linarith) heq
          · obtain ⟨hq1_eq, hq1_B, _, _, _⟩ := hQ₄_char θ₁ ⟨le_of_not_gt h1_q3, hθ₁.2⟩ w₁ hw₁
            obtain ⟨hq2_eq, hq2_B, _, _, _⟩ :=
              hQ₄_char θ₂ ⟨by linarith [le_of_not_gt h1_q3], hθ₂.2⟩ w₂ hw₂
            rw [hq1_eq, hq2_eq] at heq
            have hq_eq := hβ_inj (hB_sub_open hq1_B) (hB_sub_open hq2_B) heq
            have hr_eq : ρ₂ (θ₁, w₁.1) = ρ₂ (θ₂, w₂.1) := by
              apply Prod.ext
              · exact congrArg (fun x : ℝ × (ℝ × ℝ) => x.1) hq_eq
              · exact congrArg (fun x : ℝ × (ℝ × ℝ) => x.2.1) hq_eq
            have hpair := hρ₂_inj ⟨⟨le_of_not_gt h1_q3, le_of_lt hθ₁.2⟩, (hw_coords w₁ hw₁).1⟩
              ⟨⟨by linarith [le_of_not_gt h1_q3], le_of_lt hθ₂.2⟩, (hw_coords w₂ hw₂).1⟩ hr_eq
            have hθ_eq : θ₁ = θ₂ := congrArg Prod.fst hpair
            have hw1_eq : w₁.1 = w₂.1 := congrArg Prod.snd hpair
            have hw2_eq : w₁.2 = w₂.2 := by
              have hz := congrArg (fun x => x.2.2) hq_eq; dsimp [q₄] at hz; linarith
            exact Prod.ext hθ_eq (Prod.ext hw1_eq hw2_eq)

    have hτ_inj : Set.InjOn τ_sum S := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases le_total p₁.1 p₂.1 with hle | hge
      · exact hInj_ord p₁ hp₁ p₂ hp₂ hle heq
      · exact (hInj_ord p₂ hp₂ p₁ hp₁ hge heq.symm).symm

    have h0_disk : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2; norm_num
    let K_sum : Knot := {
      curve := fun θ => τ_sum (θ, (0, 0))
      smooth := hτ_sm.comp (contDiff_id.prodMk contDiff_const)
      periodic := fun t => hτ_per t (0, 0)
      injOn := fun s hs t ht heq =>
        congrArg Prod.fst (hτ_inj ⟨hs, h0_disk⟩ ⟨ht, h0_disk⟩ heq)
      immersion := by
        intro t h0
        have hfd : HasFDerivAt τ_sum (fderiv ℝ τ_sum (t, (0, 0))) (t, (0, 0)) :=
          ((hτ_sm.differentiable (by decide)).differentiableAt).hasFDerivAt
        have hin : HasDerivAt (fun s : ℝ => (s, ((0 : ℝ), (0 : ℝ)))) (1, (0, 0)) t := by
          have hraw := ((hasDerivAt_id t).hasFDerivAt.prodMk
            (hasDerivAt_const t ((0 : ℝ), (0 : ℝ))).hasFDerivAt).hasDerivAt
          have hv : (((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
              (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ × ℝ))) 1 : ℝ × (ℝ × ℝ)) = (1, (0, 0)) := by
            ext <;> simp
          rw [hv] at hraw
          exact hraw
        have hcomp : HasDerivAt (fun s : ℝ => τ_sum (s, (0, 0)))
            ((fderiv ℝ τ_sum (t, (0, 0))) (1, (0, 0))) t :=
          hfd.comp_hasDerivAt t hin
        rw [hcomp.deriv] at h0
        have hdet := hτ_det t (0, 0) h0_disk
        dsimp only at hdet
        rw [h0] at hdet
        unfold det3Vec at hdet
        simp at hdet
    }
    exact ⟨hτ_inj, ⟨K_sum, fun _ => rfl⟩⟩

  
  intro K₁ K₂ m₁ m₂ ε avoid τ₁ τ₂ β_box δ₁ δ₂
    hε hT₁ hT₂ hβ_sm hβ_inj hβ_det
    hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt
    hDisj₁₂ _hAv₁ _hAv₂ _hAvβ _hDisj_β_τ₂
    hOv₁ hNonRe₁ hOv₂ hNonRe₂
  obtain ⟨v₀, γ₁, γ₂, hv₀_gt1, hv₀_col, hγ₁_sm, hγ₂_sm, hγ₁_spd, hγ₂_spd, hγ_col,
    hγ₁_inj, hγ₂_inj, hγ₁_int, hγ₂_int, hγ₁_star, hγ₂_star,
    hρ₁_inj, hρ₂_inj, hρ₁_box, hρ₂_box, hρ₁_det, hρ₂_det⟩ := h_s1
  have hv₀_pos : 0 < v₀ := by linarith [hv₀_gt1]
  obtain ⟨σ₁, σ₂, hσ₁_sm, hσ₂_sm, hσ₁_deriv, hσ₁_0, hσ₁_end,
    hσ₂_deriv, hσ₂_pi, hσ₂_end, hσ_col⟩ :=
    h_s2 δ₁ δ₂ v₀ hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt hv₀_pos hv₀_col
  clear h_s2
  obtain ⟨τ_sum, hτ_sm, hτ_per, hτ_det, hBranches⟩ :=
    h_s3 K₁ K₂ m₁ m₂ ε τ₁ τ₂ β_box δ₁ δ₂ v₀ σ₁ σ₂ γ₁ γ₂
      hε hT₁ hT₂ hβ_sm hβ_det hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt hv₀_pos hv₀_col
      hOv₁ hOv₂ hσ₁_sm hσ₂_sm hσ₁_deriv hσ₂_deriv hσ_col
      hγ₁_sm hγ₂_sm hγ₁_spd hγ₂_spd hγ_col
      ⟨hρ₁_box, hρ₂_box, hρ₁_det, hρ₂_det⟩
  clear h_s3
  obtain ⟨hτ_inj, ⟨K_sum, hτ_core⟩⟩ :=
    h_s4 K₁ K₂ m₁ m₂ ε τ₁ τ₂ τ_sum β_box δ₁ δ₂ v₀ σ₁ σ₂ γ₁ γ₂
      hε hT₁ hT₂ hβ_inj hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt hv₀_pos hDisj₁₂
      hOv₁ hNonRe₁ hOv₂ hNonRe₂
      hσ₁_sm hσ₂_sm hσ₁_deriv hσ₁_0 hσ₁_end hσ₂_deriv hσ₂_pi hσ₂_end
      hγ₁_spd hγ₂_spd hγ_col
      ⟨hρ₁_inj, hρ₂_inj, hρ₁_box, hρ₂_box⟩
      hτ_sm hτ_per hτ_det hBranches
  clear h_s4
  have h0_col : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 32)) (Real.pi / 32) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hγ₁_start, hγ₁_end, hγ₂_start, hγ₂_end⟩ := hγ_col 0 h0_col
  simp only [add_zero, mul_zero, sub_zero] at hγ₁_start hγ₁_end hγ₂_start hγ₂_end
  exact ⟨K_sum, τ_sum, σ₁, σ₂, γ₁, γ₂,
    hσ₁_sm, hσ₂_sm, hσ₁_deriv, hσ₁_0, hσ₁_end,
    hσ₂_deriv, hσ₂_pi, hσ₂_end,
    hγ₁_sm, hγ₂_sm, hγ₁_inj, hγ₂_inj,
    hγ₁_start, hγ₁_end, hγ₂_start, hγ₂_end,
    hγ₁_int, hγ₂_int, hγ₁_star, hγ₂_star,
    hτ_sm, hτ_per, hτ_core, hτ_inj, hτ_det, hBranches⟩


theorem rbg_band_sum_biot_savart_linking : RBGGaussHomotopyInv →
    (∀ (γ₁ γ₂ : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      DisjointUpperDiskBounds γ₁ γ₂ →
      gaussLinking γ₁ γ₂ = 0) →
    ∀ (K₁ K₂ K_sum : Knot) (m₁ m₂ lk : ℤ) (ε : ℝ)
      (τ₁ τ₂ τ_sum β_box : ℝ × (ℝ × ℝ) → R3) (δ₁ δ₂ : ℝ)
      (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
      (ε = 1 ∨ ε = -1) →
      IsFramedTube K₁ m₁ τ₁ →
      IsFramedTube K₂ m₂ τ₂ →
      gaussLinking K₁.curve K₂.curve = (lk : ℝ) →
      ContDiff ℝ (⊤ : ℕ∞) β_box →
      Set.InjOn β_box openBandBox3 →
      0 < δ₁ → δ₁ < Real.pi / 2 →
      0 < δ₂ → δ₂ < Real.pi / 2 →
      Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
        (τ₂ '' Set.prod Set.univ (openDisk2 1)) →
      Disjoint (β_box '' openBandBox3)
        (τ₂ '' Set.prod Set.univ (openDisk2 (1 / 16))) →
      (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        τ₁ (θ, w) = β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) →
      (∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
      (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
        τ₂ (ε * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε * w.2)) =
          β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) →
      (∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
        τ₂ (ε * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2)) ∉
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
      ContDiff ℝ (⊤ : ℕ∞) σ₁ →
      ContDiff ℝ (⊤ : ℕ∞) σ₂ →
      (∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv σ₁ θ) →
      σ₁ 0 = δ₁ →
      σ₁ (Real.pi / 2) = 2 * Real.pi - δ₁ →
      (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv σ₂ θ) →
      σ₂ Real.pi = δ₂ →
      σ₂ (3 * Real.pi / 2) = 2 * Real.pi - δ₂ →
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      γ₁ (Real.pi / 2) = (-1, -3 / 4) →
      γ₁ Real.pi = (-1, 3 / 4) →
      γ₂ (3 * Real.pi / 2) = (1, 3 / 4) →
      γ₂ (2 * Real.pi) = (1, -3 / 4) →
      (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        (γ₁ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (γ₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        (γ₂ θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧ (γ₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      ContDiff ℝ (⊤ : ℕ∞) τ_sum →
      (∀ θ w, τ_sum (θ + 2 * Real.pi, w) = τ_sum (θ, w)) →
      (∀ θ, τ_sum (θ, (0, 0)) = K_sum.curve θ) →
      Set.InjOn τ_sum (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) →
      (∀ w ∈ openDisk2 1,
        (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
          τ_sum (θ, w) = τ₁ (σ₁ θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
        (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
          let d := deriv γ₁ θ
          let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
          τ_sum (θ, w) =
            β_box ((γ₁ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
              ((γ₁ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
        (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
          τ_sum (θ, w) =
            τ₂ (ε * σ₂ θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2))) ∧
        (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
          let d := deriv γ₂ θ
          let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
          τ_sum (θ, w) =
            β_box ((γ₂ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
              ((γ₂ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)))) →
      gaussLinking K_sum.curve (fun θ => τ_sum (θ, (1 / 2, 0))) =
        ((m₁ + m₂ + 2 * (if ε = 1 then lk else -lk) : ℤ) : ℝ) ∧
      gaussLinking K_sum.curve K₂.curve =
        (lk : ℝ) + (if ε = 1 then (m₂ : ℝ) else -(m₂ : ℝ)) ∧
      (∀ K_ext : Knot,
        Disjoint (Set.range K_ext.curve) (τ₁ '' Set.prod Set.univ (openDisk2 1)) →
        Disjoint (Set.range K_ext.curve) (τ₂ '' Set.prod Set.univ (openDisk2 1)) →
        Disjoint (Set.range K_ext.curve) (β_box '' openBandBox3) →
        gaussLinking K_ext.curve K_sum.curve =
          gaussLinking K_ext.curve K₁.curve +
            (if ε = 1 then gaussLinking K_ext.curve K₂.curve
             else -gaussLinking K_ext.curve K₂.curve)) :=
by
  intro hGauss hZeroDisk K₁ K₂ K_sum m₁ m₂ lk ε τ₁ τ₂ τ_sum β_box δ₁ δ₂ σ₁ σ₂ γ₁ γ₂
    hε hT₁ hT₂ hLk hβ_smooth hβ_inj hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt
    hDisj₁₂ hDisj_β_τ₂ hOv₁ hNonRe₁ hOv₂ hNonRe₂
    hσ₁_smooth hσ₂_smooth hσ₁_deriv hσ₁_0 hσ₁_end hσ₂_deriv hσ₂_pi hσ₂_end
    hγ₁_smooth hγ₂_smooth hγ₁_start hγ₁_end hγ₂_start hγ₂_end hγ₁_int hγ₂_int
    hτ_sum_smooth hτ_sum_per hτ_sum_core hτ_sum_inj hBranches
  obtain ⟨hτ₁_smooth, hτ₁_per, hτ₁_core, hτ₁_inj, _, hτ₁_lk⟩ := hT₁
  obtain ⟨hτ₂_smooth, hτ₂_per, hτ₂_core, hτ₂_inj, _, hτ₂_lk⟩ := hT₂
  
  
  
  have hDet_swap : ∀ u v x y : R3,
      det3Vec v u (y - x) = det3Vec u v (x - y) := by
    intro u v x y
    have h0a : (y - x) 0 = y 0 - x 0 := (inscribedProjR3 0).map_sub y x
    have h1a : (y - x) 1 = y 1 - x 1 := (inscribedProjR3 1).map_sub y x
    have h2a : (y - x) 2 = y 2 - x 2 := (inscribedProjR3 2).map_sub y x
    have h0b : (x - y) 0 = x 0 - y 0 := (inscribedProjR3 0).map_sub x y
    have h1b : (x - y) 1 = x 1 - y 1 := (inscribedProjR3 1).map_sub x y
    have h2b : (x - y) 2 = x 2 - y 2 := (inscribedProjR3 2).map_sub x y
    unfold det3Vec
    rw [h0a, h1a, h2a, h0b, h1b, h2b]
    ring
  have hDet_smul1 : ∀ (c : ℝ) (u v w : R3),
      det3Vec (c • u) v w = c * det3Vec u v w := by
    intro c u v w
    have h0 : (c • u) 0 = c * u 0 := (inscribedProjR3 0).map_smul c u
    have h1 : (c • u) 1 = c * u 1 := (inscribedProjR3 1).map_smul c u
    have h2 : (c • u) 2 = c * u 2 := (inscribedProjR3 2).map_smul c u
    unfold det3Vec
    rw [h0, h1, h2]
    ring
  have hContBsK : ∀ {X : Type} [TopologicalSpace X] (f₁ d₁ f₂ d₂ : X → R3),
      Continuous f₁ → Continuous d₁ → Continuous f₂ → Continuous d₂ →
      (∀ x : X, f₁ x ≠ f₂ x) →
      Continuous (fun x : X => det3Vec (d₁ x) (d₂ x) (f₁ x - f₂ x) / ‖f₁ x - f₂ x‖ ^ 3) := by
    intro X _ f₁ d₁ f₂ d₂ hf₁ hd₁ hf₂ hd₂ hne
    have hcoord : ∀ (g : X → R3) (hg : Continuous g) (j : Fin 3), Continuous (fun x => g x j) :=
      fun g hg j => (inscribedProjR3 j).continuous.comp hg
    have hsub : Continuous (fun x => f₁ x - f₂ x) := hf₁.sub hf₂
    have hnum : Continuous (fun x => det3Vec (d₁ x) (d₂ x) (f₁ x - f₂ x)) := by
      unfold det3Vec
      exact (((hcoord d₁ hd₁ 0).mul
          (((hcoord d₂ hd₂ 1).mul (hcoord _ hsub 2)).sub ((hcoord d₂ hd₂ 2).mul (hcoord _ hsub 1)))).sub
        ((hcoord d₁ hd₁ 1).mul
          (((hcoord d₂ hd₂ 0).mul (hcoord _ hsub 2)).sub ((hcoord d₂ hd₂ 2).mul (hcoord _ hsub 0))))).add
        ((hcoord d₁ hd₁ 2).mul
          (((hcoord d₂ hd₂ 0).mul (hcoord _ hsub 1)).sub ((hcoord d₂ hd₂ 1).mul (hcoord _ hsub 0))))
    exact hnum.div ((hsub.norm).pow 3)
      (fun x => pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne x))))
  have hSymm : ∀ (α β : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) β →
      (∀ s t : ℝ, α s ≠ β t) →
      gaussLinking β α = gaussLinking α β := by
    intro α β hα hβ hne
    let fK : ℝ → ℝ → ℝ := fun s t =>
      det3Vec (deriv α s) (deriv β t) (α s - β t) / ‖α s - β t‖ ^ 3
    have hK_cont : Continuous (Function.uncurry fK) :=
      hContBsK (fun p : ℝ × ℝ => α p.1) (fun p : ℝ × ℝ => deriv α p.1)
        (fun p : ℝ × ℝ => β p.2) (fun p : ℝ × ℝ => deriv β p.2)
        (hα.continuous.comp continuous_fst)
        ((hα.continuous_deriv (by decide)).comp continuous_fst)
        (hβ.continuous.comp continuous_snd)
        ((hβ.continuous_deriv (by decide)).comp continuous_snd)
        (fun p : ℝ × ℝ => hne p.1 p.2)
    have hSwapPt : ∀ s t : ℝ,
        det3Vec (deriv β t) (deriv α s) (β t - α s) / ‖β t - α s‖ ^ 3 = fK s t := by
      intro s t
      dsimp only [fK]
      rw [hDet_swap (deriv α s) (deriv β t) (α s) (β t), norm_sub_rev (β t) (α s)]
    let I := Set.Ioc (0 : ℝ) (2 * Real.pi)
    let μ := MeasureTheory.volume.restrict I
    have hK_int_Icc : MeasureTheory.IntegrableOn (Function.uncurry fK)
        (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume :=
      hK_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hK_int_Ioc : MeasureTheory.IntegrableOn (Function.uncurry fK) (I ×ˢ I) MeasureTheory.volume :=
      hK_int_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hProdEq : μ.prod μ = MeasureTheory.volume.restrict (I ×ˢ I) := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    have hK_int : MeasureTheory.Integrable (Function.uncurry fK) (μ.prod μ) := by
      rw [hProdEq]
      exact hK_int_Ioc
    have hFub := MeasureTheory.integral_integral_swap hK_int
    unfold gaussLinking
    congr 1
    have hle : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
    calc intervalIntegral (fun t => intervalIntegral
            (fun s => det3Vec (deriv β t) (deriv α s) (β t - α s) / ‖β t - α s‖ ^ 3)
            0 (2 * Real.pi) MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume
      _ = ∫ t, (∫ s, fK s t ∂μ) ∂μ := by
          rw [intervalIntegral.integral_of_le hle]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [intervalIntegral.integral_of_le hle]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          exact hSwapPt s t
      _ = ∫ s, (∫ t, fK s t ∂μ) ∂μ := hFub.symm
      _ = intervalIntegral (fun s => intervalIntegral
            (fun t => det3Vec (deriv α s) (deriv β t) (α s - β t) / ‖α s - β t‖ ^ 3)
            0 (2 * Real.pi) MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume := by
          rw [intervalIntegral.integral_of_le hle]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          dsimp only
          rw [intervalIntegral.integral_of_le hle]
  have hSign : ∀ (ε₀ : ℝ) (α γ : ℝ → R3),
      (ε₀ = 1 ∨ ε₀ = -1) →
      ContDiff ℝ (⊤ : ℕ∞) α →
      (∀ s : ℝ, α (s + 2 * Real.pi) = α s) →
      gaussLinking (fun s => α (ε₀ * s)) γ = ε₀ * gaussLinking α γ := by
    intro ε₀ α γ hε₀ hα hα_per
    rcases hε₀ with rfl | rfl
    · have hfn : (fun s => α (1 * s)) = α := funext fun s => by rw [one_mul]
      rw [hfn, one_mul]
    · let F : ℝ → ℝ := fun u =>
        intervalIntegral
          (fun t => det3Vec (deriv α u) (deriv γ t) (α u - γ t) / ‖α u - γ t‖ ^ 3)
          0 (2 * Real.pi) MeasureTheory.volume
      have hdα_per : ∀ u : ℝ, deriv α (u + 2 * Real.pi) = deriv α u := by
        intro u
        rw [← deriv_comp_add_const α (2 * Real.pi) u]
        have hfun : (fun x => α (x + 2 * Real.pi)) = α := funext hα_per
        rw [hfun]
      have hF_per : Function.Periodic F (2 * Real.pi) := by
        intro u
        dsimp only [F]
        simp only [hα_per u, hdα_per u]
      have hInner : ∀ s : ℝ,
          intervalIntegral
            (fun t => det3Vec (deriv (fun x => α (-1 * x)) s) (deriv γ t)
              (α (-1 * s) - γ t) / ‖α (-1 * s) - γ t‖ ^ 3)
            0 (2 * Real.pi) MeasureTheory.volume = -F (-s) := by
        intro s
        have hd : deriv (fun x => α (-1 * x)) s = (-1 : ℝ) • deriv α (-s) := by
          rw [deriv_comp_mul_left (-1 : ℝ) α s, neg_one_mul]
        have hpt : (fun t => det3Vec (deriv (fun x => α (-1 * x)) s) (deriv γ t)
            (α (-1 * s) - γ t) / ‖α (-1 * s) - γ t‖ ^ 3) =
            fun t => -(det3Vec (deriv α (-s)) (deriv γ t) (α (-s) - γ t) / ‖α (-s) - γ t‖ ^ 3) := by
          funext t
          rw [hd, neg_one_mul, hDet_smul1 (-1 : ℝ), neg_one_mul, neg_div]
        rw [hpt, intervalIntegral.integral_neg]
      unfold gaussLinking
      have hOutEq : (fun s => intervalIntegral
          (fun t => det3Vec (deriv (fun x => α (-1 * x)) s) (deriv γ t)
            (α (-1 * s) - γ t) / ‖α (-1 * s) - γ t‖ ^ 3)
          0 (2 * Real.pi) MeasureTheory.volume) = fun s => -F (-s) := funext hInner
      rw [hOutEq, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg F, neg_zero]
      have hShift := hF_per.intervalIntegral_add_eq (-2 * Real.pi) 0
      have h1 : -2 * Real.pi + 2 * Real.pi = (0 : ℝ) := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h1, h2] at hShift
      rw [show -(2 * Real.pi) = -2 * Real.pi by ring, hShift]
      dsimp only [F]
      ring
  have hSign_τ₂ : ∀ (w : ℝ × ℝ) (γ : ℝ → R3),
      gaussLinking (fun s => τ₂ (ε * s, w)) γ = ε * gaussLinking (fun s => τ₂ (s, w)) γ :=
    fun w γ => hSign ε (fun s => τ₂ (s, w)) γ hε
      (hτ₂_smooth.comp (contDiff_id.prodMk contDiff_const)) (fun s => hτ₂_per s w)
  have hDiskConv : ∀ (a b : ℝ × ℝ) (u : ℝ),
      a ∈ openDisk2 1 → b ∈ openDisk2 1 → u ∈ Set.Icc (0 : ℝ) 1 →
      ((1 - u) * a.1 + u * b.1, (1 - u) * a.2 + u * b.2) ∈ openDisk2 1 := by
    intro a b u ha hb hu
    change ((1 - u) * a.1 + u * b.1) ^ 2 + ((1 - u) * a.2 + u * b.2) ^ 2 < 1 ^ 2
    have ha' : a.1 ^ 2 + a.2 ^ 2 < 1 ^ 2 := ha
    have hb' : b.1 ^ 2 + b.2 ^ 2 < 1 ^ 2 := hb
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simpa using ha'
    · have hid : ((1 - u) * a.1 + u * b.1) ^ 2 + ((1 - u) * a.2 + u * b.2) ^ 2 =
          (1 - u) * (a.1 ^ 2 + a.2 ^ 2) + u * (b.1 ^ 2 + b.2 ^ 2) -
            u * (1 - u) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by ring
      rw [hid]
      have h1 : 0 < u * (1 - (b.1 ^ 2 + b.2 ^ 2)) := mul_pos hu_pos (by linarith)
      have h2 : 0 ≤ (1 - u) * (1 - (a.1 ^ 2 + a.2 ^ 2)) :=
        mul_nonneg (sub_nonneg.mpr hu.2) (by linarith)
      have h3 : 0 ≤ u * (1 - u) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) :=
        mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
  have hMod2Pi : ∀ x : ℝ,
      let k : ℤ := Int.floor (x / (2 * Real.pi))
      x - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro x
    have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    refine ⟨?_, ?_⟩
    · have hle : (Int.floor (x / (2 * Real.pi)) : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
      have hmul := (le_div_iff₀ hp).mp hle
      linarith
    · have hlt : x / (2 * Real.pi) < (Int.floor (x / (2 * Real.pi)) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hmul := (div_lt_iff₀ hp).mp hlt
      linarith
  have hSameTubeNe : ∀ (τ : ℝ × (ℝ × ℝ) → R3),
      (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) →
      Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) →
      ∀ (w₁ w₂ : ℝ × ℝ), w₁ ∈ openDisk2 1 → w₂ ∈ openDisk2 1 → w₁ ≠ w₂ →
      ∀ s t : ℝ, τ (s, w₁) ≠ τ (t, w₂) := by
    intro τ hτ_per hτ_inj w₁ w₂ hw₁ hw₂ hne s t hEq
    let ks := Int.floor (s / (2 * Real.pi))
    let kt := Int.floor (t / (2 * Real.pi))
    have hs_per : Function.Periodic (fun x => τ (x, w₁)) (2 * Real.pi) := fun x => hτ_per x w₁
    have ht_per : Function.Periodic (fun x => τ (x, w₂)) (2 * Real.pi) := fun x => hτ_per x w₂
    have hEq₀ : τ (s - (ks : ℝ) * (2 * Real.pi), w₁) = τ (t - (kt : ℝ) * (2 * Real.pi), w₂) := by
      rw [hs_per.sub_int_mul_eq ks, ht_per.sub_int_mul_eq kt]
      exact hEq
    exact hne (congrArg Prod.snd (hτ_inj ⟨hMod2Pi s, hw₁⟩ ⟨hMod2Pi t, hw₂⟩ hEq₀))
  have hCrossTubeNe : ∀ (w₁ w₂ : ℝ × ℝ),
      w₁ ∈ openDisk2 1 → w₂ ∈ openDisk2 1 →
      ∀ s t : ℝ, τ₁ (s, w₁) ≠ τ₂ (t, w₂) := by
    intro w₁ w₂ hw₁ hw₂ s t hEq
    exact Set.disjoint_left.mp hDisj₁₂ ⟨(s, w₁), ⟨trivial, hw₁⟩, rfl⟩ ⟨(t, w₂), ⟨trivial, hw₂⟩, hEq.symm⟩
  have hTubeAffHom : ∀ (τ : ℝ × (ℝ × ℝ) → R3) (p₀ p₁ q₀ q₁ : ℝ × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) τ →
      (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) →
      Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) →
      p₀ ∈ openDisk2 1 → p₁ ∈ openDisk2 1 →
      q₀ ∈ openDisk2 1 → q₁ ∈ openDisk2 1 →
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        ((1 - u) * p₀.1 + u * p₁.1, (1 - u) * p₀.2 + u * p₁.2) ≠
          ((1 - u) * q₀.1 + u * q₁.1, (1 - u) * q₀.2 + u * q₁.2)) →
      gaussLinking (fun s => τ (s, p₀)) (fun t => τ (t, q₀)) =
        gaussLinking (fun s => τ (s, p₁)) (fun t => τ (t, q₁)) := by
    intro τ p₀ p₁ q₀ q₁ hτ_sm hτ_per hτ_inj hp₀ hp₁ hq₀ hq₁ hne
    let pw : ℝ → ℝ × ℝ := fun u => ((1 - u) * p₀.1 + u * p₁.1, (1 - u) * p₀.2 + u * p₁.2)
    let qw : ℝ → ℝ × ℝ := fun u => ((1 - u) * q₀.1 + u * q₁.1, (1 - u) * q₀.2 + u * q₁.2)
    let Γ₁ : ℝ × ℝ → R3 := fun x => τ (x.2, pw x.1)
    let Γ₂ : ℝ × ℝ → R3 := fun x => τ (x.2, qw x.1)
    have hpw_sm : ContDiff ℝ (⊤ : ℕ∞) pw :=
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)).prodMk
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const))
    have hqw_sm : ContDiff ℝ (⊤ : ℕ∞) qw :=
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)).prodMk
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const))
    have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁ := hτ_sm.comp (contDiff_snd.prodMk (hpw_sm.comp contDiff_fst))
    have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂ := hτ_sm.comp (contDiff_snd.prodMk (hqw_sm.comp contDiff_fst))
    have hDisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) := fun u hu s t =>
      hSameTubeNe τ hτ_per hτ_inj (pw u) (qw u)
        (hDiskConv p₀ p₁ u hp₀ hp₁ hu) (hDiskConv q₀ q₁ u hq₀ hq₁ hu) (hne u hu) s t
    have hHom := hGauss Γ₁ Γ₂ hΓ₁_sm (fun u s => hτ_per s (pw u)) hΓ₂_sm (fun u t => hτ_per t (qw u)) hDisj
    have h0_p : (fun s => Γ₁ (0, s)) = fun s => τ (s, p₀) := by
      funext s; dsimp only [Γ₁, pw]; congr 1; ext <;> simp
    have h0_q : (fun t => Γ₂ (0, t)) = fun t => τ (t, q₀) := by
      funext t; dsimp only [Γ₂, qw]; congr 1; ext <;> simp
    have h1_p : (fun s => Γ₁ (1, s)) = fun s => τ (s, p₁) := by
      funext s; dsimp only [Γ₁, pw]; congr 1; ext <;> simp
    have h1_q : (fun t => Γ₂ (1, t)) = fun t => τ (t, q₁) := by
      funext t; dsimp only [Γ₂, qw]; congr 1; ext <;> simp
    rw [h1_p, h1_q, h0_p, h0_q] at hHom
    exact hHom.symm
  have hContr : ∀ (τ : ℝ × (ℝ × ℝ) → R3) (w₀ : ℝ × ℝ) (γ_ext : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) τ →
      (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) →
      w₀ ∈ openDisk2 1 →
      ContDiff ℝ (⊤ : ℕ∞) γ_ext →
      (∀ t : ℝ, γ_ext (t + 2 * Real.pi) = γ_ext t) →
      Disjoint (τ '' Set.prod Set.univ (openDisk2 1)) (Set.range γ_ext) →
      gaussLinking (fun s => τ (s, w₀)) γ_ext = gaussLinking (fun s => τ (s, (0, 0))) γ_ext := by
    intro τ w₀ γ_ext hτ_sm hτ_per hw₀ hγ_sm hγ_per hDisj
    let pw : ℝ → ℝ × ℝ := fun u => ((1 - u) * w₀.1, (1 - u) * w₀.2)
    let Γ₁ : ℝ × ℝ → R3 := fun x => τ (x.2, pw x.1)
    let Γ₂ : ℝ × ℝ → R3 := fun x => γ_ext x.2
    have hpw_sm : ContDiff ℝ (⊤ : ℕ∞) pw :=
      ((contDiff_const.sub contDiff_id).mul contDiff_const).prodMk
      ((contDiff_const.sub contDiff_id).mul contDiff_const)
    have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁ := hτ_sm.comp (contDiff_snd.prodMk (hpw_sm.comp contDiff_fst))
    have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂ := hγ_sm.comp contDiff_snd
    have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2; norm_num
    have hDisj' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) := by
      intro u hu s t hEq
      have hpw_in : pw u ∈ openDisk2 1 := by
        have h := hDiskConv w₀ (0, 0) u hw₀ h0_in hu
        simpa [pw] using h
      exact Set.disjoint_left.mp hDisj ⟨(s, pw u), ⟨trivial, hpw_in⟩, rfl⟩ ⟨t, hEq.symm⟩
    have hHom := hGauss Γ₁ Γ₂ hΓ₁_sm (fun u s => hτ_per s (pw u)) hΓ₂_sm (fun _ t => hγ_per t) hDisj'
    have h0_p : (fun s => Γ₁ (0, s)) = fun s => τ (s, w₀) := by
      funext s; dsimp only [Γ₁, pw]; congr 1; ext <;> simp
    have h1_p : (fun s => Γ₁ (1, s)) = fun s => τ (s, (0, 0)) := by
      funext s; dsimp only [Γ₁, pw]; congr 1; ext <;> simp
    rw [h1_p, h0_p] at hHom
    exact hHom.symm
  
  
  
  let r2D : ℝ × ℝ → ℝ := fun q => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  let θ₁_fn : ℝ × ℝ → ℝ := fun q => 2 * Real.arctan (q.2 / (r2D q + q.1))
  let θ₂_fn : ℝ × ℝ → ℝ := fun q => Real.pi - 2 * Real.arctan (q.2 / (r2D q - q.1))
  have hCircleLiftProps : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F),
      ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
      ∃ liftG : ℝ × ℝ → F,
        (∀ q : ℝ × ℝ, liftG q ∈ Set.range g) ∧
        (∀ q₀ : ℝ × ℝ, q₀ ≠ (0, 0) → ContDiffAt ℝ (⊤ : ℕ∞) liftG q₀) ∧
        (∀ θ : ℝ, liftG (Real.cos θ, Real.sin θ) = g θ) := by
    intro F _ _ g hg_sm hg_per
    let liftG : ℝ × ℝ → F := fun q => if 0 ≤ q.1 then g (θ₁_fn q) else g (θ₂_fn q)
    have hRange : ∀ q : ℝ × ℝ, liftG q ∈ Set.range g := by
      intro q; dsimp only [liftG]; split_ifs <;> exact ⟨_, rfl⟩
    have hOverlap : ∀ q : ℝ × ℝ, q.2 ≠ 0 → liftG q = g (θ₁_fn q) := by
      intro q hq2
      dsimp only [liftG]
      split_ifs with hq1
      · rfl
      · have hsq2 : 0 < q.2 ^ 2 := sq_pos_of_ne_zero hq2
        have habs_lt : |q.1| < r2D q := by
          dsimp only [r2D]
          rw [← Real.sqrt_sq_eq_abs q.1]
          exact Real.sqrt_lt_sqrt (sq_nonneg q.1) (by linarith)
        have hbounds := abs_lt.mp habs_lt
        have hp_pos : 0 < r2D q + q.1 := by linarith
        have hm_pos : 0 < r2D q - q.1 := by linarith
        have hprod : (r2D q + q.1) * (r2D q - q.1) = q.2 ^ 2 := by
          have hr2 : r2D q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
          calc (r2D q + q.1) * (r2D q - q.1) = r2D q ^ 2 - q.1 ^ 2 := by ring
            _ = q.2 ^ 2 := by linarith
        have hinv_eq : q.2 / (r2D q - q.1) = (q.2 / (r2D q + q.1))⁻¹ := by
          rw [inv_div]
          field_simp [hq2, ne_of_gt hp_pos, ne_of_gt hm_pos]
          linarith [hprod]
        rcases lt_or_gt_of_ne hq2 with hneg | hpos
        · have hu_neg : q.2 / (r2D q + q.1) < 0 := div_neg_of_neg_of_pos hneg hp_pos
          have hθ_eq : θ₂_fn q = θ₁_fn q + 2 * Real.pi := by
            dsimp only [θ₁_fn, θ₂_fn]
            rw [hinv_eq, Real.arctan_inv_of_neg hu_neg]
            ring
          rw [hθ_eq, hg_per]
        · have hu_pos : 0 < q.2 / (r2D q + q.1) := div_pos hpos hp_pos
          have hθ_eq : θ₂_fn q = θ₁_fn q := by
            dsimp only [θ₁_fn, θ₂_fn]
            rw [hinv_eq, Real.arctan_inv_of_pos hu_pos]
            ring
          rw [hθ_eq]
    have hSmoothAway : ∀ q₀ : ℝ × ℝ, q₀ ≠ (0, 0) → ContDiffAt ℝ (⊤ : ℕ∞) liftG q₀ := by
      intro q₀ hq₀
      have hsq_pos : 0 < q₀.1 ^ 2 + q₀.2 ^ 2 := by
        by_contra hle
        have h1 : q₀.1 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
        have h2 : q₀.2 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
        exact hq₀ (Prod.ext h1 h2)
      have hr_cd : ContDiffAt ℝ (⊤ : ℕ∞) r2D q₀ :=
        (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt).sqrt (ne_of_gt hsq_pos)
      by_cases hq₀2 : q₀.2 = 0
      · have hq₀1_ne : q₀.1 ≠ 0 := fun h1 => hq₀ (Prod.ext h1 hq₀2)
        rcases lt_or_gt_of_ne hq₀1_ne with hq₀1_neg | hq₀1_pos
        · have hm_pos : 0 < r2D q₀ - q₀.1 := by linarith [Real.sqrt_nonneg (q₀.1 ^ 2 + q₀.2 ^ 2)]
          have hθ₂_cd : ContDiffAt ℝ (⊤ : ℕ∞) θ₂_fn q₀ :=
            contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp q₀
              (contDiff_snd.contDiffAt.div (hr_cd.sub contDiff_fst.contDiffAt) (ne_of_gt hm_pos))))
          have hgθ₂_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => g (θ₂_fn q)) q₀ :=
            hg_sm.contDiffAt.comp q₀ hθ₂_cd
          have hev : liftG =ᶠ[nhds q₀] (fun q => g (θ₂_fn q)) :=
            Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hq₀1_neg)
              (fun q (hq : q.1 < 0) => by dsimp only [liftG]; simp [not_le.mpr hq])
          exact hgθ₂_cd.congr_of_eventuallyEq hev
        · have hp_pos : 0 < r2D q₀ + q₀.1 := by linarith [Real.sqrt_nonneg (q₀.1 ^ 2 + q₀.2 ^ 2)]
          have hθ₁_cd : ContDiffAt ℝ (⊤ : ℕ∞) θ₁_fn q₀ :=
            contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp q₀
              (contDiff_snd.contDiffAt.div (hr_cd.add contDiff_fst.contDiffAt) (ne_of_gt hp_pos)))
          have hgθ₁_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => g (θ₁_fn q)) q₀ :=
            hg_sm.contDiffAt.comp q₀ hθ₁_cd
          have hev : liftG =ᶠ[nhds q₀] (fun q => g (θ₁_fn q)) :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hq₀1_pos)
              (fun q (hq : 0 < q.1) => by dsimp only [liftG]; simp [le_of_lt hq])
          exact hgθ₁_cd.congr_of_eventuallyEq hev
      · have habs_lt : |q₀.1| < r2D q₀ := by
          dsimp only [r2D]
          rw [← Real.sqrt_sq_eq_abs q₀.1]
          exact Real.sqrt_lt_sqrt (sq_nonneg q₀.1) (by linarith [sq_pos_of_ne_zero hq₀2])
        have hp_pos : 0 < r2D q₀ + q₀.1 := by linarith [(abs_lt.mp habs_lt).1]
        have hθ₁_cd : ContDiffAt ℝ (⊤ : ℕ∞) θ₁_fn q₀ :=
          contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp q₀
            (contDiff_snd.contDiffAt.div (hr_cd.add contDiff_fst.contDiffAt) (ne_of_gt hp_pos)))
        have hgθ₁_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => g (θ₁_fn q)) q₀ :=
          hg_sm.contDiffAt.comp q₀ hθ₁_cd
        have hev : liftG =ᶠ[nhds q₀] (fun q => g (θ₁_fn q)) :=
          Filter.eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hq₀2)
            (fun q hq => hOverlap q hq)
        exact hgθ₁_cd.congr_of_eventuallyEq hev
    have hUnit : ∀ θ : ℝ, liftG (Real.cos θ, Real.sin θ) = g θ := by
      intro θ
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
      let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ₀_lo : -Real.pi ≤ θ₀ := by
        have hmul := (le_div_iff₀ hp).mp (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))
        linarith
      have hθ₀_hi : θ₀ < Real.pi := by
        have hmul := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
        linarith
      have hg_per' : Function.Periodic g (2 * Real.pi) := hg_per
      rw [← Real.cos_periodic.sub_int_mul_eq k, ← Real.sin_periodic.sub_int_mul_eq k,
        ← hg_per'.sub_int_mul_eq k]
      change liftG (Real.cos θ₀, Real.sin θ₀) = g θ₀
      have hr1 : r2D (Real.cos θ₀, Real.sin θ₀) = 1 := by
        dsimp only [r2D]; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
      rcases eq_or_lt_of_le hθ₀_lo with h_eq_neg_pi | h_gt_neg_pi
      · rw [← h_eq_neg_pi, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
        dsimp only [liftG, θ₂_fn, r2D]
        simp only [show ¬ (0 : ℝ) ≤ -1 by norm_num, ↓reduceIte]
        norm_num
        have hper_pi := hg_per (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_pi
        exact hper_pi
      · let α : ℝ := θ₀ / 2
        have hα_mem : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
        have hcosα_ne : Real.cos α ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo hα_mem)
        have hθ₀_two : θ₀ = 2 * α := by dsimp [α]; ring
        have hθ₁_val : θ₁_fn (Real.cos θ₀, Real.sin θ₀) = θ₀ := by
          dsimp only [θ₁_fn]; rw [hr1]
          have hquot : Real.sin θ₀ / (1 + Real.cos θ₀) = Real.tan α := by
            rw [hθ₀_two, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
            field_simp [hcosα_ne]; ring
          rw [hquot, Real.arctan_tan hα_mem.1 hα_mem.2]; dsimp [α]; ring
        by_cases hcos_nn : 0 ≤ Real.cos θ₀
        · dsimp only [liftG]; simp only [hcos_nn, ↓reduceIte, hθ₁_val]
        · have hsin_ne : Real.sin θ₀ ≠ 0 := by
            intro hsin0
            rw [hθ₀_two, Real.sin_two_mul] at hsin0
            have hsinα0 : Real.sin α = 0 := by
              rcases mul_eq_zero.mp hsin0 with h2s | hc
              · linarith
              · exact absurd hc hcosα_ne
            have hcosα_sq : Real.cos α ^ 2 = 1 := by
              have hcs := Real.cos_sq_add_sin_sq α; rw [hsinα0] at hcs; linarith
            have hcosθ₀ : Real.cos θ₀ = 1 := by
              rw [hθ₀_two, Real.cos_two_mul, hcosα_sq]; norm_num
            exact hcos_nn (by linarith)
          rw [hOverlap (Real.cos θ₀, Real.sin θ₀) hsin_ne, hθ₁_val]
    exact ⟨liftG, hRange, hSmoothAway, hUnit⟩
  have hBoxLkZero : ∀ (U : Set (ℝ × (ℝ × ℝ)))
      (p_c : ℝ × (ℝ × ℝ)) (p_B : ℝ → ℝ × (ℝ × ℝ)) (γ_out : ℝ → R3),
      Convex ℝ U → p_c ∈ U →
      ContDiff ℝ (⊤ : ℕ∞) p_B →
      (∀ θ : ℝ, p_B (θ + 2 * Real.pi) = p_B θ) →
      (∀ θ : ℝ, p_B θ ∈ U) →
      ContDiff ℝ (⊤ : ℕ∞) γ_out →
      (∀ θ : ℝ, γ_out (θ + 2 * Real.pi) = γ_out θ) →
      Disjoint (β_box '' U) (Set.range γ_out) →
      gaussLinking (fun θ => β_box (p_B θ)) γ_out = 0 := by
    intro U p_c p_B γ_out hU_conv hp_c hpB_sm hpB_per hpB_mem hγ_sm hγ_per hDisj
    obtain ⟨liftPB, hPB_rng, hPB_cd, hPB_unit⟩ := hCircleLiftProps p_B hpB_sm hpB_per
    obtain ⟨liftGam, hGam_rng, hGam_cd, hGam_unit⟩ := hCircleLiftProps γ_out hγ_sm hγ_per
    let μ : ℝ × ℝ → ℝ := fun q => Real.smoothTransition (4 * (q.1 ^ 2 + q.2 ^ 2) - 1)
    have hμ_sm : ContDiff ℝ (⊤ : ℕ∞) μ :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).sub contDiff_const)
    let B_zero : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 1 / 4}
    have hB_open : IsOpen B_zero :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hμ_zero : ∀ q ∈ B_zero, μ q = 0 := fun q (hq : q.1 ^ 2 + q.2 ^ 2 < 1 / 4) =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
    let P_disk : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q => (1 - μ q) • p_c + μ q • liftPB q
    let Q_disk : ℝ × ℝ → R3 := fun q => μ q • liftGam q
    have hP_sm : ContDiff ℝ (⊤ : ℕ∞) P_disk := by
      rw [contDiff_iff_contDiffAt]
      intro q₀
      by_cases hq₀ : q₀ = (0, 0)
      · have hmem : q₀ ∈ B_zero := by rw [hq₀]; show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 / 4; norm_num
        have hev : P_disk =ᶠ[nhds q₀] (fun _ => p_c) :=
          Filter.eventually_of_mem (hB_open.mem_nhds hmem) (fun q hq => by
            dsimp only [P_disk]; rw [hμ_zero q hq, sub_zero, one_smul, zero_smul, add_zero])
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact (((contDiff_const.sub hμ_sm).contDiffAt).smul contDiffAt_const).add
          ((hμ_sm.contDiffAt).smul (hPB_cd q₀ hq₀))
    have hQ_sm : ContDiff ℝ (⊤ : ℕ∞) Q_disk := by
      rw [contDiff_iff_contDiffAt]
      intro q₀
      by_cases hq₀ : q₀ = (0, 0)
      · have hmem : q₀ ∈ B_zero := by rw [hq₀]; show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 / 4; norm_num
        have hev : Q_disk =ᶠ[nhds q₀] (fun _ => (0 : R3)) :=
          Filter.eventually_of_mem (hB_open.mem_nhds hmem) (fun q hq => by
            dsimp only [Q_disk]; rw [hμ_zero q hq, zero_smul])
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact (hμ_sm.contDiffAt).smul (hGam_cd q₀ hq₀)
    let E₁ : ℝ × ℝ → R3 × ℝ := fun q => (β_box (P_disk q), 0)
    let E₂ : ℝ × ℝ → R3 × ℝ := fun q => (Q_disk q, 1 - μ q)
    apply hZeroDisk (fun θ => β_box (p_B θ)) γ_out (hβ_smooth.comp hpB_sm)
      (fun θ => congrArg β_box (hpB_per θ)) hγ_sm hγ_per
    refine ⟨E₁, E₂, (hβ_smooth.comp hP_sm).prodMk contDiff_const,
      hQ_sm.prodMk (contDiff_const.sub hμ_sm), ?_, ?_, ?_, ?_, ?_⟩
    · intro p _ q _ hEq
      have hμ1 : μ q = 1 := by
        have h2 := congrArg Prod.snd hEq; dsimp only [E₁, E₂] at h2; linarith
      have hP_in_U : P_disk p ∈ U := by
        rcases hPB_rng p with ⟨θ, hθ⟩
        dsimp only [P_disk]; rw [← hθ]
        exact hU_conv hp_c (hpB_mem θ)
          (sub_nonneg.mpr (Real.smoothTransition.le_one _))
          (Real.smoothTransition.nonneg _) (sub_add_cancel 1 _)
      have h1 := congrArg Prod.fst hEq
      dsimp only [E₁, E₂, Q_disk] at h1
      rw [hμ1, one_smul] at h1
      exact Set.disjoint_left.mp hDisj ⟨P_disk p, hP_in_U, rfl⟩ (by rw [h1]; exact hGam_rng q)
    · intro _ _; exact le_rfl
    · intro q _; exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    · intro θ
      have hμ_cs : μ (Real.cos θ, Real.sin θ) = 1 := by
        dsimp only [μ]; rw [Real.cos_sq_add_sin_sq]
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      dsimp only [E₁, P_disk]
      rw [hμ_cs, sub_self, zero_smul, one_smul, zero_add, hPB_unit θ]
    · intro θ
      have hμ_cs : μ (Real.cos θ, Real.sin θ) = 1 := by
        dsimp only [μ]; rw [Real.cos_sq_add_sin_sq]
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      dsimp only [E₂, Q_disk]
      rw [hμ_cs, one_smul, sub_self, hGam_unit θ]
  
  
  
  have hγ₁_icc : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
      (γ₁ θ).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (γ₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with hlo | hlo
    · rw [← hlo, hγ₁_start]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    · rcases lt_or_eq_of_le hθ.2 with hhi | hhi
      · obtain ⟨h1, h2⟩ := hγ₁_int θ ⟨hlo, hhi⟩
        exact ⟨⟨le_of_lt h1.1, by linarith [h1.2]⟩, h2⟩
      · rw [hhi, hγ₁_end]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hγ₂_icc : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
      (γ₂ θ).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (γ₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with hlo | hlo
    · rw [← hlo, hγ₂_start]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    · rcases lt_or_eq_of_le hθ.2 with hhi | hhi
      · obtain ⟨h1, h2⟩ := hγ₂_int θ ⟨hlo, hhi⟩
        exact ⟨⟨by linarith [h1.1], le_of_lt h1.2⟩, h2⟩
      · rw [hhi, hγ₂_end]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  let padStep : ℝ → ℝ := fun x => symmStep (2 * x - 1 / 2)
  have hPad_sm : ContDiff ℝ (⊤ : ℕ∞) padStep :=
    hSymm_sm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hPad_nonneg : ∀ x : ℝ, 0 ≤ padStep x := fun x => by
    dsimp only [padStep, symmStep]
    linarith [Real.smoothTransition.nonneg (2 * x - 1 / 2),
      Real.smoothTransition.le_one (1 - (2 * x - 1 / 2))]
  have hPad_le_one : ∀ x : ℝ, padStep x ≤ 1 := fun x => by
    dsimp only [padStep, symmStep]
    linarith [Real.smoothTransition.le_one (2 * x - 1 / 2),
      Real.smoothTransition.nonneg (1 - (2 * x - 1 / 2))]
  have hPad_zero : ∀ x : ℝ, x ≤ 1 / 4 → padStep x = 0 := by
    intro x hx; dsimp only [padStep, symmStep]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]; norm_num
  have hPad_one : ∀ x : ℝ, 3 / 4 ≤ x → padStep x = 1 := by
    intro x hx; dsimp only [padStep, symmStep]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  let q_ang : ℝ := Real.pi / 2
  have hq_pos : 0 < q_ang := by dsimp [q_ang]; linarith [Real.pi_pos]
  have hq_ne : q_ang ≠ 0 := ne_of_gt hq_pos
  let br₀ : ℝ → ℝ × ℝ := fun s => (1 - 2 * padStep (s / q_ang), -3 / 4)
  let br₁ : ℝ → ℝ × ℝ := fun s => γ₁ (q_ang + q_ang * padStep ((s - q_ang) / q_ang))
  let br₂ : ℝ → ℝ × ℝ := fun s => (-1 + 2 * padStep ((s - 2 * q_ang) / q_ang), 3 / 4)
  let br₃ : ℝ → ℝ × ℝ := fun s => γ₂ (3 * q_ang + q_ang * padStep ((s - 3 * q_ang) / q_ang))
  have hbr₀_sm : ContDiff ℝ (⊤ : ℕ∞) br₀ :=
    (contDiff_const.sub (contDiff_const.mul (hPad_sm.comp (contDiff_id.div_const q_ang)))).prodMk
      contDiff_const
  have hbr₁_sm : ContDiff ℝ (⊤ : ℕ∞) br₁ :=
    hγ₁_smooth.comp (contDiff_const.add (contDiff_const.mul
      (hPad_sm.comp ((contDiff_id.sub contDiff_const).div_const q_ang))))
  have hbr₂_sm : ContDiff ℝ (⊤ : ℕ∞) br₂ :=
    (contDiff_const.add (contDiff_const.mul
      (hPad_sm.comp ((contDiff_id.sub contDiff_const).div_const q_ang)))).prodMk contDiff_const
  have hbr₃_sm : ContDiff ℝ (⊤ : ℕ∞) br₃ :=
    hγ₂_smooth.comp (contDiff_const.add (contDiff_const.mul
      (hPad_sm.comp ((contDiff_id.sub contDiff_const).div_const q_ang))))
  have hc_band_exists : ∃ c_band : ℝ → ℝ × ℝ,
      ContDiff ℝ (⊤ : ℕ∞) c_band ∧
      (∀ θ : ℝ, c_band (θ + 2 * Real.pi) = c_band θ) ∧
      (∀ θ : ℝ, (c_band θ).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (c_band θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      (∀ θ ∈ Set.Icc 0 q_ang, c_band θ = br₀ θ) ∧
      (∀ θ ∈ Set.Icc q_ang (2 * q_ang), c_band θ = br₁ θ) ∧
      (∀ θ ∈ Set.Icc (2 * q_ang) (3 * q_ang), c_band θ = br₂ θ) ∧
      (∀ θ ∈ Set.Icc (3 * q_ang) (2 * Real.pi), c_band θ = br₃ θ) := by
    let c_fund : ℝ → ℝ × ℝ := fun s =>
      if s < q_ang then br₀ s
      else if s < 2 * q_ang then br₁ s
      else if s < 3 * q_ang then br₂ s
      else br₃ s
    let c_band : ℝ → ℝ × ℝ := fun θ =>
      c_fund (θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi))
    have hc_per : ∀ θ : ℝ, c_band (θ + 2 * Real.pi) = c_band θ := by
      intro θ
      dsimp only [c_band]
      have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        rw [add_div, div_self Real.two_pi_pos.ne']
      rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
      congr 1; ring
    have hc_ico : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), c_band θ = c_fund θ := by
      intro θ hθ
      dsimp only [c_band]
      have hfl : Int.floor (θ / (2 * Real.pi)) = 0 := by
        rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
        exact ⟨div_nonneg hθ.1 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr hθ.2⟩
      rw [hfl, Int.cast_zero, zero_mul, sub_zero]
    have hq_def : q_ang = Real.pi / 2 := rfl
    have hc_q0 : ∀ θ ∈ Set.Icc 0 q_ang, c_band θ = br₀ θ := by
      intro θ hθ
      rw [hc_ico θ ⟨hθ.1, by linarith [hθ.2, hq_def, Real.pi_pos]⟩]
      dsimp only [c_fund]
      rcases lt_or_eq_of_le hθ.2 with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · simp only [lt_irrefl, ↓reduceIte, show q_ang < 2 * q_ang by linarith [hq_pos]]
        dsimp only [br₁, br₀]
        rw [sub_self, zero_div, hPad_zero 0 (by norm_num), mul_zero, add_zero,
          div_self hq_ne, hPad_one 1 (by norm_num)]
        rw [hq_def, hγ₁_start]
        norm_num
    have hc_q1 : ∀ θ ∈ Set.Icc q_ang (2 * q_ang), c_band θ = br₁ θ := by
      intro θ hθ
      rw [hc_ico θ ⟨by linarith [hθ.1, hq_pos], by linarith [hθ.2, hq_def, Real.pi_pos]⟩]
      dsimp only [c_fund]
      simp only [not_lt.mpr hθ.1, ↓reduceIte]
      rcases lt_or_eq_of_le hθ.2 with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · simp only [lt_irrefl, ↓reduceIte, show 2 * q_ang < 3 * q_ang by linarith [hq_pos]]
        dsimp only [br₂, br₁]
        rw [sub_self, zero_div, hPad_zero 0 (by norm_num),
          show (2 * q_ang - q_ang) / q_ang = 1 by field_simp [hq_ne]; ring,
          hPad_one 1 (by norm_num)]
        rw [show q_ang + q_ang * 1 = Real.pi by rw [hq_def]; ring, hγ₁_end]
        norm_num
    have hc_q2 : ∀ θ ∈ Set.Icc (2 * q_ang) (3 * q_ang), c_band θ = br₂ θ := by
      intro θ hθ
      rw [hc_ico θ ⟨by linarith [hθ.1, hq_pos], by linarith [hθ.2, hq_def, Real.pi_pos]⟩]
      dsimp only [c_fund]
      simp only [show ¬ θ < q_ang by linarith [hθ.1, hq_pos], not_lt.mpr hθ.1, ↓reduceIte]
      rcases lt_or_eq_of_le hθ.2 with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · simp only [lt_irrefl, ↓reduceIte]
        dsimp only [br₃, br₂]
        rw [sub_self, zero_div, hPad_zero 0 (by norm_num), mul_zero, add_zero,
          show (3 * q_ang - 2 * q_ang) / q_ang = 1 by field_simp [hq_ne]; ring,
          hPad_one 1 (by norm_num)]
        rw [show 3 * q_ang = 3 * Real.pi / 2 by rw [hq_def]; ring, hγ₂_start]
        norm_num
    have hc_q3 : ∀ θ ∈ Set.Icc (3 * q_ang) (2 * Real.pi), c_band θ = br₃ θ := by
      intro θ hθ
      rcases lt_or_eq_of_le hθ.2 with hlt | rfl
      · rw [hc_ico θ ⟨by linarith [hθ.1, hq_pos], hlt⟩]
        dsimp only [c_fund]
        simp only [show ¬ θ < q_ang by linarith [hθ.1, hq_pos],
          show ¬ θ < 2 * q_ang by linarith [hθ.1, hq_pos], not_lt.mpr hθ.1, ↓reduceIte]
      · have h2pi : c_band (2 * Real.pi) = c_band 0 := by
          simpa using hc_per 0
        rw [h2pi, hc_q0 0 ⟨le_rfl, hq_pos.le⟩]
        dsimp only [br₀, br₃]
        rw [zero_div, hPad_zero 0 (by norm_num),
          show (2 * Real.pi - 3 * q_ang) / q_ang = 1 by rw [hq_def]; field_simp [Real.pi_ne_zero]; ring,
          hPad_one 1 (by norm_num)]
        rw [show 3 * q_ang + q_ang * 1 = 2 * Real.pi by rw [hq_def]; ring, hγ₂_end]
        norm_num
    have hc_bds : ∀ θ : ℝ,
        (c_band θ).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (c_band θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro θ
      have hf_bds : ∀ s : ℝ,
          (c_fund s).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (c_fund s).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
        intro s
        dsimp only [c_fund]
        split_ifs
        · dsimp only [br₀]
          exact ⟨⟨by linarith [hPad_le_one (s / q_ang)], by linarith [hPad_nonneg (s / q_ang)]⟩,
            ⟨by norm_num, by norm_num⟩⟩
        · have hm0 := mul_nonneg hq_pos.le (hPad_nonneg ((s - q_ang) / q_ang))
          have hm1 := mul_le_of_le_one_right hq_pos.le (hPad_le_one ((s - q_ang) / q_ang))
          exact hγ₁_icc _ ⟨by linarith [hq_def], by linarith [hq_def]⟩
        · dsimp only [br₂]
          exact ⟨⟨by linarith [hPad_nonneg ((s - 2 * q_ang) / q_ang)],
            by linarith [hPad_le_one ((s - 2 * q_ang) / q_ang)]⟩, ⟨by norm_num, by norm_num⟩⟩
        · have hm0 := mul_nonneg hq_pos.le (hPad_nonneg ((s - 3 * q_ang) / q_ang))
          have hm1 := mul_le_of_le_one_right hq_pos.le (hPad_le_one ((s - 3 * q_ang) / q_ang))
          exact hγ₂_icc _ ⟨by linarith [hq_def], by linarith [hq_def]⟩
      exact hf_bds _
    have hc_at_ico : ∀ θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ (⊤ : ℕ∞) c_band θ₀ := by
      intro θ₀ hθ₀
      rcases eq_or_lt_of_le hθ₀.1 with rfl | hgt0
      · have hev : c_band =ᶠ[nhds (0 : ℝ)] (fun _ => ((1 : ℝ), (-3 / 4 : ℝ))) := by
          refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [Real.pi_pos] : -(Real.pi / 8) < 0)
            (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 8)) (fun x hx => ?_)
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [hc_q0 x ⟨hx0, by dsimp [q_ang]; linarith [hx.2, Real.pi_pos]⟩]
            dsimp only [br₀]
            have hle : x / q_ang ≤ 1 / 4 := by
              rw [div_le_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.2]
            rw [hPad_zero _ hle]; norm_num
          · rw [← hc_per x, hc_q3 (x + 2 * Real.pi)
              ⟨by dsimp [q_ang]; linarith [hx.1, Real.pi_pos], by linarith [hx0]⟩]
            dsimp only [br₃]
            have hge : 3 / 4 ≤ (x + 2 * Real.pi - 3 * q_ang) / q_ang := by
              rw [le_div_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.1]
            rw [hPad_one _ hge, show 3 * q_ang + q_ang * 1 = 2 * Real.pi by dsimp [q_ang]; ring,
              hγ₂_end]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · rcases lt_trichotomy θ₀ q_ang with hlt1 | rfl | hgt1
        · have hev : c_band =ᶠ[nhds θ₀] br₀ :=
            Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1)
              (fun x hx => hc_q0 x ⟨hx.1.le, hx.2.le⟩)
          exact hbr₀_sm.contDiffAt.congr_of_eventuallyEq hev
        · have hev : c_band =ᶠ[nhds q_ang] (fun _ => ((-1 : ℝ), (-3 / 4 : ℝ))) := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds
              (by dsimp [q_ang]; linarith [Real.pi_pos] : 3 * Real.pi / 8 < q_ang)
              (by dsimp [q_ang]; linarith [Real.pi_pos] : q_ang < 5 * Real.pi / 8)) (fun x hx => ?_)
            rcases le_or_gt x q_ang with hxq | hxq
            · rw [hc_q0 x ⟨by linarith [hx.1, Real.pi_pos], hxq⟩]
              dsimp only [br₀]
              have hge : 3 / 4 ≤ x / q_ang := by
                rw [le_div_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.1]
              rw [hPad_one _ hge]; norm_num
            · rw [hc_q1 x ⟨hxq.le, by dsimp [q_ang]; linarith [hx.2, Real.pi_pos]⟩]
              dsimp only [br₁]
              have hle : (x - q_ang) / q_ang ≤ 1 / 4 := by
                rw [div_le_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.2]
              rw [hPad_zero _ hle, mul_zero, add_zero, show q_ang = Real.pi / 2 from rfl, hγ₁_start]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · rcases lt_trichotomy θ₀ (2 * q_ang) with hlt2 | rfl | hgt2
          · have hev : c_band =ᶠ[nhds θ₀] br₁ :=
              Filter.eventually_of_mem (Ioo_mem_nhds hgt1 hlt2)
                (fun x hx => hc_q1 x ⟨hx.1.le, hx.2.le⟩)
            exact hbr₁_sm.contDiffAt.congr_of_eventuallyEq hev
          · have hev : c_band =ᶠ[nhds (2 * q_ang)] (fun _ => ((-1 : ℝ), (3 / 4 : ℝ))) := by
              refine Filter.eventually_of_mem (Ioo_mem_nhds
                (by dsimp [q_ang]; linarith [Real.pi_pos] : 7 * Real.pi / 8 < 2 * q_ang)
                (by dsimp [q_ang]; linarith [Real.pi_pos] : 2 * q_ang < 9 * Real.pi / 8)) (fun x hx => ?_)
              rcases le_or_gt x (2 * q_ang) with hxq | hxq
              · rw [hc_q1 x ⟨by dsimp [q_ang]; linarith [hx.1, Real.pi_pos], hxq⟩]
                dsimp only [br₁]
                have hge : 3 / 4 ≤ (x - q_ang) / q_ang := by
                  rw [le_div_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.1]
                rw [hPad_one _ hge, show q_ang + q_ang * 1 = Real.pi by dsimp [q_ang]; ring, hγ₁_end]
              · rw [hc_q2 x ⟨hxq.le, by dsimp [q_ang]; linarith [hx.2, Real.pi_pos]⟩]
                dsimp only [br₂]
                have hle : (x - 2 * q_ang) / q_ang ≤ 1 / 4 := by
                  rw [div_le_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.2]
                rw [hPad_zero _ hle]; norm_num
            exact contDiffAt_const.congr_of_eventuallyEq hev
          · rcases lt_trichotomy θ₀ (3 * q_ang) with hlt3 | rfl | hgt3
            · have hev : c_band =ᶠ[nhds θ₀] br₂ :=
                Filter.eventually_of_mem (Ioo_mem_nhds hgt2 hlt3)
                  (fun x hx => hc_q2 x ⟨hx.1.le, hx.2.le⟩)
              exact hbr₂_sm.contDiffAt.congr_of_eventuallyEq hev
            · have hev : c_band =ᶠ[nhds (3 * q_ang)] (fun _ => ((1 : ℝ), (3 / 4 : ℝ))) := by
                refine Filter.eventually_of_mem (Ioo_mem_nhds
                  (by dsimp [q_ang]; linarith [Real.pi_pos] : 11 * Real.pi / 8 < 3 * q_ang)
                  (by dsimp [q_ang]; linarith [Real.pi_pos] : 3 * q_ang < 13 * Real.pi / 8)) (fun x hx => ?_)
                rcases le_or_gt x (3 * q_ang) with hxq | hxq
                · rw [hc_q2 x ⟨by dsimp [q_ang]; linarith [hx.1, Real.pi_pos], hxq⟩]
                  dsimp only [br₂]
                  have hge : 3 / 4 ≤ (x - 2 * q_ang) / q_ang := by
                    rw [le_div_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.1]
                  rw [hPad_one _ hge]; norm_num
                · rw [hc_q3 x ⟨hxq.le, by linarith [hx.2, Real.pi_pos]⟩]
                  dsimp only [br₃]
                  have hle : (x - 3 * q_ang) / q_ang ≤ 1 / 4 := by
                    rw [div_le_iff₀ hq_pos]; dsimp [q_ang]; linarith [hx.2]
                  rw [hPad_zero _ hle, mul_zero, add_zero,
                    show 3 * q_ang = 3 * Real.pi / 2 by dsimp [q_ang]; ring, hγ₂_start]
              exact contDiffAt_const.congr_of_eventuallyEq hev
            · have hev : c_band =ᶠ[nhds θ₀] br₃ :=
                Filter.eventually_of_mem (Ioo_mem_nhds hgt3 hθ₀.2)
                  (fun x hx => hc_q3 x ⟨hx.1.le, hx.2.le⟩)
              exact hbr₃_sm.contDiffAt.congr_of_eventuallyEq hev
    have hc_sm : ContDiff ℝ (⊤ : ℕ∞) c_band := by
      rw [contDiff_iff_contDiffAt]
      intro θ
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      have hc_per' : Function.Periodic c_band (2 * Real.pi) := hc_per
      have hfn : c_band = fun x => c_band (x - (k : ℝ) * (2 * Real.pi)) :=
        funext fun x => (hc_per'.sub_int_mul_eq k).symm
      rw [hfn]
      exact (hc_at_ico _ (hMod2Pi θ)).comp θ (contDiff_id.sub contDiff_const).contDiffAt
    exact ⟨c_band, hc_sm, hc_per, hc_bds, hc_q0, hc_q1, hc_q2, hc_q3⟩
  obtain ⟨c_band, hc_sm, hc_per, hc_bds, hc_q0, hc_q1, hc_q2, hc_q3⟩ := hc_band_exists
  
  let bsOuter : (ℝ → R3) → (ℝ → R3) → ℝ → ℝ := fun α η s =>
    intervalIntegral
      (fun t => det3Vec (deriv α s) (deriv η t) (α s - η t) / ‖α s - η t‖ ^ 3)
      0 (2 * Real.pi) MeasureTheory.volume
  have hClampCont : ∀ (γ η : ℝ → R3) (A B : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ → ContDiff ℝ (⊤ : ℕ∞) η → A ≤ B →
      (∀ s ∈ Set.Icc A B, ∀ t : ℝ, γ s ≠ η t) →
      ∃ g_cl : ℝ → ℝ, Continuous g_cl ∧ ∀ s ∈ Set.Icc A B, g_cl s = bsOuter γ η s := by
    intro γ η A B hγ hη hAB hne
    let cl : ℝ → ℝ := fun s => max A (min B s)
    have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hcl_mem : ∀ s : ℝ, cl s ∈ Set.Icc A B :=
      fun s => ⟨le_max_left A _, max_le hAB (min_le_left B s)⟩
    have hcl_id : ∀ s ∈ Set.Icc A B, cl s = s := fun s hs => by
      dsimp only [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
    let f_param : ℝ → ℝ → ℝ := fun s t =>
      det3Vec (deriv γ (cl s)) (deriv η t) (γ (cl s) - η t) / ‖γ (cl s) - η t‖ ^ 3
    have hf_unc : Continuous (Function.uncurry f_param) :=
      hContBsK (fun p : ℝ × ℝ => γ (cl p.1)) (fun p : ℝ × ℝ => deriv γ (cl p.1))
        (fun p : ℝ × ℝ => η p.2) (fun p : ℝ × ℝ => deriv η p.2)
        (hγ.continuous.comp (hcl_cont.comp continuous_fst))
        ((hγ.continuous_deriv (by decide)).comp (hcl_cont.comp continuous_fst))
        (hη.continuous.comp continuous_snd)
        ((hη.continuous_deriv (by decide)).comp continuous_snd)
        (fun p : ℝ × ℝ => hne (cl p.1) (hcl_mem p.1) p.2)
    refine ⟨fun s => intervalIntegral (f_param s) 0 (2 * Real.pi) MeasureTheory.volume,
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_unc 0 (2 * Real.pi),
      fun s hs => ?_⟩
    dsimp only [bsOuter, f_param]
    simp only [hcl_id s hs]
  have bsOuter_intble : ∀ (γ η : ℝ → R3) (a b : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ → ContDiff ℝ (⊤ : ℕ∞) η → a ≤ b →
      (∀ s ∈ Set.Icc a b, ∀ t : ℝ, γ s ≠ η t) →
      IntervalIntegrable (bsOuter γ η) MeasureTheory.volume a b := by
    intro γ η a b hγ hη hab hne
    obtain ⟨g_cl, hg_cont, hg_eq⟩ := hClampCont γ η a b hγ hη hab hne
    refine (hg_cont.intervalIntegrable a b).congr ?_
    intro s hs
    rw [Set.uIoc_of_le hab] at hs
    exact hg_eq s (Set.Ioc_subset_Icc_self hs)
  have bsOuter_reparam : ∀ (α γ η : ℝ → R3) (φ : ℝ → ℝ) (a b A B : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) γ → ContDiff ℝ (⊤ : ℕ∞) η →
      ContDiff ℝ (⊤ : ℕ∞) φ → a < b → A ≤ B →
      (∀ θ ∈ Set.Icc a b, φ θ ∈ Set.Icc A B ∧ α θ = γ (φ θ)) →
      (∀ s ∈ Set.Icc A B, ∀ t : ℝ, γ s ≠ η t) →
      intervalIntegral (bsOuter α η) a b MeasureTheory.volume =
        intervalIntegral (bsOuter γ η) (φ a) (φ b) MeasureTheory.volume := by
    intro α γ η φ a b A B hα hγ hη hφ hab hAB hφ_eq hne
    obtain ⟨g_cl, hg_cont, hg_eq⟩ := hClampCont γ η A B hγ hη hAB hne
    have hderiv_ioo : Set.EqOn (deriv α) (deriv (γ ∘ φ)) (Set.Ioo a b) := by
      intro θ hθ
      have hev : α =ᶠ[nhds θ] (γ ∘ φ) :=
        Filter.eventually_of_mem (Icc_mem_nhds hθ.1 hθ.2) (fun x hx => (hφ_eq x hx).2)
      exact hev.deriv_eq
    have hderiv_icc : Set.EqOn (deriv α) (deriv (γ ∘ φ)) (Set.Icc a b) := by
      rw [← closure_Ioo (ne_of_lt hab)]
      exact hderiv_ioo.closure (hα.continuous_deriv (by decide))
        ((hγ.comp hφ).continuous_deriv (by decide))
    have hchain : ∀ θ : ℝ, deriv (γ ∘ φ) θ = deriv φ θ • deriv γ (φ θ) := fun θ =>
      (((hγ.differentiable (by decide)).differentiableAt.hasDerivAt).scomp θ
        ((hφ.differentiable (by decide)).differentiableAt.hasDerivAt)).deriv
    have hcongr1 : Set.EqOn (bsOuter α η) (fun θ => (g_cl ∘ φ) θ * deriv φ θ) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      intro θ hθ
      obtain ⟨hφ_mem, hα_val⟩ := hφ_eq θ hθ
      have hd_val : deriv α θ = deriv φ θ • deriv γ (φ θ) := by
        rw [hderiv_icc hθ, hchain θ]
      have hinner : bsOuter α η θ = deriv φ θ * bsOuter γ η (φ θ) := by
        dsimp only [bsOuter]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        rw [hα_val, hd_val, hDet_smul1, mul_div_assoc]
      change bsOuter α η θ = g_cl (φ θ) * deriv φ θ
      rw [hinner, hg_eq (φ θ) hφ_mem, mul_comm]
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := a) (b := b) (f := φ) (f' := deriv φ) (g := g_cl)
      (fun x _ => (hφ.differentiable (by decide)).differentiableAt.hasDerivAt)
      ((hφ.continuous_deriv (by decide)).continuousOn) hg_cont
    have hφa : φ a ∈ Set.Icc A B := (hφ_eq a ⟨le_rfl, hab.le⟩).1
    have hφb : φ b ∈ Set.Icc A B := (hφ_eq b ⟨hab.le, le_rfl⟩).1
    have hcongr2 : Set.EqOn g_cl (bsOuter γ η) (Set.uIcc (φ a) (φ b)) := fun s hs =>
      hg_eq s ⟨le_trans (le_min hφa.1 hφb.1) hs.1, le_trans hs.2 (max_le hφa.2 hφb.2)⟩
    rw [intervalIntegral.integral_congr hcongr1, hcomp, intervalIntegral.integral_congr hcongr2]
  have hσ₁_mono : MonotoneOn σ₁ (Set.Icc 0 (Real.pi / 2)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hσ₁_smooth.continuous.continuousOn
      (fun x hx => by rw [interior_Icc] at hx; exact hσ₁_deriv x ⟨hx.1.le, hx.2.le⟩)).monotoneOn
  have hσ₂_mono : MonotoneOn σ₂ (Set.Icc Real.pi (3 * Real.pi / 2)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc Real.pi (3 * Real.pi / 2)) hσ₂_smooth.continuous.continuousOn
      (fun x hx => by rw [interior_Icc] at hx; exact hσ₂_deriv x ⟨hx.1.le, hx.2.le⟩)).monotoneOn
  have hσ₁_bds : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), σ₁ θ ∈ Set.Icc δ₁ (2 * Real.pi - δ₁) := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · rw [← hσ₁_0]; exact hσ₁_mono ⟨le_rfl, hq_pos.le⟩ hθ hθ.1
    · rw [← hσ₁_end]; exact hσ₁_mono hθ ⟨hq_pos.le, le_rfl⟩ hθ.2
  have hσ₂_bds : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
      σ₂ θ ∈ Set.Icc δ₂ (2 * Real.pi - δ₂) := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · rw [← hσ₂_pi]; exact hσ₂_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ hθ hθ.1
    · rw [← hσ₂_end]; exact hσ₂_mono hθ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
  
  have hCycleSplit : ∀ (t_off : ℝ), t_off ∈ Set.Ioo (-1 : ℝ) 1 →
      ∀ (η : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ s t : ℝ, τ₁ (s, (0, (1 / 2) * t_off)) ≠ η t) →
      (∀ s t : ℝ, τ₂ (ε * s, (1 / 4, (1 / 16) * ε * t_off)) ≠ η t) →
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4), ∀ t : ℝ,
        β_box (u, (v, (1 / 16) * t_off)) ≠ η t) →
      gaussLinking (fun θ => τ_sum (θ, (0, t_off))) η =
        gaussLinking (fun s => τ₁ (s, (0, (1 / 2) * t_off))) η +
        gaussLinking (fun s => τ₂ (ε * s, (1 / 4, (1 / 16) * ε * t_off))) η +
        gaussLinking (fun θ => β_box ((c_band θ).1, ((c_band θ).2, (1 / 16) * t_off))) η := by
    intro t_off ht_off η hη_sm hne₁ hne₂ hne_box
    have hw_toff : ((0 : ℝ), t_off) ∈ openDisk2 1 := by
      show (0 : ℝ) ^ 2 + t_off ^ 2 < 1 ^ 2; nlinarith [ht_off.1, ht_off.2]
    have hw_half : ((0 : ℝ), (1 / 2) * t_off) ∈ openDisk2 1 := by
      show (0 : ℝ) ^ 2 + ((1 / 2) * t_off) ^ 2 < 1 ^ 2; nlinarith [ht_off.1, ht_off.2]
    obtain ⟨hBr1, hBr2, hBr3, hBr4⟩ := hBranches (0, t_off) hw_toff
    let α_sum : ℝ → R3 := fun θ => τ_sum (θ, (0, t_off))
    let α₁ : ℝ → R3 := fun s => τ₁ (s, (0, (1 / 2) * t_off))
    let α₂ : ℝ → R3 := fun s => τ₂ (ε * s, (1 / 4, (1 / 16) * ε * t_off))
    let g₁ : ℝ → R3 := fun s => β_box ((γ₁ s).1, ((γ₁ s).2, (1 / 16) * t_off))
    let g₂ : ℝ → R3 := fun s => β_box ((γ₂ s).1, ((γ₂ s).2, (1 / 16) * t_off))
    let α_band : ℝ → R3 := fun θ => β_box ((c_band θ).1, ((c_band θ).2, (1 / 16) * t_off))
    have hα_sum_sm : ContDiff ℝ (⊤ : ℕ∞) α_sum :=
      hτ_sum_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hα₁_sm : ContDiff ℝ (⊤ : ℕ∞) α₁ :=
      hτ₁_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hα₂_sm : ContDiff ℝ (⊤ : ℕ∞) α₂ :=
      hτ₂_smooth.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)
    have hg₁_sm : ContDiff ℝ (⊤ : ℕ∞) g₁ :=
      hβ_smooth.comp ((contDiff_fst.comp hγ₁_smooth).prodMk
        ((contDiff_snd.comp hγ₁_smooth).prodMk contDiff_const))
    have hg₂_sm : ContDiff ℝ (⊤ : ℕ∞) g₂ :=
      hβ_smooth.comp ((contDiff_fst.comp hγ₂_smooth).prodMk
        ((contDiff_snd.comp hγ₂_smooth).prodMk contDiff_const))
    have hα_band_sm : ContDiff ℝ (⊤ : ℕ∞) α_band :=
      hβ_smooth.comp ((contDiff_fst.comp hc_sm).prodMk
        ((contDiff_snd.comp hc_sm).prodMk contDiff_const))
    have hα₁_per : Function.Periodic (bsOuter α₁ η) (2 * Real.pi) := by
      have hp : ∀ s : ℝ, α₁ (s + 2 * Real.pi) = α₁ s := fun s => hτ₁_per s _
      intro s
      have hd : deriv α₁ (s + 2 * Real.pi) = deriv α₁ s := by
        rw [← deriv_comp_add_const α₁ (2 * Real.pi) s, show (fun x => α₁ (x + 2 * Real.pi)) = α₁ from funext hp]
      dsimp only [bsOuter]; simp only [hp s, hd]
    have hα₂_per : Function.Periodic (bsOuter α₂ η) (2 * Real.pi) := by
      have hp : ∀ s : ℝ, α₂ (s + 2 * Real.pi) = α₂ s := by
        intro s; dsimp only [α₂]
        rcases hε with rfl | rfl
        · rw [one_mul, one_mul]; exact hτ₂_per s _
        · have hsub : -1 * (s + 2 * Real.pi) = (-1 * s - 2 * Real.pi) := by ring
          rw [hsub, ← hτ₂_per (-1 * s - 2 * Real.pi)]
          exact congrArg τ₂ (Prod.ext (by ring) rfl)
      intro s
      have hd : deriv α₂ (s + 2 * Real.pi) = deriv α₂ s := by
        rw [← deriv_comp_add_const α₂ (2 * Real.pi) s, show (fun x => α₂ (x + 2 * Real.pi)) = α₂ from funext hp]
      dsimp only [bsOuter]; simp only [hp s, hd]
    have hα_sum_q1 : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), α_sum θ = α₁ (σ₁ θ) := by
      intro θ hθ; dsimp only [α_sum, α₁]; rw [hBr1 θ hθ]; simp only [mul_zero]
    have hα_sum_q2 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, α_sum θ = g₁ θ := by
      intro θ hθ; dsimp only [α_sum, g₁]
      have h := hBr2 θ hθ; dsimp only at h
      simpa only [mul_zero, zero_mul, sub_zero, add_zero] using h
    have hα_sum_q3 : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), α_sum θ = α₂ (σ₂ θ) := by
      intro θ hθ; dsimp only [α_sum, α₂]; rw [hBr3 θ hθ]; simp only [mul_zero, add_zero]
    have hα_sum_q4 : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), α_sum θ = g₂ θ := by
      intro θ hθ; dsimp only [α_sum, g₂]
      have h := hBr4 θ hθ; dsimp only at h
      simpa only [mul_zero, zero_mul, sub_zero, add_zero] using h
    have hα_sum_ne : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ t : ℝ, α_sum θ ≠ η t := by
      intro θ hθ t
      rcases le_total θ (Real.pi / 2) with h1 | h1
      · rw [hα_sum_q1 θ ⟨hθ.1, h1⟩]; exact hne₁ _ t
      · rcases le_total θ Real.pi with h2 | h2
        · rw [hα_sum_q2 θ ⟨h1, h2⟩]
          obtain ⟨hu, hv⟩ := hγ₁_icc θ ⟨h1, h2⟩; exact hne_box _ hu _ hv t
        · rcases le_total θ (3 * Real.pi / 2) with h3 | h3
          · rw [hα_sum_q3 θ ⟨h2, h3⟩]; exact hne₂ _ t
          · rw [hα_sum_q4 θ ⟨h3, hθ.2⟩]
            obtain ⟨hu, hv⟩ := hγ₂_icc θ ⟨h3, hθ.2⟩; exact hne_box _ hu _ hv t
    have hα_band_ne : ∀ θ : ℝ, ∀ t : ℝ, α_band θ ≠ η t := fun θ t =>
      hne_box _ (hc_bds θ).1 _ (hc_bds θ).2 t
    
    have hSum_split : intervalIntegral (bsOuter α_sum η) 0 (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (bsOuter α_sum η) 0 (Real.pi / 2) MeasureTheory.volume +
        intervalIntegral (bsOuter α_sum η) (Real.pi / 2) Real.pi MeasureTheory.volume +
        intervalIntegral (bsOuter α_sum η) Real.pi (3 * Real.pi / 2) MeasureTheory.volume +
        intervalIntegral (bsOuter α_sum η) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume := by
      have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
          IntervalIntegrable (bsOuter α_sum η) MeasureTheory.volume a b := fun a b ha hab hb =>
        bsOuter_intble α_sum η a b hα_sum_sm hη_sm hab (fun s hs => hα_sum_ne s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 (3 * Real.pi / 2) le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
          (hsub (3 * Real.pi / 2) (2 * Real.pi) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 Real.pi le_rfl Real.pi_pos.le (by linarith [Real.pi_pos]))
          (hsub Real.pi (3 * Real.pi / 2) Real.pi_pos.le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 (Real.pi / 2) le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
          (hsub (Real.pi / 2) Real.pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))]
    
    have hBand_split : intervalIntegral (bsOuter α_band η) 0 (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (bsOuter α_band η) 0 (Real.pi / 2) MeasureTheory.volume +
        intervalIntegral (bsOuter α_band η) (Real.pi / 2) Real.pi MeasureTheory.volume +
        intervalIntegral (bsOuter α_band η) Real.pi (3 * Real.pi / 2) MeasureTheory.volume +
        intervalIntegral (bsOuter α_band η) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume := by
      have hsub : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (bsOuter α_band η) MeasureTheory.volume a b :=
        fun a b hab => bsOuter_intble α_band η a b hα_band_sm hη_sm hab (fun s _ => hα_band_ne s)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 (3 * Real.pi / 2) (by linarith [Real.pi_pos]))
          (hsub (3 * Real.pi / 2) (2 * Real.pi) (by linarith [Real.pi_pos])),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 Real.pi Real.pi_pos.le)
          (hsub Real.pi (3 * Real.pi / 2) (by linarith [Real.pi_pos])),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hsub 0 (Real.pi / 2) (by linarith [Real.pi_pos]))
          (hsub (Real.pi / 2) Real.pi (by linarith [Real.pi_pos]))]
    
    have hJ₁ : intervalIntegral (bsOuter α_sum η) 0 (Real.pi / 2) MeasureTheory.volume =
        intervalIntegral (bsOuter α₁ η) δ₁ (2 * Real.pi - δ₁) MeasureTheory.volume := by
      have h := bsOuter_reparam α_sum α₁ η σ₁ 0 (Real.pi / 2) δ₁ (2 * Real.pi - δ₁)
        hα_sum_sm hα₁_sm hη_sm hσ₁_smooth (by linarith [Real.pi_pos]) (by linarith)
        (fun θ hθ => ⟨hσ₁_bds θ hθ, hα_sum_q1 θ hθ⟩) (fun s _ => hne₁ s)
      rw [hσ₁_0, hσ₁_end] at h; exact h
    let ψ₀ : ℝ → ℝ := fun θ => δ₁ * (1 - 2 * padStep (θ / q_ang))
    have hψ₀_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₀ :=
      contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (hPad_sm.comp (contDiff_id.div_const q_ang))))
    have hB₀ : intervalIntegral (bsOuter α_band η) 0 (Real.pi / 2) MeasureTheory.volume =
        -intervalIntegral (bsOuter α₁ η) (-δ₁) δ₁ MeasureTheory.volume := by
      have h := bsOuter_reparam α_band α₁ η ψ₀ 0 (Real.pi / 2) (-δ₁) δ₁
        hα_band_sm hα₁_sm hη_sm hψ₀_sm (by linarith [Real.pi_pos]) (by linarith)
        (fun θ hθ => by
          have hp0 := hPad_nonneg (θ / q_ang)
          have hp1 := hPad_le_one (θ / q_ang)
          refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
          have hmem : ψ₀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁) :=
            ⟨by dsimp [ψ₀]; nlinarith, by dsimp [ψ₀]; nlinarith⟩
          have hov := hOv₁ (ψ₀ θ) hmem (0, (1 / 2) * t_off) hw_half
          dsimp only [α_band, α₁]
          rw [hc_q0 θ ⟨hθ.1, hθ.2⟩, hov]
          dsimp only [br₀, ψ₀]
          congr 1
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · field_simp [ne_of_gt hδ₁_pos]
          · ring
          · ring)
        (fun s _ => hne₁ s)
      have h0 : ψ₀ 0 = δ₁ := by dsimp [ψ₀]; rw [zero_div, hPad_zero 0 (by norm_num)]; ring
      have h1 : ψ₀ (Real.pi / 2) = -δ₁ := by
        dsimp [ψ₀]; rw [show (Real.pi / 2) / q_ang = 1 by dsimp [q_ang]; field_simp [Real.pi_ne_zero],
          hPad_one 1 (by norm_num)]; ring
      rw [h0, h1, intervalIntegral.integral_symm (-δ₁) δ₁] at h; exact h
    have hQ1_comb : intervalIntegral (bsOuter α₁ η) (-δ₁) δ₁ MeasureTheory.volume +
        intervalIntegral (bsOuter α₁ η) δ₁ (2 * Real.pi - δ₁) MeasureTheory.volume =
        intervalIntegral (bsOuter α₁ η) 0 (2 * Real.pi) MeasureTheory.volume := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (bsOuter_intble α₁ η (-δ₁) δ₁ hα₁_sm hη_sm (by linarith) (fun s _ => hne₁ s))
        (bsOuter_intble α₁ η δ₁ (2 * Real.pi - δ₁) hα₁_sm hη_sm (by linarith) (fun s _ => hne₁ s))]
      have hsh := hα₁_per.intervalIntegral_add_eq (-δ₁) 0
      rw [show -δ₁ + 2 * Real.pi = 2 * Real.pi - δ₁ by ring, zero_add] at hsh
      exact hsh
    
    let ψ₁ : ℝ → ℝ := fun θ => q_ang + q_ang * padStep ((θ - q_ang) / q_ang)
    have hψ₁_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₁ :=
      contDiff_const.add (contDiff_const.mul (hPad_sm.comp ((contDiff_id.sub contDiff_const).div_const q_ang)))
    have hg₁_ne : ∀ s ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ t : ℝ, g₁ s ≠ η t :=
      fun s hs t => hne_box _ (hγ₁_icc s hs).1 _ (hγ₁_icc s hs).2 t
    have hJ₂ : intervalIntegral (bsOuter α_sum η) (Real.pi / 2) Real.pi MeasureTheory.volume =
        intervalIntegral (bsOuter g₁ η) (Real.pi / 2) Real.pi MeasureTheory.volume :=
      bsOuter_reparam α_sum g₁ η id (Real.pi / 2) Real.pi (Real.pi / 2) Real.pi
        hα_sum_sm hg₁_sm hη_sm contDiff_id (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (fun θ hθ => ⟨hθ, hα_sum_q2 θ hθ⟩) hg₁_ne
    have hB₁ : intervalIntegral (bsOuter α_band η) (Real.pi / 2) Real.pi MeasureTheory.volume =
        intervalIntegral (bsOuter g₁ η) (Real.pi / 2) Real.pi MeasureTheory.volume := by
      have h := bsOuter_reparam α_band g₁ η ψ₁ (Real.pi / 2) Real.pi (Real.pi / 2) Real.pi
        hα_band_sm hg₁_sm hη_sm hψ₁_sm (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (fun θ hθ => by
          have hm0 := mul_nonneg hq_pos.le (hPad_nonneg ((θ - q_ang) / q_ang))
          have hm1 := mul_le_of_le_one_right hq_pos.le (hPad_le_one ((θ - q_ang) / q_ang))
          have hq_def : q_ang = Real.pi / 2 := rfl
          refine ⟨⟨by dsimp [ψ₁]; linarith [hq_def], by dsimp [ψ₁]; linarith [hq_def]⟩, ?_⟩
          dsimp only [α_band, g₁]
          rw [hc_q1 θ ⟨hθ.1, by linarith [hθ.2, hq_def]⟩])
        hg₁_ne
      have h0 : ψ₁ (Real.pi / 2) = Real.pi / 2 := by
        dsimp [ψ₁, q_ang]; rw [sub_self, zero_div, hPad_zero 0 (by norm_num)]; ring
      have h1 : ψ₁ Real.pi = Real.pi := by
        dsimp [ψ₁, q_ang]
        rw [show (Real.pi - Real.pi / 2) / (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero]; ring,
          hPad_one 1 (by norm_num)]; ring
      rw [h0, h1] at h; exact h
    
    have hJ₃ : intervalIntegral (bsOuter α_sum η) Real.pi (3 * Real.pi / 2) MeasureTheory.volume =
        intervalIntegral (bsOuter α₂ η) δ₂ (2 * Real.pi - δ₂) MeasureTheory.volume := by
      have h := bsOuter_reparam α_sum α₂ η σ₂ Real.pi (3 * Real.pi / 2) δ₂ (2 * Real.pi - δ₂)
        hα_sum_sm hα₂_sm hη_sm hσ₂_smooth (by linarith [Real.pi_pos]) (by linarith)
        (fun θ hθ => ⟨hσ₂_bds θ hθ, hα_sum_q3 θ hθ⟩) (fun s _ => hne₂ s)
      rw [hσ₂_pi, hσ₂_end] at h; exact h
    let ψ₂ : ℝ → ℝ := fun θ => δ₂ * (1 - 2 * padStep ((θ - 2 * q_ang) / q_ang))
    have hψ₂_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₂ :=
      contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
        (hPad_sm.comp ((contDiff_id.sub contDiff_const).div_const q_ang))))
    have hB₂ : intervalIntegral (bsOuter α_band η) Real.pi (3 * Real.pi / 2) MeasureTheory.volume =
        -intervalIntegral (bsOuter α₂ η) (-δ₂) δ₂ MeasureTheory.volume := by
      have h := bsOuter_reparam α_band α₂ η ψ₂ Real.pi (3 * Real.pi / 2) (-δ₂) δ₂
        hα_band_sm hα₂_sm hη_sm hψ₂_sm (by linarith [Real.pi_pos]) (by linarith)
        (fun θ hθ => by
          have hp0 := hPad_nonneg ((θ - 2 * q_ang) / q_ang)
          have hp1 := hPad_le_one ((θ - 2 * q_ang) / q_ang)
          refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
          have hmem : ψ₂ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂) :=
            ⟨by dsimp [ψ₂]; nlinarith, by dsimp [ψ₂]; nlinarith⟩
          have hov := hOv₂ (ψ₂ θ) hmem (0, (1 / 2) * t_off) hw_half
          have hov' : α₂ (ψ₂ θ) = β_box (-ψ₂ θ / δ₂, (3 / 4, (1 / 16) * t_off)) := by
            dsimp only [α₂]
            convert hov using 2
            · congr 1; ext <;> ring
            · congr 1; ext <;> ring
          dsimp only [α_band]
          rw [hc_q2 θ ⟨by dsimp [q_ang]; linarith [hθ.1], by dsimp [q_ang]; linarith [hθ.2]⟩, hov']
          dsimp only [br₂, ψ₂]
          congr 1
          exact Prod.ext (by field_simp [ne_of_gt hδ₂_pos]; ring) rfl)
        (fun s _ => hne₂ s)
      have h0 : ψ₂ Real.pi = δ₂ := by
        dsimp [ψ₂, q_ang]
        rw [show Real.pi - 2 * (Real.pi / 2) = 0 by ring, zero_div, hPad_zero 0 (by norm_num)]; ring
      have h1 : ψ₂ (3 * Real.pi / 2) = -δ₂ := by
        dsimp [ψ₂, q_ang]
        rw [show (3 * Real.pi / 2 - 2 * (Real.pi / 2)) / (Real.pi / 2) = 1 by
          field_simp [Real.pi_ne_zero]; ring, hPad_one 1 (by norm_num)]; ring
      rw [h0, h1, intervalIntegral.integral_symm (-δ₂) δ₂] at h; exact h
    have hQ3_comb : intervalIntegral (bsOuter α₂ η) (-δ₂) δ₂ MeasureTheory.volume +
        intervalIntegral (bsOuter α₂ η) δ₂ (2 * Real.pi - δ₂) MeasureTheory.volume =
        intervalIntegral (bsOuter α₂ η) 0 (2 * Real.pi) MeasureTheory.volume := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (bsOuter_intble α₂ η (-δ₂) δ₂ hα₂_sm hη_sm (by linarith) (fun s _ => hne₂ s))
        (bsOuter_intble α₂ η δ₂ (2 * Real.pi - δ₂) hα₂_sm hη_sm (by linarith) (fun s _ => hne₂ s))]
      have hsh := hα₂_per.intervalIntegral_add_eq (-δ₂) 0
      rw [show -δ₂ + 2 * Real.pi = 2 * Real.pi - δ₂ by ring, zero_add] at hsh
      exact hsh
    
    let ψ₃ : ℝ → ℝ := fun θ => 3 * q_ang + q_ang * padStep ((θ - 3 * q_ang) / q_ang)
    have hψ₃_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₃ :=
      contDiff_const.add (contDiff_const.mul (hPad_sm.comp ((contDiff_id.sub contDiff_const).div_const q_ang)))
    have hg₂_ne : ∀ s ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ t : ℝ, g₂ s ≠ η t :=
      fun s hs t => hne_box _ (hγ₂_icc s hs).1 _ (hγ₂_icc s hs).2 t
    have hJ₄ : intervalIntegral (bsOuter α_sum η) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (bsOuter g₂ η) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume :=
      bsOuter_reparam α_sum g₂ η id (3 * Real.pi / 2) (2 * Real.pi) (3 * Real.pi / 2) (2 * Real.pi)
        hα_sum_sm hg₂_sm hη_sm contDiff_id (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (fun θ hθ => ⟨hθ, hα_sum_q4 θ hθ⟩) hg₂_ne
    have hB₃ : intervalIntegral (bsOuter α_band η) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (bsOuter g₂ η) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume := by
      have h := bsOuter_reparam α_band g₂ η ψ₃ (3 * Real.pi / 2) (2 * Real.pi)
        (3 * Real.pi / 2) (2 * Real.pi)
        hα_band_sm hg₂_sm hη_sm hψ₃_sm (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (fun θ hθ => by
          have hm0 := mul_nonneg hq_pos.le (hPad_nonneg ((θ - 3 * q_ang) / q_ang))
          have hm1 := mul_le_of_le_one_right hq_pos.le (hPad_le_one ((θ - 3 * q_ang) / q_ang))
          have hq_def : q_ang = Real.pi / 2 := rfl
          refine ⟨⟨by dsimp [ψ₃]; linarith [hq_def], by dsimp [ψ₃]; linarith [hq_def]⟩, ?_⟩
          dsimp only [α_band, g₂]
          rw [hc_q3 θ ⟨by linarith [hθ.1, hq_def], hθ.2⟩])
        hg₂_ne
      have h0 : ψ₃ (3 * Real.pi / 2) = 3 * Real.pi / 2 := by
        dsimp [ψ₃, q_ang]
        rw [show 3 * Real.pi / 2 - 3 * (Real.pi / 2) = 0 by ring, zero_div,
          hPad_zero 0 (by norm_num)]; ring
      have h1 : ψ₃ (2 * Real.pi) = 2 * Real.pi := by
        dsimp [ψ₃, q_ang]
        rw [show (2 * Real.pi - 3 * (Real.pi / 2)) / (Real.pi / 2) = 1 by
          field_simp [Real.pi_ne_zero]; ring, hPad_one 1 (by norm_num)]; ring
      rw [h0, h1] at h; exact h
    
    change (1 / (4 * Real.pi)) * intervalIntegral (bsOuter α_sum η) 0 (2 * Real.pi) MeasureTheory.volume =
      (1 / (4 * Real.pi)) * intervalIntegral (bsOuter α₁ η) 0 (2 * Real.pi) MeasureTheory.volume +
      (1 / (4 * Real.pi)) * intervalIntegral (bsOuter α₂ η) 0 (2 * Real.pi) MeasureTheory.volume +
      (1 / (4 * Real.pi)) * intervalIntegral (bsOuter α_band η) 0 (2 * Real.pi) MeasureTheory.volume
    rw [hSum_split, hBand_split, hJ₁, hJ₂, hJ₃, hJ₄, hB₀, hB₁, hB₂, hB₃, ← hQ1_comb, ← hQ3_comb]
    ring
  
  
  
  let B_nr : Set (ℝ × (ℝ × ℝ)) :=
    Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
      (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))
  let U_0 : Set (ℝ × (ℝ × ℝ)) :=
    Set.prod (Set.Ioo (-5 / 4 : ℝ) (5 / 4))
      (Set.prod (Set.Ioo (-7 / 8 : ℝ) (7 / 8)) (Set.Ioo (-1 / 64 : ℝ) (1 / 64)))
  let U_pos : Set (ℝ × (ℝ × ℝ)) :=
    Set.prod (Set.Ioo (-5 / 4 : ℝ) (5 / 4))
      (Set.prod (Set.Ioo (-7 / 8 : ℝ) (7 / 8)) (Set.Ioo (1 / 64 : ℝ) (1 / 16)))
  have hU0_open : U_0 ⊆ openBandBox3 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
     ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
     ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
  have hUpos_open : U_pos ⊆ openBandBox3 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
     ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
     ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
  have hU0_nr : U_0 ⊆ B_nr := fun p hp =>
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
  have hUpos_nr : U_pos ⊆ B_nr := fun p hp =>
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
  have hDisj_U0_Upos : Disjoint (β_box '' U_0) (β_box '' U_pos) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hEq
    have hpq := hβ_inj (hU0_open hp) (hUpos_open hq) hEq
    have hz : p.2.2 = q.2.2 := congrArg (fun x => x.2.2) hpq
    linarith [hp.2.2.2, hq.2.2.1]
  
  have hSep_τ₁ : ∀ (y₀ : ℝ), |y₀| < 1 / 2 → ∀ (s : ℝ) (p : ℝ × (ℝ × ℝ)),
      p ∈ openBandBox3 → p ∈ B_nr → τ₁ (s, (0, y₀)) = β_box p → p.2.2 = (1 / 8) * y₀ := by
    intro y₀ hy₀ s p hp_open hp_nr hEq
    have hy_bounds := abs_lt.mp hy₀
    have hp2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := Int.floor ((s + (3 / 2) * δ₁) / (2 * Real.pi))
    let s₀ : ℝ := s - (k : ℝ) * (2 * Real.pi)
    have hs₀_lo : -(3 / 2) * δ₁ ≤ s₀ := by
      have hmul := (le_div_iff₀ hp2).mp (Int.floor_le ((s + (3 / 2) * δ₁) / (2 * Real.pi)))
      linarith
    have hs₀_hi : s₀ < 2 * Real.pi - (3 / 2) * δ₁ := by
      have hmul := (div_lt_iff₀ hp2).mp (Int.lt_floor_add_one ((s + (3 / 2) * δ₁) / (2 * Real.pi)))
      linarith
    have hper : Function.Periodic (fun x => τ₁ (x, (0, y₀))) (2 * Real.pi) := fun x => hτ₁_per x _
    have hEq₀ : τ₁ (s₀, (0, y₀)) = β_box p := by rw [hper.sub_int_mul_eq k]; exact hEq
    rcases le_or_gt s₀ ((3 / 2) * δ₁) with hcol | hbody
    · have hw : ((0 : ℝ), y₀) ∈ openDisk2 1 := by
        show (0 : ℝ) ^ 2 + y₀ ^ 2 < 1 ^ 2; nlinarith [hy_bounds.1, hy_bounds.2]
      have hov := hOv₁ s₀ ⟨hs₀_lo, hcol⟩ (0, y₀) hw
      rw [hov] at hEq₀
      have hq_open : (s₀ / δ₁, (-3 / 4 + (1 / 8) * (0 : ℝ), (1 / 8) * y₀)) ∈ openBandBox3 :=
        ⟨⟨by rw [lt_div_iff₀ hδ₁_pos]; linarith, by rw [div_lt_iff₀ hδ₁_pos]; linarith⟩,
         ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
      exact (congrArg (fun x => x.2.2) (hβ_inj hq_open hp_open hEq₀)).symm
    · have hw2 : ((0 : ℝ), 2 * y₀) ∈ openDisk2 1 := by
        show (0 : ℝ) ^ 2 + (2 * y₀) ^ 2 < 1 ^ 2; nlinarith [hy_bounds.1, hy_bounds.2]
      have hnr := hNonRe₁ s₀ ⟨hbody.le, hs₀_hi.le⟩ (0, 2 * y₀) hw2
      have harg : ((1 / 2 : ℝ) * 0, (1 / 2 : ℝ) * (2 * y₀)) = (0, y₀) := by ext <;> ring
      rw [harg] at hnr
      exact False.elim (hnr ⟨p, hp_nr, hEq₀.symm⟩)
  
  have hSep_τ₂ : ∀ (y₀ : ℝ), |y₀| < 1 / 2 → ∀ (s : ℝ) (p : ℝ × (ℝ × ℝ)),
      p ∈ openBandBox3 → p ∈ B_nr →
      τ₂ (ε * s, (1 / 4, (1 / 8) * ε * y₀)) = β_box p → p.2.2 = (1 / 8) * y₀ := by
    intro y₀ hy₀ s p hp_open hp_nr hEq
    have hy_bounds := abs_lt.mp hy₀
    have hp2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := Int.floor ((s + (3 / 2) * δ₂) / (2 * Real.pi))
    let s₀ : ℝ := s - (k : ℝ) * (2 * Real.pi)
    have hs₀_lo : -(3 / 2) * δ₂ ≤ s₀ := by
      have hmul := (le_div_iff₀ hp2).mp (Int.floor_le ((s + (3 / 2) * δ₂) / (2 * Real.pi)))
      linarith
    have hs₀_hi : s₀ < 2 * Real.pi - (3 / 2) * δ₂ := by
      have hmul := (div_lt_iff₀ hp2).mp (Int.lt_floor_add_one ((s + (3 / 2) * δ₂) / (2 * Real.pi)))
      linarith
    let w₂ : ℝ × ℝ := (1 / 4, (1 / 8) * ε * y₀)
    have hper : Function.Periodic (fun x => τ₂ (x, w₂)) (2 * Real.pi) := fun x => hτ₂_per x w₂
    have hEq₀ : τ₂ (ε * s₀, w₂) = β_box p := by
      rcases hε with rfl | rfl
      · simpa only [one_mul] using (hper.sub_int_mul_eq k).trans hEq
      · have hsub : -1 * s₀ = -1 * s - ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp [s₀]; push_cast; ring
        rw [hsub, hper.sub_int_mul_eq (-k)]; exact hEq
    rcases le_or_gt s₀ ((3 / 2) * δ₂) with hcol | hbody
    · have hw : ((0 : ℝ), y₀) ∈ openDisk2 1 := by
        show (0 : ℝ) ^ 2 + y₀ ^ 2 < 1 ^ 2; nlinarith [hy_bounds.1, hy_bounds.2]
      have hov := hOv₂ s₀ ⟨hs₀_lo, hcol⟩ (0, y₀) hw
      have hov' : τ₂ (ε * s₀, w₂) = β_box (-s₀ / δ₂, (3 / 4, (1 / 8) * y₀)) := by
        dsimp only [w₂]
        convert hov using 2 <;> (congr 1; ext <;> ring)
      rw [hov'] at hEq₀
      have hq_open : (-s₀ / δ₂, ((3 / 4 : ℝ), (1 / 8) * y₀)) ∈ openBandBox3 :=
        ⟨⟨by rw [lt_div_iff₀ hδ₂_pos]; linarith, by rw [div_lt_iff₀ hδ₂_pos]; linarith⟩,
         ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
      exact (congrArg (fun x => x.2.2) (hβ_inj hq_open hp_open hEq₀)).symm
    · have hw2 : ((0 : ℝ), 2 * y₀) ∈ openDisk2 1 := by
        show (0 : ℝ) ^ 2 + (2 * y₀) ^ 2 < 1 ^ 2; nlinarith [hy_bounds.1, hy_bounds.2]
      have hnr := hNonRe₂ s₀ ⟨hbody.le, hs₀_hi.le⟩ (0, 2 * y₀) hw2
      have harg : ((1 / 4 : ℝ) + (1 / 16) * 0, (1 / 16) * ε * (2 * y₀)) = w₂ := by
        dsimp only [w₂]; ext <;> ring
      rw [harg] at hnr
      exact False.elim (hnr ⟨p, hp_nr, hEq₀.symm⟩)
  
  have hd_00 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2; norm_num
  have hd_half_x : ((1 / 2 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2; norm_num
  have hd_half_y : ((0 : ℝ), (1 / 2 : ℝ)) ∈ openDisk2 1 := by
    show (0 : ℝ) ^ 2 + (1 / 2) ^ 2 < 1 ^ 2; norm_num
  have hd_qtr_x : ((1 / 4 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    show (1 / 4 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2; norm_num
  have hd_qtr_y : ((0 : ℝ), (1 / 4 : ℝ)) ∈ openDisk2 1 := by
    show (0 : ℝ) ^ 2 + (1 / 4) ^ 2 < 1 ^ 2; norm_num
  have hd_τ₂_push : ((1 / 4 : ℝ), (1 / 32) * ε) ∈ openDisk2 1 := by
    show (1 / 4 : ℝ) ^ 2 + ((1 / 32) * ε) ^ 2 < 1 ^ 2
    rcases hε with rfl | rfl <;> norm_num
  
  have hKsum_mem : ∀ θ : ℝ, K_sum.curve θ ∈
      (τ₁ '' Set.prod Set.univ (openDisk2 1)) ∪
      (τ₂ '' Set.prod Set.univ (openDisk2 1)) ∪
      (β_box '' openBandBox3) := by
    intro θ
    rw [← hτ_sum_core θ]
    let k := Int.floor (θ / (2 * Real.pi))
    let θ₀ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ₀ := hMod2Pi θ
    have hper : Function.Periodic (fun x => τ_sum (x, (0, 0))) (2 * Real.pi) :=
      fun x => hτ_sum_per x (0, 0)
    rw [← hper.sub_int_mul_eq k]
    obtain ⟨hB1, hB2, hB3, hB4⟩ := hBranches (0, 0) hd_00
    rcases le_total θ₀ (Real.pi / 2) with h1 | h1
    · rw [hB1 θ₀ ⟨hθ₀.1, h1⟩]
      exact Or.inl (Or.inl ⟨(σ₁ θ₀, (0, 0)), ⟨trivial, by simpa using hd_00⟩, by simp⟩)
    · rcases le_total θ₀ Real.pi with h2 | h2
      · have h := hB2 θ₀ ⟨h1, h2⟩; dsimp only at h
        simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
        rw [h]
        obtain ⟨hu, hv⟩ := hγ₁_icc θ₀ ⟨h1, h2⟩
        exact Or.inr ⟨_, hU0_open ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
          ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
      · rcases le_total θ₀ (3 * Real.pi / 2) with h3 | h3
        · rw [hB3 θ₀ ⟨h2, h3⟩]
          exact Or.inl (Or.inr ⟨(ε * σ₂ θ₀, (1 / 4, 0)), ⟨trivial, hd_qtr_x⟩, by simp⟩)
        · have h := hB4 θ₀ ⟨h3, hθ₀.2.le⟩; dsimp only at h
          simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
          rw [h]
          obtain ⟨hu, hv⟩ := hγ₂_icc θ₀ ⟨h3, hθ₀.2.le⟩
          exact Or.inr ⟨_, hU0_open ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  let γ_push : ℝ → R3 := fun θ => τ_sum (θ, (0, 1 / 2))
  have hPush_cases : ∀ t : ℝ,
      (∃ s : ℝ, γ_push t = τ₁ (s, (0, 1 / 4))) ∨
      (∃ s : ℝ, γ_push t = τ₂ (ε * s, (1 / 4, (1 / 32) * ε))) ∨
      γ_push t ∈ β_box '' U_pos := by
    intro t
    let k := Int.floor (t / (2 * Real.pi))
    let t₀ := t - (k : ℝ) * (2 * Real.pi)
    have ht₀ := hMod2Pi t
    have hper : Function.Periodic γ_push (2 * Real.pi) := fun x => hτ_sum_per x (0, 1 / 2)
    have heq : γ_push t = τ_sum (t₀, (0, 1 / 2)) := (hper.sub_int_mul_eq k).symm
    obtain ⟨hB1, hB2, hB3, hB4⟩ := hBranches (0, 1 / 2) hd_half_y
    rcases le_total t₀ (Real.pi / 2) with h1 | h1
    · left; refine ⟨σ₁ t₀, ?_⟩; rw [heq, hB1 t₀ ⟨ht₀.1, h1⟩]; congr 1; ext <;> norm_num
    · rcases le_total t₀ Real.pi with h2 | h2
      · right; right
        have h := hB2 t₀ ⟨h1, h2⟩; dsimp only at h
        simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
        rw [heq, h]
        obtain ⟨hu, hv⟩ := hγ₁_icc t₀ ⟨h1, h2⟩
        exact ⟨_, ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
          ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
      · rcases le_total t₀ (3 * Real.pi / 2) with h3 | h3
        · right; left; refine ⟨σ₂ t₀, ?_⟩; rw [heq, hB3 t₀ ⟨h2, h3⟩]; congr 1; ext <;> ring
        · right; right
          have h := hB4 t₀ ⟨h3, ht₀.2.le⟩; dsimp only at h
          simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
          rw [heq, h]
          obtain ⟨hu, hv⟩ := hγ₂_icc t₀ ⟨h3, ht₀.2.le⟩
          exact ⟨_, ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  
  have hDisj_U0_push : Disjoint (β_box '' U_0) (Set.range γ_push) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨t, rfl⟩ hEq
    rcases hPush_cases t with ⟨s, hs⟩ | ⟨s, hs⟩ | hpos
    · have hz := hSep_τ₁ (1 / 4) (by norm_num) s p (hU0_open hp) (hU0_nr hp) (hs.symm.trans hEq.symm)
      linarith [hp.2.2.2]
    · have hz := hSep_τ₂ (1 / 4) (by norm_num) s p (hU0_open hp) (hU0_nr hp)
        (by convert hs.symm.trans hEq.symm using 2; congr 1; ext <;> ring)
      linarith [hp.2.2.2]
    · exact Set.disjoint_left.mp hDisj_U0_Upos ⟨p, hp, rfl⟩ (hEq ▸ hpos)
  have hDisj_U0_K₂ : Disjoint (β_box '' U_0) (Set.range K₂.curve) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨t, rfl⟩ hEq
    have hd16 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 (1 / 16) := by
      show (0 : ℝ) ^ 2 + 0 ^ 2 < (1 / 16) ^ 2; norm_num
    exact Set.disjoint_left.mp hDisj_β_τ₂ ⟨p, hU0_open hp, rfl⟩
      ⟨(t, (0, 0)), ⟨trivial, hd16⟩, (hτ₂_core t).trans hEq.symm⟩
  have hDisj_Upos_K₁ : Disjoint (β_box '' U_pos) (Set.range K₁.curve) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨s, rfl⟩ hEq
    have hz := hSep_τ₁ 0 (by norm_num) s p (hUpos_open hp) (hUpos_nr hp) ((hτ₁_core s).trans hEq.symm)
    linarith [hp.2.2.1]
  let K₂_off : ℝ → R3 := fun s => τ₂ (ε * s, (1 / 4, 0))
  have hDisj_Upos_K₂off : Disjoint (β_box '' U_pos) (Set.range K₂_off) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨s, rfl⟩ hEq
    have hz := hSep_τ₂ 0 (by norm_num) s p (hUpos_open hp) (hUpos_nr hp)
      (by simpa [K₂_off] using hEq.symm)
    linarith [hp.2.2.1]
  have hNe_K₁_push : ∀ s t : ℝ, K₁.curve s ≠ γ_push t := by
    intro s t hEq
    rcases hPush_cases t with ⟨s', hs'⟩ | ⟨s', hs'⟩ | hpos
    · exact hSameTubeNe τ₁ hτ₁_per hτ₁_inj (0, 0) (0, 1 / 4) hd_00 hd_qtr_y
        (by intro h; have := congrArg Prod.snd h; norm_num at this) s s'
        ((hτ₁_core s).trans (hEq.trans hs'))
    · exact hCrossTubeNe (0, 0) (1 / 4, (1 / 32) * ε) hd_00 hd_τ₂_push s (ε * s')
        ((hτ₁_core s).trans (hEq.trans hs'))
    · exact Set.disjoint_right.mp hDisj_Upos_K₁ ⟨s, rfl⟩ (hEq ▸ hpos)
  have hNe_K₂off_push : ∀ s t : ℝ, K₂_off s ≠ γ_push t := by
    intro s t hEq
    rcases hPush_cases t with ⟨s', hs'⟩ | ⟨s', hs'⟩ | hpos
    · exact (hCrossTubeNe (0, 1 / 4) (1 / 4, 0) hd_qtr_y hd_qtr_x s' (ε * s)) (hs'.symm.trans hEq.symm)
    · exact hSameTubeNe τ₂ hτ₂_per hτ₂_inj (1 / 4, 0) (1 / 4, (1 / 32) * ε) hd_qtr_x hd_τ₂_push
        (by intro h; have h2 := congrArg Prod.snd h; rcases hε with rfl | rfl <;> norm_num at h2)
        (ε * s) (ε * s') (hEq.trans hs')
    · exact Set.disjoint_right.mp hDisj_Upos_K₂off ⟨s, rfl⟩ (hEq ▸ hpos)
  
  
  
  have hU0_conv : Convex ℝ U_0 :=
    (convex_Ioo (-5 / 4) (5 / 4)).prod ((convex_Ioo (-7 / 8) (7 / 8)).prod (convex_Ioo (-1 / 64) (1 / 64)))
  have hUpos_conv : Convex ℝ U_pos :=
    (convex_Ioo (-5 / 4) (5 / 4)).prod ((convex_Ioo (-7 / 8) (7 / 8)).prod (convex_Ioo (1 / 64) (1 / 16)))
  have hp_c0 : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ U_0 := by
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hp_cpos : ((0 : ℝ), ((0 : ℝ), (1 / 32 : ℝ))) ∈ U_pos := by
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  let p_B0 : ℝ → ℝ × (ℝ × ℝ) := fun θ => ((c_band θ).1, ((c_band θ).2, 0))
  let p_Bpos : ℝ → ℝ × (ℝ × ℝ) := fun θ => ((c_band θ).1, ((c_band θ).2, 1 / 32))
  have hpB0_sm : ContDiff ℝ (⊤ : ℕ∞) p_B0 :=
    (contDiff_fst.comp hc_sm).prodMk ((contDiff_snd.comp hc_sm).prodMk contDiff_const)
  have hpBpos_sm : ContDiff ℝ (⊤ : ℕ∞) p_Bpos :=
    (contDiff_fst.comp hc_sm).prodMk ((contDiff_snd.comp hc_sm).prodMk contDiff_const)
  have hpB0_per : ∀ θ : ℝ, p_B0 (θ + 2 * Real.pi) = p_B0 θ := fun θ => by
    dsimp only [p_B0]; rw [hc_per θ]
  have hpBpos_per : ∀ θ : ℝ, p_Bpos (θ + 2 * Real.pi) = p_Bpos θ := fun θ => by
    dsimp only [p_Bpos]; rw [hc_per θ]
  have hpB0_mem : ∀ θ : ℝ, p_B0 θ ∈ U_0 := fun θ =>
    ⟨⟨by linarith [(hc_bds θ).1.1], by linarith [(hc_bds θ).1.2]⟩,
     ⟨by linarith [(hc_bds θ).2.1], by linarith [(hc_bds θ).2.2]⟩,
     ⟨by norm_num, by norm_num⟩⟩
  have hpBpos_mem : ∀ θ : ℝ, p_Bpos θ ∈ U_pos := fun θ =>
    ⟨⟨by linarith [(hc_bds θ).1.1], by linarith [(hc_bds θ).1.2]⟩,
     ⟨by linarith [(hc_bds θ).2.1], by linarith [(hc_bds θ).2.2]⟩,
     ⟨by norm_num, by norm_num⟩⟩
  have hKsum_fn : K_sum.curve = fun θ => τ_sum (θ, (0, 0)) := funext fun θ => (hτ_sum_core θ).symm
  have hK₁_fn : K₁.curve = fun s => τ₁ (s, (0, 0)) := funext fun s => (hτ₁_core s).symm
  have hK₂_fn : K₂.curve = fun s => τ₂ (s, (0, 0)) := funext fun s => (hτ₂_core s).symm
  have hγ_push_sm : ContDiff ℝ (⊤ : ℕ∞) γ_push :=
    hτ_sum_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hK₂_off_sm : ContDiff ℝ (⊤ : ℕ∞) K₂_off :=
    hτ₂_smooth.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)
  have hK₂_off_per : ∀ s : ℝ, K₂_off (s + 2 * Real.pi) = K₂_off s := by
    intro s; dsimp only [K₂_off]
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul]; exact hτ₂_per s _
    · have hsub : -1 * (s + 2 * Real.pi) = (-1 * s - 2 * Real.pi) := by ring
      rw [hsub, ← hτ₂_per (-1 * s - 2 * Real.pi)]
      exact congrArg τ₂ (Prod.ext (by ring) rfl)
  refine ⟨?_, ?_, ?_⟩
  
  · have hRot_sum : gaussLinking K_sum.curve (fun θ => τ_sum (θ, (1 / 2, 0))) =
        gaussLinking (fun θ => τ_sum (θ, (0, 0))) γ_push := by
      rw [hKsum_fn]
      exact hTubeAffHom τ_sum (0, 0) (0, 0) (1 / 2, 0) (0, 1 / 2)
        hτ_sum_smooth hτ_sum_per hτ_sum_inj hd_00 hd_00 hd_half_x hd_half_y
        (fun u _ h => by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; linarith)
    have hSplit0 : gaussLinking (fun θ => τ_sum (θ, (0, 0))) γ_push =
        gaussLinking K₁.curve γ_push + gaussLinking K₂_off γ_push +
        gaussLinking (fun θ => β_box (p_B0 θ)) γ_push := by
      have h := hCycleSplit 0 ⟨by norm_num, by norm_num⟩ γ_push hγ_push_sm
        (fun s t => by rw [mul_zero, hτ₁_core s]; exact hNe_K₁_push s t)
        (fun s t => by simp only [mul_zero]; exact hNe_K₂off_push s t)
        (fun u hu v hv t hEq => Set.disjoint_left.mp hDisj_U0_push
          ⟨(u, (v, 0)), ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩,
            by simpa only [mul_zero] using hEq⟩ ⟨t, rfl⟩)
      simpa only [mul_zero, ← hK₁_fn] using h
    have hZero0 : gaussLinking (fun θ => β_box (p_B0 θ)) γ_push = 0 :=
      hBoxLkZero U_0 (0, (0, 0)) p_B0 γ_push hU0_conv hp_c0 hpB0_sm hpB0_per hpB0_mem
        hγ_push_sm (fun θ => hτ_sum_per θ (0, 1 / 2)) hDisj_U0_push
    
    have hTerm1 : gaussLinking K₁.curve γ_push = (m₁ : ℝ) + ε * (lk : ℝ) := by
      rw [← hSymm K₁.curve γ_push K₁.smooth hγ_push_sm hNe_K₁_push]
      have hsp := hCycleSplit (1 / 2) ⟨by norm_num, by norm_num⟩ K₁.curve K₁.smooth
        (fun s t => by
          rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, hK₁_fn]
          exact hSameTubeNe τ₁ hτ₁_per hτ₁_inj (0, 1 / 4) (0, 0) hd_qtr_y hd_00
            (by intro h; have := congrArg Prod.snd h; norm_num at this) s t)
        (fun s t => by
          rw [show (1 / 16 : ℝ) * ε * (1 / 2) = (1 / 32) * ε by ring, hK₁_fn]
          exact (hCrossTubeNe (0, 0) (1 / 4, (1 / 32) * ε) hd_00 hd_τ₂_push t (ε * s)).symm)
        (fun u hu v hv t hEq => Set.disjoint_left.mp hDisj_Upos_K₁
          ⟨(u, (v, 1 / 32)), ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩,
            by convert hEq using 2; congr 1; ext <;> norm_num⟩ ⟨t, rfl⟩)
      have hsp' : gaussLinking γ_push K₁.curve =
          gaussLinking (fun s => τ₁ (s, (0, 1 / 4))) K₁.curve +
          gaussLinking (fun s => τ₂ (ε * s, (1 / 4, (1 / 32) * ε))) K₁.curve +
          gaussLinking (fun θ => β_box (p_Bpos θ)) K₁.curve := by
        convert hsp using 3
        · congr 1; funext s; congr 1; ext <;> norm_num
        · congr 1; funext s; congr 1; ext <;> ring
        · funext θ; congr 1; dsimp [p_Bpos]; ext <;> norm_num
      have h1a : gaussLinking (fun s => τ₁ (s, (0, 1 / 4))) K₁.curve = (m₁ : ℝ) := by
        rw [hSymm K₁.curve (fun s => τ₁ (s, (0, 1 / 4))) K₁.smooth
          (hτ₁_smooth.comp (contDiff_id.prodMk contDiff_const))
          (fun t s => by
            rw [hK₁_fn]
            exact hSameTubeNe τ₁ hτ₁_per hτ₁_inj (0, 0) (0, 1 / 4) hd_00 hd_qtr_y
              (by intro h; have := congrArg Prod.snd h; norm_num at this) t s)]
        rw [hK₁_fn, hTubeAffHom τ₁ (0, 0) (0, 0) (0, 1 / 4) (1 / 2, 0)
          hτ₁_smooth hτ₁_per hτ₁_inj hd_00 hd_00 hd_qtr_y hd_half_x
          (fun u _ h => by
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            dsimp only at h1 h2; linarith), ← hK₁_fn, hτ₁_lk]
      have hDisj_τ₂_K₁ : Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) (Set.range K₁.curve) := by
        refine hDisj₁₂.symm.mono_right ?_
        rintro _ ⟨t, rfl⟩; exact ⟨(t, (0, 0)), ⟨trivial, hd_00⟩, hτ₁_core t⟩
      have h1b : gaussLinking (fun s => τ₂ (ε * s, (1 / 4, (1 / 32) * ε))) K₁.curve = ε * (lk : ℝ) := by
        rw [hSign_τ₂, hContr τ₂ (1 / 4, (1 / 32) * ε) K₁.curve hτ₂_smooth hτ₂_per hd_τ₂_push
          K₁.smooth K₁.periodic hDisj_τ₂_K₁, ← hK₂_fn,
          hSymm K₁.curve K₂.curve K₁.smooth K₂.smooth
            (fun s t => by rw [hK₁_fn, hK₂_fn]; exact hCrossTubeNe (0, 0) (0, 0) hd_00 hd_00 s t), hLk]
      have h1c : gaussLinking (fun θ => β_box (p_Bpos θ)) K₁.curve = 0 :=
        hBoxLkZero U_pos (0, (0, 1 / 32)) p_Bpos K₁.curve hUpos_conv hp_cpos
          hpBpos_sm hpBpos_per hpBpos_mem K₁.smooth K₁.periodic hDisj_Upos_K₁
      rw [hsp', h1a, h1b, h1c, add_zero]
    
    have hTerm2 : gaussLinking K₂_off γ_push = ε * (lk : ℝ) + ε * (ε * (m₂ : ℝ)) := by
      rw [← hSymm K₂_off γ_push hK₂_off_sm hγ_push_sm hNe_K₂off_push]
      have hsp := hCycleSplit (1 / 2) ⟨by norm_num, by norm_num⟩ K₂_off hK₂_off_sm
        (fun s t => by
          rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
          exact hCrossTubeNe (0, 1 / 4) (1 / 4, 0) hd_qtr_y hd_qtr_x s (ε * t))
        (fun s t => by
          rw [show (1 / 16 : ℝ) * ε * (1 / 2) = (1 / 32) * ε by ring]
          exact hSameTubeNe τ₂ hτ₂_per hτ₂_inj (1 / 4, (1 / 32) * ε) (1 / 4, 0) hd_τ₂_push hd_qtr_x
            (by intro h; have h2 := congrArg Prod.snd h; rcases hε with rfl | rfl <;> norm_num at h2)
            (ε * s) (ε * t))
        (fun u hu v hv t hEq => Set.disjoint_left.mp hDisj_Upos_K₂off
          ⟨(u, (v, 1 / 32)), ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩,
            by convert hEq using 2; congr 1; ext <;> norm_num⟩ ⟨t, rfl⟩)
      have hsp' : gaussLinking γ_push K₂_off =
          gaussLinking (fun s => τ₁ (s, (0, 1 / 4))) K₂_off +
          gaussLinking (fun s => τ₂ (ε * s, (1 / 4, (1 / 32) * ε))) K₂_off +
          gaussLinking (fun θ => β_box (p_Bpos θ)) K₂_off := by
        convert hsp using 3
        · congr 1; funext s; congr 1; ext <;> norm_num
        · congr 1; funext s; congr 1; ext <;> ring
        · funext θ; congr 1; dsimp [p_Bpos]; ext <;> norm_num
      have hDisj_τ₁_K₂off : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) (Set.range K₂_off) := by
        refine hDisj₁₂.mono_right ?_
        rintro _ ⟨t, rfl⟩; exact ⟨(ε * t, (1 / 4, 0)), ⟨trivial, hd_qtr_x⟩, rfl⟩
      have hDisj_τ₂_K₁ : Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) (Set.range K₁.curve) := by
        refine hDisj₁₂.symm.mono_right ?_
        rintro _ ⟨t, rfl⟩; exact ⟨(t, (0, 0)), ⟨trivial, hd_00⟩, hτ₁_core t⟩
      have h2a : gaussLinking (fun s => τ₁ (s, (0, 1 / 4))) K₂_off = ε * (lk : ℝ) := by
        rw [hContr τ₁ (0, 1 / 4) K₂_off hτ₁_smooth hτ₁_per hd_qtr_y hK₂_off_sm hK₂_off_per hDisj_τ₁_K₂off,
          ← hK₁_fn, hSymm K₂_off K₁.curve hK₂_off_sm K₁.smooth
            (fun t s => by rw [hK₁_fn]; exact (hCrossTubeNe (0, 0) (1 / 4, 0) hd_00 hd_qtr_x s (ε * t)).symm),
          hSign_τ₂, hContr τ₂ (1 / 4, 0) K₁.curve hτ₂_smooth hτ₂_per hd_qtr_x
            K₁.smooth K₁.periodic hDisj_τ₂_K₁, ← hK₂_fn,
          hSymm K₁.curve K₂.curve K₁.smooth K₂.smooth
            (fun s t => by rw [hK₁_fn, hK₂_fn]; exact hCrossTubeNe (0, 0) (0, 0) hd_00 hd_00 s t), hLk]
      have h2b : gaussLinking (fun s => τ₂ (ε * s, (1 / 4, (1 / 32) * ε))) K₂_off =
          ε * (ε * (m₂ : ℝ)) := by
        rw [hSign_τ₂,
          hSymm K₂_off (fun s => τ₂ (s, (1 / 4, (1 / 32) * ε))) hK₂_off_sm
            (hτ₂_smooth.comp (contDiff_id.prodMk contDiff_const))
            (fun t s => hSameTubeNe τ₂ hτ₂_per hτ₂_inj (1 / 4, 0) (1 / 4, (1 / 32) * ε)
              hd_qtr_x hd_τ₂_push
              (by intro h; have h2 := congrArg Prod.snd h; rcases hε with rfl | rfl <;> norm_num at h2)
              (ε * t) s),
          hSign_τ₂,
          hTubeAffHom τ₂ (1 / 4, 0) (0, 0) (1 / 4, (1 / 32) * ε) (1 / 2, 0)
            hτ₂_smooth hτ₂_per hτ₂_inj hd_qtr_x hd_00 hd_τ₂_push hd_half_x
            (fun u _ h => by
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              dsimp only at h1 h2
              have hu0 : u = 0 := by linarith
              rw [hu0] at h2
              rcases hε with rfl | rfl <;> norm_num at h2),
          ← hK₂_fn, hτ₂_lk]
      have h2c : gaussLinking (fun θ => β_box (p_Bpos θ)) K₂_off = 0 :=
        hBoxLkZero U_pos (0, (0, 1 / 32)) p_Bpos K₂_off hUpos_conv hp_cpos
          hpBpos_sm hpBpos_per hpBpos_mem hK₂_off_sm hK₂_off_per hDisj_Upos_K₂off
      rw [hsp', h2a, h2b, h2c, add_zero]
    rw [hRot_sum, hSplit0, hZero0, hTerm1, hTerm2]
    rcases hε with rfl | rfl <;> norm_num <;> ring
  
  · have hSplit0 : gaussLinking K_sum.curve K₂.curve =
        gaussLinking K₁.curve K₂.curve + gaussLinking K₂_off K₂.curve +
        gaussLinking (fun θ => β_box (p_B0 θ)) K₂.curve := by
      rw [hKsum_fn]
      have h := hCycleSplit 0 ⟨by norm_num, by norm_num⟩ K₂.curve K₂.smooth
        (fun s t => by simp only [mul_zero]; rw [hK₂_fn]; exact hCrossTubeNe (0, 0) (0, 0) hd_00 hd_00 s t)
        (fun s t => by
          simp only [mul_zero]; rw [hK₂_fn]
          exact hSameTubeNe τ₂ hτ₂_per hτ₂_inj (1 / 4, 0) (0, 0) hd_qtr_x hd_00
            (by intro h; have := congrArg Prod.fst h; norm_num at this) (ε * s) t)
        (fun u hu v hv t hEq => Set.disjoint_left.mp hDisj_U0_K₂
          ⟨(u, (v, 0)), ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩,
            by simpa only [mul_zero] using hEq⟩ ⟨t, rfl⟩)
      simpa only [mul_zero, ← hK₁_fn] using h
    have hTerm2 : gaussLinking K₂_off K₂.curve = ε * (m₂ : ℝ) := by
      rw [hSign_τ₂,
        hSymm K₂.curve (fun s => τ₂ (s, (1 / 4, 0))) K₂.smooth
          (hτ₂_smooth.comp (contDiff_id.prodMk contDiff_const))
          (fun t s => by
            rw [hK₂_fn]
            exact hSameTubeNe τ₂ hτ₂_per hτ₂_inj (0, 0) (1 / 4, 0) hd_00 hd_qtr_x
              (by intro h; have := congrArg Prod.fst h; norm_num at this) t s),
        hK₂_fn, hTubeAffHom τ₂ (0, 0) (0, 0) (1 / 4, 0) (1 / 2, 0)
          hτ₂_smooth hτ₂_per hτ₂_inj hd_00 hd_00 hd_qtr_x hd_half_x
          (fun u hu h => by have h1 := congrArg Prod.fst h; dsimp only at h1; linarith [hu.1]),
        ← hK₂_fn, hτ₂_lk]
    have hTerm3 : gaussLinking (fun θ => β_box (p_B0 θ)) K₂.curve = 0 :=
      hBoxLkZero U_0 (0, (0, 0)) p_B0 K₂.curve hU0_conv hp_c0 hpB0_sm hpB0_per hpB0_mem
        K₂.smooth K₂.periodic hDisj_U0_K₂
    rw [hSplit0, hLk, hTerm2, hTerm3, add_zero]
    rcases hε with rfl | rfl <;> norm_num
  
  · intro K_ext hDisj_ext₁ hDisj_ext₂ hDisj_extβ
    have hNe_ext_sum : ∀ s t : ℝ, K_sum.curve s ≠ K_ext.curve t := by
      intro s t hEq
      rcases hKsum_mem s with (h1 | h2) | hβ
      · exact Set.disjoint_left.mp hDisj_ext₁ ⟨t, hEq.symm⟩ h1
      · exact Set.disjoint_left.mp hDisj_ext₂ ⟨t, hEq.symm⟩ h2
      · exact Set.disjoint_left.mp hDisj_extβ ⟨t, hEq.symm⟩ hβ
    have hDisj_U0_ext : Disjoint (β_box '' U_0) (Set.range K_ext.curve) :=
      (hDisj_extβ.mono_right (Set.image_mono hU0_open)).symm
    rw [hSymm K_sum.curve K_ext.curve K_sum.smooth K_ext.smooth hNe_ext_sum]
    have hSplit0 : gaussLinking K_sum.curve K_ext.curve =
        gaussLinking K₁.curve K_ext.curve + gaussLinking K₂_off K_ext.curve +
        gaussLinking (fun θ => β_box (p_B0 θ)) K_ext.curve := by
      rw [hKsum_fn]
      have h := hCycleSplit 0 ⟨by norm_num, by norm_num⟩ K_ext.curve K_ext.smooth
        (fun s t hEq => Set.disjoint_left.mp hDisj_ext₁ ⟨t, hEq.symm⟩
          ⟨(s, (0, 0)), ⟨trivial, hd_00⟩, by simp only [mul_zero]⟩)
        (fun s t hEq => Set.disjoint_left.mp hDisj_ext₂ ⟨t, hEq.symm⟩
          ⟨(ε * s, (1 / 4, 0)), ⟨trivial, hd_qtr_x⟩, by simp only [mul_zero]⟩)
        (fun u hu v hv t hEq => Set.disjoint_left.mp hDisj_U0_ext
          ⟨(u, (v, 0)), ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩,
            by simpa only [mul_zero] using hEq⟩ ⟨t, rfl⟩)
      simpa only [mul_zero, ← hK₁_fn] using h
    have hE1 : gaussLinking K₁.curve K_ext.curve = gaussLinking K_ext.curve K₁.curve :=
      hSymm K_ext.curve K₁.curve K_ext.smooth K₁.smooth
        (fun t s hEq => Set.disjoint_left.mp hDisj_ext₁ ⟨t, rfl⟩
          ⟨(s, (0, 0)), ⟨trivial, hd_00⟩, (hτ₁_core s).trans hEq.symm⟩)
    have hE2 : gaussLinking K₂_off K_ext.curve = ε * gaussLinking K_ext.curve K₂.curve := by
      rw [hSign_τ₂,
        hContr τ₂ (1 / 4, 0) K_ext.curve hτ₂_smooth hτ₂_per hd_qtr_x
          K_ext.smooth K_ext.periodic hDisj_ext₂.symm,
        ← hK₂_fn,
        hSymm K_ext.curve K₂.curve K_ext.smooth K₂.smooth
          (fun t s hEq => Set.disjoint_left.mp hDisj_ext₂ ⟨t, rfl⟩
            ⟨(s, (0, 0)), ⟨trivial, hd_00⟩, (hτ₂_core s).trans hEq.symm⟩)]
    have hE3 : gaussLinking (fun θ => β_box (p_B0 θ)) K_ext.curve = 0 :=
      hBoxLkZero U_0 (0, (0, 0)) p_B0 K_ext.curve hU0_conv hp_c0 hpB0_sm hpB0_per hpB0_mem
        K_ext.smooth K_ext.periodic hDisj_U0_ext
    rw [hSplit0, hE1, hE2, hE3, add_zero]
    rcases hε with rfl | rfl <;> norm_num

