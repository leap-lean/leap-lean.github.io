import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_model_dogbone_global_diffeo : ∃ (Φ_DB : ℝ × ℝ → ℝ × ℝ) (R_R0 R_L0 R_bulb0 : ℝ → ℝ),
      IsGlobalPosDiffeo2 Φ_DB ∧
      IsBoundedDogBoneProfiles R_R0 R_L0 R_bulb0 ∧
      Φ_DB '' rbgClosedDisk2 (3 / 4) = rbgDogBoneSet R_R0 R_L0 R_bulb0 :=
by
  
  
  
  have hBlock1 :
      (∀ x : ℝ, x ≤ 0 → symmStep x = 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) rbgTrap ∧
      (∀ x : ℝ, deriv rbgTrap x = (8 / 7 : ℝ) * (symmStep (8 * x) * symmStep (8 * (1 - x)))) ∧
      (∀ x : ℝ, 0 ≤ deriv rbgTrap x) ∧
      StrictMonoOn rbgTrap (Set.Icc 0 1) ∧
      (∀ x : ℝ, x ≤ 0 → rbgTrap x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → rbgTrap x = 1) ∧
      (∀ x : ℝ, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) rbgWaistCap ∧
      (∀ α β : ℝ, (Real.sin α) ^ 2 = (Real.sin β) ^ 2 → rbgWaistCap α = rbgWaistCap β) ∧
      (∀ φ : ℝ, rbgWaistCap (Real.pi - φ) = rbgWaistCap φ) ∧
      (∀ φ : ℝ, 0 < rbgWaistCap φ) ∧
      (∀ φ : ℝ, 3 / 4 ≤ (Real.sin φ) ^ 2 → rbgWaistCap φ = (3 / 4 : ℝ) / |Real.sin φ|) ∧
      (∀ z : ℝ × ℝ, z ≠ (0, 0) →
        0 < polarRadius z ∧ Real.cos (polarAngle z) = z.1 / polarRadius z ∧ Real.sin (polarAngle z) = z.2 / polarRadius z) ∧
      (∀ (t : ℝ) (z : ℝ × ℝ), 0 < t → polarAngle (t * z.1, t * z.2) = polarAngle z) ∧
      (∀ w : ℝ × ℝ, 0 < w.2 → mdbLiftPosX w = Real.pi / 2 - Real.arctan (w.1 / w.2)) ∧
      (∀ w : ℝ × ℝ, w.1 < 0 → mdbLiftPosX w = Real.pi + Real.arctan (w.2 / w.1)) ∧
      (∀ w : ℝ × ℝ, w.2 < 0 → mdbLiftPosX w = 3 * Real.pi / 2 - Real.arctan (w.1 / w.2)) ∧
      (∀ a b : ℝ, 0 < b → mdbLiftPosX (a, -b) = 2 * Real.pi - mdbLiftPosX (a, b)) ∧
      (∀ z : ℝ × ℝ, ¬ (0 ≤ z.1 ∧ z.2 = 0) →
        mdbLiftPosX z ∈ Set.Ioo 0 (2 * Real.pi) ∧
        Real.cos (mdbLiftPosX z) = z.1 / polarRadius z ∧
        Real.sin (mdbLiftPosX z) = z.2 / polarRadius z ∧
        ContDiffAt ℝ (⊤ : ℕ∞) mdbLiftPosX z) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (t : ℝ),
        DifferentiableAt ℝ γ t → ¬ (0 ≤ (γ t).1 ∧ (γ t).2 = 0) →
        HasDerivAt (mdbLiftPosX ∘ γ)
          (((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) / ((γ t).1 ^ 2 + (γ t).2 ^ 2)) t) ∧
      (∀ (a b : ℝ) (f : ℝ → ℝ), a < b →
        ContinuousOn f (Set.Icc a b) → ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo a b) →
        (∀ x ∈ Set.Ioo a b, 0 < deriv f x) →
        StrictMonoOn f (Set.Icc a b) ∧ Set.BijOn f (Set.Icc a b) (Set.Icc (f a) (f b)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.invFunOn f (Set.Icc a b)) (Set.Ioo (f a) (f b))) ∧
      (∀ (a b : ℝ) (f : ℝ → ℝ), a < b →
        ContinuousOn f (Set.Icc a b) → ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo a b) →
        (∀ x ∈ Set.Ioo a b, deriv f x < 0) →
        StrictAntiOn f (Set.Icc a b) ∧ Set.BijOn f (Set.Icc a b) (Set.Icc (f b) (f a)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.invFunOn f (Set.Icc a b)) (Set.Ioo (f b) (f a))) := by
    have symmStep_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
    have symmStep_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x; unfold symmStep
      have h1 := Real.smoothTransition.nonneg x
      have h2 := Real.smoothTransition.le_one x
      have h3 := Real.smoothTransition.nonneg (1 - x)
      have h4 := Real.smoothTransition.le_one (1 - x)
      constructor <;> linarith
    have symmStep_of_nonpos : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx; unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx, Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have symmStep_of_one_le : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx; unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have symmStep_pos : ∀ x : ℝ, 0 < x → 0 < symmStep x := by
      intro x hx; unfold symmStep
      have h1 : 0 < Real.smoothTransition x := Real.smoothTransition.pos_of_pos hx
      have h2 : Real.smoothTransition (1 - x) ≤ 1 := Real.smoothTransition.le_one (1 - x)
      linarith
    have symmStep_symm : ∀ x : ℝ, symmStep x + symmStep (1 - x) = 1 := by
      intro x; unfold symmStep; rw [show 1 - (1 - x) = x by ring]; ring
    let g_trap : ℝ → ℝ := fun t => symmStep (8 * t) * symmStep (8 * (1 - t))
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g_trap := by
      refine (symmStep_sm.comp (contDiff_const.mul contDiff_id)).mul ?_
      exact symmStep_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
    have hg_cont : Continuous g_trap := hg_sm.continuous
    have rbgTrap_hasDerivAt : ∀ x : ℝ, HasDerivAt rbgTrap ((8 / 7 : ℝ) * g_trap x) x := by
      intro x; unfold rbgTrap
      have hI : HasDerivAt (fun y => intervalIntegral g_trap 0 y MeasureTheory.volume) (g_trap x) x :=
        intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable 0 x)
          (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
          hg_cont.continuousAt
      exact hI.const_mul (8 / 7 : ℝ)
    have rbgTrap_deriv : ∀ x : ℝ, deriv rbgTrap x = (8 / 7 : ℝ) * g_trap x :=
      fun x => (rbgTrap_hasDerivAt x).deriv
    have rbgTrap_diff : Differentiable ℝ rbgTrap :=
      fun x => (rbgTrap_hasDerivAt x).differentiableAt
    have rbgTrap_sm : ContDiff ℝ (⊤ : ℕ∞) rbgTrap := by
      rw [contDiff_infty]
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, contDiff_zero]; exact rbgTrap_diff.continuous
      | succ k _ =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨rbgTrap_diff, by simp, ?_⟩
        have hd_eq : deriv rbgTrap = fun x => (8 / 7 : ℝ) * g_trap x := funext rbgTrap_deriv
        rw [hd_eq]
        exact (contDiff_const.mul hg_sm).of_le (by simp)
    have rbgTrap_deriv_nonneg : ∀ x : ℝ, 0 ≤ deriv rbgTrap x := by
      intro x; rw [rbgTrap_deriv]
      have h1 := (symmStep_bounds (8 * x)).1
      have h2 := (symmStep_bounds (8 * (1 - x))).1
      positivity
    have rbgTrap_mono : Monotone rbgTrap :=
      monotone_of_deriv_nonneg rbgTrap_diff rbgTrap_deriv_nonneg
    have rbgTrap_strictMonoOn : StrictMonoOn rbgTrap (Set.Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) rbgTrap_diff.continuous.continuousOn
      intro x hx; rw [interior_Icc] at hx; rw [rbgTrap_deriv]
      have h1 : 0 < symmStep (8 * x) := symmStep_pos (8 * x) (by linarith [hx.1])
      have h2 : 0 < symmStep (8 * (1 - x)) := symmStep_pos (8 * (1 - x)) (by linarith [hx.2])
      positivity
    have rbgTrap_of_nonpos : ∀ x : ℝ, x ≤ 0 → rbgTrap x = 0 := by
      intro x hx; unfold rbgTrap
      have h0 : intervalIntegral g_trap 0 x MeasureTheory.volume = 0 := by
        have hcongr : intervalIntegral g_trap 0 x MeasureTheory.volume =
            intervalIntegral (fun _ => (0 : ℝ)) 0 x MeasureTheory.volume := by
          apply intervalIntegral.integral_congr; intro t ht
          rw [Set.uIcc_of_ge hx] at ht
          show symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
          rw [symmStep_of_nonpos (8 * t) (by linarith [ht.2]), zero_mul]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [h0, mul_zero]
    have rbgTrap_one : rbgTrap 1 = 1 := by
      unfold rbgTrap
      have h_split1 : intervalIntegral g_trap 0 1 MeasureTheory.volume =
          intervalIntegral g_trap 0 (1 / 8) MeasureTheory.volume +
          intervalIntegral g_trap (1 / 8) 1 MeasureTheory.volume :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 (1 / 8))
          (hg_cont.intervalIntegrable (1 / 8) 1)).symm
      have h_split2 : intervalIntegral g_trap (1 / 8) 1 MeasureTheory.volume =
          intervalIntegral g_trap (1 / 8) (7 / 8) MeasureTheory.volume +
          intervalIntegral g_trap (7 / 8) 1 MeasureTheory.volume :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (1 / 8) (7 / 8))
          (hg_cont.intervalIntegrable (7 / 8) 1)).symm
      have hI1 : intervalIntegral g_trap 0 (1 / 8) MeasureTheory.volume =
          intervalIntegral (fun t => symmStep (8 * t)) 0 (1 / 8) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr; intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        show symmStep (8 * t) * symmStep (8 * (1 - t)) = symmStep (8 * t)
        rw [symmStep_of_one_le (8 * (1 - t)) (by linarith [ht.2]), mul_one]
      have hI2 : intervalIntegral g_trap (1 / 8) (7 / 8) MeasureTheory.volume = 3 / 4 := by
        have hc : intervalIntegral g_trap (1 / 8) (7 / 8) MeasureTheory.volume =
            intervalIntegral (fun _ => (1 : ℝ)) (1 / 8) (7 / 8) MeasureTheory.volume := by
          apply intervalIntegral.integral_congr; intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          show symmStep (8 * t) * symmStep (8 * (1 - t)) = 1
          rw [symmStep_of_one_le (8 * t) (by linarith [ht.1]),
              symmStep_of_one_le (8 * (1 - t)) (by linarith [ht.2]), mul_one]
        rw [hc, intervalIntegral.integral_const]; norm_num
      have hI3 : intervalIntegral g_trap (7 / 8) 1 MeasureTheory.volume =
          intervalIntegral (fun t => symmStep (8 * t)) 0 (1 / 8) MeasureTheory.volume := by
        have hc : intervalIntegral g_trap (7 / 8) 1 MeasureTheory.volume =
            intervalIntegral (fun t => (fun u => symmStep (8 * u)) (1 - t)) (7 / 8) 1 MeasureTheory.volume := by
          apply intervalIntegral.integral_congr; intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          show symmStep (8 * t) * symmStep (8 * (1 - t)) = symmStep (8 * (1 - t))
          rw [symmStep_of_one_le (8 * t) (by linarith [ht.1]), one_mul]
        rw [hc, intervalIntegral.integral_comp_sub_left (fun u => symmStep (8 * u)) (1 : ℝ)]; norm_num
      set J := intervalIntegral (fun t => symmStep (8 * t)) 0 (1 / 8) MeasureTheory.volume
      have hJ_sym : J = intervalIntegral (fun t => symmStep (1 - 8 * t)) 0 (1 / 8) MeasureTheory.volume := by
        have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 / 8 : ℝ))
          (fun u => symmStep (8 * u)) (1 / 8 : ℝ)
        rw [show (1 / 8 : ℝ) - 1 / 8 = 0 by ring, show (1 / 8 : ℝ) - 0 = 1 / 8 by ring] at hsub
        change intervalIntegral (fun t => symmStep (8 * t)) 0 (1 / 8) MeasureTheory.volume = _
        rw [← hsub]
        apply intervalIntegral.integral_congr; intro t _
        show symmStep (8 * (1 / 8 - t)) = symmStep (1 - 8 * t); ring_nf
      have h2J : J + J = 1 / 8 := by
        nth_rw 2 [hJ_sym]
        have hInt1 : IntervalIntegrable (fun t => symmStep (8 * t)) MeasureTheory.volume 0 (1 / 8) :=
          (symmStep_sm.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (1 / 8)
        have hInt2 : IntervalIntegrable (fun t => symmStep (1 - 8 * t)) MeasureTheory.volume 0 (1 / 8) :=
          (symmStep_sm.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable 0 (1 / 8)
        rw [← intervalIntegral.integral_add hInt1 hInt2]
        have hc : intervalIntegral (fun t => symmStep (8 * t) + symmStep (1 - 8 * t)) 0 (1 / 8) MeasureTheory.volume =
            intervalIntegral (fun _ => (1 : ℝ)) 0 (1 / 8) MeasureTheory.volume := by
          apply intervalIntegral.integral_congr; intro t _; exact symmStep_symm (8 * t)
        rw [hc, intervalIntegral.integral_const]; norm_num
      change (8 / 7 : ℝ) * intervalIntegral g_trap 0 1 MeasureTheory.volume = 1
      rw [h_split1, h_split2, hI1, hI2, hI3]; linarith
    have rbgTrap_of_one_le : ∀ x : ℝ, 1 ≤ x → rbgTrap x = 1 := by
      intro x hx; unfold rbgTrap
      have h_split : intervalIntegral g_trap 0 x MeasureTheory.volume =
          intervalIntegral g_trap 0 1 MeasureTheory.volume +
          intervalIntegral g_trap 1 x MeasureTheory.volume :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 1)
          (hg_cont.intervalIntegrable 1 x)).symm
      have h_tail : intervalIntegral g_trap 1 x MeasureTheory.volume = 0 := by
        have hc : intervalIntegral g_trap 1 x MeasureTheory.volume =
            intervalIntegral (fun _ => (0 : ℝ)) 1 x MeasureTheory.volume := by
          apply intervalIntegral.integral_congr; intro t ht
          rw [Set.uIcc_of_le hx] at ht
          show symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
          rw [symmStep_of_nonpos (8 * (1 - t)) (by linarith [ht.1]), mul_zero]
        rw [hc, intervalIntegral.integral_zero]
      change (8 / 7 : ℝ) * intervalIntegral g_trap 0 x MeasureTheory.volume = 1
      rw [h_split, h_tail, add_zero]; exact rbgTrap_one
    have rbgTrap_bounds : ∀ x : ℝ, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1 := by
      intro x; constructor
      · by_cases hx : x ≤ 0
        · rw [rbgTrap_of_nonpos x hx]
        · calc (0 : ℝ) = rbgTrap 0 := (rbgTrap_of_nonpos 0 le_rfl).symm
            _ ≤ rbgTrap x := rbgTrap_mono (lt_of_not_ge hx).le
      · by_cases hx : 1 ≤ x
        · rw [rbgTrap_of_one_le x hx]
        · calc rbgTrap x ≤ rbgTrap 1 := rbgTrap_mono (lt_of_not_ge hx).le
            _ = 1 := rbgTrap_one
    have waistCap_den_ge : ∀ φ : ℝ,
        let s2 := (Real.sin φ) ^ 2
        let w := rbgTrap ((s2 - 1 / 2) / (1 / 4))
        1 / 2 ≤ (1 - w) + w * s2 := by
      intro φ; dsimp only
      set s2 := (Real.sin φ) ^ 2
      set w := rbgTrap ((s2 - 1 / 2) / (1 / 4))
      have hw : 0 ≤ w ∧ w ≤ 1 := rbgTrap_bounds ((s2 - 1 / 2) / (1 / 4))
      by_cases hs : s2 ≤ 1 / 2
      · have hw0 : w = 0 := rbgTrap_of_nonpos _ (by linarith)
        rw [hw0]; norm_num
      · have hs' : 1 / 2 < s2 := lt_of_not_ge hs; nlinarith [hw.1, hw.2]
    have waistCap_sm : ContDiff ℝ (⊤ : ℕ∞) rbgWaistCap := by
      rw [contDiff_iff_contDiffAt]; intro φ; unfold rbgWaistCap
      have hs2 : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => (Real.sin α) ^ 2) := Real.contDiff_sin.pow 2
      have hw_sm : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => rbgTrap (((Real.sin α) ^ 2 - 1 / 2) / (1 / 4))) :=
        rbgTrap_sm.comp ((hs2.sub contDiff_const).div_const (1 / 4))
      have hden_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun α : ℝ => (1 - rbgTrap (((Real.sin α) ^ 2 - 1 / 2) / (1 / 4))) +
            rbgTrap (((Real.sin α) ^ 2 - 1 / 2) / (1 / 4)) * (Real.sin α) ^ 2) :=
        (contDiff_const.sub hw_sm).add (hw_sm.mul hs2)
      have hden_pos : 0 < (1 - rbgTrap (((Real.sin φ) ^ 2 - 1 / 2) / (1 / 4))) +
          rbgTrap (((Real.sin φ) ^ 2 - 1 / 2) / (1 / 4)) * (Real.sin φ) ^ 2 := by
        linarith [waistCap_den_ge φ]
      exact contDiffAt_const.div (hden_sm.contDiffAt.sqrt hden_pos.ne') (Real.sqrt_pos.mpr hden_pos).ne'
    have waistCap_sin_sq_eq : ∀ α β : ℝ, (Real.sin α) ^ 2 = (Real.sin β) ^ 2 →
        rbgWaistCap α = rbgWaistCap β := by
      intro α β h; unfold rbgWaistCap; dsimp only; rw [h]
    have waistCap_pi_sub : ∀ φ : ℝ, rbgWaistCap (Real.pi - φ) = rbgWaistCap φ :=
      fun φ => waistCap_sin_sq_eq _ _ (by rw [Real.sin_pi_sub])
    have waistCap_pos : ∀ φ : ℝ, 0 < rbgWaistCap φ := by
      intro φ; unfold rbgWaistCap; dsimp only
      exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [waistCap_den_ge φ]))
    have waistCap_top : ∀ φ : ℝ, 3 / 4 ≤ (Real.sin φ) ^ 2 →
        rbgWaistCap φ = (3 / 4 : ℝ) / |Real.sin φ| := by
      intro φ h; unfold rbgWaistCap; dsimp only
      rw [rbgTrap_of_one_le _ (by linarith : 1 ≤ ((Real.sin φ) ^ 2 - 1 / 2) / (1 / 4))]
      ring_nf; rw [Real.sqrt_sq_eq_abs]
    have pos_sqrt_div : ∀ {a b : ℝ}, 0 < a →
        a * Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) := by
      intro a b ha; have ha_ne : a ≠ 0 := ha.ne'
      calc a * Real.sqrt (1 + (b / a) ^ 2)
          = Real.sqrt (a ^ 2) * Real.sqrt (1 + (b / a) ^ 2) := by rw [Real.sqrt_sq ha.le]
        _ = Real.sqrt (a ^ 2 * (1 + (b / a) ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
        _ = Real.sqrt (a ^ 2 + b ^ 2) := by congr 1; field_simp
    have polarAngle_props : ∀ z : ℝ × ℝ, z ≠ (0, 0) →
        0 < polarRadius z ∧
        Real.cos (polarAngle z) = z.1 / polarRadius z ∧
        Real.sin (polarAngle z) = z.2 / polarRadius z := by
      intro z hz
      have hsq_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        by_contra hle
        have hz1 : z.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg z.1))
        have hz2 : z.2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg z.2))
        exact hz (Prod.ext hz1 hz2)
      have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hsq_pos
      refine ⟨hr_pos, ?_⟩
      unfold polarRadius at hr_pos ⊢; unfold polarAngle
      by_cases h1 : 0 < z.1
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), Real.cos_arctan, Real.sin_arctan]
        have hmul := pos_sqrt_div (b := z.2) h1
        have hden_ne : Real.sqrt (1 + (z.2 / z.1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        exact ⟨by rw [div_eq_div_iff hden_ne hr_pos.ne']; linarith, by rw [div_div, hmul]⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
        by_cases h2 : 0 < z.2
        · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h), Real.cos_pi_div_two_sub,
              Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
          have hmul : z.2 * Real.sqrt (1 + (z.1 / z.2) ^ 2) = Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
            rw [pos_sqrt_div (b := z.1) h2, add_comm]
          have hden_ne : Real.sqrt (1 + (z.1 / z.2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          exact ⟨by rw [div_div, hmul], by rw [div_eq_div_iff hden_ne hr_pos.ne']; linarith⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
          by_cases h3 : z.1 < 0
          · rw [ite_eq_left_iff.mpr (fun h => absurd h3 h),
                add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
            have hmul : (-z.1) * Real.sqrt (1 + (z.2 / z.1) ^ 2) = Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
              have := pos_sqrt_div (a := -z.1) (b := -z.2) (neg_pos.mpr h3)
              rw [neg_div_neg_eq, neg_sq, neg_sq] at this; exact this
            have hden_ne : Real.sqrt (1 + (z.2 / z.1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            refine ⟨by rw [← neg_div, div_eq_div_iff hden_ne hr_pos.ne']; linarith, ?_⟩
            rw [div_div, ← neg_div, div_eq_div_iff (mul_ne_zero h3.ne hden_ne) hr_pos.ne']
            calc -(z.2) * Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
                = -(z.2 * ((-z.1) * Real.sqrt (1 + (z.2 / z.1) ^ 2))) := by rw [hmul]; ring
              _ = z.2 * (z.1 * Real.sqrt (1 + (z.2 / z.1) ^ 2)) := by ring
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h3)]
            have hz1 : z.1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
            have hz2_lt : z.2 < 0 :=
              (lt_or_eq_of_le (not_lt.mp h2)).resolve_right (fun heq => hz (Prod.ext hz1 heq))
            have hr_eq : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = -z.2 := by
              rw [hz1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hz2_lt]
            rw [hr_eq, hz1, zero_div, Real.arctan_zero, sub_zero,
                Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
            exact ⟨by simp, (div_neg_self hz2_lt.ne).symm⟩
    have polarAngle_scale : ∀ (t : ℝ) (z : ℝ × ℝ), 0 < t →
        polarAngle (t * z.1, t * z.2) = polarAngle z := by
      intro t z ht; unfold polarAngle
      have hneg_iff : ∀ a : ℝ, (t * a < 0) ↔ (a < 0) :=
        fun a => ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg ht h⟩
      simp only [mul_pos_iff_of_pos_left ht, hneg_iff, mul_div_mul_left _ _ ht.ne']
    have mdbLift_pos_y : ∀ w : ℝ × ℝ, 0 < w.2 →
        mdbLiftPosX w = Real.pi / 2 - Real.arctan (w.1 / w.2) := by
      intro w hw; dsimp only [mdbLiftPosX]; unfold polarAngle
      rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]; dsimp only; rw [neg_div, Real.arctan_neg]; ring
    have mdbLift_neg_x : ∀ w : ℝ × ℝ, w.1 < 0 →
        mdbLiftPosX w = Real.pi + Real.arctan (w.2 / w.1) := by
      intro w hw1; dsimp only [mdbLiftPosX]; unfold polarAngle; dsimp only
      by_cases hw2 : 0 < w.2
      · rw [ite_eq_left_iff.mpr (fun h => absurd hw2 h)]
        have hinv := Real.arctan_inv_of_pos (div_pos hw2 (neg_pos.mpr hw1))
        rw [inv_div] at hinv; rw [hinv, div_neg, Real.arctan_neg]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hw2),
            ite_eq_left_iff.mpr (fun h => absurd (neg_pos.mpr hw1) h), div_neg, Real.arctan_neg]; ring
    have mdbLift_neg_y : ∀ w : ℝ × ℝ, w.2 < 0 →
        mdbLiftPosX w = 3 * Real.pi / 2 - Real.arctan (w.1 / w.2) := by
      intro w hw2; dsimp only [mdbLiftPosX]; unfold polarAngle; dsimp only
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hw2.le))]
      by_cases hw1 : 0 < -w.1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hw1 h)]
        have hinv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hw1 hw2)
        rw [inv_div] at hinv; rw [hinv, neg_div, Real.arctan_neg]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hw1),
            ite_eq_left_iff.mpr (fun h => absurd hw2 h), neg_div, Real.arctan_neg]; ring
    have mdbLift_refl_y : ∀ a b : ℝ, 0 < b →
        mdbLiftPosX (a, -b) = 2 * Real.pi - mdbLiftPosX (a, b) := by
      intro a b hb
      rw [mdbLift_neg_y (a, -b) (neg_lt_zero.mpr hb), mdbLift_pos_y (a, b) hb]
      dsimp only; rw [div_neg, Real.arctan_neg]; ring
    have mdbLift_props : ∀ z : ℝ × ℝ, ¬ (0 ≤ z.1 ∧ z.2 = 0) →
        mdbLiftPosX z ∈ Set.Ioo 0 (2 * Real.pi) ∧
        Real.cos (mdbLiftPosX z) = z.1 / polarRadius z ∧
        Real.sin (mdbLiftPosX z) = z.2 / polarRadius z ∧
        ContDiffAt ℝ (⊤ : ℕ∞) mdbLiftPosX z := by
      intro z hz
      have hzne : (z.2, -z.1) ≠ (0, 0) := fun h0 =>
        hz ⟨by linarith [congrArg Prod.snd h0], congrArg Prod.fst h0⟩
      have hp := polarAngle_props (z.2, -z.1) hzne
      have hrad : polarRadius (z.2, -z.1) = polarRadius z := by
        unfold polarRadius; dsimp only; ring_nf
      have h_rewrite : mdbLiftPosX z = Real.pi / 2 - (-polarAngle (z.2, -z.1)) := by
        dsimp only [mdbLiftPosX]; ring
      have hcos : Real.cos (mdbLiftPosX z) = z.1 / polarRadius z := by
        rw [h_rewrite, Real.cos_pi_div_two_sub, Real.sin_neg, hp.2.2, hrad]; dsimp only; ring
      have hsin : Real.sin (mdbLiftPosX z) = z.2 / polarRadius z := by
        rw [h_rewrite, Real.sin_pi_div_two_sub, Real.cos_neg, hp.2.1, hrad]
      have h_tri : 0 < z.2 ∨ z.1 < 0 ∨ z.2 < 0 := by
        rcases lt_trichotomy z.2 0 with hlt | heq | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inr (Or.inl (lt_of_not_ge fun hge => hz ⟨hge, heq⟩))
        · exact Or.inl hgt
      have hpi : 0 < Real.pi := Real.pi_pos
      rcases h_tri with hy_pos | hx_neg | hy_neg
      · refine ⟨by rw [mdbLift_pos_y z hy_pos]; exact ⟨by linarith [Real.arctan_lt_pi_div_two (z.1 / z.2)],
            by linarith [Real.neg_pi_div_two_lt_arctan (z.1 / z.2)]⟩, hcos, hsin, ?_⟩
        have hev : mdbLiftPosX =ᶠ[nhds z] fun w : ℝ × ℝ => Real.pi / 2 - Real.arctan (w.1 / w.2) := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy_pos] with w hw
          exact mdbLift_pos_y w hw
        exact (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z
          (contDiffAt_fst.div contDiffAt_snd hy_pos.ne'))).congr_of_eventuallyEq hev
      · refine ⟨by rw [mdbLift_neg_x z hx_neg]; exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (z.2 / z.1)],
            by linarith [Real.arctan_lt_pi_div_two (z.2 / z.1)]⟩, hcos, hsin, ?_⟩
        have hev : mdbLiftPosX =ᶠ[nhds z] fun w : ℝ × ℝ => Real.pi + Real.arctan (w.2 / w.1) := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx_neg] with w hw
          exact mdbLift_neg_x w hw
        exact (contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp z
          (contDiffAt_snd.div contDiffAt_fst hx_neg.ne))).congr_of_eventuallyEq hev
      · refine ⟨by rw [mdbLift_neg_y z hy_neg]; exact ⟨by linarith [Real.arctan_lt_pi_div_two (z.1 / z.2)],
            by linarith [Real.neg_pi_div_two_lt_arctan (z.1 / z.2)]⟩, hcos, hsin, ?_⟩
        have hev : mdbLiftPosX =ᶠ[nhds z] fun w : ℝ × ℝ => 3 * Real.pi / 2 - Real.arctan (w.1 / w.2) := by
          filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hy_neg] with w hw
          exact mdbLift_neg_y w hw
        exact (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z
          (contDiffAt_fst.div contDiffAt_snd hy_neg.ne))).congr_of_eventuallyEq hev
    have mdbLift_hasDerivAt : ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ),
        DifferentiableAt ℝ γ t → ¬ (0 ≤ (γ t).1 ∧ (γ t).2 = 0) →
        HasDerivAt (mdbLiftPosX ∘ γ)
          (((γ t).1 * (deriv γ t).2 - (γ t).2 * (deriv γ t).1) / ((γ t).1 ^ 2 + (γ t).2 ^ 2)) t := by
      intro γ t hγ hcut
      have hd1 : HasDerivAt (fun s => (γ s).1) (deriv γ t).1 t :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hγ.hasDerivAt
      have hd2 : HasDerivAt (fun s => (γ s).2) (deriv γ t).2 t :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hγ.hasDerivAt
      have h_tri : 0 < (γ t).2 ∨ (γ t).1 < 0 ∨ (γ t).2 < 0 := by
        rcases lt_trichotomy (γ t).2 0 with hlt | heq | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inr (Or.inl (lt_of_not_ge fun hge => hcut ⟨hge, heq⟩))
        · exact Or.inl hgt
      have hsq_pos : 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 := by
        rcases h_tri with h | h | h
        · linarith [sq_nonneg (γ t).1, sq_pos_of_pos h]
        · linarith [sq_pos_of_neg h, sq_nonneg (γ t).2]
        · linarith [sq_nonneg (γ t).1, sq_pos_of_neg h]
      rcases h_tri with hy_pos | hx_neg | hy_neg
      · have hev : (mdbLiftPosX ∘ γ) =ᶠ[nhds t] fun s => Real.pi / 2 - Real.arctan ((γ s).1 / (γ s).2) := by
          filter_upwards [hγ.continuousAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hy_pos)] with s hs
          exact mdbLift_pos_y (γ s) hs
        refine (((hasDerivAt_const t (Real.pi / 2)).sub
          ((Real.hasDerivAt_arctan ((γ t).1 / (γ t).2)).comp t (hd1.div hd2 hy_pos.ne'))).congr_of_eventuallyEq hev).congr_deriv ?_
        have hy_ne : (γ t).2 ≠ 0 := hy_pos.ne'; have hsq_ne := hsq_pos.ne'; field_simp; ring
      · have hev : (mdbLiftPosX ∘ γ) =ᶠ[nhds t] fun s => Real.pi + Real.arctan ((γ s).2 / (γ s).1) := by
          filter_upwards [hγ.continuousAt ((isOpen_lt continuous_fst continuous_const).mem_nhds hx_neg)] with s hs
          exact mdbLift_neg_x (γ s) hs
        refine (((hasDerivAt_const t Real.pi).add
          ((Real.hasDerivAt_arctan ((γ t).2 / (γ t).1)).comp t (hd2.div hd1 hx_neg.ne))).congr_of_eventuallyEq hev).congr_deriv ?_
        have hx_ne : (γ t).1 ≠ 0 := hx_neg.ne; have hsq_ne := hsq_pos.ne'; field_simp; ring
      · have hev : (mdbLiftPosX ∘ γ) =ᶠ[nhds t] fun s => 3 * Real.pi / 2 - Real.arctan ((γ s).1 / (γ s).2) := by
          filter_upwards [hγ.continuousAt ((isOpen_lt continuous_snd continuous_const).mem_nhds hy_neg)] with s hs
          exact mdbLift_neg_y (γ s) hs
        refine (((hasDerivAt_const t (3 * Real.pi / 2)).sub
          ((Real.hasDerivAt_arctan ((γ t).1 / (γ t).2)).comp t (hd1.div hd2 hy_neg.ne))).congr_of_eventuallyEq hev).congr_deriv ?_
        have hy_ne : (γ t).2 ≠ 0 := hy_neg.ne; have hsq_ne := hsq_pos.ne'; field_simp; ring
    have ift_mono : ∀ (a b : ℝ) (f : ℝ → ℝ), a < b →
        ContinuousOn f (Set.Icc a b) → ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo a b) →
        (∀ x ∈ Set.Ioo a b, 0 < deriv f x) →
        StrictMonoOn f (Set.Icc a b) ∧ Set.BijOn f (Set.Icc a b) (Set.Icc (f a) (f b)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.invFunOn f (Set.Icc a b)) (Set.Ioo (f a) (f b)) := by
      intro a b f hab hf_cont hf_sm hf_pos
      have hMono : StrictMonoOn f (Set.Icc a b) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc a b) hf_cont
        intro x hx; rw [interior_Icc] at hx; exact hf_pos x hx
      have hBij : Set.BijOn f (Set.Icc a b) (Set.Icc (f a) (f b)) := by
        refine ⟨fun x hx => ⟨hMono.monotoneOn (Set.left_mem_Icc.mpr hab.le) hx hx.1,
          hMono.monotoneOn hx (Set.right_mem_Icc.mpr hab.le) hx.2⟩, hMono.injOn,
          intermediate_value_Icc hab.le hf_cont⟩
      refine ⟨hMono, hBij, ?_⟩
      rw [isOpen_Ioo.contDiffOn_iff]; intro y hy
      have hy_icc : y ∈ Set.Icc (f a) (f b) := ⟨hy.1.le, hy.2.le⟩
      have hInv := hBij.invOn_invFunOn
      set x := Function.invFunOn f (Set.Icc a b) y
      have hx_icc : x ∈ Set.Icc a b := Function.invFunOn_mem (hBij.surjOn hy_icc)
      have hfx : f x = y := hInv.2 hy_icc
      have hx_ioo : x ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hx_icc.1 (fun h_eq => by rw [h_eq] at hy; exact hy.1.ne hfx),
         lt_of_le_of_ne hx_icc.2 (fun h_eq => by rw [← h_eq] at hy; exact hy.2.ne' hfx)⟩
      have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf_sm.contDiffAt (isOpen_Ioo.mem_nhds hx_ioo)
      have hd_ne : deriv f x ≠ 0 := (hf_pos x hx_ioo).ne'
      have hd_at : HasDerivAt f (deriv f x) x := (hf_at.differentiableAt (by simp)).hasDerivAt
      let L_fwd : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv f x)
      let L_inv : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv f x)⁻¹
      let e_lin : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse L_fwd L_inv
        (fun v => by simp [L_fwd, L_inv, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hd_ne])
        (fun v => by simp [L_fwd, L_inv, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hd_ne])
      have hfd_at : HasFDerivAt f (e_lin : ℝ →L[ℝ] ℝ) x := hd_at.hasFDerivAt
      let φ := ContDiffAt.toOpenPartialHomeomorph f hf_at hfd_at (by simp)
      have hx_src : x ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hf_at hfd_at (by simp)
      have hφ_coe : (φ : ℝ → ℝ) = f := ContDiffAt.toOpenPartialHomeomorph_coe hf_at hfd_at (by simp)
      have hy_tgt : y ∈ φ.target := by rw [← hfx, ← hφ_coe]; exact φ.map_source hx_src
      have hsymm_x : φ.symm y = x := by rw [← hfx, ← hφ_coe]; exact φ.left_inv hx_src
      have hsymm_sm : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm y :=
        φ.contDiffAt_symm hy_tgt (by rw [hsymm_x, hφ_coe]; exact hfd_at) (by rw [hsymm_x, hφ_coe]; exact hf_at)
      have hV_open : IsOpen (φ '' (Set.Ioo a b ∩ φ.source)) :=
        φ.isOpen_image_of_subset_source (isOpen_Ioo.inter φ.open_source) Set.inter_subset_right
      have hy_V : y ∈ φ '' (Set.Ioo a b ∩ φ.source) := ⟨x, ⟨hx_ioo, hx_src⟩, by rw [hφ_coe, hfx]⟩
      have hev : Function.invFunOn f (Set.Icc a b) =ᶠ[nhds y] φ.symm := by
        filter_upwards [hV_open.mem_nhds hy_V] with z hz
        rcases hz with ⟨u, ⟨hu_ioo, hu_src⟩, rfl⟩
        rw [φ.left_inv hu_src, hφ_coe]; exact hInv.1 ⟨hu_ioo.1.le, hu_ioo.2.le⟩
      exact hsymm_sm.congr_of_eventuallyEq hev
    have ift_anti : ∀ (a b : ℝ) (f : ℝ → ℝ), a < b →
        ContinuousOn f (Set.Icc a b) → ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo a b) →
        (∀ x ∈ Set.Ioo a b, deriv f x < 0) →
        StrictAntiOn f (Set.Icc a b) ∧ Set.BijOn f (Set.Icc a b) (Set.Icc (f b) (f a)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.invFunOn f (Set.Icc a b)) (Set.Ioo (f b) (f a)) := by
      intro a b f hab hf_cont hf_sm hf_neg
      have h_neg := ift_mono a b (fun x => -f x) hab hf_cont.neg hf_sm.neg (fun x hx => by
        have hdf : HasDerivAt (fun t => -f t) (-deriv f x) x :=
          ((hf_sm.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt.neg
        rw [hdf.deriv]; linarith [hf_neg x hx])
      have hAnti : StrictAntiOn f (Set.Icc a b) := fun x hx y hy hxy => neg_lt_neg_iff.mp (h_neg.1 hx hy hxy)
      have hBij : Set.BijOn f (Set.Icc a b) (Set.Icc (f b) (f a)) :=
        ⟨fun x hx => ⟨hAnti.antitoneOn hx (Set.right_mem_Icc.mpr hab.le) hx.2,
          hAnti.antitoneOn (Set.left_mem_Icc.mpr hab.le) hx hx.1⟩,
          hAnti.injOn, intermediate_value_Icc' hab.le hf_cont⟩
      refine ⟨hAnti, hBij, ?_⟩
      have h_sm_comp : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => Function.invFunOn (fun x => -f x) (Set.Icc a b) (-y)) (Set.Ioo (f b) (f a)) :=
        h_neg.2.2.comp contDiff_neg.contDiffOn (fun y hy => ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩)
      refine h_sm_comp.congr (fun y hy => ?_)
      have hy_icc : y ∈ Set.Icc (f b) (f a) := ⟨hy.1.le, hy.2.le⟩
      set x := Function.invFunOn f (Set.Icc a b) y
      have hx_icc : x ∈ Set.Icc a b := Function.invFunOn_mem (hBij.surjOn hy_icc)
      have hfx : f x = y := hBij.invOn_invFunOn.2 hy_icc
      have h_inv_neg := h_neg.2.1.invOn_invFunOn.1 hx_icc
      dsimp only at h_inv_neg ⊢; rw [← hfx, h_inv_neg]
    exact ⟨symmStep_of_nonpos, rbgTrap_sm, rbgTrap_deriv, rbgTrap_deriv_nonneg,
      rbgTrap_strictMonoOn, rbgTrap_of_nonpos, rbgTrap_of_one_le, rbgTrap_bounds,
      waistCap_sm, waistCap_sin_sq_eq, waistCap_pi_sub, waistCap_pos, waistCap_top,
      polarAngle_props, polarAngle_scale,
      mdbLift_pos_y, mdbLift_neg_x, mdbLift_neg_y, mdbLift_refl_y,
      mdbLift_props, mdbLift_hasDerivAt, ift_mono, ift_anti⟩
  rcases hBlock1 with ⟨symmStep_of_nonpos, rbgTrap_sm, rbgTrap_deriv, rbgTrap_deriv_nonneg,
    rbgTrap_strictMonoOn, rbgTrap_of_nonpos, rbgTrap_of_one_le, rbgTrap_bounds,
    waistCap_sm, waistCap_sin_sq_eq, waistCap_pi_sub, waistCap_pos, waistCap_top,
    polarAngle_props, polarAngle_scale,
    mdbLift_pos_y, mdbLift_neg_x, mdbLift_neg_y, mdbLift_refl_y,
    mdbLift_props, mdbLift_hasDerivAt, ift_mono, ift_anti⟩

  
  
  
  have hBlock2 :
      IsGlobalPosDiffeo2 mdbPhiDB ∧
      (∃ Φ_inv : ℝ × ℝ → ℝ × ℝ, Continuous Φ_inv ∧
        Function.LeftInverse Φ_inv mdbPhiDB ∧ Function.RightInverse Φ_inv mdbPhiDB) ∧
      (∀ z : ℝ × ℝ, (25 / 12 : ℝ) * |z.2| ≤ |(mdbPhiDB z).2| ∧
        (z.2 ≠ 0 → (25 / 12 : ℝ) * |z.2| < |(mdbPhiDB z).2|)) ∧
      (∀ z : ℝ × ℝ, 0 < z.2 → 0 < (mdbPhiDB z).2) ∧
      (∀ x y : ℝ,
        mdbPhiDB (-x, y) = (-(mdbPhiDB (x, y)).1, (mdbPhiDB (x, y)).2) ∧
        mdbPhiDB (x, -y) = ((mdbPhiDB (x, y)).1, -(mdbPhiDB (x, y)).2)) ∧
      (∀ U : ℝ, 25 / 12 < mdbScaleU U ∧ mdbScaleU U < 10 / 3) ∧
      StrictMonoOn mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6)) ∧
      Set.BijOn mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6)) (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) ∧
      mdbUBdry 0 = 3 / 8 ∧
      2 < mdbUBdry (Real.sqrt 13 / 6) ∧
      (27 / 20 : ℝ) < mdbUBdry (9 / 25) ∧
      mdbYBdry (19 / 20) < 15 / 56 ∧
      (1 / 3 : ℝ) < mdbYBdry (5 / 4) ∧
      mdbYBdry (27 / 20) < 9 / 25 ∧
      (0 < mdbTheta1920 ∧ mdbTheta1920 < mdbTheta2120 ∧ mdbTheta2120 < Real.pi / 6) ∧
      (∀ y ∈ Set.Icc (mdbYBdry (19 / 20)) (mdbYBdry (5 / 4)),
        mdbPhiDB (Real.sqrt (9 / 16 - y ^ 2), y) = (mdbUBdry y, 3 / 4)) ∧
      (∀ x y : ℝ, 19 / 20 ≤ |x| → |x| ≤ 5 / 4 → |y| = 3 / 4 →
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = (x, y)) ∧
      (∀ z ∈ rbgClosedDisk2 (3 / 4),
        let p := mdbPhiDB z
        (19 / 20 ≤ |p.1| → 3 / 4 ≤ |p.2|) ∧ (5 / 4 < |p.1| → 3 / 4 < |p.2|)) ∧
      (∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 →
        let p := mdbPhiDB z
        (|p.2| ≤ 3 / 4 → |z.2| ≤ mdbYBdry (5 / 4) ∧ (19 / 20 ≤ |p.1| → |p.2| = 3 / 4)) ∧
        (p.2 ≤ -3 / 4 → z.2 ≤ -mdbYBdry (19 / 20))) ∧
      (∀ z : ℝ × ℝ,
        ((|(mdbPhiDB z).2| ≤ 3 / 4 ∧ (mdbPhiDB z).1 = 0) → z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2) ∧
        ((|(mdbPhiDB z).2| = 3 / 4 ∧ |(mdbPhiDB z).1| < 19 / 20) → z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2) ∧
        (mdbPhiDB z = (0, -1) → z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2) ∧
        (mdbPhiDB z = (1, 0) → (3 / 4 : ℝ) ^ 2 < z.1 ^ 2 + z.2 ^ 2) ∧
        ((mdbPhiDB z).1 ^ 2 + ((mdbPhiDB z).2 + 1) ^ 2 = 20 ^ 2 → (3 / 4 : ℝ) ^ 2 < z.1 ^ 2 + z.2 ^ 2)) := by
    clear symmStep_of_nonpos rbgTrap_deriv waistCap_sm waistCap_sin_sq_eq waistCap_pi_sub
      waistCap_pos waistCap_top polarAngle_props polarAngle_scale
      mdbLift_pos_y mdbLift_neg_x mdbLift_neg_y mdbLift_refl_y mdbLift_props mdbLift_hasDerivAt ift_anti
    have convex_strict : ∀ (w a b lo hi : ℝ),
        0 ≤ w → w ≤ 1 → lo < a → a < hi → lo < b → b < hi →
        lo < (1 - w) * a + w * b ∧ (1 - w) * a + w * b < hi := by
      intro w a b lo hi hw0 hw1 ha1 ha2 hb1 hb2
      by_cases hw_eq : w = 0
      · subst hw_eq; exact ⟨by linarith, by linarith⟩
      · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw_eq)
        have h1_lo := mul_le_mul_of_nonneg_left ha1.le (sub_nonneg.mpr hw1)
        have h2_lo := mul_lt_mul_of_pos_left hb1 hw_pos
        have h1_hi := mul_le_mul_of_nonneg_left ha2.le (sub_nonneg.mpr hw1)
        have h2_hi := mul_lt_mul_of_pos_left hb2 hw_pos
        exact ⟨by linarith, by linarith⟩
    have h_top_pos : 0 < Real.sqrt 13 / 6 := by positivity
    have h_top_sq : (Real.sqrt 13 / 6) ^ 2 = 13 / 36 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hUB_cont : Continuous mdbUBdry := by
      unfold mdbUBdry
      exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).mul
        ((continuous_const.sub (continuous_id.pow 2)).sqrt)
    have hUB_sm : ContDiffOn ℝ (⊤ : ℕ∞) mdbUBdry (Set.Ioo 0 (Real.sqrt 13 / 6)) := by
      rw [isOpen_Ioo.contDiffOn_iff]; intro y hy; unfold mdbUBdry
      have hy_sq : y ^ 2 < 13 / 36 := by
        have : y ^ 2 < (Real.sqrt 13 / 6) ^ 2 := sq_lt_sq' (by linarith [hy.1, hy.2]) hy.2
        rwa [h_top_sq] at this
      have hrad_pos : 0 < 9 / 16 - y ^ 2 := by linarith
      exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))).mul
        ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hrad_pos.ne')
    have hUB_deriv_pos : ∀ y ∈ Set.Ioo 0 (Real.sqrt 13 / 6), 0 < deriv mdbUBdry y := by
      intro y hy
      have hy_sq : y ^ 2 < 13 / 36 := by
        have : y ^ 2 < (Real.sqrt 13 / 6) ^ 2 := sq_lt_sq' (by linarith [hy.1, hy.2]) hy.2
        rwa [h_top_sq] at this
      have hrad_pos : 0 < 9 / 16 - y ^ 2 := by linarith
      set S := Real.sqrt (9 / 16 - y ^ 2)
      have hsqrt_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
      have hsq_rad : S ^ 2 = 9 / 16 - y ^ 2 := Real.sq_sqrt hrad_pos.le
      have hne : S ≠ 0 := hsqrt_pos.ne'
      have hd1 : HasDerivAt (fun t : ℝ => 1 / 2 + 12 * t ^ 2) (24 * y) y := by
        refine ((hasDerivAt_const y (1 / 2 : ℝ)).add (((hasDerivAt_id' y).pow 2).const_mul 12)).congr_deriv ?_; ring
      have hd2_in : HasDerivAt (fun t : ℝ => 9 / 16 - t ^ 2) (-(2 * y)) y := by
        refine ((hasDerivAt_const y (9 / 16 : ℝ)).sub ((hasDerivAt_id' y).pow 2)).congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (9 / 16 - t ^ 2)) (-(2 * y) / (2 * S)) y :=
        hd2_in.sqrt hrad_pos.ne'
      have hd : HasDerivAt mdbUBdry (y * (13 - 36 * y ^ 2) / S) y := by
        unfold mdbUBdry; refine (hd1.mul hd2).congr_deriv ?_
        have hcancel : (-(2 * y) / (2 * S)) * S = -y := by
          calc (-(2 * y) / (2 * S)) * S = ((-y) * (2 * S)) / (2 * S) := by
                rw [div_mul_eq_mul_div]; congr 1; ring
            _ = -y := mul_div_cancel_right₀ (-y) (mul_ne_zero two_ne_zero hne)
        rw [eq_div_iff hne]
        calc (24 * y * S + (1 / 2 + 12 * y ^ 2) * (-(2 * y) / (2 * S))) * S
            = 24 * y * S ^ 2 + (1 / 2 + 12 * y ^ 2) * ((-(2 * y) / (2 * S)) * S) := by ring
          _ = 24 * y * (9 / 16 - y ^ 2) + (1 / 2 + 12 * y ^ 2) * (-y) := by rw [hsq_rad, hcancel]
          _ = y * (13 - 36 * y ^ 2) := by ring
      rw [hd.deriv]
      have h13 : 0 < 13 - 36 * y ^ 2 := by linarith
      have hy0 : 0 < y := hy.1
      positivity
    have hUB_ift := ift_mono 0 (Real.sqrt 13 / 6) mdbUBdry h_top_pos
      hUB_cont.continuousOn hUB_sm hUB_deriv_pos
    have hUB_mono : StrictMonoOn mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6)) := hUB_ift.1
    have hUB0 : mdbUBdry 0 = 3 / 8 := by
      unfold mdbUBdry
      rw [show (9 / 16 - (0 : ℝ) ^ 2) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hUB_top_gt2 : 2 < mdbUBdry (Real.sqrt 13 / 6) := by
      have hnonneg : 0 ≤ mdbUBdry (Real.sqrt 13 / 6) := by unfold mdbUBdry; positivity
      have hsq : 2 ^ 2 < (mdbUBdry (Real.sqrt 13 / 6)) ^ 2 := by
        unfold mdbUBdry; rw [mul_pow, h_top_sq, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    have hUB_bij : Set.BijOn mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6))
        (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := by simpa [hUB0] using hUB_ift.2.1
    have hYB_sm_full : ContDiffOn ℝ (⊤ : ℕ∞) mdbYBdry
        (Set.Ioo (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := by unfold mdbYBdry; simpa [hUB0] using hUB_ift.2.2
    have hYB_sm : ContDiffOn ℝ (⊤ : ℕ∞) mdbYBdry (Set.Ioo (3 / 8) 2) :=
      hYB_sm_full.mono (fun u hu => ⟨hu.1, lt_trans hu.2 hUB_top_gt2⟩)
    have hYB_inv : Set.InvOn mdbYBdry mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6))
        (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := hUB_bij.invOn_invFunOn
    have hYB_mem : ∀ u ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)),
        mdbYBdry u ∈ Set.Icc 0 (Real.sqrt 13 / 6) :=
      fun u hu => Function.invFunOn_mem (hUB_bij.surjOn hu)
    have hYB_mono : StrictMonoOn mdbYBdry (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := by
      intro u₁ hu₁ u₂ hu₂ hlt; by_contra hle
      have h_ub_le := hUB_mono.monotoneOn (hYB_mem u₂ hu₂) (hYB_mem u₁ hu₁) (not_lt.mp hle)
      rw [hYB_inv.2 hu₂, hYB_inv.2 hu₁] at h_ub_le; linarith
    have h_sqrt13_gt : (18 / 5 : ℝ) < Real.sqrt 13 := by
      have hsq : (18 / 5 : ℝ) ^ 2 < (Real.sqrt 13) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 13]
    have ubdry_sq : ∀ y : ℝ, y ^ 2 ≤ 9 / 16 →
        (mdbUBdry y) ^ 2 = (1 / 2 + 12 * y ^ 2) ^ 2 * (9 / 16 - y ^ 2) := by
      intro y hy; unfold mdbUBdry; rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hYB_940 : (9 / 40 : ℝ) < mdbYBdry (4 / 5) := by
      have hy_mem : (9 / 40 : ℝ) ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨by norm_num, by linarith⟩
      have hu_mem : (4 / 5 : ℝ) ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by norm_num, by linarith⟩
      have hub_lt : mdbUBdry (9 / 40) < 4 / 5 := by
        have hsq : (mdbUBdry (9 / 40)) ^ 2 < (4 / 5 : ℝ) ^ 2 := by rw [ubdry_sq (9 / 40) (by norm_num)]; norm_num
        have hnonneg : 0 ≤ mdbUBdry (9 / 40) := by unfold mdbUBdry; positivity
        nlinarith
      calc (9 / 40 : ℝ) = mdbYBdry (mdbUBdry (9 / 40)) := (hYB_inv.1 hy_mem).symm
        _ < mdbYBdry (4 / 5) := hYB_mono (hUB_bij.mapsTo hy_mem) hu_mem hub_lt
    have hYB_1920 : mdbYBdry (19 / 20) < 15 / 56 := by
      have hy_mem : (15 / 56 : ℝ) ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨by norm_num, by linarith⟩
      have hu_mem : (19 / 20 : ℝ) ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by norm_num, by linarith⟩
      have hub_gt : (19 / 20 : ℝ) < mdbUBdry (15 / 56) := by
        have hsq : (19 / 20 : ℝ) ^ 2 < (mdbUBdry (15 / 56)) ^ 2 := by rw [ubdry_sq (15 / 56) (by norm_num)]; norm_num
        have hnonneg : 0 ≤ mdbUBdry (15 / 56) := by unfold mdbUBdry; positivity
        nlinarith
      calc mdbYBdry (19 / 20) < mdbYBdry (mdbUBdry (15 / 56)) := hYB_mono hu_mem (hUB_bij.mapsTo hy_mem) hub_gt
        _ = 15 / 56 := hYB_inv.1 hy_mem
    have hYB_54 : (1 / 3 : ℝ) < mdbYBdry (5 / 4) := by
      have hy_mem : (1 / 3 : ℝ) ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨by norm_num, by linarith⟩
      have hu_mem : (5 / 4 : ℝ) ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by norm_num, by linarith⟩
      have hub_lt : mdbUBdry (1 / 3) < 5 / 4 := by
        have hsq : (mdbUBdry (1 / 3)) ^ 2 < (5 / 4 : ℝ) ^ 2 := by rw [ubdry_sq (1 / 3) (by norm_num)]; norm_num
        have hnonneg : 0 ≤ mdbUBdry (1 / 3) := by unfold mdbUBdry; positivity
        nlinarith
      calc (1 / 3 : ℝ) = mdbYBdry (mdbUBdry (1 / 3)) := (hYB_inv.1 hy_mem).symm
        _ < mdbYBdry (5 / 4) := hYB_mono (hUB_bij.mapsTo hy_mem) hu_mem hub_lt
    have hUB_925_bounds : (27 / 20 : ℝ) < mdbUBdry (9 / 25) ∧ mdbUBdry (9 / 25) < 2 := by
      have hnonneg : 0 ≤ mdbUBdry (9 / 25) := by unfold mdbUBdry; positivity
      have hsq_lo : (27 / 20 : ℝ) ^ 2 < (mdbUBdry (9 / 25)) ^ 2 := by rw [ubdry_sq (9 / 25) (by norm_num)]; norm_num
      have hsq_hi : (mdbUBdry (9 / 25)) ^ 2 < (2 : ℝ) ^ 2 := by rw [ubdry_sq (9 / 25) (by norm_num)]; norm_num
      exact ⟨by nlinarith, by nlinarith⟩
    have hYB_2720 : mdbYBdry (27 / 20) < 9 / 25 := by
      have hy_mem : (9 / 25 : ℝ) ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨by norm_num, by linarith⟩
      have hu_mem : (27 / 20 : ℝ) ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by norm_num, by linarith⟩
      calc mdbYBdry (27 / 20) < mdbYBdry (mdbUBdry (9 / 25)) :=
            hYB_mono hu_mem (hUB_bij.mapsTo hy_mem) hUB_925_bounds.1
        _ = 9 / 25 := hYB_inv.1 hy_mem
    have hYB_0 : mdbYBdry (3 / 8) = 0 := by
      have := hYB_inv.1 (⟨le_rfl, h_top_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 (Real.sqrt 13 / 6))
      rwa [hUB0] at this
    have hThetas : 0 < mdbTheta1920 ∧ mdbTheta1920 < mdbTheta2120 ∧ mdbTheta2120 < Real.pi / 6 := by
      have h0_lt_19 : 0 < mdbYBdry (19 / 20) := by
        rw [← hYB_0]; exact hYB_mono ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
      have h19_lt_21 : mdbYBdry (19 / 20) < mdbYBdry (21 / 20) :=
        hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
      have h21_lt_925 : mdbYBdry (21 / 20) < 9 / 25 := lt_trans
        (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
      have h_arcsin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
        rw [← Real.sin_pi_div_six]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      unfold mdbTheta1920 mdbTheta2120
      exact ⟨by rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) (by linarith) (by linarith),
             Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith),
             by rw [← h_arcsin_half]; exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by norm_num)⟩
    have hW1_sm : ContDiff ℝ (⊤ : ℕ∞) mdbW1 := by
      unfold mdbW1; exact rbgTrap_sm.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hW2_sm : ContDiff ℝ (⊤ : ℕ∞) mdbW2 := by
      unfold mdbW2; exact rbgTrap_sm.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hWy_sm : ContDiff ℝ (⊤ : ℕ∞) mdbWy := by
      unfold mdbWy; exact rbgTrap_sm.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hScaleU_sm : ContDiff ℝ (⊤ : ℕ∞) mdbScaleU := by
      rw [contDiff_iff_contDiffAt]; intro U₀
      by_cases h1 : U₀ ^ 2 < (4 / 5 : ℝ) ^ 2
      · have hev : mdbScaleU =ᶠ[nhds U₀] fun _ => (14 / 5 : ℝ) := by
          filter_upwards [(isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds h1] with U hU
          have hU' : U ^ 2 < (4 / 5 : ℝ) ^ 2 := hU
          have hw1 : mdbW1 (U ^ 2) = 0 := by
            unfold mdbW1; exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
          have hw2 : mdbW2 (U ^ 2) = 0 := by
            unfold mdbW2; exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
          unfold mdbScaleU; rw [hw1, hw2]; ring
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · by_cases h2 : (27 / 20 : ℝ) ^ 2 < U₀ ^ 2
        · have hev : mdbScaleU =ᶠ[nhds U₀] fun _ => (9 / 4 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds h2] with U hU
            have hU' : (27 / 20 : ℝ) ^ 2 < U ^ 2 := hU
            have hw2 : mdbW2 (U ^ 2) = 1 := by
              unfold mdbW2; exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith))
            unfold mdbScaleU; rw [hw2]; ring
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have h_lo : (3 / 5 : ℝ) ^ 2 < U₀ ^ 2 := by linarith [not_lt.mp h1]
          have h_hi : U₀ ^ 2 < (7 / 5 : ℝ) ^ 2 := by linarith [not_lt.mp h2]
          have hU_sq_pos : 0 < U₀ ^ 2 := by linarith
          have h_sqrt_mem : Real.sqrt (U₀ ^ 2) ∈ Set.Ioo (3 / 8) 2 := by
            rw [Real.sqrt_sq_eq_abs]
            have habs_lo : 3 / 5 < |U₀| := by have := sq_lt_sq.mp h_lo; norm_num at this; exact this
            have habs_hi : |U₀| < 7 / 5 := by have := sq_lt_sq.mp h_hi; norm_num at this; exact this
            exact ⟨by linarith, by linarith⟩
          have hsqrt_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun U : ℝ => Real.sqrt (U ^ 2)) U₀ :=
            (contDiffAt_id.pow 2).sqrt hU_sq_pos.ne'
          have hYB_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun U : ℝ => mdbYBdry (Real.sqrt (U ^ 2))) U₀ :=
            (hYB_sm.contDiffAt (isOpen_Ioo.mem_nhds h_sqrt_mem)).comp U₀ hsqrt_sm
          have hYB_pos : 0 < mdbYBdry (Real.sqrt (U₀ ^ 2)) := by
            rw [← hYB_0]
            exact hYB_mono ⟨le_rfl, by linarith⟩
              ⟨h_sqrt_mem.1.le, le_trans h_sqrt_mem.2.le hUB_top_gt2.le⟩ h_sqrt_mem.1
          have hw1_u : ContDiffAt ℝ (⊤ : ℕ∞) (fun U : ℝ => mdbW1 (U ^ 2)) U₀ :=
            (hW1_sm.comp (contDiff_id.pow 2)).contDiffAt
          have hw2_u : ContDiffAt ℝ (⊤ : ℕ∞) (fun U : ℝ => mdbW2 (U ^ 2)) U₀ :=
            (hW2_sm.comp (contDiff_id.pow 2)).contDiffAt
          unfold mdbScaleU
          exact (((contDiffAt_const.sub hw2_u).mul
            (((contDiffAt_const.sub hw1_u).mul contDiffAt_const).add
              (hw1_u.mul (contDiffAt_const.div hYB_at hYB_pos.ne')))).add
            (hw2_u.mul contDiffAt_const))
    have hScaleU_bounds : ∀ U : ℝ, 25 / 12 < mdbScaleU U ∧ mdbScaleU U < 10 / 3 := by
      intro U
      by_cases h1 : U ^ 2 ≤ (4 / 5 : ℝ) ^ 2
      · have hw1 : mdbW1 (U ^ 2) = 0 := by
          unfold mdbW1; exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        have hw2 : mdbW2 (U ^ 2) = 0 := by
          unfold mdbW2; exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        unfold mdbScaleU; rw [hw1, hw2]; norm_num
      · by_cases h2 : (27 / 20 : ℝ) ^ 2 ≤ U ^ 2
        · have hw2 : mdbW2 (U ^ 2) = 1 := by
            unfold mdbW2; exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith))
          unfold mdbScaleU; rw [hw2]; norm_num
        · have h1' : (4 / 5 : ℝ) ^ 2 < U ^ 2 := lt_of_not_ge h1
          have h2' : U ^ 2 < (27 / 20 : ℝ) ^ 2 := lt_of_not_ge h2
          have habs_lo : 4 / 5 < |U| := by have := sq_lt_sq.mp h1'; norm_num at this; exact this
          have habs_hi : |U| < 27 / 20 := by have := sq_lt_sq.mp h2'; norm_num at this; exact this
          have hsqrt_eq : Real.sqrt (U ^ 2) = |U| := Real.sqrt_sq_eq_abs U
          have hyb_lo : 9 / 40 < mdbYBdry |U| := lt_trans hYB_940
            (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ habs_lo)
          have hyb_hi : mdbYBdry |U| < 9 / 25 := lt_trans
            (hYB_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ habs_hi) hYB_2720
          have hq_lo : 25 / 12 < (3 / 4 : ℝ) / mdbYBdry |U| := by rw [lt_div_iff₀ (by linarith)]; linarith
          have hq_hi : (3 / 4 : ℝ) / mdbYBdry |U| < 10 / 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
          have hw1 : 0 ≤ mdbW1 (U ^ 2) ∧ mdbW1 (U ^ 2) ≤ 1 := rbgTrap_bounds _
          have hw2 : 0 ≤ mdbW2 (U ^ 2) ∧ mdbW2 (U ^ 2) ≤ 1 := rbgTrap_bounds _
          unfold mdbScaleU; rw [hsqrt_eq]
          have hs1 := convex_strict (mdbW1 (U ^ 2)) (14 / 5) ((3 / 4) / mdbYBdry |U|) (25 / 12) (10 / 3)
            hw1.1 hw1.2 (by norm_num) (by norm_num) hq_lo hq_hi
          exact convex_strict (mdbW2 (U ^ 2)) _ (9 / 4) (25 / 12) (10 / 3)
            hw2.1 hw2.2 hs1.1 hs1.2 (by norm_num) (by norm_num)
    have det2Linear_comp : ∀ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        det2Linear (L₂.comp L₁) = det2Linear L₂ * det2Linear L₁ := by
      intro L₁ L₂
      have hdecomp : ∀ p : ℝ × ℝ, p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) :=
        fun p => by ext <;> simp
      have h10 : L₂ (L₁ (1, 0)) = (L₁ (1, 0)).1 • L₂ (1, 0) + (L₁ (1, 0)).2 • L₂ (0, 1) := by
        conv_lhs => rw [hdecomp (L₁ (1, 0))]; rw [map_add, map_smul, map_smul]
      have h01 : L₂ (L₁ (0, 1)) = (L₁ (0, 1)).1 • L₂ (1, 0) + (L₁ (0, 1)).2 • L₂ (0, 1) := by
        conv_lhs => rw [hdecomp (L₁ (0, 1))]; rw [map_add, map_smul, map_smul]
      simp only [det2Linear, ContinuousLinearMap.comp_apply, h10, h01,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hPhi1_sm : ContDiff ℝ (⊤ : ℕ∞) mdbPhi1 := by
      unfold mdbPhi1
      exact ((contDiff_const.add (contDiff_const.mul (contDiff_snd.pow 2))).mul contDiff_fst).prodMk contDiff_snd
    have hPhi1_diffeo : IsGlobalPosDiffeo2 mdbPhi1 := by
      refine ⟨hPhi1_sm, ?_, fun z => ?_⟩
      · let inv1 : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / (1 / 2 + 12 * p.2 ^ 2), p.2)
        have hL : Function.LeftInverse inv1 mdbPhi1 := fun z => by
          ext <;> dsimp [inv1, mdbPhi1]; exact mul_div_cancel_left₀ z.1 (by positivity)
        have hR : Function.RightInverse inv1 mdbPhi1 := fun p => by
          ext <;> dsimp [inv1, mdbPhi1]; exact mul_div_cancel₀ p.1 (by positivity)
        exact ⟨hL.injective, hR.surjective⟩
      · have hdf : DifferentiableAt ℝ mdbPhi1 z := hPhi1_sm.contDiffAt.differentiableAt (by simp)
        set L := fderiv ℝ mdbPhi1 z
        have h10 : L (1, 0) = (1 / 2 + 12 * z.2 ^ 2, 0) := by
          have hc : HasDerivAt (fun x : ℝ => (x, z.2)) (1, 0) z.1 :=
            (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
          have hd_lhs := hdf.hasFDerivAt.comp_hasDerivAt z.1 hc
          have hd_rhs : HasDerivAt (mdbPhi1 ∘ fun x : ℝ => (x, z.2)) (1 / 2 + 12 * z.2 ^ 2, 0) z.1 := by
            refine (((hasDerivAt_id' z.1).const_mul (1 / 2 + 12 * z.2 ^ 2)).prodMk
              (hasDerivAt_const z.1 z.2)).congr_deriv ?_; ext <;> ring
          exact hd_lhs.unique hd_rhs
        have h01_2 : (L (0, 1)).2 = 1 := by
          have h_snd : HasFDerivAt (Prod.snd ∘ mdbPhi1) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
          have hL_snd : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L = ContinuousLinearMap.snd ℝ ℝ ℝ :=
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hdf.hasFDerivAt).unique h_snd
          simpa using DFunLike.congr_fun hL_snd (0, 1)
        unfold det2Linear; rw [h10, h01_2]; dsimp only; linarith [sq_nonneg z.2]
    have hPhi2_sm : ContDiff ℝ (⊤ : ℕ∞) mdbPhi2 := by
      unfold mdbPhi2; refine contDiff_fst.prodMk ?_
      have hwy_p2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => mdbWy (p.2 ^ 2)) := hWy_sm.comp (contDiff_snd.pow 2)
      have hsu_p1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => mdbScaleU p.1) := hScaleU_sm.comp contDiff_fst
      exact (((contDiff_const.sub hwy_p2).mul hsu_p1).add (contDiff_const.mul hwy_p2)).mul contDiff_snd
    have hPhi2_v_deriv : ∀ U y : ℝ, 25 / 12 < deriv (fun t : ℝ => (mdbPhi2 (U, t)).2) y := by
      intro U y
      set D_wy : ℝ := (14 / 25 : ℝ) ^ 2 - (9 / 25 : ℝ) ^ 2
      have hD_pos : 0 < D_wy := by dsimp [D_wy]; norm_num
      have hd_wy : HasDerivAt (fun t : ℝ => mdbWy (t ^ 2))
          (deriv rbgTrap ((y ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) * (2 * y / D_wy)) y := by
        unfold mdbWy
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - (9 / 25 : ℝ) ^ 2) (2 * y) y := by
          refine (((hasDerivAt_id' y).pow 2).sub (hasDerivAt_const y _)).congr_deriv ?_; ring
        have h_in := h1.div_const D_wy
        have h_out : HasDerivAt rbgTrap (deriv rbgTrap ((y ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy))
            ((y ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) :=
          (rbgTrap_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        refine (h_out.scomp y h_in).congr_deriv ?_; simp only [smul_eq_mul]; ring
      set d_wy := deriv rbgTrap ((y ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) * (2 * y / D_wy)
      have hd_coef : HasDerivAt
          (fun t : ℝ => (1 - mdbWy (t ^ 2)) * mdbScaleU U + (67 / 20 : ℝ) * mdbWy (t ^ 2))
          ((67 / 20 - mdbScaleU U) * d_wy) y := by
        refine ((((hasDerivAt_const y (1 : ℝ)).sub hd_wy).mul_const (mdbScaleU U)).add
          (hd_wy.const_mul (67 / 20 : ℝ))).congr_deriv ?_; ring
      have hd_tot : HasDerivAt (fun t : ℝ => (mdbPhi2 (U, t)).2)
          (((1 - mdbWy (y ^ 2)) * mdbScaleU U + (67 / 20 : ℝ) * mdbWy (y ^ 2)) +
            (67 / 20 - mdbScaleU U) * d_wy * y) y := by
        unfold mdbPhi2; refine (hd_coef.mul (hasDerivAt_id' y)).congr_deriv ?_; ring
      rw [hd_tot.deriv]
      have hsu := hScaleU_bounds U
      have hwy_b : 0 ≤ mdbWy (y ^ 2) ∧ mdbWy (y ^ 2) ≤ 1 := rbgTrap_bounds _
      have hd_trap_nn : 0 ≤ deriv rbgTrap ((y ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) := rbgTrap_deriv_nonneg _
      have hdwy_y_nn : 0 ≤ d_wy * y := by
        rw [show d_wy * y = deriv rbgTrap ((y ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) * (2 * y ^ 2 / D_wy) by dsimp [d_wy]; ring]
        positivity
      have h_term2_nn : 0 ≤ (67 / 20 - mdbScaleU U) * d_wy * y := by
        rw [mul_assoc]; exact mul_nonneg (by linarith [hsu.2]) hdwy_y_nn
      have h_term1 := convex_strict (mdbWy (y ^ 2)) (mdbScaleU U) (67 / 20) (25 / 12) 4
        hwy_b.1 hwy_b.2 hsu.1 (by linarith [hsu.2]) (by norm_num) (by norm_num)
      linarith [h_term1.1]
    have hPhiDB_vert_abs : ∀ z : ℝ × ℝ,
        (25 / 12 : ℝ) * |z.2| ≤ |(mdbPhiDB z).2| ∧
        (z.2 ≠ 0 → (25 / 12 : ℝ) * |z.2| < |(mdbPhiDB z).2|) := by
      intro z
      set U := (mdbPhi1 z).1; set wy := mdbWy (z.2 ^ 2)
      set coef := (1 - wy) * mdbScaleU U + (67 / 20 : ℝ) * wy
      have hwy_b : 0 ≤ wy ∧ wy ≤ 1 := rbgTrap_bounds _
      have hsu := hScaleU_bounds U
      have hcoef_gt : 25 / 12 < coef := by
        have := (convex_strict wy (mdbScaleU U) (67 / 20) (25 / 12) 4
          hwy_b.1 hwy_b.2 hsu.1 (by linarith [hsu.2]) (by norm_num) (by norm_num)).1
        dsimp [coef]; linarith
      have h_eq : |(mdbPhiDB z).2| = coef * |z.2| := by
        change |coef * z.2| = coef * |z.2|; rw [abs_mul, abs_of_pos (by linarith)]
      rw [h_eq]
      exact ⟨mul_le_mul_of_nonneg_right hcoef_gt.le (abs_nonneg z.2),
             fun hne => mul_lt_mul_of_pos_right hcoef_gt (abs_pos.mpr hne)⟩
    have hPhiDB_pos_y : ∀ z : ℝ × ℝ, 0 < z.2 → 0 < (mdbPhiDB z).2 := by
      intro z hz2
      set U := (mdbPhi1 z).1; set wy := mdbWy (z.2 ^ 2)
      have hwy_b : 0 ≤ wy ∧ wy ≤ 1 := rbgTrap_bounds _
      have hsu := hScaleU_bounds U
      have hcoef_gt := (convex_strict wy (mdbScaleU U) (67 / 20) (25 / 12) 4
        hwy_b.1 hwy_b.2 hsu.1 (by linarith [hsu.2]) (by norm_num) (by norm_num)).1
      change 0 < ((1 - wy) * mdbScaleU U + (67 / 20 : ℝ) * wy) * z.2
      exact mul_pos (by linarith) hz2
    have hPhi2_diffeo : IsGlobalPosDiffeo2 mdbPhi2 := by
      refine ⟨hPhi2_sm, ?_, fun p => ?_⟩
      · have hv_mono : ∀ U : ℝ, StrictMono (fun y : ℝ => (mdbPhi2 (U, y)).2) := fun U =>
          strictMono_of_deriv_pos (fun y => by linarith [hPhi2_v_deriv U y])
        refine ⟨?_, ?_⟩
        · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
          have h1 : x₁ = x₂ := congrArg Prod.fst hEq; subst h1
          exact Prod.ext rfl ((hv_mono x₁).injective (congrArg Prod.snd hEq))
        · intro q
          set vU := fun y : ℝ => (mdbPhi2 (q.1, y)).2
          have hv_cont : Continuous vU :=
            (continuous_snd.comp hPhi2_sm.continuous).comp (continuous_const.prodMk continuous_id)
          set R := |q.2|
          have hwy_b : 0 ≤ mdbWy (R ^ 2) ∧ mdbWy (R ^ 2) ≤ 1 := rbgTrap_bounds _
          have hsu := hScaleU_bounds q.1
          have hc : 2 < (1 - mdbWy (R ^ 2)) * mdbScaleU q.1 + (67 / 20 : ℝ) * mdbWy (R ^ 2) := by
            have := (convex_strict (mdbWy (R ^ 2)) (mdbScaleU q.1) (67 / 20) (25 / 12) 4
              hwy_b.1 hwy_b.2 hsu.1 (by linarith [hsu.2]) (by norm_num) (by norm_num)).1
            linarith
          have hR_nn : 0 ≤ R := abs_nonneg q.2
          have hvR : 2 * R ≤ vU R := by
            change 2 * R ≤ ((1 - mdbWy (R ^ 2)) * mdbScaleU q.1 + (67 / 20 : ℝ) * mdbWy (R ^ 2)) * R
            exact mul_le_mul_of_nonneg_right hc.le hR_nn
          have h_hi : q.2 ≤ vU R := le_trans (le_abs_self q.2) (by linarith)
          have h_lo : vU (-R) ≤ q.2 := by
            have h_odd : vU (-R) = -vU R := by dsimp [vU, mdbPhi2, mdbWy]; ring
            linarith [neg_abs_le q.2]
          obtain ⟨y, _, hy_eq⟩ := intermediate_value_Icc (by linarith [abs_nonneg q.2] : -R ≤ R)
            hv_cont.continuousOn ⟨h_lo, h_hi⟩
          exact ⟨(q.1, y), Prod.ext rfl hy_eq⟩
      · have hdf : DifferentiableAt ℝ mdbPhi2 p := hPhi2_sm.contDiffAt.differentiableAt (by simp)
        set L := fderiv ℝ mdbPhi2 p
        have h_fst : HasFDerivAt (Prod.fst ∘ mdbPhi2) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
        have hL_fst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L = ContinuousLinearMap.fst ℝ ℝ ℝ :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hdf.hasFDerivAt).unique h_fst
        have h10_1 : (L (1, 0)).1 = 1 := by simpa using DFunLike.congr_fun hL_fst (1, 0)
        have h01_1 : (L (0, 1)).1 = 0 := by simpa using DFunLike.congr_fun hL_fst (0, 1)
        have h01_2 : (L (0, 1)).2 = deriv (fun y : ℝ => (mdbPhi2 (p.1, y)).2) p.2 := by
          have hc : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
            (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
          have hd_pair := hdf.hasFDerivAt.comp_hasDerivAt p.2 hc
          have hd_v : HasDerivAt (fun y : ℝ => (mdbPhi2 (p.1, y)).2)
              (deriv (fun y : ℝ => (mdbPhi2 (p.1, y)).2) p.2) p.2 :=
            (((contDiff_snd.comp hPhi2_sm).comp (contDiff_const.prodMk contDiff_id)).contDiffAt.differentiableAt (by simp)).hasDerivAt
          exact congrArg Prod.snd (hd_pair.unique ((hasDerivAt_const p.2 p.1).prodMk hd_v))
        unfold det2Linear; rw [h10_1, h01_1, h01_2]; linarith [hPhi2_v_deriv p.1 p.2]
    have hPhiDB_diffeo : IsGlobalPosDiffeo2 mdbPhiDB := by
      unfold mdbPhiDB
      refine ⟨hPhi2_diffeo.1.comp hPhi1_diffeo.1, hPhi2_diffeo.2.1.comp hPhi1_diffeo.2.1, fun z => ?_⟩
      have hd1 : DifferentiableAt ℝ mdbPhi1 z := hPhi1_diffeo.1.contDiffAt.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ mdbPhi2 (mdbPhi1 z) := hPhi2_diffeo.1.contDiffAt.differentiableAt (by simp)
      change 0 < det2Linear (fderiv ℝ (mdbPhi2 ∘ mdbPhi1) z)
      rw [fderiv_comp z hd2 hd1, det2Linear_comp]
      exact mul_pos (hPhi2_diffeo.2.2 (mdbPhi1 z)) (hPhi1_diffeo.2.2 z)
    have hPhiDB_inv_exists : ∃ Φ_inv : ℝ × ℝ → ℝ × ℝ,
        Continuous Φ_inv ∧ Function.LeftInverse Φ_inv mdbPhiDB ∧ Function.RightInverse Φ_inv mdbPhiDB := by
      let Φ_inv : ℝ × ℝ → ℝ × ℝ := Function.surjInv hPhiDB_diffeo.2.1.2
      have hR : Function.RightInverse Φ_inv mdbPhiDB := Function.rightInverse_surjInv hPhiDB_diffeo.2.1.2
      have hL : Function.LeftInverse Φ_inv mdbPhiDB := fun z => hPhiDB_diffeo.2.1.1 (hR (mdbPhiDB z))
      refine ⟨Φ_inv, continuous_iff_continuousAt.mpr fun q => ?_, hL, hR⟩
      set z := Φ_inv q
      have hfz : mdbPhiDB z = q := hR q
      have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) mdbPhiDB z := hPhiDB_diffeo.1.contDiffAt
      set L := fderiv ℝ mdbPhiDB z
      set Δ := det2Linear L
      have hΔ : Δ ≠ 0 := (hPhiDB_diffeo.2.2 z).ne'
      let a := (L (1, 0)).1; let c := (L (1, 0)).2; let b := (L (0, 1)).1; let d := (L (0, 1)).2
      let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
      let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        ((d / Δ) • fstL - (b / Δ) • sndL).prod ((-c / Δ) • fstL + (a / Δ) • sndL)
      have hL_decomp : ∀ v : ℝ × ℝ, L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
        intro v; have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]
      let e_lin : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse L M
        (fun v => by
          rw [hL_decomp v]
          ext <;> simp only [M, fstL, sndL, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
            smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          · field_simp [hΔ]; dsimp only [Δ, a, b, c, d, det2Linear]; ring)
        (fun w => by
          rw [hL_decomp (M w)]
          ext <;> simp only [M, fstL, sndL, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
            smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          · field_simp [hΔ]; dsimp only [Δ, a, b, c, d, det2Linear]; ring)
      have hfd_at : HasFDerivAt mdbPhiDB (e_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z :=
        (hf_at.differentiableAt (by simp)).hasFDerivAt
      let φ := ContDiffAt.toOpenPartialHomeomorph mdbPhiDB hf_at hfd_at (by simp)
      have hz_src : z ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hf_at hfd_at (by simp)
      have hφ_coe : (φ : ℝ × ℝ → ℝ × ℝ) = mdbPhiDB :=
        ContDiffAt.toOpenPartialHomeomorph_coe hf_at hfd_at (by simp)
      have hq_tgt : q ∈ φ.target := by rw [← hfz, ← hφ_coe]; exact φ.map_source hz_src
      have hev : Φ_inv =ᶠ[nhds q] φ.symm := by
        filter_upwards [φ.open_target.mem_nhds hq_tgt] with w hw
        have hfw : mdbPhiDB (φ.symm w) = w := by rw [← hφ_coe]; exact φ.right_inv hw
        exact hPhiDB_diffeo.2.1.1 (by rw [hR w, hfw])
      exact (φ.continuousAt_symm hq_tgt).congr_of_eventuallyEq hev
    have hScaleU_even : ∀ U : ℝ, mdbScaleU (-U) = mdbScaleU U := by
      intro U; unfold mdbScaleU mdbW1 mdbW2; rw [neg_sq]
    have hPhiDB_symm : ∀ x y : ℝ,
        mdbPhiDB (-x, y) = (-(mdbPhiDB (x, y)).1, (mdbPhiDB (x, y)).2) ∧
        mdbPhiDB (x, -y) = ((mdbPhiDB (x, y)).1, -(mdbPhiDB (x, y)).2) := by
      intro x y; constructor
      · ext
        · dsimp [mdbPhiDB, mdbPhi2, mdbPhi1]; ring
        · dsimp [mdbPhiDB, mdbPhi2, mdbPhi1]
          rw [show (1 / 2 + 12 * y ^ 2) * -x = -((1 / 2 + 12 * y ^ 2) * x) by ring, hScaleU_even]
      · ext
        · dsimp [mdbPhiDB, mdbPhi2, mdbPhi1]; ring
        · dsimp [mdbPhiDB, mdbPhi2, mdbPhi1, mdbWy]; ring
    have hPhiDB_shelf : ∀ y ∈ Set.Icc (mdbYBdry (19 / 20)) (mdbYBdry (5 / 4)),
        mdbPhiDB (Real.sqrt (9 / 16 - y ^ 2), y) = (mdbUBdry y, 3 / 4) := by
      intro y hy
      have h0_lt_19 : 0 < mdbYBdry (19 / 20) := by
        rw [← hYB_0]; exact hYB_mono ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
      have h54_lt_27 : mdbYBdry (5 / 4) < mdbYBdry (27 / 20) :=
        hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
      have hy_pos : 0 < y := lt_of_lt_of_le h0_lt_19 hy.1
      have hy_lt_925 : y < 9 / 25 := lt_of_le_of_lt hy.2 (lt_trans h54_lt_27 hYB_2720)
      have hy_mem : y ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨hy_pos.le, by linarith⟩
      have hU_lo : 19 / 20 ≤ mdbUBdry y := by
        have hu19 : (19 / 20 : ℝ) ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by norm_num, by linarith⟩
        calc (19 / 20 : ℝ) = mdbUBdry (mdbYBdry (19 / 20)) := (hYB_inv.2 hu19).symm
          _ ≤ mdbUBdry y := hUB_mono.monotoneOn (hYB_mem _ hu19) hy_mem hy.1
      have hU_hi : mdbUBdry y ≤ 5 / 4 := by
        have hu54 : (5 / 4 : ℝ) ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by norm_num, by linarith⟩
        calc mdbUBdry y ≤ mdbUBdry (mdbYBdry (5 / 4)) := hUB_mono.monotoneOn hy_mem (hYB_mem _ hu54) hy.2
          _ = 5 / 4 := hYB_inv.2 hu54
      have hwy0 : mdbWy (y ^ 2) = 0 := by
        unfold mdbWy
        exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [sq_lt_sq' (by linarith : -(9 / 25 : ℝ) < y) hy_lt_925]) (by norm_num))
      have hw1_1 : mdbW1 ((mdbUBdry y) ^ 2) = 1 := by
        unfold mdbW1
        exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith [sq_le_sq' (by linarith : -mdbUBdry y ≤ 19 / 20) hU_lo]))
      have hw2_0 : mdbW2 ((mdbUBdry y) ^ 2) = 0 := by
        unfold mdbW2
        exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [sq_le_sq' (by linarith : -(5 / 4 : ℝ) ≤ mdbUBdry y) hU_hi]) (by norm_num))
      have hsqrt_U : Real.sqrt ((mdbUBdry y) ^ 2) = mdbUBdry y := Real.sqrt_sq (by linarith)
      have hyb_U : mdbYBdry (mdbUBdry y) = y := hYB_inv.1 hy_mem
      ext
      · dsimp [mdbPhiDB, mdbPhi2, mdbPhi1, mdbUBdry]
      · change ((1 - mdbWy (y ^ 2)) * mdbScaleU (mdbUBdry y) + (67 / 20 : ℝ) * mdbWy (y ^ 2)) * y = 3 / 4
        rw [hwy0]; unfold mdbScaleU; rw [hw1_1, hw2_0, hsqrt_U, hyb_U]
        have hy_ne : y ≠ 0 := hy_pos.ne'; field_simp [hy_ne]; ring
    have hPhiDB_shelf_circle : ∀ x y : ℝ, 19 / 20 ≤ |x| → |x| ≤ 5 / 4 → |y| = 3 / 4 →
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = (x, y) := by
      intro x y hx_lo hx_hi hy_eq
      have hx_mem : |x| ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by linarith, by linarith⟩
      set y₀ := mdbYBdry |x|
      have hy₀_shelf : y₀ ∈ Set.Icc (mdbYBdry (19 / 20)) (mdbYBdry (5 / 4)) :=
        ⟨hYB_mono.monotoneOn ⟨by norm_num, by linarith⟩ hx_mem hx_lo,
         hYB_mono.monotoneOn hx_mem ⟨by norm_num, by linarith⟩ hx_hi⟩
      have hy₀_mem : y₀ ∈ Set.Icc 0 (Real.sqrt 13 / 6) := hYB_mem |x| hx_mem
      have hy₀_sq : y₀ ^ 2 ≤ 9 / 16 := by
        have : y₀ ^ 2 ≤ (Real.sqrt 13 / 6) ^ 2 := sq_le_sq' (by linarith [hy₀_mem.1, hy₀_mem.2]) hy₀_mem.2
        rw [h_top_sq] at this; linarith
      set x₀ := Real.sqrt (9 / 16 - y₀ ^ 2)
      have h_base : mdbPhiDB (x₀, y₀) = (|x|, 3 / 4) := by
        rw [hPhiDB_shelf y₀ hy₀_shelf, hYB_inv.2 hx_mem]
      have hx₀_sq : x₀ ^ 2 + y₀ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
        dsimp only [x₀]; rw [Real.sq_sqrt (by linarith)]; ring
      let xs : ℝ := if 0 ≤ x then x₀ else -x₀
      let ys : ℝ := if 0 ≤ y then y₀ else -y₀
      refine ⟨(xs, ys), ?_, ?_⟩
      · dsimp only [xs, ys]
        split_ifs <;> (try rw [neg_sq]) <;> (try rw [neg_sq]) <;> exact hx₀_sq
      · dsimp only [xs, ys]
        by_cases hx_nn : 0 ≤ x <;> by_cases hy_nn : 0 ≤ y
        · rw [ite_eq_left_iff.mpr (fun h => absurd hx_nn h),
              ite_eq_left_iff.mpr (fun h => absurd hy_nn h),
              h_base, abs_of_nonneg hx_nn, ← hy_eq, abs_of_nonneg hy_nn]
        · rw [ite_eq_left_iff.mpr (fun h => absurd hx_nn h),
              ite_eq_right_iff.mpr (fun h => absurd h hy_nn),
              (hPhiDB_symm x₀ y₀).2, h_base, abs_of_nonneg hx_nn]
          have hy_val : y = -3 / 4 := by rw [abs_of_neg (not_le.mp hy_nn)] at hy_eq; linarith
          rw [hy_val]; ext <;> dsimp <;> try ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hx_nn),
              ite_eq_left_iff.mpr (fun h => absurd hy_nn h),
              (hPhiDB_symm x₀ y₀).1, h_base, abs_of_neg (not_le.mp hx_nn),
              ← hy_eq, abs_of_nonneg hy_nn]
          ext <;> dsimp <;> try ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hx_nn),
              ite_eq_right_iff.mpr (fun h => absurd h hy_nn),
              (hPhiDB_symm x₀ (-y₀)).1, (hPhiDB_symm x₀ y₀).2,
              h_base, abs_of_neg (not_le.mp hx_nn)]
          have hy_val : y = -3 / 4 := by rw [abs_of_neg (not_le.mp hy_nn)] at hy_eq; linarith
          rw [hy_val]; ext <;> dsimp <;> try ring
    have hDisk_outer : ∀ z ∈ rbgClosedDisk2 (3 / 4),
        let p := mdbPhiDB z
        (19 / 20 ≤ |p.1| → 3 / 4 ≤ |p.2|) ∧ (5 / 4 < |p.1| → 3 / 4 < |p.2|) := by
      intro z hz
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 ≤ 9 / 16 := by
        have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hz; linarith
      set p := mdbPhiDB z
      by_cases hy_ge : 9 / 25 ≤ |z.2|
      · have hz2_ne : z.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hy_ge; norm_num at hy_ge
        have hp2_gt : 3 / 4 < |p.2| := by have h1 := (hPhiDB_vert_abs z).2 hz2_ne; linarith
        exact ⟨fun _ => hp2_gt.le, fun _ => hp2_gt⟩
      · have hy_lt : |z.2| < 9 / 25 := lt_of_not_ge hy_ge
        have hwy0 : mdbWy (z.2 ^ 2) = 0 := by
          unfold mdbWy
          have hsq : z.2 ^ 2 < (9 / 25 : ℝ) ^ 2 := by
            rw [← sq_abs z.2]; exact sq_lt_sq' (by linarith [abs_nonneg z.2]) hy_lt
          exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        have hp2_abs : |p.2| = mdbScaleU p.1 * |z.2| := by
          have hp2_eq : p.2 = mdbScaleU p.1 * z.2 := by
            change ((1 - mdbWy (z.2 ^ 2)) * mdbScaleU p.1 + (67 / 20 : ℝ) * mdbWy (z.2 ^ 2)) * z.2 = mdbScaleU p.1 * z.2
            rw [hwy0]; ring
          rw [hp2_eq, abs_mul, abs_of_pos (by linarith [(hScaleU_bounds p.1).1])]
        have hp1_le_ub : |p.1| ≤ mdbUBdry |z.2| := by
          have hz1_abs : |z.1| ≤ Real.sqrt (9 / 16 - z.2 ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
          have h1 : |p.1| = (1 / 2 + 12 * z.2 ^ 2) * |z.1| := by
            change |(1 / 2 + 12 * z.2 ^ 2) * z.1| = _; rw [abs_mul, abs_of_pos (by positivity)]
          rw [h1]; unfold mdbUBdry; rw [sq_abs]
          exact mul_le_mul_of_nonneg_left hz1_abs (by positivity)
        have hz2_mem : |z.2| ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨abs_nonneg _, by linarith⟩
        have hp1_lt_2 : |p.1| < 2 :=
          lt_trans (lt_of_le_of_lt hp1_le_ub (hUB_mono hz2_mem ⟨by norm_num, by linarith⟩ hy_lt)) hUB_925_bounds.2
        have h_common : 19 / 20 ≤ |p.1| →
            mdbYBdry |p.1| ≤ |z.2| ∧ 0 < mdbYBdry |p.1| ∧
            |p.2| = (1 - mdbW2 (p.1 ^ 2)) * (((3 / 4 : ℝ) / mdbYBdry |p.1|) * |z.2|) +
              mdbW2 (p.1 ^ 2) * ((9 / 4 : ℝ) * |z.2|) := by
          intro hp1_ge
          have hp1_mem : |p.1| ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) :=
            ⟨by linarith, le_trans hp1_lt_2.le hUB_top_gt2.le⟩
          have hyb_le : mdbYBdry |p.1| ≤ |z.2| := by
            calc mdbYBdry |p.1| ≤ mdbYBdry (mdbUBdry |z.2|) := hYB_mono.monotoneOn hp1_mem (hUB_bij.mapsTo hz2_mem) hp1_le_ub
              _ = |z.2| := hYB_inv.1 hz2_mem
          have hyb_pos : 0 < mdbYBdry |p.1| := by
            rw [← hYB_0]; exact hYB_mono ⟨le_rfl, by linarith⟩ hp1_mem (by linarith)
          have hw1_1 : mdbW1 (p.1 ^ 2) = 1 := by
            unfold mdbW1
            have hsq : (19 / 20 : ℝ) ^ 2 ≤ p.1 ^ 2 := by rw [← sq_abs p.1]; exact sq_le_sq' (by linarith) hp1_ge
            exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith))
          refine ⟨hyb_le, hyb_pos, ?_⟩
          rw [hp2_abs]; unfold mdbScaleU; rw [hw1_1, Real.sqrt_sq_eq_abs]; ring
        refine ⟨fun hp1_ge => ?_, fun hp1_gt => ?_⟩
        · obtain ⟨hyb_le, hyb_pos, hp2_form⟩ := h_common hp1_ge
          rw [hp2_form]
          have hA : 3 / 4 ≤ ((3 / 4 : ℝ) / mdbYBdry |p.1|) * |z.2| := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hyb_pos]; linarith
          by_cases h54 : |p.1| ≤ 5 / 4
          · have hw2_0 : mdbW2 (p.1 ^ 2) = 0 := by
              unfold mdbW2
              have hsq : p.1 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [← sq_abs p.1]; exact sq_le_sq' (by linarith) h54
              exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
            rw [hw2_0]; linarith
          · have h54' : 5 / 4 < |p.1| := lt_of_not_ge h54
            have hp1_mem : |p.1| ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) :=
              ⟨by linarith, le_trans hp1_lt_2.le hUB_top_gt2.le⟩
            have hz2_gt : 1 / 3 < |z.2| := lt_of_lt_of_le
              (lt_trans hYB_54 (hYB_mono ⟨by norm_num, by linarith⟩ hp1_mem h54')) hyb_le
            have hw2_b : 0 ≤ mdbW2 (p.1 ^ 2) ∧ mdbW2 (p.1 ^ 2) ≤ 1 := rbgTrap_bounds _
            have ht1 := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hw2_b.2)
            have ht2 := mul_le_mul_of_nonneg_left (by linarith : (3 / 4 : ℝ) ≤ (9 / 4 : ℝ) * |z.2|) hw2_b.1
            linarith
        · obtain ⟨hyb_le, hyb_pos, hp2_form⟩ := h_common (by linarith)
          rw [hp2_form]
          have hA : 3 / 4 ≤ ((3 / 4 : ℝ) / mdbYBdry |p.1|) * |z.2| := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hyb_pos]; linarith
          have hp1_mem : |p.1| ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) :=
            ⟨by linarith, le_trans hp1_lt_2.le hUB_top_gt2.le⟩
          have hz2_gt : 1 / 3 < |z.2| := lt_of_lt_of_le
            (lt_trans hYB_54 (hYB_mono ⟨by norm_num, by linarith⟩ hp1_mem hp1_gt)) hyb_le
          have hB : 3 / 4 < (9 / 4 : ℝ) * |z.2| := by linarith
          have hw2_pos : 0 < mdbW2 (p.1 ^ 2) := by
            unfold mdbW2
            have hsq_gt : (5 / 4 : ℝ) ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; exact sq_lt_sq' (by linarith) hp1_gt
            set s := (p.1 ^ 2 - (5 / 4 : ℝ) ^ 2) / ((27 / 20 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2)
            have hs_pos : 0 < s := div_pos (by linarith) (by norm_num)
            by_cases hs1 : 1 ≤ s
            · rw [rbgTrap_of_one_le s hs1]; norm_num
            · calc (0 : ℝ) = rbgTrap 0 := (rbgTrap_of_nonpos 0 le_rfl).symm
                _ < rbgTrap s := rbgTrap_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hs_pos.le, (lt_of_not_ge hs1).le⟩ hs_pos
          have hw2_le1 : mdbW2 (p.1 ^ 2) ≤ 1 := (rbgTrap_bounds _).2
          have ht1 := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hw2_le1)
          have ht2 := mul_lt_mul_of_pos_left hB hw2_pos
          linarith
    have hCircle_bounds : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 →
        let p := mdbPhiDB z
        (|p.2| ≤ 3 / 4 → |z.2| ≤ mdbYBdry (5 / 4) ∧ (19 / 20 ≤ |p.1| → |p.2| = 3 / 4)) ∧
        (p.2 ≤ -3 / 4 → z.2 ≤ -mdbYBdry (19 / 20)) := by
      intro z hz_eq
      have hz_disk : z ∈ rbgClosedDisk2 (3 / 4) := le_of_eq hz_eq
      set p := mdbPhiDB z
      have hp1_abs : |p.1| = mdbUBdry |z.2| := by
        have hz1_abs : |z.1| = Real.sqrt (9 / 16 - z.2 ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs, show z.1 ^ 2 = 9 / 16 - z.2 ^ 2 by linarith]
        change |(1 / 2 + 12 * z.2 ^ 2) * z.1| = (1 / 2 + 12 * |z.2| ^ 2) * Real.sqrt (9 / 16 - |z.2| ^ 2)
        rw [abs_mul, abs_of_pos (by positivity), hz1_abs, sq_abs]
      refine ⟨fun hp2_le => ?_, fun hp2_neg => ?_⟩
      · have hy_lt_925 : |z.2| < 9 / 25 := by
          by_contra hge; have hge' := not_lt.mp hge
          have hz2_ne : z.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hge'; norm_num at hge'
          linarith [(hPhiDB_vert_abs z).2 hz2_ne]
        refine ⟨?_, fun hp1_ge => le_antisymm hp2_le ((hDisk_outer z hz_disk).1 hp1_ge)⟩
        by_contra hgt
        have hp1_gt : 5 / 4 < |p.1| := by
          rw [hp1_abs]
          calc (5 / 4 : ℝ) = mdbUBdry (mdbYBdry (5 / 4)) := (hYB_inv.2 ⟨by norm_num, by linarith⟩).symm
            _ < mdbUBdry |z.2| := hUB_mono (hYB_mem (5 / 4) ⟨by norm_num, by linarith⟩) ⟨abs_nonneg _, by linarith⟩ (not_le.mp hgt)
        linarith [(hDisk_outer z hz_disk).2 hp1_gt]
      · have hz2_neg : z.2 < 0 := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with hz0 | hz_pos
          · have hp2_0 : p.2 = 0 := by dsimp [p, mdbPhiDB, mdbPhi2, mdbPhi1]; rw [← hz0]; ring
            linarith
          · linarith [hPhiDB_pos_y z hz_pos]
        by_contra hgt
        have habs_lt : |z.2| < mdbYBdry (19 / 20) := by rw [abs_of_neg hz2_neg]; linarith [not_le.mp hgt]
        have habs_lt_1556 : |z.2| < 15 / 56 := lt_trans habs_lt hYB_1920
        have hwy0 : mdbWy (z.2 ^ 2) = 0 := by
          unfold mdbWy
          have hsq : z.2 ^ 2 < (9 / 25 : ℝ) ^ 2 := by
            rw [← sq_abs z.2]; exact sq_lt_sq' (by linarith [abs_nonneg z.2]) (by linarith : |z.2| < 9 / 25)
          exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        have hz2_mem : |z.2| ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨abs_nonneg _, by linarith⟩
        have hp1_lt_1920 : |p.1| < 19 / 20 := by
          rw [hp1_abs]
          calc mdbUBdry |z.2| < mdbUBdry (mdbYBdry (19 / 20)) :=
                hUB_mono hz2_mem (hYB_mem (19 / 20) ⟨by norm_num, by linarith⟩) habs_lt
            _ = 19 / 20 := hYB_inv.2 ⟨by norm_num, by linarith⟩
        have hw2_0 : mdbW2 (p.1 ^ 2) = 0 := by
          unfold mdbW2
          have hsq : p.1 ^ 2 < (5 / 4 : ℝ) ^ 2 := by
            rw [← sq_abs p.1]; exact sq_lt_sq' (by linarith [abs_nonneg p.1]) (by linarith : |p.1| < 5 / 4)
          exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        have hp2_abs : |p.2| = (1 - mdbW1 (p.1 ^ 2)) * ((14 / 5 : ℝ) * |z.2|) +
            mdbW1 (p.1 ^ 2) * (((3 / 4 : ℝ) / mdbYBdry |p.1|) * |z.2|) := by
          have hp2_eq : p.2 = mdbScaleU p.1 * z.2 := by
            change ((1 - mdbWy (z.2 ^ 2)) * mdbScaleU p.1 + (67 / 20 : ℝ) * mdbWy (z.2 ^ 2)) * z.2 = _
            rw [hwy0]; ring
          rw [hp2_eq, abs_mul, abs_of_pos (by linarith [(hScaleU_bounds p.1).1])]
          unfold mdbScaleU; rw [hw2_0, Real.sqrt_sq_eq_abs]; ring
        have hyb_eq : mdbYBdry |p.1| = |z.2| := by rw [hp1_abs]; exact hYB_inv.1 hz2_mem
        have hw1_lt1 : mdbW1 (p.1 ^ 2) < 1 := by
          unfold mdbW1
          have hsq_lt : p.1 ^ 2 < (19 / 20 : ℝ) ^ 2 := by
            rw [← sq_abs p.1]; exact sq_lt_sq' (by linarith [abs_nonneg p.1]) hp1_lt_1920
          set s := (p.1 ^ 2 - (4 / 5 : ℝ) ^ 2) / ((19 / 20 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2)
          have hs_lt1 : s < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
          by_cases hs0 : s ≤ 0
          · rw [rbgTrap_of_nonpos s hs0]; norm_num
          · calc rbgTrap s < rbgTrap 1 := rbgTrap_strictMonoOn ⟨(lt_of_not_ge hs0).le, hs_lt1.le⟩ ⟨by norm_num, le_rfl⟩ hs_lt1
              _ = 1 := rbgTrap_of_one_le 1 le_rfl
        have h_prod : ((3 / 4 : ℝ) / mdbYBdry |p.1|) * |z.2| = 3 / 4 := by
          rw [hyb_eq, div_mul_cancel₀ _ (abs_pos.mpr hz2_neg.ne).ne']
        have hp2_lt : |p.2| < 3 / 4 := by
          rw [hp2_abs, h_prod]
          have ht1 := mul_lt_mul_of_pos_left (by linarith : (14 / 5 : ℝ) * |z.2| < 3 / 4) (sub_pos.mpr hw1_lt1)
          linarith
        have hp2_ge : 3 / 4 ≤ |p.2| := by rw [abs_of_neg (by linarith : p.2 < 0)]; linarith
        linarith
    have hAnchors : ∀ z : ℝ × ℝ,
        ((|(mdbPhiDB z).2| ≤ 3 / 4 ∧ (mdbPhiDB z).1 = 0) → z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2) ∧
        ((|(mdbPhiDB z).2| = 3 / 4 ∧ |(mdbPhiDB z).1| < 19 / 20) → z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2) ∧
        (mdbPhiDB z = (0, -1) → z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2) ∧
        (mdbPhiDB z = (1, 0) → (3 / 4 : ℝ) ^ 2 < z.1 ^ 2 + z.2 ^ 2) ∧
        ((mdbPhiDB z).1 ^ 2 + ((mdbPhiDB z).2 + 1) ^ 2 = 20 ^ 2 → (3 / 4 : ℝ) ^ 2 < z.1 ^ 2 + z.2 ^ 2) := by
      intro z; set p := mdbPhiDB z
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨hp2, hp1⟩
        have hz1 : z.1 = 0 := (mul_eq_zero.mp hp1).resolve_left (by positivity)
        have hz2_le : |z.2| ≤ 9 / 25 := by linarith [(hPhiDB_vert_abs z).1]
        rw [hz1, zero_pow two_ne_zero, zero_add, ← sq_abs z.2]
        exact sq_lt_sq' (by linarith [abs_nonneg z.2]) (by linarith)
      · rintro ⟨hp2_eq, hp1_lt⟩
        by_contra hge; have hge' := not_lt.mp hge
        have hy_lt_925 : |z.2| < 9 / 25 := by
          by_contra hy_ge; have hy_ge' := not_lt.mp hy_ge
          have hz2_ne : z.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hy_ge'; norm_num at hy_ge'
          linarith [(hPhiDB_vert_abs z).2 hz2_ne]
        have hz2_ne : z.2 ≠ 0 := by
          intro h0
          have hp2_0 : p.2 = 0 := by dsimp [p, mdbPhiDB, mdbPhi2, mdbPhi1]; rw [h0]; ring
          rw [hp2_0, abs_zero] at hp2_eq; norm_num at hp2_eq
        have hwy0 : mdbWy (z.2 ^ 2) = 0 := by
          unfold mdbWy
          have hsq : z.2 ^ 2 < (9 / 25 : ℝ) ^ 2 := by
            rw [← sq_abs z.2]; exact sq_lt_sq' (by linarith [abs_nonneg z.2]) hy_lt_925
          exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        have hub_le_p1 : mdbUBdry |z.2| ≤ |p.1| := by
          have hz1_ge : Real.sqrt (9 / 16 - z.2 ^ 2) ≤ |z.1| := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
          have h1 : |p.1| = (1 / 2 + 12 * z.2 ^ 2) * |z.1| := by
            change |(1 / 2 + 12 * z.2 ^ 2) * z.1| = _; rw [abs_mul, abs_of_pos (by positivity)]
          rw [h1]; unfold mdbUBdry; rw [sq_abs]
          exact mul_le_mul_of_nonneg_left hz1_ge (by positivity)
        have hz2_mem : |z.2| ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨abs_nonneg _, by linarith⟩
        have hz2_lt_19 : |z.2| < mdbYBdry (19 / 20) := by
          by_contra hle
          have h_ub := hUB_mono.monotoneOn (hYB_mem (19 / 20) ⟨by norm_num, by linarith⟩) hz2_mem (not_lt.mp hle)
          rw [hYB_inv.2 ⟨by norm_num, by linarith⟩] at h_ub; linarith
        have hz2_lt_1556 : |z.2| < 15 / 56 := lt_trans hz2_lt_19 hYB_1920
        have hw2_0 : mdbW2 (p.1 ^ 2) = 0 := by
          unfold mdbW2
          have hsq : p.1 ^ 2 < (5 / 4 : ℝ) ^ 2 := by
            rw [← sq_abs p.1]; exact sq_lt_sq' (by linarith [abs_nonneg p.1]) (by linarith : |p.1| < 5 / 4)
          exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        have hp2_abs : |p.2| = (1 - mdbW1 (p.1 ^ 2)) * ((14 / 5 : ℝ) * |z.2|) +
            mdbW1 (p.1 ^ 2) * (((3 / 4 : ℝ) / mdbYBdry |p.1|) * |z.2|) := by
          have hp2_s : p.2 = mdbScaleU p.1 * z.2 := by
            change ((1 - mdbWy (z.2 ^ 2)) * mdbScaleU p.1 + (67 / 20 : ℝ) * mdbWy (z.2 ^ 2)) * z.2 = _
            rw [hwy0]; ring
          rw [hp2_s, abs_mul, abs_of_pos (by linarith [(hScaleU_bounds p.1).1])]
          unfold mdbScaleU; rw [hw2_0, Real.sqrt_sq_eq_abs]; ring
        by_cases hp1_le : |p.1| ≤ 4 / 5
        · have hw1_0 : mdbW1 (p.1 ^ 2) = 0 := by
            unfold mdbW1
            have hsq : p.1 ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
              rw [← sq_abs p.1]; exact sq_le_sq' (by linarith [abs_nonneg p.1]) hp1_le
            exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
          rw [hw1_0] at hp2_abs; linarith
        · have hp1_gt : 4 / 5 < |p.1| := lt_of_not_ge hp1_le
          have hp1_mem : |p.1| ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨by linarith, by linarith⟩
          have hz2_le_yb : |z.2| ≤ mdbYBdry |p.1| := by
            calc |z.2| = mdbYBdry (mdbUBdry |z.2|) := (hYB_inv.1 hz2_mem).symm
              _ ≤ mdbYBdry |p.1| := hYB_mono.monotoneOn (hUB_bij.mapsTo hz2_mem) hp1_mem hub_le_p1
          have hyb_pos : 0 < mdbYBdry |p.1| := lt_of_lt_of_le (abs_pos.mpr hz2_ne) hz2_le_yb
          have h_div_le : ((3 / 4 : ℝ) / mdbYBdry |p.1|) * |z.2| ≤ 3 / 4 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hyb_pos]; linarith
          have hw1_lt1 : mdbW1 (p.1 ^ 2) < 1 := by
            unfold mdbW1
            have hsq_lt : p.1 ^ 2 < (19 / 20 : ℝ) ^ 2 := by
              rw [← sq_abs p.1]; exact sq_lt_sq' (by linarith [abs_nonneg p.1]) hp1_lt
            set s := (p.1 ^ 2 - (4 / 5 : ℝ) ^ 2) / ((19 / 20 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2)
            have hs0 : 0 < s := by
              have hsq_gt : (4 / 5 : ℝ) ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; exact sq_lt_sq' (by linarith) hp1_gt
              exact div_pos (by linarith) (by norm_num)
            have hs1 : s < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
            calc rbgTrap s < rbgTrap 1 := rbgTrap_strictMonoOn ⟨hs0.le, hs1.le⟩ ⟨by norm_num, le_rfl⟩ hs1
              _ = 1 := rbgTrap_of_one_le 1 le_rfl
          have hw1_nn : 0 ≤ mdbW1 (p.1 ^ 2) := (rbgTrap_bounds _).1
          have ht1 := mul_lt_mul_of_pos_left (by linarith : (14 / 5 : ℝ) * |z.2| < 3 / 4) (sub_pos.mpr hw1_lt1)
          have ht2 := mul_le_mul_of_nonneg_left h_div_le hw1_nn
          linarith
      · intro hp_eq
        have hz1 : z.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst hp_eq)).resolve_left (by positivity)
        have hp2 : |p.2| = 1 := by rw [congrArg Prod.snd hp_eq]; norm_num
        have hz2_le : |z.2| ≤ 12 / 25 := by linarith [(hPhiDB_vert_abs z).1]
        rw [hz1, zero_pow two_ne_zero, zero_add, ← sq_abs z.2]
        exact sq_lt_sq' (by linarith [abs_nonneg z.2]) (by linarith)
      · intro hp_eq
        have hp1 : p.1 = 1 := congrArg Prod.fst hp_eq
        have hp2 : |p.2| = 0 := by rw [congrArg Prod.snd hp_eq]; norm_num
        have hz2 : z.2 = 0 := by
          have h := (hPhiDB_vert_abs z).1; rw [hp2] at h
          exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg z.2))
        have hz1 : z.1 = 2 := by
          change (1 / 2 + 12 * z.2 ^ 2) * z.1 = 1 at hp1; rw [hz2] at hp1; linarith
        rw [hz1, hz2]; norm_num
      · intro hp_far; by_contra hle; have hle' := not_lt.mp hle
        have hz1_abs : |z.1| ≤ 3 / 4 :=
          abs_le.mpr (abs_le_of_sq_le_sq' (le_trans (le_add_of_nonneg_right (sq_nonneg z.2)) hle') (by norm_num))
        have hz2_abs : |z.2| ≤ 3 / 4 :=
          abs_le.mpr (abs_le_of_sq_le_sq' (le_trans (le_add_of_nonneg_left (sq_nonneg z.1)) hle') (by norm_num))
        have hp1_abs : |p.1| < 6 := by
          have h1 : |p.1| = (1 / 2 + 12 * z.2 ^ 2) * |z.1| := by
            change |(1 / 2 + 12 * z.2 ^ 2) * z.1| = _; rw [abs_mul, abs_of_pos (by positivity)]
          rw [h1]
          have h_coef : 1 / 2 + 12 * z.2 ^ 2 ≤ 29 / 4 := by
            have hz2_sq : z.2 ^ 2 ≤ 9 / 16 := by linarith [sq_nonneg z.1]
            linarith
          have := mul_le_mul h_coef hz1_abs (abs_nonneg z.1) (by norm_num)
          linarith
        have hp2_abs : |p.2| < 3 := by
          have hsu := hScaleU_bounds p.1
          have hwy_b : 0 ≤ mdbWy (z.2 ^ 2) ∧ mdbWy (z.2 ^ 2) ≤ 1 := rbgTrap_bounds _
          have hc := convex_strict (mdbWy (z.2 ^ 2)) (mdbScaleU p.1) (67 / 20) (25 / 12) (7 / 2)
            hwy_b.1 hwy_b.2 hsu.1 (by linarith [hsu.2]) (by norm_num) (by norm_num)
          have hp2_def : p.2 = ((1 - mdbWy (z.2 ^ 2)) * mdbScaleU p.1 + (67 / 20 : ℝ) * mdbWy (z.2 ^ 2)) * z.2 := rfl
          have h_c_le : (1 - mdbWy (z.2 ^ 2)) * mdbScaleU p.1 + (67 / 20 : ℝ) * mdbWy (z.2 ^ 2) ≤ 7 / 2 := by
            linarith [hc.2]
          have h1 : |p.2| = ((1 - mdbWy (z.2 ^ 2)) * mdbScaleU p.1 + (67 / 20 : ℝ) * mdbWy (z.2 ^ 2)) * |z.2| := by
            rw [hp2_def, abs_mul, abs_of_pos (by linarith [hc.1])]
          rw [h1]
          have := mul_le_mul h_c_le hz2_abs (abs_nonneg z.2) (by norm_num)
          linarith
        have hp1_sq : p.1 ^ 2 < 6 ^ 2 := by rw [← sq_abs p.1]; exact sq_lt_sq' (by linarith [abs_nonneg p.1]) hp1_abs
        have hp2_1_sq : (p.2 + 1) ^ 2 < 4 ^ 2 := by
          have h_b := abs_lt.mp hp2_abs; exact sq_lt_sq' (by linarith) (by linarith)
        linarith
    exact ⟨hPhiDB_diffeo, hPhiDB_inv_exists, hPhiDB_vert_abs, hPhiDB_pos_y, hPhiDB_symm,
      hScaleU_bounds, hUB_mono, hUB_bij, hUB0, hUB_top_gt2, hUB_925_bounds.1,
      hYB_1920, hYB_54, hYB_2720, hThetas,
      hPhiDB_shelf, hPhiDB_shelf_circle, hDisk_outer, hCircle_bounds, hAnchors⟩
  rcases hBlock2 with ⟨hPhiDB_diffeo, hPhiDB_inv_exists, hPhiDB_vert_abs, hPhiDB_pos_y, hPhiDB_symm,
    hScaleU_bounds, hUB_mono, hUB_bij, hUB0, hUB_top_gt2, hUB_925_gt,
    hYB_1920, hYB_54, hYB_2720, hThetas,
    hPhiDB_shelf, hPhiDB_shelf_circle, hDisk_outer, hCircle_bounds, hAnchors⟩

  
  
  
  have hBlock3A :
      ContDiff ℝ (⊤ : ℕ∞) mdbRR0 ∧
      (∀ φ : ℝ, mdbRR0 (φ + 2 * Real.pi) = mdbRR0 φ) ∧
      (∀ φ : ℝ, 0 < mdbRR0 φ) ∧
      (∀ φ : ℝ, 0 ≤ Real.cos φ → mdbRR0 φ = rbgWaistCap φ) ∧
      (∀ φ : ℝ, Real.cos φ ≤ 0 →
        |mdbRR0 φ * Real.sin φ| ≤ 3 / 4 ∧
        ((mdbRR0 φ * Real.cos φ) / (15 / 16)) ^ 16 + ((mdbRR0 φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
      ContDiff ℝ (⊤ : ℕ∞) mdbRL0 ∧
      (∀ φ : ℝ, mdbRL0 (φ + 2 * Real.pi) = mdbRL0 φ) ∧
      (∀ φ : ℝ, 0 < mdbRL0 φ) ∧
      (∀ φ : ℝ, Real.cos φ ≤ 0 → mdbRL0 φ = rbgWaistCap φ) ∧
      (∀ φ : ℝ, 0 ≤ Real.cos φ →
        |mdbRL0 φ * Real.sin φ| ≤ 3 / 4 ∧
        ((mdbRL0 φ * Real.cos φ) / (15 / 16)) ^ 16 + ((mdbRL0 φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
      (∀ ψ : ℝ, mdbRBulb0 (ψ + 2 * Real.pi) = mdbRBulb0 ψ) ∧
      (∀ α β : ℝ, Real.cos α = Real.cos β → Real.sin α = Real.sin β →
        mdbRR0 α = mdbRR0 β ∧ mdbRL0 α = mdbRL0 β ∧ mdbRBulb0 α = mdbRBulb0 β) ∧
      (∀ φ : ℝ, Real.cos φ ≤ 0 →
        let q := (1 + mdbRR0 φ * Real.cos φ, mdbRR0 φ * Real.sin φ)
        3 / 8 ≤ q.1 ∧ q.1 ≤ 1 ∧
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = q) ∧
      (∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 →
        let q := mdbPhiDB z
        0 ≤ q.1 → q.1 ≤ 1 → |q.2| ≤ 3 / 4 →
        3 / 8 ≤ q.1 ∧ (q.1 - 1) ^ 2 + q.2 ^ 2 = mdbRR0 (polarAngle (q.1 - 1, q.2)) ^ 2) := by
    have hPhiDB_sm : ContDiff ℝ (⊤ : ℕ∞) mdbPhiDB := hPhiDB_diffeo.1
    clear symmStep_of_nonpos rbgTrap_deriv rbgTrap_strictMonoOn ift_mono
      hPhiDB_diffeo hPhiDB_inv_exists hScaleU_bounds hUB_925_gt hDisk_outer hAnchors
    have h_sqrt13_gt : (18 / 5 : ℝ) < Real.sqrt 13 := by
      have hsq : (18 / 5 : ℝ) ^ 2 < (Real.sqrt 13) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 13]
    have mdbLift_scale : ∀ (t : ℝ) (z : ℝ × ℝ), 0 < t →
        mdbLiftPosX (t * z.1, t * z.2) = mdbLiftPosX z := by
      intro t z ht; unfold mdbLiftPosX; dsimp only
      rw [show -(t * z.1) = t * (-z.1) by ring, polarAngle_scale t (z.2, -z.1) ht]
    have hTrig_congr : ∀ α β : ℝ, Real.cos α = Real.cos β → Real.sin α = Real.sin β →
        mdbRR0 α = mdbRR0 β ∧ mdbRL0 α = mdbRL0 β ∧ mdbRBulb0 α = mdbRBulb0 β := by
      intro α β hcos hsin
      have hRR : ∀ x y : ℝ, Real.cos x = Real.cos y → Real.sin x = Real.sin y →
          mdbRR0 x = mdbRR0 y := by
        intro x y hc hs; unfold mdbRR0
        have hcap : rbgWaistCap x = rbgWaistCap y := waistCap_sin_sq_eq x y (by rw [hs])
        rw [hc, hs, hcap]
      refine ⟨hRR α β hcos hsin, ?_, ?_⟩
      · unfold mdbRL0
        exact hRR (Real.pi - α) (Real.pi - β)
          (by rw [Real.cos_pi_sub, Real.cos_pi_sub, hcos])
          (by rw [Real.sin_pi_sub, Real.sin_pi_sub, hsin])
      · unfold mdbRBulb0; rw [hcos, hsin]
    have hRR0_per : ∀ φ : ℝ, mdbRR0 (φ + 2 * Real.pi) = mdbRR0 φ :=
      fun φ => (hTrig_congr _ _ (Real.cos_add_two_pi φ) (Real.sin_add_two_pi φ)).1
    have hRL0_per : ∀ φ : ℝ, mdbRL0 (φ + 2 * Real.pi) = mdbRL0 φ :=
      fun φ => (hTrig_congr _ _ (Real.cos_add_two_pi φ) (Real.sin_add_two_pi φ)).2.1
    have hRBulb0_per : ∀ ψ : ℝ, mdbRBulb0 (ψ + 2 * Real.pi) = mdbRBulb0 ψ :=
      fun ψ => (hTrig_congr _ _ (Real.cos_add_two_pi ψ) (Real.sin_add_two_pi ψ)).2.2
    have hYB_inv : Set.InvOn mdbYBdry mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6))
        (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := hUB_bij.invOn_invFunOn
    have hYB_mem : ∀ u ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)),
        mdbYBdry u ∈ Set.Icc 0 (Real.sqrt 13 / 6) :=
      fun u hu => Function.invFunOn_mem (hUB_bij.surjOn hu)
    have hYB_mono : StrictMonoOn mdbYBdry (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := by
      intro u₁ hu₁ u₂ hu₂ hlt; by_contra hle
      have h_ub := hUB_mono.monotoneOn (hYB_mem u₂ hu₂) (hYB_mem u₁ hu₁) (not_lt.mp hle)
      rw [hYB_inv.2 hu₂, hYB_inv.2 hu₁] at h_ub; linarith
    have hYB_0 : mdbYBdry (3 / 8) = 0 := by
      have := hYB_inv.1 (⟨le_rfl, by positivity⟩ : (0 : ℝ) ∈ Set.Icc 0 (Real.sqrt 13 / 6))
      rwa [hUB0] at this
    let c_circ : ℝ → ℝ × ℝ := fun θ => ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)
    let q_circ : ℝ → ℝ × ℝ := fun θ => mdbPhiDB (c_circ θ)
    have hc_circ_sm : ContDiff ℝ (⊤ : ℕ∞) c_circ :=
      (contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin)
    have hq_circ_sm : ContDiff ℝ (⊤ : ℕ∞) q_circ := hPhiDB_sm.comp hc_circ_sm
    have hc_circ_sq : ∀ θ : ℝ, (c_circ θ).1 ^ 2 + (c_circ θ).2 ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      intro θ; dsimp only [c_circ]
      calc ((3 / 4 : ℝ) * Real.cos θ) ^ 2 + ((3 / 4 : ℝ) * Real.sin θ) ^ 2
          = (3 / 4 : ℝ) ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
        _ = (3 / 4 : ℝ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hq_circ_neg : ∀ θ : ℝ, q_circ (-θ) = ((q_circ θ).1, -(q_circ θ).2) := by
      intro θ; dsimp only [q_circ, c_circ]; rw [Real.cos_neg, Real.sin_neg, mul_neg, (hPhiDB_symm _ _).2]
    have hXc_deriv : ∀ θ : ℝ,
        let s := (3 / 4 : ℝ) * Real.sin θ
        HasDerivAt (fun t : ℝ => (q_circ t).1) (s * (13 - 36 * s ^ 2)) θ := by
      intro θ; dsimp only
      have hs : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * Real.sin t) ((3 / 4 : ℝ) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul (3 / 4)
      have hc : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * Real.cos t) (-((3 / 4 : ℝ) * Real.sin θ)) θ := by
        refine ((Real.hasDerivAt_cos θ).const_mul (3 / 4)).congr_deriv ?_; ring
      have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin t) ^ 2)
          (24 * ((3 / 4 : ℝ) * Real.sin θ) * ((3 / 4 : ℝ) * Real.cos θ)) θ := by
        refine ((hasDerivAt_const θ (1 / 2 : ℝ)).add ((hs.pow 2).const_mul 12)).congr_deriv ?_; ring
      have h_eq_fn : (fun t : ℝ => (q_circ t).1) =
          fun t : ℝ => (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin t) ^ 2) * ((3 / 4 : ℝ) * Real.cos t) := rfl
      rw [h_eq_fn]; refine (h1.mul hc).congr_deriv ?_
      have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      calc 24 * (3 / 4 * Real.sin θ) * (3 / 4 * Real.cos θ) * (3 / 4 * Real.cos θ) +
            (1 / 2 + 12 * (3 / 4 * Real.sin θ) ^ 2) * -(3 / 4 * Real.sin θ)
          = (3 / 4 * Real.sin θ) * (13 - 36 * (3 / 4 * Real.sin θ) ^ 2) +
            (81 / 8 : ℝ) * Real.sin θ * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 - 1) := by ring
        _ = (3 / 4 * Real.sin θ) * (13 - 36 * (3 / 4 * Real.sin θ) ^ 2) := by rw [hcs]; ring
    have hcos_sqrt_of_nonneg : ∀ θ : ℝ, 0 ≤ Real.cos θ →
        (3 / 4 : ℝ) * Real.cos θ = Real.sqrt (9 / 16 - ((3 / 4 : ℝ) * Real.sin θ) ^ 2) := by
      intro θ hcos
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4 : ℝ) * Real.cos θ)]
      congr 1; have := hc_circ_sq θ; dsimp only [c_circ] at this; linarith
    have hXc_eq_ubdry : ∀ θ : ℝ, 0 ≤ Real.cos θ →
        (q_circ θ).1 = mdbUBdry |(3 / 4 : ℝ) * Real.sin θ| := by
      intro θ hcos
      change (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * ((3 / 4 : ℝ) * Real.cos θ) =
        (1 / 2 + 12 * |(3 / 4 : ℝ) * Real.sin θ| ^ 2) * Real.sqrt (9 / 16 - |(3 / 4 : ℝ) * Real.sin θ| ^ 2)
      rw [sq_abs, hcos_sqrt_of_nonneg θ hcos]
    let θ_of : ℝ → ℝ := fun u => Real.arcsin ((4 / 3 : ℝ) * mdbYBdry u)
    have hθ_of_props : ∀ u ∈ Set.Icc (3 / 8) (27 / 20),
        0 ≤ θ_of u ∧ θ_of u < Real.pi / 6 ∧ 0 < Real.cos (θ_of u) ∧
        (3 / 4 : ℝ) * Real.sin (θ_of u) = mdbYBdry u ∧ (q_circ (θ_of u)).1 = u := by
      intro u hu
      have hu_full : u ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨hu.1, by linarith [hu.2, hUB_top_gt2]⟩
      have hyb_mem := hYB_mem u hu_full
      have hyb_lt_925 : mdbYBdry u < 9 / 25 := lt_of_le_of_lt
        (hYB_mono.monotoneOn hu_full ⟨by norm_num, by linarith [hUB_top_gt2]⟩ hu.2) hYB_2720
      have harg_nn : 0 ≤ (4 / 3 : ℝ) * mdbYBdry u := by linarith [hyb_mem.1]
      have harg_lt : (4 / 3 : ℝ) * mdbYBdry u < 1 / 2 := by linarith
      have hθ_nn : 0 ≤ θ_of u := Real.arcsin_nonneg.mpr harg_nn
      have hθ_lt : θ_of u < Real.pi / 6 := by
        dsimp only [θ_of]
        have h_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [← h_half]; exact Real.arcsin_lt_arcsin (by linarith) harg_lt (by norm_num)
      have hcos_pos : 0 < Real.cos (θ_of u) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsin_eq : (3 / 4 : ℝ) * Real.sin (θ_of u) = mdbYBdry u := by
        dsimp only [θ_of]; rw [Real.sin_arcsin (by linarith) (by linarith)]; ring
      exact ⟨hθ_nn, hθ_lt, hcos_pos, hsin_eq,
        by rw [hXc_eq_ubdry (θ_of u) hcos_pos.le, hsin_eq, abs_of_nonneg hyb_mem.1, hYB_inv.2 hu_full]⟩
    have hθ_of_shelf : ∀ u ∈ Set.Icc (19 / 20) (5 / 4), q_circ (θ_of u) = (u, 3 / 4) := by
      intro u hu
      have hp := hθ_of_props u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_full : u ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) :=
        ⟨by linarith [hu.1], by linarith [hu.2, hUB_top_gt2]⟩
      have hyb_sh : mdbYBdry u ∈ Set.Icc (mdbYBdry (19 / 20)) (mdbYBdry (5 / 4)) :=
        ⟨hYB_mono.monotoneOn ⟨by norm_num, by linarith [hUB_top_gt2]⟩ hu_full hu.1,
         hYB_mono.monotoneOn hu_full ⟨by norm_num, by linarith [hUB_top_gt2]⟩ hu.2⟩
      dsimp only [q_circ, c_circ]
      rw [hcos_sqrt_of_nonneg _ hp.2.2.1.le, hp.2.2.2.1, hPhiDB_shelf _ hyb_sh, hYB_inv.2 hu_full]
    have hθ_of_mono : StrictMonoOn θ_of (Set.Icc (3 / 8) (27 / 20)) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      have hu₁_f : u₁ ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨hu₁.1, by linarith [hu₁.2, hUB_top_gt2]⟩
      have hu₂_f : u₂ ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨hu₂.1, by linarith [hu₂.2, hUB_top_gt2]⟩
      have hyb_lt : mdbYBdry u₁ < mdbYBdry u₂ := hYB_mono hu₁_f hu₂_f hlt
      have hyb₂_lt : mdbYBdry u₂ < 9 / 25 := lt_of_le_of_lt
        (hYB_mono.monotoneOn hu₂_f ⟨by norm_num, by linarith [hUB_top_gt2]⟩ hu₂.2) hYB_2720
      have hyb₁_nn : 0 ≤ mdbYBdry u₁ := (hYB_mem u₁ hu₁_f).1
      exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)
    let θ45 := θ_of (4 / 5)
    let θ54 := θ_of (5 / 4)
    have hs_θ54 : (3 / 4 : ℝ) * Real.sin θ54 = mdbYBdry (5 / 4) :=
      (hθ_of_props (5 / 4) ⟨by norm_num, by norm_num⟩).2.2.2.1
    have hs_θ1920 : (3 / 4 : ℝ) * Real.sin mdbTheta1920 = mdbYBdry (19 / 20) :=
      (hθ_of_props (19 / 20) ⟨by norm_num, by norm_num⟩).2.2.2.1
    have hθ0_eq : θ_of (3 / 8) = 0 := by dsimp only [θ_of]; rw [hYB_0, mul_zero, Real.arcsin_zero]
    have hθ45_pos : 0 < θ45 := by
      rw [← hθ0_eq]; exact hθ_of_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hθ45_lt_1920 : θ45 < mdbTheta1920 :=
      hθ_of_mono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hθ2120_lt_54 : mdbTheta2120 < θ54 :=
      hθ_of_mono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hθ54_lt_pi6 : θ54 < Real.pi / 6 := (hθ_of_props (5 / 4) ⟨by norm_num, by norm_num⟩).2.1
    have hWaist_cut_avoid : ∀ θ ∈ Set.Ioo (-θ54) θ54,
        ¬ (0 ≤ (q_circ θ).1 - 1 ∧ (q_circ θ).2 = 0) := by
      intro θ hθ ⟨hge, hy0⟩
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hs0 : (3 / 4 : ℝ) * Real.sin θ = 0 := by
        by_contra hne
        have := (hPhiDB_vert_abs (c_circ θ)).2 hne
        change (25 / 12 : ℝ) * |(c_circ θ).2| < |(q_circ θ).2| at this
        rw [hy0, abs_zero] at this; linarith [abs_nonneg (c_circ θ).2]
      have hx_eq : (q_circ θ).1 = 3 / 8 := by rw [hXc_eq_ubdry θ hcos_pos.le, hs0, abs_zero, hUB0]
      linarith
    have hWaistAng_sm : ContDiffOn ℝ (⊤ : ℕ∞) mdbWaistAng (Set.Ioo (-θ54) θ54) := by
      rw [isOpen_Ioo.contDiffOn_iff]; intro θ hθ
      let γw : ℝ → ℝ × ℝ := fun t => ((q_circ t).1 - 1, (q_circ t).2)
      have hγw_sm : ContDiff ℝ (⊤ : ℕ∞) γw :=
        ((contDiff_fst.comp hq_circ_sm).sub contDiff_const).prodMk (contDiff_snd.comp hq_circ_sm)
      exact ContDiffAt.comp (g := mdbLiftPosX) θ
        (mdbLift_props (γw θ) (hWaist_cut_avoid θ hθ)).2.2.2 hγw_sm.contDiffAt
    have hWaistAng_deriv_pos_branch : ∀ θ ∈ Set.Ico 0 mdbTheta2120,
        deriv mdbWaistAng θ < 0 := by
      intro θ hθ
      have hθ_54 : θ ∈ Set.Ioo (-θ54) θ54 :=
        ⟨by linarith [hθ.1, hThetas.1, hThetas.2.1], lt_trans hθ.2 hθ2120_lt_54⟩
      let γw : ℝ → ℝ × ℝ := fun t => ((q_circ t).1 - 1, (q_circ t).2)
      have hγw_sm : ContDiff ℝ (⊤ : ℕ∞) γw :=
        ((contDiff_fst.comp hq_circ_sm).sub contDiff_const).prodMk (contDiff_snd.comp hq_circ_sm)
      have hγw_diff : DifferentiableAt ℝ γw θ := hγw_sm.contDiffAt.differentiableAt (by simp)
      have hd_lift := mdbLift_hasDerivAt γw θ hγw_diff (hWaist_cut_avoid θ hθ_54)
      change HasDerivAt mdbWaistAng _ θ at hd_lift; rw [hd_lift.deriv]
      have hcut := hWaist_cut_avoid θ hθ_54
      have hden_pos : 0 < (γw θ).1 ^ 2 + (γw θ).2 ^ 2 := by
        by_contra hle
        have h1 : (γw θ).1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (γw θ).2]) (sq_nonneg _))
        have h2 : (γw θ).2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (γw θ).1]) (sq_nonneg _))
        exact hcut ⟨by linarith, h2⟩
      have hd_γw1 : (deriv γw θ).1 =
          ((3 / 4 : ℝ) * Real.sin θ) * (13 - 36 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) := by
        have h1 : HasDerivAt (fun t => (γw t).1) (deriv γw θ).1 θ :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ hγw_diff.hasDerivAt
        exact h1.unique ((hXc_deriv θ).sub_const 1)
      apply div_neg_of_neg_of_pos _ hden_pos
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · have hq0 : q_circ 0 = (3 / 8, 0) := by
          ext
          · rw [hXc_eq_ubdry 0 (by rw [Real.cos_zero]; norm_num), Real.sin_zero, mul_zero, abs_zero, hUB0]
          · dsimp [q_circ, c_circ, mdbPhiDB, mdbPhi2, mdbPhi1]; rw [Real.sin_zero]; ring
        have hev_y : (fun t => (γw t).2) =ᶠ[nhds 0] fun t => (21 / 10 : ℝ) * Real.sin t := by
          filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hθ45_pos, hθ45_pos⟩ : (0 : ℝ) ∈ Set.Ioo (-θ45) θ45)]
            with t ht
          have hcos_t : 0 < Real.cos t :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos],
              by linarith [ht.2, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩
          have hsin_abs : |(3 / 4 : ℝ) * Real.sin t| < mdbYBdry (4 / 5) := by
            have hs_45 := (hθ_of_props (4 / 5) ⟨by norm_num, by norm_num⟩).2.2.2.1
            have h1 : Real.sin (-θ45) < Real.sin t := Real.strictMonoOn_sin
              ⟨by linarith [hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos], by linarith [hθ45_pos, Real.pi_pos]⟩
              ⟨by linarith [ht.1, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos],
               by linarith [ht.2, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩ ht.1
            have h2 : Real.sin t < Real.sin θ45 := Real.strictMonoOn_sin
              ⟨by linarith [ht.1, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos],
               by linarith [ht.2, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩
              ⟨by linarith [hθ45_pos, Real.pi_pos], by linarith [hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩ ht.2
            rw [Real.sin_neg] at h1; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
          have hy45_lt : mdbYBdry (4 / 5) < 9 / 25 := lt_trans
            (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
          have hwy0 : mdbWy (((3 / 4 : ℝ) * Real.sin t) ^ 2) = 0 := by
            have hsq : ((3 / 4 : ℝ) * Real.sin t) ^ 2 < (9 / 25 : ℝ) ^ 2 := by
              rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((3 / 4 : ℝ) * Real.sin t)]) (lt_trans hsin_abs hy45_lt)
            exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
          have hx_lt : (q_circ t).1 < 4 / 5 := by
            rw [hXc_eq_ubdry t hcos_t.le]
            calc mdbUBdry |(3 / 4 : ℝ) * Real.sin t|
                < mdbUBdry (mdbYBdry (4 / 5)) := hUB_mono ⟨abs_nonneg _, by linarith⟩
                  (hYB_mem (4 / 5) ⟨by norm_num, by linarith⟩) hsin_abs
              _ = 4 / 5 := hYB_inv.2 ⟨by norm_num, by linarith⟩
          have hx_nn : 0 ≤ (q_circ t).1 := by rw [hXc_eq_ubdry t hcos_t.le]; unfold mdbUBdry; positivity
          have hx_sq : ((q_circ t).1) ^ 2 < (4 / 5 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hx_lt
          have hw1_0 : mdbW1 (((q_circ t).1) ^ 2) = 0 :=
            rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
          have hw2_0 : mdbW2 (((q_circ t).1) ^ 2) = 0 :=
            rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
          change ((1 - mdbWy (((3 / 4 : ℝ) * Real.sin t) ^ 2)) * mdbScaleU (q_circ t).1 +
            (67 / 20 : ℝ) * mdbWy (((3 / 4 : ℝ) * Real.sin t) ^ 2)) * ((3 / 4 : ℝ) * Real.sin t) = _
          rw [hwy0]; unfold mdbScaleU; rw [hw1_0, hw2_0]; ring
        have hd_γw2 : (deriv γw 0).2 = 21 / 10 := by
          have h1 : HasDerivAt (fun t => (γw t).2) (deriv γw 0).2 0 :=
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt 0 hγw_diff.hasDerivAt
          have h2 : HasDerivAt (fun t => (21 / 10 : ℝ) * Real.sin t) (21 / 10) 0 := by
            simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).const_mul (21 / 10)
          exact h1.unique (h2.congr_of_eventuallyEq hev_y)
        have hγw0 : γw 0 = (-5 / 8, 0) := by dsimp [γw]; rw [hq0]; norm_num
        rw [hγw0, hd_γw1, hd_γw2, Real.sin_zero]; norm_num
      · have hev_pos : ∀ t ∈ Set.Ioo 0 θ54,
            (γw t).2 = (14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.sin t) +
              mdbW1 (((q_circ t).1) ^ 2) * (3 / 4 - (14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.sin t)) := by
          intro t ht
          have hcos_t : 0 < Real.cos t :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hθ54_lt_pi6, Real.pi_pos]⟩
          have hsin_pos : 0 < Real.sin t :=
            Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hθ54_lt_pi6, Real.pi_pos])
          set s := (3 / 4 : ℝ) * Real.sin t
          have hs_pos : 0 < s := by positivity
          have hs_lt54 : s < mdbYBdry (5 / 4) := by
            have hlt_s : Real.sin t < Real.sin θ54 := Real.strictMonoOn_sin
              ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hθ54_lt_pi6, Real.pi_pos]⟩
              ⟨by linarith [ht.1, ht.2, Real.pi_pos], by linarith [hθ54_lt_pi6, Real.pi_pos]⟩ ht.2
            dsimp only [s]; linarith
          have hy54_lt925 : mdbYBdry (5 / 4) < 9 / 25 := lt_trans
            (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
          have hs_lt925 : s < 9 / 25 := lt_trans hs_lt54 hy54_lt925
          have hwy0 : mdbWy (s ^ 2) = 0 :=
            rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [sq_lt_sq' (by linarith : -(9 / 25 : ℝ) < s) hs_lt925]) (by norm_num))
          have hx_eq : (q_circ t).1 = mdbUBdry s := by rw [hXc_eq_ubdry t hcos_t.le, abs_of_pos hs_pos]
          have hs_mem : s ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨hs_pos.le, by linarith⟩
          have hx_lt54 : (q_circ t).1 < 5 / 4 := by
            rw [hx_eq]
            calc mdbUBdry s < mdbUBdry (mdbYBdry (5 / 4)) :=
                  hUB_mono hs_mem (hYB_mem (5 / 4) ⟨by norm_num, by linarith⟩) hs_lt54
              _ = 5 / 4 := hYB_inv.2 ⟨by norm_num, by linarith⟩
          have hx_pos : 0 < (q_circ t).1 := by
            rw [hx_eq]; calc (0 : ℝ) < 3 / 8 := by norm_num
              _ = mdbUBdry 0 := hUB0.symm
              _ < mdbUBdry s := hUB_mono ⟨le_rfl, by positivity⟩ hs_mem hs_pos
          have hw2_0 : mdbW2 (((q_circ t).1) ^ 2) = 0 :=
            rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [sq_lt_sq' (by linarith : -(5 / 4 : ℝ) < (q_circ t).1) hx_lt54]) (by norm_num))
          change ((1 - mdbWy (s ^ 2)) * mdbScaleU (q_circ t).1 + (67 / 20 : ℝ) * mdbWy (s ^ 2)) * s = _
          rw [hwy0]; unfold mdbScaleU
          rw [hw2_0, Real.sqrt_sq hx_pos.le, show mdbYBdry ((q_circ t).1) = s by rw [hx_eq]; exact hYB_inv.1 hs_mem]
          field_simp [hs_pos.ne']; ring
        have hθ_ioo : θ ∈ Set.Ioo 0 θ54 := ⟨hθ_pos, lt_trans hθ.2 hθ2120_lt_54⟩
        have hcos_pos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hθ_ioo.2, hθ54_lt_pi6, Real.pi_pos]⟩
        have hsin_pos : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [hθ_ioo.2, hθ54_lt_pi6, Real.pi_pos])
        set s₀ := (3 / 4 : ℝ) * Real.sin θ
        have hs₀_pos : 0 < s₀ := by positivity
        have hs₀_lt925 : s₀ < 9 / 25 := by
          have hlt_s : Real.sin θ < Real.sin θ54 := Real.strictMonoOn_sin
            ⟨by linarith [Real.pi_pos], by linarith [hθ_ioo.2, hθ54_lt_pi6, Real.pi_pos]⟩
            ⟨by linarith [hθ_ioo.1, hθ_ioo.2, Real.pi_pos], by linarith [hθ54_lt_pi6, Real.pi_pos]⟩ hθ_ioo.2
          have hy54_lt : mdbYBdry (5 / 4) < 9 / 25 := lt_trans
            (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
          dsimp only [s₀]; linarith
        have hx_deriv_pos : 0 < (deriv γw θ).1 := by
          rw [hd_γw1]
          have hsq : s₀ ^ 2 < (9 / 25 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hs₀_lt925
          exact mul_pos hs₀_pos (by linarith)
        have hy_pos : 0 < (γw θ).2 := by
          have hw1_b := rbgTrap_bounds ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / ((19 / 20 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2))
          have h_eq' : (γw θ).2 = (1 - mdbW1 (((q_circ θ).1) ^ 2)) * ((14 / 5 : ℝ) * s₀) +
              mdbW1 (((q_circ θ).1) ^ 2) * (3 / 4 : ℝ) := by rw [hev_pos θ hθ_ioo]; ring
          rw [h_eq']; unfold mdbW1
          have ht1 : 0 ≤ (1 - rbgTrap ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / ((19 / 20 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2))) *
              ((14 / 5 : ℝ) * s₀) := mul_nonneg (sub_nonneg.mpr hw1_b.2) (by positivity)
          by_cases hw_pos : 0 < rbgTrap ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / ((19 / 20 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2))
          · linarith [mul_pos hw_pos (by norm_num : (0 : ℝ) < 3 / 4)]
          · rw [le_antisymm (not_lt.mp hw_pos) hw1_b.1]; positivity
        by_cases h1920 : θ ≤ mdbTheta1920
        · have hs₀_le : s₀ ≤ mdbYBdry (19 / 20) := by
            have hle_s : Real.sin θ ≤ Real.sin mdbTheta1920 := Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [Real.pi_pos], by linarith [hθ_ioo.2, hθ54_lt_pi6, Real.pi_pos]⟩
              ⟨by linarith [hThetas.1, Real.pi_pos], by linarith [hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩ h1920
            dsimp only [s₀]; linarith
          have hx_le1920 : (q_circ θ).1 ≤ 19 / 20 := by
            rw [hXc_eq_ubdry θ hcos_pos.le, abs_of_pos hs₀_pos]
            calc mdbUBdry s₀ ≤ mdbUBdry (mdbYBdry (19 / 20)) :=
                  hUB_mono.monotoneOn ⟨hs₀_pos.le, by linarith⟩ (hYB_mem (19 / 20) ⟨by norm_num, by linarith⟩) hs₀_le
              _ = 19 / 20 := hYB_inv.2 ⟨by norm_num, by linarith⟩
          have hx_sub_neg : (γw θ).1 < 0 := by dsimp [γw]; linarith
          set D_w1 : ℝ := (19 / 20 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2
          have hDw1_pos : 0 < D_w1 := by dsimp [D_w1]; norm_num
          have hd_w1x : HasDerivAt (fun t => mdbW1 (((q_circ t).1) ^ 2))
              (deriv rbgTrap ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / D_w1) *
                (2 * (q_circ θ).1 * (deriv γw θ).1 / D_w1)) θ := by
            unfold mdbW1
            have hqx : HasDerivAt (fun t => (q_circ t).1) (deriv γw θ).1 θ := by rw [hd_γw1]; exact hXc_deriv θ
            have hsq_d : HasDerivAt (fun t => ((q_circ t).1) ^ 2 - (4 / 5 : ℝ) ^ 2)
                (2 * (q_circ θ).1 * (deriv γw θ).1) θ := by refine ((hqx.pow 2).sub_const _).congr_deriv ?_; ring
            have h_in := hsq_d.div_const D_w1
            have h_out : HasDerivAt rbgTrap
                (deriv rbgTrap ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / D_w1))
                ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / D_w1) :=
              (rbgTrap_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
            refine (h_out.scomp θ h_in).congr_deriv ?_; simp only [smul_eq_mul]; ring
          set dw1 := deriv rbgTrap ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / D_w1) *
            (2 * (q_circ θ).1 * (deriv γw θ).1 / D_w1)
          have hdw1_nn : 0 ≤ dw1 := by
            have hx_nn : 0 ≤ (q_circ θ).1 := by rw [hXc_eq_ubdry θ hcos_pos.le]; unfold mdbUBdry; positivity
            have hd_tr := rbgTrap_deriv_nonneg ((((q_circ θ).1) ^ 2 - (4 / 5 : ℝ) ^ 2) / D_w1)
            dsimp [dw1]; positivity
          have hd_s : HasDerivAt (fun t => (3 / 4 : ℝ) * Real.sin t) ((3 / 4 : ℝ) * Real.cos θ) θ :=
            (Real.hasDerivAt_sin θ).const_mul (3 / 4)
          have hd_rhs : HasDerivAt
              (fun t => (14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.sin t) +
                mdbW1 (((q_circ t).1) ^ 2) * (3 / 4 - (14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.sin t)))
              ((1 - mdbW1 (((q_circ θ).1) ^ 2)) * ((14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.cos θ)) +
                dw1 * (3 / 4 - (14 / 5 : ℝ) * s₀)) θ := by
            have hp1 := hd_s.const_mul (14 / 5 : ℝ)
            have hp2 := hd_w1x.mul ((hd_s.const_mul (14 / 5 : ℝ)).const_sub (3 / 4 : ℝ))
            refine (hp1.add hp2).congr_deriv ?_; simp only [s₀]; ring
          have hev_nhds : (fun t => (γw t).2) =ᶠ[nhds θ]
              fun t => (14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.sin t) +
                mdbW1 (((q_circ t).1) ^ 2) * (3 / 4 - (14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.sin t)) := by
            filter_upwards [isOpen_Ioo.mem_nhds hθ_ioo] with t ht; exact hev_pos t ht
          have hd_γw2_eq : (deriv γw θ).2 =
              (1 - mdbW1 (((q_circ θ).1) ^ 2)) * ((14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.cos θ)) +
                dw1 * (3 / 4 - (14 / 5 : ℝ) * s₀) := by
            have h1 : HasDerivAt (fun t => (γw t).2) (deriv γw θ).2 θ :=
              (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ hγw_diff.hasDerivAt
            exact h1.unique (hd_rhs.congr_of_eventuallyEq hev_nhds)
          have hy_deriv_nn : 0 ≤ (deriv γw θ).2 := by
            rw [hd_γw2_eq]
            have hw1_le1 : mdbW1 (((q_circ θ).1) ^ 2) ≤ 1 := (rbgTrap_bounds _).2
            have ht1 : 0 ≤ (1 - mdbW1 (((q_circ θ).1) ^ 2)) * ((14 / 5 : ℝ) * ((3 / 4 : ℝ) * Real.cos θ)) :=
              mul_nonneg (sub_nonneg.mpr hw1_le1) (by positivity)
            have ht2 : 0 ≤ dw1 * (3 / 4 - (14 / 5 : ℝ) * s₀) := mul_nonneg hdw1_nn (by linarith [hs₀_le, hYB_1920])
            linarith
          linarith [mul_nonpos_of_nonpos_of_nonneg hx_sub_neg.le hy_deriv_nn, mul_pos hy_pos hx_deriv_pos]
        · have hgt_1920 : mdbTheta1920 < θ := lt_of_not_ge h1920
          have hev_const : (fun t => (γw t).2) =ᶠ[nhds θ] fun _ => (3 / 4 : ℝ) := by
            filter_upwards [isOpen_Ioo.mem_nhds (⟨hgt_1920, lt_trans hθ.2 hθ2120_lt_54⟩ : θ ∈ Set.Ioo mdbTheta1920 θ54)]
              with t ht
            have hcos_t : 0 < Real.cos t :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, hThetas.1, Real.pi_pos], by linarith [ht.2, hθ54_lt_pi6, Real.pi_pos]⟩
            have hs_gt : mdbYBdry (19 / 20) < (3 / 4 : ℝ) * Real.sin t := by
              have hlt_s : Real.sin mdbTheta1920 < Real.sin t := Real.strictMonoOn_sin
                ⟨by linarith [hThetas.1, Real.pi_pos], by linarith [hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩
                ⟨by linarith [ht.1, hThetas.1, Real.pi_pos], by linarith [ht.2, hθ54_lt_pi6, Real.pi_pos]⟩ ht.1
              linarith
            have hs_pos : 0 < (3 / 4 : ℝ) * Real.sin t := by
              have h0_19 : 0 < mdbYBdry (19 / 20) := by
                rw [← hYB_0]; exact hYB_mono ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
              linarith
            have hs_lt925 : (3 / 4 : ℝ) * Real.sin t < 9 / 25 := by
              have hlt_s : Real.sin t < Real.sin θ54 := Real.strictMonoOn_sin
                ⟨by linarith [ht.1, hThetas.1, Real.pi_pos], by linarith [ht.2, hθ54_lt_pi6, Real.pi_pos]⟩
                ⟨by linarith [ht.1, ht.2, hThetas.1, Real.pi_pos], by linarith [hθ54_lt_pi6, Real.pi_pos]⟩ ht.2
              have hy54_lt : mdbYBdry (5 / 4) < 9 / 25 := lt_trans
                (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
              linarith
            have hx_gt : 19 / 20 < (q_circ t).1 := by
              rw [hXc_eq_ubdry t hcos_t.le, abs_of_pos hs_pos]
              calc (19 / 20 : ℝ) = mdbUBdry (mdbYBdry (19 / 20)) := (hYB_inv.2 ⟨by norm_num, by linarith⟩).symm
                _ < mdbUBdry ((3 / 4 : ℝ) * Real.sin t) :=
                  hUB_mono (hYB_mem (19 / 20) ⟨by norm_num, by linarith⟩) ⟨hs_pos.le, by linarith⟩ hs_gt
            have hw1_1 : mdbW1 (((q_circ t).1) ^ 2) = 1 :=
              rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith [sq_lt_sq' (by linarith : -(q_circ t).1 < 19 / 20) hx_gt]))
            rw [hev_pos t ⟨lt_trans hThetas.1 ht.1, ht.2⟩, hw1_1]; ring
          have hd_γw2_0 : (deriv γw θ).2 = 0 := by
            have h1 : HasDerivAt (fun t => (γw t).2) (deriv γw θ).2 θ :=
              (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ hγw_diff.hasDerivAt
            exact h1.unique ((hasDerivAt_const θ (3 / 4 : ℝ)).congr_of_eventuallyEq hev_const)
          rw [hd_γw2_0, mul_zero, zero_sub, neg_lt_zero]; exact mul_pos hy_pos hx_deriv_pos
    have hWaistAng_deriv_neg : ∀ θ ∈ Set.Ioo (-mdbTheta2120) mdbTheta2120,
        deriv mdbWaistAng θ < 0 := by
      intro θ hθ
      by_cases hnn : 0 ≤ θ
      · exact hWaistAng_deriv_pos_branch θ ⟨hnn, hθ.2⟩
      · have hneg : θ < 0 := not_le.mp hnn
        have h_sym_ev : mdbWaistAng =ᶠ[nhds θ] fun t => 2 * Real.pi - mdbWaistAng (-t) := by
          filter_upwards [isOpen_Ioo.mem_nhds (⟨hθ.1, hneg⟩ : θ ∈ Set.Ioo (-mdbTheta2120) 0)] with t ht
          have hsin_pos : 0 < Real.sin (-t) :=
            Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht.2) (by linarith [ht.1, hThetas.2.2, Real.pi_pos])
          have hy_pos : 0 < (q_circ (-t)).2 := hPhiDB_pos_y (c_circ (-t)) (by dsimp [c_circ]; positivity)
          have hq_t : q_circ t = ((q_circ (-t)).1, -(q_circ (-t)).2) := by
            have := hq_circ_neg (-t); rw [neg_neg] at this; exact this
          unfold mdbWaistAng
          change mdbLiftPosX ((q_circ t).1 - 1, (q_circ t).2) =
            2 * Real.pi - mdbLiftPosX ((q_circ (-t)).1 - 1, (q_circ (-t)).2)
          rw [hq_t]; exact mdbLift_refl_y ((q_circ (-t)).1 - 1) ((q_circ (-t)).2) hy_pos
        have hm_in : -θ ∈ Set.Ioo (-θ54) θ54 :=
          ⟨by linarith [hneg, hThetas.1, hThetas.2.1, hθ2120_lt_54], by linarith [hθ.1, hθ2120_lt_54]⟩
        have hd_m : HasDerivAt mdbWaistAng (deriv mdbWaistAng (-θ)) (-θ) :=
          ((hWaistAng_sm.contDiffAt (isOpen_Ioo.mem_nhds hm_in)).differentiableAt (by simp)).hasDerivAt
        have hd_comp : HasDerivAt (fun t => mdbWaistAng (-t)) (-deriv mdbWaistAng (-θ)) θ := by
          refine (hd_m.scomp θ (hasDerivAt_id' θ).neg).congr_deriv ?_; simp only [smul_eq_mul]; ring
        have hd_rhs : HasDerivAt (fun t => 2 * Real.pi - mdbWaistAng (-t)) (deriv mdbWaistAng (-θ)) θ := by
          refine (hd_comp.const_sub (2 * Real.pi)).congr_deriv ?_; ring
        rw [(hd_rhs.congr_of_eventuallyEq h_sym_ev).deriv]
        exact hWaistAng_deriv_pos_branch (-θ) ⟨by linarith, by linarith [hθ.1]⟩
    have h2120_pos : 0 < mdbTheta2120 := lt_trans hThetas.1 hThetas.2.1
    have hWaist_sub : Set.Icc (-mdbTheta2120) mdbTheta2120 ⊆ Set.Ioo (-θ54) θ54 :=
      fun t ht => ⟨by linarith [ht.1, hθ2120_lt_54], by linarith [ht.2, hθ2120_lt_54]⟩
    have hWaist_ift := ift_anti (-mdbTheta2120) mdbTheta2120 mdbWaistAng (by linarith)
      (hWaistAng_sm.continuousOn.mono hWaist_sub)
      (hWaistAng_sm.mono (fun t ht => hWaist_sub ⟨ht.1.le, ht.2.le⟩))
      hWaistAng_deriv_neg
    have hWaistAng_top : mdbWaistAng mdbTheta2120 = Real.pi / 2 - Real.arctan (1 / 15) := by
      have hq : q_circ mdbTheta2120 = (21 / 20, 3 / 4) := hθ_of_shelf (21 / 20) ⟨by norm_num, by norm_num⟩
      unfold mdbWaistAng
      change mdbLiftPosX ((q_circ mdbTheta2120).1 - 1, (q_circ mdbTheta2120).2) = _
      rw [hq, mdbLift_pos_y _ (by norm_num)]; dsimp only; norm_num
    have hWaistAng_bot : mdbWaistAng (-mdbTheta2120) = 3 * Real.pi / 2 + Real.arctan (1 / 15) := by
      have hq_pos : q_circ mdbTheta2120 = (21 / 20, 3 / 4) := hθ_of_shelf (21 / 20) ⟨by norm_num, by norm_num⟩
      have hq : q_circ (-mdbTheta2120) = (21 / 20, -3 / 4) := by rw [hq_circ_neg, hq_pos]; ext <;> dsimp <;> try ring
      unfold mdbWaistAng
      change mdbLiftPosX ((q_circ (-mdbTheta2120)).1 - 1, (q_circ (-mdbTheta2120)).2) = _
      rw [hq, mdbLift_neg_y _ (by norm_num)]; dsimp only
      rw [show ((21 / 20 : ℝ) - 1) / (-3 / 4) = -(1 / 15 : ℝ) by norm_num, Real.arctan_neg]; ring
    have hWaistAng_1920_pos : mdbWaistAng mdbTheta1920 = Real.pi / 2 + Real.arctan (1 / 15) := by
      have hq : q_circ mdbTheta1920 = (19 / 20, 3 / 4) := hθ_of_shelf (19 / 20) ⟨le_rfl, by norm_num⟩
      unfold mdbWaistAng
      change mdbLiftPosX ((q_circ mdbTheta1920).1 - 1, (q_circ mdbTheta1920).2) = _
      rw [hq, mdbLift_pos_y _ (by norm_num)]; dsimp only
      rw [show ((19 / 20 : ℝ) - 1) / (3 / 4) = -(1 / 15 : ℝ) by norm_num, Real.arctan_neg]; ring
    have hWaistAng_1920_neg : mdbWaistAng (-mdbTheta1920) = 3 * Real.pi / 2 - Real.arctan (1 / 15) := by
      have hq_pos : q_circ mdbTheta1920 = (19 / 20, 3 / 4) := hθ_of_shelf (19 / 20) ⟨le_rfl, by norm_num⟩
      have hq : q_circ (-mdbTheta1920) = (19 / 20, -3 / 4) := by rw [hq_circ_neg, hq_pos]; ext <;> dsimp <;> try ring
      unfold mdbWaistAng
      change mdbLiftPosX ((q_circ (-mdbTheta1920)).1 - 1, (q_circ (-mdbTheta1920)).2) = _
      rw [hq, mdbLift_neg_y _ (by norm_num)]; dsimp only; norm_num
    clear rbgTrap_deriv_nonneg mdbLift_refl_y mdbLift_hasDerivAt ift_anti
      hPhiDB_vert_abs hPhiDB_pos_y hc_circ_sm hXc_deriv hθ_of_mono hθ_of_shelf
      hθ0_eq hθ45_pos hθ45_lt_1920 hWaistAng_sm hWaistAng_deriv_pos_branch hWaistAng_deriv_neg
    let rr_else : ℝ → ℝ := fun φ =>
      let φ_red := mdbLiftPosX (Real.cos φ, Real.sin φ)
      let θ := Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120) φ_red
      let q := q_circ θ
      polarRadius (q.1 - 1, q.2)
    have h_atan15_pos : 0 < Real.arctan (1 / 15) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by norm_num)
    have h_rr_else_domain : ∀ φ : ℝ, Real.cos φ < 1 / 16 →
        ¬ (0 ≤ Real.cos φ ∧ Real.sin φ = 0) ∧
        mdbLiftPosX (Real.cos φ, Real.sin φ) ∈
          Set.Ioo (Real.pi / 2 - Real.arctan (1 / 15)) (3 * Real.pi / 2 + Real.arctan (1 / 15)) := by
      intro φ hcos_lt
      have hcut : ¬ (0 ≤ Real.cos φ ∧ Real.sin φ = 0) := by
        rintro ⟨hc_nn, hs0⟩
        have hc2 : (Real.cos φ) ^ 2 = 1 := by have := Real.cos_sq_add_sin_sq φ; rw [hs0] at this; linarith
        linarith [sq_lt_sq' (by linarith : -(1 / 16 : ℝ) < Real.cos φ) hcos_lt]
      refine ⟨hcut, ?_⟩
      by_cases hc_neg : Real.cos φ < 0
      · rw [mdbLift_neg_x _ hc_neg]; dsimp only
        exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (Real.sin φ / Real.cos φ)],
               by linarith [Real.arctan_lt_pi_div_two (Real.sin φ / Real.cos φ)]⟩
      · have hc_nn : 0 ≤ Real.cos φ := not_lt.mp hc_neg
        have hs2_gt : (15 / 16 : ℝ) ^ 2 < (Real.sin φ) ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq φ, sq_lt_sq' (by linarith : -(1 / 16 : ℝ) < Real.cos φ) hcos_lt]
        have hs_abs_gt : 15 / 16 < |Real.sin φ| := by
          rw [← sq_abs (Real.sin φ)] at hs2_gt; by_contra hle
          linarith [sq_le_sq' (by linarith [abs_nonneg (Real.sin φ)]) (not_lt.mp hle)]
        rcases lt_or_gt_of_ne (fun h0 => hcut ⟨hc_nn, h0⟩) with hs_neg | hs_pos
        · rw [mdbLift_neg_y _ hs_neg]; dsimp only
          have hs_lt : Real.sin φ < -15 / 16 := by rw [abs_of_neg hs_neg] at hs_abs_gt; linarith
          have h_div_le : Real.cos φ / Real.sin φ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hc_nn hs_neg.le
          have h_div_gt : -(1 / 15 : ℝ) < Real.cos φ / Real.sin φ := by
            rw [show Real.cos φ / Real.sin φ = -(Real.cos φ / (-Real.sin φ)) by ring,
                neg_lt_neg_iff, div_lt_iff₀ (neg_pos.mpr hs_neg)]; linarith
          have ha_gt : -Real.arctan (1 / 15) < Real.arctan (Real.cos φ / Real.sin φ) := by
            rw [← Real.arctan_neg]; exact Real.arctan_strictMono h_div_gt
          have ha_le : Real.arctan (Real.cos φ / Real.sin φ) ≤ 0 := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h_div_le
          exact ⟨by linarith [Real.pi_pos], by linarith⟩
        · rw [mdbLift_pos_y _ hs_pos]; dsimp only
          have hs_gt : 15 / 16 < Real.sin φ := by rwa [abs_of_pos hs_pos] at hs_abs_gt
          have h_div_nn : 0 ≤ Real.cos φ / Real.sin φ := div_nonneg hc_nn hs_pos.le
          have h_div_lt : Real.cos φ / Real.sin φ < 1 / 15 := by rw [div_lt_iff₀ hs_pos]; linarith
          have ha_nn : 0 ≤ Real.arctan (Real.cos φ / Real.sin φ) := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h_div_nn
          have ha_lt : Real.arctan (Real.cos φ / Real.sin φ) < Real.arctan (1 / 15) := Real.arctan_strictMono h_div_lt
          exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    have h_rr_else_sm : ContDiffOn ℝ (⊤ : ℕ∞) rr_else {φ : ℝ | Real.cos φ < 1 / 16} := by
      rw [(isOpen_lt Real.continuous_cos continuous_const).contDiffOn_iff]; intro φ hφ
      have hdom := h_rr_else_domain φ hφ
      have h_inv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120))
          (Set.Ioo (Real.pi / 2 - Real.arctan (1 / 15)) (3 * Real.pi / 2 + Real.arctan (1 / 15))) := by
        have := hWaist_ift.2.2; rwa [hWaistAng_top, hWaistAng_bot] at this
      have h_lift_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun α => mdbLiftPosX (Real.cos α, Real.sin α)) φ :=
        (mdbLift_props _ hdom.1).2.2.2.comp φ (Real.contDiff_cos.prodMk Real.contDiff_sin).contDiffAt
      let θ_fn : ℝ → ℝ := fun α =>
        Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120) (mdbLiftPosX (Real.cos α, Real.sin α))
      have h_θ_at : ContDiffAt ℝ (⊤ : ℕ∞) θ_fn φ :=
        ContDiffAt.comp (g := Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120)) φ
          (h_inv_sm.contDiffAt (isOpen_Ioo.mem_nhds hdom.2)) h_lift_at
      have h_vec_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun α => ((q_circ (θ_fn α)).1 - 1, (q_circ (θ_fn α)).2)) φ := by
        have hq_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun α => q_circ (θ_fn α)) φ := hq_circ_sm.contDiffAt.comp φ h_θ_at
        exact ((contDiffAt_fst.comp φ hq_at).sub contDiffAt_const).prodMk (contDiffAt_snd.comp φ hq_at)
      have h_θ_mem : θ_fn φ ∈ Set.Icc (-mdbTheta2120) mdbTheta2120 := by
        have hbij := hWaist_ift.2.1; rw [hWaistAng_top, hWaistAng_bot] at hbij
        exact Function.invFunOn_mem (hbij.surjOn ⟨hdom.2.1.le, hdom.2.2.le⟩)
      have h_cut_θ := hWaist_cut_avoid (θ_fn φ) (hWaist_sub h_θ_mem)
      have h_sq_pos : 0 < ((q_circ (θ_fn φ)).1 - 1) ^ 2 + ((q_circ (θ_fn φ)).2) ^ 2 := by
        by_contra hle
        have h1 : (q_circ (θ_fn φ)).1 - 1 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ (θ_fn φ)).2)]) (sq_nonneg _))
        have h2 : (q_circ (θ_fn φ)).2 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ (θ_fn φ)).1 - 1)]) (sq_nonneg _))
        exact h_cut_θ ⟨by linarith, h2⟩
      change ContDiffAt ℝ (⊤ : ℕ∞) (fun α => Real.sqrt (((q_circ (θ_fn α)).1 - 1) ^ 2 + ((q_circ (θ_fn α)).2) ^ 2)) φ
      exact (((contDiffAt_fst.comp φ h_vec_at).pow 2).add ((contDiffAt_snd.comp φ h_vec_at).pow 2)).sqrt h_sq_pos.ne'
    have h_rr_overlap : ∀ φ : ℝ, |Real.cos φ| < 1 / 16 → rr_else φ = rbgWaistCap φ := by
      intro φ hcos_abs
      have hcos_b := abs_lt.mp hcos_abs
      have hdom := h_rr_else_domain φ hcos_b.2
      have hs2_gt : (15 / 16 : ℝ) ^ 2 < (Real.sin φ) ^ 2 := by
        have hc2 : (Real.cos φ) ^ 2 < (1 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (Real.cos φ)]) hcos_abs
        linarith [Real.cos_sq_add_sin_sq φ]
      have hcap_eq : rbgWaistCap φ = (3 / 4 : ℝ) / |Real.sin φ| := waistCap_top φ (by linarith)
      have hs_abs_gt : 15 / 16 < |Real.sin φ| := by
        rw [← sq_abs (Real.sin φ)] at hs2_gt; by_contra hle
        linarith [sq_le_sq' (by linarith [abs_nonneg (Real.sin φ)]) (not_lt.mp hle)]
      set φ_red := mdbLiftPosX (Real.cos φ, Real.sin φ)
      set θ := Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120) φ_red
      have hbij := hWaist_ift.2.1; rw [hWaistAng_top, hWaistAng_bot] at hbij
      have hφ_icc : φ_red ∈ Set.Icc (Real.pi / 2 - Real.arctan (1 / 15)) (3 * Real.pi / 2 + Real.arctan (1 / 15)) :=
        ⟨hdom.2.1.le, hdom.2.2.le⟩
      have hθ_mem : θ ∈ Set.Icc (-mdbTheta2120) mdbTheta2120 := Function.invFunOn_mem (hbij.surjOn hφ_icc)
      have h_ang_eq : mdbWaistAng θ = φ_red := hbij.invOn_invFunOn.2 hφ_icc
      have hq2_abs : |(q_circ θ).2| = 3 / 4 := by
        have h_div_abs : |Real.cos φ / Real.sin φ| < 1 / 15 := by rw [abs_div, div_lt_iff₀ (by linarith)]; linarith
        have h_div_b := abs_lt.mp h_div_abs
        have ha_lt : Real.arctan (Real.cos φ / Real.sin φ) < Real.arctan (1 / 15) := Real.arctan_strictMono h_div_b.2
        have ha_gt : -Real.arctan (1 / 15) < Real.arctan (Real.cos φ / Real.sin φ) := by
          rw [← Real.arctan_neg]; exact Real.arctan_strictMono h_div_b.1
        have h19_mem_pos : mdbTheta1920 ∈ Set.Icc (-mdbTheta2120) mdbTheta2120 :=
          ⟨by linarith [hThetas.1, hThetas.2.1], hThetas.2.1.le⟩
        have h19_mem_neg : -mdbTheta1920 ∈ Set.Icc (-mdbTheta2120) mdbTheta2120 :=
          ⟨by linarith [hThetas.2.1], by linarith [hThetas.1, hThetas.2.1]⟩
        have hθ_ge_19 : mdbTheta1920 ≤ |θ| := by
          rcases lt_or_gt_of_ne (fun h0 : Real.sin φ = 0 => by rw [h0, abs_zero] at hs_abs_gt; norm_num at hs_abs_gt) with hs_neg | hs_pos
          · have hφ_gt : mdbWaistAng (-mdbTheta1920) < φ_red := by
              rw [hWaistAng_1920_neg]; dsimp [φ_red]; rw [mdbLift_neg_y _ hs_neg]; dsimp only; linarith
            have hθ_lt : θ < -mdbTheta1920 := by
              by_contra hge; linarith [hWaist_ift.1.antitoneOn h19_mem_neg hθ_mem (not_lt.mp hge), h_ang_eq]
            rw [abs_of_neg (by linarith [hThetas.1])]; linarith
          · have hφ_lt : φ_red < mdbWaistAng mdbTheta1920 := by
              rw [hWaistAng_1920_pos]; dsimp [φ_red]; rw [mdbLift_pos_y _ hs_pos]; dsimp only; linarith
            have hθ_gt : mdbTheta1920 < θ := by
              by_contra hle; linarith [hWaist_ift.1.antitoneOn hθ_mem h19_mem_pos (not_lt.mp hle), h_ang_eq]
            rw [abs_of_pos (lt_trans hThetas.1 hθ_gt)]; exact hθ_gt.le
        have hcos_θ : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, hThetas.2.2, Real.pi_pos],
            by linarith [hθ_mem.2, hThetas.2.2, Real.pi_pos]⟩
        have hsin_abs_eq : |Real.sin θ| = Real.sin |θ| := by
          rcases le_or_gt 0 θ with h0 | h0
          · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hθ_mem.2, hThetas.2.2, Real.pi_pos]))]
          · rw [abs_of_neg h0, Real.sin_neg, abs_of_neg (by
              have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h0) (by linarith [hθ_mem.1, hThetas.2.2, Real.pi_pos])
              rw [Real.sin_neg] at this; linarith)]
        have h_abs_le : |θ| ≤ mdbTheta2120 := abs_le.mpr hθ_mem
        have hs_θ_abs : mdbYBdry (19 / 20) ≤ |(3 / 4 : ℝ) * Real.sin θ| := by
          have hsin_mono := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [hThetas.1, Real.pi_pos], by linarith [hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩
            ⟨by linarith [abs_nonneg θ, Real.pi_pos], by linarith [h_abs_le, hThetas.2.2, Real.pi_pos]⟩ hθ_ge_19
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), hsin_abs_eq]; linarith
        have hs_θ_hi : |(3 / 4 : ℝ) * Real.sin θ| ≤ mdbYBdry (5 / 4) := by
          have hsin_mono := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [abs_nonneg θ, Real.pi_pos], by linarith [h_abs_le, hThetas.2.2, Real.pi_pos]⟩
            ⟨by linarith [abs_nonneg θ, h_abs_le, hθ2120_lt_54, Real.pi_pos], by linarith [hθ54_lt_pi6, Real.pi_pos]⟩
            (le_trans h_abs_le hθ2120_lt_54.le)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), hsin_abs_eq]; linarith
        set y_abs := |(3 / 4 : ℝ) * Real.sin θ|
        have h_sh := hPhiDB_shelf y_abs ⟨hs_θ_abs, hs_θ_hi⟩
        have hc_eq : (c_circ θ).1 = Real.sqrt (9 / 16 - y_abs ^ 2) := by
          dsimp only [c_circ, y_abs]; rw [sq_abs]; exact hcos_sqrt_of_nonneg θ hcos_θ.le
        rcases le_or_gt 0 ((c_circ θ).2) with hyc_nn | hyc_neg
        · have hyc_eq : (c_circ θ).2 = y_abs := (abs_of_nonneg hyc_nn).symm
          have hq_eq : q_circ θ = (mdbUBdry y_abs, 3 / 4) := by
            dsimp only [q_circ]
            rw [show c_circ θ = (Real.sqrt (9 / 16 - y_abs ^ 2), y_abs) from Prod.ext hc_eq hyc_eq, h_sh]
          rw [hq_eq]; norm_num
        · have hyc_eq : (c_circ θ).2 = -y_abs := by dsimp [y_abs]; rw [abs_of_neg hyc_neg, neg_neg]
          have hq_eq : q_circ θ = (mdbUBdry y_abs, -(3 / 4 : ℝ)) := by
            dsimp only [q_circ]
            rw [show c_circ θ = (Real.sqrt (9 / 16 - y_abs ^ 2), -y_abs) from Prod.ext hc_eq hyc_eq,
                (hPhiDB_symm _ _).2, h_sh]
          rw [hq_eq]; norm_num
      have h_cut_θ := hWaist_cut_avoid θ (hWaist_sub hθ_mem)
      have hrad_pos : 0 < polarRadius ((q_circ θ).1 - 1, (q_circ θ).2) := by
        unfold polarRadius; apply Real.sqrt_pos.mpr
        have hq2_sq : ((q_circ θ).2) ^ 2 = 9 / 16 := by rw [← sq_abs, hq2_abs]; norm_num
        linarith [sq_nonneg ((q_circ θ).1 - 1)]
      have hsin_eq : (q_circ θ).2 / polarRadius ((q_circ θ).1 - 1, (q_circ θ).2) = Real.sin φ := by
        have hp1 := (mdbLift_props ((q_circ θ).1 - 1, (q_circ θ).2) h_cut_θ).2.2.1
        have hp2 := (mdbLift_props (Real.cos φ, Real.sin φ) hdom.1).2.2.1
        have hrad1 : polarRadius (Real.cos φ, Real.sin φ) = 1 := by
          unfold polarRadius; dsimp only; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        change Real.sin (mdbWaistAng θ) = _ at hp1
        rw [h_ang_eq, hp2, hrad1, div_one] at hp1; exact hp1.symm
      have habs_sin : (3 / 4 : ℝ) / polarRadius ((q_circ θ).1 - 1, (q_circ θ).2) = |Real.sin φ| := by
        have := congrArg abs hsin_eq; rwa [abs_div, hq2_abs, abs_of_pos hrad_pos] at this
      rw [hcap_eq]; dsimp only [rr_else]
      rw [eq_div_iff (by linarith : |Real.sin φ| ≠ 0)]
      rw [div_eq_iff hrad_pos.ne'] at habs_sin; linarith
    have hRR0_sm : ContDiff ℝ (⊤ : ℕ∞) mdbRR0 := by
      rw [contDiff_iff_contDiffAt]; intro φ₀
      by_cases h1 : -(1 / 16 : ℝ) < Real.cos φ₀
      · have hev : mdbRR0 =ᶠ[nhds φ₀] rbgWaistCap := by
          filter_upwards [(isOpen_lt continuous_const Real.continuous_cos).mem_nhds h1] with φ hφ
          unfold mdbRR0; split_ifs with hc
          · rfl
          · exact h_rr_overlap φ (abs_lt.mpr ⟨hφ, by linarith [not_le.mp hc]⟩)
        exact waistCap_sm.contDiffAt.congr_of_eventuallyEq hev
      · have h2 : Real.cos φ₀ < 1 / 16 := by linarith
        have hev : mdbRR0 =ᶠ[nhds φ₀] rr_else := by
          filter_upwards [(isOpen_lt Real.continuous_cos continuous_const).mem_nhds h2] with φ hφ
          unfold mdbRR0; split_ifs with hc
          · exact (h_rr_overlap φ (abs_lt.mpr ⟨by linarith, hφ⟩)).symm
          · rfl
        exact (h_rr_else_sm.contDiffAt ((isOpen_lt Real.continuous_cos continuous_const).mem_nhds h2)).congr_of_eventuallyEq hev
    have hRR0_cap : ∀ φ : ℝ, 0 ≤ Real.cos φ → mdbRR0 φ = rbgWaistCap φ := by
      intro φ hc; unfold mdbRR0; exact ite_eq_left_iff.mpr (fun h => absurd hc h)
    have hRR0_pos : ∀ φ : ℝ, 0 < mdbRR0 φ := by
      intro φ; unfold mdbRR0; split_ifs with hc
      · exact waistCap_pos φ
      · have hc_lt : Real.cos φ < 0 := not_le.mp hc
        have hdom := h_rr_else_domain φ (by linarith)
        have hbij := hWaist_ift.2.1; rw [hWaistAng_top, hWaistAng_bot] at hbij
        set θ := Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120) (mdbLiftPosX (Real.cos φ, Real.sin φ))
        have hθ_mem : θ ∈ Set.Icc (-mdbTheta2120) mdbTheta2120 := Function.invFunOn_mem (hbij.surjOn ⟨hdom.2.1.le, hdom.2.2.le⟩)
        have hcut := hWaist_cut_avoid θ (hWaist_sub hθ_mem)
        unfold polarRadius; apply Real.sqrt_pos.mpr; by_contra hle
        have h1 : (q_circ θ).1 - 1 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ θ).2)]) (sq_nonneg _))
        have h2 : (q_circ θ).2 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ θ).1 - 1)]) (sq_nonneg _))
        exact hcut ⟨by linarith, h2⟩
    have hq_circ_waist_y_le : ∀ θ ∈ Set.Icc (-mdbTheta2120) mdbTheta2120,
        |(q_circ θ).2| ≤ 3 / 4 := by
      intro θ hθ
      have h_pos_case : ∀ t ∈ Set.Icc 0 mdbTheta2120, |(q_circ t).2| ≤ 3 / 4 := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · dsimp [q_circ, c_circ, mdbPhiDB, mdbPhi2, mdbPhi1]; rw [Real.sin_zero, mul_zero, mul_zero, abs_zero]; norm_num
        · have hcos_t : 0 < Real.cos t :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [ht.2, hThetas.2.2, Real.pi_pos]⟩
          have hsin_pos : 0 < Real.sin t :=
            Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [ht.2, hThetas.2.2, Real.pi_pos])
          set s := (3 / 4 : ℝ) * Real.sin t
          have hs_pos : 0 < s := by positivity
          have hs_lt54 : s < mdbYBdry (5 / 4) := by
            have hlt_s := Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [ht.2, hThetas.2.2, Real.pi_pos]⟩
              ⟨by linarith [ht_pos, ht.2, hθ2120_lt_54, Real.pi_pos], by linarith [hθ54_lt_pi6, Real.pi_pos]⟩
              (lt_of_le_of_lt ht.2 hθ2120_lt_54)
            dsimp only [s]; linarith
          by_cases h19 : t ≤ mdbTheta1920
          · have hs_le19 : s ≤ mdbYBdry (19 / 20) := by
              have hle_s := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [ht.2, hThetas.2.2, Real.pi_pos]⟩
                ⟨by linarith [hThetas.1, Real.pi_pos], by linarith [hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩ h19
              dsimp only [s]; linarith
            have hs_lt925 : s < 9 / 25 := lt_trans (lt_of_le_of_lt hs_le19 hYB_1920) (by norm_num)
            have hwy0 : mdbWy (s ^ 2) = 0 := by
              unfold mdbWy
              exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [sq_lt_sq' (by linarith : -(9 / 25 : ℝ) < s) hs_lt925]) (by norm_num))
            have hx_eq : (q_circ t).1 = mdbUBdry s := by rw [hXc_eq_ubdry t hcos_t.le, abs_of_pos hs_pos]
            have hs_mem : s ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨hs_pos.le, by linarith⟩
            have hx_lt54 : (q_circ t).1 < 5 / 4 := by
              rw [hx_eq]
              calc mdbUBdry s < mdbUBdry (mdbYBdry (5 / 4)) :=
                    hUB_mono hs_mem (hYB_mem (5 / 4) ⟨by norm_num, by linarith⟩) hs_lt54
                _ = 5 / 4 := hYB_inv.2 ⟨by norm_num, by linarith⟩
            have hx_pos : 0 < (q_circ t).1 := by
              rw [hx_eq]; calc (0 : ℝ) < 3 / 8 := by norm_num
                _ = mdbUBdry 0 := hUB0.symm
                _ < mdbUBdry s := hUB_mono ⟨le_rfl, by positivity⟩ hs_mem hs_pos
            have hw2_0 : mdbW2 (((q_circ t).1) ^ 2) = 0 := by
              unfold mdbW2
              exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [sq_lt_sq' (by linarith : -(5 / 4 : ℝ) < (q_circ t).1) hx_lt54]) (by norm_num))
            have hy_val : (q_circ t).2 = (1 - mdbW1 (((q_circ t).1) ^ 2)) * ((14 / 5 : ℝ) * s) +
                mdbW1 (((q_circ t).1) ^ 2) * (3 / 4 : ℝ) := by
              change ((1 - mdbWy (s ^ 2)) * mdbScaleU (q_circ t).1 + (67 / 20 : ℝ) * mdbWy (s ^ 2)) * s = _
              rw [hwy0]; unfold mdbScaleU
              rw [hw2_0, Real.sqrt_sq hx_pos.le, show mdbYBdry ((q_circ t).1) = s by rw [hx_eq]; exact hYB_inv.1 hs_mem]
              field_simp [hs_pos.ne']; ring
            have hw1_b : 0 ≤ mdbW1 (((q_circ t).1) ^ 2) ∧ mdbW1 (((q_circ t).1) ^ 2) ≤ 1 := rbgTrap_bounds _
            have hy_nn : 0 ≤ (q_circ t).2 := by
              rw [hy_val]
              exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw1_b.2) (by positivity)) (mul_nonneg hw1_b.1 (by norm_num))
            rw [abs_of_nonneg hy_nn, hy_val]
            have ht1 := mul_le_mul_of_nonneg_left (by linarith [hs_le19, hYB_1920] : (14 / 5 : ℝ) * s ≤ 3 / 4) (sub_nonneg.mpr hw1_b.2)
            linarith
          · have hs_ge19 : mdbYBdry (19 / 20) ≤ s := by
              have hle_s := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [hThetas.1, Real.pi_pos], by linarith [hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [ht.2, hThetas.2.2, Real.pi_pos]⟩ (not_le.mp h19).le
              dsimp only [s]; linarith
            have hc_eq : (c_circ t).1 = Real.sqrt (9 / 16 - s ^ 2) := hcos_sqrt_of_nonneg t hcos_t.le
            have hq_eq : q_circ t = (mdbUBdry s, 3 / 4) := by
              dsimp only [q_circ]
              rw [show c_circ t = (Real.sqrt (9 / 16 - s ^ 2), s) from Prod.ext hc_eq rfl,
                  hPhiDB_shelf s ⟨hs_ge19, hs_lt54.le⟩]
            rw [hq_eq]; norm_num
      rcases le_or_gt 0 θ with h0 | h0
      · exact h_pos_case θ ⟨h0, hθ.2⟩
      · have hq_neg : (q_circ θ).2 = -(q_circ (-θ)).2 := by
          have := congrArg Prod.snd (hq_circ_neg (-θ)); rw [neg_neg] at this; exact this
        rw [hq_neg, abs_neg]; exact h_pos_case (-θ) ⟨by linarith, by linarith [hθ.1]⟩
    have hWaist_hit_and_y : ∀ φ : ℝ, Real.cos φ ≤ 0 →
        let q := (1 + mdbRR0 φ * Real.cos φ, mdbRR0 φ * Real.sin φ)
        3 / 8 ≤ q.1 ∧ q.1 ≤ 1 ∧ |q.2| ≤ 3 / 4 ∧
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = q := by
      intro φ hc_le
      rcases eq_or_lt_of_le hc_le with hc0 | hc_neg
      · have hs2 : (Real.sin φ) ^ 2 = 1 := by have := Real.cos_sq_add_sin_sq φ; rw [hc0] at this; linarith
        have hs_abs : |Real.sin φ| = 1 := by
          have := sq_eq_sq₀ (abs_nonneg (Real.sin φ)) (by norm_num : (0 : ℝ) ≤ 1)
          rw [sq_abs, one_pow] at this; exact this.mp hs2
        have hR_eq : mdbRR0 φ = 3 / 4 := by
          rw [hRR0_cap φ hc0.symm.le, waistCap_top φ (by linarith), hs_abs, div_one]
        dsimp only; rw [hc0, hR_eq, mul_zero, add_zero]
        refine ⟨by norm_num, by norm_num, by rw [abs_mul, hs_abs]; norm_num, ?_⟩
        exact hPhiDB_shelf_circle 1 ((3 / 4 : ℝ) * Real.sin φ) (by norm_num) (by norm_num)
          (by rw [abs_mul, hs_abs]; norm_num)
      · have hRR_eq : mdbRR0 φ = rr_else φ := by
          unfold mdbRR0; exact ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hc_neg))
        have hdom := h_rr_else_domain φ (by linarith)
        set φ_red := mdbLiftPosX (Real.cos φ, Real.sin φ)
        set θ := Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120) φ_red
        have hbij := hWaist_ift.2.1; rw [hWaistAng_top, hWaistAng_bot] at hbij
        have hφ_icc : φ_red ∈ Set.Icc (Real.pi / 2 - Real.arctan (1 / 15)) (3 * Real.pi / 2 + Real.arctan (1 / 15)) :=
          ⟨hdom.2.1.le, hdom.2.2.le⟩
        have hθ_mem : θ ∈ Set.Icc (-mdbTheta2120) mdbTheta2120 := Function.invFunOn_mem (hbij.surjOn hφ_icc)
        have h_ang_eq : mdbWaistAng θ = φ_red := hbij.invOn_invFunOn.2 hφ_icc
        have h_cut_θ := hWaist_cut_avoid θ (hWaist_sub hθ_mem)
        set R := polarRadius ((q_circ θ).1 - 1, (q_circ θ).2)
        have hR_val : mdbRR0 φ = R := hRR_eq
        have hp_θ := mdbLift_props ((q_circ θ).1 - 1, (q_circ θ).2) h_cut_θ
        have hp_φ := mdbLift_props (Real.cos φ, Real.sin φ) hdom.1
        have hrad1 : polarRadius (Real.cos φ, Real.sin φ) = 1 := by
          unfold polarRadius; dsimp only; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        have hR_pos : 0 < R := by rw [← hR_val]; exact hRR0_pos φ
        have hq1_eq : (q_circ θ).1 = 1 + mdbRR0 φ * Real.cos φ := by
          have hc1 := hp_θ.2.1
          change Real.cos (mdbWaistAng θ) = ((q_circ θ).1 - 1) / R at hc1
          rw [h_ang_eq, hp_φ.2.1, hrad1, div_one] at hc1
          rw [hR_val]; field_simp [hR_pos.ne'] at hc1; linarith
        have hq2_eq : (q_circ θ).2 = mdbRR0 φ * Real.sin φ := by
          have hs1 := hp_θ.2.2.1
          change Real.sin (mdbWaistAng θ) = (q_circ θ).2 / R at hs1
          rw [h_ang_eq, hp_φ.2.2.1, hrad1, div_one] at hs1
          rw [hR_val]; field_simp [hR_pos.ne'] at hs1; linarith
        have hcos_θ : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, hThetas.2.2, Real.pi_pos],
            by linarith [hθ_mem.2, hThetas.2.2, Real.pi_pos]⟩
        have hq1_ge : 3 / 8 ≤ (q_circ θ).1 := by
          rw [hXc_eq_ubdry θ hcos_θ.le, ← hUB0]
          have hs_abs_lt : |(3 / 4 : ℝ) * Real.sin θ| < 9 / 25 := by
            have h54_925 : mdbYBdry (5 / 4) < 9 / 25 := lt_trans
              (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
            have h1 := Real.strictMonoOn_sin
              ⟨by linarith [hθ54_lt_pi6, Real.pi_pos], by linarith [hθ2120_lt_54, h2120_pos, Real.pi_pos]⟩
              ⟨by linarith [hθ_mem.1, hThetas.2.2, Real.pi_pos], by linarith [hθ_mem.2, hThetas.2.2, Real.pi_pos]⟩
              (lt_of_lt_of_le (neg_lt_neg hθ2120_lt_54) hθ_mem.1)
            have h2 := Real.strictMonoOn_sin
              ⟨by linarith [hθ_mem.1, hThetas.2.2, Real.pi_pos], by linarith [hθ_mem.2, hThetas.2.2, Real.pi_pos]⟩
              ⟨by linarith [h2120_pos, hθ2120_lt_54, Real.pi_pos], by linarith [hθ54_lt_pi6, Real.pi_pos]⟩
              (lt_of_le_of_lt hθ_mem.2 hθ2120_lt_54)
            rw [Real.sin_neg] at h1; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
          exact hUB_mono.monotoneOn ⟨le_rfl, by positivity⟩ ⟨abs_nonneg _, by linarith⟩ (abs_nonneg _)
        have hy_le := hq_circ_waist_y_le θ hθ_mem; rw [hq2_eq] at hy_le; dsimp only
        exact ⟨by linarith, by linarith [mul_neg_of_pos_of_neg (hRR0_pos φ) hc_neg], hy_le,
          ⟨c_circ θ, hc_circ_sq θ, Prod.ext hq1_eq hq2_eq⟩⟩
    have hWaist_hit : ∀ φ : ℝ, Real.cos φ ≤ 0 →
        let q := (1 + mdbRR0 φ * Real.cos φ, mdbRR0 φ * Real.sin φ)
        3 / 8 ≤ q.1 ∧ q.1 ≤ 1 ∧
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = q :=
      fun φ hc => let ⟨h1, h2, _, h4⟩ := hWaist_hit_and_y φ hc; ⟨h1, h2, h4⟩
    have hRR0_bounds : ∀ φ : ℝ, Real.cos φ ≤ 0 →
        |mdbRR0 φ * Real.sin φ| ≤ 3 / 4 ∧
        ((mdbRR0 φ * Real.cos φ) / (15 / 16)) ^ 16 + ((mdbRR0 φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4 := by
      intro φ hc_le
      obtain ⟨hq1_lo, hq1_hi, hy_abs, _⟩ := hWaist_hit_and_y φ hc_le
      refine ⟨hy_abs, ?_⟩
      have hx_abs : |mdbRR0 φ * Real.cos φ| ≤ 3 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hx_sq : ((mdbRR0 φ * Real.cos φ) / (15 / 16)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
        have h1 : (mdbRR0 φ * Real.cos φ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (mdbRR0 φ * Real.cos φ)]) hx_abs
        calc ((mdbRR0 φ * Real.cos φ) / (15 / 16)) ^ 2
            = (mdbRR0 φ * Real.cos φ) ^ 2 / (15 / 16 : ℝ) ^ 2 := div_pow _ _ 2
          _ ≤ (3 / 4 : ℝ) ^ 2 / (15 / 16 : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by norm_num)
          _ = (4 / 5 : ℝ) ^ 2 := by norm_num
      have hy_sq : ((mdbRR0 φ * Real.sin φ) / (98 / 128)) ^ 2 ≤ (48 / 49 : ℝ) ^ 2 := by
        have h1 : (mdbRR0 φ * Real.sin φ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (mdbRR0 φ * Real.sin φ)]) hy_abs
        calc ((mdbRR0 φ * Real.sin φ) / (98 / 128)) ^ 2
            = (mdbRR0 φ * Real.sin φ) ^ 2 / (98 / 128 : ℝ) ^ 2 := div_pow _ _ 2
          _ ≤ (3 / 4 : ℝ) ^ 2 / (98 / 128 : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by norm_num)
          _ = (48 / 49 : ℝ) ^ 2 := by norm_num
      have hp1 : ((mdbRR0 φ * Real.cos φ) / (15 / 16)) ^ 16 ≤ (4 / 5 : ℝ) ^ 16 := by
        calc ((mdbRR0 φ * Real.cos φ) / (15 / 16)) ^ 16
            = (((mdbRR0 φ * Real.cos φ) / (15 / 16)) ^ 2) ^ 8 := by ring
          _ ≤ ((4 / 5 : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (sq_nonneg _) hx_sq 8
          _ = (4 / 5 : ℝ) ^ 16 := by ring
      have hp2 : ((mdbRR0 φ * Real.sin φ) / (98 / 128)) ^ 16 ≤ (48 / 49 : ℝ) ^ 16 := by
        calc ((mdbRR0 φ * Real.sin φ) / (98 / 128)) ^ 16
            = (((mdbRR0 φ * Real.sin φ) / (98 / 128)) ^ 2) ^ 8 := by ring
          _ ≤ ((48 / 49 : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (sq_nonneg _) hy_sq 8
          _ = (48 / 49 : ℝ) ^ 16 := by ring
      have hnum : (4 / 5 : ℝ) ^ 16 + (48 / 49 : ℝ) ^ 16 < 3 / 4 := by norm_num
      linarith
    have hRL0_sm : ContDiff ℝ (⊤ : ℕ∞) mdbRL0 := by
      unfold mdbRL0; exact hRR0_sm.comp (contDiff_const.sub contDiff_id)
    have hRL0_pos : ∀ φ : ℝ, 0 < mdbRL0 φ := fun φ => hRR0_pos (Real.pi - φ)
    have hRL0_cap : ∀ φ : ℝ, Real.cos φ ≤ 0 → mdbRL0 φ = rbgWaistCap φ := by
      intro φ hc; unfold mdbRL0
      rw [hRR0_cap (Real.pi - φ) (by rw [Real.cos_pi_sub]; linarith), waistCap_pi_sub]
    have hRL0_bounds : ∀ φ : ℝ, 0 ≤ Real.cos φ →
        |mdbRL0 φ * Real.sin φ| ≤ 3 / 4 ∧
        ((mdbRL0 φ * Real.cos φ) / (15 / 16)) ^ 16 + ((mdbRL0 φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4 := by
      intro φ hc
      have h_sub := hRR0_bounds (Real.pi - φ) (by rw [Real.cos_pi_sub]; linarith)
      unfold mdbRL0; rw [Real.cos_pi_sub, Real.sin_pi_sub] at h_sub
      rw [show mdbRR0 (Real.pi - φ) * -Real.cos φ = -mdbRR0 (Real.pi - φ) * Real.cos φ by ring,
          show ((-mdbRR0 (Real.pi - φ) * Real.cos φ) / (15 / 16)) ^ 16 =
            ((mdbRR0 (Real.pi - φ) * Real.cos φ) / (15 / 16)) ^ 16 by ring] at h_sub
      exact h_sub
    have hWaist_uniq : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 →
        let q := mdbPhiDB z
        0 ≤ q.1 → q.1 ≤ 1 → |q.2| ≤ 3 / 4 →
        3 / 8 ≤ q.1 ∧ (q.1 - 1) ^ 2 + q.2 ^ 2 = mdbRR0 (polarAngle (q.1 - 1, q.2)) ^ 2 := by
      clear h_atan15_pos h_rr_else_domain h_rr_else_sm h_rr_overlap
        hq_circ_waist_y_le hWaist_hit_and_y hWaist_hit hRR0_bounds hRL0_bounds
        mdbLift_props mdbLift_pos_y mdbLift_neg_x mdbLift_neg_y hWaist_cut_avoid hWaist_sub
      intro z hz_c q hq1_nn hq1_le1 hq2_le
      have hz1_nn : 0 ≤ z.1 := by
        have h1 : (1 / 2 + 12 * z.2 ^ 2) * z.1 = q.1 := rfl
        by_contra hneg; linarith [mul_neg_of_pos_of_neg (by positivity : 0 < (1 / 2 : ℝ) + 12 * z.2 ^ 2) (not_le.mp hneg)]
      have hz1_eq : z.1 = Real.sqrt (9 / 16 - z.2 ^ 2) := by rw [← Real.sqrt_sq hz1_nn]; congr 1; linarith [hz_c]
      have hq1_ub : q.1 = mdbUBdry |z.2| := by
        change (1 / 2 + 12 * z.2 ^ 2) * z.1 = (1 / 2 + 12 * |z.2| ^ 2) * Real.sqrt (9 / 16 - |z.2| ^ 2)
        rw [hz1_eq, sq_abs]
      have hz2_le54 : |z.2| ≤ mdbYBdry (5 / 4) := ((hCircle_bounds z hz_c).1 hq2_le).1
      have h54_lt925 : mdbYBdry (5 / 4) < 9 / 25 := lt_trans
        (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
      have hz2_mem : |z.2| ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨abs_nonneg _, by linarith⟩
      refine ⟨by rw [hq1_ub, ← hUB0]; exact hUB_mono.monotoneOn ⟨le_rfl, by positivity⟩ hz2_mem (abs_nonneg _), ?_⟩
      rcases eq_or_lt_of_le hq1_le1 with hq1_eq1 | hq1_lt1
      · have hq2_eq34 : |q.2| = 3 / 4 := ((hCircle_bounds z hz_c).1 hq2_le).2 (by rw [hq1_eq1]; norm_num)
        have hzne : (q.1 - 1, q.2) ≠ (0, 0) := by
          intro h0; have : q.2 = 0 := congrArg Prod.snd h0; rw [this, abs_zero] at hq2_eq34; norm_num at hq2_eq34
        have hp_pol := polarAngle_props (q.1 - 1, q.2) hzne
        have hcos0 : Real.cos (polarAngle (q.1 - 1, q.2)) = 0 := by rw [hp_pol.2.1]; dsimp only; rw [hq1_eq1, sub_self, zero_div]
        have hsin2 : (Real.sin (polarAngle (q.1 - 1, q.2))) ^ 2 = 1 := by
          have := Real.cos_sq_add_sin_sq (polarAngle (q.1 - 1, q.2)); rw [hcos0] at this; linarith
        have hs_abs : |Real.sin (polarAngle (q.1 - 1, q.2))| = 1 := by
          have := sq_eq_sq₀ (abs_nonneg (Real.sin (polarAngle (q.1 - 1, q.2)))) (by norm_num : (0 : ℝ) ≤ 1)
          rw [sq_abs, one_pow] at this; exact this.mp hsin2
        rw [hRR0_cap _ hcos0.symm.le, waistCap_top _ (by linarith), hs_abs, div_one,
            hq1_eq1, sub_self, zero_pow two_ne_zero, zero_add, ← sq_abs q.2, hq2_eq34]
      · have hz2_lt21 : |z.2| < mdbYBdry (21 / 20) := by
          by_contra hge
          have hub := hUB_mono.monotoneOn (hYB_mem (21 / 20) ⟨by norm_num, by linarith⟩) hz2_mem (not_lt.mp hge)
          rw [hYB_inv.2 ⟨by norm_num, by linarith⟩, ← hq1_ub] at hub; linarith
        set θ := Real.arcsin ((4 / 3 : ℝ) * z.2)
        have harg_abs : |(4 / 3 : ℝ) * z.2| < (4 / 3 : ℝ) * mdbYBdry (21 / 20) := by
          rw [abs_mul, abs_of_pos (by norm_num)]; linarith
        have h21_lt925 : mdbYBdry (21 / 20) < 9 / 25 := lt_trans
          (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
        have harg_b := abs_lt.mp harg_abs
        have hθ_mem : θ ∈ Set.Icc (-mdbTheta2120) mdbTheta2120 := by
          dsimp only [θ, mdbTheta2120]; rw [← Real.arcsin_neg]
          exact ⟨(Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)).le,
                 (Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)).le⟩
        have hsin_θ : (3 / 4 : ℝ) * Real.sin θ = z.2 := by
          dsimp only [θ]; rw [Real.sin_arcsin (by linarith) (by linarith)]; ring
        have hcos_θ_pos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, hThetas.2.2, Real.pi_pos],
            by linarith [hθ_mem.2, hThetas.2.2, Real.pi_pos]⟩
        have hc_eq_z : c_circ θ = z := by
          ext
          · dsimp only [c_circ]; rw [hcos_sqrt_of_nonneg θ hcos_θ_pos.le, hsin_θ, hz1_eq]
          · exact hsin_θ
        have hq_eq : q_circ θ = q := by dsimp only [q_circ, q]; rw [hc_eq_z]
        set α := polarAngle (q.1 - 1, q.2)
        set ρ := polarRadius (q.1 - 1, q.2)
        have hzne : (q.1 - 1, q.2) ≠ (0, 0) := fun h0 => by have : q.1 - 1 = 0 := congrArg Prod.fst h0; linarith
        have hp_pol := polarAngle_props (q.1 - 1, q.2) hzne
        have hρ_pos : 0 < ρ := hp_pol.1
        have hcos_neg : Real.cos α < 0 := by rw [hp_pol.2.1]; exact div_neg_of_neg_of_pos (by linarith) hρ_pos
        have hRR_else : mdbRR0 α = rr_else α := by
          unfold mdbRR0; exact ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hcos_neg))
        have h_lift_eq : mdbLiftPosX (Real.cos α, Real.sin α) = mdbWaistAng θ := by
          rw [hp_pol.2.1, hp_pol.2.2]
          have := mdbLift_scale ρ⁻¹ (q.1 - 1, q.2) (inv_pos.mpr hρ_pos)
          dsimp only at this; rw [inv_mul_eq_div, inv_mul_eq_div] at this; rw [this]
          change mdbLiftPosX (q.1 - 1, q.2) = mdbLiftPosX ((q_circ θ).1 - 1, (q_circ θ).2)
          rw [hq_eq]
        have hbij := hWaist_ift.2.1; rw [hWaistAng_top, hWaistAng_bot] at hbij
        have h_inv_θ : Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120)
            (mdbLiftPosX (Real.cos α, Real.sin α)) = θ := by rw [h_lift_eq]; exact hbij.invOn_invFunOn.1 hθ_mem
        have hRR_ρ : mdbRR0 α = ρ := by rw [hRR_else]; dsimp only [rr_else]; rw [h_inv_θ, hq_eq]
        rw [hRR_ρ]; dsimp only [ρ, polarRadius]; exact (Real.sq_sqrt (by positivity)).symm
    exact ⟨hRR0_sm, hRR0_per, hRR0_pos, hRR0_cap, hRR0_bounds,
      hRL0_sm, hRL0_per, hRL0_pos, hRL0_cap, hRL0_bounds,
      hRBulb0_per, hTrig_congr, hWaist_hit, hWaist_uniq⟩
  rcases hBlock3A with ⟨hRR0_sm, hRR0_per, hRR0_pos, hRR0_cap, hRR0_bounds,
    hRL0_sm, hRL0_per, hRL0_pos, hRL0_cap, hRL0_bounds,
    hRBulb0_per, hTrig_congr, hWaist_hit, hWaist_uniq⟩

  
  
  
  have hBlock3B :
      ContDiff ℝ (⊤ : ℕ∞) mdbRBulb0 ∧
      (∀ ψ : ℝ, 0 < mdbRBulb0 ψ) ∧
      (∀ ψ : ℝ, 0 < Real.cos ψ → |Real.sin ψ| ≤ 5 * Real.cos ψ →
        mdbRBulb0 ψ = (1 / 4) / Real.cos ψ) ∧
      (∀ ψ : ℝ, -1 + mdbRBulb0 ψ * Real.cos ψ ≤ -3 / 4 ∧
        ((-mdbRBulb0 ψ * Real.sin ψ) / 9) ^ 2 +
          ((-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5) ∧
      (∀ ψ : ℝ, ¬ (0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ) →
        let q := (-mdbRBulb0 ψ * Real.sin ψ, -1 + mdbRBulb0 ψ * Real.cos ψ)
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = q) ∧
      (∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 →
        let q := mdbPhiDB z
        q.2 ≤ -3 / 4 →
        q ≠ (0, -1) ∧ q.1 ^ 2 + (q.2 + 1) ^ 2 = mdbRBulb0 (polarAngle (q.2 + 1, -q.1)) ^ 2) := by
    have hPhiDB_sm : ContDiff ℝ (⊤ : ℕ∞) mdbPhiDB := hPhiDB_diffeo.1
    have hAnchors_center : ∀ z : ℝ × ℝ, mdbPhiDB z = (0, -1) → z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2 :=
      fun z => (hAnchors z).2.2.1
    clear rbgTrap_strictMonoOn waistCap_sm waistCap_sin_sq_eq waistCap_pi_sub waistCap_pos waistCap_top
      ift_anti hPhiDB_diffeo hPhiDB_inv_exists hPhiDB_vert_abs hPhiDB_pos_y hYB_1920
      hPhiDB_shelf_circle hAnchors
      hRR0_sm hRR0_per hRR0_pos hRR0_cap hRR0_bounds
      hRL0_sm hRL0_per hRL0_pos hRL0_cap hRL0_bounds
      hRBulb0_per hTrig_congr hWaist_hit hWaist_uniq
    have bulb_star_sos : ∀ t : ℝ, 0 ≤ t →
        0 < (1 - (67 / 20 : ℝ) * t) * t * (13 - 36 * t ^ 2) +
          (9 / 4 : ℝ) * (1 / 2 + 12 * t ^ 2) * (9 / 16 - t ^ 2) := by
      intro t ht
      have h_id : (1 - (67 / 20 : ℝ) * t) * t * (13 - 36 * t ^ 2) +
          (9 / 4 : ℝ) * (1 / 2 + 12 * t ^ 2) * (9 / 16 - t ^ 2) =
        (468 / 5 : ℝ) * (t ^ 2 - (125 / 468 : ℝ) * t - 2 / 25) ^ 2 +
          14 * t * (t - 4 / 5) ^ 2 + (283409 / 234000 : ℝ) * t ^ 2 +
          (1 / 25 : ℝ) * t + 13509 / 400000 := by ring
      rw [h_id]; positivity
    have bulb_cubic_sos : ∀ s : ℝ, 0 ≤ s →
        (1 / 2 + 12 * s) ^ 2 * (9 / 16 - s) < 5 := by
      intro s hs
      have h_id : 5 - (1 / 2 + 12 * s) ^ 2 * (9 / 16 - s) =
        144 * s * (s - 33 / 100) ^ 2 +
          (651 / 25 : ℝ) * (s - 3961 / 9300) ^ 2 + 12615287 / 93000000 := by ring
      have h_pos : 0 < 5 - (1 / 2 + 12 * s) ^ 2 * (9 / 16 - s) := by rw [h_id]; positivity
      linarith
    have h_top_sq : (Real.sqrt 13 / 6) ^ 2 = 13 / 36 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h_sqrt13_gt : (18 / 5 : ℝ) < Real.sqrt 13 := by
      have hsq : (18 / 5 : ℝ) ^ 2 < (Real.sqrt 13) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 13]
    have h_sqrt13_lt : Real.sqrt 13 / 6 < 13 / 20 := by
      have hnn : 0 ≤ Real.sqrt 13 / 6 := by positivity
      have hsq : (Real.sqrt 13 / 6) ^ 2 < (13 / 20 : ℝ) ^ 2 := by rw [h_top_sq]; norm_num
      nlinarith
    have mdbLift_scale : ∀ (t : ℝ) (z : ℝ × ℝ), 0 < t →
        mdbLiftPosX (t * z.1, t * z.2) = mdbLiftPosX z := by
      intro t z ht; unfold mdbLiftPosX; dsimp only
      rw [show -(t * z.1) = t * (-z.1) by ring, polarAngle_scale t (z.2, -z.1) ht]
    have hYB_inv : Set.InvOn mdbYBdry mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6))
        (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := hUB_bij.invOn_invFunOn
    have hYB_mem : ∀ u ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)),
        mdbYBdry u ∈ Set.Icc 0 (Real.sqrt 13 / 6) :=
      fun u hu => Function.invFunOn_mem (hUB_bij.surjOn hu)
    have hYB_mono : StrictMonoOn mdbYBdry (Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6))) := by
      intro u₁ hu₁ u₂ hu₂ hlt; by_contra hle
      have h_ub := hUB_mono.monotoneOn (hYB_mem u₂ hu₂) (hYB_mem u₁ hu₁) (not_lt.mp hle)
      rw [hYB_inv.2 hu₂, hYB_inv.2 hu₁] at h_ub; linarith
    have hYB_0 : mdbYBdry (3 / 8) = 0 := by
      have := hYB_inv.1 (⟨le_rfl, by positivity⟩ : (0 : ℝ) ∈ Set.Icc 0 (Real.sqrt 13 / 6))
      rwa [hUB0] at this
    let c_circ : ℝ → ℝ × ℝ := fun θ => ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)
    let q_circ : ℝ → ℝ × ℝ := fun θ => mdbPhiDB (c_circ θ)
    have hc_circ_sm : ContDiff ℝ (⊤ : ℕ∞) c_circ :=
      (contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin)
    have hq_circ_sm : ContDiff ℝ (⊤ : ℕ∞) q_circ := hPhiDB_sm.comp hc_circ_sm
    have hc_circ_sq : ∀ θ : ℝ, (c_circ θ).1 ^ 2 + (c_circ θ).2 ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      intro θ; dsimp only [c_circ]
      calc ((3 / 4 : ℝ) * Real.cos θ) ^ 2 + ((3 / 4 : ℝ) * Real.sin θ) ^ 2
          = (3 / 4 : ℝ) ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
        _ = (3 / 4 : ℝ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hq_circ_neg : ∀ θ : ℝ, q_circ (-θ) = ((q_circ θ).1, -(q_circ θ).2) := by
      intro θ; dsimp only [q_circ, c_circ]; rw [Real.cos_neg, Real.sin_neg, mul_neg, (hPhiDB_symm _ _).2]
    have hq_circ_pi : ∀ θ : ℝ, q_circ (-Real.pi - θ) = (-(q_circ θ).1, (q_circ θ).2) := by
      intro θ; dsimp only [q_circ, c_circ]
      have hc : Real.cos (-Real.pi - θ) = -Real.cos θ := by
        rw [show -Real.pi - θ = -(θ + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi]
      have hs : Real.sin (-Real.pi - θ) = Real.sin θ := by
        rw [show -Real.pi - θ = -(θ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
      rw [hc, hs, mul_neg, (hPhiDB_symm _ _).1]
    have hXc_deriv : ∀ θ : ℝ,
        let s := (3 / 4 : ℝ) * Real.sin θ
        HasDerivAt (fun t : ℝ => (q_circ t).1) (s * (13 - 36 * s ^ 2)) θ := by
      intro θ; dsimp only
      have hs : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * Real.sin t) ((3 / 4 : ℝ) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul (3 / 4)
      have hc : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * Real.cos t) (-((3 / 4 : ℝ) * Real.sin θ)) θ := by
        refine ((Real.hasDerivAt_cos θ).const_mul (3 / 4)).congr_deriv ?_; ring
      have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin t) ^ 2)
          (24 * ((3 / 4 : ℝ) * Real.sin θ) * ((3 / 4 : ℝ) * Real.cos θ)) θ := by
        refine ((hasDerivAt_const θ (1 / 2 : ℝ)).add ((hs.pow 2).const_mul 12)).congr_deriv ?_; ring
      have h_eq_fn : (fun t : ℝ => (q_circ t).1) =
          fun t : ℝ => (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin t) ^ 2) * ((3 / 4 : ℝ) * Real.cos t) := rfl
      rw [h_eq_fn]; refine (h1.mul hc).congr_deriv ?_
      have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      calc 24 * (3 / 4 * Real.sin θ) * (3 / 4 * Real.cos θ) * (3 / 4 * Real.cos θ) +
            (1 / 2 + 12 * (3 / 4 * Real.sin θ) ^ 2) * -(3 / 4 * Real.sin θ)
          = (3 / 4 * Real.sin θ) * (13 - 36 * (3 / 4 * Real.sin θ) ^ 2) +
            (81 / 8 : ℝ) * Real.sin θ * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 - 1) := by ring
        _ = (3 / 4 * Real.sin θ) * (13 - 36 * (3 / 4 * Real.sin θ) ^ 2) := by rw [hcs]; ring
    have hcos_sqrt_of_nonneg : ∀ θ : ℝ, 0 ≤ Real.cos θ →
        (3 / 4 : ℝ) * Real.cos θ = Real.sqrt (9 / 16 - ((3 / 4 : ℝ) * Real.sin θ) ^ 2) := by
      intro θ hcos
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4 : ℝ) * Real.cos θ)]
      congr 1; have := hc_circ_sq θ; dsimp only [c_circ] at this; linarith
    have hXc_eq_ubdry : ∀ θ : ℝ, 0 ≤ Real.cos θ →
        (q_circ θ).1 = mdbUBdry |(3 / 4 : ℝ) * Real.sin θ| := by
      intro θ hcos
      change (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * ((3 / 4 : ℝ) * Real.cos θ) =
        (1 / 2 + 12 * |(3 / 4 : ℝ) * Real.sin θ| ^ 2) * Real.sqrt (9 / 16 - |(3 / 4 : ℝ) * Real.sin θ| ^ 2)
      rw [sq_abs, hcos_sqrt_of_nonneg θ hcos]
    let θ_of : ℝ → ℝ := fun u => Real.arcsin ((4 / 3 : ℝ) * mdbYBdry u)
    have hθ_of_props : ∀ u ∈ Set.Icc (3 / 8) (27 / 20),
        0 ≤ θ_of u ∧ θ_of u < Real.pi / 6 ∧ 0 < Real.cos (θ_of u) ∧
        (3 / 4 : ℝ) * Real.sin (θ_of u) = mdbYBdry u := by
      intro u hu
      have hu_f : u ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) := ⟨hu.1, by linarith [hu.2, hUB_top_gt2]⟩
      have hyb_mem := hYB_mem u hu_f
      have hyb_lt : mdbYBdry u < 9 / 25 := lt_of_le_of_lt
        (hYB_mono.monotoneOn hu_f ⟨by norm_num, by linarith [hUB_top_gt2]⟩ hu.2) hYB_2720
      have hθ_nn : 0 ≤ θ_of u := Real.arcsin_nonneg.mpr (by linarith [hyb_mem.1])
      have hθ_lt : θ_of u < Real.pi / 6 := by
        dsimp only [θ_of]
        have h_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [← h_half]; exact Real.arcsin_lt_arcsin (by linarith [hyb_mem.1]) (by linarith) (by norm_num)
      exact ⟨hθ_nn, hθ_lt,
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        by dsimp only [θ_of]; rw [Real.sin_arcsin (by linarith [hyb_mem.1]) (by linarith)]; ring⟩
    have hθ_of_shelf : ∀ u ∈ Set.Icc (19 / 20) (5 / 4), q_circ (θ_of u) = (u, 3 / 4) := by
      intro u hu
      have hp := hθ_of_props u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_f : u ∈ Set.Icc (3 / 8) (mdbUBdry (Real.sqrt 13 / 6)) :=
        ⟨by linarith [hu.1], by linarith [hu.2, hUB_top_gt2]⟩
      have hyb_sh : mdbYBdry u ∈ Set.Icc (mdbYBdry (19 / 20)) (mdbYBdry (5 / 4)) :=
        ⟨hYB_mono.monotoneOn ⟨by norm_num, by linarith [hUB_top_gt2]⟩ hu_f hu.1,
         hYB_mono.monotoneOn hu_f ⟨by norm_num, by linarith [hUB_top_gt2]⟩ hu.2⟩
      dsimp only [q_circ, c_circ]
      rw [hcos_sqrt_of_nonneg _ hp.2.2.1.le, hp.2.2.2, hPhiDB_shelf _ hyb_sh, hYB_inv.2 hu_f]
    let θ45 := θ_of (4 / 5)
    let θ54 := θ_of (5 / 4)
    have hs_θ1920 : (3 / 4 : ℝ) * Real.sin mdbTheta1920 = mdbYBdry (19 / 20) :=
      (hθ_of_props (19 / 20) ⟨by norm_num, by norm_num⟩).2.2.2
    have hs_θ54 : (3 / 4 : ℝ) * Real.sin θ54 = mdbYBdry (5 / 4) :=
      (hθ_of_props (5 / 4) ⟨by norm_num, by norm_num⟩).2.2.2
    have hθ45_pos : 0 < θ45 := by
      have hyb_pos : 0 < mdbYBdry (4 / 5) := by
        rw [← hYB_0]; exact hYB_mono ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
      have hyb_lt : mdbYBdry (4 / 5) < 9 / 25 := lt_trans
        (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
      dsimp only [θ45, θ_of]; rw [← Real.arcsin_zero]
      exact Real.arcsin_lt_arcsin (by norm_num) (by linarith) (by linarith)
    have hθ45_lt_1920 : θ45 < mdbTheta1920 := by
      have hyb_lt : mdbYBdry (4 / 5) < mdbYBdry (19 / 20) :=
        hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
      have hyb19_lt : mdbYBdry (19 / 20) < 9 / 25 := lt_trans
        (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
      have hyb45_nn : 0 ≤ mdbYBdry (4 / 5) := (hYB_mem (4 / 5) ⟨by norm_num, by linarith⟩).1
      exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)
    have hθ1920_lt_54 : mdbTheta1920 < θ54 := by
      have hyb_lt : mdbYBdry (19 / 20) < mdbYBdry (5 / 4) :=
        hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
      have hyb54_lt : mdbYBdry (5 / 4) < 9 / 25 := lt_trans
        (hYB_mono ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)) hYB_2720
      have hyb19_nn : 0 ≤ mdbYBdry (19 / 20) := (hYB_mem (19 / 20) ⟨by norm_num, by linarith⟩).1
      exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)
    have hθ54_lt_pi6 : θ54 < Real.pi / 6 := (hθ_of_props (5 / 4) ⟨by norm_num, by norm_num⟩).2.1
    have hq_tip : q_circ (-Real.pi / 2) = (0, -201 / 80) := by
      have hcos : Real.cos (-Real.pi / 2) = 0 := by
        rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      have hsin : Real.sin (-Real.pi / 2) = -1 := by
        rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
      have hwy1 : mdbWy (((3 / 4 : ℝ) * (-1)) ^ 2) = 1 := by
        unfold mdbWy; exact rbgTrap_of_one_le _ (by norm_num)
      ext
      · dsimp [q_circ, c_circ, mdbPhiDB, mdbPhi2, mdbPhi1]; rw [hcos]; ring
      · dsimp [q_circ, c_circ, mdbPhiDB, mdbPhi2, mdbPhi1]; rw [hsin, hwy1]; norm_num
    have hBulb_cut_avoid : ∀ θ ∈ Set.Ioo (-Real.pi + θ45) (-θ45),
        ¬ (0 ≤ (q_circ θ).2 + 1 ∧ -(q_circ θ).1 = 0) := by
      intro θ hθ ⟨hge, hnx0⟩
      have hx0 : (q_circ θ).1 = 0 := by linarith
      have hcos0 : Real.cos θ = 0 := by
        have h1 : (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * ((3 / 4 : ℝ) * Real.cos θ) = 0 := hx0
        linarith [(mul_eq_zero.mp h1).resolve_left (by positivity)]
      have hθ_eq : θ = -Real.pi / 2 := by
        rcases lt_trichotomy θ (-Real.pi / 2) with hlt | heq | hgt
        · exfalso
          have h_sub : -θ - Real.pi / 2 ∈ Set.Ioo 0 (Real.pi / 2) :=
            ⟨by linarith, by linarith [hθ.1, hθ45_pos]⟩
          have h_sin_pos := Real.sin_pos_of_pos_of_lt_pi h_sub.1 (by linarith [h_sub.2, Real.pi_pos])
          have hc_neg : Real.cos θ < 0 := by
            have : Real.cos θ = -Real.sin (-θ - Real.pi / 2) := by
              calc Real.cos θ = Real.cos (-θ) := (Real.cos_neg θ).symm
                _ = Real.cos (Real.pi / 2 - (-(-θ - Real.pi / 2))) := by ring_nf
                _ = Real.sin (-(-θ - Real.pi / 2)) := Real.cos_pi_div_two_sub _
                _ = -Real.sin (-θ - Real.pi / 2) := Real.sin_neg _
            linarith
          exact hc_neg.ne hcos0
        · exact heq
        · exfalso
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt], by linarith [hθ.2, hθ45_pos, Real.pi_pos]⟩).ne' hcos0
      rw [hθ_eq, hq_tip] at hge; norm_num at hge
    have hBulbAng_sm : ContDiffOn ℝ (⊤ : ℕ∞) mdbBulbAng (Set.Ioo (-Real.pi + θ45) (-θ45)) := by
      rw [isOpen_Ioo.contDiffOn_iff]; intro θ hθ
      let γb : ℝ → ℝ × ℝ := fun t => ((q_circ t).2 + 1, -(q_circ t).1)
      have hγb_sm : ContDiff ℝ (⊤ : ℕ∞) γb :=
        ((contDiff_snd.comp hq_circ_sm).add contDiff_const).prodMk (contDiff_fst.comp hq_circ_sm).neg
      exact ContDiffAt.comp (g := mdbLiftPosX) θ
        (mdbLift_props (γb θ) (hBulb_cut_avoid θ hθ)).2.2.2 hγb_sm.contDiffAt
    have hBulbAng_deriv_right : ∀ θ ∈ Set.Ico (-Real.pi / 2) (-mdbTheta1920),
        0 < deriv mdbBulbAng θ := by
      intro θ hθ
      have hθ_in : θ ∈ Set.Ioo (-Real.pi + θ45) (-θ45) :=
        ⟨by linarith [hθ.1, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos],
         by linarith [hθ.2, hθ45_lt_1920]⟩
      let γb : ℝ → ℝ × ℝ := fun t => ((q_circ t).2 + 1, -(q_circ t).1)
      have hγb_sm : ContDiff ℝ (⊤ : ℕ∞) γb :=
        ((contDiff_snd.comp hq_circ_sm).add contDiff_const).prodMk (contDiff_fst.comp hq_circ_sm).neg
      have hγb_diff : DifferentiableAt ℝ γb θ := hγb_sm.contDiffAt.differentiableAt (by simp)
      have hd_lift := mdbLift_hasDerivAt γb θ hγb_diff (hBulb_cut_avoid θ hθ_in)
      change HasDerivAt mdbBulbAng _ θ at hd_lift; rw [hd_lift.deriv]
      have hcut := hBulb_cut_avoid θ hθ_in
      have hden_pos : 0 < (γb θ).1 ^ 2 + (γb θ).2 ^ 2 := by
        by_contra hle
        have h1 : (γb θ).1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (γb θ).2]) (sq_nonneg (γb θ).1))
        have h2 : (γb θ).2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (γb θ).1]) (sq_nonneg (γb θ).2))
        exact hcut ⟨by linarith, h2⟩
      have hd_γb2 : (deriv γb θ).2 =
          -(((3 / 4 : ℝ) * Real.sin θ) * (13 - 36 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2)) := by
        have h1 : HasDerivAt (fun t => (γb t).2) (deriv γb θ).2 θ :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ hγb_diff.hasDerivAt
        exact h1.unique (hXc_deriv θ).neg
      apply div_pos _ hden_pos
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_gt
      · have hsin_m : Real.sin (-Real.pi / 2) = -1 := by
          rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
        have hγb_tip : γb (-Real.pi / 2) = (-121 / 80, 0) := by dsimp [γb]; rw [hq_tip]; norm_num
        rw [hγb_tip, hd_γb2, hsin_m]; norm_num
      · have hcos_θ : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_gt], by linarith [hθ.2, hThetas.1, Real.pi_pos]⟩
        set t₀ := -(3 / 4 : ℝ) * Real.sin θ
        have ht₀_gt19 : mdbYBdry (19 / 20) < t₀ := by
          have hlt_s : Real.sin θ < Real.sin (-mdbTheta1920) := Real.strictMonoOn_sin
            ⟨by linarith [hθ_gt], by linarith [hθ.2, hThetas.1, Real.pi_pos]⟩
            ⟨by linarith [hThetas.1, hThetas.2.1, hThetas.2.2, Real.pi_pos],
             by linarith [hThetas.1, Real.pi_pos]⟩ hθ.2
          rw [Real.sin_neg] at hlt_s; dsimp only [t₀]; linarith
        have h0_lt19 : 0 < mdbYBdry (19 / 20) := by
          rw [← hYB_0]; exact hYB_mono ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
        have ht₀_pos : 0 < t₀ := lt_trans h0_lt19 ht₀_gt19
        have ht₀_lt34 : t₀ < 3 / 4 := by
          have hcs := hc_circ_sq θ
          have hc_pos : 0 < ((3 / 4 : ℝ) * Real.cos θ) ^ 2 := sq_pos_of_pos (by positivity)
          have ht_sq : t₀ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
            have : t₀ ^ 2 = ((3 / 4 : ℝ) * Real.sin θ) ^ 2 := by dsimp [t₀]; ring
            dsimp [c_circ] at hcs; linarith
          by_contra hge; linarith [sq_le_sq' (by linarith) (not_lt.mp hge)]
        have hx_pos : 0 < (q_circ θ).1 := by
          change 0 < (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * ((3 / 4 : ℝ) * Real.cos θ); positivity
        have hd_γb2_t0 : (deriv γb θ).2 = t₀ * (13 - 36 * t₀ ^ 2) := by rw [hd_γb2]; dsimp [t₀]; ring
        by_cases ht_925 : t₀ < 9 / 25
        · let U₁ : Set ℝ := {u : ℝ | -Real.pi / 2 < u ∧ u < -θ45 ∧
            mdbYBdry (19 / 20) < -(3 / 4 : ℝ) * Real.sin u ∧ -(3 / 4 : ℝ) * Real.sin u < 9 / 25}
          have hU₁_open : IsOpen U₁ :=
            (isOpen_lt continuous_const continuous_id).inter <|
              (isOpen_lt continuous_id continuous_const).inter <|
                (isOpen_lt continuous_const (continuous_const.mul Real.continuous_sin)).inter
                  (isOpen_lt (continuous_const.mul Real.continuous_sin) continuous_const)
          have hθ_U₁ : θ ∈ U₁ := ⟨hθ_gt, by linarith [hθ.2, hθ45_lt_1920], ht₀_gt19, ht_925⟩
          have hev1 : (fun u => (γb u).1) =ᶠ[nhds θ]
              fun u => (1 / 4 : ℝ) - mdbW2 (((q_circ u).1) ^ 2) * ((9 / 4 : ℝ) * (-(3 / 4 : ℝ) * Real.sin u) - 3 / 4) := by
            filter_upwards [hU₁_open.mem_nhds hθ_U₁] with u ⟨hu1, hu2, hu3, hu4⟩
            have hcos_u : 0 < Real.cos u :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [hu1], by linarith [hu2, hθ45_pos, Real.pi_pos]⟩
            set tu := -(3 / 4 : ℝ) * Real.sin u
            have htu_pos : 0 < tu := lt_trans h0_lt19 hu3
            have hwy0 : mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2) = 0 := by
              unfold mdbWy
              have hsq : ((3 / 4 : ℝ) * Real.sin u) ^ 2 < (9 / 25 : ℝ) ^ 2 := by
                rw [show ((3 / 4 : ℝ) * Real.sin u) ^ 2 = tu ^ 2 by dsimp [tu]; ring]
                exact sq_lt_sq' (by linarith) hu4
              exact rbgTrap_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
            have hx_u : (q_circ u).1 = mdbUBdry tu := by
              rw [hXc_eq_ubdry u hcos_u.le, show |(3 / 4 : ℝ) * Real.sin u| = tu by
                rw [show (3 / 4 : ℝ) * Real.sin u = -tu by dsimp [tu]; ring, abs_neg, abs_of_pos htu_pos]]
            have htu_mem : tu ∈ Set.Icc 0 (Real.sqrt 13 / 6) := ⟨htu_pos.le, by linarith⟩
            have hx_gt19 : 19 / 20 < (q_circ u).1 := by
              rw [hx_u]
              calc (19 / 20 : ℝ) = mdbUBdry (mdbYBdry (19 / 20)) := (hYB_inv.2 ⟨by norm_num, by linarith⟩).symm
                _ < mdbUBdry tu := hUB_mono (hYB_mem (19 / 20) ⟨by norm_num, by linarith⟩) htu_mem hu3
            have hw1_1 : mdbW1 (((q_circ u).1) ^ 2) = 1 := by
              unfold mdbW1
              exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith [sq_lt_sq' (by linarith : -(q_circ u).1 < 19 / 20) hx_gt19]))
            have hsqrt_x : Real.sqrt (((q_circ u).1) ^ 2) = (q_circ u).1 := Real.sqrt_sq (by linarith)
            have hyb_x : mdbYBdry ((q_circ u).1) = tu := by rw [hx_u]; exact hYB_inv.1 htu_mem
            change ((1 - mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * mdbScaleU (q_circ u).1 +
              (67 / 20 : ℝ) * mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * ((3 / 4 : ℝ) * Real.sin u) + 1 = _
            rw [hwy0]; unfold mdbScaleU; rw [hw1_1, hsqrt_x, hyb_x]
            rw [show (3 / 4 : ℝ) * Real.sin u = -tu by dsimp [tu]; ring]
            field_simp [htu_pos.ne']; ring
          set D_w2 : ℝ := (27 / 20 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2
          have hDw2_pos : 0 < D_w2 := by dsimp [D_w2]; norm_num
          have hqx : HasDerivAt (fun u => (q_circ u).1) (-t₀ * (13 - 36 * t₀ ^ 2)) θ := by
            refine (hXc_deriv θ).congr_deriv ?_; dsimp [t₀]; ring
          have hd_w2x : HasDerivAt (fun u => mdbW2 (((q_circ u).1) ^ 2))
              (deriv rbgTrap ((((q_circ θ).1) ^ 2 - (5 / 4 : ℝ) ^ 2) / D_w2) *
                (2 * (q_circ θ).1 * (-t₀ * (13 - 36 * t₀ ^ 2)) / D_w2)) θ := by
            unfold mdbW2
            have hsq_d : HasDerivAt (fun u => ((q_circ u).1) ^ 2 - (5 / 4 : ℝ) ^ 2)
                (2 * (q_circ θ).1 * (-t₀ * (13 - 36 * t₀ ^ 2))) θ := by refine ((hqx.pow 2).sub_const _).congr_deriv ?_; ring
            have h_in := hsq_d.div_const D_w2
            have h_out : HasDerivAt rbgTrap
                (deriv rbgTrap ((((q_circ θ).1) ^ 2 - (5 / 4 : ℝ) ^ 2) / D_w2))
                ((((q_circ θ).1) ^ 2 - (5 / 4 : ℝ) ^ 2) / D_w2) :=
              (rbgTrap_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
            refine (h_out.scomp θ h_in).congr_deriv ?_; simp only [smul_eq_mul]; ring
          set dw2 := deriv rbgTrap ((((q_circ θ).1) ^ 2 - (5 / 4 : ℝ) ^ 2) / D_w2) *
            (2 * (q_circ θ).1 * (-t₀ * (13 - 36 * t₀ ^ 2)) / D_w2)
          have hd_tu : HasDerivAt (fun u => -(3 / 4 : ℝ) * Real.sin u) (-(3 / 4 : ℝ) * Real.cos θ) θ :=
            (Real.hasDerivAt_sin θ).const_mul (-(3 / 4 : ℝ))
          have hd_rhs1 : HasDerivAt
              (fun u => (1 / 4 : ℝ) - mdbW2 (((q_circ u).1) ^ 2) * ((9 / 4 : ℝ) * (-(3 / 4 : ℝ) * Real.sin u) - 3 / 4))
              (-(dw2 * ((9 / 4 : ℝ) * t₀ - 3 / 4)) + mdbW2 (((q_circ θ).1) ^ 2) * ((27 / 16 : ℝ) * Real.cos θ)) θ := by
            have hp := hd_w2x.mul ((hd_tu.const_mul (9 / 4 : ℝ)).sub_const (3 / 4 : ℝ))
            refine (hp.const_sub (1 / 4 : ℝ)).congr_deriv ?_; simp only [t₀]; ring
          have hd_γb1_eq : (deriv γb θ).1 =
              -(dw2 * ((9 / 4 : ℝ) * t₀ - 3 / 4)) + mdbW2 (((q_circ θ).1) ^ 2) * ((27 / 16 : ℝ) * Real.cos θ) := by
            have h1 : HasDerivAt (fun u => (γb u).1) (deriv γb θ).1 θ :=
              (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ hγb_diff.hasDerivAt
            exact h1.unique (hd_rhs1.congr_of_eventuallyEq hev1)
          have hγb1_val : (γb θ).1 = (1 / 4 : ℝ) - mdbW2 (((q_circ θ).1) ^ 2) * ((9 / 4 : ℝ) * t₀ - 3 / 4) :=
            hev1.eq_of_nhds
          have h13_pos : 0 < 13 - 36 * t₀ ^ 2 := by
            linarith [sq_lt_sq' (by linarith : -(9 / 25 : ℝ) < t₀) ht_925]
          have hγb2_deriv_pos : 0 < (deriv γb θ).2 := by rw [hd_γb2_t0]; exact mul_pos ht₀_pos h13_pos
          by_cases ht_54 : t₀ ≤ mdbYBdry (5 / 4)
          · have hx_le54 : (q_circ θ).1 ≤ 5 / 4 := by
              rw [hXc_eq_ubdry θ hcos_θ.le, show |(3 / 4 : ℝ) * Real.sin θ| = t₀ by
                rw [show (3 / 4 : ℝ) * Real.sin θ = -t₀ by dsimp [t₀]; ring, abs_neg, abs_of_pos ht₀_pos]]
              calc mdbUBdry t₀ ≤ mdbUBdry (mdbYBdry (5 / 4)) :=
                    hUB_mono.monotoneOn ⟨ht₀_pos.le, by linarith⟩ (hYB_mem (5 / 4) ⟨by norm_num, by linarith⟩) ht_54
                _ = 5 / 4 := hYB_inv.2 ⟨by norm_num, by linarith⟩
            have hs_arg_np : (((q_circ θ).1) ^ 2 - (5 / 4 : ℝ) ^ 2) / D_w2 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [sq_le_sq' (by linarith : -(5 / 4 : ℝ) ≤ (q_circ θ).1) hx_le54]) hDw2_pos.le
            have hw2_0 : mdbW2 (((q_circ θ).1) ^ 2) = 0 := rbgTrap_of_nonpos _ hs_arg_np
            have hdw2_0 : dw2 = 0 := by dsimp [dw2]; rw [rbgTrap_deriv, symmStep_of_nonpos _ (by linarith)]; ring
            rw [hγb1_val, hd_γb1_eq, hw2_0, hdw2_0]
            linarith [show (0 : ℝ) < (1 / 4 : ℝ) * (deriv γb θ).2 by positivity]
          · have ht_gt54 : mdbYBdry (5 / 4) < t₀ := lt_of_not_ge ht_54
            have hgap_pos : 0 < (9 / 4 : ℝ) * t₀ - 3 / 4 := by linarith [hYB_54]
            have hw2_b : 0 ≤ mdbW2 (((q_circ θ).1) ^ 2) ∧ mdbW2 (((q_circ θ).1) ^ 2) ≤ 1 := rbgTrap_bounds _
            have hγb1_pos : 0 < (γb θ).1 := by
              rw [hγb1_val]
              have : mdbW2 (((q_circ θ).1) ^ 2) * ((9 / 4 : ℝ) * t₀ - 3 / 4) ≤ 1 * ((9 / 4 : ℝ) * (9 / 25) - 3 / 4) :=
                le_trans (mul_le_mul_of_nonneg_right hw2_b.2 hgap_pos.le) (by linarith)
              linarith
            have hdw2_np : dw2 ≤ 0 := by
              dsimp [dw2]
              have hd_tr := rbgTrap_deriv_nonneg ((((q_circ θ).1) ^ 2 - (5 / 4 : ℝ) ^ 2) / D_w2)
              have h_neg_fac : 2 * (q_circ θ).1 * (-t₀ * (13 - 36 * t₀ ^ 2)) / D_w2 ≤ 0 := by
                have h_p1 : 0 < 2 * (q_circ θ).1 := by positivity
                have h_n1 : -t₀ * (13 - 36 * t₀ ^ 2) < 0 := by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos ht₀_pos h13_pos)
                exact div_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg h_p1 h_n1).le hDw2_pos.le
              exact mul_nonpos_of_nonneg_of_nonpos hd_tr h_neg_fac
            have hd_γb1_nn : 0 ≤ (deriv γb θ).1 := by
              rw [hd_γb1_eq]
              have h1 : 0 ≤ -(dw2 * ((9 / 4 : ℝ) * t₀ - 3 / 4)) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hdw2_np hgap_pos.le)
              have h2 : 0 ≤ mdbW2 (((q_circ θ).1) ^ 2) * ((27 / 16 : ℝ) * Real.cos θ) := mul_nonneg hw2_b.1 (by positivity)
              linarith
            have hγb2_neg : (γb θ).2 < 0 := by dsimp [γb]; linarith
            linarith [mul_pos hγb1_pos hγb2_deriv_pos, mul_nonpos_of_nonpos_of_nonneg hγb2_neg.le hd_γb1_nn]
        · by_cases ht_top : t₀ ≤ Real.sqrt 13 / 6
          · have ht_ge925 : 9 / 25 ≤ t₀ := not_lt.mp ht_925
            let U₂ : Set ℝ := {u : ℝ | -Real.pi / 2 < u ∧ u < 0 ∧
              mdbYBdry (27 / 20) < -(3 / 4 : ℝ) * Real.sin u ∧ -(3 / 4 : ℝ) * Real.sin u < 13 / 20}
            have hU₂_open : IsOpen U₂ :=
              (isOpen_lt continuous_const continuous_id).inter <|
                (isOpen_lt continuous_id continuous_const).inter <|
                  (isOpen_lt continuous_const (continuous_const.mul Real.continuous_sin)).inter
                    (isOpen_lt (continuous_const.mul Real.continuous_sin) continuous_const)
            have hθ_U₂ : θ ∈ U₂ :=
              ⟨hθ_gt, by linarith [hθ.2, hThetas.1], lt_of_lt_of_le hYB_2720 ht_ge925, lt_of_le_of_lt ht_top h_sqrt13_lt⟩
            have hev2 : (fun u => (γb u).1) =ᶠ[nhds θ]
                fun u => 1 + ((9 / 4 : ℝ) + (11 / 10 : ℝ) * mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * ((3 / 4 : ℝ) * Real.sin u) := by
              filter_upwards [hU₂_open.mem_nhds hθ_U₂] with u ⟨hu1, hu2, hu3, hu4⟩
              have hcos_u : 0 < Real.cos u :=
                Real.cos_pos_of_mem_Ioo ⟨by linarith [hu1], by linarith [Real.pi_pos]⟩
              set tu := -(3 / 4 : ℝ) * Real.sin u
              have h0_27 : 0 < mdbYBdry (27 / 20) := by
                rw [← hYB_0]; exact hYB_mono ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
              have htu_pos : 0 < tu := lt_trans h0_27 hu3
              have hx_sq_gt : (27 / 20 : ℝ) ^ 2 < ((q_circ u).1) ^ 2 := by
                by_cases htu_le : tu ≤ Real.sqrt 13 / 6
                · have hx_u : (q_circ u).1 = mdbUBdry tu := by
                    rw [hXc_eq_ubdry u hcos_u.le, show |(3 / 4 : ℝ) * Real.sin u| = tu by
                      rw [show (3 / 4 : ℝ) * Real.sin u = -tu by dsimp [tu]; ring, abs_neg, abs_of_pos htu_pos]]
                  have hx_gt : 27 / 20 < (q_circ u).1 := by
                    rw [hx_u]
                    calc (27 / 20 : ℝ) = mdbUBdry (mdbYBdry (27 / 20)) := (hYB_inv.2 ⟨by norm_num, by linarith⟩).symm
                      _ < mdbUBdry tu := hUB_mono (hYB_mem (27 / 20) ⟨by norm_num, by linarith⟩) ⟨htu_pos.le, htu_le⟩ hu3
                  exact sq_lt_sq' (by linarith) hx_gt
                · have htu_gt : Real.sqrt 13 / 6 < tu := lt_of_not_ge htu_le
                  have htu_sq_gt : 13 / 36 < tu ^ 2 := by
                    rw [← h_top_sq]; exact sq_lt_sq' (by linarith [htu_gt, Real.sqrt_nonneg 13]) htu_gt
                  have htu_sq_lt : tu ^ 2 < (13 / 20 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hu4
                  have hx_sq_eq : ((q_circ u).1) ^ 2 = (1 / 2 + 12 * tu ^ 2) ^ 2 * (9 / 16 - tu ^ 2) := by
                    have hcs := hc_circ_sq u; dsimp [c_circ] at hcs
                    have hc2 : ((3 / 4 : ℝ) * Real.cos u) ^ 2 = 9 / 16 - tu ^ 2 := by
                      have : ((3 / 4 : ℝ) * Real.sin u) ^ 2 = tu ^ 2 := by dsimp [tu]; ring
                      linarith
                    change ((1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin u) ^ 2) * ((3 / 4 : ℝ) * Real.cos u)) ^ 2 = _
                    rw [mul_pow, hc2, show ((3 / 4 : ℝ) * Real.sin u) ^ 2 = tu ^ 2 by dsimp [tu]; ring]
                  rw [hx_sq_eq]
                  have hf1 : (29 / 6 : ℝ) ^ 2 ≤ (1 / 2 + 12 * tu ^ 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
                  have hf2 : 7 / 50 < 9 / 16 - tu ^ 2 := by linarith
                  have hmul1 := mul_le_mul_of_nonneg_right hf1 (by linarith : (0 : ℝ) ≤ 9 / 16 - tu ^ 2)
                  have hmul2 := mul_lt_mul_of_pos_left hf2 (by norm_num : (0 : ℝ) < (29 / 6 : ℝ) ^ 2)
                  linarith
              have hw2_1 : mdbW2 (((q_circ u).1) ^ 2) = 1 := by
                unfold mdbW2; exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith))
              have hsu_eq : mdbScaleU (q_circ u).1 = 9 / 4 := by unfold mdbScaleU; rw [hw2_1]; ring
              change ((1 - mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * mdbScaleU (q_circ u).1 +
                (67 / 20 : ℝ) * mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * ((3 / 4 : ℝ) * Real.sin u) + 1 = _
              rw [hsu_eq]; ring
            set D_wy : ℝ := (14 / 25 : ℝ) ^ 2 - (9 / 25 : ℝ) ^ 2
            have hDwy_pos : 0 < D_wy := by dsimp [D_wy]; norm_num
            have hs_d : HasDerivAt (fun u => (3 / 4 : ℝ) * Real.sin u) ((3 / 4 : ℝ) * Real.cos θ) θ :=
              (Real.hasDerivAt_sin θ).const_mul (3 / 4)
            have hd_wy_u : HasDerivAt (fun u => mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2))
                (deriv rbgTrap ((((3 / 4 : ℝ) * Real.sin θ) ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) *
                  (2 * ((3 / 4 : ℝ) * Real.sin θ) * ((3 / 4 : ℝ) * Real.cos θ) / D_wy)) θ := by
              unfold mdbWy
              have hsq_d : HasDerivAt (fun u => ((3 / 4 : ℝ) * Real.sin u) ^ 2 - (9 / 25 : ℝ) ^ 2)
                  (2 * ((3 / 4 : ℝ) * Real.sin θ) * ((3 / 4 : ℝ) * Real.cos θ)) θ := by
                refine ((hs_d.pow 2).sub_const _).congr_deriv ?_; ring
              have h_in := hsq_d.div_const D_wy
              have h_out : HasDerivAt rbgTrap
                  (deriv rbgTrap ((((3 / 4 : ℝ) * Real.sin θ) ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy))
                  ((((3 / 4 : ℝ) * Real.sin θ) ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) :=
                (rbgTrap_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
              refine (h_out.scomp θ h_in).congr_deriv ?_; simp only [smul_eq_mul]; ring
            set dwy := deriv rbgTrap ((((3 / 4 : ℝ) * Real.sin θ) ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) *
              (2 * ((3 / 4 : ℝ) * Real.sin θ) * ((3 / 4 : ℝ) * Real.cos θ) / D_wy)
            have hd_rhs2 : HasDerivAt
                (fun u => 1 + ((9 / 4 : ℝ) + (11 / 10 : ℝ) * mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * ((3 / 4 : ℝ) * Real.sin u))
                (((9 / 4 : ℝ) + (11 / 10 : ℝ) * mdbWy (t₀ ^ 2)) * ((3 / 4 : ℝ) * Real.cos θ) +
                  (11 / 10 : ℝ) * dwy * (-t₀)) θ := by
              have hp := ((hasDerivAt_const θ (9 / 4 : ℝ)).add (hd_wy_u.const_mul (11 / 10 : ℝ))).mul hs_d
              refine ((hasDerivAt_const θ (1 : ℝ)).add hp).congr_deriv ?_
              have hsq_t0 : ((3 / 4 : ℝ) * Real.sin θ) ^ 2 = t₀ ^ 2 := by dsimp [t₀]; ring
              have hs_t0 : (3 / 4 : ℝ) * Real.sin θ = -t₀ := by dsimp [t₀]; ring
              simp only [Pi.add_apply]; rw [hsq_t0, hs_t0]; ring
            have hd_γb1_eq : (deriv γb θ).1 =
                ((9 / 4 : ℝ) + (11 / 10 : ℝ) * mdbWy (t₀ ^ 2)) * ((3 / 4 : ℝ) * Real.cos θ) +
                  (11 / 10 : ℝ) * dwy * (-t₀) := by
              have h1 : HasDerivAt (fun u => (γb u).1) (deriv γb θ).1 θ :=
                (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ hγb_diff.hasDerivAt
              exact h1.unique (hd_rhs2.congr_of_eventuallyEq hev2)
            have hwy_b : 0 ≤ mdbWy (t₀ ^ 2) ∧ mdbWy (t₀ ^ 2) ≤ 1 := rbgTrap_bounds _
            have hd_γb1_ge : (9 / 4 : ℝ) * ((3 / 4 : ℝ) * Real.cos θ) ≤ (deriv γb θ).1 := by
              rw [hd_γb1_eq]
              have hd_tr := rbgTrap_deriv_nonneg ((((3 / 4 : ℝ) * Real.sin θ) ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy)
              have hdwy_t : 0 ≤ (11 / 10 : ℝ) * dwy * (-t₀) := by
                rw [show (11 / 10 : ℝ) * dwy * (-t₀) =
                    (11 / 10 : ℝ) * deriv rbgTrap ((((3 / 4 : ℝ) * Real.sin θ) ^ 2 - (9 / 25 : ℝ) ^ 2) / D_wy) *
                      (2 * t₀ ^ 2 * ((3 / 4 : ℝ) * Real.cos θ) / D_wy) by dsimp [dwy, t₀]; ring]
                positivity
              have h11_nn : 0 ≤ (11 / 10 : ℝ) * mdbWy (t₀ ^ 2) * ((3 / 4 : ℝ) * Real.cos θ) :=
                mul_nonneg (mul_nonneg (by norm_num) hwy_b.1) (by positivity)
              linarith
            have hγb1_ge : 1 - (67 / 20 : ℝ) * t₀ ≤ (γb θ).1 := by
              have h_eq := hev2.eq_of_nhds
              rw [h_eq, show ((3 / 4 : ℝ) * Real.sin θ) ^ 2 = t₀ ^ 2 by dsimp [t₀]; ring,
                  show (3 / 4 : ℝ) * Real.sin θ = -t₀ by dsimp [t₀]; ring]
              have : (11 / 10 : ℝ) * mdbWy (t₀ ^ 2) * t₀ ≤ (11 / 10 : ℝ) * 1 * t₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwy_b.2 (by norm_num)) ht₀_pos.le
              linarith
            have h13_nn : 0 ≤ 13 - 36 * t₀ ^ 2 := by
              have : t₀ ^ 2 ≤ 13 / 36 := by rw [← h_top_sq]; exact sq_le_sq' (by linarith) ht_top
              linarith
            have hd_γb2_nn : 0 ≤ (deriv γb θ).2 := by rw [hd_γb2_t0]; exact mul_nonneg ht₀_pos.le h13_nn
            have h_term1_ge : (1 - (67 / 20 : ℝ) * t₀) * (t₀ * (13 - 36 * t₀ ^ 2)) ≤ (γb θ).1 * (deriv γb θ).2 := by
              rw [← hd_γb2_t0]; exact mul_le_mul_of_nonneg_right hγb1_ge hd_γb2_nn
            have h_xc_cos : (q_circ θ).1 * ((3 / 4 : ℝ) * Real.cos θ) = (1 / 2 + 12 * t₀ ^ 2) * (9 / 16 - t₀ ^ 2) := by
              have hcs := hc_circ_sq θ; dsimp [c_circ] at hcs
              have hc2 : ((3 / 4 : ℝ) * Real.cos θ) ^ 2 = 9 / 16 - t₀ ^ 2 := by
                have : ((3 / 4 : ℝ) * Real.sin θ) ^ 2 = t₀ ^ 2 := by dsimp [t₀]; ring
                linarith
              change ((1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * ((3 / 4 : ℝ) * Real.cos θ)) * ((3 / 4 : ℝ) * Real.cos θ) = _
              calc (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * ((3 / 4 : ℝ) * Real.cos θ) * ((3 / 4 : ℝ) * Real.cos θ)
                  = (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * (((3 / 4 : ℝ) * Real.cos θ) ^ 2) := by ring
                _ = (1 / 2 + 12 * t₀ ^ 2) * (9 / 16 - t₀ ^ 2) := by
                    rw [hc2, show ((3 / 4 : ℝ) * Real.sin θ) ^ 2 = t₀ ^ 2 by dsimp [t₀]; ring]
            have h_term2_ge : (9 / 4 : ℝ) * (1 / 2 + 12 * t₀ ^ 2) * (9 / 16 - t₀ ^ 2) ≤ -(γb θ).2 * (deriv γb θ).1 := by
              have hg2 : -(γb θ).2 = (q_circ θ).1 := by dsimp [γb]; ring
              rw [hg2, mul_assoc, ← h_xc_cos]
              linarith [mul_le_mul_of_nonneg_left hd_γb1_ge hx_pos.le]
            linarith [bulb_star_sos t₀ ht₀_pos.le]
          · have ht_gt_top : Real.sqrt 13 / 6 < t₀ := lt_of_not_ge ht_top
            have h1425_lt_top : (14 / 25 : ℝ) < Real.sqrt 13 / 6 := by linarith [h_sqrt13_gt]
            let U₃ : Set ℝ := {u : ℝ | -Real.pi / 2 < u ∧ u < 0 ∧ 14 / 25 < -(3 / 4 : ℝ) * Real.sin u}
            have hU₃_open : IsOpen U₃ :=
              (isOpen_lt continuous_const continuous_id).inter <|
                (isOpen_lt continuous_id continuous_const).inter
                  (isOpen_lt continuous_const (continuous_const.mul Real.continuous_sin))
            have hθ_U₃ : θ ∈ U₃ := ⟨hθ_gt, by linarith [hθ.2, hThetas.1], lt_trans h1425_lt_top ht_gt_top⟩
            have hev3 : (fun u => (γb u).1) =ᶠ[nhds θ]
                fun u => 1 + (67 / 20 : ℝ) * ((3 / 4 : ℝ) * Real.sin u) := by
              filter_upwards [hU₃_open.mem_nhds hθ_U₃] with u ⟨_, _, hu3⟩
              have hwy1 : mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2) = 1 := by
                unfold mdbWy
                have hsq : (14 / 25 : ℝ) ^ 2 < ((3 / 4 : ℝ) * Real.sin u) ^ 2 := by
                  rw [show ((3 / 4 : ℝ) * Real.sin u) ^ 2 = (-(3 / 4 : ℝ) * Real.sin u) ^ 2 by ring]
                  exact sq_lt_sq' (by linarith) hu3
                exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith))
              change ((1 - mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * mdbScaleU (q_circ u).1 +
                (67 / 20 : ℝ) * mdbWy (((3 / 4 : ℝ) * Real.sin u) ^ 2)) * ((3 / 4 : ℝ) * Real.sin u) + 1 = _
              rw [hwy1]; ring
            have hd_rhs3 : HasDerivAt (fun u => 1 + (67 / 20 : ℝ) * ((3 / 4 : ℝ) * Real.sin u))
                ((67 / 20 : ℝ) * ((3 / 4 : ℝ) * Real.cos θ)) θ := by
              refine ((hasDerivAt_const θ (1 : ℝ)).add (((Real.hasDerivAt_sin θ).const_mul (3 / 4)).const_mul (67 / 20))).congr_deriv ?_; ring
            have hd_γb1_eq : (deriv γb θ).1 = (67 / 20 : ℝ) * ((3 / 4 : ℝ) * Real.cos θ) := by
              have h1 : HasDerivAt (fun u => (γb u).1) (deriv γb θ).1 θ :=
                (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ hγb_diff.hasDerivAt
              exact h1.unique (hd_rhs3.congr_of_eventuallyEq hev3)
            have hγb1_neg : (γb θ).1 < 0 := by
              rw [hev3.eq_of_nhds, show (3 / 4 : ℝ) * Real.sin θ = -t₀ by dsimp [t₀]; ring]
              linarith [h1425_lt_top, ht_gt_top]
            have hd_γb2_neg : (deriv γb θ).2 < 0 := by
              rw [hd_γb2_t0]
              have hsq : 13 / 36 < t₀ ^ 2 := by
                rw [← h_top_sq]; exact sq_lt_sq' (by linarith [ht_gt_top, Real.sqrt_nonneg 13]) ht_gt_top
              exact mul_neg_of_pos_of_neg ht₀_pos (by linarith)
            have hp1 : 0 < (γb θ).1 * (deriv γb θ).2 := mul_pos_of_neg_of_neg hγb1_neg hd_γb2_neg
            have hp2 : 0 < -(γb θ).2 * (deriv γb θ).1 := by dsimp [γb]; rw [neg_neg, hd_γb1_eq]; positivity
            linarith
    have hBulbAng_deriv_pos : ∀ θ ∈ Set.Ioo (-Real.pi + mdbTheta1920) (-mdbTheta1920),
        0 < deriv mdbBulbAng θ := by
      intro θ hθ
      by_cases hge : -Real.pi / 2 ≤ θ
      · exact hBulbAng_deriv_right θ ⟨hge, hθ.2⟩
      · have hlt : θ < -Real.pi / 2 := not_le.mp hge
        have h_sym_ev : mdbBulbAng =ᶠ[nhds θ] fun t => 2 * Real.pi - mdbBulbAng (-Real.pi - t) := by
          filter_upwards [isOpen_Ioo.mem_nhds (⟨hθ.1, hlt⟩ : θ ∈ Set.Ioo (-Real.pi + mdbTheta1920) (-Real.pi / 2))] with t ht
          set u := -Real.pi - t
          have hu_mem : u ∈ Set.Ioo (-Real.pi / 2) (-mdbTheta1920) :=
            ⟨by dsimp [u]; linarith [ht.2], by dsimp [u]; linarith [ht.1]⟩
          have hcos_u : 0 < Real.cos u :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_mem.1], by linarith [hu_mem.2, hThetas.1, Real.pi_pos]⟩
          have hx_u_pos : 0 < (q_circ u).1 := by
            change 0 < (1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin u) ^ 2) * ((3 / 4 : ℝ) * Real.cos u); positivity
          have hq_t : q_circ t = (-(q_circ u).1, (q_circ u).2) := by
            have := hq_circ_pi u; rw [show -Real.pi - u = t by dsimp [u]; ring] at this; exact this
          unfold mdbBulbAng
          change mdbLiftPosX ((q_circ t).2 + 1, -(q_circ t).1) = 2 * Real.pi - mdbLiftPosX ((q_circ u).2 + 1, -(q_circ u).1)
          rw [hq_t, neg_neg]; linarith [mdbLift_refl_y ((q_circ u).2 + 1) ((q_circ u).1) hx_u_pos]
        set u₀ := -Real.pi - θ
        have hu₀_in : u₀ ∈ Set.Ioo (-Real.pi + θ45) (-θ45) :=
          ⟨by dsimp [u₀]; linarith [hlt, hθ45_lt_1920, hThetas.2.1, hThetas.2.2, Real.pi_pos],
           by dsimp [u₀]; linarith [hθ.1, hθ45_lt_1920]⟩
        have hd_u : HasDerivAt mdbBulbAng (deriv mdbBulbAng u₀) u₀ :=
          ((hBulbAng_sm.contDiffAt (isOpen_Ioo.mem_nhds hu₀_in)).differentiableAt (by simp)).hasDerivAt
        have hd_sub : HasDerivAt (fun t => -Real.pi - t) (-1) θ := by
          refine ((hasDerivAt_id' θ).const_sub (-Real.pi)).congr_deriv ?_; ring
        have hd_comp : HasDerivAt (fun t => mdbBulbAng (-Real.pi - t)) (-deriv mdbBulbAng u₀) θ := by
          refine (hd_u.scomp θ hd_sub).congr_deriv ?_; simp only [smul_eq_mul]; ring
        have hd_rhs : HasDerivAt (fun t => 2 * Real.pi - mdbBulbAng (-Real.pi - t)) (deriv mdbBulbAng u₀) θ := by
          refine (hd_comp.const_sub (2 * Real.pi)).congr_deriv ?_; ring
        rw [(hd_rhs.congr_of_eventuallyEq h_sym_ev).deriv]
        exact hBulbAng_deriv_right u₀ ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith [hθ.1]⟩
    have hBulb_len : -Real.pi + mdbTheta1920 < -mdbTheta1920 := by
      linarith [hThetas.1, hThetas.2.1, hThetas.2.2, Real.pi_pos]
    have hBulb_sub : Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) ⊆ Set.Ioo (-Real.pi + θ45) (-θ45) :=
      fun t ht => ⟨by linarith [ht.1, hθ45_lt_1920], by linarith [ht.2, hθ45_lt_1920]⟩
    have hBulb_ift := ift_mono (-Real.pi + mdbTheta1920) (-mdbTheta1920) mdbBulbAng hBulb_len
      (hBulbAng_sm.continuousOn.mono hBulb_sub)
      (hBulbAng_sm.mono (fun t ht => hBulb_sub ⟨ht.1.le, ht.2.le⟩))
      hBulbAng_deriv_pos
    have hq_1920_pos : q_circ mdbTheta1920 = (19 / 20, 3 / 4) := hθ_of_shelf (19 / 20) ⟨le_rfl, by norm_num⟩
    have hq_54_pos : q_circ θ54 = (5 / 4, 3 / 4) := hθ_of_shelf (5 / 4) ⟨by norm_num, le_rfl⟩
    have hBulbAng_lo : mdbBulbAng (-Real.pi + mdbTheta1920) = Real.arctan (19 / 5) := by
      have hq : q_circ (-Real.pi + mdbTheta1920) = (-19 / 20, -3 / 4) := by
        have h1 := hq_circ_pi (-mdbTheta1920)
        rw [show -Real.pi - -mdbTheta1920 = -Real.pi + mdbTheta1920 by ring, hq_circ_neg, hq_1920_pos] at h1
        rw [h1]; ext <;> dsimp <;> try ring
      unfold mdbBulbAng
      change mdbLiftPosX ((q_circ (-Real.pi + mdbTheta1920)).2 + 1, -(q_circ (-Real.pi + mdbTheta1920)).1) = _
      rw [hq, mdbLift_pos_y _ (by norm_num)]; dsimp only
      have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 19 / 5)
      norm_num at hinv ⊢; linarith
    have hBulbAng_hi : mdbBulbAng (-mdbTheta1920) = 2 * Real.pi - Real.arctan (19 / 5) := by
      have hq : q_circ (-mdbTheta1920) = (19 / 20, -3 / 4) := by
        rw [hq_circ_neg, hq_1920_pos]; ext <;> dsimp <;> try ring
      unfold mdbBulbAng
      change mdbLiftPosX ((q_circ (-mdbTheta1920)).2 + 1, -(q_circ (-mdbTheta1920)).1) = _
      rw [hq, mdbLift_neg_y _ (by norm_num)]; dsimp only
      have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 19 / 5)
      rw [show (-3 / 4 + 1 : ℝ) / -(19 / 20) = -((19 / 5 : ℝ)⁻¹) by norm_num, Real.arctan_neg, hinv]; ring
    have hBulbAng_54_lo : mdbBulbAng (-Real.pi + θ54) = Real.arctan 5 := by
      have hq : q_circ (-Real.pi + θ54) = (-5 / 4, -3 / 4) := by
        have h1 := hq_circ_pi (-θ54)
        rw [show -Real.pi - -θ54 = -Real.pi + θ54 by ring, hq_circ_neg, hq_54_pos] at h1
        rw [h1]; ext <;> dsimp <;> try ring
      unfold mdbBulbAng
      change mdbLiftPosX ((q_circ (-Real.pi + θ54)).2 + 1, -(q_circ (-Real.pi + θ54)).1) = _
      rw [hq, mdbLift_pos_y _ (by norm_num)]; dsimp only
      have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 5)
      norm_num at hinv ⊢; linarith
    have hBulbAng_54_hi : mdbBulbAng (-θ54) = 2 * Real.pi - Real.arctan 5 := by
      have hq : q_circ (-θ54) = (5 / 4, -3 / 4) := by rw [hq_circ_neg, hq_54_pos]; ext <;> dsimp <;> try ring
      unfold mdbBulbAng
      change mdbLiftPosX ((q_circ (-θ54)).2 + 1, -(q_circ (-θ54)).1) = _
      rw [hq, mdbLift_neg_y _ (by norm_num)]; dsimp only
      have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 5)
      rw [show (-3 / 4 + 1 : ℝ) / -(5 / 4) = -((5 : ℝ)⁻¹) by norm_num, Real.arctan_neg, hinv]; ring
    clear symmStep_of_nonpos rbgTrap_sm rbgTrap_deriv rbgTrap_deriv_nonneg
      mdbLift_refl_y mdbLift_hasDerivAt ift_mono bulb_star_sos h_top_sq h_sqrt13_lt
      hc_circ_sm hXc_deriv hθ_of_props hθ_of_shelf hθ45_pos hθ45_lt_1920
      hq_tip hBulbAng_sm hBulbAng_deriv_right hBulbAng_deriv_pos hBulb_len hq_1920_pos hq_54_pos
    let rb_else : ℝ → ℝ := fun ψ =>
      let ψ_red := mdbLiftPosX (Real.cos ψ, Real.sin ψ)
      let θ := Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920)) ψ_red
      let q := q_circ θ
      polarRadius (q.1, q.2 + 1)
    have h_rb_else_domain : ∀ ψ : ℝ, Real.cos ψ < 0 ∨ (19 / 5 : ℝ) * Real.cos ψ < |Real.sin ψ| →
        ¬ (0 ≤ Real.cos ψ ∧ Real.sin ψ = 0) ∧
        mdbLiftPosX (Real.cos ψ, Real.sin ψ) ∈
          Set.Ioo (Real.arctan (19 / 5)) (2 * Real.pi - Real.arctan (19 / 5)) := by
      intro ψ hψ
      have hcut : ¬ (0 ≤ Real.cos ψ ∧ Real.sin ψ = 0) := by
        rintro ⟨hc_nn, hs0⟩
        rcases hψ with hc_lt | hgt
        · linarith
        · rw [hs0, abs_zero] at hgt; linarith
      refine ⟨hcut, ?_⟩
      have hatan_lt : Real.arctan (19 / 5) < Real.pi / 2 := Real.arctan_lt_pi_div_two (19 / 5)
      by_cases hc_neg : Real.cos ψ < 0
      · rw [mdbLift_neg_x _ hc_neg]; dsimp only
        exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (Real.sin ψ / Real.cos ψ)],
               by linarith [Real.arctan_lt_pi_div_two (Real.sin ψ / Real.cos ψ)]⟩
      · have hc_nn : 0 ≤ Real.cos ψ := not_lt.mp hc_neg
        have hgt : (19 / 5 : ℝ) * Real.cos ψ < |Real.sin ψ| := hψ.resolve_left hc_neg
        have hinv19 := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 19 / 5)
        rcases lt_or_gt_of_ne (fun h0 : Real.sin ψ = 0 => hcut ⟨hc_nn, h0⟩) with hs_neg | hs_pos
        · rw [mdbLift_neg_y _ hs_neg]; dsimp only
          have hs_gt : (19 / 5 : ℝ) * Real.cos ψ < -Real.sin ψ := by rwa [abs_of_neg hs_neg] at hgt
          have h_div_nn : 0 ≤ Real.cos ψ / (-Real.sin ψ) := div_nonneg hc_nn (neg_pos.mpr hs_neg).le
          have h_div_lt : Real.cos ψ / (-Real.sin ψ) < (19 / 5 : ℝ)⁻¹ := by
            rw [div_lt_iff₀ (neg_pos.mpr hs_neg)]; linarith
          have ha_nn : 0 ≤ Real.arctan (Real.cos ψ / (-Real.sin ψ)) := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h_div_nn
          have ha_lt : Real.arctan (Real.cos ψ / (-Real.sin ψ)) < Real.pi / 2 - Real.arctan (19 / 5) := by
            rw [← hinv19]; exact Real.arctan_strictMono h_div_lt
          rw [show Real.cos ψ / Real.sin ψ = -(Real.cos ψ / (-Real.sin ψ)) by ring, Real.arctan_neg]
          exact ⟨by linarith, by linarith⟩
        · rw [mdbLift_pos_y _ hs_pos]; dsimp only
          have hs_gt : (19 / 5 : ℝ) * Real.cos ψ < Real.sin ψ := by rwa [abs_of_pos hs_pos] at hgt
          have h_div_nn : 0 ≤ Real.cos ψ / Real.sin ψ := div_nonneg hc_nn hs_pos.le
          have h_div_lt : Real.cos ψ / Real.sin ψ < (19 / 5 : ℝ)⁻¹ := by rw [div_lt_iff₀ hs_pos]; linarith
          have ha_nn : 0 ≤ Real.arctan (Real.cos ψ / Real.sin ψ) := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h_div_nn
          have ha_lt : Real.arctan (Real.cos ψ / Real.sin ψ) < Real.pi / 2 - Real.arctan (19 / 5) := by
            rw [← hinv19]; exact Real.arctan_strictMono h_div_lt
          exact ⟨by linarith, by linarith⟩
    let U_rb : Set ℝ := {ψ : ℝ | Real.cos ψ < 0 ∨
      (19 / 5 : ℝ) * Real.cos ψ < Real.sin ψ ∨ (19 / 5 : ℝ) * Real.cos ψ < -Real.sin ψ}
    have hU_rb_open : IsOpen U_rb :=
      (isOpen_lt Real.continuous_cos continuous_const).union <|
        (isOpen_lt (continuous_const.mul Real.continuous_cos) Real.continuous_sin).union
          (isOpen_lt (continuous_const.mul Real.continuous_cos) Real.continuous_sin.neg)
    have hU_rb_iff : ∀ ψ : ℝ, ψ ∈ U_rb ↔ Real.cos ψ < 0 ∨ (19 / 5 : ℝ) * Real.cos ψ < |Real.sin ψ| := by
      intro ψ; dsimp [U_rb]
      rcases le_or_gt 0 (Real.sin ψ) with hs | hs
      · rw [abs_of_nonneg hs]
        exact ⟨fun h => h.imp_right (fun h2 => h2.elim id (fun h3 => by linarith)), fun h => h.imp_right Or.inl⟩
      · rw [abs_of_neg hs]
        exact ⟨fun h => h.imp_right (fun h2 => h2.elim (fun h3 => by linarith) id), fun h => h.imp_right Or.inr⟩
    have h_rb_else_sm : ContDiffOn ℝ (⊤ : ℕ∞) rb_else U_rb := by
      rw [hU_rb_open.contDiffOn_iff]; intro ψ hψ
      have hdom := h_rb_else_domain ψ ((hU_rb_iff ψ).mp hψ)
      have h_inv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920)))
          (Set.Ioo (Real.arctan (19 / 5)) (2 * Real.pi - Real.arctan (19 / 5))) := by
        have := hBulb_ift.2.2; rwa [hBulbAng_lo, hBulbAng_hi] at this
      have h_lift_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun α => mdbLiftPosX (Real.cos α, Real.sin α)) ψ :=
        (mdbLift_props _ hdom.1).2.2.2.comp ψ (Real.contDiff_cos.prodMk Real.contDiff_sin).contDiffAt
      let θ_fn : ℝ → ℝ := fun α =>
        Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920)) (mdbLiftPosX (Real.cos α, Real.sin α))
      have h_θ_at : ContDiffAt ℝ (⊤ : ℕ∞) θ_fn ψ :=
        ContDiffAt.comp (g := Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920))) ψ
          (h_inv_sm.contDiffAt (isOpen_Ioo.mem_nhds hdom.2)) h_lift_at
      have h_vec_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun α => ((q_circ (θ_fn α)).1, (q_circ (θ_fn α)).2 + 1)) ψ := by
        have hq_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun α => q_circ (θ_fn α)) ψ := hq_circ_sm.contDiffAt.comp ψ h_θ_at
        exact (contDiffAt_fst.comp ψ hq_at).prodMk ((contDiffAt_snd.comp ψ hq_at).add contDiffAt_const)
      have h_θ_mem : θ_fn ψ ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) := by
        have hbij := hBulb_ift.2.1; rw [hBulbAng_lo, hBulbAng_hi] at hbij
        exact Function.invFunOn_mem (hbij.surjOn ⟨hdom.2.1.le, hdom.2.2.le⟩)
      have h_cut_θ := hBulb_cut_avoid (θ_fn ψ) (hBulb_sub h_θ_mem)
      have h_sq_pos : 0 < ((q_circ (θ_fn ψ)).1) ^ 2 + ((q_circ (θ_fn ψ)).2 + 1) ^ 2 := by
        by_contra hle
        have h1 : (q_circ (θ_fn ψ)).1 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ (θ_fn ψ)).2 + 1)]) (sq_nonneg _))
        have h2 : (q_circ (θ_fn ψ)).2 + 1 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ (θ_fn ψ)).1)]) (sq_nonneg _))
        exact h_cut_θ ⟨by linarith, by linarith⟩
      change ContDiffAt ℝ (⊤ : ℕ∞) (fun α => Real.sqrt (((q_circ (θ_fn α)).1) ^ 2 + ((q_circ (θ_fn α)).2 + 1) ^ 2)) ψ
      exact (((contDiffAt_fst.comp ψ h_vec_at).pow 2).add ((contDiffAt_snd.comp ψ h_vec_at).pow 2)).sqrt h_sq_pos.ne'
    have hq_circ_shelf_arc : ∀ α ∈ Set.Icc mdbTheta1920 θ54, (q_circ α).2 = 3 / 4 := by
      intro α hα
      have hcos_α : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hThetas.1, Real.pi_pos], by linarith [hα.2, hθ54_lt_pi6, Real.pi_pos]⟩
      set s := (3 / 4 : ℝ) * Real.sin α
      have hs_lo : mdbYBdry (19 / 20) ≤ s := by
        have hle := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hThetas.1, Real.pi_pos], by linarith [hθ1920_lt_54, hθ54_lt_pi6, Real.pi_pos]⟩
          ⟨by linarith [hα.1, hThetas.1, Real.pi_pos], by linarith [hα.2, hθ54_lt_pi6, Real.pi_pos]⟩ hα.1
        dsimp [s]; linarith
      have hs_hi : s ≤ mdbYBdry (5 / 4) := by
        have hle := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hα.1, hThetas.1, Real.pi_pos], by linarith [hα.2, hθ54_lt_pi6, Real.pi_pos]⟩
          ⟨by linarith [hThetas.1, hθ1920_lt_54, Real.pi_pos], by linarith [hθ54_lt_pi6, Real.pi_pos]⟩ hα.2
        dsimp [s]; linarith
      have hc_eq : (c_circ α).1 = Real.sqrt (9 / 16 - s ^ 2) := hcos_sqrt_of_nonneg α hcos_α.le
      dsimp only [q_circ]
      rw [show c_circ α = (Real.sqrt (9 / 16 - s ^ 2), s) from Prod.ext hc_eq rfl, hPhiDB_shelf s ⟨hs_lo, hs_hi⟩]
    have h_rb_overlap : ∀ ψ : ℝ, 0 < Real.cos ψ →
        (19 / 5 : ℝ) * Real.cos ψ < |Real.sin ψ| → |Real.sin ψ| ≤ 5 * Real.cos ψ →
        rb_else ψ = (1 / 4) / Real.cos ψ := by
      intro ψ hc_pos hgt hle
      have hdom := h_rb_else_domain ψ (Or.inr hgt)
      set ψ_red := mdbLiftPosX (Real.cos ψ, Real.sin ψ)
      set θ := Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920)) ψ_red
      have hbij := hBulb_ift.2.1; rw [hBulbAng_lo, hBulbAng_hi] at hbij
      have hψ_icc : ψ_red ∈ Set.Icc (Real.arctan (19 / 5)) (2 * Real.pi - Real.arctan (19 / 5)) :=
        ⟨hdom.2.1.le, hdom.2.2.le⟩
      have hθ_mem : θ ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) := Function.invFunOn_mem (hbij.surjOn hψ_icc)
      have h_ang_eq : mdbBulbAng θ = ψ_red := hbij.invOn_invFunOn.2 hψ_icc
      have h54_lo_mem : -Real.pi + θ54 ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) :=
        ⟨by linarith [hθ1920_lt_54], by linarith [hθ54_lt_pi6, hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩
      have h54_hi_mem : -θ54 ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) :=
        ⟨by linarith [hθ54_lt_pi6, hThetas.2.1, hThetas.2.2, Real.pi_pos], by linarith [hθ1920_lt_54]⟩
      have hinv5 := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 5)
      have hq2_eq : (q_circ θ).2 = -3 / 4 := by
        have hs_abs_pos : 0 < |Real.sin ψ| := lt_trans (by positivity) hgt
        rcases lt_or_gt_of_ne (fun h0 : Real.sin ψ = 0 => by rw [h0, abs_zero] at hs_abs_pos; linarith) with hs_neg | hs_pos
        · have hs_le : -Real.sin ψ ≤ 5 * Real.cos ψ := by rwa [abs_of_neg hs_neg] at hle
          have h_div_ge : (5 : ℝ)⁻¹ ≤ Real.cos ψ / (-Real.sin ψ) := (le_div_iff₀ (neg_pos.mpr hs_neg)).mpr (by linarith)
          have ha_ge : Real.pi / 2 - Real.arctan 5 ≤ Real.arctan (Real.cos ψ / (-Real.sin ψ)) := by
            rw [← hinv5]; exact Real.arctan_strictMono.monotone h_div_ge
          have hψ_ge : mdbBulbAng (-θ54) ≤ ψ_red := by
            rw [hBulbAng_54_hi]; dsimp [ψ_red]; rw [mdbLift_neg_y _ hs_neg]; dsimp only
            rw [show Real.cos ψ / Real.sin ψ = -(Real.cos ψ / (-Real.sin ψ)) by ring, Real.arctan_neg]; linarith
          have hθ_ge : -θ54 ≤ θ := by
            by_contra hlt; linarith [hBulb_ift.1 hθ_mem h54_hi_mem (not_le.mp hlt), h_ang_eq]
          have hm_eq := congrArg Prod.snd (hq_circ_neg (-θ))
          rw [neg_neg, hq_circ_shelf_arc (-θ) ⟨by linarith [hθ_mem.2], by linarith⟩] at hm_eq
          dsimp only at hm_eq; linarith
        · have hs_le : Real.sin ψ ≤ 5 * Real.cos ψ := by rwa [abs_of_pos hs_pos] at hle
          have h_div_ge : (5 : ℝ)⁻¹ ≤ Real.cos ψ / Real.sin ψ := (le_div_iff₀ hs_pos).mpr (by linarith)
          have ha_ge : Real.pi / 2 - Real.arctan 5 ≤ Real.arctan (Real.cos ψ / Real.sin ψ) := by
            rw [← hinv5]; exact Real.arctan_strictMono.monotone h_div_ge
          have hψ_le : ψ_red ≤ mdbBulbAng (-Real.pi + θ54) := by
            rw [hBulbAng_54_lo]; dsimp [ψ_red]; rw [mdbLift_pos_y _ hs_pos]; dsimp only; linarith
          have hθ_le : θ ≤ -Real.pi + θ54 := by
            by_contra hgt_θ; linarith [hBulb_ift.1 h54_lo_mem hθ_mem (not_le.mp hgt_θ), h_ang_eq]
          set α := θ + Real.pi
          have hα_mem : α ∈ Set.Icc mdbTheta1920 θ54 := ⟨by dsimp [α]; linarith [hθ_mem.1], by dsimp [α]; linarith⟩
          have hp_eq := congrArg Prod.snd (hq_circ_pi (-α))
          rw [show -Real.pi - -α = θ by dsimp [α]; ring, hq_circ_neg, hq_circ_shelf_arc α hα_mem] at hp_eq
          dsimp only at hp_eq; linarith
      have h_cut_θ := hBulb_cut_avoid θ (hBulb_sub hθ_mem)
      have hrad_swap : polarRadius ((q_circ θ).2 + 1, -(q_circ θ).1) = rb_else ψ := by
        dsimp only [rb_else, θ, ψ_red]; unfold polarRadius; dsimp only; congr 1; ring
      have hrad_pos : 0 < rb_else ψ := by
        dsimp only [rb_else]; unfold polarRadius; apply Real.sqrt_pos.mpr
        have : ((q_circ θ).2 + 1) ^ 2 = 1 / 16 := by rw [hq2_eq]; norm_num
        linarith [sq_nonneg ((q_circ θ).1)]
      have hcos_eq : ((q_circ θ).2 + 1) / rb_else ψ = Real.cos ψ := by
        have hp1 := (mdbLift_props ((q_circ θ).2 + 1, -(q_circ θ).1) h_cut_θ).2.1
        have hp2 := (mdbLift_props (Real.cos ψ, Real.sin ψ) hdom.1).2.1
        have hrad1 : polarRadius (Real.cos ψ, Real.sin ψ) = 1 := by
          unfold polarRadius; dsimp only; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        change Real.cos (mdbBulbAng θ) = _ at hp1
        rw [h_ang_eq, hp2, hrad1, div_one, hrad_swap] at hp1; exact hp1.symm
      rw [hq2_eq, show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, div_eq_iff hrad_pos.ne'] at hcos_eq
      rw [eq_div_iff hc_pos.ne']; linarith
    clear hs_θ54 hθ1920_lt_54 hθ54_lt_pi6 hBulbAng_54_lo hBulbAng_54_hi hq_circ_shelf_arc
      mdbLift_pos_y mdbLift_neg_x mdbLift_neg_y
    have hBulb_shelf5 : ∀ ψ : ℝ, 0 < Real.cos ψ → |Real.sin ψ| ≤ 5 * Real.cos ψ →
        mdbRBulb0 ψ = (1 / 4) / Real.cos ψ := by
      intro ψ hc hle; unfold mdbRBulb0; split_ifs with h
      · rfl
      · have hgt92 : (9 / 2 : ℝ) * Real.cos ψ < |Real.sin ψ| := by
          by_contra hle92; exact h ⟨hc, not_lt.mp hle92⟩
        exact h_rb_overlap ψ hc (by linarith) hle
    have h_not_shelf_in_U_rb : ∀ ψ : ℝ,
        ¬ (0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ) →
        Real.cos ψ < 0 ∨ (19 / 5 : ℝ) * Real.cos ψ < |Real.sin ψ| := by
      intro ψ hnot
      rcases lt_trichotomy (Real.cos ψ) 0 with hc_lt | hc0 | hc_gt
      · exact Or.inl hc_lt
      · right
        have hs2 : (Real.sin ψ) ^ 2 = 1 := by have := Real.cos_sq_add_sin_sq ψ; rw [hc0] at this; linarith
        have hs_abs : |Real.sin ψ| = 1 := by
          have := sq_eq_sq₀ (abs_nonneg (Real.sin ψ)) (by norm_num : (0 : ℝ) ≤ 1)
          rw [sq_abs, one_pow] at this; exact this.mp hs2
        rw [hc0, hs_abs]; norm_num
      · right
        have hgt92 : (9 / 2 : ℝ) * Real.cos ψ < |Real.sin ψ| := by
          by_contra hle92; exact hnot ⟨hc_gt, not_lt.mp hle92⟩
        linarith
    have hRBulb0_sm : ContDiff ℝ (⊤ : ℕ∞) mdbRBulb0 := by
      rw [contDiff_iff_contDiffAt]; intro ψ₀
      let V_sh : Set ℝ := {ψ : ℝ | 0 < Real.cos ψ ∧ Real.sin ψ < 5 * Real.cos ψ ∧ -Real.sin ψ < 5 * Real.cos ψ}
      have hV_open : IsOpen V_sh :=
        (isOpen_lt continuous_const Real.continuous_cos).inter <|
          (isOpen_lt Real.continuous_sin (continuous_const.mul Real.continuous_cos)).inter
            (isOpen_lt Real.continuous_sin.neg (continuous_const.mul Real.continuous_cos))
      by_cases hV : ψ₀ ∈ V_sh
      · have hev : mdbRBulb0 =ᶠ[nhds ψ₀] fun ψ => (1 / 4 : ℝ) / Real.cos ψ := by
          filter_upwards [hV_open.mem_nhds hV] with ψ ⟨hc, hs1, hs2⟩
          exact hBulb_shelf5 ψ hc (abs_le.mpr ⟨by linarith, hs1.le⟩)
        exact (contDiffAt_const.div Real.contDiff_cos.contDiffAt hV.1.ne').congr_of_eventuallyEq hev
      · have hU : ψ₀ ∈ U_rb := by
          rw [hU_rb_iff]
          rcases lt_trichotomy (Real.cos ψ₀) 0 with hc_lt | hc0 | hc_gt
          · exact Or.inl hc_lt
          · right
            have hs2 : (Real.sin ψ₀) ^ 2 = 1 := by have := Real.cos_sq_add_sin_sq ψ₀; rw [hc0] at this; linarith
            have hs_abs : |Real.sin ψ₀| = 1 := by
              have := sq_eq_sq₀ (abs_nonneg (Real.sin ψ₀)) (by norm_num : (0 : ℝ) ≤ 1)
              rw [sq_abs, one_pow] at this; exact this.mp hs2
            rw [hc0, hs_abs]; norm_num
          · right
            have hge5 : 5 * Real.cos ψ₀ ≤ |Real.sin ψ₀| := by
              by_contra hlt5; have hb := abs_lt.mp (not_le.mp hlt5); exact hV ⟨hc_gt, hb.2, by linarith [hb.1]⟩
            linarith
        have hev : mdbRBulb0 =ᶠ[nhds ψ₀] rb_else := by
          filter_upwards [hU_rb_open.mem_nhds hU] with ψ hψ
          have hψ' := (hU_rb_iff ψ).mp hψ
          unfold mdbRBulb0; split_ifs with h
          · exact (h_rb_overlap ψ h.1 (hψ'.resolve_left (not_lt_of_ge h.1.le)) (by linarith [h.1, h.2])).symm
          · rfl
        exact (h_rb_else_sm.contDiffAt (hU_rb_open.mem_nhds hU)).congr_of_eventuallyEq hev
    have hRBulb0_pos : ∀ ψ : ℝ, 0 < mdbRBulb0 ψ := by
      intro ψ; unfold mdbRBulb0; split_ifs with h
      · exact div_pos (by norm_num) h.1
      · have hdom := h_rb_else_domain ψ (h_not_shelf_in_U_rb ψ h)
        have hbij := hBulb_ift.2.1; rw [hBulbAng_lo, hBulbAng_hi] at hbij
        set θ := Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920)) (mdbLiftPosX (Real.cos ψ, Real.sin ψ))
        have hθ_mem : θ ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) := Function.invFunOn_mem (hbij.surjOn ⟨hdom.2.1.le, hdom.2.2.le⟩)
        have hcut := hBulb_cut_avoid θ (hBulb_sub hθ_mem)
        unfold polarRadius; apply Real.sqrt_pos.mpr; by_contra hle
        have h1 : (q_circ θ).1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ θ).2 + 1)]) (sq_nonneg _))
        have h2 : (q_circ θ).2 + 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((q_circ θ).1)]) (sq_nonneg _))
        exact hcut ⟨by linarith, by linarith⟩
    have hq_circ_bulb_bounds : ∀ θ ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920),
        ((q_circ θ).1) ^ 2 < 5 ∧ -201 / 80 ≤ (q_circ θ).2 ∧ (q_circ θ).2 ≤ -3 / 4 := by
      intro θ hθ
      have h_x_lt5 : ((q_circ θ).1) ^ 2 < 5 := by
        have hcs := hc_circ_sq θ; dsimp [c_circ] at hcs
        have hc2 : ((3 / 4 : ℝ) * Real.cos θ) ^ 2 = 9 / 16 - ((3 / 4 : ℝ) * Real.sin θ) ^ 2 := by linarith
        change ((1 / 2 + 12 * ((3 / 4 : ℝ) * Real.sin θ) ^ 2) * ((3 / 4 : ℝ) * Real.cos θ)) ^ 2 < 5
        rw [mul_pow, hc2]; exact bulb_cubic_sos (((3 / 4 : ℝ) * Real.sin θ) ^ 2) (sq_nonneg _)
      set y := (3 / 4 : ℝ) * Real.sin θ
      have hy_neg : y < 0 := by
        have hm_pos : 0 < Real.sin (-θ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2, hThetas.1]) (by linarith [hθ.1, hThetas.1])
        rw [Real.sin_neg] at hm_pos; dsimp only [y]; linarith
      have hy_ge : -3 / 4 ≤ y := by dsimp only [y]; linarith [Real.neg_one_le_sin θ]
      set wy := mdbWy (y ^ 2); set su := mdbScaleU (q_circ θ).1
      have hwy_b : 0 ≤ wy ∧ wy ≤ 1 := rbgTrap_bounds _
      have hsu_b := hScaleU_bounds (q_circ θ).1
      set fac := (1 - wy) * su + (67 / 20 : ℝ) * wy
      have hfac_le : fac ≤ 67 / 20 := by
        dsimp only [fac]; linarith [mul_le_mul_of_nonneg_left (by linarith [hsu_b.2] : su ≤ 67 / 20) (sub_nonneg.mpr hwy_b.2)]
      have hfac_ge : 25 / 12 ≤ fac := by
        dsimp only [fac]
        have h1 := mul_le_mul_of_nonneg_left hsu_b.1.le (sub_nonneg.mpr hwy_b.2)
        have h2 : (25 / 12 : ℝ) * wy ≤ (67 / 20 : ℝ) * wy := mul_le_mul_of_nonneg_right (by norm_num) hwy_b.1
        linarith
      have hqy_eq : (q_circ θ).2 = fac * y := rfl
      have hy_lo : -201 / 80 ≤ (q_circ θ).2 := by
        rw [hqy_eq]; linarith [mul_le_mul_of_nonpos_right hfac_le hy_neg.le]
      have hy_hi : (q_circ θ).2 ≤ -3 / 4 := by
        have hqy_neg : (q_circ θ).2 < 0 := by rw [hqy_eq]; exact mul_neg_of_pos_of_neg (by linarith) hy_neg
        have hny_ge19 : mdbYBdry (19 / 20) ≤ -y := by
          by_cases hpi2 : -Real.pi / 2 ≤ θ
          · have hle_s := Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [hpi2], by linarith [hθ.2, hThetas.1, Real.pi_pos]⟩
              ⟨by linarith [hThetas.1, hThetas.2.1, hThetas.2.2, Real.pi_pos], by linarith [hThetas.1, Real.pi_pos]⟩ hθ.2
            rw [Real.sin_neg] at hle_s; dsimp only [y]; linarith
          · set u := -Real.pi - θ
            have hu_sin : Real.sin u = Real.sin θ := by
              dsimp only [u]; rw [show -Real.pi - θ = -(θ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
            have hle_s := Real.strictMonoOn_sin.monotoneOn
              ⟨by dsimp [u]; linarith [not_le.mp hpi2], by dsimp [u]; linarith [hθ.1, hThetas.1, Real.pi_pos]⟩
              ⟨by linarith [hThetas.1, hThetas.2.1, hThetas.2.2, Real.pi_pos], by linarith [hThetas.1, Real.pi_pos]⟩
              (by dsimp [u]; linarith [hθ.1] : u ≤ -mdbTheta1920)
            rw [hu_sin, Real.sin_neg] at hle_s; dsimp only [y]; linarith
        by_cases hy_925 : 9 / 25 ≤ -y
        · rw [hqy_eq]; linarith [mul_le_mul_of_nonneg_right hfac_ge (by linarith : 0 ≤ -y)]
        · have hny_lt925 : -y < 9 / 25 := not_le.mp hy_925
          have hqx_abs_ge : 19 / 20 ≤ |(q_circ θ).1| := by
            have h_ub_ge : 19 / 20 ≤ mdbUBdry (-y) := by
              calc (19 / 20 : ℝ) = mdbUBdry (mdbYBdry (19 / 20)) := (hYB_inv.2 ⟨by norm_num, by linarith [hUB_top_gt2]⟩).symm
                _ ≤ mdbUBdry (-y) := hUB_mono.monotoneOn
                    (hYB_mem (19 / 20) ⟨by norm_num, by linarith [hUB_top_gt2]⟩) ⟨by linarith, by linarith [h_sqrt13_gt]⟩ hny_ge19
            by_cases hpi2 : -Real.pi / 2 ≤ θ
            · have hcos_nn : 0 ≤ Real.cos θ :=
                Real.cos_nonneg_of_mem_Icc ⟨by linarith [hpi2], by linarith [hθ.2, hThetas.1, Real.pi_pos]⟩
              have hx_eq : (q_circ θ).1 = mdbUBdry (-y) := by rw [hXc_eq_ubdry θ hcos_nn]; dsimp only [y]; rw [abs_of_neg hy_neg]
              rw [hx_eq, abs_of_nonneg (by linarith)]; exact h_ub_ge
            · set u := -Real.pi - θ
              have hcos_nn : 0 ≤ Real.cos u :=
                Real.cos_nonneg_of_mem_Icc ⟨by dsimp [u]; linarith [not_le.mp hpi2], by dsimp [u]; linarith [hθ.1, hThetas.1, Real.pi_pos]⟩
              have hu_sin : (3 / 4 : ℝ) * Real.sin u = y := by
                dsimp only [u, y]; rw [show -Real.pi - θ = -(θ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
              have hx_u : (q_circ u).1 = mdbUBdry (-y) := by rw [hXc_eq_ubdry u hcos_nn, hu_sin, abs_of_neg hy_neg]
              have hx_θ : (q_circ θ).1 = -(q_circ u).1 := by
                have := congrArg Prod.fst (hq_circ_pi u); rw [show -Real.pi - u = θ by dsimp [u]; ring] at this; exact this
              rw [hx_θ, abs_neg, hx_u, abs_of_nonneg (by linarith)]; exact h_ub_ge
          have hout := (hDisk_outer (c_circ θ) (hc_circ_sq θ).le).1 hqx_abs_ge
          change 3 / 4 ≤ |(q_circ θ).2| at hout; rw [abs_of_neg hqy_neg] at hout; linarith
      exact ⟨h_x_lt5, hy_lo, hy_hi⟩
    have hBulb_hit_and_bounds : ∀ ψ : ℝ, ¬ (0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ) →
        let q := (-mdbRBulb0 ψ * Real.sin ψ, -1 + mdbRBulb0 ψ * Real.cos ψ)
        q.1 ^ 2 < 5 ∧ -201 / 80 ≤ q.2 ∧ q.2 ≤ -3 / 4 ∧
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = q := by
      intro ψ hnot
      have hR_eq : mdbRBulb0 ψ = rb_else ψ := by unfold mdbRBulb0; exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
      have hdom := h_rb_else_domain ψ (h_not_shelf_in_U_rb ψ hnot)
      set ψ_red := mdbLiftPosX (Real.cos ψ, Real.sin ψ)
      set θ := Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920)) ψ_red
      have hbij := hBulb_ift.2.1; rw [hBulbAng_lo, hBulbAng_hi] at hbij
      have hψ_icc : ψ_red ∈ Set.Icc (Real.arctan (19 / 5)) (2 * Real.pi - Real.arctan (19 / 5)) := ⟨hdom.2.1.le, hdom.2.2.le⟩
      have hθ_mem : θ ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) := Function.invFunOn_mem (hbij.surjOn hψ_icc)
      have h_ang_eq : mdbBulbAng θ = ψ_red := hbij.invOn_invFunOn.2 hψ_icc
      have h_cut_θ := hBulb_cut_avoid θ (hBulb_sub hθ_mem)
      set R := rb_else ψ
      have hR_pos : 0 < R := by rw [← hR_eq]; exact hRBulb0_pos ψ
      have hrad_swap : polarRadius ((q_circ θ).2 + 1, -(q_circ θ).1) = R := by
        dsimp only [R, rb_else, θ, ψ_red]; unfold polarRadius; dsimp only; congr 1; ring
      have hp_θ := mdbLift_props ((q_circ θ).2 + 1, -(q_circ θ).1) h_cut_θ
      have hp_ψ := mdbLift_props (Real.cos ψ, Real.sin ψ) hdom.1
      have hrad1 : polarRadius (Real.cos ψ, Real.sin ψ) = 1 := by
        unfold polarRadius; dsimp only; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
      have hq2_eq : (q_circ θ).2 = -1 + mdbRBulb0 ψ * Real.cos ψ := by
        have hc1 := hp_θ.2.1
        change Real.cos (mdbBulbAng θ) = ((q_circ θ).2 + 1) / polarRadius ((q_circ θ).2 + 1, -(q_circ θ).1) at hc1
        rw [h_ang_eq, hp_ψ.2.1, hrad1, div_one, hrad_swap] at hc1
        rw [hR_eq]; field_simp [hR_pos.ne'] at hc1; linarith
      have hq1_eq : (q_circ θ).1 = -mdbRBulb0 ψ * Real.sin ψ := by
        have hs1 := hp_θ.2.2.1
        change Real.sin (mdbBulbAng θ) = -(q_circ θ).1 / polarRadius ((q_circ θ).2 + 1, -(q_circ θ).1) at hs1
        rw [h_ang_eq, hp_ψ.2.2.1, hrad1, div_one, hrad_swap] at hs1
        rw [hR_eq]; field_simp [hR_pos.ne'] at hs1; linarith
      obtain ⟨hb1, hb2, hb3⟩ := hq_circ_bulb_bounds θ hθ_mem
      rw [hq1_eq] at hb1; rw [hq2_eq] at hb2 hb3; dsimp only
      exact ⟨hb1, hb2, hb3, ⟨c_circ θ, hc_circ_sq θ, Prod.ext hq1_eq hq2_eq⟩⟩
    have hBulb_hit : ∀ ψ : ℝ, ¬ (0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ) →
        let q := (-mdbRBulb0 ψ * Real.sin ψ, -1 + mdbRBulb0 ψ * Real.cos ψ)
        ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = q :=
      fun ψ hnot => (hBulb_hit_and_bounds ψ hnot).2.2.2
    have hRBulb0_bounds : ∀ ψ : ℝ, -1 + mdbRBulb0 ψ * Real.cos ψ ≤ -3 / 4 ∧
        ((-mdbRBulb0 ψ * Real.sin ψ) / 9) ^ 2 +
          ((-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5 := by
      intro ψ
      by_cases hsh : 0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ
      · have hR_val : mdbRBulb0 ψ = (1 / 4) / Real.cos ψ := by
          unfold mdbRBulb0; exact ite_eq_left_iff.mpr (fun h => absurd hsh h)
        have hy_val : -1 + mdbRBulb0 ψ * Real.cos ψ = -3 / 4 := by rw [hR_val, div_mul_cancel₀ _ hsh.1.ne']; norm_num
        have hx_abs : |-mdbRBulb0 ψ * Real.sin ψ| ≤ 9 / 8 := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_pos (hRBulb0_pos ψ), hR_val, div_mul_eq_mul_div, div_le_iff₀ hsh.1]
          linarith [hsh.2]
        have hx_sq : ((-mdbRBulb0 ψ * Real.sin ψ) / 9) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have h1 : (-mdbRBulb0 ψ * Real.sin ψ) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (-mdbRBulb0 ψ * Real.sin ψ)]) hx_abs
          calc ((-mdbRBulb0 ψ * Real.sin ψ) / 9) ^ 2 = (-mdbRBulb0 ψ * Real.sin ψ) ^ 2 / 81 := by ring
            _ ≤ (9 / 8 : ℝ) ^ 2 / 81 := div_le_div_of_nonneg_right h1 (by norm_num)
            _ = (1 / 8 : ℝ) ^ 2 := by norm_num
        rw [hy_val]; refine ⟨le_rfl, ?_⟩
        have hnum : (1 / 8 : ℝ) ^ 2 + ((-3 / 4 + 9 / 5 : ℝ) / (29 / 20)) ^ 2 < 4 / 5 := by norm_num
        linarith
      · obtain ⟨hb1, hb2, hb3, _⟩ := hBulb_hit_and_bounds ψ hsh
        refine ⟨hb3, ?_⟩
        have hx_sq : ((-mdbRBulb0 ψ * Real.sin ψ) / 9) ^ 2 < 5 / 81 := by
          calc ((-mdbRBulb0 ψ * Real.sin ψ) / 9) ^ 2 = (-mdbRBulb0 ψ * Real.sin ψ) ^ 2 / 81 := by ring
            _ < 5 / 81 := div_lt_div_of_pos_right hb1 (by norm_num)
        have hy_abs : |-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5| ≤ 21 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hy_sq : ((-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 ≤ (21 / 29 : ℝ) ^ 2 := by
          have h1 : (-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5)]) hy_abs
          calc ((-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2
              = (-1 + mdbRBulb0 ψ * Real.cos ψ + 9 / 5) ^ 2 / (29 / 20 : ℝ) ^ 2 := div_pow _ _ 2
            _ ≤ (21 / 20 : ℝ) ^ 2 / (29 / 20 : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by norm_num)
            _ = (21 / 29 : ℝ) ^ 2 := by norm_num
        have hnum : (5 / 81 : ℝ) + (21 / 29 : ℝ) ^ 2 < 4 / 5 := by norm_num
        linarith
    have hBulb_uniq : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 →
        let q := mdbPhiDB z
        q.2 ≤ -3 / 4 →
        q ≠ (0, -1) ∧ q.1 ^ 2 + (q.2 + 1) ^ 2 = mdbRBulb0 (polarAngle (q.2 + 1, -q.1)) ^ 2 := by
      clear bulb_cubic_sos h_rb_else_domain hU_rb_open hU_rb_iff h_rb_else_sm
        h_rb_overlap h_not_shelf_in_U_rb hq_circ_bulb_bounds hBulb_hit_and_bounds hBulb_hit hRBulb0_bounds
        mdbLift_props hScaleU_bounds hDisk_outer hBulb_cut_avoid hBulb_sub
      intro z hz_c q hq2_le
      have hq_ne : q ≠ (0, -1) := fun h0 => (hAnchors_center z h0).ne hz_c
      refine ⟨hq_ne, ?_⟩
      have hz2_le : z.2 ≤ -mdbYBdry (19 / 20) := (hCircle_bounds z hz_c).2 hq2_le
      have hz2_ge : -3 / 4 ≤ z.2 := by
        have hz2_sq : z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by linarith [hz_c, sq_nonneg z.1]
        have habs : |z.2| ≤ 3 / 4 := by
          by_contra hgt; have := sq_lt_sq' (by linarith [abs_nonneg z.2]) (not_le.mp hgt)
          rw [sq_abs] at this; linarith
        linarith [(abs_le.mp habs).1]
      have hy19_lt925 : mdbYBdry (19 / 20) < 9 / 25 := lt_trans
        (hYB_mono ⟨by norm_num, by linarith [hUB_top_gt2]⟩ ⟨by norm_num, by linarith [hUB_top_gt2]⟩ (by norm_num)) hYB_2720
      have hy19_nn : 0 ≤ mdbYBdry (19 / 20) := (hYB_mem (19 / 20) ⟨by norm_num, by linarith [hUB_top_gt2]⟩).1
      set α₀ := Real.arcsin ((4 / 3 : ℝ) * z.2)
      have hα₀_lo : -Real.pi / 2 ≤ α₀ := by
        have h_m1 : Real.arcsin (-1) = -Real.pi / 2 := by
          rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, ← Real.sin_pi_div_two, ← Real.sin_neg]
          exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [← h_m1]; dsimp only [α₀]
        rcases eq_or_lt_of_le (by linarith : (-1 : ℝ) ≤ (4 / 3 : ℝ) * z.2) with heq | hlt
        · rw [heq]
        · exact (Real.arcsin_lt_arcsin (by norm_num) hlt (by linarith)).le
      have hα₀_hi : α₀ ≤ -mdbTheta1920 := by
        have h_m19 : Real.arcsin (-(4 / 3 : ℝ) * mdbYBdry (19 / 20)) = -mdbTheta1920 := by
          unfold mdbTheta1920
          rw [show -(4 / 3 : ℝ) * mdbYBdry (19 / 20) = -((4 / 3 : ℝ) * mdbYBdry (19 / 20)) by ring, Real.arcsin_neg]
        rw [← h_m19]; dsimp only [α₀]
        rcases eq_or_lt_of_le (by linarith : (4 / 3 : ℝ) * z.2 ≤ -(4 / 3 : ℝ) * mdbYBdry (19 / 20)) with heq | hlt
        · rw [heq]
        · exact (Real.arcsin_lt_arcsin (by linarith) hlt (by linarith)).le
      have hcos_α₀ : 0 ≤ Real.cos α₀ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα₀_lo], by linarith [hα₀_hi, hThetas.1, Real.pi_pos]⟩
      have hsin_α₀ : (3 / 4 : ℝ) * Real.sin α₀ = z.2 := by
        dsimp only [α₀]; rw [Real.sin_arcsin (by linarith) (by linarith)]; ring
      have hcos_α₀_abs : (3 / 4 : ℝ) * Real.cos α₀ = |z.1| := by
        rw [hcos_sqrt_of_nonneg α₀ hcos_α₀, hsin_α₀, show 9 / 16 - z.2 ^ 2 = z.1 ^ 2 by linarith [hz_c], Real.sqrt_sq_eq_abs]
      set θ : ℝ := if 0 ≤ z.1 then α₀ else -Real.pi - α₀
      have hθ_props : θ ∈ Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920) ∧ c_circ θ = z := by
        dsimp only [θ]; split_ifs with hz1
        · refine ⟨⟨by linarith [hα₀_lo, hThetas.1, hThetas.2.1, hThetas.2.2, Real.pi_pos], hα₀_hi⟩, ?_⟩
          ext
          · dsimp only [c_circ]; rw [hcos_α₀_abs, abs_of_nonneg hz1]
          · exact hsin_α₀
        · have hz1_neg : z.1 < 0 := not_le.mp hz1
          refine ⟨⟨by linarith [hα₀_hi], by linarith [hα₀_lo, hThetas.1, hThetas.2.1, hThetas.2.2, Real.pi_pos]⟩, ?_⟩
          ext
          · dsimp only [c_circ]
            rw [show -Real.pi - α₀ = -(α₀ + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi,
                mul_neg, hcos_α₀_abs, abs_of_neg hz1_neg, neg_neg]
          · dsimp only [c_circ]
            rw [show -Real.pi - α₀ = -(α₀ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg, hsin_α₀]
      have hq_eq : q_circ θ = q := by dsimp only [q_circ, q]; rw [hθ_props.2]
      set ψ := polarAngle (q.2 + 1, -q.1)
      set ρ := polarRadius (q.2 + 1, -q.1)
      have hzne : (q.2 + 1, -q.1) ≠ (0, 0) := fun h0 => hq_ne (Prod.ext
        (by have := congrArg Prod.snd h0; dsimp at this; linarith)
        (by have := congrArg Prod.fst h0; dsimp at this; linarith))
      have hp_pol := polarAngle_props (q.2 + 1, -q.1) hzne
      have hρ_pos : 0 < ρ := hp_pol.1
      have hρ_sq : q.1 ^ 2 + (q.2 + 1) ^ 2 = ρ ^ 2 := by
        dsimp only [ρ, polarRadius]; rw [Real.sq_sqrt (by positivity)]; ring
      rw [hρ_sq]
      by_cases hshelf : 0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ
      · have hR_val : mdbRBulb0 ψ = (1 / 4) / Real.cos ψ := by
          unfold mdbRBulb0; exact ite_eq_left_iff.mpr (fun h => absurd hshelf h)
        have hq2_gt : -1 < q.2 := by
          have hc_pos := hshelf.1; rw [hp_pol.2.1] at hc_pos; dsimp only at hc_pos
          linarith [(div_pos_iff_of_pos_right hρ_pos).mp hc_pos]
        have hq1_abs_le : |q.1| ≤ 9 / 8 := by
          have hs_le := hshelf.2; rw [hp_pol.2.1, hp_pol.2.2] at hs_le; dsimp only at hs_le
          rw [abs_div, abs_neg, abs_of_pos hρ_pos, mul_div_assoc', div_le_div_iff_of_pos_right hρ_pos] at hs_le
          linarith [hq2_le]
        set t := -z.2
        have ht_ge19 : mdbYBdry (19 / 20) ≤ t := by dsimp only [t]; linarith
        have ht_lt925 : t < 9 / 25 := by
          by_contra hge925; have ht_ge : 9 / 25 ≤ t := not_lt.mp hge925
          by_cases ht_top : t ≤ Real.sqrt 13 / 6
          · have hq1_abs_ub : |q.1| = mdbUBdry t := by
              change |(1 / 2 + 12 * z.2 ^ 2) * z.1| = _
              rw [abs_mul, abs_of_pos (by positivity), show z.2 ^ 2 = t ^ 2 by dsimp [t]; ring,
                  show |z.1| = Real.sqrt (9 / 16 - t ^ 2) by rw [← Real.sqrt_sq_eq_abs]; congr 1; dsimp [t]; linarith [hz_c]]
              rfl
            have hub_ge : mdbUBdry (9 / 25) ≤ mdbUBdry t :=
              hUB_mono.monotoneOn ⟨by norm_num, by linarith [h_sqrt13_gt]⟩ ⟨by linarith, ht_top⟩ ht_ge
            linarith [hUB_925_gt, hq1_abs_le]
          · have h14_lt : 14 / 25 < t := by linarith [not_le.mp ht_top, h_sqrt13_gt]
            have hwy1 : mdbWy (z.2 ^ 2) = 1 := by
              unfold mdbWy
              have hsq : (14 / 25 : ℝ) ^ 2 < z.2 ^ 2 := by
                rw [show z.2 ^ 2 = t ^ 2 by dsimp [t]; ring]; exact sq_lt_sq' (by linarith) h14_lt
              exact rbgTrap_of_one_le _ ((le_div_iff₀ (by norm_num)).mpr (by linarith))
            have hq2_formula : q.2 = (67 / 20 : ℝ) * z.2 := by
              change ((1 - mdbWy (z.2 ^ 2)) * mdbScaleU _ + (67 / 20 : ℝ) * mdbWy (z.2 ^ 2)) * z.2 = _
              rw [hwy1]; ring
            have hq2_lt_m1 : q.2 < -1 := by rw [hq2_formula]; dsimp only [t] at h14_lt; linarith
            linarith
        have hq1_abs_ub : |q.1| = mdbUBdry t := by
          change |(1 / 2 + 12 * z.2 ^ 2) * z.1| = _
          rw [abs_mul, abs_of_pos (by positivity), show z.2 ^ 2 = t ^ 2 by dsimp [t]; ring,
              show |z.1| = Real.sqrt (9 / 16 - t ^ 2) by rw [← Real.sqrt_sq_eq_abs]; congr 1; dsimp [t]; linarith [hz_c]]
          rfl
        have ht_le54 : t ≤ mdbYBdry (5 / 4) := by
          by_contra hgt54
          have hub_gt : 5 / 4 < mdbUBdry t := by
            calc (5 / 4 : ℝ) = mdbUBdry (mdbYBdry (5 / 4)) := (hYB_inv.2 ⟨by norm_num, by linarith [hUB_top_gt2]⟩).symm
              _ < mdbUBdry t := hUB_mono (hYB_mem (5 / 4) ⟨by norm_num, by linarith [hUB_top_gt2]⟩)
                  ⟨by linarith, by linarith [h_sqrt13_gt]⟩ (not_le.mp hgt54)
          linarith [hq1_abs_ub, hq1_abs_le]
        have hsh_t := hPhiDB_shelf t ⟨ht_ge19, ht_le54⟩
        have hz1_abs : |z.1| = Real.sqrt (9 / 16 - t ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; congr 1; dsimp [t]; linarith [hz_c]
        have hq2_eq_m34 : q.2 = -3 / 4 := by
          rcases le_or_gt 0 z.1 with hz1 | hz1
          · have hz_eq : z = (Real.sqrt (9 / 16 - t ^ 2), -t) :=
              Prod.ext (by rw [← hz1_abs, abs_of_nonneg hz1]) (by dsimp [t]; ring)
            change (mdbPhiDB z).2 = -3 / 4; rw [hz_eq, (hPhiDB_symm _ _).2, hsh_t]; norm_num
          · have hz_eq : z = (-Real.sqrt (9 / 16 - t ^ 2), -t) :=
              Prod.ext (by rw [← hz1_abs, abs_of_neg hz1, neg_neg]) (by dsimp [t]; ring)
            change (mdbPhiDB z).2 = -3 / 4; rw [hz_eq, (hPhiDB_symm _ _).1, (hPhiDB_symm _ _).2, hsh_t]; norm_num
        have hR_eq_ρ : mdbRBulb0 ψ = ρ := by
          have hc_val : Real.cos ψ = (1 / 4 : ℝ) / ρ := by rw [hp_pol.2.1]; dsimp only [ρ]; rw [hq2_eq_m34]; norm_num
          rw [hR_val, hc_val]; field_simp [hρ_pos.ne']
        rw [hR_eq_ρ]
      · have hR_else : mdbRBulb0 ψ = rb_else ψ := by
          unfold mdbRBulb0; exact ite_eq_right_iff.mpr (fun h => absurd h hshelf)
        have h_lift_eq : mdbLiftPosX (Real.cos ψ, Real.sin ψ) = mdbBulbAng θ := by
          rw [hp_pol.2.1, hp_pol.2.2]
          have := mdbLift_scale ρ⁻¹ (q.2 + 1, -q.1) (inv_pos.mpr hρ_pos)
          dsimp only at this; rw [inv_mul_eq_div, inv_mul_eq_div] at this; rw [this]
          change mdbLiftPosX (q.2 + 1, -q.1) = mdbLiftPosX ((q_circ θ).2 + 1, -(q_circ θ).1)
          rw [hq_eq]
        have hbij := hBulb_ift.2.1; rw [hBulbAng_lo, hBulbAng_hi] at hbij
        have h_inv_θ : Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920))
            (mdbLiftPosX (Real.cos ψ, Real.sin ψ)) = θ := by rw [h_lift_eq]; exact hbij.invOn_invFunOn.1 hθ_props.1
        have hR_eq_ρ : mdbRBulb0 ψ = ρ := by
          rw [hR_else]; dsimp only [rb_else]; rw [h_inv_θ, hq_eq]
          dsimp only [ρ]; unfold polarRadius; dsimp only; congr 1; ring
        rw [hR_eq_ρ]
    exact ⟨hRBulb0_sm, hRBulb0_pos, hBulb_shelf5, hRBulb0_bounds, hBulb_hit, hBulb_uniq⟩
  rcases hBlock3B with ⟨hRBulb0_sm, hRBulb0_pos, hBulb_shelf5, hRBulb0_bounds, hBulb_hit, hBulb_uniq⟩

  have hBoundedProfiles : IsBoundedDogBoneProfiles mdbRR0 mdbRL0 mdbRBulb0 :=
    ⟨hRR0_sm, hRR0_per, hRR0_pos,
     hRL0_sm, hRL0_per, hRL0_pos,
     hRBulb0_sm, hRBulb0_per, hRBulb0_pos,
     hRR0_bounds, hRR0_cap, hRL0_bounds, hRL0_cap,
     fun ψ hc hs => hBulb_shelf5 ψ hc (by linarith),
     hRBulb0_bounds⟩

  
  
  
  have hSetEq : mdbPhiDB '' rbgClosedDisk2 (3 / 4) = rbgDogBoneSet mdbRR0 mdbRL0 mdbRBulb0 := by
    have hRL0_def : ∀ φ : ℝ, mdbRL0 φ = mdbRR0 (Real.pi - φ) := fun _ => rfl
    have hBulb_top_le : ∀ ψ : ℝ, -1 + mdbRBulb0 ψ * Real.cos ψ ≤ -3 / 4 := fun ψ => (hRBulb0_bounds ψ).1
    clear symmStep_of_nonpos rbgTrap_sm rbgTrap_deriv rbgTrap_deriv_nonneg rbgTrap_strictMonoOn
      rbgTrap_of_nonpos rbgTrap_of_one_le rbgTrap_bounds
      waistCap_sm waistCap_sin_sq_eq waistCap_pi_sub waistCap_pos
      polarAngle_scale mdbLift_pos_y mdbLift_neg_x mdbLift_neg_y mdbLift_refl_y
      mdbLift_props mdbLift_hasDerivAt ift_mono ift_anti
      hPhiDB_diffeo hPhiDB_vert_abs hPhiDB_pos_y hScaleU_bounds
      hUB_mono hUB_bij hUB0 hUB_top_gt2 hUB_925_gt hYB_1920 hYB_54 hYB_2720 hThetas
      hPhiDB_shelf hCircle_bounds
      hRR0_sm hRR0_per hRR0_bounds hRL0_sm hRL0_per hRL0_cap hRL0_bounds
      hRBulb0_per hRBulb0_sm hRBulb0_bounds hBoundedProfiles
    obtain ⟨Φ_inv, hΦ_inv_cont, hL_inv, hR_inv⟩ := hPhiDB_inv_exists
    let N : ℝ × ℝ → ℝ := fun p => (Φ_inv p).1 ^ 2 + (Φ_inv p).2 ^ 2
    have hN_cont : Continuous N :=
      ((continuous_fst.comp hΦ_inv_cont).pow 2).add ((continuous_snd.comp hΦ_inv_cont).pow 2)
    have hImg_iff : ∀ p : ℝ × ℝ, p ∈ mdbPhiDB '' rbgClosedDisk2 (3 / 4) ↔ N p ≤ (3 / 4 : ℝ) ^ 2 := by
      intro p; constructor
      · rintro ⟨z, hz, rfl⟩; dsimp only [N]; rw [hL_inv z]; exact hz
      · intro hle; exact ⟨Φ_inv p, hle, hR_inv p⟩
    have hN_eq_iff : ∀ p : ℝ × ℝ,
        N p = (3 / 4 : ℝ) ^ 2 ↔ ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ mdbPhiDB z = p := by
      intro p; constructor
      · intro hEq; exact ⟨Φ_inv p, hEq, hR_inv p⟩
      · rintro ⟨z, hz, rfl⟩; dsimp only [N]; rw [hL_inv z]; exact hz
    have hN_refl_x : ∀ p : ℝ × ℝ, N (-p.1, p.2) = N p := by
      intro p; set z := Φ_inv p; have hp : mdbPhiDB z = p := hR_inv p
      have h_neg : mdbPhiDB (-z.1, z.2) = (-p.1, p.2) := by rw [(hPhiDB_symm z.1 z.2).1, hp]
      have h_inv : Φ_inv (-p.1, p.2) = (-z.1, z.2) := by rw [← h_neg, hL_inv]
      dsimp only [N]; rw [h_inv]; dsimp only; ring
    have hN_neg : ∀ p : ℝ × ℝ, N (-p.1, -p.2) = N p := by
      intro p; set z := Φ_inv p; have hp : mdbPhiDB z = p := hR_inv p
      have h_neg : mdbPhiDB (-z.1, -z.2) = (-p.1, -p.2) := by
        rw [(hPhiDB_symm z.1 (-z.2)).1, (hPhiDB_symm z.1 z.2).2, hp]
      have h_inv : Φ_inv (-p.1, -p.2) = (-z.1, -z.2) := by rw [← h_neg, hL_inv]
      dsimp only [N]; rw [h_inv]; dsimp only; ring
    have hPiece3_iff_Piece2 : ∀ p : ℝ × ℝ,
        (3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ mdbRBulb0 (polarAngle (1 - p.2, p.1)) ^ 2) ↔
        ((-p.2) ≤ -3 / 4 ∧ (-p.1) ^ 2 + (-p.2 + 1) ^ 2 ≤ mdbRBulb0 (polarAngle (-p.2 + 1, -(-p.1))) ^ 2) := by
      intro p
      have h1 : 3 / 4 ≤ p.2 ↔ -p.2 ≤ -3 / 4 := ⟨fun h => by linarith, fun h => by linarith⟩
      have h2 : p.1 ^ 2 + (p.2 - 1) ^ 2 = (-p.1) ^ 2 + (-p.2 + 1) ^ 2 := by ring
      have h3 : (1 - p.2, p.1) = (-p.2 + 1, -(-p.1)) := by ext <;> ring
      rw [h1, h2, h3]
    have hRL_iff_RR_refl : ∀ p : ℝ × ℝ,
        (mdbRL0 (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2) ↔
        (mdbRR0 (polarAngle (-p.1 - 1, p.2)) ^ 2 ≤ (-p.1 - 1) ^ 2 + p.2 ^ 2) := by
      intro p
      by_cases hz : (p.1 + 1, p.2) = (0, 0)
      · have hp1 : p.1 + 1 = 0 := congrArg Prod.fst hz
        have hp2 : p.2 = 0 := congrArg Prod.snd hz
        rw [hp1, hp2, show -p.1 - 1 = 0 by linarith, show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num]
        have hposL : 0 < mdbRL0 (polarAngle (0, 0)) ^ 2 := sq_pos_of_pos (hRL0_pos _)
        have hposR : 0 < mdbRR0 (polarAngle (0, 0)) ^ 2 := sq_pos_of_pos (hRR0_pos _)
        constructor <;> (intro h; linarith)
      · have hz' : (-p.1 - 1, p.2) ≠ (0, 0) := by
          intro h0; apply hz
          have h0_1 : -p.1 - 1 = 0 := congrArg Prod.fst h0
          have h0_2 : p.2 = 0 := congrArg Prod.snd h0
          exact Prod.ext (by linarith) h0_2
        have hpA := polarAngle_props (p.1 + 1, p.2) hz
        have hpB := polarAngle_props (-p.1 - 1, p.2) hz'
        have hrad : polarRadius (-p.1 - 1, p.2) = polarRadius (p.1 + 1, p.2) := by
          unfold polarRadius; dsimp only; ring_nf
        have hcos : Real.cos (polarAngle (-p.1 - 1, p.2)) = Real.cos (Real.pi - polarAngle (p.1 + 1, p.2)) := by
          rw [Real.cos_pi_sub, hpB.2.1, hpA.2.1, hrad]; dsimp only; ring
        have hsin : Real.sin (polarAngle (-p.1 - 1, p.2)) = Real.sin (Real.pi - polarAngle (p.1 + 1, p.2)) := by
          rw [Real.sin_pi_sub, hpB.2.2, hpA.2.2, hrad]
        rw [show mdbRR0 (polarAngle (-p.1 - 1, p.2)) = mdbRL0 (polarAngle (p.1 + 1, p.2)) by
          rw [hRL0_def, (hTrig_congr _ _ hcos hsin).1],
          show (-p.1 - 1) ^ 2 + p.2 ^ 2 = (p.1 + 1) ^ 2 + p.2 ^ 2 by ring]
    have polarRadius_eq_zero : ∀ z : ℝ × ℝ, z = (0, 0) → polarRadius z = 0 := by
      intro z hz; rw [hz]; unfold polarRadius; norm_num
    have fwd_bot_bulb : ∀ p : ℝ × ℝ, N p ≤ (3 / 4 : ℝ) ^ 2 → p.2 ≤ -3 / 4 →
        p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ mdbRBulb0 (polarAngle (p.2 + 1, -p.1)) ^ 2 := by
      intro p hNp hp2_le
      set ψ := polarAngle (p.2 + 1, -p.1); set Rb := mdbRBulb0 ψ; set ρ := polarRadius (p.2 + 1, -p.1)
      have hRb_pos : 0 < Rb := hRBulb0_pos ψ
      have hρ_sq : p.1 ^ 2 + (p.2 + 1) ^ 2 = ρ ^ 2 := by dsimp only [ρ, polarRadius]; rw [Real.sq_sqrt (by positivity)]; ring
      rw [hρ_sq]
      have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
      suffices h_le : ρ ≤ Rb by exact sq_le_sq' (by linarith) h_le
      by_cases hρ0 : ρ = 0
      · rw [hρ0]; exact hRb_pos.le
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
        have hzne : (p.2 + 1, -p.1) ≠ (0, 0) := fun h0 => hρ0 (polarRadius_eq_zero _ h0)
        have hp_pol := polarAngle_props (p.2 + 1, -p.1) hzne
        have hp2_1_eq : p.2 + 1 = ρ * Real.cos ψ := by
          have hcos : Real.cos ψ = (p.2 + 1) / ρ := hp_pol.2.1; rw [hcos, mul_div_cancel₀ _ hρ_pos.ne']
        have hp1_eq : p.1 = -ρ * Real.sin ψ := by
          have hsin : Real.sin ψ = (-p.1) / ρ := hp_pol.2.2
          have : -p.1 = ρ * Real.sin ψ := by rw [hsin, mul_div_cancel₀ _ hρ_pos.ne']
          linarith
        by_cases hshelf : 0 < Real.cos ψ ∧ |Real.sin ψ| ≤ 5 * Real.cos ψ
        · have hRb_form : Rb = (1 / 4) / Real.cos ψ := hBulb_shelf5 ψ hshelf.1 hshelf.2
          rw [hRb_form, le_div_iff₀ hshelf.1]; linarith [hp2_1_eq, hp2_le]
        · have hp2_lt : p.2 < -3 / 4 := by
            rcases lt_or_eq_of_le hp2_le with hlt | heq
            · exact hlt
            · exfalso; apply hshelf
              have hz_disk : Φ_inv p ∈ rbgClosedDisk2 (3 / 4) := hNp
              have hp1_le54 : |p.1| ≤ 5 / 4 := by
                by_contra hgt
                have hgt' : 5 / 4 < |(mdbPhiDB (Φ_inv p)).1| := by rw [hR_inv p]; exact lt_of_not_ge hgt
                have hp2_gt := (hDisk_outer (Φ_inv p) hz_disk).2 hgt'
                rw [hR_inv p, heq] at hp2_gt; norm_num at hp2_gt
              have hcos_eq : Real.cos ψ = (1 / 4 : ℝ) / ρ := by
                have h1 : Real.cos ψ = (p.2 + 1) / ρ := hp_pol.2.1; rw [h1, heq]; ring
              have hsin_eq : Real.sin ψ = (-p.1) / ρ := hp_pol.2.2
              refine ⟨by rw [hcos_eq]; positivity, ?_⟩
              rw [hsin_eq, hcos_eq, abs_div, abs_neg, abs_of_pos hρ_pos, div_le_iff₀ hρ_pos]
              have : (5 : ℝ) * ((1 / 4 : ℝ) / ρ) * ρ = 5 / 4 := by field_simp [hρ_pos.ne']
              linarith
          by_contra hgt_Rb; have hgt : Rb < ρ := lt_of_not_ge hgt_Rb
          let g : ℝ → ℝ × ℝ := fun t => (-t * Real.sin ψ, -1 + t * Real.cos ψ)
          have hg_cont : Continuous g :=
            (continuous_id.neg.mul continuous_const).prodMk (continuous_const.add (continuous_id.mul continuous_const))
          have hg_ρ : g ρ = p := Prod.ext hp1_eq.symm (by dsimp [g]; linarith [hp2_1_eq])
          have hg_uniq : ∀ t : ℝ, 0 < t → (g t).2 ≤ -3 / 4 → N (g t) = (3 / 4 : ℝ) ^ 2 → t = Rb := by
            intro t ht hgt2 hN_eq
            obtain ⟨z, hz_c, hfz⟩ := (hN_eq_iff (g t)).mp hN_eq
            have hbu := hBulb_uniq z hz_c (by rw [hfz]; exact hgt2)
            rw [hfz] at hbu
            have h_rad_gt : (g t).1 ^ 2 + ((g t).2 + 1) ^ 2 = t ^ 2 := by
              dsimp only [g]
              calc (-t * Real.sin ψ) ^ 2 + (-1 + t * Real.cos ψ + 1) ^ 2
                  = t ^ 2 * ((Real.cos ψ) ^ 2 + (Real.sin ψ) ^ 2) := by ring
                _ = t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have h_gz_ne : ((g t).2 + 1, -(g t).1) ≠ (0, 0) := by
              intro h0
              have h1 : (g t).2 + 1 = 0 := congrArg Prod.fst h0
              have h2 : -(g t).1 = 0 := congrArg Prod.snd h0
              have ht0 : t ^ 2 = 0 := by rw [← h_rad_gt, ← neg_sq, h2, h1]; ring
              exact ht.ne' (sq_eq_zero_iff.mp ht0)
            have hp_gt := polarAngle_props ((g t).2 + 1, -(g t).1) h_gz_ne
            have hrad_t : polarRadius ((g t).2 + 1, -(g t).1) = t := by
              unfold polarRadius
              rw [show ((g t).2 + 1) ^ 2 + (-(g t).1) ^ 2 = t ^ 2 by rw [← h_rad_gt]; ring, Real.sqrt_sq ht.le]
            have hcos_t : Real.cos (polarAngle ((g t).2 + 1, -(g t).1)) = Real.cos ψ := by
              rw [hp_gt.2.1, hrad_t]; dsimp only [g]; field_simp [ht.ne']; ring
            have hsin_t : Real.sin (polarAngle ((g t).2 + 1, -(g t).1)) = Real.sin ψ := by
              rw [hp_gt.2.2, hrad_t]; dsimp only [g]; field_simp [ht.ne']
            rw [h_rad_gt, (hTrig_congr _ _ hcos_t hsin_t).2.2] at hbu
            exact (sq_eq_sq₀ ht.le hRb_pos.le).mp hbu.2
          have hN_gρ_lt : N (g ρ) < (3 / 4 : ℝ) ^ 2 := by
            rcases lt_or_eq_of_le (by rw [hg_ρ]; exact hNp : N (g ρ) ≤ (3 / 4 : ℝ) ^ 2) with hlt | heq
            · exact hlt
            · exfalso; linarith [hg_uniq ρ hρ_pos (by rw [hg_ρ]; exact hp2_le) heq]
          by_cases hcos_pos : 0 < Real.cos ψ
          · have hsin_gt5 : 5 * Real.cos ψ < |Real.sin ψ| := lt_of_not_ge (fun hle => hshelf ⟨hcos_pos, hle⟩)
            set t_sh := (1 / 4 : ℝ) / Real.cos ψ
            have hρ_lt_sh : ρ < t_sh := by dsimp [t_sh]; rw [lt_div_iff₀ hcos_pos]; linarith [hp2_1_eq, hp2_lt]
            have hN_sh_gt : (3 / 4 : ℝ) ^ 2 < N (g t_sh) := by
              by_contra hle_sh
              have hle_sh' : Φ_inv (g t_sh) ∈ rbgClosedDisk2 (3 / 4) := not_lt.mp hle_sh
              have hg1_gt : 5 / 4 < |(g t_sh).1| := by
                dsimp [g, t_sh]; rw [abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hcos_pos),
                  div_mul_eq_mul_div, lt_div_iff₀ hcos_pos]; linarith
              have hg2_eq : |(g t_sh).2| = 3 / 4 := by dsimp [g, t_sh]; rw [div_mul_cancel₀ _ hcos_pos.ne']; norm_num
              have h_out := (hDisk_outer (Φ_inv (g t_sh)) hle_sh').2 (by rw [hR_inv]; exact hg1_gt)
              rw [hR_inv, hg2_eq] at h_out; linarith
            obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc hρ_lt_sh.le
              (hN_cont.comp hg_cont).continuousOn ⟨hN_gρ_lt.le, hN_sh_gt.le⟩
            have ht₂_pos : 0 < t₂ := lt_of_lt_of_le hρ_pos ht₂_mem.1
            have ht₂_y : (g t₂).2 ≤ -3 / 4 := by
              dsimp [g]
              have := mul_le_mul_of_nonneg_right ht₂_mem.2 hcos_pos.le
              dsimp [t_sh] at this; rw [div_mul_cancel₀ _ hcos_pos.ne'] at this; linarith
            linarith [hg_uniq t₂ ht₂_pos ht₂_y ht₂_eq, ht₂_mem.1]
          · have hcos_le : Real.cos ψ ≤ 0 := not_lt.mp hcos_pos
            have hN_20_gt : (3 / 4 : ℝ) ^ 2 < N (g 20) := by
              have hg20_norm : (mdbPhiDB (Φ_inv (g 20))).1 ^ 2 + ((mdbPhiDB (Φ_inv (g 20))).2 + 1) ^ 2 = 20 ^ 2 := by
                rw [hR_inv]; dsimp only [g]
                calc (-20 * Real.sin ψ) ^ 2 + (-1 + 20 * Real.cos ψ + 1) ^ 2
                    = 20 ^ 2 * ((Real.cos ψ) ^ 2 + (Real.sin ψ) ^ 2) := by ring
                  _ = 20 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
              exact (hAnchors (Φ_inv (g 20))).2.2.2.2 hg20_norm
            have hρ_lt_20 : ρ < 20 := by
              by_contra hge20
              rcases eq_or_lt_of_le (not_lt.mp hge20) with heq20 | hgt20
              · rw [← heq20] at hN_gρ_lt; linarith
              · obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' hgt20.le
                  (hN_cont.comp hg_cont).continuousOn ⟨hN_gρ_lt.le, hN_20_gt.le⟩
                have ht₂_pos : 0 < t₂ := by linarith [ht₂_mem.1]
                have ht₂_Rb := hg_uniq t₂ ht₂_pos (by dsimp only [g]; linarith [mul_nonpos_of_nonneg_of_nonpos ht₂_pos.le hcos_le]) ht₂_eq
                obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 20)
                  (hN_cont.comp hg_cont).continuousOn
                  ⟨by change N (g 0) ≤ (3 / 4 : ℝ) ^ 2
                      rw [show g 0 = (0, -1) by ext <;> simp [g]]
                      exact ((hAnchors (Φ_inv (0, -1))).2.2.1 (hR_inv (0, -1))).le, hN_20_gt.le⟩
                change N (g t₁) = (3 / 4 : ℝ) ^ 2 at ht₁_eq
                have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (fun h0 => by
                  rw [← h0, show g 0 = (0, -1) by ext <;> simp [g]] at ht₁_eq
                  exact ((hAnchors (Φ_inv (0, -1))).2.2.1 (hR_inv (0, -1))).ne ht₁_eq)
                have ht₁_Rb := hg_uniq t₁ ht₁_pos (by dsimp only [g]; linarith [mul_nonpos_of_nonneg_of_nonpos ht₁_pos.le hcos_le]) ht₁_eq
                have ht₁_lt20 : t₁ < 20 := lt_of_le_of_ne ht₁_mem.2 (fun h20 => by rw [h20] at ht₁_eq; exact hN_20_gt.ne' ht₁_eq)
                have ht₂_gt20 : 20 < t₂ := lt_of_le_of_ne ht₂_mem.1 (fun h20 => by rw [← h20] at ht₂_eq; exact hN_20_gt.ne' ht₂_eq)
                linarith
            obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc hρ_lt_20.le
              (hN_cont.comp hg_cont).continuousOn ⟨hN_gρ_lt.le, hN_20_gt.le⟩
            have ht₂_pos : 0 < t₂ := lt_of_lt_of_le hρ_pos ht₂_mem.1
            have ht₂_Rb := hg_uniq t₂ ht₂_pos (by dsimp only [g]; linarith [mul_nonpos_of_nonneg_of_nonpos ht₂_pos.le hcos_le]) ht₂_eq
            have ht₂_gt_ρ : ρ < t₂ := lt_of_le_of_ne ht₂_mem.1 (fun h_eq => by rw [← h_eq] at ht₂_eq; exact hN_gρ_lt.ne ht₂_eq)
            linarith
    have fwd_right_waist : ∀ q : ℝ × ℝ, N q ≤ (3 / 4 : ℝ) ^ 2 → |q.2| < 3 / 4 →
        mdbRR0 (polarAngle (q.1 - 1, q.2)) ^ 2 ≤ (q.1 - 1) ^ 2 + q.2 ^ 2 := by
      intro q hNq hq2_lt
      have hq1_lt : |q.1| < 19 / 20 := by
        by_contra hge
        have h_out := (hDisk_outer (Φ_inv q) hNq).1 (by rw [hR_inv]; exact not_lt.mp hge)
        rw [hR_inv] at h_out; linarith
      have hq1_sub_neg : q.1 - 1 < 0 := by linarith [(abs_lt.mp hq1_lt).2]
      set φ := polarAngle (q.1 - 1, q.2); set Rw := mdbRR0 φ; set ρR := polarRadius (q.1 - 1, q.2)
      have hzne : (q.1 - 1, q.2) ≠ (0, 0) := fun h0 => by have : q.1 - 1 = 0 := congrArg Prod.fst h0; linarith
      have hp_pol := polarAngle_props (q.1 - 1, q.2) hzne
      have hρR_pos : 0 < ρR := hp_pol.1
      have hρR_sq : (q.1 - 1) ^ 2 + q.2 ^ 2 = ρR ^ 2 := by dsimp [ρR, polarRadius]; exact (Real.sq_sqrt (by positivity)).symm
      rw [hρR_sq]; have hRw_pos : 0 < Rw := hRR0_pos φ
      suffices h_le : Rw ≤ ρR by exact sq_le_sq' (by linarith) h_le
      by_contra hlt_Rw; have hlt : ρR < Rw := lt_of_not_ge hlt_Rw
      have hcos_eq : Real.cos φ = (q.1 - 1) / ρR := hp_pol.2.1
      have hsin_eq : Real.sin φ = q.2 / ρR := hp_pol.2.2
      have hcos_neg : Real.cos φ < 0 := by rw [hcos_eq]; exact div_neg_of_neg_of_pos hq1_sub_neg hρR_pos
      have hwh := hWaist_hit φ hcos_neg.le
      let h_ray : ℝ → ℝ × ℝ := fun t => (1 + t * Real.cos φ, t * Real.sin φ)
      have hh_cont : Continuous h_ray :=
        (continuous_const.add (continuous_id.mul continuous_const)).prodMk (continuous_id.mul continuous_const)
      have hh_ρ : h_ray ρR = q := by
        ext
        · dsimp only [h_ray]; rw [hcos_eq, mul_div_cancel₀ _ hρR_pos.ne']; ring
        · dsimp only [h_ray]; rw [hsin_eq, mul_div_cancel₀ _ hρR_pos.ne']
      have hN0_gt : (3 / 4 : ℝ) ^ 2 < N (h_ray 0) := by
        rw [show h_ray 0 = (1, 0) by ext <;> simp [h_ray]]
        exact (hAnchors (Φ_inv (1, 0))).2.2.2.1 (hR_inv (1, 0))
      have hN_ρ_le : (N ∘ h_ray) ρR ≤ (3 / 4 : ℝ) ^ 2 := by change N (h_ray ρR) ≤ (3 / 4 : ℝ) ^ 2; rw [hh_ρ]; exact hNq
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hρR_pos.le
        (hN_cont.comp hh_cont).continuousOn ⟨hN_ρ_le, hN0_gt.le⟩
      change N (h_ray t₀) = (3 / 4 : ℝ) ^ 2 at ht₀_eq
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun h0 => by rw [← h0] at ht₀_eq; exact hN0_gt.ne' ht₀_eq)
      have ht₀_lt_Rw : t₀ < Rw := lt_of_le_of_lt ht₀_mem.2 hlt
      have h_x_pos : 0 ≤ (h_ray t₀).1 := by
        dsimp only [h_ray]; linarith [mul_lt_mul_of_neg_right ht₀_lt_Rw hcos_neg, hwh.1]
      have h_x_le1 : (h_ray t₀).1 ≤ 1 := by
        dsimp only [h_ray]; linarith [mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hcos_neg.le]
      have h_y_le : |(h_ray t₀).2| ≤ 3 / 4 := by
        dsimp only [h_ray]; rw [abs_mul, abs_of_pos ht₀_pos]
        have hq2_eq : |q.2| = ρR * |Real.sin φ| := by
          have := congrArg Prod.snd hh_ρ; dsimp only [h_ray] at this; rw [← this, abs_mul, abs_of_pos hρR_pos]
        linarith [mul_le_mul_of_nonneg_right ht₀_mem.2 (abs_nonneg (Real.sin φ))]
      obtain ⟨z, hz_c, hfz⟩ := (hN_eq_iff (h_ray t₀)).mp ht₀_eq
      have hwu := hWaist_uniq z hz_c (by rw [hfz]; exact h_x_pos) (by rw [hfz]; exact h_x_le1) (by rw [hfz]; exact h_y_le)
      rw [hfz] at hwu
      have h_rad_t0 : ((h_ray t₀).1 - 1) ^ 2 + (h_ray t₀).2 ^ 2 = t₀ ^ 2 := by
        dsimp only [h_ray]
        calc (1 + t₀ * Real.cos φ - 1) ^ 2 + (t₀ * Real.sin φ) ^ 2
            = t₀ ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
          _ = t₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have h_hz_ne : ((h_ray t₀).1 - 1, (h_ray t₀).2) ≠ (0, 0) := by
        intro h0
        have h1 : (h_ray t₀).1 - 1 = 0 := congrArg Prod.fst h0
        have h2 : (h_ray t₀).2 = 0 := congrArg Prod.snd h0
        have ht0 : t₀ ^ 2 = 0 := by rw [← h_rad_t0, h1, h2]; ring
        exact ht₀_pos.ne' (sq_eq_zero_iff.mp ht0)
      have hp_t0 := polarAngle_props ((h_ray t₀).1 - 1, (h_ray t₀).2) h_hz_ne
      have hrad_eq : polarRadius ((h_ray t₀).1 - 1, (h_ray t₀).2) = t₀ := by
        unfold polarRadius; rw [h_rad_t0, Real.sqrt_sq ht₀_pos.le]
      have hcos_t0 : Real.cos (polarAngle ((h_ray t₀).1 - 1, (h_ray t₀).2)) = Real.cos φ := by
        rw [hp_t0.2.1, hrad_eq]; dsimp only [h_ray]; field_simp [ht₀_pos.ne']; ring
      have hsin_t0 : Real.sin (polarAngle ((h_ray t₀).1 - 1, (h_ray t₀).2)) = Real.sin φ := by
        rw [hp_t0.2.2, hrad_eq]; dsimp only [h_ray]; exact mul_div_cancel_left₀ _ ht₀_pos.ne'
      rw [h_rad_t0, (hTrig_congr _ _ hcos_t0 hsin_t0).1] at hwu
      exact ht₀_lt_Rw.ne ((sq_eq_sq₀ ht₀_pos.le hRw_pos.le).mp hwu.2)
    have rev_piece1_nonneg : ∀ p : ℝ × ℝ,
        |p.2| ≤ 3 / 4 → 0 ≤ p.1 → p.1 ≤ 1 →
        mdbRR0 (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 →
        N p ≤ (3 / 4 : ℝ) ^ 2 := by
      clear fwd_bot_bulb fwd_right_waist hPiece3_iff_Piece2 hRL_iff_RR_refl hN_refl_x hN_neg
        hBulb_shelf5 hBulb_hit hBulb_uniq hBulb_top_le hRBulb0_pos hRL0_pos hRL0_def hDisk_outer
      intro p hp2_le hp1_nn hp1_le1 hRR_le
      set φ := polarAngle (p.1 - 1, p.2); set Rw := mdbRR0 φ; set ρR := polarRadius (p.1 - 1, p.2)
      have hRw_pos : 0 < Rw := hRR0_pos φ
      have hρR_nn : 0 ≤ ρR := Real.sqrt_nonneg _
      have hρR_sq : (p.1 - 1) ^ 2 + p.2 ^ 2 = ρR ^ 2 := by dsimp only [ρR, polarRadius]; exact (Real.sq_sqrt (by positivity)).symm
      have hRw_le_ρ : Rw ≤ ρR := by
        have hsq : Rw ^ 2 ≤ ρR ^ 2 := by rw [← hρR_sq]; exact hRR_le
        by_contra hgt
        linarith [sq_lt_sq' (by linarith : -Rw < ρR) (not_le.mp hgt)]
      have hρR_pos : 0 < ρR := lt_of_lt_of_le hRw_pos hRw_le_ρ
      have hzne : (p.1 - 1, p.2) ≠ (0, 0) := fun h0 => hρR_pos.ne' (polarRadius_eq_zero _ h0)
      have hp_pol := polarAngle_props (p.1 - 1, p.2) hzne
      have hcos_eq : Real.cos φ = (p.1 - 1) / ρR := hp_pol.2.1
      have hsin_eq : Real.sin φ = p.2 / ρR := hp_pol.2.2
      have hcos_le : Real.cos φ ≤ 0 := by rw [hcos_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hρR_pos.le
      have hp_eq : p = (1 + ρR * Real.cos φ, ρR * Real.sin φ) := by
        ext
        · dsimp only; rw [hcos_eq, mul_div_cancel₀ _ hρR_pos.ne']; ring
        · dsimp only; rw [hsin_eq, mul_div_cancel₀ _ hρR_pos.ne']
      rcases eq_or_lt_of_le hRw_le_ρ with h_eq_Rw | h_gt_Rw
      · obtain ⟨_, _, z, hz_c, hfz⟩ := hWaist_hit φ hcos_le
        rw [← show p = (1 + Rw * Real.cos φ, Rw * Real.sin φ) by rw [hp_eq, h_eq_Rw]] at hfz
        exact ((hN_eq_iff p).mpr ⟨z, hz_c, hfz⟩).le
      · have hcos_neg : Real.cos φ < 0 := by
          refine lt_of_le_of_ne hcos_le (fun hcos0 => ?_)
          have hp1_1 : p.1 = 1 := by have := congrArg Prod.fst hp_eq; dsimp only at this; rw [hcos0] at this; linarith
          have hsin_sq1 : (Real.sin φ) ^ 2 = 1 := by have := Real.cos_sq_add_sin_sq φ; rw [hcos0] at this; linarith
          have hsin_abs1 : |Real.sin φ| = 1 := by
            have := sq_eq_sq₀ (abs_nonneg (Real.sin φ)) (by norm_num : (0 : ℝ) ≤ 1)
            rw [sq_abs, one_pow] at this; exact this.mp hsin_sq1
          have hRw_eq34 : Rw = 3 / 4 := by
            dsimp only [Rw]; rw [hRR0_cap φ (by linarith), waistCap_top φ (by linarith), hsin_abs1, div_one]
          have hρR_le34 : ρR ≤ 3 / 4 := by
            dsimp only [ρR, polarRadius]; rw [hp1_1, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]; exact hp2_le
          linarith
        let h_ray : ℝ → ℝ × ℝ := fun t => (1 + t * Real.cos φ, t * Real.sin φ)
        have hh_cont : Continuous h_ray :=
          (continuous_const.add (continuous_id.mul continuous_const)).prodMk (continuous_id.mul continuous_const)
        have hh_ρ : h_ray ρR = p := hp_eq.symm
        have hh_uniq : ∀ t : ℝ, 0 < t → 0 ≤ (h_ray t).1 → (h_ray t).1 ≤ 1 →
            |(h_ray t).2| ≤ 3 / 4 → N (h_ray t) = (3 / 4 : ℝ) ^ 2 → t = Rw := by
          intro t ht hx0 hx1 hy34 hN_eq
          obtain ⟨z, hz_c, hfz⟩ := (hN_eq_iff (h_ray t)).mp hN_eq
          have hwu := hWaist_uniq z hz_c (by rw [hfz]; exact hx0) (by rw [hfz]; exact hx1) (by rw [hfz]; exact hy34)
          rw [hfz] at hwu
          have h_rad_t : ((h_ray t).1 - 1) ^ 2 + (h_ray t).2 ^ 2 = t ^ 2 := by
            dsimp only [h_ray]
            calc (1 + t * Real.cos φ - 1) ^ 2 + (t * Real.sin φ) ^ 2
                = t ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
              _ = t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have h_ne : ((h_ray t).1 - 1, (h_ray t).2) ≠ (0, 0) := by
            intro h0
            have h1 : (h_ray t).1 - 1 = 0 := congrArg Prod.fst h0
            have h2 : (h_ray t).2 = 0 := congrArg Prod.snd h0
            have ht0 : t ^ 2 = 0 := by rw [← h_rad_t, h1, h2]; ring
            exact ht.ne' (sq_eq_zero_iff.mp ht0)
          have hp_t := polarAngle_props ((h_ray t).1 - 1, (h_ray t).2) h_ne
          have hrad_eq : polarRadius ((h_ray t).1 - 1, (h_ray t).2) = t := by
            unfold polarRadius; rw [h_rad_t, Real.sqrt_sq ht.le]
          have hcos_t : Real.cos (polarAngle ((h_ray t).1 - 1, (h_ray t).2)) = Real.cos φ := by
            rw [hp_t.2.1, hrad_eq]; dsimp only [h_ray]; field_simp [ht.ne']; ring
          have hsin_t : Real.sin (polarAngle ((h_ray t).1 - 1, (h_ray t).2)) = Real.sin φ := by
            rw [hp_t.2.2, hrad_eq]; dsimp only [h_ray]; exact mul_div_cancel_left₀ _ ht.ne'
          rw [h_rad_t, (hTrig_congr _ _ hcos_t hsin_t).1] at hwu
          exact (sq_eq_sq₀ ht.le hRw_pos.le).mp hwu.2
        let t_x : ℝ := 1 / (-Real.cos φ)
        have hρ_le_tx : ρR ≤ t_x := by
          dsimp only [t_x]; rw [le_div_iff₀ (neg_pos.mpr hcos_neg)]
          have := congrArg Prod.fst hp_eq; dsimp only at this; linarith
        let t_ex : ℝ := if Real.sin φ = 0 then t_x else min t_x ((3 / 4 : ℝ) / |Real.sin φ|)
        have hρ_le_tex : ρR ≤ t_ex := by
          dsimp only [t_ex]; split_ifs with hsin0
          · exact hρ_le_tx
          · refine le_min hρ_le_tx ?_
            rw [le_div_iff₀ (abs_pos.mpr hsin0)]
            have := congrArg Prod.snd hp_eq; dsimp only at this
            have habs : |p.2| = ρR * |Real.sin φ| := by rw [this, abs_mul, abs_of_pos hρR_pos]
            linarith
        have htex_le_tx : t_ex ≤ t_x := by
          dsimp only [t_ex]
          split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        have htex_pos : 0 < t_ex := lt_of_lt_of_le hρR_pos hρ_le_tex
        have htex_y : |(h_ray t_ex).2| ≤ 3 / 4 := by
          dsimp only [h_ray]; rw [abs_mul, abs_of_pos htex_pos]; dsimp only [t_ex]
          split_ifs with hsin0
          · rw [hsin0, abs_zero, mul_zero]; norm_num
          · have := mul_le_mul_of_nonneg_right (min_le_right t_x ((3 / 4 : ℝ) / |Real.sin φ|)) (abs_nonneg (Real.sin φ))
            rwa [div_mul_cancel₀ _ (abs_pos.mpr hsin0).ne'] at this
        have htex_x0 : 0 ≤ (h_ray t_ex).1 := by
          dsimp only [h_ray]
          have := mul_le_mul_of_nonneg_right htex_le_tx (neg_pos.mpr hcos_neg).le
          dsimp only [t_x] at this; rw [div_mul_cancel₀ _ (neg_pos.mpr hcos_neg).ne'] at this; linarith
        have htex_x1 : (h_ray t_ex).1 < 1 := by
          dsimp only [h_ray]; linarith [mul_neg_of_pos_of_neg htex_pos hcos_neg]
        have hN_tex_lt : N (h_ray t_ex) < (3 / 4 : ℝ) ^ 2 := by
          by_cases heq_tx : t_ex = t_x
          · have hx_zero : (h_ray t_ex).1 = 0 := by
              rw [heq_tx]; dsimp only [h_ray, t_x]; field_simp [hcos_neg.ne]; ring
            exact (hAnchors (Φ_inv (h_ray t_ex))).1 ⟨by rw [hR_inv]; exact htex_y, by rw [hR_inv]; exact hx_zero⟩
          · have hsin_ne : Real.sin φ ≠ 0 := by
              intro h0; apply heq_tx; dsimp only [t_ex]; rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
            have htex_eq_sin : t_ex = (3 / 4 : ℝ) / |Real.sin φ| := by
              dsimp only [t_ex] at heq_tx ⊢; rw [ite_eq_right_iff.mpr (fun h => absurd h hsin_ne)] at heq_tx ⊢
              rcases min_cases t_x ((3 / 4 : ℝ) / |Real.sin φ|) with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 heq_tx
              · exact h1
            have hy_eq34 : |(h_ray t_ex).2| = 3 / 4 := by
              dsimp only [h_ray]; rw [htex_eq_sin, abs_mul,
                abs_of_pos (div_pos (by norm_num) (abs_pos.mpr hsin_ne)),
                div_mul_cancel₀ _ (abs_pos.mpr hsin_ne).ne']
            have hx_lt_1920 : |(h_ray t_ex).1| < 19 / 20 := by
              rw [abs_of_nonneg htex_x0]; by_contra hge
              have hge' : 19 / 20 ≤ |(h_ray t_ex).1| := by rw [abs_of_nonneg htex_x0]; exact not_lt.mp hge
              have hle54 : |(h_ray t_ex).1| ≤ 5 / 4 := by rw [abs_of_nonneg htex_x0]; linarith
              obtain ⟨z, hz_c, hfz⟩ := hPhiDB_shelf_circle (h_ray t_ex).1 (h_ray t_ex).2 hge' hle54 hy_eq34
              linarith [hh_uniq t_ex htex_pos htex_x0 htex_x1.le hy_eq34.le ((hN_eq_iff (h_ray t_ex)).mpr ⟨z, hz_c, hfz⟩),
                h_gt_Rw, hρ_le_tex]
            exact (hAnchors (Φ_inv (h_ray t_ex))).2.1 ⟨by rw [hR_inv]; exact hy_eq34, by rw [hR_inv]; exact hx_lt_1920⟩
        by_contra hN_gt
        have hN_gt' : (3 / 4 : ℝ) ^ 2 < (N ∘ h_ray) ρR := by
          change (3 / 4 : ℝ) ^ 2 < N (h_ray ρR); rw [hh_ρ]; exact lt_of_not_ge hN_gt
        obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hρ_le_tex
          (hN_cont.comp hh_cont).continuousOn ⟨hN_tex_lt.le, hN_gt'.le⟩
        change N (h_ray t₀) = (3 / 4 : ℝ) ^ 2 at ht₀_eq
        have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hρR_pos ht₀_mem.1
        have ht₀_x0 : 0 ≤ (h_ray t₀).1 := by
          dsimp only [h_ray]
          have := mul_le_mul_of_nonneg_right ht₀_mem.2 (neg_pos.mpr hcos_neg).le
          dsimp only [h_ray] at htex_x0; linarith
        have ht₀_x1 : (h_ray t₀).1 ≤ 1 := by
          dsimp only [h_ray]; linarith [mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hcos_neg.le]
        have ht₀_y : |(h_ray t₀).2| ≤ 3 / 4 := by
          dsimp only [h_ray]; rw [abs_mul, abs_of_pos ht₀_pos]
          have h_ex_y : t_ex * |Real.sin φ| ≤ 3 / 4 := by
            dsimp only [h_ray] at htex_y; rwa [abs_mul, abs_of_pos htex_pos] at htex_y
          exact le_trans (mul_le_mul_of_nonneg_right ht₀_mem.2 (abs_nonneg _)) h_ex_y
        linarith [hh_uniq t₀ ht₀_pos ht₀_x0 ht₀_x1 ht₀_y ht₀_eq, ht₀_mem.1, h_gt_Rw]
    have rev_piece2 : ∀ p : ℝ × ℝ,
        p.2 ≤ -3 / 4 → p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ mdbRBulb0 (polarAngle (p.2 + 1, -p.1)) ^ 2 →
        N p ≤ (3 / 4 : ℝ) ^ 2 := by
      clear fwd_bot_bulb fwd_right_waist rev_piece1_nonneg hPiece3_iff_Piece2 hRL_iff_RR_refl
        hN_refl_x hN_neg waistCap_top hRR0_pos hRR0_cap hRL0_pos hRL0_def hWaist_hit hWaist_uniq hDisk_outer
      intro p hp2_le hρ_sq_le
      set ψ := polarAngle (p.2 + 1, -p.1); set Rb := mdbRBulb0 ψ; set ρ := polarRadius (p.2 + 1, -p.1)
      have hRb_pos : 0 < Rb := hRBulb0_pos ψ
      have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
      have hρ_le_Rb : ρ ≤ Rb := by
        have hsq : ρ ^ 2 ≤ Rb ^ 2 := by dsimp only [ρ, polarRadius]; rw [Real.sq_sqrt (by positivity)]; linarith
        by_contra hgt
        linarith [sq_lt_sq' (by linarith : -ρ < Rb) (not_le.mp hgt)]
      by_cases hρ0 : ρ = 0
      · have hp_center : p = (0, -1) := by
          have hsq0 : (p.2 + 1) ^ 2 + (-p.1) ^ 2 = 0 := by
            by_contra hne
            exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hne))).ne' hρ0
          have h1 : p.2 + 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (-p.1)]) (sq_nonneg _))
          have h2 : -p.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p.2 + 1)]) (sq_nonneg _))
          exact Prod.ext (by linarith) (by linarith)
        rw [hp_center]; exact ((hAnchors (Φ_inv (0, -1))).2.2.1 (hR_inv (0, -1))).le
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
        have hzne : (p.2 + 1, -p.1) ≠ (0, 0) := fun h0 => hρ0 (polarRadius_eq_zero _ h0)
        have hp_pol := polarAngle_props (p.2 + 1, -p.1) hzne
        have hcos_eq : Real.cos ψ = (p.2 + 1) / ρ := hp_pol.2.1
        have hsin_eq : Real.sin ψ = (-p.1) / ρ := hp_pol.2.2
        let g : ℝ → ℝ × ℝ := fun t => (-t * Real.sin ψ, -1 + t * Real.cos ψ)
        have hg_cont : Continuous g :=
          (continuous_id.neg.mul continuous_const).prodMk (continuous_const.add (continuous_id.mul continuous_const))
        have hg_ρ : g ρ = p := by
          ext
          · dsimp only [g]; rw [hsin_eq, neg_mul, mul_div_cancel₀ _ hρ_pos.ne', neg_neg]
          · dsimp only [g]; rw [hcos_eq, mul_div_cancel₀ _ hρ_pos.ne']; ring
        rcases eq_or_lt_of_le hρ_le_Rb with h_eq_Rb | h_lt_Rb
        · by_cases hshelf : 0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ
          · have hRb_form : Rb = (1 / 4) / Real.cos ψ := hBulb_shelf5 ψ hshelf.1 (by linarith [hshelf.2])
            have hp2_eq : p.2 = -3 / 4 := by
              have := congrArg Prod.snd hg_ρ; dsimp only [g] at this
              rw [← this, h_eq_Rb, hRb_form, div_mul_cancel₀ _ hshelf.1.ne']; norm_num
            have hp1_le : |p.1| ≤ 9 / 8 := by
              have := congrArg Prod.fst hg_ρ; dsimp only [g] at this
              rw [← this, h_eq_Rb, hRb_form, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hshelf.1),
                  div_mul_eq_mul_div, div_le_iff₀ hshelf.1]; linarith [hshelf.2]
            by_cases hp1_lt : |p.1| < 19 / 20
            · exact ((hAnchors (Φ_inv p)).2.1 ⟨by rw [hR_inv, hp2_eq]; norm_num, by rw [hR_inv]; exact hp1_lt⟩).le
            · obtain ⟨z, hz_c, hfz⟩ := hPhiDB_shelf_circle p.1 p.2 (not_lt.mp hp1_lt) (by linarith) (by rw [hp2_eq]; norm_num)
              exact ((hN_eq_iff p).mpr ⟨z, hz_c, hfz⟩).le
          · obtain ⟨z, hz_c, hfz⟩ := hBulb_hit ψ hshelf
            rw [← show p = (-Rb * Real.sin ψ, -1 + Rb * Real.cos ψ) by rw [← hg_ρ, h_eq_Rb]] at hfz
            exact ((hN_eq_iff p).mpr ⟨z, hz_c, hfz⟩).le
        · by_contra hN_gt
          have hN_gt' : (3 / 4 : ℝ) ^ 2 < (N ∘ g) ρ := by
            change (3 / 4 : ℝ) ^ 2 < N (g ρ); rw [hg_ρ]; exact lt_of_not_ge hN_gt
          have hN0_lt : (N ∘ g) 0 < (3 / 4 : ℝ) ^ 2 := by
            change N (g 0) < (3 / 4 : ℝ) ^ 2
            rw [show g 0 = (0, -1) by ext <;> simp [g]]
            exact (hAnchors (Φ_inv (0, -1))).2.2.1 (hR_inv (0, -1))
          obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hρ_pos.le
            (hN_cont.comp hg_cont).continuousOn ⟨hN0_lt.le, hN_gt'.le⟩
          change N (g t₀) = (3 / 4 : ℝ) ^ 2 at ht₀_eq
          have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun h0 => by rw [← h0] at ht₀_eq; exact hN0_lt.ne ht₀_eq)
          have ht₀_lt_Rb : t₀ < Rb := lt_of_le_of_lt ht₀_mem.2 h_lt_Rb
          have ht₀_y : (g t₀).2 ≤ -3 / 4 := by
            dsimp only [g]
            by_cases hc : 0 < Real.cos ψ
            · linarith [mul_lt_mul_of_pos_right ht₀_lt_Rb hc, hBulb_top_le ψ]
            · linarith [mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le (not_lt.mp hc)]
          obtain ⟨z, hz_c, hfz⟩ := (hN_eq_iff (g t₀)).mp ht₀_eq
          have hbu := hBulb_uniq z hz_c (by rw [hfz]; exact ht₀_y)
          rw [hfz] at hbu
          have h_rad_t0 : (g t₀).1 ^ 2 + ((g t₀).2 + 1) ^ 2 = t₀ ^ 2 := by
            dsimp only [g]
            calc (-t₀ * Real.sin ψ) ^ 2 + (-1 + t₀ * Real.cos ψ + 1) ^ 2
                = t₀ ^ 2 * ((Real.cos ψ) ^ 2 + (Real.sin ψ) ^ 2) := by ring
              _ = t₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have h_ne : ((g t₀).2 + 1, -(g t₀).1) ≠ (0, 0) := by
            intro h0
            have h1 : (g t₀).2 + 1 = 0 := congrArg Prod.fst h0
            have h2 : -(g t₀).1 = 0 := congrArg Prod.snd h0
            have ht0 : t₀ ^ 2 = 0 := by rw [← h_rad_t0, ← neg_sq, h2, h1]; ring
            exact ht₀_pos.ne' (sq_eq_zero_iff.mp ht0)
          have hp_t0 := polarAngle_props ((g t₀).2 + 1, -(g t₀).1) h_ne
          have hrad_eq : polarRadius ((g t₀).2 + 1, -(g t₀).1) = t₀ := by
            unfold polarRadius
            rw [show ((g t₀).2 + 1) ^ 2 + (-(g t₀).1) ^ 2 = t₀ ^ 2 by rw [← h_rad_t0]; ring, Real.sqrt_sq ht₀_pos.le]
          have hcos_t0 : Real.cos (polarAngle ((g t₀).2 + 1, -(g t₀).1)) = Real.cos ψ := by
            rw [hp_t0.2.1, hrad_eq]; dsimp only [g]; field_simp [ht₀_pos.ne']; ring
          have hsin_t0 : Real.sin (polarAngle ((g t₀).2 + 1, -(g t₀).1)) = Real.sin ψ := by
            rw [hp_t0.2.2, hrad_eq]; dsimp only [g]; field_simp [ht₀_pos.ne']
          rw [h_rad_t0, (hTrig_congr _ _ hcos_t0 hsin_t0).2.2] at hbu
          exact ht₀_lt_Rb.ne ((sq_eq_sq₀ ht₀_pos.le hRb_pos.le).mp hbu.2)
    ext p
    rw [hImg_iff]
    unfold rbgDogBoneSet
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hNp
      by_cases hp2_bot : p.2 ≤ -3 / 4
      · exact Or.inl (Or.inr ⟨hp2_bot, fwd_bot_bulb p hNp hp2_bot⟩)
      · by_cases hp2_top : 3 / 4 ≤ p.2
        · refine Or.inr ((hPiece3_iff_Piece2 p).mpr ⟨by linarith, ?_⟩)
          exact fwd_bot_bulb (-p.1, -p.2) (by rw [hN_neg]; exact hNp) (by linarith)
        · have hp2_lt : |p.2| < 3 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hp1_lt : |p.1| < 19 / 20 := by
            by_contra hge
            have h_out := (hDisk_outer (Φ_inv p) hNp).1 (by rw [hR_inv]; exact not_lt.mp hge)
            rw [hR_inv] at h_out; linarith
          refine Or.inl (Or.inl ⟨hp2_lt.le, by linarith, fwd_right_waist p hNp hp2_lt, ?_⟩)
          rw [hRL_iff_RR_refl]
          exact fwd_right_waist (-p.1, p.2) (by rw [hN_refl_x]; exact hNp) hp2_lt
    · rintro ((⟨hp2_le, hp1_le, hRR, hRL⟩ | ⟨hp2_bot, hBulb_bot⟩) | hTop)
      · by_cases hp1_nn : 0 ≤ p.1
        · exact rev_piece1_nonneg p hp2_le hp1_nn (abs_le.mp hp1_le).2 hRR
        · rw [← hN_refl_x p]
          exact rev_piece1_nonneg (-p.1, p.2) hp2_le (by linarith)
            (by linarith [(abs_le.mp hp1_le).1]) ((hRL_iff_RR_refl p).mp hRL)
      · exact rev_piece2 p hp2_bot hBulb_bot
      · obtain ⟨hm_le, hm_bulb⟩ := (hPiece3_iff_Piece2 p).mp hTop
        rw [← hN_neg p]
        exact rev_piece2 (-p.1, -p.2) hm_le hm_bulb

  exact ⟨mdbPhiDB, mdbRR0, mdbRL0, mdbRBulb0, hPhiDB_diffeo, hBoundedProfiles, hSetEq⟩

