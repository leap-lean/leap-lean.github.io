import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_effective_waist_profiles_smooth : ∀ (U_DB Ω_DB : Set (ℝ × ℝ))
      (R_R R_L R_bulb : ℝ → ℝ) (γ_bdry : ℝ × ℝ → ℝ × ℝ),
      IsPlanarDogBoneSpec U_DB Ω_DB R_R R_L R_bulb γ_bdry →
      ∃ R_R_eff R_L_eff : ℝ → ℝ,
        IsBoundedDogBoneProfiles R_R_eff R_L_eff R_bulb ∧
        Ω_DB = rbgDogBoneSet R_R_eff R_L_eff R_bulb :=
by
  have polar_up_reconstruct {z : ℝ × ℝ} (hz : 0 < z.2) :
      let r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      let φ := Real.pi / 2 - Real.arctan (z.1 / z.2)
      0 < r ∧ r * Real.cos φ = z.1 ∧ r * Real.sin φ = z.2 := by
    intro r φ
    have hsum_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg z.1]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hden : Real.sqrt (1 + (z.1 / z.2) ^ 2) = r / z.2 := by
      have h1 : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 := by
        field_simp [ne_of_gt hz]
        ring
      rw [h1, Real.sqrt_div (le_of_lt hsum_pos), Real.sqrt_sq (le_of_lt hz)]
    refine ⟨hr_pos, ?_, ?_⟩
    · change r * Real.cos (Real.pi / 2 - Real.arctan (z.1 / z.2)) = z.1
      rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hden]
      field_simp [ne_of_gt hz, ne_of_gt hr_pos]
    · change r * Real.sin (Real.pi / 2 - Real.arctan (z.1 / z.2)) = z.2
      rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hden]
      field_simp [ne_of_gt hz, ne_of_gt hr_pos]

  have polar_lo_reconstruct {z : ℝ × ℝ} (hz : z.2 < 0) :
      let r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      let φ := 3 * Real.pi / 2 - Real.arctan (z.1 / z.2)
      0 < r ∧ r * Real.cos φ = z.1 ∧ r * Real.sin φ = z.2 := by
    intro r φ
    have hsum_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg z.1]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hnz2 : 0 < -z.2 := by linarith
    have hden : Real.sqrt (1 + (z.1 / z.2) ^ 2) = r / (-z.2) := by
      have h1 : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + (-z.2) ^ 2) / (-z.2) ^ 2 := by
        field_simp [ne_of_lt hz]
        ring
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hnz2)]
      congr 2
      ring
    have hφ_eq : φ = (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + 2 * Real.pi := by
      dsimp [φ]; ring
    have hcos : Real.cos φ = -Real.sin (Real.arctan (z.1 / z.2)) := by
      rw [hφ_eq, Real.cos_add_two_pi]
      have h2 : -(Real.pi / 2) - Real.arctan (z.1 / z.2) =
          -(Real.arctan (z.1 / z.2) + Real.pi / 2) := by ring
      rw [h2, Real.cos_neg, Real.cos_add_pi_div_two]
    have hsin : Real.sin φ = -Real.cos (Real.arctan (z.1 / z.2)) := by
      rw [hφ_eq, Real.sin_add_two_pi]
      have h2 : -(Real.pi / 2) - Real.arctan (z.1 / z.2) =
          -(Real.arctan (z.1 / z.2) + Real.pi / 2) := by ring
      rw [h2, Real.sin_neg, Real.sin_add_pi_div_two]
    refine ⟨hr_pos, ?_, ?_⟩
    · rw [hcos, Real.sin_arctan, hden]
      field_simp [ne_of_lt hz, ne_of_gt hnz2, ne_of_gt hr_pos]
    · rw [hsin, Real.cos_arctan, hden]
      field_simp [ne_of_gt hnz2, ne_of_gt hr_pos]

  have polar_right_reconstruct {z : ℝ × ℝ} (hz : 0 < z.1) :
      let r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      let φ := Real.arctan (z.2 / z.1)
      0 < r ∧ r * Real.cos φ = z.1 ∧ r * Real.sin φ = z.2 := by
    intro r φ
    have hsum_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg z.2]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hden : Real.sqrt (1 + (z.2 / z.1) ^ 2) = r / z.1 := by
      have h1 : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.1 ^ 2 := by
        field_simp [ne_of_gt hz]
      rw [h1, Real.sqrt_div (le_of_lt hsum_pos), Real.sqrt_sq (le_of_lt hz)]
    refine ⟨hr_pos, ?_, ?_⟩
    · change r * Real.cos (Real.arctan (z.2 / z.1)) = z.1
      rw [Real.cos_arctan, hden]
      field_simp [ne_of_gt hz, ne_of_gt hr_pos]
    · change r * Real.sin (Real.arctan (z.2 / z.1)) = z.2
      rw [Real.sin_arctan, hden]
      field_simp [ne_of_gt hz, ne_of_gt hr_pos]

  have polar_left_reconstruct {z : ℝ × ℝ} (hz : z.1 < 0) :
      let r := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      let φ := Real.pi + Real.arctan (z.2 / z.1)
      0 < r ∧ r * Real.cos φ = z.1 ∧ r * Real.sin φ = z.2 := by
    intro r φ
    have hsum_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg z.2]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hnz1 : 0 < -z.1 := by linarith
    have hden : Real.sqrt (1 + (z.2 / z.1) ^ 2) = r / (-z.1) := by
      have h1 : 1 + (z.2 / z.1) ^ 2 = ((-z.1) ^ 2 + z.2 ^ 2) / (-z.1) ^ 2 := by
        field_simp [ne_of_lt hz]
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hnz1)]
      congr 2
      ring
    have hφ_eq : Real.pi + Real.arctan (z.2 / z.1) = Real.arctan (z.2 / z.1) + Real.pi := by ring
    refine ⟨hr_pos, ?_, ?_⟩
    · change r * Real.cos (Real.pi + Real.arctan (z.2 / z.1)) = z.1
      rw [hφ_eq, Real.cos_add_pi, Real.cos_arctan, hden]
      field_simp [ne_of_gt hnz1, ne_of_gt hr_pos]
    · change r * Real.sin (Real.pi + Real.arctan (z.2 / z.1)) = z.2
      rw [hφ_eq, Real.sin_add_pi, Real.sin_arctan, hden]
      field_simp [ne_of_lt hz, ne_of_gt hnz1, ne_of_gt hr_pos]

  have polar_reconstruct {z : ℝ × ℝ} (hz : z ≠ (0, 0)) :
      0 < polarRadius z ∧
      polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 ∧
      polarRadius z * Real.cos (polarAngle z) = z.1 ∧
      polarRadius z * Real.sin (polarAngle z) = z.2 := by
    have hsum_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact hz (Prod.ext h1 h2)
    refine ⟨Real.sqrt_pos.mpr hsum_pos, Real.sq_sqrt (le_of_lt hsum_pos), ?_⟩
    unfold polarAngle polarRadius
    split_ifs with h1 h2 h3
    · exact (polar_right_reconstruct h1).2
    · exact (polar_up_reconstruct h2).2
    · exact (polar_left_reconstruct h3).2
    · have hz1 : z.1 = 0 := by linarith
      have hz2 : z.2 < 0 := by
        rcases lt_trichotomy z.2 0 with hlt | heq | hgt
        · exact hlt
        · exfalso; exact hz (Prod.ext hz1 heq)
        · exfalso; exact h2 hgt
      have hnz2 : 0 < -z.2 := by linarith
      have hr : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = -z.2 := by
        rw [hz1]
        have hsq : (0 : ℝ) ^ 2 + z.2 ^ 2 = (-z.2) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (le_of_lt hnz2)]
      rw [hr, hz1, zero_div, Real.arctan_zero, sub_zero, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      exact ⟨by ring, by ring⟩

  have periodic_int_mul {α : Type} {R : ℝ → α} (hper : ∀ φ, R (φ + 2 * Real.pi) = R φ)
      (k : ℤ) (φ : ℝ) : R (φ + (k : ℝ) * (2 * Real.pi)) = R φ := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
        push_cast at ih ⊢
        have h1 : φ + ((n : ℝ) + 1) * (2 * Real.pi) = (φ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
        rw [h1, hper, ih]
    | pred n ih =>
        push_cast at ih ⊢
        have h2 : φ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = φ + (-(n : ℝ)) * (2 * Real.pi) := by ring
        rw [← hper (φ + (-(n : ℝ) - 1) * (2 * Real.pi)), h2, ih]

  have periodic_eq_of_cos_sin_eq {α : Type} {R : ℝ → α} (hper : ∀ φ, R (φ + 2 * Real.pi) = R φ)
      {φ₁ φ₂ : ℝ} (hcos : Real.cos φ₁ = Real.cos φ₂) (hsin : Real.sin φ₁ = Real.sin φ₂) :
      R φ₁ = R φ₂ := by
    have hexp : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk' : ((φ₁ : ℂ) - ((φ₂ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ)))) * Complex.I = 0 := by
      linear_combination hk
    have hk'' := (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
    have hreal : φ₁ = φ₂ + (k : ℝ) * (2 * Real.pi) := by
      have hc : ((φ₁ - (φ₂ + (k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) = 0 := by
        push_cast
        exact hk''
      linarith [Complex.ofReal_eq_zero.mp hc]
    rw [hreal, periodic_int_mul hper]

  have periodic_polarAngle_of_pos {α : Type} {R : ℝ → α} (hper : ∀ φ, R (φ + 2 * Real.pi) = R φ)
      {r φ : ℝ} (hr : 0 < r) :
      R (polarAngle (r * Real.cos φ, r * Real.sin φ)) = R φ := by
    set z : ℝ × ℝ := (r * Real.cos φ, r * Real.sin φ)
    have hsq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
      dsimp [z]
      calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
        _ = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hz_ne : z ≠ (0, 0) := by
      intro h0
      have : z.1 ^ 2 + z.2 ^ 2 = 0 := by rw [h0]; norm_num
      nlinarith [hsq]
    obtain ⟨_, _, hrc, hrs⟩ := polar_reconstruct hz_ne
    have hrad : polarRadius z = r := by
      unfold polarRadius
      rw [hsq, Real.sqrt_sq (le_of_lt hr)]
    rw [hrad] at hrc hrs
    apply periodic_eq_of_cos_sin_eq hper
    · exact mul_left_cancel₀ (ne_of_gt hr) (hrc.trans rfl)
    · exact mul_left_cancel₀ (ne_of_gt hr) (hrs.trans rfl)

  have periodic_polarAngle_neg {α : Type} {R : ℝ → α} (hper : ∀ φ, R (φ + 2 * Real.pi) = R φ)
      {z : ℝ × ℝ} (hz : z ≠ (0, 0)) :
      R (polarAngle (-z)) = R (polarAngle z + Real.pi) := by
    obtain ⟨hr, _, hrc, hrs⟩ := polar_reconstruct hz
    have hneg : (-z : ℝ × ℝ) =
        (polarRadius z * Real.cos (polarAngle z + Real.pi),
         polarRadius z * Real.sin (polarAngle z + Real.pi)) := by
      ext
      · simp [Real.cos_add_pi, ← hrc]
      · simp [Real.sin_add_pi, ← hrs]
    rw [hneg, periodic_polarAngle_of_pos hper hr]

  have continuousOn_periodic_polarAngle {R : ℝ → ℝ} (hcont : Continuous R)
      (hper : ∀ φ, R (φ + 2 * Real.pi) = R φ) :
      ContinuousOn (fun z : ℝ × ℝ => R (polarAngle z)) {(0, 0)}ᶜ := by
    intro z₀ hz₀
    apply ContinuousAt.continuousWithinAt
    have hz_ne : z₀ ≠ (0, 0) := hz₀
    have h_or : z₀.1 ≠ 0 ∨ z₀.2 ≠ 0 := by
      by_contra hnot
      have h1 : z₀.1 = 0 := not_ne_iff.mp (fun h => hnot (Or.inl h))
      have h2 : z₀.2 = 0 := not_ne_iff.mp (fun h => hnot (Or.inr h))
      exact hz_ne (Prod.ext h1 h2)
    rcases h_or with h1 | h2
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hcont_loc : ContinuousAt (fun z : ℝ × ℝ => R (Real.pi + Real.arctan (z.2 / z.1))) z₀ :=
          hcont.continuousAt.comp (continuousAt_const.add
            (Real.continuous_arctan.continuousAt.comp
              (continuousAt_snd.div continuousAt_fst (ne_of_lt hlt))))
        apply hcont_loc.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with z hz
        obtain ⟨hr, hrc, hrs⟩ := polar_left_reconstruct hz
        conv_lhs => rw [show z = (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.cos (Real.pi + Real.arctan (z.2 / z.1)),
          Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.sin (Real.pi + Real.arctan (z.2 / z.1))) from
          Prod.ext hrc.symm hrs.symm]
        exact periodic_polarAngle_of_pos hper hr
      · have hcont_loc : ContinuousAt (fun z : ℝ × ℝ => R (Real.arctan (z.2 / z.1))) z₀ :=
          hcont.continuousAt.comp (Real.continuous_arctan.continuousAt.comp
            (continuousAt_snd.div continuousAt_fst (ne_of_gt hgt)))
        apply hcont_loc.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hgt] with z hz
        obtain ⟨hr, hrc, hrs⟩ := polar_right_reconstruct hz
        conv_lhs => rw [show z = (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.cos (Real.arctan (z.2 / z.1)),
          Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.sin (Real.arctan (z.2 / z.1))) from
          Prod.ext hrc.symm hrs.symm]
        exact periodic_polarAngle_of_pos hper hr
    · rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have hcont_loc : ContinuousAt (fun z : ℝ × ℝ => R (3 * Real.pi / 2 - Real.arctan (z.1 / z.2))) z₀ :=
          hcont.continuousAt.comp (continuousAt_const.sub
            (Real.continuous_arctan.continuousAt.comp
              (continuousAt_fst.div continuousAt_snd (ne_of_lt hlt))))
        apply hcont_loc.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with z hz
        obtain ⟨hr, hrc, hrs⟩ := polar_lo_reconstruct hz
        conv_lhs => rw [show z = (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.cos (3 * Real.pi / 2 - Real.arctan (z.1 / z.2)),
          Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.sin (3 * Real.pi / 2 - Real.arctan (z.1 / z.2))) from
          Prod.ext hrc.symm hrs.symm]
        exact periodic_polarAngle_of_pos hper hr
      · have hcont_loc : ContinuousAt (fun z : ℝ × ℝ => R (Real.pi / 2 - Real.arctan (z.1 / z.2))) z₀ :=
          hcont.continuousAt.comp (continuousAt_const.sub
            (Real.continuous_arctan.continuousAt.comp
              (continuousAt_fst.div continuousAt_snd (ne_of_gt hgt))))
        apply hcont_loc.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hgt] with z hz
        obtain ⟨hr, hrc, hrs⟩ := polar_up_reconstruct hz
        conv_lhs => rw [show z = (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.cos (Real.pi / 2 - Real.arctan (z.1 / z.2)),
          Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.sin (Real.pi / 2 - Real.arctan (z.1 / z.2))) from
          Prod.ext hrc.symm hrs.symm]
        exact periodic_polarAngle_of_pos hper hr

  have basepoint_lip_of_hasDerivAt {f : ℝ → ℝ} {φ₀ f' : ℝ} (h : HasDerivAt f f' φ₀) :
      ∃ r > 0, ∀ φ : ℝ, |φ - φ₀| < r → |f φ - f φ₀| ≤ (|f'| + 1) * |φ - φ₀| := by
    have htend := hasDerivAt_iff_tendsto_slope_zero.mp h
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨r, hr_pos, hr⟩ := htend 1 zero_lt_one
    refine ⟨r, hr_pos, fun φ hφ => ?_⟩
    by_cases heq : φ = φ₀
    · simp [heq]
    · have ht_ne : φ - φ₀ ≠ 0 := sub_ne_zero.mpr heq
      have ht_dist : dist (φ - φ₀) 0 < r := by simpa [Real.dist_eq] using hφ
      have h1 := hr ht_ne ht_dist
      rw [Real.dist_eq] at h1
      have h2 : |(φ - φ₀)⁻¹ * (f φ - f φ₀) - f'| < 1 := by
        simpa [smul_eq_mul, add_sub_cancel] using h1
      have h3 : |(φ - φ₀)⁻¹ * (f φ - f φ₀)| < |f'| + 1 := by
        linarith [abs_sub_abs_le_abs_sub ((φ - φ₀)⁻¹ * (f φ - f φ₀)) f']
      rw [abs_mul, abs_inv] at h3
      have habs_pos : 0 < |φ - φ₀| := abs_pos.mpr ht_ne
      have h4 : |f φ - f φ₀| < (|f'| + 1) * |φ - φ₀| := by
        calc |f φ - f φ₀|
          _ = (|φ - φ₀|⁻¹ * |f φ - f φ₀|) * |φ - φ₀| := by
              field_simp [ne_of_gt habs_pos]
          _ < (|f'| + 1) * |φ - φ₀| := mul_lt_mul_of_pos_right h3 habs_pos
      exact le_of_lt h4

  have abs_min_sub_min_le (a b c d : ℝ) :
      |min a b - min c d| ≤ max |a - c| |b - d| := by
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · simp only [min_eq_left hab, min_eq_left hcd, le_max_left]
    · simp only [min_eq_left hab, min_eq_right hcd]
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (a - c), le_max_left |a - c| |b - d|]
      · linarith [le_abs_self (b - d), le_max_right |a - c| |b - d|]
    · simp only [min_eq_right hab, min_eq_left hcd]
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (b - d), le_max_right |a - c| |b - d|]
      · linarith [le_abs_self (a - c), le_max_left |a - c| |b - d|]
    · simp only [min_eq_right hab, min_eq_right hcd, le_max_right]

  have rbg_min_profile_smooth_by_lipschitz_ift
      (R_eff f g ρ Φ : ℝ → ℝ) (φ₀ θ₀ δ : ℝ)
      (hδ : 0 < δ)
      (hf : ContDiffAt ℝ (⊤ : ℕ∞) f φ₀)
      (hg : ContDiffAt ℝ (⊤ : ℕ∞) g φ₀)
      (hmin : ∀ φ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), R_eff φ = min (f φ) (g φ))
      (hρ : ContDiffAt ℝ (⊤ : ℕ∞) ρ θ₀)
      (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ θ₀)
      (hΦ0 : Φ θ₀ = φ₀)
      (h_nondeg : deriv ρ θ₀ ≠ 0 ∨ deriv Φ θ₀ ≠ 0)
      (h_eq : ∀ θ ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ), ρ θ = R_eff (Φ θ)) :
      ContDiffAt ℝ (⊤ : ℕ∞) R_eff φ₀ := by
    obtain ⟨r_f, hrf_pos, hrf⟩ :=
      basepoint_lip_of_hasDerivAt (hf.differentiableAt (by simp)).hasDerivAt
    obtain ⟨r_g, hrg_pos, hrg⟩ :=
      basepoint_lip_of_hasDerivAt (hg.differentiableAt (by simp)).hasDerivAt
    set L : ℝ := max (|deriv f φ₀| + 1) (|deriv g φ₀| + 1)
    have hL_pos : 0 < L := by
      have : 0 < |deriv f φ₀| + 1 := by positivity
      exact lt_of_lt_of_le this (le_max_left _ _)
    set r_φ : ℝ := min δ (min r_f r_g)
    have hrφ_pos : 0 < r_φ := lt_min hδ (lt_min hrf_pos hrg_pos)
    have hR_φ0 : R_eff φ₀ = min (f φ₀) (g φ₀) := hmin φ₀ ⟨by linarith, by linarith⟩
    have hR_lip : ∀ φ : ℝ, |φ - φ₀| < r_φ → |R_eff φ - R_eff φ₀| ≤ L * |φ - φ₀| := by
      intro φ hφ
      have hφ_δ : |φ - φ₀| < δ := lt_of_lt_of_le hφ (min_le_left _ _)
      have hφ_rf : |φ - φ₀| < r_f :=
        lt_of_lt_of_le hφ ((min_le_right _ _).trans (min_le_left _ _))
      have hφ_rg : |φ - φ₀| < r_g :=
        lt_of_lt_of_le hφ ((min_le_right _ _).trans (min_le_right _ _))
      have hφ_mem : φ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ) :=
        ⟨by linarith [(abs_lt.mp hφ_δ).1], by linarith [(abs_lt.mp hφ_δ).2]⟩
      rw [hmin φ hφ_mem, hR_φ0]
      calc |min (f φ) (g φ) - min (f φ₀) (g φ₀)|
        _ ≤ max |f φ - f φ₀| |g φ - g φ₀| := abs_min_sub_min_le _ _ _ _
        _ ≤ L * |φ - φ₀| := by
            apply max_le
            · exact (hrf φ hφ_rf).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
            · exact (hrg φ hφ_rg).trans
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    have hΦ_deriv_ne : deriv Φ θ₀ ≠ 0 := by
      intro hΦ_zero
      have hΦ_cont : ContinuousAt Φ θ₀ := (hΦ.differentiableAt (by simp)).continuousAt
      rw [Metric.continuousAt_iff] at hΦ_cont
      obtain ⟨r_1, hr1_pos, hr1⟩ := hΦ_cont r_φ hrφ_pos
      set r_θ : ℝ := min δ r_1
      have hrθ_pos : 0 < r_θ := lt_min hδ hr1_pos
      have hrθ_neg : -r_θ < 0 := by linarith
      have hρ0 : ρ θ₀ = R_eff φ₀ := by
        rw [h_eq θ₀ ⟨by linarith, by linarith⟩, hΦ0]
      have hΦ_hd0 : HasDerivAt Φ 0 θ₀ := by
        simpa [hΦ_zero] using (hΦ.differentiableAt (by simp)).hasDerivAt
      have hΦ_slope0 := hasDerivAt_iff_tendsto_slope_zero.mp hΦ_hd0
      have h_upper_tend : Filter.Tendsto
          (fun t : ℝ => L * ‖t⁻¹ • (Φ (θ₀ + t) - Φ θ₀)‖) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using (hΦ_slope0.norm.const_mul L)
      have h_ev_nhds : ∀ᶠ t : ℝ in nhds 0,
          ‖t⁻¹ • (ρ (θ₀ + t) - ρ θ₀)‖ ≤ L * ‖t⁻¹ • (Φ (θ₀ + t) - Φ θ₀)‖ := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hrθ_neg, hrθ_pos⟩] with t ht
        have ht_abs : |t| < r_θ := abs_lt.mpr ht
        have ht_δ : |t| < δ := lt_of_lt_of_le ht_abs (min_le_left _ _)
        have ht_r1 : dist (θ₀ + t) θ₀ < r_1 := by
          simpa [Real.dist_eq] using lt_of_lt_of_le ht_abs (min_le_right _ _)
        have hΦt_dist : |Φ (θ₀ + t) - φ₀| < r_φ := by
          simpa [Real.dist_eq, hΦ0] using hr1 ht_r1
        have hθt_mem : θ₀ + t ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ) :=
          ⟨by linarith [(abs_lt.mp ht_δ).1], by linarith [(abs_lt.mp ht_δ).2]⟩
        have hlip_t : |ρ (θ₀ + t) - ρ θ₀| ≤ L * |Φ (θ₀ + t) - Φ θ₀| := by
          rw [h_eq (θ₀ + t) hθt_mem, hρ0, hΦ0]
          exact hR_lip (Φ (θ₀ + t)) hΦt_dist
        simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
        calc |t|⁻¹ * |ρ (θ₀ + t) - ρ θ₀|
          _ ≤ |t|⁻¹ * (L * |Φ (θ₀ + t) - Φ θ₀|) :=
              mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.mpr (abs_nonneg t))
          _ = L * (|t|⁻¹ * |Φ (θ₀ + t) - Φ θ₀|) := by ring
      have h_ev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
          ‖t⁻¹ • (ρ (θ₀ + t) - ρ θ₀)‖ ≤ L * ‖t⁻¹ • (Φ (θ₀ + t) - Φ θ₀)‖ :=
        h_ev_nhds.filter_mono nhdsWithin_le_nhds
      have hρ_slope0 := squeeze_zero_norm' h_ev h_upper_tend
      have hρ_deriv0 : deriv ρ θ₀ = 0 :=
        (hasDerivAt_iff_tendsto_slope_zero.mpr hρ_slope0).deriv
      rcases h_nondeg with hρ_ne | hΦ_ne
      · exact hρ_ne hρ_deriv0
      · exact hΦ_ne hΦ_zero
    let u_Φ : ℝˣ := Units.mk0 (deriv Φ θ₀) hΦ_deriv_ne
    let L_eq : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ u_Φ
    have hL_eq : (L_eq : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (deriv Φ θ₀) := by
      ext
      simp [L_eq, u_Φ, mul_comm]
    have hhd_Φ : HasDerivAt Φ (deriv Φ θ₀) θ₀ := (hΦ.differentiableAt (by simp)).hasDerivAt
    have hfd_Φ : HasFDerivAt Φ (L_eq : ℝ →L[ℝ] ℝ) θ₀ := by
      rw [hL_eq]
      exact hhd_Φ.hasFDerivAt
    have hsf_Φ : HasStrictFDerivAt Φ (L_eq : ℝ →L[ℝ] ℝ) θ₀ :=
      hΦ.hasStrictFDerivAt' hfd_Φ (by simp)
    let e := hsf_Φ.toOpenPartialHomeomorph Φ
    have he_coe : (e : ℝ → ℝ) = Φ := rfl
    have hθ₀_src : θ₀ ∈ e.source := hsf_Φ.mem_toOpenPartialHomeomorph_source
    have hφ₀_tgt : φ₀ ∈ e.target := by
      rw [← hΦ0, ← he_coe]
      exact e.map_source hθ₀_src
    have he_symm_φ₀ : e.symm φ₀ = θ₀ := by
      rw [← hΦ0, ← he_coe]
      exact e.left_inv hθ₀_src
    have he_symm_cd : ContDiffAt ℝ (⊤ : ℕ∞) e.symm φ₀ := by
      apply e.contDiffAt_symm_deriv hΦ_deriv_ne hφ₀_tgt
      · rw [he_symm_φ₀, he_coe]
        exact hhd_Φ
      · rw [he_symm_φ₀, he_coe]
        exact hΦ
    have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (ρ ∘ e.symm) φ₀ := by
      apply ContDiffAt.comp φ₀ _ he_symm_cd
      rw [he_symm_φ₀]
      exact hρ
    apply hcomp_cd.congr_of_eventuallyEq
    have h_tgt_nhds : e.target ∈ nhds φ₀ := e.open_target.mem_nhds hφ₀_tgt
    have h_ioo_nhds : e.symm ⁻¹' Set.Ioo (θ₀ - δ) (θ₀ + δ) ∈ nhds φ₀ := by
      apply he_symm_cd.continuousAt.preimage_mem_nhds
      rw [he_symm_φ₀]
      exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [h_tgt_nhds, h_ioo_nhds] with φ hφ_t hφ_ioo
    simp only [Function.comp_apply]
    rw [h_eq (e.symm φ) hφ_ioo, ← he_coe, e.right_inv hφ_t]

  have det2Linear_bijective (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hdet : 0 < det2Linear L) :
      Function.Bijective L := by
    have hne : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 ≠ 0 :=
      ne_of_gt hdet
    have hL_eq : ∀ v : ℝ × ℝ, L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    let a := (L (1, 0)).1
    let c := (L (1, 0)).2
    let b := (L (0, 1)).1
    let d := (L (0, 1)).2
    let Δ := a * d - c * b
    have hΔ : Δ ≠ 0 := hne
    let M : ℝ × ℝ → ℝ × ℝ := fun w => ((d * w.1 - b * w.2) / Δ, (-c * w.1 + a * w.2) / Δ)
    have hLeft : Function.LeftInverse M L := by
      intro v
      rw [hL_eq v]
      ext
      · simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
      · simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
    have hRight : Function.RightInverse M L := by
      intro w
      rw [hL_eq (M w)]
      ext
      · simp only [M, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hcomb :
            (d * w.1 - b * w.2) / Δ * (L (1, 0)).1 + (-c * w.1 + a * w.2) / Δ * (L (0, 1)).1 =
              ((d * w.1 - b * w.2) * a + (-c * w.1 + a * w.2) * b) / Δ := by
          dsimp only [a, b]
          ring
        rw [hcomb, div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
      · simp only [M, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hcomb :
            (d * w.1 - b * w.2) / Δ * (L (1, 0)).2 + (-c * w.1 + a * w.2) / Δ * (L (0, 1)).2 =
              ((d * w.1 - b * w.2) * c + (-c * w.1 + a * w.2) * d) / Δ := by
          dsimp only [c, d]
          ring
        rw [hcomb, div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
    exact ⟨hLeft.injective, hRight.surjective⟩

  have rbg_periodic_collar_surjective_on_preconnected_frontier
      (Ω : Set (ℝ × ℝ)) (γ_bdry : ℝ × ℝ → ℝ × ℝ)
      (hPre : IsPreconnected (frontier Ω))
      (hγ_sm : ContDiff ℝ (⊤ : ℕ∞) γ_bdry)
      (hγ_per0 : ∀ θ : ℝ, γ_bdry (θ + 2 * Real.pi, 0) = γ_bdry (θ, 0))
      (hγ_col : ∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
        0 < det2Linear (fderiv ℝ γ_bdry (θ, t)) ∧ (t = 0 ↔ γ_bdry (θ, t) ∈ frontier Ω)) :
      ∀ p ∈ frontier Ω, ∃ θ : ℝ, γ_bdry (θ, 0) = p ∧ deriv (fun s => γ_bdry (s, 0)) θ ≠ (0, 0) := by
    let g : ℝ → ℝ × ℝ := fun s => γ_bdry (s, 0)
    have ht0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := by norm_num
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g :=
      hγ_sm.comp (contDiff_id.prodMk contDiff_const)
    have hg_fr : ∀ θ : ℝ, g θ ∈ frontier Ω :=
      fun θ => (hγ_col θ 0 ht0_mem).2.mp rfl
    have hg_deriv_ne : ∀ θ : ℝ, deriv g θ ≠ (0, 0) := by
      intro θ h0
      have hfd_γ : HasFDerivAt γ_bdry (fderiv ℝ γ_bdry (θ, 0)) (θ, 0) :=
        (hγ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hd_in : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) θ :=
        (hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ))
      have hd_g : HasDerivAt g (fderiv ℝ γ_bdry (θ, 0) (1, 0)) θ :=
        hfd_γ.comp_hasDerivAt θ hd_in
      have hL10 : fderiv ℝ γ_bdry (θ, 0) (1, 0) = (0, 0) := hd_g.deriv.symm.trans h0
      have hdet0 : det2Linear (fderiv ℝ γ_bdry (θ, 0)) = 0 := by
        unfold det2Linear
        rw [hL10]
        norm_num
      linarith [(hγ_col θ 0 ht0_mem).1]
    set C_γ : Set (ℝ × ℝ) := Set.range g
    have hC_eq_img : C_γ = g '' Set.Icc 0 (2 * Real.pi) := by
      ext q
      constructor
      · rintro ⟨θ, rfl⟩
        have h2pi : 0 < 2 * Real.pi := by positivity
        let k : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have h_le : (k : ℝ) * (2 * Real.pi) ≤ θ :=
          (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
        have h_lt : θ < ((k : ℝ) + 1) * (2 * Real.pi) :=
          (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        refine ⟨θ₀, ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩, ?_⟩
        have hθ : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
        rw [hθ]
        exact (periodic_int_mul hγ_per0 k θ₀).symm
      · rintro ⟨θ, _, rfl⟩
        exact ⟨θ, rfl⟩
    have hC_closed : IsClosed C_γ := by
      rw [hC_eq_img]
      exact (isCompact_Icc.image hg_sm.continuous).isClosed
    set S_col : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-1 / 64 : ℝ) (1 / 8)
    have hS_open : IsOpen S_col := isOpen_univ.prod isOpen_Ioo
    have h_loc_open : ∀ θ : ℝ, ∃ V : Set (ℝ × ℝ),
        IsOpen V ∧ g θ ∈ V ∧ ∀ q ∈ V, q ∈ frontier Ω → q ∈ C_γ := by
      intro θ
      set L := fderiv ℝ γ_bdry (θ, 0)
      have hbij : Function.Bijective L := det2Linear_bijective L (hγ_col θ 0 ht0_mem).1
      let L_eq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        ContinuousLinearEquiv.ofBijective L
          (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
      have hL_coe : (L_eq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L :=
        ContinuousLinearEquiv.coe_ofBijective L _ _
      have hfd : HasFDerivAt γ_bdry (L_eq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (θ, 0) := by
        rw [hL_coe]
        exact (hγ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hsf : HasStrictFDerivAt γ_bdry (L_eq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (θ, 0) :=
        hγ_sm.contDiffAt.hasStrictFDerivAt' hfd (by simp)
      let e := hsf.toOpenPartialHomeomorph γ_bdry
      have hsrc : (θ, (0 : ℝ)) ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source
      let V : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' S_col
      have hV_open : IsOpen V :=
        e.continuousOn_invFun.isOpen_inter_preimage e.open_target hS_open
      refine ⟨V, hV_open, ?_, ?_⟩
      · refine ⟨e.map_source hsrc, ?_⟩
        change e.symm (e (θ, 0)) ∈ S_col
        rw [e.left_inv hsrc]
        exact ⟨trivial, ht0_mem⟩
      · intro q hqV hqFr
        let u := e.symm q
        have hu_eq : γ_bdry (u.1, u.2) = q := by
          change e u = q
          exact e.right_inv hqV.1
        have hu_t : u.2 ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := hqV.2.2
        have hu2_zero : u.2 = 0 := by
          apply (hγ_col u.1 u.2 hu_t).2.mpr
          rwa [hu_eq]
        exact ⟨u.1, by dsimp [g]; rw [← hu2_zero, hu_eq]⟩
    choose V_fn hV_open hg_in_V hV_sub_C using h_loc_open
    set U_γ : Set (ℝ × ℝ) := ⋃ θ : ℝ, V_fn θ
    have hU_open : IsOpen U_γ := isOpen_iUnion hV_open
    have hC_sub_U : C_γ ⊆ U_γ := by
      rintro _ ⟨θ, rfl⟩
      exact Set.mem_iUnion.mpr ⟨θ, hg_in_V θ⟩
    have h_cov : frontier Ω ⊆ U_γ ∪ C_γᶜ := by
      intro q _
      by_cases hq : q ∈ C_γ
      · exact Or.inl (hC_sub_U hq)
      · exact Or.inr hq
    have h_disj : frontier Ω ∩ (U_γ ∩ C_γᶜ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro q ⟨hqFr, hqU, hqNotC⟩
      obtain ⟨θ, hqV⟩ := Set.mem_iUnion.mp hqU
      exact hqNotC (hV_sub_C θ q hqV hqFr)
    have h_or := isPreconnected_iff_subset_of_disjoint.mp hPre U_γ C_γᶜ hU_open hC_closed.isOpen_compl
      h_cov h_disj
    have hFr_sub_U : frontier Ω ⊆ U_γ := by
      rcases h_or with h1 | h2
      · exact h1
      · exfalso
        exact h2 (hg_fr 0) ⟨0, rfl⟩
    intro p hp
    obtain ⟨θ, hpV⟩ := Set.mem_iUnion.mp (hFr_sub_U hp)
    obtain ⟨θ', hθ'⟩ := hV_sub_C θ p hpV hp
    exact ⟨θ', hθ', hg_deriv_ne θ'⟩
  have symmStep_props :
      Continuous symmStep ∧
      (∀ x, 0 ≤ symmStep x ∧ symmStep x ≤ 1) ∧
      (∀ x ≤ 0, symmStep x = 0) ∧
      (∀ x, 1 ≤ x → symmStep x = 1) ∧
      (∀ x, symmStep x + symmStep (1 - x) = 1) := by
    have hst_cont : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold symmStep
      exact ((hst_cont.add continuous_const).sub
        (hst_cont.comp (continuous_const.sub continuous_id))).div_const 2
    · intro x
      unfold symmStep
      have h0 := Real.smoothTransition.nonneg x
      have h1 := Real.smoothTransition.le_one x
      have h2 := Real.smoothTransition.nonneg (1 - x)
      have h3 := Real.smoothTransition.le_one (1 - x)
      exact ⟨by linarith, by linarith⟩
    · intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - x)]
      norm_num
    · intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith : 1 - x ≤ 0)]
      norm_num
    · intro x
      unfold symmStep
      rw [show 1 - (1 - x) = x by ring]
      ring

  have rbgTrap_props :
      (∀ x ≤ 0, rbgTrap x = 0) ∧
      (∀ x, 1 ≤ x → rbgTrap x = 1) ∧
      (∀ x, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1) := by
    obtain ⟨hss_cont, hss_bnd, hss_zero, hss_one, hss_symm⟩ := symmStep_props
    set h_int : ℝ → ℝ := fun t => symmStep (8 * t) * symmStep (8 * (1 - t))
    have hh_cont : Continuous h_int :=
      (hss_cont.comp (continuous_const.mul continuous_id)).mul
        (hss_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have hh_intble : ∀ a b : ℝ, IntervalIntegrable h_int MeasureTheory.volume a b :=
      fun a b => hh_cont.intervalIntegrable a b
    have hh_nonneg : ∀ t : ℝ, 0 ≤ h_int t :=
      fun t => mul_nonneg (hss_bnd (8 * t)).1 (hss_bnd (8 * (1 - t))).1
    have h_zero_le : ∀ x ≤ 0, rbgTrap x = 0 := by
      intro x hx
      unfold rbgTrap
      change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, h_int t = 0
      have hcongr : ∫ t in (0 : ℝ)..x, h_int t = ∫ t in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hx] at ht
        dsimp [h_int]
        rw [hss_zero (8 * t) (by linarith [ht.2]), zero_mul]
      rw [hcongr, intervalIntegral.integral_zero, mul_zero]
    have h_trap_one : rbgTrap 1 = 1 := by
      have h_adj1 := intervalIntegral.integral_add_adjacent_intervals
        (hh_intble 0 (1 / 8)) (hh_intble (1 / 8) (7 / 8))
      have h_adj2 := intervalIntegral.integral_add_adjacent_intervals
        (hh_intble 0 (7 / 8)) (hh_intble (7 / 8) 1)
      set g8 : ℝ → ℝ := fun u => symmStep (8 * u)
      have hg8_cont : Continuous g8 := hss_cont.comp (continuous_const.mul continuous_id)
      have hI_mid : ∫ t in (1 / 8 : ℝ)..(7 / 8), h_int t = 3 / 4 := by
        have hc : ∫ t in (1 / 8 : ℝ)..(7 / 8), h_int t = ∫ t in (1 / 8 : ℝ)..(7 / 8), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp [h_int]
          rw [hss_one (8 * t) (by linarith [ht.1]), hss_one (8 * (1 - t)) (by linarith [ht.2]), mul_one]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      have hI_left : ∫ t in (0 : ℝ)..(1 / 8), h_int t = ∫ t in (0 : ℝ)..(1 / 8), g8 t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [h_int, g8]
        rw [hss_one (8 * (1 - t)) (by linarith [ht.2]), mul_one]
      have hI_right : ∫ t in (7 / 8 : ℝ)..1, h_int t = ∫ t in (0 : ℝ)..(1 / 8), g8 t := by
        have hc : ∫ t in (7 / 8 : ℝ)..1, h_int t = ∫ t in (7 / 8 : ℝ)..1, g8 (1 - t) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp [h_int, g8]
          rw [hss_one (8 * t) (by linarith [ht.1]), one_mul]
        rw [hc, intervalIntegral.integral_comp_sub_left g8 1]
        norm_num
      have h2J : (∫ t in (0 : ℝ)..(1 / 8), g8 t) + (∫ t in (0 : ℝ)..(1 / 8), g8 t) = 1 / 8 := by
        have hflip : ∫ t in (0 : ℝ)..(1 / 8), g8 (1 / 8 - t) = ∫ t in (0 : ℝ)..(1 / 8), g8 t := by
          rw [intervalIntegral.integral_comp_sub_left g8 (1 / 8)]
          norm_num
        nth_rw 2 [← hflip]
        have hg8_flip_cont : Continuous (fun t => g8 (1 / 8 - t)) :=
          hg8_cont.comp (continuous_const.sub continuous_id)
        rw [← intervalIntegral.integral_add (hg8_cont.intervalIntegrable _ _)
          (hg8_flip_cont.intervalIntegrable _ _)]
        have hc : ∫ t in (0 : ℝ)..(1 / 8), (g8 t + g8 (1 / 8 - t)) =
            ∫ t in (0 : ℝ)..(1 / 8), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t _
          dsimp [g8]
          rw [show 8 * (1 / 8 - t) = 1 - 8 * t by ring]
          exact hss_symm (8 * t)
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      have htot : ∫ t in (0 : ℝ)..1, h_int t = 7 / 8 := by
        linarith
      unfold rbgTrap
      change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..1, h_int t = 1
      rw [htot]
      norm_num
    have h_one_le : ∀ x, 1 ≤ x → rbgTrap x = 1 := by
      intro x hx
      have h_adj := intervalIntegral.integral_add_adjacent_intervals (hh_intble 0 1) (hh_intble 1 x)
      have h_tail : ∫ t in (1 : ℝ)..x, h_int t = 0 := by
        have hc : ∫ t in (1 : ℝ)..x, h_int t = ∫ t in (1 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hx] at ht
          dsimp [h_int]
          rw [hss_zero (8 * (1 - t)) (by linarith [ht.1]), mul_zero]
        rw [hc, intervalIntegral.integral_zero]
      have h_eq : rbgTrap x = rbgTrap 1 := by
        unfold rbgTrap
        change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, h_int t = (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..1, h_int t
        linarith
      rw [h_eq, h_trap_one]
    refine ⟨h_zero_le, h_one_le, fun x => ?_⟩
    rcases le_total x 0 with hx0 | hx0
    · rw [h_zero_le x hx0]; norm_num
    · rcases le_total 1 x with hx1 | hx1
      · rw [h_one_le x hx1]; norm_num
      · have h_nn1 : 0 ≤ ∫ t in (0 : ℝ)..x, h_int t :=
          intervalIntegral.integral_nonneg hx0 (fun t _ => hh_nonneg t)
        have h_nn2 : 0 ≤ ∫ t in x..1, h_int t :=
          intervalIntegral.integral_nonneg hx1 (fun t _ => hh_nonneg t)
        have h_adj := intervalIntegral.integral_add_adjacent_intervals (hh_intble 0 x) (hh_intble x 1)
        have h1 : (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..1, h_int t = 1 := h_trap_one
        unfold rbgTrap
        change 0 ≤ (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, h_int t ∧
          (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, h_int t ≤ 1
        exact ⟨by linarith, by linarith⟩

  have rbgWaistCap_props :
      (∀ φ : ℝ, (Real.sin φ) ^ 2 ≤ 1 / 2 → rbgWaistCap φ = 3 / 4) ∧
      (∀ φ : ℝ, 3 / 4 ≤ (Real.sin φ) ^ 2 → rbgWaistCap φ = (3 / 4) / |Real.sin φ|) ∧
      (∀ φ : ℝ, Real.sin φ ≠ 0 → rbgWaistCap φ ≤ (3 / 4) / |Real.sin φ|) ∧
      (∀ φ : ℝ, rbgWaistCap (φ + Real.pi) = rbgWaistCap φ) := by
    obtain ⟨htrap0, htrap1, htrap_bnd⟩ := rbgTrap_props
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro φ hs
      unfold rbgWaistCap
      dsimp only
      rw [htrap0 _ (by linarith)]
      norm_num
    · intro φ hs
      unfold rbgWaistCap
      dsimp only
      rw [htrap1 _ (by linarith)]
      have h1 : (1 - (1 : ℝ)) + 1 * (Real.sin φ) ^ 2 = (Real.sin φ) ^ 2 := by ring
      rw [h1, Real.sqrt_sq_eq_abs]
    · intro φ hne
      unfold rbgWaistCap
      dsimp only
      set s2 := (Real.sin φ) ^ 2
      set w := rbgTrap ((s2 - 1 / 2) / (1 / 4))
      have hw : 0 ≤ w ∧ w ≤ 1 := htrap_bnd ((s2 - 1 / 2) / (1 / 4))
      have hs2_le : s2 ≤ 1 := Real.sin_sq_le_one φ
      have h_ge : s2 ≤ (1 - w) + w * s2 := by nlinarith [hw.1, hw.2, hs2_le]
      have habs_pos : 0 < |Real.sin φ| := abs_pos.mpr hne
      have hsqrt_ge : |Real.sin φ| ≤ Real.sqrt ((1 - w) + w * s2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt h_ge
      exact div_le_div_of_nonneg_left (by norm_num) habs_pos hsqrt_ge
    · intro φ
      unfold rbgWaistCap
      have hs : (Real.sin (φ + Real.pi)) ^ 2 = (Real.sin φ) ^ 2 := by
        rw [Real.sin_add_pi]; ring
      simp only [hs]

  have abs_lt_of_pow16_lt_one {a B : ℝ} (hB : 0 < B) (h : (a / B) ^ 16 < 1) : |a| < B := by
    by_contra hge
    have hle : B ≤ |a| := le_of_not_gt hge
    have hdiv : 1 ≤ |a| / B := (one_le_div hB).mpr hle
    have hsq : 1 ≤ (a / B) ^ 2 := by
      have h1 : (|a| / B) ^ 2 = (a / B) ^ 2 := by
        rw [div_pow, sq_abs, div_pow]
      rw [← h1]
      nlinarith
    have hp16 : 1 ≤ (a / B) ^ 16 := by
      rw [show (a / B) ^ 16 = ((a / B) ^ 2) ^ 8 by ring]
      exact one_le_pow₀ hsq
    linarith

  have rbg_clamp_waist_algebraic_and_symm
      (U_DB Ω_DB : Set (ℝ × ℝ)) (R_R R_L R_bulb : ℝ → ℝ) (γ_bdry : ℝ × ℝ → ℝ × ℝ)
      (hSpec : IsPlanarDogBoneSpec U_DB Ω_DB R_R R_L R_bulb γ_bdry) :
      let R_R_eff := rbgClampWaist R_R
      let R_L_eff := rbgClampWaist R_L
      Continuous R_R_eff ∧
      (∀ φ, R_R_eff (φ + 2 * Real.pi) = R_R_eff φ) ∧
      (∀ φ, 0 < R_R_eff φ) ∧
      Continuous R_L_eff ∧
      (∀ φ, R_L_eff (φ + 2 * Real.pi) = R_L_eff φ) ∧
      (∀ φ, 0 < R_L_eff φ) ∧
      (∀ φ : ℝ, (Real.sin φ) ^ 2 < 9 / 25 → R_R_eff φ = R_R φ ∧ R_L_eff φ = R_L φ) ∧
      (∀ φ : ℝ, 0 ≤ Real.cos φ → R_R_eff φ = rbgWaistCap φ) ∧
      (∀ φ : ℝ, Real.cos φ ≤ 0 → R_L_eff φ = rbgWaistCap φ) ∧
      (∀ φ : ℝ, |R_R_eff φ * Real.sin φ| ≤ 3 / 4 ∧ |R_L_eff φ * Real.sin φ| ≤ 3 / 4) ∧
      (∀ φ : ℝ, 0 ≤ Real.cos φ → 3 / 4 ≤ (Real.sin φ) ^ 2 → R_R_eff φ = (3 / 4) / |Real.sin φ|) ∧
      (∀ φ : ℝ, Real.cos φ ≤ 0 → 3 / 4 ≤ (Real.sin φ) ^ 2 → R_L_eff φ = (3 / 4) / |Real.sin φ|) ∧
      (∀ φ : ℝ, Real.cos φ ≤ 0 →
        |R_R_eff φ * Real.cos φ| < 15 / 16 ∧
        ((R_R_eff φ * Real.cos φ) / (15 / 16)) ^ 16 +
          ((R_R_eff φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
      (∀ φ : ℝ, 0 ≤ Real.cos φ →
        |R_L_eff φ * Real.cos φ| < 15 / 16 ∧
        ((R_L_eff φ * Real.cos φ) / (15 / 16)) ^ 16 +
          ((R_L_eff φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
      Ω_DB = rbgDogBoneSet R_R_eff R_L_eff R_bulb ∧
      IsPlanarDogBoneSpec (Neg.neg '' U_DB) (Neg.neg '' Ω_DB)
        (fun φ => R_L (φ + Real.pi)) (fun φ => R_R (φ + Real.pi)) R_bulb (fun p => -γ_bdry p) := by
    obtain ⟨hU_open, hΩ_sub,
      hRR_sm, hRR_per, hRR_pos,
      hRL_sm, hRL_per, hRL_pos,
      hRb_sm, hRb_per, hRb_pos,
      hRR_ell, hRR_cap, hRL_ell, hRL_cap,
      hRb_flat, hRb_ell, hΩ_def,
      hγ_sm, hγ_per, hγ_inj, hγ_col⟩ := hSpec
    obtain ⟨hcap_low, hcap_high, hcap_le, hcap_pi⟩ := rbgWaistCap_props
    intro R_R_eff R_L_eff
    have hclamp_per : ∀ {R : ℝ → ℝ}, (∀ φ, R (φ + 2 * Real.pi) = R φ) →
        ∀ φ, rbgClampWaist R (φ + 2 * Real.pi) = rbgClampWaist R φ := by
      intro R hper φ
      unfold rbgClampWaist
      rw [Real.sin_add_two_pi, hper φ]
    have hclamp_pos_le : ∀ {R : ℝ → ℝ}, (∀ φ, 0 < R φ) →
        ∀ φ, 0 < rbgClampWaist R φ ∧ rbgClampWaist R φ ≤ R φ := by
      intro R hpos φ
      unfold rbgClampWaist
      split_ifs with hs
      · exact ⟨hpos φ, le_rfl⟩
      · have hs_gt : 1 / 4 < (Real.sin φ) ^ 2 := lt_of_not_ge hs
        have habs_pos : 0 < |Real.sin φ| := by
          by_contra hle
          have h0 : Real.sin φ = 0 := abs_nonpos_iff.mp (le_of_not_gt hle)
          rw [h0] at hs_gt; norm_num at hs_gt
        exact ⟨lt_min (hpos φ) (by positivity), min_le_left _ _⟩
    have hRR_eff_cap : ∀ φ : ℝ, 0 ≤ Real.cos φ → R_R_eff φ = rbgWaistCap φ := by
      intro φ hcos
      dsimp [R_R_eff]
      unfold rbgClampWaist
      rw [hRR_cap φ hcos]
      split_ifs with hs
      · rfl
      · have hne : Real.sin φ ≠ 0 := by
          intro h0; rw [h0] at hs; norm_num at hs
        exact min_eq_left (hcap_le φ hne)
    have hRL_eff_cap : ∀ φ : ℝ, Real.cos φ ≤ 0 → R_L_eff φ = rbgWaistCap φ := by
      intro φ hcos
      dsimp [R_L_eff]
      unfold rbgClampWaist
      rw [hRL_cap φ hcos]
      split_ifs with hs
      · rfl
      · have hne : Real.sin φ ≠ 0 := by
          intro h0; rw [h0] at hs; norm_num at hs
        exact min_eq_left (hcap_le φ hne)
    have h_ell_bounds : ∀ {r φ : ℝ},
        ((r * Real.cos φ) / (15 / 16)) ^ 16 + ((r * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4 →
        |r * Real.cos φ| < 15 / 16 ∧ r ^ 2 < 3 / 2 := by
      intro r φ hell
      have hp1_nn : 0 ≤ ((r * Real.cos φ) / (15 / 16)) ^ 16 := by positivity
      have hp2_nn : 0 ≤ ((r * Real.sin φ) / (98 / 128)) ^ 16 := by positivity
      have hc_lt : |r * Real.cos φ| < 15 / 16 :=
        abs_lt_of_pow16_lt_one (by norm_num) (by linarith)
      have hs_lt : |r * Real.sin φ| < 98 / 128 :=
        abs_lt_of_pow16_lt_one (by norm_num) (by linarith)
      have hc_sq : (r * Real.cos φ) ^ 2 < (15 / 16) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (r * Real.cos φ)]
      have hs_sq : (r * Real.sin φ) ^ 2 < (98 / 128) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (r * Real.sin φ)]
      have hr_sq : r ^ 2 = (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 := by
        calc r ^ 2 = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 := by ring
      exact ⟨hc_lt, by linarith⟩
    have h_unclamped_R : ∀ φ : ℝ, (Real.sin φ) ^ 2 < 9 / 25 →
        |R_R φ * Real.sin φ| < 3 / 4 ∧ R_R_eff φ = R_R φ := by
      intro φ hs
      have hprod_lt : |R_R φ * Real.sin φ| < 3 / 4 := by
        rcases le_total (Real.cos φ) 0 with hcos | hcos
        · obtain ⟨_, hr2⟩ := h_ell_bounds (hRR_ell φ hcos)
          have hsq : (R_R φ * Real.sin φ) ^ 2 < (3 / 4) ^ 2 := by
            calc (R_R φ * Real.sin φ) ^ 2 = (R_R φ) ^ 2 * (Real.sin φ) ^ 2 := by ring
              _ < (3 / 2) * (9 / 25) := by nlinarith [sq_nonneg (R_R φ), sq_nonneg (Real.sin φ)]
              _ < (3 / 4) ^ 2 := by norm_num
          rw [← sq_abs] at hsq
          nlinarith [abs_nonneg (R_R φ * Real.sin φ)]
        · rw [hRR_cap φ hcos, hcap_low φ (by linarith), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
          have habs_sin : |Real.sin φ| < 3 / 5 := by
            rw [← sq_abs] at hs
            nlinarith [abs_nonneg (Real.sin φ)]
          linarith
      refine ⟨hprod_lt, ?_⟩
      dsimp [R_R_eff]; unfold rbgClampWaist
      split_ifs with hs4
      · rfl
      · have habs_pos : 0 < |Real.sin φ| := by
          by_contra hle
          have h0 : Real.sin φ = 0 := abs_nonpos_iff.mp (le_of_not_gt hle)
          rw [h0] at hs4; norm_num at hs4
        apply min_eq_left
        rw [le_div_iff₀ habs_pos, ← abs_of_pos (hRR_pos φ), ← abs_mul]
        exact le_of_lt hprod_lt
    have h_unclamped_L : ∀ φ : ℝ, (Real.sin φ) ^ 2 < 9 / 25 →
        |R_L φ * Real.sin φ| < 3 / 4 ∧ R_L_eff φ = R_L φ := by
      intro φ hs
      have hprod_lt : |R_L φ * Real.sin φ| < 3 / 4 := by
        rcases le_total 0 (Real.cos φ) with hcos | hcos
        · obtain ⟨_, hr2⟩ := h_ell_bounds (hRL_ell φ hcos)
          have hsq : (R_L φ * Real.sin φ) ^ 2 < (3 / 4) ^ 2 := by
            calc (R_L φ * Real.sin φ) ^ 2 = (R_L φ) ^ 2 * (Real.sin φ) ^ 2 := by ring
              _ < (3 / 2) * (9 / 25) := by nlinarith [sq_nonneg (R_L φ), sq_nonneg (Real.sin φ)]
              _ < (3 / 4) ^ 2 := by norm_num
          rw [← sq_abs] at hsq
          nlinarith [abs_nonneg (R_L φ * Real.sin φ)]
        · rw [hRL_cap φ hcos, hcap_low φ (by linarith), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
          have habs_sin : |Real.sin φ| < 3 / 5 := by
            rw [← sq_abs] at hs
            nlinarith [abs_nonneg (Real.sin φ)]
          linarith
      refine ⟨hprod_lt, ?_⟩
      dsimp [R_L_eff]; unfold rbgClampWaist
      split_ifs with hs4
      · rfl
      · have habs_pos : 0 < |Real.sin φ| := by
          by_contra hle
          have h0 : Real.sin φ = 0 := abs_nonpos_iff.mp (le_of_not_gt hle)
          rw [h0] at hs4; norm_num at hs4
        apply min_eq_left
        rw [le_div_iff₀ habs_pos, ← abs_of_pos (hRL_pos φ), ← abs_mul]
        exact le_of_lt hprod_lt
    have h_cont_clamp : ∀ {R : ℝ → ℝ}, Continuous R →
        (∀ φ : ℝ, (Real.sin φ) ^ 2 < 9 / 25 → rbgClampWaist R φ = R φ) →
        Continuous (rbgClampWaist R) := by
      intro R hR_cont huncl
      rw [continuous_iff_continuousAt]
      intro φ₀
      by_cases hs : (Real.sin φ₀) ^ 2 < 9 / 25
      · apply hR_cont.continuousAt.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt (Real.continuous_sin.pow 2) continuous_const).mem_nhds hs] with φ hφ
        exact huncl φ hφ
      · have hs_gt : 1 / 4 < (Real.sin φ₀) ^ 2 := by linarith
        have hne0 : |Real.sin φ₀| ≠ 0 := by
          intro h0
          rw [abs_eq_zero.mp h0] at hs_gt; norm_num at hs_gt
        have hmin_cont : ContinuousAt (fun φ => min (R φ) ((3 / 4 : ℝ) / |Real.sin φ|)) φ₀ :=
          hR_cont.continuousAt.min
            (continuousAt_const.div Real.continuous_sin.continuousAt.abs hne0)
        apply hmin_cont.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt continuous_const (Real.continuous_sin.pow 2)).mem_nhds hs_gt] with φ hφ
        show rbgClampWaist R φ = min (R φ) ((3 / 4 : ℝ) / |Real.sin φ|)
        unfold rbgClampWaist
        exact if_neg (not_le_of_gt hφ)
    have h_vert_bnd : ∀ φ : ℝ, |R_R_eff φ * Real.sin φ| ≤ 3 / 4 ∧ |R_L_eff φ * Real.sin φ| ≤ 3 / 4 := by
      intro φ
      constructor
      · by_cases hs : (Real.sin φ) ^ 2 ≤ 1 / 4
        · obtain ⟨hlt, heq⟩ := h_unclamped_R φ (by linarith)
          rw [heq]; exact le_of_lt hlt
        · have habs_pos : 0 < |Real.sin φ| := by
            by_contra hle
            rw [abs_nonpos_iff.mp (le_of_not_gt hle)] at hs; norm_num at hs
          have hle : R_R_eff φ ≤ (3 / 4) / |Real.sin φ| := by
            dsimp [R_R_eff]; unfold rbgClampWaist; rw [if_neg hs]; exact min_le_right _ _
          rw [abs_mul, abs_of_pos (hclamp_pos_le hRR_pos φ).1]
          exact (le_div_iff₀ habs_pos).mp hle
      · by_cases hs : (Real.sin φ) ^ 2 ≤ 1 / 4
        · obtain ⟨hlt, heq⟩ := h_unclamped_L φ (by linarith)
          rw [heq]; exact le_of_lt hlt
        · have habs_pos : 0 < |Real.sin φ| := by
            by_contra hle
            rw [abs_nonpos_iff.mp (le_of_not_gt hle)] at hs; norm_num at hs
          have hle : R_L_eff φ ≤ (3 / 4) / |Real.sin φ| := by
            dsimp [R_L_eff]; unfold rbgClampWaist; rw [if_neg hs]; exact min_le_right _ _
          rw [abs_mul, abs_of_pos (hclamp_pos_le hRL_pos φ).1]
          exact (le_div_iff₀ habs_pos).mp hle
    have h_pow16_mono : ∀ {a b t B : ℝ}, 0 ≤ a → a ≤ b →
        ((a * t) / B) ^ 16 ≤ ((b * t) / B) ^ 16 := by
      intro a b t B ha hab
      have hsq : ((a * t) / B) ^ 2 ≤ ((b * t) / B) ^ 2 := by
        have : a ^ 2 ≤ b ^ 2 := by nlinarith
        have hnonneg : 0 ≤ (t / B) ^ 2 := sq_nonneg _
        calc ((a * t) / B) ^ 2 = a ^ 2 * (t / B) ^ 2 := by ring
          _ ≤ b ^ 2 * (t / B) ^ 2 := mul_le_mul_of_nonneg_right this hnonneg
          _ = ((b * t) / B) ^ 2 := by ring
      rw [show ((a * t) / B) ^ 16 = (((a * t) / B) ^ 2) ^ 8 by ring,
          show ((b * t) / B) ^ 16 = (((b * t) / B) ^ 2) ^ 8 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 8
    have hΩ_eq : Ω_DB = rbgDogBoneSet R_R_eff R_L_eff R_bulb := by
      rw [hΩ_def]
      unfold rbgDogBoneSet
      ext p
      constructor
      · rintro ((⟨hp2, hp1, hrR, hrL⟩ | hbot) | htop)
        · left; left
          refine ⟨hp2, hp1, ?_, ?_⟩
          · have ⟨hp0, hle⟩ := hclamp_pos_le hRR_pos (polarAngle (p.1 - 1, p.2))
            nlinarith
          · have ⟨hp0, hle⟩ := hclamp_pos_le hRL_pos (polarAngle (p.1 + 1, p.2))
            nlinarith
        · exact Or.inl (Or.inr hbot)
        · exact Or.inr htop
      · rintro ((⟨hp2, hp1, hrR_eff, hrL_eff⟩ | hbot) | htop)
        · rcases lt_or_eq_of_le hp2 with hp2_lt | hp2_eq
          · left; left
            refine ⟨hp2, hp1, ?_, ?_⟩
            · set zR : ℝ × ℝ := (p.1 - 1, p.2)
              set φR := polarAngle zR
              have hR_pos := (hclamp_pos_le hRR_pos φR).1
              have hzR_ne : zR ≠ (0, 0) := by
                intro h0
                have : zR.1 ^ 2 + zR.2 ^ 2 = 0 := by rw [h0]; norm_num
                change R_R_eff φR ^ 2 ≤ zR.1 ^ 2 + zR.2 ^ 2 at hrR_eff
                nlinarith [sq_pos_of_pos hR_pos]
              obtain ⟨hr_pos, hr_sq, _, hrs⟩ := polar_reconstruct hzR_ne
              have hle_rad : R_R_eff φR ≤ polarRadius zR := by
                change R_R_eff φR ^ 2 ≤ zR.1 ^ 2 + zR.2 ^ 2 at hrR_eff
                nlinarith [hR_pos, hr_pos, hr_sq]
              have hRR_le : R_R φR ≤ polarRadius zR := by
                dsimp [R_R_eff] at hle_rad
                unfold rbgClampWaist at hle_rad
                split_ifs at hle_rad with hs
                · exact hle_rad
                · have habs_pos : 0 < |Real.sin φR| := by
                    by_contra hle
                    rw [abs_nonpos_iff.mp (le_of_not_gt hle)] at hs; norm_num at hs
                  have hcap_gt : polarRadius zR < (3 / 4) / |Real.sin φR| := by
                    rw [lt_div_iff₀ habs_pos, ← abs_of_pos hr_pos, ← abs_mul, hrs]
                    exact hp2_lt
                  rcases min_le_iff.mp hle_rad with h1 | h2
                  · exact h1
                  · linarith
              change R_R φR ^ 2 ≤ zR.1 ^ 2 + zR.2 ^ 2
              rw [← hr_sq]
              nlinarith [hRR_pos φR, hr_pos]
            · set zL : ℝ × ℝ := (p.1 + 1, p.2)
              set φL := polarAngle zL
              have hL_pos := (hclamp_pos_le hRL_pos φL).1
              have hzL_ne : zL ≠ (0, 0) := by
                intro h0
                have : zL.1 ^ 2 + zL.2 ^ 2 = 0 := by rw [h0]; norm_num
                change R_L_eff φL ^ 2 ≤ zL.1 ^ 2 + zL.2 ^ 2 at hrL_eff
                nlinarith [sq_pos_of_pos hL_pos]
              obtain ⟨hr_pos, hr_sq, _, hrs⟩ := polar_reconstruct hzL_ne
              have hle_rad : R_L_eff φL ≤ polarRadius zL := by
                change R_L_eff φL ^ 2 ≤ zL.1 ^ 2 + zL.2 ^ 2 at hrL_eff
                nlinarith [hL_pos, hr_pos, hr_sq]
              have hRL_le : R_L φL ≤ polarRadius zL := by
                dsimp [R_L_eff] at hle_rad
                unfold rbgClampWaist at hle_rad
                split_ifs at hle_rad with hs
                · exact hle_rad
                · have habs_pos : 0 < |Real.sin φL| := by
                    by_contra hle
                    rw [abs_nonpos_iff.mp (le_of_not_gt hle)] at hs; norm_num at hs
                  have hcap_gt : polarRadius zL < (3 / 4) / |Real.sin φL| := by
                    rw [lt_div_iff₀ habs_pos, ← abs_of_pos hr_pos, ← abs_mul, hrs]
                    exact hp2_lt
                  rcases min_le_iff.mp hle_rad with h1 | h2
                  · exact h1
                  · linarith
              change R_L φL ^ 2 ≤ zL.1 ^ 2 + zL.2 ^ 2
              rw [← hr_sq]
              nlinarith [hRL_pos φL, hr_pos]
          · rcases eq_or_eq_neg_of_abs_eq hp2_eq with hy_pos | hy_neg
            · right
              refine ⟨by linarith, ?_⟩
              set zb : ℝ × ℝ := (1 - p.2, p.1)
              have hzb1 : zb.1 = 1 / 4 := by dsimp [zb]; linarith
              have hzb_ne : zb ≠ (0, 0) := by
                intro h0; rw [h0] at hzb1; norm_num at hzb1
              obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzb_ne
              have hcos_pos : 0 < Real.cos (polarAngle zb) := by
                have : 0 < polarRadius zb * Real.cos (polarAngle zb) := by linarith
                exact (mul_pos_iff_of_pos_left hr_pos).mp this
              have hsin_le : |Real.sin (polarAngle zb)| ≤ (9 / 2) * Real.cos (polarAngle zb) := by
                have h1 : polarRadius zb * |Real.sin (polarAngle zb)| = |p.1| := by
                  rw [← abs_of_pos hr_pos, ← abs_mul, hrs]
                have h2 : |p.1| ≤ (9 / 2) * (polarRadius zb * Real.cos (polarAngle zb)) := by
                  linarith
                nlinarith [hr_pos]
              have hRb_eq := hRb_flat (polarAngle zb) hcos_pos hsin_le
              have hRb_rad : R_bulb (polarAngle zb) = polarRadius zb := by
                rw [hRb_eq]
                field_simp [ne_of_gt hcos_pos]
                linarith
              change p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2
              rw [hRb_rad, hr_sq]
              dsimp [zb]; ring_nf; exact le_rfl
            · left; right
              refine ⟨by linarith, ?_⟩
              set zb : ℝ × ℝ := (p.2 + 1, -p.1)
              have hzb1 : zb.1 = 1 / 4 := by dsimp [zb]; linarith
              have hzb_ne : zb ≠ (0, 0) := by
                intro h0; rw [h0] at hzb1; norm_num at hzb1
              obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzb_ne
              have hcos_pos : 0 < Real.cos (polarAngle zb) := by
                have : 0 < polarRadius zb * Real.cos (polarAngle zb) := by linarith
                exact (mul_pos_iff_of_pos_left hr_pos).mp this
              have hsin_le : |Real.sin (polarAngle zb)| ≤ (9 / 2) * Real.cos (polarAngle zb) := by
                have h1 : polarRadius zb * |Real.sin (polarAngle zb)| = |p.1| := by
                  rw [← abs_of_pos hr_pos, ← abs_mul, hrs]; simp [zb]
                have h2 : |p.1| ≤ (9 / 2) * (polarRadius zb * Real.cos (polarAngle zb)) := by
                  linarith
                nlinarith [hr_pos]
              have hRb_eq := hRb_flat (polarAngle zb) hcos_pos hsin_le
              have hRb_rad : R_bulb (polarAngle zb) = polarRadius zb := by
                rw [hRb_eq]
                field_simp [ne_of_gt hcos_pos]
                linarith
              change p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2
              rw [hRb_rad, hr_sq]
              dsimp [zb]; ring_nf; exact le_rfl
        · exact Or.inl (Or.inr hbot)
        · exact Or.inr htop
    have hRot180 : IsPlanarDogBoneSpec (Neg.neg '' U_DB) (Neg.neg '' Ω_DB)
        (fun φ => R_L (φ + Real.pi)) (fun φ => R_R (φ + Real.pi)) R_bulb (fun p => -γ_bdry p) := by
      have hneg_mem : ∀ {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}, p ∈ Neg.neg '' S ↔ -p ∈ S := by
        intro S p
        constructor
        · rintro ⟨q, hq, rfl⟩; simpa using hq
        · intro hp; exact ⟨-p, hp, neg_neg p⟩
      refine ⟨(Homeomorph.neg (ℝ × ℝ)).isOpenMap U_DB hU_open, Set.image_mono hΩ_sub,
        hRL_sm.comp (contDiff_id.add contDiff_const),
        fun φ => by dsimp only; rw [show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring, hRL_per],
        fun φ => hRL_pos (φ + Real.pi),
        hRR_sm.comp (contDiff_id.add contDiff_const),
        fun φ => by dsimp only; rw [show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring, hRR_per],
        fun φ => hRR_pos (φ + Real.pi),
        hRb_sm, hRb_per, hRb_pos, ?_, ?_, ?_, ?_, hRb_flat, hRb_ell, ?_,
        hγ_sm.neg, fun θ t => by simp [hγ_per],
        fun p₁ hp₁ p₂ hp₂ heq => hγ_inj hp₁ hp₂ (neg_inj.mp heq), ?_⟩
      · intro φ hcos
        dsimp only
        have hcos' : 0 ≤ Real.cos (φ + Real.pi) := by rw [Real.cos_add_pi]; linarith
        have hc16 : ((R_L (φ + Real.pi) * Real.cos φ) / (15 / 16)) ^ 16 =
            ((R_L (φ + Real.pi) * Real.cos (φ + Real.pi)) / (15 / 16)) ^ 16 := by
          rw [Real.cos_add_pi]; ring
        have hs16 : ((R_L (φ + Real.pi) * Real.sin φ) / (98 / 128)) ^ 16 =
            ((R_L (φ + Real.pi) * Real.sin (φ + Real.pi)) / (98 / 128)) ^ 16 := by
          rw [Real.sin_add_pi]; ring
        rw [hc16, hs16]
        exact hRL_ell (φ + Real.pi) hcos'
      · intro φ hcos
        dsimp only
        have hcos' : Real.cos (φ + Real.pi) ≤ 0 := by rw [Real.cos_add_pi]; linarith
        rw [hRL_cap (φ + Real.pi) hcos', hcap_pi]
      · intro φ hcos
        dsimp only
        have hcos' : Real.cos (φ + Real.pi) ≤ 0 := by rw [Real.cos_add_pi]; linarith
        have hc16 : ((R_R (φ + Real.pi) * Real.cos φ) / (15 / 16)) ^ 16 =
            ((R_R (φ + Real.pi) * Real.cos (φ + Real.pi)) / (15 / 16)) ^ 16 := by
          rw [Real.cos_add_pi]; ring
        have hs16 : ((R_R (φ + Real.pi) * Real.sin φ) / (98 / 128)) ^ 16 =
            ((R_R (φ + Real.pi) * Real.sin (φ + Real.pi)) / (98 / 128)) ^ 16 := by
          rw [Real.sin_add_pi]; ring
        rw [hc16, hs16]
        exact hRR_ell (φ + Real.pi) hcos'
      · intro φ hcos
        dsimp only
        have hcos' : 0 ≤ Real.cos (φ + Real.pi) := by rw [Real.cos_add_pi]; linarith
        rw [hRR_cap (φ + Real.pi) hcos', hcap_pi]
      · ext p
        rw [hneg_mem, hΩ_def]
        have h_waist_iff :
            (|(-p).2| ≤ 3 / 4 ∧ |(-p).1| ≤ 1 ∧
              R_R (polarAngle ((-p).1 - 1, (-p).2)) ^ 2 ≤ ((-p).1 - 1) ^ 2 + (-p).2 ^ 2 ∧
              R_L (polarAngle ((-p).1 + 1, (-p).2)) ^ 2 ≤ ((-p).1 + 1) ^ 2 + (-p).2 ^ 2) ↔
            (|p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
              R_L (polarAngle (p.1 - 1, p.2) + Real.pi) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
              R_R (polarAngle (p.1 + 1, p.2) + Real.pi) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2) := by
          have hz1 : ((-p).1 - 1, (-p).2) = -(p.1 + 1, p.2) := by ext <;> simp <;> ring
          have hz2 : ((-p).1 + 1, (-p).2) = -(p.1 - 1, p.2) := by ext <;> simp <;> ring
          have hsq1 : ((-p).1 - 1) ^ 2 + (-p).2 ^ 2 = (p.1 + 1) ^ 2 + p.2 ^ 2 := by simp; ring
          have hsq2 : ((-p).1 + 1) ^ 2 + (-p).2 ^ 2 = (p.1 - 1) ^ 2 + p.2 ^ 2 := by simp; ring
          constructor
          · rintro ⟨hp2, hp1, hr1, hr2⟩
            rw [hz1, hsq1] at hr1
            rw [hz2, hsq2] at hr2
            have hne1 : (p.1 + 1, p.2) ≠ (0, 0) := by
              intro h0
              have h01 : p.1 + 1 = 0 := congrArg Prod.fst h0
              have h02 : p.2 = 0 := congrArg Prod.snd h0
              have : (p.1 + 1) ^ 2 + p.2 ^ 2 = 0 := by rw [h01, h02]; norm_num
              nlinarith [sq_pos_of_pos (hRR_pos (polarAngle (-(p.1 + 1, p.2))))]
            have hne2 : (p.1 - 1, p.2) ≠ (0, 0) := by
              intro h0
              have h01 : p.1 - 1 = 0 := congrArg Prod.fst h0
              have h02 : p.2 = 0 := congrArg Prod.snd h0
              have : (p.1 - 1) ^ 2 + p.2 ^ 2 = 0 := by rw [h01, h02]; norm_num
              nlinarith [sq_pos_of_pos (hRL_pos (polarAngle (-(p.1 - 1, p.2))))]
            rw [periodic_polarAngle_neg hRR_per hne1] at hr1
            rw [periodic_polarAngle_neg hRL_per hne2] at hr2
            exact ⟨by simpa using hp2, by simpa using hp1, hr2, hr1⟩
          · rintro ⟨hp2, hp1, hr2, hr1⟩
            have hne1 : (p.1 + 1, p.2) ≠ (0, 0) := by
              intro h0
              have h01 : p.1 + 1 = 0 := congrArg Prod.fst h0
              have h02 : p.2 = 0 := congrArg Prod.snd h0
              have : (p.1 + 1) ^ 2 + p.2 ^ 2 = 0 := by rw [h01, h02]; norm_num
              nlinarith [sq_pos_of_pos (hRR_pos (polarAngle (p.1 + 1, p.2) + Real.pi))]
            have hne2 : (p.1 - 1, p.2) ≠ (0, 0) := by
              intro h0
              have h01 : p.1 - 1 = 0 := congrArg Prod.fst h0
              have h02 : p.2 = 0 := congrArg Prod.snd h0
              have : (p.1 - 1) ^ 2 + p.2 ^ 2 = 0 := by rw [h01, h02]; norm_num
              nlinarith [sq_pos_of_pos (hRL_pos (polarAngle (p.1 - 1, p.2) + Real.pi))]
            refine ⟨by simpa using hp2, by simpa using hp1, ?_, ?_⟩
            · rw [hz1, hsq1, periodic_polarAngle_neg hRR_per hne1]; exact hr1
            · rw [hz2, hsq2, periodic_polarAngle_neg hRL_per hne2]; exact hr2
        have h_bot_top :
            ((-p).2 ≤ -3 / 4 ∧ (-p).1 ^ 2 + ((-p).2 + 1) ^ 2 ≤
              R_bulb (polarAngle ((-p).2 + 1, -(-p).1)) ^ 2) ↔
            (3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2) := by
          have hpt : ((-p).2 + 1, -(-p).1) = (1 - p.2, p.1) := by ext <;> simp <;> ring
          have hsq : (-p).1 ^ 2 + ((-p).2 + 1) ^ 2 = p.1 ^ 2 + (p.2 - 1) ^ 2 := by simp; ring
          rw [hpt, hsq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨by simp at h1; linarith, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by simp; linarith, h2⟩⟩
        have h_top_bot :
            (3 / 4 ≤ (-p).2 ∧ (-p).1 ^ 2 + ((-p).2 - 1) ^ 2 ≤
              R_bulb (polarAngle (1 - (-p).2, (-p).1)) ^ 2) ↔
            (p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2) := by
          have hpt : (1 - (-p).2, (-p).1) = (p.2 + 1, -p.1) := by ext <;> simp <;> ring
          have hsq : (-p).1 ^ 2 + ((-p).2 - 1) ^ 2 = p.1 ^ 2 + (p.2 + 1) ^ 2 := by simp; ring
          rw [hpt, hsq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨by simp at h1; linarith, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨by simp; linarith, h2⟩⟩
        constructor
        · rintro ((hw | hb) | ht)
          · exact Or.inl (Or.inl (h_waist_iff.mp hw))
          · exact Or.inr (h_bot_top.mp hb)
          · exact Or.inl (Or.inr (h_top_bot.mp ht))
        · rintro ((hw | hb) | ht)
          · exact Or.inl (Or.inl (h_waist_iff.mpr hw))
          · exact Or.inr (h_top_bot.mpr hb)
          · exact Or.inl (Or.inr (h_bot_top.mpr ht))
      · intro θ t ht
        obtain ⟨hU_in, hdet, hΩ_in, hfr_in⟩ := hγ_col θ t ht
        have hfd_neg : fderiv ℝ (fun p => -γ_bdry p) (θ, t) = -fderiv ℝ γ_bdry (θ, t) :=
          (hγ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.neg.fderiv
        have hdet_neg : det2Linear (-fderiv ℝ γ_bdry (θ, t)) = det2Linear (fderiv ℝ γ_bdry (θ, t)) := by
          unfold det2Linear
          simp only [neg_apply, Prod.fst_neg, Prod.snd_neg]
          ring
        have hfr_neg : -γ_bdry (θ, t) ∈ frontier (Neg.neg '' Ω_DB) ↔ γ_bdry (θ, t) ∈ frontier Ω_DB := by
          have himg := (Homeomorph.neg (ℝ × ℝ)).image_frontier Ω_DB
          change -γ_bdry (θ, t) ∈ frontier (⇑(Homeomorph.neg (ℝ × ℝ)) '' Ω_DB) ↔ _
          rw [← himg]
          change -γ_bdry (θ, t) ∈ Neg.neg '' frontier Ω_DB ↔ _
          rw [hneg_mem, neg_neg]
        refine ⟨hneg_mem.mpr (by simpa using hU_in), ?_, ?_, ?_⟩
        · rw [hfd_neg, hdet_neg]; exact hdet
        · rw [hΩ_in, hneg_mem, neg_neg]
        · rw [hfr_in, hfr_neg]
    refine ⟨h_cont_clamp hRR_sm.continuous (fun φ hs => (h_unclamped_R φ hs).2),
      hclamp_per hRR_per, fun φ => (hclamp_pos_le hRR_pos φ).1,
      h_cont_clamp hRL_sm.continuous (fun φ hs => (h_unclamped_L φ hs).2),
      hclamp_per hRL_per, fun φ => (hclamp_pos_le hRL_pos φ).1,
      fun φ hs => ⟨(h_unclamped_R φ hs).2, (h_unclamped_L φ hs).2⟩,
      hRR_eff_cap, hRL_eff_cap, h_vert_bnd,
      fun φ hcos hs => (hRR_eff_cap φ hcos).trans (hcap_high φ hs),
      fun φ hcos hs => (hRL_eff_cap φ hcos).trans (hcap_high φ hs),
      ?_, ?_, hΩ_eq, hRot180⟩
    · intro φ hcos
      obtain ⟨hc_lt, _⟩ := h_ell_bounds (hRR_ell φ hcos)
      obtain ⟨hp, hle⟩ := hclamp_pos_le hRR_pos φ
      refine ⟨?_, ?_⟩
      · calc |R_R_eff φ * Real.cos φ| = R_R_eff φ * |Real.cos φ| := by
              rw [abs_mul, abs_of_pos hp]
          _ ≤ R_R φ * |Real.cos φ| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ = |R_R φ * Real.cos φ| := by rw [abs_mul, abs_of_pos (hRR_pos φ)]
          _ < 15 / 16 := hc_lt
      · calc ((R_R_eff φ * Real.cos φ) / (15 / 16)) ^ 16 +
              ((R_R_eff φ * Real.sin φ) / (98 / 128)) ^ 16
          _ ≤ ((R_R φ * Real.cos φ) / (15 / 16)) ^ 16 +
              ((R_R φ * Real.sin φ) / (98 / 128)) ^ 16 :=
            add_le_add (h_pow16_mono (le_of_lt hp) hle) (h_pow16_mono (le_of_lt hp) hle)
          _ < 3 / 4 := hRR_ell φ hcos
    · intro φ hcos
      obtain ⟨hc_lt, _⟩ := h_ell_bounds (hRL_ell φ hcos)
      obtain ⟨hp, hle⟩ := hclamp_pos_le hRL_pos φ
      refine ⟨?_, ?_⟩
      · calc |R_L_eff φ * Real.cos φ| = R_L_eff φ * |Real.cos φ| := by
              rw [abs_mul, abs_of_pos hp]
          _ ≤ R_L φ * |Real.cos φ| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ = |R_L φ * Real.cos φ| := by rw [abs_mul, abs_of_pos (hRL_pos φ)]
          _ < 15 / 16 := hc_lt
      · calc ((R_L_eff φ * Real.cos φ) / (15 / 16)) ^ 16 +
              ((R_L_eff φ * Real.sin φ) / (98 / 128)) ^ 16
          _ ≤ ((R_L φ * Real.cos φ) / (15 / 16)) ^ 16 +
              ((R_L φ * Real.sin φ) / (98 / 128)) ^ 16 :=
            add_le_add (h_pow16_mono (le_of_lt hp) hle) (h_pow16_mono (le_of_lt hp) hle)
          _ < 3 / 4 := hRL_ell φ hcos
  have exists_pos_lower_bound_of_periodic {R : ℝ → ℝ} (hcont : Continuous R)
      (hper : ∀ φ, R (φ + 2 * Real.pi) = R φ) (hpos : ∀ φ, 0 < R φ) :
      ∃ m > 0, ∀ φ, m ≤ R φ := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, le_of_lt h2pi⟩
    obtain ⟨φ_m, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    refine ⟨R φ_m, hpos φ_m, fun φ => ?_⟩
    let k : ℤ := Int.floor (φ / (2 * Real.pi))
    let φ₀ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have h_le : (k : ℝ) * (2 * Real.pi) ≤ φ :=
      (le_div_iff₀ h2pi).mp (Int.floor_le (φ / (2 * Real.pi)))
    have h_lt : φ < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
    have hφ : φ = φ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [φ₀]; ring
    rw [hφ, periodic_int_mul hper]
    exact hmin ⟨by dsimp [φ₀]; linarith, by dsimp [φ₀]; linarith⟩

  have tan_arctan_eq (x : ℝ) : Real.tan (Real.arctan x) = x := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ne_of_gt hpos]

  have arctan_strictMono : StrictMono Real.arctan := by
    intro u v huv
    by_contra hge
    have hle : Real.arctan v ≤ Real.arctan u := le_of_not_gt hge
    have hv_mem : Real.arctan v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan v, Real.arctan_lt_pi_div_two v⟩
    have hu_mem : Real.arctan u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
    have htan_le := Real.strictMonoOn_tan.monotoneOn hv_mem hu_mem hle
    rw [tan_arctan_eq, tan_arctan_eq] at htan_le
    linarith

  have cos_nonneg_of_abs_le_pi_div_two {φ : ℝ} (h1 : -(Real.pi / 2) ≤ φ) (h2 : φ ≤ Real.pi / 2) :
      0 ≤ Real.cos φ := by
    rcases eq_or_lt_of_le h1 with rfl | h1_lt
    · simp
    · rcases eq_or_lt_of_le h2 with rfl | h2_lt
      · simp
      · exact le_of_lt (Real.cos_pos_of_mem_Ioo ⟨h1_lt, h2_lt⟩)

  have rbg_dogbone_frontier_preconnected_and_waist_slices
      (R_R R_L R_bulb : ℝ → ℝ)
      (hRR_cont : Continuous R_R) (hRR_per : ∀ φ, R_R (φ + 2 * Real.pi) = R_R φ)
      (hRR_pos : ∀ φ, 0 < R_R φ)
      (hRL_cont : Continuous R_L) (hRL_per : ∀ φ, R_L (φ + 2 * Real.pi) = R_L φ)
      (hRL_pos : ∀ φ, 0 < R_L φ)
      (hRb_cont : Continuous R_bulb) (hRb_per : ∀ ψ, R_bulb (ψ + 2 * Real.pi) = R_bulb ψ)
      (hRb_pos : ∀ ψ, 0 < R_bulb ψ)
      (h_vert : ∀ φ : ℝ, |R_R φ * Real.sin φ| ≤ 3 / 4 ∧ |R_L φ * Real.sin φ| ≤ 3 / 4)
      (hRR_x : ∀ φ : ℝ, Real.cos φ ≤ 0 → |R_R φ * Real.cos φ| < 15 / 16)
      (hRL_x : ∀ φ : ℝ, 0 ≤ Real.cos φ → |R_L φ * Real.cos φ| < 15 / 16)
      (hRR_cap : ∀ φ : ℝ, 0 ≤ Real.cos φ → 3 / 4 ≤ (Real.sin φ) ^ 2 → R_R φ = (3 / 4) / |Real.sin φ|)
      (hRL_cap : ∀ φ : ℝ, Real.cos φ ≤ 0 → 3 / 4 ≤ (Real.sin φ) ^ 2 → R_L φ = (3 / 4) / |Real.sin φ|)
      (hRb_flat : ∀ ψ : ℝ, 0 < Real.cos ψ → |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ →
        R_bulb ψ = (1 / 4) / Real.cos ψ)
      (hRb_hi : ∀ ψ : ℝ, -1 + R_bulb ψ * Real.cos ψ ≤ -3 / 4) :
      let Ω := rbgDogBoneSet R_R R_L R_bulb
      IsPreconnected (frontier Ω) ∧
      (∀ φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
        (1 + R_R φ * Real.cos φ, R_R φ * Real.sin φ) ∈ frontier Ω) ∧
      (∀ q : ℝ × ℝ, 0 < q.1 → q.1 < 65 / 64 → 0 < q.2 → q.2 < 49 / 64 →
        q.1 - 1 < (1 / 4) * q.2 → q ∈ frontier Ω →
        Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2) =
          R_R (Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2))) ∧
      (∀ q : ℝ × ℝ, 0 < q.1 → q.1 < 65 / 64 → -49 / 64 < q.2 → q.2 < 0 →
        q.1 - 1 < -(1 / 4) * q.2 → q ∈ frontier Ω →
        Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2) =
          R_R (3 * Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2))) := by
    intro Ω
    set W : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
      R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
      R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2}
    set B_bot : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧
      p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2}
    set B_top : Set (ℝ × ℝ) := {p : ℝ × ℝ | 3 / 4 ≤ p.2 ∧
      p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2}
    have hΩ_eq : Ω = W ∪ B_bot ∪ B_top := rfl
    have hBtop_eq_neg : B_top = Neg.neg ⁻¹' B_bot := by
      ext p
      have hpt : ((-p).2 + 1, -(-p).1) = (1 - p.2, p.1) := by ext <;> simp <;> ring
      have hsq : (-p).1 ^ 2 + ((-p).2 + 1) ^ 2 = p.1 ^ 2 + (p.2 - 1) ^ 2 := by simp; ring
      change (3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2) ↔
        ((-p).2 ≤ -3 / 4 ∧ (-p).1 ^ 2 + ((-p).2 + 1) ^ 2 ≤ R_bulb (polarAngle ((-p).2 + 1, -(-p).1)) ^ 2)
      rw [hpt, hsq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by simp; linarith, h2⟩,
             fun ⟨h1, h2⟩ => ⟨by simp at h1; linarith, h2⟩⟩
    obtain ⟨m_R, hmR_pos, hmR_le⟩ := exists_pos_lower_bound_of_periodic hRR_cont hRR_per hRR_pos
    obtain ⟨m_L, hmL_pos, hmL_le⟩ := exists_pos_lower_bound_of_periodic hRL_cont hRL_per hRL_pos
    obtain ⟨m_B, hmB_pos, hmB_le⟩ := exists_pos_lower_bound_of_periodic hRb_cont hRb_per hRb_pos
    have hRR_pa_cont : ContinuousOn (fun z : ℝ × ℝ => R_R (polarAngle z)) {(0, 0)}ᶜ :=
      continuousOn_periodic_polarAngle hRR_cont hRR_per
    have hRL_pa_cont : ContinuousOn (fun z : ℝ × ℝ => R_L (polarAngle z)) {(0, 0)}ᶜ :=
      continuousOn_periodic_polarAngle hRL_cont hRL_per
    have hRb_pa_cont : ContinuousOn (fun z : ℝ × ℝ => R_bulb (polarAngle z)) {(0, 0)}ᶜ :=
      continuousOn_periodic_polarAngle hRb_cont hRb_per

    have hW_closed : IsClosed W := by
      set A_box : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
        (m_R / 2) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧ (m_L / 2) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2}
      have hA_closed : IsClosed A_box :=
        (isClosed_le continuous_snd.abs continuous_const).inter
          ((isClosed_le continuous_fst.abs continuous_const).inter
            ((isClosed_le continuous_const (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))).inter
              (isClosed_le continuous_const (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2)))))
      set fR : ℝ × ℝ → ℝ := fun p => R_R (polarAngle (p.1 - 1, p.2)) ^ 2 - ((p.1 - 1) ^ 2 + p.2 ^ 2)
      set fL : ℝ × ℝ → ℝ := fun p => R_L (polarAngle (p.1 + 1, p.2)) ^ 2 - ((p.1 + 1) ^ 2 + p.2 ^ 2)
      have hfR_cont : ContinuousOn fR A_box := by
        refine ((hRR_pa_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
          (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
        intro p hp h0
        have h01 : p.1 - 1 = 0 := congrArg Prod.fst h0
        have h02 : p.2 = 0 := congrArg Prod.snd h0
        have hsq0 : (p.1 - 1) ^ 2 + p.2 ^ 2 = 0 := by rw [h01, h02]; norm_num
        nlinarith [hp.2.2.1, sq_pos_of_pos (half_pos hmR_pos)]
      have hfL_cont : ContinuousOn fL A_box := by
        refine ((hRL_pa_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
          (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
        intro p hp h0
        have h01 : p.1 + 1 = 0 := congrArg Prod.fst h0
        have h02 : p.2 = 0 := congrArg Prod.snd h0
        have hsq0 : (p.1 + 1) ^ 2 + p.2 ^ 2 = 0 := by rw [h01, h02]; norm_num
        nlinarith [hp.2.2.2, sq_pos_of_pos (half_pos hmL_pos)]
      have hW_eq : W = (A_box ∩ fR ⁻¹' Set.Iic 0) ∩ (A_box ∩ fL ⁻¹' Set.Iic 0) := by
        ext p
        constructor
        · rintro ⟨hp2, hp1, hrR, hrL⟩
          have hmR_p : (m_R / 2) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 := by
            have := hmR_le (polarAngle (p.1 - 1, p.2))
            nlinarith [hmR_pos]
          have hmL_p : (m_L / 2) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2 := by
            have := hmL_le (polarAngle (p.1 + 1, p.2))
            nlinarith [hmL_pos]
          have hA : p ∈ A_box := ⟨hp2, hp1, hmR_p, hmL_p⟩
          exact ⟨⟨hA, show fR p ≤ 0 by dsimp [fR]; linarith⟩,
                 ⟨hA, show fL p ≤ 0 by dsimp [fL]; linarith⟩⟩
        · rintro ⟨⟨⟨hp2, hp1, _, _⟩, hfR_le⟩, _, hfL_le⟩
          change fR p ≤ 0 at hfR_le
          change fL p ≤ 0 at hfL_le
          exact ⟨hp2, hp1, by dsimp [fR] at hfR_le; linarith, by dsimp [fL] at hfL_le; linarith⟩
      rw [hW_eq]
      exact (hfR_cont.preimage_isClosed_of_isClosed hA_closed isClosed_Iic).inter
        (hfL_cont.preimage_isClosed_of_isClosed hA_closed isClosed_Iic)

    have hBbot_closed : IsClosed B_bot := by
      set rb0 : ℝ := min m_B (1 / 4)
      have hrb0_pos : 0 < rb0 := lt_min hmB_pos (by norm_num)
      set D_bot : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ rb0 ^ 2}
      set A_bot : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ (rb0 / 2) ^ 2 ≤ p.1 ^ 2 + (p.2 + 1) ^ 2}
      set fb : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + (p.2 + 1) ^ 2 - R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2
      have hD_closed : IsClosed D_bot :=
        isClosed_le ((continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)) continuous_const
      have hA_closed : IsClosed A_bot :=
        (isClosed_le continuous_snd continuous_const).inter
          (isClosed_le continuous_const ((continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)))
      have hfb_cont : ContinuousOn fb A_bot := by
        refine ((continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)).continuousOn.sub
          ((hRb_pa_cont.comp ((continuous_snd.add continuous_const).prodMk continuous_fst.neg).continuousOn ?_).pow 2)
        intro p hp h0
        have h01 : p.2 + 1 = 0 := congrArg Prod.fst h0
        have h02 : -p.1 = 0 := congrArg Prod.snd h0
        have hp1 : p.1 = 0 := by linarith
        have hsq0 : p.1 ^ 2 + (p.2 + 1) ^ 2 = 0 := by rw [hp1, h01]; norm_num
        nlinarith [hp.2, sq_pos_of_pos (half_pos hrb0_pos)]
      have hB_eq : B_bot = D_bot ∪ (A_bot ∩ fb ⁻¹' Set.Iic 0) := by
        ext p
        constructor
        · rintro ⟨hp2, hrb⟩
          by_cases hd : p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ rb0 ^ 2
          · exact Or.inl hd
          · right
            refine ⟨⟨hp2, by nlinarith [hrb0_pos]⟩, show fb p ≤ 0 by dsimp [fb]; linarith⟩
        · rintro (hd | ⟨⟨hp2, _⟩, hfb⟩)
          · change p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ rb0 ^ 2 at hd
            have hrb0_14 : rb0 ≤ 1 / 4 := min_le_right _ _
            have hrb0_m : rb0 ≤ m_B := min_le_left _ _
            have hp2_le : p.2 ≤ -3 / 4 := by
              have : (p.2 + 1) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith [sq_nonneg p.1, hrb0_pos]
              nlinarith [sq_nonneg (p.2 + 1 + 1 / 4)]
            have hm_le := hmB_le (polarAngle (p.2 + 1, -p.1))
            exact ⟨hp2_le, by nlinarith [hrb0_pos, hmB_pos]⟩
          · change fb p ≤ 0 at hfb
            exact ⟨hp2, by dsimp [fb] at hfb; linarith⟩
      rw [hB_eq]
      exact hD_closed.union (hfb_cont.preimage_isClosed_of_isClosed hA_closed isClosed_Iic)

    have hBtop_closed : IsClosed B_top := by
      rw [hBtop_eq_neg]
      exact hBbot_closed.preimage continuous_neg
    have hΩ_closed : IsClosed Ω := (hW_closed.union hBbot_closed).union hBtop_closed

    have hwaist_sep_R : ∀ p : ℝ × ℝ, -1 / 16 < p.1 →
        R_L (polarAngle (p.1 + 1, p.2)) ^ 2 < (p.1 + 1) ^ 2 + p.2 ^ 2 := by
      intro p hp1
      set z : ℝ × ℝ := (p.1 + 1, p.2)
      have hz1 : 15 / 16 < z.1 := by dsimp [z]; linarith
      have hz_ne : z ≠ (0, 0) := by intro h0; rw [h0] at hz1; norm_num at hz1
      obtain ⟨hr_pos, hr_sq, hrc, _⟩ := polar_reconstruct hz_ne
      have hcos_pos : 0 < Real.cos (polarAngle z) :=
        (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
      have hx_lt := hRL_x (polarAngle z) (le_of_lt hcos_pos)
      rw [abs_mul, abs_of_pos (hRL_pos _), abs_of_pos hcos_pos] at hx_lt
      have hRL_lt : R_L (polarAngle z) < polarRadius z := by nlinarith
      change R_L (polarAngle z) ^ 2 < z.1 ^ 2 + z.2 ^ 2
      rw [← hr_sq]
      nlinarith [hRL_pos (polarAngle z)]

    have hwaist_sep_L : ∀ p : ℝ × ℝ, p.1 < 1 / 16 →
        R_R (polarAngle (p.1 - 1, p.2)) ^ 2 < (p.1 - 1) ^ 2 + p.2 ^ 2 := by
      intro p hp1
      set z : ℝ × ℝ := (p.1 - 1, p.2)
      have hz1 : z.1 < -15 / 16 := by dsimp [z]; linarith
      have hz_ne : z ≠ (0, 0) := by intro h0; rw [h0] at hz1; norm_num at hz1
      obtain ⟨hr_pos, hr_sq, hrc, _⟩ := polar_reconstruct hz_ne
      have hcos_neg : Real.cos (polarAngle z) < 0 := by
        by_contra hge
        nlinarith [hr_pos, le_of_not_gt hge]
      have hx_lt := hRR_x (polarAngle z) (le_of_lt hcos_neg)
      rw [abs_mul, abs_of_pos (hRR_pos _), abs_of_neg hcos_neg] at hx_lt
      have hRR_lt : R_R (polarAngle z) < polarRadius z := by nlinarith
      change R_R (polarAngle z) ^ 2 < z.1 ^ 2 + z.2 ^ 2
      rw [← hr_sq]
      nlinarith [hRR_pos (polarAngle z)]

    have h3pi2_cos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 * Real.pi / 2 : ℝ) = -(Real.pi / 2) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_two]
    have h3pi2_sin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = -(Real.pi / 2) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hRR_pi2 : R_R (Real.pi / 2) = 3 / 4 := by
      rw [hRR_cap (Real.pi / 2) (by simp) (by simp; norm_num)]; norm_num
    have hRR_3pi2 : R_R (3 * Real.pi / 2) = 3 / 4 := by
      rw [hRR_cap (3 * Real.pi / 2) (by rw [h3pi2_cos]) (by rw [h3pi2_sin]; norm_num), h3pi2_sin]
      norm_num
    have hRL_pi2 : R_L (Real.pi / 2) = 3 / 4 := by
      rw [hRL_cap (Real.pi / 2) (by simp) (by simp; norm_num)]; norm_num
    have hRL_neg_pi2 : R_L (-(Real.pi / 2)) = 3 / 4 := by
      rw [hRL_cap (-(Real.pi / 2)) (by simp) (by simp; norm_num)]; norm_num

    let γ1 : ℝ → ℝ × ℝ := fun φ => (1 + R_R φ * Real.cos φ, R_R φ * Real.sin φ)
    let γ2 : ℝ → ℝ × ℝ := fun ψ => (-R_bulb ψ * Real.sin ψ, -1 + R_bulb ψ * Real.cos ψ)
    let γ3 : ℝ → ℝ × ℝ := fun φ => (-1 + R_L φ * Real.cos φ, R_L φ * Real.sin φ)
    let γ4 : ℝ → ℝ × ℝ := fun ψ => (R_bulb ψ * Real.sin ψ, 1 - R_bulb ψ * Real.cos ψ)
    set Γ1 : Set (ℝ × ℝ) := γ1 '' Set.Icc (Real.pi / 2) (3 * Real.pi / 2)
    set Γ2 : Set (ℝ × ℝ) := γ2 '' Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4)
    set Γ3 : Set (ℝ × ℝ) := γ3 '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
    set Γ4 : Set (ℝ × ℝ) := γ4 '' Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4)

    have hatan4_pos : 0 < Real.arctan 4 := by
      simpa using arctan_strictMono (by norm_num : (0 : ℝ) < 4)
    have hatan4_lt : Real.arctan 4 < Real.pi / 2 := Real.arctan_lt_pi_div_two 4

    have hΓ1_sub : Γ1 ⊆ frontier Ω := by
      rintro _ ⟨φ, hφ, rfl⟩
      have hcos_le : Real.cos φ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hφ.1 (by linarith [hφ.2])
      have hx_lt : |R_R φ * Real.cos φ| < 15 / 16 := hRR_x φ hcos_le
      have hy_le : |R_R φ * Real.sin φ| ≤ 3 / 4 := (h_vert φ).1
      have hq_in_W : γ1 φ ∈ W := by
        refine ⟨hy_le, ?_, ?_, ?_⟩
        · rw [abs_le]
          have h1 := neg_abs_le (R_R φ * Real.cos φ)
          have h2 : R_R φ * Real.cos φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hRR_pos φ)) hcos_le
          exact ⟨by dsimp [γ1]; linarith, by dsimp [γ1]; linarith⟩
        · dsimp [γ1]
          have hsub : 1 + R_R φ * Real.cos φ - 1 = R_R φ * Real.cos φ := by ring
          rw [hsub, periodic_polarAngle_of_pos hRR_per (hRR_pos φ)]
          calc R_R φ ^ 2 = R_R φ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
                rw [Real.cos_sq_add_sin_sq, mul_one]
            _ = (R_R φ * Real.cos φ) ^ 2 + (R_R φ * Real.sin φ) ^ 2 := by ring
            _ ≤ _ := le_rfl
        · exact le_of_lt (hwaist_sep_R (γ1 φ) (by dsimp [γ1]; linarith [neg_abs_le (R_R φ * Real.cos φ)]))
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure (Or.inl (Or.inl hq_in_W)), Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
      have hRRp : 0 < R_R φ := hRR_pos φ
      have hden_pos : 0 < 2 * (R_R φ + 1) := by linarith
      set lam : ℝ := max (1 / 2) (1 - ε / (2 * (R_R φ + 1)))
      have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hlam_lt1 : lam < 1 := by
        apply max_lt (by norm_num)
        have : 0 < ε / (2 * (R_R φ + 1)) := div_pos hε hden_pos
        linarith
      let q' : ℝ × ℝ := (1 + lam * R_R φ * Real.cos φ, lam * R_R φ * Real.sin φ)
      refine ⟨q', ?_, ?_⟩
      · intro hq'_in
        rcases hq'_in with ((hq'W | hq'Bbot) | hq'Btop)
        · have hsub : q'.1 - 1 = lam * R_R φ * Real.cos φ := by dsimp [q']; ring
          have hpa : R_R (polarAngle (q'.1 - 1, q'.2)) = R_R φ := by
            rw [hsub]
            change R_R (polarAngle ((lam * R_R φ) * Real.cos φ, (lam * R_R φ) * Real.sin φ)) = R_R φ
            exact periodic_polarAngle_of_pos hRR_per (mul_pos hlam_pos hRRp)
          have hsq : (q'.1 - 1) ^ 2 + q'.2 ^ 2 = (lam * R_R φ) ^ 2 := by
            rw [hsub]; dsimp [q']
            calc (lam * R_R φ * Real.cos φ) ^ 2 + (lam * R_R φ * Real.sin φ) ^ 2
              _ = (lam * R_R φ) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
              _ = (lam * R_R φ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have hr_le := hq'W.2.2.1
          rw [hpa, hsq] at hr_le
          have hlam_sq : lam ^ 2 < 1 := by nlinarith
          nlinarith [sq_pos_of_pos hRRp]
        · have hy' : |q'.2| < 3 / 4 := by
            dsimp [q']
            rw [show lam * R_R φ * Real.sin φ = lam * (R_R φ * Real.sin φ) by ring,
              abs_mul, abs_of_pos hlam_pos]
            nlinarith [abs_nonneg (R_R φ * Real.sin φ)]
          linarith [(abs_lt.mp hy').1, hq'Bbot.1]
        · have hy' : |q'.2| < 3 / 4 := by
            dsimp [q']
            rw [show lam * R_R φ * Real.sin φ = lam * (R_R φ * Real.sin φ) by ring,
              abs_mul, abs_of_pos hlam_pos]
            nlinarith [abs_nonneg (R_R φ * Real.sin φ)]
          linarith [(abs_lt.mp hy').2, hq'Btop.1]
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1mlam : 1 - lam ≤ ε / (2 * (R_R φ + 1)) := by
          have : 1 - ε / (2 * (R_R φ + 1)) ≤ lam := le_max_right _ _
          linarith
        have hstep : (1 - lam) * R_R φ < ε := by
          calc (1 - lam) * R_R φ ≤ (ε / (2 * (R_R φ + 1))) * R_R φ :=
                mul_le_mul_of_nonneg_right h1mlam (le_of_lt hRRp)
            _ < (ε / (2 * (R_R φ + 1))) * (2 * (R_R φ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
            _ = ε := div_mul_cancel₀ ε (ne_of_gt hden_pos)
        have h1m_pos : 0 < (1 - lam) * R_R φ := mul_pos (by linarith) hRRp
        apply max_lt
        · dsimp [γ1, q']
          rw [show (1 + R_R φ * Real.cos φ) - (1 + lam * R_R φ * Real.cos φ) =
            ((1 - lam) * R_R φ) * Real.cos φ by ring,
            abs_mul, abs_of_pos h1m_pos]
          calc (1 - lam) * R_R φ * |Real.cos φ| ≤ (1 - lam) * R_R φ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (le_of_lt h1m_pos)
            _ = (1 - lam) * R_R φ := mul_one _
            _ < ε := hstep
        · dsimp [γ1, q']
          rw [show R_R φ * Real.sin φ - lam * R_R φ * Real.sin φ =
            ((1 - lam) * R_R φ) * Real.sin φ by ring,
            abs_mul, abs_of_pos h1m_pos]
          calc (1 - lam) * R_R φ * |Real.sin φ| ≤ (1 - lam) * R_R φ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (le_of_lt h1m_pos)
            _ = (1 - lam) * R_R φ := mul_one _
            _ < ε := hstep

    have hΓ3_sub : Γ3 ⊆ frontier Ω := by
      rintro _ ⟨φ, hφ, rfl⟩
      have hcos_nn : 0 ≤ Real.cos φ := cos_nonneg_of_abs_le_pi_div_two hφ.1 hφ.2
      have hx_lt : |R_L φ * Real.cos φ| < 15 / 16 := hRL_x φ hcos_nn
      have hy_le : |R_L φ * Real.sin φ| ≤ 3 / 4 := (h_vert φ).2
      have hq_in_W : γ3 φ ∈ W := by
        refine ⟨hy_le, ?_, ?_, ?_⟩
        · rw [abs_le]
          have h1 := le_abs_self (R_L φ * Real.cos φ)
          have h2 : 0 ≤ R_L φ * Real.cos φ := mul_nonneg (le_of_lt (hRL_pos φ)) hcos_nn
          exact ⟨by dsimp [γ3]; linarith, by dsimp [γ3]; linarith⟩
        · exact le_of_lt (hwaist_sep_L (γ3 φ) (by dsimp [γ3]; linarith [le_abs_self (R_L φ * Real.cos φ)]))
        · dsimp [γ3]
          have hadd : -1 + R_L φ * Real.cos φ + 1 = R_L φ * Real.cos φ := by ring
          rw [hadd, periodic_polarAngle_of_pos hRL_per (hRL_pos φ)]
          calc R_L φ ^ 2 = R_L φ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
                rw [Real.cos_sq_add_sin_sq, mul_one]
            _ = (R_L φ * Real.cos φ) ^ 2 + (R_L φ * Real.sin φ) ^ 2 := by ring
            _ ≤ _ := le_rfl
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure (Or.inl (Or.inl hq_in_W)), Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
      have hRLp : 0 < R_L φ := hRL_pos φ
      have hden_pos : 0 < 2 * (R_L φ + 1) := by linarith
      set lam : ℝ := max (1 / 2) (1 - ε / (2 * (R_L φ + 1)))
      have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hlam_lt1 : lam < 1 := by
        apply max_lt (by norm_num)
        have : 0 < ε / (2 * (R_L φ + 1)) := div_pos hε hden_pos
        linarith
      let q' : ℝ × ℝ := (-1 + lam * R_L φ * Real.cos φ, lam * R_L φ * Real.sin φ)
      refine ⟨q', ?_, ?_⟩
      · intro hq'_in
        rcases hq'_in with ((hq'W | hq'Bbot) | hq'Btop)
        · have hadd : q'.1 + 1 = lam * R_L φ * Real.cos φ := by dsimp [q']; ring
          have hpa : R_L (polarAngle (q'.1 + 1, q'.2)) = R_L φ := by
            rw [hadd]
            change R_L (polarAngle ((lam * R_L φ) * Real.cos φ, (lam * R_L φ) * Real.sin φ)) = R_L φ
            exact periodic_polarAngle_of_pos hRL_per (mul_pos hlam_pos hRLp)
          have hsq : (q'.1 + 1) ^ 2 + q'.2 ^ 2 = (lam * R_L φ) ^ 2 := by
            rw [hadd]; dsimp [q']
            calc (lam * R_L φ * Real.cos φ) ^ 2 + (lam * R_L φ * Real.sin φ) ^ 2
              _ = (lam * R_L φ) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
              _ = (lam * R_L φ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have hr_le := hq'W.2.2.2
          rw [hpa, hsq] at hr_le
          have hlam_sq : lam ^ 2 < 1 := by nlinarith
          nlinarith [sq_pos_of_pos hRLp]
        · have hy' : |q'.2| < 3 / 4 := by
            dsimp [q']
            rw [show lam * R_L φ * Real.sin φ = lam * (R_L φ * Real.sin φ) by ring,
              abs_mul, abs_of_pos hlam_pos]
            nlinarith [abs_nonneg (R_L φ * Real.sin φ)]
          linarith [(abs_lt.mp hy').1, hq'Bbot.1]
        · have hy' : |q'.2| < 3 / 4 := by
            dsimp [q']
            rw [show lam * R_L φ * Real.sin φ = lam * (R_L φ * Real.sin φ) by ring,
              abs_mul, abs_of_pos hlam_pos]
            nlinarith [abs_nonneg (R_L φ * Real.sin φ)]
          linarith [(abs_lt.mp hy').2, hq'Btop.1]
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1mlam : 1 - lam ≤ ε / (2 * (R_L φ + 1)) := by
          have : 1 - ε / (2 * (R_L φ + 1)) ≤ lam := le_max_right _ _
          linarith
        have hstep : (1 - lam) * R_L φ < ε := by
          calc (1 - lam) * R_L φ ≤ (ε / (2 * (R_L φ + 1))) * R_L φ :=
                mul_le_mul_of_nonneg_right h1mlam (le_of_lt hRLp)
            _ < (ε / (2 * (R_L φ + 1))) * (2 * (R_L φ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
            _ = ε := div_mul_cancel₀ ε (ne_of_gt hden_pos)
        have h1m_pos : 0 < (1 - lam) * R_L φ := mul_pos (by linarith) hRLp
        apply max_lt
        · dsimp [γ3, q']
          rw [show (-1 + R_L φ * Real.cos φ) - (-1 + lam * R_L φ * Real.cos φ) =
            ((1 - lam) * R_L φ) * Real.cos φ by ring,
            abs_mul, abs_of_pos h1m_pos]
          calc (1 - lam) * R_L φ * |Real.cos φ| ≤ (1 - lam) * R_L φ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (le_of_lt h1m_pos)
            _ < ε := by linarith
        · dsimp [γ3, q']
          rw [show R_L φ * Real.sin φ - lam * R_L φ * Real.sin φ =
            ((1 - lam) * R_L φ) * Real.sin φ by ring,
            abs_mul, abs_of_pos h1m_pos]
          calc (1 - lam) * R_L φ * |Real.sin φ| ≤ (1 - lam) * R_L φ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (le_of_lt h1m_pos)
            _ < ε := by linarith

    have h_bulb_arc_slope : ∀ ψ ∈ Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4),
        0 < Real.cos ψ → 4 * Real.cos ψ ≤ |Real.sin ψ| := by
      intro ψ hψ hcos_pos
      have hnot_mid : ¬ (Real.pi / 2 ≤ ψ ∧ ψ ≤ 3 * Real.pi / 2) := by
        rintro ⟨h1, h2⟩
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)]
      have h_cases : ψ < Real.pi / 2 ∨ 3 * Real.pi / 2 < ψ := by
        by_contra h; exact hnot_mid ⟨le_of_not_gt (fun hlt => h (Or.inl hlt)),
          le_of_not_gt (fun hgt => h (Or.inr hgt))⟩
      rcases h_cases with hlt | hgt
      · have hmem1 : Real.arctan 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨Real.neg_pi_div_two_lt_arctan 4, hatan4_lt⟩
        have hmem2 : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hψ.1, hatan4_pos], hlt⟩
        have htan : 4 ≤ Real.tan ψ := by
          simpa [tan_arctan_eq] using Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 hψ.1
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos] at htan
        exact htan.trans (le_abs_self _)
      · set α := 2 * Real.pi - ψ
        have hα_ge : Real.arctan 4 ≤ α := by dsimp [α]; linarith [hψ.2]
        have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith [hgt]
        have hmem1 : Real.arctan 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨Real.neg_pi_div_two_lt_arctan 4, hatan4_lt⟩
        have hmem2 : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hα_ge, hatan4_pos], hα_lt⟩
        have htan : 4 ≤ Real.tan α := by
          simpa [tan_arctan_eq] using Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 hα_ge
        have hcos_α : Real.cos α = Real.cos ψ := by
          dsimp [α]
          rw [show 2 * Real.pi - ψ = -ψ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
        have hsin_α : Real.sin α = -Real.sin ψ := by
          dsimp [α]
          rw [show 2 * Real.pi - ψ = -ψ + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
        rw [Real.tan_eq_sin_div_cos, hcos_α, hsin_α, le_div_iff₀ hcos_pos] at htan
        exact htan.trans (neg_le_abs _)

    have h_corner_1_neg : ((1 : ℝ), (-3 / 4 : ℝ)) = γ1 (3 * Real.pi / 2) := by
      dsimp [γ1]; rw [hRR_3pi2, h3pi2_cos, h3pi2_sin]; ext <;> norm_num
    have h_corner_1_pos : ((1 : ℝ), (3 / 4 : ℝ)) = γ1 (Real.pi / 2) := by
      dsimp [γ1]; rw [hRR_pi2, Real.cos_pi_div_two, Real.sin_pi_div_two]; ext <;> norm_num
    have h_corner_m1_neg : ((-1 : ℝ), (-3 / 4 : ℝ)) = γ3 (-(Real.pi / 2)) := by
      dsimp [γ3]; rw [hRL_neg_pi2, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ext <;> norm_num
    have h_corner_m1_pos : ((-1 : ℝ), (3 / 4 : ℝ)) = γ3 (Real.pi / 2) := by
      dsimp [γ3]; rw [hRL_pi2, Real.cos_pi_div_two, Real.sin_pi_div_two]; ext <;> norm_num

    have h_atan4_vals : R_bulb (Real.arctan 4) * Real.cos (Real.arctan 4) = 1 / 4 ∧
        R_bulb (Real.arctan 4) * Real.sin (Real.arctan 4) = 1 := by
      have hc : 0 < Real.cos (Real.arctan 4) := by
        rw [Real.cos_arctan]; positivity
      have htan := tan_arctan_eq 4
      rw [Real.tan_eq_sin_div_cos, div_eq_iff (ne_of_gt hc)] at htan
      have hs_abs : |Real.sin (Real.arctan 4)| ≤ (9 / 2) * Real.cos (Real.arctan 4) := by
        rw [htan, abs_of_pos (by linarith : 0 < 4 * Real.cos (Real.arctan 4))]; linarith
      have hRb := hRb_flat (Real.arctan 4) hc hs_abs
      refine ⟨by rw [hRb]; field_simp [ne_of_gt hc], ?_⟩
      rw [hRb, htan]; field_simp [ne_of_gt hc]

    have h_2pi_atan4_vals :
        R_bulb (2 * Real.pi - Real.arctan 4) * Real.cos (2 * Real.pi - Real.arctan 4) = 1 / 4 ∧
        R_bulb (2 * Real.pi - Real.arctan 4) * Real.sin (2 * Real.pi - Real.arctan 4) = -1 := by
      set ψ₁ := 2 * Real.pi - Real.arctan 4
      have hcos1 : Real.cos ψ₁ = Real.cos (Real.arctan 4) := by
        dsimp [ψ₁]; rw [show 2 * Real.pi - Real.arctan 4 = -Real.arctan 4 + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_neg]
      have hsin1 : Real.sin ψ₁ = -Real.sin (Real.arctan 4) := by
        dsimp [ψ₁]; rw [show 2 * Real.pi - Real.arctan 4 = -Real.arctan 4 + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_neg]
      have hc : 0 < Real.cos ψ₁ := by rw [hcos1, Real.cos_arctan]; positivity
      have htan := tan_arctan_eq 4
      rw [Real.tan_eq_sin_div_cos, div_eq_iff (by rw [← hcos1]; exact ne_of_gt hc)] at htan
      have hs_abs : |Real.sin ψ₁| ≤ (9 / 2) * Real.cos ψ₁ := by
        rw [hsin1, abs_neg, htan, hcos1, abs_of_pos (by linarith)]; linarith
      have hRb := hRb_flat ψ₁ hc hs_abs
      refine ⟨by rw [hRb]; field_simp [ne_of_gt hc], ?_⟩
      rw [hRb, hsin1, htan, ← hcos1]; field_simp [ne_of_gt hc]

    have hΓ2_sub : Γ2 ⊆ frontier Ω := by
      rintro _ ⟨ψ, hψ, rfl⟩
      have hRbp : 0 < R_bulb ψ := hRb_pos ψ
      have hden_pos : 0 < 2 * (R_bulb ψ + 1) := by linarith
      have hy_le : (γ2 ψ).2 ≤ -3 / 4 := hRb_hi ψ
      have hq_in_Bbot : γ2 ψ ∈ B_bot := by
        refine ⟨hy_le, ?_⟩
        dsimp [γ2]
        have h1 : -1 + R_bulb ψ * Real.cos ψ + 1 = R_bulb ψ * Real.cos ψ := by ring
        have h2 : -(-R_bulb ψ * Real.sin ψ) = R_bulb ψ * Real.sin ψ := by ring
        rw [h1, h2, periodic_polarAngle_of_pos hRb_per hRbp]
        calc (-R_bulb ψ * Real.sin ψ) ^ 2 + (R_bulb ψ * Real.cos ψ) ^ 2
          _ = R_bulb ψ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
          _ = R_bulb ψ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          _ ≤ _ := le_rfl
      rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
      · rw [frontier_eq_closure_inter_closure]
        refine ⟨subset_closure (Or.inl (Or.inr hq_in_Bbot)), Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
        set gap : ℝ := min ε (-3 / 4 - (γ2 ψ).2)
        have hgap_pos : 0 < gap := lt_min hε (by linarith)
        set lam : ℝ := 1 + gap / (2 * (R_bulb ψ + 1))
        have hlam_gt1 : 1 < lam := by
          have : 0 < gap / (2 * (R_bulb ψ + 1)) := div_pos hgap_pos hden_pos
          dsimp [lam]; linarith
        have hlam_pos : 0 < lam := by linarith
        have hstep : (lam - 1) * R_bulb ψ < gap := by
          calc (lam - 1) * R_bulb ψ = (gap / (2 * (R_bulb ψ + 1))) * R_bulb ψ := by dsimp [lam]; ring
            _ < (gap / (2 * (R_bulb ψ + 1))) * (2 * (R_bulb ψ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith) (div_pos hgap_pos hden_pos)
            _ = gap := div_mul_cancel₀ gap (ne_of_gt hden_pos)
        have hlm1_pos : 0 < (lam - 1) * R_bulb ψ := mul_pos (by linarith) hRbp
        let q' : ℝ × ℝ := (-lam * R_bulb ψ * Real.sin ψ, -1 + lam * R_bulb ψ * Real.cos ψ)
        have hy'_diff : |q'.2 - (γ2 ψ).2| < gap := by
          dsimp [q', γ2]
          rw [show (-1 + lam * R_bulb ψ * Real.cos ψ) - (-1 + R_bulb ψ * Real.cos ψ) =
            ((lam - 1) * R_bulb ψ) * Real.cos ψ by ring,
            abs_mul, abs_of_pos hlm1_pos]
          calc (lam - 1) * R_bulb ψ * |Real.cos ψ| ≤ (lam - 1) * R_bulb ψ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ψ) (le_of_lt hlm1_pos)
            _ < gap := by linarith
        have hq'2_lt : q'.2 < -3 / 4 := by
          have h1 := (abs_lt.mp hy'_diff).2
          have h2 : gap ≤ -3 / 4 - (γ2 ψ).2 := min_le_right _ _
          linarith
        refine ⟨q', ?_, ?_⟩
        · intro hq'_in
          rcases hq'_in with ((hq'W | hq'Bbot) | hq'Btop)
          · linarith [(abs_le.mp hq'W.1).1, hq'2_lt]
          · have h1 : q'.2 + 1 = (lam * R_bulb ψ) * Real.cos ψ := by dsimp [q']; ring
            have h2 : -q'.1 = (lam * R_bulb ψ) * Real.sin ψ := by dsimp [q']; ring
            have hpa : R_bulb (polarAngle (q'.2 + 1, -q'.1)) = R_bulb ψ := by
              rw [h1, h2]
              exact periodic_polarAngle_of_pos hRb_per (mul_pos hlam_pos hRbp)
            have hsq : q'.1 ^ 2 + (q'.2 + 1) ^ 2 = (lam * R_bulb ψ) ^ 2 := by
              rw [h1]; dsimp [q']
              calc (-lam * R_bulb ψ * Real.sin ψ) ^ 2 + (lam * R_bulb ψ * Real.cos ψ) ^ 2
                _ = (lam * R_bulb ψ) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
                _ = (lam * R_bulb ψ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hr_le := hq'Bbot.2
            rw [hpa, hsq] at hr_le
            have hlam_sq : 1 < lam ^ 2 := by nlinarith
            nlinarith [sq_pos_of_pos hRbp]
          · linarith [hq'Btop.1, hq'2_lt]
        · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          apply max_lt
          · dsimp [γ2, q']
            rw [show -R_bulb ψ * Real.sin ψ - (-lam * R_bulb ψ * Real.sin ψ) =
              ((lam - 1) * R_bulb ψ) * Real.sin ψ by ring,
              abs_mul, abs_of_pos hlm1_pos]
            calc (lam - 1) * R_bulb ψ * |Real.sin ψ| ≤ (lam - 1) * R_bulb ψ * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) (le_of_lt hlm1_pos)
              _ < gap := by linarith
              _ ≤ ε := min_le_left _ _
          · rw [abs_sub_comm]
            exact hy'_diff.trans_le (min_le_left _ _)
      · have hrcos : R_bulb ψ * Real.cos ψ = 1 / 4 := by dsimp [γ2] at hy_eq; linarith
        have hcos_pos : 0 < Real.cos ψ :=
          (mul_pos_iff_of_pos_left (hRb_pos ψ)).mp (by linarith)
        have hslope := h_bulb_arc_slope ψ hψ hcos_pos
        have hx_ge1 : 1 ≤ |(γ2 ψ).1| := by
          dsimp [γ2]
          rw [abs_mul, abs_neg, abs_of_pos (hRb_pos ψ)]
          nlinarith [hRb_pos ψ]
        rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
        · rw [frontier_eq_closure_inter_closure]
          refine ⟨subset_closure (Or.inl (Or.inr hq_in_Bbot)), Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
          set δ : ℝ := min (ε / 2) (1 / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
          have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
          let q' : ℝ × ℝ := ((γ2 ψ).1, -3 / 4 + δ)
          refine ⟨q', ?_, ?_⟩
          · intro hq'_in
            rcases hq'_in with ((hq'W | hq'Bbot) | hq'Btop)
            · have : |(γ2 ψ).1| ≤ 1 := hq'W.2.1; linarith
            · dsimp [q'] at hq'Bbot; linarith [hq'Bbot.1]
            · dsimp [q'] at hq'Btop; linarith [hq'Btop.1]
          · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            apply max_lt
            · dsimp [q']; simp [hε]
            · dsimp [q']; rw [hy_eq, show -3 / 4 - (-3 / 4 + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
              linarith [min_le_left (ε / 2) (1 / 2)]
        · rcases eq_or_eq_neg_of_abs_eq hx_eq1.symm with hx1 | hxm1
          · have hpt : γ2 ψ = (1, -3 / 4) := Prod.ext hx1 hy_eq
            rw [hpt, h_corner_1_neg]
            exact hΓ1_sub ⟨3 * Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩
          · have hpt : γ2 ψ = (-1, -3 / 4) := Prod.ext hxm1 hy_eq
            rw [hpt, h_corner_m1_neg]
            exact hΓ3_sub ⟨-(Real.pi / 2), ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩

    have hΓ4_sub : Γ4 ⊆ frontier Ω := by
      rintro _ ⟨ψ, hψ, rfl⟩
      have hRbp : 0 < R_bulb ψ := hRb_pos ψ
      have hden_pos : 0 < 2 * (R_bulb ψ + 1) := by linarith
      have hy_ge : 3 / 4 ≤ (γ4 ψ).2 := by dsimp [γ4]; linarith [hRb_hi ψ]
      have hq_in_Btop : γ4 ψ ∈ B_top := by
        refine ⟨hy_ge, ?_⟩
        dsimp [γ4]
        have h1 : 1 - (1 - R_bulb ψ * Real.cos ψ) = R_bulb ψ * Real.cos ψ := by ring
        have h2 : (1 - R_bulb ψ * Real.cos ψ) - 1 = -R_bulb ψ * Real.cos ψ := by ring
        rw [h1, h2, periodic_polarAngle_of_pos hRb_per hRbp]
        calc (R_bulb ψ * Real.sin ψ) ^ 2 + (-R_bulb ψ * Real.cos ψ) ^ 2
          _ = R_bulb ψ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
          _ = R_bulb ψ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          _ ≤ _ := le_rfl
      rcases lt_or_eq_of_le hy_ge with hy_gt | hy_eq
      · rw [frontier_eq_closure_inter_closure]
        refine ⟨subset_closure (Or.inr hq_in_Btop), Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
        set gap : ℝ := min ε ((γ4 ψ).2 - 3 / 4)
        have hgap_pos : 0 < gap := lt_min hε (by linarith)
        set lam : ℝ := 1 + gap / (2 * (R_bulb ψ + 1))
        have hlam_gt1 : 1 < lam := by
          have : 0 < gap / (2 * (R_bulb ψ + 1)) := div_pos hgap_pos hden_pos
          dsimp [lam]; linarith
        have hlam_pos : 0 < lam := by linarith
        have hstep : (lam - 1) * R_bulb ψ < gap := by
          calc (lam - 1) * R_bulb ψ = (gap / (2 * (R_bulb ψ + 1))) * R_bulb ψ := by dsimp [lam]; ring
            _ < (gap / (2 * (R_bulb ψ + 1))) * (2 * (R_bulb ψ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith) (div_pos hgap_pos hden_pos)
            _ = gap := div_mul_cancel₀ gap (ne_of_gt hden_pos)
        have hlm1_pos : 0 < (lam - 1) * R_bulb ψ := mul_pos (by linarith) hRbp
        let q' : ℝ × ℝ := (lam * R_bulb ψ * Real.sin ψ, 1 - lam * R_bulb ψ * Real.cos ψ)
        have hy'_diff : |(γ4 ψ).2 - q'.2| < gap := by
          dsimp [q', γ4]
          rw [show (1 - R_bulb ψ * Real.cos ψ) - (1 - lam * R_bulb ψ * Real.cos ψ) =
            ((lam - 1) * R_bulb ψ) * Real.cos ψ by ring,
            abs_mul, abs_of_pos hlm1_pos]
          calc (lam - 1) * R_bulb ψ * |Real.cos ψ| ≤ (lam - 1) * R_bulb ψ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ψ) (le_of_lt hlm1_pos)
            _ < gap := by linarith
        have hq'2_gt : 3 / 4 < q'.2 := by
          have h1 := (abs_lt.mp hy'_diff).2
          have h2 : gap ≤ (γ4 ψ).2 - 3 / 4 := min_le_right _ _
          linarith
        refine ⟨q', ?_, ?_⟩
        · intro hq'_in
          rcases hq'_in with ((hq'W | hq'Bbot) | hq'Btop)
          · linarith [(abs_le.mp hq'W.1).2, hq'2_gt]
          · linarith [hq'Bbot.1, hq'2_gt]
          · have h1 : 1 - q'.2 = (lam * R_bulb ψ) * Real.cos ψ := by dsimp [q']; ring
            have h2 : q'.1 = (lam * R_bulb ψ) * Real.sin ψ := by dsimp [q']
            have hpa : R_bulb (polarAngle (1 - q'.2, q'.1)) = R_bulb ψ := by
              rw [h1, h2]
              exact periodic_polarAngle_of_pos hRb_per (mul_pos hlam_pos hRbp)
            have hsq : q'.1 ^ 2 + (q'.2 - 1) ^ 2 = (lam * R_bulb ψ) ^ 2 := by
              dsimp [q']
              calc (lam * R_bulb ψ * Real.sin ψ) ^ 2 + (1 - lam * R_bulb ψ * Real.cos ψ - 1) ^ 2
                _ = (lam * R_bulb ψ) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
                _ = (lam * R_bulb ψ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hr_le := hq'Btop.2
            rw [hpa, hsq] at hr_le
            have hlam_sq : 1 < lam ^ 2 := by nlinarith
            nlinarith [sq_pos_of_pos hRbp]
        · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          apply max_lt
          · dsimp [γ4, q']
            rw [show R_bulb ψ * Real.sin ψ - lam * R_bulb ψ * Real.sin ψ =
              -((lam - 1) * R_bulb ψ) * Real.sin ψ by ring,
              abs_mul, abs_neg, abs_of_pos hlm1_pos]
            calc (lam - 1) * R_bulb ψ * |Real.sin ψ| ≤ (lam - 1) * R_bulb ψ * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) (le_of_lt hlm1_pos)
              _ < gap := by linarith
              _ ≤ ε := min_le_left _ _
          · exact hy'_diff.trans_le (min_le_left _ _)
      · have hrcos : R_bulb ψ * Real.cos ψ = 1 / 4 := by dsimp [γ4] at hy_eq; linarith
        have hcos_pos : 0 < Real.cos ψ :=
          (mul_pos_iff_of_pos_left (hRb_pos ψ)).mp (by linarith)
        have hslope := h_bulb_arc_slope ψ hψ hcos_pos
        have hx_ge1 : 1 ≤ |(γ4 ψ).1| := by
          dsimp [γ4]
          rw [abs_mul, abs_of_pos (hRb_pos ψ)]
          nlinarith [hRb_pos ψ]
        rcases lt_or_eq_of_le hx_ge1 with hx_gt1 | hx_eq1
        · rw [frontier_eq_closure_inter_closure]
          refine ⟨subset_closure (Or.inr hq_in_Btop), Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
          set δ : ℝ := min (ε / 2) (1 / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
          have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
          let q' : ℝ × ℝ := ((γ4 ψ).1, 3 / 4 - δ)
          refine ⟨q', ?_, ?_⟩
          · intro hq'_in
            rcases hq'_in with ((hq'W | hq'Bbot) | hq'Btop)
            · have : |(γ4 ψ).1| ≤ 1 := hq'W.2.1; linarith
            · dsimp [q'] at hq'Bbot; linarith [hq'Bbot.1]
            · dsimp [q'] at hq'Btop; linarith [hq'Btop.1]
          · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            apply max_lt
            · dsimp [q']; simp [hε]
            · dsimp [q']; rw [← hy_eq, show (3 / 4 : ℝ) - (3 / 4 - δ) = δ by ring, abs_of_pos hδ_pos]
              linarith [min_le_left (ε / 2) (1 / 2)]
        · rcases eq_or_eq_neg_of_abs_eq hx_eq1.symm with hx1 | hxm1
          · have hpt : γ4 ψ = (1, 3 / 4) := Prod.ext hx1 hy_eq.symm
            rw [hpt, h_corner_1_pos]
            exact hΓ1_sub ⟨Real.pi / 2, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩
          · have hpt : γ4 ψ = (-1, 3 / 4) := Prod.ext hxm1 hy_eq.symm
            rw [hpt, h_corner_m1_pos]
            exact hΓ3_sub ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩
    have hΓ_pre : IsPreconnected (Γ1 ∪ Γ2 ∪ Γ3 ∪ Γ4) := by
      have hγ1_cont : Continuous γ1 :=
        (continuous_const.add (hRR_cont.mul Real.continuous_cos)).prodMk (hRR_cont.mul Real.continuous_sin)
      have hγ2_cont : Continuous γ2 :=
        (hRb_cont.neg.mul Real.continuous_sin).prodMk (continuous_const.add (hRb_cont.mul Real.continuous_cos))
      have hγ3_cont : Continuous γ3 :=
        (continuous_const.add (hRL_cont.mul Real.continuous_cos)).prodMk (hRL_cont.mul Real.continuous_sin)
      have hγ4_cont : Continuous γ4 :=
        (hRb_cont.mul Real.continuous_sin).prodMk (continuous_const.sub (hRb_cont.mul Real.continuous_cos))
      have hpre1 : IsPreconnected Γ1 := isPreconnected_Icc.image γ1 hγ1_cont.continuousOn
      have hpre2 : IsPreconnected Γ2 := isPreconnected_Icc.image γ2 hγ2_cont.continuousOn
      have hpre3 : IsPreconnected Γ3 := isPreconnected_Icc.image γ3 hγ3_cont.continuousOn
      have hpre4 : IsPreconnected Γ4 := isPreconnected_Icc.image γ4 hγ4_cont.continuousOn
      have h_ψ_le : Real.arctan 4 ≤ 2 * Real.pi - Real.arctan 4 := by linarith [hatan4_lt]
      have h12 : IsPreconnected (Γ1 ∪ Γ2) := by
        refine IsPreconnected.union (1, -3 / 4) ?_ ?_ hpre1 hpre2
        · exact ⟨3 * Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, h_corner_1_neg.symm⟩
        · refine ⟨2 * Real.pi - Real.arctan 4, ⟨h_ψ_le, le_rfl⟩, ?_⟩
          dsimp [γ2]
          have h1 : -R_bulb (2 * Real.pi - Real.arctan 4) * Real.sin (2 * Real.pi - Real.arctan 4) = 1 := by
            linarith [h_2pi_atan4_vals.2]
          have h2 : -1 + R_bulb (2 * Real.pi - Real.arctan 4) * Real.cos (2 * Real.pi - Real.arctan 4) = -3 / 4 := by
            linarith [h_2pi_atan4_vals.1]
          exact Prod.ext h1 h2
      have h123 : IsPreconnected (Γ1 ∪ Γ2 ∪ Γ3) := by
        refine IsPreconnected.union (-1, -3 / 4) ?_ ?_ h12 hpre3
        · right
          refine ⟨Real.arctan 4, ⟨le_rfl, h_ψ_le⟩, ?_⟩
          dsimp [γ2]
          have h1 : -R_bulb (Real.arctan 4) * Real.sin (Real.arctan 4) = -1 := by linarith [h_atan4_vals.2]
          have h2 : -1 + R_bulb (Real.arctan 4) * Real.cos (Real.arctan 4) = -3 / 4 := by linarith [h_atan4_vals.1]
          exact Prod.ext h1 h2
        · exact ⟨-(Real.pi / 2), ⟨le_rfl, by linarith [Real.pi_pos]⟩, h_corner_m1_neg.symm⟩
      refine IsPreconnected.union (-1, 3 / 4) ?_ ?_ h123 hpre4
      · exact Or.inr ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, h_corner_m1_pos.symm⟩
      · refine ⟨2 * Real.pi - Real.arctan 4, ⟨h_ψ_le, le_rfl⟩, ?_⟩
        dsimp [γ4]
        have h1 : R_bulb (2 * Real.pi - Real.arctan 4) * Real.sin (2 * Real.pi - Real.arctan 4) = -1 :=
          h_2pi_atan4_vals.2
        have h2 : 1 - R_bulb (2 * Real.pi - Real.arctan 4) * Real.cos (2 * Real.pi - Real.arctan 4) = 3 / 4 := by
          linarith [h_2pi_atan4_vals.1]
        exact Prod.ext h1 h2

    have h_pa_R_mem : ∀ z : ℝ × ℝ, z.1 < 0 → polarAngle z ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
      intro z hz1
      unfold polarAngle
      rw [if_neg (not_lt_of_gt hz1)]
      split_ifs with hz2
      · have hlt0 : z.1 / z.2 < 0 := div_neg_of_neg_of_pos hz1 hz2
        have ha1 : -(Real.pi / 2) < Real.arctan (z.1 / z.2) := Real.neg_pi_div_two_lt_arctan _
        have ha2 : Real.arctan (z.1 / z.2) < 0 := by
          simpa using arctan_strictMono hlt0
        exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      · have hnn : 0 ≤ z.2 / z.1 := div_nonneg_of_nonpos (le_of_not_gt hz2) (le_of_lt hz1)
        have ha1 : 0 ≤ Real.arctan (z.2 / z.1) := by
          rcases eq_or_lt_of_le hnn with heq | hpos
          · rw [← heq]; simp
          · exact le_of_lt (by simpa using arctan_strictMono hpos)
        have ha2 : Real.arctan (z.2 / z.1) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
        exact ⟨by linarith [Real.pi_pos], by linarith⟩

    have h_pa_L_mem : ∀ z : ℝ × ℝ, 0 < z.1 → polarAngle z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro z hz1
      unfold polarAngle
      rw [if_pos hz1]
      exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan _), le_of_lt (Real.arctan_lt_pi_div_two _)⟩

    have h_int_Bbot : ∀ p ∈ B_bot, p.2 < -3 / 4 → p ∉ Γ2 →
        ∃ O : Set (ℝ × ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ B_bot := by
      intro p hpB hp2_lt hp_not2
      by_cases hp0 : p = (0, -1)
      · set rb0 : ℝ := min m_B (1 / 4)
        have hrb0_pos : 0 < rb0 := lt_min hmB_pos (by norm_num)
        set O : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + (q.2 + 1) ^ 2 < rb0 ^ 2}
        have hO_open : IsOpen O :=
          isOpen_lt ((continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)) continuous_const
        refine ⟨O, hO_open, by rw [hp0]; dsimp [O]; nlinarith [sq_pos_of_pos hrb0_pos], ?_⟩
        intro q hqO
        change q.1 ^ 2 + (q.2 + 1) ^ 2 < rb0 ^ 2 at hqO
        have hrb0_14 : rb0 ≤ 1 / 4 := min_le_right _ _
        have hrb0_m : rb0 ≤ m_B := min_le_left _ _
        have hq2 : q.2 ≤ -3 / 4 := by
          have : (q.2 + 1) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith [sq_nonneg q.1, hrb0_pos]
          nlinarith [sq_nonneg (q.2 + 1 + 1 / 4)]
        have hm_le := hmB_le (polarAngle (q.2 + 1, -q.1))
        exact ⟨hq2, by nlinarith [hrb0_pos, hmB_pos]⟩
      · set zb : ℝ × ℝ := (p.2 + 1, -p.1)
        have hzb_ne : zb ≠ (0, 0) := by
          intro h0
          have h1 : p.2 + 1 = 0 := congrArg Prod.fst h0
          have h2 : -p.1 = 0 := congrArg Prod.snd h0
          exact hp0 (Prod.ext (by linarith) (by linarith))
        obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzb_ne
        have h_strict : p.1 ^ 2 + (p.2 + 1) ^ 2 < R_bulb (polarAngle zb) ^ 2 := by
          rcases lt_or_eq_of_le hpB.2 with hlt | heq
          · exact hlt
          · exfalso
            have hrad_eq : polarRadius zb = R_bulb (polarAngle zb) := by
              have h1 : polarRadius zb ^ 2 = R_bulb (polarAngle zb) ^ 2 := by
                rw [hr_sq]; dsimp [zb]; linarith
              nlinarith [hr_pos, hRb_pos (polarAngle zb)]
            have h2pi : 0 < 2 * Real.pi := by positivity
            let k : ℤ := Int.floor (polarAngle zb / (2 * Real.pi))
            let ψ : ℝ := polarAngle zb - (k : ℝ) * (2 * Real.pi)
            have hk_le : (k : ℝ) * (2 * Real.pi) ≤ polarAngle zb :=
              (le_div_iff₀ h2pi).mp (Int.floor_le _)
            have hk_lt : polarAngle zb < ((k : ℝ) + 1) * (2 * Real.pi) :=
              (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
            have hψ_0 : 0 ≤ ψ := by dsimp [ψ]; linarith
            have hψ_2pi : ψ < 2 * Real.pi := by dsimp [ψ]; linarith
            have hpa_eq : polarAngle zb = ψ + (k : ℝ) * (2 * Real.pi) := by dsimp [ψ]; ring
            have hRb_ψ : R_bulb ψ = polarRadius zb := by
              rw [hrad_eq, hpa_eq, periodic_int_mul hRb_per]
            have hcos_ψ : Real.cos ψ = Real.cos (polarAngle zb) := by
              rw [hpa_eq]; exact (periodic_int_mul Real.cos_add_two_pi k ψ).symm
            have hsin_ψ : Real.sin ψ = Real.sin (polarAngle zb) := by
              rw [hpa_eq]; exact (periodic_int_mul Real.sin_add_two_pi k ψ).symm
            have hp_γ2 : p = γ2 ψ := by
              ext
              · dsimp [γ2]; rw [hRb_ψ, hsin_ψ, show -polarRadius zb * Real.sin (polarAngle zb) = -(polarRadius zb * Real.sin (polarAngle zb)) by ring, hrs]; dsimp [zb]; ring
              · dsimp [γ2]; rw [hRb_ψ, hcos_ψ, hrc]; dsimp [zb]; ring
            have hψ_mem : ψ ∈ Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4) := by
              refine ⟨?_, ?_⟩
              · by_contra hlt4
                have hlt4' : ψ < Real.arctan 4 := lt_of_not_ge hlt4
                have hψ_lt_pi2 : ψ < Real.pi / 2 := hlt4'.trans hatan4_lt
                have hc_pos : 0 < Real.cos ψ :=
                  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ_lt_pi2⟩
                have htan_lt : Real.tan ψ < 4 := by
                  simpa [tan_arctan_eq] using Real.strictMonoOn_tan
                    ⟨by linarith [Real.pi_pos], hψ_lt_pi2⟩
                    ⟨Real.neg_pi_div_two_lt_arctan 4, hatan4_lt⟩ hlt4'
                have hsin_nn : 0 ≤ Real.sin ψ :=
                  Real.sin_nonneg_of_nonneg_of_le_pi hψ_0 (by linarith [Real.pi_pos])
                rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hc_pos] at htan_lt
                have hs_le : |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ := by
                  rw [abs_of_nonneg hsin_nn]; linarith
                have hRb_f := hRb_flat ψ hc_pos hs_le
                have hy_34 : p.2 = -3 / 4 := by
                  rw [hp_γ2]; dsimp [γ2]; rw [hRb_f]; field_simp [ne_of_gt hc_pos]; norm_num
                linarith
              · by_contra hgt4
                have hgt4' : 2 * Real.pi - Real.arctan 4 < ψ := lt_of_not_ge hgt4
                set α := 2 * Real.pi - ψ
                have hα_pos : 0 < α := by dsimp [α]; linarith
                have hα_lt4 : α < Real.arctan 4 := by dsimp [α]; linarith
                have hα_lt_pi2 : α < Real.pi / 2 := hα_lt4.trans hatan4_lt
                have hc_α : 0 < Real.cos α :=
                  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt_pi2⟩
                have htan_lt : Real.tan α < 4 := by
                  simpa [tan_arctan_eq] using Real.strictMonoOn_tan
                    ⟨by linarith [Real.pi_pos], hα_lt_pi2⟩
                    ⟨Real.neg_pi_div_two_lt_arctan 4, hatan4_lt⟩ hα_lt4
                have hsin_α_nn : 0 ≤ Real.sin α :=
                  Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hα_pos) (by linarith [Real.pi_pos])
                have hcos_eq : Real.cos ψ = Real.cos α := by
                  dsimp [α]
                  rw [show 2 * Real.pi - ψ = -ψ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
                have hsin_eq : Real.sin ψ = -Real.sin α := by
                  change Real.sin ψ = -Real.sin (2 * Real.pi - ψ)
                  rw [show 2 * Real.pi - ψ = -ψ + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
                  ring
                rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hc_α] at htan_lt
                have hc_pos : 0 < Real.cos ψ := by linarith
                have hs_le : |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ := by
                  rw [hsin_eq, abs_neg, abs_of_nonneg hsin_α_nn, hcos_eq]; linarith
                have hRb_f := hRb_flat ψ hc_pos hs_le
                have hy_34 : p.2 = -3 / 4 := by
                  rw [hp_γ2]; dsimp [γ2]; rw [hRb_f]; field_simp [ne_of_gt hc_pos]; norm_num
                linarith
            exact hp_not2 ⟨ψ, hψ_mem, hp_γ2.symm⟩
        set S_nz : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.2 + 1, -q.1) ≠ (0, 0) ∧ q.2 < -3 / 4}
        have hSnz_open : IsOpen S_nz :=
          (isClosed_singleton.preimage ((continuous_snd.add continuous_const).prodMk continuous_fst.neg)).isOpen_compl.inter
            (isOpen_lt continuous_snd continuous_const)
        set fb : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + (q.2 + 1) ^ 2 - R_bulb (polarAngle (q.2 + 1, -q.1)) ^ 2
        have hfb_cont : ContinuousOn fb S_nz :=
          ((continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)).continuousOn.sub
            ((hRb_pa_cont.comp ((continuous_snd.add continuous_const).prodMk continuous_fst.neg).continuousOn
              (fun q hq => hq.1)).pow 2)
        set O : Set (ℝ × ℝ) := S_nz ∩ fb ⁻¹' Set.Iio 0
        refine ⟨O, hfb_cont.isOpen_inter_preimage hSnz_open isOpen_Iio,
          ⟨⟨hzb_ne, hp2_lt⟩, show fb p < 0 by dsimp [fb]; linarith⟩, ?_⟩
        rintro q ⟨⟨_, hq2_lt⟩, hfb_lt⟩
        change fb q < 0 at hfb_lt
        exact ⟨le_of_lt hq2_lt, by dsimp [fb] at hfb_lt; linarith⟩

    have h_strict_waist_of_lt1 : ∀ p : ℝ × ℝ, |p.1| < 1 →
        R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 →
        R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2 →
        p ∉ Γ1 → p ∉ Γ3 →
        R_R (polarAngle (p.1 - 1, p.2)) ^ 2 < (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
        R_L (polarAngle (p.1 + 1, p.2)) ^ 2 < (p.1 + 1) ^ 2 + p.2 ^ 2 := by
      intro p hp1_lt hrR_le hrL_le hp_not1 hp_not3
      have hx_lo : -1 < p.1 := (abs_lt.mp hp1_lt).1
      have hx_hi : p.1 < 1 := (abs_lt.mp hp1_lt).2
      constructor
      · rcases lt_or_eq_of_le hrR_le with hlt | heq
        · exact hlt
        · exfalso
          set zR : ℝ × ℝ := (p.1 - 1, p.2)
          have hzR1 : zR.1 < 0 := by dsimp [zR]; linarith
          have hzR_ne : zR ≠ (0, 0) := by intro h0; rw [h0] at hzR1; norm_num at hzR1
          obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzR_ne
          have hrad_eq : polarRadius zR = R_R (polarAngle zR) := by
            have : polarRadius zR ^ 2 = R_R (polarAngle zR) ^ 2 := by rw [hr_sq]; dsimp [zR]; linarith
            nlinarith [hr_pos, hRR_pos (polarAngle zR)]
          have hp_γ1 : p = γ1 (polarAngle zR) := by
            ext
            · dsimp [γ1]; rw [← hrad_eq, hrc]; dsimp [zR]; ring
            · dsimp [γ1]; rw [← hrad_eq, hrs]
          exact hp_not1 ⟨polarAngle zR, h_pa_R_mem zR hzR1, hp_γ1.symm⟩
      · rcases lt_or_eq_of_le hrL_le with hlt | heq
        · exact hlt
        · exfalso
          set zL : ℝ × ℝ := (p.1 + 1, p.2)
          have hzL1 : 0 < zL.1 := by dsimp [zL]; linarith
          have hzL_ne : zL ≠ (0, 0) := by intro h0; rw [h0] at hzL1; norm_num at hzL1
          obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzL_ne
          have hrad_eq : polarRadius zL = R_L (polarAngle zL) := by
            have : polarRadius zL ^ 2 = R_L (polarAngle zL) ^ 2 := by rw [hr_sq]; dsimp [zL]; linarith
            nlinarith [hr_pos, hRL_pos (polarAngle zL)]
          have hp_γ3 : p = γ3 (polarAngle zL) := by
            ext
            · dsimp [γ3]; rw [← hrad_eq, hrc]; dsimp [zL]; ring
            · dsimp [γ3]; rw [← hrad_eq, hrs]
          exact hp_not3 ⟨polarAngle zL, h_pa_L_mem zL hzL1, hp_γ3.symm⟩

    have h_int_all : ∀ p ∈ Ω, p ∉ Γ1 ∪ Γ2 ∪ Γ3 ∪ Γ4 → p ∈ interior Ω := by
      intro p hpΩ hp_not
      have hp_not1 : p ∉ Γ1 := fun h => hp_not (Or.inl (Or.inl (Or.inl h)))
      have hp_not2 : p ∉ Γ2 := fun h => hp_not (Or.inl (Or.inl (Or.inr h)))
      have hp_not3 : p ∉ Γ3 := fun h => hp_not (Or.inl (Or.inr h))
      have hp_not4 : p ∉ Γ4 := fun h => hp_not (Or.inr h)
      rw [mem_interior]
      rcases lt_trichotomy p.2 (-3 / 4) with hy_lt_bot | hy_eq_bot | hy_gt_bot
      · have hpB : p ∈ B_bot := by
          rcases hpΩ with ((hW | hB) | hT)
          · linarith [(abs_le.mp hW.1).1, hy_lt_bot]
          · exact hB
          · linarith [hT.1, hy_lt_bot]
        obtain ⟨O, hO_open, hpO, hO_sub⟩ := h_int_Bbot p hpB hy_lt_bot hp_not2
        exact ⟨O, fun q hq => Or.inl (Or.inr (hO_sub hq)), hO_open, hpO⟩
      · have hx_lt1 : |p.1| < 1 := by
          by_contra hge1
          have h1_le : 1 ≤ |p.1| := le_of_not_gt hge1
          rcases eq_or_lt_of_le h1_le with hx_eq1 | hx_gt1
          · rcases eq_or_eq_neg_of_abs_eq hx_eq1.symm with hx1 | hxm1
            · exact hp_not1 ⟨3 * Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩,
                (Prod.ext hx1 hy_eq_bot).trans h_corner_1_neg |>.symm⟩
            · exact hp_not3 ⟨-(Real.pi / 2), ⟨le_rfl, by linarith [Real.pi_pos]⟩,
                (Prod.ext hxm1 hy_eq_bot).trans h_corner_m1_neg |>.symm⟩
          · have hpB : p ∈ B_bot := by
              rcases hpΩ with ((hW | hB) | hT)
              · linarith [hW.2.1, hx_gt1]
              · exact hB
              · linarith [hT.1, hy_eq_bot]
            set zb : ℝ × ℝ := (p.2 + 1, -p.1)
            have hzb1 : zb.1 = 1 / 4 := by dsimp [zb]; linarith
            have hzb_ne : zb ≠ (0, 0) := by intro h0; rw [h0] at hzb1; norm_num at hzb1
            obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzb_ne
            have hcos_pos : 0 < Real.cos (polarAngle zb) :=
              (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
            have hRb_cos_le : R_bulb (polarAngle zb) * Real.cos (polarAngle zb) ≤ 1 / 4 := by
              linarith [hRb_hi (polarAngle zb)]
            have hRb_le_r : R_bulb (polarAngle zb) ≤ polarRadius zb := by
              nlinarith [hcos_pos]
            have hr_le_Rb : polarRadius zb ≤ R_bulb (polarAngle zb) := by
              have := hpB.2
              change p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2 at this
              have hsq_eq : p.1 ^ 2 + (p.2 + 1) ^ 2 = polarRadius zb ^ 2 := by
                rw [hr_sq]; dsimp [zb]; ring
              nlinarith [hr_pos, hRb_pos (polarAngle zb)]
            have hRb_eq_r : R_bulb (polarAngle zb) = polarRadius zb := le_antisymm hRb_le_r hr_le_Rb
            have hpa_eq : polarAngle zb = Real.arctan (-4 * p.1) := by
              unfold polarAngle
              rw [if_pos (by linarith : 0 < zb.1)]
              congr 1; dsimp [zb]; rw [hy_eq_bot]; norm_num; ring
            rcases lt_or_gt_of_ne (show p.1 ≠ 0 by intro h0; rw [h0] at hx_gt1; norm_num at hx_gt1) with hneg | hpos
            · have h_gt4 : 4 < -4 * p.1 := by
                have : 1 < -p.1 := by rwa [abs_of_neg hneg] at hx_gt1
                linarith
              set ψ₀ := polarAngle zb
              have hψ_mem : ψ₀ ∈ Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4) := by
                rw [hpa_eq]
                exact ⟨le_of_lt (arctan_strictMono h_gt4),
                  by linarith [Real.arctan_lt_pi_div_two (-4 * p.1), hatan4_lt]⟩
              have hp_γ2 : γ2 ψ₀ = p := by
                ext
                · dsimp [γ2, ψ₀]; rw [hRb_eq_r, show -polarRadius zb * Real.sin (polarAngle zb) = -(polarRadius zb * Real.sin (polarAngle zb)) by ring, hrs]; dsimp [zb]; ring
                · dsimp [γ2, ψ₀]; rw [hRb_eq_r, hrc, hzb1, hy_eq_bot]; norm_num
              exact hp_not2 ⟨ψ₀, hψ_mem, hp_γ2⟩
            · have h_lt_m4 : -4 * p.1 < -4 := by
                have : 1 < p.1 := by rwa [abs_of_pos hpos] at hx_gt1
                linarith
              set ψ₁ := polarAngle zb + 2 * Real.pi
              have h_atan_neg : Real.arctan (-4) = -Real.arctan 4 := Real.arctan_neg 4
              have hψ_mem : ψ₁ ∈ Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4) := by
                dsimp [ψ₁]; rw [hpa_eq]
                have h1 := Real.neg_pi_div_two_lt_arctan (-4 * p.1)
                have h2 := arctan_strictMono h_lt_m4
                rw [h_atan_neg] at h2
                exact ⟨by linarith [hatan4_lt], by linarith⟩
              have hp_γ2 : γ2 ψ₁ = p := by
                ext
                · dsimp [γ2, ψ₁]; rw [hRb_per, Real.sin_add_two_pi, hRb_eq_r,
                    show -polarRadius zb * Real.sin (polarAngle zb) = -(polarRadius zb * Real.sin (polarAngle zb)) by ring, hrs]; dsimp [zb]; ring
                · dsimp [γ2, ψ₁]; rw [hRb_per, Real.cos_add_two_pi, hRb_eq_r, hrc, hzb1, hy_eq_bot]; norm_num
              exact hp_not2 ⟨ψ₁, hψ_mem, hp_γ2⟩
        have hrR_le : R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 := by
          set zR : ℝ × ℝ := (p.1 - 1, p.2)
          have hzR2 : zR.2 = -3 / 4 := hy_eq_bot
          have hzR_ne : zR ≠ (0, 0) := by intro h0; rw [h0] at hzR2; norm_num at hzR2
          obtain ⟨hr_pos, hr_sq, _, hrs⟩ := polar_reconstruct hzR_ne
          have hrs_abs : polarRadius zR * |Real.sin (polarAngle zR)| = 3 / 4 := by
            rw [← abs_of_pos hr_pos, ← abs_mul, hrs, hzR2]; norm_num
          have hsin_pos : 0 < |Real.sin (polarAngle zR)| :=
            (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
          have hv := (h_vert (polarAngle zR)).1
          rw [abs_mul, abs_of_pos (hRR_pos _)] at hv
          have hle : R_R (polarAngle zR) ≤ polarRadius zR := by nlinarith
          change R_R (polarAngle zR) ^ 2 ≤ zR.1 ^ 2 + zR.2 ^ 2
          rw [← hr_sq]; nlinarith [hRR_pos (polarAngle zR)]
        have hrL_le : R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2 := by
          set zL : ℝ × ℝ := (p.1 + 1, p.2)
          have hzL2 : zL.2 = -3 / 4 := hy_eq_bot
          have hzL_ne : zL ≠ (0, 0) := by intro h0; rw [h0] at hzL2; norm_num at hzL2
          obtain ⟨hr_pos, hr_sq, _, hrs⟩ := polar_reconstruct hzL_ne
          have hrs_abs : polarRadius zL * |Real.sin (polarAngle zL)| = 3 / 4 := by
            rw [← abs_of_pos hr_pos, ← abs_mul, hrs, hzL2]; norm_num
          have hsin_pos : 0 < |Real.sin (polarAngle zL)| :=
            (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
          have hv := (h_vert (polarAngle zL)).2
          rw [abs_mul, abs_of_pos (hRL_pos _)] at hv
          have hle : R_L (polarAngle zL) ≤ polarRadius zL := by nlinarith
          change R_L (polarAngle zL) ^ 2 ≤ zL.1 ^ 2 + zL.2 ^ 2
          rw [← hr_sq]; nlinarith [hRL_pos (polarAngle zL)]
        obtain ⟨hrR_lt, hrL_lt⟩ := h_strict_waist_of_lt1 p hx_lt1 hrR_le hrL_le hp_not1 hp_not3
        set S_strip : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| < 1 ∧ -49 / 64 < q.2 ∧ q.2 < 0}
        have hS_open : IsOpen S_strip :=
          (isOpen_lt continuous_fst.abs continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
        set fR : ℝ × ℝ → ℝ := fun q => R_R (polarAngle (q.1 - 1, q.2)) ^ 2 - ((q.1 - 1) ^ 2 + q.2 ^ 2)
        set fL : ℝ × ℝ → ℝ := fun q => R_L (polarAngle (q.1 + 1, q.2)) ^ 2 - ((q.1 + 1) ^ 2 + q.2 ^ 2)
        have hfR_cont : ContinuousOn fR S_strip := by
          refine ((hRR_pa_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
            (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
          intro q hq h0
          have : q.1 - 1 = 0 := congrArg Prod.fst h0
          linarith [(abs_lt.mp hq.1).2]
        have hfL_cont : ContinuousOn fL S_strip := by
          refine ((hRL_pa_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
            (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
          intro q hq h0
          have : q.1 + 1 = 0 := congrArg Prod.fst h0
          linarith [(abs_lt.mp hq.1).1]
        set O : Set (ℝ × ℝ) := (S_strip ∩ fR ⁻¹' Set.Iio 0) ∩ (S_strip ∩ fL ⁻¹' Set.Iio 0)
        have hO_open : IsOpen O :=
          (hfR_cont.isOpen_inter_preimage hS_open isOpen_Iio).inter
            (hfL_cont.isOpen_inter_preimage hS_open isOpen_Iio)
        have hp_in_S : p ∈ S_strip := ⟨hx_lt1, by linarith, by linarith⟩
        refine ⟨O, ?_, hO_open, ⟨⟨hp_in_S, show fR p < 0 by dsimp [fR]; linarith⟩,
          ⟨hp_in_S, show fL p < 0 by dsimp [fL]; linarith⟩⟩⟩
        rintro q ⟨⟨⟨hq1, hq2_gt, hq2_lt0⟩, hfR_q⟩, _, hfL_q⟩
        change fR q < 0 at hfR_q
        change fL q < 0 at hfL_q
        rcases le_total (-3 / 4) q.2 with hq2_ge | hq2_le
        · left; left
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, le_of_lt hq1,
            by dsimp [fR] at hfR_q; linarith, by dsimp [fL] at hfL_q; linarith⟩
        · left; right
          refine ⟨hq2_le, ?_⟩
          set zb : ℝ × ℝ := (q.2 + 1, -q.1)
          have hzb1 : 15 / 64 < zb.1 := by dsimp [zb]; linarith
          have hzb_ne : zb ≠ (0, 0) := by intro h0; rw [h0] at hzb1; norm_num at hzb1
          obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzb_ne
          have hcos_pos : 0 < Real.cos (polarAngle zb) :=
            (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
          have hsin_le : |Real.sin (polarAngle zb)| ≤ (9 / 2) * Real.cos (polarAngle zb) := by
            have h1 : polarRadius zb * |Real.sin (polarAngle zb)| = |q.1| := by
              rw [← abs_of_pos hr_pos, ← abs_mul, hrs]; simp [zb]
            have h2 : |q.1| < (9 / 2) * (polarRadius zb * Real.cos (polarAngle zb)) := by
              linarith
            nlinarith [hr_pos]
          have hRb_eq := hRb_flat (polarAngle zb) hcos_pos hsin_le
          have hr_le_Rb : polarRadius zb ≤ R_bulb (polarAngle zb) := by
            rw [hRb_eq, le_div_iff₀ hcos_pos]
            dsimp [zb] at hrc
            linarith
          change q.1 ^ 2 + (q.2 + 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2
          rw [show q.1 ^ 2 + (q.2 + 1) ^ 2 = polarRadius zb ^ 2 by rw [hr_sq]; dsimp [zb]; ring]
          nlinarith [hr_pos]
      · rcases lt_trichotomy p.2 (3 / 4) with hy_lt_top | hy_eq_top | hy_gt_top
        · have hy_abs : |p.2| < 3 / 4 := abs_lt.mpr ⟨by linarith, hy_lt_top⟩
          have hpW : p ∈ W := by
            rcases hpΩ with ((hW | hB) | hT)
            · exact hW
            · linarith [hB.1, hy_gt_bot]
            · linarith [hT.1, hy_lt_top]
          have hx_lt1 : |p.1| < 1 := by
            rcases lt_or_eq_of_le hpW.2.1 with hlt | heq
            · exact hlt
            · exfalso
              rcases eq_or_eq_neg_of_abs_eq heq with hx1 | hxm1
              · have hrR := hpW.2.2.1
                rw [hx1, sub_self, zero_pow two_ne_zero, zero_add] at hrR
                have hy_ne0 : p.2 ≠ 0 := by
                  intro h0; rw [h0] at hrR; nlinarith [sq_pos_of_pos (hRR_pos (polarAngle (0, 0)))]
                rcases lt_or_gt_of_ne hy_ne0 with hyn | hyp
                · have hpa : polarAngle (0, p.2) = -(Real.pi / 2) := by
                    unfold polarAngle; rw [if_neg (by norm_num), if_neg (not_lt_of_gt hyn),
                      if_neg (by norm_num), zero_div, Real.arctan_zero, sub_zero]
                  have hRR_val : R_R (polarAngle (0, p.2)) = 3 / 4 := by
                    rw [hpa, ← hRR_per, show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring, hRR_3pi2]
                  rw [hRR_val, ← sq_abs] at hrR
                  nlinarith [abs_nonneg p.2, hy_abs]
                · have hpa : polarAngle (0, p.2) = Real.pi / 2 := by
                    unfold polarAngle; rw [if_neg (by norm_num), if_pos hyp, zero_div, Real.arctan_zero, sub_zero]
                  rw [hpa, hRR_pi2, ← sq_abs] at hrR
                  nlinarith [abs_nonneg p.2, hy_abs]
              · have hrL := hpW.2.2.2
                rw [hxm1, neg_add_cancel, zero_pow two_ne_zero, zero_add] at hrL
                have hy_ne0 : p.2 ≠ 0 := by
                  intro h0; rw [h0] at hrL; nlinarith [sq_pos_of_pos (hRL_pos (polarAngle (0, 0)))]
                rcases lt_or_gt_of_ne hy_ne0 with hyn | hyp
                · have hpa : polarAngle (0, p.2) = -(Real.pi / 2) := by
                    unfold polarAngle; rw [if_neg (by norm_num), if_neg (not_lt_of_gt hyn),
                      if_neg (by norm_num), zero_div, Real.arctan_zero, sub_zero]
                  rw [hpa, hRL_neg_pi2, ← sq_abs] at hrL
                  nlinarith [abs_nonneg p.2, hy_abs]
                · have hpa : polarAngle (0, p.2) = Real.pi / 2 := by
                    unfold polarAngle; rw [if_neg (by norm_num), if_pos hyp, zero_div, Real.arctan_zero, sub_zero]
                  rw [hpa, hRL_pi2, ← sq_abs] at hrL
                  nlinarith [abs_nonneg p.2, hy_abs]
          obtain ⟨hrR_lt, hrL_lt⟩ := h_strict_waist_of_lt1 p hx_lt1 hpW.2.2.1 hpW.2.2.2 hp_not1 hp_not3
          set S_mid : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.2| < 3 / 4 ∧ |q.1| < 1}
          have hS_open : IsOpen S_mid :=
            (isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt continuous_fst.abs continuous_const)
          set fR : ℝ × ℝ → ℝ := fun q => R_R (polarAngle (q.1 - 1, q.2)) ^ 2 - ((q.1 - 1) ^ 2 + q.2 ^ 2)
          set fL : ℝ × ℝ → ℝ := fun q => R_L (polarAngle (q.1 + 1, q.2)) ^ 2 - ((q.1 + 1) ^ 2 + q.2 ^ 2)
          have hfR_cont : ContinuousOn fR S_mid := by
            refine ((hRR_pa_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
              (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
            intro q hq h0
            have h01 : q.1 - 1 = 0 := congrArg Prod.fst h0
            linarith [(abs_lt.mp hq.2).2]
          have hfL_cont : ContinuousOn fL S_mid := by
            refine ((hRL_pa_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
              (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
            intro q hq h0
            have h01 : q.1 + 1 = 0 := congrArg Prod.fst h0
            linarith [(abs_lt.mp hq.2).1]
          set O : Set (ℝ × ℝ) := (S_mid ∩ fR ⁻¹' Set.Iio 0) ∩ (S_mid ∩ fL ⁻¹' Set.Iio 0)
          have hO_open : IsOpen O :=
            (hfR_cont.isOpen_inter_preimage hS_open isOpen_Iio).inter
              (hfL_cont.isOpen_inter_preimage hS_open isOpen_Iio)
          refine ⟨O, ?_, hO_open, ⟨⟨⟨hy_abs, hx_lt1⟩, show fR p < 0 by dsimp [fR]; linarith⟩,
            ⟨⟨hy_abs, hx_lt1⟩, show fL p < 0 by dsimp [fL]; linarith⟩⟩⟩
          rintro q ⟨⟨⟨hq2, hq1⟩, hfR_q⟩, _, hfL_q⟩
          change fR q < 0 at hfR_q
          change fL q < 0 at hfL_q
          exact Or.inl (Or.inl ⟨le_of_lt hq2, le_of_lt hq1,
            by dsimp [fR] at hfR_q; linarith, by dsimp [fL] at hfL_q; linarith⟩)
        · have hx_lt1 : |p.1| < 1 := by
            by_contra hge1
            have h1_le : 1 ≤ |p.1| := le_of_not_gt hge1
            rcases eq_or_lt_of_le h1_le with hx_eq1 | hx_gt1
            · rcases eq_or_eq_neg_of_abs_eq hx_eq1.symm with hx1 | hxm1
              · exact hp_not1 ⟨Real.pi / 2, ⟨le_rfl, by linarith [Real.pi_pos]⟩,
                  (Prod.ext hx1 hy_eq_top).trans h_corner_1_pos |>.symm⟩
              · exact hp_not3 ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩,
                  (Prod.ext hxm1 hy_eq_top).trans h_corner_m1_pos |>.symm⟩
            · have hpT : p ∈ B_top := by
                rcases hpΩ with ((hW | hB) | hT)
                · linarith [hW.2.1, hx_gt1]
                · linarith [hB.1, hy_eq_top]
                · exact hT
              set zb : ℝ × ℝ := (1 - p.2, p.1)
              have hzb1 : zb.1 = 1 / 4 := by dsimp [zb]; linarith
              have hzb_ne : zb ≠ (0, 0) := by intro h0; rw [h0] at hzb1; norm_num at hzb1
              obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzb_ne
              have hcos_pos : 0 < Real.cos (polarAngle zb) :=
                (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
              have hRb_cos_le : R_bulb (polarAngle zb) * Real.cos (polarAngle zb) ≤ 1 / 4 := by
                linarith [hRb_hi (polarAngle zb)]
              have hRb_le_r : R_bulb (polarAngle zb) ≤ polarRadius zb := by nlinarith [hcos_pos]
              have hr_le_Rb : polarRadius zb ≤ R_bulb (polarAngle zb) := by
                have := hpT.2
                change p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2 at this
                have hsq_eq : p.1 ^ 2 + (p.2 - 1) ^ 2 = polarRadius zb ^ 2 := by
                  rw [hr_sq]; dsimp [zb]; ring
                nlinarith [hr_pos, hRb_pos (polarAngle zb)]
              have hRb_eq_r : R_bulb (polarAngle zb) = polarRadius zb := le_antisymm hRb_le_r hr_le_Rb
              have hpa_eq : polarAngle zb = Real.arctan (4 * p.1) := by
                unfold polarAngle
                rw [if_pos (by linarith : 0 < zb.1)]
                congr 1; dsimp [zb]; rw [hy_eq_top]; norm_num; ring
              rcases lt_or_gt_of_ne (show p.1 ≠ 0 by intro h0; rw [h0] at hx_gt1; norm_num at hx_gt1) with hneg | hpos
              · have h_lt_m4 : 4 * p.1 < -4 := by
                  have : 1 < -p.1 := by rwa [abs_of_neg hneg] at hx_gt1
                  linarith
                set ψ₁ := polarAngle zb + 2 * Real.pi
                have h_atan_neg : Real.arctan (-4) = -Real.arctan 4 := Real.arctan_neg 4
                have hψ_mem : ψ₁ ∈ Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4) := by
                  dsimp [ψ₁]; rw [hpa_eq]
                  have h1 := Real.neg_pi_div_two_lt_arctan (4 * p.1)
                  have h2 := arctan_strictMono h_lt_m4
                  rw [h_atan_neg] at h2
                  exact ⟨by linarith [hatan4_lt], by linarith⟩
                have hp_γ4 : γ4 ψ₁ = p := by
                  ext
                  · dsimp [γ4, ψ₁]; rw [hRb_per, Real.sin_add_two_pi, hRb_eq_r, hrs]
                  · dsimp [γ4, ψ₁]; rw [hRb_per, Real.cos_add_two_pi, hRb_eq_r, hrc, hzb1, hy_eq_top]; norm_num
                exact hp_not4 ⟨ψ₁, hψ_mem, hp_γ4⟩
              · have h_gt4 : 4 < 4 * p.1 := by
                  have : 1 < p.1 := by rwa [abs_of_pos hpos] at hx_gt1
                  linarith
                set ψ₀ := polarAngle zb
                have hψ_mem : ψ₀ ∈ Set.Icc (Real.arctan 4) (2 * Real.pi - Real.arctan 4) := by
                  rw [hpa_eq]
                  exact ⟨le_of_lt (arctan_strictMono h_gt4),
                    by linarith [Real.arctan_lt_pi_div_two (4 * p.1), hatan4_lt]⟩
                have hp_γ4 : γ4 ψ₀ = p := by
                  ext
                  · dsimp [γ4, ψ₀]; rw [hRb_eq_r, hrs]
                  · dsimp [γ4, ψ₀]; rw [hRb_eq_r, hrc, hzb1, hy_eq_top]; norm_num
                exact hp_not4 ⟨ψ₀, hψ_mem, hp_γ4⟩
          have hrR_le : R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 := by
            set zR : ℝ × ℝ := (p.1 - 1, p.2)
            have hzR2 : zR.2 = 3 / 4 := hy_eq_top
            have hzR_ne : zR ≠ (0, 0) := by intro h0; rw [h0] at hzR2; norm_num at hzR2
            obtain ⟨hr_pos, hr_sq, _, hrs⟩ := polar_reconstruct hzR_ne
            have hrs_abs : polarRadius zR * |Real.sin (polarAngle zR)| = 3 / 4 := by
              rw [← abs_of_pos hr_pos, ← abs_mul, hrs, hzR2]; norm_num
            have hsin_pos : 0 < |Real.sin (polarAngle zR)| :=
              (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
            have hv := (h_vert (polarAngle zR)).1
            rw [abs_mul, abs_of_pos (hRR_pos _)] at hv
            have hle : R_R (polarAngle zR) ≤ polarRadius zR := by nlinarith
            change R_R (polarAngle zR) ^ 2 ≤ zR.1 ^ 2 + zR.2 ^ 2
            rw [← hr_sq]; nlinarith [hRR_pos (polarAngle zR)]
          have hrL_le : R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2 := by
            set zL : ℝ × ℝ := (p.1 + 1, p.2)
            have hzL2 : zL.2 = 3 / 4 := hy_eq_top
            have hzL_ne : zL ≠ (0, 0) := by intro h0; rw [h0] at hzL2; norm_num at hzL2
            obtain ⟨hr_pos, hr_sq, _, hrs⟩ := polar_reconstruct hzL_ne
            have hrs_abs : polarRadius zL * |Real.sin (polarAngle zL)| = 3 / 4 := by
              rw [← abs_of_pos hr_pos, ← abs_mul, hrs, hzL2]; norm_num
            have hsin_pos : 0 < |Real.sin (polarAngle zL)| :=
              (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
            have hv := (h_vert (polarAngle zL)).2
            rw [abs_mul, abs_of_pos (hRL_pos _)] at hv
            have hle : R_L (polarAngle zL) ≤ polarRadius zL := by nlinarith
            change R_L (polarAngle zL) ^ 2 ≤ zL.1 ^ 2 + zL.2 ^ 2
            rw [← hr_sq]; nlinarith [hRL_pos (polarAngle zL)]
          obtain ⟨hrR_lt, hrL_lt⟩ := h_strict_waist_of_lt1 p hx_lt1 hrR_le hrL_le hp_not1 hp_not3
          set S_strip : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| < 1 ∧ 0 < q.2 ∧ q.2 < 49 / 64}
          have hS_open : IsOpen S_strip :=
            (isOpen_lt continuous_fst.abs continuous_const).inter
              ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
          set fR : ℝ × ℝ → ℝ := fun q => R_R (polarAngle (q.1 - 1, q.2)) ^ 2 - ((q.1 - 1) ^ 2 + q.2 ^ 2)
          set fL : ℝ × ℝ → ℝ := fun q => R_L (polarAngle (q.1 + 1, q.2)) ^ 2 - ((q.1 + 1) ^ 2 + q.2 ^ 2)
          have hfR_cont : ContinuousOn fR S_strip := by
            refine ((hRR_pa_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
              (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
            intro q hq h0
            have h01 : q.1 - 1 = 0 := congrArg Prod.fst h0
            linarith [(abs_lt.mp hq.1).2]
          have hfL_cont : ContinuousOn fL S_strip := by
            refine ((hRL_pa_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn ?_).pow 2).sub
              (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2)).continuousOn
            intro q hq h0
            have h01 : q.1 + 1 = 0 := congrArg Prod.fst h0
            linarith [(abs_lt.mp hq.1).1]
          set O : Set (ℝ × ℝ) := (S_strip ∩ fR ⁻¹' Set.Iio 0) ∩ (S_strip ∩ fL ⁻¹' Set.Iio 0)
          have hO_open : IsOpen O :=
            (hfR_cont.isOpen_inter_preimage hS_open isOpen_Iio).inter
              (hfL_cont.isOpen_inter_preimage hS_open isOpen_Iio)
          have hp_in_S : p ∈ S_strip := ⟨hx_lt1, by linarith, by linarith⟩
          refine ⟨O, ?_, hO_open, ⟨⟨hp_in_S, show fR p < 0 by dsimp [fR]; linarith⟩,
            ⟨hp_in_S, show fL p < 0 by dsimp [fL]; linarith⟩⟩⟩
          rintro q ⟨⟨⟨hq1, hq2_pos, hq2_lt⟩, hfR_q⟩, _, hfL_q⟩
          change fR q < 0 at hfR_q
          change fL q < 0 at hfL_q
          rcases le_total q.2 (3 / 4) with hq2_le | hq2_ge
          · left; left
            exact ⟨abs_le.mpr ⟨by linarith, hq2_le⟩, le_of_lt hq1,
              by dsimp [fR] at hfR_q; linarith, by dsimp [fL] at hfL_q; linarith⟩
          · right
            refine ⟨hq2_ge, ?_⟩
            set zb : ℝ × ℝ := (1 - q.2, q.1)
            have hzb1 : 15 / 64 < zb.1 := by dsimp [zb]; linarith
            have hzb_ne : zb ≠ (0, 0) := by intro h0; rw [h0] at hzb1; norm_num at hzb1
            obtain ⟨hr_pos, hr_sq, hrc, hrs⟩ := polar_reconstruct hzb_ne
            have hcos_pos : 0 < Real.cos (polarAngle zb) :=
              (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
            have hsin_le : |Real.sin (polarAngle zb)| ≤ (9 / 2) * Real.cos (polarAngle zb) := by
              have h1 : polarRadius zb * |Real.sin (polarAngle zb)| = |q.1| := by
                rw [← abs_of_pos hr_pos, ← abs_mul, hrs]
              have h2 : |q.1| < (9 / 2) * (polarRadius zb * Real.cos (polarAngle zb)) := by
                linarith
              nlinarith [hr_pos]
            have hRb_eq := hRb_flat (polarAngle zb) hcos_pos hsin_le
            have hr_le_Rb : polarRadius zb ≤ R_bulb (polarAngle zb) := by
              rw [hRb_eq, le_div_iff₀ hcos_pos]
              dsimp [zb] at hrc; linarith
            change q.1 ^ 2 + (q.2 - 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2
            rw [show q.1 ^ 2 + (q.2 - 1) ^ 2 = polarRadius zb ^ 2 by rw [hr_sq]; dsimp [zb]; ring]
            nlinarith [hr_pos]
        · have hpT : p ∈ B_top := by
            rcases hpΩ with ((hW | hB) | hT)
            · linarith [(abs_le.mp hW.1).2, hy_gt_top]
            · linarith [hB.1, hy_gt_top]
            · exact hT
          have hnp_Bbot : -p ∈ B_bot := by rwa [hBtop_eq_neg] at hpT
          have hnp_not2 : -p ∉ Γ2 := by
            rintro ⟨ψ, hψ, hγ2⟩
            apply hp_not4 ⟨ψ, hψ, ?_⟩
            have : γ4 ψ = -γ2 ψ := by ext <;> dsimp [γ2, γ4] <;> ring
            rw [this, hγ2, neg_neg]
          obtain ⟨O', hO'_open, hnp_O', hO'_sub⟩ :=
            h_int_Bbot (-p) hnp_Bbot (by simp; linarith) hnp_not2
          refine ⟨Neg.neg ⁻¹' O', ?_, hO'_open.preimage continuous_neg, hnp_O'⟩
          intro q hq
          right
          change q ∈ B_top
          rw [hBtop_eq_neg]
          exact hO'_sub hq
    have hFr_eq : frontier Ω = Γ1 ∪ Γ2 ∪ Γ3 ∪ Γ4 := by
      apply Set.Subset.antisymm
      · rw [hΩ_closed.frontier_eq]
        rintro p ⟨hpΩ, hp_nint⟩
        by_contra hp_not
        exact hp_nint (h_int_all p hpΩ hp_not)
      · rintro p (((h1 | h2) | h3) | h4)
        · exact hΓ1_sub h1
        · exact hΓ2_sub h2
        · exact hΓ3_sub h3
        · exact hΓ4_sub h4

    set V_up : Set (ℝ × ℝ) := {q : ℝ × ℝ |
      0 < q.1 ∧ q.1 < 65 / 64 ∧ 0 < q.2 ∧ q.2 < 49 / 64 ∧ q.1 - 1 < (1 / 4) * q.2}
    have hVup_open : IsOpen V_up :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            ((isOpen_lt continuous_snd continuous_const).inter
              (isOpen_lt (continuous_fst.sub continuous_const) (continuous_const.mul continuous_snd)))))
    have hVup_iff : ∀ q ∈ V_up, q ∈ Ω ↔
        R_R (Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2)) ≤ Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2) := by
      rintro q ⟨hq1_pos, hq1_lt, hq2_pos, hq2_lt, hq_cone⟩
      set r := Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2)
      set Φ := Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2)
      obtain ⟨hr_pos, hrc, hrs⟩ := polar_up_reconstruct (z := (q.1 - 1, q.2)) hq2_pos
      change 0 < r at hr_pos
      change r * Real.cos Φ = q.1 - 1 at hrc
      change r * Real.sin Φ = q.2 at hrs
      have hpa_eq : R_R (polarAngle (q.1 - 1, q.2)) = R_R Φ := by
        conv_lhs => rw [show (q.1 - 1, q.2) = (r * Real.cos Φ, r * Real.sin Φ) from Prod.ext hrc.symm hrs.symm]
        exact periodic_polarAngle_of_pos hRR_per hr_pos
      rcases le_or_gt (3 / 4) q.2 with hq2_ge | hq2_lt34
      · have hq_Btop : q ∈ B_top := by
          refine ⟨hq2_ge, ?_⟩
          set zb : ℝ × ℝ := (1 - q.2, q.1)
          have hzb1 : 15 / 64 < zb.1 := by dsimp [zb]; linarith
          have hzb_ne : zb ≠ (0, 0) := by intro h0; rw [h0] at hzb1; norm_num at hzb1
          obtain ⟨hrb_pos, hrb_sq, hrbc, hrbs⟩ := polar_reconstruct hzb_ne
          have hcos_pos : 0 < Real.cos (polarAngle zb) :=
            (mul_pos_iff_of_pos_left hrb_pos).mp (by linarith)
          have hsin_le : |Real.sin (polarAngle zb)| ≤ (9 / 2) * Real.cos (polarAngle zb) := by
            have h1 : polarRadius zb * |Real.sin (polarAngle zb)| = |q.1| := by
              rw [← abs_of_pos hrb_pos, ← abs_mul, hrbs]
            have h2 : |q.1| < (9 / 2) * (polarRadius zb * Real.cos (polarAngle zb)) := by
              rw [abs_of_pos hq1_pos]; dsimp [zb] at hrbc; linarith
            nlinarith [hrb_pos]
          have hRb_eq := hRb_flat (polarAngle zb) hcos_pos hsin_le
          have hrb_le : polarRadius zb ≤ R_bulb (polarAngle zb) := by
            rw [hRb_eq, le_div_iff₀ hcos_pos]; dsimp [zb] at hrbc; linarith
          change q.1 ^ 2 + (q.2 - 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2
          rw [show q.1 ^ 2 + (q.2 - 1) ^ 2 = polarRadius zb ^ 2 by rw [hrb_sq]; dsimp [zb]; ring]
          nlinarith [hrb_pos]
        have hRR_le : R_R Φ ≤ r := by
          have hsin_pos : 0 < Real.sin Φ := (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
          have hv := (h_vert Φ).1
          rw [abs_mul, abs_of_pos (hRR_pos Φ), abs_of_pos hsin_pos] at hv
          nlinarith
        exact ⟨fun _ => hRR_le, fun _ => Or.inr hq_Btop⟩
      · rcases le_or_gt q.1 1 with hq1_le1 | hq1_gt1
        · have hnot_bot : q ∉ B_bot := fun h => by linarith [h.1]
          have hnot_top : q ∉ B_top := fun h => by linarith [h.1]
          have hsep : R_L (polarAngle (q.1 + 1, q.2)) ^ 2 ≤ (q.1 + 1) ^ 2 + q.2 ^ 2 :=
            le_of_lt (hwaist_sep_R q (by linarith))
          have hr_sq : r ^ 2 = (q.1 - 1) ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
          constructor
          · intro hqΩ
            rcases hqΩ with ((hqW | hqB) | hqT)
            · have hrR := hqW.2.2.1
              rw [hpa_eq, ← hr_sq] at hrR
              nlinarith [hRR_pos Φ, hr_pos]
            · exact False.elim (hnot_bot hqB)
            · exact False.elim (hnot_top hqT)
          · intro hle
            left; left
            refine ⟨abs_le.mpr ⟨by linarith, le_of_lt hq2_lt34⟩,
              abs_le.mpr ⟨by linarith, hq1_le1⟩, ?_, hsep⟩
            rw [hpa_eq, ← hr_sq]
            nlinarith [hRR_pos Φ, hr_pos]
        · have hnot_Ω : q ∉ Ω := by
            rintro ((hqW | hqB) | hqT)
            · linarith [(abs_le.mp hqW.2.1).2, hq1_gt1]
            · linarith [hqB.1]
            · linarith [hqT.1]
          have hcos_pos : 0 ≤ Real.cos Φ :=
            le_of_lt ((mul_pos_iff_of_pos_left hr_pos).mp (by linarith))
          have hsin_pos : 0 < Real.sin Φ :=
            (mul_pos_iff_of_pos_left hr_pos).mp (by linarith)
          have hsin_sq : 3 / 4 ≤ (Real.sin Φ) ^ 2 := by
            have hr_sq : r ^ 2 = (q.1 - 1) ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
            have hq1_sq : (q.1 - 1) ^ 2 < (1 / 16) * q.2 ^ 2 := by nlinarith
            have hrs_sq : r ^ 2 * (Real.sin Φ) ^ 2 = q.2 ^ 2 := by
              calc r ^ 2 * (Real.sin Φ) ^ 2 = (r * Real.sin Φ) ^ 2 := by ring
                _ = q.2 ^ 2 := by rw [hrs]
            nlinarith [sq_pos_of_pos hq2_pos, sq_nonneg (Real.sin Φ)]
          have hRR_val := hRR_cap Φ hcos_pos hsin_sq
          rw [abs_of_pos hsin_pos] at hRR_val
          have h_gt : r < R_R Φ := by
            rw [hRR_val, lt_div_iff₀ hsin_pos, hrs]
            exact hq2_lt34
          exact ⟨fun h => False.elim (hnot_Ω h), fun h => by linarith⟩

    set V_lo : Set (ℝ × ℝ) := {q : ℝ × ℝ |
      0 < q.1 ∧ q.1 < 65 / 64 ∧ -49 / 64 < q.2 ∧ q.2 < 0 ∧ q.1 - 1 < -(1 / 4) * q.2}
    have hVlo_open : IsOpen V_lo :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            ((isOpen_lt continuous_snd continuous_const).inter
              (isOpen_lt (continuous_fst.sub continuous_const) (continuous_const.mul continuous_snd)))))
    have hVlo_iff : ∀ q ∈ V_lo, q ∈ Ω ↔
        R_R (3 * Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2)) ≤ Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2) := by
      rintro q ⟨hq1_pos, hq1_lt, hq2_gt, hq2_neg, hq_cone⟩
      set r := Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2)
      set Φ := 3 * Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2)
      obtain ⟨hr_pos, hrc, hrs⟩ := polar_lo_reconstruct (z := (q.1 - 1, q.2)) hq2_neg
      change 0 < r at hr_pos
      change r * Real.cos Φ = q.1 - 1 at hrc
      change r * Real.sin Φ = q.2 at hrs
      have hpa_eq : R_R (polarAngle (q.1 - 1, q.2)) = R_R Φ := by
        conv_lhs => rw [show (q.1 - 1, q.2) = (r * Real.cos Φ, r * Real.sin Φ) from Prod.ext hrc.symm hrs.symm]
        exact periodic_polarAngle_of_pos hRR_per hr_pos
      rcases le_or_gt q.2 (-3 / 4) with hq2_le | hq2_gt34
      · have hq_Bbot : q ∈ B_bot := by
          refine ⟨hq2_le, ?_⟩
          set zb : ℝ × ℝ := (q.2 + 1, -q.1)
          have hzb1 : 15 / 64 < zb.1 := by dsimp [zb]; linarith
          have hzb_ne : zb ≠ (0, 0) := by intro h0; rw [h0] at hzb1; norm_num at hzb1
          obtain ⟨hrb_pos, hrb_sq, hrbc, hrbs⟩ := polar_reconstruct hzb_ne
          have hcos_pos : 0 < Real.cos (polarAngle zb) :=
            (mul_pos_iff_of_pos_left hrb_pos).mp (by linarith)
          have hsin_le : |Real.sin (polarAngle zb)| ≤ (9 / 2) * Real.cos (polarAngle zb) := by
            have h1 : polarRadius zb * |Real.sin (polarAngle zb)| = |q.1| := by
              rw [← abs_of_pos hrb_pos, ← abs_mul, hrbs]; simp [zb]
            have h2 : |q.1| < (9 / 2) * (polarRadius zb * Real.cos (polarAngle zb)) := by
              rw [abs_of_pos hq1_pos]; dsimp [zb] at hrbc; linarith
            nlinarith [hrb_pos]
          have hRb_eq := hRb_flat (polarAngle zb) hcos_pos hsin_le
          have hrb_le : polarRadius zb ≤ R_bulb (polarAngle zb) := by
            rw [hRb_eq, le_div_iff₀ hcos_pos]; dsimp [zb] at hrbc; linarith
          change q.1 ^ 2 + (q.2 + 1) ^ 2 ≤ R_bulb (polarAngle zb) ^ 2
          rw [show q.1 ^ 2 + (q.2 + 1) ^ 2 = polarRadius zb ^ 2 by rw [hrb_sq]; dsimp [zb]; ring]
          nlinarith [hrb_pos]
        have hRR_le : R_R Φ ≤ r := by
          have hsin_neg : Real.sin Φ < 0 := by
            by_contra hge; nlinarith [hr_pos, le_of_not_gt hge]
          have hv := (h_vert Φ).1
          rw [abs_mul, abs_of_pos (hRR_pos Φ), abs_of_neg hsin_neg] at hv
          nlinarith
        exact ⟨fun _ => hRR_le, fun _ => Or.inl (Or.inr hq_Bbot)⟩
      · rcases le_or_gt q.1 1 with hq1_le1 | hq1_gt1
        · have hnot_bot : q ∉ B_bot := fun h => by linarith [h.1]
          have hnot_top : q ∉ B_top := fun h => by linarith [h.1]
          have hsep : R_L (polarAngle (q.1 + 1, q.2)) ^ 2 ≤ (q.1 + 1) ^ 2 + q.2 ^ 2 :=
            le_of_lt (hwaist_sep_R q (by linarith))
          have hr_sq : r ^ 2 = (q.1 - 1) ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
          constructor
          · intro hqΩ
            rcases hqΩ with ((hqW | hqB) | hqT)
            · have hrR := hqW.2.2.1
              rw [hpa_eq, ← hr_sq] at hrR
              nlinarith [hRR_pos Φ, hr_pos]
            · exact False.elim (hnot_bot hqB)
            · exact False.elim (hnot_top hqT)
          · intro hle
            left; left
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
              abs_le.mpr ⟨by linarith, hq1_le1⟩, ?_, hsep⟩
            rw [hpa_eq, ← hr_sq]
            nlinarith [hRR_pos Φ, hr_pos]
        · have hnot_Ω : q ∉ Ω := by
            rintro ((hqW | hqB) | hqT)
            · linarith [(abs_le.mp hqW.2.1).2, hq1_gt1]
            · linarith [hqB.1]
            · linarith [hqT.1]
          have hcos_pos : 0 ≤ Real.cos Φ :=
            le_of_lt ((mul_pos_iff_of_pos_left hr_pos).mp (by linarith))
          have hsin_neg : Real.sin Φ < 0 := by
            by_contra hge; nlinarith [hr_pos, le_of_not_gt hge]
          have hsin_sq : 3 / 4 ≤ (Real.sin Φ) ^ 2 := by
            have hr_sq : r ^ 2 = (q.1 - 1) ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
            have hq1_sq : (q.1 - 1) ^ 2 < (1 / 16) * q.2 ^ 2 := by nlinarith
            have hrs_sq : r ^ 2 * (Real.sin Φ) ^ 2 = q.2 ^ 2 := by
              calc r ^ 2 * (Real.sin Φ) ^ 2 = (r * Real.sin Φ) ^ 2 := by ring
                _ = q.2 ^ 2 := by rw [hrs]
            have hq2_sq_pos : 0 < q.2 ^ 2 := sq_pos_of_neg hq2_neg
            nlinarith [sq_nonneg (Real.sin Φ)]
          have hRR_val := hRR_cap Φ hcos_pos hsin_sq
          rw [abs_of_neg hsin_neg] at hRR_val
          have h_gt : r < R_R Φ := by
            rw [hRR_val, lt_div_iff₀ (by linarith : 0 < -Real.sin Φ)]
            nlinarith
          exact ⟨fun h => False.elim (hnot_Ω h), fun h => by linarith⟩

    refine ⟨hFr_eq ▸ hΓ_pre, fun φ hφ => hΓ1_sub ⟨φ, hφ, rfl⟩, ?_, ?_⟩
    · intro q hq1_pos hq1_lt hq2_pos hq2_lt hq_cone hq_fr
      have hq_V : q ∈ V_up := ⟨hq1_pos, hq1_lt, hq2_pos, hq2_lt, hq_cone⟩
      rw [hΩ_closed.frontier_eq] at hq_fr
      have hle : R_R (Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2)) ≤
          Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2) := (hVup_iff q hq_V).mp hq_fr.1
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq.symm
      · exfalso
        set hdiff : ℝ × ℝ → ℝ := fun z =>
          Real.sqrt ((z.1 - 1) ^ 2 + z.2 ^ 2) - R_R (Real.pi / 2 - Real.arctan ((z.1 - 1) / z.2))
        have hhdiff_cont : ContinuousOn hdiff V_up := by
          refine (Real.continuous_sqrt.comp (((continuous_fst.sub continuous_const).pow 2).add
            (continuous_snd.pow 2))).continuousOn.sub ?_
          refine hRR_cont.comp_continuousOn (continuousOn_const.sub
            (Real.continuous_arctan.comp_continuousOn ?_))
          exact (continuous_fst.sub continuous_const).continuousOn.div
            continuous_snd.continuousOn (fun z hz => ne_of_gt hz.2.2.1)
        set O := V_up ∩ hdiff ⁻¹' Set.Ioi 0
        have hO_open : IsOpen O := hhdiff_cont.isOpen_inter_preimage hVup_open isOpen_Ioi
        have hq_int : q ∈ interior Ω := by
          rw [mem_interior]
          refine ⟨O, ?_, hO_open, ⟨hq_V, show 0 < hdiff q by dsimp [hdiff]; linarith⟩⟩
          rintro z ⟨hzV, hz_pos⟩
          change 0 < hdiff z at hz_pos
          exact (hVup_iff z hzV).mpr (by dsimp [hdiff] at hz_pos; linarith)
        exact hq_fr.2 hq_int
    · intro q hq1_pos hq1_lt hq2_gt hq2_neg hq_cone hq_fr
      have hq_V : q ∈ V_lo := ⟨hq1_pos, hq1_lt, hq2_gt, hq2_neg, hq_cone⟩
      rw [hΩ_closed.frontier_eq] at hq_fr
      have hle : R_R (3 * Real.pi / 2 - Real.arctan ((q.1 - 1) / q.2)) ≤
          Real.sqrt ((q.1 - 1) ^ 2 + q.2 ^ 2) := (hVlo_iff q hq_V).mp hq_fr.1
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq.symm
      · exfalso
        set hdiff : ℝ × ℝ → ℝ := fun z =>
          Real.sqrt ((z.1 - 1) ^ 2 + z.2 ^ 2) - R_R (3 * Real.pi / 2 - Real.arctan ((z.1 - 1) / z.2))
        have hhdiff_cont : ContinuousOn hdiff V_lo := by
          refine (Real.continuous_sqrt.comp (((continuous_fst.sub continuous_const).pow 2).add
            (continuous_snd.pow 2))).continuousOn.sub ?_
          refine hRR_cont.comp_continuousOn (continuousOn_const.sub
            (Real.continuous_arctan.comp_continuousOn ?_))
          exact (continuous_fst.sub continuous_const).continuousOn.div
            continuous_snd.continuousOn (fun z hz => ne_of_lt hz.2.2.2.1)
        set O := V_lo ∩ hdiff ⁻¹' Set.Ioi 0
        have hO_open : IsOpen O := hhdiff_cont.isOpen_inter_preimage hVlo_open isOpen_Ioi
        have hq_int : q ∈ interior Ω := by
          rw [mem_interior]
          refine ⟨O, ?_, hO_open, ⟨hq_V, show 0 < hdiff q by dsimp [hdiff]; linarith⟩⟩
          rintro z ⟨hzV, hz_pos⟩
          change 0 < hdiff z at hz_pos
          exact (hVlo_iff z hzV).mpr (by dsimp [hdiff] at hz_pos; linarith)
        exact hq_fr.2 hq_int

  have right_eff_smooth_aux
      (U_DB Ω_DB : Set (ℝ × ℝ)) (R_R R_L R_bulb : ℝ → ℝ) (γ_bdry : ℝ × ℝ → ℝ × ℝ)
      (hSpec : IsPlanarDogBoneSpec U_DB Ω_DB R_R R_L R_bulb γ_bdry) :
      ContDiff ℝ (⊤ : ℕ∞) (rbgClampWaist R_R) := by
    obtain ⟨hRR_cont, hRR_per_eff, hRR_pos_eff,
      hRL_cont, hRL_per_eff, hRL_pos_eff,
      h_unclamped, hRR_eff_cap, hRL_eff_cap, h_vert,
      hRR_cap_high, hRL_cap_high,
      hRR_x_ell, hRL_x_ell, hΩ_eq, _⟩ :=
      rbg_clamp_waist_algebraic_and_symm U_DB Ω_DB R_R R_L R_bulb γ_bdry hSpec
    obtain ⟨_, _, hRR_sm, _, _, _, _, _,
      hRb_sm, hRb_per, hRb_pos,
      _, hRR_cap_orig, _, _, hRb_flat, hRb_ell, _,
      hγ_sm, hγ_per, _, hγ_col⟩ := hSpec
    set R_R_eff := rbgClampWaist R_R
    set R_L_eff := rbgClampWaist R_L
    obtain ⟨hPre_eff, hΓ1_fr_eff, hVup_slice, hVlo_slice⟩ :=
      rbg_dogbone_frontier_preconnected_and_waist_slices R_R_eff R_L_eff R_bulb
        hRR_cont hRR_per_eff hRR_pos_eff
        hRL_cont hRL_per_eff hRL_pos_eff
        hRb_sm.continuous hRb_per hRb_pos
        h_vert (fun φ hcos => (hRR_x_ell φ hcos).1) (fun φ hcos => (hRL_x_ell φ hcos).1)
        hRR_cap_high hRL_cap_high hRb_flat (fun ψ => (hRb_ell ψ).1)
    have hPre_DB : IsPreconnected (frontier Ω_DB) := by rwa [hΩ_eq]
    have h_surj := rbg_periodic_collar_surjective_on_preconnected_frontier Ω_DB γ_bdry
      hPre_DB hγ_sm (fun θ => hγ_per θ 0)
      (fun θ t ht => ⟨(hγ_col θ t ht).2.1, (hγ_col θ t ht).2.2.2⟩)
    let g : ℝ → ℝ × ℝ := fun s => γ_bdry (s, 0)
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := hγ_sm.comp (contDiff_id.prodMk contDiff_const)
    have hg_fr : ∀ s : ℝ, g s ∈ frontier (rbgDogBoneSet R_R_eff R_L_eff R_bulb) := by
      intro s
      rw [← hΩ_eq]
      exact (hγ_col s 0 (by norm_num)).2.2.2.mp rfl

    have h_cd_Ico : ∀ φ₀ : ℝ, 0 ≤ φ₀ → φ₀ < 2 * Real.pi →
        ContDiffAt ℝ (⊤ : ℕ∞) R_R_eff φ₀ := by
      intro φ₀ hφ₀_0 hφ₀_2pi
      by_cases hs : (Real.sin φ₀) ^ 2 < 9 / 25
      · apply hRR_sm.contDiffAt.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt (Real.continuous_sin.pow 2) continuous_const).mem_nhds hs] with φ hφ
        exact (h_unclamped φ hφ).1
      · by_cases hcos_pos : 0 < Real.cos φ₀
        · apply hRR_sm.contDiffAt.congr_of_eventuallyEq
          filter_upwards [(isOpen_lt continuous_const Real.continuous_cos).mem_nhds hcos_pos] with φ hφ
          rw [hRR_eff_cap φ (le_of_lt hφ), hRR_cap_orig φ (le_of_lt hφ)]
        · have hs_ge : 9 / 25 ≤ (Real.sin φ₀) ^ 2 := le_of_not_gt hs
          have hcos_le : Real.cos φ₀ ≤ 0 := le_of_not_gt hcos_pos
          have hφ₀_Icc : φ₀ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
            refine ⟨?_, ?_⟩
            · by_contra hlt
              have : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_not_ge hlt⟩
              linarith
            · by_contra hgt
              have hmem : φ₀ - 2 * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
                ⟨by linarith, by linarith [Real.pi_pos]⟩
              have hc_pos : 0 < Real.cos (φ₀ - 2 * Real.pi) := Real.cos_pos_of_mem_Ioo hmem
              have hc_eq : Real.cos φ₀ = Real.cos (φ₀ - 2 * Real.pi) := by
                conv_lhs => rw [show φ₀ = (φ₀ - 2 * Real.pi) + 2 * Real.pi by ring]
                exact Real.cos_add_two_pi _
              linarith
          set p₀ : ℝ × ℝ := (1 + R_R_eff φ₀ * Real.cos φ₀, R_R_eff φ₀ * Real.sin φ₀)
          have hp₀_fr : p₀ ∈ frontier Ω_DB := by
            rw [hΩ_eq]; exact hΓ1_fr_eff φ₀ hφ₀_Icc
          obtain ⟨θ₀, hθ₀_eq, hg_deriv_ne⟩ := h_surj p₀ hp₀_fr
          change g θ₀ = p₀ at hθ₀_eq
          set ρ : ℝ → ℝ := fun θ => Real.sqrt (((g θ).1 - 1) ^ 2 + (g θ).2 ^ 2)
          have hρ_sq0 : ((g θ₀).1 - 1) ^ 2 + (g θ₀).2 ^ 2 = R_R_eff φ₀ ^ 2 := by
            rw [hθ₀_eq]; dsimp [p₀]
            calc (1 + R_R_eff φ₀ * Real.cos φ₀ - 1) ^ 2 + (R_R_eff φ₀ * Real.sin φ₀) ^ 2
              _ = R_R_eff φ₀ ^ 2 * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) := by ring
              _ = R_R_eff φ₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have hρ_cd : ContDiffAt ℝ (⊤ : ℕ∞) ρ θ₀ := by
            refine ContDiffAt.sqrt ?_ ?_
            · exact (((hg_sm.contDiffAt.fst.sub contDiffAt_const).pow 2).add (hg_sm.contDiffAt.snd.pow 2))
            · rw [hρ_sq0]; exact ne_of_gt (sq_pos_of_pos (hRR_pos_eff φ₀))
          have habs_sin : 3 / 5 ≤ |Real.sin φ₀| := by
            rw [← sq_abs] at hs_ge
            nlinarith [abs_nonneg (Real.sin φ₀)]
          have hx0_lt : |R_R_eff φ₀ * Real.cos φ₀| < 15 / 16 := (hRR_x_ell φ₀ hcos_le).1
          have hy0_le : |R_R_eff φ₀ * Real.sin φ₀| ≤ 3 / 4 := (h_vert φ₀).1
          have hp01_pos : 0 < p₀.1 := by dsimp [p₀]; linarith [neg_abs_le (R_R_eff φ₀ * Real.cos φ₀)]
          have hp01_lt : p₀.1 < 65 / 64 := by
            have : R_R_eff φ₀ * Real.cos φ₀ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hRR_pos_eff φ₀)) hcos_le
            dsimp [p₀]; linarith

          have h_polar_nondeg : ∀ {Φ : ℝ → ℝ}, ContDiffAt ℝ (⊤ : ℕ∞) Φ θ₀ →
              (g =ᶠ[nhds θ₀] fun θ => (1 + ρ θ * Real.cos (Φ θ), ρ θ * Real.sin (Φ θ))) →
              deriv ρ θ₀ ≠ 0 ∨ deriv Φ θ₀ ≠ 0 := by
            intro Φ hΦ_cd h_ev_g
            by_contra hboth
            have hdρ0 : deriv ρ θ₀ = 0 := not_ne_iff.mp (fun h => hboth (Or.inl h))
            have hdΦ0 : deriv Φ θ₀ = 0 := not_ne_iff.mp (fun h => hboth (Or.inr h))
            have hhd_ρ : HasDerivAt ρ 0 θ₀ := by
              simpa [hdρ0] using (hρ_cd.differentiableAt (by simp)).hasDerivAt
            have hhd_Φ : HasDerivAt Φ 0 θ₀ := by
              simpa [hdΦ0] using (hΦ_cd.differentiableAt (by simp)).hasDerivAt
            have hhd_cos := (Real.hasDerivAt_cos (Φ θ₀)).comp θ₀ hhd_Φ
            have hhd_sin := (Real.hasDerivAt_sin (Φ θ₀)).comp θ₀ hhd_Φ
            have hhd1 := (hasDerivAt_const θ₀ (1 : ℝ)).add (hhd_ρ.mul hhd_cos)
            have hhd2 := hhd_ρ.mul hhd_sin
            have hhd_pol := hhd1.prodMk hhd2
            have hhd_g := hhd_pol.congr_of_eventuallyEq h_ev_g
            have hd_eq := hhd_g.deriv
            simp only [mul_zero, zero_mul, add_zero] at hd_eq
            exact hg_deriv_ne hd_eq

          rcases le_or_gt 0 (Real.sin φ₀) with hsin_nn | hsin_neg
          · have hsin_ge : 3 / 5 ≤ Real.sin φ₀ := by rwa [abs_of_nonneg hsin_nn] at habs_sin
            have hp02_pos : 0 < p₀.2 := by dsimp [p₀]; exact mul_pos (hRR_pos_eff φ₀) (by linarith)
            have hp02_lt : p₀.2 < 49 / 64 := by dsimp [p₀]; linarith [(abs_le.mp hy0_le).2]
            have hp0_cone : p₀.1 - 1 < (1 / 4) * p₀.2 := by
              have : R_R_eff φ₀ * Real.cos φ₀ ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hRR_pos_eff φ₀)) hcos_le
              dsimp [p₀]; linarith
            set Φ : ℝ → ℝ := fun θ => Real.pi / 2 - Real.arctan (((g θ).1 - 1) / (g θ).2)
            set g_cap : ℝ → ℝ := fun φ => (3 / 4 : ℝ) / Real.sin φ
            have hg02_ne : (g θ₀).2 ≠ 0 := by rw [hθ₀_eq]; exact ne_of_gt hp02_pos
            have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ θ₀ :=
              contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp θ₀
                ((hg_sm.contDiffAt.fst.sub contDiffAt_const).div hg_sm.contDiffAt.snd hg02_ne))
            have hΦ0 : Φ θ₀ = φ₀ := by
              have hφ₀_lt_pi : φ₀ < Real.pi := by
                by_contra hge_pi
                have hd_nn : 0 ≤ φ₀ - Real.pi := by linarith
                have hd_le : φ₀ - Real.pi ≤ Real.pi := by linarith [hφ₀_Icc.2]
                have hsin_sub := Real.sin_nonneg_of_nonneg_of_le_pi hd_nn hd_le
                rw [Real.sin_sub, Real.cos_pi, Real.sin_pi] at hsin_sub
                linarith
              have hquo : ((g θ₀).1 - 1) / (g θ₀).2 = Real.tan (Real.pi / 2 - φ₀) := by
                rw [hθ₀_eq]; dsimp [p₀]
                rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
                have hR_ne : R_R_eff φ₀ ≠ 0 := ne_of_gt (hRR_pos_eff φ₀)
                have hs_ne : Real.sin φ₀ ≠ 0 := by linarith
                field_simp [hR_ne, hs_ne]
                ring
              dsimp [Φ]
              rw [hquo, Real.arctan_tan (by linarith [hφ₀_lt_pi]) (by linarith [hφ₀_Icc.1])]
              ring
            have h_ev_g : g =ᶠ[nhds θ₀] fun θ => (1 + ρ θ * Real.cos (Φ θ), ρ θ * Real.sin (Φ θ)) := by
              have h_pos_nhds : {θ : ℝ | 0 < (g θ).2} ∈ nhds θ₀ :=
                (isOpen_lt continuous_const hg_sm.continuous.snd).mem_nhds
                  (show 0 < (g θ₀).2 by rw [hθ₀_eq]; exact hp02_pos)
              filter_upwards [h_pos_nhds] with θ hθ
              obtain ⟨_, hrc, hrs⟩ := polar_up_reconstruct (z := ((g θ).1 - 1, (g θ).2)) hθ
              ext
              · dsimp [ρ, Φ]; linarith
              · dsimp [ρ, Φ]; linarith
            have h_nondeg := h_polar_nondeg hΦ_cd h_ev_g
            have hg_cap_cd : ContDiffAt ℝ (⊤ : ℕ∞) g_cap φ₀ :=
              contDiffAt_const.div Real.contDiff_sin.contDiffAt (by linarith)
            have h_open1 : IsOpen {φ : ℝ | 1 / 2 < Real.sin φ} :=
              isOpen_lt continuous_const Real.continuous_sin
            obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
              Metric.isOpen_iff.mp h_open1 φ₀ (show 1 / 2 < Real.sin φ₀ by linarith)
            set V_up : Set (ℝ × ℝ) := {q : ℝ × ℝ |
              0 < q.1 ∧ q.1 < 65 / 64 ∧ 0 < q.2 ∧ q.2 < 49 / 64 ∧ q.1 - 1 < (1 / 4) * q.2}
            have hVup_open : IsOpen (g ⁻¹' V_up) :=
              ((isOpen_lt continuous_const continuous_fst).inter
                ((isOpen_lt continuous_fst continuous_const).inter
                  ((isOpen_lt continuous_const continuous_snd).inter
                    ((isOpen_lt continuous_snd continuous_const).inter
                      (isOpen_lt (continuous_fst.sub continuous_const) (continuous_const.mul continuous_snd)))))).preimage
                hg_sm.continuous
            have hθ₀_in_V : θ₀ ∈ g ⁻¹' V_up := by
              change g θ₀ ∈ V_up; rw [hθ₀_eq]
              exact ⟨hp01_pos, hp01_lt, hp02_pos, hp02_lt, hp0_cone⟩
            obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hVup_open θ₀ hθ₀_in_V
            set δ := min δ₁ δ₂
            have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
            refine rbg_min_profile_smooth_by_lipschitz_ift R_R_eff R_R g_cap ρ Φ φ₀ θ₀ δ hδ_pos
              hRR_sm.contDiffAt hg_cap_cd ?_ hρ_cd hΦ_cd hΦ0 h_nondeg ?_
            · intro φ hφ
              have hφ_ball : φ ∈ Metric.ball φ₀ δ₁ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hφ.1, min_le_left δ₁ δ₂], by linarith [hφ.2, min_le_left δ₁ δ₂]⟩
              have hsin_gt : 1 / 2 < Real.sin φ := hδ₁_sub hφ_ball
              have hs_gt4 : ¬ (Real.sin φ) ^ 2 ≤ 1 / 4 := by nlinarith
              dsimp [R_R_eff, g_cap]; unfold rbgClampWaist
              rw [if_neg hs_gt4, abs_of_pos (by linarith)]
            · intro θ hθ
              have hθ_ball : θ ∈ Metric.ball θ₀ δ₂ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hθ.1, min_le_right δ₁ δ₂], by linarith [hθ.2, min_le_right δ₁ δ₂]⟩
              obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hδ₂_sub hθ_ball
              exact hVup_slice (g θ) hq1 hq2 hq3 hq4 hq5 (hg_fr θ)
          · have hsin_le : Real.sin φ₀ ≤ -3 / 5 := by
              rw [abs_of_neg hsin_neg] at habs_sin; linarith
            have hp02_neg : p₀.2 < 0 := by
              dsimp [p₀]; exact mul_neg_of_pos_of_neg (hRR_pos_eff φ₀) hsin_neg
            have hp02_gt : -49 / 64 < p₀.2 := by dsimp [p₀]; linarith [(abs_le.mp hy0_le).1]
            have hp0_cone : p₀.1 - 1 < -(1 / 4) * p₀.2 := by
              have : R_R_eff φ₀ * Real.cos φ₀ ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hRR_pos_eff φ₀)) hcos_le
              dsimp [p₀]; linarith
            set Φ : ℝ → ℝ := fun θ => 3 * Real.pi / 2 - Real.arctan (((g θ).1 - 1) / (g θ).2)
            set g_cap : ℝ → ℝ := fun φ => (3 / 4 : ℝ) / (-Real.sin φ)
            have hg02_ne : (g θ₀).2 ≠ 0 := by rw [hθ₀_eq]; exact ne_of_lt hp02_neg
            have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ θ₀ :=
              contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp θ₀
                ((hg_sm.contDiffAt.fst.sub contDiffAt_const).div hg_sm.contDiffAt.snd hg02_ne))
            have hΦ0 : Φ θ₀ = φ₀ := by
              have hpi_lt_φ₀ : Real.pi < φ₀ := by
                by_contra hle_pi
                have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ₀_Icc.1, Real.pi_pos]) (le_of_not_gt hle_pi)
                linarith
              have hquo : ((g θ₀).1 - 1) / (g θ₀).2 = Real.tan (3 * Real.pi / 2 - φ₀) := by
                rw [hθ₀_eq]; dsimp [p₀]
                have h_ang : 3 * Real.pi / 2 - φ₀ = -(φ₀ + Real.pi / 2) + 2 * Real.pi := by ring
                have hsin_32 : Real.sin (3 * Real.pi / 2 - φ₀) = -Real.cos φ₀ := by
                  rw [h_ang, Real.sin_add_two_pi, Real.sin_neg, Real.sin_add_pi_div_two]
                have hcos_32 : Real.cos (3 * Real.pi / 2 - φ₀) = -Real.sin φ₀ := by
                  rw [h_ang, Real.cos_add_two_pi, Real.cos_neg, Real.cos_add_pi_div_two]
                rw [Real.tan_eq_sin_div_cos, hsin_32, hcos_32]
                have hR_ne : R_R_eff φ₀ ≠ 0 := ne_of_gt (hRR_pos_eff φ₀)
                have hs_ne : Real.sin φ₀ ≠ 0 := ne_of_lt hsin_neg
                field_simp [hR_ne, hs_ne]
                ring
              dsimp [Φ]
              rw [hquo, Real.arctan_tan (by linarith [hφ₀_Icc.2, Real.pi_pos]) (by linarith [hpi_lt_φ₀])]
              ring
            have h_ev_g : g =ᶠ[nhds θ₀] fun θ => (1 + ρ θ * Real.cos (Φ θ), ρ θ * Real.sin (Φ θ)) := by
              have h_neg_nhds : {θ : ℝ | (g θ).2 < 0} ∈ nhds θ₀ :=
                (isOpen_lt hg_sm.continuous.snd continuous_const).mem_nhds
                  (show (g θ₀).2 < 0 by rw [hθ₀_eq]; exact hp02_neg)
              filter_upwards [h_neg_nhds] with θ hθ
              obtain ⟨_, hrc, hrs⟩ := polar_lo_reconstruct (z := ((g θ).1 - 1, (g θ).2)) hθ
              ext
              · dsimp [ρ, Φ]; linarith
              · dsimp [ρ, Φ]; linarith
            have h_nondeg := h_polar_nondeg hΦ_cd h_ev_g
            have hg_cap_cd : ContDiffAt ℝ (⊤ : ℕ∞) g_cap φ₀ :=
              contDiffAt_const.div Real.contDiff_sin.contDiffAt.neg (by linarith)
            have h_open1 : IsOpen {φ : ℝ | Real.sin φ < -1 / 2} :=
              isOpen_lt Real.continuous_sin continuous_const
            obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
              Metric.isOpen_iff.mp h_open1 φ₀ (show Real.sin φ₀ < -1 / 2 by linarith)
            set V_lo : Set (ℝ × ℝ) := {q : ℝ × ℝ |
              0 < q.1 ∧ q.1 < 65 / 64 ∧ -49 / 64 < q.2 ∧ q.2 < 0 ∧ q.1 - 1 < -(1 / 4) * q.2}
            have hVlo_open : IsOpen (g ⁻¹' V_lo) :=
              ((isOpen_lt continuous_const continuous_fst).inter
                ((isOpen_lt continuous_fst continuous_const).inter
                  ((isOpen_lt continuous_const continuous_snd).inter
                    ((isOpen_lt continuous_snd continuous_const).inter
                      (isOpen_lt (continuous_fst.sub continuous_const) (continuous_const.mul continuous_snd)))))).preimage
                hg_sm.continuous
            have hθ₀_in_V : θ₀ ∈ g ⁻¹' V_lo := by
              change g θ₀ ∈ V_lo; rw [hθ₀_eq]
              exact ⟨hp01_pos, hp01_lt, hp02_gt, hp02_neg, hp0_cone⟩
            obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hVlo_open θ₀ hθ₀_in_V
            set δ := min δ₁ δ₂
            have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
            refine rbg_min_profile_smooth_by_lipschitz_ift R_R_eff R_R g_cap ρ Φ φ₀ θ₀ δ hδ_pos
              hRR_sm.contDiffAt hg_cap_cd ?_ hρ_cd hΦ_cd hΦ0 h_nondeg ?_
            · intro φ hφ
              have hφ_ball : φ ∈ Metric.ball φ₀ δ₁ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hφ.1, min_le_left δ₁ δ₂], by linarith [hφ.2, min_le_left δ₁ δ₂]⟩
              have hsin_lt : Real.sin φ < -1 / 2 := hδ₁_sub hφ_ball
              have hs_gt4 : ¬ (Real.sin φ) ^ 2 ≤ 1 / 4 := by nlinarith
              dsimp [R_R_eff, g_cap]; unfold rbgClampWaist
              rw [if_neg hs_gt4, abs_of_neg (by linarith)]
            · intro θ hθ
              have hθ_ball : θ ∈ Metric.ball θ₀ δ₂ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hθ.1, min_le_right δ₁ δ₂], by linarith [hθ.2, min_le_right δ₁ δ₂]⟩
              obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hδ₂_sub hθ_ball
              exact hVlo_slice (g θ) hq1 hq2 hq3 hq4 hq5 (hg_fr θ)

    rw [contDiff_iff_contDiffAt]
    intro φ
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor (φ / (2 * Real.pi))
    let φ₀ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ φ :=
      (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_lt : φ < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hcd0 := h_cd_Ico φ₀ (by dsimp [φ₀]; linarith) (by dsimp [φ₀]; linarith)
    have hshift_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x - (k : ℝ) * (2 * Real.pi)) φ :=
      contDiffAt_id.sub contDiffAt_const
    have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (R_R_eff ∘ fun x : ℝ => x - (k : ℝ) * (2 * Real.pi)) φ :=
      ContDiffAt.comp φ hcd0 hshift_cd
    apply hcomp_cd.congr_of_eventuallyEq
    filter_upwards with x
    change R_R_eff x = R_R_eff (x - (k : ℝ) * (2 * Real.pi))
    have hx : x = (x - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
    conv_lhs => rw [hx]
    exact periodic_int_mul hRR_per_eff k (x - (k : ℝ) * (2 * Real.pi))

  intro U_DB Ω_DB R_R R_L R_bulb γ_bdry hSpec
  have hRR_eff_sm : ContDiff ℝ (⊤ : ℕ∞) (rbgClampWaist R_R) :=
    right_eff_smooth_aux U_DB Ω_DB R_R R_L R_bulb γ_bdry hSpec
  obtain ⟨_, hRR_per_eff, hRR_pos_eff,
    _, hRL_per_eff, hRL_pos_eff,
    _, hRR_eff_cap, hRL_eff_cap, h_vert,
    _, _, hRR_x_ell, hRL_x_ell, hΩ_eq, hRot180⟩ :=
    rbg_clamp_waist_algebraic_and_symm U_DB Ω_DB R_R R_L R_bulb γ_bdry hSpec
  obtain ⟨_, _, _, _, _, _, _, _,
    hRb_sm, hRb_per, hRb_pos,
    _, _, _, _, hRb_flat, hRb_ell, _, _, _, _, _⟩ := hSpec
  have hRL_rot_sm : ContDiff ℝ (⊤ : ℕ∞) (rbgClampWaist (fun α => R_L (α + Real.pi))) :=
    right_eff_smooth_aux (Neg.neg '' U_DB) (Neg.neg '' Ω_DB)
      (fun α => R_L (α + Real.pi)) (fun α => R_R (α + Real.pi)) R_bulb (fun p => -γ_bdry p) hRot180
  have hRL_eff_eq : rbgClampWaist R_L =
      fun φ => rbgClampWaist (fun α => R_L (α + Real.pi)) (φ - Real.pi) := by
    ext φ
    unfold rbgClampWaist
    have hsin_sub : Real.sin (φ - Real.pi) = -Real.sin φ := by
      rw [show φ - Real.pi = (φ - 2 * Real.pi) + Real.pi by ring, Real.sin_add_pi,
        show φ - 2 * Real.pi = φ + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        periodic_int_mul Real.sin_add_two_pi]
    have hsq : (Real.sin (φ - Real.pi)) ^ 2 = (Real.sin φ) ^ 2 := by rw [hsin_sub]; ring
    have habs : |Real.sin (φ - Real.pi)| = |Real.sin φ| := by rw [hsin_sub, abs_neg]
    have harg : (φ - Real.pi) + Real.pi = φ := by ring
    simp only [hsq, habs, harg]
  have hRL_eff_sm : ContDiff ℝ (⊤ : ℕ∞) (rbgClampWaist R_L) := by
    rw [hRL_eff_eq]
    exact hRL_rot_sm.comp (contDiff_id.sub contDiff_const)
  refine ⟨rbgClampWaist R_R, rbgClampWaist R_L, ?_, hΩ_eq⟩
  exact ⟨hRR_eff_sm, hRR_per_eff, hRR_pos_eff,
    hRL_eff_sm, hRL_per_eff, hRL_pos_eff,
    hRb_sm, hRb_per, hRb_pos,
    fun φ hcos => ⟨(h_vert φ).1, (hRR_x_ell φ hcos).2⟩,
    hRR_eff_cap,
    fun φ hcos => ⟨(h_vert φ).2, (hRL_x_ell φ hcos).2⟩,
    hRL_eff_cap,
    hRb_flat, hRb_ell⟩


theorem rbg_dogbone_profiles_isotopy : ∀ (R_R0 R_L0 R_bulb0 R_R1 R_L1 R_bulb1 : ℝ → ℝ),
      IsBoundedDogBoneProfiles R_R0 R_L0 R_bulb0 →
      IsBoundedDogBoneProfiles R_R1 R_L1 R_bulb1 →
      ∃ W_all : ℝ × ℝ → ℝ × ℝ,
        IsGlobalPosDiffeo2 W_all ∧
        W_all '' rbgDogBoneSet R_R0 R_L0 R_bulb0 = rbgDogBoneSet R_R1 R_L1 R_bulb1 :=
by
 let IsStarRayProfileMap (P₀ : ℝ × ℝ) (Q : ℝ × ℝ → ℝ × ℝ)
     (R_out R₀ R₁ : ℝ → ℝ) (W : ℝ × ℝ → ℝ × ℝ) : Prop :=
   IsGlobalPosDiffeo2 W ∧
   W P₀ = P₀ ∧
   (∀ p : ℝ × ℝ,
     R_out (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ≤
       (p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ∨
     R₀ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) =
       R₁ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) →
     W p = p) ∧
   (∀ p : ℝ × ℝ,
     ((p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ≤
         R₀ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ↔
       ((W p).1 - P₀.1) ^ 2 + ((W p).2 - P₀.2) ^ 2 ≤
         R₁ (polarAngle (Q ((W p).1 - P₀.1, (W p).2 - P₀.2))) ^ 2) ∧
     (R₀ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ≤
         (p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ↔
       R₁ (polarAngle (Q ((W p).1 - P₀.1, (W p).2 - P₀.2))) ^ 2 ≤
         ((W p).1 - P₀.1) ^ 2 + ((W p).2 - P₀.2) ^ 2))

 have symmStep_props :
    ContDiff ℝ (⊤ : ℕ∞) symmStep ∧
    (∀ u : ℝ, 0 ≤ symmStep u ∧ symmStep u ≤ 1) ∧
    (∀ u : ℝ, u ≤ 0 → symmStep u = 0) ∧
    (∀ u : ℝ, 1 ≤ u → symmStep u = 1) ∧
    (∀ u : ℝ, symmStep u + symmStep (1 - u) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold symmStep
    exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)
  · intro u
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    have h3 := Real.smoothTransition.nonneg (1 - u)
    have h4 := Real.smoothTransition.le_one (1 - u)
    constructor <;> linarith
  · intro u hu
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hu,
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · intro u hu
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hu,
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · intro u
    unfold symmStep
    have hsub : 1 - (1 - u) = u := by ring
    rw [hsub]
    ring

 have rbgTrap_props :
    ContDiff ℝ (⊤ : ℕ∞) rbgTrap ∧
    (∀ x : ℝ, HasDerivAt rbgTrap
      ((8 / 7 : ℝ) * (symmStep (8 * x) * symmStep (8 * (1 - x)))) x) ∧
    (∀ x : ℝ, 0 ≤ deriv rbgTrap x ∧ deriv rbgTrap x ≤ 8 / 7) ∧
    (∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → deriv rbgTrap x = 0) ∧
    (∀ x : ℝ, x ≤ 0 → rbgTrap x = 0) ∧
    (∀ x : ℝ, 1 ≤ x → rbgTrap x = 1) ∧
    (∀ x : ℝ, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1) := by
  obtain ⟨hs_sm, hs_bd, hs_le0, hs_ge1, hs_sum⟩ := symmStep_props
  let g : ℝ → ℝ := fun t => symmStep (8 * t) * symmStep (8 * (1 - t))
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g :=
    (hs_sm.comp (contDiff_const.mul contDiff_id)).mul
      (hs_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hg_cont : Continuous g := hg_sm.continuous
  have hg_bd : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1 := by
    intro t
    have h1 := hs_bd (8 * t)
    have h2 := hs_bd (8 * (1 - t))
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  have hg_zero_le : ∀ t : ℝ, t ≤ 0 → g t = 0 := by
    intro t ht
    show symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
    rw [hs_le0 (8 * t) (by linarith), zero_mul]
  have hg_zero_ge : ∀ t : ℝ, 1 ≤ t → g t = 0 := by
    intro t ht
    show symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
    rw [hs_le0 (8 * (1 - t)) (by linarith), mul_zero]
  have hTrap_hd : ∀ x : ℝ, HasDerivAt rbgTrap ((8 / 7 : ℝ) * g x) x := by
    intro x
    have hint : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, g t) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
    exact hint.const_mul (8 / 7 : ℝ)
  have hTrap_deriv : deriv rbgTrap = fun x => (8 / 7 : ℝ) * g x := by
    funext x
    exact (hTrap_hd x).deriv
  have hTrap_diff : Differentiable ℝ rbgTrap := fun x => (hTrap_hd x).differentiableAt
  have hTrap_sm : ContDiff ℝ (⊤ : ℕ∞) rbgTrap := by
    rw [contDiff_infty]
    intro k
    induction k with
    | zero => exact contDiff_zero.mpr hTrap_diff.continuous
    | succ k _ =>
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
      refine ⟨hTrap_diff, by simp, ?_⟩
      rw [hTrap_deriv]
      exact (contDiff_const.mul hg_sm).of_le (by simp)
  have hTrap_mono : Monotone rbgTrap := by
    apply monotone_of_deriv_nonneg hTrap_diff
    intro x
    rw [hTrap_deriv]
    exact mul_nonneg (by norm_num) (hg_bd x).1
  have hTrap_le0 : ∀ x : ℝ, x ≤ 0 → rbgTrap x = 0 := by
    intro x hx
    unfold rbgTrap
    have h_int : (∫ t in (0 : ℝ)..x, g t) = 0 := by
      rw [intervalIntegral.integral_symm]
      have h0 : (∫ t in x..(0 : ℝ), g t) = ∫ _ in x..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        exact hg_zero_le t ht.2
      rw [h0, intervalIntegral.integral_zero, neg_zero]
    rw [h_int, mul_zero]
  have hTrap_one : rbgTrap 1 = 1 := by
    let h_step : ℝ → ℝ := fun t => symmStep (8 * t)
    have hh_cont : Continuous h_step := hs_sm.continuous.comp (continuous_const.mul continuous_id)
    have hI1 : (∫ t in (0 : ℝ)..(1 / 8), g t) = ∫ t in (0 : ℝ)..(1 / 8), h_step t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ht
      show symmStep (8 * t) * symmStep (8 * (1 - t)) = symmStep (8 * t)
      rw [hs_ge1 (8 * (1 - t)) (by linarith [ht.2]), mul_one]
    have hI2 : (∫ t in (1 / 8 : ℝ)..(7 / 8), g t) = 3 / 4 := by
      have hc : (∫ t in (1 / 8 : ℝ)..(7 / 8), g t) = ∫ _ in (1 / 8 : ℝ)..(7 / 8), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at ht
        show symmStep (8 * t) * symmStep (8 * (1 - t)) = 1
        rw [hs_ge1 (8 * t) (by linarith [ht.1]), hs_ge1 (8 * (1 - t)) (by linarith [ht.2]), mul_one]
      rw [hc, intervalIntegral.integral_const]
      norm_num
    have hI3 : (∫ t in (7 / 8 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..(1 / 8), h_step t := by
      have hc : (∫ t in (7 / 8 : ℝ)..1, g t) = ∫ t in (7 / 8 : ℝ)..1, h_step (1 - t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (7 / 8 : ℝ) ≤ 1)] at ht
        show symmStep (8 * t) * symmStep (8 * (1 - t)) = symmStep (8 * (1 - t))
        rw [hs_ge1 (8 * t) (by linarith [ht.1]), one_mul]
      rw [hc, intervalIntegral.integral_comp_sub_left h_step 1]
      norm_num
    have h_pair : (∫ t in (0 : ℝ)..(1 / 8), h_step t) = 1 / 16 := by
      have hsub := intervalIntegral.integral_comp_sub_left h_step (1 / 8 : ℝ) (a := 0) (b := 1 / 8)
      rw [sub_self, sub_zero] at hsub
      have h_add : (∫ t in (0 : ℝ)..(1 / 8), h_step t) + (∫ t in (0 : ℝ)..(1 / 8), h_step (1 / 8 - t)) =
          ∫ t in (0 : ℝ)..(1 / 8), (h_step t + h_step (1 / 8 - t)) :=
        (intervalIntegral.integral_add (hh_cont.intervalIntegrable _ _)
          ((hh_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
      have h_sum1 : (∫ t in (0 : ℝ)..(1 / 8), (h_step t + h_step (1 / 8 - t))) = 1 / 8 := by
        have hc : (∫ t in (0 : ℝ)..(1 / 8), (h_step t + h_step (1 / 8 - t))) =
            ∫ _ in (0 : ℝ)..(1 / 8), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t _
          show symmStep (8 * t) + symmStep (8 * (1 / 8 - t)) = 1
          have heq : 8 * (1 / 8 - t) = 1 - 8 * t := by ring
          rw [heq]
          exact hs_sum (8 * t)
        rw [hc, intervalIntegral.integral_const]
        norm_num
      linarith
    have h_tot : (∫ t in (0 : ℝ)..1, g t) = 7 / 8 := by
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 8))
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 8) 1)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 8) (7 / 8))
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (7 / 8) 1)
      linarith
    unfold rbgTrap
    change (8 / 7 : ℝ) * (∫ t in (0 : ℝ)..1, g t) = 1
    rw [h_tot]
    norm_num
  have hTrap_ge1 : ∀ x : ℝ, 1 ≤ x → rbgTrap x = 1 := by
    intro x hx
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 x)
    have htail : (∫ t in (1 : ℝ)..x, g t) = 0 := by
      have hc : (∫ t in (1 : ℝ)..x, g t) = ∫ _ in (1 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        exact hg_zero_ge t ht.1
      rw [hc, intervalIntegral.integral_zero]
    have h1_val : (8 / 7 : ℝ) * (∫ t in (0 : ℝ)..1, g t) = 1 := hTrap_one
    unfold rbgTrap
    change (8 / 7 : ℝ) * (∫ t in (0 : ℝ)..x, g t) = 1
    rw [← hsplit, htail, add_zero]
    exact h1_val
  refine ⟨hTrap_sm, hTrap_hd, ?_, ?_, hTrap_le0, hTrap_ge1, ?_⟩
  · intro x
    rw [hTrap_deriv]
    exact ⟨mul_nonneg (by norm_num) (hg_bd x).1, by linarith [(hg_bd x).2]⟩
  · intro x hx
    rw [hTrap_deriv]
    dsimp only
    rcases hx with hx | hx
    · rw [hg_zero_le x hx, mul_zero]
    · rw [hg_zero_ge x hx, mul_zero]
  · intro x
    refine ⟨?_, ?_⟩
    · rcases le_total x 0 with hx | hx
      · rw [hTrap_le0 x hx]
      · calc (0 : ℝ) = rbgTrap 0 := (hTrap_le0 0 le_rfl).symm
          _ ≤ rbgTrap x := hTrap_mono hx
    · rcases le_total 1 x with hx | hx
      · rw [hTrap_ge1 x hx]
      · calc rbgTrap x ≤ rbgTrap 1 := hTrap_mono hx
          _ = 1 := hTrap_one

 have rbgWaistCap_props :
    (∀ φ : ℝ, rbgWaistCap (φ + Real.pi) = rbgWaistCap φ) ∧
    (∀ φ : ℝ,
      ((rbgWaistCap φ * Real.cos φ) / (15 / 16)) ^ 16 +
        ((rbgWaistCap φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) := by
  obtain ⟨_, _, _, _, hTrap_le0, _, hTrap_bd⟩ := rbgTrap_props
  refine ⟨?_, ?_⟩
  · intro φ
    unfold rbgWaistCap
    simp only [Real.sin_add_pi, neg_sq]
  · intro φ
    let s2 : ℝ := Real.sin φ ^ 2
    let w : ℝ := rbgTrap ((s2 - 1 / 2) / (1 / 4))
    let D : ℝ := (1 - w) + w * s2
    have hs2_0 : 0 ≤ s2 := sq_nonneg _
    have hs2_1 : s2 ≤ 1 := Real.sin_sq_le_one φ
    have hw_bd : 0 ≤ w ∧ w ≤ 1 := hTrap_bd _
    have hs2_le_D : s2 ≤ D := by
      have : D - s2 = (1 - w) * (1 - s2) := by ring
      nlinarith
    have hc2_le_D : Real.cos φ ^ 2 ≤ D := by
      have hcs : Real.cos φ ^ 2 = 1 - s2 := by
        linarith [Real.sin_sq_add_cos_sq φ]
      rw [hcs]
      rcases le_or_gt s2 (1 / 2) with hle | hgt
      · have hw0 : w = 0 := hTrap_le0 _ (by linarith)
        have hD1 : D = 1 := by dsimp [D]; rw [hw0]; ring
        linarith
      · have : D - (1 - s2) = s2 - w * (1 - s2) := by ring
        nlinarith
    have hD_pos : 0 < D := by
      have hcs := Real.sin_sq_add_cos_sq φ
      have : 1 ≤ 2 * D := by linarith
      linarith
    have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hcap_cos_sq : (rbgWaistCap φ * Real.cos φ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      change ((3 / 4 : ℝ) / Real.sqrt D * Real.cos φ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2
      have h1 : ((3 / 4 : ℝ) / Real.sqrt D * Real.cos φ) ^ 2 =
          (3 / 4 : ℝ) ^ 2 * Real.cos φ ^ 2 / D := by
        rw [div_mul_eq_mul_div, div_pow, mul_pow, hD_sq]
      rw [h1, div_le_iff₀ hD_pos]
      nlinarith
    have hcap_sin_sq : (rbgWaistCap φ * Real.sin φ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      change ((3 / 4 : ℝ) / Real.sqrt D * Real.sin φ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2
      have h1 : ((3 / 4 : ℝ) / Real.sqrt D * Real.sin φ) ^ 2 =
          (3 / 4 : ℝ) ^ 2 * s2 / D := by
        rw [div_mul_eq_mul_div, div_pow, mul_pow, hD_sq]
      rw [h1, div_le_iff₀ hD_pos]
      nlinarith
    have hterm1 : ((rbgWaistCap φ * Real.cos φ) / (15 / 16)) ^ 16 ≤ (4 / 5 : ℝ) ^ 16 := by
      have hsq : ((rbgWaistCap φ * Real.cos φ) / (15 / 16)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
        rw [div_pow, div_le_iff₀ (by norm_num)]
        linarith
      calc ((rbgWaistCap φ * Real.cos φ) / (15 / 16)) ^ 16
          = (((rbgWaistCap φ * Real.cos φ) / (15 / 16)) ^ 2) ^ 8 := by ring
        _ ≤ ((4 / 5 : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (sq_nonneg _) hsq 8
        _ = (4 / 5 : ℝ) ^ 16 := by ring
    have hterm2 : ((rbgWaistCap φ * Real.sin φ) / (98 / 128)) ^ 16 ≤ (48 / 49 : ℝ) ^ 16 := by
      have hsq : ((rbgWaistCap φ * Real.sin φ) / (98 / 128)) ^ 2 ≤ (48 / 49 : ℝ) ^ 2 := by
        rw [div_pow, div_le_iff₀ (by norm_num)]
        linarith
      calc ((rbgWaistCap φ * Real.sin φ) / (98 / 128)) ^ 16
          = (((rbgWaistCap φ * Real.sin φ) / (98 / 128)) ^ 2) ^ 8 := by ring
        _ ≤ ((48 / 49 : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (sq_nonneg _) hsq 8
        _ = (48 / 49 : ℝ) ^ 16 := by ring
    have hnum : (4 / 5 : ℝ) ^ 16 + (48 / 49 : ℝ) ^ 16 < 3 / 4 := by norm_num
    linarith

 have polarAngle_halfplanes :
    (∀ z : ℝ × ℝ, 0 < z.1 → polarAngle z = Real.arctan (z.2 / z.1)) ∧
    (∀ z : ℝ × ℝ, 0 < z.2 → polarAngle z = Real.pi / 2 - Real.arctan (z.1 / z.2)) ∧
    (∀ z : ℝ × ℝ, z.1 < 0 → polarAngle z = Real.pi + Real.arctan (z.2 / z.1)) ∧
    (∀ z : ℝ × ℝ, z.2 < 0 →
      polarAngle z = -(Real.pi / 2) - Real.arctan (z.1 / z.2) ∨
      polarAngle z = (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + 2 * Real.pi) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    unfold polarAngle
    simp only [hz, ↓reduceIte]
  · intro z hz2
    unfold polarAngle
    split_ifs with hz1
    · have hquot : 0 < z.1 / z.2 := div_pos hz1 hz2
      have hinv := Real.arctan_inv_of_pos hquot
      rw [inv_div] at hinv
      exact hinv
    · rfl
  · intro z hz1
    unfold polarAngle
    have hnot1 : ¬ (0 < z.1) := by linarith
    simp only [hnot1, ↓reduceIte]
    split_ifs with hz2
    · have hquot : z.1 / z.2 < 0 := div_neg_of_neg_of_pos hz1 hz2
      have hinv := Real.arctan_inv_of_neg hquot
      rw [inv_div] at hinv
      linarith
    · rfl
  · intro z hz2
    unfold polarAngle
    have hnot2 : ¬ (0 < z.2) := by linarith
    simp only [hnot2, ↓reduceIte]
    split_ifs with hz1 hz1_neg
    · left
      have hquot : z.1 / z.2 < 0 := div_neg_of_pos_of_neg hz1 hz2
      have hinv := Real.arctan_inv_of_neg hquot
      rw [inv_div] at hinv
      exact hinv
    · right
      have hquot : 0 < z.1 / z.2 := div_pos_of_neg_of_neg hz1_neg hz2
      have hinv := Real.arctan_inv_of_pos hquot
      rw [inv_div] at hinv
      linarith
    · left
      rfl

 have contDiffAt_comp_polarAngle :
     ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → (∀ α : ℝ, f (α + 2 * Real.pi) = f α) →
     ∀ {w : ℝ × ℝ}, w ≠ (0, 0) →
     ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => f (polarAngle z)) w := by
  intro f hf hper w hw
  obtain ⟨h1, h2, h3, h4⟩ := polarAngle_halfplanes
  have hw_cases : 0 < w.1 ∨ 0 < w.2 ∨ w.1 < 0 ∨ w.2 < 0 := by
    by_contra! h
    apply hw
    ext <;> linarith
  rcases hw_cases with hw1 | hw2 | hw1 | hw2
  · have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => f (Real.arctan (z.2 / z.1))) w :=
      hf.contDiffAt.comp w (Real.contDiff_arctan.contDiffAt.comp w
        (contDiffAt_snd.div contDiffAt_fst (ne_of_gt hw1)))
    apply hsm.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hw1] with z hz
    simp only [h1 z hz]
  · have hsm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => f (Real.pi / 2 - Real.arctan (z.1 / z.2))) w :=
      hf.contDiffAt.comp w (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp w
        (contDiffAt_fst.div contDiffAt_snd (ne_of_gt hw2))))
    apply hsm.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hw2] with z hz
    simp only [h2 z hz]
  · have hsm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => f (Real.pi + Real.arctan (z.2 / z.1))) w :=
      hf.contDiffAt.comp w (contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp w
        (contDiffAt_snd.div contDiffAt_fst (ne_of_lt hw1))))
    apply hsm.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hw1] with z hz
    simp only [h3 z hz]
  · have hsm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => f (-(Real.pi / 2) - Real.arctan (z.1 / z.2))) w :=
      hf.contDiffAt.comp w (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp w
        (contDiffAt_fst.div contDiffAt_snd (ne_of_lt hw2))))
    apply hsm.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hw2] with z hz
    rcases h4 z hz with heq | heq
    · simp only [heq]
    · simp only [heq, hper]

 have polarAngle_smul_pos : ∀ {t : ℝ}, 0 < t → ∀ (z : ℝ × ℝ),
     polarAngle (t * z.1, t * z.2) = polarAngle z := by
  intro t ht z
  have hneg : t * z.1 < 0 ↔ z.1 < 0 :=
    ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg ht h⟩
  unfold polarAngle
  simp only [mul_pos_iff_of_pos_left ht, hneg, mul_div_mul_left _ _ (ne_of_gt ht)]

 have polar_cos_sin : ∀ (z : ℝ × ℝ),
     (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
  intro z
  unfold polarAngle polarRadius
  split_ifs with hz1 hz2 hz1_neg
  · have h_rad : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = z.1 * Real.sqrt (1 + (z.2 / z.1) ^ 2) := by
      have h_eq : z.1 ^ 2 + z.2 ^ 2 = z.1 ^ 2 * (1 + (z.2 / z.1) ^ 2) := by
        field_simp [ne_of_gt hz1]
      rw [h_eq, Real.sqrt_mul (sq_nonneg z.1), Real.sqrt_sq hz1.le]
    rw [h_rad, Real.cos_arctan, Real.sin_arctan]
    set sq := Real.sqrt (1 + (z.2 / z.1) ^ 2)
    have h_pos : 0 < sq := Real.sqrt_pos.mpr (by positivity)
    ext <;> (dsimp; field_simp [ne_of_gt h_pos, ne_of_gt hz1])
  · have h_rad : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = z.2 * Real.sqrt (1 + (z.1 / z.2) ^ 2) := by
      have h_eq : z.1 ^ 2 + z.2 ^ 2 = z.2 ^ 2 * (1 + (z.1 / z.2) ^ 2) := by
        field_simp [ne_of_gt hz2]; ring
      rw [h_eq, Real.sqrt_mul (sq_nonneg z.2), Real.sqrt_sq hz2.le]
    rw [h_rad, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
    set sq := Real.sqrt (1 + (z.1 / z.2) ^ 2)
    have h_pos : 0 < sq := Real.sqrt_pos.mpr (by positivity)
    ext <;> (dsimp; field_simp [ne_of_gt h_pos, ne_of_gt hz2])
  · have h_rad : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = (-z.1) * Real.sqrt (1 + (z.2 / z.1) ^ 2) := by
      have h_eq : z.1 ^ 2 + z.2 ^ 2 = (-z.1) ^ 2 * (1 + (z.2 / z.1) ^ 2) := by
        field_simp [ne_of_lt hz1_neg]
      rw [h_eq, Real.sqrt_mul (sq_nonneg (-z.1)), Real.sqrt_sq (by linarith)]
    have h_add : Real.pi + Real.arctan (z.2 / z.1) = Real.arctan (z.2 / z.1) + Real.pi := add_comm _ _
    rw [h_rad, h_add, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
    set sq := Real.sqrt (1 + (z.2 / z.1) ^ 2)
    have h_pos : 0 < sq := Real.sqrt_pos.mpr (by positivity)
    ext <;> (dsimp; field_simp [ne_of_gt h_pos, ne_of_lt hz1_neg])
  · have hz1_eq : z.1 = 0 := by linarith
    have hz2_le : z.2 ≤ 0 := by linarith
    have h_rad : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = -z.2 := by
      rw [hz1_eq, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs, abs_of_nonpos hz2_le]
    rw [h_rad, hz1_eq, zero_div, Real.arctan_zero, sub_zero, Real.cos_neg, Real.cos_pi_div_two,
      Real.sin_neg, Real.sin_pi_div_two]
    ext <;> simp [hz1_eq]

 have polarAngle_neg_periodic :
     ∀ {f : ℝ → ℝ}, (∀ α : ℝ, f (α + 2 * Real.pi) = f α) →
     ∀ {z : ℝ × ℝ}, z ≠ (0, 0) →
     f (polarAngle (-z.1, -z.2)) = f (polarAngle z + Real.pi) := by
  intro f hper z hz
  obtain ⟨h1, h2, h3, _⟩ := polarAngle_halfplanes
  rcases lt_trichotomy z.1 0 with hz1 | hz1 | hz1
  · have hp1 : polarAngle (-z.1, -z.2) = Real.arctan ((-z.2) / (-z.1)) :=
      h1 (-z.1, -z.2) (by linarith)
    have hp2 : polarAngle z = Real.pi + Real.arctan (z.2 / z.1) := h3 z hz1
    rw [neg_div_neg_eq] at hp1
    have heq : polarAngle z + Real.pi = polarAngle (-z.1, -z.2) + 2 * Real.pi := by linarith
    rw [heq, hper]
  · have hz2_ne : z.2 ≠ 0 := by
      intro h0
      exact hz (Prod.ext hz1 h0)
    rcases lt_or_gt_of_ne hz2_ne with hz2 | hz2
    · have hp1 : polarAngle (-z.1, -z.2) = Real.pi / 2 := by
        rw [h2 (-z.1, -z.2) (by linarith), hz1, neg_zero, zero_div, Real.arctan_zero, sub_zero]
      have hp2 : polarAngle z = -(Real.pi / 2) := by
        unfold polarAngle
        have hn2 : ¬ (0 < z.2) := by linarith
        simp only [hz1, hn2, lt_self_iff_false, ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]
      have heq : polarAngle (-z.1, -z.2) = polarAngle z + Real.pi := by linarith
      rw [heq]
    · have hp1 : polarAngle (-z.1, -z.2) = -(Real.pi / 2) := by
        unfold polarAngle
        have hn2 : ¬ (0 < -z.2) := by linarith
        simp only [hz1, neg_zero, hn2, lt_self_iff_false, ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]
      have hp2 : polarAngle z = Real.pi / 2 := by
        rw [h2 z hz2, hz1, zero_div, Real.arctan_zero, sub_zero]
      have heq : polarAngle z + Real.pi = polarAngle (-z.1, -z.2) + 2 * Real.pi := by linarith
      rw [heq, hper]
  · have hp1 : polarAngle (-z.1, -z.2) = Real.pi + Real.arctan ((-z.2) / (-z.1)) :=
      h3 (-z.1, -z.2) (by linarith)
    have hp2 : polarAngle z = Real.arctan (z.2 / z.1) := h1 z hz1
    rw [neg_div_neg_eq] at hp1
    have heq : polarAngle (-z.1, -z.2) = polarAngle z + Real.pi := by linarith
    rw [heq]

 have det2Linear_comp : ∀ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
     det2Linear (L₂.comp L₁) = det2Linear L₂ * det2Linear L₁ := by
  intro L₁ L₂
  have hdecomp : ∀ p : ℝ × ℝ, p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    intro p; ext <;> simp
  have h10 : L₂ (L₁ (1, 0)) = (L₁ (1, 0)).1 • L₂ (1, 0) + (L₁ (1, 0)).2 • L₂ (0, 1) := by
    conv_lhs => rw [hdecomp (L₁ (1, 0))]
    rw [map_add, map_smul, map_smul]
  have h01 : L₂ (L₁ (0, 1)) = (L₁ (0, 1)).1 • L₂ (1, 0) + (L₁ (0, 1)).2 • L₂ (0, 1) := by
    conv_lhs => rw [hdecomp (L₁ (0, 1))]
    rw [map_add, map_smul, map_smul]
  simp only [det2Linear, ContinuousLinearMap.comp_apply, h10, h01,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

 have isGlobalPosDiffeo2_comp : ∀ {F G : ℝ × ℝ → ℝ × ℝ},
     IsGlobalPosDiffeo2 F → IsGlobalPosDiffeo2 G → IsGlobalPosDiffeo2 (G ∘ F) := by
  intro F G hF hG
  rcases hF with ⟨hF_sm, hF_bij, hF_det⟩
  rcases hG with ⟨hG_sm, hG_bij, hG_det⟩
  refine ⟨hG_sm.comp hF_sm, hG_bij.comp hF_bij, fun z => ?_⟩
  have hdF : DifferentiableAt ℝ F z := hF_sm.contDiffAt.differentiableAt (by simp)
  have hdG : DifferentiableAt ℝ G (F z) := hG_sm.contDiffAt.differentiableAt (by simp)
  rw [fderiv_comp z hdG hdF, det2Linear_comp]
  exact mul_pos (hG_det (F z)) (hF_det z)

 have isGlobalPosDiffeo2_id : IsGlobalPosDiffeo2 (fun p : ℝ × ℝ => p) := by
  refine ⟨contDiff_id, Function.bijective_id, fun z => ?_⟩
  have hfd : HasFDerivAt (fun p : ℝ × ℝ => p) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    hasFDerivAt_id z
  rw [hfd.fderiv]
  unfold det2Linear
  norm_num

 have isGlobalPosDiffeo2_neg : IsGlobalPosDiffeo2 (fun p : ℝ × ℝ => (-p.1, -p.2)) := by
  let J : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, -p.2)
  have hinv : Function.LeftInverse J J := by
    intro p; ext <;> simp [J]
  refine ⟨contDiff_fst.neg.prodMk contDiff_snd.neg, ⟨hinv.injective, hinv.surjective⟩, fun z => ?_⟩
  have hfd : HasFDerivAt J
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hasFDerivAt_fst.neg).prodMk (hasFDerivAt_snd.neg)
  rw [hfd.fderiv]
  unfold det2Linear
  norm_num

 have periodic_reduce_Icc : ∀ {g : ℝ → ℝ}, (∀ α : ℝ, g (α + 2 * Real.pi) = g α) →
     ∀ (α : ℝ), ∃ α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g α = g α₀ := by
  intro g hper α
  have hper_nat : ∀ n : ℕ, ∀ x : ℝ, g (x + (n : ℝ) * (2 * Real.pi)) = g x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have heq : x + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [heq, hper, ih]
  have hper_int : ∀ k : ℤ, ∀ x : ℝ, g (x + (k : ℝ) * (2 * Real.pi)) = g x := by
    intro k x
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact mod_cast hper_nat n x
    · symm
      calc g x = g ((x + ((- (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi)) := by
            congr 1; push_cast; ring
        _ = g (x + ((- (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) := hper_nat n _
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let k : ℤ := Int.floor (α / (2 * Real.pi))
  let α₀ : ℝ := α - (k : ℝ) * (2 * Real.pi)
  refine ⟨α₀, ⟨?_, ?_⟩, ?_⟩
  · have hfl : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hfl
    dsimp [α₀]
    linarith
  · have hlt : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt
    dsimp [α₀]
    linarith
  · have heq : α = α₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [α₀]; ring
    conv_lhs => rw [heq]
    exact hper_int k α₀

 have rbg_star_ray_single_step :
     ∀ (P₀ : ℝ × ℝ) (Q : ℝ × ℝ → ℝ × ℝ) (r_lo r_hi : ℝ) (R_out A B : ℝ → ℝ),
     ContDiff ℝ (⊤ : ℕ∞) Q →
     (∀ t : ℝ, 0 < t → ∀ z : ℝ × ℝ, Q (t * z.1, t * z.2) = (t * (Q z).1, t * (Q z).2)) →
     (∀ z : ℝ × ℝ, (Q z).1 ^ 2 + (Q z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2) →
     0 < r_lo → r_hi ∈ Set.Ioo (0 : ℝ) 1 →
     ContDiff ℝ (⊤ : ℕ∞) R_out →
     (∀ α, R_out (α + 2 * Real.pi) = R_out α) →
     (∀ α, 0 < R_out α) →
     ContDiff ℝ (⊤ : ℕ∞) A → (∀ α, A (α + 2 * Real.pi) = A α) →
     ContDiff ℝ (⊤ : ℕ∞) B → (∀ α, B (α + 2 * Real.pi) = B α) →
     (∀ α, r_lo ≤ A α ∧ A α ≤ r_hi * R_out α) →
     (∀ α, r_lo ≤ B α) →
     (∀ α, |B α - A α| ≤ r_lo / (2 * (5 + 3 / (1 - r_hi)))) →
     ∃ W : ℝ × ℝ → ℝ × ℝ,
       IsGlobalPosDiffeo2 W ∧
       W P₀ = P₀ ∧
       (∀ p : ℝ × ℝ,
         polarAngle (Q ((W p).1 - P₀.1, (W p).2 - P₀.2)) =
           polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ∧
       (∀ p : ℝ × ℝ,
         R_out (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ≤
           (p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ∨
         A (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) =
           B (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) →
         W p = p) ∧
       (∀ p : ℝ × ℝ,
         ((p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ≤
             A (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ↔
           ((W p).1 - P₀.1) ^ 2 + ((W p).2 - P₀.2) ^ 2 ≤
             B (polarAngle (Q ((W p).1 - P₀.1, (W p).2 - P₀.2))) ^ 2) ∧
         (A (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ≤
             (p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ↔
           B (polarAngle (Q ((W p).1 - P₀.1, (W p).2 - P₀.2))) ^ 2 ≤
             ((W p).1 - P₀.1) ^ 2 + ((W p).2 - P₀.2) ^ 2)) := by
  intro P₀ Q r_lo r_hi R_out A B hQ_sm hQ_pos hQ_norm hr_lo hr_hi
    hRout_sm hRout_per hRout_pos hA_sm hA_per hB_sm hB_per hA_bounds hB_lo hstep
  obtain ⟨hTrap_sm, hTrap_hd, hTrap_dbd, hTrap_dzero, hTrap_le0, hTrap_ge1, hTrap_bd⟩ :=
    rbgTrap_props
  have h1mr : 0 < 1 - r_hi := by linarith [hr_hi.2]
  let C_h : ℝ := 5 + 3 / (1 - r_hi)
  have hCh_gt8 : 8 < C_h := by
    dsimp [C_h]
    have : 3 < 3 / (1 - r_hi) := by
      rw [lt_div_iff₀ h1mr]
      linarith [hr_hi.1]
    linarith
  have hCh_pos : 0 < C_h := by linarith
  let χ_in : ℝ → ℝ := fun u => rbgTrap (4 * u - 2)
  let χ_out : ℝ → ℝ := fun v => 1 - rbgTrap (2 * (v - r_hi) / (1 - r_hi))
  let Δ : ℝ → ℝ := fun α => (B α - A α) / A α
  have hA_pos : ∀ α, 0 < A α := fun α => lt_of_lt_of_le hr_lo (hA_bounds α).1
  have hB_pos : ∀ α, 0 < B α := fun α => lt_of_lt_of_le hr_lo (hB_lo α)
  have hΔ_sm : ContDiff ℝ (⊤ : ℕ∞) Δ :=
    (hB_sm.sub hA_sm).div hA_sm (fun α => ne_of_gt (hA_pos α))
  have hΔ_per : ∀ α, Δ (α + 2 * Real.pi) = Δ α := by
    intro α; dsimp [Δ]; rw [hA_per, hB_per]
  have hΔ_bound : ∀ α, |Δ α| ≤ 1 / (2 * C_h) := by
    intro α
    dsimp [Δ]
    rw [abs_div, abs_of_pos (hA_pos α), div_le_iff₀ (hA_pos α)]
    have h1 := hstep α
    have h2 : r_lo / (2 * C_h) ≤ 1 / (2 * C_h) * A α := by
      rw [div_eq_mul_inv, one_div, mul_comm (r_lo) _]
      exact mul_le_mul_of_nonneg_left (hA_bounds α).1 (by positivity)
    linarith
  have hΔ_lt16 : ∀ α, |Δ α| ≤ 1 / 16 := by
    intro α
    have h1 := hΔ_bound α
    have h2 : 1 / (2 * C_h) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  let s : ℝ × ℝ → ℝ := fun z =>
    1 + χ_in (polarRadius z / r_lo) *
        χ_out (polarRadius z / R_out (polarAngle (Q z))) *
        Δ (polarAngle (Q z))
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (s z * z.1, s z * z.2)
  let W : ℝ × ℝ → ℝ × ℝ := fun p => P₀ + F (p - P₀)

  have hχin_bd : ∀ u, 0 ≤ χ_in u ∧ χ_in u ≤ 1 := fun u => hTrap_bd _
  have hχout_bd : ∀ v, 0 ≤ χ_out v ∧ χ_out v ≤ 1 := by
    intro v
    have h := hTrap_bd (2 * (v - r_hi) / (1 - r_hi))
    exact ⟨by linarith, by linarith⟩
  have hs_lo : ∀ z : ℝ × ℝ, 15 / 16 ≤ s z := by
    intro z
    dsimp [s]
    have h1 := hχin_bd (polarRadius z / r_lo)
    have h2 := hχout_bd (polarRadius z / R_out (polarAngle (Q z)))
    have hprod_bd : 0 ≤ χ_in (polarRadius z / r_lo) *
        χ_out (polarRadius z / R_out (polarAngle (Q z))) ∧
        χ_in (polarRadius z / r_lo) *
        χ_out (polarRadius z / R_out (polarAngle (Q z))) ≤ 1 :=
      ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
    have h3 := abs_le.mp (hΔ_lt16 (polarAngle (Q z)))
    nlinarith
  have hs_pos : ∀ z : ℝ × ℝ, 0 < s z := fun z => by linarith [hs_lo z]

  have hs_ball : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < (r_lo / 2) ^ 2 → s z = 1 := by
    intro z hz
    have hrad : polarRadius z < r_lo / 2 := by
      unfold polarRadius
      exact (Real.sqrt_lt' (by positivity)).mpr hz
    have hu : 4 * (polarRadius z / r_lo) - 2 ≤ 0 := by
      have : polarRadius z / r_lo < 1 / 2 := by
        rw [div_lt_iff₀ hr_lo]
        linarith
      linarith
    have h0 : χ_in (polarRadius z / r_lo) = 0 := hTrap_le0 _ hu
    dsimp [s]
    rw [h0, zero_mul, zero_mul, add_zero]

  have hs_sm : ContDiff ℝ (⊤ : ℕ∞) s := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    by_cases hz₀ : z₀ = (0, 0)
    · subst hz₀
      have hopen : IsOpen {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (r_lo / 2) ^ 2} :=
        isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (r_lo / 2) ^ 2} := by
        show (0 : ℝ) ^ 2 + 0 ^ 2 < (r_lo / 2) ^ 2
        have : (0 : ℝ) < (r_lo / 2) ^ 2 := by positivity
        linarith
      apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hmem] with z hz
      exact hs_ball z hz
    · have hnorm_pos : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := by
        by_contra! hle
        apply hz₀
        ext <;> nlinarith [sq_nonneg z₀.1, sq_nonneg z₀.2]
      have hQz₀_ne : Q z₀ ≠ (0, 0) := by
        intro h0
        have := hQ_norm z₀
        rw [h0] at this
        dsimp at this
        linarith
      have hrad_sm : ContDiffAt ℝ (⊤ : ℕ∞) polarRadius z₀ :=
        ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt (ne_of_gt hnorm_pos)
      have hRout_z : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => R_out (polarAngle (Q z))) z₀ :=
        (contDiffAt_comp_polarAngle hRout_sm hRout_per hQz₀_ne).comp z₀ hQ_sm.contDiffAt
      have hΔ_z : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Δ (polarAngle (Q z))) z₀ :=
        (contDiffAt_comp_polarAngle hΔ_sm hΔ_per hQz₀_ne).comp z₀ hQ_sm.contDiffAt
      have hχin_sm : ContDiff ℝ (⊤ : ℕ∞) χ_in :=
        hTrap_sm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      have hχout_sm : ContDiff ℝ (⊤ : ℕ∞) χ_out :=
        contDiff_const.sub (hTrap_sm.comp
          ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const (1 - r_hi)))
      exact contDiffAt_const.add
        (((hχin_sm.contDiffAt.comp z₀ (hrad_sm.div_const r_lo)).mul
          (hχout_sm.contDiffAt.comp z₀ (hrad_sm.div hRout_z (ne_of_gt (hRout_pos _))))).mul hΔ_z)

  have hF_sm : ContDiff ℝ (⊤ : ℕ∞) F :=
    (hs_sm.mul contDiff_fst).prodMk (hs_sm.mul contDiff_snd)
  have hW_sm : ContDiff ℝ (⊤ : ℕ∞) W :=
    contDiff_const.add (hF_sm.comp (contDiff_id.sub contDiff_const))

  
  let h_ray : ℝ → ℝ → ℝ := fun α ρ =>
    ρ * χ_in (ρ / r_lo) * χ_out (ρ / R_out α)
  let f_ray : ℝ → ℝ → ℝ := fun α ρ => ρ + Δ α * h_ray α ρ

  have hf_ray_eq : ∀ α ρ, f_ray α ρ =
      ρ * (1 + χ_in (ρ / r_lo) * χ_out (ρ / R_out α) * Δ α) := by
    intro α ρ; dsimp [f_ray, h_ray]; ring

  have hf_ray_deriv : ∀ α : ℝ, ∀ ρ : ℝ,
      ∃ d : ℝ, HasDerivAt (f_ray α) d ρ ∧ (0 ≤ ρ → 1 / 2 ≤ d) := by
    intro α ρ
    have hd_u : HasDerivAt (fun x => χ_in (x / r_lo))
        (deriv rbgTrap (4 * (ρ / r_lo) - 2) * (4 / r_lo)) ρ := by
      have h1 : HasDerivAt (fun x => 4 * (x / r_lo) - 2) (4 / r_lo) ρ := by
        have ha := (((hasDerivAt_id ρ).div_const r_lo).const_mul 4).sub_const 2
        have heq : 4 * (1 / r_lo) = 4 / r_lo := by ring
        rwa [heq] at ha
      have h2 := (hTrap_hd (4 * (ρ / r_lo) - 2)).comp ρ h1
      rw [← (hTrap_hd (4 * (ρ / r_lo) - 2)).deriv] at h2
      exact h2
    have hd_v : HasDerivAt (fun x => χ_out (x / R_out α))
        (-(deriv rbgTrap (2 * (ρ / R_out α - r_hi) / (1 - r_hi)) *
          (2 / ((1 - r_hi) * R_out α)))) ρ := by
      have h1 : HasDerivAt (fun x => 2 * (x / R_out α - r_hi) / (1 - r_hi))
          (2 / ((1 - r_hi) * R_out α)) ρ := by
        have ha := ((((hasDerivAt_id ρ).div_const (R_out α)).sub_const r_hi).const_mul 2).div_const
          (1 - r_hi)
        have heq : 2 * (1 / R_out α) / (1 - r_hi) = 2 / ((1 - r_hi) * R_out α) := by
          field_simp [ne_of_gt h1mr, ne_of_gt (hRout_pos α)]
        rwa [heq] at ha
      have h2 := (hasDerivAt_const ρ (1 : ℝ)).sub
        ((hTrap_hd (2 * (ρ / R_out α - r_hi) / (1 - r_hi))).comp ρ h1)
      rw [← (hTrap_hd _).deriv, zero_sub] at h2
      exact h2
    have hd_h : HasDerivAt (h_ray α)
        ((1 * χ_in (ρ / r_lo) + ρ * (deriv rbgTrap (4 * (ρ / r_lo) - 2) * (4 / r_lo))) *
          χ_out (ρ / R_out α) +
        (ρ * χ_in (ρ / r_lo)) *
          (-(deriv rbgTrap (2 * (ρ / R_out α - r_hi) / (1 - r_hi)) *
            (2 / ((1 - r_hi) * R_out α))))) ρ :=
      (((hasDerivAt_id ρ).mul hd_u).mul hd_v)
    have hd_f : HasDerivAt (f_ray α) _ ρ :=
      (hasDerivAt_id ρ).add (hd_h.const_mul (Δ α))
    refine ⟨_, hd_f, fun hρ => ?_⟩
    set u := ρ / r_lo
    set v := ρ / R_out α
    have hu0 : 0 ≤ u := div_nonneg hρ hr_lo.le
    have hv0 : 0 ≤ v := div_nonneg hρ (hRout_pos α).le
    set du := deriv rbgTrap (4 * u - 2)
    set dv := deriv rbgTrap (2 * (v - r_hi) / (1 - r_hi))
    have hdu0 : 0 ≤ du := (hTrap_dbd (4 * u - 2)).1
    have hdv0 : 0 ≤ dv := (hTrap_dbd (2 * (v - r_hi) / (1 - r_hi))).1
    have hdu_bd : 0 ≤ u * (4 * du) ∧ u * (4 * du) ≤ 24 / 7 := by
      rcases le_or_gt (3 / 4 : ℝ) u with hge | hlt
      · have hz : du = 0 := hTrap_dzero _ (Or.inr (by linarith))
        rw [hz]; norm_num
      · have hbd := hTrap_dbd (4 * u - 2)
        exact ⟨by positivity, by nlinarith⟩
    have hdv_bd : 0 ≤ v * (2 / (1 - r_hi) * dv) ∧
        v * (2 / (1 - r_hi) * dv) ≤ 16 / (7 * (1 - r_hi)) := by
      rcases le_or_gt ((1 + r_hi) / 2) v with hge | hlt
      · have h1 : 1 ≤ 2 * (v - r_hi) / (1 - r_hi) := by
          rw [le_div_iff₀ h1mr]; linarith
        have hz : dv = 0 := hTrap_dzero _ (Or.inr h1)
        rw [hz, mul_zero, mul_zero]
        exact ⟨le_rfl, by positivity⟩
      · have hv1 : v ≤ 1 := by linarith [hr_hi.2]
        have hbd := hTrap_dbd (2 * (v - r_hi) / (1 - r_hi))
        have h_coeff : 0 ≤ 2 / (1 - r_hi) := by positivity
        refine ⟨by positivity, ?_⟩
        have h_step1 : v * (2 / (1 - r_hi) * dv) ≤ 1 * (2 / (1 - r_hi) * (8 / 7)) := by
          have : 2 / (1 - r_hi) * dv ≤ 2 / (1 - r_hi) * (8 / 7) :=
            mul_le_mul_of_nonneg_left hbd.2 h_coeff
          exact mul_le_mul hv1 this (by positivity) zero_le_one
        have heq : (1 : ℝ) * (2 / (1 - r_hi) * (8 / 7)) = 16 / (7 * (1 - r_hi)) := by
          field_simp [ne_of_gt h1mr]; ring
        linarith
    have h_alg :
        (1 * χ_in u + ρ * (du * (4 / r_lo))) * χ_out v +
          ρ * χ_in u * -(dv * (2 / ((1 - r_hi) * R_out α))) =
        χ_in u * χ_out v + (u * (4 * du)) * χ_out v -
          χ_in u * (v * (2 / (1 - r_hi) * dv)) := by
      dsimp [u, v]
      field_simp [ne_of_gt hr_lo, ne_of_gt (hRout_pos α), ne_of_gt h1mr]
      ring
    set h' := (1 * χ_in u + ρ * (du * (4 / r_lo))) * χ_out v +
        ρ * χ_in u * -(dv * (2 / ((1 - r_hi) * R_out α)))
    have hh'_abs : |h'| ≤ C_h := by
      rw [h_alg, abs_le]
      have hcin := hχin_bd u
      have hcout := hχout_bd v
      have h_3 : 16 / (7 * (1 - r_hi)) ≤ 3 / (1 - r_hi) := by
        rw [div_le_div_iff₀ (by positivity) h1mr]
        linarith
      constructor <;> dsimp [C_h] <;> nlinarith
    have hΔ_abs := hΔ_bound α
    have hprod_le : |Δ α * h'| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |Δ α| * |h'| ≤ (1 / (2 * C_h)) * C_h :=
            mul_le_mul hΔ_abs hh'_abs (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hCh_pos]
    have hprod_lo := (abs_le.mp hprod_le).1
    linarith

  have hf_ray_mono : ∀ α : ℝ, StrictMonoOn (f_ray α) (Set.Ici 0) := by
    intro α
    have hdiff : Differentiable ℝ (f_ray α) := fun ρ =>
      (hf_ray_deriv α ρ).choose_spec.1.differentiableAt
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff.continuous.continuousOn
    intro ρ hρ
    obtain ⟨d, hd, hpos⟩ := hf_ray_deriv α ρ
    rw [hd.deriv]
    have h0 : 0 ≤ ρ := interior_subset hρ
    linarith [hpos h0]

  have hf_ray_zero : ∀ α : ℝ, f_ray α 0 = 0 := by
    intro α; rw [hf_ray_eq]; ring

  have hf_ray_out : ∀ α ρ : ℝ, R_out α ≤ ρ → f_ray α ρ = ρ := by
    intro α ρ hρ
    have hv1 : 1 ≤ ρ / R_out α := (one_le_div (hRout_pos α)).mpr hρ
    have harg : 1 ≤ 2 * (ρ / R_out α - r_hi) / (1 - r_hi) := by
      rw [le_div_iff₀ h1mr]; linarith [hr_hi.2]
    have hcout0 : χ_out (ρ / R_out α) = 0 := by
      dsimp [χ_out]; rw [hTrap_ge1 _ harg, sub_self]
    rw [hf_ray_eq, hcout0, mul_zero, zero_mul, add_zero, mul_one]

  have hf_ray_AB : ∀ α : ℝ, f_ray α (A α) = B α := by
    intro α
    have hcin1 : χ_in (A α / r_lo) = 1 := by
      have h1 : 1 ≤ A α / r_lo := (one_le_div hr_lo).mpr (hA_bounds α).1
      exact hTrap_ge1 _ (by linarith)
    have hcout1 : χ_out (A α / R_out α) = 1 := by
      have h1 : A α / R_out α ≤ r_hi := (div_le_iff₀ (hRout_pos α)).mpr (hA_bounds α).2
      have harg : 2 * (A α / R_out α - r_hi) / (1 - r_hi) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) h1mr.le
      dsimp [χ_out]; rw [hTrap_le0 _ harg, sub_zero]
    rw [hf_ray_eq, hcin1, hcout1, one_mul, one_mul]
    dsimp [Δ]
    field_simp [ne_of_gt (hA_pos α)]
    ring

  have hF_ang : ∀ z : ℝ × ℝ, polarAngle (Q (F z)) = polarAngle (Q z) := by
    intro z
    dsimp [F]
    rw [hQ_pos (s z) (hs_pos z) z, polarAngle_smul_pos (hs_pos z) (Q z)]

  have hF_rad : ∀ z : ℝ × ℝ, polarRadius (F z) = f_ray (polarAngle (Q z)) (polarRadius z) := by
    intro z
    rw [hf_ray_eq]
    change Real.sqrt ((s z * z.1) ^ 2 + (s z * z.2) ^ 2) = polarRadius z * s z
    have heq : (s z * z.1) ^ 2 + (s z * z.2) ^ 2 = (s z) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg (s z)), Real.sqrt_sq (hs_pos z).le]
    unfold polarRadius
    ring

  
  have hF_det : ∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ F z) := by
    intro z
    by_cases hz : z = (0, 0)
    · subst hz
      have hopen : IsOpen {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < (r_lo / 2) ^ 2} :=
        isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < (r_lo / 2) ^ 2} := by
        show (0 : ℝ) ^ 2 + 0 ^ 2 < (r_lo / 2) ^ 2
        have : (0 : ℝ) < (r_lo / 2) ^ 2 := by positivity
        linarith
      have hfd_id : HasFDerivAt F (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) := by
        apply (hasFDerivAt_id (0, 0)).congr_of_eventuallyEq
        filter_upwards [hopen.mem_nhds hmem] with w hw
        dsimp [F]
        rw [hs_ball w hw, one_mul, one_mul]
      rw [hfd_id.fderiv]
      unfold det2Linear
      norm_num
    · have hs_fd : HasFDerivAt s (fderiv ℝ s z) z :=
        (hs_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      set ds := fderiv ℝ s z
      have hfd_F : HasFDerivAt F
          ((s z • ContinuousLinearMap.fst ℝ ℝ ℝ + z.1 • ds).prod
           (s z • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • ds)) z :=
        (hs_fd.mul hasFDerivAt_fst).prodMk (hs_fd.mul hasFDerivAt_snd)
      have hdet_eq : det2Linear (fderiv ℝ F z) = s z * (s z + ds z) := by
        rw [hfd_F.fderiv]
        have hds_z : z.1 * ds (1, 0) + z.2 * ds (0, 1) = ds z := by
          have hz_eq : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
            ext <;> simp
          conv_rhs => rw [hz_eq, map_add, map_smul, map_smul]
          simp
        unfold det2Linear
        dsimp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        calc (s z * 1 + z.1 * ds (1, 0)) * (s z * 1 + z.2 * ds (0, 1)) -
              (s z * 0 + z.2 * ds (1, 0)) * (s z * 0 + z.1 * ds (0, 1))
            = s z * (s z + (z.1 * ds (1, 0) + z.2 * ds (0, 1))) := by ring
          _ = s z * (s z + ds z) := by rw [hds_z]
      
      let γ : ℝ → ℝ × ℝ := fun t => (t * z.1, t * z.2)
      have hγ1 : γ 1 = z := by ext <;> simp [γ]
      have hγ_hd : HasDerivAt γ z 1 := by
        have h1 := (hasDerivAt_id (1 : ℝ)).mul_const z.1
        have h2 := (hasDerivAt_id (1 : ℝ)).mul_const z.2
        rw [one_mul] at h1 h2
        exact h1.prodMk h2
      have hsγ_hd : HasDerivAt (fun t => t * s (γ t)) (s z + ds z) 1 := by
        have hs_fd1 : HasFDerivAt s ds (γ 1) := hγ1.symm ▸ hs_fd
        have hc : HasDerivAt (fun t => s (γ t)) (ds z) 1 := hs_fd1.comp_hasDerivAt 1 hγ_hd
        have hm : HasDerivAt (fun t : ℝ => t * s (γ t)) (1 * s (γ 1) + (1 : ℝ) * ds z) 1 :=
          (hasDerivAt_id (1 : ℝ)).mul hc
        rw [hγ1, one_mul, one_mul] at hm
        exact hm
      let ρ₀ := polarRadius z
      let α₀ := polarAngle (Q z)
      have hρ₀_pos : 0 < ρ₀ := by
        dsimp [ρ₀]
        unfold polarRadius
        apply Real.sqrt_pos.mpr
        by_contra! hle
        apply hz
        ext <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      obtain ⟨d₀, hd₀, hd₀_ge⟩ := hf_ray_deriv α₀ ρ₀
      have h_rhs_hd : HasDerivAt (fun t => (1 / ρ₀) * f_ray α₀ (t * ρ₀)) d₀ 1 := by
        have h1 : HasDerivAt (fun t => t * ρ₀) ρ₀ 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const ρ₀
        have hd₀' : HasDerivAt (f_ray α₀) d₀ (1 * ρ₀) := by rwa [one_mul]
        have h2 : HasDerivAt ((f_ray α₀) ∘ (fun t => t * ρ₀)) (d₀ * ρ₀) 1 :=
          hd₀'.comp 1 h1
        have h3 : HasDerivAt (fun t => (1 / ρ₀) * f_ray α₀ (t * ρ₀)) ((1 / ρ₀) * (d₀ * ρ₀)) 1 :=
          h2.const_mul (1 / ρ₀)
        have hcancel : (1 / ρ₀) * (d₀ * ρ₀) = d₀ := by field_simp [ne_of_gt hρ₀_pos]
        rwa [hcancel] at h3
      have h_ev : (fun t => t * s (γ t)) =ᶠ[nhds 1] (fun t => (1 / ρ₀) * f_ray α₀ (t * ρ₀)) := by
        filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
        have ht_pos : 0 < t := ht
        have hrad_t : polarRadius (γ t) = t * ρ₀ := by
          dsimp [γ, ρ₀]
          unfold polarRadius
          have heq : (t * z.1) ^ 2 + (t * z.2) ^ 2 = t ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
          rw [heq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
        have hang_t : polarAngle (Q (γ t)) = α₀ := by
          dsimp [γ, α₀]
          rw [hQ_pos t ht_pos z, polarAngle_smul_pos ht_pos (Q z)]
        rw [hf_ray_eq]
        dsimp [s]
        rw [hrad_t, hang_t]
        field_simp [ne_of_gt hρ₀_pos]
      have hd_eq : s z + ds z = d₀ := hsγ_hd.unique (h_rhs_hd.congr_of_eventuallyEq h_ev)
      rw [hdet_eq, hd_eq]
      exact mul_pos (hs_pos z) (by linarith [hd₀_ge hρ₀_pos.le])

  
  have hF_bij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ hEq
      have hα : polarAngle (Q z₁) = polarAngle (Q z₂) := by
        rw [← hF_ang z₁, hEq, hF_ang z₂]
      have hf_eq : f_ray (polarAngle (Q z₁)) (polarRadius z₁) =
          f_ray (polarAngle (Q z₁)) (polarRadius z₂) := by
        have hr : polarRadius (F z₁) = polarRadius (F z₂) := congrArg polarRadius hEq
        rw [hF_rad z₁, hF_rad z₂, ← hα] at hr
        exact hr
      have hρ : polarRadius z₁ = polarRadius z₂ :=
        (hf_ray_mono (polarAngle (Q z₁))).injOn
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hf_eq
      have hs_eq : s z₁ = s z₂ := by
        dsimp [s]; rw [hρ, hα]
      have h1 : s z₁ * z₁.1 = s z₂ * z₂.1 := congrArg Prod.fst hEq
      have h2 : s z₁ * z₁.2 = s z₂ * z₂.2 := congrArg Prod.snd hEq
      rw [hs_eq] at h1 h2
      exact Prod.ext (mul_left_cancel₀ (ne_of_gt (hs_pos z₂)) h1)
        (mul_left_cancel₀ (ne_of_gt (hs_pos z₂)) h2)
    · intro w
      by_cases hw : w = (0, 0)
      · subst hw
        exact ⟨(0, 0), by ext <;> simp [F]⟩
      · let r := polarRadius w
        let α := polarAngle (Q w)
        have hr_pos : 0 < r := by
          dsimp [r]
          unfold polarRadius
          apply Real.sqrt_pos.mpr
          by_contra! hle
          apply hw
          ext <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]
        let M := max r (R_out α)
        have hM_nonneg : 0 ≤ M := le_trans hr_pos.le (le_max_left _ _)
        have hfM : f_ray α M = M := hf_ray_out α M (le_max_right _ _)
        have hcont_f : Continuous (f_ray α) :=
          Differentiable.continuous (fun ρ => (hf_ray_deriv α ρ).choose_spec.1.differentiableAt)
        have hivt : r ∈ f_ray α '' Set.Icc 0 M := by
          apply intermediate_value_Icc hM_nonneg hcont_f.continuousOn
          rw [hf_ray_zero, hfM]
          exact ⟨hr_pos.le, le_max_left _ _⟩
        obtain ⟨ρ, ⟨hρ0, _⟩, hρ_eq⟩ := hivt
        have hρ_pos : 0 < ρ := by
          apply lt_of_le_of_ne hρ0
          intro h0
          rw [← h0, hf_ray_zero] at hρ_eq
          linarith
        let t := ρ / r
        have ht_pos : 0 < t := div_pos hρ_pos hr_pos
        let z : ℝ × ℝ := (t * w.1, t * w.2)
        have hrad_z : polarRadius z = ρ := by
          dsimp [z]
          unfold polarRadius
          have heq : (t * w.1) ^ 2 + (t * w.2) ^ 2 = t ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
          rw [heq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
          change t * r = ρ
          dsimp [t]
          exact div_mul_cancel₀ ρ (ne_of_gt hr_pos)
        have hang_z : polarAngle (Q z) = α := by
          dsimp [z, α]
          rw [hQ_pos t ht_pos w, polarAngle_smul_pos ht_pos (Q w)]
        have h_st : s z * t = 1 := by
          have h1 : ρ * s z = r := by
            rw [← hρ_eq, hf_ray_eq]
            dsimp [s]
            rw [hrad_z, hang_z]
          dsimp [t]
          rw [mul_div_assoc', mul_comm, h1, div_self (ne_of_gt hr_pos)]
        refine ⟨z, ?_⟩
        change (s z * (t * w.1), s z * (t * w.2)) = w
        ext <;> (dsimp; rw [← mul_assoc, h_st, one_mul])

  have hW_bij : Function.Bijective W := by
    have hb1 : Function.Bijective (fun w : ℝ × ℝ => P₀ + w) :=
      ⟨fun a b h => add_left_cancel h, fun y => ⟨y - P₀, add_sub_cancel _ _⟩⟩
    have hb2 : Function.Bijective (fun p : ℝ × ℝ => p - P₀) :=
      ⟨fun a b h => sub_left_injective h, fun y => ⟨y + P₀, add_sub_cancel_right _ _⟩⟩
    exact (hb1.comp hF_bij).comp hb2

  have hW_det : ∀ p : ℝ × ℝ, 0 < det2Linear (fderiv ℝ W p) := by
    intro p
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ => q - P₀) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (hasFDerivAt_id p).sub_const P₀
    have hdF : HasFDerivAt F (fderiv ℝ F (p - P₀)) (p - P₀) :=
      (hF_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun w : ℝ × ℝ => P₀ + w) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (F (p - P₀)) :=
      (hasFDerivAt_id _).const_add P₀
    have hdW := (hd2.comp p (hdF.comp p hd1)).fderiv
    change fderiv ℝ W p = _ at hdW
    rw [hdW]
    simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact hF_det (p - P₀)

  have hW_sub : ∀ p : ℝ × ℝ, ((W p).1 - P₀.1, (W p).2 - P₀.2) = F (p - P₀) := by
    intro p; ext <;> simp [W]

  refine ⟨W, ⟨hW_sm, hW_bij, hW_det⟩, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [W, F]
  · intro p
    rw [hW_sub p]
    exact hF_ang (p.1 - P₀.1, p.2 - P₀.2)
  · intro p hcond
    let z : ℝ × ℝ := (p.1 - P₀.1, p.2 - P₀.2)
    have hsz1 : s z = 1 := by
      rcases hcond with hout | heq
      · have hρ : R_out (polarAngle (Q z)) ≤ polarRadius z := by
          have hsq : R_out (polarAngle (Q z)) ^ 2 ≤ polarRadius z ^ 2 := by
            rw [polarRadius, Real.sq_sqrt (by positivity)]
            exact hout
          by_contra! hlt
          have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          linarith
        have harg : 1 ≤ 2 * (polarRadius z / R_out (polarAngle (Q z)) - r_hi) / (1 - r_hi) := by
          have hv1 : 1 ≤ polarRadius z / R_out (polarAngle (Q z)) :=
            (one_le_div (hRout_pos _)).mpr hρ
          rw [le_div_iff₀ h1mr]; linarith [hr_hi.2]
        have hcout0 : χ_out (polarRadius z / R_out (polarAngle (Q z))) = 0 := by
          dsimp [χ_out]; rw [hTrap_ge1 _ harg, sub_self]
        dsimp [s]; rw [hcout0, mul_zero, zero_mul, add_zero]
      · have hΔ0 : Δ (polarAngle (Q z)) = 0 := by
          dsimp [Δ]; rw [heq, sub_self, zero_div]
        dsimp [s]; rw [hΔ0, mul_zero, add_zero]
    ext
    · show P₀.1 + s z * (p.1 - P₀.1) = p.1
      rw [hsz1]; ring
    · show P₀.2 + s z * (p.2 - P₀.2) = p.2
      rw [hsz1]; ring
  · intro p
    let z : ℝ × ℝ := (p.1 - P₀.1, p.2 - P₀.2)
    let α : ℝ := polarAngle (Q z)
    have hsq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (x ^ 2 ≤ y ^ 2 ↔ x ≤ y) := by
      intro x y hx hy
      constructor
      · intro h
        by_contra! hlt
        have := pow_lt_pow_left₀ hlt hy (by norm_num : 2 ≠ 0)
        linarith
      · intro h
        exact pow_le_pow_left₀ hx h 2
    have hz_sq : (p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 = polarRadius z ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have hWz_sq : ((W p).1 - P₀.1) ^ 2 + ((W p).2 - P₀.2) ^ 2 =
        (f_ray α (polarRadius z)) ^ 2 := by
      have hpair : ((W p).1 - P₀.1, (W p).2 - P₀.2) = F z := hW_sub p
      have h1 : ((W p).1 - P₀.1) ^ 2 + ((W p).2 - P₀.2) ^ 2 = polarRadius (F z) ^ 2 := by
        rw [polarRadius, Real.sq_sqrt (by positivity), ← hpair]
      rw [h1, hF_rad z]
    have hang_W : polarAngle (Q ((W p).1 - P₀.1, (W p).2 - P₀.2)) = α := by
      rw [hW_sub p]; exact hF_ang z
    have hmono := hf_ray_mono α
    have hρ0 : (0 : ℝ) ≤ polarRadius z := Real.sqrt_nonneg _
    have hA0 : 0 ≤ A α := (hA_pos α).le
    have hB0 : 0 ≤ B α := (hB_pos α).le
    have hf0 : 0 ≤ f_ray α (polarRadius z) := by
      rw [← hF_rad z]; exact Real.sqrt_nonneg _
    rw [hz_sq, hWz_sq, hang_W]
    refine ⟨?_, ?_⟩
    · rw [hsq_le hρ0 hA0, hsq_le hf0 hB0, ← hf_ray_AB α]
      exact (hmono.le_iff_le hρ0 hA0).symm
    · rw [hsq_le hA0 hρ0, hsq_le hB0 hf0, ← hf_ray_AB α]
      exact (hmono.le_iff_le hA0 hρ0).symm

 have rbg_star_ray_global_diffeo_engine :
    ∀ (P₀ : ℝ × ℝ) (Q : ℝ × ℝ → ℝ × ℝ) (r_hi : ℝ) (R_out R₀ R₁ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Q →
      (∀ t : ℝ, 0 < t → ∀ z : ℝ × ℝ, Q (t * z.1, t * z.2) = (t * (Q z).1, t * (Q z).2)) →
      (∀ z : ℝ × ℝ, (Q z).1 ^ 2 + (Q z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2) →
      r_hi ∈ Set.Ioo (0 : ℝ) 1 →
      ContDiff ℝ (⊤ : ℕ∞) R_out → (∀ α, R_out (α + 2 * Real.pi) = R_out α) → (∀ α, 0 < R_out α) →
      ContDiff ℝ (⊤ : ℕ∞) R₀ → (∀ α, R₀ (α + 2 * Real.pi) = R₀ α) → (∀ α, 0 < R₀ α) →
      ContDiff ℝ (⊤ : ℕ∞) R₁ → (∀ α, R₁ (α + 2 * Real.pi) = R₁ α) → (∀ α, 0 < R₁ α) →
      (∀ α, R₀ α ≤ r_hi * R_out α ∧ R₁ α ≤ r_hi * R_out α) →
      ∃ W : ℝ × ℝ → ℝ × ℝ, IsStarRayProfileMap P₀ Q R_out R₀ R₁ W := by
  intro P₀ Q r_hi R_out R₀ R₁ hQ_sm hQ_pos hQ_norm hr_hi
    hRout_sm hRout_per hRout_pos hR₀_sm hR₀_per hR₀_pos hR₁_sm hR₁_per hR₁_pos h_le
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩
  obtain ⟨α_m0, _, hm0⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hR₀_sm.continuous.continuousOn
  obtain ⟨α_m1, _, hm1⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hR₁_sm.continuous.continuousOn
  let r_lo : ℝ := min (R₀ α_m0) (R₁ α_m1)
  have hr_lo_pos : 0 < r_lo := lt_min (hR₀_pos α_m0) (hR₁_pos α_m1)
  have hr_lo_le : ∀ α : ℝ, r_lo ≤ R₀ α ∧ r_lo ≤ R₁ α := by
    intro α
    obtain ⟨α₀, hα₀, heq₀⟩ := periodic_reduce_Icc hR₀_per α
    obtain ⟨α₁, hα₁, heq₁⟩ := periodic_reduce_Icc hR₁_per α
    exact ⟨le_trans (min_le_left _ _) (heq₀.symm ▸ hm0 hα₀),
           le_trans (min_le_right _ _) (heq₁.symm ▸ hm1 hα₁)⟩
  let diff_fn : ℝ → ℝ := fun α => |R₁ α - R₀ α|
  have hdiff_cont : Continuous diff_fn := (hR₁_sm.continuous.sub hR₀_sm.continuous).abs
  have hdiff_per : ∀ α : ℝ, diff_fn (α + 2 * Real.pi) = diff_fn α := by
    intro α; dsimp [diff_fn]; rw [hR₁_per, hR₀_per]
  obtain ⟨α_M, _, hM⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hdiff_cont.continuousOn
  let M_Δ : ℝ := diff_fn α_M
  have hM_Δ_nonneg : 0 ≤ M_Δ := abs_nonneg _
  have hdiff_le : ∀ α : ℝ, |R₁ α - R₀ α| ≤ M_Δ := by
    intro α
    obtain ⟨α₀, hα₀, heq⟩ := periodic_reduce_Icc hdiff_per α
    have h1 : diff_fn α ≤ M_Δ := by rw [heq]; exact hM hα₀
    exact h1
  have h1mr : 0 < 1 - r_hi := by linarith [hr_hi.2]
  let C_h : ℝ := 5 + 3 / (1 - r_hi)
  have hCh_pos : 0 < C_h := by positivity
  let N : ℕ := 1 + Nat.ceil (2 * M_Δ * C_h / r_lo)
  have hN_pos : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hN_step_le : M_Δ / (N : ℝ) ≤ r_lo / (2 * C_h) := by
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    have hceil : 2 * M_Δ * C_h / r_lo ≤ (Nat.ceil (2 * M_Δ * C_h / r_lo) : ℝ) :=
      Nat.le_ceil _
    have hleN : (Nat.ceil (2 * M_Δ * C_h / r_lo) : ℝ) ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    have := (div_le_iff₀ hr_lo_pos).mp (le_trans hceil hleN)
    linarith

  let A_prof : ℕ → ℝ → ℝ := fun k α =>
    (1 - (k : ℝ) / (N : ℝ)) * R₀ α + ((k : ℝ) / (N : ℝ)) * R₁ α

  have h_ind : ∀ k : ℕ, k ≤ N →
      ∃ C : ℝ × ℝ → ℝ × ℝ,
        IsGlobalPosDiffeo2 C ∧
        C P₀ = P₀ ∧
        (∀ p : ℝ × ℝ,
          polarAngle (Q ((C p).1 - P₀.1, (C p).2 - P₀.2)) =
            polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ∧
        (∀ p : ℝ × ℝ,
          R_out (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ≤
            (p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ∨
          R₀ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) =
            R₁ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) →
          C p = p) ∧
        (∀ p : ℝ × ℝ,
          ((p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ≤
              R₀ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ↔
            ((C p).1 - P₀.1) ^ 2 + ((C p).2 - P₀.2) ^ 2 ≤
              A_prof k (polarAngle (Q ((C p).1 - P₀.1, (C p).2 - P₀.2))) ^ 2) ∧
          (R₀ (polarAngle (Q (p.1 - P₀.1, p.2 - P₀.2))) ^ 2 ≤
              (p.1 - P₀.1) ^ 2 + (p.2 - P₀.2) ^ 2 ↔
            A_prof k (polarAngle (Q ((C p).1 - P₀.1, (C p).2 - P₀.2))) ^ 2 ≤
              ((C p).1 - P₀.1) ^ 2 + ((C p).2 - P₀.2) ^ 2)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun p => p, isGlobalPosDiffeo2_id, rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
      intro p
      have hA0 : ∀ α, A_prof 0 α = R₀ α := by
        intro α; dsimp [A_prof]; simp
      simp [hA0]
    | succ k ih =>
      obtain ⟨C_k, hCk_diffeo, hCk_P0, hCk_ang, hCk_fix, hCk_iff⟩ := ih (Nat.le_of_succ_le hk)
      have ht0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have ht1 : (k : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast Nat.le_of_succ_le hk
      have hs0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
      have hs1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast hk
      have hAk_sm : ContDiff ℝ (⊤ : ℕ∞) (A_prof k) :=
        (contDiff_const.mul hR₀_sm).add (contDiff_const.mul hR₁_sm)
      have hAk1_sm : ContDiff ℝ (⊤ : ℕ∞) (A_prof (k + 1)) :=
        (contDiff_const.mul hR₀_sm).add (contDiff_const.mul hR₁_sm)
      have hAk_per : ∀ α, A_prof k (α + 2 * Real.pi) = A_prof k α := by
        intro α; dsimp [A_prof]; rw [hR₀_per, hR₁_per]
      have hAk1_per : ∀ α, A_prof (k + 1) (α + 2 * Real.pi) = A_prof (k + 1) α := by
        intro α; dsimp [A_prof]; rw [hR₀_per, hR₁_per]
      have hAk_bd : ∀ α, r_lo ≤ A_prof k α ∧ A_prof k α ≤ r_hi * R_out α := by
        intro α
        have hlo := hr_lo_le α
        have hhi := h_le α
        dsimp [A_prof]
        exact ⟨by nlinarith, by nlinarith⟩
      have hAk1_lo : ∀ α, r_lo ≤ A_prof (k + 1) α := by
        intro α
        have hlo := hr_lo_le α
        dsimp [A_prof]
        nlinarith
      have hAk_step : ∀ α, |A_prof (k + 1) α - A_prof k α| ≤ r_lo / (2 * C_h) := by
        intro α
        have hsub : A_prof (k + 1) α - A_prof k α = (R₁ α - R₀ α) / (N : ℝ) := by
          dsimp [A_prof]; push_cast; field_simp [ne_of_gt hN_pos]; ring
        rw [hsub, abs_div, abs_of_pos hN_pos]
        calc |R₁ α - R₀ α| / (N : ℝ) ≤ M_Δ / (N : ℝ) :=
              div_le_div_of_nonneg_right (hdiff_le α) hN_pos.le
          _ ≤ r_lo / (2 * C_h) := hN_step_le
      obtain ⟨W_k, hWk_diffeo, hWk_P0, hWk_ang, hWk_fix, hWk_iff⟩ :=
        rbg_star_ray_single_step P₀ Q r_lo r_hi R_out (A_prof k) (A_prof (k + 1))
          hQ_sm hQ_pos hQ_norm hr_lo_pos hr_hi hRout_sm hRout_per hRout_pos
          hAk_sm hAk_per hAk1_sm hAk1_per hAk_bd hAk1_lo hAk_step
      refine ⟨W_k ∘ C_k, isGlobalPosDiffeo2_comp hCk_diffeo hWk_diffeo, ?_, ?_, ?_, ?_⟩
      · show W_k (C_k P₀) = P₀
        rw [hCk_P0, hWk_P0]
      · intro p
        show polarAngle (Q ((W_k (C_k p)).1 - P₀.1, (W_k (C_k p)).2 - P₀.2)) = _
        rw [hWk_ang (C_k p), hCk_ang p]
      · intro p hcond
        show W_k (C_k p) = p
        have h1 : C_k p = p := hCk_fix p hcond
        rw [h1]
        apply hWk_fix p
        rcases hcond with hout | heq
        · exact Or.inl hout
        · right
          dsimp [A_prof]
          rw [heq]
          ring
      · intro p
        show (_ ↔ _) ∧ (_ ↔ _)
        exact ⟨(hCk_iff p).1.trans (hWk_iff (C_k p)).1,
               (hCk_iff p).2.trans (hWk_iff (C_k p)).2⟩

  obtain ⟨C_N, hCN_diffeo, hCN_P0, _, hCN_fix, hCN_iff⟩ := h_ind N le_rfl
  have hAN : ∀ α, A_prof N α = R₁ α := by
    intro α
    dsimp [A_prof]
    rw [div_self (ne_of_gt hN_pos)]
    ring
  refine ⟨C_N, hCN_diffeo, hCN_P0, hCN_fix, fun p => ?_⟩
  have h := hCN_iff p
  simp only [hAN] at h
  exact h

 have rbg_waist_outer_radius_and_domain_update :
    ∃ R_out_w : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) R_out_w ∧
      (∀ φ, R_out_w (φ + 2 * Real.pi) = R_out_w φ) ∧
      (∀ φ, 0 < R_out_w φ) ∧
      (∀ R_R R_L R_bulb : ℝ → ℝ,
        IsBoundedDogBoneProfiles R_R R_L R_bulb →
        (∀ φ, R_R φ ≤ (63 / 64) * R_out_w φ) ∧
        IsBoundedDogBoneProfiles (fun φ => R_L (φ + Real.pi)) (fun φ => R_R (φ + Real.pi)) R_bulb ∧
        (fun p : ℝ × ℝ => (-p.1, -p.2)) '' rbgDogBoneSet R_R R_L R_bulb =
          rbgDogBoneSet (fun φ => R_L (φ + Real.pi)) (fun φ => R_R (φ + Real.pi)) R_bulb) ∧
      (∀ R_R0 R_R1 R_L R_bulb : ℝ → ℝ,
        IsBoundedDogBoneProfiles R_R0 R_L R_bulb →
        IsBoundedDogBoneProfiles R_R1 R_L R_bulb →
        ∀ W_R : ℝ × ℝ → ℝ × ℝ,
          IsStarRayProfileMap (1, 0) (fun z => z) R_out_w R_R0 R_R1 W_R →
          W_R '' rbgDogBoneSet R_R0 R_L R_bulb = rbgDogBoneSet R_R1 R_L R_bulb) := by
  obtain ⟨hCap_pi, hCap_ell⟩ := rbgWaistCap_props
  have hpow_le : ∀ {n : ℕ}, n ≠ 0 → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (a ^ n ≤ b ^ n ↔ a ≤ b) := by
    intro n hn a b ha hb
    constructor
    · intro h
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt hb hn
      linarith
    · intro h
      exact pow_le_pow_left₀ ha h n
  have habs_pow16 : ∀ {x c : ℝ}, 0 < c → (x / c) ^ 16 < 1 → |x| < c := by
    intro x c hc h
    have h1 : (|x| / c) ^ 16 < 1 := by
      have heq : (|x| / c) ^ 16 = (x / c) ^ 16 := by
        calc (|x| / c) ^ 16 = ((|x| / c) ^ 2) ^ 8 := by ring
          _ = ((x / c) ^ 2) ^ 8 := by rw [div_pow, sq_abs, ← div_pow]
          _ = (x / c) ^ 16 := by ring
      rwa [heq]
    by_contra! hge
    have hdiv : 1 ≤ |x| / c := (one_le_div hc).mpr hge
    have := pow_le_pow_left₀ zero_le_one hdiv 16
    linarith

  let E_w : ℝ → ℝ := fun φ =>
    (Real.cos φ / (15 / 16)) ^ 16 + (Real.sin φ / (98 / 128)) ^ 16
  have hEw_pos : ∀ φ : ℝ, 0 < E_w φ := by
    intro φ
    have hcs := Real.sin_sq_add_cos_sq φ
    have hor : 1 / 2 ≤ Real.cos φ ^ 2 ∨ 1 / 2 ≤ Real.sin φ ^ 2 := by
      by_contra! h; linarith
    rcases hor with hc | hs
    · have hpos : 0 < (Real.cos φ / (15 / 16)) ^ 16 := by
        have h2 : 0 < (Real.cos φ / (15 / 16)) ^ 2 := by
          rw [div_pow]; exact div_pos (by linarith) (by norm_num)
        calc (0 : ℝ) < ((Real.cos φ / (15 / 16)) ^ 2) ^ 8 := pow_pos h2 8
          _ = (Real.cos φ / (15 / 16)) ^ 16 := by ring
      have hnn : 0 ≤ (Real.sin φ / (98 / 128)) ^ 16 := by positivity
      dsimp [E_w]; linarith
    · have hpos : 0 < (Real.sin φ / (98 / 128)) ^ 16 := by
        have h2 : 0 < (Real.sin φ / (98 / 128)) ^ 2 := by
          rw [div_pow]; exact div_pos (by linarith) (by norm_num)
        calc (0 : ℝ) < ((Real.sin φ / (98 / 128)) ^ 2) ^ 8 := pow_pos h2 8
          _ = (Real.sin φ / (98 / 128)) ^ 16 := by ring
      have hnn : 0 ≤ (Real.cos φ / (15 / 16)) ^ 16 := by positivity
      dsimp [E_w]; linarith

  have hEw_sm : ContDiff ℝ (⊤ : ℕ∞) E_w :=
    ((Real.contDiff_cos.div_const _).pow 16).add ((Real.contDiff_sin.div_const _).pow 16)

  let R_out_w : ℝ → ℝ := fun φ => Real.exp (-(1 / 16 : ℝ) * Real.log (E_w φ))
  have hRw_sm : ContDiff ℝ (⊤ : ℕ∞) R_out_w := by
    rw [contDiff_iff_contDiffAt]
    intro φ
    exact Real.contDiff_exp.contDiffAt.comp φ
      (contDiffAt_const.mul (hEw_sm.contDiffAt.log (ne_of_gt (hEw_pos φ))))
  have hRw_per : ∀ φ : ℝ, R_out_w (φ + 2 * Real.pi) = R_out_w φ := by
    intro φ
    dsimp [R_out_w, E_w]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hRw_pos : ∀ φ : ℝ, 0 < R_out_w φ := fun φ => Real.exp_pos _
  have hRw_eq1 : ∀ φ : ℝ, R_out_w φ ^ 16 * E_w φ = 1 := by
    intro φ
    dsimp [R_out_w]
    rw [← Real.exp_nat_mul]
    have heq : (16 : ℕ) * (-(1 / 16 : ℝ) * Real.log (E_w φ)) = -Real.log (E_w φ) := by
      push_cast; ring
    rw [heq, Real.exp_neg, Real.exp_log (hEw_pos φ), inv_mul_cancel₀ (ne_of_gt (hEw_pos φ))]
  have hEw_homog : ∀ r φ : ℝ,
      ((r * Real.cos φ) / (15 / 16)) ^ 16 + ((r * Real.sin φ) / (98 / 128)) ^ 16 =
        r ^ 16 * E_w φ := by
    intro r φ; dsimp [E_w]; ring

  have hRR_bound : ∀ {R_R R_L R_bulb : ℝ → ℝ},
      IsBoundedDogBoneProfiles R_R R_L R_bulb →
      ∀ φ : ℝ, R_R φ ≤ (63 / 64) * R_out_w φ := by
    rintro R_R R_L R_bulb ⟨_, _, hRR_pos, _, _, _, _, _, _, hRR_neg, hRR_cap, _, _, _, _⟩ φ
    have hlt34 : R_R φ ^ 16 * E_w φ < 3 / 4 := by
      rw [← hEw_homog]
      rcases le_total (Real.cos φ) 0 with hc | hc
      · exact (hRR_neg φ hc).2
      · rw [hRR_cap φ hc]; exact hCap_ell φ
    have hnum : (3 / 4 : ℝ) ≤ (63 / 64 : ℝ) ^ 16 := by norm_num
    have hle16 : R_R φ ^ 16 * E_w φ ≤ ((63 / 64) * R_out_w φ) ^ 16 * E_w φ := by
      have hrhs : ((63 / 64) * R_out_w φ) ^ 16 * E_w φ = (63 / 64 : ℝ) ^ 16 := by
        calc ((63 / 64) * R_out_w φ) ^ 16 * E_w φ
            = (63 / 64 : ℝ) ^ 16 * (R_out_w φ ^ 16 * E_w φ) := by ring
          _ = (63 / 64 : ℝ) ^ 16 := by rw [hRw_eq1 φ, mul_one]
      rw [hrhs]
      linarith
    have hpow : R_R φ ^ 16 ≤ ((63 / 64) * R_out_w φ) ^ 16 :=
      le_of_mul_le_mul_right hle16 (hEw_pos φ)
    exact (hpow_le (by norm_num) (hRR_pos φ).le (by positivity)).mp hpow

  refine ⟨R_out_w, hRw_sm, hRw_per, hRw_pos, ?_, ?_⟩
  · intro R_R R_L R_bulb hProf
    refine ⟨hRR_bound hProf, ?_, ?_⟩
    · rcases hProf with ⟨hRR_sm, hRR_per, hRR_pos, hRL_sm, hRL_per, hRL_pos,
        hRb_sm, hRb_per, hRb_pos, hRR_neg, hRR_cap, hRL_posc, hRL_cap, hRb_col, hRb_ell⟩
      refine ⟨hRL_sm.comp (contDiff_id.add contDiff_const),
        fun φ => by dsimp only; rw [show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring, hRL_per],
        fun φ => hRL_pos (φ + Real.pi),
        hRR_sm.comp (contDiff_id.add contDiff_const),
        fun φ => by dsimp only; rw [show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring, hRR_per],
        fun φ => hRR_pos (φ + Real.pi),
        hRb_sm, hRb_per, hRb_pos, ?_, ?_, ?_, ?_, hRb_col, hRb_ell⟩
      · intro φ hc
        have hc' : 0 ≤ Real.cos (φ + Real.pi) := by rw [Real.cos_add_pi]; linarith
        obtain ⟨hsin, hell⟩ := hRL_posc (φ + Real.pi) hc'
        refine ⟨?_, ?_⟩
        · have heq : R_L (φ + Real.pi) * Real.sin φ =
              -(R_L (φ + Real.pi) * Real.sin (φ + Real.pi)) := by
            rw [Real.sin_add_pi]; ring
          dsimp only; rw [heq, abs_neg]; exact hsin
        · have heq : ((R_L (φ + Real.pi) * Real.cos φ) / (15 / 16)) ^ 16 +
              ((R_L (φ + Real.pi) * Real.sin φ) / (98 / 128)) ^ 16 =
            ((R_L (φ + Real.pi) * Real.cos (φ + Real.pi)) / (15 / 16)) ^ 16 +
              ((R_L (φ + Real.pi) * Real.sin (φ + Real.pi)) / (98 / 128)) ^ 16 := by
            rw [Real.cos_add_pi, Real.sin_add_pi]; ring
          dsimp only; rw [heq]; exact hell
      · intro φ hc
        have hc' : Real.cos (φ + Real.pi) ≤ 0 := by rw [Real.cos_add_pi]; linarith
        dsimp only; rw [hRL_cap (φ + Real.pi) hc', hCap_pi φ]
      · intro φ hc
        have hc' : Real.cos (φ + Real.pi) ≤ 0 := by rw [Real.cos_add_pi]; linarith
        obtain ⟨hsin, hell⟩ := hRR_neg (φ + Real.pi) hc'
        refine ⟨?_, ?_⟩
        · have heq : R_R (φ + Real.pi) * Real.sin φ =
              -(R_R (φ + Real.pi) * Real.sin (φ + Real.pi)) := by
            rw [Real.sin_add_pi]; ring
          dsimp only; rw [heq, abs_neg]; exact hsin
        · have heq : ((R_R (φ + Real.pi) * Real.cos φ) / (15 / 16)) ^ 16 +
              ((R_R (φ + Real.pi) * Real.sin φ) / (98 / 128)) ^ 16 =
            ((R_R (φ + Real.pi) * Real.cos (φ + Real.pi)) / (15 / 16)) ^ 16 +
              ((R_R (φ + Real.pi) * Real.sin (φ + Real.pi)) / (98 / 128)) ^ 16 := by
            rw [Real.cos_add_pi, Real.sin_add_pi]; ring
          dsimp only; rw [heq]; exact hell
      · intro φ hc
        have hc' : 0 ≤ Real.cos (φ + Real.pi) := by rw [Real.cos_add_pi]; linarith
        dsimp only; rw [hRR_cap (φ + Real.pi) hc', hCap_pi φ]
    · rcases hProf with ⟨_, hRR_per, hRR_pos, _, hRL_per, hRL_pos, _, _, _, _, _, _, _, _, _⟩
      let J : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, -p.2)
      ext p
      have hJ_iff : p ∈ J '' rbgDogBoneSet R_R R_L R_bulb ↔
          J p ∈ rbgDogBoneSet R_R R_L R_bulb := by
        constructor
        · rintro ⟨q, hq, rfl⟩
          have hJJ : J (J q) = q := by ext <;> simp [J]
          rwa [hJJ]
        · intro hp
          exact ⟨J p, hp, by ext <;> simp [J]⟩
      rw [hJ_iff]
      have h_bot_top :
          ((-p.2 ≤ -3 / 4 ∧ (-p.1) ^ 2 + (-p.2 + 1) ^ 2 ≤
              R_bulb (polarAngle (-p.2 + 1, - -p.1)) ^ 2) ↔
            (3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤
              R_bulb (polarAngle (1 - p.2, p.1)) ^ 2)) := by
        have h1 : -p.2 ≤ -3 / 4 ↔ 3 / 4 ≤ p.2 := ⟨fun h => by linarith, fun h => by linarith⟩
        have h2 : (-p.1) ^ 2 + (-p.2 + 1) ^ 2 = p.1 ^ 2 + (p.2 - 1) ^ 2 := by ring
        have h3 : (-p.2 + 1, - -p.1) = (1 - p.2, p.1) := by ext <;> ring
        rw [h1, h2, h3]
      have h_top_bot :
          ((3 / 4 ≤ -p.2 ∧ (-p.1) ^ 2 + (-p.2 - 1) ^ 2 ≤
              R_bulb (polarAngle (1 - -p.2, -p.1)) ^ 2) ↔
            (p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤
              R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2)) := by
        have h1 : 3 / 4 ≤ -p.2 ↔ p.2 ≤ -3 / 4 := ⟨fun h => by linarith, fun h => by linarith⟩
        have h2 : (-p.1) ^ 2 + (-p.2 - 1) ^ 2 = p.1 ^ 2 + (p.2 + 1) ^ 2 := by ring
        have h3 : (1 - -p.2, -p.1) = (p.2 + 1, -p.1) := by ext <;> ring
        rw [h1, h2, h3]
      have h_w1 :
          (R_R (polarAngle (-p.1 - 1, -p.2)) ^ 2 ≤ (-p.1 - 1) ^ 2 + (-p.2) ^ 2 ↔
            R_R (polarAngle (p.1 + 1, p.2) + Real.pi) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2) := by
        have hsq : (-p.1 - 1) ^ 2 + (-p.2) ^ 2 = (p.1 + 1) ^ 2 + p.2 ^ 2 := by ring
        rw [hsq]
        by_cases hz : (p.1 + 1, p.2) = (0, 0)
        · have hp1 : p.1 + 1 = 0 := congrArg Prod.fst hz
          have hp2 : p.2 = 0 := congrArg Prod.snd hz
          rw [hp1, hp2]
          have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
          rw [h0]
          exact ⟨fun h => absurd h (not_le_of_gt (sq_pos_of_pos (hRR_pos _))),
                 fun h => absurd h (not_le_of_gt (sq_pos_of_pos (hRR_pos _)))⟩
        · have hang := polarAngle_neg_periodic hRR_per hz
          have hpt : (-p.1 - 1, -p.2) = (-(p.1 + 1), -p.2) := by ext <;> ring
          rw [hpt, hang]
      have h_w2 :
          (R_L (polarAngle (-p.1 + 1, -p.2)) ^ 2 ≤ (-p.1 + 1) ^ 2 + (-p.2) ^ 2 ↔
            R_L (polarAngle (p.1 - 1, p.2) + Real.pi) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2) := by
        have hsq : (-p.1 + 1) ^ 2 + (-p.2) ^ 2 = (p.1 - 1) ^ 2 + p.2 ^ 2 := by ring
        rw [hsq]
        by_cases hz : (p.1 - 1, p.2) = (0, 0)
        · have hp1 : p.1 - 1 = 0 := congrArg Prod.fst hz
          have hp2 : p.2 = 0 := congrArg Prod.snd hz
          rw [hp1, hp2]
          have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
          rw [h0]
          exact ⟨fun h => absurd h (not_le_of_gt (sq_pos_of_pos (hRL_pos _))),
                 fun h => absurd h (not_le_of_gt (hRL_pos _ |> sq_pos_of_pos))⟩
        · have hang := polarAngle_neg_periodic hRL_per hz
          have hpt : (-p.1 + 1, -p.2) = (-(p.1 - 1), -p.2) := by ext <;> ring
          rw [hpt, hang]
      unfold rbgDogBoneSet
      simp only [Set.mem_union, Set.mem_ofPred_eq, J, abs_neg]
      tauto
  · intro R_R0 R_R1 R_L R_bulb hProf0 hProf1 W_R hWR
    rcases hWR with ⟨⟨_, hWR_bij, _⟩, hWR_P0, hWR_fix, hWR_iff⟩
    simp only [sub_zero] at hWR_fix hWR_iff
    let U_R : Set (ℝ × ℝ) :=
      {p | p.1 < 1 ∧ ((p.1 - 1) / (15 / 16)) ^ 16 + (p.2 / (98 / 128)) ^ 16 < 1}
    have h_fix_UR : ∀ p : ℝ × ℝ, p ∉ U_R → W_R p = p := by
      intro p hp_not
      by_cases hp10 : p = (1, 0)
      · subst hp10; exact hWR_P0
      · let z : ℝ × ℝ := (p.1 - 1, p.2)
        have hz_ne : z ≠ (0, 0) := by
          intro h0
          apply hp10
          ext
          · have := congrArg Prod.fst h0; dsimp [z] at this; linarith
          · have := congrArg Prod.snd h0; dsimp [z] at this; linarith
        have hρ_pos : 0 < polarRadius z := by
          unfold polarRadius
          apply Real.sqrt_pos.mpr
          by_contra! hle
          apply hz_ne
          ext <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        have hcs := polar_cos_sin z
        have h_cos : polarRadius z * Real.cos (polarAngle z) = p.1 - 1 := congrArg Prod.fst hcs
        have h_sin : polarRadius z * Real.sin (polarAngle z) = p.2 := congrArg Prod.snd hcs
        rcases le_or_gt 1 p.1 with hge1 | hlt1
        · have hcos_nn : 0 ≤ Real.cos (polarAngle z) := by
            by_contra! hneg
            have : polarRadius z * Real.cos (polarAngle z) < 0 := mul_neg_of_pos_of_neg hρ_pos hneg
            linarith
          apply hWR_fix p
          right
          rw [hProf0.2.2.2.2.2.2.2.2.2.2.1 _ hcos_nn, hProf1.2.2.2.2.2.2.2.2.2.2.1 _ hcos_nn]
        · have hge_ell : 1 ≤ ((p.1 - 1) / (15 / 16)) ^ 16 + (p.2 / (98 / 128)) ^ 16 := by
            by_contra! hlt_ell
            exact hp_not ⟨hlt1, hlt_ell⟩
          have h_hom : ((p.1 - 1) / (15 / 16)) ^ 16 + (p.2 / (98 / 128)) ^ 16 =
              polarRadius z ^ 16 * E_w (polarAngle z) := by
            rw [← h_cos, ← h_sin, hEw_homog]
          rw [h_hom, ← hRw_eq1 (polarAngle z)] at hge_ell
          have h16 := le_of_mul_le_mul_right hge_ell (hEw_pos (polarAngle z))
          have hle_r : R_out_w (polarAngle z) ≤ polarRadius z :=
            (hpow_le (by norm_num) (hRw_pos _).le hρ_pos.le).mp h16
          apply hWR_fix p
          left
          calc R_out_w (polarAngle z) ^ 2 ≤ polarRadius z ^ 2 :=
                pow_le_pow_left₀ (hRw_pos _).le hle_r 2
            _ = (p.1 - 1) ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)

    have h_UR_char : ∀ {R_R : ℝ → ℝ}, IsBoundedDogBoneProfiles R_R R_L R_bulb →
        ∀ z ∈ U_R,
          (z ∈ rbgDogBoneSet R_R R_L R_bulb ↔
            R_R (polarAngle (z.1 - 1, z.2)) ^ 2 ≤ (z.1 - 1) ^ 2 + z.2 ^ 2) := by
      intro R_R hProf z ⟨hz_lt1, hz_ell⟩
      rcases hProf with ⟨_, _, hRR_pos, _, _, hRL_pos, _, _, _,
        hRR_neg, _, hRL_posc, _, hRb_col, _⟩
      have hx_ell : ((z.1 - 1) / (15 / 16)) ^ 16 < 1 := by
        have : 0 ≤ (z.2 / (98 / 128)) ^ 16 := by positivity
        linarith
      have hy_ell : (z.2 / (98 / 128)) ^ 16 < 1 := by
        have : 0 ≤ ((z.1 - 1) / (15 / 16)) ^ 16 := by positivity
        linarith
      have hx_abs : |z.1 - 1| < 15 / 16 := habs_pow16 (by norm_num) hx_ell
      have hy_abs : |z.2| < 49 / 64 := by
        have := habs_pow16 (by norm_num : (0 : ℝ) < 98 / 128) hy_ell
        linarith
      have hz1_gt : 1 / 16 < z.1 := by linarith [(abs_lt.mp hx_abs).1]
      have hz1_abs : |z.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases lt_or_ge (|z.2|) (3 / 4) with hy_lt | hy_ge
      · have hy_not_bot : ¬ (z.2 ≤ -3 / 4) := by linarith [(abs_lt.mp hy_lt).1]
        have hy_not_top : ¬ (3 / 4 ≤ z.2) := by linarith [(abs_lt.mp hy_lt).2]
        have hRL_ok : R_L (polarAngle (z.1 + 1, z.2)) ^ 2 ≤ (z.1 + 1) ^ 2 + z.2 ^ 2 := by
          let wL : ℝ × ℝ := (z.1 + 1, z.2)
          have hρL_pos : 0 < polarRadius wL := by
            unfold polarRadius
            exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z.2])
          have hcsL := polar_cos_sin wL
          have hcosL : polarRadius wL * Real.cos (polarAngle wL) = z.1 + 1 :=
            congrArg Prod.fst hcsL
          have hsinL : polarRadius wL * Real.sin (polarAngle wL) = z.2 :=
            congrArg Prod.snd hcsL
          have hcosL_nn : 0 ≤ Real.cos (polarAngle wL) := by
            by_contra! hneg
            have : polarRadius wL * Real.cos (polarAngle wL) < 0 :=
              mul_neg_of_pos_of_neg hρL_pos hneg
            linarith
          have hRL_lt : R_L (polarAngle wL) ^ 16 * E_w (polarAngle wL) < 3 / 4 := by
            rw [← hEw_homog]
            exact (hRL_posc _ hcosL_nn).2
          have hρL_gt : 1 < polarRadius wL ^ 16 * E_w (polarAngle wL) := by
            rw [← hEw_homog, hcosL, hsinL]
            have h1 : (17 / 15 : ℝ) ^ 16 ≤ ((z.1 + 1) / (15 / 16)) ^ 16 := by
              apply pow_le_pow_left₀ (by norm_num)
              linarith
            have h2 : 0 ≤ (z.2 / (98 / 128)) ^ 16 := by positivity
            have hnum : (1 : ℝ) < (17 / 15 : ℝ) ^ 16 := by norm_num
            linarith
          have h16 : R_L (polarAngle wL) ^ 16 ≤ polarRadius wL ^ 16 :=
            le_of_mul_le_mul_right (by linarith) (hEw_pos _)
          have hle : R_L (polarAngle wL) ≤ polarRadius wL :=
            (hpow_le (by norm_num) (hRL_pos _).le hρL_pos.le).mp h16
          calc R_L (polarAngle wL) ^ 2 ≤ polarRadius wL ^ 2 :=
                pow_le_pow_left₀ (hRL_pos _).le hle 2
            _ = (z.1 + 1) ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
        unfold rbgDogBoneSet
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        have hy_le : |z.2| ≤ 3 / 4 := hy_lt.le
        tauto
      · 
        have hRHS : R_R (polarAngle (z.1 - 1, z.2)) ^ 2 ≤ (z.1 - 1) ^ 2 + z.2 ^ 2 := by
          let wR : ℝ × ℝ := (z.1 - 1, z.2)
          have hρR_pos : 0 < polarRadius wR := by
            unfold polarRadius
            exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z.2])
          have hcsR := polar_cos_sin wR
          have hcosR : polarRadius wR * Real.cos (polarAngle wR) = z.1 - 1 :=
            congrArg Prod.fst hcsR
          have hsinR : polarRadius wR * Real.sin (polarAngle wR) = z.2 :=
            congrArg Prod.snd hcsR
          have hcosR_le : Real.cos (polarAngle wR) ≤ 0 := by
            by_contra! hpos
            have : 0 < polarRadius wR * Real.cos (polarAngle wR) := mul_pos hρR_pos hpos
            linarith
          have hRR_sin : R_R (polarAngle wR) * |Real.sin (polarAngle wR)| ≤ 3 / 4 := by
            have h := (hRR_neg _ hcosR_le).1
            rwa [abs_mul, abs_of_pos (hRR_pos _)] at h
          have hρR_sin : 3 / 4 ≤ polarRadius wR * |Real.sin (polarAngle wR)| := by
            have : |polarRadius wR * Real.sin (polarAngle wR)| = |z.2| := congrArg abs hsinR
            rw [abs_mul, abs_of_pos hρR_pos] at this
            linarith
          have hsin_pos : 0 < |Real.sin (polarAngle wR)| := by
            by_contra! hle0
            have h0 : |Real.sin (polarAngle wR)| = 0 := le_antisymm hle0 (abs_nonneg _)
            rw [h0, mul_zero] at hρR_sin
            linarith
          have hle : R_R (polarAngle wR) ≤ polarRadius wR :=
            le_of_mul_le_mul_right (le_trans hRR_sin hρR_sin) hsin_pos
          calc R_R (polarAngle wR) ^ 2 ≤ polarRadius wR ^ 2 :=
                pow_le_pow_left₀ (hRR_pos _).le hle 2
            _ = (z.1 - 1) ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
        have hLHS : z ∈ rbgDogBoneSet R_R R_L R_bulb := by
          unfold rbgDogBoneSet
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          rcases le_abs'.mp hy_ge with hz2_neg | hz2_pos
          · left; right
            have hz2_le : z.2 ≤ -3 / 4 := by linarith
            have hz2_gt : -49 / 64 < z.2 := by linarith [(abs_lt.mp hy_abs).1]
            have hd_pos : 15 / 64 < z.2 + 1 := by linarith
            let wb : ℝ × ℝ := (z.2 + 1, -z.1)
            have hρb_pos : 0 < polarRadius wb := by
              unfold polarRadius
              exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z.1])
            have hcsb := polar_cos_sin wb
            have hcosb : polarRadius wb * Real.cos (polarAngle wb) = z.2 + 1 :=
              congrArg Prod.fst hcsb
            have hsinb : polarRadius wb * Real.sin (polarAngle wb) = -z.1 :=
              congrArg Prod.snd hcsb
            have hcosb_pos : 0 < Real.cos (polarAngle wb) := by
              by_contra! hle
              have : polarRadius wb * Real.cos (polarAngle wb) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hρb_pos.le hle
              linarith
            have hcone : |Real.sin (polarAngle wb)| ≤ (9 / 2) * Real.cos (polarAngle wb) := by
              have h1 : polarRadius wb * |Real.sin (polarAngle wb)| = |z.1| := by
                have := congrArg abs hsinb
                rwa [abs_mul, abs_of_pos hρb_pos, abs_neg] at this
              have h2 : |z.1| ≤ (9 / 2) * (z.2 + 1) := by linarith
              have h3 : (9 / 2) * (z.2 + 1) =
                  polarRadius wb * ((9 / 2) * Real.cos (polarAngle wb)) := by
                rw [← hcosb]; ring
              exact le_of_mul_le_mul_left (by linarith) hρb_pos
            have hRb_val : R_bulb (polarAngle wb) = (1 / 4) / Real.cos (polarAngle wb) :=
              hRb_col _ hcosb_pos hcone
            have hle_b : polarRadius wb ≤ R_bulb (polarAngle wb) := by
              have hprod : polarRadius wb * Real.cos (polarAngle wb) ≤
                  R_bulb (polarAngle wb) * Real.cos (polarAngle wb) := by
                rw [hcosb, hRb_val, div_mul_cancel₀ _ (ne_of_gt hcosb_pos)]
                linarith
              exact le_of_mul_le_mul_right hprod hcosb_pos
            refine ⟨hz2_le, ?_⟩
            calc z.1 ^ 2 + (z.2 + 1) ^ 2
                = wb.1 ^ 2 + wb.2 ^ 2 := by dsimp [wb]; ring
              _ = polarRadius wb ^ 2 := (Real.sq_sqrt (by positivity)).symm
              _ ≤ R_bulb (polarAngle wb) ^ 2 := pow_le_pow_left₀ hρb_pos.le hle_b 2
          · right
            have hz2_lt : z.2 < 49 / 64 := (abs_lt.mp hy_abs).2
            have hd_pos : 15 / 64 < 1 - z.2 := by linarith
            let wt : ℝ × ℝ := (1 - z.2, z.1)
            have hρt_pos : 0 < polarRadius wt := by
              unfold polarRadius
              exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z.1])
            have hcst := polar_cos_sin wt
            have hcost : polarRadius wt * Real.cos (polarAngle wt) = 1 - z.2 :=
              congrArg Prod.fst hcst
            have hsint : polarRadius wt * Real.sin (polarAngle wt) = z.1 :=
              congrArg Prod.snd hcst
            have hcost_pos : 0 < Real.cos (polarAngle wt) := by
              by_contra! hle
              have : polarRadius wt * Real.cos (polarAngle wt) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hρt_pos.le hle
              linarith
            have hcone : |Real.sin (polarAngle wt)| ≤ (9 / 2) * Real.cos (polarAngle wt) := by
              have h1 : polarRadius wt * |Real.sin (polarAngle wt)| = |z.1| := by
                have := congrArg abs hsint
                rwa [abs_mul, abs_of_pos hρt_pos] at this
              have h2 : |z.1| ≤ (9 / 2) * (1 - z.2) := by linarith
              have h3 : (9 / 2) * (1 - z.2) =
                  polarRadius wt * ((9 / 2) * Real.cos (polarAngle wt)) := by
                rw [← hcost]; ring
              exact le_of_mul_le_mul_left (by linarith) hρt_pos
            have hRb_val : R_bulb (polarAngle wt) = (1 / 4) / Real.cos (polarAngle wt) :=
              hRb_col _ hcost_pos hcone
            have hle_t : polarRadius wt ≤ R_bulb (polarAngle wt) := by
              have hprod : polarRadius wt * Real.cos (polarAngle wt) ≤
                  R_bulb (polarAngle wt) * Real.cos (polarAngle wt) := by
                rw [hcost, hRb_val, div_mul_cancel₀ _ (ne_of_gt hcost_pos)]
                linarith
              exact le_of_mul_le_mul_right hprod hcost_pos
            refine ⟨hz2_pos, ?_⟩
            calc z.1 ^ 2 + (z.2 - 1) ^ 2
                = wt.1 ^ 2 + wt.2 ^ 2 := by dsimp [wt]; ring
              _ = polarRadius wt ^ 2 := (Real.sq_sqrt (by positivity)).symm
              _ ≤ R_bulb (polarAngle wt) ^ 2 := pow_le_pow_left₀ hρt_pos.le hle_t 2
        exact ⟨fun _ => hRHS, fun _ => hLHS⟩

    have h_pointwise : ∀ p : ℝ × ℝ,
        p ∈ rbgDogBoneSet R_R0 R_L R_bulb ↔ W_R p ∈ rbgDogBoneSet R_R1 R_L R_bulb := by
      intro p
      by_cases hp : p ∈ U_R
      · have hWp : W_R p ∈ U_R := by
          by_contra hnot
          have hfix := h_fix_UR (W_R p) hnot
          have heq := hWR_bij.1 hfix
          rw [heq] at hnot
          exact hnot hp
        rw [h_UR_char hProf0 p hp, h_UR_char hProf1 (W_R p) hWp]
        exact (hWR_iff p).2
      · rw [h_fix_UR p hp]
        have hRR_iff :
            (R_R0 (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ↔
              R_R1 (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2) := by
          by_cases hp10 : p = (1, 0)
          · subst hp10
            have h0 : ((1 : ℝ) - 1) ^ 2 + (0 : ℝ) ^ 2 = 0 := by norm_num
            rw [h0]
            exact ⟨fun h => absurd h (not_le_of_gt (sq_pos_of_pos (hProf0.2.2.1 _))),
                   fun h => absurd h (not_le_of_gt (sq_pos_of_pos (hProf1.2.2.1 _)))⟩
          · let z : ℝ × ℝ := (p.1 - 1, p.2)
            have hz_ne : z ≠ (0, 0) := by
              intro h0
              apply hp10
              ext
              · have := congrArg Prod.fst h0; dsimp [z] at this; linarith
              · have := congrArg Prod.snd h0; dsimp [z] at this; linarith
            have hρ_pos : 0 < polarRadius z := by
              unfold polarRadius
              apply Real.sqrt_pos.mpr
              by_contra! hle
              apply hz_ne
              ext <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
            have hcs := polar_cos_sin z
            have h_cos : polarRadius z * Real.cos (polarAngle z) = p.1 - 1 := congrArg Prod.fst hcs
            have h_sin : polarRadius z * Real.sin (polarAngle z) = p.2 := congrArg Prod.snd hcs
            rcases le_or_gt 1 p.1 with hge1 | hlt1
            · have hcos_nn : 0 ≤ Real.cos (polarAngle z) := by
                by_contra! hneg
                have : polarRadius z * Real.cos (polarAngle z) < 0 := mul_neg_of_pos_of_neg hρ_pos hneg
                linarith
              rw [hProf0.2.2.2.2.2.2.2.2.2.2.1 _ hcos_nn, hProf1.2.2.2.2.2.2.2.2.2.2.1 _ hcos_nn]
            · have hge_ell : 1 ≤ ((p.1 - 1) / (15 / 16)) ^ 16 + (p.2 / (98 / 128)) ^ 16 := by
                by_contra! hlt_ell
                exact hp ⟨hlt1, hlt_ell⟩
              have h_hom : ((p.1 - 1) / (15 / 16)) ^ 16 + (p.2 / (98 / 128)) ^ 16 =
                  polarRadius z ^ 16 * E_w (polarAngle z) := by
                rw [← h_cos, ← h_sin, hEw_homog]
              rw [h_hom, ← hRw_eq1 (polarAngle z)] at hge_ell
              have h16 := le_of_mul_le_mul_right hge_ell (hEw_pos (polarAngle z))
              have hle_r : R_out_w (polarAngle z) ≤ polarRadius z :=
                (hpow_le (by norm_num) (hRw_pos _).le hρ_pos.le).mp h16
              have h0_le : R_R0 (polarAngle z) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 := by
                have hr0 : R_R0 (polarAngle z) ≤ polarRadius z :=
                  le_trans (hRR_bound hProf0 (polarAngle z)) (by linarith [hRw_pos (polarAngle z)])
                calc R_R0 (polarAngle z) ^ 2 ≤ polarRadius z ^ 2 :=
                      pow_le_pow_left₀ (hProf0.2.2.1 _).le hr0 2
                  _ = (p.1 - 1) ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
              have h1_le : R_R1 (polarAngle z) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 := by
                have hr1 : R_R1 (polarAngle z) ≤ polarRadius z :=
                  le_trans (hRR_bound hProf1 (polarAngle z)) (by linarith [hRw_pos (polarAngle z)])
                calc R_R1 (polarAngle z) ^ 2 ≤ polarRadius z ^ 2 :=
                      pow_le_pow_left₀ (hProf1.2.2.1 _).le hr1 2
                  _ = (p.1 - 1) ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
              exact ⟨fun _ => h1_le, fun _ => h0_le⟩
        unfold rbgDogBoneSet
        simp only [Set.mem_union, Set.mem_ofPred_eq, hRR_iff]

    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (h_pointwise p).mp hp
    · intro hq
      obtain ⟨p, rfl⟩ := hWR_bij.2 q
      exact ⟨p, (h_pointwise p).mpr hq, rfl⟩

 have rbg_bulb_outer_radius_and_domain_update :
    ∃ R_out_b : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) R_out_b ∧
      (∀ ψ, R_out_b (ψ + 2 * Real.pi) = R_out_b ψ) ∧
      (∀ ψ, 0 < R_out_b ψ) ∧
      (∀ R_R R_L R_bulb : ℝ → ℝ,
        IsBoundedDogBoneProfiles R_R R_L R_bulb →
        ∀ ψ, R_bulb ψ ≤ (19 / 20) * R_out_b ψ) ∧
      (∀ R_R R_L R_bulb0 R_bulb1 : ℝ → ℝ,
        IsBoundedDogBoneProfiles R_R R_L R_bulb0 →
        IsBoundedDogBoneProfiles R_R R_L R_bulb1 →
        ∀ W_bot : ℝ × ℝ → ℝ × ℝ,
          IsStarRayProfileMap (0, -1) (fun z => (z.2, -z.1)) R_out_b R_bulb0 R_bulb1 W_bot →
          ((fun p : ℝ × ℝ => (-p.1, -p.2)) ∘ W_bot ∘
            (fun p : ℝ × ℝ => (-p.1, -p.2)) ∘ W_bot) '' rbgDogBoneSet R_R R_L R_bulb0 =
            rbgDogBoneSet R_R R_L R_bulb1) := by
  let a : ℝ → ℝ := fun ψ => Real.sin ψ ^ 2 / 81 + (400 / 841 : ℝ) * Real.cos ψ ^ 2
  let b : ℝ → ℝ := fun ψ => (320 / 841 : ℝ) * Real.cos ψ
  let c₀ : ℝ := 585 / 841
  have ha_lo : ∀ ψ : ℝ, 1 / 81 ≤ a ψ := by
    intro ψ
    have hcs := Real.sin_sq_add_cos_sq ψ
    dsimp [a]
    nlinarith [sq_nonneg (Real.cos ψ)]
  have ha_pos : ∀ ψ : ℝ, 0 < a ψ := fun ψ => lt_of_lt_of_le (by norm_num) (ha_lo ψ)
  have hdisc_pos : ∀ ψ : ℝ, 0 < b ψ ^ 2 + a ψ * c₀ := by
    intro ψ
    have ha := ha_lo ψ
    dsimp [c₀]
    nlinarith [sq_nonneg (b ψ)]
  let R_out_b : ℝ → ℝ := fun ψ => (-b ψ + Real.sqrt (b ψ ^ 2 + a ψ * c₀)) / a ψ

  have ha_sm : ContDiff ℝ (⊤ : ℕ∞) a :=
    ((Real.contDiff_sin.pow 2).div_const 81).add (contDiff_const.mul (Real.contDiff_cos.pow 2))
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) b := contDiff_const.mul Real.contDiff_cos
  have hRb_sm : ContDiff ℝ (⊤ : ℕ∞) R_out_b := by
    rw [contDiff_iff_contDiffAt]
    intro ψ
    have hdisc_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x => b x ^ 2 + a x * c₀) :=
      (hb_sm.pow 2).add (ha_sm.mul contDiff_const)
    exact (hb_sm.neg.contDiffAt.add
      (hdisc_sm.contDiffAt.sqrt (ne_of_gt (hdisc_pos ψ)))).div
      ha_sm.contDiffAt (ne_of_gt (ha_pos ψ))
  have hRb_per : ∀ ψ : ℝ, R_out_b (ψ + 2 * Real.pi) = R_out_b ψ := by
    intro ψ
    dsimp [R_out_b, a, b]
    rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hRb_pos : ∀ ψ : ℝ, 0 < R_out_b ψ := by
    intro ψ
    dsimp [R_out_b]
    apply div_pos _ (ha_pos ψ)
    have hlt : |b ψ| < Real.sqrt (b ψ ^ 2 + a ψ * c₀) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      have ha := ha_pos ψ
      dsimp [c₀]
      linarith
    linarith [le_abs_self (b ψ)]
  have hRb_quad : ∀ ψ : ℝ, a ψ * R_out_b ψ ^ 2 + 2 * b ψ * R_out_b ψ = c₀ := by
    intro ψ
    have hsq := Real.sq_sqrt (hdisc_pos ψ).le
    have h1 : a ψ * R_out_b ψ = -b ψ + Real.sqrt (b ψ ^ 2 + a ψ * c₀) :=
      mul_div_cancel₀ _ (ne_of_gt (ha_pos ψ))
    have h2 : a ψ * (a ψ * R_out_b ψ ^ 2 + 2 * b ψ * R_out_b ψ) = a ψ * c₀ := by
      calc a ψ * (a ψ * R_out_b ψ ^ 2 + 2 * b ψ * R_out_b ψ)
          = (a ψ * R_out_b ψ) ^ 2 + 2 * b ψ * (a ψ * R_out_b ψ) := by ring
        _ = (-b ψ + Real.sqrt (b ψ ^ 2 + a ψ * c₀)) ^ 2 +
              2 * b ψ * (-b ψ + Real.sqrt (b ψ ^ 2 + a ψ * c₀)) := by rw [h1]
        _ = Real.sqrt (b ψ ^ 2 + a ψ * c₀) ^ 2 - b ψ ^ 2 := by ring
        _ = a ψ * c₀ := by rw [hsq]; ring
    exact mul_left_cancel₀ (ne_of_gt (ha_pos ψ)) h2
  have ha_Rb_sq : ∀ ψ : ℝ, a ψ * R_out_b ψ ^ 2 ≤ 2025 / 841 := by
    intro ψ
    have hb_sq : b ψ ^ 2 ≤ (256 / 841 : ℝ) * a ψ := by
      have hdiff : (256 / 841 : ℝ) * a ψ - b ψ ^ 2 = (256 / 68121 : ℝ) * Real.sin ψ ^ 2 := by
        dsimp [a, b]; ring
      linarith [sq_nonneg (Real.sin ψ)]
    have habs_b : -b ψ ≤ (16 / 29 : ℝ) * Real.sqrt (a ψ) := by
      have h1 : |b ψ| ≤ Real.sqrt ((256 / 841 : ℝ) * a ψ) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hb_sq
      have h2 : Real.sqrt ((256 / 841 : ℝ) * a ψ) = (16 / 29 : ℝ) * Real.sqrt (a ψ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hs : Real.sqrt (256 / 841 : ℝ) = 16 / 29 := by
          rw [show (256 / 841 : ℝ) = (16 / 29 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hs]
      linarith [neg_le_abs (b ψ)]
    have hdisc_le : Real.sqrt (b ψ ^ 2 + a ψ * c₀) ≤ Real.sqrt (a ψ) := by
      apply Real.sqrt_le_sqrt
      dsimp [c₀]
      linarith
    have haR_le : a ψ * R_out_b ψ ≤ (45 / 29 : ℝ) * Real.sqrt (a ψ) := by
      have h1 : a ψ * R_out_b ψ = -b ψ + Real.sqrt (b ψ ^ 2 + a ψ * c₀) :=
        mul_div_cancel₀ _ (ne_of_gt (ha_pos ψ))
      linarith
    have haR_nn : 0 ≤ a ψ * R_out_b ψ := mul_nonneg (ha_pos ψ).le (hRb_pos ψ).le
    have hsq := pow_le_pow_left₀ haR_nn haR_le 2
    have hrhs : ((45 / 29 : ℝ) * Real.sqrt (a ψ)) ^ 2 = (2025 / 841 : ℝ) * a ψ := by
      rw [mul_pow, Real.sq_sqrt (ha_pos ψ).le]; norm_num
    have hlhs : (a ψ * R_out_b ψ) ^ 2 = (a ψ * R_out_b ψ ^ 2) * a ψ := by ring
    rw [hlhs, hrhs] at hsq
    exact le_of_mul_le_mul_right hsq (ha_pos ψ)

  have hEbulb_factor : ∀ (ρ ψ : ℝ),
      1 - (((-ρ * Real.sin ψ) / 9) ^ 2 + ((-1 + ρ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2) =
        (1 - ρ / R_out_b ψ) * (c₀ + (ρ / R_out_b ψ) * (a ψ * R_out_b ψ ^ 2)) := by
    intro ρ ψ
    set lam := ρ / R_out_b ψ
    have hρ : ρ = lam * R_out_b ψ := (div_mul_cancel₀ ρ (ne_of_gt (hRb_pos ψ))).symm
    have h2b : 2 * b ψ * R_out_b ψ = c₀ - a ψ * R_out_b ψ ^ 2 := by
      linarith [hRb_quad ψ]
    calc 1 - (((-ρ * Real.sin ψ) / 9) ^ 2 + ((-1 + ρ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2)
        = (585 / 841 : ℝ) - (a ψ * ρ ^ 2 + 2 * b ψ * ρ) := by dsimp [a, b]; ring
      _ = c₀ - (lam ^ 2 * (a ψ * R_out_b ψ ^ 2) + lam * (2 * b ψ * R_out_b ψ)) := by
            rw [hρ]; dsimp [c₀]; ring
      _ = c₀ - (lam ^ 2 * (a ψ * R_out_b ψ ^ 2) + lam * (c₀ - a ψ * R_out_b ψ ^ 2)) := by
            rw [h2b]
      _ = (1 - lam) * (c₀ + lam * (a ψ * R_out_b ψ ^ 2)) := by ring

  refine ⟨R_out_b, hRb_sm, hRb_per, hRb_pos, ?_, ?_⟩
  · intro R_R R_L R_bulb hProf ψ
    have hEb_lt := (hProf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ψ).2
    have hRb_p := hProf.2.2.2.2.2.2.2.2.1 ψ
    let lam := R_bulb ψ / R_out_b ψ
    have hlam_pos : 0 < lam := div_pos hRb_p (hRb_pos ψ)
    let P := c₀ + lam * (a ψ * R_out_b ψ ^ 2)
    have hfac : 1 - (((-R_bulb ψ * Real.sin ψ) / 9) ^ 2 +
        ((-1 + R_bulb ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2) = (1 - lam) * P :=
      hEbulb_factor (R_bulb ψ) ψ
    have hgt : 1 / 5 < (1 - lam) * P := by linarith
    have hpos2 : 0 < P := by
      have : 0 ≤ lam * (a ψ * R_out_b ψ ^ 2) :=
        mul_nonneg hlam_pos.le (mul_nonneg (ha_pos ψ).le (sq_nonneg _))
      dsimp [P, c₀]; linarith
    have h1mlam_pos : 0 < 1 - lam := by nlinarith
    have h2_le4 : P ≤ 4 := by
      have haR := ha_Rb_sq ψ
      have haR_nn : 0 ≤ a ψ * R_out_b ψ ^ 2 := mul_nonneg (ha_pos ψ).le (sq_nonneg _)
      dsimp [P, c₀]
      nlinarith
    have hlam_le : lam ≤ 19 / 20 := by nlinarith
    exact (div_le_iff₀ (hRb_pos ψ)).mp hlam_le
  · intro R_R R_L R_bulb0 R_bulb1 hProf0 hProf1 W_bot hWbot
    rcases hWbot with ⟨⟨_, hWbot_bij, _⟩, hWbot_P0, hWbot_fix, hWbot_iff⟩
    simp only [sub_zero, sub_neg_eq_add] at hWbot_fix hWbot_iff
    let J : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, -p.2)
    let W_top : ℝ × ℝ → ℝ × ℝ := J ∘ W_bot ∘ J
    let Waist : Set (ℝ × ℝ) :=
      {p | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
        R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
        R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2}
    let B_bot : (ℝ → ℝ) → Set (ℝ × ℝ) := fun Rb =>
      {p | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ Rb (polarAngle (p.2 + 1, -p.1)) ^ 2}
    let B_top : (ℝ → ℝ) → Set (ℝ × ℝ) := fun Rb =>
      {p | 3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ Rb (polarAngle (1 - p.2, p.1)) ^ 2}

    have hBbot_global : ∀ {Rb : ℝ → ℝ}, (∀ ψ, 0 < Rb ψ) →
        (∀ ψ, -1 + Rb ψ * Real.cos ψ ≤ -3 / 4) →
        ∀ p : ℝ × ℝ,
          p ∈ B_bot Rb ↔ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ Rb (polarAngle (p.2 + 1, -p.1)) ^ 2 := by
      intro Rb hpos hcap p
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases le_or_gt (p.2 + 1) 0 with hle | hgt
      · linarith
      · let wb : ℝ × ℝ := (p.2 + 1, -p.1)
        have hρ_pos : 0 < polarRadius wb := by
          unfold polarRadius
          exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1])
        have hcs := polar_cos_sin wb
        have hcos : polarRadius wb * Real.cos (polarAngle wb) = p.2 + 1 :=
          congrArg Prod.fst hcs
        have hcos_pos : 0 < Real.cos (polarAngle wb) := by
          by_contra! hle0
          have : polarRadius wb * Real.cos (polarAngle wb) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hρ_pos.le hle0
          linarith
        have hρ_le : polarRadius wb ≤ Rb (polarAngle wb) := by
          have hsq : polarRadius wb ^ 2 ≤ Rb (polarAngle wb) ^ 2 := by
            rw [polarRadius, Real.sq_sqrt (by positivity)]
            dsimp [wb]; linarith
          by_contra! hlt
          have := pow_lt_pow_left₀ hlt (hpos _).le (by norm_num : 2 ≠ 0)
          linarith
        have hprod := mul_le_mul_of_nonneg_right hρ_le hcos_pos.le
        rw [hcos] at hprod
        linarith [hcap (polarAngle wb)]

    have hBtop_eq_J : ∀ Rb : ℝ → ℝ, B_top Rb = J '' B_bot Rb := by
      intro Rb
      ext p
      constructor
      · intro hp
        refine ⟨J p, ?_, by ext <;> simp [J]⟩
        dsimp [B_bot, J]
        refine ⟨by linarith [hp.1], ?_⟩
        have h2 : (-p.1) ^ 2 + (-p.2 + 1) ^ 2 = p.1 ^ 2 + (p.2 - 1) ^ 2 := by ring
        have h3 : (-p.2 + 1, - -p.1) = (1 - p.2, p.1) := by ext <;> ring
        rw [h2, h3]; exact hp.2
      · rintro ⟨q, hq, rfl⟩
        dsimp [B_top, J]
        refine ⟨by linarith [hq.1], ?_⟩
        have h2 : (-q.1) ^ 2 + (-q.2 - 1) ^ 2 = q.1 ^ 2 + (q.2 + 1) ^ 2 := by ring
        have h3 : (1 - -q.2, -q.1) = (q.2 + 1, -q.1) := by ext <;> ring
        rw [h2, h3]; exact hq.2

    let U_bot : Set (ℝ × ℝ) :=
      {p | (p.1 / 9) ^ 2 + ((p.2 + 9 / 5) / (29 / 20)) ^ 2 < 1 ∧
        ¬ (0 < p.2 + 1 ∧ |p.1| ≤ (9 / 2) * (p.2 + 1))}

    have hUbot_y : ∀ p ∈ U_bot, p.2 < -7 / 20 ∧ (|p.1| ≤ 1 → p.2 < -7 / 9) := by
      rintro p ⟨hell, hnot_cone⟩
      have hy_sq : ((p.2 + 9 / 5) / (29 / 20)) ^ 2 < 1 := by
        nlinarith [sq_nonneg (p.1 / 9)]
      have hy_lt : p.2 + 9 / 5 < 29 / 20 := by nlinarith
      refine ⟨by linarith, fun hx1 => ?_⟩
      by_contra! hge
      exact hnot_cone ⟨by linarith, by linarith⟩

    have h_fix_Ubot : ∀ p : ℝ × ℝ, p ∉ U_bot → W_bot p = p := by
      intro p hp_not
      by_cases hp0 : p = (0, -1)
      · subst hp0; exact hWbot_P0
      · let wb : ℝ × ℝ := (p.2 + 1, -p.1)
        have hwb_ne : wb ≠ (0, 0) := by
          intro h0
          apply hp0
          ext
          · have := congrArg Prod.snd h0; dsimp [wb] at this; linarith
          · have := congrArg Prod.fst h0; dsimp [wb] at this; linarith
        have hρ_pos : 0 < polarRadius wb := by
          unfold polarRadius
          apply Real.sqrt_pos.mpr
          by_contra! hle
          apply hwb_ne
          ext <;> nlinarith [sq_nonneg wb.1, sq_nonneg wb.2]
        have hcs := polar_cos_sin wb
        have hcos : polarRadius wb * Real.cos (polarAngle wb) = p.2 + 1 := congrArg Prod.fst hcs
        have hsin : polarRadius wb * Real.sin (polarAngle wb) = -p.1 := congrArg Prod.snd hcs
        by_cases hcone : 0 < p.2 + 1 ∧ |p.1| ≤ (9 / 2) * (p.2 + 1)
        · have hcos_pos : 0 < Real.cos (polarAngle wb) := by
            by_contra! hle
            have : polarRadius wb * Real.cos (polarAngle wb) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hρ_pos.le hle
            linarith [hcone.1]
          have hsin_le : |Real.sin (polarAngle wb)| ≤ (9 / 2) * Real.cos (polarAngle wb) := by
            have h1 : polarRadius wb * |Real.sin (polarAngle wb)| = |p.1| := by
              have := congrArg abs hsin
              rwa [abs_mul, abs_of_pos hρ_pos, abs_neg] at this
            have h3 : (9 / 2) * (p.2 + 1) =
                polarRadius wb * ((9 / 2) * Real.cos (polarAngle wb)) := by
              rw [← hcos]; ring
            exact le_of_mul_le_mul_left (by linarith [hcone.2]) hρ_pos
          apply hWbot_fix p
          right
          rw [hProf0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hcos_pos hsin_le,
              hProf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hcos_pos hsin_le]
        · have hge_ell : 1 ≤ (p.1 / 9) ^ 2 + ((p.2 + 9 / 5) / (29 / 20)) ^ 2 := by
            by_contra! hlt_ell
            exact hp_not ⟨hlt_ell, hcone⟩
          have hp_coords : p.1 = -polarRadius wb * Real.sin (polarAngle wb) ∧
              p.2 = -1 + polarRadius wb * Real.cos (polarAngle wb) :=
            ⟨by linarith, by linarith⟩
          let lam := polarRadius wb / R_out_b (polarAngle wb)
          let P := c₀ + lam * (a (polarAngle wb) * R_out_b (polarAngle wb) ^ 2)
          have hfac : 1 - (((-polarRadius wb * Real.sin (polarAngle wb)) / 9) ^ 2 +
              ((-1 + polarRadius wb * Real.cos (polarAngle wb) + 9 / 5) / (29 / 20)) ^ 2) =
              (1 - lam) * P :=
            hEbulb_factor (polarRadius wb) (polarAngle wb)
          rw [← hp_coords.1, ← hp_coords.2] at hfac
          have hlam_pos : 0 < lam := div_pos hρ_pos (hRb_pos _)
          have hpos2 : 0 < P := by
            have : 0 ≤ lam * (a (polarAngle wb) * R_out_b (polarAngle wb) ^ 2) :=
              mul_nonneg hlam_pos.le (mul_nonneg (ha_pos _).le (sq_nonneg _))
            dsimp [P, c₀]; linarith
          have hle0 : (1 - lam) * P ≤ 0 := by linarith
          have hlam_ge1 : 1 ≤ lam := by nlinarith
          have hle_r : R_out_b (polarAngle wb) ≤ polarRadius wb :=
            (one_le_div (hRb_pos _)).mp hlam_ge1
          apply hWbot_fix p
          left
          calc R_out_b (polarAngle wb) ^ 2 ≤ polarRadius wb ^ 2 :=
                pow_le_pow_left₀ (hRb_pos _).le hle_r 2
            _ = wb.1 ^ 2 + wb.2 ^ 2 := Real.sq_sqrt (by positivity)
            _ = p.1 ^ 2 + (p.2 + 1) ^ 2 := by dsimp [wb]; ring

    have hWbot_Waist : W_bot '' Waist = Waist := by
      have heq : Set.EqOn W_bot id Waist := by
        intro p hp
        apply h_fix_Ubot p
        intro hU
        have hy := (hUbot_y p hU).2 hp.2.1
        linarith [(abs_le.mp hp.1).1]
      rw [heq.image_eq, Set.image_id]

    have hWbot_Btop : W_bot '' B_top R_bulb0 = B_top R_bulb0 := by
      have heq : Set.EqOn W_bot id (B_top R_bulb0) := by
        intro p hp
        apply h_fix_Ubot p
        intro hU
        have hy := (hUbot_y p hU).1
        linarith [hp.1]
      rw [heq.image_eq, Set.image_id]

    have hWbot_Bbot : W_bot '' B_bot R_bulb0 = B_bot R_bulb1 := by
      have hg0 := hBbot_global hProf0.2.2.2.2.2.2.2.2.1
        (fun ψ => (hProf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ψ).1)
      have hg1 := hBbot_global hProf1.2.2.2.2.2.2.2.2.1
        (fun ψ => (hProf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ψ).1)
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [hg1]
        exact (hWbot_iff p).1.mp ((hg0 p).mp hp)
      · intro hq
        obtain ⟨p, rfl⟩ := hWbot_bij.2 q
        refine ⟨p, ?_, rfl⟩
        rw [hg0]
        exact (hWbot_iff p).1.mpr ((hg1 (W_bot p)).mp hq)

    have hWtop_Waist : W_top '' Waist = Waist := by
      have heq : Set.EqOn W_top id Waist := by
        intro p hp
        have hJp_not : J p ∉ U_bot := by
          intro hU
          have hx : |(J p).1| ≤ 1 := by dsimp [J]; rw [abs_neg]; exact hp.2.1
          have hy := (hUbot_y (J p) hU).2 hx
          dsimp [J] at hy
          linarith [(abs_le.mp hp.1).2]
        show J (W_bot (J p)) = p
        rw [h_fix_Ubot (J p) hJp_not]
        ext <;> simp [J]
      rw [heq.image_eq, Set.image_id]

    have hWtop_Bbot : W_top '' B_bot R_bulb1 = B_bot R_bulb1 := by
      have heq : Set.EqOn W_top id (B_bot R_bulb1) := by
        intro p hp
        have hJp_not : J p ∉ U_bot := by
          intro hU
          have hy := (hUbot_y (J p) hU).1
          dsimp [J] at hy
          linarith [hp.1]
        show J (W_bot (J p)) = p
        rw [h_fix_Ubot (J p) hJp_not]
        ext <;> simp [J]
      rw [heq.image_eq, Set.image_id]

    have hWtop_Btop : W_top '' B_top R_bulb0 = B_top R_bulb1 := by
      rw [hBtop_eq_J R_bulb0, hBtop_eq_J R_bulb1]
      change (J ∘ W_bot ∘ J) '' (J '' B_bot R_bulb0) = J '' B_bot R_bulb1
      have hJJ : J ∘ J = id := by funext p; ext <;> simp [J]
      rw [← Set.image_comp, Function.comp_assoc, Function.comp_assoc, hJJ,
        Function.comp_id, Set.image_comp, hWbot_Bbot]

    have h_step_bot : W_bot '' (Waist ∪ B_bot R_bulb0 ∪ B_top R_bulb0) =
        Waist ∪ B_bot R_bulb1 ∪ B_top R_bulb0 := by
      rw [Set.image_union, Set.image_union, hWbot_Waist, hWbot_Bbot, hWbot_Btop]
    have h_step_top : W_top '' (Waist ∪ B_bot R_bulb1 ∪ B_top R_bulb0) =
        Waist ∪ B_bot R_bulb1 ∪ B_top R_bulb1 := by
      rw [Set.image_union, Set.image_union, hWtop_Waist, hWtop_Bbot, hWtop_Btop]
    have h_comp_eq : (J ∘ W_bot ∘ J ∘ W_bot) = W_top ∘ W_bot := rfl
    change (J ∘ W_bot ∘ J ∘ W_bot) '' (Waist ∪ B_bot R_bulb0 ∪ B_top R_bulb0) =
      Waist ∪ B_bot R_bulb1 ∪ B_top R_bulb1
    rw [h_comp_eq, Set.image_comp W_top W_bot, h_step_bot, h_step_top]

 exact fun R_R0 R_L0 R_bulb0 R_R1 R_L1 R_bulb1 hProf0 hProf1 => by
  let J : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, -p.2)
  have hJ_diffeo : IsGlobalPosDiffeo2 J := isGlobalPosDiffeo2_neg
  have hJJ : ∀ S : Set (ℝ × ℝ), J '' (J '' S) = S := by
    intro S
    rw [← Set.image_comp]
    have hid : J ∘ J = id := by funext p; ext <;> simp [J]
    rw [hid, Set.image_id]

  have hProf_100 : IsBoundedDogBoneProfiles R_R1 R_L0 R_bulb0 :=
    ⟨hProf1.1, hProf1.2.1, hProf1.2.2.1,
     hProf0.2.2.2.1, hProf0.2.2.2.2.1, hProf0.2.2.2.2.2.1,
     hProf0.2.2.2.2.2.2.1, hProf0.2.2.2.2.2.2.2.1, hProf0.2.2.2.2.2.2.2.2.1,
     hProf1.2.2.2.2.2.2.2.2.2.1, hProf1.2.2.2.2.2.2.2.2.2.2.1,
     hProf0.2.2.2.2.2.2.2.2.2.2.2.1, hProf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hProf0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hProf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

  have hProf_110 : IsBoundedDogBoneProfiles R_R1 R_L1 R_bulb0 :=
    ⟨hProf1.1, hProf1.2.1, hProf1.2.2.1,
     hProf1.2.2.2.1, hProf1.2.2.2.2.1, hProf1.2.2.2.2.2.1,
     hProf0.2.2.2.2.2.2.1, hProf0.2.2.2.2.2.2.2.1, hProf0.2.2.2.2.2.2.2.2.1,
     hProf1.2.2.2.2.2.2.2.2.2.1, hProf1.2.2.2.2.2.2.2.2.2.2.1,
     hProf1.2.2.2.2.2.2.2.2.2.2.2.1, hProf1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hProf0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hProf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

  obtain ⟨R_out_w, hRw_sm, hRw_per, hRw_pos, hRw_symm, hRw_upd⟩ :=
    rbg_waist_outer_radius_and_domain_update
  obtain ⟨R_out_b, hRb_sm, hRb_per, hRb_pos, hRb_le, hRb_upd⟩ :=
    rbg_bulb_outer_radius_and_domain_update

  
  obtain ⟨W_R, hWR⟩ := rbg_star_ray_global_diffeo_engine
    (1, 0) (fun z => z) (63 / 64) R_out_w R_R0 R_R1
    contDiff_id (fun _ _ _ => rfl) (fun _ => rfl) ⟨by norm_num, by norm_num⟩
    hRw_sm hRw_per hRw_pos
    hProf0.1 hProf0.2.1 hProf0.2.2.1
    hProf1.1 hProf1.2.1 hProf1.2.2.1
    (fun φ => ⟨(hRw_symm _ _ _ hProf0).1 φ, (hRw_symm _ _ _ hProf1).1 φ⟩)
  have hImg_R : W_R '' rbgDogBoneSet R_R0 R_L0 R_bulb0 = rbgDogBoneSet R_R1 R_L0 R_bulb0 :=
    hRw_upd R_R0 R_R1 R_L0 R_bulb0 hProf0 hProf_100 W_R hWR

  
  obtain ⟨hRL0_le, hRot0, hJ0⟩ := hRw_symm R_R1 R_L0 R_bulb0 hProf_100
  obtain ⟨hRL1_le, hRot1, hJ1⟩ := hRw_symm R_R1 R_L1 R_bulb0 hProf_110
  obtain ⟨W_R', hWR'⟩ := rbg_star_ray_global_diffeo_engine
    (1, 0) (fun z => z) (63 / 64) R_out_w
    (fun φ => R_L0 (φ + Real.pi)) (fun φ => R_L1 (φ + Real.pi))
    contDiff_id (fun _ _ _ => rfl) (fun _ => rfl) ⟨by norm_num, by norm_num⟩
    hRw_sm hRw_per hRw_pos
    hRot0.1 hRot0.2.1 hRot0.2.2.1
    hRot1.1 hRot1.2.1 hRot1.2.2.1
    (fun φ => ⟨(hRw_symm _ _ _ hRot0).1 φ, (hRw_symm _ _ _ hRot1).1 φ⟩)
  let W_L : ℝ × ℝ → ℝ × ℝ := J ∘ W_R' ∘ J
  have hWL_diffeo : IsGlobalPosDiffeo2 W_L :=
    isGlobalPosDiffeo2_comp (isGlobalPosDiffeo2_comp hJ_diffeo hWR'.1) hJ_diffeo
  have hImg_L : W_L '' rbgDogBoneSet R_R1 R_L0 R_bulb0 = rbgDogBoneSet R_R1 R_L1 R_bulb0 := by
    change (J ∘ (W_R' ∘ J)) '' rbgDogBoneSet R_R1 R_L0 R_bulb0 = rbgDogBoneSet R_R1 R_L1 R_bulb0
    rw [Set.image_comp J (W_R' ∘ J), Set.image_comp W_R' J, hJ0,
      hRw_upd _ _ _ _ hRot0 hRot1 W_R' hWR', ← hJ1, hJJ]

  
  obtain ⟨W_bot, hWbot⟩ := rbg_star_ray_global_diffeo_engine
    (0, -1) (fun z => (z.2, -z.1)) (19 / 20) R_out_b R_bulb0 R_bulb1
    (contDiff_snd.prodMk contDiff_fst.neg)
    (fun t _ z => Prod.ext rfl (by dsimp; ring))
    (fun z => by dsimp; ring)
    ⟨by norm_num, by norm_num⟩
    hRb_sm hRb_per hRb_pos
    hProf0.2.2.2.2.2.2.1 hProf0.2.2.2.2.2.2.2.1 hProf0.2.2.2.2.2.2.2.2.1
    hProf1.2.2.2.2.2.2.1 hProf1.2.2.2.2.2.2.2.1 hProf1.2.2.2.2.2.2.2.2.1
    (fun ψ => ⟨hRb_le _ _ _ hProf_110 ψ, hRb_le _ _ _ hProf1 ψ⟩)
  let W_bulbs : ℝ × ℝ → ℝ × ℝ := J ∘ W_bot ∘ J ∘ W_bot
  have hWbulbs_diffeo : IsGlobalPosDiffeo2 W_bulbs :=
    isGlobalPosDiffeo2_comp
      (isGlobalPosDiffeo2_comp (isGlobalPosDiffeo2_comp hWbot.1 hJ_diffeo) hWbot.1)
      hJ_diffeo
  have hImg_bulbs :
      W_bulbs '' rbgDogBoneSet R_R1 R_L1 R_bulb0 = rbgDogBoneSet R_R1 R_L1 R_bulb1 :=
    hRb_upd R_R1 R_L1 R_bulb0 R_bulb1 hProf_110 hProf1 W_bot hWbot

  let W_all : ℝ × ℝ → ℝ × ℝ := W_bulbs ∘ W_L ∘ W_R
  refine ⟨W_all,
    isGlobalPosDiffeo2_comp (isGlobalPosDiffeo2_comp hWR.1 hWL_diffeo) hWbulbs_diffeo, ?_⟩
  change (W_bulbs ∘ (W_L ∘ W_R)) '' rbgDogBoneSet R_R0 R_L0 R_bulb0 = rbgDogBoneSet R_R1 R_L1 R_bulb1
  rw [Set.image_comp W_bulbs (W_L ∘ W_R), Set.image_comp W_L W_R, hImg_R, hImg_L, hImg_bulbs]

