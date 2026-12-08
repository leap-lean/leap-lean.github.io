import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part19

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem frame6_iso_vertical_bridges_spec (hAlphaDiff : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp)
    (hAlphaSymm : ∀ s : ℝ, f6IsoAlphaSp (207 - s) = 5 * Real.pi / 2 - f6IsoAlphaSp s)
    (hAlphaBr1 : ∀ s ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps),
      f6IsoAlphaSp s = 5 * Real.pi / 8 + f6IsoMBr * (s - (94 - f6IsoEps)))
    (B_init B_sum K_poly : Knot)
    (hBSum : B_sum.curve = frame6BSumCurve B_init)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ s ∈ Set.Ioo (94 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (113 + f6IsoEps),
        deriv (f6IsoFamily B_sum K_poly t) (2 * Real.pi * s / 131) ≠ 0) ∧
      Set.InjOn (fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131))
        (Set.Ioo (94 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (113 + f6IsoEps)) ∧
      (∀ s ∈ Set.Ioo (94 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (113 + f6IsoEps),
        let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
        12 / 256 < p 2 ∧ p 2 < 84 / 256 ∧
          1 / 2 < (p 0) ^ 2 + (p 1) ^ 2 ∧ (p 0) ^ 2 + (p 1) ^ 2 < 5 / 8 ∧
          -2 / 256 < p 1) :=
by
  have hConvLt : ∀ (lam a1 a2 b1 b2 : ℝ),
      0 ≤ lam → lam ≤ 1 → a1 < a2 → b1 < b2 →
      (1 - lam) * a1 + lam * b1 < (1 - lam) * a2 + lam * b2 := by
    clear * -
    intro lam a1 a2 b1 b2 h0 h1 ha hb
    rcases le_or_gt lam (1 / 2) with hl | hl <;> nlinarith
  have hConvNeg : ∀ (lam a b : ℝ),
      0 ≤ lam → lam ≤ 1 → a < 0 → b < 0 → (1 - lam) * a + lam * b < 0 := by
    clear * -
    intro lam a b h0 h1 ha hb
    rcases le_or_gt lam (1 / 2) with hl | hl <;> nlinarith
  have hBoxPt : ∀ (lam bz bx by_ kz ky : ℝ),
      0 ≤ lam → lam ≤ 1 →
      12 / 256 < bz → bz < 84 / 256 →
      765 / 1024 ≤ bx → bx ≤ 3 / 4 →
      -1 / 256 < by_ → by_ < 17 / 256 →
      12 / 256 < kz → kz < 84 / 256 →
      -2 / 256 < ky → ky < 18 / 256 →
      12 / 256 < (1 - lam) * bz + lam * kz ∧
      (1 - lam) * bz + lam * kz < 84 / 256 ∧
      1 / 2 < ((1 - lam) * bx + lam * (3 / 4)) ^ 2 + ((1 - lam) * by_ + lam * ky) ^ 2 ∧
      ((1 - lam) * bx + lam * (3 / 4)) ^ 2 + ((1 - lam) * by_ + lam * ky) ^ 2 < 5 / 8 ∧
      -2 / 256 < (1 - lam) * by_ + lam * ky := by
    clear * -
    intro lam bz bx by_ kz ky h0 h1 hbz1 hbz2 hbx1 hbx2 hby1 hby2 hkz1 hkz2 hky1 hky2
    have hz1 : 12 / 256 < (1 - lam) * bz + lam * kz := by
      rcases le_or_gt lam (1 / 2) with hl | hl <;> nlinarith
    have hz2 : (1 - lam) * bz + lam * kz < 84 / 256 := by
      rcases le_or_gt lam (1 / 2) with hl | hl <;> nlinarith
    have hx1 : 765 / 1024 ≤ (1 - lam) * bx + lam * (3 / 4) := by nlinarith
    have hx2 : (1 - lam) * bx + lam * (3 / 4) ≤ 3 / 4 := by nlinarith
    have hy1 : -2 / 256 < (1 - lam) * by_ + lam * ky := by
      rcases le_or_gt lam (1 / 2) with hl | hl <;> nlinarith
    have hy2 : (1 - lam) * by_ + lam * ky < 18 / 256 := by
      rcases le_or_gt lam (1 / 2) with hl | hl <;> nlinarith
    have hy_sq0 : 0 ≤ ((1 - lam) * by_ + lam * ky) ^ 2 := sq_nonneg _
    have hr1 : 1 / 2 < ((1 - lam) * bx + lam * (3 / 4)) ^ 2 + ((1 - lam) * by_ + lam * ky) ^ 2 := by
      nlinarith [hx1, hy_sq0]
    have hx_sq : ((1 - lam) * bx + lam * (3 / 4)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [hx1, hx2]
    have hy_sq : ((1 - lam) * by_ + lam * ky) ^ 2 < (9 / 128 : ℝ) ^ 2 := by nlinarith [hy1, hy2]
    exact ⟨hz1, hz2, hr1, by linarith, hy1⟩
  have hEps : f6IsoEps = 1 / 4096 := rfl
  have hEps_pos : (0 : ℝ) < f6IsoEps := by rw [hEps]; norm_num
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hAddJ : ∀ (j : Fin 3) (v w : R3), (v + w) j = v j + w j := by
    intro j v w
    change inscribedProjR3 j (v + w) = inscribedProjR3 j v + inscribedProjR3 j w
    exact map_add _ _ _
  have hSubJ : ∀ (j : Fin 3) (v w : R3), (v - w) j = v j - w j := by
    intro j v w
    change inscribedProjR3 j (v - w) = inscribedProjR3 j v - inscribedProjR3 j w
    exact map_sub _ _ _
  have hSmulJ : ∀ (j : Fin 3) (a : ℝ) (v : R3), (a • v) j = a * (v j) := by
    intro j a v
    change inscribedProjR3 j (a • v) = a * inscribedProjR3 j v
    rw [map_smul, smul_eq_mul]

  
  have hSymm_cont : Continuous symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.continuous.add continuous_const).sub
      (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))).div_const 2
  have hSymm_refl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    have h1 : 1 - (1 - x) = x := by ring
    rw [h1]
    ring
  have hSymm_bd : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    have h0 := hSymm_zero (1 - x) (by linarith)
    linarith [hSymm_refl x]
  have hSymm_open : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < symmStep x ∧ symmStep x < 1 := by
    intro x hx
    unfold symmStep
    have h1 : 0 < Real.smoothTransition x := Real.smoothTransition.pos_of_pos hx.1
    have h2 : Real.smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
    have h3 : 0 < Real.smoothTransition (1 - x) :=
      Real.smoothTransition.pos_of_pos (by linarith [hx.2])
    have h4 : Real.smoothTransition (1 - x) ≤ 1 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymm_mono : Monotone symmStep := by
    intro a b hab
    unfold symmStep
    have h1 := Real.smoothTransition.monotone hab
    have h2 := Real.smoothTransition.monotone (show 1 - b ≤ 1 - a by linarith)
    linarith
  have hSt_deriv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d : ℝ, 0 < d ∧ HasDerivAt Real.smoothTransition d x := by
    intro x hx
    have hf_deriv : ∀ u : ℝ, HasDerivAt expNegInvGlue ((u⁻¹) ^ 2 * expNegInvGlue u) u := by
      intro u
      have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
      simpa using h
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hfx_pos : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx0
    have hf1x_pos : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos hx1
    let fp : ℝ → ℝ := fun u => (u⁻¹) ^ 2 * expNegInvGlue u
    have hfp_x : 0 < fp x := mul_pos (pow_pos (inv_pos.mpr hx0) 2) hfx_pos
    have hfp_1x : 0 < fp (1 - x) := mul_pos (pow_pos (inv_pos.mpr hx1) 2) hf1x_pos
    have hd1 : HasDerivAt expNegInvGlue (fp x) x := hf_deriv x
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
      · rfl
      · ring
    have hd2 : HasDerivAt (fun u : ℝ => expNegInvGlue (1 - u)) (fp (1 - x) * (-1)) x :=
      HasDerivAt.comp x (hf_deriv (1 - x)) hsub
    have hden_pos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := add_pos hfx_pos hf1x_pos
    have hdiv : HasDerivAt
        (fun u : ℝ => expNegInvGlue u / (expNegInvGlue u + expNegInvGlue (1 - u)))
        ((fp x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
          expNegInvGlue x * (fp x + fp (1 - x) * (-1))) /
          (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
      hd1.div (hd1.add hd2) (ne_of_gt hden_pos)
    have hnum_eq :
        fp x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
          expNegInvGlue x * (fp x + fp (1 - x) * (-1)) =
        fp x * expNegInvGlue (1 - x) + expNegInvGlue x * fp (1 - x) := by ring
    have hnum_pos :
        0 < fp x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
          expNegInvGlue x * (fp x + fp (1 - x) * (-1)) := by
      rw [hnum_eq]
      positivity
    refine ⟨_, div_pos hnum_pos (pow_pos hden_pos 2), ?_⟩
    have hst_fn : (Real.smoothTransition : ℝ → ℝ) =
        fun u : ℝ => expNegInvGlue u / (expNegInvGlue u + expNegInvGlue (1 - u)) := by
      funext u; rfl
    rw [hst_fn]
    exact hdiv
  have hSymm_deriv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d : ℝ, 0 < d ∧ HasDerivAt symmStep d x := by
    intro x hx
    obtain ⟨d1, hd1_pos, hd1⟩ := hSt_deriv_pos x hx
    obtain ⟨d2, hd2_pos, hd2⟩ :=
      hSt_deriv_pos (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
      · rfl
      · ring
    have hd2_comp : HasDerivAt (fun u : ℝ => Real.smoothTransition (1 - u)) (d2 * (-1)) x :=
      HasDerivAt.comp x hd2 hsub
    have hcomb : HasDerivAt
        (fun u : ℝ => (Real.smoothTransition u + 1 - Real.smoothTransition (1 - u)) / 2)
        (((d1 + 0) - d2 * (-1)) / 2) x :=
      (((hd1.add (hasDerivAt_const x (1 : ℝ))).sub hd2_comp)).div_const 2
    refine ⟨((d1 + 0) - d2 * (-1)) / 2, by linarith, ?_⟩
    exact hcomb

  
  have hUTurnY_symm : ∀ w : ℝ, frame6UTurnY (Real.pi / 2 - w) = -frame6UTurnY w := by
    intro w
    unfold frame6UTurnY
    have harg : (Real.pi / 2 - w - Real.pi / 8) / (Real.pi / 4) =
        1 - (w - Real.pi / 8) / (Real.pi / 4) := by
      field_simp [hpi_ne]
      ring
    rw [harg, hSymm_refl]
    ring
  let fG : ℝ → ℝ := fun u =>
    (1 / 2 : ℝ) *
      ((1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) -
       (1 - symmStep ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8))))
  have hfG_eq : ∀ w : ℝ, frame6UTurnG w = ∫ u in (0 : ℝ)..w, fG u := fun _ => rfl
  have hfG_cont : Continuous fG := by
    dsimp [fG]
    exact continuous_const.mul
      ((continuous_const.sub
         (hSymm_cont.comp ((continuous_id.sub continuous_const).div_const _))).sub
       (continuous_const.sub
         (hSymm_cont.comp (((continuous_const.sub continuous_id).sub continuous_const).div_const _))))
  have hfG_anti : ∀ u : ℝ, fG (Real.pi / 2 - u) = -fG u := by
    intro u
    dsimp [fG]
    have h1 : Real.pi / 2 - (Real.pi / 2 - u) - Real.pi / 16 = u - Real.pi / 16 := by ring
    rw [h1]
    ring
  have hfG_int_zero : (∫ u in (0 : ℝ)..(Real.pi / 2), fG u) = 0 := by
    have hsub1 : (∫ u in (0 : ℝ)..(Real.pi / 2), fG (Real.pi / 2 - u)) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), fG u := by
      rw [intervalIntegral.integral_comp_sub_left fG (Real.pi / 2), sub_self, sub_zero]
    have hsub2 : (∫ u in (0 : ℝ)..(Real.pi / 2), fG (Real.pi / 2 - u)) =
        -∫ u in (0 : ℝ)..(Real.pi / 2), fG u := by
      have hcongr : (fun u => fG (Real.pi / 2 - u)) = (fun u => -fG u) := funext hfG_anti
      rw [hcongr, intervalIntegral.integral_neg]
    linarith
  have hUTurnG_symm : ∀ w : ℝ, frame6UTurnG (Real.pi / 2 - w) = frame6UTurnG w := by
    intro w
    rw [hfG_eq, hfG_eq]
    have hsub1 : (∫ u in (0 : ℝ)..w, fG (Real.pi / 2 - u)) =
        ∫ u in (Real.pi / 2 - w)..(Real.pi / 2), fG u := by
      rw [intervalIntegral.integral_comp_sub_left fG (Real.pi / 2), sub_zero]
    have hsub2 : (∫ u in (0 : ℝ)..w, fG (Real.pi / 2 - u)) =
        -∫ u in (0 : ℝ)..w, fG u := by
      have hcongr : (fun u => fG (Real.pi / 2 - u)) = (fun u => -fG u) := funext hfG_anti
      rw [hcongr, intervalIntegral.integral_neg]
    have hadj : (∫ u in (0 : ℝ)..(Real.pi / 2 - w), fG u) +
        (∫ u in (Real.pi / 2 - w)..(Real.pi / 2), fG u) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), fG u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hfG_cont.intervalIntegrable 0 (Real.pi / 2 - w))
        (hfG_cont.intervalIntegrable (Real.pi / 2 - w) (Real.pi / 2))
    linarith [hfG_int_zero]
  have hUTurnG_half : ∀ w ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      0 ≤ frame6UTurnG w ∧ frame6UTurnG w < 1 / 2 := by
    intro w hw
    rw [hfG_eq]
    have hfG_lo : ∀ u ∈ Set.Icc (0 : ℝ) w, 0 ≤ fG u := by
      intro u hu
      dsimp [fG]
      have hle_arg : (u - Real.pi / 16) / (Real.pi / 8) ≤
          (Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [hu.2, hw.2]
      linarith [hSymm_mono hle_arg]
    have hfG_hi : ∀ u ∈ Set.Icc (0 : ℝ) w, fG u ≤ 1 / 2 := by
      intro u _
      dsimp [fG]
      have b1 := hSymm_bd ((u - Real.pi / 16) / (Real.pi / 8))
      have b2 := hSymm_bd ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8))
      linarith
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..w, fG u :=
      intervalIntegral.integral_nonneg hw.1 hfG_lo
    have hmono : (∫ u in (0 : ℝ)..w, fG u) ≤ ∫ _ in (0 : ℝ)..w, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on hw.1 (hfG_cont.intervalIntegrable 0 w)
        (continuous_const.intervalIntegrable 0 w) hfG_hi
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact ⟨hnonneg, by nlinarith [hw.2, Real.pi_lt_four]⟩
  have hUTurnG_bd : ∀ w ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      0 ≤ frame6UTurnG w ∧ frame6UTurnG w < 1 / 2 := by
    intro w hw
    rcases le_or_gt w (Real.pi / 4) with hle | hgt
    · exact hUTurnG_half w ⟨hw.1, hle⟩
    · rw [← hUTurnG_symm w]
      exact hUTurnG_half (Real.pi / 2 - w) ⟨by linarith [hw.2], by linarith [hgt]⟩
  have hBeta_xy : ∀ (u_arg v : ℝ), |u_arg| ≤ 1 →
      765 / 1024 ≤ (frame6BetaBox (u_arg, (v, 0))) 0 ∧
      (frame6BetaBox (u_arg, (v, 0))) 0 ≤ 3 / 4 ∧
      -1 / 256 < (frame6BetaBox (u_arg, (v, 0))) 1 ∧
      (frame6BetaBox (u_arg, (v, 0))) 1 < 17 / 256 := by
    intro u_arg v hu
    unfold frame6BetaBox
    dsimp only []
    rw [hmk0, hmk1]
    set chi : ℝ := symmStep (v + 1 / 2)
    have hchi : 0 ≤ chi ∧ chi ≤ 1 := hSymm_bd (v + 1 / 2)
    have hdel : frame6Delta2 = 1 / 4096 := rfl
    have habs_du : |frame6Delta2 * u_arg| ≤ 1 / 4096 := by
      rw [abs_mul, hdel, abs_of_pos (by norm_num)]
      linarith
    have hdu_bounds : -(1 / 4096 : ℝ) ≤ frame6Delta2 * u_arg ∧
        frame6Delta2 * u_arg ≤ 1 / 4096 := abs_le.mp habs_du
    have hdu_sq : (frame6Delta2 * u_arg) ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := by
      nlinarith [hdu_bounds.1, hdu_bounds.2]
    have hcos_hi : Real.cos (frame6Delta2 * u_arg) ≤ 1 := Real.cos_le_one _
    have hcos_lo : 255 / 256 ≤ Real.cos (frame6Delta2 * u_arg) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := frame6Delta2 * u_arg)
      linarith [hdu_sq]
    have hsin_abs : |Real.sin (frame6Delta2 * u_arg)| ≤ 1 / 4096 :=
      le_trans Real.abs_sin_le_abs habs_du
    have hsin_bounds : -(1 / 4096 : ℝ) ≤ Real.sin (frame6Delta2 * u_arg) ∧
        Real.sin (frame6Delta2 * u_arg) ≤ 1 / 4096 := abs_le.mp hsin_abs
    refine ⟨by nlinarith [hchi.1, hchi.2, hcos_lo],
            by nlinarith [hchi.1, hchi.2, hcos_hi],
            by nlinarith [hchi.1, hchi.2, hdu_bounds.1, hsin_bounds.1],
            by nlinarith [hchi.1, hchi.2, hdu_bounds.2, hsin_bounds.2]⟩
  have hBSum_branch1 : ∀ θ : ℝ, Real.pi / 2 < θ → θ ≤ Real.pi →
      B_sum.curve θ = frame6BetaBox ((frame6Gamma1 θ).1, ((frame6Gamma1 θ).2, 0)) := by
    intro θ hlo hhi
    rw [hBSum]
    unfold frame6BSumCurve
    have hfl : Int.floor (θ / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨by push_cast; exact div_nonneg (by linarith) h2pi_pos.le, ?_⟩
      push_cast; rw [zero_add, div_lt_iff₀ h2pi_pos]; linarith
    dsimp only []
    rw [hfl]
    push_cast
    have h0 : θ - 2 * Real.pi * 0 = θ := by ring
    rw [h0, if_neg (not_le.mpr hlo), if_pos hhi]
  have hBSum_branch2 : ∀ θ : ℝ, 3 * Real.pi / 2 < θ → θ < 2 * Real.pi →
      B_sum.curve θ = frame6BetaBox ((frame6Gamma2 θ).1, ((frame6Gamma2 θ).2, 0)) := by
    intro θ hlo hhi
    rw [hBSum]
    unfold frame6BSumCurve
    have hfl : Int.floor (θ / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨by push_cast; exact div_nonneg (by linarith) h2pi_pos.le, ?_⟩
      push_cast; rw [zero_add, div_lt_iff₀ h2pi_pos]; linarith
    dsimp only []
    rw [hfl]
    push_cast
    have h0 : θ - 2 * Real.pi * 0 = θ := by ring
    rw [h0, if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith)),
        if_neg (not_le.mpr hlo)]
  have hB_pair : ∀ τ ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps),
      let b1 := B_sum.curve (f6IsoAlphaSp (94 + τ))
      let b2 := B_sum.curve (f6IsoAlphaSp (113 - τ))
      b1 2 = 84 / 256 - (9 / 32) * symmStep ((τ + f6IsoEps) / (1 + 2 * f6IsoEps)) ∧
      b1 2 = b2 2 ∧
      12 / 256 < b1 2 ∧ b1 2 < 84 / 256 ∧
      b1 1 < b2 1 ∧
      (765 / 1024 ≤ b1 0 ∧ b1 0 ≤ 3 / 4 ∧ -1 / 256 < b1 1 ∧ b1 1 < 17 / 256) ∧
      (765 / 1024 ≤ b2 0 ∧ b2 0 ≤ 3 / 4 ∧ -1 / 256 < b2 1 ∧ b2 1 < 17 / 256) := by
    intro τ hτ
    dsimp only []
    have hden : (0 : ℝ) < 1 + 2 * f6IsoEps := by rw [hEps]; norm_num
    set x_br : ℝ := (τ + f6IsoEps) / (1 + 2 * f6IsoEps)
    have hx_lo : 0 < x_br := div_pos (by linarith [hτ.1]) hden
    have hx_hi : x_br < 1 := (div_lt_iff₀ hden).mpr (by linarith [hτ.2])
    have hs1_mem : 94 + τ ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    set α₁ : ℝ := f6IsoAlphaSp (94 + τ)
    have hα₁_eq : α₁ = 5 * Real.pi / 8 + (Real.pi / 4) * x_br := by
      dsimp [α₁, x_br]
      rw [hAlphaBr1 (94 + τ) hs1_mem]
      unfold f6IsoMBr
      ring
    have hα₁_lo : 5 * Real.pi / 8 < α₁ := by rw [hα₁_eq]; nlinarith [hpi_pos, hx_lo]
    have hα₁_hi : α₁ < 7 * Real.pi / 8 := by rw [hα₁_eq]; nlinarith [hpi_pos, hx_hi]
    set α₂ : ℝ := f6IsoAlphaSp (113 - τ)
    have hα₂_eq : α₂ = 5 * Real.pi / 2 - α₁ := by
      dsimp [α₂, α₁]
      have harg : (113 - τ : ℝ) = 207 - (94 + τ) := by ring
      rw [harg, hAlphaSymm (94 + τ)]
    have hα₂_lo : 13 * Real.pi / 8 < α₂ := by rw [hα₂_eq]; linarith
    have hα₂_hi : α₂ < 15 * Real.pi / 8 := by rw [hα₂_eq]; linarith
    set s_rel : ℝ := α₁ - Real.pi / 2
    have hs_rel_mem : s_rel ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨by dsimp [s_rel]; linarith, by dsimp [s_rel]; linarith⟩
    have hs_rel_arg : (s_rel - Real.pi / 8) / (Real.pi / 4) = x_br := by
      dsimp [s_rel]
      rw [hα₁_eq]
      field_simp [hpi_ne]
      ring
    set U : ℝ := 1 - frame6UTurnG s_rel
    set v : ℝ := frame6UTurnY s_rel
    have hU_bd : 1 / 2 < U ∧ U ≤ 1 := by
      have hg := hUTurnG_bd s_rel hs_rel_mem
      dsimp [U]
      exact ⟨by linarith [hg.2], by linarith [hg.1]⟩
    have hv_eq : v = -(3 / 4 : ℝ) + (3 / 2 : ℝ) * symmStep x_br := by
      dsimp [v]
      unfold frame6UTurnY
      rw [hs_rel_arg]
    have hb1_eq : B_sum.curve α₁ = frame6BetaBox (-U, (v, 0)) := by
      rw [hBSum_branch1 α₁ (by linarith) (by linarith)]
      unfold frame6Gamma1
      dsimp only []
      have hu_eq : -1 + frame6UTurnG s_rel = -U := by dsimp [U]; ring
      change frame6BetaBox (-1 + frame6UTurnG s_rel, (v, 0)) = frame6BetaBox (-U, (v, 0))
      rw [hu_eq]
    have hb2_eq : B_sum.curve α₂ = frame6BetaBox (U, (v, 0)) := by
      rw [hBSum_branch2 α₂ (by linarith) (by linarith)]
      unfold frame6Gamma2
      dsimp only []
      have hs2_eq : α₂ - 3 * Real.pi / 2 = Real.pi / 2 - s_rel := by
        dsimp [s_rel]; rw [hα₂_eq]; ring
      change frame6BetaBox (1 - frame6UTurnG (α₂ - 3 * Real.pi / 2),
          (-frame6UTurnY (α₂ - 3 * Real.pi / 2), 0)) = frame6BetaBox (U, (v, 0))
      rw [hs2_eq, hUTurnG_symm s_rel, hUTurnY_symm s_rel, neg_neg]
    have hz1_eq : (B_sum.curve α₁) 2 = 84 / 256 - (9 / 32) * symmStep x_br := by
      rw [hb1_eq]; unfold frame6BetaBox; dsimp only []; rw [hmk2, hv_eq]; ring
    have hz2_eq : (B_sum.curve α₂) 2 = 84 / 256 - (9 / 32) * symmStep x_br := by
      rw [hb2_eq]; unfold frame6BetaBox; dsimp only []; rw [hmk2, hv_eq]; ring
    have hsym_open := hSymm_open x_br ⟨hx_lo, hx_hi⟩
    have hy_lt : (B_sum.curve α₁) 1 < (B_sum.curve α₂) 1 := by
      rw [hb1_eq, hb2_eq]
      unfold frame6BetaBox
      dsimp only []
      rw [hmk1, hmk1]
      set chi : ℝ := symmStep (v + 1 / 2)
      have hchi : 0 ≤ chi ∧ chi ≤ 1 := hSymm_bd (v + 1 / 2)
      have hneg_mul : frame6Delta2 * (-U) = -(frame6Delta2 * U) := by ring
      rw [hneg_mul, Real.sin_neg]
      have hdel_pos : (0 : ℝ) < frame6Delta2 * U := by
        unfold frame6Delta2; linarith [hU_bd.1]
      have hdel_lt_pi : frame6Delta2 * U < Real.pi := by
        unfold frame6Delta2; linarith [hU_bd.2, Real.pi_gt_three]
      have hsin_pos : 0 < Real.sin (frame6Delta2 * U) :=
        Real.sin_pos_of_pos_of_lt_pi hdel_pos hdel_lt_pi
      rcases le_or_gt chi (1 / 2) with hc | hc <;>
        nlinarith [hchi.1, hchi.2, hdel_pos, hsin_pos]
    have hxy1 : 765 / 1024 ≤ (B_sum.curve α₁) 0 ∧ (B_sum.curve α₁) 0 ≤ 3 / 4 ∧
        -1 / 256 < (B_sum.curve α₁) 1 ∧ (B_sum.curve α₁) 1 < 17 / 256 := by
      rw [hb1_eq]
      exact hBeta_xy (-U) v (by rw [abs_neg, abs_of_pos (by linarith [hU_bd.1])]; exact hU_bd.2)
    have hxy2 : 765 / 1024 ≤ (B_sum.curve α₂) 0 ∧ (B_sum.curve α₂) 0 ≤ 3 / 4 ∧
        -1 / 256 < (B_sum.curve α₂) 1 ∧ (B_sum.curve α₂) 1 < 17 / 256 := by
      rw [hb2_eq]
      exact hBeta_xy U v (by rw [abs_of_pos (by linarith [hU_bd.1])]; exact hU_bd.2)
    exact ⟨hz1_eq, by rw [hz1_eq, hz2_eq],
      by rw [hz1_eq]; linarith [hsym_open.2],
      by rw [hz1_eq]; linarith [hsym_open.1],
      hy_lt, hxy1, hxy2⟩
  have hB_zderiv : ∀ s ∈ Set.Ioo (94 - f6IsoEps) (95 + f6IsoEps),
      deriv (fun u => (B_sum.curve (f6IsoAlphaSp u)) 2) s < 0 := by
    intro s hs
    let fz : ℝ → ℝ := fun u =>
      84 / 256 - (9 / 32) * symmStep ((u - (94 - f6IsoEps)) / (1 + 2 * f6IsoEps))
    have hev : (fun u => (B_sum.curve (f6IsoAlphaSp u)) 2) =ᶠ[nhds s] fz := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      have hτ : u - 94 ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h := (hB_pair (u - 94) hτ).1
      have hu1 : 94 + (u - 94) = u := by ring
      have hu2 : (u - 94 + f6IsoEps) = u - (94 - f6IsoEps) := by ring
      rw [hu1, hu2] at h
      exact h
    rw [hev.deriv_eq]
    have hden : (0 : ℝ) < 1 + 2 * f6IsoEps := by rw [hEps]; norm_num
    set x₀ : ℝ := (s - (94 - f6IsoEps)) / (1 + 2 * f6IsoEps)
    have hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hs.1]) hden, (div_lt_iff₀ hden).mpr (by linarith [hs.2])⟩
    obtain ⟨d_sym, hd_pos, hd_sym⟩ := hSymm_deriv_pos x₀ hx₀
    have hlin : HasDerivAt (fun u : ℝ => (u - (94 - f6IsoEps)) / (1 + 2 * f6IsoEps))
        (1 / (1 + 2 * f6IsoEps)) s := by
      simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s (94 - f6IsoEps))).div_const
        (1 + 2 * f6IsoEps)
    have hcomp : HasDerivAt fz
        (0 - (9 / 32) * (d_sym * (1 / (1 + 2 * f6IsoEps)))) s :=
      (hasDerivAt_const s (84 / 256 : ℝ)).sub
        ((HasDerivAt.comp s hd_sym hlin).const_mul (9 / 32 : ℝ))
    rw [hcomp.deriv]
    have hprod_pos : 0 < d_sym * (1 / (1 + 2 * f6IsoEps)) :=
      mul_pos hd_pos (div_pos one_pos hden)
    linarith

  
  let g_sa : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hg_cont : Continuous g_sa :=
    (continuous_const.mul (hSymm_cont.comp ((continuous_id.add continuous_const).div_const 2))).sub
      continuous_const
  have hg_odd : ∀ σ : ℝ, g_sa (-σ) = -g_sa σ := by
    intro σ
    dsimp [g_sa]
    have harg : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
    rw [harg, hSymm_refl]
    ring
  have hg_int_zero : (∫ σ in (-1 : ℝ)..1, g_sa σ) = 0 := by
    have h1 : (∫ σ in (-1 : ℝ)..1, g_sa (-σ)) = ∫ σ in (-1 : ℝ)..1, g_sa σ := by
      simpa using intervalIntegral.integral_comp_neg g_sa (a := -1) (b := 1)
    have h2 : (∫ σ in (-1 : ℝ)..1, g_sa (-σ)) = -∫ σ in (-1 : ℝ)..1, g_sa σ := by
      have hcongr : (fun σ => g_sa (-σ)) = (fun σ => -g_sa σ) := funext hg_odd
      rw [hcongr, intervalIntegral.integral_neg]
    linarith
  have hSaU_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    intro w
    unfold smoothAbsUnit
    have h1 : (∫ σ in w..1, g_sa (-σ)) = ∫ σ in (-1 : ℝ)..(-w), g_sa σ := by
      simpa using intervalIntegral.integral_comp_neg g_sa (a := w) (b := 1)
    have h2 : (∫ σ in w..1, g_sa (-σ)) = -∫ σ in w..1, g_sa σ := by
      have hcongr : (fun σ => g_sa (-σ)) = (fun σ => -g_sa σ) := funext hg_odd
      rw [hcongr, intervalIntegral.integral_neg]
    have hadj : (∫ σ in (-1 : ℝ)..w, g_sa σ) + (∫ σ in w..1, g_sa σ) =
        ∫ σ in (-1 : ℝ)..1, g_sa σ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-1) w) (hg_cont.intervalIntegrable w 1)
    change 1 + (∫ σ in (-1 : ℝ)..(-w), g_sa σ) = 1 + ∫ σ in (-1 : ℝ)..w, g_sa σ
    linarith [hg_int_zero]
  have hSa_pos : ∀ u : ℝ,
      smoothAbs (1 / 4096 : ℝ) u = (1 / 4096 : ℝ) * smoothAbsUnit (u / (1 / 4096 : ℝ)) := by
    intro u; unfold smoothAbs; rw [if_neg (by norm_num)]
  have hSa_even : ∀ u : ℝ, smoothAbs (1 / 4096 : ℝ) (-u) = smoothAbs (1 / 4096 : ℝ) u := by
    intro u; rw [hSa_pos, hSa_pos, neg_div, hSaU_even]
  have hSa_le_neg : ∀ u : ℝ, u ≤ -(1 / 4096 : ℝ) → smoothAbs (1 / 4096 : ℝ) u = -u := by
    intro u hu
    rw [hSa_pos]
    unfold smoothAbsUnit
    set w : ℝ := u / (1 / 4096 : ℝ)
    have hw : w ≤ -1 := by dsimp [w]; linarith
    have heq_on : Set.EqOn g_sa (fun _ => (-1 : ℝ)) (Set.uIcc (-1 : ℝ) w) := by
      intro σ hσ
      rw [Set.uIcc_of_ge hw] at hσ
      dsimp [g_sa]
      rw [hSymm_zero ((σ + 1) / 2) (by linarith [hσ.2])]
      ring
    have hint : (∫ σ in (-1 : ℝ)..w, g_sa σ) = ∫ _ in (-1 : ℝ)..w, (-1 : ℝ) :=
      intervalIntegral.integral_congr heq_on
    change (1 / 4096 : ℝ) * (1 + ∫ σ in (-1 : ℝ)..w, g_sa σ) = -u
    rw [hint, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [w]
    ring
  have hSa_ge_pos : ∀ u : ℝ, (1 / 4096 : ℝ) ≤ u → smoothAbs (1 / 4096 : ℝ) u = u := by
    intro u hu
    rw [← hSa_even u, hSa_le_neg (-u) (by linarith), neg_neg]
  have hSa_deriv : ∀ u : ℝ,
      HasDerivAt (smoothAbs (1 / 4096 : ℝ)) (g_sa (u / (1 / 4096 : ℝ))) u := by
    intro u
    have hfn : smoothAbs (1 / 4096 : ℝ) =
        fun x : ℝ => (1 / 4096 : ℝ) * (1 + ∫ σ in (-1 : ℝ)..(x / (1 / 4096 : ℝ)), g_sa σ) := by
      funext x; exact hSa_pos x
    rw [hfn]
    have hftc : HasDerivAt (fun w : ℝ => ∫ σ in (-1 : ℝ)..w, g_sa σ)
        (g_sa (u / (1 / 4096 : ℝ))) (u / (1 / 4096 : ℝ)) :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (-1) _)
        (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
    have hlin : HasDerivAt (fun x : ℝ => x / (1 / 4096 : ℝ)) (1 / (1 / 4096 : ℝ)) u := by
      simpa using (hasDerivAt_id u).div_const (1 / 4096 : ℝ)
    have hcomp := (HasDerivAt.comp u ((hasDerivAt_const _ (1 : ℝ)).add hftc) hlin).const_mul
      (1 / 4096 : ℝ)
    have hval : (1 / 4096 : ℝ) * ((0 + g_sa (u / (1 / 4096 : ℝ))) * (1 / (1 / 4096 : ℝ))) =
        g_sa (u / (1 / 4096 : ℝ)) := by ring
    rwa [hval] at hcomp
  let h_pos : ℝ → ℝ := fun u => u + smoothAbs (1 / 4096 : ℝ) u
  let h_neg : ℝ → ℝ := fun u => smoothAbs (1 / 4096 : ℝ) u - u
  have hh_pos_deriv : ∀ u : ℝ,
      HasDerivAt h_pos (2 * symmStep ((u / (1 / 4096 : ℝ) + 1) / 2)) u := by
    intro u
    have hd := (hasDerivAt_id u).add (hSa_deriv u)
    have hval : 1 + g_sa (u / (1 / 4096 : ℝ)) =
        2 * symmStep ((u / (1 / 4096 : ℝ) + 1) / 2) := by
      dsimp [g_sa]; ring
    rwa [hval] at hd
  have hh_pos_deriv_pos : ∀ u : ℝ, -(1 / 4096 : ℝ) < u → 0 < deriv h_pos u := by
    intro u hu
    rw [(hh_pos_deriv u).deriv]
    set z : ℝ := (u / (1 / 4096 : ℝ) + 1) / 2
    have hz0 : 0 < z := by dsimp [z]; linarith
    rcases lt_or_ge z 1 with hz1 | hz1
    · linarith [(hSymm_open z ⟨hz0, hz1⟩).1]
    · rw [hSymm_one z hz1]; norm_num
  have hh_pos_cont : Continuous h_pos :=
    (show Differentiable ℝ h_pos from fun u => (hh_pos_deriv u).differentiableAt).continuous
  have hh_pos_mono : StrictMonoOn h_pos (Set.Ici (-(1 / 4096 : ℝ))) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hh_pos_cont.continuousOn
    intro u hu
    rw [interior_Ici] at hu
    exact hh_pos_deriv_pos u hu
  have hh_pos_le : ∀ u : ℝ, u ≤ -(1 / 4096 : ℝ) → h_pos u = 0 := by
    intro u hu; dsimp [h_pos]; rw [hSa_le_neg u hu]; ring
  have hh_pos_ge : ∀ u : ℝ, (1 / 4096 : ℝ) ≤ u → h_pos u = 2 * u := by
    intro u hu; dsimp [h_pos]; rw [hSa_ge_pos u hu]; ring
  have hh_pos_gt0 : ∀ u : ℝ, -(1 / 4096 : ℝ) < u → 0 < h_pos u := by
    intro u hu
    have h0 := hh_pos_le (-(1 / 4096 : ℝ)) le_rfl
    have hm := hh_pos_mono (Set.mem_Ici.mpr le_rfl) (le_of_lt hu) hu
    linarith
  have hh_pos_nonneg : ∀ u : ℝ, 0 ≤ h_pos u := by
    intro u
    rcases le_or_gt u (-(1 / 4096 : ℝ)) with h | h
    · rw [hh_pos_le u h]
    · exact le_of_lt (hh_pos_gt0 u h)
  have hh_pos_lt_2eps : ∀ u : ℝ, u < (1 / 4096 : ℝ) → h_pos u < 2 * (1 / 4096 : ℝ) := by
    intro u hu
    rcases le_or_gt u (-(1 / 4096 : ℝ)) with h | h
    · rw [hh_pos_le u h]; norm_num
    · have h1 := hh_pos_ge (1 / 4096 : ℝ) le_rfl
      have hm := hh_pos_mono (le_of_lt h) (by norm_num : -(1 / 4096 : ℝ) ≤ 1 / 4096) hu
      linarith
  have hh_pos_lt_1 : ∀ u : ℝ, u < 1 / 2 → h_pos u < 1 := by
    intro u hu
    rcases le_or_gt u (-(1 / 4096 : ℝ)) with h | h
    · rw [hh_pos_le u h]; norm_num
    · have h1 := hh_pos_ge (1 / 2 : ℝ) (by norm_num)
      have hm := hh_pos_mono (le_of_lt h) (by norm_num : -(1 / 4096 : ℝ) ≤ 1 / 2) hu
      linarith
  have hh_neg_eq : ∀ u : ℝ, h_neg u = h_pos (-u) := by
    intro u; dsimp [h_neg, h_pos]; rw [hSa_even u]; ring
  have hh_neg_nonneg : ∀ u : ℝ, 0 ≤ h_neg u := fun u => by rw [hh_neg_eq]; exact hh_pos_nonneg (-u)
  have hh_neg_gt0 : ∀ u : ℝ, u < (1 / 4096 : ℝ) → 0 < h_neg u := by
    intro u hu; rw [hh_neg_eq]; exact hh_pos_gt0 (-u) (by linarith)
  have hh_neg_lt_2eps : ∀ u : ℝ, -(1 / 4096 : ℝ) < u → h_neg u < 2 * (1 / 4096 : ℝ) := by
    intro u hu; rw [hh_neg_eq]; exact hh_pos_lt_2eps (-u) (by linarith)
  have hh_neg_lt_1 : ∀ u : ℝ, -1 / 2 < u → h_neg u < 1 := by
    intro u hu; rw [hh_neg_eq]; exact hh_pos_lt_1 (-u) (by linarith)
  have hh_neg_deriv : ∀ u : ℝ,
      HasDerivAt h_neg (-2 * symmStep (((-u) / (1 / 4096 : ℝ) + 1) / 2)) u := by
    intro u
    have hfn : h_neg = fun x : ℝ => h_pos (-x) := funext hh_neg_eq
    rw [hfn]
    have hd := HasDerivAt.comp u (hh_pos_deriv (-u)) (hasDerivAt_id u).neg
    have hval : 2 * symmStep (((-u) / (1 / 4096 : ℝ) + 1) / 2) * (-1) =
        -2 * symmStep (((-u) / (1 / 4096 : ℝ) + 1) / 2) := by ring
    rwa [hval] at hd
  have hh_neg_deriv_neg : ∀ u : ℝ, u < (1 / 4096 : ℝ) → deriv h_neg u < 0 := by
    intro u hu
    rw [(hh_neg_deriv u).deriv]
    have hp := hh_pos_deriv_pos (-u) (by linarith)
    rw [(hh_pos_deriv (-u)).deriv] at hp
    linarith

  
  have hLenSum : frame6BandSumVerts.length = 131 := by
    unfold frame6BandSumVerts; rw [List.length_map]; rfl
  have hNeSum : frame6BandSumVerts.length ≠ 0 := by omega
  have hK_local : ∀ (k_nat : ℕ) (s : ℝ),
      1 ≤ k_nat → k_nat ≤ 129 →
      Int.floor (s + 1 / 2) = (k_nat : ℤ) →
      K_poly.curve (2 * Real.pi * s / 131) =
        let vp := frame6BandSumVerts.getD (k_nat - 1) 0
        let vc := frame6BandSumVerts.getD k_nat 0
        let vn := frame6BandSumVerts.getD (k_nat + 1) 0
        let u := s - (k_nat : ℝ)
        vc + (u / 2) • ((vc - vp) + (vn - vc)) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) • ((vn - vc) - (vc - vp)) := by
    intro k_nat s hk1 hk2 hfl
    rw [hKPoly]
    unfold smoothCornerRound
    rw [dif_neg hNeSum]
    dsimp only []
    rw [List.getElem_eq_getD (fallback := (0 : R3)),
        List.getElem_eq_getD (fallback := (0 : R3)),
        List.getElem_eq_getD (fallback := (0 : R3))]
    have hs_eq : (frame6BandSumVerts.length : ℝ) * (2 * Real.pi * s / 131) / (2 * Real.pi) = s := by
      rw [hLenSum]; push_cast; field_simp [h2pi_ne]
    rw [hs_eq, hfl]
    have hidx : (((k_nat : ℤ) % (frame6BandSumVerts.length : ℤ)).toNat) = k_nat := by
      rw [hLenSum]
      push_cast
      have hmod : (k_nat : ℤ) % (131 : ℤ) = (k_nat : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      exact Int.toNat_natCast k_nat
    rw [hidx, hLenSum]
    have hm1 : (k_nat + 131 - 1) % 131 = k_nat - 1 := by omega
    have hm2 : k_nat % 131 = k_nat := by omega
    have hm3 : (k_nat + 1) % 131 = k_nat + 1 := by omega
    rw [hm1, hm2, hm3]
    push_cast
    rfl
  have hQ0 : ∀ a b c : ℤ, (q256ToR3 (a, b, c)) 0 = (a : ℝ) / 256 := fun _ _ _ => rfl
  have hQ1 : ∀ a b c : ℤ, (q256ToR3 (a, b, c)) 1 = (b : ℝ) / 256 := fun _ _ _ => rfl
  have hQ2 : ∀ a b c : ℤ, (q256ToR3 (a, b, c)) 2 = (c : ℝ) / 256 := fun _ _ _ => rfl
  have hCornerJ : ∀ (j : Fin 3) (vp vc vn : R3) (u sa : ℝ),
      (vc + (u / 2) • ((vc - vp) + (vn - vc)) + (sa / 2) • ((vn - vc) - (vc - vp))) j =
        vc j + (u / 2) * ((vc j - vp j) + (vn j - vc j)) +
          (sa / 2) * ((vn j - vc j) - (vc j - vp j)) := by
    intro j vp vc vn u sa
    simp only [hAddJ, hSubJ, hSmulJ]
  have hV93 : frame6BandSumVerts.getD 93 0 = q256ToR3 (192, 12, 84) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl
  have hV94 : frame6BandSumVerts.getD 94 0 = q256ToR3 (192, 15, 84) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl
  have hV95 : frame6BandSumVerts.getD 95 0 = q256ToR3 (192, -1, 12) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl
  have hV96 : frame6BandSumVerts.getD 96 0 = q256ToR3 (192, -32, 12) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl
  have hV111 : frame6BandSumVerts.getD 111 0 = q256ToR3 (192, 20, 12) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl
  have hV112 : frame6BandSumVerts.getD 112 0 = q256ToR3 (192, 1, 12) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl
  have hV113 : frame6BandSumVerts.getD 113 0 = q256ToR3 (192, 17, 84) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl
  have hV114 : frame6BandSumVerts.getD 114 0 = q256ToR3 (192, 20, 84) := by
    unfold frame6BandSumVerts frame6BandSumQ256; rfl

  have hK94 : ∀ u : ℝ, -1 / 2 ≤ u → u < 1 / 2 →
      let p := K_poly.curve (2 * Real.pi * (94 + u) / 131)
      p 0 = 3 / 4 ∧
      p 1 = 15 / 256 + (-16 * h_pos u - 3 * h_neg u) / 512 ∧
      p 2 = 84 / 256 - (9 / 64) * h_pos u := by
    intro u hlo hhi
    have hfl : Int.floor ((94 + u) + 1 / 2) = (94 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hk := hK_local 94 (94 + u) (by norm_num) (by norm_num) hfl
    have hsub : (94 + u : ℝ) - (94 : ℕ) = u := by push_cast; ring
    dsimp only [] at hk ⊢
    rw [hk, hsub]
    refine ⟨?_, ?_, ?_⟩
    · rw [hCornerJ, hV93, hV94, hV95, hQ0, hQ0, hQ0]; push_cast; ring
    · rw [hCornerJ, hV93, hV94, hV95, hQ1, hQ1, hQ1]; dsimp [h_pos, h_neg]; push_cast; ring
    · rw [hCornerJ, hV93, hV94, hV95, hQ2, hQ2, hQ2]; dsimp [h_pos]; push_cast; ring
  have hK95 : ∀ u : ℝ, -1 / 2 ≤ u → u < 1 / 2 →
      let p := K_poly.curve (2 * Real.pi * (95 + u) / 131)
      p 0 = 3 / 4 ∧
      p 1 = -1 / 256 + (16 * h_neg u - 31 * h_pos u) / 512 ∧
      p 2 = 12 / 256 + (9 / 64) * h_neg u := by
    intro u hlo hhi
    have hfl : Int.floor ((95 + u) + 1 / 2) = (95 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hk := hK_local 95 (95 + u) (by norm_num) (by norm_num) hfl
    have hsub : (95 + u : ℝ) - (95 : ℕ) = u := by push_cast; ring
    dsimp only [] at hk ⊢
    rw [hk, hsub]
    refine ⟨?_, ?_, ?_⟩
    · rw [hCornerJ, hV94, hV95, hV96, hQ0, hQ0, hQ0]; push_cast; ring
    · rw [hCornerJ, hV94, hV95, hV96, hQ1, hQ1, hQ1]; dsimp [h_pos, h_neg]; push_cast; ring
    · rw [hCornerJ, hV94, hV95, hV96, hQ2, hQ2, hQ2]; dsimp [h_neg]; push_cast; ring
  have hK113 : ∀ τ : ℝ, -1 / 2 < τ → τ ≤ 1 / 2 →
      let p := K_poly.curve (2 * Real.pi * (113 - τ) / 131)
      p 0 = 3 / 4 ∧
      p 1 = 17 / 256 + (-16 * h_pos τ + 3 * h_neg τ) / 512 ∧
      p 2 = 84 / 256 - (9 / 64) * h_pos τ := by
    intro τ hlo hhi
    have hfl : Int.floor ((113 - τ) + 1 / 2) = (113 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hk := hK_local 113 (113 - τ) (by norm_num) (by norm_num) hfl
    have hsub : (113 - τ : ℝ) - (113 : ℕ) = -τ := by push_cast; ring
    dsimp only [] at hk ⊢
    rw [hk, hsub, hSa_even τ]
    refine ⟨?_, ?_, ?_⟩
    · rw [hCornerJ, hV112, hV113, hV114, hQ0, hQ0, hQ0]; push_cast; ring
    · rw [hCornerJ, hV112, hV113, hV114, hQ1, hQ1, hQ1]; dsimp [h_pos, h_neg]; push_cast; ring
    · rw [hCornerJ, hV112, hV113, hV114, hQ2, hQ2, hQ2]; dsimp [h_pos]; push_cast; ring
  have hK112 : ∀ η : ℝ, -1 / 2 < η → η ≤ 1 / 2 →
      let p := K_poly.curve (2 * Real.pi * (112 - η) / 131)
      p 0 = 3 / 4 ∧
      p 1 = 1 / 256 + (16 * h_neg η + 19 * h_pos η) / 512 ∧
      p 2 = 12 / 256 + (9 / 64) * h_neg η := by
    intro η hlo hhi
    have hfl : Int.floor ((112 - η) + 1 / 2) = (112 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hk := hK_local 112 (112 - η) (by norm_num) (by norm_num) hfl
    have hsub : (112 - η : ℝ) - (112 : ℕ) = -η := by push_cast; ring
    dsimp only [] at hk ⊢
    rw [hk, hsub, hSa_even η]
    refine ⟨?_, ?_, ?_⟩
    · rw [hCornerJ, hV111, hV112, hV113, hQ0, hQ0, hQ0]; push_cast; ring
    · rw [hCornerJ, hV111, hV112, hV113, hQ1, hQ1, hQ1]; dsimp [h_pos, h_neg]; push_cast; ring
    · rw [hCornerJ, hV111, hV112, hV113, hQ2, hQ2, hQ2]; dsimp [h_neg]; push_cast; ring
  have hK_mid : ∀ τ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      let p1 := K_poly.curve (2 * Real.pi * (94 + τ) / 131)
      let p2 := K_poly.curve (2 * Real.pi * (113 - τ) / 131)
      (p1 0 = 3 / 4 ∧ p1 1 = (15 - 16 * τ) / 256 ∧ p1 2 = (84 - 72 * τ) / 256) ∧
      (p2 0 = 3 / 4 ∧ p2 1 = (17 - 16 * τ) / 256 ∧ p2 2 = (84 - 72 * τ) / 256) := by
    intro τ hτ
    dsimp only []
    constructor
    · rcases lt_or_ge τ (1 / 2) with hlt | hge
      · obtain ⟨hx, hy, hz⟩ := hK94 τ (by linarith [hτ.1]) hlt
        have hp : h_pos τ = 2 * τ := hh_pos_ge τ (by linarith [hτ.1])
        have hn : h_neg τ = 0 := by rw [hh_neg_eq, hh_pos_le (-τ) (by linarith [hτ.1])]
        exact ⟨hx, by rw [hy, hp, hn]; ring, by rw [hz, hp]; ring⟩
      · have hs : (94 + τ : ℝ) = 95 + (τ - 1) := by ring
        rw [hs]
        obtain ⟨hx, hy, hz⟩ := hK95 (τ - 1) (by linarith) (by linarith [hτ.2])
        have hp : h_pos (τ - 1) = 0 := hh_pos_le (τ - 1) (by linarith [hτ.2])
        have hn : h_neg (τ - 1) = 2 * (1 - τ) := by
          rw [hh_neg_eq]
          have hneg : -(τ - 1) = 1 - τ := by ring
          rw [hneg, hh_pos_ge (1 - τ) (by linarith [hτ.2])]
        exact ⟨hx, by rw [hy, hp, hn]; ring, by rw [hz, hn]; ring⟩
    · rcases le_or_gt τ (1 / 2) with hle | hgt
      · obtain ⟨hx, hy, hz⟩ := hK113 τ (by linarith [hτ.1]) hle
        have hp : h_pos τ = 2 * τ := hh_pos_ge τ (by linarith [hτ.1])
        have hn : h_neg τ = 0 := by rw [hh_neg_eq, hh_pos_le (-τ) (by linarith [hτ.1])]
        exact ⟨hx, by rw [hy, hp, hn]; ring, by rw [hz, hp]; ring⟩
      · have hs : (113 - τ : ℝ) = 112 - (τ - 1) := by ring
        rw [hs]
        obtain ⟨hx, hy, hz⟩ := hK112 (τ - 1) (by linarith) (by linarith [hτ.2])
        have hp : h_pos (τ - 1) = 0 := hh_pos_le (τ - 1) (by linarith [hτ.2])
        have hn : h_neg (τ - 1) = 2 * (1 - τ) := by
          rw [hh_neg_eq]
          have hneg : -(τ - 1) = 1 - τ := by ring
          rw [hneg, hh_pos_ge (1 - τ) (by linarith [hτ.2])]
        exact ⟨hx, by rw [hy, hp, hn]; ring, by rw [hz, hn]; ring⟩
  have hK_pair : ∀ τ ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps),
      let k1 := K_poly.curve (2 * Real.pi * (94 + τ) / 131)
      let k2 := K_poly.curve (2 * Real.pi * (113 - τ) / 131)
      k1 2 = k2 2 ∧
      12 / 256 < k1 2 ∧ k1 2 < 84 / 256 ∧
      k1 1 < k2 1 ∧
      (k1 0 = 3 / 4 ∧ -2 / 256 < k1 1 ∧ k1 1 < 18 / 256) ∧
      (k2 0 = 3 / 4 ∧ -2 / 256 < k2 1 ∧ k2 1 < 18 / 256) := by
    intro τ hτ
    dsimp only []
    have hτ_lo : -(1 / 4096 : ℝ) < τ := by rw [← hEps]; exact hτ.1
    have hτ_hi : τ < 1 + (1 / 4096 : ℝ) := by rw [← hEps]; exact hτ.2
    rcases lt_or_ge τ (1 / 2) with hlt1 | hge1
    · obtain ⟨hx1, hy1, hz1⟩ := hK94 τ (by linarith) hlt1
      obtain ⟨hx2, hy2, hz2⟩ := hK113 τ (by linarith) (le_of_lt hlt1)
      have hp0 := hh_pos_gt0 τ hτ_lo
      have hp1 := hh_pos_lt_1 τ hlt1
      have hn0 := hh_neg_nonneg τ
      have hn2 := hh_neg_lt_2eps τ hτ_lo
      refine ⟨by rw [hz1, hz2], by rw [hz1]; linarith, by rw [hz1]; linarith,
        by rw [hy1, hy2]; linarith,
        ⟨hx1, by rw [hy1]; linarith, by rw [hy1]; linarith⟩,
        ⟨hx2, by rw [hy2]; linarith, by rw [hy2]; linarith⟩⟩
    · rcases lt_or_ge τ (3 / 4) with hlt2 | hge2
      · obtain ⟨⟨hx1, hy1, hz1⟩, ⟨hx2, hy2, hz2⟩⟩ := hK_mid τ ⟨by linarith, hlt2⟩
        refine ⟨by rw [hz1, hz2], by rw [hz1]; linarith, by rw [hz1]; linarith,
          by rw [hy1, hy2]; linarith,
          ⟨hx1, by rw [hy1]; linarith, by rw [hy1]; linarith⟩,
          ⟨hx2, by rw [hy2]; linarith, by rw [hy2]; linarith⟩⟩
      · set η : ℝ := τ - 1
        have hη_lo : -1 / 2 < η := by dsimp [η]; linarith
        have hη_hi : η < (1 / 4096 : ℝ) := by dsimp [η]; linarith
        have hs1 : (94 + τ : ℝ) = 95 + η := by dsimp [η]; ring
        have hs2 : (113 - τ : ℝ) = 112 - η := by dsimp [η]; ring
        rw [hs1, hs2]
        obtain ⟨hx1, hy1, hz1⟩ := hK95 η (le_of_lt hη_lo) (by linarith)
        obtain ⟨hx2, hy2, hz2⟩ := hK112 η hη_lo (by linarith)
        have hn0 := hh_neg_gt0 η hη_hi
        have hn1 := hh_neg_lt_1 η hη_lo
        have hp0 := hh_pos_nonneg η
        have hp2 := hh_pos_lt_2eps η hη_hi
        refine ⟨by rw [hz1, hz2], by rw [hz1]; linarith, by rw [hz1]; linarith,
          by rw [hy1, hy2]; linarith,
          ⟨hx1, by rw [hy1]; linarith, by rw [hy1]; linarith⟩,
          ⟨hx2, by rw [hy2]; linarith, by rw [hy2]; linarith⟩⟩
  have hK_zderiv : ∀ s ∈ Set.Ioo (94 - f6IsoEps) (95 + f6IsoEps),
      deriv (fun u => (K_poly.curve (2 * Real.pi * u / 131)) 2) s < 0 := by
    intro s hs
    rcases lt_or_ge s (94 + 1 / 2) with h1 | h1
    · have hs_mem : s ∈ Set.Ioo (94 - f6IsoEps) (94 + 1 / 2) := ⟨hs.1, h1⟩
      have hev : (fun u => (K_poly.curve (2 * Real.pi * u / 131)) 2) =ᶠ[nhds s]
          (fun u => 84 / 256 - (9 / 64) * h_pos (u - 94)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_mem] with u hu
        have h := (hK94 (u - 94) (by linarith [hu.1, hEps]) (by linarith [hu.2])).2.2
        have hu_eq : 94 + (u - 94) = u := by ring
        rwa [hu_eq] at h
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun u : ℝ => 84 / 256 - (9 / 64) * h_pos (u - 94))
          (0 - (9 / 64) * (2 * symmStep (((s - 94) / (1 / 4096 : ℝ) + 1) / 2) * 1)) s := by
        have hsub : HasDerivAt (fun u : ℝ => u - 94) 1 s := by
          convert (hasDerivAt_id s).sub (hasDerivAt_const s (94 : ℝ)) using 1
          · rfl
          · ring
        exact (hasDerivAt_const s (84 / 256 : ℝ)).sub
          ((HasDerivAt.comp s (hh_pos_deriv (s - 94)) hsub).const_mul (9 / 64 : ℝ))
      rw [hd.deriv]
      have hp := hh_pos_deriv_pos (s - 94) (by linarith [hs.1, hEps])
      rw [(hh_pos_deriv (s - 94)).deriv] at hp
      linarith
    · rcases lt_or_ge s (94 + 3 / 4) with h2 | h2
      · have hs_mem : s ∈ Set.Ioo (94 + 1 / 4 : ℝ) (94 + 3 / 4) := ⟨by linarith, h2⟩
        have hev : (fun u => (K_poly.curve (2 * Real.pi * u / 131)) 2) =ᶠ[nhds s]
            (fun u => (84 - 72 * (u - 94)) / 256) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs_mem] with u hu
          have h := (hK_mid (u - 94) ⟨by linarith [hu.1], by linarith [hu.2]⟩).1.2.2
          have hu_eq : 94 + (u - 94) = u := by ring
          rwa [hu_eq] at h
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun u : ℝ => (84 - 72 * (u - 94)) / 256) (-72 / 256) s := by
          have hfn : (fun u : ℝ => (84 - 72 * (u - 94)) / 256) =
              fun u : ℝ => (-72 / 256 : ℝ) * u + (84 + 72 * 94) / 256 := by
            funext u; ring
          rw [hfn]
          convert ((hasDerivAt_id s).const_mul (-72 / 256 : ℝ)).add
            (hasDerivAt_const s ((84 + 72 * 94) / 256 : ℝ)) using 1
          · rfl
          · ring
        rw [hd.deriv]
        norm_num
      · have hs_mem : s ∈ Set.Ioo (94 + 1 / 2 : ℝ) (95 + f6IsoEps) := ⟨by linarith, hs.2⟩
        have hev : (fun u => (K_poly.curve (2 * Real.pi * u / 131)) 2) =ᶠ[nhds s]
            (fun u => 12 / 256 + (9 / 64) * h_neg (u - 95)) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs_mem] with u hu
          have h := (hK95 (u - 95) (by linarith [hu.1]) (by linarith [hu.2, hEps])).2.2
          have hu_eq : 95 + (u - 95) = u := by ring
          rwa [hu_eq] at h
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun u : ℝ => 12 / 256 + (9 / 64) * h_neg (u - 95))
            (0 + (9 / 64) * (-2 * symmStep (((-(s - 95)) / (1 / 4096 : ℝ) + 1) / 2) * 1)) s := by
          have hsub : HasDerivAt (fun u : ℝ => u - 95) 1 s := by
            convert (hasDerivAt_id s).sub (hasDerivAt_const s (95 : ℝ)) using 1
            · rfl
            · ring
          exact (hasDerivAt_const s (12 / 256 : ℝ)).add
            ((HasDerivAt.comp s (hh_neg_deriv (s - 95)) hsub).const_mul (9 / 64 : ℝ))
        rw [hd.deriv]
        have hn := hh_neg_deriv_neg (s - 95) (by linarith [hs.2, hEps])
        rw [(hh_neg_deriv (s - 95)).deriv] at hn
        linarith

  
  have hFamSmooth : ∀ (f g : ℝ → R3) (α : ℝ → ℝ) (c : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) α →
      ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (1 - c) • f (α θ) + c • g θ) := by
    intro f g α c hf hg hα
    exact ((contDiff_const (c := 1 - c)).smul (hf.comp hα)).add ((contDiff_const (c := c)).smul hg)
  have hCoordDiff : ∀ (j : Fin 3) (f : ℝ → R3) (β : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) β →
      Differentiable ℝ (fun u : ℝ => (f (β u)) j) := by
    intro j f β hf hβ
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => inscribedProjR3 j (f (β u))) :=
      (inscribedProjR3 j).contDiff.comp (hf.comp hβ)
    exact hcd.differentiable (by simp)
  have hAlpha_smooth : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlpha := by
    unfold f6IsoAlpha
    exact hAlphaDiff.comp ((contDiff_const.mul contDiff_id).div_const (2 * Real.pi))
  have hAlpha_θOfS : ∀ u : ℝ, f6IsoAlpha (2 * Real.pi * u / 131) = f6IsoAlphaSp u := by
    intro u
    unfold f6IsoAlpha
    congr 1
    field_simp [h2pi_ne]
  have hzB_diff : Differentiable ℝ (fun u : ℝ => (B_sum.curve (f6IsoAlphaSp u)) 2) :=
    hCoordDiff 2 B_sum.curve f6IsoAlphaSp B_sum.smooth hAlphaDiff
  have hzK_diff : Differentiable ℝ (fun u : ℝ => (K_poly.curve (2 * Real.pi * u / 131)) 2) :=
    hCoordDiff 2 K_poly.curve (fun u => 2 * Real.pi * u / 131) K_poly.smooth
      ((contDiff_const.mul contDiff_id).div_const 131)

  intro t _ht
  set lam : ℝ := symmStep t
  have hlam : 0 ≤ lam ∧ lam ≤ 1 := hSymm_bd t
  let G : ℝ → R3 := fun u => f6IsoFamily B_sum K_poly t (2 * Real.pi * u / 131)
  have hG_coord : ∀ (j : Fin 3) (u : ℝ),
      (G u) j = (1 - lam) * (B_sum.curve (f6IsoAlphaSp u)) j +
        lam * (K_poly.curve (2 * Real.pi * u / 131)) j := by
    intro j u
    dsimp [G, lam]
    unfold f6IsoFamily
    rw [hAlpha_θOfS u, hAddJ, hSmulJ, hSmulJ]
  have hFam_t_diff : Differentiable ℝ (f6IsoFamily B_sum K_poly t) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (f6IsoFamily B_sum K_poly t) :=
      hFamSmooth B_sum.curve K_poly.curve f6IsoAlpha (symmStep t)
        B_sum.smooth K_poly.smooth hAlpha_smooth
    exact hcd.differentiable (by simp)
  have hzG_diff : Differentiable ℝ (fun u : ℝ => (G u) 2) := by
    have hfn : (fun u : ℝ => (G u) 2) = fun u : ℝ =>
        (1 - lam) * (B_sum.curve (f6IsoAlphaSp u)) 2 +
        lam * (K_poly.curve (2 * Real.pi * u / 131)) 2 :=
      funext (hG_coord 2)
    rw [hfn]
    exact (hzB_diff.const_mul (1 - lam)).add (hzK_diff.const_mul lam)

  let Z_br1 : Set ℝ := Set.Ioo (94 - f6IsoEps) (95 + f6IsoEps)
  let Z_br2 : Set ℝ := Set.Ioo (112 - f6IsoEps) (113 + f6IsoEps)

  have hG_z_symm : ∀ τ ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps),
      (G (94 + τ)) 2 = (G (113 - τ)) 2 := by
    intro τ hτ
    rw [hG_coord 2, hG_coord 2, (hB_pair τ hτ).2.1, (hK_pair τ hτ).1]
  have hG_y_lt : ∀ τ ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps),
      (G (94 + τ)) 1 < (G (113 - τ)) 1 := by
    intro τ hτ
    rw [hG_coord 1, hG_coord 1]
    exact hConvLt lam _ _ _ _ hlam.1 hlam.2 (hB_pair τ hτ).2.2.2.2.1 (hK_pair τ hτ).2.2.2.1
  have hzG_deriv_br1 : ∀ s ∈ Z_br1, deriv (fun u : ℝ => (G u) 2) s < 0 := by
    intro s hs
    have hfn : (fun u : ℝ => (G u) 2) = fun u : ℝ =>
        (1 - lam) * (B_sum.curve (f6IsoAlphaSp u)) 2 +
        lam * (K_poly.curve (2 * Real.pi * u / 131)) 2 :=
      funext (hG_coord 2)
    rw [hfn]
    have hd : HasDerivAt
        (fun u : ℝ =>
          (1 - lam) * (B_sum.curve (f6IsoAlphaSp u)) 2 +
          lam * (K_poly.curve (2 * Real.pi * u / 131)) 2)
        ((1 - lam) * deriv (fun u => (B_sum.curve (f6IsoAlphaSp u)) 2) s +
         lam * deriv (fun u => (K_poly.curve (2 * Real.pi * u / 131)) 2) s) s :=
      ((hzB_diff s).hasDerivAt.const_mul (1 - lam)).add
        ((hzK_diff s).hasDerivAt.const_mul lam)
    rw [hd.deriv]
    exact hConvNeg lam _ _ hlam.1 hlam.2 (hB_zderiv s hs) (hK_zderiv s hs)
  have hzG_deriv_br2 : ∀ s ∈ Z_br2, 0 < deriv (fun u : ℝ => (G u) 2) s := by
    intro s hs
    have hev : (fun u : ℝ => (G u) 2) =ᶠ[nhds s] (fun u : ℝ => (G (207 - u)) 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      have hτ : 113 - u ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps) :=
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hsym := hG_z_symm (113 - u) hτ
      have hu1 : 94 + (113 - u) = 207 - u := by ring
      have hu2 : 113 - (113 - u) = u := by ring
      rw [hu1, hu2] at hsym
      exact hsym.symm
    rw [hev.deriv_eq]
    have hmir_mem : 207 - s ∈ Z_br1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsub : HasDerivAt (fun u : ℝ => 207 - u) (-1) s := by
      convert (hasDerivAt_const s (207 : ℝ)).sub (hasDerivAt_id s) using 1
      · rfl
      · ring
    have hcomp : HasDerivAt (fun u : ℝ => (G (207 - u)) 2)
        (deriv (fun w : ℝ => (G w) 2) (207 - s) * (-1)) s :=
      HasDerivAt.comp s (hzG_diff (207 - s)).hasDerivAt hsub
    rw [hcomp.deriv]
    linarith [hzG_deriv_br1 (207 - s) hmir_mem]

  have hAnti1 : StrictAntiOn (fun u : ℝ => (G u) 2) Z_br1 := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hzG_diff.continuous.continuousOn
    intro s hs
    rw [interior_Ioo] at hs
    exact hzG_deriv_br1 s hs
  have hMono2 : StrictMonoOn (fun u : ℝ => (G u) 2) Z_br2 := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hzG_diff.continuous.continuousOn
    intro s hs
    rw [interior_Ioo] at hs
    exact hzG_deriv_br2 s hs

  refine ⟨?_, ?_, ?_⟩
  · 
    intro s hs hzero
    have hθ : HasDerivAt (fun u : ℝ => 2 * Real.pi * u / 131) (2 * Real.pi / 131) s := by
      have hfn : (fun u : ℝ => 2 * Real.pi * u / 131) = fun u : ℝ => (2 * Real.pi / 131) * u := by
        funext u; ring
      rw [hfn]
      convert (hasDerivAt_id s).const_mul (2 * Real.pi / 131) using 1
      · rfl
      · ring
    have hF0 : HasDerivAt (f6IsoFamily B_sum K_poly t) 0 (2 * Real.pi * s / 131) := by
      have hd := (hFam_t_diff (2 * Real.pi * s / 131)).hasDerivAt
      rwa [hzero] at hd
    have hc := HasDerivAt.scomp s hF0 hθ
    rw [smul_zero] at hc
    have hp := (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt s hc
    rw [map_zero] at hp
    have hdz0 : deriv (fun u : ℝ => (G u) 2) s = 0 := hp.deriv
    rcases hs with hs1 | hs2
    · linarith [hzG_deriv_br1 s hs1]
    · linarith [hzG_deriv_br2 s hs2]
  · 
    intro sa hsa sb hsb heq
    have hy : (G sa) 1 = (G sb) 1 := congr_arg (fun v : R3 => v 1) heq
    have hz : (G sa) 2 = (G sb) 2 := congr_arg (fun v : R3 => v 2) heq
    rcases hsa with ha1 | ha2 <;> rcases hsb with hb1 | hb2
    · exact hAnti1.injOn ha1 hb1 hz
    · exfalso
      set τb : ℝ := 113 - sb
      have hτb : τb ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps) :=
        ⟨by dsimp [τb]; linarith [hb2.2], by dsimp [τb]; linarith [hb2.1]⟩
      have h94_mem : 94 + τb ∈ Z_br1 :=
        ⟨by linarith [hτb.1], by linarith [hτb.2]⟩
      have hsb_eq : 113 - τb = sb := by dsimp [τb]; ring
      have hz_mir : (G sa) 2 = (G (94 + τb)) 2 := by
        rw [hz, hG_z_symm τb hτb, hsb_eq]
      have hsa_eq : sa = 94 + τb := hAnti1.injOn ha1 h94_mem hz_mir
      have hylt := hG_y_lt τb hτb
      rw [← hsa_eq, hsb_eq] at hylt
      linarith
    · exfalso
      set τa : ℝ := 113 - sa
      have hτa : τa ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps) :=
        ⟨by dsimp [τa]; linarith [ha2.2], by dsimp [τa]; linarith [ha2.1]⟩
      have h94_mem : 94 + τa ∈ Z_br1 :=
        ⟨by linarith [hτa.1], by linarith [hτa.2]⟩
      have hsa_eq : 113 - τa = sa := by dsimp [τa]; ring
      have hz_mir : (G sb) 2 = (G (94 + τa)) 2 := by
        rw [← hz, hG_z_symm τa hτa, hsa_eq]
      have hsb_eq : sb = 94 + τa := hAnti1.injOn hb1 h94_mem hz_mir
      have hylt := hG_y_lt τa hτa
      rw [← hsb_eq, hsa_eq] at hylt
      linarith
    · exact hMono2.injOn ha2 hb2 hz
  · 
    intro s hs
    dsimp only []
    change 12 / 256 < (G s) 2 ∧ (G s) 2 < 84 / 256 ∧
      1 / 2 < ((G s) 0) ^ 2 + ((G s) 1) ^ 2 ∧ ((G s) 0) ^ 2 + ((G s) 1) ^ 2 < 5 / 8 ∧
      -2 / 256 < (G s) 1
    rw [hG_coord 0, hG_coord 1, hG_coord 2]
    rcases hs with hs1 | hs2
    · set τ : ℝ := s - 94
      have hτ : τ ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps) :=
        ⟨by dsimp [τ]; linarith [hs1.1], by dsimp [τ]; linarith [hs1.2]⟩
      have hs_eq : 94 + τ = s := by dsimp [τ]; ring
      have hb := hB_pair τ hτ
      have hk := hK_pair τ hτ
      dsimp only [] at hb hk
      rw [hs_eq] at hb hk
      obtain ⟨_, _, hbz1, hbz2, _, ⟨hbx1, hbx2, hby1, hby2⟩, _⟩ := hb
      obtain ⟨_, hkz1, hkz2, _, ⟨hkx, hky1, hky2⟩, _⟩ := hk
      rw [hkx]
      exact hBoxPt lam _ _ _ _ _ hlam.1 hlam.2 hbz1 hbz2 hbx1 hbx2 hby1 hby2 hkz1 hkz2 hky1 hky2
    · set τ : ℝ := 113 - s
      have hτ : τ ∈ Set.Ioo (-f6IsoEps) (1 + f6IsoEps) :=
        ⟨by dsimp [τ]; linarith [hs2.2], by dsimp [τ]; linarith [hs2.1]⟩
      have hs_eq : 113 - τ = s := by dsimp [τ]; ring
      have hb := hB_pair τ hτ
      have hk := hK_pair τ hτ
      dsimp only [] at hb hk
      rw [hs_eq] at hb hk
      obtain ⟨_, hbz_eq, hbz1, hbz2, _, _, ⟨hbx1, hbx2, hby1, hby2⟩⟩ := hb
      obtain ⟨hkz_eq, hkz1, hkz2, _, _, ⟨hkx, hky1, hky2⟩⟩ := hk
      rw [← hbz_eq, ← hkz_eq, hkx]
      exact hBoxPt lam _ _ _ _ _ hlam.1 hlam.2 hbz1 hbz2 hbx1 hbx2 hby1 hby2 hkz1 hkz2 hky1 hky2


theorem frame6_iso_upper_collar_and_bridges (hRoundSub : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k)
    (hSig1Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma1 s = Real.pi + f6IsoM1 * (s - Real.pi / 4))
    (hSig1Mono : frame6Sigma1 0 = frame6Delta1 ∧
      frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1 ∧
      ∀ u ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 u)
    (hAlphaDiff : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp)
    (hAlphaDerivPos : ∀ s : ℝ, 0 < deriv f6IsoAlphaSp s)
    (hAlphaPer : ∀ s : ℝ, f6IsoAlphaSp (s + 131) = f6IsoAlphaSp s + 2 * Real.pi)
    (hAlphaSymm : ∀ s : ℝ, f6IsoAlphaSp (207 - s) = 5 * Real.pi / 2 - f6IsoAlphaSp s)
    (hAlphaShared : ∀ s ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps),
      f6IsoAlphaSp s = Real.pi / 4 + f6IsoM0 * (s - 38))
    (hAlphaBr1 : ∀ s ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps),
      f6IsoAlphaSp s = 5 * Real.pi / 8 + f6IsoMBr * (s - (94 - f6IsoEps)))
    (B_init G₆ B_sum K_poly : Knot)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hBSum : B_sum.curve = frame6BSumCurve B_init)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ s ∈ Set.Ico (93 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioc (112 - f6IsoEps) (114 + f6IsoEps),
        deriv (f6IsoFamily B_sum K_poly t) (2 * Real.pi * s / 131) ≠ 0) ∧
      Set.InjOn (fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131))
        (Set.Ioo (93 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (114 + f6IsoEps)) ∧
      (∀ s ∈ Set.Ioo (93 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (114 + f6IsoEps),
        let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
        p ∈ f6IsoActiveEnv ∧ 12 / 256 < p 2 ∧ p ∉ rbgTorus3 ∪ Set.range G₆.curve) :=
by
  have hG6_y : ∀ q ∈ Set.range G₆.curve, q 1 ≤ -1 / 32 := by
    let H : Set R3 := (inscribedProjR3 1).toLinearMap ⁻¹' Set.Iic (-1 / 32 : ℝ)
    have hH_conv : Convex ℝ H :=
      (convex_Iic (-1 / 32 : ℝ)).linear_preimage (inscribedProjR3 1).toLinearMap
    have hLenG : frame6GreenVerts.length = 4 := by
      unfold frame6GreenVerts frame6GreenQ64
      rfl
    have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hLin1 : ∀ (a b : ℝ) (v w : R3), (a • v + b • w) 1 = a * (v 1) + b * (w 1) := by
      intro a b v w
      change inscribedProjR3 1 (a • v + b • w) = a * inscribedProjR3 1 v + b * inscribedProjR3 1 w
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hVertG : ∀ (i : ℕ) (hi : i < frame6GreenVerts.length),
        (frame6GreenVerts[i]'hi) 1 ≤ -1 / 32 := by
      intro i hi
      have hi4 : i < 4 := by omega
      interval_cases i
      · have h0 : frame6GreenVerts[0]'hi = q64ToR3 (37, -4, 32) := by
          unfold frame6GreenVerts frame6GreenQ64; rfl
        rw [h0]; unfold q64ToR3; rw [hmk1]; norm_num
      · have h1 : frame6GreenVerts[1]'hi = q64ToR3 (81, -2, 32) := by
          unfold frame6GreenVerts frame6GreenQ64; rfl
        rw [h1]; unfold q64ToR3; rw [hmk1]; norm_num
      · have h2 : frame6GreenVerts[2]'hi = q64ToR3 (81, -2, -16) := by
          unfold frame6GreenVerts frame6GreenQ64; rfl
        rw [h2]; unfold q64ToR3; rw [hmk1]; norm_num
      · have h3 : frame6GreenVerts[3]'hi = q64ToR3 (41, -3, -16) := by
          unfold frame6GreenVerts frame6GreenQ64; rfl
        rw [h3]; unfold q64ToR3; rw [hmk1]; norm_num
    have hPlG : ∀ u : ℝ, plCurve frame6GreenVerts u ∈ H := by
      intro u
      change (plCurve frame6GreenVerts u) 1 ≤ -1 / 32
      have hne : frame6GreenVerts.length ≠ 0 := by omega
      unfold plCurve
      rw [dif_neg hne]
      set n : ℕ := frame6GreenVerts.length
      set s : ℝ := u - (n : ℝ) * (Int.floor (u / (n : ℝ)) : ℝ)
      set k : ℕ := (Int.floor s).toNat
      set α : ℝ := s - (k : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        rw [hLenG]; norm_num
      have hs_nonneg : 0 ≤ s := by
        have hfl := (le_div_iff₀ hn_pos).mp (Int.floor_le (u / (n : ℝ)))
        dsimp [s]
        linarith
      have hfl_nonneg : (0 : ℤ) ≤ Int.floor s := by
        by_contra hlt
        push_neg at hlt
        have h1 : ((Int.floor s + 1 : ℤ) : ℝ) ≤ (0 : ℝ) := by exact_mod_cast (by omega : Int.floor s + 1 ≤ 0)
        have h2 := Int.lt_floor_add_one s
        push_cast at h1
        linarith
      have hk_cast : (k : ℝ) = (Int.floor s : ℝ) := by
        dsimp [k]
        exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
      have hα_lo : 0 ≤ α := by
        dsimp [α]; rw [hk_cast]; linarith [Int.floor_le s]
      have hα_hi : α ≤ 1 := by
        dsimp [α]; rw [hk_cast]; linarith [Int.lt_floor_add_one s]
      rw [hLin1]
      have hv1 := hVertG (k % n) (Nat.mod_lt _ (Nat.pos_of_ne_zero hne))
      have hv2 := hVertG ((k + 1) % n) (Nat.mod_lt _ (Nat.pos_of_ne_zero hne))
      nlinarith
    have hSubG := hRoundSub frame6GreenVerts (1 / 1024 : ℝ) (by omega) (by norm_num) (by norm_num)
    intro q hq
    rw [hG6] at hq
    rcases hSubG hq with ⟨u, _, rfl⟩ | h_tri
    · exact hPlG u
    · rcases Set.mem_iUnion.mp h_tri with ⟨k, hk⟩
      have hTriSub : cornerTri frame6GreenVerts (1 / 1024 : ℝ) k ⊆ H := by
        unfold cornerTri
        apply convexHull_min _ hH_conv
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact hPlG _
        · exact hVertG k.val k.isLt
        · exact hPlG _
      exact hTriSub hk
  have hEps : f6IsoEps = 1 / 4096 := rfl
  intro t ht
  obtain ⟨hC_imm, hC93_inj, hC114_inj, hC93_bd, hC114_bd⟩ :=
    frame6_iso_corners_93_114_spec hSig1Aff hAlphaDiff hAlphaPer hAlphaShared
      B_init B_sum K_poly hB6 hBSum hKPoly t ht
  obtain ⟨hCol_imm, hCol1_inj, hCol2_inj, hCol1_bd, hCol2_bd⟩ :=
    frame6_iso_horizontal_collars_spec hSig1Aff hSig1Mono hAlphaDiff hAlphaDerivPos
      hAlphaSymm hAlphaShared hAlphaBr1 B_init B_sum K_poly hB6 hBSum hKPoly t ht
  obtain ⟨hBr_imm, hBr_inj, hBr_bd⟩ :=
    frame6_iso_vertical_bridges_spec hAlphaDiff hAlphaSymm hAlphaBr1
      B_init B_sum K_poly hBSum hKPoly t ht
  let G : ℝ → R3 := fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
  let Z_c93 : Set ℝ := Set.Ioo (93 - f6IsoEps) (93 + f6IsoEps)
  let Z_col1 : Set ℝ := Set.Icc (93 + f6IsoEps) (94 - f6IsoEps)
  let Z_br : Set ℝ :=
    Set.Ioo (94 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (113 + f6IsoEps)
  let Z_col2 : Set ℝ := Set.Icc (113 + f6IsoEps) (114 - f6IsoEps)
  let Z_c114 : Set ℝ := Set.Ioo (114 - f6IsoEps) (114 + f6IsoEps)
  have hPart : ∀ s ∈ Set.Ioo (93 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (114 + f6IsoEps),
      s ∈ Z_c93 ∨ s ∈ Z_col1 ∨ s ∈ Z_br ∨ s ∈ Z_col2 ∨ s ∈ Z_c114 := by
    intro s hs
    rcases hs with hs | hs
    · rcases lt_or_ge s (93 + f6IsoEps) with h1 | h1
      · exact Or.inl ⟨hs.1, h1⟩
      · rcases le_or_gt s (94 - f6IsoEps) with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h2, hs.2⟩)))
    · rcases lt_or_ge s (113 + f6IsoEps) with h1 | h1
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hs.1, h1⟩)))
      · rcases le_or_gt s (114 - f6IsoEps) with h2 | h2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, hs.2⟩)))
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases hs with hs | hs
    · rcases lt_or_ge s (93 + f6IsoEps) with h1 | h1
      · exact hC_imm s (Or.inl ⟨hs.1, h1⟩)
      · rcases le_or_gt s (94 - f6IsoEps) with h2 | h2
        · exact hCol_imm s (Or.inl ⟨h1, h2⟩)
        · exact hBr_imm s (Or.inl ⟨h2, hs.2⟩)
    · rcases lt_or_ge s (113 + f6IsoEps) with h1 | h1
      · exact hBr_imm s (Or.inr ⟨hs.1, h1⟩)
      · rcases le_or_gt s (114 - f6IsoEps) with h2 | h2
        · exact hCol_imm s (Or.inr ⟨h1, h2⟩)
        · exact hC_imm s (Or.inr ⟨h2, hs.2⟩)
  · intro s₁ hs₁ s₂ hs₂ heq
    have hx : (G s₁) 0 = (G s₂) 0 := congr_arg (fun v : R3 => v 0) heq
    have hy : (G s₁) 1 = (G s₂) 1 := congr_arg (fun v : R3 => v 1) heq
    have hz : (G s₁) 2 = (G s₂) 2 := congr_arg (fun v : R3 => v 2) heq
    rcases hPart s₁ hs₁ with z1 | z1 | z1 | z1 | z1 <;>
      rcases hPart s₂ hs₂ with z2 | z2 | z2 | z2 | z2
    · exact hC93_inj z1 z2 heq
    · exfalso; linarith [(hC93_bd s₁ z1).1, (hCol1_bd s₂ z2).2.2.2, hz]
    · exfalso; linarith [(hC93_bd s₁ z1).1, (hBr_bd s₂ z2).2.1, hz]
    · exfalso; linarith [(hC93_bd s₁ z1).1, (hCol2_bd s₂ z2).2.2.2, hz]
    · exfalso; linarith [(hC93_bd s₁ z1).1, (hC114_bd s₂ z2).1, hz]
    · exfalso; linarith [(hCol1_bd s₁ z1).2.2.2, (hC93_bd s₂ z2).1, hz]
    · exact hCol1_inj z1 z2 heq
    · exfalso; linarith [(hCol1_bd s₁ z1).2.2.2, (hBr_bd s₂ z2).2.1, hz]
    · exfalso; linarith [(hCol1_bd s₁ z1).2.2.1, (hCol2_bd s₂ z2).2.1, hy]
    · exfalso; linarith [(hCol1_bd s₁ z1).1, (hC114_bd s₂ z2).2.2.1, hx]
    · exfalso; linarith [(hBr_bd s₁ z1).2.1, (hC93_bd s₂ z2).1, hz]
    · exfalso; linarith [(hBr_bd s₁ z1).2.1, (hCol1_bd s₂ z2).2.2.2, hz]
    · exact hBr_inj z1 z2 heq
    · exfalso; linarith [(hBr_bd s₁ z1).2.1, (hCol2_bd s₂ z2).2.2.2, hz]
    · exfalso; linarith [(hBr_bd s₁ z1).2.1, (hC114_bd s₂ z2).1, hz]
    · exfalso; linarith [(hCol2_bd s₁ z1).2.2.2, (hC93_bd s₂ z2).1, hz]
    · exfalso; linarith [(hCol2_bd s₁ z1).2.1, (hCol1_bd s₂ z2).2.2.1, hy]
    · exfalso; linarith [(hCol2_bd s₁ z1).2.2.2, (hBr_bd s₂ z2).2.1, hz]
    · exact hCol2_inj z1 z2 heq
    · exfalso; linarith [(hCol2_bd s₁ z1).1, (hC114_bd s₂ z2).2.2.1, hx]
    · exfalso; linarith [(hC114_bd s₁ z1).1, (hC93_bd s₂ z2).1, hz]
    · exfalso; linarith [(hC114_bd s₁ z1).2.2.1, (hCol1_bd s₂ z2).1, hx]
    · exfalso; linarith [(hC114_bd s₁ z1).1, (hBr_bd s₂ z2).2.1, hz]
    · exfalso; linarith [(hC114_bd s₁ z1).2.2.1, (hCol2_bd s₂ z2).1, hx]
    · exact hC114_inj z1 z2 heq
  · intro s hs
    dsimp only
    rcases hPart s hs with z | z | z | z | z
    · rcases hC93_bd s z with ⟨hz1, hz2, hx1, hx2, hy1, hy2⟩
      refine ⟨Or.inr (Or.inr ⟨hz1, hz2, hx1, hx2, hy1, hy2⟩), by linarith, ?_⟩
      rintro (hTor | hG)
      · have habs : (G s) 2 ≤ |(G s) 2| := le_abs_self _
        have hle : |(G s) 2| ≤ 1 / 16 := hTor.2.2
        linarith
      · have hgy := hG6_y _ hG
        linarith
    · rcases hCol1_bd s z with ⟨hx0, hy1, hy2, hz0⟩
      refine ⟨Or.inr (Or.inl ⟨hz0, by linarith [hEps], by linarith, by linarith, by linarith [hEps]⟩),
        by linarith, ?_⟩
      rintro (hTor | hG)
      · have habs : (G s) 2 ≤ |(G s) 2| := le_abs_self _
        have hle : |(G s) 2| ≤ 1 / 16 := hTor.2.2
        linarith
      · have hgy := hG6_y _ hG
        linarith
    · rcases hBr_bd s z with ⟨hz1, hz2, hr1, hr2, hy1⟩
      refine ⟨Or.inl ⟨le_of_lt hz1, hz2, hr1, hr2⟩, hz1, ?_⟩
      rintro (hTor | hG)
      · have hge : (7 / 8 : ℝ) ^ 2 ≤ ((G s) 0) ^ 2 + ((G s) 1) ^ 2 := hTor.1
        linarith
      · have hgy := hG6_y _ hG
        linarith
    · rcases hCol2_bd s z with ⟨hx0, hy1, hy2, hz0⟩
      refine ⟨Or.inr (Or.inl ⟨hz0, by linarith [hEps], by linarith, by linarith, by linarith [hEps]⟩),
        by linarith, ?_⟩
      rintro (hTor | hG)
      · have habs : (G s) 2 ≤ |(G s) 2| := le_abs_self _
        have hle : |(G s) 2| ≤ 1 / 16 := hTor.2.2
        linarith
      · have hgy := hG6_y _ hG
        linarith
    · rcases hC114_bd s z with ⟨hz0, hx1, hx2, hy1, hy2⟩
      refine ⟨Or.inr (Or.inl ⟨hz0, hx1, le_of_lt hx2, hy1, hy2⟩), by linarith, ?_⟩
      rintro (hTor | hG)
      · have habs : (G s) 2 ≤ |(G s) 2| := le_abs_self _
        have hle : |(G s) 2| ≤ 1 / 16 := hTor.2.2
        linarith
      · have hgy := hG6_y _ hG
        linarith


theorem frame6_bsum_bottom_circular_param (hSig2Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma2 (Real.pi + s) = Real.pi + f6IsoM2 * (s - Real.pi / 4))
    (hSig2Mono : frame6Sigma2 Real.pi = frame6Delta2 ∧
      frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2 ∧
      ∀ u ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 u)
    (hAlphaDiff : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp)
    (hAlphaDerivPos : ∀ s : ℝ, 0 < deriv f6IsoAlphaSp s)
    (hAlphaSymm : ∀ s : ℝ, f6IsoAlphaSp (207 - s) = 5 * Real.pi / 2 - f6IsoAlphaSp s)
    (hAlpha95 : f6IsoAlphaSp (95 + f6IsoEps) = 7 * Real.pi / 8)
    (hAlpha765 : f6IsoAlphaSp (765 / 8) ∈ Set.Ioo (Real.pi + Real.pi / 256) (Real.pi + Real.pi / 8))
    (hAlphaBot : ∀ s ∈ Set.Icc (765 / 8) (891 / 8),
      f6IsoAlphaSp s = 5 * Real.pi / 4 + f6IsoMBot * (s - 207 / 2))
    (B_init B_sum : Knot)
    (hBSum : B_sum.curve = frame6BSumCurve B_init) :
    ∃ φ_B : ℝ → ℝ,
      (∀ s ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps),
        B_sum.curve (f6IsoAlphaSp s) =
          BraidClosure.mkR3 ((3 / 4) * Real.cos (φ_B s)) ((3 / 4) * Real.sin (φ_B s)) (12 / 256)) ∧
      (∀ s ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps),
        DifferentiableAt ℝ φ_B s ∧ deriv φ_B s < 0) ∧
      φ_B (95 + f6IsoEps) ∈ Set.Ioo (-Real.pi) 0 ∧
      φ_B (112 - f6IsoEps) ∈ Set.Ioo (-2 * Real.pi) (-Real.pi) ∧
      (∀ s ∈ Set.Icc (765 / 8) (891 / 8),
        φ_B s = -Real.pi - (f6IsoM2 * f6IsoMBot) * (s - 207 / 2)) :=
by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi4_pos : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpi8_pos : (0 : ℝ) < Real.pi / 8 := by positivity
  have hpi512_pos : (0 : ℝ) < Real.pi / 512 := by positivity
  have hDelta2_pos : (0 : ℝ) < frame6Delta2 := by unfold frame6Delta2; norm_num
  have hmkR3_congr : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ},
      x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have hSymmStep_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hSymmStep_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hSymmStep_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    have h0' := Real.smoothTransition.nonneg (1 - x)
    have h1' := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymmStep_lt_one : ∀ x : ℝ, x < 1 → symmStep x < 1 := by
    intro x hx
    unfold symmStep
    have hlt := Real.smoothTransition.lt_one_of_lt_one hx
    have h0' := Real.smoothTransition.nonneg (1 - x)
    linarith
  have hSymmStep_cont : Continuous symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.continuous.add continuous_const).sub
      (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))).div_const 2
  let f6BSumBotPsi : ℝ → ℝ := fun u =>
    if u ≤ Real.pi then
      frame6Delta2 * (-1 + frame6UTurnG (u - Real.pi / 2))
    else if u ≤ 3 * Real.pi / 2 then
      -frame6Sigma2 u
    else
      -2 * Real.pi + frame6Delta2 * (1 - frame6UTurnG (u - 3 * Real.pi / 2))
  have hCurveEq : ∀ u ∈ Set.Icc (7 * Real.pi / 8) (13 * Real.pi / 8),
      frame6BSumCurve B_init u =
        BraidClosure.mkR3 ((3 / 4) * Real.cos (f6BSumBotPsi u))
          ((3 / 4) * Real.sin (f6BSumBotPsi u)) (12 / 256) := by
    intro u hu
    have hfl : Int.floor (u / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg (by linarith [hu.1]) h2pi_pos.le,
        (div_lt_one h2pi_pos).mpr (by linarith [hu.2])⟩
    have hu_red : u - 2 * Real.pi * (Int.floor (u / (2 * Real.pi)) : ℝ) = u := by
      rw [hfl]; simp
    have hnot_pi2 : ¬ (u ≤ Real.pi / 2) := not_le.mpr (by linarith [hu.1])
    have hchi34 : symmStep ((3 / 4 : ℝ) + 1 / 2) = 1 := hSymmStep_one _ (by norm_num)
    unfold frame6BSumCurve
    dsimp only []
    rw [hu_red, if_neg hnot_pi2]
    by_cases h1 : u ≤ Real.pi
    · rw [if_pos h1]
      have hpsi : f6BSumBotPsi u = frame6Delta2 * (-1 + frame6UTurnG (u - Real.pi / 2)) := by
        dsimp [f6BSumBotPsi]; rw [if_pos h1]
      have hstepY : symmStep ((u - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4)) = 1 :=
        hSymmStep_one _ ((le_div_iff₀ hpi4_pos).mpr (by linarith [hu.1]))
      have hg1_2 : (frame6Gamma1 u).2 = 3 / 4 := by
        unfold frame6Gamma1 frame6UTurnY
        dsimp only []
        rw [hstepY]
        norm_num
      have hg1_1 : frame6Delta2 * (frame6Gamma1 u).1 = f6BSumBotPsi u := by
        rw [hpsi]; unfold frame6Gamma1; rfl
      unfold frame6BetaBox
      dsimp only []
      rw [hg1_2, hchi34, hg1_1]
      exact hmkR3_congr (by ring) (by ring) (by norm_num)
    · rw [if_neg h1]
      by_cases h2 : u ≤ 3 * Real.pi / 2
      · rw [if_pos h2]
        have hpsi : f6BSumBotPsi u = -frame6Sigma2 u := by
          dsimp [f6BSumBotPsi]; rw [if_neg h1, if_pos h2]
        unfold frame6Tau2
        dsimp only []
        rw [hpsi]
        exact hmkR3_congr (by ring) (by ring) (by norm_num)
      · rw [if_neg h2]
        have hpsi : f6BSumBotPsi u =
            -2 * Real.pi + frame6Delta2 * (1 - frame6UTurnG (u - 3 * Real.pi / 2)) := by
          dsimp [f6BSumBotPsi]; rw [if_neg h1, if_neg h2]
        have hstepY : symmStep ((u - 3 * Real.pi / 2 - Real.pi / 8) / (Real.pi / 4)) = 0 :=
          hSymmStep_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hpi4_pos.le)
        have hg2_2 : (frame6Gamma2 u).2 = 3 / 4 := by
          unfold frame6Gamma2 frame6UTurnY
          dsimp only []
          rw [hstepY]
          norm_num
        have hg2_1 : frame6Delta2 * (frame6Gamma2 u).1 = f6BSumBotPsi u + 2 * Real.pi := by
          rw [hpsi]; unfold frame6Gamma2; dsimp only []; ring
        unfold frame6BetaBox
        dsimp only []
        rw [hg2_2, hchi34, hg2_1, Real.cos_add_two_pi, Real.sin_add_two_pi]
        exact hmkR3_congr (by ring) (by ring) (by norm_num)
  let h_g : ℝ → ℝ := fun u =>
    (1 / 2 : ℝ) *
      ((1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) -
       (1 - symmStep ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8))))
  have hg_cont : Continuous h_g := by
    dsimp [h_g]
    exact continuous_const.mul
      ((continuous_const.sub
          (hSymmStep_cont.comp ((continuous_id.sub continuous_const).div_const (Real.pi / 8)))).sub
       (continuous_const.sub
          (hSymmStep_cont.comp
            (((continuous_const.sub continuous_id).sub continuous_const).div_const (Real.pi / 8)))))
  have hg_int : ∀ a b : ℝ, IntervalIntegrable h_g MeasureTheory.volume a b :=
    fun a b => hg_cont.intervalIntegrable a b
  have hbump_cont : Continuous frame6SigmaBump := by
    unfold frame6SigmaBump
    exact (hSymmStep_cont.comp ((continuous_id.sub continuous_const).div_const (Real.pi / 512))).mul
      (hSymmStep_cont.comp
        (((continuous_const.sub continuous_id).sub continuous_const).div_const (Real.pi / 512)))
  have hbump_int : ∀ a b : ℝ, IntervalIntegrable frame6SigmaBump MeasureTheory.volume a b :=
    fun a b => hbump_cont.intervalIntegrable a b
  have hUTurnG_eq : frame6UTurnG = fun s => ∫ u in (0 : ℝ)..s, h_g u := rfl
  have hUTurnG_deriv : ∀ s : ℝ, HasDerivAt frame6UTurnG (h_g s) s := by
    intro s
    rw [hUTurnG_eq]
    exact intervalIntegral.integral_hasDerivAt_right (hg_int 0 s)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hg_cont.continuousAt
  have hg_le_half : ∀ w : ℝ, h_g w ≤ 1 / 2 := by
    intro w
    dsimp [h_g]
    have h1 := hSymmStep_bounds ((w - Real.pi / 16) / (Real.pi / 8))
    have h2 := hSymmStep_bounds ((Real.pi / 2 - w - Real.pi / 16) / (Real.pi / 8))
    linarith
  have hg_symm : ∀ w : ℝ, h_g (Real.pi / 2 - w) = -h_g w := by
    intro w
    dsimp [h_g]
    have ha2 : (Real.pi / 2 - (Real.pi / 2 - w) - Real.pi / 16) / (Real.pi / 8) =
        (w - Real.pi / 16) / (Real.pi / 8) := by ring
    rw [ha2]
    ring
  have hUTurnG_pi2 : frame6UTurnG (Real.pi / 2) = 0 := by
    have hrefl : (∫ w in (0 : ℝ)..(Real.pi / 2), h_g (Real.pi / 2 - w)) =
        frame6UTurnG (Real.pi / 2) := by
      rw [intervalIntegral.integral_comp_sub_left h_g (Real.pi / 2), sub_self, sub_zero]
      rfl
    have hneg : (∫ w in (0 : ℝ)..(Real.pi / 2), h_g (Real.pi / 2 - w)) =
        -frame6UTurnG (Real.pi / 2) := by
      have hfn : (fun w => h_g (Real.pi / 2 - w)) = fun w => -h_g w := funext hg_symm
      rw [hfn, intervalIntegral.integral_neg]
      rfl
    linarith
  have hg_neg_right : ∀ w ∈ Set.Icc (3 * Real.pi / 8) (Real.pi / 2), h_g w < 0 := by
    intro w hw
    dsimp [h_g]
    have hs1 : symmStep ((w - Real.pi / 16) / (Real.pi / 8)) = 1 :=
      hSymmStep_one _ ((le_div_iff₀ hpi8_pos).mpr (by linarith [hw.1]))
    have hs2 : symmStep ((Real.pi / 2 - w - Real.pi / 16) / (Real.pi / 8)) < 1 :=
      hSymmStep_lt_one _ ((div_lt_one hpi8_pos).mpr (by linarith [hw.1]))
    linarith
  have hg_eq_right : ∀ w ∈ Set.Icc (7 * Real.pi / 16) (Real.pi / 2), h_g w = -(1 / 2) := by
    intro w hw
    dsimp [h_g]
    have hs1 : symmStep ((w - Real.pi / 16) / (Real.pi / 8)) = 1 :=
      hSymmStep_one _ ((le_div_iff₀ hpi8_pos).mpr (by linarith [hw.1]))
    have hs2 : symmStep ((Real.pi / 2 - w - Real.pi / 16) / (Real.pi / 8)) = 0 :=
      hSymmStep_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1]) hpi8_pos.le)
    rw [hs1, hs2]
    norm_num
  have hg_pos_left : ∀ w ∈ Set.Icc (0 : ℝ) (Real.pi / 8), 0 < h_g w := by
    intro w hw
    have hmem : Real.pi / 2 - w ∈ Set.Icc (3 * Real.pi / 8) (Real.pi / 2) :=
      ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hneg := hg_neg_right (Real.pi / 2 - w) hmem
    rw [hg_symm w] at hneg
    linarith
  have hg_eq_left : ∀ w ∈ Set.Icc (0 : ℝ) (Real.pi / 16), h_g w = 1 / 2 := by
    intro w hw
    have hmem : Real.pi / 2 - w ∈ Set.Icc (7 * Real.pi / 16) (Real.pi / 2) :=
      ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have heq := hg_eq_right (Real.pi / 2 - w) hmem
    rw [hg_symm w] at heq
    linarith
  have hint_const : ∀ a b c : ℝ, (∫ _ in a..b, c) = (b - a) * c := by
    intro a b c
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hPsiDiffNeg : ∀ u ∈ Set.Icc (7 * Real.pi / 8) (13 * Real.pi / 8),
      DifferentiableAt ℝ f6BSumBotPsi u ∧ deriv f6BSumBotPsi u < 0 := by
    intro u hu
    rcases lt_trichotomy u Real.pi with hu_lt_pi | rfl | hu_gt_pi
    · have hev : f6BSumBotPsi =ᶠ[nhds u]
          fun w => frame6Delta2 * (-1 + frame6UTurnG (w - Real.pi / 2)) := by
        filter_upwards [isOpen_Iio.mem_nhds hu_lt_pi] with w hw
        dsimp [f6BSumBotPsi]
        exact if_pos (le_of_lt hw)
      have hd_sub : HasDerivAt (fun w : ℝ => w - Real.pi / 2) 1 u :=
        (hasDerivAt_id u).sub_const (Real.pi / 2)
      have hd_inner : HasDerivAt (fun w => frame6UTurnG (w - Real.pi / 2))
          (h_g (u - Real.pi / 2) * 1) u := by
        exact HasDerivAt.comp u (hUTurnG_deriv (u - Real.pi / 2)) hd_sub
      have hd_model : HasDerivAt
          (fun w => frame6Delta2 * (-1 + frame6UTurnG (w - Real.pi / 2)))
          (frame6Delta2 * (h_g (u - Real.pi / 2) * 1)) u :=
        (hd_inner.const_add (-1)).const_mul frame6Delta2
      have hd : HasDerivAt f6BSumBotPsi (frame6Delta2 * (h_g (u - Real.pi / 2) * 1)) u :=
        hd_model.congr_of_eventuallyEq hev
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      have hg_neg : h_g (u - Real.pi / 2) < 0 :=
        hg_neg_right (u - Real.pi / 2) ⟨by linarith [hu.1], by linarith [hu_lt_pi]⟩
      nlinarith
    · have hopen : Set.Ioo (Real.pi - Real.pi / 512) (Real.pi + Real.pi / 512) ∈ nhds Real.pi :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      have hev : f6BSumBotPsi =ᶠ[nhds Real.pi]
          fun w => -frame6Delta2 - (1 / 2) * frame6Delta2 * (w - Real.pi) := by
        filter_upwards [hopen] with w hw
        by_cases hw_le : w ≤ Real.pi
        · dsimp [f6BSumBotPsi]
          rw [if_pos hw_le]
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hg_int 0 (w - Real.pi / 2)) (hg_int (w - Real.pi / 2) (Real.pi / 2))
          have htail : (∫ t in (w - Real.pi / 2)..(Real.pi / 2), h_g t) =
              (1 / 2) * (w - Real.pi) := by
            have hcongr : Set.EqOn h_g (fun _ => -(1 / 2 : ℝ))
                (Set.uIcc (w - Real.pi / 2) (Real.pi / 2)) := by
              rw [Set.uIcc_of_le (by linarith)]
              intro t ht
              exact hg_eq_right t ⟨by linarith [hw.1, ht.1], ht.2⟩
            rw [intervalIntegral.integral_congr hcongr, hint_const]
            ring
          have hG_val : frame6UTurnG (w - Real.pi / 2) = -(1 / 2) * (w - Real.pi) := by
            change (∫ t in (0 : ℝ)..(w - Real.pi / 2), h_g t) = -(1 / 2) * (w - Real.pi)
            have htot : (∫ t in (0 : ℝ)..(Real.pi / 2), h_g t) = 0 := hUTurnG_pi2
            linarith
          rw [hG_val]
          ring
        · have hw_gt : Real.pi < w := not_le.mp hw_le
          have hw_le2 : w ≤ 3 * Real.pi / 2 := by linarith [hw.2]
          dsimp [f6BSumBotPsi]
          rw [if_neg hw_le, if_pos hw_le2]
          have hbump0 : (∫ t in (0 : ℝ)..(w - Real.pi), frame6SigmaBump t) = 0 := by
            have hcongr : Set.EqOn frame6SigmaBump (fun _ => (0 : ℝ))
                (Set.uIcc 0 (w - Real.pi)) := by
              rw [Set.uIcc_of_le (by linarith)]
              intro t ht
              unfold frame6SigmaBump
              have hs0 : symmStep ((t - Real.pi / 512) / (Real.pi / 512)) = 0 :=
                hSymmStep_zero _
                  (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.2, ht.2]) hpi512_pos.le)
              rw [hs0, zero_mul]
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
          unfold frame6Sigma2 frame6SigmaAux
          dsimp only []
          rw [hbump0]
          ring
      have hd_model : HasDerivAt
          (fun w => -frame6Delta2 - (1 / 2) * frame6Delta2 * (w - Real.pi))
          (-(((1 / 2) * frame6Delta2) * 1)) Real.pi :=
        (((hasDerivAt_id Real.pi).sub_const Real.pi).const_mul ((1 / 2) * frame6Delta2)).const_sub
          (-frame6Delta2)
      have hd : HasDerivAt f6BSumBotPsi (-(((1 / 2) * frame6Delta2) * 1)) Real.pi :=
        hd_model.congr_of_eventuallyEq hev
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      linarith
    · rcases lt_trichotomy u (3 * Real.pi / 2) with hu_lt_3pi2 | rfl | hu_gt_3pi2
      · have hev : f6BSumBotPsi =ᶠ[nhds u] fun w => -frame6Sigma2 w := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hu_gt_pi, hu_lt_3pi2⟩] with w hw
          dsimp [f6BSumBotPsi]
          rw [if_neg (not_le.mpr hw.1), if_pos (le_of_lt hw.2)]
        have hd_pos : 0 < deriv frame6Sigma2 u :=
          hSig2Mono.2.2 u ⟨le_of_lt hu_gt_pi, le_of_lt hu_lt_3pi2⟩
        have hdiff_sig2 : DifferentiableAt ℝ frame6Sigma2 u := by
          by_contra hnd
          have hz := deriv_zero_of_not_differentiableAt hnd
          linarith
        have hd : HasDerivAt f6BSumBotPsi (-deriv frame6Sigma2 u) u :=
          hdiff_sig2.hasDerivAt.neg.congr_of_eventuallyEq hev
        refine ⟨hd.differentiableAt, ?_⟩
        rw [hd.deriv]
        linarith
      · have hopen : Set.Ioo (3 * Real.pi / 2 - Real.pi / 512) (3 * Real.pi / 2 + Real.pi / 512) ∈
            nhds (3 * Real.pi / 2) :=
          isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
        have hev : f6BSumBotPsi =ᶠ[nhds (3 * Real.pi / 2)]
            fun w => -2 * Real.pi + frame6Delta2 -
              (1 / 2) * frame6Delta2 * (w - 3 * Real.pi / 2) := by
          filter_upwards [hopen] with w hw
          by_cases hw_le : w ≤ 3 * Real.pi / 2
          · have hw_not_pi : ¬ (w ≤ Real.pi) := not_le.mpr (by linarith [hw.1])
            dsimp [f6BSumBotPsi]
            rw [if_neg hw_not_pi, if_pos hw_le]
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hbump_int 0 (w - Real.pi)) (hbump_int (w - Real.pi) (Real.pi / 2))
            have htail0 : (∫ t in (w - Real.pi)..(Real.pi / 2), frame6SigmaBump t) = 0 := by
              have hcongr : Set.EqOn frame6SigmaBump (fun _ => (0 : ℝ))
                  (Set.uIcc (w - Real.pi) (Real.pi / 2)) := by
                rw [Set.uIcc_of_le (by linarith)]
                intro t ht
                unfold frame6SigmaBump
                have hs0 : symmStep ((Real.pi / 2 - t - Real.pi / 512) / (Real.pi / 512)) = 0 :=
                  hSymmStep_zero _
                    (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1, ht.1]) hpi512_pos.le)
                rw [hs0, mul_zero]
              rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
            have hint_eq : (∫ t in (0 : ℝ)..(w - Real.pi), frame6SigmaBump t) =
                ∫ t in (0 : ℝ)..(Real.pi / 2), frame6SigmaBump t := by linarith
            have hdiff_sig : frame6Sigma2 w - frame6Sigma2 (3 * Real.pi / 2) =
                (1 / 2) * frame6Delta2 * (w - 3 * Real.pi / 2) := by
              unfold frame6Sigma2 frame6SigmaAux
              dsimp only []
              have harg : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
              rw [harg, hint_eq]
              ring
            linarith [hSig2Mono.2.1, hdiff_sig]
          · have hw_gt : 3 * Real.pi / 2 < w := not_le.mp hw_le
            have hw_not_pi : ¬ (w ≤ Real.pi) := not_le.mpr (by linarith)
            dsimp [f6BSumBotPsi]
            rw [if_neg hw_not_pi, if_neg hw_le]
            have hG_val : frame6UTurnG (w - 3 * Real.pi / 2) =
                (1 / 2) * (w - 3 * Real.pi / 2) := by
              change (∫ t in (0 : ℝ)..(w - 3 * Real.pi / 2), h_g t) =
                (1 / 2) * (w - 3 * Real.pi / 2)
              have hcongr : Set.EqOn h_g (fun _ => (1 / 2 : ℝ))
                  (Set.uIcc 0 (w - 3 * Real.pi / 2)) := by
                rw [Set.uIcc_of_le (by linarith)]
                intro t ht
                exact hg_eq_left t ⟨ht.1, by linarith [hw.2, ht.2]⟩
              rw [intervalIntegral.integral_congr hcongr, hint_const]
              ring
            rw [hG_val]
            ring
        have hd_model : HasDerivAt
            (fun w => -2 * Real.pi + frame6Delta2 -
              (1 / 2) * frame6Delta2 * (w - 3 * Real.pi / 2))
            (-(((1 / 2) * frame6Delta2) * 1)) (3 * Real.pi / 2) :=
          (((hasDerivAt_id (3 * Real.pi / 2)).sub_const (3 * Real.pi / 2)).const_mul
            ((1 / 2) * frame6Delta2)).const_sub (-2 * Real.pi + frame6Delta2)
        have hd : HasDerivAt f6BSumBotPsi
            (-(((1 / 2) * frame6Delta2) * 1)) (3 * Real.pi / 2) :=
          hd_model.congr_of_eventuallyEq hev
        refine ⟨hd.differentiableAt, ?_⟩
        rw [hd.deriv]
        linarith
      · have hev : f6BSumBotPsi =ᶠ[nhds u]
            fun w => -2 * Real.pi + frame6Delta2 * (1 - frame6UTurnG (w - 3 * Real.pi / 2)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hu_gt_3pi2] with w (hw : 3 * Real.pi / 2 < w)
          dsimp [f6BSumBotPsi]
          rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr hw)]
        have hd_sub : HasDerivAt (fun w : ℝ => w - 3 * Real.pi / 2) 1 u :=
          (hasDerivAt_id u).sub_const (3 * Real.pi / 2)
        have hd_inner : HasDerivAt (fun w => frame6UTurnG (w - 3 * Real.pi / 2))
            (h_g (u - 3 * Real.pi / 2) * 1) u := by
          exact HasDerivAt.comp u (hUTurnG_deriv (u - 3 * Real.pi / 2)) hd_sub
        have hd_model : HasDerivAt
            (fun w => -2 * Real.pi + frame6Delta2 * (1 - frame6UTurnG (w - 3 * Real.pi / 2)))
            (frame6Delta2 * -(h_g (u - 3 * Real.pi / 2) * 1)) u :=
          ((hd_inner.const_sub 1).const_mul frame6Delta2).const_add (-2 * Real.pi)
        have hd : HasDerivAt f6BSumBotPsi
            (frame6Delta2 * -(h_g (u - 3 * Real.pi / 2) * 1)) u :=
          hd_model.congr_of_eventuallyEq hev
        refine ⟨hd.differentiableAt, ?_⟩
        rw [hd.deriv]
        have hg_pos : 0 < h_g (u - 3 * Real.pi / 2) :=
          hg_pos_left (u - 3 * Real.pi / 2) ⟨by linarith [hu_gt_3pi2], by linarith [hu.2]⟩
        nlinarith
  have hUTurnG_le_half : ∀ s : ℝ, 0 ≤ s → frame6UTurnG s ≤ s / 2 := by
    intro s hs
    calc frame6UTurnG s = ∫ w in (0 : ℝ)..s, h_g w := rfl
      _ ≤ ∫ _ in (0 : ℝ)..s, (1 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on hs (hg_int 0 s) intervalIntegrable_const
            (fun w _ => hg_le_half w)
      _ = (s - 0) * (1 / 2) := hint_const 0 s (1 / 2)
      _ = s / 2 := by ring
  have hpi_lt_4 : Real.pi < 4 := Real.pi_lt_four
  have hPsi7 : f6BSumBotPsi (7 * Real.pi / 8) < 0 := by
    dsimp [f6BSumBotPsi]
    rw [if_pos (by linarith : 7 * Real.pi / 8 ≤ Real.pi)]
    have harg : 7 * Real.pi / 8 - Real.pi / 2 = 3 * Real.pi / 8 := by ring
    rw [harg]
    have hG : frame6UTurnG (3 * Real.pi / 8) ≤ (3 * Real.pi / 8) / 2 :=
      hUTurnG_le_half _ (by positivity)
    nlinarith
  have hPsi13 : -2 * Real.pi < f6BSumBotPsi (13 * Real.pi / 8) := by
    dsimp [f6BSumBotPsi]
    rw [if_neg (not_le.mpr (by linarith : Real.pi < 13 * Real.pi / 8)),
        if_neg (not_le.mpr (by linarith : 3 * Real.pi / 2 < 13 * Real.pi / 8))]
    have harg : 13 * Real.pi / 8 - 3 * Real.pi / 2 = Real.pi / 8 := by ring
    rw [harg]
    have hG : frame6UTurnG (Real.pi / 8) ≤ (Real.pi / 8) / 2 :=
      hUTurnG_le_half _ (by positivity)
    nlinarith
  let a : ℝ := 95 + f6IsoEps
  let b : ℝ := 112 - f6IsoEps
  let I : Set ℝ := Set.Icc a b
  let φ_B : ℝ → ℝ := f6BSumBotPsi ∘ f6IsoAlphaSp
  have hAlphaMono : Monotone f6IsoAlphaSp := (strictMono_of_deriv_pos hAlphaDerivPos).monotone
  have hAlphaDiffAt : ∀ s : ℝ, DifferentiableAt ℝ f6IsoAlphaSp s :=
    hAlphaDiff.differentiable (by simp)
  have hAlpha112 : f6IsoAlphaSp b = 13 * Real.pi / 8 := by
    have hba : b = 207 - a := by dsimp [a, b]; ring
    rw [hba, hAlphaSymm a, hAlpha95]
    ring
  have hAlphaIcc : ∀ s ∈ I, f6IsoAlphaSp s ∈ Set.Icc (7 * Real.pi / 8) (13 * Real.pi / 8) := by
    intro s hs
    refine ⟨?_, ?_⟩
    · calc 7 * Real.pi / 8 = f6IsoAlphaSp a := hAlpha95.symm
        _ ≤ f6IsoAlphaSp s := hAlphaMono hs.1
    · calc f6IsoAlphaSp s ≤ f6IsoAlphaSp b := hAlphaMono hs.2
        _ = 13 * Real.pi / 8 := hAlpha112
  have hC1 : ∀ s ∈ I,
      B_sum.curve (f6IsoAlphaSp s) =
        BraidClosure.mkR3 ((3 / 4) * Real.cos (φ_B s))
          ((3 / 4) * Real.sin (φ_B s)) (12 / 256) := by
    intro s hs
    rw [hBSum]
    exact hCurveEq (f6IsoAlphaSp s) (hAlphaIcc s hs)
  have hC2 : ∀ s ∈ I, DifferentiableAt ℝ φ_B s ∧ deriv φ_B s < 0 := by
    intro s hs
    obtain ⟨hdPsi, hnegPsi⟩ := hPsiDiffNeg (f6IsoAlphaSp s) (hAlphaIcc s hs)
    refine ⟨hdPsi.comp s (hAlphaDiffAt s), ?_⟩
    dsimp [φ_B]
    rw [deriv_comp s hdPsi (hAlphaDiffAt s)]
    exact mul_neg_of_neg_of_pos hnegPsi (hAlphaDerivPos s)
  have hC5 : ∀ s ∈ Set.Icc (765 / 8) (891 / 8),
      φ_B s = -Real.pi - (f6IsoM2 * f6IsoMBot) * (s - 207 / 2) := by
    intro s hs
    have h891 : f6IsoAlphaSp (891 / 8) = 5 * Real.pi / 2 - f6IsoAlphaSp (765 / 8) := by
      have harg : (891 / 8 : ℝ) = 207 - 765 / 8 := by norm_num
      rw [harg, hAlphaSymm (765 / 8)]
    have hlo : Real.pi + Real.pi / 256 < f6IsoAlphaSp s :=
      lt_of_lt_of_le hAlpha765.1 (hAlphaMono hs.1)
    have hhi : f6IsoAlphaSp s < 3 * Real.pi / 2 - Real.pi / 256 := by
      have hle : f6IsoAlphaSp s ≤ f6IsoAlphaSp (891 / 8) := hAlphaMono hs.2
      linarith [h891, hAlpha765.1]
    have hnot_pi : ¬ (f6IsoAlphaSp s ≤ Real.pi) := not_le.mpr (by linarith)
    have hle_3pi2 : f6IsoAlphaSp s ≤ 3 * Real.pi / 2 := by linarith
    let v : ℝ := f6IsoAlphaSp s - Real.pi
    have hv_mem : v ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256) :=
      ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
    have hv_eq : f6IsoAlphaSp s = Real.pi + v := by dsimp [v]; ring
    have hv_bot : v - Real.pi / 4 = f6IsoMBot * (s - 207 / 2) := by
      dsimp [v]
      rw [hAlphaBot s hs]
      ring
    change f6BSumBotPsi (f6IsoAlphaSp s) = -Real.pi - (f6IsoM2 * f6IsoMBot) * (s - 207 / 2)
    dsimp [f6BSumBotPsi]
    rw [if_neg hnot_pi, if_pos hle_3pi2, hv_eq, hSig2Aff v hv_mem, hv_bot]
    ring
  have hPhiDiffOn : DifferentiableOn ℝ φ_B I :=
    fun s hs => (hC2 s hs).1.differentiableWithinAt
  have hAnti : StrictAntiOn φ_B I :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hPhiDiffOn.continuousOn
      (fun s hs => (hC2 s (interior_subset hs)).2)
  have hmid_bot : (207 / 2 : ℝ) ∈ Set.Icc (765 / 8) (891 / 8) := by constructor <;> norm_num
  have hPhiMid : φ_B (207 / 2) = -Real.pi := by
    rw [hC5 (207 / 2) hmid_bot]
    ring
  have ha_lt_mid : a < 207 / 2 := by dsimp [a]; unfold f6IsoEps; norm_num
  have hmid_lt_b : 207 / 2 < b := by dsimp [b]; unfold f6IsoEps; norm_num
  have ha_mem : a ∈ I := ⟨le_rfl, le_of_lt (lt_trans ha_lt_mid hmid_lt_b)⟩
  have hmid_mem : (207 / 2 : ℝ) ∈ I := ⟨le_of_lt ha_lt_mid, le_of_lt hmid_lt_b⟩
  have hb_mem : b ∈ I := ⟨le_of_lt (lt_trans ha_lt_mid hmid_lt_b), le_rfl⟩
  have hC3 : φ_B a ∈ Set.Ioo (-Real.pi) 0 := by
    refine ⟨?_, ?_⟩
    · calc -Real.pi = φ_B (207 / 2) := hPhiMid.symm
        _ < φ_B a := hAnti ha_mem hmid_mem ha_lt_mid
    · change f6BSumBotPsi (f6IsoAlphaSp a) < 0
      rw [hAlpha95]
      exact hPsi7
  have hC4 : φ_B b ∈ Set.Ioo (-2 * Real.pi) (-Real.pi) := by
    refine ⟨?_, ?_⟩
    · change -2 * Real.pi < f6BSumBotPsi (f6IsoAlphaSp b)
      rw [hAlpha112]
      exact hPsi13
    · calc φ_B b < φ_B (207 / 2) := hAnti hmid_mem hb_mem hmid_lt_b
        _ = -Real.pi := hPhiMid
  exact ⟨φ_B, hC1, hC2, hC3, hC4, hC5⟩


theorem frame6_bottom_kpoly_clockwise_and_dot_bounds (φ_B : ℝ → ℝ)
    (hPhiAnti : StrictAntiOn φ_B (Set.Icc (95 + f6IsoEps) (112 - f6IsoEps)))
    (hPhiLeft : φ_B (95 + f6IsoEps) < 0)
    (hPhiRight : -2 * Real.pi < φ_B (112 - f6IsoEps))
    (hPhiBot : ∀ s ∈ Set.Icc (765 / 8) (891 / 8),
      φ_B s = -Real.pi - (f6IsoM2 * f6IsoMBot) * (s - 207 / 2))
    (K_poly : Knot)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    let xK : ℝ → ℝ := fun s => K_poly.curve (2 * Real.pi * s / 131) 0
    let yK : ℝ → ℝ := fun s => K_poly.curve (2 * Real.pi * s / 131) 1
    let zK : ℝ → ℝ := fun s => K_poly.curve (2 * Real.pi * s / 131) 2
    yK (95 + f6IsoEps) < 0 ∧
    0 < yK (112 - f6IsoEps) ∧
    ∀ s ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps),
      let xB := (3 / 4 : ℝ) * Real.cos (φ_B s)
      let yB := (3 / 4 : ℝ) * Real.sin (φ_B s)
      zK s = 12 / 256 ∧
      1 / 2 < xK s ^ 2 + yK s ^ 2 ∧
      xK s ^ 2 + yK s ^ 2 < 5 / 8 ∧
      1 / 2 < xB * xK s + yB * yK s ∧
      xB * deriv yK s - yB * deriv xK s < 0 ∧
      xK s * deriv yK s - yK s * deriv xK s < 0 :=
by
  
  
  
  let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hg_eq : ∀ σ : ℝ,
      g σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
    intro σ
    dsimp [g]
    unfold symmStep
    have h1 : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
    rw [h1]
    ring
  have hg_cont : Continuous g := by
    have hfn : g = fun σ =>
        Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) :=
      funext hg_eq
    rw [hfn]
    exact (Real.smoothTransition.continuous.comp
      ((continuous_id.add continuous_const).div_const 2)).sub
      (Real.smoothTransition.continuous.comp
        ((continuous_const.sub continuous_id).div_const 2))
  have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
    intro σ
    rw [hg_eq, hg_eq]
    have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
    have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
    rw [h1, h2]
    ring
  have hg_le_neg1 : ∀ σ : ℝ, σ ≤ -1 → g σ = -1 := by
    intro σ hσ
    rw [hg_eq, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hg_ge_pos1 : ∀ σ : ℝ, 1 ≤ σ → g σ = 1 := by
    intro σ hσ
    rw [hg_eq, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hg_bounds : ∀ σ : ℝ, -1 ≤ g σ ∧ g σ ≤ 1 := by
    intro σ
    rw [hg_eq]
    have h1 := Real.smoothTransition.nonneg ((σ + 1) / 2)
    have h2 := Real.smoothTransition.le_one ((σ + 1) / 2)
    have h3 := Real.smoothTransition.nonneg ((1 - σ) / 2)
    have h4 := Real.smoothTransition.le_one ((1 - σ) / 2)
    constructor <;> linarith
  have hg_nonpos : ∀ σ : ℝ, σ ≤ 0 → g σ ≤ 0 := by
    intro σ hσ
    rw [hg_eq]
    have hm := Real.smoothTransition.monotone (show (σ + 1) / 2 ≤ (1 - σ) / 2 by linarith)
    linarith
  have hg_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ g σ := by
    intro σ hσ
    rw [hg_eq]
    have hm := Real.smoothTransition.monotone (show (1 - σ) / 2 ≤ (σ + 1) / 2 by linarith)
    linarith
  have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (g w) w := by
    intro w
    unfold smoothAbsUnit
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (-1) w)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hg_cont.continuousAt
    exact hint.const_add 1
  have hInt_neg1_1 : intervalIntegral g (-1) 1 MeasureTheory.volume = 0 := by
    have h1 := intervalIntegral.integral_comp_neg g (a := -1) (b := 1)
    simp only [neg_neg] at h1
    have h2 : (fun x => g (-x)) = (fun x => -g x) := funext hg_odd
    rw [h2, intervalIntegral.integral_neg] at h1
    linarith
  have hSAU_left : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
    intro w hw
    unfold smoothAbsUnit
    change 1 + intervalIntegral g (-1) w MeasureTheory.volume = -w
    rw [intervalIntegral.integral_symm w (-1)]
    have hcongr : intervalIntegral g w (-1) MeasureTheory.volume =
        intervalIntegral (fun _ : ℝ => (-1 : ℝ)) w (-1) MeasureTheory.volume :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le hw] at hx
        exact hg_le_neg1 x hx.2)
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hSAU_right : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
    intro w hw
    unfold smoothAbsUnit
    change 1 + intervalIntegral g (-1) w MeasureTheory.volume = w
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 1) (hg_cont.intervalIntegrable 1 w), hInt_neg1_1]
    have hcongr : intervalIntegral g 1 w MeasureTheory.volume =
        intervalIntegral (fun _ : ℝ => (1 : ℝ)) 1 w MeasureTheory.volume :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le hw] at hx
        exact hg_ge_pos1 x hx.1)
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hSAU_mid : ∀ w : ℝ, -1 ≤ w → w ≤ 1 →
      -w ≤ smoothAbsUnit w ∧ w ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1 := by
    intro w hw_lo hw_hi
    unfold smoothAbsUnit
    change -w ≤ 1 + intervalIntegral g (-1) w MeasureTheory.volume ∧
      w ≤ 1 + intervalIntegral g (-1) w MeasureTheory.volume ∧
      1 + intervalIntegral g (-1) w MeasureTheory.volume ≤ 1
    have hsplit : intervalIntegral g (-1) w MeasureTheory.volume +
        intervalIntegral g w 1 MeasureTheory.volume = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-1) w) (hg_cont.intervalIntegrable w 1)]
      exact hInt_neg1_1
    have hm1 : intervalIntegral (fun _ : ℝ => (-1 : ℝ)) (-1) w MeasureTheory.volume ≤
        intervalIntegral g (-1) w MeasureTheory.volume :=
      intervalIntegral.integral_mono_on hw_lo
        (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
        (fun x hx => (hg_bounds x).1)
    rw [intervalIntegral.integral_const] at hm1
    simp at hm1
    have hm2 : intervalIntegral g w 1 MeasureTheory.volume ≤
        intervalIntegral (fun _ : ℝ => (1 : ℝ)) w 1 MeasureTheory.volume :=
      intervalIntegral.integral_mono_on hw_hi
        (hg_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun x hx => (hg_bounds x).2)
    rw [intervalIntegral.integral_const] at hm2
    simp at hm2
    refine ⟨by linarith, by linarith, ?_⟩
    rcases le_or_gt w 0 with hw0 | hw0
    · have hm3 : intervalIntegral g (-1) w MeasureTheory.volume ≤
          intervalIntegral (fun _ : ℝ => (0 : ℝ)) (-1) w MeasureTheory.volume :=
        intervalIntegral.integral_mono_on hw_lo
          (hg_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          (fun x hx => hg_nonpos x (le_trans hx.2 hw0))
      simp at hm3
      linarith
    · have hm3 : intervalIntegral (fun _ : ℝ => (0 : ℝ)) w 1 MeasureTheory.volume ≤
          intervalIntegral g w 1 MeasureTheory.volume :=
        intervalIntegral.integral_mono_on hw_hi
          (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
          (fun x hx => hg_nonneg x (le_trans (le_of_lt hw0) hx.1))
      simp at hm3
      linarith

  let ε_r : ℝ := 1 / 4096
  have hSA_eq : ∀ u : ℝ, smoothAbs ε_r u = ε_r * smoothAbsUnit (u / ε_r) := by
    intro u
    unfold smoothAbs
    simp only [show ¬(ε_r ≤ 0) by dsimp [ε_r]; norm_num, ↓reduceIte]
  have hSA_fn_eq : smoothAbs ε_r = fun u => ε_r * smoothAbsUnit (u / ε_r) := funext hSA_eq
  have hSA_left : ∀ u : ℝ, u ≤ -ε_r → smoothAbs ε_r u = -u := by
    intro u hu
    rw [hSA_eq, hSAU_left (u / ε_r) (by dsimp [ε_r] at *; linarith)]
    dsimp [ε_r]; ring
  have hSA_right : ∀ u : ℝ, ε_r ≤ u → smoothAbs ε_r u = u := by
    intro u hu
    rw [hSA_eq, hSAU_right (u / ε_r) (by dsimp [ε_r] at *; linarith)]
    dsimp [ε_r]; ring
  have hSA_eighth : ∀ u : ℝ, -1 / 8 ≤ u → u ≤ 1 / 8 →
      -u ≤ smoothAbs ε_r u ∧ u ≤ smoothAbs ε_r u ∧ smoothAbs ε_r u ≤ 1 / 8 := by
    intro u hu_lo hu_hi
    rcases le_or_gt u (-ε_r) with hle | hgt
    · rw [hSA_left u hle]
      exact ⟨le_rfl, by dsimp [ε_r] at hle; linarith, by linarith⟩
    · rcases le_or_gt ε_r u with hge | hlt
      · rw [hSA_right u hge]
        exact ⟨by dsimp [ε_r] at hge; linarith, le_rfl, hu_hi⟩
      · have hw_lo : -1 ≤ u / ε_r := by dsimp [ε_r] at hgt ⊢; linarith
        have hw_hi : u / ε_r ≤ 1 := by dsimp [ε_r] at hlt ⊢; linarith
        obtain ⟨hb1, hb2, hb3⟩ := hSAU_mid (u / ε_r) hw_lo hw_hi
        rw [hSA_eq]
        dsimp [ε_r] at hb1 hb2 hb3 ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
  have hSA_deriv : ∀ u : ℝ, HasDerivAt (smoothAbs ε_r) (g (u / ε_r)) u := by
    intro u
    rw [hSA_fn_eq]
    have hd1 : HasDerivAt (fun x : ℝ => x / ε_r) (1 / ε_r) u :=
      (hasDerivAt_id u).div_const ε_r
    have hd2 := ((hSAU_deriv (u / ε_r)).comp u hd1).const_mul ε_r
    have hd_val : g (u / ε_r) = ε_r * (g (u / ε_r) * (1 / ε_r)) := by dsimp [ε_r]; ring
    rw [hd_val]
    exact hd2

  
  
  
  generalize hL_def : frame6BandSumVerts = L_poly at hKPoly
  have hVLen : L_poly.length = 131 := by
    rw [← hL_def]; unfold frame6BandSumVerts; rw [List.length_map]; rfl
  have hVNe : L_poly.length ≠ 0 := by rw [hVLen]; decide
  let θOfS : ℝ → ℝ := fun s => 2 * Real.pi * s / 131
  let coordK : Fin 3 → ℝ → ℝ := fun i s => K_poly.curve (θOfS s) i
  have hCoordDiff : ∀ i : Fin 3, Differentiable ℝ (coordK i) := by
    intro i
    have heq : coordK i = (inscribedProjR3 i) ∘ K_poly.curve ∘ θOfS := by
      funext s; rfl
    rw [heq]
    have hθ_sm : ContDiff ℝ (⊤ : ℕ∞) θOfS :=
      (contDiff_const.mul contDiff_id).div_const 131
    exact ((inscribedProjR3 i).contDiff.comp (K_poly.smooth.comp hθ_sm)).differentiable (by simp)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hCoordEval : ∀ (i : Fin 3) (s : ℝ),
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % 131).toNat
      let vp : R3 := L_poly.getD ((idx + 130) % 131) 0
      let vc : R3 := L_poly.getD (idx % 131) 0
      let vn : R3 := L_poly.getD ((idx + 1) % 131) 0
      let din : R3 := vc - vp
      let dout : R3 := vn - vc
      coordK i s = vc i + (u / 2) * (din i + dout i) +
        (smoothAbs ε_r u / 2) * (dout i - din i) := by
    intro i s
    have hGetElem : ∀ (r : ℕ) (hr : r < L_poly.length),
        L_poly[r]'hr = L_poly.getD r 0 :=
      fun r hr => (List.getD_eq_getElem L_poly (0 : R3) hr).symm
    dsimp [coordK, θOfS]
    rw [hKPoly]
    unfold smoothCornerRound
    simp only [hVNe, ↓reduceDIte]
    have hs_eq : (131 : ℝ) * (2 * Real.pi * s / 131) / (2 * Real.pi) = s := by
      field_simp [h2pi_ne]
    have h130 : ∀ a : ℕ, a + 131 - 1 = a + 130 := fun _ => by omega
    simp only [hGetElem, hVLen, h130, Nat.cast_ofNat, hs_eq]
    simp [ε_r]

  have hRegimeEdge : ∀ (m : ℕ), 1 ≤ m → m + 2 < 131 →
      ∀ s ∈ Set.Icc ((m : ℝ) + ε_r) ((m : ℝ) + 1 - ε_r),
        let v0 := L_poly.getD m 0
        let v1 := L_poly.getD (m + 1) 0
        ∀ i : Fin 3,
          coordK i s = v0 i + (s - (m : ℝ)) * (v1 i - v0 i) ∧
          deriv (coordK i) s = v1 i - v0 i := by
    intro m hm1 hm2 s hs v0 v1 i
    let Im : Set ℝ := Set.Icc ((m : ℝ) + ε_r) ((m : ℝ) + 1 - ε_r)
    have hPt : ∀ u' ∈ Im, coordK i u' = v0 i + (u' - (m : ℝ)) * (v1 i - v0 i) := by
      intro u' hu'
      rw [hCoordEval i u']
      dsimp only
      rcases lt_or_ge u' ((m : ℝ) + 1 / 2) with hlt | hge
      · have hfl : Int.floor (u' + 1 / 2) = (m : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by dsimp [Im, ε_r] at hu'; linarith [hu'.1], by linarith⟩
        rw [hfl]
        have hmodZ : ((m : ℤ) % 131).toNat = m := by
          rw [Int.emod_eq_of_lt (by positivity) (by omega), Int.toNat_natCast]
        rw [hmodZ]
        have hm_mod : m % 131 = m := Nat.mod_eq_of_lt (by omega)
        have hm1_mod : (m + 1) % 131 = m + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm_mod, hm1_mod]
        have hsa : smoothAbs ε_r (u' - ((m : ℤ) : ℝ)) = u' - (m : ℝ) := by
          push_cast
          exact hSA_right (u' - (m : ℝ)) (by dsimp [Im] at hu'; linarith [hu'.1])
        rw [hsa]
        push_cast
        dsimp [v0, v1]
        ring
      · have hfl : Int.floor (u' + 1 / 2) = ((m + 1 : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by dsimp [Im, ε_r] at hu'; linarith [hu'.2]⟩
        rw [hfl]
        have hmodZ : (((m + 1 : ℕ) : ℤ) % 131).toNat = m + 1 := by
          rw [Int.emod_eq_of_lt (by positivity) (by omega), Int.toNat_natCast]
        rw [hmodZ]
        have hp_mod : (m + 1 + 130) % 131 = m := by omega
        have hc_mod : (m + 1) % 131 = m + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hp_mod, hc_mod]
        have hsa : smoothAbs ε_r (u' - (((m + 1 : ℕ) : ℤ) : ℝ)) = -(u' - ((m : ℝ) + 1)) := by
          push_cast
          exact hSA_left (u' - ((m : ℝ) + 1)) (by dsimp [Im] at hu'; linarith [hu'.2])
        rw [hsa]
        push_cast
        dsimp [v0, v1]
        ring
    refine ⟨hPt s hs, ?_⟩
    have hab : (m : ℝ) + ε_r < (m : ℝ) + 1 - ε_r := by dsimp [ε_r]; linarith
    have hU : UniqueDiffWithinAt ℝ Im s := uniqueDiffOn_Icc hab s hs
    have hAff : HasDerivAt (fun u' : ℝ => v0 i + (u' - (m : ℝ)) * (v1 i - v0 i))
        (v1 i - v0 i) s := by
      have hd0 : HasDerivAt (fun u' : ℝ => v0 i + (u' - (m : ℝ)) * (v1 i - v0 i))
          (0 + (1 - 0) * (v1 i - v0 i)) s :=
        (hasDerivAt_const s (v0 i)).add
          (((hasDerivAt_id' s).sub (hasDerivAt_const s (m : ℝ))).mul_const (v1 i - v0 i))
      have hd_val : 0 + (1 - 0) * (v1 i - v0 i) = v1 i - v0 i := by ring
      rwa [hd_val] at hd0
    have hWithin : HasDerivWithinAt (coordK i) (v1 i - v0 i) Im s :=
      hAff.hasDerivWithinAt.congr (fun u' hu' => hPt u' hu') (hPt s hs)
    calc deriv (coordK i) s = derivWithin (coordK i) Im s :=
          ((hCoordDiff i s).derivWithin hU).symm
      _ = v1 i - v0 i := hWithin.derivWithin hU

  have hRegimeCorner : ∀ (k : ℕ), 1 ≤ k → k + 1 < 131 →
      ∀ s ∈ Set.Icc ((k : ℝ) - 1 / 8) ((k : ℝ) + 1 / 8),
        let vp := L_poly.getD (k - 1) 0
        let vc := L_poly.getD k 0
        let vn := L_poly.getD (k + 1) 0
        let din := vc - vp
        let dout := vn - vc
        ∃ w1 w2 w3 α1 α2 : ℝ,
          0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w1 + w2 + w3 = 1 ∧
          0 ≤ α1 ∧ 0 ≤ α2 ∧ α1 + α2 = 1 ∧
          ∀ i : Fin 3,
            coordK i s = w1 * (vc i - (1 / 8) * din i) + w2 * vc i +
              w3 * (vc i + (1 / 8) * dout i) ∧
            deriv (coordK i) s = α1 * din i + α2 * dout i := by
    intro k hk1 hk2 s hs vp vc vn din dout
    let Jk : Set ℝ := Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
    have hOnJ : ∀ (i : Fin 3), ∀ u' ∈ Jk,
        coordK i u' = vc i + ((u' - (k : ℝ)) / 2) * (din i + dout i) +
          (smoothAbs ε_r (u' - (k : ℝ)) / 2) * (dout i - din i) := by
      intro i u' hu'
      rw [hCoordEval i u']
      dsimp only
      have hfl : Int.floor (u' + 1 / 2) = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      rw [hfl]
      have hmodZ : ((k : ℤ) % 131).toNat = k := by
        rw [Int.emod_eq_of_lt (by positivity) (by omega), Int.toNat_natCast]
      rw [hmodZ]
      have hp_mod : (k + 130) % 131 = k - 1 := by omega
      have hc_mod : k % 131 = k := Nat.mod_eq_of_lt (by omega)
      have hn_mod : (k + 1) % 131 = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hp_mod, hc_mod, hn_mod]
      push_cast
      rfl
    let u : ℝ := s - (k : ℝ)
    let τ : ℝ := smoothAbs ε_r u
    let σ : ℝ := g (u / ε_r)
    have hu_lo : -1 / 8 ≤ u := by dsimp [u]; linarith [hs.1]
    have hu_hi : u ≤ 1 / 8 := by dsimp [u]; linarith [hs.2]
    obtain ⟨hτ_neg, hτ_pos, hτ_hi⟩ := hSA_eighth u hu_lo hu_hi
    obtain ⟨hσ_lo, hσ_hi⟩ := hg_bounds (u / ε_r)
    refine ⟨4 * (τ - u), 1 - 8 * τ, 4 * (τ + u), (1 - σ) / 2, (1 + σ) / 2,
      by linarith, by linarith, by linarith, by ring,
      by linarith, by linarith, by ring, ?_⟩
    intro i
    have hsJ : s ∈ Jk := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨?_, ?_⟩
    · rw [hOnJ i s hsJ]
      dsimp [u, τ]
      ring
    · let fLoc : ℝ → ℝ := fun u' =>
        vc i + ((u' - (k : ℝ)) / 2) * (din i + dout i) +
          (smoothAbs ε_r (u' - (k : ℝ)) / 2) * (dout i - din i)
      have hev : coordK i =ᶠ[nhds s] fLoc :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hsJ) (fun u' hu' => hOnJ i u' hu')
      rw [hev.deriv_eq]
      have hd_sub : HasDerivAt (fun u' : ℝ => u' - (k : ℝ)) (1 - 0) s :=
        (hasDerivAt_id' s).sub (hasDerivAt_const s (k : ℝ))
      have hd_sa0 : HasDerivAt ((smoothAbs ε_r) ∘ (fun u' : ℝ => u' - (k : ℝ)))
          (g ((s - (k : ℝ)) / ε_r) * (1 - 0)) s :=
        HasDerivAt.comp s (hSA_deriv (s - (k : ℝ))) hd_sub
      have hd_sa : HasDerivAt (fun u' : ℝ => smoothAbs ε_r (u' - (k : ℝ))) (σ * (1 - 0)) s :=
        hd_sa0
      have hd_f0 : HasDerivAt fLoc
          (0 + ((1 - 0) / 2) * (din i + dout i) + ((σ * (1 - 0)) / 2) * (dout i - din i)) s :=
        ((hasDerivAt_const s (vc i)).add
          ((hd_sub.div_const 2).mul_const (din i + dout i))).add
          ((hd_sa.div_const 2).mul_const (dout i - din i))
      have hd_val : 0 + ((1 - 0) / 2) * (din i + dout i) + ((σ * (1 - 0)) / 2) * (dout i - din i) =
          ((1 - σ) / 2) * din i + ((1 + σ) / 2) * dout i := by
        ring
      rw [hd_val] at hd_f0
      exact hd_f0.deriv

  
  
  
  let ω_bot : ℝ := f6IsoM2 * f6IsoMBot
  have hω_eq : ω_bot = (8061449405 / 67416493056 : ℝ) * Real.pi - 1922 / 65836419 := by
    dsimp [ω_bot]
    unfold f6IsoM2 f6IsoMBot f6IsoMBr f6IsoEps frame6Delta2
    have hpi := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hpi_gt : (25735 / 8192 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (25736 / 8192 : ℝ) := by linarith [Real.pi_lt_d6]
  have hω_gt : (3077 / 8192 : ℝ) < ω_bot := by
    rw [hω_eq]; linarith [Real.pi_gt_d6]
  have hω_lt : ω_bot < (3078 / 8192 : ℝ) := by
    rw [hω_eq]; linarith [Real.pi_lt_d6]

  have hPhi765_gt : -1 / 5 < φ_B (765 / 8) := by
    have hmem : (765 / 8 : ℝ) ∈ Set.Icc (765 / 8 : ℝ) (891 / 8) := by constructor <;> norm_num
    rw [hPhiBot (765 / 8) hmem]
    change -1 / 5 < -Real.pi - ω_bot * (765 / 8 - 207 / 2)
    linarith [hpi_lt, hω_gt]
  have hPhi891_lt : φ_B (891 / 8) + 2 * Real.pi < 1 / 5 := by
    have hmem : (891 / 8 : ℝ) ∈ Set.Icc (765 / 8 : ℝ) (891 / 8) := by constructor <;> norm_num
    rw [hPhiBot (891 / 8) hmem]
    change -Real.pi - ω_bot * (891 / 8 - 207 / 2) + 2 * Real.pi < 1 / 5
    linarith [hpi_lt, hω_gt]

  have hNeckLeft : ∀ s ∈ Set.Icc (95 + f6IsoEps) (765 / 8),
      49 / 50 ≤ Real.cos (φ_B s) ∧ Real.sin (φ_B s) < 0 := by
    intro s hs
    have haI : (95 + f6IsoEps : ℝ) ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps) := by
      unfold f6IsoEps; constructor <;> norm_num
    have h765I : (765 / 8 : ℝ) ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps) := by
      unfold f6IsoEps; constructor <;> norm_num
    have hsI : s ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps) :=
      ⟨hs.1, le_trans hs.2 h765I.2⟩
    have hφ_hi : φ_B s ≤ φ_B (95 + f6IsoEps) := hPhiAnti.antitoneOn haI hsI hs.1
    have hφ_lo : φ_B (765 / 8) ≤ φ_B s := hPhiAnti.antitoneOn hsI h765I hs.2
    have hneg : φ_B s < 0 := lt_of_le_of_lt hφ_hi hPhiLeft
    have hgt : -1 / 5 < φ_B s := lt_of_lt_of_le hPhi765_gt hφ_lo
    have habs : |φ_B s| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : φ_B s ^ 2 ≤ 1 / 25 := by
      calc φ_B s ^ 2 = |φ_B s| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 1 / 25 := by norm_num
    refine ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := φ_B s)],
      Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [hpi_gt])⟩

  have hNeckRight : ∀ s ∈ Set.Icc (891 / 8) (112 - f6IsoEps),
      49 / 50 ≤ Real.cos (φ_B s) ∧ 0 < Real.sin (φ_B s) := by
    intro s hs
    have h891I : (891 / 8 : ℝ) ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps) := by
      unfold f6IsoEps; constructor <;> norm_num
    have hbI : (112 - f6IsoEps : ℝ) ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps) := by
      unfold f6IsoEps; constructor <;> norm_num
    have hsI : s ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps) :=
      ⟨le_trans h891I.1 hs.1, hs.2⟩
    have hφ_hi : φ_B s ≤ φ_B (891 / 8) := hPhiAnti.antitoneOn h891I hsI hs.1
    have hφ_lo : φ_B (112 - f6IsoEps) ≤ φ_B s := hPhiAnti.antitoneOn hsI hbI hs.2
    let ψ : ℝ := φ_B s + 2 * Real.pi
    have hψ_pos : 0 < ψ := by dsimp [ψ]; linarith [hPhiRight]
    have hψ_lt : ψ < 1 / 5 := by dsimp [ψ]; linarith [hPhi891_lt]
    have hsq : ψ ^ 2 ≤ 1 / 25 := by
      calc ψ ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ (le_of_lt hψ_pos) (le_of_lt hψ_lt) 2
        _ = 1 / 25 := by norm_num
    have hcos_eq : Real.cos (φ_B s) = Real.cos ψ := (Real.cos_add_two_pi (φ_B s)).symm
    have hsin_eq : Real.sin (φ_B s) = Real.sin ψ := (Real.sin_add_two_pi (φ_B s)).symm
    rw [hcos_eq, hsin_eq]
    exact ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)],
      Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [hpi_gt])⟩

  
  have hTaylorCosHi : ∀ x : ℝ, Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    let g3 : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
    have hg3_hd : ∀ x : ℝ, HasDerivAt g3 (Real.cos x - (1 - x ^ 2 / 2)) x := by
      intro x
      dsimp [g3]
      have hp0 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) x :=
        (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)
      have hp_val : (1 - x ^ 2 / 2 : ℝ) = 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 := by
        push_cast; ring
      rw [hp_val]
      exact (Real.hasDerivAt_sin x).sub hp0
    have hg3_mono : Monotone g3 :=
      monotone_of_hasDerivAt_nonneg hg3_hd (fun _ => sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)
    have hg3_0 : g3 0 = 0 := by simp [g3]
    let g4 : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
    have hg4_hd : ∀ x : ℝ, HasDerivAt g4 (g3 x) x := by
      intro x
      dsimp [g4, g3]
      have hp0 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
          (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 -
            (-Real.sin x)) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      have hp_val : Real.sin x - (x - x ^ 3 / 6) =
          0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 -
            (-Real.sin x) := by
        push_cast; ring
      rw [hp_val]
      exact hp0
    have hg4_diff : Differentiable ℝ g4 := fun x => (hg4_hd x).differentiableAt
    have hg4_mono : MonotoneOn g4 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hg4_diff.continuous.continuousOn
        hg4_diff.differentiableOn (fun y hy => by
          rw [(hg4_hd y).deriv]
          have hy0 : (0 : ℝ) ≤ y := le_of_lt (by simpa using hy)
          linarith [hg3_mono hy0, hg3_0])
    intro x
    have h0 := hg4_mono (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
      (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
    have hg4_0 : g4 0 = 0 := by simp [g4]
    have hg4_abs : g4 |x| = g4 x := by
      dsimp [g4]
      have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
      have h4 : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [h2]
          _ = x ^ 4 := by ring
      rw [h2, h4, Real.cos_abs]
    dsimp [g4] at h0 hg4_0 hg4_abs
    linarith

  have hTaylorSin : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      x - x ^ 3 / 6 - x ^ 4 / 120 ≤ Real.sin x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 4 / 120 := by
    let g3 : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
    have hg3_hd : ∀ x : ℝ, HasDerivAt g3 (Real.cos x - (1 - x ^ 2 / 2)) x := by
      intro x
      dsimp [g3]
      have hp0 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) x :=
        (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)
      have hp_val : (1 - x ^ 2 / 2 : ℝ) = 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 := by
        push_cast; ring
      rw [hp_val]
      exact (Real.hasDerivAt_sin x).sub hp0
    have hg3_mono : Monotone g3 :=
      monotone_of_hasDerivAt_nonneg hg3_hd (fun _ => sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)
    have hg3_0 : g3 0 = 0 := by simp [g3]
    let g5 : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x
    have hg5_hd : ∀ x : ℝ, HasDerivAt g5 (1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) x := by
      intro x
      dsimp [g5]
      have hp0 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
          (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 -
            Real.cos x) x :=
        (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
      have hp_val : (1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x : ℝ) =
          1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 -
            Real.cos x := by
        push_cast; ring
      rw [hp_val]
      exact hp0
    have hg5_mono : Monotone g5 :=
      monotone_of_hasDerivAt_nonneg hg5_hd (fun x => sub_nonneg.mpr (hTaylorCosHi x))
    have hg5_0 : g5 0 = 0 := by simp [g5]
    intro x hx_lo hx_hi
    have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
    rcases le_or_gt 0 x with hx0 | hx0
    · have h3 := hg3_mono hx0
      have h5 := hg5_mono hx0
      dsimp [g3] at h3 hg3_0
      dsimp [g5] at h5 hg5_0
      have hx5_le : x ^ 5 ≤ x ^ 4 := by
        have : 0 ≤ x ^ 4 * (1 - x) := mul_nonneg hx4_nonneg (by linarith)
        linarith [show x ^ 4 - x ^ 5 = x ^ 4 * (1 - x) by ring]
      exact ⟨by linarith, by linarith⟩
    · have h3 := hg3_mono (le_of_lt hx0)
      have h5 := hg5_mono (le_of_lt hx0)
      dsimp [g3] at h3 hg3_0
      dsimp [g5] at h5 hg5_0
      have hx5_ge : -x ^ 4 ≤ x ^ 5 := by
        have : 0 ≤ x ^ 4 * (1 + x) := mul_nonneg hx4_nonneg (by linarith)
        linarith [show x ^ 5 + x ^ 4 = x ^ 4 * (1 + x) by ring]
      exact ⟨by linarith, by linarith⟩

  
  
  
  have hmk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := fun x y z => by simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := fun x y z => by simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := fun x y z => by simp [BraidClosure.mkR3]
  have hq0 : q256ToR3 (0, 0, 0) = 0 := by
    ext i; fin_cases i <;> simp [q256ToR3, BraidClosure.mkR3]
  have hMapGetD : ∀ (L : List (ℤ × ℤ × ℤ)) (idx : ℕ),
      (L.map q256ToR3).getD idx 0 = q256ToR3 (L.getD idx (0, 0, 0)) := by
    intro L
    induction L with
    | nil => intro idx; simp [hq0]
    | cons _ tl ih =>
      intro idx
      cases idx with
      | zero => rfl
      | succ k => exact ih k
  have hVGetD : ∀ idx : ℕ,
      L_poly.getD idx 0 = q256ToR3 (frame6BandSumQ256.getD idx (0, 0, 0)) := by
    intro idx; rw [← hL_def]; exact hMapGetD frame6BandSumQ256 idx

  have hZ18_bool :
      (List.range 18).all (fun d => (frame6BandSumQ256.getD (95 + d) (0, 0, 0)).2.2 == 12) = true := by
    decide
  have hZ18 : ∀ idx : ℕ, 95 ≤ idx → idx ≤ 112 → (L_poly.getD idx 0) 2 = 12 / 256 := by
    intro idx hlo hhi
    rw [hVGetD idx]
    have hmem : idx - 95 ∈ List.range 18 := List.mem_range.mpr (by omega)
    have hall := List.all_eq_true.mp hZ18_bool (idx - 95) hmem
    have heq : 95 + (idx - 95) = idx := by omega
    rw [heq, beq_iff_eq] at hall
    unfold q256ToR3
    rw [hmk2, hall]
    norm_num

  let D_TRIG : ℤ := 120 * (256 ^ 4)
  let D_XB : ℤ := 4 * D_TRIG
  let mOfJ : ℕ → ℕ := fun j =>
    if j < 778 then 0 else if j < 811 then 1 else if j < 845 then 2 else if j < 878 then 3 else 4
  let hBoundsOfJ : ℕ → ℤ × ℤ := fun j =>
    let na : ℤ := (j : ℤ) - 828
    let nb : ℤ := (j : ℤ) + 1 - 828
    let prod_b_hi : ℤ := (if 0 < nb then 3078 else 3077) * nb
    let prod_a_lo : ℤ := (if 0 < na then 3077 else 3078) * na
    let c_pi : ℤ := (mOfJ j : ℤ) - 2
    let pi_lo : ℤ := if 0 ≤ c_pi then 25735 else 25736
    let pi_hi : ℤ := if 0 ≤ c_pi then 25736 else 25735
    let h65536_lo : ℤ := 4 * c_pi * pi_lo - prod_b_hi
    let h65536_hi : ℤ := 4 * c_pi * pi_hi - prod_a_lo
    (h65536_lo / 256, -((-h65536_hi) / 256))
  let cosLoInt : ℤ → ℤ := fun b => 120 * (256 ^ 4) - 60 * (256 ^ 2) * (b ^ 2)
  let cosHiInt : ℤ → ℤ := fun a =>
    min (120 * (256 ^ 4)) (120 * (256 ^ 4) - 60 * (256 ^ 2) * (a ^ 2) + 5 * (a ^ 4))
  let sinLoInt : ℤ → ℤ := fun h => 120 * (256 ^ 3) * h - 20 * 256 * (h ^ 3) - (h ^ 4)
  let sinHiInt : ℤ → ℤ := fun h => 120 * (256 ^ 3) * h - 20 * 256 * (h ^ 3) + (h ^ 4)
  let xbYbOfJ : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun j =>
    let hb := hBoundsOfJ j
    let H_lo := hb.1
    let H_hi := hb.2
    let A : ℤ := if 0 ≤ H_lo then H_lo else if H_hi ≤ 0 then -H_hi else 0
    let B : ℤ := max (-H_lo) H_hi
    let ch_lo := cosLoInt B
    let ch_hi := cosHiInt A
    let sh_lo := sinLoInt H_lo
    let sh_hi := sinHiInt H_hi
    let m := mOfJ j
    let (cx_lo, cx_hi, sy_lo, sy_hi) :=
      if m == 0 || m == 4 then (ch_lo, ch_hi, sh_lo, sh_hi)
      else if m == 1 then (sh_lo, sh_hi, -ch_hi, -ch_lo)
      else if m == 2 then (-ch_hi, -ch_lo, -sh_hi, -sh_lo)
      else (-sh_hi, -sh_lo, ch_lo, ch_hi)
    ((3 * cx_lo, 3 * cx_hi), (3 * sy_lo, 3 * sy_hi))
  let ptsDirsOfJ : ℕ → ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) := fun j =>
    let r := j % 8
    if 1 ≤ r && r ≤ 6 then
      let me := j / 8
      let q0 := frame6BandSumQ256.getD me (0, 0, 0)
      let q1 := frame6BandSumQ256.getD (me + 1) (0, 0, 0)
      let dx : ℤ := q1.1 - q0.1
      let dy : ℤ := q1.2.1 - q0.2.1
      let rz : ℤ := (j : ℤ) - 8 * (me : ℤ)
      let pA : ℤ × ℤ := (8 * q0.1 + rz * dx, 8 * q0.2.1 + rz * dy)
      let pB : ℤ × ℤ := (8 * q0.1 + (rz + 1) * dx, 8 * q0.2.1 + (rz + 1) * dy)
      ((pA, pB, pB), ((dx, dy), (dx, dy)))
    else
      let kv := (j + 4) / 8
      let qp := frame6BandSumQ256.getD (kv - 1) (0, 0, 0)
      let qc := frame6BandSumQ256.getD kv (0, 0, 0)
      let qn := frame6BandSumQ256.getD (kv + 1) (0, 0, 0)
      let din : ℤ × ℤ := (qc.1 - qp.1, qc.2.1 - qp.2.1)
      let dout : ℤ × ℤ := (qn.1 - qc.1, qn.2.1 - qc.2.1)
      (((8 * qc.1 - din.1, 8 * qc.2.1 - din.2),
        (8 * qc.1, 8 * qc.2.1),
        (8 * qc.1 + dout.1, 8 * qc.2.1 + dout.2)),
       (din, dout))
  let checkPt : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → Bool :=
    fun xb0 xb1 yb0 yb1 rx ry d1 d2 p =>
      let pr : ℤ := p.1 * rx + p.2 * ry
      let rn2 : ℤ := rx * rx + ry * ry
      let dot_lo : ℤ := min (xb0 * p.1) (xb1 * p.1) + min (yb0 * p.2) (yb1 * p.2)
      decide (0 < pr) &&
      decide ((2048 ^ 2) * rn2 < 2 * pr * pr) &&
      decide (8 * (p.1 * p.1 + p.2 * p.2) < 5 * (2048 ^ 2)) &&
      decide (D_XB * 2048 < 2 * dot_lo) &&
      decide (p.1 * d1.2 - p.2 * d1.1 < 0) &&
      decide (p.1 * d2.2 - p.2 * d2.1 < 0)
  let checkDir : ℤ → ℤ → ℤ → ℤ → (ℤ × ℤ) → Bool :=
    fun xb0 xb1 yb0 yb1 d =>
      decide (max (xb0 * d.2) (xb1 * d.2) + max (-yb0 * d.1) (-yb1 * d.1) < 0)
  let checkWin : ℕ → Bool := fun j =>
    let hb := hBoundsOfJ j
    let H_lo := hb.1
    let H_hi := hb.2
    let xbyb := xbYbOfJ j
    let xb0 := xbyb.1.1
    let xb1 := xbyb.1.2
    let yb0 := xbyb.2.1
    let yb1 := xbyb.2.2
    let pd := ptsDirsOfJ j
    let p1 := pd.1.1
    let p2 := pd.1.2.1
    let p3 := pd.1.2.2
    let d1 := pd.2.1
    let d2 := pd.2.2
    let rx : ℤ := p1.1 + p2.1 + p3.1
    let ry : ℤ := p1.2 + p2.2 + p3.2
    decide (-256 ≤ H_lo) && decide (H_lo ≤ H_hi) && decide (H_hi ≤ 256) &&
    checkPt xb0 xb1 yb0 yb1 rx ry d1 d2 p1 &&
    checkPt xb0 xb1 yb0 yb1 rx ry d1 d2 p2 &&
    checkPt xb0 xb1 yb0 yb1 rx ry d1 d2 p3 &&
    checkDir xb0 xb1 yb0 yb1 d1 &&
    checkDir xb0 xb1 yb0 yb1 d2

  have hAll126 : (List.range 126).all (fun d => checkWin (765 + d)) = true := by
    decide

  
  have hMinLin : ∀ (x0 x1 x c : ℝ), x0 ≤ x → x ≤ x1 → min (x0 * c) (x1 * c) ≤ x * c := by
    intro x0 x1 x c hlo hhi
    rcases le_or_gt 0 c with hc | hc
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hlo hc)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hhi (le_of_lt hc))
  have hMaxLin : ∀ (x0 x1 x c : ℝ), x0 ≤ x → x ≤ x1 → x * c ≤ max (x0 * c) (x1 * c) := by
    intro x0 x1 x c hlo hhi
    rcases le_or_gt 0 c with hc | hc
    · exact le_trans (mul_le_mul_of_nonneg_right hhi hc) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hlo (le_of_lt hc)) (le_max_left _ _)
  have hMaxNegLin : ∀ (y0 y1 y c : ℝ), y0 ≤ y → y ≤ y1 →
      -y * c ≤ max (-y0 * c) (-y1 * c) := by
    intro y0 y1 y c hlo hhi
    rcases le_or_gt 0 c with hc | hc
    · exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hlo) hc) (le_max_left _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right (neg_le_neg hhi) (le_of_lt hc)) (le_max_right _ _)
  have hConv3Ge : ∀ (w1 w2 w3 a b c K : ℝ),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      K ≤ a → K ≤ b → K ≤ c → K ≤ w1 * a + w2 * b + w3 * c := by
    intro w1 w2 w3 a b c K hw1 hw2 hw3 hw_sum ha hb hc
    have h1 : 0 ≤ w1 * (a - K) := mul_nonneg hw1 (sub_nonneg.mpr ha)
    have h2 : 0 ≤ w2 * (b - K) := mul_nonneg hw2 (sub_nonneg.mpr hb)
    have h3 : 0 ≤ w3 * (c - K) := mul_nonneg hw3 (sub_nonneg.mpr hc)
    have hid : w1 * a + w2 * b + w3 * c - K =
        w1 * (a - K) + w2 * (b - K) + w3 * (c - K) + (w1 + w2 + w3 - 1) * K := by ring
    rw [hw_sum, sub_self, zero_mul, add_zero] at hid
    linarith
  have hConv3Lt : ∀ (w1 w2 w3 a b c K : ℝ),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      a < K → b < K → c < K → w1 * a + w2 * b + w3 * c < K := by
    intro w1 w2 w3 a b c K hw1 hw2 hw3 hw_sum ha hb hc
    have hid : w1 * a + w2 * b + w3 * c - K =
        w1 * (a - K) + w2 * (b - K) + w3 * (c - K) + (w1 + w2 + w3 - 1) * K := by ring
    rw [hw_sum, sub_self, zero_mul, add_zero] at hid
    have h1 : w1 * (a - K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw1 (by linarith)
    have h2 : w2 * (b - K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw2 (by linarith)
    have h3 : w3 * (c - K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw3 (by linarith)
    rcases eq_or_lt_of_le hw1 with rfl | hw1p
    · rcases eq_or_lt_of_le hw2 with rfl | hw2p
      · have hw3p : 0 < w3 := by linarith
        have h3s : w3 * (c - K) < 0 := mul_neg_of_pos_of_neg hw3p (by linarith)
        linarith
      · have h2s : w2 * (b - K) < 0 := mul_neg_of_pos_of_neg hw2p (by linarith)
        linarith
    · have h1s : w1 * (a - K) < 0 := mul_neg_of_pos_of_neg hw1p (by linarith)
      linarith
  have hConv3Gt : ∀ (w1 w2 w3 a b c K : ℝ),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      K < a → K < b → K < c → K < w1 * a + w2 * b + w3 * c := by
    intro w1 w2 w3 a b c K hw1 hw2 hw3 hw_sum ha hb hc
    have h := hConv3Lt w1 w2 w3 (-a) (-b) (-c) (-K) hw1 hw2 hw3 hw_sum
      (by linarith) (by linarith) (by linarith)
    linarith
  have hConv2Neg : ∀ (α1 α2 a b : ℝ),
      0 ≤ α1 → 0 ≤ α2 → α1 + α2 = 1 → a < 0 → b < 0 → α1 * a + α2 * b < 0 := by
    intro α1 α2 a b hα1 hα2 hα_sum ha hb
    rcases eq_or_lt_of_le hα1 with rfl | hα1p
    · have hα2_1 : α2 = 1 := by linarith
      rw [hα2_1]; linarith
    · have h1 : α1 * a < 0 := mul_neg_of_pos_of_neg hα1p ha
      have h2 : α2 * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα2 (le_of_lt hb)
      linarith

  
  have hHullSound : ∀ (xb0 xb1 yb0 yb1 : ℤ) (p1 p2 p3 d1 d2 : ℤ × ℤ)
      (xB yB px py dx dy w1 w2 w3 α1 α2 : ℝ),
      let rx : ℤ := p1.1 + p2.1 + p3.1;
      let ry : ℤ := p1.2 + p2.2 + p3.2;
      checkPt xb0 xb1 yb0 yb1 rx ry d1 d2 p1 = true →
      checkPt xb0 xb1 yb0 yb1 rx ry d1 d2 p2 = true →
      checkPt xb0 xb1 yb0 yb1 rx ry d1 d2 p3 = true →
      checkDir xb0 xb1 yb0 yb1 d1 = true →
      checkDir xb0 xb1 yb0 yb1 d2 = true →
      (xb0 : ℝ) / (D_XB : ℝ) ≤ xB → xB ≤ (xb1 : ℝ) / (D_XB : ℝ) →
      (yb0 : ℝ) / (D_XB : ℝ) ≤ yB → yB ≤ (yb1 : ℝ) / (D_XB : ℝ) →
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      0 ≤ α1 → 0 ≤ α2 → α1 + α2 = 1 →
      px = w1 * ((p1.1 : ℝ) / 2048) + w2 * ((p2.1 : ℝ) / 2048) + w3 * ((p3.1 : ℝ) / 2048) →
      py = w1 * ((p1.2 : ℝ) / 2048) + w2 * ((p2.2 : ℝ) / 2048) + w3 * ((p3.2 : ℝ) / 2048) →
      dx = α1 * ((d1.1 : ℝ) / 256) + α2 * ((d2.1 : ℝ) / 256) →
      dy = α1 * ((d1.2 : ℝ) / 256) + α2 * ((d2.2 : ℝ) / 256) →
      1 / 2 < px ^ 2 + py ^ 2 ∧
      px ^ 2 + py ^ 2 < 5 / 8 ∧
      1 / 2 < xB * px + yB * py ∧
      xB * dy - yB * dx < 0 ∧
      px * dy - py * dx < 0 := by
    intro xb0 xb1 yb0 yb1 p1 p2 p3 d1 d2 xB yB px py dx dy w1 w2 w3 α1 α2 rx ry
      hcp1 hcp2 hcp3 hcd1 hcd2 hxb_lo hxb_hi hyb_lo hyb_hi
      hw1 hw2 hw3 hw_sum hα1 hα2 hα_sum hpx hpy hdx hdy
    dsimp [checkPt] at hcp1 hcp2 hcp3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp1 hcp2 hcp3
    rcases hcp1 with ⟨⟨⟨⟨⟨hpr1_pos, hcs1⟩, hn2_1⟩, hdot1⟩, hdet11⟩, hdet12⟩
    rcases hcp2 with ⟨⟨⟨⟨⟨hpr2_pos, hcs2⟩, hn2_2⟩, hdot2⟩, hdet21⟩, hdet22⟩
    rcases hcp3 with ⟨⟨⟨⟨⟨hpr3_pos, hcs3⟩, hn2_3⟩, hdot3⟩, hdet31⟩, hdet32⟩
    dsimp [checkDir] at hcd1 hcd2
    simp only [decide_eq_true_eq] at hcd1 hcd2
    have hDXB_pos : (0 : ℝ) < (D_XB : ℝ) := by dsimp [D_XB, D_TRIG]; positivity
    have hxb0_le : (xb0 : ℝ) ≤ (D_XB : ℝ) * xB := by
      have := (div_le_iff₀ hDXB_pos).mp hxb_lo; linarith
    have hxb1_ge : (D_XB : ℝ) * xB ≤ (xb1 : ℝ) := by
      have := (le_div_iff₀ hDXB_pos).mp hxb_hi; linarith
    have hyb0_le : (yb0 : ℝ) ≤ (D_XB : ℝ) * yB := by
      have := (div_le_iff₀ hDXB_pos).mp hyb_lo; linarith
    have hyb1_ge : (D_XB : ℝ) * yB ≤ (yb1 : ℝ) := by
      have := (le_div_iff₀ hDXB_pos).mp hyb_hi; linarith
    
    have hr_lo : 1 / 2 < px ^ 2 + py ^ 2 := by
      let M1 : ℝ := (p1.1 : ℝ) * (rx : ℝ) + (p1.2 : ℝ) * (ry : ℝ)
      let M2 : ℝ := (p2.1 : ℝ) * (rx : ℝ) + (p2.2 : ℝ) * (ry : ℝ)
      let M3 : ℝ := (p3.1 : ℝ) * (rx : ℝ) + (p3.2 : ℝ) * (ry : ℝ)
      let Mmin : ℝ := min M1 (min M2 M3)
      have hM1_pos : 0 < M1 := by dsimp [M1]; exact_mod_cast hpr1_pos
      have hM2_pos : 0 < M2 := by dsimp [M2]; exact_mod_cast hpr2_pos
      have hM3_pos : 0 < M3 := by dsimp [M3]; exact_mod_cast hpr3_pos
      have hcs1_r : (4194304 : ℝ) * ((rx : ℝ) * (rx : ℝ) + (ry : ℝ) * (ry : ℝ)) < 2 * M1 * M1 := by
        dsimp [M1]; exact_mod_cast hcs1
      have hcs2_r : (4194304 : ℝ) * ((rx : ℝ) * (rx : ℝ) + (ry : ℝ) * (ry : ℝ)) < 2 * M2 * M2 := by
        dsimp [M2]; exact_mod_cast hcs2
      have hcs3_r : (4194304 : ℝ) * ((rx : ℝ) * (rx : ℝ) + (ry : ℝ) * (ry : ℝ)) < 2 * M3 * M3 := by
        dsimp [M3]; exact_mod_cast hcs3
      have hMmin_pos : 0 < Mmin := lt_min hM1_pos (lt_min hM2_pos hM3_pos)
      have hMmin_cs : (4194304 : ℝ) * ((rx : ℝ) ^ 2 + (ry : ℝ) ^ 2) < 2 * Mmin ^ 2 := by
        have hsq_r : (rx : ℝ) ^ 2 + (ry : ℝ) ^ 2 = (rx : ℝ) * (rx : ℝ) + (ry : ℝ) * (ry : ℝ) := by
          ring
        rw [hsq_r]
        rcases min_choice M1 (min M2 M3) with h1 | h23
        · dsimp [Mmin]; rw [h1]; linarith [show M1 ^ 2 = M1 * M1 by ring]
        · dsimp [Mmin]; rw [h23]
          rcases min_choice M2 M3 with h2 | h3
          · rw [h2]; linarith [show M2 ^ 2 = M2 * M2 by ring]
          · rw [h3]; linarith [show M3 ^ 2 = M3 * M3 by ring]
      have hproj_eq : 2048 * (px * (rx : ℝ) + py * (ry : ℝ)) =
          w1 * M1 + w2 * M2 + w3 * M3 := by
        rw [hpx, hpy]; dsimp [M1, M2, M3]; ring
      have hproj_ge : Mmin ≤ 2048 * (px * (rx : ℝ) + py * (ry : ℝ)) := by
        rw [hproj_eq]
        exact hConv3Ge w1 w2 w3 M1 M2 M3 Mmin hw1 hw2 hw3 hw_sum
          (min_le_left _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _))
          (le_trans (min_le_right _ _) (min_le_right _ _))
      have hsq_ge : Mmin ^ 2 ≤ (2048 * (px * (rx : ℝ) + py * (ry : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hMmin_pos) hproj_ge 2
      have hlag : 2 * (4194304 : ℝ) * (px ^ 2 + py ^ 2) * ((rx : ℝ) ^ 2 + (ry : ℝ) ^ 2) =
          2 * (2048 * (px * (rx : ℝ) + py * (ry : ℝ))) ^ 2 +
          2 * (2048 * (px * (ry : ℝ) - py * (rx : ℝ))) ^ 2 := by
        ring
      have hperp_nn : 0 ≤ (2048 * (px * (ry : ℝ) - py * (rx : ℝ))) ^ 2 := sq_nonneg _
      have hlag_gt : (4194304 : ℝ) * ((rx : ℝ) ^ 2 + (ry : ℝ) ^ 2) <
          2 * (4194304 : ℝ) * (px ^ 2 + py ^ 2) * ((rx : ℝ) ^ 2 + (ry : ℝ) ^ 2) := by
        linarith
      have hrn_pos : 0 < (rx : ℝ) ^ 2 + (ry : ℝ) ^ 2 := by
        by_contra hle
        have hrx2 : (rx : ℝ) ^ 2 ≤ 0 := by linarith [sq_nonneg (ry : ℝ)]
        have hry2 : (ry : ℝ) ^ 2 ≤ 0 := by linarith [sq_nonneg (rx : ℝ)]
        have hx0 : (rx : ℝ) = 0 := sq_eq_zero_iff.mp (le_antisymm hrx2 (sq_nonneg _))
        have hy0 : (ry : ℝ) = 0 := sq_eq_zero_iff.mp (le_antisymm hry2 (sq_nonneg _))
        dsimp [M1] at hM1_pos
        rw [hx0, hy0] at hM1_pos
        norm_num at hM1_pos
      have hdiff_pos : 0 < ((4194304 : ℝ) * ((rx : ℝ) ^ 2 + (ry : ℝ) ^ 2)) *
          (2 * (px ^ 2 + py ^ 2) - 1) := by
        linarith
      have hc_pos : 0 < (4194304 : ℝ) * ((rx : ℝ) ^ 2 + (ry : ℝ) ^ 2) := by positivity
      have h2p_pos : 0 < 2 * (px ^ 2 + py ^ 2) - 1 :=
        (mul_pos_iff_of_pos_left hc_pos).mp hdiff_pos
      linarith
    
    have hr_hi : px ^ 2 + py ^ 2 < 5 / 8 := by
      let q1x : ℝ := (p1.1 : ℝ) / 2048
      let q1y : ℝ := (p1.2 : ℝ) / 2048
      let q2x : ℝ := (p2.1 : ℝ) / 2048
      let q2y : ℝ := (p2.2 : ℝ) / 2048
      let q3x : ℝ := (p3.1 : ℝ) / 2048
      let q3y : ℝ := (p3.2 : ℝ) / 2048
      have hq1 : q1x ^ 2 + q1y ^ 2 < 5 / 8 := by
        have h : (8 : ℝ) * ((p1.1 : ℝ) * (p1.1 : ℝ) + (p1.2 : ℝ) * (p1.2 : ℝ)) < 20971520 := by
          exact_mod_cast hn2_1
        dsimp [q1x, q1y]
        linarith [show ((p1.1 : ℝ) / 2048) ^ 2 + ((p1.2 : ℝ) / 2048) ^ 2 =
          ((p1.1 : ℝ) * (p1.1 : ℝ) + (p1.2 : ℝ) * (p1.2 : ℝ)) / 4194304 by ring]
      have hq2 : q2x ^ 2 + q2y ^ 2 < 5 / 8 := by
        have h : (8 : ℝ) * ((p2.1 : ℝ) * (p2.1 : ℝ) + (p2.2 : ℝ) * (p2.2 : ℝ)) < 20971520 := by
          exact_mod_cast hn2_2
        dsimp [q2x, q2y]
        linarith [show ((p2.1 : ℝ) / 2048) ^ 2 + ((p2.2 : ℝ) / 2048) ^ 2 =
          ((p2.1 : ℝ) * (p2.1 : ℝ) + (p2.2 : ℝ) * (p2.2 : ℝ)) / 4194304 by ring]
      have hq3 : q3x ^ 2 + q3y ^ 2 < 5 / 8 := by
        have h : (8 : ℝ) * ((p3.1 : ℝ) * (p3.1 : ℝ) + (p3.2 : ℝ) * (p3.2 : ℝ)) < 20971520 := by
          exact_mod_cast hn2_3
        dsimp [q3x, q3y]
        linarith [show ((p3.1 : ℝ) / 2048) ^ 2 + ((p3.2 : ℝ) / 2048) ^ 2 =
          ((p3.1 : ℝ) * (p3.1 : ℝ) + (p3.2 : ℝ) * (p3.2 : ℝ)) / 4194304 by ring]
      have hid : px ^ 2 + py ^ 2 =
          (w1 + w2 + w3) *
            (w1 * (q1x ^ 2 + q1y ^ 2) + w2 * (q2x ^ 2 + q2y ^ 2) + w3 * (q3x ^ 2 + q3y ^ 2)) -
          (w1 * w2 * ((q1x - q2x) ^ 2 + (q1y - q2y) ^ 2) +
           w1 * w3 * ((q1x - q3x) ^ 2 + (q1y - q3y) ^ 2) +
           w2 * w3 * ((q2x - q3x) ^ 2 + (q2y - q3y) ^ 2)) := by
        rw [hpx, hpy]; dsimp [q1x, q1y, q2x, q2y, q3x, q3y]; ring
      have hsub_nn : 0 ≤
          w1 * w2 * ((q1x - q2x) ^ 2 + (q1y - q2y) ^ 2) +
          w1 * w3 * ((q1x - q3x) ^ 2 + (q1y - q3y) ^ 2) +
          w2 * w3 * ((q2x - q3x) ^ 2 + (q2y - q3y) ^ 2) := by
        positivity
      have hlin_lt := hConv3Lt w1 w2 w3
        (q1x ^ 2 + q1y ^ 2) (q2x ^ 2 + q2y ^ 2) (q3x ^ 2 + q3y ^ 2) (5 / 8)
        hw1 hw2 hw3 hw_sum hq1 hq2 hq3
      rw [hw_sum, one_mul] at hid
      linarith
    
    have hdot_pos : 1 / 2 < xB * px + yB * py := by
      have hp_dot : ∀ (p : ℤ × ℤ),
          D_XB * 2048 < 2 * (min (xb0 * p.1) (xb1 * p.1) + min (yb0 * p.2) (yb1 * p.2)) →
          (D_XB : ℝ) * 2048 <
            2 * (((D_XB : ℝ) * xB) * (p.1 : ℝ) + ((D_XB : ℝ) * yB) * (p.2 : ℝ)) := by
        intro p hp
        have hp_r : (D_XB : ℝ) * 2048 <
            2 * (min ((xb0 : ℝ) * (p.1 : ℝ)) ((xb1 : ℝ) * (p.1 : ℝ)) +
                 min ((yb0 : ℝ) * (p.2 : ℝ)) ((yb1 : ℝ) * (p.2 : ℝ))) := by
          exact_mod_cast hp
        have hx := hMinLin (xb0 : ℝ) (xb1 : ℝ) ((D_XB : ℝ) * xB) (p.1 : ℝ) hxb0_le hxb1_ge
        have hy := hMinLin (yb0 : ℝ) (yb1 : ℝ) ((D_XB : ℝ) * yB) (p.2 : ℝ) hyb0_le hyb1_ge
        linarith
      have hd1_r := hp_dot p1 hdot1
      have hd2_r := hp_dot p2 hdot2
      have hd3_r := hp_dot p3 hdot3
      have hexp : 2 * (D_XB : ℝ) * 2048 * (xB * px + yB * py) =
          w1 * (2 * (((D_XB : ℝ) * xB) * (p1.1 : ℝ) + ((D_XB : ℝ) * yB) * (p1.2 : ℝ))) +
          w2 * (2 * (((D_XB : ℝ) * xB) * (p2.1 : ℝ) + ((D_XB : ℝ) * yB) * (p2.2 : ℝ))) +
          w3 * (2 * (((D_XB : ℝ) * xB) * (p3.1 : ℝ) + ((D_XB : ℝ) * yB) * (p3.2 : ℝ))) := by
        rw [hpx, hpy]; ring
      have hgt : (D_XB : ℝ) * 2048 < 2 * (D_XB : ℝ) * 2048 * (xB * px + yB * py) := by
        rw [hexp]
        exact hConv3Gt w1 w2 w3 _ _ _ ((D_XB : ℝ) * 2048) hw1 hw2 hw3 hw_sum hd1_r hd2_r hd3_r
      have hc_pos : 0 < (D_XB : ℝ) * 2048 := by positivity
      have hprod : 0 < ((D_XB : ℝ) * 2048) * (2 * (xB * px + yB * py) - 1) := by linarith
      have h2_pos := (mul_pos_iff_of_pos_left hc_pos).mp hprod
      linarith
    
    have hdet_bk : xB * dy - yB * dx < 0 := by
      have hd_det : ∀ (d : ℤ × ℤ),
          max (xb0 * d.2) (xb1 * d.2) + max (-yb0 * d.1) (-yb1 * d.1) < 0 →
          ((D_XB : ℝ) * xB) * (d.2 : ℝ) - ((D_XB : ℝ) * yB) * (d.1 : ℝ) < 0 := by
        intro d hd
        have hd_r : max ((xb0 : ℝ) * (d.2 : ℝ)) ((xb1 : ℝ) * (d.2 : ℝ)) +
            max (-(yb0 : ℝ) * (d.1 : ℝ)) (-(yb1 : ℝ) * (d.1 : ℝ)) < 0 := by
          exact_mod_cast hd
        have hx := hMaxLin (xb0 : ℝ) (xb1 : ℝ) ((D_XB : ℝ) * xB) (d.2 : ℝ) hxb0_le hxb1_ge
        have hy := hMaxNegLin (yb0 : ℝ) (yb1 : ℝ) ((D_XB : ℝ) * yB) (d.1 : ℝ) hyb0_le hyb1_ge
        linarith
      have hdd1 := hd_det d1 hcd1
      have hdd2 := hd_det d2 hcd2
      have hexp : ((D_XB : ℝ) * 256) * (xB * dy - yB * dx) =
          α1 * (((D_XB : ℝ) * xB) * (d1.2 : ℝ) - ((D_XB : ℝ) * yB) * (d1.1 : ℝ)) +
          α2 * (((D_XB : ℝ) * xB) * (d2.2 : ℝ) - ((D_XB : ℝ) * yB) * (d2.1 : ℝ)) := by
        rw [hdx, hdy]; ring
      have hlt : ((D_XB : ℝ) * 256) * (xB * dy - yB * dx) < 0 := by
        rw [hexp]
        exact hConv2Neg α1 α2 _ _ hα1 hα2 hα_sum hdd1 hdd2
      have hc_pos : 0 < (D_XB : ℝ) * 256 := by positivity
      have hpos_neg : 0 < ((D_XB : ℝ) * 256) * (-(xB * dy - yB * dx)) := by linarith
      have := (mul_pos_iff_of_pos_left hc_pos).mp hpos_neg
      linarith
    
    have hdet_kk : px * dy - py * dx < 0 := by
      have hc11 : (p1.1 : ℝ) * (d1.2 : ℝ) - (p1.2 : ℝ) * (d1.1 : ℝ) < 0 := by exact_mod_cast hdet11
      have hc12 : (p1.1 : ℝ) * (d2.2 : ℝ) - (p1.2 : ℝ) * (d2.1 : ℝ) < 0 := by exact_mod_cast hdet12
      have hc21 : (p2.1 : ℝ) * (d1.2 : ℝ) - (p2.2 : ℝ) * (d1.1 : ℝ) < 0 := by exact_mod_cast hdet21
      have hc22 : (p2.1 : ℝ) * (d2.2 : ℝ) - (p2.2 : ℝ) * (d2.1 : ℝ) < 0 := by exact_mod_cast hdet22
      have hc31 : (p3.1 : ℝ) * (d1.2 : ℝ) - (p3.2 : ℝ) * (d1.1 : ℝ) < 0 := by exact_mod_cast hdet31
      have hc32 : (p3.1 : ℝ) * (d2.2 : ℝ) - (p3.2 : ℝ) * (d2.1 : ℝ) < 0 := by exact_mod_cast hdet32
      let S1 : ℝ := w1 * ((p1.1 : ℝ) * (d1.2 : ℝ) - (p1.2 : ℝ) * (d1.1 : ℝ)) +
        w2 * ((p2.1 : ℝ) * (d1.2 : ℝ) - (p2.2 : ℝ) * (d1.1 : ℝ)) +
        w3 * ((p3.1 : ℝ) * (d1.2 : ℝ) - (p3.2 : ℝ) * (d1.1 : ℝ))
      let S2 : ℝ := w1 * ((p1.1 : ℝ) * (d2.2 : ℝ) - (p1.2 : ℝ) * (d2.1 : ℝ)) +
        w2 * ((p2.1 : ℝ) * (d2.2 : ℝ) - (p2.2 : ℝ) * (d2.1 : ℝ)) +
        w3 * ((p3.1 : ℝ) * (d2.2 : ℝ) - (p3.2 : ℝ) * (d2.1 : ℝ))
      have hS1 : S1 < 0 := hConv3Lt w1 w2 w3 _ _ _ 0 hw1 hw2 hw3 hw_sum hc11 hc21 hc31
      have hS2 : S2 < 0 := hConv3Lt w1 w2 w3 _ _ _ 0 hw1 hw2 hw3 hw_sum hc12 hc22 hc32
      have hexp : 2048 * 256 * (px * dy - py * dx) = α1 * S1 + α2 * S2 := by
        rw [hpx, hpy, hdx, hdy]; dsimp [S1, S2]; ring
      have hlt : 2048 * 256 * (px * dy - py * dx) < 0 := by
        rw [hexp]
        exact hConv2Neg α1 α2 S1 S2 hα1 hα2 hα_sum hS1 hS2
      linarith
    exact ⟨hr_lo, hr_hi, hdot_pos, hdet_bk, hdet_kk⟩

  
  have hTrigBoxSound : ∀ (j : ℕ), 765 ≤ j → j ≤ 890 →
      ∀ s ∈ Set.Icc ((j : ℝ) / 8) (((j : ℝ) + 1) / 8),
        let hb := hBoundsOfJ j;
        -256 ≤ hb.1 → hb.1 ≤ hb.2 → hb.2 ≤ 256 →
        let φ := -Real.pi - ω_bot * (s - 207 / 2);
        let xbyb := xbYbOfJ j;
        ((xbyb.1.1 : ℝ) / (D_XB : ℝ) ≤ (3 / 4 : ℝ) * Real.cos φ ∧
         (3 / 4 : ℝ) * Real.cos φ ≤ (xbyb.1.2 : ℝ) / (D_XB : ℝ)) ∧
        ((xbyb.2.1 : ℝ) / (D_XB : ℝ) ≤ (3 / 4 : ℝ) * Real.sin φ ∧
         (3 / 4 : ℝ) * Real.sin φ ≤ (xbyb.2.2 : ℝ) / (D_XB : ℝ)) := by
    intro j hj1 hj2 s hs hb hH_lo256 hH_lohi hH_hi256 φ xbyb
    let m := mOfJ j
    let h : ℝ := φ + (m : ℝ) * (Real.pi / 2)
    have hh_eq : h = (((m : ℤ) - 2 : ℤ) : ℝ) * (Real.pi / 2) - ω_bot * (s - 207 / 2) := by
      dsimp [h, φ]; push_cast; ring
    let na : ℤ := (j : ℤ) - 828
    let nb : ℤ := (j : ℤ) + 1 - 828
    have hs_na : (na : ℝ) / 8 ≤ s - 207 / 2 := by dsimp [na]; push_cast; linarith [hs.1]
    have hs_nb : s - 207 / 2 ≤ (nb : ℝ) / 8 := by dsimp [nb]; push_cast; linarith [hs.2]
    let prod_b_hi : ℤ := (if 0 < nb then 3078 else 3077) * nb
    let prod_a_lo : ℤ := (if 0 < na then 3077 else 3078) * na
    have hprod_hi : ω_bot * (s - 207 / 2) ≤ (prod_b_hi : ℝ) / 65536 := by
      have h1 : ω_bot * (s - 207 / 2) ≤ ω_bot * ((nb : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hs_nb (by linarith [hω_gt])
      dsimp [prod_b_hi]
      split_ifs with hnb
      · have hnb_r : (0 : ℝ) < (nb : ℝ) := by exact_mod_cast hnb
        have h2 : ω_bot * ((nb : ℝ) / 8) ≤ (3078 / 8192 : ℝ) * ((nb : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right (le_of_lt hω_lt) (by linarith)
        push_cast; linarith
      · have hnb_r : (nb : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hnb)
        have h2 : ω_bot * ((nb : ℝ) / 8) ≤ (3077 / 8192 : ℝ) * ((nb : ℝ) / 8) :=
          mul_le_mul_of_nonpos_right (le_of_lt hω_gt) (by linarith)
        push_cast; linarith
    have hprod_lo : (prod_a_lo : ℝ) / 65536 ≤ ω_bot * (s - 207 / 2) := by
      have h1 : ω_bot * ((na : ℝ) / 8) ≤ ω_bot * (s - 207 / 2) :=
        mul_le_mul_of_nonneg_left hs_na (by linarith [hω_gt])
      dsimp [prod_a_lo]
      split_ifs with hna
      · have hna_r : (0 : ℝ) < (na : ℝ) := by exact_mod_cast hna
        have h2 : (3077 / 8192 : ℝ) * ((na : ℝ) / 8) ≤ ω_bot * ((na : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right (le_of_lt hω_gt) (by linarith)
        push_cast; linarith
      · have hna_r : (na : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hna)
        have h2 : (3078 / 8192 : ℝ) * ((na : ℝ) / 8) ≤ ω_bot * ((na : ℝ) / 8) :=
          mul_le_mul_of_nonpos_right (le_of_lt hω_lt) (by linarith)
        push_cast; linarith
    let c_pi : ℤ := (m : ℤ) - 2
    let pi_lo : ℤ := if 0 ≤ c_pi then 25735 else 25736
    let pi_hi : ℤ := if 0 ≤ c_pi then 25736 else 25735
    have hcpi_lo : ((4 * c_pi * pi_lo : ℤ) : ℝ) / 65536 ≤ (c_pi : ℝ) * (Real.pi / 2) := by
      dsimp [pi_lo]
      split_ifs with hc
      · have hc_r : (0 : ℝ) ≤ (c_pi : ℝ) := by exact_mod_cast hc
        have h2 : (c_pi : ℝ) * (25735 / 16384 : ℝ) ≤ (c_pi : ℝ) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hpi_gt]) hc_r
        push_cast; linarith
      · have hc_r : (c_pi : ℝ) < 0 := by exact_mod_cast (not_le.mp hc)
        have h2 : (c_pi : ℝ) * (25736 / 16384 : ℝ) ≤ (c_pi : ℝ) * (Real.pi / 2) :=
          mul_le_mul_of_nonpos_left (by linarith [hpi_lt]) (le_of_lt hc_r)
        push_cast; linarith
    have hcpi_hi : (c_pi : ℝ) * (Real.pi / 2) ≤ ((4 * c_pi * pi_hi : ℤ) : ℝ) / 65536 := by
      dsimp [pi_hi]
      split_ifs with hc
      · have hc_r : (0 : ℝ) ≤ (c_pi : ℝ) := by exact_mod_cast hc
        have h2 : (c_pi : ℝ) * (Real.pi / 2) ≤ (c_pi : ℝ) * (25736 / 16384 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith [hpi_lt]) hc_r
        push_cast; linarith
      · have hc_r : (c_pi : ℝ) < 0 := by exact_mod_cast (not_le.mp hc)
        have h2 : (c_pi : ℝ) * (Real.pi / 2) ≤ (c_pi : ℝ) * (25735 / 16384 : ℝ) :=
          mul_le_mul_of_nonpos_left (by linarith [hpi_gt]) (le_of_lt hc_r)
        push_cast; linarith
    let h65536_lo : ℤ := 4 * c_pi * pi_lo - prod_b_hi
    let h65536_hi : ℤ := 4 * c_pi * pi_hi - prod_a_lo
    have hdiv_lo : 256 * hb.1 ≤ h65536_lo := by
      change 256 * (h65536_lo / 256) ≤ h65536_lo
      have hmod := Int.emod_nonneg h65536_lo (by norm_num : (256 : ℤ) ≠ 0)
      have hed := Int.mul_ediv_add_emod h65536_lo 256
      omega
    have hdiv_hi : h65536_hi ≤ 256 * hb.2 := by
      change h65536_hi ≤ 256 * (-((-h65536_hi) / 256))
      have hmod := Int.emod_nonneg (-h65536_hi) (by norm_num : (256 : ℤ) ≠ 0)
      have hed := Int.mul_ediv_add_emod (-h65536_hi) 256
      omega
    have hh_lo : (hb.1 : ℝ) / 256 ≤ h := by
      have hd_r : (256 : ℝ) * (hb.1 : ℝ) ≤ (h65536_lo : ℝ) := by exact_mod_cast hdiv_lo
      have h6_eq : (h65536_lo : ℝ) = ((4 * c_pi * pi_lo : ℤ) : ℝ) - (prod_b_hi : ℝ) := by
        dsimp [h65536_lo]; push_cast; ring
      rw [hh_eq]
      change (hb.1 : ℝ) / 256 ≤ (c_pi : ℝ) * (Real.pi / 2) - ω_bot * (s - 207 / 2)
      linarith
    have hh_hi : h ≤ (hb.2 : ℝ) / 256 := by
      have hd_r : (h65536_hi : ℝ) ≤ (256 : ℝ) * (hb.2 : ℝ) := by exact_mod_cast hdiv_hi
      have h6_eq : (h65536_hi : ℝ) = ((4 * c_pi * pi_hi : ℤ) : ℝ) - (prod_a_lo : ℝ) := by
        dsimp [h65536_hi]; push_cast; ring
      rw [hh_eq]
      change (c_pi : ℝ) * (Real.pi / 2) - ω_bot * (s - 207 / 2) ≤ (hb.2 : ℝ) / 256
      linarith
    have hHlo_r : (-1 : ℝ) ≤ (hb.1 : ℝ) / 256 := by
      have : (-256 : ℝ) ≤ (hb.1 : ℝ) := by exact_mod_cast hH_lo256
      linarith
    have hHhi_r : (hb.2 : ℝ) / 256 ≤ 1 := by
      have : (hb.2 : ℝ) ≤ 256 := by exact_mod_cast hH_hi256
      linarith
    
    have hsin_h_lo : (sinLoInt hb.1 : ℝ) / (D_TRIG : ℝ) ≤ Real.sin h := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hpi_gt]) (by linarith [hpi_gt]) hh_lo
      have ht := (hTaylorSin ((hb.1 : ℝ) / 256) hHlo_r (by linarith)).1
      have heq : (sinLoInt hb.1 : ℝ) / (D_TRIG : ℝ) =
          ((hb.1 : ℝ) / 256) - ((hb.1 : ℝ) / 256) ^ 3 / 6 - ((hb.1 : ℝ) / 256) ^ 4 / 120 := by
        dsimp [sinLoInt, D_TRIG]; push_cast; ring
      linarith
    have hsin_h_hi : Real.sin h ≤ (sinHiInt hb.2 : ℝ) / (D_TRIG : ℝ) := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hpi_gt]) (by linarith [hpi_gt]) hh_hi
      have ht := (hTaylorSin ((hb.2 : ℝ) / 256) (by linarith) hHhi_r).2
      have heq : (sinHiInt hb.2 : ℝ) / (D_TRIG : ℝ) =
          ((hb.2 : ℝ) / 256) - ((hb.2 : ℝ) / 256) ^ 3 / 6 + ((hb.2 : ℝ) / 256) ^ 4 / 120 := by
        dsimp [sinHiInt, D_TRIG]; push_cast; ring
      linarith
    
    let A : ℤ := if 0 ≤ hb.1 then hb.1 else if hb.2 ≤ 0 then -hb.2 else 0
    let B : ℤ := max (-hb.1) hb.2
    have hA_nn : 0 ≤ (A : ℝ) / 256 := by
      dsimp [A]; split_ifs with h1 h2
      · have : (0 : ℝ) ≤ (hb.1 : ℝ) := by exact_mod_cast h1
        linarith
      · have : (hb.2 : ℝ) ≤ 0 := by exact_mod_cast h2
        push_cast; linarith
      · norm_num
    have hA_le_abs : (A : ℝ) / 256 ≤ |h| := by
      dsimp [A]; split_ifs with h1 h2
      · exact le_trans hh_lo (le_abs_self h)
      · have hnh : -((hb.2 : ℝ) / 256) ≤ -h := by linarith
        have hcast : ((-hb.2 : ℤ) : ℝ) / 256 = -((hb.2 : ℝ) / 256) := by push_cast; ring
        rw [hcast]
        exact le_trans hnh (neg_le_abs h)
      · simp
    have habs_le_B : |h| ≤ (B : ℝ) / 256 := by
      have hB1 : -(hb.1 : ℝ) ≤ (B : ℝ) := by
        dsimp [B]; exact_mod_cast le_max_left (-hb.1) hb.2
      have hB2 : (hb.2 : ℝ) ≤ (B : ℝ) := by
        dsimp [B]; exact_mod_cast le_max_right (-hb.1) hb.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hB_le_1 : (B : ℝ) / 256 ≤ 1 := by
      have hB : B ≤ 256 := max_le (by omega) hH_hi256
      have : (B : ℝ) ≤ 256 := by exact_mod_cast hB
      linarith
    have hcos_h_lo : (cosLoInt B : ℝ) / (D_TRIG : ℝ) ≤ Real.cos h := by
      rw [← Real.cos_abs h]
      have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg h)
        (by linarith [hB_le_1, hpi_gt]) habs_le_B
      have ht := Real.one_sub_sq_div_two_le_cos (x := (B : ℝ) / 256)
      have heq : (cosLoInt B : ℝ) / (D_TRIG : ℝ) = 1 - ((B : ℝ) / 256) ^ 2 / 2 := by
        dsimp [cosLoInt, D_TRIG]; push_cast; ring
      linarith
    have hcos_h_hi : Real.cos h ≤ (cosHiInt A : ℝ) / (D_TRIG : ℝ) := by
      rw [← Real.cos_abs h]
      have hmono := Real.cos_le_cos_of_nonneg_of_le_pi hA_nn
        (by linarith [hB_le_1, habs_le_B, hpi_gt]) hA_le_abs
      have ht := hTaylorCosHi ((A : ℝ) / 256)
      have hc1 := Real.cos_le_one ((A : ℝ) / 256)
      have hmin_r : (cosHiInt A : ℝ) / (D_TRIG : ℝ) =
          min 1 (1 - ((A : ℝ) / 256) ^ 2 / 2 + ((A : ℝ) / 256) ^ 4 / 24) := by
        have hD_pos : (0 : ℝ) < (D_TRIG : ℝ) := by dsimp [D_TRIG]; positivity
        dsimp [cosHiInt]
        push_cast
        rw [← min_div_div_right (le_of_lt hD_pos)]
        congr 1
        · dsimp [D_TRIG]; push_cast; norm_num
        · dsimp [D_TRIG]; push_cast; ring
      rw [hmin_r]
      exact le_trans hmono (le_min hc1 ht)
    
    have hφ_shift : φ = h - (m : ℝ) * (Real.pi / 2) := by dsimp [h]; ring
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
      dsimp [m, mOfJ]
      split_ifs <;> simp
    have hscale_xb : ∀ (c : ℤ), ((3 * c : ℤ) : ℝ) / (D_XB : ℝ) =
        (3 / 4 : ℝ) * ((c : ℝ) / (D_TRIG : ℝ)) := by
      intro c; dsimp [D_XB]; push_cast; ring
    have hxbyb_eq : xbyb =
        let m' := m
        if m' = 0 ∨ m' = 4 then ((3 * cosLoInt B, 3 * cosHiInt A), (3 * sinLoInt hb.1, 3 * sinHiInt hb.2))
        else if m' = 1 then ((3 * sinLoInt hb.1, 3 * sinHiInt hb.2), (3 * (-cosHiInt A), 3 * (-cosLoInt B)))
        else if m' = 2 then ((3 * (-cosHiInt A), 3 * (-cosLoInt B)), (3 * (-sinHiInt hb.2), 3 * (-sinLoInt hb.1)))
        else ((3 * (-sinHiInt hb.2), 3 * (-sinLoInt hb.1)), (3 * cosLoInt B, 3 * cosHiInt A)) := by
      rcases hm_cases with hm | hm | hm | hm | hm <;>
        simp [xbyb, xbYbOfJ, hb, A, B, m, hm]
    rw [hxbyb_eq]
    rcases hm_cases with hm | hm | hm | hm | hm
    · 
      have hφ0 : φ = h := by rw [hφ_shift, hm]; simp
      simp only [hm, true_or, ↓reduceIte, hφ0, hscale_xb]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · 
      have hcos1 : Real.cos φ = Real.sin h := by
        rw [hφ_shift, hm]; push_cast
        rw [one_mul, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hsin1 : Real.sin φ = -Real.cos h := by
        rw [hφ_shift, hm]; push_cast
        rw [one_mul, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hm1_if : (1 = 0 ∨ 1 = 4) ↔ False := by decide
      simp only [hm, hm1_if, ↓reduceIte, hcos1, hsin1, hscale_xb]
      have hn1 : ((-cosHiInt A : ℤ) : ℝ) / (D_TRIG : ℝ) = -((cosHiInt A : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      have hn2 : ((-cosLoInt B : ℤ) : ℝ) / (D_TRIG : ℝ) = -((cosLoInt B : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      rw [hn1, hn2]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · 
      have hφ2 : φ = h - Real.pi := by rw [hφ_shift, hm]; push_cast; ring
      have hcos2 : Real.cos φ = -Real.cos h := by
        rw [hφ2, Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
      have hsin2 : Real.sin φ = -Real.sin h := by
        rw [hφ2, Real.sin_sub, Real.cos_pi, Real.sin_pi]; ring
      have hm2_if : (2 = 0 ∨ 2 = 4) ↔ False := by decide
      have hm2_1 : (2 = 1) ↔ False := by decide
      simp only [hm, hm2_if, hm2_1, ↓reduceIte, hcos2, hsin2, hscale_xb]
      have hn1 : ((-cosHiInt A : ℤ) : ℝ) / (D_TRIG : ℝ) = -((cosHiInt A : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      have hn2 : ((-cosLoInt B : ℤ) : ℝ) / (D_TRIG : ℝ) = -((cosLoInt B : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      have hn3 : ((-sinHiInt hb.2 : ℤ) : ℝ) / (D_TRIG : ℝ) = -((sinHiInt hb.2 : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      have hn4 : ((-sinLoInt hb.1 : ℤ) : ℝ) / (D_TRIG : ℝ) = -((sinLoInt hb.1 : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      rw [hn1, hn2, hn3, hn4]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · 
      have hφ3 : φ = (h + Real.pi / 2) - 2 * Real.pi := by rw [hφ_shift, hm]; push_cast; ring
      have hcos3 : Real.cos φ = -Real.sin h := by
        rw [hφ3, Real.cos_sub_two_pi, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hsin3 : Real.sin φ = Real.cos h := by
        rw [hφ3, Real.sin_sub_two_pi, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hm3_if : (3 = 0 ∨ 3 = 4) ↔ False := by decide
      have hm3_1 : (3 = 1) ↔ False := by decide
      have hm3_2 : (3 = 2) ↔ False := by decide
      simp only [hm, hm3_if, hm3_1, hm3_2, ↓reduceIte, hcos3, hsin3, hscale_xb]
      have hn1 : ((-sinHiInt hb.2 : ℤ) : ℝ) / (D_TRIG : ℝ) = -((sinHiInt hb.2 : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      have hn2 : ((-sinLoInt hb.1 : ℤ) : ℝ) / (D_TRIG : ℝ) = -((sinLoInt hb.1 : ℝ) / (D_TRIG : ℝ)) := by
        push_cast; ring
      rw [hn1, hn2]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · 
      have hφ4 : φ = h - 2 * Real.pi := by rw [hφ_shift, hm]; push_cast; ring
      have hcos4 : Real.cos φ = Real.cos h := by rw [hφ4, Real.cos_sub_two_pi]
      have hsin4 : Real.sin φ = Real.sin h := by rw [hφ4, Real.sin_sub_two_pi]
      simp only [hm, or_true, ↓reduceIte, hcos4, hsin4, hscale_xb]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

  
  
  
  intro xK yK zK
  have hQ95 : frame6BandSumQ256.getD 95 (0, 0, 0) = (192, -1, 12) := rfl
  have hQ96 : frame6BandSumQ256.getD 96 (0, 0, 0) = (192, -32, 12) := rfl
  have hQ111 : frame6BandSumQ256.getD 111 (0, 0, 0) = (192, 20, 12) := rfl
  have hQ112 : frame6BandSumQ256.getD 112 (0, 0, 0) = (192, 1, 12) := rfl

  have hyK_left : yK (95 + f6IsoEps) < 0 := by
    have hm_mem : (95 + f6IsoEps : ℝ) ∈ Set.Icc ((95 : ℝ) + ε_r) ((95 : ℝ) + 1 - ε_r) := by
      unfold f6IsoEps; dsimp [ε_r]; constructor <;> norm_num
    have h95 := ((hRegimeEdge 95 (by omega) (by omega) (95 + f6IsoEps) hm_mem) 1).1
    change coordK 1 (95 + f6IsoEps) < 0
    rw [h95, hVGetD 95, hVGetD 96, hQ95, hQ96]
    unfold q256ToR3 f6IsoEps
    rw [hmk1, hmk1]
    norm_num

  have hyK_right : 0 < yK (112 - f6IsoEps) := by
    have hm_mem : (112 - f6IsoEps : ℝ) ∈ Set.Icc ((111 : ℝ) + ε_r) ((111 : ℝ) + 1 - ε_r) := by
      unfold f6IsoEps; dsimp [ε_r]; constructor <;> norm_num
    have h111 := ((hRegimeEdge 111 (by omega) (by omega) (112 - f6IsoEps) hm_mem) 1).1
    change 0 < coordK 1 (112 - f6IsoEps)
    rw [h111, hVGetD 111, hVGetD 112, hQ111, hQ112]
    unfold q256ToR3 f6IsoEps
    rw [hmk1, hmk1]
    norm_num

  refine ⟨hyK_left, hyK_right, ?_⟩
  intro s hs xB yB
  change coordK 2 s = 12 / 256 ∧
    1 / 2 < coordK 0 s ^ 2 + coordK 1 s ^ 2 ∧
    coordK 0 s ^ 2 + coordK 1 s ^ 2 < 5 / 8 ∧
    1 / 2 < xB * coordK 0 s + yB * coordK 1 s ∧
    xB * deriv (coordK 1) s - yB * deriv (coordK 0) s < 0 ∧
    coordK 0 s * deriv (coordK 1) s - coordK 1 s * deriv (coordK 0) s < 0

  rcases lt_or_ge s (765 / 8) with hs_left | hs_ge765
  · 
    have hs_edge : s ∈ Set.Icc ((95 : ℝ) + ε_r) ((95 : ℝ) + 1 - ε_r) := by
      unfold f6IsoEps at hs; dsimp [ε_r]
      exact ⟨by linarith [hs.1], by linarith [hs_left]⟩
    have hE := hRegimeEdge 95 (by omega) (by omega) s hs_edge
    have h0 := hE 0
    have h1 := hE 1
    have h2 := hE 2
    rw [hVGetD 95, hVGetD 96, hQ95, hQ96] at h0 h1 h2
    unfold q256ToR3 at h0 h1 h2
    rw [hmk0, hmk0] at h0
    rw [hmk1, hmk1] at h1
    rw [hmk2, hmk2] at h2
    have hxK_s : coordK 0 s = 3 / 4 := by rw [h0.1]; push_cast; ring
    have hdxK_s : deriv (coordK 0) s = 0 := by rw [h0.2]; push_cast; ring
    have hyK_s : coordK 1 s = -1 / 256 - (31 / 256) * (s - 95) := by rw [h1.1]; push_cast; ring
    have hdyK_s : deriv (coordK 1) s = -31 / 256 := by rw [h1.2]; push_cast; ring
    have hzK_s : coordK 2 s = 12 / 256 := by rw [h2.1]; push_cast; ring
    obtain ⟨hcos, hsin⟩ := hNeckLeft s ⟨hs.1, le_of_lt hs_left⟩
    have hxB_ge : 147 / 200 ≤ xB := by dsimp [xB]; linarith
    have hyB_neg : yB < 0 := by dsimp [yB]; linarith
    have hs_lo : 95 + 1 / 4096 ≤ s := by unfold f6IsoEps at hs; linarith [hs.1]
    have hyk_neg : coordK 1 s < 0 := by rw [hyK_s]; linarith
    have hyk_ge : -163 / 2048 ≤ coordK 1 s := by rw [hyK_s]; linarith
    have hyk_sq_pos : 0 < coordK 1 s ^ 2 := sq_pos_of_neg hyk_neg
    have hyk_sq_le : coordK 1 s ^ 2 ≤ (163 / 2048 : ℝ) ^ 2 := by
      have habs : |coordK 1 s| ≤ 163 / 2048 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc coordK 1 s ^ 2 = |coordK 1 s| ^ 2 := (sq_abs _).symm
        _ ≤ (163 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hyByk_pos : 0 < yB * coordK 1 s := mul_pos_of_neg_of_neg hyB_neg hyk_neg
    rw [hzK_s, hxK_s, hdxK_s, hdyK_s]
    refine ⟨rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  · rcases lt_or_ge (891 / 8) s with hs_right | hs_le891
    · 
      have hs_edge : s ∈ Set.Icc ((111 : ℝ) + ε_r) ((111 : ℝ) + 1 - ε_r) := by
        unfold f6IsoEps at hs; dsimp [ε_r]
        exact ⟨by linarith [hs_right], by linarith [hs.2]⟩
      have hE := hRegimeEdge 111 (by omega) (by omega) s hs_edge
      have h0 := hE 0
      have h1 := hE 1
      have h2 := hE 2
      rw [hVGetD 111, hVGetD 112, hQ111, hQ112] at h0 h1 h2
      unfold q256ToR3 at h0 h1 h2
      rw [hmk0, hmk0] at h0
      rw [hmk1, hmk1] at h1
      rw [hmk2, hmk2] at h2
      have hxK_s : coordK 0 s = 3 / 4 := by rw [h0.1]; push_cast; ring
      have hdxK_s : deriv (coordK 0) s = 0 := by rw [h0.2]; push_cast; ring
      have hyK_s : coordK 1 s = 20 / 256 - (19 / 256) * (s - 111) := by rw [h1.1]; push_cast; ring
      have hdyK_s : deriv (coordK 1) s = -19 / 256 := by rw [h1.2]; push_cast; ring
      have hzK_s : coordK 2 s = 12 / 256 := by rw [h2.1]; push_cast; ring
      obtain ⟨hcos, hsin⟩ := hNeckRight s ⟨le_of_lt hs_right, hs.2⟩
      have hxB_ge : 147 / 200 ≤ xB := by dsimp [xB]; linarith
      have hyB_pos : 0 < yB := by dsimp [yB]; linarith
      have hs_hi : s ≤ 112 - 1 / 4096 := by unfold f6IsoEps at hs; linarith [hs.2]
      have hyk_pos : 0 < coordK 1 s := by rw [hyK_s]; linarith
      have hyk_le : coordK 1 s ≤ 103 / 2048 := by rw [hyK_s]; linarith
      have hyk_sq_pos : 0 < coordK 1 s ^ 2 := sq_pos_of_pos hyk_pos
      have hyk_sq_le : coordK 1 s ^ 2 ≤ (103 / 2048 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hyk_pos) hyk_le 2
      have hyByk_pos : 0 < yB * coordK 1 s := mul_pos hyB_pos hyk_pos
      rw [hzK_s, hxK_s, hdxK_s, hdyK_s]
      refine ⟨rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩

    · 
      let kf : ℤ := Int.floor (8 * s)
      have hkf_lo : (765 : ℤ) ≤ kf := Int.le_floor.mpr (by push_cast; linarith)
      have hkf_hi : kf ≤ 891 := by
        have hlt : (kf : ℝ) ≤ 8 * s := Int.floor_le (8 * s)
        have : (kf : ℝ) < 892 := by linarith
        exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast this)
      let j : ℕ := min 890 kf.toNat
      have hj_lo : 765 ≤ j := by dsimp [j]; omega
      have hj_hi : j ≤ 890 := Nat.min_le_left 890 kf.toNat
      have hs_win : s ∈ Set.Icc ((j : ℝ) / 8) (((j : ℝ) + 1) / 8) := by
        rcases le_or_gt kf 890 with hle890 | hgt890
        · have hj_eq : j = kf.toNat := Nat.min_eq_right (by omega)
          have hkf_nat : ((kf.toNat : ℕ) : ℝ) = (kf : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [hj_eq, hkf_nat]
          exact ⟨by linarith [Int.floor_le (8 * s)],
            by linarith [Int.lt_floor_add_one (8 * s)]⟩
        · have hkf891 : kf = 891 := by omega
          have hj890 : j = 890 := Nat.min_eq_left (by omega)
          have hfl_le : (kf : ℝ) ≤ 8 * s := Int.floor_le (8 * s)
          rw [hkf891] at hfl_le
          norm_num at hfl_le
          rw [hj890]
          push_cast
          exact ⟨by linarith, by linarith⟩
      have hWinOk : checkWin j = true := by
        have hmem : j - 765 ∈ List.range 126 := List.mem_range.mpr (by omega)
        have hall := List.all_eq_true.mp hAll126 (j - 765) hmem
        have heq : 765 + (j - 765) = j := by omega
        rwa [heq] at hall
      have hWinUnp := hWinOk
      dsimp only [checkWin] at hWinUnp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hWinUnp
      rcases hWinUnp with ⟨⟨⟨⟨⟨⟨⟨hH1, hH2⟩, hH3⟩, hcp1⟩, hcp2⟩, hcp3⟩, hcd1⟩, hcd2⟩
      have hPhiEq : φ_B s = -Real.pi - ω_bot * (s - 207 / 2) := hPhiBot s ⟨hs_ge765, hs_le891⟩
      have hTB := hTrigBoxSound j hj_lo hj_hi s hs_win hH1 hH2 hH3
      have hxB_lo : ((xbYbOfJ j).1.1 : ℝ) / (D_XB : ℝ) ≤ xB := by
        dsimp [xB]; rw [hPhiEq]; exact hTB.1.1
      have hxB_hi : xB ≤ ((xbYbOfJ j).1.2 : ℝ) / (D_XB : ℝ) := by
        dsimp [xB]; rw [hPhiEq]; exact hTB.1.2
      have hyB_lo : ((xbYbOfJ j).2.1 : ℝ) / (D_XB : ℝ) ≤ yB := by
        dsimp [yB]; rw [hPhiEq]; exact hTB.2.1
      have hyB_hi : yB ≤ ((xbYbOfJ j).2.2 : ℝ) / (D_XB : ℝ) := by
        dsimp [yB]; rw [hPhiEq]; exact hTB.2.2

      by_cases hrem : 1 ≤ j % 8 ∧ j % 8 ≤ 6
      · 
        let me : ℕ := j / 8
        have hdiv_eq : 8 * me + j % 8 = j := Nat.div_add_mod j 8
        have hme_lo : 95 ≤ me := by omega
        have hme_hi : me ≤ 111 := by omega
        have hs_edge : s ∈ Set.Icc ((me : ℝ) + ε_r) ((me : ℝ) + 1 - ε_r) := by
          have hj_r : (j : ℝ) = 8 * (me : ℝ) + ((j % 8 : ℕ) : ℝ) := by exact_mod_cast hdiv_eq.symm
          have hr1 : (1 : ℝ) ≤ ((j % 8 : ℕ) : ℝ) := by exact_mod_cast hrem.1
          have hr6 : ((j % 8 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hrem.2
          dsimp [ε_r]
          exact ⟨by linarith [hs_win.1], by linarith [hs_win.2]⟩
        have hE := hRegimeEdge me (by omega) (by omega) s hs_edge
        have hz0 : (L_poly.getD me 0) 2 = 12 / 256 := hZ18 me hme_lo (by omega)
        have hz1 : (L_poly.getD (me + 1) 0) 2 = 12 / 256 := hZ18 (me + 1) (by omega) (by omega)
        have hzK_eq : coordK 2 s = 12 / 256 := by
          rw [(hE 2).1, hz0, hz1]; ring
        have hpd : ptsDirsOfJ j =
            let q0 := frame6BandSumQ256.getD me (0, 0, 0)
            let q1 := frame6BandSumQ256.getD (me + 1) (0, 0, 0)
            let dx : ℤ := q1.1 - q0.1
            let dy : ℤ := q1.2.1 - q0.2.1
            let rz : ℤ := (j : ℤ) - 8 * (me : ℤ)
            (((8 * q0.1 + rz * dx, 8 * q0.2.1 + rz * dy),
              (8 * q0.1 + (rz + 1) * dx, 8 * q0.2.1 + (rz + 1) * dy),
              (8 * q0.1 + (rz + 1) * dx, 8 * q0.2.1 + (rz + 1) * dy)),
             ((dx, dy), (dx, dy))) := by
          dsimp [ptsDirsOfJ, me]
          have hb : (decide (1 ≤ j % 8) && decide (j % 8 ≤ 6)) = true := by
            simp [hrem.1, hrem.2]
          simp only [hb, ↓reduceIte]
        let β : ℝ := 8 * s - (j : ℝ)
        have hβ0 : 0 ≤ β := by dsimp [β]; linarith [hs_win.1]
        have hβ1 : β ≤ 1 := by dsimp [β]; linarith [hs_win.2]
        have hpx_eq : coordK 0 s =
            (1 - β) * (((ptsDirsOfJ j).1.1.1 : ℝ) / 2048) +
            β * (((ptsDirsOfJ j).1.2.1.1 : ℝ) / 2048) +
            0 * (((ptsDirsOfJ j).1.2.2.1 : ℝ) / 2048) := by
          rw [(hE 0).1, hVGetD me, hVGetD (me + 1), hpd]
          unfold q256ToR3
          rw [hmk0, hmk0]
          dsimp [β]
          push_cast
          ring
        have hpy_eq : coordK 1 s =
            (1 - β) * (((ptsDirsOfJ j).1.1.2 : ℝ) / 2048) +
            β * (((ptsDirsOfJ j).1.2.1.2 : ℝ) / 2048) +
            0 * (((ptsDirsOfJ j).1.2.2.2 : ℝ) / 2048) := by
          rw [(hE 1).1, hVGetD me, hVGetD (me + 1), hpd]
          unfold q256ToR3
          rw [hmk1, hmk1]
          dsimp [β]
          push_cast
          ring
        have hdx_eq : deriv (coordK 0) s =
            1 * (((ptsDirsOfJ j).2.1.1 : ℝ) / 256) +
            0 * (((ptsDirsOfJ j).2.2.1 : ℝ) / 256) := by
          rw [(hE 0).2, hVGetD me, hVGetD (me + 1), hpd]
          unfold q256ToR3
          rw [hmk0, hmk0]
          push_cast
          ring
        have hdy_eq : deriv (coordK 1) s =
            1 * (((ptsDirsOfJ j).2.1.2 : ℝ) / 256) +
            0 * (((ptsDirsOfJ j).2.2.2 : ℝ) / 256) := by
          rw [(hE 1).2, hVGetD me, hVGetD (me + 1), hpd]
          unfold q256ToR3
          rw [hmk1, hmk1]
          push_cast
          ring
        exact ⟨hzK_eq, hHullSound
          (xbYbOfJ j).1.1 (xbYbOfJ j).1.2 (xbYbOfJ j).2.1 (xbYbOfJ j).2.2
          (ptsDirsOfJ j).1.1 (ptsDirsOfJ j).1.2.1 (ptsDirsOfJ j).1.2.2
          (ptsDirsOfJ j).2.1 (ptsDirsOfJ j).2.2
          xB yB (coordK 0 s) (coordK 1 s) (deriv (coordK 0) s) (deriv (coordK 1) s)
          (1 - β) β 0 1 0
          hcp1 hcp2 hcp3 hcd1 hcd2 hxB_lo hxB_hi hyB_lo hyB_hi
          (by linarith) hβ0 le_rfl (by ring) zero_le_one le_rfl (by ring)
          hpx_eq hpy_eq hdx_eq hdy_eq⟩
      · 
        let kv : ℕ := (j + 4) / 8
        have hkv_lo : 96 ≤ kv := by omega
        have hkv_hi : kv ≤ 111 := by omega
        have hs_cor : s ∈ Set.Icc ((kv : ℝ) - 1 / 8) ((kv : ℝ) + 1 / 8) := by
          have hrem07 : j = 8 * kv ∨ j + 1 = 8 * kv := by omega
          rcases hrem07 with hj0 | hj7
          · have hj_r : (j : ℝ) = 8 * (kv : ℝ) := by exact_mod_cast hj0
            exact ⟨by linarith [hs_win.1], by linarith [hs_win.2]⟩
          · have hj_r : (j : ℝ) + 1 = 8 * (kv : ℝ) := by exact_mod_cast hj7
            exact ⟨by linarith [hs_win.1], by linarith [hs_win.2]⟩
        obtain ⟨w1, w2, w3, α1, α2, hw1, hw2, hw3, hw_sum, hα1, hα2, hα_sum, hC⟩ :=
          hRegimeCorner kv (by omega) (by omega) s hs_cor
        have hzp : (L_poly.getD (kv - 1) 0) 2 = 12 / 256 := hZ18 (kv - 1) (by omega) (by omega)
        have hzc : (L_poly.getD kv 0) 2 = 12 / 256 := hZ18 kv (by omega) (by omega)
        have hzn : (L_poly.getD (kv + 1) 0) 2 = 12 / 256 := hZ18 (kv + 1) (by omega) (by omega)
        have hzK_eq : coordK 2 s = 12 / 256 := by
          have h2 := (hC 2).1
          change coordK 2 s =
            w1 * ((L_poly.getD kv 0) 2 - (1 / 8) * ((L_poly.getD kv 0) 2 - (L_poly.getD (kv - 1) 0) 2)) +
            w2 * (L_poly.getD kv 0) 2 +
            w3 * ((L_poly.getD kv 0) 2 + (1 / 8) * ((L_poly.getD (kv + 1) 0) 2 - (L_poly.getD kv 0) 2)) at h2
          rw [h2, hzp, hzc, hzn]
          linear_combination (12 / 256 : ℝ) * hw_sum
        have hpd : ptsDirsOfJ j =
            let qp := frame6BandSumQ256.getD (kv - 1) (0, 0, 0)
            let qc := frame6BandSumQ256.getD kv (0, 0, 0)
            let qn := frame6BandSumQ256.getD (kv + 1) (0, 0, 0)
            let din : ℤ × ℤ := (qc.1 - qp.1, qc.2.1 - qp.2.1)
            let dout : ℤ × ℤ := (qn.1 - qc.1, qn.2.1 - qc.2.1)
            (((8 * qc.1 - din.1, 8 * qc.2.1 - din.2),
              (8 * qc.1, 8 * qc.2.1),
              (8 * qc.1 + dout.1, 8 * qc.2.1 + dout.2)),
             (din, dout)) := by
          dsimp [ptsDirsOfJ, kv]
          have hb : (decide (1 ≤ j % 8) && decide (j % 8 ≤ 6)) = false := by
            by_contra htrue
            simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at htrue
            exact hrem htrue
          rw [hb]
          rfl
        have hpx_eq : coordK 0 s =
            w1 * (((ptsDirsOfJ j).1.1.1 : ℝ) / 2048) +
            w2 * (((ptsDirsOfJ j).1.2.1.1 : ℝ) / 2048) +
            w3 * (((ptsDirsOfJ j).1.2.2.1 : ℝ) / 2048) := by
          have h0 := (hC 0).1
          change coordK 0 s =
            w1 * ((L_poly.getD kv 0) 0 - (1 / 8) * ((L_poly.getD kv 0) 0 - (L_poly.getD (kv - 1) 0) 0)) +
            w2 * (L_poly.getD kv 0) 0 +
            w3 * ((L_poly.getD kv 0) 0 + (1 / 8) * ((L_poly.getD (kv + 1) 0) 0 - (L_poly.getD kv 0) 0)) at h0
          rw [h0, hVGetD (kv - 1), hVGetD kv, hVGetD (kv + 1), hpd]
          unfold q256ToR3
          rw [hmk0, hmk0, hmk0]
          push_cast
          ring
        have hpy_eq : coordK 1 s =
            w1 * (((ptsDirsOfJ j).1.1.2 : ℝ) / 2048) +
            w2 * (((ptsDirsOfJ j).1.2.1.2 : ℝ) / 2048) +
            w3 * (((ptsDirsOfJ j).1.2.2.2 : ℝ) / 2048) := by
          have h1 := (hC 1).1
          change coordK 1 s =
            w1 * ((L_poly.getD kv 0) 1 - (1 / 8) * ((L_poly.getD kv 0) 1 - (L_poly.getD (kv - 1) 0) 1)) +
            w2 * (L_poly.getD kv 0) 1 +
            w3 * ((L_poly.getD kv 0) 1 + (1 / 8) * ((L_poly.getD (kv + 1) 0) 1 - (L_poly.getD kv 0) 1)) at h1
          rw [h1, hVGetD (kv - 1), hVGetD kv, hVGetD (kv + 1), hpd]
          unfold q256ToR3
          rw [hmk1, hmk1, hmk1]
          push_cast
          ring
        have hdx_eq : deriv (coordK 0) s =
            α1 * (((ptsDirsOfJ j).2.1.1 : ℝ) / 256) +
            α2 * (((ptsDirsOfJ j).2.2.1 : ℝ) / 256) := by
          have h0 := (hC 0).2
          change deriv (coordK 0) s =
            α1 * ((L_poly.getD kv 0) 0 - (L_poly.getD (kv - 1) 0) 0) +
            α2 * ((L_poly.getD (kv + 1) 0) 0 - (L_poly.getD kv 0) 0) at h0
          rw [h0, hVGetD (kv - 1), hVGetD kv, hVGetD (kv + 1), hpd]
          unfold q256ToR3
          rw [hmk0, hmk0, hmk0]
          push_cast
          ring
        have hdy_eq : deriv (coordK 1) s =
            α1 * (((ptsDirsOfJ j).2.1.2 : ℝ) / 256) +
            α2 * (((ptsDirsOfJ j).2.2.2 : ℝ) / 256) := by
          have h1 := (hC 1).2
          change deriv (coordK 1) s =
            α1 * ((L_poly.getD kv 0) 1 - (L_poly.getD (kv - 1) 0) 1) +
            α2 * ((L_poly.getD (kv + 1) 0) 1 - (L_poly.getD kv 0) 1) at h1
          rw [h1, hVGetD (kv - 1), hVGetD kv, hVGetD (kv + 1), hpd]
          unfold q256ToR3
          rw [hmk1, hmk1, hmk1]
          push_cast
          ring
        exact ⟨hzK_eq, hHullSound
          (xbYbOfJ j).1.1 (xbYbOfJ j).1.2 (xbYbOfJ j).2.1 (xbYbOfJ j).2.2
          (ptsDirsOfJ j).1.1 (ptsDirsOfJ j).1.2.1 (ptsDirsOfJ j).1.2.2
          (ptsDirsOfJ j).2.1 (ptsDirsOfJ j).2.2
          xB yB (coordK 0 s) (coordK 1 s) (deriv (coordK 0) s) (deriv (coordK 1) s)
          w1 w2 w3 α1 α2
          hcp1 hcp2 hcp3 hcd1 hcd2 hxB_lo hxB_hi hyB_lo hyB_hi
          hw1 hw2 hw3 hw_sum hα1 hα2 hα_sum
          hpx_eq hpy_eq hdx_eq hdy_eq⟩


theorem planar_clockwise_homotopy_injOn (a b : ℝ) (hab : a < b)
    (φ xL yL : ℝ → ℝ)
    (hPhiA : φ a < 0)
    (hPhiB : -2 * Real.pi < φ b)
    (hyA : yL a < 0)
    (hyB : 0 < yL b)
    (hDiff : ∀ s ∈ Set.Icc a b,
      DifferentiableAt ℝ φ s ∧ DifferentiableAt ℝ xL s ∧ DifferentiableAt ℝ yL s)
    (hDot : ∀ s ∈ Set.Icc a b, 0 < Real.cos (φ s) * xL s + Real.sin (φ s) * yL s)
    (hDet : ∀ s ∈ Set.Icc a b, xL s * deriv yL s - yL s * deriv xL s < 0) :
    Set.InjOn (fun s => (xL s, yL s)) (Set.Icc a b) :=
by
  let I : Set ℝ := Set.Icc a b
  have ha_mem : a ∈ I := ⟨le_rfl, le_of_lt hab⟩
  have hb_mem : b ∈ I := ⟨le_of_lt hab, le_rfl⟩
  let U : ℝ → ℝ := fun s => Real.cos (φ s) * xL s + Real.sin (φ s) * yL s
  let V : ℝ → ℝ := fun s => Real.cos (φ s) * yL s - Real.sin (φ s) * xL s
  let Φ : ℝ → ℝ := fun s => φ s + Real.arctan (V s / U s)
  let ρ : ℝ → ℝ := fun s => U s * Real.sqrt (1 + (V s / U s) ^ 2)
  have hUV_norm : ∀ s : ℝ, U s ^ 2 + V s ^ 2 = xL s ^ 2 + yL s ^ 2 := by
    intro s
    dsimp [U, V]
    linear_combination (xL s ^ 2 + yL s ^ 2) * Real.cos_sq_add_sin_sq (φ s)
  have hU_pos : ∀ s ∈ I, 0 < U s := fun s hs => hDot s hs
  have hr2_pos : ∀ s ∈ I, 0 < xL s ^ 2 + yL s ^ 2 := by
    intro s hs
    have hU : 0 < U s := hU_pos s hs
    have hsq : 0 < U s ^ 2 := sq_pos_of_pos hU
    have hVsq : 0 ≤ V s ^ 2 := sq_nonneg (V s)
    linarith [hUV_norm s]
  have hρ_pos : ∀ s ∈ I, 0 < ρ s := by
    intro s hs
    have hU : 0 < U s := hU_pos s hs
    have hW : 0 < Real.sqrt (1 + (V s / U s) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    exact mul_pos hU hW
  have hPolarX : ∀ s ∈ I, ρ s * Real.cos (Φ s) = xL s := by
    intro s hs
    have hU_ne : U s ≠ 0 := ne_of_gt (hU_pos s hs)
    have hW_pos : 0 < Real.sqrt (1 + (V s / U s) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hW_ne : Real.sqrt (1 + (V s / U s) ^ 2) ≠ 0 := ne_of_gt hW_pos
    dsimp [ρ, Φ]
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]
    have halg :
        U s * Real.sqrt (1 + (V s / U s) ^ 2) *
          (Real.cos (φ s) * (1 / Real.sqrt (1 + (V s / U s) ^ 2)) -
            Real.sin (φ s) * (V s / U s / Real.sqrt (1 + (V s / U s) ^ 2))) =
        U s * Real.cos (φ s) - V s * Real.sin (φ s) := by
      field_simp [hU_ne, hW_ne]
    rw [halg]
    dsimp [U, V]
    linear_combination xL s * Real.cos_sq_add_sin_sq (φ s)
  have hPolarY : ∀ s ∈ I, ρ s * Real.sin (Φ s) = yL s := by
    intro s hs
    have hU_ne : U s ≠ 0 := ne_of_gt (hU_pos s hs)
    have hW_pos : 0 < Real.sqrt (1 + (V s / U s) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hW_ne : Real.sqrt (1 + (V s / U s) ^ 2) ≠ 0 := ne_of_gt hW_pos
    dsimp [ρ, Φ]
    rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan]
    have halg :
        U s * Real.sqrt (1 + (V s / U s) ^ 2) *
          (Real.sin (φ s) * (1 / Real.sqrt (1 + (V s / U s) ^ 2)) +
            Real.cos (φ s) * (V s / U s / Real.sqrt (1 + (V s / U s) ^ 2))) =
        U s * Real.sin (φ s) + V s * Real.cos (φ s) := by
      field_simp [hU_ne, hW_ne]
    rw [halg]
    dsimp [U, V]
    linear_combination yL s * Real.cos_sq_add_sin_sq (φ s)
  have hΦ_hd : ∀ s ∈ I,
      HasDerivAt Φ ((xL s * deriv yL s - yL s * deriv xL s) / (xL s ^ 2 + yL s ^ 2)) s := by
    intro s hs
    have hφ : HasDerivAt φ (deriv φ s) s := (hDiff s hs).1.hasDerivAt
    have hx : HasDerivAt xL (deriv xL s) s := (hDiff s hs).2.1.hasDerivAt
    have hy : HasDerivAt yL (deriv yL s) s := (hDiff s hs).2.2.hasDerivAt
    have hU_ne : U s ≠ 0 := ne_of_gt (hU_pos s hs)
    have hr2_ne : xL s ^ 2 + yL s ^ 2 ≠ 0 := ne_of_gt (hr2_pos s hs)
    have h1p_ne : 1 + (V s / U s) ^ 2 ≠ 0 := by positivity
    let U' : ℝ := (-Real.sin (φ s) * deriv φ s) * xL s + Real.cos (φ s) * deriv xL s +
      ((Real.cos (φ s) * deriv φ s) * yL s + Real.sin (φ s) * deriv yL s)
    let V' : ℝ := (-Real.sin (φ s) * deriv φ s) * yL s + Real.cos (φ s) * deriv yL s -
      ((Real.cos (φ s) * deriv φ s) * xL s + Real.sin (φ s) * deriv xL s)
    have hU_hd : HasDerivAt U U' s :=
      (hφ.cos.mul hx).add (hφ.sin.mul hy)
    have hV_hd : HasDerivAt V V' s :=
      (hφ.cos.mul hy).sub (hφ.sin.mul hx)
    have hΦ_raw :
        HasDerivAt Φ (deriv φ s + 1 / (1 + (V s / U s) ^ 2) * ((V' * U s - V s * U') / U s ^ 2)) s :=
      hφ.add ((hV_hd.div hU_hd hU_ne).arctan)
    have hNum : V' * U s - V s * U' =
        -deriv φ s * (xL s ^ 2 + yL s ^ 2) + (xL s * deriv yL s - yL s * deriv xL s) := by
      dsimp [U, V, U', V']
      linear_combination
        (-deriv φ s * (xL s ^ 2 + yL s ^ 2) + (xL s * deriv yL s - yL s * deriv xL s)) *
          Real.cos_sq_add_sin_sq (φ s)
    have hUV_eq : U s ^ 2 + V s ^ 2 = xL s ^ 2 + yL s ^ 2 := hUV_norm s
    have hrat :
        deriv φ s + 1 / (1 + (V s / U s) ^ 2) * ((V' * U s - V s * U') / U s ^ 2) =
          (xL s * deriv yL s - yL s * deriv xL s) / (xL s ^ 2 + yL s ^ 2) := by
      rw [hNum, ← hUV_eq]
      have hUV_ne : U s ^ 2 + V s ^ 2 ≠ 0 := by rwa [hUV_eq]
      field_simp [hU_ne, h1p_ne, hUV_ne]
      ring
    rwa [hrat] at hΦ_raw
  have hΦ_diffOn : DifferentiableOn ℝ Φ I :=
    fun s hs => (hΦ_hd s hs).differentiableAt.differentiableWithinAt
  have hAnti : StrictAntiOn Φ I :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hΦ_diffOn.continuousOn (fun s hs => by
      have hs_mem : s ∈ I := interior_subset hs
      rw [(hΦ_hd s hs_mem).deriv]
      exact div_neg_of_neg_of_pos (hDet s hs_mem) (hr2_pos s hs_mem))
  have hΦa_lt : Φ a < 0 := by
    have h_lt_pi2 : Φ a < Real.pi / 2 := by
      dsimp [Φ]
      linarith [hPhiA, Real.arctan_lt_pi_div_two (V a / U a)]
    have h_le_pi : Φ a ≤ Real.pi := by linarith [Real.pi_pos]
    rcases lt_or_ge (Φ a) 0 with hlt | h_nonneg
    · exact hlt
    · exfalso
      have hsin : 0 ≤ Real.sin (Φ a) := Real.sin_nonneg_of_nonneg_of_le_pi h_nonneg h_le_pi
      have hy_nonneg : 0 ≤ yL a := by
        rw [← hPolarY a ha_mem]
        exact mul_nonneg (le_of_lt (hρ_pos a ha_mem)) hsin
      linarith [hyA]
  have hΦb_gt : -2 * Real.pi < Φ b := by
    have h_gt_5pi2 : -(5 * Real.pi / 2) < Φ b := by
      dsimp [Φ]
      linarith [hPhiB, Real.neg_pi_div_two_lt_arctan (V b / U b)]
    rcases lt_or_ge (-2 * Real.pi) (Φ b) with hgt | h_le
    · exact hgt
    · exfalso
      let w : ℝ := -(Φ b + 2 * Real.pi)
      have hw_nonneg : 0 ≤ w := by dsimp [w]; linarith
      have hw_le_pi : w ≤ Real.pi := by dsimp [w]; linarith [Real.pi_pos]
      have hsin_w : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi hw_nonneg hw_le_pi
      have hsin_b : Real.sin (Φ b) ≤ 0 := by
        have heq : Φ b + 2 * Real.pi = -w := by dsimp [w]; ring
        have h1 : Real.sin (Φ b) = Real.sin (Φ b + 2 * Real.pi) := (Real.sin_add_two_pi (Φ b)).symm
        rw [h1, heq, Real.sin_neg]
        linarith
      have hy_nonpos : yL b ≤ 0 := by
        rw [← hPolarY b hb_mem]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hρ_pos b hb_mem)) hsin_b
      linarith [hyB]
  have hΦ_bounds : ∀ s ∈ I, -2 * Real.pi < Φ s ∧ Φ s < 0 := by
    intro s hs
    have h_lo : Φ b ≤ Φ s := hAnti.antitoneOn hs hb_mem hs.2
    have h_hi : Φ s ≤ Φ a := hAnti.antitoneOn ha_mem hs hs.1
    exact ⟨lt_of_lt_of_le hΦb_gt h_lo, lt_of_le_of_lt h_hi hΦa_lt⟩
  intro s₁ hs₁ s₂ hs₂ heq
  have hx_eq : xL s₁ = xL s₂ := congr_arg Prod.fst heq
  have hy_eq : yL s₁ = yL s₂ := congr_arg Prod.snd heq
  have hρc : ρ s₁ * Real.cos (Φ s₁) = ρ s₂ * Real.cos (Φ s₂) := by
    rw [hPolarX s₁ hs₁, hPolarX s₂ hs₂, hx_eq]
  have hρs : ρ s₁ * Real.sin (Φ s₁) = ρ s₂ * Real.sin (Φ s₂) := by
    rw [hPolarY s₁ hs₁, hPolarY s₂ hs₂, hy_eq]
  have hρ_sq : ρ s₁ ^ 2 = ρ s₂ ^ 2 := by
    calc ρ s₁ ^ 2
        = (ρ s₁ * Real.cos (Φ s₁)) ^ 2 + (ρ s₁ * Real.sin (Φ s₁)) ^ 2 := by
            linear_combination -(ρ s₁ ^ 2) * Real.cos_sq_add_sin_sq (Φ s₁)
      _ = (ρ s₂ * Real.cos (Φ s₂)) ^ 2 + (ρ s₂ * Real.sin (Φ s₂)) ^ 2 := by
            rw [hρc, hρs]
      _ = ρ s₂ ^ 2 := by
            linear_combination (ρ s₂ ^ 2) * Real.cos_sq_add_sin_sq (Φ s₂)
  have hρ1_pos : 0 < ρ s₁ := hρ_pos s₁ hs₁
  have hρ2_pos : 0 < ρ s₂ := hρ_pos s₂ hs₂
  have hρ_eq : ρ s₁ = ρ s₂ := by nlinarith
  have hcos_eq : Real.cos (Φ s₁) = Real.cos (Φ s₂) := by
    rw [hρ_eq] at hρc
    exact mul_left_cancel₀ (ne_of_gt hρ2_pos) hρc
  have hsin_eq : Real.sin (Φ s₁) = Real.sin (Φ s₂) := by
    rw [hρ_eq] at hρs
    exact mul_left_cancel₀ (ne_of_gt hρ2_pos) hρs
  let δ : ℝ := (Φ s₁ - Φ s₂) / 2
  have hb1 := hΦ_bounds s₁ hs₁
  have hb2 := hΦ_bounds s₂ hs₂
  have hδ_gt : -Real.pi < δ := by dsimp [δ]; linarith [hb1.1, hb2.2]
  have hδ_lt : δ < Real.pi := by dsimp [δ]; linarith [hb1.2, hb2.1]
  have hcos_2δ : Real.cos (2 * δ) = 1 := by
    have h2δ : 2 * δ = Φ s₁ - Φ s₂ := by dsimp [δ]; ring
    rw [h2δ, Real.cos_sub, hcos_eq, hsin_eq]
    linear_combination Real.cos_sq_add_sin_sq (Φ s₂)
  have hsin_sq_zero : 2 * Real.sin δ ^ 2 = 0 := by
    calc 2 * Real.sin δ ^ 2
        = 1 - Real.cos (2 * δ) := by
            linear_combination Real.cos_two_mul' δ + Real.cos_sq_add_sin_sq δ
      _ = 0 := by rw [hcos_2δ]; ring
  have hsin_δ : Real.sin δ = 0 := by nlinarith
  have hδ_zero : δ = 0 := by
    rcases lt_trichotomy δ 0 with hneg | hzero | hpos
    · exfalso
      have hpos_neg : 0 < -δ := by linarith
      have hlt_pi : -δ < Real.pi := by linarith
      have hsp : 0 < Real.sin (-δ) := Real.sin_pos_of_pos_of_lt_pi hpos_neg hlt_pi
      rw [Real.sin_neg, hsin_δ] at hsp
      linarith
    · exact hzero
    · exfalso
      have hsp : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hpos hδ_lt
      linarith
  have hΦ_eq : Φ s₁ = Φ s₂ := by dsimp [δ] at hδ_zero; linarith
  exact hAnti.injOn hs₁ hs₂ hΦ_eq


theorem frame6_green_slab_avoidance (hRoundSub : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k)
    (G₆ : Knot)
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (p : R3)
    (hz : p 2 = 12 / 256)
    (hr_lo : 1 / 2 < (p 0) ^ 2 + (p 1) ^ 2)
    (hr_hi : (p 0) ^ 2 + (p 1) ^ 2 < 5 / 8) :
    p ∈ f6IsoActiveEnv ∧ p ∉ rbgTorus3 ∪ Set.range G₆.curve :=
by
  have hp_env : p ∈ f6IsoActiveEnv := by
    unfold f6IsoActiveEnv
    exact Or.inl ⟨by linarith [hz], by linarith [hz], hr_lo, hr_hi⟩
  have hp_not_tor : p ∉ rbgTorus3 := by
    intro ht
    have ht1 : (7 / 8 : ℝ) ^ 2 ≤ (p 0) ^ 2 + (p 1) ^ 2 := ht.1
    norm_num at ht1
    linarith [hr_hi, ht1]
  let V : List R3 := frame6GreenVerts
  have hLen : V.length = 4 := rfl
  have hNe0 : V.length ≠ 0 := by rw [hLen]; omega
  let v₀ : R3 := q64ToR3 (37, -4, 32)
  let v₁ : R3 := q64ToR3 (81, -2, 32)
  let v₂ : R3 := q64ToR3 (81, -2, -16)
  let v₃ : R3 := q64ToR3 (41, -3, -16)
  have hLin : ∀ (a b : ℝ) (u v : R3) (j : Fin 3),
      (a • u + b • v) j = a * u j + b * v j := by
    intro a b u v j
    change inscribedProjR3 j (a • u + b • v) = a * inscribedProjR3 j u + b * inscribedProjR3 j v
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hv₀0 : v₀ 0 = 37 / 64 := by simp [v₀, q64ToR3, BraidClosure.mkR3]
  have hv₀1 : v₀ 1 = -4 / 64 := by simp [v₀, q64ToR3, BraidClosure.mkR3]
  have hv₀2 : v₀ 2 = 32 / 64 := by simp [v₀, q64ToR3, BraidClosure.mkR3]
  have hv₁0 : v₁ 0 = 81 / 64 := by simp [v₁, q64ToR3, BraidClosure.mkR3]
  have hv₁1 : v₁ 1 = -2 / 64 := by simp [v₁, q64ToR3, BraidClosure.mkR3]
  have hv₁2 : v₁ 2 = 32 / 64 := by simp [v₁, q64ToR3, BraidClosure.mkR3]
  have hv₂0 : v₂ 0 = 81 / 64 := by simp [v₂, q64ToR3, BraidClosure.mkR3]
  have hv₂1 : v₂ 1 = -2 / 64 := by simp [v₂, q64ToR3, BraidClosure.mkR3]
  have hv₂2 : v₂ 2 = -16 / 64 := by simp [v₂, q64ToR3, BraidClosure.mkR3]
  have hv₃0 : v₃ 0 = 41 / 64 := by simp [v₃, q64ToR3, BraidClosure.mkR3]
  have hv₃1 : v₃ 1 = -3 / 64 := by simp [v₃, q64ToR3, BraidClosure.mkR3]
  have hv₃2 : v₃ 2 = -16 / 64 := by simp [v₃, q64ToR3, BraidClosure.mkR3]
  have hget_congr : ∀ (i j : ℕ) (hi : i < V.length) (hj : j < V.length),
      i = j → V[i]'hi = V[j]'hj := by
    rintro i _ hi hj rfl
    rfl
  have hV0_mod : V[0 % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) = v₀ := rfl
  have hV1_mod : V[1 % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) = v₁ := rfl
  have hV2_mod : V[2 % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) = v₂ := rfl
  have hV3_mod : V[3 % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) = v₃ := rfl
  have hV4_mod : V[4 % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) = v₀ :=
    hget_congr _ 0 _ (by rw [hLen]; omega) (by rw [hLen])
  have hPlPer : ∀ t : ℝ, plCurve V (t + 4) = plCurve V t := by
    intro t
    have hs_eq : (t + 4) - (V.length : ℝ) * (Int.floor ((t + 4) / (V.length : ℝ)) : ℝ) =
        t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
      rw [hLen]
      push_cast
      have hdiv : (t + 4) / 4 = t / 4 + 1 := by ring
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    unfold plCurve
    split_ifs with h0
    · exact absurd h0 hNe0
    · dsimp only []
      simp only [hs_eq]
  have hPlAt : ∀ (m : ℕ), m < 4 → ∀ (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((m : ℝ) + α) =
        (1 - α) • V[m % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) +
          α • V[(m + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) := by
    intro m hm α hα0 hα1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    have hfl4 : Int.floor (((m : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [hLen]
      push_cast
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hs_eq : ((m : ℝ) + α) - (V.length : ℝ) *
        (Int.floor (((m : ℝ) + α) / (V.length : ℝ)) : ℝ) = (m : ℝ) + α := by
      rw [hfl4]
      simp
    have hfl1 : Int.floor ((m : ℝ) + α) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have htoNat : (Int.floor ((m : ℝ) + α)).toNat = m := by
      rw [hfl1, Int.toNat_natCast]
    have hidx1 : V[(Int.floor ((m : ℝ) + α)).toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) =
        V[m % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) :=
      hget_congr _ _ _ _ (by rw [htoNat])
    have hidx2 : V[((Int.floor ((m : ℝ) + α)).toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) =
        V[(m + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe0)) :=
      hget_congr _ _ _ _ (by rw [htoNat])
    unfold plCurve
    split_ifs with h0
    · exact absurd h0 hNe0
    · dsimp only []
      simp only [hs_eq]
      rw [hidx1, hidx2, htoNat]
      have hsub : (m : ℝ) + α - (m : ℝ) = α := by ring
      rw [hsub]
  have hp_not_pl : p ∉ plPolyImage V := by
    rintro ⟨t, ht, hp_eq⟩
    have ht0 : 0 ≤ t := ht.1
    have ht4 : t < 4 := by
      have ht_len : t < (V.length : ℝ) := ht.2
      rw [hLen] at ht_len
      norm_num at ht_len
      exact ht_len
    let z : ℤ := Int.floor t
    obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = z.toNat := ⟨z.toNat, rfl⟩
    let α : ℝ := t - (z : ℝ)
    have hz0 : 0 ≤ z := Int.floor_nonneg.mpr ht0
    have hm_z : (m : ℤ) = z := by rw [hm_def]; exact Int.toNat_of_nonneg hz0
    have hz4 : z < 4 := Int.floor_lt.mpr (by norm_num; exact ht4)
    have hm4 : m < 4 := by omega
    have hm_r : (m : ℝ) = (z : ℝ) := by exact_mod_cast hm_z
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le t)
    have hα1 : α < 1 := by
      change t - (Int.floor t : ℝ) < 1
      linarith [Int.lt_floor_add_one t]
    have ht_split : t = (m : ℝ) + α := by
      change t = (m : ℝ) + (t - (z : ℝ))
      linarith [hm_r]
    rw [ht_split, hPlAt m hm4 α hα0 hα1] at hp_eq
    clear hm_def hm_z hm_r ht_split
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · rw [hV0_mod, hV1_mod] at hp_eq
      have hp2 : p 2 = ((1 - α) • v₀ + α • v₁) 2 := congr_arg (fun q : R3 => q 2) hp_eq.symm
      rw [hLin, hv₀2, hv₁2] at hp2
      linarith [hz, hp2]
    · rw [hV1_mod, hV2_mod] at hp_eq
      have hp0 : p 0 = ((1 - α) • v₁ + α • v₂) 0 := congr_arg (fun q : R3 => q 0) hp_eq.symm
      rw [hLin, hv₁0, hv₂0] at hp0
      have hp0_val : p 0 = 81 / 64 := by linarith
      have hp1_sq : 0 ≤ (p 1) ^ 2 := sq_nonneg (p 1)
      nlinarith [hr_hi, hp0_val, hp1_sq]
    · rw [hV2_mod, hV3_mod] at hp_eq
      have hp2 : p 2 = ((1 - α) • v₂ + α • v₃) 2 := congr_arg (fun q : R3 => q 2) hp_eq.symm
      rw [hLin, hv₂2, hv₃2] at hp2
      linarith [hz, hp2]
    · rw [hV3_mod, hV4_mod] at hp_eq
      have hp0 : p 0 = ((1 - α) • v₃ + α • v₀) 0 := congr_arg (fun q : R3 => q 0) hp_eq.symm
      have hp1 : p 1 = ((1 - α) • v₃ + α • v₀) 1 := congr_arg (fun q : R3 => q 1) hp_eq.symm
      rw [hLin, hv₃0, hv₀0] at hp0
      rw [hLin, hv₃1, hv₀1] at hp1
      have hp0_lo : 0 ≤ p 0 := by linarith
      have hp0_hi : p 0 ≤ 41 / 64 := by linarith
      have hp1_lo : -4 / 64 ≤ p 1 := by linarith
      have hp1_hi : p 1 ≤ 0 := by linarith
      have hsq0 : (p 0) ^ 2 ≤ (41 / 64 : ℝ) ^ 2 := by nlinarith
      have hsq1 : (p 1) ^ 2 ≤ (4 / 64 : ℝ) ^ 2 := by nlinarith
      linarith [hr_lo, hsq0, hsq1]
  let H_hi : Set R3 := {q : R3 | 2045 / 4096 ≤ q 2}
  let H_lo : Set R3 := {q : R3 | q 2 ≤ -1021 / 4096}
  have hConvHi : Convex ℝ H_hi := by
    intro x hx y hy a b ha hb hab
    change 2045 / 4096 ≤ (a • x + b • y) 2
    rw [hLin]
    change 2045 / 4096 ≤ x 2 at hx
    change 2045 / 4096 ≤ y 2 at hy
    nlinarith
  have hConvLo : Convex ℝ H_lo := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y) 2 ≤ -1021 / 4096
    rw [hLin]
    change x 2 ≤ -1021 / 4096 at hx
    change y 2 ≤ -1021 / 4096 at hy
    nlinarith
  have hp_not_tri : p ∉ ⋃ k : Fin V.length, cornerTri V (1 / 1024 : ℝ) k := by
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨⟨kv, hkv⟩, hp_tri⟩
    have hkv4 : kv < 4 := by rw [hLen] at hkv; exact hkv
    have hkv_cases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases hkv_cases with rfl | rfl | rfl | rfl
    · have hsub : ({plCurve V (((0 : ℕ) : ℝ) - 1 / 1024), V[0]'hkv,
          plCurve V (((0 : ℕ) : ℝ) + 1 / 1024)} : Set R3) ⊆ H_hi := by
        rintro q (rfl | rfl | rfl)
        · change 2045 / 4096 ≤ plCurve V (((0 : ℕ) : ℝ) - 1 / 1024) 2
          have harg1 : (((0 : ℕ) : ℝ) - 1 / 1024) = (-1 / 1024 : ℝ) := by norm_num
          have harg2 : (-1 / 1024 : ℝ) + 4 = ((3 : ℕ) : ℝ) + 1023 / 1024 := by norm_num
          rw [harg1, ← hPlPer (-1 / 1024), harg2,
              hPlAt 3 (by omega) (1023 / 1024) (by norm_num) (by norm_num),
              hV3_mod, hV4_mod, hLin, hv₃2, hv₀2]
          norm_num
        · change 2045 / 4096 ≤ v₀ 2
          rw [hv₀2]; norm_num
        · change 2045 / 4096 ≤ plCurve V (((0 : ℕ) : ℝ) + 1 / 1024) 2
          rw [hPlAt 0 (by omega) (1 / 1024) (by norm_num) (by norm_num),
              hV0_mod, hV1_mod, hLin, hv₀2, hv₁2]
          norm_num
      have hp_hi : p ∈ H_hi := convexHull_min hsub hConvHi hp_tri
      change 2045 / 4096 ≤ p 2 at hp_hi
      linarith [hz, hp_hi]
    · have hsub : ({plCurve V (((1 : ℕ) : ℝ) - 1 / 1024), V[1]'hkv,
          plCurve V (((1 : ℕ) : ℝ) + 1 / 1024)} : Set R3) ⊆ H_hi := by
        rintro q (rfl | rfl | rfl)
        · change 2045 / 4096 ≤ plCurve V (((1 : ℕ) : ℝ) - 1 / 1024) 2
          have harg : (((1 : ℕ) : ℝ) - 1 / 1024) = ((0 : ℕ) : ℝ) + 1023 / 1024 := by norm_num
          rw [harg, hPlAt 0 (by omega) (1023 / 1024) (by norm_num) (by norm_num),
              hV0_mod, hV1_mod, hLin, hv₀2, hv₁2]
          norm_num
        · change 2045 / 4096 ≤ v₁ 2
          rw [hv₁2]; norm_num
        · change 2045 / 4096 ≤ plCurve V (((1 : ℕ) : ℝ) + 1 / 1024) 2
          rw [hPlAt 1 (by omega) (1 / 1024) (by norm_num) (by norm_num),
              hV1_mod, hV2_mod, hLin, hv₁2, hv₂2]
          norm_num
      have hp_hi : p ∈ H_hi := convexHull_min hsub hConvHi hp_tri
      change 2045 / 4096 ≤ p 2 at hp_hi
      linarith [hz, hp_hi]
    · have hsub : ({plCurve V (((2 : ℕ) : ℝ) - 1 / 1024), V[2]'hkv,
          plCurve V (((2 : ℕ) : ℝ) + 1 / 1024)} : Set R3) ⊆ H_lo := by
        rintro q (rfl | rfl | rfl)
        · change plCurve V (((2 : ℕ) : ℝ) - 1 / 1024) 2 ≤ -1021 / 4096
          have harg : (((2 : ℕ) : ℝ) - 1 / 1024) = ((1 : ℕ) : ℝ) + 1023 / 1024 := by norm_num
          rw [harg, hPlAt 1 (by omega) (1023 / 1024) (by norm_num) (by norm_num),
              hV1_mod, hV2_mod, hLin, hv₁2, hv₂2]
          norm_num
        · change v₂ 2 ≤ -1021 / 4096
          rw [hv₂2]; norm_num
        · change plCurve V (((2 : ℕ) : ℝ) + 1 / 1024) 2 ≤ -1021 / 4096
          rw [hPlAt 2 (by omega) (1 / 1024) (by norm_num) (by norm_num),
              hV2_mod, hV3_mod, hLin, hv₂2, hv₃2]
          norm_num
      have hp_lo : p ∈ H_lo := convexHull_min hsub hConvLo hp_tri
      change p 2 ≤ -1021 / 4096 at hp_lo
      linarith [hz, hp_lo]
    · have hsub : ({plCurve V (((3 : ℕ) : ℝ) - 1 / 1024), V[3]'hkv,
          plCurve V (((3 : ℕ) : ℝ) + 1 / 1024)} : Set R3) ⊆ H_lo := by
        rintro q (rfl | rfl | rfl)
        · change plCurve V (((3 : ℕ) : ℝ) - 1 / 1024) 2 ≤ -1021 / 4096
          have harg : (((3 : ℕ) : ℝ) - 1 / 1024) = ((2 : ℕ) : ℝ) + 1023 / 1024 := by norm_num
          rw [harg, hPlAt 2 (by omega) (1023 / 1024) (by norm_num) (by norm_num),
              hV2_mod, hV3_mod, hLin, hv₂2, hv₃2]
          norm_num
        · change v₃ 2 ≤ -1021 / 4096
          rw [hv₃2]; norm_num
        · change plCurve V (((3 : ℕ) : ℝ) + 1 / 1024) 2 ≤ -1021 / 4096
          rw [hPlAt 3 (by omega) (1 / 1024) (by norm_num) (by norm_num),
              hV3_mod, hV4_mod, hLin, hv₃2, hv₀2]
          norm_num
      have hp_lo : p ∈ H_lo := convexHull_min hsub hConvLo hp_tri
      change p 2 ≤ -1021 / 4096 at hp_lo
      linarith [hz, hp_lo]
  refine ⟨hp_env, ?_⟩
  rintro (ht | hg)
  · exact hp_not_tor ht
  · rw [hG6] at hg
    have henv := hRoundSub V (1 / 1024 : ℝ) (by rw [hLen]; omega) (by norm_num) (by norm_num) hg
    rcases henv with hpl | htri
    · exact hp_not_pl hpl
    · exact hp_not_tri htri


theorem frame6_iso_bottom_slab_clockwise (hRoundSub : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k)
    (hSig2Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma2 (Real.pi + s) = Real.pi + f6IsoM2 * (s - Real.pi / 4))
    (hSig2Mono : frame6Sigma2 Real.pi = frame6Delta2 ∧
      frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2 ∧
      ∀ u ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 u)
    (hAlphaDiff : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp)
    (hAlphaDerivPos : ∀ s : ℝ, 0 < deriv f6IsoAlphaSp s)
    (hAlphaSymm : ∀ s : ℝ, f6IsoAlphaSp (207 - s) = 5 * Real.pi / 2 - f6IsoAlphaSp s)
    (hAlpha95 : f6IsoAlphaSp (95 + f6IsoEps) = 7 * Real.pi / 8)
    (hAlpha765 : f6IsoAlphaSp (765 / 8) ∈ Set.Ioo (Real.pi + Real.pi / 256) (Real.pi + Real.pi / 8))
    (hAlphaBot : ∀ s ∈ Set.Icc (765 / 8) (891 / 8),
      f6IsoAlphaSp s = 5 * Real.pi / 4 + f6IsoMBot * (s - 207 / 2))
    (B_init G₆ B_sum K_poly : Knot)
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hBSum : B_sum.curve = frame6BSumCurve B_init)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ s ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps),
        deriv (f6IsoFamily B_sum K_poly t) (2 * Real.pi * s / 131) ≠ 0) ∧
      Set.InjOn (fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131))
        (Set.Icc (95 + f6IsoEps) (112 - f6IsoEps)) ∧
      (∀ s ∈ Set.Icc (95 + f6IsoEps) (112 - f6IsoEps),
        let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
        p ∈ f6IsoActiveEnv ∧ p 2 = 12 / 256 ∧ p ∉ rbgTorus3 ∪ Set.range G₆.curve) :=
by
  let a : ℝ := 95 + f6IsoEps
  let b : ℝ := 112 - f6IsoEps
  let I : Set ℝ := Set.Icc a b
  have hab : a < b := by
    dsimp [a, b]
    unfold f6IsoEps
    norm_num
  have ha_mem : a ∈ I := ⟨le_rfl, le_of_lt hab⟩
  have hb_mem : b ∈ I := ⟨le_of_lt hab, le_rfl⟩
  obtain ⟨φ_B, hBCirc, hBDiffNeg, hPhiA, hPhiB, hPhiBot⟩ :=
    frame6_bsum_bottom_circular_param hSig2Aff hSig2Mono hAlphaDiff hAlphaDerivPos
      hAlphaSymm hAlpha95 hAlpha765 hAlphaBot B_init B_sum hBSum
  have hPhiDiffOn : DifferentiableOn ℝ φ_B I :=
    fun s hs => (hBDiffNeg s hs).1.differentiableWithinAt
  have hPhiAnti : StrictAntiOn φ_B I :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hPhiDiffOn.continuousOn
      (fun s hs => (hBDiffNeg s (interior_subset hs)).2)
  obtain ⟨hyKA, hyKB, hKBounds⟩ :=
    frame6_bottom_kpoly_clockwise_and_dot_bounds φ_B hPhiAnti hPhiA.2 hPhiB.1 hPhiBot
      K_poly hKPoly
  let xK : ℝ → ℝ := fun s => K_poly.curve (2 * Real.pi * s / 131) 0
  let yK : ℝ → ℝ := fun s => K_poly.curve (2 * Real.pi * s / 131) 1
  let zK : ℝ → ℝ := fun s => K_poly.curve (2 * Real.pi * s / 131) 2
  let xB_raw : ℝ → ℝ := fun s => B_sum.curve (f6IsoAlphaSp s) 0
  let yB_raw : ℝ → ℝ := fun s => B_sum.curve (f6IsoAlphaSp s) 1
  let θOfS : ℝ → ℝ := fun s => 2 * Real.pi * s / 131
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hCoordDiff : ∀ (f : ℝ → R3) (α : ℝ → ℝ) (i : Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) α →
      Differentiable ℝ (fun s => f (α s) i) := by
    intro f α i hf hα
    have heq : (fun s => f (α s) i) = (inscribedProjR3 i) ∘ f ∘ α := by
      funext s; rfl
    rw [heq]
    exact ((inscribedProjR3 i).contDiff.comp (hf.comp hα)).differentiable (by simp)
  have hθ_smooth : ContDiff ℝ (⊤ : ℕ∞) θOfS :=
    ((contDiff_const.mul contDiff_id).div_const 131)
  have hxB_diff : Differentiable ℝ xB_raw :=
    hCoordDiff B_sum.curve f6IsoAlphaSp 0 B_sum.smooth hAlphaDiff
  have hyB_diff : Differentiable ℝ yB_raw :=
    hCoordDiff B_sum.curve f6IsoAlphaSp 1 B_sum.smooth hAlphaDiff
  have hxK_diff : Differentiable ℝ xK :=
    hCoordDiff K_poly.curve θOfS 0 K_poly.smooth hθ_smooth
  have hyK_diff : Differentiable ℝ yK :=
    hCoordDiff K_poly.curve θOfS 1 K_poly.smooth hθ_smooth
  have hmk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hxB_eq : ∀ s ∈ I, xB_raw s = (3 / 4 : ℝ) * Real.cos (φ_B s) := by
    intro s hs
    dsimp [xB_raw]
    rw [hBCirc s hs, hmk0]
  have hyB_eq : ∀ s ∈ I, yB_raw s = (3 / 4 : ℝ) * Real.sin (φ_B s) := by
    intro s hs
    dsimp [yB_raw]
    rw [hBCirc s hs, hmk1]
  have hzB_eq : ∀ s ∈ I, B_sum.curve (f6IsoAlphaSp s) 2 = 12 / 256 := by
    intro s hs
    rw [hBCirc s hs, hmk2]
  have hxB_deriv : ∀ s ∈ I,
      deriv xB_raw s = -(3 / 4 : ℝ) * Real.sin (φ_B s) * deriv φ_B s := by
    intro s hs
    have hU : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc hab s hs
    have hφ : HasDerivAt φ_B (deriv φ_B s) s := (hBDiffNeg s hs).1.hasDerivAt
    have hmod : HasDerivAt (fun u => (3 / 4 : ℝ) * Real.cos (φ_B u))
        ((3 / 4 : ℝ) * (-Real.sin (φ_B s) * deriv φ_B s)) s :=
      ((Real.hasDerivAt_cos (φ_B s)).comp s hφ).const_mul (3 / 4 : ℝ)
    have hwithin : HasDerivWithinAt xB_raw
        ((3 / 4 : ℝ) * (-Real.sin (φ_B s) * deriv φ_B s)) I s :=
      hmod.hasDerivWithinAt.congr (fun u hu => hxB_eq u hu) (hxB_eq s hs)
    calc deriv xB_raw s = derivWithin xB_raw I s := (hxB_diff s).derivWithin hU |>.symm
      _ = (3 / 4 : ℝ) * (-Real.sin (φ_B s) * deriv φ_B s) := hwithin.derivWithin hU
      _ = -(3 / 4 : ℝ) * Real.sin (φ_B s) * deriv φ_B s := by ring
  have hyB_deriv : ∀ s ∈ I,
      deriv yB_raw s = (3 / 4 : ℝ) * Real.cos (φ_B s) * deriv φ_B s := by
    intro s hs
    have hU : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc hab s hs
    have hφ : HasDerivAt φ_B (deriv φ_B s) s := (hBDiffNeg s hs).1.hasDerivAt
    have hmod : HasDerivAt (fun u => (3 / 4 : ℝ) * Real.sin (φ_B u))
        ((3 / 4 : ℝ) * (Real.cos (φ_B s) * deriv φ_B s)) s :=
      ((Real.hasDerivAt_sin (φ_B s)).comp s hφ).const_mul (3 / 4 : ℝ)
    have hwithin : HasDerivWithinAt yB_raw
        ((3 / 4 : ℝ) * (Real.cos (φ_B s) * deriv φ_B s)) I s :=
      hmod.hasDerivWithinAt.congr (fun u hu => hyB_eq u hu) (hyB_eq s hs)
    calc deriv yB_raw s = derivWithin yB_raw I s := (hyB_diff s).derivWithin hU |>.symm
      _ = (3 / 4 : ℝ) * (Real.cos (φ_B s) * deriv φ_B s) := hwithin.derivWithin hU
      _ = (3 / 4 : ℝ) * Real.cos (φ_B s) * deriv φ_B s := by ring
  have hAlpha_θ : ∀ s : ℝ, f6IsoAlpha (θOfS s) = f6IsoAlphaSp s := by
    intro s
    unfold f6IsoAlpha
    dsimp [θOfS]
    have harg : 131 * (2 * Real.pi * s / 131) / (2 * Real.pi) = s := by
      field_simp [h2pi_ne]
    rw [harg]
  have hAlpha_smooth : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlpha := by
    unfold f6IsoAlpha
    exact hAlphaDiff.comp ((contDiff_const.mul contDiff_id).div_const (2 * Real.pi))
  have hF_diff : ∀ (t : ℝ) (f g : ℝ → R3) (α : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) α →
      Differentiable ℝ (fun θ => (1 - symmStep t) • f (α θ) + (symmStep t) • g θ) := by
    intro t f g α hf hg hα
    exact (((hf.comp hα).const_smul (1 - symmStep t)).add
      (hg.const_smul (symmStep t))).differentiable (by simp)
  intro t _ht
  let lam : ℝ := symmStep t
  have hlam_lo : 0 ≤ lam := by
    dsimp [lam]; unfold symmStep
    have h1 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have h2 : Real.smoothTransition (1 - t) ≤ 1 := Real.smoothTransition.le_one (1 - t)
    linarith
  have hlam_hi : lam ≤ 1 := by
    dsimp [lam]; unfold symmStep
    have h1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have h2 : 0 ≤ Real.smoothTransition (1 - t) := Real.smoothTransition.nonneg (1 - t)
    linarith
  let F_t : ℝ → R3 := f6IsoFamily B_sum K_poly t
  let G_t : ℝ → R3 := fun s => F_t (θOfS s)
  have hGt_eq : ∀ s : ℝ,
      G_t s = (1 - lam) • B_sum.curve (f6IsoAlphaSp s) + lam • K_poly.curve (θOfS s) := by
    intro s
    dsimp [G_t, F_t, lam]
    unfold f6IsoFamily
    rw [hAlpha_θ s]
  let xL : ℝ → ℝ := fun s => G_t s 0
  let yL : ℝ → ℝ := fun s => G_t s 1
  have hxL_eq_all : ∀ s : ℝ, xL s = (1 - lam) * xB_raw s + lam * xK s := by
    intro s
    dsimp [xL]
    rw [hGt_eq s]
    simp [xB_raw, xK, θOfS]
  have hyL_eq_all : ∀ s : ℝ, yL s = (1 - lam) * yB_raw s + lam * yK s := by
    intro s
    dsimp [yL]
    rw [hGt_eq s]
    simp [yB_raw, yK, θOfS]
  have hxL_hasDeriv : ∀ s : ℝ,
      HasDerivAt xL ((1 - lam) * deriv xB_raw s + lam * deriv xK s) s := by
    intro s
    have hfn : xL = fun u => (1 - lam) * xB_raw u + lam * xK u := funext hxL_eq_all
    rw [hfn]
    exact (((hxB_diff s).hasDerivAt.const_mul (1 - lam)).add
      ((hxK_diff s).hasDerivAt.const_mul lam))
  have hyL_hasDeriv : ∀ s : ℝ,
      HasDerivAt yL ((1 - lam) * deriv yB_raw s + lam * deriv yK s) s := by
    intro s
    have hfn : yL = fun u => (1 - lam) * yB_raw u + lam * yK u := funext hyL_eq_all
    rw [hfn]
    exact (((hyB_diff s).hasDerivAt.const_mul (1 - lam)).add
      ((hyK_diff s).hasDerivAt.const_mul lam))
  have hDetNeg : ∀ s ∈ I, xL s * deriv yL s - yL s * deriv xL s < 0 := by
    intro s hs
    have hKB := hKBounds s hs
    let xB : ℝ := (3 / 4 : ℝ) * Real.cos (φ_B s)
    let yB : ℝ := (3 / 4 : ℝ) * Real.sin (φ_B s)
    have hdot : 1 / 2 < xB * xK s + yB * yK s := hKB.2.2.2.1
    have hdetBK : xB * deriv yK s - yB * deriv xK s < 0 := hKB.2.2.2.2.1
    have hdetKK : xK s * deriv yK s - yK s * deriv xK s < 0 := hKB.2.2.2.2.2
    have hφ_neg : deriv φ_B s < 0 := (hBDiffNeg s hs).2
    have hrB : xB ^ 2 + yB ^ 2 = 9 / 16 := by
      dsimp [xB, yB]
      have hcs := Real.cos_sq_add_sin_sq (φ_B s)
      linear_combination (9 / 16 : ℝ) * hcs
    have hxLs : xL s = (1 - lam) * xB + lam * xK s := by
      rw [hxL_eq_all s, hxB_eq s hs]
    have hyLs : yL s = (1 - lam) * yB + lam * yK s := by
      rw [hyL_eq_all s, hyB_eq s hs]
    have hdxL : deriv xL s = (1 - lam) * (-yB * deriv φ_B s) + lam * deriv xK s := by
      rw [(hxL_hasDeriv s).deriv, hxB_deriv s hs]
      dsimp [yB]; ring
    have hdyL : deriv yL s = (1 - lam) * (xB * deriv φ_B s) + lam * deriv yK s := by
      rw [(hyL_hasDeriv s).deriv, hyB_deriv s hs]
    have halg : xL s * deriv yL s - yL s * deriv xL s =
        (1 - lam) ^ 2 * ((xB ^ 2 + yB ^ 2) * deriv φ_B s) +
        (1 - lam) * lam * ((xB * deriv yK s - yB * deriv xK s) +
          (xB * xK s + yB * yK s) * deriv φ_B s) +
        lam ^ 2 * (xK s * deriv yK s - yK s * deriv xK s) := by
      rw [hxLs, hyLs, hdxL, hdyL]
      ring
    rw [halg, hrB]
    have hmid_neg :
        (xB * deriv yK s - yB * deriv xK s) + (xB * xK s + yB * yK s) * deriv φ_B s < 0 := by
      nlinarith
    rcases eq_or_lt_of_le hlam_lo with h0 | hpos
    · rw [← h0]; linarith
    · have h1m : 0 ≤ 1 - lam := by linarith
      have ht1 : (1 - lam) ^ 2 * ((9 / 16 : ℝ) * deriv φ_B s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      have ht2 : (1 - lam) * lam *
          ((xB * deriv yK s - yB * deriv xK s) + (xB * xK s + yB * yK s) * deriv φ_B s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1m (le_of_lt hpos)) (le_of_lt hmid_neg)
      have ht3 : lam ^ 2 * (xK s * deriv yK s - yK s * deriv xK s) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hpos) hdetKK
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro s hs hzero
    have hFt_diff : DifferentiableAt ℝ F_t (θOfS s) :=
      hF_diff t B_sum.curve K_poly.curve f6IsoAlpha
        B_sum.smooth K_poly.smooth hAlpha_smooth (θOfS s)
    have hFt_zero := hFt_diff.hasDerivAt
    rw [hzero] at hFt_zero
    have hθ_hd : HasDerivAt θOfS (2 * Real.pi * 1 / 131) s :=
      ((hasDerivAt_id s).const_mul (2 * Real.pi)).div_const 131
    have hGt_zero := hFt_zero.scomp s hθ_hd
    rw [smul_zero] at hGt_zero
    have hc0 := (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt s hGt_zero
    rw [map_zero] at hc0
    have hc1 := (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt s hGt_zero
    rw [map_zero] at hc1
    have hdx0 : deriv xL s = 0 := hc0.deriv
    have hdy0 : deriv yL s = 0 := hc1.deriv
    have hdet := hDetNeg s hs
    rw [hdx0, hdy0] at hdet
    norm_num at hdet
  · have hyLA : yL a < 0 := by
      have hsinA : Real.sin (φ_B a) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hPhiA.2 hPhiA.1
      rw [hyL_eq_all a, hyB_eq a ha_mem]
      rcases eq_or_lt_of_le hlam_lo with h0 | hpos
      · rw [← h0]; linarith
      · nlinarith [hyKA, hlam_hi]
    have hyLB : 0 < yL b := by
      have hsh_lo : 0 < φ_B b + 2 * Real.pi := by linarith [hPhiB.1]
      have hsh_hi : φ_B b + 2 * Real.pi < Real.pi := by linarith [hPhiB.2]
      have hsinB : 0 < Real.sin (φ_B b) := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi hsh_lo hsh_hi
        rwa [Real.sin_add_two_pi] at hpos
      rw [hyL_eq_all b, hyB_eq b hb_mem]
      rcases eq_or_lt_of_le hlam_lo with h0 | hpos
      · rw [← h0]; linarith
      · nlinarith [hyKB, hlam_hi]
    have hDotPos : ∀ s ∈ I, 0 < Real.cos (φ_B s) * xL s + Real.sin (φ_B s) * yL s := by
      intro s hs
      have hdot : 1 / 2 < ((3 / 4 : ℝ) * Real.cos (φ_B s)) * xK s +
          ((3 / 4 : ℝ) * Real.sin (φ_B s)) * yK s := (hKBounds s hs).2.2.2.1
      have hcs := Real.cos_sq_add_sin_sq (φ_B s)
      rw [hxL_eq_all s, hyL_eq_all s, hxB_eq s hs, hyB_eq s hs]
      have halg : Real.cos (φ_B s) * ((1 - lam) * ((3 / 4 : ℝ) * Real.cos (φ_B s)) + lam * xK s) +
          Real.sin (φ_B s) * ((1 - lam) * ((3 / 4 : ℝ) * Real.sin (φ_B s)) + lam * yK s) =
          (3 / 4 : ℝ) * (1 - lam) * (Real.cos (φ_B s) ^ 2 + Real.sin (φ_B s) ^ 2) +
          (4 / 3 : ℝ) * lam * (((3 / 4 : ℝ) * Real.cos (φ_B s)) * xK s +
            ((3 / 4 : ℝ) * Real.sin (φ_B s)) * yK s) := by ring
      rw [halg, hcs]
      rcases eq_or_lt_of_le hlam_lo with h0 | hpos
      · rw [← h0]; norm_num
      · nlinarith [hlam_hi]
    have hInjXY : Set.InjOn (fun s => (xL s, yL s)) I :=
      planar_clockwise_homotopy_injOn a b hab φ_B xL yL hPhiA.2 hPhiB.1 hyLA hyLB
        (fun s hs => ⟨(hBDiffNeg s hs).1,
          (hxL_hasDeriv s).differentiableAt,
          (hyL_hasDeriv s).differentiableAt⟩)
        hDotPos hDetNeg
    intro s₁ hs₁ s₂ hs₂ heq
    apply hInjXY hs₁ hs₂
    exact Prod.ext (congr_arg (fun v : R3 => v 0) heq) (congr_arg (fun v : R3 => v 1) heq)
  · intro s hs
    let p : R3 := G_t s
    have hKB := hKBounds s hs
    have hzk : zK s = 12 / 256 := hKB.1
    have hrK_lo : 1 / 2 < xK s ^ 2 + yK s ^ 2 := hKB.2.1
    have hrK_hi : xK s ^ 2 + yK s ^ 2 < 5 / 8 := hKB.2.2.1
    let xB : ℝ := (3 / 4 : ℝ) * Real.cos (φ_B s)
    let yB : ℝ := (3 / 4 : ℝ) * Real.sin (φ_B s)
    have hdot : 1 / 2 < xB * xK s + yB * yK s := hKB.2.2.2.1
    have hrB : xB ^ 2 + yB ^ 2 = 9 / 16 := by
      dsimp [xB, yB]
      have hcs := Real.cos_sq_add_sin_sq (φ_B s)
      linear_combination (9 / 16 : ℝ) * hcs
    have hp0 : p 0 = (1 - lam) * xB + lam * xK s := by
      change xL s = (1 - lam) * xB + lam * xK s
      rw [hxL_eq_all s, hxB_eq s hs]
    have hp1 : p 1 = (1 - lam) * yB + lam * yK s := by
      change yL s = (1 - lam) * yB + lam * yK s
      rw [hyL_eq_all s, hyB_eq s hs]
    have hp2 : p 2 = 12 / 256 := by
      dsimp [p]
      rw [hGt_eq s]
      have hz_exp : ((1 - lam) • B_sum.curve (f6IsoAlphaSp s) + lam • K_poly.curve (θOfS s)) 2 =
          (1 - lam) * (B_sum.curve (f6IsoAlphaSp s) 2) + lam * zK s := by
        simp [zK, θOfS]
      rw [hz_exp, hzB_eq s hs, hzk]
      ring
    have hr_lo : 1 / 2 < (p 0) ^ 2 + (p 1) ^ 2 := by
      have halg : (p 0) ^ 2 + (p 1) ^ 2 - 1 / 2 =
          (1 - lam) ^ 2 * (xB ^ 2 + yB ^ 2 - 1 / 2) +
          2 * (1 - lam) * lam * (xB * xK s + yB * yK s - 1 / 2) +
          lam ^ 2 * (xK s ^ 2 + yK s ^ 2 - 1 / 2) := by
        rw [hp0, hp1]; ring
      have hdiff_pos : 0 < (p 0) ^ 2 + (p 1) ^ 2 - 1 / 2 := by
        rw [halg, hrB]
        rcases eq_or_lt_of_le hlam_lo with h0 | hpos
        · rw [← h0]; norm_num
        · have h1m : 0 ≤ 1 - lam := by linarith
          have ht1 : 0 ≤ (1 - lam) ^ 2 * (9 / 16 - 1 / 2 : ℝ) :=
            mul_nonneg (sq_nonneg _) (by norm_num)
          have ht2 : 0 ≤ 2 * (1 - lam) * lam * (xB * xK s + yB * yK s - 1 / 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1m) (le_of_lt hpos)) (by linarith)
          have ht3 : 0 < lam ^ 2 * (xK s ^ 2 + yK s ^ 2 - 1 / 2) :=
            mul_pos (sq_pos_of_pos hpos) (by linarith)
          linarith
      linarith
    have hr_hi : (p 0) ^ 2 + (p 1) ^ 2 < 5 / 8 := by
      have halg : (p 0) ^ 2 + (p 1) ^ 2 =
          (1 - lam) * (xB ^ 2 + yB ^ 2) + lam * (xK s ^ 2 + yK s ^ 2) -
          lam * (1 - lam) * ((xB - xK s) ^ 2 + (yB - yK s) ^ 2) := by
        rw [hp0, hp1]; ring
      rw [halg, hrB]
      have hnonneg : 0 ≤ lam * (1 - lam) * ((xB - xK s) ^ 2 + (yB - yK s) ^ 2) :=
        mul_nonneg (mul_nonneg hlam_lo (by linarith))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      nlinarith
    obtain ⟨hEnv, hAv⟩ :=
      frame6_green_slab_avoidance hRoundSub G₆ hG6 p hp2 hr_lo hr_hi
    exact ⟨hEnv, hp2, hAv⟩


theorem frame6_bsum_to_poly_smooth_isotopy (B_init G₆ B_sum K_poly : Knot)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hBSum : B_sum.curve = frame6BSumCurve B_init)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    ∃ Γ : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ ∧
      Set.range (Γ 0) = Set.range B_sum.curve ∧
      Set.range (Γ 1) = Set.range K_poly.curve ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (Γ t)) (rbgTorus3 ∪ Set.range G₆.curve) :=
by
  have hRoundSub := corner_round_avoidance_and_radius_tools.1
  obtain ⟨hSigAff, hSig1Mono, hSig2Mono, hAlphaDiff, hAlphaDerivPos,
      hAlphaPer, hAlphaSymm, hAlphaShared, hAlphaBr1, hAlpha765, hAlphaBot⟩ :=
    frame6_iso_alpha_reparam_spec
  have hSig1Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma1 s = Real.pi + f6IsoM1 * (s - Real.pi / 4) :=
    fun s hs => (hSigAff s hs).1
  have hSig2Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma2 (Real.pi + s) = Real.pi + f6IsoM2 * (s - Real.pi / 4) :=
    fun s hs => (hSigAff s hs).2
  have hAlpha95 : f6IsoAlphaSp (95 + f6IsoEps) = 7 * Real.pi / 8 := by
    have hmem : (95 + f6IsoEps : ℝ) ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps) := by
      unfold f6IsoEps; constructor <;> norm_num
    rw [hAlphaBr1 (95 + f6IsoEps) hmem]
    unfold f6IsoMBr f6IsoEps
    field_simp
    ring
  obtain ⟨hSharedArc, hKPolyDisj⟩ :=
    frame6_iso_shared_arc_and_poly_avoidance hRoundSub hSig1Aff hAlphaShared
      B_init G₆ B_sum K_poly hB6 hG6 hBSum hKPoly
  have hBridge :=
    frame6_iso_upper_collar_and_bridges hRoundSub hSig1Aff hSig1Mono
      hAlphaDiff hAlphaDerivPos hAlphaPer hAlphaSymm hAlphaShared hAlphaBr1
      B_init G₆ B_sum K_poly hB6 hG6 hBSum hKPoly
  have hBot :=
    frame6_iso_bottom_slab_clockwise hRoundSub hSig2Aff hSig2Mono
      hAlphaDiff hAlphaDerivPos hAlphaSymm hAlpha95 hAlpha765 hAlphaBot
      B_init G₆ B_sum K_poly hG6 hBSum hKPoly
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm0 : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm1 : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hAlpha_smooth : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlpha := by
    unfold f6IsoAlpha
    exact hAlphaDiff.comp ((contDiff_const.mul contDiff_id).div_const (2 * Real.pi))
  have hAlpha_per : ∀ θ : ℝ, f6IsoAlpha (θ + 2 * Real.pi) = f6IsoAlpha θ + 2 * Real.pi := by
    intro θ
    unfold f6IsoAlpha
    have harg : 131 * (θ + 2 * Real.pi) / (2 * Real.pi) = 131 * θ / (2 * Real.pi) + 131 := by
      field_simp [h2pi_ne]
    rw [harg, hAlphaPer]
  have hAlpha_int : ∀ k : ℤ, ∀ θ : ℝ,
      f6IsoAlpha (θ + (k : ℝ) * (2 * Real.pi)) = f6IsoAlpha θ + (k : ℝ) * (2 * Real.pi) := by
    let g_diff : ℝ → ℝ := fun θ => f6IsoAlpha θ - θ
    have hg_per : Function.Periodic g_diff (2 * Real.pi) := by
      intro θ
      dsimp [g_diff]
      rw [hAlpha_per θ]
      ring
    intro k θ
    have hk := hg_per.int_mul k θ
    dsimp [g_diff] at hk
    linarith
  have hAlpha_surj : Function.Surjective f6IsoAlpha := by
    intro y
    let k : ℤ := Int.floor ((y - f6IsoAlpha 0) / (2 * Real.pi))
    have hk_le : (k : ℝ) ≤ (y - f6IsoAlpha 0) / (2 * Real.pi) := Int.floor_le _
    have hk_lt : (y - f6IsoAlpha 0) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    let a : ℝ := (k : ℝ) * (2 * Real.pi)
    let b : ℝ := ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
    have hab : a ≤ b := by
      dsimp [a, b]; push_cast; nlinarith [h2pi_pos]
    have hfa : f6IsoAlpha a = f6IsoAlpha 0 + (k : ℝ) * (2 * Real.pi) := by
      have h := hAlpha_int k 0
      simpa [a] using h
    have hfb : f6IsoAlpha b = f6IsoAlpha 0 + ((k : ℝ) + 1) * (2 * Real.pi) := by
      have h := hAlpha_int (k + 1) 0
      rw [zero_add] at h
      dsimp [b]
      push_cast at h ⊢
      exact h
    have hy_lo : f6IsoAlpha a ≤ y := by
      have := (le_div_iff₀ h2pi_pos).mp hk_le
      linarith [hfa]
    have hy_hi : y ≤ f6IsoAlpha b := by
      have := (div_lt_iff₀ h2pi_pos).mp hk_lt
      linarith [hfb]
    obtain ⟨θ, _, hθ⟩ :=
      intermediate_value_Icc hab hAlpha_smooth.continuous.continuousOn ⟨hy_lo, hy_hi⟩
    exact ⟨θ, hθ⟩
  have hSmoothHelper : ∀ (f g : ℝ → R3) (α : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) α →
      ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry (fun t θ => (1 - symmStep t) • f (α θ) + (symmStep t) • g θ)) := by
    intro f g α hf hg hα
    have heq : Function.uncurry (fun t θ => (1 - symmStep t) • f (α θ) + (symmStep t) • g θ) =
        fun p : ℝ × ℝ => (1 - symmStep p.1) • f (α p.2) + (symmStep p.1) • g p.2 := by
      funext ⟨t, θ⟩; rfl
    rw [heq]
    exact ((contDiff_const.sub (hSymm_smooth.comp contDiff_fst)).smul
      (hf.comp (hα.comp contDiff_snd))).add
      ((hSymm_smooth.comp contDiff_fst).smul (hg.comp contDiff_snd))
  have hΓ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (f6IsoFamily B_sum K_poly)) :=
    hSmoothHelper B_sum.curve K_poly.curve f6IsoAlpha B_sum.smooth K_poly.smooth hAlpha_smooth
  have hΓ_per_all : ∀ t : ℝ, Function.Periodic (f6IsoFamily B_sum K_poly t) (2 * Real.pi) := by
    intro t θ
    unfold f6IsoFamily
    rw [hAlpha_per θ, B_sum.periodic (f6IsoAlpha θ), K_poly.periodic θ]
  let θOfS : ℝ → ℝ := fun s => 2 * Real.pi * s / 131
  let sOfΘ : ℝ → ℝ := fun θ => 131 * θ / (2 * Real.pi)
  have h_θs : ∀ s : ℝ, sOfΘ (θOfS s) = s := by
    intro s; dsimp [sOfΘ, θOfS]; field_simp [h2pi_ne]
  have h_sθ : ∀ θ : ℝ, θOfS (sOfΘ θ) = θ := by
    intro θ; dsimp [sOfΘ, θOfS]; field_simp [h2pi_ne]
  have h_α_θOfS : ∀ s : ℝ, f6IsoAlpha (θOfS s) = f6IsoAlphaSp s := by
    intro s
    unfold f6IsoAlpha
    change f6IsoAlphaSp (sOfΘ (θOfS s)) = f6IsoAlphaSp s
    rw [h_θs s]
  have hΓ_shared_eq : ∀ t : ℝ, ∀ s ∈ Set.Icc (-17 + f6IsoEps) (93 - f6IsoEps),
      f6IsoFamily B_sum K_poly t (θOfS s) = K_poly.curve (θOfS s) := by
    intro t s hs
    unfold f6IsoFamily
    rw [h_α_θOfS s, (hSharedArc s hs).1, ← add_smul, sub_add_cancel, one_smul]
  have hShift_Ico : ∀ θ : ℝ,
      ∃ (s : ℝ) (m : ℤ),
        s ∈ Set.Ico (-17 + f6IsoEps) (114 + f6IsoEps) ∧
        θ = θOfS s + (m : ℝ) * (2 * Real.pi) := by
    intro θ
    let s_raw : ℝ := sOfΘ θ
    let m : ℤ := Int.floor ((s_raw - (-17 + f6IsoEps)) / 131)
    let s : ℝ := s_raw - (m : ℝ) * 131
    have hm_le : (m : ℝ) ≤ (s_raw - (-17 + f6IsoEps)) / 131 := Int.floor_le _
    have hm_lt : (s_raw - (-17 + f6IsoEps)) / 131 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hs_lo : -17 + f6IsoEps ≤ s := by
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 131)).mp hm_le
      dsimp [s]; linarith
    have hs_hi : s < 114 + f6IsoEps := by
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 131)).mp hm_lt
      dsimp [s]; linarith
    refine ⟨s, m, ⟨hs_lo, hs_hi⟩, ?_⟩
    have hθ_eq : θ = θOfS s_raw := (h_sθ θ).symm
    rw [hθ_eq]
    dsimp [θOfS, s]
    ring
  let ZoneShared : Set ℝ := Set.Icc (-17 + f6IsoEps) (93 - f6IsoEps)
  let ZoneBridge : Set ℝ :=
    Set.Ioo (93 - f6IsoEps) (95 + f6IsoEps) ∪ Set.Ioo (112 - f6IsoEps) (114 + f6IsoEps)
  let ZoneBot : Set ℝ := Set.Icc (95 + f6IsoEps) (112 - f6IsoEps)
  have hCoverS : ∀ s ∈ Set.Ico (-17 + f6IsoEps) (114 + f6IsoEps),
      s ∈ ZoneShared ∨ s ∈ ZoneBridge ∨ s ∈ ZoneBot := by
    intro s hs
    rcases le_or_gt s (93 - f6IsoEps) with h1 | h1
    · exact Or.inl ⟨hs.1, h1⟩
    · rcases lt_or_ge s (95 + f6IsoEps) with h2 | h2
      · exact Or.inr (Or.inl (Or.inl ⟨h1, h2⟩))
      · rcases le_or_gt s (112 - f6IsoEps) with h3 | h3
        · exact Or.inr (Or.inr ⟨h2, h3⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨h3, hs.2⟩))
  have hKPoly_short_inj : ∀ s₁ ∈ ZoneShared, ∀ s₂ ∈ ZoneShared,
      K_poly.curve (θOfS s₁) = K_poly.curve (θOfS s₂) → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    let θ₁ : ℝ := θOfS s₁
    let θ₂ : ℝ := θOfS s₂
    have hs_diff_lo : -131 < s₁ - s₂ := by
      have := hs₁.1; have := hs₂.2
      unfold f6IsoEps at *; linarith
    have hs_diff_hi : s₁ - s₂ < 131 := by
      have := hs₁.2; have := hs₂.1
      unfold f6IsoEps at *; linarith
    have hθ_diff_lo : -(2 * Real.pi) < θ₁ - θ₂ := by
      dsimp [θ₁, θ₂, θOfS]
      nlinarith [hs_diff_lo, h2pi_pos]
    have hθ_diff_hi : θ₁ - θ₂ < 2 * Real.pi := by
      dsimp [θ₁, θ₂, θOfS]
      nlinarith [hs_diff_hi, h2pi_pos]
    let m₁ : ℤ := Int.floor (θ₁ / (2 * Real.pi))
    let r₁ : ℝ := θ₁ - (m₁ : ℝ) * (2 * Real.pi)
    let m₂ : ℤ := Int.floor (θ₂ / (2 * Real.pi))
    let r₂ : ℝ := θ₂ - (m₂ : ℝ) * (2 * Real.pi)
    have hr₁ : r₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have hle := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ₁ / (2 * Real.pi)))
      have hlt := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ₁ / (2 * Real.pi)))
      dsimp [r₁]; constructor <;> linarith
    have hr₂ : r₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have hle := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ₂ / (2 * Real.pi)))
      have hlt := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ₂ / (2 * Real.pi)))
      dsimp [r₂]; constructor <;> linarith
    have hperK : Function.Periodic K_poly.curve (2 * Real.pi) := K_poly.periodic
    have hk₁ : K_poly.curve θ₁ = K_poly.curve r₁ := by
      have hsplit : θ₁ = r₁ + (m₁ : ℝ) * (2 * Real.pi) := by dsimp [r₁]; ring
      conv_lhs => rw [hsplit]
      exact hperK.int_mul m₁ r₁
    have hk₂ : K_poly.curve θ₂ = K_poly.curve r₂ := by
      have hsplit : θ₂ = r₂ + (m₂ : ℝ) * (2 * Real.pi) := by dsimp [r₂]; ring
      conv_lhs => rw [hsplit]
      exact hperK.int_mul m₂ r₂
    have hr_eq : r₁ = r₂ := K_poly.injOn hr₁ hr₂ (by rw [← hk₁, ← hk₂]; exact heq)
    have hm_diff : θ₁ - θ₂ = ((m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [r₁, r₂] at hr_eq
      push_cast
      linarith
    have hm_gt : (-1 : ℝ) < ((m₁ - m₂ : ℤ) : ℝ) := by
      nlinarith [hθ_diff_lo, hm_diff, h2pi_pos]
    have hm_lt : ((m₁ - m₂ : ℤ) : ℝ) < (1 : ℝ) := by
      nlinarith [hθ_diff_hi, hm_diff, h2pi_pos]
    have hm_gt_z : (-1 : ℤ) < m₁ - m₂ := by exact_mod_cast hm_gt
    have hm_lt_z : m₁ - m₂ < (1 : ℤ) := by exact_mod_cast hm_lt
    have hm_zero : m₁ - m₂ = 0 := by omega
    have hθ_eq : θ₁ = θ₂ := by
      rw [hm_zero] at hm_diff
      simp at hm_diff
      linarith
    calc s₁ = sOfΘ θ₁ := (h_θs s₁).symm
      _ = sOfΘ θ₂ := by rw [hθ_eq]
      _ = s₂ := h_θs s₂
  refine ⟨f6IsoFamily B_sum K_poly, ⟨hΓ_smooth, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · 
    intro t _ θ
    exact hΓ_per_all t θ
  · 
    intro t ht
    let G : ℝ → R3 := fun s => f6IsoFamily B_sum K_poly t (θOfS s)
    have hInjS : Set.InjOn G (Set.Ico (-17 + f6IsoEps) (114 + f6IsoEps)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hNotEnv : ∀ s ∈ ZoneShared, G s ∉ f6IsoActiveEnv := by
        intro s hs
        dsimp [G]
        rw [hΓ_shared_eq t s hs]
        exact (hSharedArc s hs).2
      rcases hCoverS s₁ hs₁ with z1 | z1 | z1 <;>
        rcases hCoverS s₂ hs₂ with z2 | z2 | z2
      · dsimp [G] at heq
        rw [hΓ_shared_eq t s₁ z1, hΓ_shared_eq t s₂ z2] at heq
        exact hKPoly_short_inj s₁ z1 s₂ z2 heq
      · exfalso
        exact hNotEnv s₁ z1 (heq ▸ ((hBridge t ht).2.2 s₂ z2).1)
      · exfalso
        exact hNotEnv s₁ z1 (heq ▸ ((hBot t ht).2.2 s₂ z2).1)
      · exfalso
        exact hNotEnv s₂ z2 (heq.symm ▸ ((hBridge t ht).2.2 s₁ z1).1)
      · exact (hBridge t ht).2.1 z1 z2 heq
      · exfalso
        have hz1 : 12 / 256 < (G s₁) 2 := ((hBridge t ht).2.2 s₁ z1).2.1
        have hz2 : (G s₂) 2 = 12 / 256 := ((hBot t ht).2.2 s₂ z2).2.1
        have hzeq : (G s₁) 2 = (G s₂) 2 := congr_arg (fun v : R3 => v 2) heq
        linarith
      · exfalso
        exact hNotEnv s₂ z2 (heq.symm ▸ ((hBot t ht).2.2 s₁ z1).1)
      · exfalso
        have hz1 : (G s₁) 2 = 12 / 256 := ((hBot t ht).2.2 s₁ z1).2.1
        have hz2 : 12 / 256 < (G s₂) 2 := ((hBridge t ht).2.2 s₂ z2).2.1
        have hzeq : (G s₁) 2 = (G s₂) 2 := congr_arg (fun v : R3 => v 2) heq
        linarith
      · exact (hBot t ht).2.1 z1 z2 heq
    let shiftS : ℝ → ℝ := fun u => if u < 114 + f6IsoEps then u else u - 131
    have hShift_mem : ∀ u ∈ Set.Ico (0 : ℝ) 131,
        shiftS u ∈ Set.Ico (-17 + f6IsoEps) (114 + f6IsoEps) := by
      intro u hu
      have hε : (0 : ℝ) < f6IsoEps := by unfold f6IsoEps; norm_num
      dsimp [shiftS]
      split_ifs with hlt
      · exact ⟨by unfold f6IsoEps; linarith [hu.1], hlt⟩
      · exact ⟨by linarith [hlt], by linarith [hu.2, hε]⟩
    have hShift_eval : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        G (shiftS (sOfΘ θ)) = f6IsoFamily B_sum K_poly t θ := by
      intro θ _
      dsimp [G, shiftS]
      split_ifs with hlt
      · rw [h_sθ θ]
      · have harg : θOfS (sOfΘ θ) = θOfS (sOfΘ θ - 131) + 2 * Real.pi := by
          dsimp [θOfS]; ring
        conv_rhs => rw [← h_sθ θ, harg]
        exact (hΓ_per_all t (θOfS (sOfΘ θ - 131))).symm
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    let u₁ : ℝ := sOfΘ θ₁
    let u₂ : ℝ := sOfΘ θ₂
    have hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 131 := by
      dsimp [u₁, sOfΘ]
      refine ⟨div_nonneg (by nlinarith [hθ₁.1]) h2pi_pos.le, ?_⟩
      rw [div_lt_iff₀ h2pi_pos]
      nlinarith [hθ₁.2]
    have hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 131 := by
      dsimp [u₂, sOfΘ]
      refine ⟨div_nonneg (by nlinarith [hθ₂.1]) h2pi_pos.le, ?_⟩
      rw [div_lt_iff₀ h2pi_pos]
      nlinarith [hθ₂.2]
    have hG_eq : G (shiftS u₁) = G (shiftS u₂) := by
      dsimp [u₁, u₂]
      rw [hShift_eval θ₁ hθ₁, hShift_eval θ₂ hθ₂]
      exact heq
    have hsh_eq : shiftS u₁ = shiftS u₂ :=
      hInjS (hShift_mem u₁ hu₁) (hShift_mem u₂ hu₂) hG_eq
    have hu_eq : u₁ = u₂ := by
      dsimp [shiftS] at hsh_eq
      split_ifs at hsh_eq with h1 h2 h2
      · exact hsh_eq
      · exfalso; linarith [hu₁.1, hu₂.2]
      · exfalso; linarith [hu₂.1, hu₁.2]
      · linarith
    calc θ₁ = θOfS u₁ := (h_sθ θ₁).symm
      _ = θOfS u₂ := by rw [hu_eq]
      _ = θ₂ := h_sθ θ₂
  · 
    intro t ht θ
    have hDerivPer : ∀ (m : ℤ) (u : ℝ),
        deriv (f6IsoFamily B_sum K_poly t) (u + (m : ℝ) * (2 * Real.pi)) =
          deriv (f6IsoFamily B_sum K_poly t) u := by
      intro m u
      have hfn : (fun x => f6IsoFamily B_sum K_poly t (x + (m : ℝ) * (2 * Real.pi))) =
          f6IsoFamily B_sum K_poly t :=
        funext ((hΓ_per_all t).int_mul m)
      rw [← deriv_comp_add_const (f6IsoFamily B_sum K_poly t) ((m : ℝ) * (2 * Real.pi)) u, hfn]
    obtain ⟨s₀, m₀, hs₀, hθ_eq₀⟩ := hShift_Ico θ
    have hShift_Ioc : ∃ (s : ℝ) (m : ℤ),
        s ∈ Set.Ioc (-17 + f6IsoEps) (114 + f6IsoEps) ∧
        θ = θOfS s + (m : ℝ) * (2 * Real.pi) := by
      rcases eq_or_lt_of_le hs₀.1 with h_eq | h_gt
      · refine ⟨114 + f6IsoEps, m₀ - 1, ?_, ?_⟩
        · unfold f6IsoEps; constructor <;> norm_num
        · rw [hθ_eq₀, ← h_eq]
          dsimp [θOfS]
          push_cast
          ring
      · exact ⟨s₀, m₀, ⟨h_gt, le_of_lt hs₀.2⟩, hθ_eq₀⟩
    obtain ⟨s, m, hs, hθ_eq⟩ := hShift_Ioc
    rw [hθ_eq, hDerivPer m (θOfS s)]
    rcases lt_or_ge s (93 - f6IsoEps) with hlt93 | hge93
    · have hcont_s : Continuous sOfΘ :=
        (continuous_const.mul continuous_id).div_const (2 * Real.pi)
      have hopen : IsOpen (sOfΘ ⁻¹' Set.Ioo (-17 + f6IsoEps) (93 - f6IsoEps)) :=
        isOpen_Ioo.preimage hcont_s
      have hmem : θOfS s ∈ sOfΘ ⁻¹' Set.Ioo (-17 + f6IsoEps) (93 - f6IsoEps) := by
        change sOfΘ (θOfS s) ∈ Set.Ioo (-17 + f6IsoEps) (93 - f6IsoEps)
        rw [h_θs s]
        exact ⟨hs.1, hlt93⟩
      have hev : f6IsoFamily B_sum K_poly t =ᶠ[nhds (θOfS s)] K_poly.curve :=
        Filter.eventually_of_mem (hopen.mem_nhds hmem) (fun u hu => by
          have hu_s : sOfΘ u ∈ Set.Icc (-17 + f6IsoEps) (93 - f6IsoEps) :=
            ⟨le_of_lt hu.1, le_of_lt hu.2⟩
          have h := hΓ_shared_eq t (sOfΘ u) hu_s
          rwa [h_sθ u] at h)
      rw [hev.deriv_eq]
      exact K_poly.immersion (θOfS s)
    · rcases lt_or_ge s (95 + f6IsoEps) with hlt95 | hge95
      · exact (hBridge t ht).1 s (Or.inl ⟨hge93, hlt95⟩)
      · rcases le_or_gt s (112 - f6IsoEps) with hle112 | hgt112
        · exact (hBot t ht).1 s ⟨hge95, hle112⟩
        · exact (hBridge t ht).1 s (Or.inr ⟨hgt112, hs.2⟩)
  · 
    ext p
    constructor
    · rintro ⟨θ, rfl⟩
      unfold f6IsoFamily
      rw [hSymm0]
      simp
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, hθ⟩ := hAlpha_surj u
      refine ⟨θ, ?_⟩
      unfold f6IsoFamily
      rw [hSymm0, hθ]
      simp
  · 
    have hΓ1_eq : f6IsoFamily B_sum K_poly 1 = K_poly.curve := by
      funext θ
      unfold f6IsoFamily
      rw [hSymm1]
      simp
    rw [hΓ1_eq]
  · 
    intro t ht
    rw [Set.disjoint_left]
    rintro p ⟨θ, rfl⟩
    obtain ⟨s, m, hs, hθ_eq⟩ := hShift_Ico θ
    have hp_eq : f6IsoFamily B_sum K_poly t θ = f6IsoFamily B_sum K_poly t (θOfS s) := by
      rw [hθ_eq]
      exact (hΓ_per_all t).int_mul m (θOfS s)
    rw [hp_eq]
    rcases hCoverS s hs with z | z | z
    · rw [hΓ_shared_eq t s z]
      exact Set.disjoint_left.mp hKPolyDisj ⟨θOfS s, rfl⟩
    · exact ((hBridge t ht).2.2 s z).2.2
    · exact ((hBot t ht).2.2 s z).2.2

