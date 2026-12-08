import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_flat_top_bulb_charts_and_profile : ∃ (R_bulb ρ_lobe : ℝ → ℝ),
      IsRBGFlatBulbBase R_bulb ρ_lobe ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ∃ (G φ : ℝ × ℝ → ℝ × ℝ), IsRBGFlatBulbChart δ R_bulb G φ :=
by
  let rbgBulbLobeProfile : ℝ → ℝ := fun r =>
    -3 / 16 + (1 / 8) * (r - 6 / 5) +
      (7 / 8) * intervalIntegral (fun t => rbgTrap (25 * (t - 47 / 25))) (47 / 25) r MeasureTheory.volume

  let IsRBGTrapToolkit : Prop :=
    ContDiff ℝ (⊤ : ℕ∞) rbgTrap ∧
    Monotone rbgTrap ∧
    (∀ x : ℝ, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1) ∧
    (∀ x : ℝ, x ≤ 0 → rbgTrap x = 0) ∧
    (∀ x : ℝ, 1 ≤ x → rbgTrap x = 1) ∧
    (∀ x : ℝ, 0 ≤ deriv rbgTrap x ∧ deriv rbgTrap x ≤ 8 / 7)

  let IsRBGLobeRadialSpec : (ℝ → ℝ) → Prop := fun ρ_lobe =>
    ContDiff ℝ (⊤ : ℕ∞) ρ_lobe ∧
    (∀ r : ℝ, 1 / 8 ≤ deriv ρ_lobe r) ∧
    StrictMono ρ_lobe ∧
    (∀ r : ℝ, r ≤ 7 / 4 → ρ_lobe r = -3 / 16 + (1 / 8) * (r - 6 / 5)) ∧
    (∀ r : ℝ, 48 / 25 ≤ r → ρ_lobe r = r - 2) ∧
    (∀ r ∈ Set.Ioo (1 : ℝ) (101 / 50), |ρ_lobe r| ≤ 17 / 80)

  let IsRBGPosDiffeo2Pair : (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) → Prop := fun F F_inv =>
    ContDiff ℝ (⊤ : ℕ∞) F ∧
    ContDiff ℝ (⊤ : ℕ∞) F_inv ∧
    (∀ z : ℝ × ℝ, F_inv (F z) = z) ∧
    (∀ p : ℝ × ℝ, F (F_inv p) = p) ∧
    (∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ F z) ∧ Function.Bijective (fderiv ℝ F z)) ∧
    (∀ p : ℝ × ℝ, 0 < det2Linear (fderiv ℝ F_inv p) ∧ Function.Bijective (fderiv ℝ F_inv p))

  let IsRBGFlatBulbHBotSpec : (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) → Prop := fun H_bot H_bot_inv =>
    IsRBGPosDiffeo2Pair H_bot H_bot_inv ∧
    H_bot (0, 0) = (0, -1) ∧
    H_bot (2, 0) = (0, -3 / 4) ∧
    H_bot (-2, 0) = (0, -5 / 4) ∧
    H_bot (-100, 0) = (0, -27 / 2) ∧
    (∀ Z : ℝ × ℝ, H_bot (Z.1, -Z.2) = (-(H_bot Z).1, (H_bot Z).2)) ∧
    (∀ Z : ℝ × ℝ, 0 < Z.2 → (H_bot Z).1 < 0) ∧
    (∀ Z : ℝ × ℝ, (H_bot Z).2 ≤ -3 / 4 + (1 / 8) * (polarRadius Z - 2)) ∧
    (∀ φ : ℝ,
      let c := fun t : ℝ => H_bot (2 * Real.cos t, 2 * Real.sin t)
      0 < (c φ).1 * (deriv c φ).2 - ((c φ).2 + 1) * (deriv c φ).1) ∧
    (∀ φ : ℝ, 0 < Real.cos φ → (Real.sin φ) ^ 2 ≤ 1 / 10 →
      (H_bot (2 * Real.cos φ, 2 * Real.sin φ)).2 = -3 / 4) ∧
    H_bot (2 * Real.cos (Real.arctan (1 / 3)), 2 * Real.sin (Real.arctan (1 / 3))) =
      (-15 / 8, -3 / 4) ∧
    (∀ φ : ℝ,
      let p := H_bot (2 * Real.cos φ, 2 * Real.sin φ)
      (p.1 / 9) ^ 2 + ((p.2 + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5) ∧
    (∀ r ∈ Set.Ico (48 / 25 : ℝ) (101 / 50), ∀ φ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5),
      H_bot (r * Real.cos φ, r * Real.sin φ) = (-(45 / 8) * φ, -3 / 4 + (1 / 8) * (r - 2))) ∧
    (∀ r ∈ Set.Ioo (48 / 25 : ℝ) (101 / 50), ∀ φ : ℝ,
      1 / 5 ≤ |φ| → |φ| ≤ Real.pi →
      -19 / 25 < (H_bot (r * Real.cos φ, r * Real.sin φ)).2 →
      9 / 8 ≤ |(H_bot (r * Real.cos φ, r * Real.sin φ)).1|) ∧
    (∀ r ∈ Set.Ioo (2 : ℝ) (101 / 50), ∀ φ : ℝ,
      8 / 45 < |φ| → |φ| ≤ Real.pi →
      1 < |(H_bot (r * Real.cos φ, r * Real.sin φ)).1| ∨
      (H_bot (r * Real.cos φ, r * Real.sin φ)).2 < -3 / 4)

  let IsRBGFlatBulbStarSpec : (ℝ × ℝ → ℝ × ℝ) → (ℝ → ℝ) → Prop := fun H_bot R_bulb =>
    ContDiff ℝ (⊤ : ℕ∞) R_bulb ∧
    (∀ ψ : ℝ, R_bulb (ψ + 2 * Real.pi) = R_bulb ψ) ∧
    (∀ ψ : ℝ, 0 < R_bulb ψ) ∧
    (∀ ψ : ℝ, 0 < Real.cos ψ → |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ →
      R_bulb ψ = (1 / 4) / Real.cos ψ) ∧
    (∀ ψ : ℝ, -1 + R_bulb ψ * Real.cos ψ ≤ -3 / 4 ∧
      ((-R_bulb ψ * Real.sin ψ) / 9) ^ 2 +
        ((-1 + R_bulb ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5) ∧
    H_bot '' rbgClosedDisk2 2 =
      {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2}

  let IsRBGFlatBulbShearSpec : ℝ → (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) → Prop := fun δ Θ Θ_inv =>
    IsRBGPosDiffeo2Pair Θ Θ_inv ∧
    (∀ z : ℝ × ℝ, (Θ z).1 ^ 2 + (Θ z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2) ∧
    ∃ g_ang : ℝ → ℝ,
      StrictMono g_ang ∧
      (∀ α : ℝ, g_ang (-α) = -g_ang α) ∧
      (∀ α : ℝ, g_ang (α + 2 * Real.pi) = g_ang α + 2 * Real.pi) ∧
      (∀ α ∈ Set.Icc (-(9 / 8) * δ) ((9 / 8) * δ), g_ang α = (8 / (45 * δ)) * α) ∧
      (∀ r : ℝ, 9 / 5 ≤ r → ∀ α : ℝ,
        Θ (r * Real.cos α, r * Real.sin α) = (r * Real.cos (g_ang α), r * Real.sin (g_ang α)))

  
  
  
  have antideriv_smooth :
      ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ (a : ℝ),
        (∀ x : ℝ, HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun y => ∫ t in a..y, f t) := by
    intro f hf a
    have hderiv : ∀ x : ℝ, HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right
        (hf.continuous.intervalIntegrable a x)
        (hf.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
        hf.continuous.continuousAt
    refine ⟨hderiv, ?_⟩
    have hdiff : Differentiable ℝ (fun y => ∫ t in a..y, f t) := fun x => (hderiv x).differentiableAt
    have hderiv_eq : deriv (fun y => ∫ t in a..y, f t) = f := funext fun x => (hderiv x).deriv
    rw [contDiff_infty]
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ k _ =>
        push_cast
        rw [contDiff_succ_iff_deriv]
        refine ⟨hdiff, ?_, ?_⟩
        · intro htop; exact absurd htop (by simp)
        · rw [hderiv_eq]; exact hf.of_le (by simp)

  have det2Linear_comp :
      ∀ (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        det2Linear (A.comp B) = det2Linear A * det2Linear B := by
    intro A B
    have hdecomp : ∀ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ),
        L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      intro L v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    unfold det2Linear
    simp only [ContinuousLinearMap.comp_apply]
    rw [hdecomp A (B (1, 0)), hdecomp A (B (0, 1))]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have det2Linear_bijective :
      ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), 0 < det2Linear L → Function.Bijective L := by
    intro L hdet
    have hne : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 ≠ 0 := ne_of_gt hdet
    have hL_eq : ∀ v : ℝ × ℝ, L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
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
        rw [div_eq_iff hΔ]; dsimp only [Δ, a, b, c, d]; ring
      · simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [div_eq_iff hΔ]; dsimp only [Δ, a, b, c, d]; ring
    have hRight : Function.RightInverse M L := by
      intro w
      rw [hL_eq (M w)]
      ext
      · simp only [M, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hcomb : (d * w.1 - b * w.2) / Δ * (L (1, 0)).1 + (-c * w.1 + a * w.2) / Δ * (L (0, 1)).1 =
            ((d * w.1 - b * w.2) * a + (-c * w.1 + a * w.2) * b) / Δ := by dsimp only [a, b]; ring
        rw [hcomb, div_eq_iff hΔ]; dsimp only [Δ, a, b, c, d]; ring
      · simp only [M, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hcomb : (d * w.1 - b * w.2) / Δ * (L (1, 0)).2 + (-c * w.1 + a * w.2) / Δ * (L (0, 1)).2 =
            ((d * w.1 - b * w.2) * c + (-c * w.1 + a * w.2) * d) / Δ := by dsimp only [c, d]; ring
        rw [hcomb, div_eq_iff hΔ]; dsimp only [Δ, a, b, c, d]; ring
    exact ⟨hLeft.injective, hRight.surjective⟩

  have upgrade_diffeo :
      ∀ (F : ℝ × ℝ → ℝ × ℝ),
        ContDiff ℝ (⊤ : ℕ∞) F →
        Function.Bijective F →
        (∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ F z)) →
        ∃ F_inv : ℝ × ℝ → ℝ × ℝ, IsRBGPosDiffeo2Pair F F_inv := by
    intro F hF hbijF hdetF
    let F_inv : ℝ × ℝ → ℝ × ℝ := Function.surjInv hbijF.2
    have hR : ∀ p : ℝ × ℝ, F (F_inv p) = p := Function.surjInv_eq hbijF.2
    have hL : ∀ z : ℝ × ℝ, F_inv (F z) = z := fun z => hbijF.1 (hR (F z))
    have hbij_fd : ∀ z : ℝ × ℝ, Function.Bijective (fderiv ℝ F z) := fun z =>
      det2Linear_bijective _ (hdetF z)
    have hFinv_sm : ContDiff ℝ (⊤ : ℕ∞) F_inv := by
      rw [contDiff_iff_contDiffAt]
      intro p₀
      let z₀ := F_inv p₀
      have hFz₀ : F z₀ = p₀ := hR p₀
      let L₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        (LinearEquiv.ofBijective (fderiv ℝ F z₀ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hbij_fd z₀)).toContinuousLinearEquiv
      have hL₀_coe : (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ F z₀ :=
        ContinuousLinearMap.ext fun _ => rfl
      have hfderiv₀ : HasFDerivAt F (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z₀ := by
        rw [hL₀_coe]
        exact ((hF.contDiffAt (x := z₀)).differentiableAt (by simp)).hasFDerivAt
      have hcont₀ : ContDiffAt ℝ (⊤ : ℕ∞) F z₀ := hF.contDiffAt
      let e := hcont₀.toOpenPartialHomeomorph F hfderiv₀ (by simp)
      have hz₀_src : z₀ ∈ e.source := hcont₀.mem_toOpenPartialHomeomorph_source hfderiv₀ (by simp)
      have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = F := hcont₀.toOpenPartialHomeomorph_coe hfderiv₀ (by simp)
      have hp₀_tgt : p₀ ∈ e.target := by rw [← hFz₀, ← he_coe]; exact e.map_source hz₀_src
      have h_symm_p₀ : e.symm p₀ = z₀ := by
        have h1 := e.left_inv hz₀_src
        rwa [he_coe, hFz₀] at h1
      have hsymm_smooth : ContDiffAt ℝ (⊤ : ℕ∞) e.symm p₀ :=
        e.contDiffAt_symm hp₀_tgt
          (by rw [h_symm_p₀]; exact hfderiv₀)
          (by rw [he_coe]; exact hF.contDiffAt)
      apply hsymm_smooth.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hp₀_tgt] with p hp
      have h_eq : F (e.symm p) = p := by rw [← he_coe]; exact e.right_inv hp
      calc F_inv p = F_inv (F (e.symm p)) := by rw [h_eq]
        _ = e.symm p := hL (e.symm p)
    refine ⟨F_inv, hF, hFinv_sm, hL, hR, fun z => ⟨hdetF z, hbij_fd z⟩, ?_⟩
    intro p
    have hcomp_id : HasFDerivAt (fun q : ℝ × ℝ => F (F_inv q))
        ((fderiv ℝ F (F_inv p)).comp (fderiv ℝ F_inv p)) p :=
      ((hF.contDiffAt (x := F_inv p)).differentiableAt (by simp)).hasFDerivAt.comp p
        ((hFinv_sm.contDiffAt (x := p)).differentiableAt (by simp)).hasFDerivAt
    have hid : HasFDerivAt (fun q : ℝ × ℝ => F (F_inv q)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
      have heq : (fun q : ℝ × ℝ => F (F_inv q)) = id := funext hR
      rw [heq]
      exact hasFDerivAt_id p
    have hL_eq : (fderiv ℝ F (F_inv p)).comp (fderiv ℝ F_inv p) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      hcomp_id.unique hid
    have hdet_prod : det2Linear (fderiv ℝ F (F_inv p)) * det2Linear (fderiv ℝ F_inv p) = 1 := by
      rw [← det2Linear_comp, hL_eq]
      unfold det2Linear
      simp
    have hposF : 0 < det2Linear (fderiv ℝ F (F_inv p)) := hdetF (F_inv p)
    have hposFinv : 0 < det2Linear (fderiv ℝ F_inv p) := by nlinarith
    exact ⟨hposFinv, det2Linear_bijective _ hposFinv⟩

  have comp_diffeo :
      ∀ {F F_inv G G_inv : ℝ × ℝ → ℝ × ℝ},
        IsRBGPosDiffeo2Pair F F_inv →
        IsRBGPosDiffeo2Pair G G_inv →
        IsRBGPosDiffeo2Pair (fun z => F (G z)) (fun p => G_inv (F_inv p)) := by
    rintro F F_inv G G_inv
      ⟨hF_sm, hFinv_sm, hFL, hFR, hF_fd, hFinv_fd⟩
      ⟨hG_sm, hGinv_sm, hGL, hGR, hG_fd, hGinv_fd⟩
    refine ⟨hF_sm.comp hG_sm, hGinv_sm.comp hFinv_sm,
      fun z => by dsimp; rw [hFL, hGL],
      fun p => by dsimp; rw [hGR, hFR], ?_, ?_⟩
    · intro z
      have hfd : HasFDerivAt (fun w => F (G w)) ((fderiv ℝ F (G z)).comp (fderiv ℝ G z)) z :=
        ((hF_sm.contDiffAt (x := G z)).differentiableAt (by simp)).hasFDerivAt.comp z
          ((hG_sm.contDiffAt (x := z)).differentiableAt (by simp)).hasFDerivAt
      rw [hfd.fderiv, det2Linear_comp]
      exact ⟨mul_pos (hF_fd (G z)).1 (hG_fd z).1, (hF_fd (G z)).2.comp (hG_fd z).2⟩
    · intro p
      have hfd : HasFDerivAt (fun q => G_inv (F_inv q))
          ((fderiv ℝ G_inv (F_inv p)).comp (fderiv ℝ F_inv p)) p :=
        ((hGinv_sm.contDiffAt (x := F_inv p)).differentiableAt (by simp)).hasFDerivAt.comp p
          ((hFinv_sm.contDiffAt (x := p)).differentiableAt (by simp)).hasFDerivAt
      rw [hfd.fderiv, det2Linear_comp]
      exact ⟨mul_pos (hGinv_fd (F_inv p)).1 (hFinv_fd p).1,
             (hGinv_fd (F_inv p)).2.comp (hFinv_fd p).2⟩

  have polar_reconstruct :
      ∀ z : ℝ × ℝ,
        (polarRadius z * Real.cos (polarAngle z),
         polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z
    by_cases hz0 : z.1 = 0 ∧ z.2 = 0
    · have hrad : polarRadius z = 0 := by unfold polarRadius; rw [hz0.1, hz0.2]; simp
      ext <;> simp [hrad, hz0.1, hz0.2]
    · unfold polarAngle
      split_ifs with h1 h2 h3
      · have hpos : 0 < z.1 := h1
        have hrad : polarRadius z = z.1 * Real.sqrt (1 + (z.2 / z.1) ^ 2) := by
          unfold polarRadius
          have hsq : z.1 ^ 2 + z.2 ^ 2 = z.1 ^ 2 * (1 + (z.2 / z.1) ^ 2) := by field_simp [ne_of_gt hpos]
          rw [hsq, Real.sqrt_mul (sq_nonneg z.1), Real.sqrt_sq (le_of_lt hpos)]
        have hden : Real.sqrt (1 + (z.2 / z.1) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        rw [hrad, Real.cos_arctan, Real.sin_arctan]
        ext <;> field_simp [ne_of_gt hpos, hden]
      · have hpos : 0 < z.2 := h2
        have hrad : polarRadius z = z.2 * Real.sqrt (1 + (z.1 / z.2) ^ 2) := by
          unfold polarRadius
          have hsq : z.1 ^ 2 + z.2 ^ 2 = z.2 ^ 2 * (1 + (z.1 / z.2) ^ 2) := by
            field_simp [ne_of_gt hpos]; ring
          rw [hsq, Real.sqrt_mul (sq_nonneg z.2), Real.sqrt_sq (le_of_lt hpos)]
        have hden : Real.sqrt (1 + (z.1 / z.2) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        rw [hrad, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
        ext <;> field_simp [ne_of_gt hpos, hden]
      · have hneg : z.1 < 0 := h3
        have hrad : polarRadius z = (-z.1) * Real.sqrt (1 + (z.2 / z.1) ^ 2) := by
          unfold polarRadius
          have hsq : z.1 ^ 2 + z.2 ^ 2 = (-z.1) ^ 2 * (1 + (z.2 / z.1) ^ 2) := by field_simp [ne_of_lt hneg]
          rw [hsq, Real.sqrt_mul (sq_nonneg (-z.1)), Real.sqrt_sq (by linarith)]
        have hden : Real.sqrt (1 + (z.2 / z.1) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        rw [hrad, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_arctan, Real.sin_arctan]
        generalize Real.sqrt (1 + (z.2 / z.1) ^ 2) = s at hden ⊢
        ext <;> field_simp [ne_of_lt hneg, hden] <;> ring
      · have hz1 : z.1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
        have hz2_lt : z.2 < 0 := by
          rcases lt_or_eq_of_le (not_lt.mp h2) with hlt | heq
          · exact hlt
          · exact False.elim (hz0 ⟨hz1, heq⟩)
        have hrad : polarRadius z = -z.2 := by
          unfold polarRadius
          rw [hz1, zero_pow two_ne_zero, zero_add, show z.2 ^ 2 = (-z.2) ^ 2 by ring,
              Real.sqrt_sq (by linarith)]
        rw [hrad, hz1, zero_div, Real.arctan_zero, sub_zero, Real.cos_neg, Real.sin_neg,
            Real.cos_pi_div_two, Real.sin_pi_div_two]
        ext <;> simp [hz1]

  have polarAngle_mem :
      ∀ z : ℝ × ℝ, polarAngle z ∈ Set.Ico (-(Real.pi / 2)) (3 * Real.pi / 2) := by
    intro z
    unfold polarAngle
    split_ifs with h1 h2 h3
    · have ha1 := Real.neg_pi_div_two_lt_arctan (z.2 / z.1)
      have ha2 := Real.arctan_lt_pi_div_two (z.2 / z.1)
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · have ha1 := Real.neg_pi_div_two_lt_arctan (z.1 / z.2)
      have ha2 := Real.arctan_lt_pi_div_two (z.1 / z.2)
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · have hz2_le : z.2 ≤ 0 := not_lt.mp h2
      have hdiv_nonneg : 0 ≤ z.2 / z.1 := div_nonneg_of_nonpos hz2_le (le_of_lt h3)
      have ha1 : 0 ≤ Real.arctan (z.2 / z.1) := Real.arctan_nonneg.mpr hdiv_nonneg
      have ha2 := Real.arctan_lt_pi_div_two (z.2 / z.1)
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · have hz1 : z.1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
      rw [hz1, zero_div, Real.arctan_zero, sub_zero]
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩

  have angle_eq_mod_two_pi :
      ∀ {α β : ℝ}, Real.cos α = Real.cos β → Real.sin α = Real.sin β →
        ∃ k : ℤ, α = β + k * (2 * Real.pi) := by
    intro α β hcos hsin
    have hexp : Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp at him
    linarith

  
  
  
  have step_s2 : IsRBGTrapToolkit ∧ IsRBGLobeRadialSpec rbgBulbLobeProfile := by
    have symmStep_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)

    have symmStep_symm : ∀ x : ℝ, symmStep x + symmStep (1 - x) = 1 := by
      intro x
      unfold symmStep
      have h : 1 - (1 - x) = x := by ring
      rw [h]; ring

    have symmStep_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
          Real.smoothTransition.one_of_one_le (by linarith)]
      ring

    have symmStep_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring

    have symmStep_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x
      unfold symmStep
      constructor <;>
        linarith [Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x,
                  Real.smoothTransition.nonneg (1 - x), Real.smoothTransition.le_one (1 - x)]

    obtain ⟨hS_deriv, _⟩ := antideriv_smooth symmStep symmStep_smooth 0
    set S_step : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, symmStep t

    have hS_one : S_step 1 = 1 / 2 := by
      let E : ℝ → ℝ := fun x => S_step x - S_step (1 - x) - x
      have hE_deriv : ∀ x : ℝ, HasDerivAt E 0 x := by
        intro x
        have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have h3 : HasDerivAt (fun y : ℝ => S_step (1 - y)) (symmStep (1 - x) * (-1)) x :=
          (hS_deriv (1 - x)).comp x h2
        exact (((hS_deriv x).sub h3).sub (hasDerivAt_id x)).congr_deriv
          (by linarith [symmStep_symm x])
      have hE_const : E 1 = E 0 :=
        is_const_of_deriv_eq_zero (fun x => (hE_deriv x).differentiableAt)
          (fun x => (hE_deriv x).deriv) 1 0
      have hS0 : S_step 0 = 0 := intervalIntegral.integral_same
      dsimp [E] at hE_const
      norm_num [hS0] at hE_const
      linarith

    set g_trap : ℝ → ℝ := fun t => symmStep (8 * t) * symmStep (8 * (1 - t))
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g_trap := by
      dsimp [g_trap]
      exact (symmStep_smooth.comp (contDiff_const.mul contDiff_id)).mul
        (symmStep_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

    have hg_bounds : ∀ t : ℝ, 0 ≤ g_trap t ∧ g_trap t ≤ 1 := by
      intro t
      have h1 := symmStep_bounds (8 * t)
      have h2 := symmStep_bounds (8 * (1 - t))
      exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

    have hg_zero_lo : ∀ t : ℝ, t ≤ 0 → g_trap t = 0 := by
      intro t ht; dsimp [g_trap]; rw [symmStep_zero (8 * t) (by linarith), zero_mul]

    have hg_zero_hi : ∀ t : ℝ, 1 ≤ t → g_trap t = 0 := by
      intro t ht; dsimp [g_trap]; rw [symmStep_zero (8 * (1 - t)) (by linarith), mul_zero]

    have hg_symm : ∀ t : ℝ, g_trap (1 - t) = g_trap t := by
      intro t; dsimp [g_trap]; have h : 1 - (1 - t) = t := by ring
      rw [h, mul_comm]

    have hg_int_lo : ∫ t in (0 : ℝ)..(1 / 8), g_trap t = 1 / 16 := by
      have hcongr : ∫ t in (0 : ℝ)..(1 / 8), g_trap t = ∫ t in (0 : ℝ)..(1 / 8), symmStep (8 * t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [g_trap]
        rw [symmStep_one (8 * (1 - t)) (by linarith [ht.2]), mul_one]
      rw [hcongr]
      have hFTC : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 8),
          HasDerivAt (fun y : ℝ => (1 / 8 : ℝ) * S_step (8 * y)) (symmStep (8 * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun y : ℝ => 8 * y) 8 t :=
          ((hasDerivAt_id t).const_mul (8 : ℝ)).congr_deriv (by ring)
        exact (((hS_deriv (8 * t)).comp t hlin).const_mul (1 / 8 : ℝ)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC
        ((symmStep_smooth.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hS0 : S_step 0 = 0 := intervalIntegral.integral_same
      norm_num [hS0, hS_one]

    have hg_int_mid : ∫ t in (1 / 8 : ℝ)..(7 / 8), g_trap t = 3 / 4 := by
      have hcongr : ∫ t in (1 / 8 : ℝ)..(7 / 8), g_trap t = ∫ _ in (1 / 8 : ℝ)..(7 / 8), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [g_trap]
        rw [symmStep_one (8 * t) (by linarith [ht.1]),
            symmStep_one (8 * (1 - t)) (by linarith [ht.2]), mul_one]
      rw [hcongr]; norm_num

    have hg_int_hi : ∫ t in (7 / 8 : ℝ)..1, g_trap t = 1 / 16 := by
      have hcongr : ∫ t in (7 / 8 : ℝ)..1, g_trap t = ∫ t in (7 / 8 : ℝ)..1, symmStep (8 * (1 - t)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [g_trap]
        rw [symmStep_one (8 * t) (by linarith [ht.1]), one_mul]
      rw [hcongr]
      have hFTC : ∀ t ∈ Set.uIcc (7 / 8 : ℝ) 1,
          HasDerivAt (fun y : ℝ => -(1 / 8 : ℝ) * S_step (8 * (1 - y))) (symmStep (8 * (1 - t))) t := by
        intro t _
        have hlin : HasDerivAt (fun y : ℝ => 8 * (1 - y)) (-8) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (8 : ℝ)).congr_deriv (by ring)
        exact (((hS_deriv (8 * (1 - t))).comp t hlin).const_mul (-(1 / 8 : ℝ))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC
        ((symmStep_smooth.continuous.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
      have hS0 : S_step 0 = 0 := intervalIntegral.integral_same
      norm_num [hS0, hS_one]

    have hg_int_one : ∫ t in (0 : ℝ)..1, g_trap t = 7 / 8 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 8))
        (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 / 8) (7 / 8))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (7 / 8))
        (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (7 / 8) 1)
      linarith [hg_int_lo, hg_int_mid, hg_int_hi]

    obtain ⟨hG_deriv, hG_smooth⟩ := antideriv_smooth g_trap hg_smooth 0
    have hTrap_eq : rbgTrap = fun x => (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, g_trap t := rfl

    have hTrap_smooth : ContDiff ℝ (⊤ : ℕ∞) rbgTrap := by
      rw [hTrap_eq]; exact contDiff_const.mul hG_smooth

    have hTrap_hasDeriv : ∀ x : ℝ, HasDerivAt rbgTrap ((8 / 7 : ℝ) * g_trap x) x := by
      intro x; rw [hTrap_eq]; exact (hG_deriv x).const_mul (8 / 7 : ℝ)

    have hTrap_deriv_bounds : ∀ x : ℝ, 0 ≤ deriv rbgTrap x ∧ deriv rbgTrap x ≤ 8 / 7 := by
      intro x
      rw [(hTrap_hasDeriv x).deriv]
      have hb := hg_bounds x
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

    have hTrap_mono : Monotone rbgTrap :=
      monotone_of_deriv_nonneg (fun x => (hTrap_hasDeriv x).differentiableAt)
        (fun x => (hTrap_deriv_bounds x).1)

    have hTrap_zero : ∀ x : ℝ, x ≤ 0 → rbgTrap x = 0 := by
      intro x hx
      unfold rbgTrap
      have hcongr : ∫ t in (0 : ℝ)..x, g_trap t = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hx] at ht
        exact hg_zero_lo t ht.2
      change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, g_trap t = 0
      rw [hcongr]; simp

    have hTrap_one : ∀ x : ℝ, 1 ≤ x → rbgTrap x = 1 := by
      intro x hx
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hg_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) 1 x)
      have htail : ∫ t in (1 : ℝ)..x, g_trap t = 0 := by
        have hcongr : ∫ t in (1 : ℝ)..x, g_trap t = ∫ _ in (1 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hx] at ht
          exact hg_zero_hi t ht.1
        rw [hcongr]; simp
      unfold rbgTrap
      change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, g_trap t = 1
      rw [← hsplit, hg_int_one, htail]; norm_num

    have hTrap_bounds : ∀ x : ℝ, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1 := by
      intro x
      refine ⟨?_, ?_⟩
      · calc (0 : ℝ) = rbgTrap (min x 0) := (hTrap_zero _ (min_le_right x 0)).symm
          _ ≤ rbgTrap x := hTrap_mono (min_le_left x 0)
      · calc rbgTrap x ≤ rbgTrap (max x 1) := hTrap_mono (le_max_left x 1)
          _ = 1 := hTrap_one _ (le_max_right x 1)

    have hTrap_tk : IsRBGTrapToolkit :=
      ⟨hTrap_smooth, hTrap_mono, hTrap_bounds, hTrap_zero, hTrap_one, hTrap_deriv_bounds⟩

    have hTrap_symm : ∀ x : ℝ, rbgTrap x + rbgTrap (1 - x) = 1 := by
      let F_sym : ℝ → ℝ := fun x => rbgTrap x + rbgTrap (1 - x)
      have hF_deriv : ∀ x : ℝ, HasDerivAt F_sym 0 x := by
        intro x
        have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => rbgTrap (1 - y)) ((8 / 7 : ℝ) * g_trap (1 - x) * (-1)) x :=
          (hTrap_hasDeriv (1 - x)).comp x hlin
        exact ((hTrap_hasDeriv x).add h2).congr_deriv (by rw [hg_symm x]; ring)
      intro x
      have hconst : F_sym x = F_sym 0 :=
        is_const_of_deriv_eq_zero (fun y => (hF_deriv y).differentiableAt)
          (fun y => (hF_deriv y).deriv) x 0
      dsimp [F_sym] at hconst
      rw [hconst, hTrap_zero 0 le_rfl, show (1 : ℝ) - 0 = 1 by ring, hTrap_one 1 le_rfl, zero_add]

    obtain ⟨hT_deriv, _⟩ := antideriv_smooth rbgTrap hTrap_smooth 0
    set T_trap : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, rbgTrap t

    have hT_one : T_trap 1 = 1 / 2 := by
      let E : ℝ → ℝ := fun x => T_trap x - T_trap (1 - x) - x
      have hE_deriv : ∀ x : ℝ, HasDerivAt E 0 x := by
        intro x
        have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have h3 : HasDerivAt (fun y : ℝ => T_trap (1 - y)) (rbgTrap (1 - x) * (-1)) x :=
          (hT_deriv (1 - x)).comp x h2
        exact (((hT_deriv x).sub h3).sub (hasDerivAt_id x)).congr_deriv
          (by linarith [hTrap_symm x])
      have hE_const : E 1 = E 0 :=
        is_const_of_deriv_eq_zero (fun x => (hE_deriv x).differentiableAt)
          (fun x => (hE_deriv x).deriv) 1 0
      have hT0 : T_trap 0 = 0 := intervalIntegral.integral_same
      dsimp [E] at hE_const
      norm_num [hT0] at hE_const
      linarith

    set f_lobe : ℝ → ℝ := fun t => rbgTrap (25 * (t - 47 / 25))
    have hf_lobe_smooth : ContDiff ℝ (⊤ : ℕ∞) f_lobe :=
      hTrap_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

    obtain ⟨hIlobe_deriv, hIlobe_smooth⟩ := antideriv_smooth f_lobe hf_lobe_smooth (47 / 25)

    have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) rbgBulbLobeProfile := by
      dsimp only [rbgBulbLobeProfile]
      exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
        (contDiff_const.mul hIlobe_smooth)

    have hρ_hasDeriv : ∀ r : ℝ, HasDerivAt rbgBulbLobeProfile (1 / 8 + (7 / 8) * f_lobe r) r := by
      intro r
      dsimp only [rbgBulbLobeProfile]
      have h1 : HasDerivAt (fun x : ℝ => -3 / 16 + (1 / 8) * (x - 6 / 5)) (1 / 8) r :=
        ((hasDerivAt_const r (-3 / 16 : ℝ)).add
          (((hasDerivAt_id r).sub (hasDerivAt_const r (6 / 5 : ℝ))).const_mul (1 / 8 : ℝ))).congr_deriv
          (by ring)
      exact h1.add ((hIlobe_deriv r).const_mul (7 / 8 : ℝ))

    have hρ_deriv_ge : ∀ r : ℝ, 1 / 8 ≤ deriv rbgBulbLobeProfile r := by
      intro r
      rw [(hρ_hasDeriv r).deriv]
      have hb := (hTrap_bounds (25 * (r - 47 / 25))).1
      dsimp [f_lobe]
      linarith

    have hρ_strictMono : StrictMono rbgBulbLobeProfile :=
      strictMono_of_deriv_pos (fun r => by linarith [hρ_deriv_ge r])

    have hρ_lo : ∀ r : ℝ, r ≤ 7 / 4 → rbgBulbLobeProfile r = -3 / 16 + (1 / 8) * (r - 6 / 5) := by
      intro r hr
      have hzero : ∫ t in (47 / 25 : ℝ)..r, f_lobe t = 0 := by
        have hcongr : ∫ t in (47 / 25 : ℝ)..r, f_lobe t = ∫ _ in (47 / 25 : ℝ)..r, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_ge (by linarith)] at ht
          exact hTrap_zero _ (by linarith [ht.2])
        rw [hcongr]; simp
      dsimp only [rbgBulbLobeProfile]
      change -3 / 16 + (1 / 8) * (r - 6 / 5) + (7 / 8) * ∫ t in (47 / 25 : ℝ)..r, f_lobe t = _
      rw [hzero]; ring

    have hρ_hi : ∀ r : ℝ, 48 / 25 ≤ r → rbgBulbLobeProfile r = r - 2 := by
      intro r hr
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_lobe_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (47 / 25) (48 / 25))
        (hf_lobe_smooth.continuous.intervalIntegrable (μ := MeasureTheory.volume) (48 / 25) r)
      have hmid : ∫ t in (47 / 25 : ℝ)..(48 / 25), f_lobe t = 1 / 50 := by
        have hFTC : ∀ t ∈ Set.uIcc (47 / 25 : ℝ) (48 / 25),
            HasDerivAt (fun y : ℝ => (1 / 25 : ℝ) * T_trap (25 * (y - 47 / 25))) (f_lobe t) t := by
          intro t _
          have hlin : HasDerivAt (fun y : ℝ => 25 * (y - 47 / 25)) 25 t :=
            (((hasDerivAt_id t).sub (hasDerivAt_const t (47 / 25 : ℝ))).const_mul (25 : ℝ)).congr_deriv
              (by ring)
          exact (((hT_deriv (25 * (t - 47 / 25))).comp t hlin).const_mul (1 / 25 : ℝ)).congr_deriv
            (by dsimp [f_lobe]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC
          (hf_lobe_smooth.continuous.intervalIntegrable _ _)]
        have hT0 : T_trap 0 = 0 := intervalIntegral.integral_same
        have harg1 : (25 : ℝ) * (48 / 25 - 47 / 25) = 1 := by ring
        have harg0 : (25 : ℝ) * (47 / 25 - 47 / 25) = 0 := by ring
        rw [harg1, harg0, hT_one, hT0]; ring
      have htail : ∫ t in (48 / 25 : ℝ)..r, f_lobe t = r - 48 / 25 := by
        have hcongr : ∫ t in (48 / 25 : ℝ)..r, f_lobe t = ∫ _ in (48 / 25 : ℝ)..r, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hr] at ht
          exact hTrap_one _ (by linarith [ht.1])
        rw [hcongr]; simp
      dsimp only [rbgBulbLobeProfile]
      change -3 / 16 + (1 / 8) * (r - 6 / 5) + (7 / 8) * ∫ t in (47 / 25 : ℝ)..r, f_lobe t = r - 2
      rw [← hsplit, hmid, htail]; ring

    have hρ_abs : ∀ r ∈ Set.Ioo (1 : ℝ) (101 / 50), |rbgBulbLobeProfile r| ≤ 17 / 80 := by
      intro r ⟨hr1, hr2⟩
      have hv1 : rbgBulbLobeProfile 1 = -17 / 80 := by rw [hρ_lo 1 (by norm_num)]; ring
      have hv2 : rbgBulbLobeProfile (101 / 50) = 1 / 50 := by rw [hρ_hi (101 / 50) (by norm_num)]; ring
      have hlt1 : -17 / 80 < rbgBulbLobeProfile r := by rw [← hv1]; exact hρ_strictMono hr1
      have hlt2 : rbgBulbLobeProfile r < 1 / 50 := by rw [← hv2]; exact hρ_strictMono hr2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

    exact ⟨hTrap_tk, hρ_smooth, hρ_deriv_ge, hρ_strictMono, hρ_lo, hρ_hi, hρ_abs⟩

  obtain ⟨hTrap_toolkit, hLobe⟩ := step_s2

  
  
  
  have step_s3 : ∃ (H_bot H_bot_inv : ℝ × ℝ → ℝ × ℝ), IsRBGFlatBulbHBotSpec H_bot H_bot_inv := by
    rcases hTrap_toolkit with ⟨hTrap_sm, hTrap_mono, hTrap_bounds, hTrap_zero, hTrap_one, hTrap_dbounds⟩

    let c_r : ℝ → ℝ := fun s => rbgTrap ((100 / 99) * (s - 9 / 4))
    let b_ang : ℝ → ℝ := fun q => 1 - rbgTrap ((10 / 3) * (q - 1 / 10))

    have hc_r_sm : ContDiff ℝ (⊤ : ℕ∞) c_r :=
      hTrap_sm.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hb_ang_sm : ContDiff ℝ (⊤ : ℕ∞) b_ang :=
      contDiff_const.sub (hTrap_sm.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

    have hc_r_bounds : ∀ s : ℝ, 0 ≤ c_r s ∧ c_r s ≤ 1 := fun s => hTrap_bounds _
    have hc_r_zero : ∀ s : ℝ, s ≤ 9 / 4 → c_r s = 0 := fun s hs => hTrap_zero _ (by linarith)
    have hc_r_one : ∀ s : ℝ, 81 / 25 ≤ s → c_r s = 1 := fun s hs => hTrap_one _ (by linarith)
    have hc_r_mono : Monotone c_r := fun a b hab => hTrap_mono (by linarith)
    have hc_r_deriv_nonneg : ∀ s : ℝ, 0 ≤ deriv c_r s := by
      intro s
      have hlin : HasDerivAt (fun x : ℝ => (100 / 99 : ℝ) * (x - 9 / 4)) (100 / 99) s :=
        (((hasDerivAt_id s).sub (hasDerivAt_const s (9 / 4 : ℝ))).const_mul (100 / 99 : ℝ)).congr_deriv
          (by ring)
      have htrap_at : HasDerivAt rbgTrap (deriv rbgTrap ((100 / 99) * (s - 9 / 4))) ((100 / 99) * (s - 9 / 4)) :=
        ((hTrap_sm.contDiffAt (x := (100 / 99) * (s - 9 / 4))).differentiableAt (by simp)).hasDerivAt
      have hcomp : HasDerivAt (rbgTrap ∘ fun x : ℝ => (100 / 99) * (x - 9 / 4))
          ((100 / 99 : ℝ) • deriv rbgTrap ((100 / 99) * (s - 9 / 4))) s :=
        htrap_at.scomp s hlin
      have hc_r_eq : c_r = rbgTrap ∘ fun x : ℝ => (100 / 99) * (x - 9 / 4) := rfl
      rw [hc_r_eq, hcomp.deriv, smul_eq_mul]
      have hd := (hTrap_dbounds ((100 / 99) * (s - 9 / 4))).1
      linarith

    have hb_ang_bounds : ∀ q : ℝ, 0 ≤ b_ang q ∧ b_ang q ≤ 1 := by
      intro q; have h := hTrap_bounds ((10 / 3) * (q - 1 / 10)); dsimp [b_ang]; exact ⟨by linarith, by linarith⟩
    have hb_ang_one : ∀ q : ℝ, q ≤ 1 / 10 → b_ang q = 1 := by
      intro q hq; dsimp [b_ang]; rw [hTrap_zero _ (by linarith)]; ring
    have hb_ang_zero : ∀ q : ℝ, 2 / 5 ≤ q → b_ang q = 0 := by
      intro q hq; dsimp [b_ang]; rw [hTrap_one _ (by linarith)]; ring

    let A_dir : ℝ × ℝ → ℝ := fun Z =>
      if 0 < Z.1 ∧ 0 < Z.1 ^ 2 + Z.2 ^ 2 then
        b_ang (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2)) * (Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 - 1)
      else 0

    let lam : ℝ × ℝ → ℝ := fun Z =>
      if 0 < Z.1 ∧ 1 < Z.1 ^ 2 + Z.2 ^ 2 then
        1 + c_r (Z.1 ^ 2 + Z.2 ^ 2) * b_ang (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2)) *
          (Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 - 1)
      else 1

    have hlam_decomp : ∀ Z : ℝ × ℝ, lam Z = 1 + c_r (Z.1 ^ 2 + Z.2 ^ 2) * A_dir Z := by
      intro Z
      dsimp [lam, A_dir]
      by_cases h1 : 0 < Z.1
      · by_cases h2 : 1 < Z.1 ^ 2 + Z.2 ^ 2
        · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, by linarith⟩]; ring
        · rw [if_neg (fun h => h2 h.2), hc_r_zero _ (by linarith)]; ring
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]; ring

    have hA_dir_nonneg : ∀ Z : ℝ × ℝ, 0 ≤ A_dir Z := by
      intro Z
      dsimp [A_dir]
      split_ifs with h
      · apply mul_nonneg (hb_ang_bounds _).1
        have hZ1_le : Z.1 ≤ Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) := by
          calc Z.1 = Real.sqrt (Z.1 ^ 2) := (Real.sqrt_sq (le_of_lt h.1)).symm
            _ ≤ Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Z.2])
        have hdiv : 1 ≤ Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 := (one_le_div h.1).mpr hZ1_le
        linarith
      · exact le_rfl

    have hlam_ge1 : ∀ Z : ℝ × ℝ, 1 ≤ lam Z := by
      intro Z
      rw [hlam_decomp Z]
      have := mul_nonneg (hc_r_bounds (Z.1 ^ 2 + Z.2 ^ 2)).1 (hA_dir_nonneg Z)
      linarith

    have hA_dir_scale : ∀ (Z : ℝ × ℝ) {t : ℝ}, 0 < t → A_dir (t • Z) = A_dir Z := by
      intro Z t ht
      dsimp [A_dir]
      have hcond : (0 < t * Z.1 ∧ 0 < (t * Z.1) ^ 2 + (t * Z.2) ^ 2) ↔
          (0 < Z.1 ∧ 0 < Z.1 ^ 2 + Z.2 ^ 2) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hsq : (t * Z.1) ^ 2 + (t * Z.2) ^ 2 = t ^ 2 * (Z.1 ^ 2 + Z.2 ^ 2) := by ring
          rw [hsq] at h2
          exact ⟨pos_of_mul_pos_right h1 (le_of_lt ht),
                 pos_of_mul_pos_right h2 (by positivity)⟩
        · rintro ⟨h1, h2⟩
          have hsq : (t * Z.1) ^ 2 + (t * Z.2) ^ 2 = t ^ 2 * (Z.1 ^ 2 + Z.2 ^ 2) := by ring
          rw [hsq]
          exact ⟨mul_pos ht h1, mul_pos (sq_pos_of_pos ht) h2⟩
      by_cases hc : 0 < Z.1 ∧ 0 < Z.1 ^ 2 + Z.2 ^ 2
      · rw [if_pos (hcond.mpr hc), if_pos hc]
        have hsq : (t * Z.1) ^ 2 + (t * Z.2) ^ 2 = t ^ 2 * (Z.1 ^ 2 + Z.2 ^ 2) := by ring
        have hne_t : t ≠ 0 := ne_of_gt ht
        have hne_r : Z.1 ^ 2 + Z.2 ^ 2 ≠ 0 := ne_of_gt hc.2
        have hne_z1 : Z.1 ≠ 0 := ne_of_gt hc.1
        have hq : (t * Z.2) ^ 2 / ((t * Z.1) ^ 2 + (t * Z.2) ^ 2) = Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2) := by
          rw [hsq]; field_simp [hne_t, hne_r]
        have hrt : Real.sqrt ((t * Z.1) ^ 2 + (t * Z.2) ^ 2) / (t * Z.1) =
            Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 := by
          rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq (le_of_lt ht)]
          field_simp [hne_t, hne_z1]
        rw [hq, hrt]
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]

    have hlam_sm : ContDiff ℝ (⊤ : ℕ∞) lam := by
      rw [contDiff_iff_contDiffAt]
      intro Z₀
      have hnorm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun Z : ℝ × ℝ => Z.1 ^ 2 + Z.2 ^ 2) :=
        (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
      by_cases hU1 : 0 < Z₀.1 ∧ 1 < Z₀.1 ^ 2 + Z₀.2 ^ 2
      · let U₁ : Set (ℝ × ℝ) := {Z | 0 < Z.1 ∧ 1 < Z.1 ^ 2 + Z.2 ^ 2}
        have hU1_open : IsOpen U₁ :=
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_const hnorm_sm.continuous)
        let lam_pos : ℝ × ℝ → ℝ := fun Z =>
          1 + c_r (Z.1 ^ 2 + Z.2 ^ 2) * b_ang (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2)) *
            (Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 - 1)
        have hne_r : Z₀.1 ^ 2 + Z₀.2 ^ 2 ≠ 0 := by linarith [hU1.2]
        have hne_z1 : Z₀.1 ≠ 0 := ne_of_gt hU1.1
        have hcr_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun Z : ℝ × ℝ => c_r (Z.1 ^ 2 + Z.2 ^ 2)) Z₀ :=
          hc_r_sm.contDiffAt.comp Z₀ hnorm_sm.contDiffAt
        have hbang_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun Z : ℝ × ℝ => b_ang (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2))) Z₀ :=
          hb_ang_sm.contDiffAt.comp Z₀ ((contDiff_snd.pow 2).contDiffAt.div hnorm_sm.contDiffAt hne_r)
        have hrad_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun Z : ℝ × ℝ => Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 - 1) Z₀ :=
          ((hnorm_sm.contDiffAt.sqrt hne_r).div contDiff_fst.contDiffAt hne_z1).sub contDiffAt_const
        have hpos_sm : ContDiffAt ℝ (⊤ : ℕ∞) lam_pos Z₀ :=
          contDiffAt_const.add ((hcr_at.mul hbang_at).mul hrad_at)
        apply hpos_sm.congr_of_eventuallyEq
        filter_upwards [hU1_open.mem_nhds hU1] with Z hZ
        have hZ' : 0 < Z.1 ∧ 1 < Z.1 ^ 2 + Z.2 ^ 2 := hZ
        dsimp [lam, lam_pos]
        rw [if_pos hZ']
      · by_cases hU2 : Z₀.1 ^ 2 + Z₀.2 ^ 2 < 9 / 4
        · let U₂ : Set (ℝ × ℝ) := {Z | Z.1 ^ 2 + Z.2 ^ 2 < 9 / 4}
          have hU2_open : IsOpen U₂ := isOpen_lt hnorm_sm.continuous continuous_const
          apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
          filter_upwards [hU2_open.mem_nhds hU2] with Z hZ
          have hZ' : Z.1 ^ 2 + Z.2 ^ 2 < 9 / 4 := hZ
          rw [hlam_decomp Z, hc_r_zero _ (le_of_lt hZ'), zero_mul, add_zero]
        · by_cases hU4 : Z₀.1 < 0
          · let U₄ : Set (ℝ × ℝ) := {Z | Z.1 < 0}
            have hU4_open : IsOpen U₄ := isOpen_lt continuous_fst continuous_const
            apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
            filter_upwards [hU4_open.mem_nhds hU4] with Z hZ
            have hZ' : Z.1 < 0 := hZ
            dsimp [lam]; rw [if_neg (fun h => not_lt_of_gt hZ' h.1)]
          · have hZ0_eq : Z₀.1 = 0 := by
              have hge0 : 0 ≤ Z₀.1 := not_lt.mp hU4
              rcases eq_or_lt_of_le hge0 with heq | hpos
              · exact heq.symm
              · exact False.elim (hU1 ⟨hpos, by linarith [not_lt.mp hU2]⟩)
            have hU3 : (2 / 5 : ℝ) * (Z₀.1 ^ 2 + Z₀.2 ^ 2) < Z₀.2 ^ 2 := by
              have hge : 9 / 4 ≤ Z₀.1 ^ 2 + Z₀.2 ^ 2 := not_lt.mp hU2
              rw [hZ0_eq] at hge ⊢
              linarith
            let U₃ : Set (ℝ × ℝ) := {Z | (2 / 5 : ℝ) * (Z.1 ^ 2 + Z.2 ^ 2) < Z.2 ^ 2}
            have hU3_open : IsOpen U₃ :=
              isOpen_lt (continuous_const.mul hnorm_sm.continuous) (continuous_snd.pow 2)
            apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
            filter_upwards [hU3_open.mem_nhds hU3] with Z hZ
            have hZ' : (2 / 5 : ℝ) * (Z.1 ^ 2 + Z.2 ^ 2) < Z.2 ^ 2 := hZ
            have hr_pos : 0 < Z.1 ^ 2 + Z.2 ^ 2 := by nlinarith [sq_nonneg Z.1, sq_nonneg Z.2]
            dsimp [lam]
            split_ifs
            · rw [hb_ang_zero _ (le_of_lt ((lt_div_iff₀ hr_pos).mpr hZ'))]
              ring
            · rfl

    let G_flat : ℝ × ℝ → ℝ × ℝ := fun Z => (-lam Z * Z.2, lam Z * Z.1 - 2)
    have hG_flat_sm : ContDiff ℝ (⊤ : ℕ∞) G_flat :=
      ((hlam_sm.neg.mul contDiff_snd)).prodMk ((hlam_sm.mul contDiff_fst).sub contDiff_const)

    have hG_flat_bij : Function.Bijective G_flat := by
      let F_rad : ℝ × ℝ → ℝ × ℝ := fun Z => lam Z • Z
      have h_aff_bij : Function.Bijective (fun W : ℝ × ℝ => (-W.2, W.1 - 2)) := by
        refine ⟨fun u v h => ?_, fun p => ⟨(p.2 + 2, -p.1), ?_⟩⟩
        · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp at h1 h2; ext <;> linarith
        · ext <;> dsimp <;> ring
      have hcomp_eq : G_flat = (fun W : ℝ × ℝ => (-W.2, W.1 - 2)) ∘ F_rad := by
        funext Z; dsimp [G_flat, F_rad]; ext <;> simp <;> ring
      rw [hcomp_eq]
      apply h_aff_bij.comp
      have hFrad_ray : ∀ (u : ℝ × ℝ), u.1 ^ 2 + u.2 ^ 2 = 1 → ∀ {r : ℝ}, 0 ≤ r →
          F_rad (r • u) = (r * (1 + c_r (r ^ 2) * A_dir u)) • u := by
        intro u hu r hr
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · dsimp [F_rad]; simp
        · dsimp [F_rad]
          rw [smul_smul, hlam_decomp (r • u), hA_dir_scale u hr_pos]
          have hsq : (r • u).1 ^ 2 + (r • u).2 ^ 2 = r ^ 2 := by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            calc (r * u.1) ^ 2 + (r * u.2) ^ 2 = r ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
              _ = r ^ 2 := by rw [hu, mul_one]
          rw [hsq, mul_comm]
      have hray_mono : ∀ u : ℝ × ℝ, StrictMonoOn (fun r : ℝ => r * (1 + c_r (r ^ 2) * A_dir u)) (Set.Ici 0) := by
        intro u r₁ hr₁ r₂ hr₂ hlt
        have hr₁' : 0 ≤ r₁ := hr₁
        have hr₂' : 0 ≤ r₂ := hr₂
        have hA := hA_dir_nonneg u
        have hsq_le : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
        have hcr_le : c_r (r₁ ^ 2) ≤ c_r (r₂ ^ 2) := hc_r_mono hsq_le
        have hprod1 : r₁ * (c_r (r₁ ^ 2) * A_dir u) ≤ r₁ * (c_r (r₂ ^ 2) * A_dir u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcr_le hA) hr₁'
        have hprod2 : r₁ * (c_r (r₂ ^ 2) * A_dir u) ≤ r₂ * (c_r (r₂ ^ 2) * A_dir u) :=
          mul_le_mul_of_nonneg_right (le_of_lt hlt) (mul_nonneg (hc_r_bounds _).1 hA)
        linarith
      refine ⟨?_, ?_⟩
      · intro Z₁ Z₂ hEq
        have hzero_iff : ∀ Z : ℝ × ℝ, F_rad Z = (0, 0) ↔ Z = (0, 0) := by
          intro Z
          dsimp [F_rad]
          have hne : lam Z ≠ 0 := by linarith [hlam_ge1 Z]
          constructor
          · intro h
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_eq_zero, hne, false_or] at h1 h2
            exact Prod.ext h1 h2
          · rintro rfl; simp
        by_cases hZ₁0 : Z₁ = (0, 0)
        · rw [hZ₁0] at hEq ⊢
          rw [(hzero_iff (0, 0)).mpr rfl] at hEq
          exact ((hzero_iff Z₂).mp hEq.symm).symm
        · have hZ₂0 : Z₂ ≠ (0, 0) := by
            intro h2; rw [h2, (hzero_iff (0, 0)).mpr rfl] at hEq
            exact hZ₁0 ((hzero_iff Z₁).mp hEq)
          have hr₁_pos : 0 < polarRadius Z₁ := by
            unfold polarRadius; apply Real.sqrt_pos.mpr
            by_contra hle
            exact hZ₁0 (Prod.ext (by nlinarith [sq_nonneg Z₁.1, sq_nonneg Z₁.2])
                                 (by nlinarith [sq_nonneg Z₁.1, sq_nonneg Z₁.2]))
          have hr₂_pos : 0 < polarRadius Z₂ := by
            unfold polarRadius; apply Real.sqrt_pos.mpr
            by_contra hle
            exact hZ₂0 (Prod.ext (by nlinarith [sq_nonneg Z₂.1, sq_nonneg Z₂.2])
                                 (by nlinarith [sq_nonneg Z₂.1, sq_nonneg Z₂.2]))
          set r₁ := polarRadius Z₁
          set r₂ := polarRadius Z₂
          let u₁ := r₁⁻¹ • Z₁
          let u₂ := r₂⁻¹ • Z₂
          have hu₁_unit : u₁.1 ^ 2 + u₁.2 ^ 2 = 1 := by
            dsimp [u₁, r₁]; unfold polarRadius
            have hsq_pos : 0 < Z₁.1 ^ 2 + Z₁.2 ^ 2 := by
              by_contra hle; exact hZ₁0 (Prod.ext (by nlinarith [sq_nonneg Z₁.1, sq_nonneg Z₁.2])
                                                  (by nlinarith [sq_nonneg Z₁.1, sq_nonneg Z₁.2]))
            have hne : Real.sqrt (Z₁.1 ^ 2 + Z₁.2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
            calc (r₁⁻¹ * Z₁.1) ^ 2 + (r₁⁻¹ * Z₁.2) ^ 2
                = (Z₁.1 ^ 2 + Z₁.2 ^ 2) / (Real.sqrt (Z₁.1 ^ 2 + Z₁.2 ^ 2)) ^ 2 := by dsimp [r₁, polarRadius]; field_simp [hne]
              _ = 1 := by rw [Real.sq_sqrt (le_of_lt hsq_pos), div_self (ne_of_gt hsq_pos)]
          have hu₂_unit : u₂.1 ^ 2 + u₂.2 ^ 2 = 1 := by
            dsimp [u₂, r₂]; unfold polarRadius
            have hsq_pos : 0 < Z₂.1 ^ 2 + Z₂.2 ^ 2 := by
              by_contra hle; exact hZ₂0 (Prod.ext (by nlinarith [sq_nonneg Z₂.1, sq_nonneg Z₂.2])
                                                  (by nlinarith [sq_nonneg Z₂.1, sq_nonneg Z₂.2]))
            have hne : Real.sqrt (Z₂.1 ^ 2 + Z₂.2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
            calc (r₂⁻¹ * Z₂.1) ^ 2 + (r₂⁻¹ * Z₂.2) ^ 2
                = (Z₂.1 ^ 2 + Z₂.2 ^ 2) / (Real.sqrt (Z₂.1 ^ 2 + Z₂.2 ^ 2)) ^ 2 := by dsimp [r₂, polarRadius]; field_simp [hne]
              _ = 1 := by rw [Real.sq_sqrt (le_of_lt hsq_pos), div_self (ne_of_gt hsq_pos)]
          have hZ₁_eq : r₁ • u₁ = Z₁ := smul_inv_smul₀ (ne_of_gt hr₁_pos) Z₁
          have hZ₂_eq : r₂ • u₂ = Z₂ := smul_inv_smul₀ (ne_of_gt hr₂_pos) Z₂
          rw [← hZ₁_eq, ← hZ₂_eq,
              hFrad_ray u₁ hu₁_unit (le_of_lt hr₁_pos),
              hFrad_ray u₂ hu₂_unit (le_of_lt hr₂_pos)] at hEq
          set s₁ := r₁ * (1 + c_r (r₁ ^ 2) * A_dir u₁)
          set s₂ := r₂ * (1 + c_r (r₂ ^ 2) * A_dir u₂)
          have hs₁_pos : 0 < s₁ := mul_pos hr₁_pos (by nlinarith [(hc_r_bounds (r₁ ^ 2)).1, hA_dir_nonneg u₁])
          have hs₂_pos : 0 < s₂ := mul_pos hr₂_pos (by nlinarith [(hc_r_bounds (r₂ ^ 2)).1, hA_dir_nonneg u₂])
          have hs_sq : s₁ ^ 2 = s₂ ^ 2 := by
            have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
            calc s₁ ^ 2 = s₁ ^ 2 * (u₁.1 ^ 2 + u₁.2 ^ 2) := by rw [hu₁_unit, mul_one]
              _ = (s₁ * u₁.1) ^ 2 + (s₁ * u₁.2) ^ 2 := by ring
              _ = (s₂ * u₂.1) ^ 2 + (s₂ * u₂.2) ^ 2 := by rw [h1, h2]
              _ = s₂ ^ 2 * (u₂.1 ^ 2 + u₂.2 ^ 2) := by ring
              _ = s₂ ^ 2 := by rw [hu₂_unit, mul_one]
          have hs_eq : s₁ = s₂ := by nlinarith
          have hu_eq : u₁ = u₂ := by
            rw [hs_eq] at hEq
            exact smul_right_injective (ℝ × ℝ) (ne_of_gt hs₂_pos) hEq
          have hs_eq' : r₁ * (1 + c_r (r₁ ^ 2) * A_dir u₁) = r₂ * (1 + c_r (r₂ ^ 2) * A_dir u₂) := hs_eq
          rw [hu_eq] at hs_eq'
          have hr_eq : r₁ = r₂ :=
            (hray_mono u₂).injOn (le_of_lt hr₁_pos) (le_of_lt hr₂_pos) hs_eq'
          rw [← hZ₁_eq, ← hZ₂_eq, hr_eq, hu_eq]
      · intro W
        by_cases hW0 : W = (0, 0)
        · exact ⟨(0, 0), by rw [hW0]; dsimp [F_rad]; simp⟩
        · set R := polarRadius W
          have hsq_pos : 0 < W.1 ^ 2 + W.2 ^ 2 := by
            by_contra hle; exact hW0 (Prod.ext (by nlinarith [sq_nonneg W.1, sq_nonneg W.2])
                                               (by nlinarith [sq_nonneg W.1, sq_nonneg W.2]))
          have hR_pos : 0 < R := Real.sqrt_pos.mpr hsq_pos
          let u := R⁻¹ • W
          have hu_unit : u.1 ^ 2 + u.2 ^ 2 = 1 := by
            have hne : R ≠ 0 := ne_of_gt hR_pos
            calc (R⁻¹ * W.1) ^ 2 + (R⁻¹ * W.2) ^ 2
                = (W.1 ^ 2 + W.2 ^ 2) / R ^ 2 := by field_simp [hne]
              _ = 1 := by dsimp [R, polarRadius]; rw [Real.sq_sqrt (le_of_lt hsq_pos), div_self (ne_of_gt hsq_pos)]
          have hcont : ContinuousOn (fun r : ℝ => r * (1 + c_r (r ^ 2) * A_dir u)) (Set.Icc 0 R) :=
            (continuous_id.mul (continuous_const.add
              ((hc_r_sm.continuous.comp (continuous_id.pow 2)).mul continuous_const))).continuousOn
          have hlo : (0 : ℝ) * (1 + c_r (0 ^ 2) * A_dir u) ≤ R := by simp [le_of_lt hR_pos]
          have hhi : R ≤ R * (1 + c_r (R ^ 2) * A_dir u) := by
            have := mul_nonneg (hc_r_bounds (R ^ 2)).1 (hA_dir_nonneg u)
            nlinarith
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (le_of_lt hR_pos) hcont ⟨hlo, hhi⟩
          dsimp only at hr_eq
          refine ⟨r • u, ?_⟩
          rw [hFrad_ray u hu_unit hr_mem.1, hr_eq]
          exact smul_inv_smul₀ (ne_of_gt hR_pos) W

    have hG_flat_det : ∀ Z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ G_flat Z) := by
      intro Z
      have hlam_fd : HasFDerivAt lam (fderiv ℝ lam Z) Z :=
        ((hlam_sm.contDiffAt (x := Z)).differentiableAt (by simp)).hasFDerivAt
      have hG1 : HasFDerivAt (fun W : ℝ × ℝ => -lam W * W.2) _ Z :=
        (hlam_fd.neg).mul hasFDerivAt_snd
      have hG2 : HasFDerivAt (fun W : ℝ × ℝ => lam W * W.1 - 2) _ Z :=
        (hlam_fd.mul hasFDerivAt_fst).sub (hasFDerivAt_const (2 : ℝ) Z)
      rw [(hG1.prodMk hG2).fderiv]
      unfold det2Linear
      simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.zero_apply,
        smul_eq_mul, sub_zero]
      have hlin_Z : fderiv ℝ lam Z Z = Z.1 * fderiv ℝ lam Z (1, 0) + Z.2 * fderiv ℝ lam Z (0, 1) := by
        have hZ_eq : Z = Z.1 • ((1 : ℝ), (0 : ℝ)) + Z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => arg 2; rw [hZ_eq]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hdet_alg :
          ((-lam) Z * 0 + Z.2 * -(fderiv ℝ lam Z) (1, 0)) * (lam Z * 0 + Z.1 * (fderiv ℝ lam Z) (0, 1)) -
          (lam Z * 1 + Z.1 * (fderiv ℝ lam Z) (1, 0)) * ((-lam) Z * 1 + Z.2 * -(fderiv ℝ lam Z) (0, 1)) =
            lam Z * (lam Z + (fderiv ℝ lam Z) Z) := by
        change (-lam Z * 0 + Z.2 * -(fderiv ℝ lam Z) (1, 0)) * (lam Z * 0 + Z.1 * (fderiv ℝ lam Z) (0, 1)) -
          (lam Z * 1 + Z.1 * (fderiv ℝ lam Z) (1, 0)) * (-lam Z * 1 + Z.2 * -(fderiv ℝ lam Z) (0, 1)) =
            lam Z * (lam Z + (fderiv ℝ lam Z) Z)
        linear_combination lam Z * hlin_Z.symm
      rw [hdet_alg]
      have hray_deriv_nonneg : 0 ≤ fderiv ℝ lam Z Z := by
        let R2 : ℝ := Z.1 ^ 2 + Z.2 ^ 2
        have hpath : HasDerivAt (fun t : ℝ => t • Z) Z 1 := by
          have h1 : HasDerivAt (fun t : ℝ => t * Z.1) Z.1 1 :=
            ((hasDerivAt_id (1 : ℝ)).mul_const Z.1).congr_deriv (by ring)
          have h2 : HasDerivAt (fun t : ℝ => t * Z.2) Z.2 1 :=
            ((hasDerivAt_id (1 : ℝ)).mul_const Z.2).congr_deriv (by ring)
          exact h1.prodMk h2
        have hcomp_lhs : HasDerivAt (fun t : ℝ => lam (t • Z)) (fderiv ℝ lam Z Z) 1 := by
          have hlam1 : HasFDerivAt lam (fderiv ℝ lam Z) ((1 : ℝ) • Z) := by simpa using hlam_fd
          exact hlam1.comp_hasDerivAt 1 hpath
        let g_rhs : ℝ → ℝ := fun t => 1 + c_r (t ^ 2 * R2) * A_dir Z
        have hsq_hd : HasDerivAt (fun t : ℝ => t ^ 2 * R2) (2 * R2) 1 :=
          (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const R2).congr_deriv (by dsimp; ring)
        have hcr_hd : HasDerivAt (c_r ∘ fun t : ℝ => t ^ 2 * R2) ((2 * R2 : ℝ) • deriv c_r R2) 1 := by
          have hc1 : HasDerivAt c_r (deriv c_r R2) R2 :=
            ((hc_r_sm.contDiffAt (x := R2)).differentiableAt (by simp)).hasDerivAt
          have hc1' : HasDerivAt c_r (deriv c_r R2) ((1 : ℝ) ^ 2 * R2) := by
            have h1sq : (1 : ℝ) ^ 2 * R2 = R2 := by ring
            rwa [h1sq]
          exact hc1'.scomp 1 hsq_hd
        have hg_rhs_hd : HasDerivAt g_rhs (deriv c_r R2 * (2 * R2) * A_dir Z) 1 :=
          ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hcr_hd.mul_const (A_dir Z))).congr_deriv
            (by rw [smul_eq_mul]; ring)
        have hev : (fun t : ℝ => lam (t • Z)) =ᶠ[nhds (1 : ℝ)] g_rhs := by
          filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
          have ht_pos : 0 < t := ht
          dsimp [g_rhs, R2]
          rw [hlam_decomp (t • Z), hA_dir_scale Z ht_pos]
          have hsq : (t • Z).1 ^ 2 + (t • Z).2 ^ 2 = t ^ 2 * (Z.1 ^ 2 + Z.2 ^ 2) := by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hsq]
        have heq_d : fderiv ℝ lam Z Z = deriv c_r R2 * (2 * R2) * A_dir Z :=
          (hcomp_lhs.congr_of_eventuallyEq hev.symm).unique hg_rhs_hd
        rw [heq_d]
        have hR2_nonneg : 0 ≤ R2 := by dsimp [R2]; positivity
        exact mul_nonneg (mul_nonneg (hc_r_deriv_nonneg R2) (by linarith)) (hA_dir_nonneg Z)
      have hge1 := hlam_ge1 Z
      nlinarith

    obtain ⟨G_flat_inv, hG_flat_pair⟩ := upgrade_diffeo G_flat hG_flat_sm hG_flat_bij hG_flat_det

    let c_Y : ℝ → ℝ := fun y₀ =>
      rbgTrap (25 * (y₀ + 13 / 100)) * (1 - rbgTrap (25 * (y₀ - 1 / 40)))
    let c_u : ℝ → ℝ := fun x =>
      1 - rbgTrap ((100 / 19) * (x ^ 2 - 17 / 100))

    have hc_Y_sm : ContDiff ℝ (⊤ : ℕ∞) c_Y :=
      (hTrap_sm.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
        (contDiff_const.sub (hTrap_sm.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    have hc_u_sm : ContDiff ℝ (⊤ : ℕ∞) c_u :=
      contDiff_const.sub (hTrap_sm.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)))

    have hc_Y_bounds : ∀ y₀ : ℝ, 0 ≤ c_Y y₀ ∧ c_Y y₀ ≤ 1 := by
      intro y₀
      have h1 := hTrap_bounds (25 * (y₀ + 13 / 100))
      have h2 := hTrap_bounds (25 * (y₀ - 1 / 40))
      dsimp [c_Y]
      exact ⟨mul_nonneg h1.1 (by linarith), by nlinarith⟩

    have hc_Y_zero_lo : ∀ y₀ : ℝ, y₀ ≤ -13 / 100 → c_Y y₀ = 0 := by
      intro y₀ hy; dsimp [c_Y]; rw [hTrap_zero _ (by linarith), zero_mul]
    have hc_Y_zero_hi : ∀ y₀ : ℝ, 13 / 200 ≤ y₀ → c_Y y₀ = 0 := by
      intro y₀ hy; dsimp [c_Y]; rw [hTrap_one (25 * (y₀ - 1 / 40)) (by linarith)]; ring
    have hc_Y_one : ∀ y₀ ∈ Set.Icc (-9 / 100 : ℝ) (1 / 40), c_Y y₀ = 1 := by
      intro y₀ ⟨h1, h2⟩; dsimp [c_Y]
      rw [hTrap_one (25 * (y₀ + 13 / 100)) (by linarith),
          hTrap_zero (25 * (y₀ - 1 / 40)) (by linarith)]; ring

    have hc_u_bounds : ∀ x : ℝ, 0 ≤ c_u x ∧ c_u x ≤ 1 := by
      intro x; have h := hTrap_bounds ((100 / 19) * (x ^ 2 - 17 / 100))
      dsimp [c_u]; exact ⟨by linarith, by linarith⟩
    have hc_u_one : ∀ x : ℝ, x ^ 2 ≤ 17 / 100 → c_u x = 1 := by
      intro x hx; dsimp [c_u]; rw [hTrap_zero _ (by linarith)]; ring
    have hc_u_zero : ∀ x : ℝ, 9 / 25 ≤ x ^ 2 → c_u x = 0 := by
      intro x hx; dsimp [c_u]; rw [hTrap_one _ (by linarith)]; ring
    have hc_u_even : ∀ x : ℝ, c_u (-x) = c_u x := by intro x; dsimp [c_u]; ring_nf

    have hc_u_deriv_abs : ∀ x : ℝ, |x| ≤ 3 / 5 → |deriv c_u x| ≤ 960 / 133 := by
      intro x hx
      let arg_u : ℝ → ℝ := fun t => (100 / 19) * (t ^ 2 - 17 / 100)
      have harg_hd : HasDerivAt arg_u ((200 / 19) * x) x :=
        ((((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x (17 / 100 : ℝ))).const_mul (100 / 19 : ℝ)).congr_deriv
          (by dsimp; ring)
      have htrap_hd := (((hTrap_sm.contDiffAt (x := arg_u x)).differentiableAt (by simp)).hasDerivAt).comp x harg_hd
      have hcu_hd : HasDerivAt c_u (-(deriv rbgTrap (arg_u x) * ((200 / 19) * x))) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub htrap_hd).congr_deriv (by ring)
      rw [hcu_hd.deriv, abs_neg, abs_mul, abs_mul]
      have hd_b := hTrap_dbounds (arg_u x)
      have hd_abs : |deriv rbgTrap (arg_u x)| ≤ 8 / 7 := by
        rw [abs_of_nonneg hd_b.1]; exact hd_b.2
      have h200 : |(200 / 19 : ℝ)| = 200 / 19 := by norm_num
      rw [h200]
      nlinarith [abs_nonneg (deriv rbgTrap (arg_u x)), abs_nonneg x]

    let S₁ : ℝ × ℝ → ℝ := fun p =>
      if -1 < p.2 then p.1 + c_Y p.2 * c_u p.1 * (2 * Real.arctan (p.1 / (p.2 + 2)) - p.1)
      else p.1
    let S_horiz : ℝ × ℝ → ℝ × ℝ := fun p => (S₁ p, p.2)

    have hS₁_sm : ContDiff ℝ (⊤ : ℕ∞) S₁ := by
      rw [contDiff_iff_contDiffAt]
      intro p₀
      by_cases h1 : -1 < p₀.2
      · let V₁ : Set (ℝ × ℝ) := {p | -1 < p.2}
        have hV₁_open : IsOpen V₁ := isOpen_lt continuous_const continuous_snd
        let S₁_pos : ℝ × ℝ → ℝ := fun p =>
          p.1 + c_Y p.2 * c_u p.1 * (2 * Real.arctan (p.1 / (p.2 + 2)) - p.1)
        have hden_ne : p₀.2 + 2 ≠ 0 := by linarith
        have hpos_sm : ContDiffAt ℝ (⊤ : ℕ∞) S₁_pos p₀ :=
          contDiff_fst.contDiffAt.add
            (((hc_Y_sm.contDiffAt.comp p₀ contDiff_snd.contDiffAt).mul
              (hc_u_sm.contDiffAt.comp p₀ contDiff_fst.contDiffAt)).mul
              ((contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p₀
                (contDiff_fst.contDiffAt.div (contDiff_snd.contDiffAt.add contDiffAt_const) hden_ne))).sub
                contDiff_fst.contDiffAt))
        apply hpos_sm.congr_of_eventuallyEq
        filter_upwards [hV₁_open.mem_nhds h1] with p hp
        have hp' : -1 < p.2 := hp
        dsimp [S₁, S₁_pos]; rw [if_pos hp']
      · have h2 : p₀.2 < -13 / 100 := by linarith
        let V₂ : Set (ℝ × ℝ) := {p | p.2 < -13 / 100}
        have hV₂_open : IsOpen V₂ := isOpen_lt continuous_snd continuous_const
        apply contDiff_fst.contDiffAt.congr_of_eventuallyEq
        filter_upwards [hV₂_open.mem_nhds h2] with p hp
        have hp' : p.2 < -13 / 100 := hp
        dsimp [S₁]
        split_ifs
        · rw [hc_Y_zero_lo p.2 (le_of_lt hp')]; ring
        · rfl

    have hS_horiz_sm : ContDiff ℝ (⊤ : ℕ∞) S_horiz := hS₁_sm.prodMk contDiff_snd

    have hS₁_odd : ∀ x y₀ : ℝ, S₁ (-x, y₀) = -S₁ (x, y₀) := by
      intro x y₀
      dsimp [S₁]
      split_ifs
      · rw [hc_u_even x, neg_div, Real.arctan_neg]; ring
      · rfl

    have hS₁_id_far : ∀ x y₀ : ℝ, 3 / 5 ≤ |x| → S₁ (x, y₀) = x := by
      intro x y₀ hx
      dsimp [S₁]
      split_ifs
      · have hx2 : 9 / 25 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
        rw [hc_u_zero x hx2]; ring
      · rfl

    have hS₁_deriv_x_ge : ∀ x y₀ : ℝ, 5501 / 13300 ≤ deriv (fun t => S₁ (t, y₀)) x := by
      intro x y₀
      by_cases hy : y₀ ≤ -13 / 100 ∨ 13 / 200 ≤ y₀
      · have heq : (fun t => S₁ (t, y₀)) = id := by
          funext t
          dsimp [S₁]
          split_ifs
          · rcases hy with hlo | hhi
            · rw [hc_Y_zero_lo y₀ hlo]; ring
            · rw [hc_Y_zero_hi y₀ hhi]; ring
          · rfl
        rw [heq, (hasDerivAt_id x).deriv]; norm_num
      · push_neg at hy
        rcases hy with ⟨hy_lo, hy_hi⟩
        by_cases hx_gt : 3 / 5 < |x|
        · have hopen_far : IsOpen {t : ℝ | 3 / 5 < |t|} := isOpen_lt continuous_const continuous_abs
          have hev : (fun t => S₁ (t, y₀)) =ᶠ[nhds x] id := by
            filter_upwards [hopen_far.mem_nhds hx_gt] with t ht
            exact hS₁_id_far t y₀ (le_of_lt ht)
          rw [hev.deriv_eq, (hasDerivAt_id x).deriv]; norm_num
        · have hx_le : |x| ≤ 3 / 5 := not_lt.mp hx_gt
          set h := y₀ + 2
          have hh_lo : 187 / 100 < h := by dsimp [h]; linarith
          have hh_hi : h < 413 / 200 := by dsimp [h]; linarith
          have hh_pos : 0 < h := by linarith
          let f_at : ℝ → ℝ := fun t => 2 * Real.arctan (t / h) - t
          have hf_hd : ∀ t : ℝ, HasDerivAt f_at (2 * h / (h ^ 2 + t ^ 2) - 1) t := by
            intro t
            have hlin : HasDerivAt (fun s : ℝ => s / h) (1 / h) t :=
              ((hasDerivAt_id t).div_const h).congr_deriv (by ring)
            have hat := (Real.hasDerivAt_arctan (t / h)).comp t hlin
            exact ((hat.const_mul 2).sub (hasDerivAt_id t)).congr_deriv (by
              have hne1 : h ≠ 0 := ne_of_gt hh_pos
              have hne2 : h ^ 2 + t ^ 2 ≠ 0 := by positivity
              have hne3 : 1 + (t / h) ^ 2 ≠ 0 := by positivity
              field_simp [hne1, hne2, hne3])
          have hf_d_abs : ∀ t : ℝ, |t| ≤ 3 / 5 → |2 * h / (h ^ 2 + t ^ 2) - 1| ≤ 11 / 100 := by
            intro t ht
            have ht_sq : t ^ 2 ≤ 9 / 25 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
            have hden_pos : 0 < h ^ 2 + t ^ 2 := by positivity
            rw [abs_le]
            constructor
            · rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
              have hquad : 0 ≤ (h - 187 / 100) * (413 / 200 - h) := by nlinarith
              nlinarith [sq_nonneg t]
            · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]
              nlinarith [sq_nonneg t]
          have hf_val_abs : |f_at x| ≤ 33 / 500 := by
            have hf_odd : ∀ t : ℝ, f_at (-t) = -f_at t := by
              intro t; dsimp [f_at]; rw [neg_div, Real.arctan_neg]; ring
            have hf0 : f_at 0 = 0 := by dsimp [f_at]; simp
            have hnonneg_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 3 / 5 → |f_at u| ≤ 33 / 500 := by
              intro u hu0 hu_hi
              rcases eq_or_lt_of_le hu0 with rfl | hu_pos
              · rw [hf0]; norm_num
              · have hf_cont : ContinuousOn f_at (Set.Icc 0 u) :=
                  (fun s _ => (hf_hd s).continuousAt.continuousWithinAt)
                have hf_diff : DifferentiableOn ℝ f_at (Set.Ioo 0 u) :=
                  fun s _ => (hf_hd s).differentiableAt.differentiableWithinAt
                obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f_at hu_pos hf_cont hf_diff
                rw [hf0, sub_zero, sub_zero, (hf_hd ξ).deriv] at hξ_eq
                have hfx : f_at u = u * (2 * h / (h ^ 2 + ξ ^ 2) - 1) := by
                  rw [hξ_eq]; exact (mul_div_cancel₀ _ (ne_of_gt hu_pos)).symm
                rw [hfx, abs_mul, abs_of_pos hu_pos]
                have hξ_abs : |ξ| ≤ 3 / 5 := by
                  rw [abs_of_pos hξ_mem.1]; linarith [hξ_mem.2]
                have hd_b := hf_d_abs ξ hξ_abs
                nlinarith [abs_nonneg (2 * h / (h ^ 2 + ξ ^ 2) - 1)]
            rcases le_or_gt 0 x with hx0 | hx0
            · exact hnonneg_bound x hx0 (by rwa [abs_of_nonneg hx0] at hx_le)
            · have hnx : -x ≤ 3 / 5 := by rw [abs_of_neg hx0] at hx_le; exact hx_le
              have hb := hnonneg_bound (-x) (by linarith) hnx
              rwa [hf_odd x, abs_neg] at hb
          have hS₁_fn_eq : (fun t : ℝ => S₁ (t, y₀)) = fun t => t + c_Y y₀ * (c_u t * f_at t) := by
            funext t
            dsimp [S₁, f_at, h]
            rw [if_pos (by linarith)]
            ring
          rw [hS₁_fn_eq]
          have hcu_hd := ((hc_u_sm.contDiffAt (x := x)).differentiableAt (by simp)).hasDerivAt
          have htot_hd : HasDerivAt (fun t : ℝ => t + c_Y y₀ * (c_u t * f_at t))
              (1 + c_Y y₀ * (deriv c_u x * f_at x + c_u x * (2 * h / (h ^ 2 + x ^ 2) - 1))) x :=
            (hasDerivAt_id x).add ((hcu_hd.mul (hf_hd x)).const_mul (c_Y y₀))
          rw [htot_hd.deriv]
          have hcY_b := hc_Y_bounds y₀
          have hcu_b := hc_u_bounds x
          have hdcu_b := hc_u_deriv_abs x hx_le
          have hdf_b := hf_d_abs x hx_le
          have hprod1 : |deriv c_u x * f_at x| ≤ (960 / 133) * (33 / 500) := by
            rw [abs_mul]
            nlinarith [abs_nonneg (deriv c_u x), abs_nonneg (f_at x)]
          have hprod2 : |c_u x * (2 * h / (h ^ 2 + x ^ 2) - 1)| ≤ 11 / 100 := by
            rw [abs_mul, abs_of_nonneg hcu_b.1]
            nlinarith [abs_nonneg (2 * h / (h ^ 2 + x ^ 2) - 1)]
          have hinner_ge : -(7799 / 13300 : ℝ) ≤ deriv c_u x * f_at x + c_u x * (2 * h / (h ^ 2 + x ^ 2) - 1) := by
            have h1 := (abs_le.mp hprod1).1
            have h2 := (abs_le.mp hprod2).1
            linarith
          by_cases hneg_in : deriv c_u x * f_at x + c_u x * (2 * h / (h ^ 2 + x ^ 2) - 1) ≤ 0
          · nlinarith [hcY_b.1, hcY_b.2]
          · nlinarith [hcY_b.1]

    have hS₁_strictMono : ∀ y₀ : ℝ, StrictMono (fun x => S₁ (x, y₀)) := fun y₀ =>
      strictMono_of_deriv_pos (fun x => by linarith [hS₁_deriv_x_ge x y₀])

    have hS_horiz_bij : Function.Bijective S_horiz := by
      refine ⟨?_, ?_⟩
      · intro p₁ p₂ hEq
        have hy : p₁.2 = p₂.2 := by
          have h2 := congrArg Prod.snd hEq
          exact h2
        have hx : S₁ (p₁.1, p₂.2) = S₁ (p₂.1, p₂.2) := by
          have h1 : S₁ (p₁.1, p₁.2) = S₁ (p₂.1, p₂.2) := congrArg Prod.fst hEq
          rwa [hy] at h1
        exact Prod.ext ((hS₁_strictMono p₂.2).injective hx) hy
      · intro w
        let a := min (-1 : ℝ) w.1
        let b := max (1 : ℝ) w.1
        have hab : a ≤ b := by
          have h1 : a ≤ -1 := min_le_left _ _
          have h2 : (1 : ℝ) ≤ b := le_max_left _ _
          linarith
        have hSa : S₁ (a, w.2) = a := by
          apply hS₁_id_far
          have h1 : a ≤ -1 := min_le_left _ _
          rw [abs_of_neg (by linarith)]; linarith
        have hSb : S₁ (b, w.2) = b := by
          apply hS₁_id_far
          have h2 : (1 : ℝ) ≤ b := le_max_left _ _
          rw [abs_of_pos (by linarith)]; linarith
        have hcont : ContinuousOn (fun x : ℝ => S₁ (x, w.2)) (Set.Icc a b) :=
          (hS₁_sm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        have hw_mem : w.1 ∈ Set.Icc (S₁ (a, w.2)) (S₁ (b, w.2)) :=
          ⟨by rw [hSa]; exact min_le_right _ _, by rw [hSb]; exact le_max_right _ _⟩
        obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont hw_mem
        dsimp only at hx
        exact ⟨(x, w.2), Prod.ext hx rfl⟩

    have hS_horiz_det : ∀ p : ℝ × ℝ, 2 / 5 < det2Linear (fderiv ℝ S_horiz p) := by
      intro p
      have hS₁_fd := ((hS₁_sm.contDiffAt (x := p)).differentiableAt (by simp)).hasFDerivAt
      have hS_fd : HasFDerivAt S_horiz ((fderiv ℝ S₁ p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        hS₁_fd.prodMk hasFDerivAt_snd
      have hlin_x : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hcomp_x : HasDerivAt (fun t : ℝ => S₁ (t, p.2)) (fderiv ℝ S₁ p (1, 0)) p.1 := by
        have h1 : HasFDerivAt S₁ (fderiv ℝ S₁ p) (p.1, p.2) := hS₁_fd
        exact h1.comp_hasDerivAt p.1 hlin_x
      rw [hS_fd.fderiv]
      unfold det2Linear
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
      have heq_d : fderiv ℝ S₁ p (1, 0) = deriv (fun t => S₁ (t, p.2)) p.1 := hcomp_x.deriv.symm
      linarith [hS₁_deriv_x_ge p.1 p.2]

    obtain ⟨S_horiz_inv, hS_horiz_pair⟩ :=
      upgrade_diffeo S_horiz hS_horiz_sm hS_horiz_bij (fun p => by linarith [hS_horiz_det p])

    let aff_bot : ℝ × ℝ → ℝ × ℝ := fun p => ((45 / 16) * p.1, -3 / 4 + (1 / 8) * p.2)
    let aff_bot_inv : ℝ × ℝ → ℝ × ℝ := fun q => ((16 / 45) * q.1, 8 * (q.2 + 3 / 4))

    have haff_pair : IsRBGPosDiffeo2Pair aff_bot aff_bot_inv := by
      have h1_sm : ContDiff ℝ (⊤ : ℕ∞) aff_bot :=
        (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
      have h2_sm : ContDiff ℝ (⊤ : ℕ∞) aff_bot_inv :=
        (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul (contDiff_snd.add contDiff_const))
      have hL : ∀ z : ℝ × ℝ, aff_bot_inv (aff_bot z) = z := fun z => by ext <;> dsimp [aff_bot, aff_bot_inv] <;> ring
      have hR : ∀ p : ℝ × ℝ, aff_bot (aff_bot_inv p) = p := fun p => by ext <;> dsimp [aff_bot, aff_bot_inv] <;> ring
      have hdet1 : ∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ aff_bot z) := by
        intro z
        have hfd : HasFDerivAt aff_bot
            (((45 / 16 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
             ((1 / 8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
          have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
          have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
          refine (hfst.const_mul (45 / 16 : ℝ)).prodMk ?_
          exact (hsnd.const_mul (1 / 8 : ℝ)).const_add (-3 / 4 : ℝ)
        rw [hfd.fderiv]; unfold det2Linear
        simp only [ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        norm_num
      have hdet2 : ∀ p : ℝ × ℝ, 0 < det2Linear (fderiv ℝ aff_bot_inv p) := by
        intro p
        have hfd : HasFDerivAt aff_bot_inv
            (((16 / 45 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
             ((8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
          have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
          have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
          refine (hfst.const_mul (16 / 45 : ℝ)).prodMk ?_
          exact (hsnd.add_const (3 / 4 : ℝ)).const_mul (8 : ℝ)
        rw [hfd.fderiv]; unfold det2Linear
        simp only [ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        norm_num
      exact ⟨h1_sm, h2_sm, hL, hR,
        fun z => ⟨hdet1 z, det2Linear_bijective _ (hdet1 z)⟩,
        fun p => ⟨hdet2 p, det2Linear_bijective _ (hdet2 p)⟩⟩

    let H_bot : ℝ × ℝ → ℝ × ℝ := fun Z => aff_bot (S_horiz (G_flat Z))
    let H_bot_inv : ℝ × ℝ → ℝ × ℝ := fun p => G_flat_inv (S_horiz_inv (aff_bot_inv p))
    have hSG_pair : IsRBGPosDiffeo2Pair (fun Z => S_horiz (G_flat Z)) (fun p => G_flat_inv (S_horiz_inv p)) :=
      comp_diffeo (F := S_horiz) (F_inv := S_horiz_inv) (G := G_flat) (G_inv := G_flat_inv) hS_horiz_pair hG_flat_pair
    have hH_pair : IsRBGPosDiffeo2Pair H_bot H_bot_inv :=
      comp_diffeo (F := aff_bot) (F_inv := aff_bot_inv)
        (G := fun Z => S_horiz (G_flat Z)) (G_inv := fun p => G_flat_inv (S_horiz_inv p)) haff_pair hSG_pair

    refine ⟨H_bot, H_bot_inv, hH_pair, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hlam0 : lam (0, 0) = 1 := by dsimp [lam]; rw [if_neg (by norm_num)]
      have hGf0 : G_flat (0, 0) = (0, -2) := by dsimp [G_flat]; rw [hlam0]; norm_num
      have hSh0 : S_horiz (0, -2) = (0, -2) := by dsimp [S_horiz, S₁]; rw [if_neg (by norm_num)]
      dsimp [H_bot]; rw [hGf0, hSh0]; dsimp [aff_bot]; norm_num
    · have hlam2 : lam (2, 0) = 1 := by dsimp [lam]; rw [if_pos (by norm_num)]; norm_num
      have hGf2 : G_flat (2, 0) = (0, 0) := by dsimp [G_flat]; rw [hlam2]; norm_num
      have hSh2 : S_horiz (0, 0) = (0, 0) := by dsimp [S_horiz, S₁]; rw [if_pos (by norm_num)]; simp
      dsimp [H_bot]; rw [hGf2, hSh2]; dsimp [aff_bot]; norm_num
    · have hlam_m2 : lam (-2, 0) = 1 := by dsimp [lam]; rw [if_neg (by norm_num)]
      have hGf : G_flat (-2, 0) = (0, -4) := by dsimp [G_flat]; rw [hlam_m2]; norm_num
      have hSh : S_horiz (0, -4) = (0, -4) := by dsimp [S_horiz, S₁]; rw [if_neg (by norm_num)]
      dsimp [H_bot]; rw [hGf, hSh]; dsimp [aff_bot]; norm_num
    · have hlam_m100 : lam (-100, 0) = 1 := by dsimp [lam]; rw [if_neg (by norm_num)]
      have hGf : G_flat (-100, 0) = (0, -102) := by dsimp [G_flat]; rw [hlam_m100]; norm_num
      have hSh : S_horiz (0, -102) = (0, -102) := by dsimp [S_horiz, S₁]; rw [if_neg (by norm_num)]
      dsimp [H_bot]; rw [hGf, hSh]; dsimp [aff_bot]; norm_num
    · intro Z
      have hlam_sym : lam (Z.1, -Z.2) = lam Z := by
        dsimp [lam]; have hsq : (-Z.2) ^ 2 = Z.2 ^ 2 := by ring
        rw [hsq]
      dsimp [H_bot, G_flat, S_horiz, aff_bot]
      rw [hlam_sym]
      have hneg_mul : -lam Z * -Z.2 = -(-lam Z * Z.2) := by ring
      rw [hneg_mul, hS₁_odd (-lam Z * Z.2) (lam Z * Z.1 - 2)]
      ext <;> dsimp <;> ring
    · intro Z hZ2
      have hlam_pos : 0 < lam Z := by linarith [hlam_ge1 Z]
      have hx0_neg : -lam Z * Z.2 < 0 := by nlinarith
      have hS1_0 : S₁ (0, lam Z * Z.1 - 2) = 0 := by dsimp [S₁]; split_ifs <;> simp
      have hS1_neg : S₁ (-lam Z * Z.2, lam Z * Z.1 - 2) < 0 := by
        rw [← hS1_0]; exact hS₁_strictMono _ hx0_neg
      dsimp [H_bot, G_flat, S_horiz, aff_bot]
      linarith
    · intro Z
      have hZ1_le_rad : Z.1 ≤ polarRadius Z := by
        unfold polarRadius
        calc Z.1 ≤ |Z.1| := le_abs_self Z.1
          _ = Real.sqrt (Z.1 ^ 2) := (Real.sqrt_sq_eq_abs Z.1).symm
          _ ≤ Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Z.2])
      have hlamZ1_le : lam Z * Z.1 ≤ polarRadius Z := by
        dsimp [lam]
        split_ifs with h
        · set μ := c_r (Z.1 ^ 2 + Z.2 ^ 2) * b_ang (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2))
          have hμ0 : 0 ≤ μ := mul_nonneg (hc_r_bounds _).1 (hb_ang_bounds _).1
          have hμ1 : μ ≤ 1 := by
            have hc := hc_r_bounds (Z.1 ^ 2 + Z.2 ^ 2)
            have hb := hb_ang_bounds (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2))
            nlinarith
          have hid_mul : (1 + μ * (Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 - 1)) * Z.1 =
              (1 - μ) * Z.1 + μ * polarRadius Z := by
            unfold polarRadius; field_simp [ne_of_gt h.1]; ring
          rw [hid_mul]; nlinarith
        · linarith
      dsimp [H_bot, G_flat, S_horiz, aff_bot]
      linarith
    · intro φ
      set c : ℝ → ℝ × ℝ := fun t => H_bot (2 * Real.cos t, 2 * Real.sin t)
      by_cases hA : 0 < Real.cos φ ∧ (Real.sin φ) ^ 2 < 1 / 10
      · let O_A : Set ℝ := {t | 0 < Real.cos t ∧ (Real.sin t) ^ 2 < 1 / 10}
        have hOA_open : IsOpen O_A :=
          (isOpen_lt continuous_const Real.continuous_cos).inter
            (isOpen_lt (Real.continuous_sin.pow 2) continuous_const)
        let c_A : ℝ → ℝ × ℝ := fun t => ((45 / 16) * S₁ (-2 * Real.tan t, 0), -3 / 4)
        have hev : c =ᶠ[nhds φ] c_A := by
          filter_upwards [hOA_open.mem_nhds hA] with t ht
          have ht_cos : 0 < Real.cos t := ht.1
          have ht_sin : (Real.sin t) ^ 2 < 1 / 10 := ht.2
          have hsq4 : (2 * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2 = 4 := by
            calc (2 * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2
                = 4 * ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) := by ring
              _ = 4 := by rw [Real.cos_sq_add_sin_sq]; norm_num
          have hq_eq : (2 * Real.sin t) ^ 2 / 4 = (Real.sin t) ^ 2 := by ring
          have hlam_t : lam (2 * Real.cos t, 2 * Real.sin t) = 1 / Real.cos t := by
            dsimp [lam]
            rw [if_pos ⟨by linarith, by rw [hsq4]; norm_num⟩, hsq4, hq_eq,
                hc_r_one 4 (by norm_num), hb_ang_one _ (le_of_lt ht_sin),
                show Real.sqrt 4 = 2 by norm_num]
            field_simp [ne_of_gt ht_cos]; ring
          have hGf_t : G_flat (2 * Real.cos t, 2 * Real.sin t) = (-2 * Real.tan t, 0) := by
            dsimp [G_flat]
            rw [hlam_t, Real.tan_eq_sin_div_cos]
            ext <;> dsimp <;> field_simp [ne_of_gt ht_cos] <;> ring
          dsimp [c, c_A, H_bot]
          rw [hGf_t]; dsimp [S_horiz, aff_bot]; norm_num
        have htan_hd : HasDerivAt (fun t : ℝ => -2 * Real.tan t) (-2 / (Real.cos φ) ^ 2) φ :=
          ((Real.hasDerivAt_tan (ne_of_gt hA.1)).const_mul (-2 : ℝ)).congr_deriv (by ring)
        have hS1_0_hd : HasDerivAt (fun x : ℝ => S₁ (x, 0))
            (deriv (fun x => S₁ (x, 0)) (-2 * Real.tan φ)) (-2 * Real.tan φ) := by
          have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => S₁ (x, 0)) :=
            hS₁_sm.comp (contDiff_id.prodMk contDiff_const)
          exact ((hsm.contDiffAt (x := -2 * Real.tan φ)).differentiableAt (by simp)).hasDerivAt
        have hcA_hd : HasDerivAt c_A
            ((45 / 16) * (deriv (fun x => S₁ (x, 0)) (-2 * Real.tan φ) * (-2 / (Real.cos φ) ^ 2)), 0) φ :=
          ((hS1_0_hd.comp φ htan_hd).const_mul (45 / 16 : ℝ)).prodMk (hasDerivAt_const φ (-3 / 4 : ℝ))
        have hc_eq_φ : c φ = c_A φ := hev.eq_of_nhds
        have hderiv_eq : deriv c φ = deriv c_A φ := hev.deriv_eq
        dsimp only
        change 0 < (c φ).1 * (deriv c φ).2 - ((c φ).2 + 1) * (deriv c φ).1
        rw [hc_eq_φ, hderiv_eq, hcA_hd.deriv]
        dsimp [c_A]
        have hd_pos : 0 < deriv (fun x => S₁ (x, 0)) (-2 * Real.tan φ) := by
          linarith [hS₁_deriv_x_ge (-2 * Real.tan φ) 0]
        have hcos2_pos : 0 < 1 / (Real.cos φ) ^ 2 := div_pos zero_lt_one (sq_pos_of_pos hA.1)
        have hrew : -2 / (Real.cos φ) ^ 2 = -2 * (1 / (Real.cos φ) ^ 2) := by ring
        rw [hrew]
        nlinarith
      · have hB : Real.cos φ < 0 ∨ 19 / 200 < (Real.sin φ) ^ 2 := by
          by_contra hnot; push_neg at hnot
          rcases hnot with ⟨hcos_ge, hsin_le⟩
          have hcos_pos : 0 < Real.cos φ := by
            rcases eq_or_lt_of_le hcos_ge with heq | hpos
            · have h1 := Real.sin_sq_add_cos_sq φ; rw [← heq] at h1; linarith
            · exact hpos
          exact hA ⟨hcos_pos, by linarith⟩
        let O_B : Set ℝ := {t | Real.cos t < 0 ∨ 19 / 200 < (Real.sin t) ^ 2}
        have hOB_open : IsOpen O_B :=
          (isOpen_lt Real.continuous_cos continuous_const).union
            (isOpen_lt continuous_const (Real.continuous_sin.pow 2))
        let lam₂ : ℝ → ℝ := fun t => lam (2 * Real.cos t, 2 * Real.sin t)
        have hlam₂_sm : ContDiff ℝ (⊤ : ℕ∞) lam₂ :=
          hlam_sm.comp ((contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin))
        let c_B : ℝ → ℝ × ℝ := fun t =>
          (-(45 / 8) * lam₂ t * Real.sin t, -1 + (1 / 4) * lam₂ t * Real.cos t)
        have hev : c =ᶠ[nhds φ] c_B := by
          filter_upwards [hOB_open.mem_nhds hB] with t ht
          set Zt := (2 * Real.cos t, 2 * Real.sin t)
          have hS1_id : S₁ (-lam Zt * Zt.2, lam Zt * Zt.1 - 2) = -lam Zt * Zt.2 := by
            rcases ht with hcos_neg | hsin_gt
            · have hlam1 : lam Zt = 1 := by dsimp [lam, Zt]; rw [if_neg (fun h => by linarith [h.1])]
              dsimp [S₁]; rw [if_neg (by rw [hlam1]; dsimp [Zt]; linarith)]
            · apply hS₁_id_far
              have hge1 := hlam_ge1 Zt
              have hsq : (-lam Zt * Zt.2) ^ 2 ≥ (3 / 5) ^ 2 := by
                dsimp [Zt]
                have hl2 : 1 ≤ (lam Zt) ^ 2 := by nlinarith
                calc (-lam Zt * (2 * Real.sin t)) ^ 2
                    = 4 * (lam Zt) ^ 2 * (Real.sin t) ^ 2 := by ring
                  _ ≥ 4 * 1 * (19 / 200) := by nlinarith [sq_nonneg (Real.sin t)]
                  _ ≥ (3 / 5) ^ 2 := by norm_num
              rw [← sq_abs (-lam Zt * Zt.2)] at hsq
              nlinarith [abs_nonneg (-lam Zt * Zt.2)]
          dsimp [c, c_B, H_bot, G_flat, S_horiz, aff_bot, lam₂, Zt]
          rw [hS1_id]; ext <;> dsimp <;> ring
        have hlam₂_hd := ((hlam₂_sm.contDiffAt (x := φ)).differentiableAt (by simp)).hasDerivAt
        have hcB1_hd : HasDerivAt (fun t : ℝ => -(45 / 8) * lam₂ t * Real.sin t)
            (-(45 / 8) * (deriv lam₂ φ * Real.sin φ + lam₂ φ * Real.cos φ)) φ :=
          (((hlam₂_hd.const_mul (-(45 / 8 : ℝ))).mul (Real.hasDerivAt_sin φ))).congr_deriv (by ring)
        have hcB2_hd : HasDerivAt (fun t : ℝ => -1 + (1 / 4) * lam₂ t * Real.cos t)
            ((1 / 4) * (deriv lam₂ φ * Real.cos φ - lam₂ φ * Real.sin φ)) φ :=
          ((hasDerivAt_const φ (-1 : ℝ)).add
            (((hlam₂_hd.const_mul (1 / 4 : ℝ)).mul (Real.hasDerivAt_cos φ)))).congr_deriv (by ring)
        have hc_eq_φ : c φ = c_B φ := hev.eq_of_nhds
        have hderiv_eq : deriv c φ = deriv c_B φ := hev.deriv_eq
        dsimp only
        change 0 < (c φ).1 * (deriv c φ).2 - ((c φ).2 + 1) * (deriv c φ).1
        rw [hc_eq_φ, hderiv_eq, (hcB1_hd.prodMk hcB2_hd).deriv]
        dsimp [c_B]
        have htrig := Real.sin_sq_add_cos_sq φ
        have hlam_ge : 1 ≤ lam₂ φ := hlam_ge1 _
        have halg :
            (-(45 / 8) * lam₂ φ * Real.sin φ) *
              ((1 / 4) * (deriv lam₂ φ * Real.cos φ - lam₂ φ * Real.sin φ)) -
            (-1 + (1 / 4) * lam₂ φ * Real.cos φ + 1) *
              (-(45 / 8) * (deriv lam₂ φ * Real.sin φ + lam₂ φ * Real.cos φ)) =
            (45 / 32) * (lam₂ φ) ^ 2 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) := by ring
        rw [halg, htrig, mul_one]
        nlinarith
    · intro φ hcos hsin2
      have hsq4 : (2 * Real.cos φ) ^ 2 + (2 * Real.sin φ) ^ 2 = 4 := by
        calc (2 * Real.cos φ) ^ 2 + (2 * Real.sin φ) ^ 2
            = 4 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
          _ = 4 := by rw [Real.cos_sq_add_sin_sq]; norm_num
      have hq_eq : (2 * Real.sin φ) ^ 2 / 4 = (Real.sin φ) ^ 2 := by ring
      have hlam_φ : lam (2 * Real.cos φ, 2 * Real.sin φ) = 1 / Real.cos φ := by
        dsimp [lam]
        rw [if_pos ⟨by linarith, by rw [hsq4]; norm_num⟩, hsq4, hq_eq,
            hc_r_one 4 (by norm_num), hb_ang_one _ hsin2, show Real.sqrt 4 = 2 by norm_num]
        field_simp [ne_of_gt hcos]; ring
      dsimp [H_bot, G_flat, S_horiz, aff_bot]
      rw [hlam_φ]; field_simp [ne_of_gt hcos]; ring
    · set φ₀ := Real.arctan (1 / 3)
      have hcos_pos : 0 < Real.cos φ₀ := by dsimp [φ₀]; rw [Real.cos_arctan]; positivity
      have hsin2 : (Real.sin φ₀) ^ 2 = 1 / 10 := by
        dsimp [φ₀]; rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]; norm_num
      have htan : Real.tan φ₀ = 1 / 3 := Real.tan_arctan (1 / 3)
      have hsq4 : (2 * Real.cos φ₀) ^ 2 + (2 * Real.sin φ₀) ^ 2 = 4 := by
        calc (2 * Real.cos φ₀) ^ 2 + (2 * Real.sin φ₀) ^ 2
            = 4 * ((Real.cos φ₀) ^ 2 + (Real.sin φ₀) ^ 2) := by ring
          _ = 4 := by rw [Real.cos_sq_add_sin_sq]; norm_num
      have hq_eq : (2 * Real.sin φ₀) ^ 2 / 4 = 1 / 10 := by rw [← hsin2]; ring
      have hlam_φ₀ : lam (2 * Real.cos φ₀, 2 * Real.sin φ₀) = 1 / Real.cos φ₀ := by
        dsimp [lam]
        rw [if_pos ⟨by linarith, by rw [hsq4]; norm_num⟩, hsq4, hq_eq,
            hc_r_one 4 (by norm_num), hb_ang_one _ le_rfl, show Real.sqrt 4 = 2 by norm_num]
        field_simp [ne_of_gt hcos_pos]; ring
      have hGf : G_flat (2 * Real.cos φ₀, 2 * Real.sin φ₀) = (-2 / 3, 0) := by
        dsimp [G_flat]; rw [hlam_φ₀]
        have hsin_eq : 2 * Real.sin φ₀ = (2 / 3) * Real.cos φ₀ := by
          have ht := Real.tan_eq_sin_div_cos φ₀
          rw [htan, eq_div_iff (ne_of_gt hcos_pos)] at ht; linarith
        rw [hsin_eq]; ext <;> dsimp <;> field_simp [ne_of_gt hcos_pos] <;> ring
      have hSh : S_horiz (-2 / 3, 0) = (-2 / 3, 0) := by
        dsimp [S_horiz]; rw [hS₁_id_far (-2 / 3) 0 (by norm_num)]
      dsimp [H_bot]; rw [hGf, hSh]; dsimp [aff_bot]; norm_num
    · intro φ
      set Z := (2 * Real.cos φ, 2 * Real.sin φ)
      have hsq4 : Z.1 ^ 2 + Z.2 ^ 2 = 4 := by
        dsimp [Z]
        calc (2 * Real.cos φ) ^ 2 + (2 * Real.sin φ) ^ 2
            = 4 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
          _ = 4 := by rw [Real.cos_sq_add_sin_sq]; norm_num
      by_cases hsub : 0 < Real.cos φ ∧ (Real.sin φ) ^ 2 ≤ 2 / 5
      · rcases hsub with ⟨hcos_pos, hsin_le⟩
        have hcos_sq : 3 / 5 ≤ (Real.cos φ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
        have hlam_ub : lam Z ≤ 1 / Real.cos φ := by
          dsimp [lam]
          rw [if_pos ⟨by dsimp [Z]; linarith, by rw [hsq4]; norm_num⟩, hsq4,
              hc_r_one 4 (by norm_num), show Real.sqrt 4 = 2 by norm_num]
          have hb := hb_ang_bounds (Z.2 ^ 2 / 4)
          have h1_le : 1 ≤ 2 / (2 * Real.cos φ) := by
            rw [one_le_div (by linarith)]; linarith [Real.cos_le_one φ]
          have hmul : 1 * b_ang (Z.2 ^ 2 / 4) * (2 / (2 * Real.cos φ) - 1) ≤
              1 * (2 / (2 * Real.cos φ) - 1) :=
            mul_le_mul_of_nonneg_right (by linarith [hb.2]) (by linarith)
          dsimp [Z] at hmul ⊢
          have hdiv_eq : 2 / (2 * Real.cos φ) = 1 / Real.cos φ := by field_simp [ne_of_gt hcos_pos]
          rw [hdiv_eq] at hmul ⊢; linarith
        set x₀ := -lam Z * Z.2
        set y₀ := lam Z * Z.1 - 2
        have hx₀_sq : x₀ ^ 2 ≤ 8 / 3 := by
          have hl_ge1 := hlam_ge1 Z
          have hl_sq : (lam Z) ^ 2 ≤ 1 / (Real.cos φ) ^ 2 := by
            have hpos_inv : 0 < 1 / Real.cos φ := by positivity
            have := mul_le_mul hlam_ub hlam_ub (by linarith) (le_of_lt hpos_inv)
            simpa [sq, div_pow] using this
          have h1 : x₀ ^ 2 = 4 * (lam Z) ^ 2 * (Real.sin φ) ^ 2 := by dsimp [x₀, Z]; ring
          have h2 : 4 * (lam Z) ^ 2 * (Real.sin φ) ^ 2 ≤ 4 * (1 / (Real.cos φ) ^ 2) * (2 / 5) := by
            have ha : (lam Z) ^ 2 * (Real.sin φ) ^ 2 ≤ (1 / (Real.cos φ) ^ 2) * (2 / 5) :=
              mul_le_mul hl_sq hsin_le (sq_nonneg _) (by positivity)
            linarith
          have h3 : 4 * (1 / (Real.cos φ) ^ 2) * (2 / 5) ≤ 8 / 3 := by
            have hc_pos : 0 < (Real.cos φ) ^ 2 := by linarith
            rw [show 4 * (1 / (Real.cos φ) ^ 2) * (2 / 5) = (8 / 5) / (Real.cos φ) ^ 2 by ring,
                div_le_iff₀ hc_pos]
            linarith
          linarith
        have hS1_sq : (S₁ (x₀, y₀)) ^ 2 ≤ 8 / 3 := by
          by_cases hx_abs : |x₀| ≤ 3 / 5
          · rw [abs_le] at hx_abs
            have hlo : -(3 / 5 : ℝ) ≤ S₁ (x₀, y₀) := by
              have hid1 : S₁ (-(3 / 5), y₀) = -(3 / 5) := hS₁_id_far (-(3 / 5)) y₀ (by norm_num)
              rw [← hid1]; exact (hS₁_strictMono y₀).monotone hx_abs.1
            have hhi : S₁ (x₀, y₀) ≤ 3 / 5 := by
              have hid2 : S₁ (3 / 5, y₀) = 3 / 5 := hS₁_id_far (3 / 5) y₀ (by norm_num)
              rw [← hid2]; exact (hS₁_strictMono y₀).monotone hx_abs.2
            nlinarith
          · rw [not_le] at hx_abs
            rw [hS₁_id_far x₀ y₀ (le_of_lt hx_abs)]
            exact hx₀_sq
        have hy₀_lo : -2 < y₀ := by dsimp [y₀, Z]; have := hlam_ge1 Z; nlinarith
        have hy₀_hi : y₀ ≤ 0 := by
          dsimp [y₀, Z]
          have hmul := mul_le_mul_of_nonneg_right hlam_ub (show (0 : ℝ) ≤ 2 * Real.cos φ by linarith)
          have hcanc : 1 / Real.cos φ * (2 * Real.cos φ) = 2 := by field_simp [ne_of_gt hcos_pos]
          linarith
        dsimp only
        change (((H_bot Z).1 / 9) ^ 2 + (((H_bot Z).2 + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5)
        dsimp [H_bot, G_flat, S_horiz, aff_bot]
        change (((45 / 16) * S₁ (x₀, y₀) / 9) ^ 2 + ((-3 / 4 + (1 / 8) * y₀ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5)
        have hX_term : ((45 / 16) * S₁ (x₀, y₀) / 9) ^ 2 ≤ 25 / 96 := by
          have hrew : ((45 / 16 : ℝ) * S₁ (x₀, y₀) / 9) ^ 2 = (25 / 256) * (S₁ (x₀, y₀)) ^ 2 := by ring
          rw [hrew]; linarith
        have hY_term : ((-3 / 4 + (1 / 8) * y₀ + 9 / 5) / (29 / 20)) ^ 2 ≤ 441 / 841 := by nlinarith
        linarith
      · have hsub_b : Real.cos φ ≤ 0 ∨ 2 / 5 < (Real.sin φ) ^ 2 := by
          by_contra hnot; push_neg at hnot; exact hsub hnot
        have hlam1 : lam Z = 1 := by
          rcases hsub_b with hcos_le | hsin_gt
          · dsimp [lam, Z]; rw [if_neg (fun h => by linarith [h.1])]
          · dsimp [lam]
            split_ifs
            · have hq : Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2) = (Real.sin φ) ^ 2 := by rw [hsq4]; dsimp [Z]; ring
              rw [hq, hb_ang_zero _ (le_of_lt hsin_gt)]; ring
            · rfl
        have hS1_eq : S₁ (-Z.2, Z.1 - 2) = -Z.2 := by
          rcases hsub_b with hcos_le | hsin_gt
          · dsimp [S₁, Z]; rw [if_neg (by linarith)]
          · apply hS₁_id_far
            have hsq : (-Z.2) ^ 2 > (3 / 5) ^ 2 := by dsimp [Z]; linarith
            rw [← sq_abs (-Z.2)] at hsq
            nlinarith [abs_nonneg (-Z.2)]
        dsimp only
        change (((H_bot Z).1 / 9) ^ 2 + (((H_bot Z).2 + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5)
        dsimp [H_bot, G_flat, S_horiz, aff_bot]
        rw [hlam1, one_mul, show -1 * Z.2 = -Z.2 by ring, hS1_eq]
        dsimp [Z]
        nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (3885 * Real.cos φ - 1024)]
    · intro r ⟨hr_lo, hr_hi⟩ φ ⟨hφ_lo, hφ_hi⟩
      have hφ_abs : |φ| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, hφ_hi⟩
      have hcos_ge : 49 / 50 ≤ Real.cos φ := by
        have h1 := @Real.one_sub_sq_div_two_le_cos φ
        have hsq : φ ^ 2 ≤ 1 / 25 := by rw [← sq_abs φ]; nlinarith [abs_nonneg φ]
        linarith
      have hcos_pos : 0 < Real.cos φ := by linarith
      have hsin_abs : |Real.sin φ| ≤ 1 / 5 := le_trans (@Real.abs_sin_le_abs φ) hφ_abs
      have hsin_sq : (Real.sin φ) ^ 2 ≤ 1 / 25 := by
        rw [← sq_abs (Real.sin φ)]; nlinarith [abs_nonneg (Real.sin φ)]
      have htan_abs : |Real.tan φ| ≤ 10 / 49 := by
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]; nlinarith
      set Z := (r * Real.cos φ, r * Real.sin φ)
      have hZ_sq : Z.1 ^ 2 + Z.2 ^ 2 = r ^ 2 := by
        dsimp [Z]
        calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
            = r ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hr_pos : 0 < r := by linarith
      have hq_eq : Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2) = (Real.sin φ) ^ 2 := by
        rw [hZ_sq]; dsimp [Z]; field_simp [ne_of_gt hr_pos]
      have hlam_Z : lam Z = 1 / Real.cos φ := by
        dsimp [lam]
        rw [if_pos ⟨by dsimp [Z]; positivity, by rw [hZ_sq]; nlinarith⟩,
            hq_eq, hZ_sq, hc_r_one (r ^ 2) (by nlinarith),
            hb_ang_one _ (by linarith), Real.sqrt_sq (le_of_lt hr_pos)]
        dsimp [Z]; field_simp [ne_of_gt hr_pos, ne_of_gt hcos_pos]; ring
      have hGf_Z : G_flat Z = (-r * Real.tan φ, r - 2) := by
        dsimp [G_flat, Z]; rw [hlam_Z, Real.tan_eq_sin_div_cos]
        ext <;> dsimp <;> field_simp [ne_of_gt hcos_pos] <;> ring
      have hx0_sq : (-r * Real.tan φ) ^ 2 ≤ 17 / 100 := by
        have habs : |-r * Real.tan φ| < (101 / 50) * (10 / 49) := by
          rw [abs_mul, abs_neg, abs_of_pos hr_pos]
          have h1 : r * |Real.tan φ| ≤ r * (10 / 49) := mul_le_mul_of_nonneg_left htan_abs (le_of_lt hr_pos)
          have h2 : r * (10 / 49) < (101 / 50) * (10 / 49) := by linarith
          linarith
        have hsq_lt : (-r * Real.tan φ) ^ 2 < ((101 / 50 : ℝ) * (10 / 49)) ^ 2 := by
          rw [← sq_abs (-r * Real.tan φ)]; nlinarith [abs_nonneg (-r * Real.tan φ)]
        linarith
      have hS1_Z : S₁ (-r * Real.tan φ, r - 2) = -2 * φ := by
        dsimp [S₁]
        rw [if_pos (by linarith), hc_Y_one (r - 2) ⟨by linarith, by linarith⟩, hc_u_one _ hx0_sq]
        have hdiv : (-r * Real.tan φ) / (r - 2 + 2) = -Real.tan φ := by
          have : r - 2 + 2 = r := by ring
          rw [this]; field_simp [ne_of_gt hr_pos]
        rw [hdiv, Real.arctan_neg, Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
        ring
      dsimp [H_bot]; rw [hGf_Z]; dsimp [S_horiz]; rw [hS1_Z]; dsimp [aff_bot]
      ext <;> dsimp <;> ring
    · intro r ⟨hr_lo, hr_hi⟩ φ hφ_lo hφ_hi hY_gt
      have hr_pos : 0 < r := by linarith
      set Z := (r * Real.cos φ, r * Real.sin φ)
      have hrad_Z : polarRadius Z = r := by
        unfold polarRadius; dsimp [Z]
        have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
              = r ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
      set x₀ := -lam Z * Z.2
      set y₀ := lam Z * Z.1 - 2
      have hy₀_gt : -2 / 25 < y₀ := by
        dsimp [H_bot, G_flat, S_horiz, aff_bot] at hY_gt
        change -19 / 25 < -3 / 4 + (1 / 8) * y₀ at hY_gt; linarith
      have hy₀_lt : y₀ < 1 / 50 := by
        have hZ1_le : Z.1 ≤ r := by
          rw [← hrad_Z]; unfold polarRadius
          calc Z.1 ≤ |Z.1| := le_abs_self Z.1
            _ = Real.sqrt (Z.1 ^ 2) := (Real.sqrt_sq_eq_abs Z.1).symm
            _ ≤ Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Z.2])
        have hlZ1 : lam Z * Z.1 ≤ r := by
          dsimp [lam]
          split_ifs with h
          · set μ := c_r (Z.1 ^ 2 + Z.2 ^ 2) * b_ang (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2))
            have hμ1 : μ ≤ 1 := by
              have hc := hc_r_bounds (Z.1 ^ 2 + Z.2 ^ 2)
              have hb := hb_ang_bounds (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2))
              nlinarith
            have hid_mul : (1 + μ * (Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 - 1)) * Z.1 =
                (1 - μ) * Z.1 + μ * polarRadius Z := by
              unfold polarRadius; field_simp [ne_of_gt h.1]; ring
            rw [hid_mul, hrad_Z]; nlinarith
          · linarith
        dsimp [y₀]; linarith
      set h := y₀ + 2
      have hh_lo : 48 / 25 < h := by dsimp [h]; linarith
      have hh_hi : h < 101 / 50 := by dsimp [h]; linarith
      have hh_eq : h = lam Z * r * Real.cos φ := by dsimp [h, y₀, Z]; ring
      have hcos_pos : 0 < Real.cos φ := by
        have hl_pos : 0 < lam Z * r := mul_pos (by linarith [hlam_ge1 Z]) hr_pos
        exact pos_of_mul_pos_right (by linarith [hh_lo, hh_eq]) (le_of_lt hl_pos)
      have hφ_lt_pi2 : |φ| < Real.pi / 2 := by
        by_contra hge; rw [not_lt] at hge
        have hle := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
        rw [Real.cos_abs] at hle; linarith
      have htan15_le : Real.tan (1 / 5) ≤ 10 / 49 := by
        have hc_ge : 49 / 50 ≤ Real.cos (1 / 5) := by
          have := @Real.one_sub_sq_div_two_le_cos (1 / 5 : ℝ); norm_num at this; exact this
        have hs_le : Real.sin (1 / 5) ≤ 1 / 5 := Real.sin_le (by norm_num)
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]; linarith
      have htan15_pos : 0 < Real.tan (1 / 5) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num) (by linarith [Real.pi_gt_three])
      let x_star := h * Real.tan (1 / 5)
      have hx_star_pos : 0 < x_star := mul_pos (by linarith) htan15_pos
      have hx₀_abs_ge : x_star ≤ |x₀| := by
        have hx₀_eq : x₀ = -h * Real.tan φ := by
          rw [hh_eq, Real.tan_eq_sin_div_cos]; dsimp [x₀, Z]; field_simp [ne_of_gt hcos_pos]
        have htan_abs_eq : |Real.tan φ| = Real.tan |φ| := by
          rcases le_or_gt 0 φ with h0 | h0
          · rw [abs_of_nonneg h0]
            exact abs_of_nonneg (le_of_lt (Real.tan_pos_of_pos_of_lt_pi_div_two
              (by rw [abs_of_nonneg h0] at hφ_lo; linarith) (by rwa [abs_of_nonneg h0] at hφ_lt_pi2)))
          · have hpos_t := Real.tan_pos_of_pos_of_lt_pi_div_two
              (neg_pos.mpr h0) (by rwa [abs_of_neg h0] at hφ_lt_pi2)
            have hneg_t : Real.tan φ < 0 := by rw [Real.tan_neg] at hpos_t; linarith
            rw [abs_of_neg h0, Real.tan_neg, abs_of_neg hneg_t]
        have htan_mono : Real.tan (1 / 5) ≤ Real.tan |φ| :=
          Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_gt_three], hφ_lt_pi2⟩ hφ_lo
        rw [hx₀_eq, abs_mul, abs_neg, abs_of_pos (by linarith [hh_lo]), htan_abs_eq]
        exact mul_le_mul_of_nonneg_left htan_mono (by linarith [hh_lo])
      have hx_star_sq : x_star ^ 2 ≤ 17 / 100 := by
        have hx_lt : x_star < (101 / 50) * (10 / 49) := by
          dsimp [x_star]
          have h1 : h * Real.tan (1 / 5) ≤ h * (10 / 49) :=
            mul_le_mul_of_nonneg_left htan15_le (by linarith [hh_lo])
          linarith
        nlinarith [hx_star_pos]
      have hS1_star : S₁ (x_star, y₀) = 2 / 5 := by
        dsimp [S₁]
        rw [if_pos (by linarith), hc_Y_one y₀ ⟨by linarith, by linarith⟩, hc_u_one x_star hx_star_sq]
        have hdiv : x_star / (y₀ + 2) = Real.tan (1 / 5) := by
          change (h * Real.tan (1 / 5)) / h = Real.tan (1 / 5)
          exact mul_div_cancel_left₀ _ (by linarith [hh_lo])
        rw [hdiv, Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
        norm_num
      have hS1_abs_eq : |S₁ (x₀, y₀)| = S₁ (|x₀|, y₀) := by
        have hS0 : S₁ (0, y₀) = 0 := by dsimp [S₁]; split_ifs <;> simp
        rcases le_or_gt 0 x₀ with hx0 | hx0
        · rw [abs_of_nonneg hx0]
          have hge : 0 ≤ S₁ (x₀, y₀) := by rw [← hS0]; exact (hS₁_strictMono y₀).monotone hx0
          exact abs_of_nonneg hge
        · rw [abs_of_neg hx0]
          have hlt : S₁ (x₀, y₀) < 0 := by rw [← hS0]; exact hS₁_strictMono y₀ hx0
          rw [abs_of_neg hlt, ← hS₁_odd x₀ y₀]
      have hS1_ge : 2 / 5 ≤ |S₁ (x₀, y₀)| := by
        rw [hS1_abs_eq, ← hS1_star]; exact (hS₁_strictMono y₀).monotone hx₀_abs_ge
      dsimp [H_bot, G_flat, S_horiz, aff_bot]
      change 9 / 8 ≤ |(45 / 16) * S₁ (x₀, y₀)|
      rw [abs_mul, show |(45 / 16 : ℝ)| = 45 / 16 by norm_num]; linarith
    · intro r ⟨hr_lo, hr_hi⟩ φ hφ_lo hφ_hi
      have hr_pos : 0 < r := by linarith
      set Z := (r * Real.cos φ, r * Real.sin φ)
      have hrad_Z : polarRadius Z = r := by
        unfold polarRadius; dsimp [Z]
        have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
              = r ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
      set x₀ := -lam Z * Z.2
      set y₀ := lam Z * Z.1 - 2
      by_cases hy_neg : y₀ < 0
      · right
        dsimp [H_bot, G_flat, S_horiz, aff_bot]
        change -3 / 4 + (1 / 8) * y₀ < -3 / 4; linarith
      · left
        rw [not_lt] at hy_neg
        have hy₀_lt : y₀ < 1 / 50 := by
          have hZ1_le : Z.1 ≤ r := by
            rw [← hrad_Z]; unfold polarRadius
            calc Z.1 ≤ |Z.1| := le_abs_self Z.1
              _ = Real.sqrt (Z.1 ^ 2) := (Real.sqrt_sq_eq_abs Z.1).symm
              _ ≤ Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Z.2])
          have hlZ1 : lam Z * Z.1 ≤ r := by
            dsimp [lam]
            split_ifs with h
            · set μ := c_r (Z.1 ^ 2 + Z.2 ^ 2) * b_ang (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2))
              have hμ1 : μ ≤ 1 := by
                have hc := hc_r_bounds (Z.1 ^ 2 + Z.2 ^ 2)
                have hb := hb_ang_bounds (Z.2 ^ 2 / (Z.1 ^ 2 + Z.2 ^ 2))
                nlinarith
              have hid_mul : (1 + μ * (Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) / Z.1 - 1)) * Z.1 =
                  (1 - μ) * Z.1 + μ * polarRadius Z := by
                unfold polarRadius; field_simp [ne_of_gt h.1]; ring
              rw [hid_mul, hrad_Z]; nlinarith
            · linarith
          dsimp [y₀]; linarith
        set h := y₀ + 2
        have hh_lo : 2 ≤ h := by dsimp [h]; linarith
        have hh_hi : h < 101 / 50 := by dsimp [h]; linarith
        have hh_eq : h = lam Z * r * Real.cos φ := by dsimp [h, y₀, Z]; ring
        have hcos_pos : 0 < Real.cos φ := by
          have hl_pos : 0 < lam Z * r := mul_pos (by linarith [hlam_ge1 Z]) hr_pos
          exact pos_of_mul_pos_right (by linarith [hh_lo, hh_eq]) (le_of_lt hl_pos)
        have hφ_lt_pi2 : |φ| < Real.pi / 2 := by
          by_contra hge; rw [not_lt] at hge
          have hle := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
          rw [Real.cos_abs] at hle; linarith
        have htan845_pos : 0 < Real.tan (8 / 45) :=
          Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num) (by linarith [Real.pi_gt_three])
        have htan845_le : Real.tan (8 / 45) ≤ 10 / 49 := by
          have hlt15 : Real.tan (8 / 45) < Real.tan (1 / 5) :=
            Real.strictMonoOn_tan ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (by norm_num)
          have hc_ge : 49 / 50 ≤ Real.cos (1 / 5) := by
            have := @Real.one_sub_sq_div_two_le_cos (1 / 5 : ℝ); norm_num at this; exact this
          have hs_le : Real.sin (1 / 5) ≤ 1 / 5 := Real.sin_le (by norm_num)
          have ht15 : Real.tan (1 / 5) ≤ 10 / 49 := by
            rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]; linarith
          linarith
        let x_ss := h * Real.tan (8 / 45)
        have hx_ss_pos : 0 < x_ss := mul_pos (by linarith) htan845_pos
        have hx₀_abs_gt : x_ss < |x₀| := by
          have hx₀_eq : x₀ = -h * Real.tan φ := by
            rw [hh_eq, Real.tan_eq_sin_div_cos]; dsimp [x₀, Z]; field_simp [ne_of_gt hcos_pos]
          have htan_abs_eq : |Real.tan φ| = Real.tan |φ| := by
            rcases le_or_gt 0 φ with h0 | h0
            · rw [abs_of_nonneg h0]
              exact abs_of_nonneg (le_of_lt (Real.tan_pos_of_pos_of_lt_pi_div_two
                (by rw [abs_of_nonneg h0] at hφ_lo; linarith) (by rwa [abs_of_nonneg h0] at hφ_lt_pi2)))
            · have hpos_t := Real.tan_pos_of_pos_of_lt_pi_div_two
                (neg_pos.mpr h0) (by rwa [abs_of_neg h0] at hφ_lt_pi2)
              have hneg_t : Real.tan φ < 0 := by rw [Real.tan_neg] at hpos_t; linarith
              rw [abs_of_neg h0, Real.tan_neg, abs_of_neg hneg_t]
          have htan_lt : Real.tan (8 / 45) < Real.tan |φ| :=
            Real.strictMonoOn_tan
              ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
              ⟨by linarith [Real.pi_gt_three], hφ_lt_pi2⟩ hφ_lo
          rw [hx₀_eq, abs_mul, abs_neg, abs_of_pos (by linarith [hh_lo]), htan_abs_eq]
          exact mul_lt_mul_of_pos_left htan_lt (by linarith [hh_lo])
        have hx_ss_sq : x_ss ^ 2 ≤ 17 / 100 := by
          have hx_lt : x_ss < (101 / 50) * (10 / 49) := by
            dsimp [x_ss]
            have h1 : h * Real.tan (8 / 45) ≤ h * (10 / 49) :=
              mul_le_mul_of_nonneg_left htan845_le (by linarith [hh_lo])
            linarith
          nlinarith [hx_ss_pos]
        have hS1_ss : S₁ (x_ss, y₀) = 16 / 45 := by
          dsimp [S₁]
          rw [if_pos (by linarith), hc_Y_one y₀ ⟨by linarith, by linarith⟩, hc_u_one x_ss hx_ss_sq]
          have hdiv : x_ss / (y₀ + 2) = Real.tan (8 / 45) := by
            change (h * Real.tan (8 / 45)) / h = Real.tan (8 / 45)
            exact mul_div_cancel_left₀ _ (by linarith [hh_lo])
          rw [hdiv, Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
          norm_num
        have hS1_abs_eq : |S₁ (x₀, y₀)| = S₁ (|x₀|, y₀) := by
          have hS0 : S₁ (0, y₀) = 0 := by dsimp [S₁]; split_ifs <;> simp
          rcases le_or_gt 0 x₀ with hx0 | hx0
          · rw [abs_of_nonneg hx0]
            have hge : 0 ≤ S₁ (x₀, y₀) := by rw [← hS0]; exact (hS₁_strictMono y₀).monotone hx0
            exact abs_of_nonneg hge
          · rw [abs_of_neg hx0]
            have hlt : S₁ (x₀, y₀) < 0 := by rw [← hS0]; exact hS₁_strictMono y₀ hx0
            rw [abs_of_neg hlt, ← hS₁_odd x₀ y₀]
        have hS1_gt : 16 / 45 < |S₁ (x₀, y₀)| := by
          rw [hS1_abs_eq, ← hS1_ss]; exact hS₁_strictMono y₀ hx₀_abs_gt
        dsimp [H_bot, G_flat, S_horiz, aff_bot]
        change 1 < |(45 / 16) * S₁ (x₀, y₀)|
        rw [abs_mul, show |(45 / 16 : ℝ)| = 45 / 16 by norm_num]; linarith

  obtain ⟨H_bot, H_bot_inv, hH⟩ := step_s3

  
  
  
  have step_s4 : ∃ R_bulb : ℝ → ℝ, IsRBGFlatBulbStarSpec H_bot R_bulb := by
    rcases hH with ⟨hH_pair, hH00, hH20, hHm20, hHm100, hH_sym, hH_sin_neg, hH_y_ub,
                    hH_star, hH_flat_top, hH_atan13, hH_ell, _, _, _⟩
    rcases hH_pair with ⟨hH_sm, _, hH_left, hH_right, _, _⟩

    let c : ℝ → ℝ × ℝ := fun t => H_bot (2 * Real.cos t, 2 * Real.sin t)
    have hc_sm : ContDiff ℝ (⊤ : ℕ∞) c :=
      hH_sm.comp ((contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin))

    let c₁ : ℝ → ℝ := fun t => (c t).1
    let c₂ : ℝ → ℝ := fun t => (c t).2
    have hc₁_sm : ContDiff ℝ (⊤ : ℕ∞) c₁ := contDiff_fst.comp hc_sm
    have hc₂_sm : ContDiff ℝ (⊤ : ℕ∞) c₂ := contDiff_snd.comp hc_sm
    have hc_deriv_pair : ∀ t : ℝ, deriv c t = (deriv c₁ t, deriv c₂ t) := by
      intro t
      have hd1 : HasDerivAt c₁ (deriv c₁ t) t := (hc₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hd2 : HasDerivAt c₂ (deriv c₂ t) t := (hc₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
      exact (hd1.prodMk hd2).deriv

    let V₁ : ℝ → ℝ := fun t => c₂ t + 1
    let V₂ : ℝ → ℝ := fun t => -c₁ t
    have hV₁_sm : ContDiff ℝ (⊤ : ℕ∞) V₁ := hc₂_sm.add contDiff_const
    have hV₂_sm : ContDiff ℝ (⊤ : ℕ∞) V₂ := hc₁_sm.neg

    have hV₁_hd : ∀ t : ℝ, HasDerivAt V₁ (deriv c₂ t) t := fun t =>
      (((hc₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).add (hasDerivAt_const t (1 : ℝ))).congr_deriv
        (by ring)
    have hV₂_hd : ∀ t : ℝ, HasDerivAt V₂ (-deriv c₁ t) t := fun t =>
      ((hc₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).neg

    let W : ℝ → ℝ := fun t => V₁ t * deriv V₂ t - V₂ t * deriv V₁ t
    have hW_eq : ∀ t : ℝ, W t = (c t).1 * (deriv c t).2 - ((c t).2 + 1) * (deriv c t).1 := by
      intro t; dsimp [W, V₁, V₂, c₁, c₂]
      rw [(hV₁_hd t).deriv, (hV₂_hd t).deriv, hc_deriv_pair t]; ring
    have hW_pos : ∀ t : ℝ, 0 < W t := fun t => by rw [hW_eq t]; exact hH_star t

    have hW_sm : ContDiff ℝ (⊤ : ℕ∞) W := by
      have hdV₁_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv V₁) := by
        have heq : deriv V₁ = deriv c₂ := funext fun t => (hV₁_hd t).deriv
        rw [heq]; exact hc₂_sm.deriv'
      have hdV₂_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv V₂) := by
        have heq : deriv V₂ = fun t => -deriv c₁ t := funext fun t => (hV₂_hd t).deriv
        rw [heq]; exact hc₁_sm.deriv'.neg
      exact (hV₁_sm.mul hdV₂_sm).sub (hV₂_sm.mul hdV₁_sm)

    let R_sq : ℝ → ℝ := fun t => V₁ t ^ 2 + V₂ t ^ 2
    have hR_sq_sm : ContDiff ℝ (⊤ : ℕ∞) R_sq := (hV₁_sm.pow 2).add (hV₂_sm.pow 2)
    have hR_sq_pos : ∀ t : ℝ, 0 < R_sq t := by
      intro t
      by_contra hle
      have h1 : V₁ t = 0 := by nlinarith [sq_nonneg (V₁ t), sq_nonneg (V₂ t)]
      have h2 : V₂ t = 0 := by nlinarith [sq_nonneg (V₁ t), sq_nonneg (V₂ t)]
      have hw0 : W t = 0 := by dsimp [W]; rw [h1, h2]; ring
      linarith [hW_pos t]

    let R_fn : ℝ → ℝ := fun t => Real.sqrt (R_sq t)
    have hR_fn_pos : ∀ t : ℝ, 0 < R_fn t := fun t => Real.sqrt_pos.mpr (hR_sq_pos t)
    have hR_fn_sm : ContDiff ℝ (⊤ : ℕ∞) R_fn := by
      rw [contDiff_iff_contDiffAt]
      intro t
      exact hR_sq_sm.contDiffAt.sqrt (ne_of_gt (hR_sq_pos t))

    have hV_sym : ∀ t : ℝ, V₁ (-t) = V₁ t ∧ V₂ (-t) = -V₂ t := by
      intro t
      have hcs : c (-t) = (-(c t).1, (c t).2) := by
        dsimp [c]; rw [Real.cos_neg, Real.sin_neg]
        have hmul : (2 : ℝ) * -Real.sin t = -(2 * Real.sin t) := by ring
        rw [hmul]; exact hH_sym (2 * Real.cos t, 2 * Real.sin t)
      dsimp [V₁, V₂, c₁, c₂]; rw [hcs]; simp

    have hV_per : ∀ t : ℝ, V₁ (t + 2 * Real.pi) = V₁ t ∧ V₂ (t + 2 * Real.pi) = V₂ t := by
      intro t; dsimp [V₁, V₂, c₁, c₂, c]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩

    have hR_fn_per : ∀ t : ℝ, R_fn (t + 2 * Real.pi) = R_fn t := by
      intro t; dsimp [R_fn, R_sq]; rw [(hV_per t).1, (hV_per t).2]

    let κ : ℝ → ℝ := fun t => W t / R_sq t
    have hκ_sm : ContDiff ℝ (⊤ : ℕ∞) κ := by
      rw [contDiff_iff_contDiffAt]; intro t
      exact hW_sm.contDiffAt.div hR_sq_sm.contDiffAt (ne_of_gt (hR_sq_pos t))
    have hκ_pos : ∀ t : ℝ, 0 < κ t := fun t => div_pos (hW_pos t) (hR_sq_pos t)

    have hκ_even : ∀ t : ℝ, κ (-t) = κ t := by
      intro t
      have hd1 : deriv V₁ (-t) = -deriv V₁ t := by
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
        have hcomp : HasDerivAt (fun x : ℝ => V₁ (-x)) (deriv V₁ (-t) * (-1)) t :=
          ((hV₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).comp t hneg
        have heq : (fun x : ℝ => V₁ (-x)) = V₁ := funext fun x => (hV_sym x).1
        rw [heq] at hcomp
        have hu := hcomp.unique (hV₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        linarith
      have hd2 : deriv V₂ (-t) = deriv V₂ t := by
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
        have hcomp : HasDerivAt (fun x : ℝ => V₂ (-x)) (deriv V₂ (-t) * (-1)) t :=
          ((hV₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).comp t hneg
        have heq : (fun x : ℝ => V₂ (-x)) = fun x => -V₂ x := funext fun x => (hV_sym x).2
        rw [heq] at hcomp
        have hu := hcomp.unique ((hV₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.neg)
        linarith
      dsimp [κ, W, R_sq]; rw [(hV_sym t).1, (hV_sym t).2, hd1, hd2]; ring

    have hκ_per : ∀ t : ℝ, κ (t + 2 * Real.pi) = κ t := by
      intro t
      have hd1 : deriv V₁ (t + 2 * Real.pi) = deriv V₁ t := by
        have hsh : HasDerivAt (fun x : ℝ => x + 2 * Real.pi) 1 t :=
          ((hasDerivAt_id t).add (hasDerivAt_const t (2 * Real.pi))).congr_deriv (by ring)
        have hcomp : HasDerivAt (fun x : ℝ => V₁ (x + 2 * Real.pi)) (deriv V₁ (t + 2 * Real.pi) * 1) t :=
          ((hV₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).comp t hsh
        have heq : (fun x : ℝ => V₁ (x + 2 * Real.pi)) = V₁ := funext fun x => (hV_per x).1
        rw [heq] at hcomp
        have hu := hcomp.unique (hV₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        linarith
      have hd2 : deriv V₂ (t + 2 * Real.pi) = deriv V₂ t := by
        have hsh : HasDerivAt (fun x : ℝ => x + 2 * Real.pi) 1 t :=
          ((hasDerivAt_id t).add (hasDerivAt_const t (2 * Real.pi))).congr_deriv (by ring)
        have hcomp : HasDerivAt (fun x : ℝ => V₂ (x + 2 * Real.pi)) (deriv V₂ (t + 2 * Real.pi) * 1) t :=
          ((hV₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).comp t hsh
        have heq : (fun x : ℝ => V₂ (x + 2 * Real.pi)) = V₂ := funext fun x => (hV_per x).2
        rw [heq] at hcomp
        have hu := hcomp.unique (hV₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        linarith
      dsimp [κ, W, R_sq]; rw [(hV_per t).1, (hV_per t).2, hd1, hd2]

    obtain ⟨hψ_deriv, hψ_sm⟩ := antideriv_smooth κ hκ_sm 0
    set ψ_lift : ℝ → ℝ := fun φ => ∫ t in (0 : ℝ)..φ, κ t

    have hψ_zero : ψ_lift 0 = 0 := intervalIntegral.integral_same
    have hψ_mono : StrictMono ψ_lift :=
      strictMono_of_deriv_pos (fun φ => by rw [(hψ_deriv φ).deriv]; exact hκ_pos φ)

    have hψ_odd : ∀ φ : ℝ, ψ_lift (-φ) = -ψ_lift φ := by
      let E : ℝ → ℝ := fun φ => ψ_lift φ + ψ_lift (-φ)
      have hEd : ∀ φ : ℝ, HasDerivAt E 0 φ := by
        intro φ
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) φ := (hasDerivAt_id φ).neg
        exact ((hψ_deriv φ).add ((hψ_deriv (-φ)).comp φ hneg)).congr_deriv (by rw [hκ_even φ]; ring)
      intro φ
      have hc := is_const_of_deriv_eq_zero (fun x => (hEd x).differentiableAt)
        (fun x => (hEd x).deriv) φ 0
      dsimp [E] at hc; rw [neg_zero, hψ_zero] at hc; linarith

    have hV_polar : ∀ φ : ℝ,
        V₁ φ = R_fn φ * Real.cos (ψ_lift φ) ∧ V₂ φ = R_fn φ * Real.sin (ψ_lift φ) := by
      let u₁ : ℝ → ℝ := fun φ => V₁ φ / R_fn φ
      let u₂ : ℝ → ℝ := fun φ => V₂ φ / R_fn φ
      have hu₁_sm : ContDiff ℝ (⊤ : ℕ∞) u₁ := by
        rw [contDiff_iff_contDiffAt]; intro t
        exact hV₁_sm.contDiffAt.div hR_fn_sm.contDiffAt (ne_of_gt (hR_fn_pos t))
      have hu₂_sm : ContDiff ℝ (⊤ : ℕ∞) u₂ := by
        rw [contDiff_iff_contDiffAt]; intro t
        exact hV₂_sm.contDiffAt.div hR_fn_sm.contDiffAt (ne_of_gt (hR_fn_pos t))
      have hu_unit : ∀ t : ℝ, u₁ t ^ 2 + u₂ t ^ 2 = 1 := by
        intro t; dsimp [u₁, u₂]
        have hsq : R_fn t ^ 2 = R_sq t := Real.sq_sqrt (le_of_lt (hR_sq_pos t))
        have hne : R_fn t ≠ 0 := ne_of_gt (hR_fn_pos t)
        calc (V₁ t / R_fn t) ^ 2 + (V₂ t / R_fn t) ^ 2
            = R_sq t / R_fn t ^ 2 := by dsimp [R_sq]; field_simp [hne]
          _ = 1 := by rw [hsq, div_self (ne_of_gt (hR_sq_pos t))]
      have hu_dot : ∀ t : ℝ, u₁ t * deriv u₁ t + u₂ t * deriv u₂ t = 0 := by
        intro t
        have hd1 := ((hu₁_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hd2 := ((hu₂_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hsum : HasDerivAt (fun x : ℝ => u₁ x * u₁ x + u₂ x * u₂ x)
            ((deriv u₁ t * u₁ t + u₁ t * deriv u₁ t) + (deriv u₂ t * u₂ t + u₂ t * deriv u₂ t)) t :=
          (hd1.mul hd1).add (hd2.mul hd2)
        have hconst_fn : (fun x : ℝ => u₁ x * u₁ x + u₂ x * u₂ x) = fun _ => 1 := by
          funext x; simpa [sq] using hu_unit x
        rw [hconst_fn] at hsum
        have hz := hsum.unique (hasDerivAt_const t (1 : ℝ))
        linarith
      have hu_cross : ∀ t : ℝ, u₁ t * deriv u₂ t - u₂ t * deriv u₁ t = κ t := by
        intro t
        have hR_hd := ((hR_fn_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hu₁_hd := ((hu₁_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hu₂_hd := ((hu₂_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hV₁_eq_prod : V₁ = R_fn * u₁ := by
          funext x; dsimp [u₁]; exact (mul_div_cancel₀ _ (ne_of_gt (hR_fn_pos x))).symm
        have hV₂_eq_prod : V₂ = R_fn * u₂ := by
          funext x; dsimp [u₂]; exact (mul_div_cancel₀ _ (ne_of_gt (hR_fn_pos x))).symm
        have hdV₁ : deriv V₁ t = deriv R_fn t * u₁ t + R_fn t * deriv u₁ t := by
          have hp := hR_hd.mul hu₁_hd; rw [← hV₁_eq_prod] at hp; exact hp.deriv
        have hdV₂ : deriv V₂ t = deriv R_fn t * u₂ t + R_fn t * deriv u₂ t := by
          have hp := hR_hd.mul hu₂_hd; rw [← hV₂_eq_prod] at hp; exact hp.deriv
        have hV₁_val : V₁ t = R_fn t * u₁ t := congrFun hV₁_eq_prod t
        have hV₂_val : V₂ t = R_fn t * u₂ t := congrFun hV₂_eq_prod t
        have hW_val : W t = R_fn t ^ 2 * (u₁ t * deriv u₂ t - u₂ t * deriv u₁ t) := by
          dsimp [W]; rw [hV₁_val, hV₂_val, hdV₁, hdV₂]; ring
        have hsq : R_fn t ^ 2 = R_sq t := Real.sq_sqrt (le_of_lt (hR_sq_pos t))
        dsimp [κ]; rw [hW_val, hsq, mul_div_cancel_left₀ _ (ne_of_gt (hR_sq_pos t))]
      let E₁ : ℝ → ℝ := fun t => u₁ t * Real.cos (ψ_lift t) + u₂ t * Real.sin (ψ_lift t)
      let E₂ : ℝ → ℝ := fun t => -u₁ t * Real.sin (ψ_lift t) + u₂ t * Real.cos (ψ_lift t)
      have hdu₁_eq : ∀ t : ℝ, deriv u₁ t + u₂ t * κ t = 0 := by
        intro t
        have h1 := hu_unit t; have h2 := hu_dot t; have h3 := hu_cross t
        linear_combination -(deriv u₁ t) * h1 + (u₁ t) * h2 - (u₂ t) * h3
      have hdu₂_eq : ∀ t : ℝ, deriv u₂ t - u₁ t * κ t = 0 := by
        intro t
        have h1 := hu_unit t; have h2 := hu_dot t; have h3 := hu_cross t
        linear_combination -(deriv u₂ t) * h1 + (u₂ t) * h2 + (u₁ t) * h3
      have hE₁_d : ∀ t : ℝ, HasDerivAt E₁ 0 t := by
        intro t
        have hu₁_hd := ((hu₁_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hu₂_hd := ((hu₂_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hcos_hd : HasDerivAt (fun x => Real.cos (ψ_lift x)) (-Real.sin (ψ_lift t) * κ t) t :=
          (Real.hasDerivAt_cos (ψ_lift t)).comp t (hψ_deriv t)
        have hsin_hd : HasDerivAt (fun x => Real.sin (ψ_lift x)) (Real.cos (ψ_lift t) * κ t) t :=
          (Real.hasDerivAt_sin (ψ_lift t)).comp t (hψ_deriv t)
        exact ((hu₁_hd.mul hcos_hd).add (hu₂_hd.mul hsin_hd)).congr_deriv (by
          have h1 := hdu₁_eq t; have h2 := hdu₂_eq t
          linear_combination Real.cos (ψ_lift t) * h1 + Real.sin (ψ_lift t) * h2)
      have hE₂_d : ∀ t : ℝ, HasDerivAt E₂ 0 t := by
        intro t
        have hu₁_hd := ((hu₁_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hu₂_hd := ((hu₂_sm.contDiffAt (x := t)).differentiableAt (by simp)).hasDerivAt
        have hcos_hd : HasDerivAt (fun x => Real.cos (ψ_lift x)) (-Real.sin (ψ_lift t) * κ t) t :=
          (Real.hasDerivAt_cos (ψ_lift t)).comp t (hψ_deriv t)
        have hsin_hd : HasDerivAt (fun x => Real.sin (ψ_lift x)) (Real.cos (ψ_lift t) * κ t) t :=
          (Real.hasDerivAt_sin (ψ_lift t)).comp t (hψ_deriv t)
        have hterm1 : HasDerivAt (fun x => -(u₁ x * Real.sin (ψ_lift x)))
            (-(deriv u₁ t * Real.sin (ψ_lift t) + u₁ t * (Real.cos (ψ_lift t) * κ t))) t :=
          (hu₁_hd.mul hsin_hd).neg
        have hE₂_eq : E₂ = fun x => -(u₁ x * Real.sin (ψ_lift x)) + u₂ x * Real.cos (ψ_lift x) := by
          funext x; dsimp [E₂]; ring
        rw [hE₂_eq]
        exact (hterm1.add (hu₂_hd.mul hcos_hd)).congr_deriv (by
          have h1 := hdu₁_eq t; have h2 := hdu₂_eq t
          linear_combination -Real.sin (ψ_lift t) * h1 + Real.cos (ψ_lift t) * h2)
      have hV0 : V₁ 0 = 1 / 4 ∧ V₂ 0 = 0 := by
        have hc0 : c 0 = (0, -3 / 4) := by dsimp [c]; simp [hH20]
        dsimp [V₁, V₂, c₁, c₂]; rw [hc0]; norm_num
      have hR0 : R_fn 0 = 1 / 4 := by dsimp [R_fn, R_sq]; rw [hV0.1, hV0.2]; norm_num
      have hE₁_0 : E₁ 0 = 1 := by dsimp [E₁, u₁, u₂]; rw [hV0.1, hV0.2, hR0, hψ_zero]; norm_num
      have hE₂_0 : E₂ 0 = 0 := by dsimp [E₂, u₁, u₂]; rw [hV0.1, hV0.2, hR0, hψ_zero]; norm_num
      intro φ
      have hE₁_val : E₁ φ = 1 := by
        rw [is_const_of_deriv_eq_zero (fun x => (hE₁_d x).differentiableAt)
          (fun x => (hE₁_d x).deriv) φ 0, hE₁_0]
      have hE₂_val : E₂ φ = 0 := by
        rw [is_const_of_deriv_eq_zero (fun x => (hE₂_d x).differentiableAt)
          (fun x => (hE₂_d x).deriv) φ 0, hE₂_0]
      have hu₁_val : u₁ φ = Real.cos (ψ_lift φ) := by
        calc u₁ φ = u₁ φ * ((Real.cos (ψ_lift φ)) ^ 2 + (Real.sin (ψ_lift φ)) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = E₁ φ * Real.cos (ψ_lift φ) - E₂ φ * Real.sin (ψ_lift φ) := by dsimp [E₁, E₂]; ring
          _ = Real.cos (ψ_lift φ) := by rw [hE₁_val, hE₂_val]; ring
      have hu₂_val : u₂ φ = Real.sin (ψ_lift φ) := by
        calc u₂ φ = u₂ φ * ((Real.cos (ψ_lift φ)) ^ 2 + (Real.sin (ψ_lift φ)) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = E₁ φ * Real.sin (ψ_lift φ) + E₂ φ * Real.cos (ψ_lift φ) := by dsimp [E₁, E₂]; ring
          _ = Real.sin (ψ_lift φ) := by rw [hE₁_val, hE₂_val]; ring
      have hne : R_fn φ ≠ 0 := ne_of_gt (hR_fn_pos φ)
      dsimp [u₁, u₂] at hu₁_val hu₂_val
      exact ⟨by rw [← hu₁_val, mul_div_cancel₀ _ hne], by rw [← hu₂_val, mul_div_cancel₀ _ hne]⟩

    have hψ_pi : ψ_lift Real.pi = Real.pi := by
      have hVpi : V₁ Real.pi = -1 / 4 ∧ V₂ Real.pi = 0 := by
        have hcpi : c Real.pi = (0, -5 / 4) := by
          dsimp [c]; rw [Real.cos_pi, Real.sin_pi]; simpa using hHm20
        dsimp [V₁, V₂, c₁, c₂]; rw [hcpi]; norm_num
      have hRpi : R_fn Real.pi = 1 / 4 := by dsimp [R_fn, R_sq]; rw [hVpi.1, hVpi.2]; norm_num
      have hsin_pi0 : Real.sin (ψ_lift Real.pi) = 0 := by
        have h := (hV_polar Real.pi).2; rw [hVpi.2, hRpi] at h; linarith
      have hψ_pos : 0 < ψ_lift Real.pi := by rw [← hψ_zero]; exact hψ_mono Real.pi_pos
      have hsin_pos_Ioo : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Real.sin (ψ_lift φ) := by
        intro φ ⟨h0, hpi⟩
        have hZ2_pos : 0 < 2 * Real.sin φ := by linarith [Real.sin_pos_of_pos_of_lt_pi h0 hpi]
        have hc1_neg : (c φ).1 < 0 := hH_sin_neg (2 * Real.cos φ, 2 * Real.sin φ) hZ2_pos
        have hV2_pos : 0 < V₂ φ := by dsimp [V₂, c₁]; linarith
        rw [(hV_polar φ).2] at hV2_pos
        exact pos_of_mul_pos_right hV2_pos (le_of_lt (hR_fn_pos φ))
      rcases lt_trichotomy (ψ_lift Real.pi) Real.pi with hlt | heq | hgt
      · have hpos := Real.sin_pos_of_pos_of_lt_pi hψ_pos hlt; linarith
      · exact heq
      · obtain ⟨φ_star, hφ_mem, hφ_eq⟩ := intermediate_value_Icc (le_of_lt Real.pi_pos)
          hψ_sm.continuous.continuousOn ⟨by rw [hψ_zero]; exact le_of_lt Real.pi_pos, le_of_lt hgt⟩
        have hne0 : φ_star ≠ 0 := by intro h0; rw [h0, hψ_zero] at hφ_eq; linarith [Real.pi_pos]
        have hnepi : φ_star ≠ Real.pi := by intro hp; rw [hp] at hφ_eq; linarith
        have hpos := hsin_pos_Ioo φ_star ⟨lt_of_le_of_ne hφ_mem.1 hne0.symm, lt_of_le_of_ne hφ_mem.2 hnepi⟩
        rw [hφ_eq, Real.sin_pi] at hpos; linarith

    have hψ_per : ∀ φ : ℝ, ψ_lift (φ + 2 * Real.pi) = ψ_lift φ + 2 * Real.pi := by
      let D : ℝ → ℝ := fun φ => ψ_lift (φ + 2 * Real.pi) - ψ_lift φ
      have hDd : ∀ φ : ℝ, HasDerivAt D 0 φ := by
        intro φ
        have hsh : HasDerivAt (fun x : ℝ => x + 2 * Real.pi) 1 φ :=
          ((hasDerivAt_id φ).add (hasDerivAt_const φ (2 * Real.pi))).congr_deriv (by ring)
        have hcomp : HasDerivAt (ψ_lift ∘ fun x : ℝ => x + 2 * Real.pi) ((1 : ℝ) • κ (φ + 2 * Real.pi)) φ :=
          (hψ_deriv (φ + 2 * Real.pi)).scomp φ hsh
        exact (hcomp.sub (hψ_deriv φ)).congr_deriv (by rw [smul_eq_mul, hκ_per φ]; ring)
      intro φ
      have hc := is_const_of_deriv_eq_zero (fun x => (hDd x).differentiableAt)
        (fun x => (hDd x).deriv) φ (-Real.pi)
      dsimp [D] at hc
      have harg : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [harg, hψ_odd Real.pi, hψ_pi] at hc; linarith

    have hψ_per_int : ∀ (φ : ℝ) (k : ℤ), ψ_lift (φ + k * (2 * Real.pi)) = ψ_lift φ + k * (2 * Real.pi) := by
      have hnat : ∀ (φ : ℝ) (n : ℕ), ψ_lift (φ + n * (2 * Real.pi)) = ψ_lift φ + n * (2 * Real.pi) := by
        intro φ n
        induction n with
        | zero => simp
        | succ m ih =>
            have h1 : φ + ↑(m + 1) * (2 * Real.pi) = (φ + ↑m * (2 * Real.pi)) + 2 * Real.pi := by
              push_cast; ring
            rw [h1, hψ_per, ih]; push_cast; ring
      intro φ k
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · simpa using hnat φ n
      · have h1 := hnat (φ - n * (2 * Real.pi)) n
        have h2 : φ - ↑n * (2 * Real.pi) + ↑n * (2 * Real.pi) = φ := by ring
        rw [h2] at h1
        have h3 : φ + ↑(-↑n : ℤ) * (2 * Real.pi) = φ - ↑n * (2 * Real.pi) := by push_cast; ring
        rw [h3]; push_cast; linarith

    have hψ_bij : Function.Bijective ψ_lift := by
      refine ⟨hψ_mono.injective, ?_⟩
      intro y
      let k : ℤ := Int.floor (y / (2 * Real.pi))
      have hpi2 : 0 < 2 * Real.pi := by positivity
      have hlo : ψ_lift (k * (2 * Real.pi)) ≤ y := by
        have h := hψ_per_int 0 k
        rw [zero_add, hψ_zero, zero_add] at h; rw [h]
        exact (le_div_iff₀ hpi2).mp (Int.floor_le (y / (2 * Real.pi)))
      have hhi : y ≤ ψ_lift ((k + 1 : ℤ) * (2 * Real.pi)) := by
        have h := hψ_per_int 0 (k + 1)
        rw [zero_add, hψ_zero, zero_add] at h; rw [h]
        have hfl := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (y / (2 * Real.pi)))
        push_cast; linarith
      have hab : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; nlinarith
      obtain ⟨φ, _, hφ⟩ := intermediate_value_Icc hab hψ_sm.continuous.continuousOn ⟨hlo, hhi⟩
      exact ⟨φ, hφ⟩

    let ψ_inv : ℝ → ℝ := Function.surjInv hψ_bij.2
    have hψ_right : ∀ y : ℝ, ψ_lift (ψ_inv y) = y := Function.surjInv_eq hψ_bij.2
    have hψ_left : ∀ φ : ℝ, ψ_inv (ψ_lift φ) = φ := fun φ => hψ_bij.1 (hψ_right (ψ_lift φ))

    have hψ_inv_sm : ContDiff ℝ (⊤ : ℕ∞) ψ_inv := by
      rw [contDiff_iff_contDiffAt]
      intro y₀
      let x₀ := ψ_inv y₀
      have hx₀ : ψ_lift x₀ = y₀ := hψ_right y₀
      have hbij_fd : Function.Bijective (fderiv ℝ ψ_lift x₀) := by
        have hfderiv_eq : fderiv ℝ ψ_lift x₀ = (κ x₀) • ContinuousLinearMap.id ℝ ℝ :=
          ContinuousLinearMap.ext fun v => by
            rw [(hψ_deriv x₀).hasFDerivAt.fderiv]
            simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
              ContinuousLinearMap.id_apply, smul_eq_mul]
            ring
        rw [hfderiv_eq]
        have hne : κ x₀ ≠ 0 := ne_of_gt (hκ_pos x₀)
        refine ⟨fun u v huv => ?_, fun w => ⟨w / κ x₀, ?_⟩⟩
        · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at huv
          exact mul_left_cancel₀ hne huv
        · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
          exact mul_div_cancel₀ w hne
      let L₀ : ℝ ≃L[ℝ] ℝ :=
        (LinearEquiv.ofBijective (fderiv ℝ ψ_lift x₀ : ℝ →ₗ[ℝ] ℝ) hbij_fd).toContinuousLinearEquiv
      have hL₀_coe : (L₀ : ℝ →L[ℝ] ℝ) = fderiv ℝ ψ_lift x₀ := ContinuousLinearMap.ext fun _ => rfl
      have hfderiv₀ : HasFDerivAt ψ_lift (L₀ : ℝ →L[ℝ] ℝ) x₀ := by
        rw [hL₀_coe]; exact (hψ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hcont₀ : ContDiffAt ℝ (⊤ : ℕ∞) ψ_lift x₀ := hψ_sm.contDiffAt
      let e := hcont₀.toOpenPartialHomeomorph ψ_lift hfderiv₀ (by simp)
      have hx₀_src : x₀ ∈ e.source := hcont₀.mem_toOpenPartialHomeomorph_source hfderiv₀ (by simp)
      have he_coe : (e : ℝ → ℝ) = ψ_lift := hcont₀.toOpenPartialHomeomorph_coe hfderiv₀ (by simp)
      have hy₀_tgt : y₀ ∈ e.target := by rw [← hx₀, ← he_coe]; exact e.map_source hx₀_src
      have h_symm_y₀ : e.symm y₀ = x₀ := by have h1 := e.left_inv hx₀_src; rwa [he_coe, hx₀] at h1
      have hsymm_smooth : ContDiffAt ℝ (⊤ : ℕ∞) e.symm y₀ :=
        e.contDiffAt_symm hy₀_tgt
          (by rw [h_symm_y₀]; exact hfderiv₀)
          (by rw [he_coe]; exact hψ_sm.contDiffAt)
      apply hsymm_smooth.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hy₀_tgt] with y hy
      have h_eq : ψ_lift (e.symm y) = y := by rw [← he_coe]; exact e.right_inv hy
      calc ψ_inv y = ψ_inv (ψ_lift (e.symm y)) := by rw [h_eq]
        _ = e.symm y := hψ_left (e.symm y)

    have hψ_inv_per : ∀ y : ℝ, ψ_inv (y + 2 * Real.pi) = ψ_inv y + 2 * Real.pi := by
      intro y; apply hψ_bij.1; rw [hψ_right, hψ_per, hψ_right]

    have hψ_inv_odd : ∀ y : ℝ, ψ_inv (-y) = -ψ_inv y := by
      intro y; apply hψ_bij.1; rw [hψ_right, hψ_odd, hψ_right]

    have hψ_inv_mono : StrictMono ψ_inv := by
      intro y₁ y₂ hlt
      by_contra hge; rw [not_lt] at hge
      have hle := hψ_mono.monotone hge
      rw [hψ_right, hψ_right] at hle; linarith

    let R_bulb : ℝ → ℝ := fun ψ => R_fn (ψ_inv ψ)
    refine ⟨R_bulb, ?_⟩

    have hR_bulb_sm : ContDiff ℝ (⊤ : ℕ∞) R_bulb := hR_fn_sm.comp hψ_inv_sm
    have hR_bulb_per : ∀ ψ : ℝ, R_bulb (ψ + 2 * Real.pi) = R_bulb ψ := by
      intro ψ; dsimp [R_bulb]; rw [hψ_inv_per, hR_fn_per]
    have hR_bulb_pos : ∀ ψ : ℝ, 0 < R_bulb ψ := fun ψ => hR_fn_pos (ψ_inv ψ)

    have hR_bulb_curve : ∀ ψ : ℝ,
        let φ := ψ_inv ψ
        c φ = (-R_bulb ψ * Real.sin ψ, -1 + R_bulb ψ * Real.cos ψ) := by
      intro ψ
      set φ := ψ_inv ψ
      have hpol := hV_polar φ
      rw [hψ_right ψ] at hpol
      have h1 : (c φ).2 + 1 = R_bulb ψ * Real.cos ψ := hpol.1
      have h2 : -(c φ).1 = R_bulb ψ * Real.sin ψ := hpol.2
      ext <;> dsimp <;> linarith

    have hR_bulb_ell : ∀ ψ : ℝ,
        -1 + R_bulb ψ * Real.cos ψ ≤ -3 / 4 ∧
        ((-R_bulb ψ * Real.sin ψ) / 9) ^ 2 +
          ((-1 + R_bulb ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5 := by
      intro ψ
      set φ := ψ_inv ψ
      have hc_eq := hR_bulb_curve ψ
      dsimp only at hc_eq
      have hy_ub : (c φ).2 ≤ -3 / 4 := by
        have hub := hH_y_ub (2 * Real.cos φ, 2 * Real.sin φ)
        have hrad2 : polarRadius (2 * Real.cos φ, 2 * Real.sin φ) = 2 := by
          unfold polarRadius
          have hsq : (2 * Real.cos φ) ^ 2 + (2 * Real.sin φ) ^ 2 = 2 ^ 2 := by
            calc (2 * Real.cos φ) ^ 2 + (2 * Real.sin φ) ^ 2
                = 4 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
              _ = 2 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; norm_num
          rw [hsq, Real.sqrt_sq (by norm_num)]
        rw [hrad2] at hub; dsimp [c]; linarith
      have hell := hH_ell φ
      dsimp only at hell
      change ((c φ).1 / 9) ^ 2 + (((c φ).2 + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5 at hell
      rw [hc_eq] at hy_ub hell
      exact ⟨hy_ub, hell⟩

    have hR_per_int : ∀ (x : ℝ) (m : ℤ), R_bulb (x + m * (2 * Real.pi)) = R_bulb x := by
      have hnat : ∀ (x : ℝ) (n : ℕ), R_bulb (x + n * (2 * Real.pi)) = R_bulb x := by
        intro x n
        induction n with
        | zero => simp
        | succ m ih =>
            have h1 : x + ↑(m + 1) * (2 * Real.pi) = (x + ↑m * (2 * Real.pi)) + 2 * Real.pi := by
              push_cast; ring
            rw [h1, hR_bulb_per, ih]
      intro x m
      rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
      · simpa using hnat x n
      · have h1 := hnat (x - n * (2 * Real.pi)) n
        have h2 : x - ↑n * (2 * Real.pi) + ↑n * (2 * Real.pi) = x := by ring
        rw [h2] at h1
        have h3 : x + ↑(-↑n : ℤ) * (2 * Real.pi) = x - ↑n * (2 * Real.pi) := by push_cast; ring
        rw [h3, ← h1]

    have hR_bulb_wedge : ∀ ψ : ℝ,
        0 < Real.cos ψ → |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ →
          R_bulb ψ = (1 / 4) / Real.cos ψ := by
      set φ₀ := Real.arctan (1 / 3)
      have hφ₀_pos : 0 < φ₀ := Real.arctan_pos.mpr (by norm_num)
      have hφ₀_lt_pi2 : φ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / 3)
      have hc_φ₀ : c φ₀ = (-15 / 8, -3 / 4) := hH_atan13
      have hV_φ₀ : V₁ φ₀ = 1 / 4 ∧ V₂ φ₀ = 15 / 8 := by dsimp [V₁, V₂, c₁, c₂]; rw [hc_φ₀]; norm_num
      have hψ_φ₀ : ψ_lift φ₀ = Real.arctan (15 / 2) := by
        have hpol := hV_polar φ₀
        rw [hV_φ₀.1, hV_φ₀.2] at hpol
        have hcos_pos : 0 < Real.cos (ψ_lift φ₀) :=
          pos_of_mul_pos_right (by linarith [hpol.1]) (le_of_lt (hR_fn_pos φ₀))
        have hψ_gt0 : 0 < ψ_lift φ₀ := by rw [← hψ_zero]; exact hψ_mono hφ₀_pos
        have hψ_lt_pi : ψ_lift φ₀ < Real.pi := by rw [← hψ_pi]; exact hψ_mono (by linarith [Real.pi_pos])
        have hψ_lt_pi2 : ψ_lift φ₀ < Real.pi / 2 := by
          by_contra hge; rw [not_lt] at hge
          have hle := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
          linarith
        have htan : Real.tan (ψ_lift φ₀) = 15 / 2 := by
          rw [Real.tan_eq_sin_div_cos]
          have hneR : R_fn φ₀ ≠ 0 := ne_of_gt (hR_fn_pos φ₀)
          have hs : Real.sin (ψ_lift φ₀) = (15 / 8) / R_fn φ₀ := by rw [eq_div_iff hneR]; linarith [hpol.2]
          have hc : Real.cos (ψ_lift φ₀) = (1 / 4) / R_fn φ₀ := by rw [eq_div_iff hneR]; linarith [hpol.1]
          rw [hs, hc]; field_simp [hneR]; ring
        rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) hψ_lt_pi2]
      intro ψ hcos_pos hsin_le
      let ψ₀ := Real.arctan (Real.tan ψ)
      have hcos_eq : Real.cos ψ₀ = Real.cos ψ := by
        dsimp [ψ₀]; rw [Real.cos_arctan, Real.tan_eq_sin_div_cos]
        have hsq : 1 + (Real.sin ψ / Real.cos ψ) ^ 2 = 1 / (Real.cos ψ) ^ 2 := by
          have hne : Real.cos ψ ≠ 0 := ne_of_gt hcos_pos
          field_simp [hne]; rw [add_comm, Real.sin_sq_add_cos_sq]
        rw [hsq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (le_of_lt hcos_pos), one_div_one_div]
      have hsin_eq : Real.sin ψ₀ = Real.sin ψ := by
        dsimp [ψ₀]; rw [Real.sin_arctan]
        have hcos_atan : 1 / Real.sqrt (1 + (Real.tan ψ) ^ 2) = Real.cos ψ := by
          rw [← Real.cos_arctan]; exact hcos_eq
        calc Real.tan ψ / Real.sqrt (1 + (Real.tan ψ) ^ 2)
            = Real.tan ψ * (1 / Real.sqrt (1 + (Real.tan ψ) ^ 2)) := by ring
          _ = (Real.sin ψ / Real.cos ψ) * Real.cos ψ := by rw [hcos_atan, Real.tan_eq_sin_div_cos]
          _ = Real.sin ψ := div_mul_cancel₀ _ (ne_of_gt hcos_pos)
      obtain ⟨k, hk⟩ := angle_eq_mod_two_pi hcos_eq.symm hsin_eq.symm
      have hR_eq : R_bulb ψ = R_bulb ψ₀ := by rw [hk, hR_per_int]
      have htan_abs : |Real.tan ψ| ≤ 9 / 2 := by
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]
        exact hsin_le
      have h_atan_mono : StrictMono Real.arctan :=
        strictMono_of_deriv_pos (fun x => by rw [(Real.hasDerivAt_arctan x).deriv]; positivity)
      have hψ₀_abs : |ψ₀| < ψ_lift φ₀ := by
        have h_odd_atan : |Real.arctan (Real.tan ψ)| = Real.arctan |Real.tan ψ| := by
          rcases le_or_gt 0 (Real.tan ψ) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)]
          · have hneg_at : Real.arctan (Real.tan ψ) < 0 := by
              have := h_atan_mono h; rwa [Real.arctan_zero] at this
            rw [abs_of_neg h, abs_of_neg hneg_at, Real.arctan_neg]
        dsimp [ψ₀]; rw [h_odd_atan, hψ_φ₀]; exact h_atan_mono (by linarith)
      set φ := ψ_inv ψ₀
      have hφ_abs : |φ| < φ₀ := by
        rw [abs_lt] at hψ₀_abs ⊢
        constructor
        · have h := hψ_inv_mono hψ₀_abs.1; rwa [hψ_inv_odd, hψ_left] at h
        · have h := hψ_inv_mono hψ₀_abs.2; rwa [hψ_left] at h
      have hφ_cos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hφ_abs).1], by linarith [(abs_lt.mp hφ_abs).2]⟩
      have hφ_sin_sq : (Real.sin φ) ^ 2 ≤ 1 / 10 := by
        have hsin_φ₀_sq : (Real.sin φ₀) ^ 2 = 1 / 10 := by
          dsimp [φ₀]; rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]; norm_num
        have hsin_abs_lt : |Real.sin φ| < Real.sin φ₀ := by
          have hsin_abs : |Real.sin φ| = Real.sin |φ| := by
            rcases le_or_gt 0 φ with h | h
            · rw [abs_of_nonneg h]
              exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [(abs_lt.mp hφ_abs).2, Real.pi_pos]))
            · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h)
                (by linarith [(abs_lt.mp hφ_abs).1, Real.pi_pos])
              have hneg_sin : Real.sin φ < 0 := by rw [Real.sin_neg] at hpos; linarith
              rw [abs_of_neg h, Real.sin_neg, abs_of_neg hneg_sin]
          rw [hsin_abs]
          exact Real.strictMonoOn_sin
            ⟨by linarith [abs_nonneg φ, Real.pi_pos], le_of_lt (lt_trans hφ_abs hφ₀_lt_pi2)⟩
            ⟨by linarith [Real.pi_pos], le_of_lt hφ₀_lt_pi2⟩ hφ_abs
        have hsin_φ₀_pos : 0 < Real.sin φ₀ :=
          Real.sin_pos_of_pos_of_lt_pi hφ₀_pos (by linarith [Real.pi_pos])
        have hsq_lt : (Real.sin φ) ^ 2 < (Real.sin φ₀) ^ 2 := by
          rw [← sq_abs (Real.sin φ)]; nlinarith [abs_nonneg (Real.sin φ)]
        linarith
      have hy_flat : (c φ).2 = -3 / 4 := hH_flat_top φ hφ_cos_pos hφ_sin_sq
      have hcurve := congrArg Prod.snd (hR_bulb_curve ψ₀)
      dsimp only at hcurve
      change (c φ).2 = -1 + R_bulb ψ₀ * Real.cos ψ₀ at hcurve
      rw [hy_flat, hcos_eq, ← hR_eq] at hcurve
      rw [eq_div_iff (ne_of_gt hcos_pos)]
      linarith

    have hDisk_eq :
        H_bot '' rbgClosedDisk2 2 =
          {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧
            p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2} := by
      let f_star : ℝ × ℝ → ℝ := fun p =>
        p.1 ^ 2 + (p.2 + 1) ^ 2 - R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2
      have hf_le_imp_y : ∀ p : ℝ × ℝ, f_star p ≤ 0 → p.2 ≤ -3 / 4 := by
        intro p hle
        by_cases hp1 : p.2 ≤ -1
        · linarith
        · rw [not_le] at hp1
          set v : ℝ × ℝ := (p.2 + 1, -p.1)
          have hv1_pos : 0 < v.1 := by dsimp [v]; linarith
          set rv := polarRadius v
          have hrv_pos : 0 < rv := by
            dsimp [rv]; unfold polarRadius; exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v.2])
          set ψ := polarAngle v
          have hv_rec := polar_reconstruct v
          have hv1_eq : rv * Real.cos ψ = p.2 + 1 := congrArg Prod.fst hv_rec
          have hcos_pos : 0 < Real.cos ψ := pos_of_mul_pos_right (by linarith) (le_of_lt hrv_pos)
          have hrv_sq : rv ^ 2 ≤ R_bulb ψ ^ 2 := by
            have hsq : rv ^ 2 = p.1 ^ 2 + (p.2 + 1) ^ 2 := by
              dsimp [rv, v]; unfold polarRadius; rw [Real.sq_sqrt (by positivity)]; ring
            dsimp [f_star, v, ψ] at hle ⊢; linarith
          have hrv_le : rv ≤ R_bulb ψ := by nlinarith [hR_bulb_pos ψ, hrv_pos]
          have hub := (hR_bulb_ell ψ).1
          have hmul : rv * Real.cos ψ ≤ R_bulb ψ * Real.cos ψ :=
            mul_le_mul_of_nonneg_right hrv_le (le_of_lt hcos_pos)
          linarith
      have hS2_img : H_bot '' {Z : ℝ × ℝ | Z.1 ^ 2 + Z.2 ^ 2 = 4} = {p : ℝ × ℝ | f_star p = 0} := by
        ext p
        constructor
        · rintro ⟨Z, hZ4, rfl⟩
          have hZ_eq : Z = (2 * Real.cos (polarAngle Z), 2 * Real.sin (polarAngle Z)) := by
            have hrec := (polar_reconstruct Z).symm
            have hrad2 : polarRadius Z = 2 := by unfold polarRadius; rw [hZ4]; norm_num
            rwa [hrad2] at hrec
          set φ := polarAngle Z
          rw [hZ_eq]
          change f_star (c φ) = 0
          set v : ℝ × ℝ := ((c φ).2 + 1, -(c φ).1)
          have hv_pol : v = (R_fn φ * Real.cos (ψ_lift φ), R_fn φ * Real.sin (ψ_lift φ)) :=
            Prod.ext (hV_polar φ).1 (hV_polar φ).2
          have hv_rad : polarRadius v = R_fn φ := by
            unfold polarRadius
            have hsq : v.1 ^ 2 + v.2 ^ 2 = R_sq φ := by dsimp [v, R_sq, V₁, V₂, c₁, c₂]
            rw [hsq]
          have hv_rec := polar_reconstruct v
          rw [hv_rad] at hv_rec
          have hneR : R_fn φ ≠ 0 := ne_of_gt (hR_fn_pos φ)
          have hc_ang : Real.cos (polarAngle v) = Real.cos (ψ_lift φ) :=
            mul_left_cancel₀ hneR (congrArg Prod.fst (hv_rec.trans hv_pol))
          have hs_ang : Real.sin (polarAngle v) = Real.sin (ψ_lift φ) :=
            mul_left_cancel₀ hneR (congrArg Prod.snd (hv_rec.trans hv_pol))
          obtain ⟨k, hk⟩ := angle_eq_mod_two_pi hc_ang hs_ang
          have hR_val : R_bulb (polarAngle v) = R_fn φ := by
            rw [hk, hR_per_int]; dsimp [R_bulb]; rw [hψ_left]
          show (c φ).1 ^ 2 + ((c φ).2 + 1) ^ 2 - R_bulb (polarAngle v) ^ 2 = 0
          rw [hR_val]
          have hsq : R_fn φ ^ 2 = R_sq φ := Real.sq_sqrt (le_of_lt (hR_sq_pos φ))
          rw [hsq]; dsimp [R_sq, V₁, V₂, c₁, c₂]; ring
        · intro hf0
          show p ∈ H_bot '' {Z : ℝ × ℝ | Z.1 ^ 2 + Z.2 ^ 2 = 4}
          set v : ℝ × ℝ := (p.2 + 1, -p.1)
          set ψ := polarAngle v
          have hv_sq : v.1 ^ 2 + v.2 ^ 2 = R_bulb ψ ^ 2 := by
            have h0 : p.1 ^ 2 + (p.2 + 1) ^ 2 - R_bulb ψ ^ 2 = 0 := hf0
            dsimp [v]; linarith
          have hv_rad : polarRadius v = R_bulb ψ := by
            unfold polarRadius; rw [hv_sq, Real.sqrt_sq (le_of_lt (hR_bulb_pos ψ))]
          have hv_rec := polar_reconstruct v
          rw [hv_rad] at hv_rec
          set φ := ψ_inv ψ
          refine ⟨(2 * Real.cos φ, 2 * Real.sin φ), ?_, ?_⟩
          · show (2 * Real.cos φ) ^ 2 + (2 * Real.sin φ) ^ 2 = 4
            calc (2 * Real.cos φ) ^ 2 + (2 * Real.sin φ) ^ 2
                = 4 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
              _ = 4 := by rw [Real.cos_sq_add_sin_sq]; norm_num
          · have hc_eq := hR_bulb_curve ψ
            dsimp only at hc_eq
            change c φ = p
            rw [hc_eq]
            have h1 := congrArg Prod.fst hv_rec; have h2 := congrArg Prod.snd hv_rec
            dsimp [v, ψ] at h1 h2 ⊢
            ext <;> dsimp <;> linarith
      have hR_polar_contAt : ∀ v : ℝ × ℝ, v ≠ (0, 0) →
          ContinuousAt (fun w : ℝ × ℝ => R_bulb (polarAngle w)) v := by
        intro v hv_ne
        have mk_cont : ∀ (θ_fn : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)),
            IsOpen U → v ∈ U → ContinuousAt θ_fn v →
            (∀ w ∈ U, ∃ k : ℤ, polarAngle w = θ_fn w + k * (2 * Real.pi)) →
            ContinuousAt (fun w : ℝ × ℝ => R_bulb (polarAngle w)) v := by
          intro θ_fn U hU hvU hθ_c hbr
          have hc_comp : ContinuousAt (fun w : ℝ × ℝ => R_bulb (θ_fn w)) v :=
            hR_bulb_sm.continuous.continuousAt.comp hθ_c
          apply hc_comp.congr_of_eventuallyEq
          filter_upwards [hU.mem_nhds hvU] with w hw
          obtain ⟨k, hk⟩ := hbr w hw
          show R_bulb (polarAngle w) = R_bulb (θ_fn w)
          rw [hk, hR_per_int]
        by_cases h1 : 0 < v.1
        · exact mk_cont (fun w => Real.arctan (w.2 / w.1)) {w | 0 < w.1}
            (isOpen_lt continuous_const continuous_fst) h1
            (Real.continuous_arctan.continuousAt.comp (continuousAt_snd.div continuousAt_fst (ne_of_gt h1)))
            (fun w hw => ⟨0, by have hw' : 0 < w.1 := hw; unfold polarAngle; rw [if_pos hw']; simp⟩)
        · by_cases h2 : 0 < v.2
          · exact mk_cont (fun w => Real.pi / 2 - Real.arctan (w.1 / w.2)) {w | 0 < w.2}
              (isOpen_lt continuous_const continuous_snd) h2
              (continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
                (continuousAt_fst.div continuousAt_snd (ne_of_gt h2))))
              (fun w hw => ⟨0, by
                have hw_pos : 0 < w.2 := hw
                unfold polarAngle
                split_ifs with hx
                · have hinv := Real.arctan_inv_of_pos (div_pos hx hw_pos)
                  rw [inv_div] at hinv; linarith
                · simp⟩)
          · by_cases h3 : v.1 < 0
            · exact mk_cont (fun w => Real.pi + Real.arctan (w.2 / w.1)) {w | w.1 < 0}
                (isOpen_lt continuous_fst continuous_const) h3
                (continuousAt_const.add (Real.continuous_arctan.continuousAt.comp
                  (continuousAt_snd.div continuousAt_fst (ne_of_lt h3))))
                (fun w hw => ⟨0, by
                  have hw_neg : w.1 < 0 := hw
                  unfold polarAngle
                  rw [if_neg (by linarith)]
                  split_ifs with hy
                  · have hinv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hw_neg hy)
                    rw [inv_div] at hinv; linarith
                  · simp [hw_neg]⟩)
            · have h4 : v.2 < 0 := by
                have hx0 : v.1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
                rcases lt_or_eq_of_le (not_lt.mp h2) with hlt | hy0
                · exact hlt
                · exact False.elim (hv_ne (Prod.ext hx0 hy0))
              exact mk_cont (fun w => -(Real.pi / 2) - Real.arctan (w.1 / w.2)) {w | w.2 < 0}
                (isOpen_lt continuous_snd continuous_const) h4
                (continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
                  (continuousAt_fst.div continuousAt_snd (ne_of_lt h4))))
                (fun w hw => by
                  have hw_neg : w.2 < 0 := hw
                  unfold polarAngle
                  split_ifs with hx hy hxneg
                  · refine ⟨0, ?_⟩
                    have hinv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hx hw_neg)
                    rw [inv_div] at hinv; linarith
                  · exact False.elim (not_lt_of_gt hw_neg hy)
                  · refine ⟨1, ?_⟩
                    have hinv := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hxneg hw_neg)
                    rw [inv_div] at hinv; push_cast; linarith
                  · exact ⟨0, by simp⟩)
      obtain ⟨ψ_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi))
        hR_bulb_sm.continuous.continuousOn
      set m_bulb := R_bulb ψ_min
      have hm_pos : 0 < m_bulb := hR_bulb_pos ψ_min
      have hm_le : ∀ ψ : ℝ, m_bulb ≤ R_bulb ψ := by
        intro ψ
        have hpi2 : 0 < 2 * Real.pi := by positivity
        let k : ℤ := Int.floor (ψ / (2 * Real.pi))
        let ψ_red := ψ - k * (2 * Real.pi)
        have hmem : ψ_red ∈ Set.Icc 0 (2 * Real.pi) := by
          dsimp [ψ_red]
          have h1 := (le_div_iff₀ hpi2).mp (Int.floor_le (ψ / (2 * Real.pi)))
          have h2 := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (ψ / (2 * Real.pi)))
          push_cast at h2
          exact ⟨by linarith, by linarith⟩
        have heq : R_bulb ψ = R_bulb ψ_red := by
          have h := hR_per_int ψ_red k
          have hsum : ψ_red + k * (2 * Real.pi) = ψ := by dsimp [ψ_red]; ring
          rw [hsum] at h; exact h
        rw [heq]; exact hmin hmem
      set B_open : Set (ℝ × ℝ) := {p | f_star p < 0}
      set B_ext : Set (ℝ × ℝ) := {p | 0 < f_star p}
      have hf_contAt : ∀ p : ℝ × ℝ, p ≠ (0, -1) → ContinuousAt f_star p := by
        intro p hp_ne
        have hv_ne : (p.2 + 1, -p.1) ≠ (0, 0) := by
          intro hv0
          have h1 := congrArg Prod.fst hv0; have h2 := congrArg Prod.snd hv0
          dsimp at h1 h2; exact hp_ne (Prod.ext (by linarith) (by linarith))
        have hcR : ContinuousAt (fun q : ℝ × ℝ => R_bulb (polarAngle (q.2 + 1, -q.1))) p := by
          have hrot_cont : Continuous (fun q : ℝ × ℝ => (q.2 + 1, -q.1)) :=
            (continuous_snd.add continuous_const).prodMk continuous_fst.neg
          exact ContinuousAt.comp (g := fun w : ℝ × ℝ => R_bulb (polarAngle w))
            (hR_polar_contAt _ hv_ne) hrot_cont.continuousAt
        exact ((continuousAt_fst.pow 2).add ((continuousAt_snd.add continuousAt_const).pow 2)).sub (hcR.pow 2)
      have hB_open_isOpen : IsOpen B_open := by
        rw [isOpen_iff_mem_nhds]
        intro p hp
        by_cases hp0 : p = (0, -1)
        · subst hp0
          let O₀ : Set (ℝ × ℝ) := {q | q.1 ^ 2 + (q.2 + 1) ^ 2 < m_bulb ^ 2}
          have hO₀_open : IsOpen O₀ :=
            isOpen_lt ((continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)) continuous_const
          have hmem0 : ((0 : ℝ), (-1 : ℝ)) ∈ O₀ := by
            show (0 : ℝ) ^ 2 + (-1 + 1) ^ 2 < m_bulb ^ 2
            have : (0 : ℝ) < m_bulb ^ 2 := by positivity
            linarith
          filter_upwards [hO₀_open.mem_nhds hmem0] with q hq
          have hq' : q.1 ^ 2 + (q.2 + 1) ^ 2 < m_bulb ^ 2 := hq
          have hm_sq : m_bulb ^ 2 ≤ R_bulb (polarAngle (q.2 + 1, -q.1)) ^ 2 := by
            have hle := hm_le (polarAngle (q.2 + 1, -q.1)); nlinarith [hm_pos]
          show q.1 ^ 2 + (q.2 + 1) ^ 2 - R_bulb (polarAngle (q.2 + 1, -q.1)) ^ 2 < 0
          linarith
        · exact (hf_contAt p hp0).preimage_mem_nhds (isOpen_Iio.mem_nhds hp)
      have hB_ext_isOpen : IsOpen B_ext := by
        rw [isOpen_iff_mem_nhds]
        intro p hp
        have hp_ne : p ≠ (0, -1) := by
          rintro rfl
          have hp' : (0 : ℝ) < 0 ^ 2 + (-1 + 1) ^ 2 - R_bulb (polarAngle (-1 + 1, -0)) ^ 2 := hp
          have hpos := hR_bulb_pos (polarAngle (-1 + 1, -0)); nlinarith
        exact (hf_contAt p hp_ne).preimage_mem_nhds (isOpen_Ioi.mem_nhds hp)
      have hDisj_B : Disjoint B_open B_ext := by
        rw [Set.disjoint_left]; intro p hp1 hp2
        have h1 : f_star p < 0 := hp1; have h2 : 0 < f_star p := hp2; linarith
      let P_pol : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
      have hP_cont : Continuous P_pol :=
        (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
          (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
      have hUin_eq : openDisk2 2 = P_pol '' (Set.Ico (0 : ℝ) 2 ×ˢ Set.univ) := by
        ext Z
        constructor
        · intro hZ
          have hZ_sq : Z.1 ^ 2 + Z.2 ^ 2 < 2 ^ 2 := hZ
          have hr_lt : polarRadius Z < 2 := by
            unfold polarRadius
            calc Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2)
                < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by positivity) hZ_sq
              _ = 2 := Real.sqrt_sq (by norm_num)
          exact ⟨(polarRadius Z, polarAngle Z), ⟨⟨Real.sqrt_nonneg _, hr_lt⟩, trivial⟩, polar_reconstruct Z⟩
        · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hr2⟩, _⟩, rfl⟩
          show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 2 ^ 2
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                = r ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [hsq]; nlinarith
      have hUout_eq : {Z : ℝ × ℝ | 4 < Z.1 ^ 2 + Z.2 ^ 2} = P_pol '' (Set.Ioi (2 : ℝ) ×ˢ Set.univ) := by
        ext Z
        constructor
        · intro hZ
          have hZ_sq : 2 ^ 2 < Z.1 ^ 2 + Z.2 ^ 2 := by linarith [show 4 < Z.1 ^ 2 + Z.2 ^ 2 from hZ]
          have hr_gt : 2 < polarRadius Z := by
            unfold polarRadius
            calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ < Real.sqrt (Z.1 ^ 2 + Z.2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hZ_sq
          exact ⟨(polarRadius Z, polarAngle Z), ⟨hr_gt, trivial⟩, polar_reconstruct Z⟩
        · rintro ⟨⟨r, θ⟩, ⟨hr2, _⟩, rfl⟩
          have hr2' : 2 < r := hr2
          show 4 < (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                = r ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [hsq]; nlinarith
      have hUin_prec : IsPreconnected (H_bot '' openDisk2 2) := by
        have hp1 : IsPreconnected (openDisk2 2) := by
          rw [hUin_eq]; exact (isPreconnected_Ico.prod isPreconnected_univ).image P_pol hP_cont.continuousOn
        exact hp1.image H_bot hH_sm.continuous.continuousOn
      have hUout_prec : IsPreconnected (H_bot '' {Z : ℝ × ℝ | 4 < Z.1 ^ 2 + Z.2 ^ 2}) := by
        have hp1 : IsPreconnected {Z : ℝ × ℝ | 4 < Z.1 ^ 2 + Z.2 ^ 2} := by
          rw [hUout_eq]; exact (isPreconnected_Ioi.prod isPreconnected_univ).image P_pol hP_cont.continuousOn
        exact hp1.image H_bot hH_sm.continuous.continuousOn
      have hH_inj : Function.Injective H_bot := fun z₁ z₂ h => by
        calc z₁ = H_bot_inv (H_bot z₁) := (hH_left z₁).symm
          _ = H_bot_inv (H_bot z₂) := by rw [h]
          _ = z₂ := hH_left z₂
      have hUin_sub_union : H_bot '' openDisk2 2 ⊆ B_open ∪ B_ext := by
        rintro _ ⟨Z, hZ, rfl⟩
        rcases lt_trichotomy (f_star (H_bot Z)) 0 with hlt | heq | hgt
        · exact Or.inl hlt
        · have hmem : H_bot Z ∈ {p : ℝ × ℝ | f_star p = 0} := heq
          rw [← hS2_img] at hmem
          rcases hmem with ⟨Z', hZ'4, hEq⟩
          have hZZ' : Z = Z' := hH_inj hEq.symm
          subst hZZ'
          have hZ_lt : Z.1 ^ 2 + Z.2 ^ 2 < 2 ^ 2 := hZ
          have hZ_eq4 : Z.1 ^ 2 + Z.2 ^ 2 = 4 := hZ'4
          linarith
        · exact Or.inr hgt
      have hUout_sub_union : H_bot '' {Z : ℝ × ℝ | 4 < Z.1 ^ 2 + Z.2 ^ 2} ⊆ B_open ∪ B_ext := by
        rintro _ ⟨Z, hZ, rfl⟩
        rcases lt_trichotomy (f_star (H_bot Z)) 0 with hlt | heq | hgt
        · exact Or.inl hlt
        · have hmem : H_bot Z ∈ {p : ℝ × ℝ | f_star p = 0} := heq
          rw [← hS2_img] at hmem
          rcases hmem with ⟨Z', hZ'4, hEq⟩
          have hZZ' : Z = Z' := hH_inj hEq.symm
          subst hZZ'
          have hZ_gt : 4 < Z.1 ^ 2 + Z.2 ^ 2 := hZ
          have hZ_eq4 : Z.1 ^ 2 + Z.2 ^ 2 = 4 := hZ'4
          linarith
        · exact Or.inr hgt
      have hUin_in_Bopen : H_bot '' openDisk2 2 ⊆ B_open := by
        apply hUin_prec.subset_left_of_subset_union hB_open_isOpen hB_ext_isOpen
          hDisj_B hUin_sub_union
        refine ⟨(0, -1), ⟨(0, 0), show (0 : ℝ) ^ 2 + 0 ^ 2 < 2 ^ 2 by norm_num, hH00⟩, ?_⟩
        show (0 : ℝ) ^ 2 + (-1 + 1) ^ 2 - R_bulb (polarAngle (-1 + 1, -0)) ^ 2 < 0
        have hpos := hR_bulb_pos (polarAngle (-1 + 1, -0))
        nlinarith
      have hUout_in_Bext : H_bot '' {Z : ℝ × ℝ | 4 < Z.1 ^ 2 + Z.2 ^ 2} ⊆ B_ext := by
        apply hUout_prec.subset_right_of_subset_union hB_open_isOpen hB_ext_isOpen
          hDisj_B hUout_sub_union
        refine ⟨(0, -27 / 2), ⟨(-100, 0), show (4 : ℝ) < (-100) ^ 2 + 0 ^ 2 by norm_num, hHm100⟩, ?_⟩
        show (0 : ℝ) < 0 ^ 2 + (-27 / 2 + 1) ^ 2 - R_bulb (polarAngle (-27 / 2 + 1, -0)) ^ 2
        have hang_pi : polarAngle (-27 / 2 + 1, -0) = Real.pi := by
          unfold polarAngle
          rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
          norm_num
        rw [hang_pi]
        have hell_pi := (hR_bulb_ell Real.pi).2
        rw [Real.cos_pi, Real.sin_pi] at hell_pi
        have hRpi_pos := hR_bulb_pos Real.pi
        have hRpi_lt : R_bulb Real.pi < 9 / 4 := by nlinarith
        nlinarith
      ext p
      constructor
      · rintro ⟨Z, hZ, rfl⟩
        have hZ_le : Z.1 ^ 2 + Z.2 ^ 2 ≤ 4 := by
          have h : Z.1 ^ 2 + Z.2 ^ 2 ≤ 2 ^ 2 := hZ; linarith
        have hf_le : f_star (H_bot Z) ≤ 0 := by
          rcases lt_or_eq_of_le hZ_le with hlt | heq
          · have hmem : H_bot Z ∈ B_open :=
              hUin_in_Bopen ⟨Z, show Z.1 ^ 2 + Z.2 ^ 2 < 2 ^ 2 by linarith, rfl⟩
            exact le_of_lt hmem
          · have hmem : H_bot Z ∈ {q : ℝ × ℝ | f_star q = 0} := by
              rw [← hS2_img]; exact ⟨Z, heq, rfl⟩
            exact le_of_eq hmem
        exact ⟨hf_le_imp_y (H_bot Z) hf_le, by dsimp [f_star] at hf_le; linarith⟩
      · rintro ⟨_, hp_le⟩
        let Z := H_bot_inv p
        refine ⟨Z, ?_, hH_right p⟩
        by_contra hnot
        have hgt : 4 < Z.1 ^ 2 + Z.2 ^ 2 := by
          have h : ¬ (Z.1 ^ 2 + Z.2 ^ 2 ≤ 2 ^ 2) := hnot; linarith
        have hmem : H_bot Z ∈ B_ext := hUout_in_Bext ⟨Z, hgt, rfl⟩
        rw [hH_right p] at hmem
        have hpos : 0 < f_star p := hmem
        dsimp [f_star] at hpos; linarith

    exact ⟨hR_bulb_sm, hR_bulb_per, hR_bulb_pos, hR_bulb_wedge, hR_bulb_ell, hDisk_eq⟩

  
  
  
  have step_s5 :
      ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ∃ (Θ Θ_inv : ℝ × ℝ → ℝ × ℝ), IsRBGFlatBulbShearSpec δ Θ Θ_inv := by
    rcases hTrap_toolkit with ⟨hTrap_sm, hTrap_mono, hTrap_bounds, hTrap_zero, hTrap_one, _⟩
    intro δ ⟨hδ_lo, hδ_hi⟩
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three

    set c₀ : ℝ := 1 - Real.cos ((9 / 8) * δ)
    set c₁ : ℝ := 1 - Real.cos ((19 / 16) * δ)
    have hc₀_pos : 0 < c₀ := by
      have hlt : Real.cos ((9 / 8) * δ) < Real.cos 0 :=
        Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt hpi_pos))
          ⟨by linarith, by linarith⟩ (by linarith)
      rw [Real.cos_zero] at hlt; dsimp [c₀]; linarith
    have hc₀_lt_c₁ : c₀ < c₁ := by
      have hlt : Real.cos ((19 / 16) * δ) < Real.cos ((9 / 8) * δ) :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      dsimp [c₀, c₁]; linarith
    have hcdiff_pos : 0 < c₁ - c₀ := sub_pos.mpr hc₀_lt_c₁

    let b_per : ℝ → ℝ := fun α => rbgTrap ((1 - Real.cos α - c₀) / (c₁ - c₀))
    have hb_sm : ContDiff ℝ (⊤ : ℕ∞) b_per :=
      hTrap_sm.comp (((contDiff_const.sub Real.contDiff_cos).sub contDiff_const).div_const (c₁ - c₀))
    have hb_per : ∀ α : ℝ, b_per (α + 2 * Real.pi) = b_per α := by
      intro α; dsimp [b_per]; rw [Real.cos_add_two_pi]
    have hb_even : ∀ α : ℝ, b_per (-α) = b_per α := by
      intro α; dsimp [b_per]; rw [Real.cos_neg]
    have hb_bounds : ∀ α : ℝ, 0 ≤ b_per α ∧ b_per α ≤ 1 := fun α => hTrap_bounds _

    have hb_zero_col : ∀ α : ℝ, |α| ≤ (9 / 8) * δ → b_per α = 0 := by
      intro α hα
      have hcos_ge : Real.cos ((9 / 8) * δ) ≤ Real.cos α := by
        rw [← Real.cos_abs α]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg α, by linarith⟩
          ⟨by linarith, by linarith⟩ hα
      have harg_le : (1 - Real.cos α - c₀) / (c₁ - c₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by dsimp [c₀]; linarith) (le_of_lt hcdiff_pos)
      exact hTrap_zero _ harg_le

    have hb_one_wide : ∀ α : ℝ, (19 / 16) * δ ≤ |α| → |α| ≤ Real.pi → b_per α = 1 := by
      intro α hlo hhi
      have hcos_le : Real.cos α ≤ Real.cos ((19 / 16) * δ) := by
        rw [← Real.cos_abs α]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, hhi⟩ hlo
      have harg_ge : 1 ≤ (1 - Real.cos α - c₀) / (c₁ - c₀) := by
        rw [le_div_iff₀ hcdiff_pos]; dsimp [c₁, c₀]; linarith
      exact hTrap_one _ harg_ge

    let f_J : ℝ → ℝ := fun t => (8 / (45 * δ)) * (1 - b_per t)
    have hf_J_cont : Continuous f_J :=
      continuous_const.mul (continuous_const.sub hb_sm.continuous)
    set J_δ : ℝ := ∫ t in (-Real.pi)..Real.pi, f_J t
    set I_b : ℝ := ∫ t in (-Real.pi)..Real.pi, b_per t

    have hJ_le : J_δ ≤ 19 / 45 := by
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_J_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-(19 / 16) * δ))
        (hf_J_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(19 / 16) * δ) ((19 / 16) * δ))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_J_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) ((19 / 16) * δ))
        (hf_J_cont.intervalIntegrable (μ := MeasureTheory.volume) ((19 / 16) * δ) Real.pi)
      have hleft : ∫ t in (-Real.pi)..(-(19 / 16) * δ), f_J t = 0 := by
        have hc : ∫ t in (-Real.pi)..(-(19 / 16) * δ), f_J t = ∫ _ in (-Real.pi)..(-(19 / 16) * δ), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          dsimp [f_J]
          rw [hb_one_wide t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
              (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])]
          ring
        rw [hc]; simp
      have hright : ∫ t in ((19 / 16) * δ)..Real.pi, f_J t = 0 := by
        have hc : ∫ t in ((19 / 16) * δ)..Real.pi, f_J t = ∫ _ in ((19 / 16) * δ)..Real.pi, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          dsimp [f_J]
          rw [hb_one_wide t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
              (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])]
          ring
        rw [hc]; simp
      have hmid : ∫ t in (-(19 / 16) * δ)..((19 / 16) * δ), f_J t ≤ 19 / 45 := by
        have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
          (a := -(19 / 16) * δ) (b := (19 / 16) * δ) (by linarith)
          (hf_J_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          ((continuous_const : Continuous fun _ : ℝ => (8 / (45 * δ) : ℝ)).intervalIntegrable
            (μ := MeasureTheory.volume) _ _)
          (fun t _ => by
            dsimp [f_J]
            have h1 : 1 - b_per t ≤ 1 := by linarith [(hb_bounds t).1]
            have hpos : 0 < 8 / (45 * δ) := by positivity
            nlinarith)
        have hconst : ∫ _ in (-(19 / 16) * δ)..((19 / 16) * δ), (8 / (45 * δ) : ℝ) = 19 / 45 := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          field_simp [ne_of_gt hδ_lo]; ring
        linarith
      dsimp [J_δ]; linarith

    have hIb_pos : 0 < I_b := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hb_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) ((19 / 16) * δ))
        (hb_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) ((19 / 16) * δ) Real.pi)
      have h1 : 0 ≤ ∫ t in (-Real.pi)..((19 / 16) * δ), b_per t :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => (hb_bounds t).1)
      have h2 : ∫ t in ((19 / 16) * δ)..Real.pi, b_per t = Real.pi - (19 / 16) * δ := by
        have hc : ∫ t in ((19 / 16) * δ)..Real.pi, b_per t = ∫ _ in ((19 / 16) * δ)..Real.pi, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact hb_one_wide t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
            (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
        rw [hc]; simp
      dsimp [I_b]; linarith

    set C_δ : ℝ := (2 * Real.pi - J_δ) / I_b
    have hC_pos : 0 < C_δ := div_pos (by linarith) hIb_pos

    let ω_δ : ℝ → ℝ := fun α => (8 / (45 * δ)) * (1 - b_per α) + C_δ * b_per α
    have hω_sm : ContDiff ℝ (⊤ : ℕ∞) ω_δ :=
      (contDiff_const.mul (contDiff_const.sub hb_sm)).add (contDiff_const.mul hb_sm)
    have hω_pos : ∀ α : ℝ, 0 < ω_δ α := by
      intro α
      have hb := hb_bounds α
      have hpos1 : 0 < 8 / (45 * δ) := by positivity
      let m := min (8 / (45 * δ)) C_δ
      have hm_pos : 0 < m := lt_min hpos1 hC_pos
      have hm1 : m * (1 - b_per α) ≤ (8 / (45 * δ)) * (1 - b_per α) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      have hm2 : m * b_per α ≤ C_δ * b_per α :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hb.1
      dsimp [ω_δ]; linarith

    have hω_even : ∀ α : ℝ, ω_δ (-α) = ω_δ α := by intro α; dsimp [ω_δ]; rw [hb_even]
    have hω_per : ∀ α : ℝ, ω_δ (α + 2 * Real.pi) = ω_δ α := by intro α; dsimp [ω_δ]; rw [hb_per]

    obtain ⟨hg_deriv, hg_sm⟩ := antideriv_smooth ω_δ hω_sm 0
    set g_ang : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, ω_δ t

    have hg_mono : StrictMono g_ang :=
      strictMono_of_deriv_pos (fun α => by rw [(hg_deriv α).deriv]; exact hω_pos α)

    have hg_odd : ∀ α : ℝ, g_ang (-α) = -g_ang α := by
      let E : ℝ → ℝ := fun α => g_ang α + g_ang (-α)
      have hEd : ∀ α : ℝ, HasDerivAt E 0 α := by
        intro α
        have hneg : HasDerivAt (fun y : ℝ => -y) (-1) α := (hasDerivAt_id α).neg
        have hcomp : HasDerivAt (fun y : ℝ => g_ang (-y)) (ω_δ (-α) * (-1)) α :=
          (hg_deriv (-α)).comp α hneg
        exact ((hg_deriv α).add hcomp).congr_deriv (by rw [hω_even α]; ring)
      intro α
      have hc := is_const_of_deriv_eq_zero (fun x => (hEd x).differentiableAt)
        (fun x => (hEd x).deriv) α 0
      dsimp [E] at hc
      have hg0 : g_ang 0 = 0 := intervalIntegral.integral_same
      rw [neg_zero, hg0] at hc; linarith

    have hg_per : ∀ α : ℝ, g_ang (α + 2 * Real.pi) = g_ang α + 2 * Real.pi := by
      let D : ℝ → ℝ := fun α => g_ang (α + 2 * Real.pi) - g_ang α
      have hDd : ∀ α : ℝ, HasDerivAt D 0 α := by
        intro α
        have hsh : HasDerivAt (fun y : ℝ => y + 2 * Real.pi) 1 α :=
          ((hasDerivAt_id α).add (hasDerivAt_const α (2 * Real.pi))).congr_deriv (by ring)
        have hcomp : HasDerivAt (g_ang ∘ fun y : ℝ => y + 2 * Real.pi) ((1 : ℝ) • ω_δ (α + 2 * Real.pi)) α :=
          (hg_deriv (α + 2 * Real.pi)).scomp α hsh
        exact (hcomp.sub (hg_deriv α)).congr_deriv (by rw [smul_eq_mul, hω_per α]; ring)
      have hD_at_neg_pi : D (-Real.pi) = 2 * Real.pi := by
        dsimp [D]
        have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
        rw [h1]
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) 0)
          (hω_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
        have hsym : ∫ t in (-Real.pi)..0, ω_δ t = -g_ang (-Real.pi) := by
          dsimp [g_ang]; rw [intervalIntegral.integral_symm 0 (-Real.pi)]
        have hint_tot : ∫ t in (-Real.pi)..Real.pi, ω_δ t = 2 * Real.pi := by
          have hadd := intervalIntegral.integral_add
            (a := -Real.pi) (b := Real.pi)
            (hf_J_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
            (((continuous_const : Continuous fun _ : ℝ => C_δ).mul hb_sm.continuous).intervalIntegrable
              (μ := MeasureTheory.volume) _ _)
          have hcmul := intervalIntegral.integral_const_mul C_δ
            (f := b_per) (a := -Real.pi) (b := Real.pi) (μ := MeasureTheory.volume)
          have hsum_eq : ∫ t in (-Real.pi)..Real.pi, ω_δ t = J_δ + C_δ * I_b := by
            dsimp [ω_δ, J_δ, I_b, f_J] at hadd hcmul ⊢; linarith
          rw [hsum_eq]; dsimp [C_δ]; field_simp [ne_of_gt hIb_pos]; ring
        dsimp [g_ang] at hsym ⊢; linarith
      intro α
      have hc := is_const_of_deriv_eq_zero (fun x => (hDd x).differentiableAt)
        (fun x => (hDd x).deriv) α (-Real.pi)
      dsimp [D] at hc hD_at_neg_pi; linarith

    have hg_col : ∀ α ∈ Set.Icc (-(9 / 8) * δ) ((9 / 8) * δ), g_ang α = (8 / (45 * δ)) * α := by
      intro α ⟨h1, h2⟩
      dsimp [g_ang]
      have hc : ∫ t in (0 : ℝ)..α, ω_δ t = ∫ _ in (0 : ℝ)..α, (8 / (45 * δ) : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htabs : |t| ≤ (9 / 8) * δ := by
          rcases le_total 0 α with h0 | h0
          · rw [Set.uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]; linarith [ht.2]
          · rw [Set.uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]; linarith [ht.1]
        dsimp [ω_δ]; rw [hb_zero_col t htabs]; ring
      rw [hc]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

    have hg_per_int : ∀ (α : ℝ) (k : ℤ), g_ang (α + k * (2 * Real.pi)) = g_ang α + k * (2 * Real.pi) := by
      have hnat : ∀ (α : ℝ) (n : ℕ), g_ang (α + n * (2 * Real.pi)) = g_ang α + n * (2 * Real.pi) := by
        intro α n
        induction n with
        | zero => simp
        | succ m ih =>
            have h1 : α + ↑(m + 1) * (2 * Real.pi) = (α + ↑m * (2 * Real.pi)) + 2 * Real.pi := by
              push_cast; ring
            rw [h1, hg_per, ih]; push_cast; ring
      intro α k
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · simpa using hnat α n
      · have h1 := hnat (α - n * (2 * Real.pi)) n
        have h2 : α - ↑n * (2 * Real.pi) + ↑n * (2 * Real.pi) = α := by ring
        rw [h2] at h1
        have h3 : α + ↑(-↑n : ℤ) * (2 * Real.pi) = α - ↑n * (2 * Real.pi) := by push_cast; ring
        rw [h3]; push_cast; linarith

    let β_r : ℝ → ℝ := fun s => rbgTrap ((25 / 56) * (s - 1))
    have hβ_sm : ContDiff ℝ (⊤ : ℕ∞) β_r :=
      hTrap_sm.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hβ_bounds : ∀ s : ℝ, 0 ≤ β_r s ∧ β_r s ≤ 1 := fun s => hTrap_bounds _
    have hβ_zero : ∀ s : ℝ, s ≤ 1 → β_r s = 0 := fun s hs => hTrap_zero _ (by linarith)
    have hβ_one : ∀ s : ℝ, 81 / 25 ≤ s → β_r s = 1 := fun s hs => hTrap_one _ (by linarith)

    let Φ_δ : ℝ × ℝ → ℝ := fun q => (1 - β_r q.1) * q.2 + β_r q.1 * g_ang q.2
    have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_δ :=
      ((contDiff_const.sub (hβ_sm.comp contDiff_fst)).mul contDiff_snd).add
        ((hβ_sm.comp contDiff_fst).mul (hg_sm.comp contDiff_snd))

    have hΦ_per_int : ∀ (s α : ℝ) (k : ℤ),
        Φ_δ (s, α + k * (2 * Real.pi)) = Φ_δ (s, α) + k * (2 * Real.pi) := by
      intro s α k; dsimp [Φ_δ]; rw [hg_per_int α k]; ring

    have hΦ_deriv_α : ∀ (s α : ℝ),
        HasDerivAt (fun t => Φ_δ (s, t)) ((1 - β_r s) + β_r s * ω_δ α) α := by
      intro s α; dsimp [Φ_δ]
      have h1 : HasDerivAt (fun t : ℝ => (1 - β_r s) * t) (1 - β_r s) α :=
        ((hasDerivAt_id α).const_mul (1 - β_r s)).congr_deriv (by ring)
      exact h1.add ((hg_deriv α).const_mul (β_r s))

    have hΦ_deriv_pos : ∀ (s α : ℝ), 0 < (1 - β_r s) + β_r s * ω_δ α := by
      intro s α
      have hb := hβ_bounds s
      have hw := hω_pos α
      let m := min (1 : ℝ) (ω_δ α)
      have hm : 0 < m := lt_min zero_lt_one hw
      have h1 : m * (1 - β_r s) ≤ 1 * (1 - β_r s) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      have h2 : m * β_r s ≤ ω_δ α * β_r s :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hb.1
      linarith

    let Θ : ℝ × ℝ → ℝ × ℝ := fun z =>
      let s := z.1 ^ 2 + z.2 ^ 2
      let ψ := Φ_δ (s, polarAngle z)
      (polarRadius z * Real.cos ψ, polarRadius z * Real.sin ψ)

    have hΘ_polar : ∀ r : ℝ, 0 ≤ r → ∀ α : ℝ,
        Θ (r * Real.cos α, r * Real.sin α) =
          (r * Real.cos (Φ_δ (r ^ 2, α)), r * Real.sin (Φ_δ (r ^ 2, α))) := by
      intro r hr α
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · dsimp [Θ]
        have hrad0 : polarRadius (0 * Real.cos α, 0 * Real.sin α) = 0 := by unfold polarRadius; simp
        rw [hrad0]; simp
      · set z := (r * Real.cos α, r * Real.sin α)
        have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
          dsimp [z]; calc (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2
              = r ^ 2 * ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
        have hrad : polarRadius z = r := by
          unfold polarRadius; rw [hz_sq, Real.sqrt_sq (le_of_lt hr_pos)]
        have hrec := polar_reconstruct z
        rw [hrad] at hrec
        have hcos_eq : Real.cos (polarAngle z) = Real.cos α := by
          have h1 := congrArg Prod.fst hrec; dsimp [z] at h1
          exact mul_left_cancel₀ (ne_of_gt hr_pos) h1
        have hsin_eq : Real.sin (polarAngle z) = Real.sin α := by
          have h1 := congrArg Prod.snd hrec; dsimp [z] at h1
          exact mul_left_cancel₀ (ne_of_gt hr_pos) h1
        obtain ⟨k, hk⟩ := angle_eq_mod_two_pi hcos_eq hsin_eq
        dsimp [Θ]
        rw [hz_sq, hrad, hk, hΦ_per_int (r ^ 2) α k]
        have hcos_per : Real.cos (Φ_δ (r ^ 2, α) + k * (2 * Real.pi)) = Real.cos (Φ_δ (r ^ 2, α)) := by
          simpa [mul_comm (k : ℝ)] using Real.cos_add_int_mul_two_pi (Φ_δ (r ^ 2, α)) k
        have hsin_per : Real.sin (Φ_δ (r ^ 2, α) + k * (2 * Real.pi)) = Real.sin (Φ_δ (r ^ 2, α)) := by
          simpa [mul_comm (k : ℝ)] using Real.sin_add_int_mul_two_pi (Φ_δ (r ^ 2, α)) k
        rw [hcos_per, hsin_per]

    have hΘ_id_disk1 : ∀ z ∈ openDisk2 1, Θ z = z := by
      intro z hz
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 < 1 := by simpa [openDisk2] using hz
      have hβ0 : β_r (z.1 ^ 2 + z.2 ^ 2) = 0 := hβ_zero _ (le_of_lt hz_sq)
      dsimp [Θ, Φ_δ]; rw [hβ0]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact polar_reconstruct z

    have hΘ_norm : ∀ z : ℝ × ℝ, (Θ z).1 ^ 2 + (Θ z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      intro z; dsimp [Θ]
      have hrad_sq : (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
      calc (polarRadius z * Real.cos _) ^ 2 + (polarRadius z * Real.sin _) ^ 2
          = (polarRadius z) ^ 2 * ((Real.cos _) ^ 2 + (Real.sin _) ^ 2) := by ring
        _ = z.1 ^ 2 + z.2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, hrad_sq]

    have hΘ_sm : ContDiff ℝ (⊤ : ℕ∞) Θ := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      have hnorm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) :=
        (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
      have hrad_sm_at : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) polarRadius z := by
        intro z hne; unfold polarRadius; exact hnorm_sm.contDiffAt.sqrt hne
      have mk_branch_sm : ∀ (θ_fn : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)),
          IsOpen U → z₀ ∈ U → ContDiffAt ℝ (⊤ : ℕ∞) θ_fn z₀ →
          z₀.1 ^ 2 + z₀.2 ^ 2 ≠ 0 →
          (∀ z ∈ U, ∃ k : ℤ, polarAngle z = θ_fn z + k * (2 * Real.pi)) →
          ContDiffAt ℝ (⊤ : ℕ∞) Θ z₀ := by
        intro θ_fn U hU hz₀U hθ_sm hne hbranch
        let F_br : ℝ × ℝ → ℝ × ℝ := fun z =>
          let ψ := Φ_δ (z.1 ^ 2 + z.2 ^ 2, θ_fn z)
          (polarRadius z * Real.cos ψ, polarRadius z * Real.sin ψ)
        have hψ_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => Φ_δ (z.1 ^ 2 + z.2 ^ 2, θ_fn z)) z₀ :=
          hΦ_sm.contDiffAt.comp z₀ (hnorm_sm.contDiffAt.prodMk hθ_sm)
        have hF_sm : ContDiffAt ℝ (⊤ : ℕ∞) F_br z₀ :=
          ((hrad_sm_at z₀ hne).mul (Real.contDiff_cos.contDiffAt.comp z₀ hψ_sm)).prodMk
            ((hrad_sm_at z₀ hne).mul (Real.contDiff_sin.contDiffAt.comp z₀ hψ_sm))
        apply hF_sm.congr_of_eventuallyEq
        filter_upwards [hU.mem_nhds hz₀U] with z hz
        obtain ⟨k, hk⟩ := hbranch z hz
        dsimp [Θ, F_br]; rw [hk, hΦ_per_int _ _ k]
        have hc : Real.cos (Φ_δ (z.1 ^ 2 + z.2 ^ 2, θ_fn z) + k * (2 * Real.pi)) =
            Real.cos (Φ_δ (z.1 ^ 2 + z.2 ^ 2, θ_fn z)) := by
          simpa [mul_comm (k : ℝ)] using Real.cos_add_int_mul_two_pi _ k
        have hs : Real.sin (Φ_δ (z.1 ^ 2 + z.2 ^ 2, θ_fn z) + k * (2 * Real.pi)) =
            Real.sin (Φ_δ (z.1 ^ 2 + z.2 ^ 2, θ_fn z)) := by
          simpa [mul_comm (k : ℝ)] using Real.sin_add_int_mul_two_pi _ k
        rw [hc, hs]
      by_cases h1 : 0 < z₀.1
      · exact mk_branch_sm (fun z => Real.arctan (z.2 / z.1)) {z | 0 < z.1}
          (isOpen_lt continuous_const continuous_fst) h1
          (Real.contDiff_arctan.contDiffAt.comp z₀
            (contDiff_snd.contDiffAt.div contDiff_fst.contDiffAt (ne_of_gt h1)))
          (by nlinarith [sq_nonneg z₀.2])
          (fun z hz => ⟨0, by have hz' : 0 < z.1 := hz; unfold polarAngle; rw [if_pos hz']; simp⟩)
      · by_cases h2 : 0 < z₀.2
        · exact mk_branch_sm (fun z => Real.pi / 2 - Real.arctan (z.1 / z.2)) {z | 0 < z.2}
            (isOpen_lt continuous_const continuous_snd) h2
            (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z₀
              (contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt (ne_of_gt h2))))
            (by nlinarith [sq_nonneg z₀.1])
            (fun z hz => ⟨0, by
              have hz_pos : 0 < z.2 := hz
              unfold polarAngle
              split_ifs with hx
              · have hinv := Real.arctan_inv_of_pos (div_pos hx hz_pos)
                rw [inv_div] at hinv; linarith
              · simp⟩)
        · by_cases h3 : z₀.1 < 0
          · exact mk_branch_sm (fun z => Real.pi + Real.arctan (z.2 / z.1)) {z | z.1 < 0}
              (isOpen_lt continuous_fst continuous_const) h3
              (contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp z₀
                (contDiff_snd.contDiffAt.div contDiff_fst.contDiffAt (ne_of_lt h3))))
              (by nlinarith [sq_nonneg z₀.2])
              (fun z hz => ⟨0, by
                have hz_neg : z.1 < 0 := hz
                unfold polarAngle
                rw [if_neg (by linarith)]
                split_ifs with hy
                · have hinv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hz_neg hy)
                  rw [inv_div] at hinv; linarith
                · simp [hz_neg]⟩)
          · by_cases h4 : z₀.2 < 0
            · exact mk_branch_sm (fun z => -(Real.pi / 2) - Real.arctan (z.1 / z.2)) {z | z.2 < 0}
                (isOpen_lt continuous_snd continuous_const) h4
                (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z₀
                  (contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt (ne_of_lt h4))))
                (by nlinarith [sq_nonneg z₀.1])
                (fun z hz => by
                  have hz_neg : z.2 < 0 := hz
                  unfold polarAngle
                  split_ifs with hx hy hxneg
                  · refine ⟨0, ?_⟩
                    have hinv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hx hz_neg)
                    rw [inv_div] at hinv; linarith
                  · exact False.elim (not_lt_of_gt hz_neg hy)
                  · refine ⟨1, ?_⟩
                    have hinv := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hxneg hz_neg)
                    rw [inv_div] at hinv; push_cast; linarith
                  · exact ⟨0, by simp⟩)
            · have hz₀_in : z₀ ∈ openDisk2 1 := by
                have hx0 : z₀.1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
                have hy0 : z₀.2 = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h4)
                show z₀.1 ^ 2 + z₀.2 ^ 2 < 1 ^ 2
                rw [hx0, hy0]; norm_num
              have hopen : IsOpen (openDisk2 1) :=
                isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
              apply contDiffAt_id.congr_of_eventuallyEq
              filter_upwards [hopen.mem_nhds hz₀_in] with z hz
              exact hΘ_id_disk1 z hz

    have hΘ_bij : Function.Bijective Θ := by
      refine ⟨?_, ?_⟩
      · intro z₁ z₂ hEq
        have hsq : z₁.1 ^ 2 + z₁.2 ^ 2 = z₂.1 ^ 2 + z₂.2 ^ 2 := by
          rw [← hΘ_norm z₁, ← hΘ_norm z₂, hEq]
        have hrad : polarRadius z₁ = polarRadius z₂ := by unfold polarRadius; rw [hsq]
        set r := polarRadius z₂
        have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
        rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
        · have hz1 : z₁ = (0, 0) := by rw [← polar_reconstruct z₁, hrad, ← hr0]; simp
          have hz2 : z₂ = (0, 0) := by
            have hr0' : polarRadius z₂ = 0 := hr0.symm
            rw [← polar_reconstruct z₂, hr0']; simp
          exact hz1.trans hz2.symm
        · set α₁ := polarAngle z₁
          set α₂ := polarAngle z₂
          have hz₁_eq : z₁ = (r * Real.cos α₁, r * Real.sin α₁) := by
            have h := (polar_reconstruct z₁).symm; rwa [hrad] at h
          have hz₂_eq : z₂ = (r * Real.cos α₂, r * Real.sin α₂) := (polar_reconstruct z₂).symm
          rw [hz₁_eq, hz₂_eq, hΘ_polar r (le_of_lt hr_pos) α₁,
              hΘ_polar r (le_of_lt hr_pos) α₂] at hEq
          have hc : Real.cos (Φ_δ (r ^ 2, α₁)) = Real.cos (Φ_δ (r ^ 2, α₂)) :=
            mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg Prod.fst hEq)
          have hs : Real.sin (Φ_δ (r ^ 2, α₁)) = Real.sin (Φ_δ (r ^ 2, α₂)) :=
            mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg Prod.snd hEq)
          obtain ⟨k, hk⟩ := angle_eq_mod_two_pi hc hs
          rw [← hΦ_per_int (r ^ 2) α₂ k] at hk
          have hΦ_mono : StrictMono (fun t => Φ_δ (r ^ 2, t)) :=
            strictMono_of_deriv_pos (fun t => by rw [(hΦ_deriv_α (r ^ 2) t).deriv]; exact hΦ_deriv_pos _ _)
          have hα_eq : α₁ = α₂ + k * (2 * Real.pi) := hΦ_mono.injective hk
          rw [hz₁_eq, hz₂_eq, hα_eq]
          have hc' : Real.cos (α₂ + k * (2 * Real.pi)) = Real.cos α₂ := by
            simpa [mul_comm (k : ℝ)] using Real.cos_add_int_mul_two_pi α₂ k
          have hs' : Real.sin (α₂ + k * (2 * Real.pi)) = Real.sin α₂ := by
            simpa [mul_comm (k : ℝ)] using Real.sin_add_int_mul_two_pi α₂ k
          rw [hc', hs']
      · intro w
        set r := polarRadius w
        have hr : 0 ≤ r := Real.sqrt_nonneg _
        set ψ := polarAngle w
        let k : ℤ := Int.floor ((ψ - Φ_δ (r ^ 2, 0)) / (2 * Real.pi))
        have hpi2 : 0 < 2 * Real.pi := by positivity
        have hlo : Φ_δ (r ^ 2, k * (2 * Real.pi)) ≤ ψ := by
          have h := hΦ_per_int (r ^ 2) 0 k
          rw [zero_add] at h; rw [h]
          have hfl := Int.floor_le ((ψ - Φ_δ (r ^ 2, 0)) / (2 * Real.pi))
          rw [le_div_iff₀ hpi2] at hfl; linarith
        have hhi : ψ ≤ Φ_δ (r ^ 2, (k + 1 : ℤ) * (2 * Real.pi)) := by
          have h := hΦ_per_int (r ^ 2) 0 (k + 1)
          rw [zero_add] at h; rw [h]
          have hfl := Int.lt_floor_add_one ((ψ - Φ_δ (r ^ 2, 0)) / (2 * Real.pi))
          rw [div_lt_iff₀ hpi2] at hfl; push_cast; linarith
        have hab : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; nlinarith
        have hcont : ContinuousOn (fun α : ℝ => Φ_δ (r ^ 2, α))
            (Set.Icc ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) :=
          (hΦ_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        obtain ⟨α, _, hα⟩ := intermediate_value_Icc hab hcont ⟨hlo, hhi⟩
        dsimp only at hα
        refine ⟨(r * Real.cos α, r * Real.sin α), ?_⟩
        rw [hΘ_polar r hr α, hα]; exact polar_reconstruct w

    have hΘ_det : ∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ Θ z) := by
      intro z
      by_cases hdisk : z ∈ openDisk2 1
      · have hopen : IsOpen (openDisk2 1) :=
          isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        have hev : Θ =ᶠ[nhds z] id := by
          filter_upwards [hopen.mem_nhds hdisk] with w hw; exact hΘ_id_disk1 w hw
        rw [hev.fderiv_eq, (hasFDerivAt_id z).fderiv]; unfold det2Linear; simp
      · have hz_ge1 : 1 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp (by simpa [openDisk2] using hdisk)
        set r₀ := polarRadius z
        have hr₀_pos : 0 < r₀ := by
          dsimp [r₀]; unfold polarRadius; exact Real.sqrt_pos.mpr (by linarith)
        set α₀ := polarAngle z
        have hz_eq : (r₀ * Real.cos α₀, r₀ * Real.sin α₀) = z := polar_reconstruct z
        let P : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
        let Q : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, Φ_δ (q.1 ^ 2, q.2))
        have hP_fd : ∀ q : ℝ × ℝ, det2Linear (fderiv ℝ P q) = q.1 := by
          intro q
          have hc : HasFDerivAt (fun x : ℝ × ℝ => Real.cos x.2)
              ((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
            (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd
          have hs : HasFDerivAt (fun x : ℝ × ℝ => Real.sin x.2)
              ((Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
            (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd
          have hP_at : HasFDerivAt P _ q := (hasFDerivAt_fst.mul hc).prodMk (hasFDerivAt_fst.mul hs)
          rw [hP_at.fderiv]; unfold det2Linear
          simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
          linear_combination q.1 * Real.cos_sq_add_sin_sq q.2
        have hQ_sm : ContDiff ℝ (⊤ : ℕ∞) Q :=
          contDiff_fst.prodMk (hΦ_sm.comp ((contDiff_fst.pow 2).prodMk contDiff_snd))
        have hQ_det : det2Linear (fderiv ℝ Q (r₀, α₀)) = (1 - β_r (r₀ ^ 2)) + β_r (r₀ ^ 2) * ω_δ α₀ := by
          let q₂ : ℝ × ℝ → ℝ := fun q => Φ_δ (q.1 ^ 2, q.2)
          have hq₂_sm : ContDiff ℝ (⊤ : ℕ∞) q₂ :=
            hΦ_sm.comp ((contDiff_fst.pow 2).prodMk contDiff_snd)
          have hQ_fd : HasFDerivAt Q
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ q₂ (r₀, α₀))) (r₀, α₀) :=
            hasFDerivAt_fst.prodMk (hq₂_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
          have hlin_α : HasDerivAt (fun α : ℝ => (r₀, α)) (0, 1) α₀ :=
            (hasDerivAt_const α₀ r₀).prodMk (hasDerivAt_id α₀)
          have hcomp_α : HasDerivAt (fun α : ℝ => q₂ (r₀, α))
              (fderiv ℝ q₂ (r₀, α₀) (0, 1)) α₀ :=
            (hq₂_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt α₀ hlin_α
          have heq_α : fderiv ℝ q₂ (r₀, α₀) (0, 1) = (1 - β_r (r₀ ^ 2)) + β_r (r₀ ^ 2) * ω_δ α₀ :=
            hcomp_α.unique (hΦ_deriv_α (r₀ ^ 2) α₀)
          rw [hQ_fd.fderiv]; unfold det2Linear
          simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst']
          rw [heq_α]; ring
        have hP_sm : ContDiff ℝ (⊤ : ℕ∞) P :=
          (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
            (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
        have hev_comp : (Θ ∘ P) =ᶠ[nhds (r₀, α₀)] (P ∘ Q) := by
          have hopen_pos : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
          filter_upwards [hopen_pos.mem_nhds hr₀_pos] with q hq
          exact hΘ_polar q.1 (le_of_lt hq) q.2
        have hfd_lhs : HasFDerivAt (Θ ∘ P)
            ((fderiv ℝ Θ z).comp (fderiv ℝ P (r₀, α₀))) (r₀, α₀) := by
          have hPz : P (r₀, α₀) = z := hz_eq
          have hΘ_at : HasFDerivAt Θ (fderiv ℝ Θ z) (P (r₀, α₀)) := by
            rw [hPz]; exact (hΘ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
          exact hΘ_at.comp (r₀, α₀) (hP_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hfd_rhs : HasFDerivAt (P ∘ Q)
            ((fderiv ℝ P (Q (r₀, α₀))).comp (fderiv ℝ Q (r₀, α₀))) (r₀, α₀) :=
          (hP_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp (r₀, α₀)
            (hQ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hL_eq : (fderiv ℝ Θ z).comp (fderiv ℝ P (r₀, α₀)) =
            (fderiv ℝ P (Q (r₀, α₀))).comp (fderiv ℝ Q (r₀, α₀)) := by
          rw [← hfd_lhs.fderiv, ← hfd_rhs.fderiv]; exact hev_comp.fderiv_eq
        have hdet_eq := congrArg det2Linear hL_eq
        rw [det2Linear_comp, det2Linear_comp, hP_fd (r₀, α₀), hP_fd (Q (r₀, α₀)), hQ_det] at hdet_eq
        dsimp [Q] at hdet_eq
        have hpos_rhs : 0 < (1 - β_r (r₀ ^ 2)) + β_r (r₀ ^ 2) * ω_δ α₀ := hΦ_deriv_pos (r₀ ^ 2) α₀
        nlinarith

    obtain ⟨Θ_inv, hΘ_pair⟩ := upgrade_diffeo Θ hΘ_sm hΘ_bij hΘ_det
    refine ⟨Θ, Θ_inv, hΘ_pair, hΘ_norm, g_ang, hg_mono, hg_odd, hg_per, hg_col, ?_⟩
    intro r hr α
    rw [hΘ_polar r (by linarith) α]
    have hβ1 : β_r (r ^ 2) = 1 := hβ_one (r ^ 2) (by nlinarith)
    dsimp [Φ_δ]; rw [hβ1]; simp

  
  
  
  obtain ⟨R_bulb, hStar⟩ := step_s4
  refine ⟨R_bulb, rbgBulbLobeProfile, ?_⟩

  rcases hStar with ⟨hR_sm, hR_per, hR_pos, hR_wedge, hR_ell, hH_disk⟩
  rcases hLobe with ⟨hρ_sm, hρ_dge, hρ_mono, hρ_lo, hρ_hi, hρ_abs⟩
  refine ⟨⟨hR_sm, hR_per, hR_pos, hR_wedge, hR_ell,
           hρ_sm, hρ_dge, hρ_mono, hρ_lo, hρ_hi, hρ_abs⟩, ?_⟩

  intro δ ⟨hδ_lo, hδ_hi⟩
  obtain ⟨Θ, Θ_inv, hShear⟩ := step_s5 δ ⟨hδ_lo, hδ_hi⟩
  rcases hShear with ⟨hΘ_pair, hΘ_norm, g_ang, hg_mono, hg_odd, hg_per, hg_col, hΘ_pol⟩
  rcases hH with ⟨hH_pair, _, _, _, _, _, _, hH_y_ub, _, _, _, _, hH_col, hH_wide, hH_sep⟩
  rcases hH_pair with ⟨hH_sm, hHinv_sm, hH_left, hH_right, hH_fd, hHinv_fd⟩
  rcases hΘ_pair with ⟨hΘ_sm, hΘinv_sm, hΘ_left, hΘ_right, hΘ_fd, hΘinv_fd⟩

  let G : ℝ × ℝ → ℝ × ℝ := fun z => H_bot (Θ z)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => Θ_inv (H_bot_inv p)
  refine ⟨G, φ, ?_⟩

  have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G := hH_sm.comp hΘ_sm
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := hΘinv_sm.comp hHinv_sm
  have hφG : ∀ z : ℝ × ℝ, φ (G z) = z := fun z => by dsimp [G, φ]; rw [hH_left, hΘ_left]
  have hGφ : ∀ p : ℝ × ℝ, G (φ p) = p := fun p => by dsimp [G, φ]; rw [hΘ_right, hH_right]

  have hG_fd : ∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ G z) ∧ Function.Bijective (fderiv ℝ G z) := by
    intro z
    have hfd : HasFDerivAt G ((fderiv ℝ H_bot (Θ z)).comp (fderiv ℝ Θ z)) z :=
      (hH_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp z
        (hΘ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    rw [hfd.fderiv, det2Linear_comp]
    exact ⟨mul_pos (hH_fd (Θ z)).1 (hΘ_fd z).1, (hH_fd (Θ z)).2.comp (hΘ_fd z).2⟩

  have hφ_fd : ∀ p : ℝ × ℝ, 0 < det2Linear (fderiv ℝ φ p) ∧ Function.Bijective (fderiv ℝ φ p) := by
    intro p
    have hfd : HasFDerivAt φ ((fderiv ℝ Θ_inv (H_bot_inv p)).comp (fderiv ℝ H_bot_inv p)) p :=
      (hΘinv_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp p
        (hHinv_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    rw [hfd.fderiv, det2Linear_comp]
    exact ⟨mul_pos (hΘinv_fd (H_bot_inv p)).1 (hHinv_fd p).1,
           (hΘinv_fd (H_bot_inv p)).2.comp (hHinv_fd p).2⟩

  have hΘ_rad : ∀ z : ℝ × ℝ, polarRadius (Θ z) = polarRadius z := by
    intro z; unfold polarRadius; rw [hΘ_norm z]

  have hΘ_disk2 : Θ '' rbgClosedDisk2 2 = rbgClosedDisk2 2 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show (Θ z).1 ^ 2 + (Θ z).2 ^ 2 ≤ 2 ^ 2
      rw [hΘ_norm z]; exact hz
    · intro hw
      refine ⟨Θ_inv w, ?_, hΘ_right w⟩
      show (Θ_inv w).1 ^ 2 + (Θ_inv w).2 ^ 2 ≤ 2 ^ 2
      rw [← hΘ_norm (Θ_inv w), hΘ_right w]; exact hw

  have hG_disk2 :
      G '' rbgClosedDisk2 2 =
        {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧
          p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2} := by
    change (H_bot ∘ Θ) '' rbgClosedDisk2 2 = _
    rw [Set.image_comp, hΘ_disk2, hH_disk]

  have hg_zero : g_ang 0 = 0 := by
    have h := hg_odd 0; rw [neg_zero] at h; linarith

  have hg_pi : g_ang Real.pi = Real.pi := by
    have h1 := hg_per (-Real.pi)
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [h2, hg_odd Real.pi] at h1; linarith

  have hg_abs : ∀ x : ℝ, |g_ang x| = g_ang |x| := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have hge : 0 ≤ g_ang x := by rw [← hg_zero]; exact hg_mono.monotone hx
      exact abs_of_nonneg hge
    · rw [abs_of_neg hx]
      have hneg : g_ang x < 0 := by rw [← hg_zero]; exact hg_mono hx
      rw [abs_of_neg hneg, ← hg_odd x]

  refine ⟨hG_sm, hφ_sm, hφG, hGφ, hG_fd, hφ_fd, hG_disk2, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 < (101 / 50 : ℝ) ^ 2 := hz
    have hrad_lt : polarRadius z < 101 / 50 := by
      unfold polarRadius
      calc Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
          < Real.sqrt ((101 / 50 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hz_sq
        _ = 101 / 50 := Real.sqrt_sq (by norm_num)
    have hub := hH_y_ub (Θ z)
    rw [hΘ_rad z] at hub; dsimp [G]; linarith
  · intro z hz
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := hz
    have hrad_le : polarRadius z ≤ 7 / 4 := by
      unfold polarRadius
      calc Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
          ≤ Real.sqrt ((7 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt hz_sq
        _ = 7 / 4 := Real.sqrt_sq (by norm_num)
    have hub := hH_y_ub (Θ z)
    rw [hΘ_rad z] at hub; dsimp [G]; linarith
  · intro r hr α hα
    have hr95 : (9 / 5 : ℝ) ≤ r := by linarith [hr.1]
    have hg_val : g_ang α = (8 / (45 * δ)) * α := hg_col α hα
    have hg_mem : g_ang α ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) := by
      rw [hg_val]
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ_lo
      have hb1 : -(9 / 8) * δ ≤ α := hα.1
      have hb2 : α ≤ (9 / 8) * δ := hα.2
      have hlo : (-1 / 5 : ℝ) = (8 / (45 * δ)) * (-(9 / 8) * δ) := by field_simp [hδ_ne]; ring
      have hhi : (1 / 5 : ℝ) = (8 / (45 * δ)) * ((9 / 8) * δ) := by field_simp [hδ_ne]; ring
      have hpos_fac : 0 < 8 / (45 * δ) := by positivity
      exact ⟨by rw [hlo]; nlinarith, by rw [hhi]; nlinarith⟩
    dsimp [G]
    rw [hΘ_pol r hr95 α, hH_col r hr (g_ang α) hg_mem, hg_val]
    exact Prod.ext (by field_simp [ne_of_gt hδ_lo]) rfl
  · intro z hz hX hY
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 < (101 / 50 : ℝ) ^ 2 := hz
    set r := polarRadius z
    have hr_hi : r < 101 / 50 := by
      dsimp [r]; unfold polarRadius
      calc Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
          < Real.sqrt ((101 / 50 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hz_sq
        _ = 101 / 50 := Real.sqrt_sq (by norm_num)
    have hub := hH_y_ub (Θ z)
    rw [hΘ_rad z] at hub
    have hr_lo : 48 / 25 < r := by dsimp [G] at hY; linarith
    set a := polarAngle z
    have ha_mem := polarAngle_mem z
    let α : ℝ := if a < Real.pi then a else a - 2 * Real.pi
    have hα_abs_le_pi : |α| ≤ Real.pi := by
      dsimp [α]
      split_ifs with hlt
      · rw [abs_le]; exact ⟨by linarith [ha_mem.1, Real.pi_pos], le_of_lt hlt⟩
      · rw [abs_le]; exact ⟨by linarith, by linarith [ha_mem.2, Real.pi_pos]⟩
    have hz_eq : z = (r * Real.cos α, r * Real.sin α) := by
      have hrec := (polar_reconstruct z).symm
      dsimp [r, a] at hrec ⊢; dsimp [α]
      split_ifs with hlt
      · exact hrec
      · rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact hrec
    have hα_lt : |α| < (9 / 8) * δ := by
      by_contra hge
      rw [not_lt] at hge
      have hg_cut : g_ang ((9 / 8) * δ) = 1 / 5 := by
        rw [hg_col ((9 / 8) * δ) ⟨by linarith, le_rfl⟩]; field_simp [ne_of_gt hδ_lo]; ring
      have hg_lo : 1 / 5 ≤ |g_ang α| := by rw [hg_abs, ← hg_cut]; exact hg_mono.monotone hge
      have hg_hi : |g_ang α| ≤ Real.pi := by rw [hg_abs, ← hg_pi]; exact hg_mono.monotone hα_abs_le_pi
      have hG_eq : G z = H_bot (r * Real.cos (g_ang α), r * Real.sin (g_ang α)) := by
        dsimp [G]; conv_lhs => rw [hz_eq]
        rw [hΘ_pol r (by linarith) α]
      have h98 := hH_wide r ⟨hr_lo, hr_hi⟩ (g_ang α) hg_lo hg_hi (by rwa [← hG_eq])
      rw [← hG_eq] at h98; linarith
    rw [abs_lt] at hα_lt
    exact ⟨r, ⟨hr_lo, hr_hi⟩, α, ⟨by linarith [hα_lt.1], hα_lt.2⟩, hz_eq⟩
  · intro r hr α ⟨hα1, hα2⟩
    let α_w : ℝ := if α ≤ Real.pi then α else α - 2 * Real.pi
    have hαw_lo : δ < |α_w| := by
      dsimp [α_w]
      split_ifs with hle
      · rw [abs_of_pos (by linarith)]; exact hα1
      · rw [abs_of_neg (by linarith [hα2, hδ_lo])]; linarith
    have hαw_hi : |α_w| ≤ Real.pi := by
      dsimp [α_w]
      split_ifs with hle
      · rw [abs_of_pos (by linarith)]; exact hle
      · rw [abs_of_neg (by linarith [hα2, hδ_lo])]; linarith
    have htrig : (r * Real.cos α, r * Real.sin α) = (r * Real.cos α_w, r * Real.sin α_w) := by
      dsimp [α_w]
      split_ifs
      · rfl
      · rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    have hg_del : g_ang δ = 8 / 45 := by
      rw [hg_col δ ⟨by linarith, by linarith⟩]; field_simp [ne_of_gt hδ_lo]
    have hg_lo : 8 / 45 < |g_ang α_w| := by rw [hg_abs, ← hg_del]; exact hg_mono hαw_lo
    have hg_hi : |g_ang α_w| ≤ Real.pi := by rw [hg_abs, ← hg_pi]; exact hg_mono.monotone hαw_hi
    dsimp [G]
    rw [htrig, hΘ_pol r (by linarith [hr.1]) α_w]
    exact hH_sep r hr (g_ang α_w) hg_lo hg_hi


theorem rbg_extended_waist_profiles : ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (avoid : Set R3) (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (ε : ℝ) (β_box : ℝ × (ℝ × ℝ) → R3)
      (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
      IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
        ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ →
      ∃ (R_R R_L : ℝ → ℝ), IsRBGWaistProfilePair θ_b θ_c θ_d γ₁ γ₂ R_R R_L :=
by
  
  
  
  have part1_cap_and_polar :
      ContDiff ℝ (⊤ : ℕ∞) rbgWaistCap ∧
      (∀ φ : ℝ, rbgWaistCap (φ + Real.pi) = rbgWaistCap φ) ∧
      (∀ φ : ℝ, 0 < rbgWaistCap φ ∧ rbgWaistCap φ < 5 / 4) ∧
      (∀ φ : ℝ, 3 / 4 ≤ (Real.sin φ) ^ 2 → rbgWaistCap φ = (3 / 4) / |Real.sin φ|) ∧
      (∀ z : ℝ × ℝ,
        (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z) ∧
      (∀ z : ℝ × ℝ, z ≠ (0, 0) →
        ∀ (r φ : ℝ), 0 < r → (r * Real.cos φ, r * Real.sin φ) = z →
          ∃ k : ℤ, polarAngle z = φ + (k : ℝ) * (2 * Real.pi)) := by
    have symmStep_contDiff : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
    have symmStep_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x
      have h1 := Real.smoothTransition.nonneg x
      have h2 := Real.smoothTransition.le_one x
      have h3 := Real.smoothTransition.nonneg (1 - x)
      have h4 := Real.smoothTransition.le_one (1 - x)
      unfold symmStep
      constructor <;> linarith
    have symmStep_of_nonpos : ∀ {x : ℝ}, x ≤ 0 → symmStep x = 0 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
          Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have symmStep_of_one_le : ∀ {x : ℝ}, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have symmStep_symm : ∀ x : ℝ, symmStep (1 - x) + symmStep x = 1 := by
      intro x
      have h : 1 - (1 - x) = x := by ring
      unfold symmStep
      rw [h]
      ring
    have integral_symmStep : ∫ u in (0 : ℝ)..1, symmStep u = 1 / 2 := by
      have h_cont : Continuous symmStep := symmStep_contDiff.continuous
      have h_cont_rev : Continuous (fun u : ℝ => symmStep (1 - u)) :=
        h_cont.comp (continuous_const.sub continuous_id)
      have h_sub : ∫ u in (0 : ℝ)..1, symmStep (1 - u) = ∫ u in (0 : ℝ)..1, symmStep u := by
        simpa using intervalIntegral.integral_comp_sub_left symmStep 1 (a := (0 : ℝ)) (b := 1)
      have h_sum :
          (∫ u in (0 : ℝ)..1, symmStep u) + (∫ u in (0 : ℝ)..1, symmStep (1 - u)) = 1 := by
        rw [← intervalIntegral.integral_add (h_cont.intervalIntegrable 0 1)
          (h_cont_rev.intervalIntegrable 0 1)]
        have hcongr : ∀ u : ℝ, symmStep u + symmStep (1 - u) = (1 : ℝ) := by
          intro u; rw [add_comm, symmStep_symm]
        simp_rw [hcongr]
        simp
      linarith

    let g : ℝ → ℝ := fun t => symmStep (8 * t) * symmStep (8 * (1 - t))
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g :=
      (symmStep_contDiff.comp (contDiff_const.mul contDiff_id)).mul
        (symmStep_contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    have hg_cont : Continuous g := hg_sm.continuous
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
      intro t
      exact mul_nonneg (symmStep_bounds (8 * t)).1 (symmStep_bounds (8 * (1 - t))).1
    have hg_symm : ∀ t : ℝ, g (1 - t) = g t := by
      intro t
      show symmStep (8 * (1 - t)) * symmStep (8 * (1 - (1 - t))) =
        symmStep (8 * t) * symmStep (8 * (1 - t))
      have h : 8 * (1 - (1 - t)) = 8 * t := by ring
      rw [h, mul_comm]

    have rbgTrap_hasDerivAt : ∀ x : ℝ, HasDerivAt rbgTrap ((8 / 7 : ℝ) * g x) x := by
      intro x
      unfold rbgTrap
      exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
        hg_cont.continuousAt).const_mul (8 / 7 : ℝ)

    have rbgTrap_contDiff : ContDiff ℝ (⊤ : ℕ∞) rbgTrap := by
      rw [contDiff_infty]
      intro n
      induction n with
      | zero =>
          exact contDiff_zero.mpr
            (continuous_iff_continuousAt.mpr fun x => (rbgTrap_hasDerivAt x).continuousAt)
      | succ n _ =>
          push_cast
          rw [contDiff_succ_iff_deriv]
          refine ⟨fun x => (rbgTrap_hasDerivAt x).differentiableAt, by simp, ?_⟩
          have hd_eq : deriv rbgTrap = fun x => (8 / 7 : ℝ) * g x :=
            funext fun x => (rbgTrap_hasDerivAt x).deriv
          rw [hd_eq]
          exact (contDiff_const.mul hg_sm).of_le (by simp)

    have rbgTrap_mono : Monotone rbgTrap := by
      apply monotone_of_deriv_nonneg (fun x => (rbgTrap_hasDerivAt x).differentiableAt)
      intro x
      rw [(rbgTrap_hasDerivAt x).deriv]
      have hg0 := hg_nonneg x
      positivity

    have rbgTrap_of_nonpos : ∀ {x : ℝ}, x ≤ 0 → rbgTrap x = 0 := by
      intro x hx
      unfold rbgTrap
      have h0 : (∫ t in (0 : ℝ)..x, g t) = ∫ t in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hx] at ht
        show symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
        rw [symmStep_of_nonpos (show 8 * t ≤ 0 by linarith [ht.2]), zero_mul]
      change (8 / 7 : ℝ) * (∫ t in (0 : ℝ)..x, g t) = 0
      rw [h0]
      simp

    have rbgTrap_one : rbgTrap 1 = 1 := by
      have h_int1 : (∫ t in (0 : ℝ)..(1 / 8), g t) = 1 / 16 := by
        have hc : (∫ t in (0 : ℝ)..(1 / 8), g t) =
            ∫ t in (0 : ℝ)..(1 / 8), symmStep (8 * t) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ht
          show symmStep (8 * t) * symmStep (8 * (1 - t)) = symmStep (8 * t)
          rw [symmStep_of_one_le (show 1 ≤ 8 * (1 - t) by linarith [ht.2]), mul_one]
        rw [hc, intervalIntegral.integral_comp_mul_left symmStep (by norm_num : (8 : ℝ) ≠ 0)]
        norm_num [integral_symmStep]
      have h_int2 : (∫ t in (1 / 8 : ℝ)..(7 / 8), g t) = 3 / 4 := by
        have hc : (∫ t in (1 / 8 : ℝ)..(7 / 8), g t) =
            ∫ t in (1 / 8 : ℝ)..(7 / 8), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at ht
          show symmStep (8 * t) * symmStep (8 * (1 - t)) = 1
          rw [symmStep_of_one_le (show 1 ≤ 8 * t by linarith [ht.1]),
              symmStep_of_one_le (show 1 ≤ 8 * (1 - t) by linarith [ht.2]), mul_one]
        rw [hc]
        norm_num
      have h_int3 : (∫ t in (7 / 8 : ℝ)..1, g t) = 1 / 16 := by
        calc (∫ t in (7 / 8 : ℝ)..1, g t)
            = ∫ t in (7 / 8 : ℝ)..1, g (1 - t) := by simp_rw [hg_symm]
          _ = ∫ u in (1 - 1 : ℝ)..(1 - 7 / 8), g u :=
              intervalIntegral.integral_comp_sub_left g 1
          _ = ∫ u in (0 : ℝ)..(1 / 8), g u := by norm_num
          _ = 1 / 16 := h_int1
      have h_12 : (∫ t in (0 : ℝ)..(7 / 8), g t) = 1 / 16 + 3 / 4 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 (1 / 8)) (hg_cont.intervalIntegrable (1 / 8) (7 / 8)),
          h_int1, h_int2]
      have h_all : (∫ t in (0 : ℝ)..1, g t) = 7 / 8 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 (7 / 8)) (hg_cont.intervalIntegrable (7 / 8) 1),
          h_12, h_int3]
        norm_num
      unfold rbgTrap
      change (8 / 7 : ℝ) * (∫ t in (0 : ℝ)..1, g t) = 1
      rw [h_all]
      norm_num

    have rbgTrap_of_one_le : ∀ {x : ℝ}, 1 ≤ x → rbgTrap x = 1 := by
      intro x hx
      have h_tail : (∫ t in (1 : ℝ)..x, g t) = 0 := by
        have hc : (∫ t in (1 : ℝ)..x, g t) = ∫ t in (1 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hx] at ht
          show symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
          rw [symmStep_of_nonpos (show 8 * (1 - t) ≤ 0 by linarith [ht.1]), mul_zero]
        rw [hc]
        simp
      have h_split : (∫ t in (0 : ℝ)..x, g t) = (∫ t in (0 : ℝ)..1, g t) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 1 x),
          h_tail, add_zero]
      calc rbgTrap x = (8 / 7 : ℝ) * (∫ t in (0 : ℝ)..x, g t) := rfl
        _ = (8 / 7 : ℝ) * (∫ t in (0 : ℝ)..1, g t) := by rw [h_split]
        _ = rbgTrap 1 := rfl
        _ = 1 := rbgTrap_one

    have rbgTrap_bounds : ∀ x : ℝ, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1 := by
      intro x
      constructor
      · rcases le_or_gt x 0 with hx | hx
        · rw [rbgTrap_of_nonpos hx]
        · calc (0 : ℝ) = rbgTrap 0 := (rbgTrap_of_nonpos le_rfl).symm
          _ ≤ rbgTrap x := rbgTrap_mono (le_of_lt hx)
      · rcases le_or_gt 1 x with hx | hx
        · rw [rbgTrap_of_one_le hx]
        · calc rbgTrap x ≤ rbgTrap 1 := rbgTrap_mono (le_of_lt hx)
          _ = 1 := rbgTrap_one

    let s2_fn : ℝ → ℝ := fun φ => (Real.sin φ) ^ 2
    let w_fn : ℝ → ℝ := fun φ => rbgTrap ((s2_fn φ - 1 / 2) / (1 / 4))
    let D_fn : ℝ → ℝ := fun φ => (1 - w_fn φ) + w_fn φ * s2_fn φ

    have hs2_sm : ContDiff ℝ (⊤ : ℕ∞) s2_fn := Real.contDiff_sin.pow 2
    have hw_sm : ContDiff ℝ (⊤ : ℕ∞) w_fn :=
      rbgTrap_contDiff.comp ((hs2_sm.sub contDiff_const).div_const (1 / 4))
    have hD_sm : ContDiff ℝ (⊤ : ℕ∞) D_fn :=
      (contDiff_const.sub hw_sm).add (hw_sm.mul hs2_sm)

    have hD_bounds : ∀ φ : ℝ, 1 / 2 ≤ D_fn φ ∧ D_fn φ ≤ 1 := by
      intro φ
      have hs2_lo : 0 ≤ s2_fn φ := sq_nonneg _
      have hs2_hi : s2_fn φ ≤ 1 := by
        show (Real.sin φ) ^ 2 ≤ 1
        nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ)]
      have hw_b : 0 ≤ w_fn φ ∧ w_fn φ ≤ 1 := rbgTrap_bounds ((s2_fn φ - 1 / 2) / (1 / 4))
      rcases le_or_gt (s2_fn φ) (1 / 2) with hs2 | hs2
      · have hw0 : w_fn φ = 0 := rbgTrap_of_nonpos (by linarith)
        show 1 / 2 ≤ (1 - w_fn φ) + w_fn φ * s2_fn φ ∧ (1 - w_fn φ) + w_fn φ * s2_fn φ ≤ 1
        rw [hw0]
        norm_num
      · show 1 / 2 ≤ (1 - w_fn φ) + w_fn φ * s2_fn φ ∧ (1 - w_fn φ) + w_fn φ * s2_fn φ ≤ 1
        constructor <;> nlinarith [hw_b.1, hw_b.2]

    have hCap_sm : ContDiff ℝ (⊤ : ℕ∞) rbgWaistCap := by
      rw [contDiff_iff_contDiffAt]
      intro φ
      have hD_pos : 0 < D_fn φ := by linarith [(hD_bounds φ).1]
      change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (3 / 4 : ℝ) / Real.sqrt (D_fn t)) φ
      exact contDiffAt_const.div (hD_sm.contDiffAt.sqrt (ne_of_gt hD_pos))
        (ne_of_gt (Real.sqrt_pos.mpr hD_pos))

    have hCap_per : ∀ φ : ℝ, rbgWaistCap (φ + Real.pi) = rbgWaistCap φ := by
      intro φ
      unfold rbgWaistCap
      have hsin : (Real.sin (φ + Real.pi)) ^ 2 = (Real.sin φ) ^ 2 := by
        rw [Real.sin_add_pi]; ring
      simp only [hsin]

    have hCap_bounds : ∀ φ : ℝ, 0 < rbgWaistCap φ ∧ rbgWaistCap φ < 5 / 4 := by
      intro φ
      have hD_lo := (hD_bounds φ).1
      have hsqrt_gt : (3 / 5 : ℝ) < Real.sqrt (D_fn φ) := by
        have h0 : 0 ≤ Real.sqrt (D_fn φ) := Real.sqrt_nonneg _
        have hsq : (Real.sqrt (D_fn φ)) ^ 2 = D_fn φ := Real.sq_sqrt (by linarith)
        nlinarith
      have hsqrt_pos : 0 < Real.sqrt (D_fn φ) := by linarith
      change 0 < (3 / 4 : ℝ) / Real.sqrt (D_fn φ) ∧ (3 / 4 : ℝ) / Real.sqrt (D_fn φ) < 5 / 4
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hsqrt_pos]
      linarith

    have hCap_shelf :
        ∀ φ : ℝ, 3 / 4 ≤ (Real.sin φ) ^ 2 → rbgWaistCap φ = (3 / 4) / |Real.sin φ| := by
      intro φ hsin
      have hw1 : rbgTrap (((Real.sin φ) ^ 2 - 1 / 2) / (1 / 4)) = 1 :=
        rbgTrap_of_one_le (by linarith)
      unfold rbgWaistCap
      dsimp only
      rw [hw1]
      have hD_eq : (1 - (1 : ℝ)) + 1 * (Real.sin φ) ^ 2 = (Real.sin φ) ^ 2 := by ring
      rw [hD_eq, Real.sqrt_sq_eq_abs]

    have hPolar_rec :
        ∀ z : ℝ × ℝ,
          (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
      rintro ⟨x, y⟩
      set r := polarRadius (x, y)
      have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      unfold polarAngle
      dsimp only
      split_ifs with hx hy hx_neg
      · have h_rad : Real.sqrt (1 + (y / x) ^ 2) = r / x := by
          have hpos : 0 ≤ r / x := div_nonneg hr_nonneg (le_of_lt hx)
          have hsq : 1 + (y / x) ^ 2 = (r / x) ^ 2 := by
            field_simp [ne_of_gt hx]
            linarith [hr_sq]
          rw [hsq, Real.sqrt_sq hpos]
        have hr_ne : r ≠ 0 := by
          intro hr0
          rw [hr0] at hr_sq
          nlinarith [sq_nonneg y]
        rw [Real.cos_arctan, Real.sin_arctan, h_rad]
        ext <;> dsimp only <;> field_simp [ne_of_gt hx, hr_ne]
      · have h_rad : Real.sqrt (1 + (x / y) ^ 2) = r / y := by
          have hpos : 0 ≤ r / y := div_nonneg hr_nonneg (le_of_lt hy)
          have hsq : 1 + (x / y) ^ 2 = (r / y) ^ 2 := by
            field_simp [ne_of_gt hy]
            linarith [hr_sq]
          rw [hsq, Real.sqrt_sq hpos]
        have hr_ne : r ≠ 0 := by
          intro hr0
          rw [hr0] at hr_sq
          nlinarith [sq_nonneg x]
        rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
            Real.cos_arctan, Real.sin_arctan, h_rad]
        ext <;> dsimp only <;> field_simp [ne_of_gt hy, hr_ne]
      · have h_rad : Real.sqrt (1 + (y / x) ^ 2) = -r / x := by
          have hpos : 0 ≤ -r / x := by
            have : -r / x = r / (-x) := by ring
            rw [this]
            exact div_nonneg hr_nonneg (by linarith)
          have hsq : 1 + (y / x) ^ 2 = (-r / x) ^ 2 := by
            field_simp [ne_of_lt hx_neg]
            linarith [hr_sq]
          rw [hsq, Real.sqrt_sq hpos]
        have hr_ne : r ≠ 0 := by
          intro hr0
          rw [hr0] at hr_sq
          nlinarith [sq_nonneg y]
        have hpa_cos : Real.cos (Real.pi + Real.arctan (y / x)) = -Real.cos (Real.arctan (y / x)) := by
          rw [add_comm, Real.cos_add_pi]
        have hpa_sin : Real.sin (Real.pi + Real.arctan (y / x)) = -Real.sin (Real.arctan (y / x)) := by
          rw [add_comm, Real.sin_add_pi]
        rw [hpa_cos, hpa_sin, Real.cos_arctan, Real.sin_arctan, h_rad]
        ext <;> dsimp only <;> field_simp [ne_of_lt hx_neg, hr_ne]
      · have hx0 : x = 0 := by linarith
        have hy_le : y ≤ 0 := by linarith
        subst hx0
        rcases eq_or_lt_of_le hy_le with rfl | hy_neg
        · have hr0 : r = 0 := by
            show Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2) = 0
            simp
          simp [hr0]
        · have hr_eq : r = -y := by
            show Real.sqrt ((0 : ℝ) ^ 2 + y ^ 2) = -y
            rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hy_neg]
          simp [hr_eq, Real.arctan_zero]

    have hPolar_uniq :
        ∀ z : ℝ × ℝ, z ≠ (0, 0) →
          ∀ (r φ : ℝ), 0 < r → (r * Real.cos φ, r * Real.sin φ) = z →
            ∃ k : ℤ, polarAngle z = φ + (k : ℝ) * (2 * Real.pi) := by
      intro z hz r φ hr h_eq
      have hz1 : r * Real.cos φ = z.1 := congrArg Prod.fst h_eq
      have hz2 : r * Real.sin φ = z.2 := congrArg Prod.snd h_eq
      have hr_sq : r ^ 2 = (polarRadius z) ^ 2 := by
        have h1 : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
          rw [hz1, hz2]
        have h2 : r ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) = z.1 ^ 2 + z.2 ^ 2 := by
          linarith
        rw [Real.cos_sq_add_sin_sq, mul_one] at h2
        rw [h2, polarRadius, Real.sq_sqrt (by positivity)]
      have hr_eq : polarRadius z = r := by
        have h0 : 0 ≤ polarRadius z := Real.sqrt_nonneg _
        nlinarith
      have hrec := hPolar_rec z
      rw [hr_eq] at hrec
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hcos : Real.cos (polarAngle z) = Real.cos φ :=
        mul_left_cancel₀ hr_ne ((congrArg Prod.fst hrec).trans hz1.symm)
      have hsin : Real.sin (polarAngle z) = Real.sin φ :=
        mul_left_cancel₀ hr_ne ((congrArg Prod.snd hrec).trans hz2.symm)
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
      · refine ⟨-k, ?_⟩
        push_cast
        linarith
      · have hsin_neg : Real.sin (polarAngle z) = -Real.sin φ := by
          have h_arg : polarAngle z = (-φ) + (k : ℝ) * (2 * Real.pi) := by linarith
          rw [h_arg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        have hsin0 : Real.sin φ = 0 := by linarith
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
        refine ⟨k - m, ?_⟩
        push_cast
        linarith [hk, hm]

    exact ⟨hCap_sm, hCap_per, hCap_bounds, hCap_shelf, hPolar_rec, hPolar_uniq⟩

  
  
  
  have local_inv_gen :
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (f : E → F) (x₀ : E),
        ContDiffAt ℝ (⊤ : ℕ∞) f x₀ →
        Function.Bijective (fderiv ℝ f x₀) →
        ∃ e : OpenPartialHomeomorph E F,
          x₀ ∈ e.source ∧ f x₀ ∈ e.target ∧
          (∀ x, e x = f x) ∧
          e.symm (f x₀) = x₀ ∧
          ContDiffAt ℝ (⊤ : ℕ∞) e.symm (f x₀) := by
    intro E F _ _ _ _ _ _ f x₀ hsm hbij
    have hd : DifferentiableAt ℝ f x₀ := hsm.differentiableAt (by simp)
    let L : E ≃L[ℝ] F :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ f x₀)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hfd : HasFDerivAt f (L : E →L[ℝ] F) x₀ := by
      rw [ContinuousLinearEquiv.coe_ofBijective]
      exact hd.hasFDerivAt
    have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    let e := ContDiffAt.toOpenPartialHomeomorph f hsm hfd hn
    have hcoe : (e : E → F) = f := ContDiffAt.toOpenPartialHomeomorph_coe hsm hfd hn
    have hsrc : x₀ ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hsm hfd hn
    have htgt : f x₀ ∈ e.target := by
      rw [← hcoe]
      exact e.map_source hsrc
    have hsymm : e.symm (f x₀) = x₀ := by
      have h1 := e.left_inv hsrc
      rwa [hcoe] at h1
    refine ⟨e, hsrc, htgt, fun x => congrFun hcoe x, hsymm, ?_⟩
    apply e.contDiffAt_symm htgt
    · rw [hcoe, hsymm]; exact hfd
    · rw [hcoe, hsymm]; exact hsm

  have det3_bijective :
      ∀ (L : (ℝ × (ℝ × ℝ)) →L[ℝ] R3),
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) →
        Function.Bijective L := by
    intro L hdet
    set v₁ := L (1, (0, 0))
    set v₂ := L (0, (1, 0))
    set v₃ := L (0, (0, 1))
    set D := det3Vec v₁ v₂ v₃
    have hD : D ≠ 0 := ne_of_gt hdet
    have hdecomp : ∀ p : ℝ × (ℝ × ℝ), L p = p.1 • v₁ + p.2.1 • v₂ + p.2.2 • v₃ := by
      intro p
      have hp : p = p.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
          p.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          p.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp
      calc L p = L (p.1 • (1, (0, 0)) + p.2.1 • (0, (1, 0)) + p.2.2 • (0, (0, 1))) :=
            congrArg L hp
        _ = p.1 • v₁ + p.2.1 • v₂ + p.2.2 • v₃ := by
            rw [map_add, map_add, map_smul, map_smul, map_smul]
    constructor
    · intro p q hpq
      have hsub : L (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      rw [hdecomp (p - q)] at hsub
      set a := (p - q).1
      set b := (p - q).2.1
      set c := (p - q).2.2
      have h0 : (a • v₁ + b • v₂ + c • v₃) 0 = 0 := by rw [hsub]; simp
      have h1 : (a • v₁ + b • v₂ + c • v₃) 1 = 0 := by rw [hsub]; simp
      have h2 : (a • v₁ + b • v₂ + c • v₃) 2 = 0 := by rw [hsub]; simp
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
      have haD : a * D = 0 := by
        change a * det3Vec v₁ v₂ v₃ = 0
        unfold det3Vec
        linear_combination (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) * h0 -
          (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) * h1 + (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0) * h2
      have hbD : b * D = 0 := by
        change b * det3Vec v₁ v₂ v₃ = 0
        unfold det3Vec
        linear_combination -(v₁ 1 * v₃ 2 - v₁ 2 * v₃ 1) * h0 +
          (v₁ 0 * v₃ 2 - v₁ 2 * v₃ 0) * h1 - (v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0) * h2
      have hcD : c * D = 0 := by
        change c * det3Vec v₁ v₂ v₃ = 0
        unfold det3Vec
        linear_combination (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) * h0 -
          (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0) * h1 + (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * h2
      have ha : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp haD).resolve_right hD)
      have hb : p.2.1 = q.2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hbD).resolve_right hD)
      have hc : p.2.2 = q.2.2 := sub_eq_zero.mp ((mul_eq_zero.mp hcD).resolve_right hD)
      exact Prod.ext ha (Prod.ext hb hc)
    · intro u
      refine ⟨(det3Vec u v₂ v₃ / D, (det3Vec v₁ u v₃ / D, det3Vec v₁ v₂ u / D)), ?_⟩
      rw [hdecomp]
      ext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hD] <;>
        dsimp only [D] <;>
        unfold det3Vec <;>
        ring

  have shelf_extend_right_waist :
      ∀ (β : ℝ × (ℝ × ℝ) → R3) (c_3D : ℝ → R3) (a b δ_in : ℝ)
        (u_lo u_hi : ℝ → ℝ) (γ : ℝ → ℝ × ℝ),
        ContDiff ℝ (⊤ : ℕ∞) β →
        (∀ p ∈ openBandBox3, Function.Bijective (fderiv ℝ β p)) →
        ContDiff ℝ (⊤ : ℕ∞) c_3D →
        a < b → 0 < δ_in →
        ContDiff ℝ (⊤ : ℕ∞) u_lo → ContDiff ℝ (⊤ : ℕ∞) u_hi →
        u_lo a = -1 → u_hi b = -1 →
        (∀ θ ∈ Set.Ioo (a - δ_in) a, 0 < deriv u_lo θ) →
        (∀ θ ∈ Set.Ioo b (b + δ_in), deriv u_hi θ < 0) →
        (∀ θ ∈ Set.Ioc (a - δ_in) a, c_3D θ = β (u_lo θ, (-3 / 4, 0))) →
        (∀ θ ∈ Set.Icc a b, c_3D θ = β ((γ θ).1, ((γ θ).2, 0))) →
        (∀ θ ∈ Set.Ico b (b + δ_in), c_3D θ = β (u_hi θ, (3 / 4, 0))) →
        ContDiff ℝ (⊤ : ℕ∞) γ →
        γ a = (-1, -3 / 4) → γ b = (-1, 3 / 4) →
        ∃ Γ_ext : ℝ → ℝ × ℝ,
          ContDiff ℝ (⊤ : ℕ∞) Γ_ext ∧
          (∀ θ ∈ Set.Icc a b, Γ_ext θ = (-(γ θ).1, (γ θ).2)) ∧
          (∀ θ ∈ Set.Ioo (a - δ_in) a,
            1 < (Γ_ext θ).1 ∧ (Γ_ext θ).2 = -3 / 4 ∧ (deriv Γ_ext θ).1 < 0) ∧
          (∀ θ ∈ Set.Ioo b (b + δ_in),
            1 < (Γ_ext θ).1 ∧ (Γ_ext θ).2 = 3 / 4 ∧ 0 < (deriv Γ_ext θ).1) := by
    intro β c_3D a b δ_in u_lo u_hi γ hβ_sm hβ_bij hc_sm hab hδ_in
      hulo_sm huhi_sm hulo_a huhi_b hulo_deriv huhi_deriv
      hc_lo hc_mid hc_hi hγ_sm hγ_a hγ_b
    let Γ_ext : ℝ → ℝ × ℝ := fun θ =>
      if θ < a then (-u_lo θ, -3 / 4)
      else if θ ≤ b then (-(γ θ).1, (γ θ).2)
      else (-u_hi θ, 3 / 4)
    refine ⟨Γ_ext, ?_, ?_, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro θ₀
      rcases lt_trichotomy θ₀ a with hlt_a | rfl | hgt_a
      · have hsm_lo : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => (-u_lo θ, (-3 / 4 : ℝ))) θ₀ :=
          hulo_sm.neg.prodMk contDiff_const |>.contDiffAt
        apply hsm_lo.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hlt_a] with θ hθ
        simp [Γ_ext, hθ]
      · let p_a : ℝ × (ℝ × ℝ) := (-1, (-3 / 4, 0))
        have hp_a : p_a ∈ openBandBox3 :=
          ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
        obtain ⟨e_a, hp_src, _, he_coe, _, he_symm_sm⟩ :=
          local_inv_gen β p_a hβ_sm.contDiffAt (hβ_bij p_a hp_a)
        let P_3D : ℝ → ℝ × (ℝ × ℝ) := fun θ =>
          if θ < θ₀ then (u_lo θ, (-3 / 4, 0)) else ((γ θ).1, ((γ θ).2, 0))
        have hP_a : P_3D θ₀ = p_a := by simp [P_3D, p_a, hγ_a]
        have hP_cont : ContinuousAt P_3D θ₀ := by
          rw [continuousAt_iff_continuous_left_right]
          constructor
          · have hcont_l : ContinuousWithinAt (fun θ => (u_lo θ, ((-3 / 4 : ℝ), (0 : ℝ))))
                (Set.Iic θ₀) θ₀ :=
              (hulo_sm.continuous.prodMk continuous_const).continuousWithinAt
            apply hcont_l.congr
            · intro θ (hθ : θ ≤ θ₀)
              rcases lt_or_eq_of_le hθ with hlt | rfl
              · simp [P_3D, hlt]
              · simp [P_3D, hγ_a, hulo_a]
            · simp [P_3D, hγ_a, hulo_a]
          · have hcont_r : ContinuousWithinAt (fun θ => ((γ θ).1, ((γ θ).2, (0 : ℝ))))
                (Set.Ici θ₀) θ₀ :=
              ((continuous_fst.comp hγ_sm.continuous).prodMk
                ((continuous_snd.comp hγ_sm.continuous).prodMk continuous_const)).continuousWithinAt
            apply hcont_r.congr
            · intro θ (hθ : θ₀ ≤ θ)
              simp [P_3D, not_lt.mpr hθ]
            · simp [P_3D]
        have hc_eq_pa : c_3D θ₀ = β p_a := by
          have := hc_mid θ₀ ⟨le_rfl, le_of_lt hab⟩
          simpa [p_a, hγ_a] using this
        have hpull_sm : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun θ => (-(e_a.symm (c_3D θ)).1, (e_a.symm (c_3D θ)).2.1)) θ₀ := by
          have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => e_a.symm (c_3D θ)) θ₀ :=
            (hc_eq_pa ▸ he_symm_sm).comp θ₀ hc_sm.contDiffAt
          exact (contDiff_fst.contDiffAt.comp θ₀ hcomp).neg.prodMk
            (contDiff_fst.contDiffAt.comp θ₀ (contDiff_snd.contDiffAt.comp θ₀ hcomp))
        apply hpull_sm.congr_of_eventuallyEq
        have h_in_src : ∀ᶠ θ in nhds θ₀, P_3D θ ∈ e_a.source :=
          hP_cont.preimage_mem_nhds (e_a.open_source.mem_nhds (hP_a.symm ▸ hp_src))
        filter_upwards [h_in_src, Ioo_mem_nhds (by linarith : θ₀ - δ_in < θ₀) hab] with θ hsrc hIoo
        have hβP : e_a (P_3D θ) = c_3D θ := by
          rw [he_coe]
          by_cases hlt : θ < θ₀
          · simp only [P_3D, if_pos hlt]
            exact (hc_lo θ ⟨hIoo.1, le_of_lt hlt⟩).symm
          · simp only [P_3D, if_neg hlt]
            exact (hc_mid θ ⟨not_lt.mp hlt, le_of_lt hIoo.2⟩).symm
        have hsymmP : e_a.symm (c_3D θ) = P_3D θ := by
          rw [← hβP]
          exact e_a.left_inv hsrc
        rw [hsymmP]
        by_cases hlt : θ < θ₀
        · simp [Γ_ext, P_3D, hlt]
        · simp [Γ_ext, P_3D, hlt, le_of_lt hIoo.2]
      · rcases lt_trichotomy θ₀ b with hlt_b | rfl | hgt_b
        · have hsm_mid : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => (-(γ θ).1, (γ θ).2)) θ₀ :=
            ((contDiff_fst.comp hγ_sm).neg.prodMk (contDiff_snd.comp hγ_sm)).contDiffAt
          apply hsm_mid.congr_of_eventuallyEq
          filter_upwards [Ioo_mem_nhds hgt_a hlt_b] with θ hθ
          simp [Γ_ext, not_lt.mpr (le_of_lt hθ.1), le_of_lt hθ.2]
        · let p_b : ℝ × (ℝ × ℝ) := (-1, (3 / 4, 0))
          have hp_b : p_b ∈ openBandBox3 :=
            ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
          obtain ⟨e_b, hp_src, _, he_coe, _, he_symm_sm⟩ :=
            local_inv_gen β p_b hβ_sm.contDiffAt (hβ_bij p_b hp_b)
          let Q_3D : ℝ → ℝ × (ℝ × ℝ) := fun θ =>
            if θ ≤ θ₀ then ((γ θ).1, ((γ θ).2, 0)) else (u_hi θ, (3 / 4, 0))
          have hQ_b : Q_3D θ₀ = p_b := by simp [Q_3D, p_b, hγ_b]
          have hQ_cont : ContinuousAt Q_3D θ₀ := by
            rw [continuousAt_iff_continuous_left_right]
            constructor
            · have hcont_l : ContinuousWithinAt (fun θ => ((γ θ).1, ((γ θ).2, (0 : ℝ))))
                  (Set.Iic θ₀) θ₀ :=
                ((continuous_fst.comp hγ_sm.continuous).prodMk
                  ((continuous_snd.comp hγ_sm.continuous).prodMk continuous_const)).continuousWithinAt
              apply hcont_l.congr
              · intro θ (hθ : θ ≤ θ₀); simp [Q_3D, hθ]
              · simp [Q_3D]
            · have hcont_r : ContinuousWithinAt (fun θ => (u_hi θ, ((3 / 4 : ℝ), (0 : ℝ))))
                  (Set.Ici θ₀) θ₀ :=
                (huhi_sm.continuous.prodMk continuous_const).continuousWithinAt
              apply hcont_r.congr
              · intro θ (hθ : θ₀ ≤ θ)
                rcases eq_or_lt_of_le hθ with rfl | hgt
                · simp [Q_3D, hγ_b, huhi_b]
                · simp [Q_3D, not_le.mpr hgt]
              · simp [Q_3D, hγ_b, huhi_b]
          have hc_eq_pb : c_3D θ₀ = β p_b := by
            have := hc_mid θ₀ ⟨le_of_lt hab, le_rfl⟩
            simpa [p_b, hγ_b] using this
          have hpull_sm : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun θ => (-(e_b.symm (c_3D θ)).1, (e_b.symm (c_3D θ)).2.1)) θ₀ := by
            have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => e_b.symm (c_3D θ)) θ₀ :=
              (hc_eq_pb ▸ he_symm_sm).comp θ₀ hc_sm.contDiffAt
            exact (contDiff_fst.contDiffAt.comp θ₀ hcomp).neg.prodMk
              (contDiff_fst.contDiffAt.comp θ₀ (contDiff_snd.contDiffAt.comp θ₀ hcomp))
          apply hpull_sm.congr_of_eventuallyEq
          have h_in_src : ∀ᶠ θ in nhds θ₀, Q_3D θ ∈ e_b.source :=
            hQ_cont.preimage_mem_nhds (e_b.open_source.mem_nhds (hQ_b.symm ▸ hp_src))
          filter_upwards [h_in_src, Ioo_mem_nhds hgt_a (by linarith : θ₀ < θ₀ + δ_in)] with θ hsrc hIoo
          have hβQ : e_b (Q_3D θ) = c_3D θ := by
            rw [he_coe]
            by_cases hle : θ ≤ θ₀
            · simp only [Q_3D, if_pos hle]
              exact (hc_mid θ ⟨le_of_lt hIoo.1, hle⟩).symm
            · simp only [Q_3D, if_neg hle]
              exact (hc_hi θ ⟨le_of_lt (not_le.mp hle), hIoo.2⟩).symm
          have hsymmQ : e_b.symm (c_3D θ) = Q_3D θ := by
            rw [← hβQ]
            exact e_b.left_inv hsrc
          rw [hsymmQ]
          have hnot_lt : ¬ θ < a := not_lt.mpr (le_of_lt hIoo.1)
          by_cases hle : θ ≤ θ₀
          · simp [Γ_ext, Q_3D, hnot_lt, hle]
          · simp [Γ_ext, Q_3D, hnot_lt, hle]
        · have hsm_hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => (-u_hi θ, (3 / 4 : ℝ))) θ₀ :=
            huhi_sm.neg.prodMk contDiff_const |>.contDiffAt
          apply hsm_hi.congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds hgt_b] with θ hθ
          have hnot_lt : ¬ θ < a := not_lt.mpr (by linarith)
          simp [Γ_ext, hnot_lt, not_le.mpr hθ]
    · intro θ ⟨ha_le, hb_le⟩
      simp [Γ_ext, not_lt.mpr ha_le, hb_le]
    · intro θ hθ
      have hmono : StrictMonoOn u_lo (Set.Icc (a - δ_in) a) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hulo_sm.continuous.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        exact hulo_deriv t ht
      have hu_lt : u_lo θ < -1 := by
        rw [← hulo_a]
        exact hmono ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ ⟨by linarith, le_rfl⟩ hθ.2
      have h_ev : Γ_ext =ᶠ[nhds θ] fun t => (-u_lo t, (-3 / 4 : ℝ)) := by
        filter_upwards [gt_mem_nhds hθ.2] with t ht
        simp [Γ_ext, ht]
      have hd_eq : deriv Γ_ext θ = (-deriv u_lo θ, 0) := by
        rw [h_ev.deriv_eq]
        exact ((hulo_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.neg.prodMk
          (hasDerivAt_const θ (-3 / 4 : ℝ))).deriv
      refine ⟨?_, ?_, ?_⟩
      · simp only [Γ_ext, if_pos hθ.2]; linarith
      · simp only [Γ_ext, if_pos hθ.2]
      · rw [hd_eq]; linarith [hulo_deriv θ hθ]
    · intro θ hθ
      have hanti : StrictAntiOn u_hi (Set.Icc b (b + δ_in)) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) huhi_sm.continuous.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        exact huhi_deriv t ht
      have hu_lt : u_hi θ < -1 := by
        rw [← huhi_b]
        exact hanti ⟨le_rfl, by linarith⟩ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ hθ.1
      have h_ev : Γ_ext =ᶠ[nhds θ] fun t => (-u_hi t, (3 / 4 : ℝ)) := by
        filter_upwards [lt_mem_nhds hθ.1] with t ht
        have hnot_lt : ¬ t < a := not_lt.mpr (by linarith)
        simp [Γ_ext, hnot_lt, not_le.mpr ht]
      have hd_eq : deriv Γ_ext θ = (-deriv u_hi θ, 0) := by
        rw [h_ev.deriv_eq]
        exact ((huhi_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.neg.prodMk
          (hasDerivAt_const θ (3 / 4 : ℝ))).deriv
      refine ⟨?_, ?_, ?_⟩
      · have hnot_lt : ¬ θ < a := not_lt.mpr (by linarith [hθ.1])
        simp only [Γ_ext, if_neg hnot_lt, if_neg (not_le.mpr hθ.1)]; linarith
      · have hnot_lt : ¬ θ < a := not_lt.mpr (by linarith [hθ.1])
        simp only [Γ_ext, if_neg hnot_lt, if_neg (not_le.mpr hθ.1)]
      · rw [hd_eq]; linarith [huhi_deriv θ hθ]

  
  
  
  obtain ⟨hCap_sm, hCap_per, hCap_bounds, hCap_shelf, hPolar_rec, hPolar_uniq⟩ :=
    part1_cap_and_polar

  have part3_right_waist_profile :
      ∀ (a b ε₀ : ℝ) (γ Γ_ext : ℝ → ℝ × ℝ),
        a < b → 0 < ε₀ →
        ContDiff ℝ (⊤ : ℕ∞) γ →
        ContDiff ℝ (⊤ : ℕ∞) Γ_ext →
        (∀ θ ∈ Set.Icc a b, Γ_ext θ = (-(γ θ).1, (γ θ).2)) →
        γ a = (-1, -3 / 4) → γ b = (-1, 3 / 4) →
        (∀ θ ∈ Set.Ioo a b,
          (γ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (γ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
        (∀ θ ∈ Set.Icc a b,
          0 < ((γ θ).1 + 1) * (deriv γ θ).2 - (γ θ).2 * (deriv γ θ).1) →
        (∀ θ ∈ Set.Ioo (a - ε₀) a,
          1 < (Γ_ext θ).1 ∧ (Γ_ext θ).2 = -3 / 4 ∧ (deriv Γ_ext θ).1 < 0) →
        (∀ θ ∈ Set.Ioo b (b + ε₀),
          1 < (Γ_ext θ).1 ∧ (Γ_ext θ).2 = 3 / 4 ∧ 0 < (deriv Γ_ext θ).1) →
        ∃ R : ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) R ∧
          (∀ φ : ℝ, R (φ + 2 * Real.pi) = R φ) ∧
          (∀ φ : ℝ, 0 < R φ ∧ R φ < 5 / 4) ∧
          (∀ φ : ℝ, Real.cos φ ≤ 0 →
            ((R φ * Real.cos φ) / (15 / 16)) ^ 16 +
              ((R φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
          (∀ φ : ℝ, 0 ≤ Real.cos φ → R φ = rbgWaistCap φ) ∧
          (∀ θ ∈ Set.Icc a b,
            (-(γ θ).1 - 1) ^ 2 + (γ θ).2 ^ 2 = R (polarAngle (-(γ θ).1 - 1, (γ θ).2)) ^ 2) ∧
          (∀ φ : ℝ, Real.cos φ ≤ 0 →
            ∃ θ ∈ Set.Icc a b,
              (1 + R φ * Real.cos φ, R φ * Real.sin φ) = (-(γ θ).1, (γ θ).2)) := by
    intro a b ε₀ γ Γ_ext hab hε₀ hγ_sm hΓ_sm hΓ_mid hγ_a hγ_b hγ_in hγ_star hΓ_lo hΓ_hi
    set I₀ : Set ℝ := Set.Ioo (a - ε₀) (b + ε₀)
    let dX : ℝ → ℝ := fun θ => (Γ_ext θ).1 - 1
    let dY : ℝ → ℝ := fun θ => (Γ_ext θ).2
    have hdX_sm : ContDiff ℝ (⊤ : ℕ∞) dX := (contDiff_fst.comp hΓ_sm).sub contDiff_const
    have hdY_sm : ContDiff ℝ (⊤ : ℕ∞) dY := contDiff_snd.comp hΓ_sm
    have hdX_hd : ∀ θ : ℝ, HasDerivAt dX (deriv Γ_ext θ).1 θ := fun θ =>
      ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := Γ_ext θ)).hasFDerivAt.comp_hasDerivAt θ
        (hΓ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).sub_const 1
    have hdY_hd : ∀ θ : ℝ, HasDerivAt dY (deriv Γ_ext θ).2 θ := fun θ =>
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := Γ_ext θ)).hasFDerivAt.comp_hasDerivAt θ
        (hΓ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt

    have hΓ_deriv_mid : ∀ θ ∈ Set.Icc a b, deriv Γ_ext θ = (-(deriv γ θ).1, (deriv γ θ).2) := by
      intro θ hθ
      let γ_flip : ℝ → ℝ × ℝ := fun t => (-(γ t).1, (γ t).2)
      have hflip_diff : Differentiable ℝ γ_flip :=
        ((contDiff_fst.comp hγ_sm).neg.prodMk (contDiff_snd.comp hγ_sm)).differentiable (by simp)
      have hu : UniqueDiffWithinAt ℝ (Set.Icc a b) θ := uniqueDiffOn_Icc hab θ hθ
      have hd1 : deriv Γ_ext θ = derivWithin Γ_ext (Set.Icc a b) θ :=
        ((hΓ_sm.contDiffAt.differentiableAt (by simp)).derivWithin hu).symm
      have hd2 : deriv γ_flip θ = derivWithin γ_flip (Set.Icc a b) θ :=
        ((hflip_diff θ).derivWithin hu).symm
      have hd_flip : deriv γ_flip θ = (-(deriv γ θ).1, (deriv γ θ).2) := by
        have h1 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := γ θ)).hasFDerivAt.comp_hasDerivAt θ
          (hγ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have h2 := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := γ θ)).hasFDerivAt.comp_hasDerivAt θ
          (hγ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        exact (h1.neg.prodMk h2).deriv
      rw [hd1, derivWithin_congr hΓ_mid (hΓ_mid θ hθ), ← hd2, hd_flip]

    have h_star : ∀ θ ∈ I₀, dX θ * (deriv Γ_ext θ).2 - dY θ * (deriv Γ_ext θ).1 < 0 := by
      intro θ hθ
      rcases lt_or_ge θ a with hlt_a | hge_a
      · have hlo := hΓ_lo θ ⟨hθ.1, hlt_a⟩
        have hev : dY =ᶠ[nhds θ] fun _ => (-3 / 4 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hθ.1 hlt_a] with t ht
          exact (hΓ_lo t ht).2.1
        have hdY0 : (deriv Γ_ext θ).2 = 0 := by
          rw [← (hdY_hd θ).deriv, hev.deriv_eq, deriv_const]
        have hdY_val : dY θ = -3 / 4 := hlo.2.1
        rw [hdY0, hdY_val]
        linarith [hlo.2.2]
      · rcases le_or_gt θ b with hle_b | hgt_b
        · have hmid := hΓ_mid θ ⟨hge_a, hle_b⟩
          have hd_mid := hΓ_deriv_mid θ ⟨hge_a, hle_b⟩
          have hdX_val : dX θ = -(γ θ).1 - 1 := by simp [dX, hmid]
          have hdY_val : dY θ = (γ θ).2 := by simp [dY, hmid]
          rw [hdX_val, hdY_val, hd_mid]
          dsimp only
          linarith [hγ_star θ ⟨hge_a, hle_b⟩]
        · have hhi := hΓ_hi θ ⟨hgt_b, hθ.2⟩
          have hev : dY =ᶠ[nhds θ] fun _ => (3 / 4 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hgt_b hθ.2] with t ht
            exact (hΓ_hi t ht).2.1
          have hdY0 : (deriv Γ_ext θ).2 = 0 := by
            rw [← (hdY_hd θ).deriv, hev.deriv_eq, deriv_const]
          have hdY_val : dY θ = 3 / 4 := hhi.2.1
          rw [hdY0, hdY_val]
          linarith [hhi.2.2]

    have h_norm_pos : ∀ θ ∈ I₀, 0 < dX θ ^ 2 + dY θ ^ 2 := by
      intro θ hθ
      by_contra hle
      have hx0 : dX θ = 0 := by nlinarith [sq_nonneg (dX θ), sq_nonneg (dY θ)]
      have hy0 : dY θ = 0 := by nlinarith [sq_nonneg (dX θ), sq_nonneg (dY θ)]
      have hs := h_star θ hθ
      rw [hx0, hy0] at hs
      linarith

    let r_ext : ℝ → ℝ := fun θ => Real.sqrt (dX θ ^ 2 + dY θ ^ 2)
    have hr_pos : ∀ θ ∈ I₀, 0 < r_ext θ := fun θ hθ => Real.sqrt_pos.mpr (h_norm_pos θ hθ)
    have hr_sm : ∀ θ ∈ I₀, ContDiffAt ℝ (⊤ : ℕ∞) r_ext θ := fun θ hθ =>
      ((hdX_sm.pow 2).add (hdY_sm.pow 2)).contDiffAt.sqrt (ne_of_gt (h_norm_pos θ hθ))

    let f₁ : ℝ → ℝ := fun θ => 3 * Real.pi / 2 - Real.arctan (dX θ / dY θ)
    let f₂ : ℝ → ℝ := fun θ => Real.pi + Real.arctan (dY θ / dX θ)
    let f₃ : ℝ → ℝ := fun θ => Real.pi / 2 - Real.arctan (dX θ / dY θ)
    let φ_lift : ℝ → ℝ := fun θ =>
      if dY θ < -1 / 4 then f₁ θ
      else if dY θ ≤ 1 / 4 then f₂ θ
      else f₃ θ

    let V₁ : Set ℝ := {θ ∈ I₀ | dY θ < -1 / 8}
    let V₂ : Set ℝ := {θ ∈ I₀ | -1 / 2 < dY θ ∧ dY θ < 1 / 2}
    let V₃ : Set ℝ := {θ ∈ I₀ | 1 / 8 < dY θ}
    have hV₁_open : IsOpen V₁ := isOpen_Ioo.inter (isOpen_lt hdY_sm.continuous continuous_const)
    have hV₂_open : IsOpen V₂ := isOpen_Ioo.inter
      ((isOpen_lt continuous_const hdY_sm.continuous).inter
        (isOpen_lt hdY_sm.continuous continuous_const))
    have hV₃_open : IsOpen V₃ := isOpen_Ioo.inter (isOpen_lt continuous_const hdY_sm.continuous)

    have hdY_a : dY a = -3 / 4 := by
      simp [dY, hΓ_mid a ⟨le_rfl, le_of_lt hab⟩, hγ_a]
    have hdY_b : dY b = 3 / 4 := by
      simp [dY, hΓ_mid b ⟨le_of_lt hab, le_rfl⟩, hγ_b]
    have hdX_a : dX a = 0 := by
      simp [dX, hΓ_mid a ⟨le_rfl, le_of_lt hab⟩, hγ_a]
    have hdX_b : dX b = 0 := by
      simp [dX, hΓ_mid b ⟨le_of_lt hab, le_rfl⟩, hγ_b]

    have hV₂_dX_neg : ∀ θ ∈ V₂, θ ∈ Set.Ioo a b ∧ dX θ < 0 := by
      rintro θ ⟨hθ_I₀, h_gt, h_lt⟩
      have ha_lt : a < θ := by
        by_contra hle
        push_neg at hle
        rcases lt_or_eq_of_le hle with hlt | rfl
        · have := (hΓ_lo θ ⟨hθ_I₀.1, hlt⟩).2.1
          change dY θ = -3 / 4 at this
          linarith
        · linarith [hdY_a]
      have hb_gt : θ < b := by
        by_contra hge
        push_neg at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith [hdY_b]
        · have := (hΓ_hi θ ⟨hgt, hθ_I₀.2⟩).2.1
          change dY θ = 3 / 4 at this
          linarith
      refine ⟨⟨ha_lt, hb_gt⟩, ?_⟩
      have hmid := hΓ_mid θ ⟨le_of_lt ha_lt, le_of_lt hb_gt⟩
      have hin := (hγ_in θ ⟨ha_lt, hb_gt⟩).1
      simp only [dX, hmid]
      linarith [hin.1]

    have hf₁_eq_f₂ : ∀ θ ∈ V₁, θ ∈ V₂ → f₁ θ = f₂ θ := by
      intro θ h₁ h₂
      have hdX_neg : dX θ < 0 := (hV₂_dX_neg θ h₂).2
      have hdY_neg : dY θ < 0 := by linarith [h₁.2]
      have hinv := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hdY_neg hdX_neg)
      rw [inv_div] at hinv
      dsimp only [f₁, f₂]
      linarith

    have hf₃_eq_f₂ : ∀ θ ∈ V₃, θ ∈ V₂ → f₃ θ = f₂ θ := by
      intro θ h₃ h₂
      have hdX_neg : dX θ < 0 := (hV₂_dX_neg θ h₂).2
      have hdY_pos : 0 < dY θ := by linarith [h₃.2]
      have hinv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hdY_pos hdX_neg)
      rw [inv_div] at hinv
      dsimp only [f₃, f₂]
      linarith

    have hφ_on_V₁ : ∀ θ ∈ V₁, φ_lift θ = f₁ θ := by
      intro θ h₁
      dsimp only [φ_lift]
      split_ifs with hc1 hc2
      · rfl
      · exact (hf₁_eq_f₂ θ h₁ ⟨h₁.1, by linarith, by linarith [h₁.2]⟩).symm
      · exfalso; linarith [h₁.2]

    have hφ_on_V₂ : ∀ θ ∈ V₂, φ_lift θ = f₂ θ := by
      intro θ h₂
      dsimp only [φ_lift]
      split_ifs with hc1 hc2
      · exact hf₁_eq_f₂ θ ⟨h₂.1, by linarith⟩ h₂
      · rfl
      · exact hf₃_eq_f₂ θ ⟨h₂.1, by linarith⟩ h₂

    have hφ_on_V₃ : ∀ θ ∈ V₃, φ_lift θ = f₃ θ := by
      intro θ h₃
      dsimp only [φ_lift]
      split_ifs with hc1 hc2
      · exfalso; linarith [h₃.2]
      · exact (hf₃_eq_f₂ θ h₃ ⟨h₃.1, by linarith [h₃.2], by linarith⟩).symm
      · rfl

    let ω_deriv : ℝ → ℝ := fun θ =>
      (dX θ * (deriv Γ_ext θ).2 - dY θ * (deriv Γ_ext θ).1) / (dX θ ^ 2 + dY θ ^ 2)

    have hφ_local :
        ∀ θ ∈ I₀,
          ContDiffAt ℝ (⊤ : ℕ∞) φ_lift θ ∧
          HasDerivAt φ_lift (ω_deriv θ) θ ∧
          (r_ext θ * Real.cos (φ_lift θ), r_ext θ * Real.sin (φ_lift θ)) = (dX θ, dY θ) := by
      intro θ hθ
      have hr_sq : r_ext θ ^ 2 = dX θ ^ 2 + dY θ ^ 2 :=
        Real.sq_sqrt (le_of_lt (h_norm_pos θ hθ))
      have hr_ne : r_ext θ ≠ 0 := ne_of_gt (hr_pos θ hθ)
      have hn_ne : dX θ ^ 2 + dY θ ^ 2 ≠ 0 := ne_of_gt (h_norm_pos θ hθ)
      by_cases h1 : dY θ < -1 / 8
      · have hV₁_mem : θ ∈ V₁ := ⟨hθ, h1⟩
        have hdY_neg : dY θ < 0 := by linarith
        have hdY_ne : dY θ ≠ 0 := ne_of_lt hdY_neg
        have hev : φ_lift =ᶠ[nhds θ] f₁ := by
          filter_upwards [hV₁_open.mem_nhds hV₁_mem] with t ht
          exact hφ_on_V₁ t ht
        have hf1_sm : ContDiffAt ℝ (⊤ : ℕ∞) f₁ θ :=
          contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp θ
            (hdX_sm.contDiffAt.div hdY_sm.contDiffAt hdY_ne))
        have hf1_hd : HasDerivAt f₁ (ω_deriv θ) θ := by
          have hq := ((hdX_hd θ).div (hdY_hd θ) hdY_ne).arctan
          have hsub := (hasDerivAt_const θ (3 * Real.pi / 2)).sub hq
          apply hsub.congr_deriv
          have h1p : 1 + (dX θ / dY θ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
          dsimp only [ω_deriv]
          simp only [Pi.div_apply]
          field_simp [hdY_ne, h1p, hn_ne]
          ring
        refine ⟨hf1_sm.congr_of_eventuallyEq hev, hf1_hd.congr_of_eventuallyEq hev, ?_⟩
        rw [hφ_on_V₁ θ hV₁_mem]
        have h_rad : Real.sqrt (1 + (dX θ / dY θ) ^ 2) = -r_ext θ / dY θ := by
          have hp : 0 ≤ -r_ext θ / dY θ := by
            have : -r_ext θ / dY θ = r_ext θ / (-dY θ) := by ring
            rw [this]
            exact div_nonneg (le_of_lt (hr_pos θ hθ)) (by linarith)
          have hsq : 1 + (dX θ / dY θ) ^ 2 = (-r_ext θ / dY θ) ^ 2 := by
            field_simp [hdY_ne]; linarith [hr_sq]
          rw [hsq, Real.sqrt_sq hp]
        have hc3 : Real.cos (f₁ θ) = -Real.sin (Real.arctan (dX θ / dY θ)) := by
          have ha : f₁ θ = (Real.pi / 2 - Real.arctan (dX θ / dY θ)) + Real.pi := by
            dsimp [f₁]; ring
          rw [ha, Real.cos_add_pi, Real.cos_pi_div_two_sub]
        have hs3 : Real.sin (f₁ θ) = -Real.cos (Real.arctan (dX θ / dY θ)) := by
          have ha : f₁ θ = (Real.pi / 2 - Real.arctan (dX θ / dY θ)) + Real.pi := by
            dsimp [f₁]; ring
          rw [ha, Real.sin_add_pi, Real.sin_pi_div_two_sub]
        rw [hc3, hs3, Real.cos_arctan, Real.sin_arctan, h_rad]
        ext <;> dsimp only <;> field_simp [hdY_ne, hr_ne]
      · by_cases h3 : 1 / 8 < dY θ
        · have hV₃_mem : θ ∈ V₃ := ⟨hθ, h3⟩
          have hdY_pos : 0 < dY θ := by linarith
          have hdY_ne : dY θ ≠ 0 := ne_of_gt hdY_pos
          have hev : φ_lift =ᶠ[nhds θ] f₃ := by
            filter_upwards [hV₃_open.mem_nhds hV₃_mem] with t ht
            exact hφ_on_V₃ t ht
          have hf3_sm : ContDiffAt ℝ (⊤ : ℕ∞) f₃ θ :=
            contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp θ
              (hdX_sm.contDiffAt.div hdY_sm.contDiffAt hdY_ne))
          have hf3_hd : HasDerivAt f₃ (ω_deriv θ) θ := by
            have hq := ((hdX_hd θ).div (hdY_hd θ) hdY_ne).arctan
            have hsub := (hasDerivAt_const θ (Real.pi / 2)).sub hq
            apply hsub.congr_deriv
            have h1p : 1 + (dX θ / dY θ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
            dsimp only [ω_deriv]
            simp only [Pi.div_apply]
            field_simp [hdY_ne, h1p, hn_ne]
            ring
          refine ⟨hf3_sm.congr_of_eventuallyEq hev, hf3_hd.congr_of_eventuallyEq hev, ?_⟩
          rw [hφ_on_V₃ θ hV₃_mem]
          have h_rad : Real.sqrt (1 + (dX θ / dY θ) ^ 2) = r_ext θ / dY θ := by
            have hp : 0 ≤ r_ext θ / dY θ :=
              div_nonneg (le_of_lt (hr_pos θ hθ)) (le_of_lt hdY_pos)
            have hsq : 1 + (dX θ / dY θ) ^ 2 = (r_ext θ / dY θ) ^ 2 := by
              field_simp [hdY_ne]; linarith [hr_sq]
            rw [hsq, Real.sqrt_sq hp]
          dsimp only [f₃]
          rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
              Real.cos_arctan, Real.sin_arctan, h_rad]
          ext <;> dsimp only <;> field_simp [hdY_ne, hr_ne]
        · have hV₂_mem : θ ∈ V₂ := ⟨hθ, by linarith, by linarith⟩
          have hdX_neg : dX θ < 0 := (hV₂_dX_neg θ hV₂_mem).2
          have hdX_ne : dX θ ≠ 0 := ne_of_lt hdX_neg
          have hev : φ_lift =ᶠ[nhds θ] f₂ := by
            filter_upwards [hV₂_open.mem_nhds hV₂_mem] with t ht
            exact hφ_on_V₂ t ht
          have hf2_sm : ContDiffAt ℝ (⊤ : ℕ∞) f₂ θ :=
            contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp θ
              (hdY_sm.contDiffAt.div hdX_sm.contDiffAt hdX_ne))
          have hf2_hd : HasDerivAt f₂ (ω_deriv θ) θ := by
            have hq := ((hdY_hd θ).div (hdX_hd θ) hdX_ne).arctan
            have hadd := (hasDerivAt_const θ Real.pi).add hq
            apply hadd.congr_deriv
            have h1p : 1 + (dY θ / dX θ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
            dsimp only [ω_deriv]
            simp only [Pi.div_apply]
            field_simp [hdX_ne, h1p, hn_ne]
            ring
          refine ⟨hf2_sm.congr_of_eventuallyEq hev, hf2_hd.congr_of_eventuallyEq hev, ?_⟩
          rw [hφ_on_V₂ θ hV₂_mem]
          have h_rad : Real.sqrt (1 + (dY θ / dX θ) ^ 2) = -r_ext θ / dX θ := by
            have hp : 0 ≤ -r_ext θ / dX θ := by
              have : -r_ext θ / dX θ = r_ext θ / (-dX θ) := by ring
              rw [this]
              exact div_nonneg (le_of_lt (hr_pos θ hθ)) (by linarith)
            have hsq : 1 + (dY θ / dX θ) ^ 2 = (-r_ext θ / dX θ) ^ 2 := by
              field_simp [hdX_ne]; linarith [hr_sq]
            rw [hsq, Real.sqrt_sq hp]
          have hc2 : Real.cos (f₂ θ) = -Real.cos (Real.arctan (dY θ / dX θ)) := by
            dsimp [f₂]; rw [add_comm, Real.cos_add_pi]
          have hs2 : Real.sin (f₂ θ) = -Real.sin (Real.arctan (dY θ / dX θ)) := by
            dsimp [f₂]; rw [add_comm, Real.sin_add_pi]
          rw [hc2, hs2, Real.cos_arctan, Real.sin_arctan, h_rad]
          ext <;> dsimp only <;> field_simp [hdX_ne, hr_ne]

    have hφ_a : φ_lift a = 3 * Real.pi / 2 := by
      have hlt : dY a < -1 / 4 := by rw [hdY_a]; norm_num
      simp [φ_lift, hlt, f₁, hdX_a, Real.arctan_zero]
    have hφ_b : φ_lift b = Real.pi / 2 := by
      have h1 : ¬ dY b < -1 / 4 := by rw [hdY_b]; norm_num
      have h2 : ¬ dY b ≤ 1 / 4 := by rw [hdY_b]; norm_num
      dsimp only [φ_lift]
      rw [if_neg h1, if_neg h2]
      simp [f₃, hdX_b, Real.arctan_zero]

    have hφ_contOn : ContinuousOn φ_lift I₀ :=
      fun θ hθ => ((hφ_local θ hθ).1.continuousAt).continuousWithinAt
    have hφ_deriv_neg : ∀ θ ∈ I₀, deriv φ_lift θ < 0 := by
      intro θ hθ
      rw [((hφ_local θ hθ).2.1).deriv]
      exact div_neg_of_neg_of_pos (h_star θ hθ) (h_norm_pos θ hθ)
    have hφ_anti : StrictAntiOn φ_lift I₀ := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hφ_contOn
      intro θ hθ
      rw [isOpen_Ioo.interior_eq] at hθ
      exact hφ_deriv_neg θ hθ

    set ε₁ : ℝ := ε₀ / 2 with hε₁_def
    have ha1_mem : a - ε₁ ∈ I₀ := ⟨by linarith, by linarith⟩
    have ha_mem : a ∈ I₀ := ⟨by linarith, by linarith⟩
    have hb_mem : b ∈ I₀ := ⟨by linarith, by linarith⟩
    have hb1_mem : b + ε₁ ∈ I₀ := ⟨by linarith, by linarith⟩
    have hφ_hi_gt : 3 * Real.pi / 2 < φ_lift (a - ε₁) := by
      rw [← hφ_a]
      exact hφ_anti ha1_mem ha_mem (by linarith)
    have hφ_lo_lt : φ_lift (b + ε₁) < Real.pi / 2 := by
      rw [← hφ_b]
      exact hφ_anti hb_mem hb1_mem (by linarith)

    set η : ℝ := min (min (φ_lift (a - ε₁) - 3 * Real.pi / 2)
        (Real.pi / 2 - φ_lift (b + ε₁))) (Real.pi / 6) with hη_def
    have hη_pos : 0 < η := by
      rw [hη_def, lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, by positivity⟩
    have hη_le_pi6 : η ≤ Real.pi / 6 := min_le_right _ _
    have hη_le_hi : η ≤ φ_lift (a - ε₁) - 3 * Real.pi / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hη_le_lo : η ≤ Real.pi / 2 - φ_lift (b + ε₁) :=
      (min_le_left _ _).trans (min_le_right _ _)

    set J : Set ℝ := Set.Ioo (Real.pi / 2 - η) (3 * Real.pi / 2 + η)
    have hJ_sub_I0_img : ∀ φ ∈ J, ∃ θ ∈ I₀, φ_lift θ = φ := by
      intro φ hφ
      have h_sub_Icc : Set.Icc ( a - ε₁ ) ( b + ε₁ ) ⊆ I₀ :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h_ivt := intermediate_value_Icc' (by linarith : a - ε₁ ≤ b + ε₁)
        (hφ_contOn.mono h_sub_Icc)
      have hφ_mem_ivt : φ ∈ Set.Icc (φ_lift (b + ε₁)) (φ_lift (a - ε₁)) :=
        ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      obtain ⟨θ, hθ_Icc, hθ_eq⟩ := h_ivt hφ_mem_ivt
      exact ⟨θ, h_sub_Icc hθ_Icc, hθ_eq⟩

    classical
    let θ_inv : ℝ → ℝ := fun φ =>
      if h : ∃ θ ∈ I₀, φ_lift θ = φ then Classical.choose h else a
    have hθ_inv_spec : ∀ φ ∈ J, θ_inv φ ∈ I₀ ∧ φ_lift (θ_inv φ) = φ := by
      intro φ hφ
      have hex := hJ_sub_I0_img φ hφ
      simp only [θ_inv, dif_pos hex]
      exact Classical.choose_spec hex
    have hθ_inv_left : ∀ θ ∈ I₀, θ_inv (φ_lift θ) = θ := by
      intro θ hθ
      have hex : ∃ t ∈ I₀, φ_lift t = φ_lift θ := ⟨θ, hθ, rfl⟩
      have hspec : Classical.choose hex ∈ I₀ ∧ φ_lift (Classical.choose hex) = φ_lift θ :=
        Classical.choose_spec hex
      simp only [θ_inv, dif_pos hex]
      exact hφ_anti.injOn hspec.1 hθ hspec.2

    have hθ_inv_sm : ∀ φ₀ ∈ J, ContDiffAt ℝ (⊤ : ℕ∞) θ_inv φ₀ := by
      intro φ₀ hφ₀
      obtain ⟨hθ₀_mem, hφ_θ₀⟩ := hθ_inv_spec φ₀ hφ₀
      set θ₀ := θ_inv φ₀
      have hbij_1d : Function.Bijective (fderiv ℝ φ_lift θ₀) := by
        set L := fderiv ℝ φ_lift θ₀
        have hc_ne : L 1 ≠ 0 := by
          have hd_eq : L 1 = deriv φ_lift θ₀ := rfl
          rw [hd_eq]
          exact ne_of_lt (hφ_deriv_neg θ₀ hθ₀_mem)
        have hlin : ∀ x : ℝ, L x = x * L 1 := by
          intro x
          calc L x = L (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
            _ = x • L 1 := L.map_smul x 1
            _ = x * L 1 := smul_eq_mul x (L 1)
        refine ⟨fun x y hxy => ?_, fun y => ⟨y / L 1, ?_⟩⟩
        · rw [hlin x, hlin y] at hxy
          exact mul_right_cancel₀ hc_ne hxy
        · rw [hlin, div_mul_cancel₀ y hc_ne]
      obtain ⟨e, hsrc, htgt, he_coe, hsymm_eq, hsymm_sm⟩ :=
        local_inv_gen φ_lift θ₀ (hφ_local θ₀ hθ₀_mem).1 hbij_1d
      rw [hφ_θ₀] at htgt hsymm_eq hsymm_sm
      apply hsymm_sm.congr_of_eventuallyEq
      have h_in_I0 : ∀ᶠ φ in nhds φ₀, e.symm φ ∈ I₀ :=
        hsymm_sm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hsymm_eq.symm ▸ hθ₀_mem))
      filter_upwards [e.open_target.mem_nhds htgt, h_in_I0] with φ hφ_tgt hφ_I0
      have he_val : φ_lift (e.symm φ) = φ := by
        rw [← he_coe]
        exact e.right_inv hφ_tgt
      calc θ_inv φ = θ_inv (φ_lift (e.symm φ)) := by rw [he_val]
        _ = e.symm φ := hθ_inv_left (e.symm φ) hφ_I0

    let R_mid : ℝ → ℝ := fun φ => r_ext (θ_inv φ)
    have hR_mid_sm : ∀ φ ∈ J, ContDiffAt ℝ (⊤ : ℕ∞) R_mid φ := fun φ hφ =>
      (hr_sm (θ_inv φ) (hθ_inv_spec φ hφ).1).comp φ (hθ_inv_sm φ hφ)

    have hR_mid_collar_lo :
        ∀ φ ∈ Set.Ioc (Real.pi / 2 - η) (Real.pi / 2), R_mid φ = rbgWaistCap φ := by
      intro φ hφ
      have hφ_J : φ ∈ J := ⟨hφ.1, by linarith [hφ.2, hη_pos, Real.pi_pos]⟩
      obtain ⟨hθ_I₀, hφ_eq⟩ := hθ_inv_spec φ hφ_J
      set θ := θ_inv φ
      have hb_le : b ≤ θ := by
        by_contra hlt
        push_neg at hlt
        have := hφ_anti hθ_I₀ hb_mem hlt
        rw [hφ_eq, hφ_b] at this
        linarith [hφ.2]
      have hdY_val : dY θ = 3 / 4 := by
        rcases eq_or_lt_of_le hb_le with h_eq_b | hgt
        · rw [← h_eq_b]; exact hdY_b
        · exact (hΓ_hi θ ⟨hgt, hθ_I₀.2⟩).2.1
      have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin φ := by
        rw [← Real.cos_pi_div_six, ← Real.cos_pi_div_two_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ.2])
          (by linarith [Real.pi_pos]) (by linarith [hφ.1, hη_le_pi6])
      have hsin_pos : 0 < Real.sin φ := by
        have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      have hsin_sq : 3 / 4 ≤ (Real.sin φ) ^ 2 := by
        have hsq3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        nlinarith [sq_nonneg (Real.sin φ - Real.sqrt 3 / 2), Real.sqrt_nonneg 3]
      have hrec := congrArg Prod.snd ((hφ_local θ hθ_I₀).2.2)
      rw [hφ_eq, hdY_val] at hrec
      dsimp only at hrec
      rw [hCap_shelf φ hsin_sq, abs_of_pos hsin_pos]
      change r_ext θ = (3 / 4) / Real.sin φ
      rw [eq_div_iff (ne_of_gt hsin_pos)]
      exact hrec

    have hR_mid_collar_hi :
        ∀ φ ∈ Set.Ico (3 * Real.pi / 2) (3 * Real.pi / 2 + η), R_mid φ = rbgWaistCap φ := by
      intro φ hφ
      have hφ_J : φ ∈ J := ⟨by linarith [hφ.1, hη_pos, Real.pi_pos], hφ.2⟩
      obtain ⟨hθ_I₀, hφ_eq⟩ := hθ_inv_spec φ hφ_J
      set θ := θ_inv φ
      have hθ_le_a : θ ≤ a := by
        by_contra hgt
        push_neg at hgt
        have := hφ_anti ha_mem hθ_I₀ hgt
        rw [hφ_eq, hφ_a] at this
        linarith [hφ.1]
      have hdY_val : dY θ = -3 / 4 := by
        rcases lt_or_eq_of_le hθ_le_a with hlt | h_eq_a
        · exact (hΓ_lo θ ⟨hθ_I₀.1, hlt⟩).2.1
        · rw [h_eq_a]; exact hdY_a
      have hsin_eq : Real.sin φ = -Real.cos (φ - 3 * Real.pi / 2) := by
        have h1 : φ - 3 * Real.pi / 2 = -(Real.pi / 2 - (φ - Real.pi)) := by ring
        have h2 : φ = (φ - Real.pi) + Real.pi := by ring
        rw [h1, Real.cos_neg, Real.cos_pi_div_two_sub]
        conv_lhs => rw [h2, Real.sin_add_pi]
      have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos (φ - 3 * Real.pi / 2) := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ.1])
          (by linarith [Real.pi_pos]) (by linarith [hφ.2, hη_le_pi6])
      have hsin_neg : Real.sin φ < 0 := by
        have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      have hsin_sq : 3 / 4 ≤ (Real.sin φ) ^ 2 := by
        have hsq3 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        nlinarith [sq_nonneg (Real.sin φ + Real.sqrt 3 / 2), Real.sqrt_nonneg 3]
      have hrec := congrArg Prod.snd ((hφ_local θ hθ_I₀).2.2)
      rw [hφ_eq, hdY_val] at hrec
      dsimp only at hrec
      rw [hCap_shelf φ hsin_sq, abs_of_neg hsin_neg]
      change r_ext θ = (3 / 4) / (-Real.sin φ)
      rw [eq_div_iff (by linarith)]
      linarith

    have hCap_2pi : ∀ φ : ℝ, ∀ k : ℤ, rbgWaistCap (φ + (k : ℝ) * (2 * Real.pi)) = rbgWaistCap φ := by
      have hstep : ∀ φ : ℝ, rbgWaistCap (φ + 2 * Real.pi) = rbgWaistCap φ := by
        intro φ
        have harg : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
        rw [harg, hCap_per (φ + Real.pi), hCap_per φ]
      intro φ k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
          push_cast at ih ⊢
          have harg : φ + ((n : ℝ) + 1) * (2 * Real.pi) =
              (φ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
          rw [harg, hstep, ih]
      | pred n ih =>
          push_cast at ih ⊢
          have hprev := hstep (φ + (-(n : ℝ) - 1) * (2 * Real.pi))
          have harg : (φ + (-(n : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
              φ + -(n : ℝ) * (2 * Real.pi) := by ring
          rw [harg, ih] at hprev
          exact hprev.symm

    let φ₀ : ℝ → ℝ := fun φ => φ - 2 * Real.pi * (Int.floor (φ / (2 * Real.pi)) : ℝ)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hφ₀_mem : ∀ φ : ℝ, φ₀ φ ∈ Set.Ico 0 (2 * Real.pi) := by
      intro φ
      constructor
      · have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (φ / (2 * Real.pi)))
        dsimp [φ₀]; linarith
      · have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
        dsimp [φ₀]; linarith
    have hφ₀_cos : ∀ φ : ℝ, Real.cos (φ₀ φ) = Real.cos φ := by
      intro φ
      have hd : φ = φ₀ φ + (Int.floor (φ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by
        dsimp [φ₀]; ring
      conv_rhs => rw [hd]
      exact (Real.cos_add_int_mul_two_pi _ _).symm
    have hφ₀_sin : ∀ φ : ℝ, Real.sin (φ₀ φ) = Real.sin φ := by
      intro φ
      have hd : φ = φ₀ φ + (Int.floor (φ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by
        dsimp [φ₀]; ring
      conv_rhs => rw [hd]
      exact (Real.sin_add_int_mul_two_pi _ _).symm
    have hφ₀_per : ∀ φ : ℝ, φ₀ (φ + 2 * Real.pi) = φ₀ φ := by
      intro φ
      have hdiv : (φ + 2 * Real.pi) / (2 * Real.pi) = φ / (2 * Real.pi) + 1 := by
        field_simp [ne_of_gt h2pi_pos]
      dsimp only [φ₀]
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    have hφ₀_eq_of_mem : ∀ (φ : ℝ) (k : ℤ),
        φ - 2 * Real.pi * (k : ℝ) ∈ Set.Ico 0 (2 * Real.pi) →
        φ₀ φ = φ - 2 * Real.pi * (k : ℝ) := by
      intro φ k hmem
      have hfl : Int.floor (φ / (2 * Real.pi)) = k := by
        rw [Int.floor_eq_iff]
        exact ⟨(le_div_iff₀ h2pi_pos).mpr (by linarith [hmem.1]),
               (div_lt_iff₀ h2pi_pos).mpr (by linarith [hmem.2])⟩
      dsimp only [φ₀]
      rw [hfl]

    have hcos_pos_outside : ∀ α ∈ Set.Ico 0 (2 * Real.pi),
        (α < Real.pi / 2 ∨ 3 * Real.pi / 2 < α) → 0 < Real.cos α := by
      rintro α ⟨hα0, hα2pi⟩ (hlt | hgt)
      · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      · have ha : α = (α - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [ha, Real.cos_add_int_mul_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hcos_neg_inside : ∀ α ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), Real.cos α < 0 := by
      rintro α ⟨h1, h2⟩
      have ha : α = (α - Real.pi) + Real.pi := by ring
      rw [ha, Real.cos_add_pi]
      linarith [Real.cos_pos_of_mem_Ioo (x := α - Real.pi) ⟨by linarith, by linarith⟩]

    let R : ℝ → ℝ := fun φ =>
      if Real.cos φ < 0 then R_mid (φ₀ φ) else rbgWaistCap φ

    have hR_eq_R_mid_of_sub_mem_J :
        ∀ (φ : ℝ) (k : ℤ), φ - 2 * Real.pi * (k : ℝ) ∈ J →
          R φ = R_mid (φ - 2 * Real.pi * (k : ℝ)) := by
      intro φ k h_in_J
      set α := φ - 2 * Real.pi * (k : ℝ)
      have hα_Ico : α ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [h_in_J.1, hη_le_pi6, Real.pi_pos],
         by linarith [h_in_J.2, hη_le_pi6, Real.pi_pos]⟩
      have hφ₀_α : φ₀ φ = α := hφ₀_eq_of_mem φ k hα_Ico
      have hcap_α : rbgWaistCap φ = rbgWaistCap α := by
        have hd : φ = α + (k : ℝ) * (2 * Real.pi) := by dsimp [α]; ring
        rw [hd, hCap_2pi]
      by_cases hcos : Real.cos φ < 0
      · simp only [R, if_pos hcos, hφ₀_α]
      · simp only [R, if_neg hcos, hcap_α]
        have hcos_α : ¬ Real.cos α < 0 := by rwa [← hφ₀_cos φ, hφ₀_α] at hcos
        have hnot_in : ¬ (Real.pi / 2 < α ∧ α < 3 * Real.pi / 2) :=
          fun h_in => hcos_α (hcos_neg_inside α h_in)
        rcases le_or_gt α (Real.pi / 2) with hle | hgt
        · exact (hR_mid_collar_lo α ⟨h_in_J.1, hle⟩).symm
        · have hge : 3 * Real.pi / 2 ≤ α := by
            by_contra hlt; exact hnot_in ⟨hgt, not_le.mp hlt⟩
          exact (hR_mid_collar_hi α ⟨hge, h_in_J.2⟩).symm

    have hR_sm : ContDiff ℝ (⊤ : ℕ∞) R := by
      rw [contDiff_iff_contDiffAt]
      intro φ_star
      rcases le_or_gt (Real.cos φ_star) 0 with hcos_le | hcos_gt
      · set k_star := Int.floor (φ_star / (2 * Real.pi))
        have hα_Ico := hφ₀_mem φ_star
        have hcos_α : Real.cos (φ₀ φ_star) ≤ 0 := by rwa [hφ₀_cos]
        have hα_Icc : φ₀ φ_star ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
          constructor
          · by_contra hlt
            linarith [hcos_pos_outside (φ₀ φ_star) hα_Ico (Or.inl (not_le.mp hlt))]
          · by_contra hgt
            linarith [hcos_pos_outside (φ₀ φ_star) hα_Ico (Or.inr (not_le.mp hgt))]
        have h_in_J : φ_star - 2 * Real.pi * (k_star : ℝ) ∈ J :=
          ⟨by linarith [hα_Icc.1, hη_pos], by linarith [hα_Icc.2, hη_pos]⟩
        have hsh : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun φ : ℝ => φ - 2 * Real.pi * (k_star : ℝ)) φ_star :=
          contDiffAt_id.sub contDiffAt_const
        have hsm_shift : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun φ => R_mid (φ - 2 * Real.pi * (k_star : ℝ))) φ_star :=
          ContDiffAt.comp (g := R_mid) φ_star (hR_mid_sm _ h_in_J) hsh
        apply hsm_shift.congr_of_eventuallyEq
        have hopen : IsOpen {φ : ℝ | φ - 2 * Real.pi * (k_star : ℝ) ∈ J} :=
          isOpen_Ioo.preimage (continuous_id.sub continuous_const)
        filter_upwards [hopen.mem_nhds h_in_J] with φ hφ_J
        exact hR_eq_R_mid_of_sub_mem_J φ k_star hφ_J
      · apply hCap_sm.contDiffAt.congr_of_eventuallyEq
        have hopen : IsOpen {φ : ℝ | 0 < Real.cos φ} :=
          isOpen_lt continuous_const Real.continuous_cos
        filter_upwards [hopen.mem_nhds hcos_gt] with φ (hφ_pos : 0 < Real.cos φ)
        simp [R, not_lt.mpr (le_of_lt hφ_pos)]

    have hR_per : ∀ φ : ℝ, R (φ + 2 * Real.pi) = R φ := by
      intro φ
      have hcos : Real.cos (φ + 2 * Real.pi) = Real.cos φ := by
        have := Real.cos_add_int_mul_two_pi φ 1
        simpa using this
      have hcap : rbgWaistCap (φ + 2 * Real.pi) = rbgWaistCap φ := by
        simpa using hCap_2pi φ 1
      dsimp only [R]
      rw [hcos, hφ₀_per, hcap]

    have h_cos_nonpos_witness :
        ∀ φ : ℝ, Real.cos φ ≤ 0 →
          ∃ θ ∈ Set.Icc a b,
            R φ = r_ext θ ∧
            R φ * Real.cos φ = -(γ θ).1 - 1 ∧
            R φ * Real.sin φ = (γ θ).2 := by
      intro φ hcos_le
      set k := Int.floor (φ / (2 * Real.pi))
      have hα_Ico := hφ₀_mem φ
      have hcos_α : Real.cos (φ₀ φ) ≤ 0 := by rwa [hφ₀_cos]
      have hα_Icc : φ₀ φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
        constructor
        · by_contra hlt
          linarith [hcos_pos_outside (φ₀ φ) hα_Ico (Or.inl (not_le.mp hlt))]
        · by_contra hgt
          linarith [hcos_pos_outside (φ₀ φ) hα_Ico (Or.inr (not_le.mp hgt))]
      have hα_J : φ₀ φ ∈ J := ⟨by linarith [hα_Icc.1, hη_pos], by linarith [hα_Icc.2, hη_pos]⟩
      have hR_eq : R φ = R_mid (φ₀ φ) := hR_eq_R_mid_of_sub_mem_J φ k hα_J
      obtain ⟨hθ_I₀, hφ_θ⟩ := hθ_inv_spec (φ₀ φ) hα_J
      set θ := θ_inv (φ₀ φ)
      have hθ_Icc : θ ∈ Set.Icc a b := by
        constructor
        · by_contra hlt
          have := hφ_anti hθ_I₀ ha_mem (not_le.mp hlt)
          rw [hφ_θ, hφ_a] at this
          linarith [hα_Icc.2]
        · by_contra hgt
          have := hφ_anti hb_mem hθ_I₀ (not_le.mp hgt)
          rw [hφ_θ, hφ_b] at this
          linarith [hα_Icc.1]
      have hrec := (hφ_local θ hθ_I₀).2.2
      rw [hφ_θ, hφ₀_cos, hφ₀_sin] at hrec
      have hrec1 : r_ext θ * Real.cos φ = dX θ := congrArg Prod.fst hrec
      have hrec2 : r_ext θ * Real.sin φ = dY θ := congrArg Prod.snd hrec
      have hmid := hΓ_mid θ hθ_Icc
      refine ⟨θ, hθ_Icc, hR_eq, ?_, ?_⟩
      · rw [hR_eq]
        change r_ext θ * Real.cos φ = -(γ θ).1 - 1
        rw [hrec1]
        simp [dX, hmid]
      · rw [hR_eq]
        change r_ext θ * Real.sin φ = (γ θ).2
        rw [hrec2]
        simp [dY, hmid]

    have hdXY_bounds_Icc : ∀ θ ∈ Set.Icc a b,
        (-(γ θ).1 - 1) ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) ∧
        (γ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro θ ⟨ha_le, hb_le⟩
      rcases eq_or_lt_of_le ha_le with rfl | ha_lt
      · rw [hγ_a]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      · rcases eq_or_lt_of_le hb_le with rfl | hb_gt
        · rw [hγ_b]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
        · obtain ⟨h1, h2⟩ := hγ_in θ ⟨ha_lt, hb_gt⟩
          exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, h2⟩

    have hR_bounds : ∀ φ : ℝ, 0 < R φ ∧ R φ < 5 / 4 := by
      intro φ
      rcases le_or_gt (Real.cos φ) 0 with hcos_le | hcos_gt
      · obtain ⟨θ, hθ_Icc, hR_eq, _, _⟩ := h_cos_nonpos_witness φ hcos_le
        have hθ_I₀ : θ ∈ I₀ := ⟨by linarith [hθ_Icc.1], by linarith [hθ_Icc.2]⟩
        rw [hR_eq]
        refine ⟨hr_pos θ hθ_I₀, ?_⟩
        obtain ⟨hx_b, hy_b⟩ := hdXY_bounds_Icc θ hθ_Icc
        have hmid := hΓ_mid θ hθ_Icc
        have hdX_eq : dX θ = -(γ θ).1 - 1 := by simp [dX, hmid]
        have hdY_eq : dY θ = (γ θ).2 := by simp [dY, hmid]
        have hr_sq : r_ext θ ^ 2 = dX θ ^ 2 + dY θ ^ 2 :=
          Real.sq_sqrt (le_of_lt (h_norm_pos θ hθ_I₀))
        have hr_lt_sq : r_ext θ ^ 2 < (5 / 4 : ℝ) ^ 2 := by
          rw [hr_sq, hdX_eq, hdY_eq]
          nlinarith [hx_b.1, hx_b.2, hy_b.1, hy_b.2]
        nlinarith [hr_pos θ hθ_I₀]
      · have hR_cap : R φ = rbgWaistCap φ := by
          simp [R, not_lt.mpr (le_of_lt hcos_gt)]
        rw [hR_cap]
        exact hCap_bounds φ

    have hR_super :
        ∀ φ : ℝ, Real.cos φ ≤ 0 →
          ((R φ * Real.cos φ) / (15 / 16)) ^ 16 +
            ((R φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4 := by
      intro φ hcos_le
      obtain ⟨θ, hθ_Icc, _, hrcos, hrsin⟩ := h_cos_nonpos_witness φ hcos_le
      obtain ⟨hx_b, hy_b⟩ := hdXY_bounds_Icc θ hθ_Icc
      rw [hrcos, hrsin]
      set u := (-(γ θ).1 - 1) / (15 / 16)
      set v := (γ θ).2 / (98 / 128)
      have hu_sq : u ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
        dsimp only [u]; nlinarith [hx_b.1, hx_b.2]
      have hv_sq : v ^ 2 ≤ (48 / 49 : ℝ) ^ 2 := by
        dsimp only [v]; nlinarith [hy_b.1, hy_b.2]
      have hu16 : u ^ 16 ≤ (4 / 5 : ℝ) ^ 16 := by
        calc u ^ 16 = (u ^ 2) ^ 8 := by ring
          _ ≤ ((4 / 5 : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (sq_nonneg u) hu_sq 8
          _ = (4 / 5 : ℝ) ^ 16 := by ring
      have hv16 : v ^ 16 ≤ (48 / 49 : ℝ) ^ 16 := by
        calc v ^ 16 = (v ^ 2) ^ 8 := by ring
          _ ≤ ((48 / 49 : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (sq_nonneg v) hv_sq 8
          _ = (48 / 49 : ℝ) ^ 16 := by ring
      have hnum : (4 / 5 : ℝ) ^ 16 + (48 / 49 : ℝ) ^ 16 < 3 / 4 := by norm_num
      linarith

    have hR_cap_on_pos : ∀ φ : ℝ, 0 ≤ Real.cos φ → R φ = rbgWaistCap φ := by
      intro φ hcos
      simp [R, not_lt.mpr hcos]

    have hR_curve_id :
        ∀ θ ∈ Set.Icc a b,
          (-(γ θ).1 - 1) ^ 2 + (γ θ).2 ^ 2 = R (polarAngle (-(γ θ).1 - 1, (γ θ).2)) ^ 2 := by
      intro θ hθ_Icc
      have hθ_I₀ : θ ∈ I₀ := ⟨by linarith [hθ_Icc.1], by linarith [hθ_Icc.2]⟩
      have hmid := hΓ_mid θ hθ_Icc
      have hdX_eq : dX θ = -(γ θ).1 - 1 := by simp [dX, hmid]
      have hdY_eq : dY θ = (γ θ).2 := by simp [dY, hmid]
      set z : ℝ × ℝ := (-(γ θ).1 - 1, (γ θ).2)
      have hz_eq : z = (dX θ, dY θ) := Prod.ext hdX_eq.symm hdY_eq.symm
      have hz_ne : z ≠ (0, 0) := by
        intro hz0
        rw [hz0] at hz_eq
        have hx0 : dX θ = 0 := (congrArg Prod.fst hz_eq).symm
        have hy0 : dY θ = 0 := (congrArg Prod.snd hz_eq).symm
        have hn := h_norm_pos θ hθ_I₀
        rw [hx0, hy0] at hn
        norm_num at hn
      have hrec : (r_ext θ * Real.cos (φ_lift θ), r_ext θ * Real.sin (φ_lift θ)) = z := by
        rw [hz_eq]
        exact (hφ_local θ hθ_I₀).2.2
      obtain ⟨k, hk⟩ := hPolar_uniq z hz_ne (r_ext θ) (φ_lift θ) (hr_pos θ hθ_I₀) hrec
      have hφ_Icc : φ_lift θ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
        constructor
        · rw [← hφ_b]
          rcases eq_or_lt_of_le hθ_Icc.2 with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hφ_anti hθ_I₀ hb_mem hlt)
        · rw [← hφ_a]
          rcases eq_or_lt_of_le hθ_Icc.1 with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hφ_anti ha_mem hθ_I₀ hlt)
      have hsub_eq : polarAngle z - 2 * Real.pi * (k : ℝ) = φ_lift θ := by linarith
      have hφ_J : polarAngle z - 2 * Real.pi * (k : ℝ) ∈ J := by
        rw [hsub_eq]
        exact ⟨by linarith [hφ_Icc.1, hη_pos], by linarith [hφ_Icc.2, hη_pos]⟩
      have hR_val : R (polarAngle z) = r_ext θ := by
        rw [hR_eq_R_mid_of_sub_mem_J (polarAngle z) k hφ_J, hsub_eq]
        change r_ext (θ_inv (φ_lift θ)) = r_ext θ
        rw [hθ_inv_left θ hθ_I₀]
      rw [hR_val]
      calc (-(γ θ).1 - 1) ^ 2 + (γ θ).2 ^ 2 = dX θ ^ 2 + dY θ ^ 2 := by rw [hdX_eq, hdY_eq]
        _ = r_ext θ ^ 2 := (Real.sq_sqrt (le_of_lt (h_norm_pos θ hθ_I₀))).symm

    have hR_surj :
        ∀ φ : ℝ, Real.cos φ ≤ 0 →
          ∃ θ ∈ Set.Icc a b,
            (1 + R φ * Real.cos φ, R φ * Real.sin φ) = (-(γ θ).1, (γ θ).2) := by
      intro φ hcos_le
      obtain ⟨θ, hθ_Icc, _, hrcos, hrsin⟩ := h_cos_nonpos_witness φ hcos_le
      refine ⟨θ, hθ_Icc, ?_⟩
      ext <;> dsimp only
      · linarith
      · exact hrsin

    exact ⟨R, hR_sm, hR_per, hR_bounds, hR_super, hR_cap_on_pos, hR_curve_id, hR_surj⟩

  
  
  
  intro K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ hW
  rcases hW with ⟨hε, hβ_sm, _, hβ_det, hδ₁_pos, _, hδ₂_pos, _,
    hθ_b_pos, hθ_bc, hθ_cd, hθ_d_lt,
    hσ₁_sm, hσ₂_sm, hσ₁_deriv, hσ₁_0, hσ₁_b, hσ₂_deriv, hσ₂_c, hσ₂_d,
    hγ₁_sm, hγ₂_sm, _, _, hγ₁_b, hγ₁_c, hγ₂_d, hγ₂_2pi,
    hγ₁_in, hγ₂_in, hγ₁_star, hγ₂_star,
    hT₁, hT₂, hT_sum, _, _, _, _, _,
    hτ₁_box, _, hτ₂_box, _, hτ_sum_ov⟩

  have hβ_bij : ∀ p ∈ openBandBox3, Function.Bijective (fderiv ℝ β_box p) :=
    fun p hp => det3_bijective (fderiv ℝ β_box p) (hβ_det p hp)

  let c_3D : ℝ → R3 := fun θ => τ_sum (θ, (0, 0))
  have hc_sm : ContDiff ℝ (⊤ : ℕ∞) c_3D :=
    hT_sum.1.comp (contDiff_id.prodMk contDiff_const)
  have hw0 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2
    norm_num
  obtain ⟨hov_0b, hov_bc, hov_cd, hov_d2pi⟩ := hτ_sum_ov (0, 0) hw0

  obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ := Metric.continuousAt_iff.mp
    (hσ₁_sm.continuous.continuousAt (x := θ_b)) ((1 / 2) * δ₁) (by positivity)
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := Metric.continuousAt_iff.mp
    (hσ₂_sm.continuous.continuousAt (x := θ_c)) ((1 / 2) * δ₂) (by positivity)
  obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp
    (hσ₂_sm.continuous.continuousAt (x := θ_d)) ((1 / 2) * δ₂) (by positivity)
  obtain ⟨δ_d, hδ_d_pos, hδ_d⟩ := Metric.continuousAt_iff.mp
    (hσ₁_sm.continuous.continuousAt (x := 0)) ((1 / 2) * δ₁) (by positivity)

  set δ_geom := min (min θ_b (θ_c - θ_b)) (min (θ_d - θ_c) (2 * Real.pi - θ_d)) with hδ_geom_def
  have hδ_geom_pos : 0 < δ_geom :=
    lt_min (lt_min hθ_b_pos (by linarith)) (lt_min (by linarith) (by linarith))
  set δ_all := min δ_geom (min (min δ_a δ_b) (min δ_c δ_d)) with hδ_all_def
  have hδ_all_pos : 0 < δ_all :=
    lt_min hδ_geom_pos (lt_min (lt_min hδ_a_pos hδ_b_pos) (lt_min hδ_c_pos hδ_d_pos))
  set ε₀ := (1 / 2) * δ_all with hε₀_def
  have hε₀_pos : 0 < ε₀ := by linarith
  have hε₀_lt_all : ε₀ < δ_all := by linarith
  have hε₀_lt_geom : ε₀ < δ_geom := lt_of_lt_of_le hε₀_lt_all (min_le_left _ _)
  have hε₀_b : ε₀ < θ_b := lt_of_lt_of_le hε₀_lt_geom ((min_le_left _ _).trans (min_le_left _ _))
  have hε₀_cd : ε₀ < θ_d - θ_c := lt_of_lt_of_le hε₀_lt_geom ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀_a_lt : ε₀ < δ_a := lt_of_lt_of_le hε₀_lt_all
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε₀_b_lt : ε₀ < δ_b := lt_of_lt_of_le hε₀_lt_all
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε₀_c_lt : ε₀ < δ_c := lt_of_lt_of_le hε₀_lt_all
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀_d_lt : ε₀ < δ_d := lt_of_lt_of_le hε₀_lt_all
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

  let u_lo1 : ℝ → ℝ := fun θ => (σ₁ θ - 2 * Real.pi) / δ₁
  let u_hi1 : ℝ → ℝ := fun θ => -σ₂ θ / δ₂
  have hulo1_sm : ContDiff ℝ (⊤ : ℕ∞) u_lo1 := (hσ₁_sm.sub contDiff_const).div_const δ₁
  have huhi1_sm : ContDiff ℝ (⊤ : ℕ∞) u_hi1 := hσ₂_sm.neg.div_const δ₂
  have hulo1_a : u_lo1 θ_b = -1 := by
    simp only [u_lo1, hσ₁_b]; field_simp [ne_of_gt hδ₁_pos]; ring
  have huhi1_b : u_hi1 θ_c = -1 := by
    simp only [u_hi1, hσ₂_c]; field_simp [ne_of_gt hδ₂_pos]
  have hulo1_deriv : ∀ θ ∈ Set.Ioo (θ_b - ε₀) θ_b, 0 < deriv u_lo1 θ := by
    intro θ hθ
    have hd : HasDerivAt u_lo1 (deriv σ₁ θ / δ₁) θ :=
      (((hσ₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.sub_const (2 * Real.pi)).div_const δ₁)
    rw [hd.deriv]
    exact div_pos (hσ₁_deriv θ ⟨by linarith [hθ.1, hε₀_b], le_of_lt hθ.2⟩) hδ₁_pos
  have huhi1_deriv : ∀ θ ∈ Set.Ioo θ_c (θ_c + ε₀), deriv u_hi1 θ < 0 := by
    intro θ hθ
    have hd : HasDerivAt u_hi1 (-deriv σ₂ θ / δ₂) θ :=
      ((hσ₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.neg.div_const δ₂)
    rw [hd.deriv]
    have hp : 0 < deriv σ₂ θ := hσ₂_deriv θ ⟨le_of_lt hθ.1, by linarith [hθ.2, hε₀_cd]⟩
    exact div_neg_of_neg_of_pos (by linarith) hδ₂_pos
  have hc_lo1 : ∀ θ ∈ Set.Ioc (θ_b - ε₀) θ_b, c_3D θ = β_box (u_lo1 θ, (-3 / 4, 0)) := by
    intro θ hθ
    have hdist : dist θ θ_b < δ_a := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hθ.2])]
      linarith [hθ.1, hε₀_a_lt]
    have hσ_near := hδ_a hdist
    rw [Real.dist_eq, hσ₁_b, abs_lt] at hσ_near
    have h_mem_box : σ₁ θ - 2 * Real.pi ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁) :=
      ⟨by linarith, by linarith⟩
    have hc1 : c_3D θ = τ₁ (σ₁ θ, (0, 0)) := by
      simpa [c_3D] using hov_0b θ ⟨by linarith [hθ.1, hε₀_b], hθ.2⟩
    have hper : τ₁ (σ₁ θ, (0, 0)) = τ₁ (σ₁ θ - 2 * Real.pi, (0, 0)) := by
      have harg : (σ₁ θ - 2 * Real.pi) + 2 * Real.pi = σ₁ θ := by ring
      rw [← harg, hT₁.2.1]
      ring_nf
    rw [hc1, hper, hτ₁_box (σ₁ θ - 2 * Real.pi) h_mem_box (0, 0) hw0]
    simp [u_lo1]
  have hc_mid1 : ∀ θ ∈ Set.Icc θ_b θ_c, c_3D θ = β_box ((γ₁ θ).1, ((γ₁ θ).2, 0)) := by
    intro θ hθ
    simpa [c_3D] using hov_bc θ hθ
  have hc_hi1 : ∀ θ ∈ Set.Ico θ_c (θ_c + ε₀), c_3D θ = β_box (u_hi1 θ, (3 / 4, 0)) := by
    intro θ hθ
    have hdist : dist θ θ_c < δ_b := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.2, hε₀_b_lt]
    have hσ_near := hδ_b hdist
    rw [Real.dist_eq, hσ₂_c, abs_lt] at hσ_near
    have h_mem_box : σ₂ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂) :=
      ⟨by linarith, by linarith⟩
    have hc1 : c_3D θ = τ₂ (ε * σ₂ θ, (1 / 4, 0)) := by
      simpa [c_3D] using hov_cd θ ⟨hθ.1, by linarith [hθ.2, hε₀_cd]⟩
    rw [hc1]
    have hbox := hτ₂_box (σ₂ θ) h_mem_box (0, 0) hw0
    simp only [mul_zero, add_zero, sub_zero] at hbox
    rw [hbox]

  obtain ⟨Γ_R_ext, hΓR_sm, hΓR_mid, hΓR_lo, hΓR_hi⟩ :=
    shelf_extend_right_waist β_box c_3D θ_b θ_c ε₀ u_lo1 u_hi1 γ₁
      hβ_sm hβ_bij hc_sm hθ_bc hε₀_pos hulo1_sm huhi1_sm hulo1_a huhi1_b
      hulo1_deriv huhi1_deriv hc_lo1 hc_mid1 hc_hi1 hγ₁_sm hγ₁_b hγ₁_c

  let ι_clm : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
    (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hι_apply : ∀ p : ℝ × (ℝ × ℝ), ι_clm p = (-p.1, (-p.2.1, p.2.2)) := fun _ => rfl
  have hι_bij : Function.Bijective ι_clm :=
    Function.Involutive.bijective (fun p => by ext <;> simp [hι_apply])
  let β_rot : ℝ × (ℝ × ℝ) → R3 := fun p => β_box (ι_clm p)
  have hβ_rot_sm : ContDiff ℝ (⊤ : ℕ∞) β_rot := hβ_sm.comp ι_clm.contDiff
  have hβ_rot_bij : ∀ p ∈ openBandBox3, Function.Bijective (fderiv ℝ β_rot p) := by
    intro p hp
    have hι_mem : ι_clm p ∈ openBandBox3 := by
      simp only [openBandBox3, Set.mem_prod, Set.mem_Ioo, hι_apply] at hp ⊢
      exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
        ⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩, hp.2.2⟩
    have hfd : HasFDerivAt β_rot ((fderiv ℝ β_box (ι_clm p)).comp ι_clm) p :=
      (hβ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp p ι_clm.hasFDerivAt
    rw [hfd.fderiv]
    exact (hβ_bij (ι_clm p) hι_mem).comp hι_bij

  let γ₂_neg : ℝ → ℝ × ℝ := fun θ => -γ₂ θ
  have hγ₂_neg_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂_neg := hγ₂_sm.neg
  have hγ₂_neg_a : γ₂_neg θ_d = (-1, -3 / 4) := by
    ext <;> simp [γ₂_neg, hγ₂_d] <;> ring
  have hγ₂_neg_b : γ₂_neg (2 * Real.pi) = (-1, 3 / 4) := by
    ext <;> simp [γ₂_neg, hγ₂_2pi] <;> ring
  have hγ₂_neg_in : ∀ θ ∈ Set.Ioo θ_d (2 * Real.pi),
      (γ₂_neg θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
      (γ₂_neg θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hγ₂_in θ hθ
    exact ⟨⟨by dsimp [γ₂_neg]; linarith [h1.2], by dsimp [γ₂_neg]; linarith [h1.1]⟩,
      ⟨by dsimp [γ₂_neg]; linarith [h2.2], by dsimp [γ₂_neg]; linarith [h2.1]⟩⟩
  have hγ₂_neg_star : ∀ θ ∈ Set.Icc θ_d (2 * Real.pi),
      0 < ((γ₂_neg θ).1 + 1) * (deriv γ₂_neg θ).2 - (γ₂_neg θ).2 * (deriv γ₂_neg θ).1 := by
    intro θ hθ
    have hd : deriv γ₂_neg θ = -deriv γ₂ θ :=
      (hγ₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.neg.deriv
    rw [hd]
    dsimp [γ₂_neg]
    linarith [hγ₂_star θ hθ]

  let u_lo2 : ℝ → ℝ := fun θ => (σ₂ θ - 2 * Real.pi) / δ₂
  let u_hi2 : ℝ → ℝ := fun θ => -σ₁ (θ - 2 * Real.pi) / δ₁
  have hulo2_sm : ContDiff ℝ (⊤ : ℕ∞) u_lo2 := (hσ₂_sm.sub contDiff_const).div_const δ₂
  have huhi2_sm : ContDiff ℝ (⊤ : ℕ∞) u_hi2 :=
    (hσ₁_sm.comp (contDiff_id.sub contDiff_const)).neg.div_const δ₁
  have hulo2_a : u_lo2 θ_d = -1 := by
    simp only [u_lo2, hσ₂_d]; field_simp [ne_of_gt hδ₂_pos]; ring
  have huhi2_b : u_hi2 (2 * Real.pi) = -1 := by
    simp only [u_hi2, sub_self, hσ₁_0]; field_simp [ne_of_gt hδ₁_pos]
  have hulo2_deriv : ∀ θ ∈ Set.Ioo (θ_d - ε₀) θ_d, 0 < deriv u_lo2 θ := by
    intro θ hθ
    have hd : HasDerivAt u_lo2 (deriv σ₂ θ / δ₂) θ :=
      (((hσ₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.sub_const (2 * Real.pi)).div_const δ₂)
    rw [hd.deriv]
    exact div_pos (hσ₂_deriv θ ⟨by linarith [hθ.1, hε₀_cd], le_of_lt hθ.2⟩) hδ₂_pos
  have huhi2_deriv : ∀ θ ∈ Set.Ioo (2 * Real.pi) (2 * Real.pi + ε₀), deriv u_hi2 θ < 0 := by
    intro θ hθ
    have hcomp : HasDerivAt (fun t => σ₁ (t - 2 * Real.pi)) (deriv σ₁ (θ - 2 * Real.pi)) θ := by
      have hc := (hσ₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).sub_const (2 * Real.pi))
      simpa [Function.comp_def] using hc
    have hd : HasDerivAt u_hi2 (-deriv σ₁ (θ - 2 * Real.pi) / δ₁) θ :=
      hcomp.neg.div_const δ₁
    rw [hd.deriv]
    have hp : 0 < deriv σ₁ (θ - 2 * Real.pi) :=
      hσ₁_deriv (θ - 2 * Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2, hε₀_b]⟩
    exact div_neg_of_neg_of_pos (by linarith) hδ₁_pos

  have hc_lo2 : ∀ θ ∈ Set.Ioc (θ_d - ε₀) θ_d, c_3D θ = β_rot (u_lo2 θ, (-3 / 4, 0)) := by
    intro θ hθ
    have hdist : dist θ θ_d < δ_c := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hθ.2])]
      linarith [hθ.1, hε₀_c_lt]
    have hσ_near := hδ_c hdist
    rw [Real.dist_eq, hσ₂_d, abs_lt] at hσ_near
    have h_mem_box : σ₂ θ - 2 * Real.pi ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂) :=
      ⟨by linarith, by linarith⟩
    have hc1 : c_3D θ = τ₂ (ε * σ₂ θ, (1 / 4, 0)) := by
      simpa [c_3D] using hov_cd θ ⟨by linarith [hθ.1, hε₀_cd], hθ.2⟩
    have hper : τ₂ (ε * σ₂ θ, (1 / 4, 0)) = τ₂ (ε * (σ₂ θ - 2 * Real.pi), (1 / 4, 0)) := by
      rcases hε with rfl | rfl
      · have harg : 1 * (σ₂ θ - 2 * Real.pi) + 2 * Real.pi = 1 * σ₂ θ := by ring
        rw [← harg, hT₂.2.1]
      · have harg : (-1) * (σ₂ θ - 2 * Real.pi) = (-1) * σ₂ θ + 2 * Real.pi := by ring
        rw [harg, hT₂.2.1]
    rw [hc1, hper]
    have hbox := hτ₂_box (σ₂ θ - 2 * Real.pi) h_mem_box (0, 0) hw0
    simp only [mul_zero, add_zero, sub_zero] at hbox
    rw [hbox]
    dsimp only [β_rot, u_lo2]
    rw [hι_apply]
    congr 1
    ext <;> dsimp only <;> ring
  have hc_mid2 : ∀ θ ∈ Set.Icc θ_d (2 * Real.pi),
      c_3D θ = β_rot ((γ₂_neg θ).1, ((γ₂_neg θ).2, 0)) := by
    intro θ hθ
    have := hov_d2pi θ hθ
    simpa [c_3D, β_rot, hι_apply, γ₂_neg] using this
  have hc_hi2 : ∀ θ ∈ Set.Ico (2 * Real.pi) (2 * Real.pi + ε₀),
      c_3D θ = β_rot (u_hi2 θ, (3 / 4, 0)) := by
    intro θ hθ
    have hdist : dist (θ - 2 * Real.pi) 0 < δ_d := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.2, hε₀_d_lt]
    have hσ_near := hδ_d hdist
    rw [Real.dist_eq, hσ₁_0, abs_lt] at hσ_near
    have h_mem_box : σ₁ (θ - 2 * Real.pi) ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁) :=
      ⟨by linarith, by linarith⟩
    have hc_per : c_3D θ = c_3D (θ - 2 * Real.pi) := by
      have harg : (θ - 2 * Real.pi) + 2 * Real.pi = θ := by ring
      dsimp only [c_3D]
      rw [← harg, hT_sum.2.1]
      ring_nf
    have hc1 : c_3D (θ - 2 * Real.pi) = τ₁ (σ₁ (θ - 2 * Real.pi), (0, 0)) := by
      simpa [c_3D] using hov_0b (θ - 2 * Real.pi)
        ⟨by linarith [hθ.1], by linarith [hθ.2, hε₀_b]⟩
    rw [hc_per, hc1, hτ₁_box (σ₁ (θ - 2 * Real.pi)) h_mem_box (0, 0) hw0]
    dsimp only [β_rot, u_hi2]
    rw [hι_apply]
    congr 1
    ext <;> dsimp only <;> ring

  obtain ⟨Γ_L_rot, hΓL_sm, hΓL_mid, hΓL_lo, hΓL_hi⟩ :=
    shelf_extend_right_waist β_rot c_3D θ_d (2 * Real.pi) ε₀ u_lo2 u_hi2 γ₂_neg
      hβ_rot_sm hβ_rot_bij hc_sm hθ_d_lt hε₀_pos hulo2_sm huhi2_sm hulo2_a huhi2_b
      hulo2_deriv huhi2_deriv hc_lo2 hc_mid2 hc_hi2 hγ₂_neg_sm hγ₂_neg_a hγ₂_neg_b

  obtain ⟨R_R, hRR_sm, hRR_per, hRR_bounds, hRR_super, hRR_cap, hRR_curve, hRR_surj⟩ :=
    part3_right_waist_profile θ_b θ_c ε₀ γ₁ Γ_R_ext
      hθ_bc hε₀_pos hγ₁_sm hΓR_sm hΓR_mid hγ₁_b hγ₁_c hγ₁_in hγ₁_star hΓR_lo hΓR_hi

  obtain ⟨R_tilde, hRt_sm, hRt_per, hRt_bounds, hRt_super, hRt_cap, hRt_curve, hRt_surj⟩ :=
    part3_right_waist_profile θ_d (2 * Real.pi) ε₀ γ₂_neg Γ_L_rot
      hθ_d_lt hε₀_pos hγ₂_neg_sm hΓL_sm hΓL_mid hγ₂_neg_a hγ₂_neg_b
      hγ₂_neg_in hγ₂_neg_star hΓL_lo hΓL_hi

  have hRt_int_per : ∀ (m : ℤ) (φ : ℝ), R_tilde (φ + (m : ℝ) * (2 * Real.pi)) = R_tilde φ := by
    intro m φ
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
        push_cast at ih ⊢
        have harg : φ + ((n : ℝ) + 1) * (2 * Real.pi) =
            (φ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
        rw [harg, hRt_per, ih]
    | pred n ih =>
        push_cast at ih ⊢
        have hprev := hRt_per (φ + (-(n : ℝ) - 1) * (2 * Real.pi))
        have harg : (φ + (-(n : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
            φ + -(n : ℝ) * (2 * Real.pi) := by ring
        rw [harg, ih] at hprev
        exact hprev.symm

  let R_L : ℝ → ℝ := fun φ => R_tilde (φ + Real.pi)
  refine ⟨R_R, R_L, hRR_sm, hRR_per, hRR_bounds,
    hRt_sm.comp (contDiff_id.add contDiff_const), ?_, ?_,
    hRR_super, hRR_cap, ?_, ?_, hRR_curve, hRR_surj, ?_, ?_⟩
  · intro φ
    dsimp only [R_L]
    have harg : (φ + 2 * Real.pi) + Real.pi = (φ + Real.pi) + 2 * Real.pi := by ring
    rw [harg, hRt_per]
  · intro φ
    exact hRt_bounds (φ + Real.pi)
  · intro φ hcos
    have hcos_pi : Real.cos (φ + Real.pi) ≤ 0 := by rw [Real.cos_add_pi]; linarith
    have hsup := hRt_super (φ + Real.pi) hcos_pi
    rw [Real.cos_add_pi, Real.sin_add_pi] at hsup
    dsimp only [R_L]
    have heq1 : ((R_tilde (φ + Real.pi) * Real.cos φ) / (15 / 16)) ^ 16 =
        ((R_tilde (φ + Real.pi) * (-Real.cos φ)) / (15 / 16)) ^ 16 := by ring
    have heq2 : ((R_tilde (φ + Real.pi) * Real.sin φ) / (98 / 128)) ^ 16 =
        ((R_tilde (φ + Real.pi) * (-Real.sin φ)) / (98 / 128)) ^ 16 := by ring
    rw [heq1, heq2]
    exact hsup
  · intro φ hcos
    have hcos_pi : 0 ≤ Real.cos (φ + Real.pi) := by rw [Real.cos_add_pi]; linarith
    dsimp only [R_L]
    rw [hRt_cap (φ + Real.pi) hcos_pi, hCap_per]
  · intro θ hθ
    set z : ℝ × ℝ := (-(γ₂_neg θ).1 - 1, (γ₂_neg θ).2)
    set w : ℝ × ℝ := (-(γ₂ θ).1 + 1, (γ₂ θ).2)
    have hw_eq : w = (-z.1, -z.2) := by
      ext <;> dsimp [w, z, γ₂_neg] <;> ring
    have hz_ne : z ≠ (0, 0) := by
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · intro hz0
        have := congrArg Prod.snd hz0
        dsimp [z] at this
        rw [hγ₂_neg_a] at this
        norm_num at this
      · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
        · intro hz0
          have := congrArg Prod.snd hz0
          dsimp [z] at this
          rw [hγ₂_neg_b] at this
          norm_num at this
        · intro hz0
          have := congrArg Prod.fst hz0
          dsimp [z, γ₂_neg] at this
          have hin := (hγ₂_in θ ⟨hgt, hlt⟩).1
          linarith [hin.2]
    have hw_ne : w ≠ (0, 0) := by
      intro hw0
      apply hz_ne
      rw [hw0] at hw_eq
      ext
      · linarith [congrArg Prod.fst hw_eq]
      · linarith [congrArg Prod.snd hw_eq]
    have hrz_pos : 0 < polarRadius z := by
      unfold polarRadius
      apply Real.sqrt_pos.mpr
      by_contra hle
      have hx0 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have hy0 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact hz_ne (Prod.ext hx0 hy0)
    have hrec_z := hPolar_rec z
    have hrec_w :
        (polarRadius z * Real.cos (polarAngle z + Real.pi),
         polarRadius z * Real.sin (polarAngle z + Real.pi)) = w := by
      rw [Real.cos_add_pi, Real.sin_add_pi, hw_eq]
      ext <;> dsimp only
      · linarith [congrArg Prod.fst hrec_z]
      · linarith [congrArg Prod.snd hrec_z]
    obtain ⟨k, hk⟩ :=
      hPolar_uniq w hw_ne (polarRadius z) (polarAngle z + Real.pi) hrz_pos hrec_w
    have hshift : polarAngle w + Real.pi = polarAngle z + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    have hRL_eq : R_L (polarAngle w) = R_tilde (polarAngle z) := by
      dsimp only [R_L]
      rw [hshift, hRt_int_per]
    rw [hRL_eq, ← hRt_curve θ hθ]
    dsimp only [z, w, γ₂_neg]
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  · intro φ hcos
    have hcos_pi : Real.cos (φ + Real.pi) ≤ 0 := by rw [Real.cos_add_pi]; linarith
    obtain ⟨θ, hθ, h_eq⟩ := hRt_surj (φ + Real.pi) hcos_pi
    rw [Real.cos_add_pi, Real.sin_add_pi] at h_eq
    refine ⟨θ, hθ, ?_⟩
    ext <;> dsimp only [R_L]
    · have h1 := congrArg Prod.fst h_eq
      simp only [γ₂_neg, Prod.fst_neg, Prod.snd_neg] at h1
      linarith
    · have h2 := congrArg Prod.snd h_eq
      simp only [γ₂_neg, Prod.fst_neg, Prod.snd_neg] at h2
      linarith

