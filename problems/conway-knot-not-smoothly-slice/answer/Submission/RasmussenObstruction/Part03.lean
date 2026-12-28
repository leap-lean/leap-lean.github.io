import ChallengeDeps
import Mathlib
import Submission.Shared.Part06
import Submission.RasmussenObstruction.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem smooth_slice_to_locally_flat_pl_disk (Ktilde : Knot) (D : PlanarDiagram)
    (hProj : ProjectsDirectlyTo Ktilde D)
    (hSlice : Ktilde.SmoothlySlice) :
    ∃ (R : ℕ) (X : ℕ → R3 × ℝ), IsLocallyFlatPLSliceDisk D R X :=
by
  have hCol : HasVerticalCollarSliceDisk Ktilde :=
    vertical_collar_of_smoothly_slice Ktilde hSlice
  obtain ⟨Δ, δ₁, Crits, ρ, hMorse⟩ :=
    morse_critical_plane_slice_disk Ktilde hCol
  obtain ⟨M₁, M₂, c_imm, c_xy, r_loc, m_far, c_grad, c_det,
    hM₁_ge, hM₂_ge, hc_imm_pos, hc_xy_pos, hr_loc_pos, _hr_loc_le_qtr, _hr_loc_le_ρ,
    hr_loc_M₂, hm_far_pos, hc_grad_pos, hc_det_pos,
    hΔ_fderiv_ub, hΔ_lip_taylor, hΔ_imm_lb, hΔ_far, hΔ_grad, hΔ_crit_xy⟩ :=
    morse_disk_uniform_bounds Ktilde Δ δ₁ Crits ρ hMorse
  rcases hMorse with ⟨hδ₁_pos, hδ₁_lt, hρ_pos, hΔ_smooth, _hΔ_inj, _hΔ_imm, hΔ_int_pos,
    hΔ_collar, hCrits_ball, _hGrad_raw, _hDet_raw⟩
  obtain ⟨R_col, _hR_col, hCollar⟩ :=
    collar_polygon_projects_to_diagram Ktilde D hProj

  have hM₁_pos : 0 < M₁ := by linarith only [hM₁_ge]
  have hM₂_pos : 0 < M₂ := by linarith only [hM₂_ge]
  obtain ⟨c₀, hc₀_pos, hc₀_le_imm, hc₀_le_xy, hr_loc_M₂_c₀⟩ :
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c_imm ∧ c₀ ≤ c_xy ∧ M₂ * (2 * r_loc) ≤ c₀ / 128 :=
    ⟨min c_imm c_xy, lt_min hc_imm_pos hc_xy_pos, min_le_left _ _, min_le_right _ _, hr_loc_M₂⟩
  obtain ⟨m_det, hm_det_pos, hm_det_le1, hm_det_le2⟩ :
      ∃ m_det : ℝ, 0 < m_det ∧ m_det ≤ M₁ / 2 ∧ m_det ≤ c_det / (48 * M₁) :=
    ⟨min (M₁ / 2) (c_det / (48 * M₁)),
     lt_min (by linarith only [hM₁_pos]) (div_pos hc_det_pos (by positivity)),
     min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c_det', hc_det'_pos, hc_det'_def⟩ :
      ∃ c_det' : ℝ, 0 < c_det' ∧ c_det' = c_grad * c_imm / 2 :=
    ⟨c_grad * c_imm / 2, by positivity, rfl⟩
  obtain ⟨m_det', hm_det'_pos, hm_det'_le1, hm_det'_le2⟩ :
      ∃ m_det' : ℝ, 0 < m_det' ∧ m_det' ≤ M₁ ∧ m_det' ≤ c_det' / (96 * M₁) :=
    ⟨min M₁ (c_det' / (96 * M₁)),
     lt_min hM₁_pos (div_pos hc_det'_pos (by positivity)),
     min_le_left _ _, min_le_right _ _⟩

  have h_pr_nonneg : ∀ z : ℝ × ℝ, 0 ≤ polarRadius z := fun _ => Real.sqrt_nonneg _
  have h_pr_sq : ∀ z : ℝ × ℝ, (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    fun z => Real.sq_sqrt (by positivity)
  have h_pr_zero : polarRadius (0 : ℝ × ℝ) = 0 := by
    unfold polarRadius
    simp
  have h_pr_neg : ∀ z : ℝ × ℝ, polarRadius (-z) = polarRadius z := by
    intro z
    unfold polarRadius
    simp
  have h_pr_sub_comm : ∀ a b : ℝ × ℝ, polarRadius (a - b) = polarRadius (b - a) := by
    intro a b
    rw [← h_pr_neg (a - b), neg_sub]
  have h_pr_smul : ∀ (a : ℝ) (z : ℝ × ℝ), 0 ≤ a → polarRadius (a • z) = a * polarRadius z := by
    intro a z ha
    unfold polarRadius
    have h_eq : (a • z).1 ^ 2 + (a • z).2 ^ 2 = a ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h_eq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have h_pr_add : ∀ a b : ℝ × ℝ, polarRadius (a + b) ≤ polarRadius a + polarRadius b := by
    intro a b
    have ha0 : 0 ≤ polarRadius a := h_pr_nonneg a
    have hb0 : 0 ≤ polarRadius b := h_pr_nonneg b
    rw [polarRadius, Real.sqrt_le_iff]
    refine ⟨by linarith only [ha0, hb0], ?_⟩
    have h_cs_sq : (a.1 * b.1 + a.2 * b.2) ^ 2 ≤ (polarRadius a * polarRadius b) ^ 2 := by
      rw [mul_pow, h_pr_sq a, h_pr_sq b]
      have h_id : (a.1 ^ 2 + a.2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) - (a.1 * b.1 + a.2 * b.2) ^ 2 =
          (a.1 * b.2 - a.2 * b.1) ^ 2 := by ring
      have h_nn : 0 ≤ (a.1 * b.2 - a.2 * b.1) ^ 2 := sq_nonneg _
      linarith only [h_id, h_nn]
    have h_cs : a.1 * b.1 + a.2 * b.2 ≤ polarRadius a * polarRadius b := by
      by_contra hlt
      push_neg at hlt
      have h_prod_nonneg : 0 ≤ polarRadius a * polarRadius b := mul_nonneg ha0 hb0
      have hsq_lt : (polarRadius a * polarRadius b) ^ 2 < (a.1 * b.1 + a.2 * b.2) ^ 2 :=
        pow_lt_pow_left₀ hlt h_prod_nonneg two_ne_zero
      linarith only [h_cs_sq, hsq_lt]
    have h_lhs : (a + b).1 ^ 2 + (a + b).2 ^ 2 =
        (a.1 ^ 2 + a.2 ^ 2) + (b.1 ^ 2 + b.2 ^ 2) + 2 * (a.1 * b.1 + a.2 * b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    have h_rhs : (polarRadius a + polarRadius b) ^ 2 =
        (polarRadius a) ^ 2 + (polarRadius b) ^ 2 + 2 * (polarRadius a * polarRadius b) := by ring
    rw [h_lhs, h_rhs, h_pr_sq a, h_pr_sq b]
    linarith only [h_cs]
  have h_norm_le_pr : ∀ z : ℝ × ℝ, ‖z‖ ≤ polarRadius z := by
    intro z
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    have h0 := h_pr_nonneg z
    have hsq := h_pr_sq z
    constructor
    · by_contra hlt
      push_neg at hlt
      have hs : (polarRadius z) ^ 2 < |z.1| ^ 2 := pow_lt_pow_left₀ hlt h0 two_ne_zero
      rw [sq_abs] at hs
      have hnn : 0 ≤ z.2 ^ 2 := sq_nonneg z.2
      linarith only [hsq, hs, hnn]
    · by_contra hlt
      push_neg at hlt
      have hs : (polarRadius z) ^ 2 < |z.2| ^ 2 := pow_lt_pow_left₀ hlt h0 two_ne_zero
      rw [sq_abs] at hs
      have hnn : 0 ≤ z.1 ^ 2 := sq_nonneg z.1
      linarith only [hsq, hs, hnn]
  have h_pr_projXY_le : ∀ v : R3, polarRadius (projXY v) ≤ ‖v‖ := by
    intro v
    rw [polarRadius, Real.sqrt_le_iff]
    refine ⟨norm_nonneg v, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h2 : 0 ≤ (v.ofLp 2) ^ 2 := sq_nonneg _
    change (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 ≤ (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 + (v.ofLp 2) ^ 2
    linarith only [h2]
  have h_projXY_add : ∀ u v : R3, projXY (u + v) = projXY u + projXY v := by
    intro u v
    apply Prod.ext <;> rfl
  have h_projXY_sub : ∀ u v : R3, projXY (u - v) = projXY u - projXY v := by
    intro u v
    apply Prod.ext <;> rfl
  have h_projXY_smul : ∀ (a : ℝ) (u : R3), projXY (a • u) = a • projXY u := by
    intro a u
    apply Prod.ext <;> rfl
  obtain ⟨ι_xy, hι_normSq4, hι_norm_le⟩ :
      ∃ ι_xy : (ℝ × ℝ) →L[ℝ] (R3 × ℝ),
        (∀ z : ℝ × ℝ, normSq4 (ι_xy z) = z.1 ^ 2 + z.2 ^ 2) ∧
        (∀ z : ℝ × ℝ, ‖ι_xy z‖ ≤ polarRadius z) := by
    let ι_r3 : (ℝ × ℝ) →L[ℝ] R3 :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi (fun i : Fin 3 =>
          if i.val = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ
          else if i.val = 1 then ContinuousLinearMap.snd ℝ ℝ ℝ
          else 0))
    let ι_xy : (ℝ × ℝ) →L[ℝ] (R3 × ℝ) :=
      ContinuousLinearMap.prod ι_r3 (0 : (ℝ × ℝ) →L[ℝ] ℝ)
    have hι_r3_sq : ∀ z : ℝ × ℝ, ‖(ι_xy z).1‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      intro z
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change z.1 ^ 2 + z.2 ^ 2 + (0 : ℝ) ^ 2 = z.1 ^ 2 + z.2 ^ 2
      ring
    refine ⟨ι_xy, ?_, ?_⟩
    · intro z
      unfold normSq4
      rw [hι_r3_sq z]
      change z.1 ^ 2 + z.2 ^ 2 + (0 : ℝ) ^ 2 = z.1 ^ 2 + z.2 ^ 2
      ring
    · intro z
      rw [Prod.norm_def, max_le_iff]
      constructor
      · by_contra hlt
        push_neg at hlt
        have hs : (polarRadius z) ^ 2 < ‖(ι_xy z).1‖ ^ 2 :=
          pow_lt_pow_left₀ hlt (h_pr_nonneg z) two_ne_zero
        have h1 := hι_r3_sq z
        have h2 := h_pr_sq z
        linarith only [hs, h1, h2]
      · change ‖(0 : ℝ)‖ ≤ polarRadius z
        simpa using h_pr_nonneg z
  have hΔ_diff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ Δ z :=
    fun z => (hΔ_smooth.differentiable (by simp)) z
  have hfderiv_snd : ∀ (z d : ℝ × ℝ),
      (fderiv ℝ (Prod.snd ∘ Δ) z (1, 0)) * d.1 + (fderiv ℝ (Prod.snd ∘ Δ) z (0, 1)) * d.2 =
        (fderiv ℝ Δ z d).2 := by
    intro z d
    let π₂ : (R3 × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ R3 ℝ
    have hcomp : fderiv ℝ (Prod.snd ∘ Δ) z = π₂.comp (fderiv ℝ Δ z) := by
      change fderiv ℝ (⇑π₂ ∘ Δ) z = π₂.comp (fderiv ℝ Δ z)
      rw [fderiv_comp z π₂.differentiableAt (hΔ_diff z), π₂.fderiv]
    have hd_decomp : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have happ := DFunLike.congr_fun hcomp d
    have hlin : fderiv ℝ (Prod.snd ∘ Δ) z d =
        d.1 * fderiv ℝ (Prod.snd ∘ Δ) z (1, 0) + d.2 * fderiv ℝ (Prod.snd ∘ Δ) z (0, 1) := by
      conv_lhs => rw [hd_decomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [happ] at hlin
    change (fderiv ℝ Δ z d).2 = _ at hlin
    linarith only [hlin]
  have hfderiv_xy : ∀ (z d : ℝ × ℝ),
      fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z d = projXY (fderiv ℝ Δ z d).1 := by
    intro z d
    let π_xy : (R3 × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearMap.prod
        ((inscribedProjR3 0).comp (ContinuousLinearMap.fst ℝ R3 ℝ))
        ((inscribedProjR3 1).comp (ContinuousLinearMap.fst ℝ R3 ℝ))
    have hcomp_fn : (projXY ∘ Prod.fst ∘ Δ) = (⇑π_xy ∘ Δ) := by
      funext w
      rfl
    rw [hcomp_fn, fderiv_comp z π_xy.differentiableAt (hΔ_diff z), π_xy.fderiv]
    rfl

  obtain ⟨R, hR2, hR_col_le, hR_pos, hR_ne,
      hB_δ₁, hB_rloc, hB_ρ, hB_far, hB_c₀, hB_grad, hB_det, hB_det'⟩ :
      ∃ R : ℕ, 2 ≤ R ∧ R_col ≤ R ∧ (0 : ℝ) < (R : ℝ) ∧ (R : ℝ) ≠ 0 ∧
        4 / δ₁ < (R : ℝ) ∧ 6 / r_loc < (R : ℝ) ∧ 8 / ρ < (R : ℝ) ∧
        16 * M₁ / m_far < (R : ℝ) ∧ 512 * M₂ / c₀ < (R : ℝ) ∧
        64 * M₂ / c_grad < (R : ℝ) ∧ 4 * M₂ / m_det < (R : ℝ) ∧
        16 * M₂ / m_det' < (R : ℝ) := by
    let B_thr : ℝ :=
      max 2 (max (4 / δ₁) (max (6 / r_loc) (max (8 / ρ)
        (max (16 * M₁ / m_far) (max (512 * M₂ / c₀)
          (max (64 * M₂ / c_grad) (max (4 * M₂ / m_det) (16 * M₂ / m_det'))))))))
    obtain ⟨R_sec, hR_sec_gt⟩ := exists_nat_gt B_thr
    have h2_lt_Rsec : (2 : ℝ) < (R_sec : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hR_sec_gt
    have hR_sec_ge2 : 2 ≤ R_sec := by
      have h : (2 : ℕ) < R_sec := by exact_mod_cast h2_lt_Rsec
      omega
    let R₀ : ℕ := max R_sec R_col
    have hR_ge : R_sec ≤ R₀ := le_max_left R_sec R_col
    have hR_col_le : R_col ≤ R₀ := le_max_right R_sec R_col
    have hR2 : 2 ≤ R₀ := le_trans hR_sec_ge2 hR_ge
    have hR_ge_real : (R_sec : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR_ge
    have hB_lt_R : B_thr < (R₀ : ℝ) := lt_of_lt_of_le hR_sec_gt hR_ge_real
    have h2_lt_R : (2 : ℝ) < (R₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB_lt_R
    have hR_pos : (0 : ℝ) < (R₀ : ℝ) := by linarith only [h2_lt_R]
    have hB1 := lt_of_le_of_lt (le_max_right _ _) hB_lt_R
    have hB2 := lt_of_le_of_lt (le_max_right _ _) hB1
    have hB3 := lt_of_le_of_lt (le_max_right _ _) hB2
    have hB4 := lt_of_le_of_lt (le_max_right _ _) hB3
    have hB5 := lt_of_le_of_lt (le_max_right _ _) hB4
    have hB6 := lt_of_le_of_lt (le_max_right _ _) hB5
    have hB7 := lt_of_le_of_lt (le_max_right _ _) hB6
    exact ⟨R₀, hR2, hR_col_le, hR_pos, ne_of_gt hR_pos,
      lt_of_le_of_lt (le_max_left _ _) hB1,
      lt_of_le_of_lt (le_max_left _ _) hB2,
      lt_of_le_of_lt (le_max_left _ _) hB3,
      lt_of_le_of_lt (le_max_left _ _) hB4,
      lt_of_le_of_lt (le_max_left _ _) hB5,
      lt_of_le_of_lt (le_max_left _ _) hB6,
      lt_of_le_of_lt (le_max_left _ _) hB7,
      lt_of_le_of_lt (le_max_right _ _) hB7⟩

  obtain ⟨θ₀, hCollarθ⟩ := hCollar R hR_col_le
  have hMesh : HexPolarMeshSpec R θ₀ := hex_polar_mesh_geometry R θ₀ hR2
  have ⟨hLink_bounds, hDet2_pert⟩ := hex_polar_link_and_det2_bounds R θ₀ hR2 hMesh
  have ⟨hM_int, _hM_bdy, hM_ringR, hM_ringRm1, hM_tri, _hM_conv, hM_sub, _hM_uniq, hM_sign⟩ :=
    hMesh
  have h_ringR_eq_int : hexPolarRingStart R = hexPolarNumIntVerts R := by
    obtain ⟨d, rfl⟩ : ∃ d, R = d + 2 := ⟨R - 2, by omega⟩
    have hd1 : d + 2 - 1 = d + 1 := by omega
    have hne : d + 2 ≠ 0 := by omega
    simp only [hexPolarRingStart, hexPolarNumIntVerts, hne, ↓reduceIte, hd1]
    ring
  have h_verts_eq : hexPolarNumVerts R = hexPolarRingStart R + 6 * R := by
    obtain ⟨d, rfl⟩ : ∃ d, R = d + 2 := ⟨R - 2, by omega⟩
    rw [h_ringR_eq_int]
    simp only [hexPolarNumVerts, hexPolarNumIntVerts]
    change 1 + 3 * (d + 2) * (d + 3) = (1 + 3 * (d + 2) * (d + 1)) + 6 * (d + 2)
    ring
  have h_int_eq_ringRm1 : hexPolarNumIntVerts R = hexPolarRingStart (R - 1) + 6 * (R - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, R = d + 2 := ⟨R - 2, by omega⟩
    simp only [hexPolarNumIntVerts, hexPolarRingStart]
    have hd1 : d + 2 - 1 = d + 1 := by omega
    have hd2 : d + 1 - 1 = d := by omega
    rw [hd1]
    simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte, hd2]
    ring

  let P : ℕ → ℝ × ℝ := hexPolarPoint R θ₀
  let X₀ : ℕ → R3 × ℝ := fun u => Δ (P u)
  obtain ⟨δ_gp, hδ_gp_pos, hδ_le_R3, hδ_le_far, hδ_le_c₀, hδ_le_grad,
      hδ_le_M₁, hδ_le_det, hδ_le_det'⟩ :
      ∃ δ_gp : ℝ, 0 < δ_gp ∧
        δ_gp ≤ 1 / ((R : ℝ) ^ 3) ∧
        δ_gp ≤ m_far / 8 ∧
        δ_gp ≤ c₀ / (256 * (R : ℝ)) ∧
        δ_gp ≤ c_grad / (32 * (R : ℝ)) ∧
        δ_gp ≤ M₁ / (4 * (R : ℝ)) ∧
        δ_gp ≤ c_det / (96 * M₁ * (R : ℝ)) ∧
        δ_gp ≤ m_det' / (4 * (R : ℝ)) := by
    let δ₀ : ℝ :=
      min (1 / ((R : ℝ) ^ 3))
        (min (m_far / 8)
          (min (c₀ / (256 * (R : ℝ)))
            (min (c_grad / (32 * (R : ℝ)))
              (min (M₁ / (4 * (R : ℝ)))
                (min (c_det / (96 * M₁ * (R : ℝ))) (m_det' / (4 * (R : ℝ))))))))
    have hpos : 0 < δ₀ := by
      refine lt_min (div_pos one_pos (pow_pos hR_pos 3)) ?_
      refine lt_min (by positivity) ?_
      refine lt_min (div_pos hc₀_pos (by positivity)) ?_
      refine lt_min (div_pos hc_grad_pos (by positivity)) ?_
      refine lt_min (div_pos hM₁_pos (by positivity)) ?_
      exact lt_min (div_pos hc_det_pos (by positivity)) (div_pos hm_det'_pos (by positivity))
    have hr1 := min_le_right (1 / ((R : ℝ) ^ 3))
      (min (m_far / 8)
        (min (c₀ / (256 * (R : ℝ)))
          (min (c_grad / (32 * (R : ℝ)))
            (min (M₁ / (4 * (R : ℝ)))
              (min (c_det / (96 * M₁ * (R : ℝ))) (m_det' / (4 * (R : ℝ))))))))
    have hr2 := le_trans hr1 (min_le_right _ _)
    have hr3 := le_trans hr2 (min_le_right _ _)
    have hr4 := le_trans hr3 (min_le_right _ _)
    have hr5 := le_trans hr4 (min_le_right _ _)
    exact ⟨δ₀, hpos,
      min_le_left _ _,
      le_trans hr1 (min_le_left _ _),
      le_trans hr2 (min_le_left _ _),
      le_trans hr3 (min_le_left _ _),
      le_trans hr4 (min_le_left _ _),
      le_trans hr5 (min_le_left _ _),
      le_trans hr5 (min_le_right _ _)⟩

  have hX₀_ringR : ∀ m < 6 * R,
      X₀ (hexPolarRingStart R + m) =
        (Ktilde.curve (θ₀ + 2 * Real.pi * (m : ℝ) / (6 * (R : ℝ))), 0) := by
    intro m hm
    dsimp [X₀, P]
    rw [hM_ringR m hm]
    have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - δ₁) (3 / 2) := ⟨by linarith only [hδ₁_pos], by norm_num⟩
    have hcol := hΔ_collar 1 h1_mem (θ₀ + 2 * Real.pi * (m : ℝ) / (6 * (R : ℝ)))
    simpa using hcol
  have h1_div_R_lt_δ₁ : 1 / (R : ℝ) < δ₁ := by
    have h1 : 4 < (R : ℝ) * δ₁ := (div_lt_iff₀ hδ₁_pos).mp hB_δ₁
    rw [div_lt_iff₀ hR_pos]
    linarith only [h1]
  have hrR_eq : ((R - 1 : ℕ) : ℝ) / (R : ℝ) = 1 - 1 / (R : ℝ) := by
    have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ R)
    rw [hcast, sub_div, div_self hR_ne]
  have hX₀_ringRm1 : ∀ k < 6 * (R - 1),
      X₀ (hexPolarRingStart (R - 1) + k) =
        (Ktilde.curve (θ₀ + 2 * Real.pi * (k : ℝ) / (6 * ((R - 1 : ℕ) : ℝ))), 1 / (R : ℝ)) := by
    intro k hk
    dsimp [X₀, P]
    rw [hM_ringRm1 k hk]
    let rR : ℝ := ((R - 1 : ℕ) : ℝ) / (R : ℝ)
    have hrR_mem : rR ∈ Set.Ioo (1 - δ₁) (3 / 2) := by
      change 1 - δ₁ < ((R - 1 : ℕ) : ℝ) / (R : ℝ) ∧ ((R - 1 : ℕ) : ℝ) / (R : ℝ) < 3 / 2
      rw [hrR_eq]
      have h_pos_inv : 0 < 1 / (R : ℝ) := div_pos one_pos hR_pos
      exact ⟨by linarith only [h1_div_R_lt_δ₁], by linarith only [h_pos_inv]⟩
    have hcol := hΔ_collar rR hrR_mem
      (θ₀ + 2 * Real.pi * (k : ℝ) / (6 * ((R - 1 : ℕ) : ℝ)))
    have h1_sub : 1 - rR = 1 / (R : ℝ) := by
      change 1 - ((R - 1 : ℕ) : ℝ) / (R : ℝ) = 1 / (R : ℝ)
      rw [hrR_eq]
      ring
    rw [h1_sub] at hcol
    exact hcol
  obtain ⟨X, hX_dist, hX_bdy_eq, hX_ringRm1_fst, hX_int_pos, hX_int_dist, hX_remote⟩ :=
    two_step_gp_nudge R X₀ δ_gp hR2 hδ_gp_pos
      (fun w hw_lo hw_hi => by
        have hm : w - hexPolarRingStart R < 6 * R := by omega
        have hw_eq : w = hexPolarRingStart R + (w - hexPolarRingStart R) := by omega
        rw [hw_eq, hX₀_ringR _ hm])
      (fun v hv => hΔ_int_pos (P v) (hM_int v hv))
      (fun t ht => ⟨(hM_tri t ht).1, (hM_tri t ht).2.1, (hM_tri t ht).2.2.1⟩)

  have hRingCollar : IsCollarRingSample Ktilde R θ₀ X := by
    constructor
    · intro m hm
      have hw_lo : hexPolarNumIntVerts R ≤ hexPolarRingStart R + m := by omega
      have hw_hi : hexPolarRingStart R + m < hexPolarNumVerts R := by omega
      dsimp only
      rw [hX_bdy_eq (hexPolarRingStart R + m) hw_lo hw_hi, hX₀_ringR m hm]
      exact ⟨rfl, rfl⟩
    · intro k hk
      have hv_lo : hexPolarRingStart (R - 1) ≤ hexPolarRingStart (R - 1) + k := by omega
      have hv_hi : hexPolarRingStart (R - 1) + k < hexPolarNumIntVerts R := by omega
      have hv_lt_V : hexPolarRingStart (R - 1) + k < hexPolarNumVerts R := by omega
      dsimp only
      have hcol := hX₀_ringRm1 k hk
      constructor
      · rw [hX_ringRm1_fst (hexPolarRingStart (R - 1) + k) hv_lo hv_hi, hcol]
      · have h_snd_eq : (X₀ (hexPolarRingStart (R - 1) + k)).2 = 1 / (R : ℝ) := by
          rw [hcol]
        rw [← h_snd_eq]
        calc |(X (hexPolarRingStart (R - 1) + k)).2 - (X₀ (hexPolarRingStart (R - 1) + k)).2|
            = |(X (hexPolarRingStart (R - 1) + k) - X₀ (hexPolarRingStart (R - 1) + k)).2| := rfl
          _ ≤ ‖X (hexPolarRingStart (R - 1) + k) - X₀ (hexPolarRingStart (R - 1) + k)‖ :=
              Real.norm_eq_abs _ ▸ norm_snd_le _
          _ ≤ δ_gp := hX_dist _ hv_lt_V
          _ ≤ 1 / ((R : ℝ) ^ 3) := hδ_le_R3
  obtain ⟨η₁, hη₁_pos, hPoly⟩ := hCollarθ X hRingCollar
  have h_fin_min : ∀ m : ℕ, (∀ v < m + 1, 0 < (X v).2) →
      ∃ c : ℝ, 0 < c ∧ ∀ v < m + 1, c < (X v).2 := by
    intro m
    induction m with
    | zero =>
        intro hpos
        have h0 : 0 < (X 0).2 := hpos 0 (by omega)
        refine ⟨(X 0).2 / 2, by linarith only [h0], ?_⟩
        intro v hv
        have hv0 : v = 0 := by omega
        subst hv0
        linarith only [h0]
    | succ m ih =>
        intro hpos
        obtain ⟨c, hc_pos, hc_lt⟩ := ih (fun v hv => hpos v (by omega))
        have hm1 : 0 < (X (m + 1)).2 := hpos (m + 1) (by omega)
        refine ⟨min c ((X (m + 1)).2 / 2), lt_min hc_pos (by linarith only [hm1]), ?_⟩
        intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · exact lt_of_le_of_lt (min_le_left _ _) (hc_lt v hlt)
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith only [hm1])
  have hV_eq : hexPolarNumIntVerts R = 3 * R * (R - 1) + 1 := by
    unfold hexPolarNumIntVerts
    omega
  obtain ⟨c_min, hc_pos, hc_lt⟩ := h_fin_min (3 * R * (R - 1)) (by
    intro v hv
    exact hX_int_pos v (by omega))
  let η₀ : ℝ := min η₁ c_min

  have hDom_mem_disk2 : ∀ t ∈ hexPolarTriangles R, ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
      plEvalDom P t w ∈ disk2 := by
    intro t ht w hw
    exact hM_sub ⟨t, ht, w, hw, rfl⟩
  have hVert_mem_disk2 : ∀ t ∈ hexPolarTriangles R,
      P t.1 ∈ disk2 ∧ P t.2.1 ∈ disk2 ∧ P t.2.2 ∈ disk2 := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · have hw : IsBarycentric3 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        unfold IsBarycentric3; norm_num
      have h := hDom_mem_disk2 t ht (1, 0, 0) hw
      simpa [plEvalDom] using h
    · have hw : IsBarycentric3 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
        unfold IsBarycentric3; norm_num
      have h := hDom_mem_disk2 t ht (0, 1, 0) hw
      simpa [plEvalDom] using h
    · have hw : IsBarycentric3 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        unfold IsBarycentric3; norm_num
      have h := hDom_mem_disk2 t ht (0, 0, 1) hw
      simpa [plEvalDom] using h
  have hVert_pr_sub : ∀ t ∈ hexPolarTriangles R,
      ∀ u ∈ [t.1, t.2.1, t.2.2], ∀ v ∈ [t.1, t.2.1, t.2.2],
        polarRadius (P u - P v) ≤ 2 / (R : ℝ) := by
    intro t ht u hu v hv
    have ⟨_, _, _, _, he12, he23, he31, _⟩ := hM_tri t ht
    have h0_le : 0 ≤ 2 / (R : ℝ) := div_nonneg (by norm_num) (le_of_lt hR_pos)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rw [sub_self, h_pr_zero]; exact h0_le
    · rw [h_pr_sub_comm]; exact he12
    · exact he31
    · exact he12
    · rw [sub_self, h_pr_zero]; exact h0_le
    · rw [h_pr_sub_comm]; exact he23
    · rw [h_pr_sub_comm]; exact he31
    · exact he23
    · rw [sub_self, h_pr_zero]; exact h0_le
  have hEvalDom_pr_sub_vert : ∀ t ∈ hexPolarTriangles R,
      ∀ v ∈ [t.1, t.2.1, t.2.2], ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        polarRadius (plEvalDom P t w - P v) ≤ 2 / (R : ℝ) := by
    intro t ht v hv w hw
    rcases hw with ⟨hw1, hw2, hw3, hwsum⟩
    have h_decomp : plEvalDom P t w - P v =
        w.1 • (P t.1 - P v) + w.2.1 • (P t.2.1 - P v) + w.2.2 • (P t.2.2 - P v) := by
      calc plEvalDom P t w - P v
          = plEvalDom P t w - (w.1 + w.2.1 + w.2.2) • P v := by rw [hwsum, one_smul]
        _ = w.1 • (P t.1 - P v) + w.2.1 • (P t.2.1 - P v) + w.2.2 • (P t.2.2 - P v) := by
            unfold plEvalDom
            simp only [add_smul, smul_sub]
            abel
    rw [h_decomp]
    have h1 : polarRadius (w.1 • (P t.1 - P v) + w.2.1 • (P t.2.1 - P v) + w.2.2 • (P t.2.2 - P v)) ≤
        polarRadius (w.1 • (P t.1 - P v)) + polarRadius (w.2.1 • (P t.2.1 - P v)) +
        polarRadius (w.2.2 • (P t.2.2 - P v)) :=
      le_trans (h_pr_add _ _) (add_le_add (h_pr_add _ _) le_rfl)
    rw [h_pr_smul w.1 _ hw1, h_pr_smul w.2.1 _ hw2, h_pr_smul w.2.2 _ hw3] at h1
    have d1 := hVert_pr_sub t ht t.1 (by simp) v hv
    have d2 := hVert_pr_sub t ht t.2.1 (by simp) v hv
    have d3 := hVert_pr_sub t ht t.2.2 (by simp) v hv
    have m1 : w.1 * polarRadius (P t.1 - P v) ≤ w.1 * (2 / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left d1 hw1
    have m2 : w.2.1 * polarRadius (P t.2.1 - P v) ≤ w.2.1 * (2 / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left d2 hw2
    have m3 : w.2.2 * polarRadius (P t.2.2 - P v) ≤ w.2.2 * (2 / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left d3 hw3
    have hsum_c : w.1 * (2 / (R : ℝ)) + w.2.1 * (2 / (R : ℝ)) + w.2.2 * (2 / (R : ℝ)) =
        2 / (R : ℝ) := by
      calc w.1 * (2 / (R : ℝ)) + w.2.1 * (2 / (R : ℝ)) + w.2.2 * (2 / (R : ℝ))
          = (w.1 + w.2.1 + w.2.2) * (2 / (R : ℝ)) := by ring
        _ = 2 / (R : ℝ) := by rw [hwsum, one_mul]
    linarith only [h1, m1, m2, m3, hsum_c]
  have hSeg_pr_sub : ∀ (p₁ p₂ q : ℝ × ℝ), q ∈ segment ℝ p₁ p₂ →
      polarRadius (q - p₁) ≤ polarRadius (p₂ - p₁) := by
    intro p₁ p₂ q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have h_eq : ((1 - θ) • p₁ + θ • p₂) - p₁ = θ • (p₂ - p₁) := by
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [h_eq, h_pr_smul θ (p₂ - p₁) hθ0]
    calc θ * polarRadius (p₂ - p₁)
        ≤ 1 * polarRadius (p₂ - p₁) := mul_le_mul_of_nonneg_right hθ1 (h_pr_nonneg (p₂ - p₁))
      _ = polarRadius (p₂ - p₁) := one_mul _

  have hSecant_edge_err : ∀ (p₁ : ℝ × ℝ), p₁ ∈ disk2 →
      ∀ t ∈ hexPolarTriangles R,
        polarRadius (P t.1 - p₁) ≤ 2 * r_loc →
        ∀ u ∈ [t.2.1, t.2.2],
          ‖(X u - X t.1) - fderiv ℝ Δ p₁ (P u - P t.1)‖ ≤ (c₀ / 32) / (R : ℝ) := by
    intro p₁ hp₁ t ht hPt1_near u hu
    have ⟨ht1_lt, ht21_lt, ht22_lt, _, _, _, _, _⟩ := hM_tri t ht
    have hu_lt : u < hexPolarNumVerts R := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> assumption
    have hu_mem : u ∈ [t.1, t.2.1, t.2.2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have ⟨hPt1_d2, hPt21_d2, hPt22_d2⟩ := hVert_mem_disk2 t ht
    have hPu_d2 : P u ∈ disk2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> assumption
    let e : ℝ × ℝ := P u - P t.1
    have he_pr : polarRadius e ≤ 2 / (R : ℝ) :=
      hVert_pr_sub t ht u hu_mem t.1 (by simp)
    have h_split : (X u - X t.1) - fderiv ℝ Δ p₁ e =
        ((X u - X₀ u) - (X t.1 - X₀ t.1)) +
        ((Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) e) +
         (fderiv ℝ Δ (P t.1) - fderiv ℝ Δ p₁) e) := by
      dsimp [X₀, e]
      simp only [ContinuousLinearMap.sub_apply]
      abel
    have hn1 : ‖(X u - X₀ u) - (X t.1 - X₀ t.1)‖ ≤ 2 * δ_gp := by
      calc ‖(X u - X₀ u) - (X t.1 - X₀ t.1)‖
          ≤ ‖X u - X₀ u‖ + ‖X t.1 - X₀ t.1‖ := norm_sub_le _ _
        _ ≤ δ_gp + δ_gp := add_le_add (hX_dist u hu_lt) (hX_dist t.1 ht1_lt)
        _ = 2 * δ_gp := by ring
    have hn2 : ‖Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) e‖ ≤ 4 * M₂ / ((R : ℝ) ^ 2) := by
      have htay := (hΔ_lip_taylor (P t.1) hPt1_d2 (P u) hPu_d2).2.2
      have hsq : (polarRadius e) ^ 2 ≤ (2 / (R : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (h_pr_nonneg e) he_pr 2
      calc ‖Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) e‖
          ≤ M₂ * (polarRadius e) ^ 2 := htay
        _ ≤ M₂ * (2 / (R : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hM₂_pos)
        _ = 4 * M₂ / ((R : ℝ) ^ 2) := by ring
    have hn3 : ‖(fderiv ℝ Δ (P t.1) - fderiv ℝ Δ p₁) e‖ ≤ (c₀ / 64) / (R : ℝ) := by
      have hfl := (hΔ_lip_taylor p₁ hp₁ (P t.1) hPt1_d2).2.1 e
      have hprod1 : M₂ * polarRadius (P t.1 - p₁) ≤ c₀ / 128 := by
        calc M₂ * polarRadius (P t.1 - p₁)
            ≤ M₂ * (2 * r_loc) := mul_le_mul_of_nonneg_left hPt1_near (le_of_lt hM₂_pos)
          _ ≤ c₀ / 128 := hr_loc_M₂_c₀
      calc ‖(fderiv ℝ Δ (P t.1) - fderiv ℝ Δ p₁) e‖
          ≤ (M₂ * polarRadius (P t.1 - p₁)) * polarRadius e := hfl
        _ ≤ (c₀ / 128) * (2 / (R : ℝ)) :=
            mul_le_mul hprod1 he_pr (h_pr_nonneg e) (by positivity)
        _ = (c₀ / 64) / (R : ℝ) := by ring
    have hb1 : 2 * δ_gp ≤ (c₀ / 128) / (R : ℝ) := by
      calc 2 * δ_gp ≤ 2 * (c₀ / (256 * (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_le_c₀ (by norm_num)
        _ = (c₀ / 128) / (R : ℝ) := by ring
    have hb2 : 4 * M₂ / ((R : ℝ) ^ 2) ≤ (c₀ / 128) / (R : ℝ) := by
      have h1 : 512 * M₂ < (R : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).mp hB_c₀
      have h2 : 4 * M₂ ≤ (c₀ / 128) * (R : ℝ) := by linarith only [h1]
      rw [div_le_div_iff₀ (pow_pos hR_pos 2) hR_pos]
      have hprod := mul_le_mul_of_nonneg_right h2 (le_of_lt hR_pos)
      have heq : ((c₀ / 128) * (R : ℝ)) * (R : ℝ) = (c₀ / 128) * (R : ℝ) ^ 2 := by ring
      linarith only [hprod, heq]
    rw [h_split]
    have htri : ‖((X u - X₀ u) - (X t.1 - X₀ t.1)) +
        ((Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) e) +
         (fderiv ℝ Δ (P t.1) - fderiv ℝ Δ p₁) e)‖ ≤
        ‖(X u - X₀ u) - (X t.1 - X₀ t.1)‖ +
        (‖Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) e‖ +
         ‖(fderiv ℝ Δ (P t.1) - fderiv ℝ Δ p₁) e‖) :=
      le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_add_le _ _))
    have hsum_eq : (c₀ / 128) / (R : ℝ) + ((c₀ / 128) / (R : ℝ) + (c₀ / 64) / (R : ℝ)) =
        (c₀ / 32) / (R : ℝ) := by ring
    linarith only [htri, hn1, hn2, hn3, hb1, hb2, hsum_eq]

  have h_2_lt_ρ2 : 2 / (R : ℝ) < ρ / 2 := by
    have h1 : 8 < (R : ℝ) * ρ := (div_lt_iff₀ hρ_pos).mp hB_ρ
    rw [div_lt_iff₀ hR_pos]
    linarith only [h1]

  have h_near_crit_xy_inj : ∀ (v : ℕ) (p : ℝ × ℝ), p ∈ Crits → dist (P v) p < ρ / 2 →
      ∀ t₁ ∈ hexPolarTriangles R, v ∈ [t₁.1, t₁.2.1, t₁.2.2] → ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, v ∈ [t₂.1, t₂.2.1, t₂.2.2] → ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u := by
    intro v p hp_mem hPv_dist t₁ ht₁ hv_t₁ w₁ hw₁ t₂ ht₂ hv_t₂ w₂ hw₂ hProjEq
    have ⟨_, h_crit_cxy⟩ := hΔ_crit_xy p hp_mem
    let Y : ℕ → R3 × ℝ := fun u => ι_xy (projXY (X u).1)
    have hY_eval : ∀ (t : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ),
        plEvalTri Y t w = ι_xy (projXY (plEvalTri X t w).1) := by
      intro t w
      unfold plEvalTri
      dsimp [Y]
      simp only [Prod.fst_add, Prod.smul_fst, h_projXY_add, h_projXY_smul, map_add, map_smul]
    have hYEq : plEvalTri Y t₁ w₁ = plEvalTri Y t₂ w₂ := by
      rw [hY_eval, hY_eval, hProjEq]
    apply pl_convex_segment_directional_injectivity R θ₀ hR2 hMesh Y
      t₁ ht₁ w₁ hw₁ t₂ ht₂ w₂ hw₂ ?_ hYEq
    intro _hp_ne
    right
    let p₁ : ℝ × ℝ := plEvalDom P t₁ w₁
    let p₂ : ℝ × ℝ := plEvalDom P t₂ w₂
    have hp₁_d2 : p₁ ∈ disk2 := hDom_mem_disk2 t₁ ht₁ w₁ hw₁
    have hp₁_sub_Pv : polarRadius (p₁ - P v) ≤ 2 / (R : ℝ) :=
      hEvalDom_pr_sub_vert t₁ ht₁ v hv_t₁ w₁ hw₁
    have hp₂_sub_Pv : polarRadius (p₂ - P v) ≤ 2 / (R : ℝ) :=
      hEvalDom_pr_sub_vert t₂ ht₂ v hv_t₂ w₂ hw₂
    have hp₁_ball : p₁ ∈ Metric.closedBall p ρ := by
      rw [Metric.mem_closedBall]
      have hd1 : dist p₁ (P v) ≤ 2 / (R : ℝ) := by
        rw [dist_eq_norm]
        exact le_trans (h_norm_le_pr _) hp₁_sub_Pv
      have htri := dist_triangle p₁ (P v) p
      linarith only [hd1, htri, hPv_dist, h_2_lt_ρ2]
    let L_ref : (ℝ × ℝ) →L[ℝ] (R3 × ℝ) :=
      ι_xy.comp (fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) p₁)
    have h_coer : c_xy ^ 2 * (polarRadius (p₂ - p₁)) ^ 2 ≤ normSq4 (L_ref (p₂ - p₁)) := by
      dsimp [L_ref]
      rw [hι_normSq4]
      exact h_crit_cxy p₁ hp₁_ball (p₂ - p₁)
    refine ⟨L_ref, c_xy, hc_xy_pos, h_coer, ?_⟩
    intro t ht ⟨w, hw, hq_seg⟩
    have hp₂_sub_p₁ : polarRadius (p₂ - p₁) ≤ 4 / (R : ℝ) := by
      have h_eq : p₂ - p₁ = (p₂ - P v) + (P v - p₁) := by abel
      rw [h_eq]
      have htri := h_pr_add (p₂ - P v) (P v - p₁)
      rw [h_pr_sub_comm (P v) p₁] at htri
      have hsum : 2 / (R : ℝ) + 2 / (R : ℝ) = 4 / (R : ℝ) := by ring
      linarith only [htri, hp₁_sub_Pv, hp₂_sub_Pv, hsum]
    have h_6_lt_rloc : 6 / (R : ℝ) < r_loc := by
      have h1 : 6 < (R : ℝ) * r_loc := (div_lt_iff₀ hr_loc_pos).mp hB_rloc
      rw [div_lt_iff₀ hR_pos]
      linarith only [h1]
    have hPt1_near : polarRadius (P t.1 - p₁) ≤ 2 * r_loc := by
      have h_eq : P t.1 - p₁ = (P t.1 - plEvalDom P t w) + (plEvalDom P t w - p₁) := by abel
      rw [h_eq]
      have htri := h_pr_add (P t.1 - plEvalDom P t w) (plEvalDom P t w - p₁)
      rw [h_pr_sub_comm (P t.1) (plEvalDom P t w)] at htri
      have hd1 := hEvalDom_pr_sub_vert t ht t.1 (by simp) w hw
      have hd2 := hSeg_pr_sub p₁ p₂ (plEvalDom P t w) hq_seg
      have hsum : 2 / (R : ℝ) + 4 / (R : ℝ) = 6 / (R : ℝ) := by ring
      linarith only [htri, hd1, hd2, hp₂_sub_p₁, hsum, h_6_lt_rloc, hr_loc_pos]
    have hY_edge_err : ∀ u ∈ [t.2.1, t.2.2],
        ‖(Y u - Y t.1) - L_ref (P u - P t.1)‖ ≤ (c_xy / 32) / (R : ℝ) := by
      intro u hu
      have h_eq : (Y u - Y t.1) - L_ref (P u - P t.1) =
          ι_xy (projXY (((X u - X t.1) - fderiv ℝ Δ p₁ (P u - P t.1)).1)) := by
        dsimp [Y, L_ref]
        rw [hfderiv_xy p₁ (P u - P t.1)]
        simp only [Prod.fst_sub, h_projXY_sub, map_sub]
      rw [h_eq]
      have hc₀_le : (c₀ / 32) / (R : ℝ) ≤ (c_xy / 32) / (R : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hc₀_le_xy]) (le_of_lt hR_pos)
      calc ‖ι_xy (projXY (((X u - X t.1) - fderiv ℝ Δ p₁ (P u - P t.1)).1))‖
          ≤ polarRadius (projXY (((X u - X t.1) - fderiv ℝ Δ p₁ (P u - P t.1)).1)) :=
            hι_norm_le _
        _ ≤ ‖((X u - X t.1) - fderiv ℝ Δ p₁ (P u - P t.1)).1‖ := h_pr_projXY_le _
        _ ≤ ‖(X u - X t.1) - fderiv ℝ Δ p₁ (P u - P t.1)‖ := norm_fst_le _
        _ ≤ (c₀ / 32) / (R : ℝ) := hSecant_edge_err p₁ hp₁_d2 t ht hPt1_near u hu
        _ ≤ (c_xy / 32) / (R : ℝ) := hc₀_le
    exact ⟨hY_edge_err t.2.1 (by simp), hY_edge_err t.2.2 (by simp)⟩

  have hValid : IsValidPLSliceDisk D R X := by
    refine ⟨hR2, hProj.1, ?_, hX_int_pos, hX_int_dist, ?_, ?_, ?_⟩
    · 
      intro w hw_lo hw_hi
      rw [hX_bdy_eq w hw_lo hw_hi]
      have hm : w - hexPolarRingStart R < 6 * R := by omega
      have hw_eq : w = hexPolarRingStart R + (w - hexPolarRingStart R) := by omega
      rw [hw_eq, hX₀_ringR _ hm]
    · 
      intro t₁ ht₁ w₁ hw₁ t₂ ht₂ w₂ hw₂ hEq
      apply pl_convex_segment_directional_injectivity R θ₀ hR2 hMesh X
        t₁ ht₁ w₁ hw₁ t₂ ht₂ w₂ hw₂ ?_ hEq
      intro _hp_ne
      let p₁ : ℝ × ℝ := plEvalDom P t₁ w₁
      let p₂ : ℝ × ℝ := plEvalDom P t₂ w₂
      have hp₁_d2 : p₁ ∈ disk2 := hDom_mem_disk2 t₁ ht₁ w₁ hw₁
      have hp₂_d2 : p₂ ∈ disk2 := hDom_mem_disk2 t₂ ht₂ w₂ hw₂
      by_cases hfar : r_loc ≤ polarRadius (p₂ - p₁)
      · left
        intro hEvalEq
        have h_far_lb : m_far ≤ ‖Δ p₂ - Δ p₁‖ := hΔ_far p₁ hp₁_d2 p₂ hp₂_d2 hfar
        have h_tri_approx : ∀ (t : ℕ × ℕ × ℕ) (ht : t ∈ hexPolarTriangles R)
            (w : ℝ × ℝ × ℝ) (hw : IsBarycentric3 w),
            ‖plEvalTri X t w - Δ (plEvalDom P t w)‖ < m_far / 4 := by
          intro t ht w hw
          have hp_d2 : plEvalDom P t w ∈ disk2 := hDom_mem_disk2 t ht w hw
          have ⟨ht1_lt, ht21_lt, ht22_lt, _, _, _, _, _⟩ := hM_tri t ht
          have ⟨hPt1_d2, hPt21_d2, hPt22_d2⟩ := hVert_mem_disk2 t ht
          rcases hw with ⟨hw1, hw2, hw3, hwsum⟩
          have h_decomp : plEvalTri X t w - Δ (plEvalDom P t w) =
              (w.1 • (X t.1 - X₀ t.1) + w.2.1 • (X t.2.1 - X₀ t.2.1) + w.2.2 • (X t.2.2 - X₀ t.2.2)) +
              (w.1 • (Δ (P t.1) - Δ (plEvalDom P t w)) +
               w.2.1 • (Δ (P t.2.1) - Δ (plEvalDom P t w)) +
               w.2.2 • (Δ (P t.2.2) - Δ (plEvalDom P t w))) := by
            calc plEvalTri X t w - Δ (plEvalDom P t w)
                = plEvalTri X t w - (w.1 + w.2.1 + w.2.2) • Δ (plEvalDom P t w) := by
                    rw [hwsum, one_smul]
              _ = (w.1 • (X t.1 - X₀ t.1) + w.2.1 • (X t.2.1 - X₀ t.2.1) + w.2.2 • (X t.2.2 - X₀ t.2.2)) +
                  (w.1 • (Δ (P t.1) - Δ (plEvalDom P t w)) +
                   w.2.1 • (Δ (P t.2.1) - Δ (plEvalDom P t w)) +
                   w.2.2 • (Δ (P t.2.2) - Δ (plEvalDom P t w))) := by
                    unfold plEvalTri
                    dsimp [X₀]
                    simp only [add_smul, smul_sub]
                    abel
          have h_nudge_part : ‖w.1 • (X t.1 - X₀ t.1) + w.2.1 • (X t.2.1 - X₀ t.2.1) +
              w.2.2 • (X t.2.2 - X₀ t.2.2)‖ ≤ δ_gp := by
            have htri : ‖w.1 • (X t.1 - X₀ t.1) + w.2.1 • (X t.2.1 - X₀ t.2.1) +
                w.2.2 • (X t.2.2 - X₀ t.2.2)‖ ≤
                ‖w.1 • (X t.1 - X₀ t.1)‖ + ‖w.2.1 • (X t.2.1 - X₀ t.2.1)‖ +
                ‖w.2.2 • (X t.2.2 - X₀ t.2.2)‖ :=
              le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
            rw [norm_smul, norm_smul, norm_smul,
              Real.norm_of_nonneg hw1, Real.norm_of_nonneg hw2, Real.norm_of_nonneg hw3] at htri
            have b1 := mul_le_mul_of_nonneg_left (hX_dist t.1 ht1_lt) hw1
            have b2 := mul_le_mul_of_nonneg_left (hX_dist t.2.1 ht21_lt) hw2
            have b3 := mul_le_mul_of_nonneg_left (hX_dist t.2.2 ht22_lt) hw3
            have hsum_δ : w.1 * δ_gp + w.2.1 * δ_gp + w.2.2 * δ_gp = δ_gp := by
              calc w.1 * δ_gp + w.2.1 * δ_gp + w.2.2 * δ_gp
                  = (w.1 + w.2.1 + w.2.2) * δ_gp := by ring
                _ = δ_gp := by rw [hwsum, one_mul]
            linarith only [htri, b1, b2, b3, hsum_δ]
          have h_lip_part : ‖w.1 • (Δ (P t.1) - Δ (plEvalDom P t w)) +
              w.2.1 • (Δ (P t.2.1) - Δ (plEvalDom P t w)) +
              w.2.2 • (Δ (P t.2.2) - Δ (plEvalDom P t w))‖ ≤ 2 * M₁ / (R : ℝ) := by
            have htri : ‖w.1 • (Δ (P t.1) - Δ (plEvalDom P t w)) +
                w.2.1 • (Δ (P t.2.1) - Δ (plEvalDom P t w)) +
                w.2.2 • (Δ (P t.2.2) - Δ (plEvalDom P t w))‖ ≤
                ‖w.1 • (Δ (P t.1) - Δ (plEvalDom P t w))‖ +
                ‖w.2.1 • (Δ (P t.2.1) - Δ (plEvalDom P t w))‖ +
                ‖w.2.2 • (Δ (P t.2.2) - Δ (plEvalDom P t w))‖ :=
              le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
            rw [norm_smul, norm_smul, norm_smul,
              Real.norm_of_nonneg hw1, Real.norm_of_nonneg hw2, Real.norm_of_nonneg hw3] at htri
            have l1 : ‖Δ (P t.1) - Δ (plEvalDom P t w)‖ ≤ 2 * M₁ / (R : ℝ) := by
              have hl := (hΔ_lip_taylor (plEvalDom P t w) hp_d2 (P t.1) hPt1_d2).1
              rw [h_pr_sub_comm] at hl
              have hd := hEvalDom_pr_sub_vert t ht t.1 (by simp) w ⟨hw1, hw2, hw3, hwsum⟩
              calc ‖Δ (P t.1) - Δ (plEvalDom P t w)‖
                  ≤ M₁ * polarRadius (plEvalDom P t w - P t.1) := hl
                _ ≤ M₁ * (2 / (R : ℝ)) := mul_le_mul_of_nonneg_left hd (le_of_lt hM₁_pos)
                _ = 2 * M₁ / (R : ℝ) := by ring
            have l2 : ‖Δ (P t.2.1) - Δ (plEvalDom P t w)‖ ≤ 2 * M₁ / (R : ℝ) := by
              have hl := (hΔ_lip_taylor (plEvalDom P t w) hp_d2 (P t.2.1) hPt21_d2).1
              rw [h_pr_sub_comm] at hl
              have hd := hEvalDom_pr_sub_vert t ht t.2.1 (by simp) w ⟨hw1, hw2, hw3, hwsum⟩
              calc ‖Δ (P t.2.1) - Δ (plEvalDom P t w)‖
                  ≤ M₁ * polarRadius (plEvalDom P t w - P t.2.1) := hl
                _ ≤ M₁ * (2 / (R : ℝ)) := mul_le_mul_of_nonneg_left hd (le_of_lt hM₁_pos)
                _ = 2 * M₁ / (R : ℝ) := by ring
            have l3 : ‖Δ (P t.2.2) - Δ (plEvalDom P t w)‖ ≤ 2 * M₁ / (R : ℝ) := by
              have hl := (hΔ_lip_taylor (plEvalDom P t w) hp_d2 (P t.2.2) hPt22_d2).1
              rw [h_pr_sub_comm] at hl
              have hd := hEvalDom_pr_sub_vert t ht t.2.2 (by simp) w ⟨hw1, hw2, hw3, hwsum⟩
              calc ‖Δ (P t.2.2) - Δ (plEvalDom P t w)‖
                  ≤ M₁ * polarRadius (plEvalDom P t w - P t.2.2) := hl
                _ ≤ M₁ * (2 / (R : ℝ)) := mul_le_mul_of_nonneg_left hd (le_of_lt hM₁_pos)
                _ = 2 * M₁ / (R : ℝ) := by ring
            have b1 := mul_le_mul_of_nonneg_left l1 hw1
            have b2 := mul_le_mul_of_nonneg_left l2 hw2
            have b3 := mul_le_mul_of_nonneg_left l3 hw3
            have hsum_c : w.1 * (2 * M₁ / (R : ℝ)) + w.2.1 * (2 * M₁ / (R : ℝ)) +
                w.2.2 * (2 * M₁ / (R : ℝ)) = 2 * M₁ / (R : ℝ) := by
              calc w.1 * (2 * M₁ / (R : ℝ)) + w.2.1 * (2 * M₁ / (R : ℝ)) +
                    w.2.2 * (2 * M₁ / (R : ℝ))
                  = (w.1 + w.2.1 + w.2.2) * (2 * M₁ / (R : ℝ)) := by ring
                _ = 2 * M₁ / (R : ℝ) := by rw [hwsum, one_mul]
            linarith only [htri, b1, b2, b3, hsum_c]
          have h_2M₁_lt : 2 * M₁ / (R : ℝ) < m_far / 8 := by
            have h1 : 16 * M₁ < (R : ℝ) * m_far := (div_lt_iff₀ hm_far_pos).mp hB_far
            rw [div_lt_iff₀ hR_pos]
            linarith only [h1]
          rw [h_decomp]
          have htri_top := norm_add_le
            (w.1 • (X t.1 - X₀ t.1) + w.2.1 • (X t.2.1 - X₀ t.2.1) + w.2.2 • (X t.2.2 - X₀ t.2.2))
            (w.1 • (Δ (P t.1) - Δ (plEvalDom P t w)) +
             w.2.1 • (Δ (P t.2.1) - Δ (plEvalDom P t w)) +
             w.2.2 • (Δ (P t.2.2) - Δ (plEvalDom P t w)))
          linarith only [htri_top, h_nudge_part, h_lip_part, h_2M₁_lt, hδ_le_far]
        have ha1 : ‖plEvalTri X t₁ w₁ - Δ p₁‖ < m_far / 4 := h_tri_approx t₁ ht₁ w₁ hw₁
        have ha2 : ‖plEvalTri X t₂ w₂ - Δ p₂‖ < m_far / 4 := h_tri_approx t₂ ht₂ w₂ hw₂
        have h_diff_split : Δ p₂ - Δ p₁ =
            (plEvalTri X t₁ w₁ - Δ p₁) - (plEvalTri X t₂ w₂ - Δ p₂) := by
          rw [hEq]
          abel
        have h_ub : ‖Δ p₂ - Δ p₁‖ ≤
            ‖plEvalTri X t₁ w₁ - Δ p₁‖ + ‖plEvalTri X t₂ w₂ - Δ p₂‖ := by
          rw [h_diff_split]
          exact norm_sub_le _ _
        linarith only [hm_far_pos, h_far_lb, h_ub, ha1, ha2]
      · right
        push_neg at hfar
        refine ⟨fderiv ℝ Δ p₁, c_imm, hc_imm_pos, hΔ_imm_lb p₁ hp₁_d2 (p₂ - p₁), ?_⟩
        intro t ht ⟨w, hw, hq_seg⟩
        have h_2_lt_rloc : 2 / (R : ℝ) < r_loc := by
          have h1 : 6 < (R : ℝ) * r_loc := (div_lt_iff₀ hr_loc_pos).mp hB_rloc
          rw [div_lt_iff₀ hR_pos]
          linarith only [h1]
        have hPt1_near : polarRadius (P t.1 - p₁) ≤ 2 * r_loc := by
          have h_add_eq : P t.1 - p₁ = (P t.1 - plEvalDom P t w) + (plEvalDom P t w - p₁) := by
            abel
          rw [h_add_eq]
          have htri := h_pr_add (P t.1 - plEvalDom P t w) (plEvalDom P t w - p₁)
          rw [h_pr_sub_comm (P t.1) (plEvalDom P t w)] at htri
          have hd1 := hEvalDom_pr_sub_vert t ht t.1 (by simp) w hw
          have hd2 := hSeg_pr_sub p₁ p₂ (plEvalDom P t w) hq_seg
          linarith only [htri, hd1, hd2, h_2_lt_rloc, hfar]
        have hc₀_le : (c₀ / 32) / (R : ℝ) ≤ (c_imm / 32) / (R : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hc₀_le_imm]) (le_of_lt hR_pos)
        exact ⟨le_trans (hSecant_edge_err p₁ hp₁_d2 t ht hPt1_near t.2.1 (by simp)) hc₀_le,
               le_trans (hSecant_edge_err p₁ hp₁_d2 t ht hPt1_near t.2.2 (by simp)) hc₀_le⟩
    · 
      intro v hv_int hSignNe
      have hPv_open1 : P v ∈ openDisk2 1 := hM_int v hv_int
      have hPv_d2 : P v ∈ disk2 := by
        have hPv_lt : (P v).1 ^ 2 + (P v).2 ^ 2 < 1 ^ 2 := hPv_open1
        change (P v).1 ^ 2 + (P v).2 ^ 2 ≤ 1
        linarith only [hPv_lt]
      have hv_lt_V : v < hexPolarNumVerts R := by omega
      have h_loc : ∃ p ∈ Crits, dist (P v) p < ρ / 2 := by
        by_contra h_far_all
        push_neg at h_far_all
        let g : ℝ × ℝ :=
          (fderiv ℝ (Prod.snd ∘ Δ) (P v) (1, 0), fderiv ℝ (Prod.snd ∘ Δ) (P v) (0, 1))
        have hg_lb : c_grad ≤ polarRadius g := hΔ_grad (P v) hPv_d2 h_far_all
        have hg_pos : 0 < polarRadius g := lt_of_lt_of_le hc_grad_pos hg_lb
        have h_link_err : ∀ u ∈ hexPolarLink R v,
            |(X u).2 - (X v).2 - (g.1 * ((P u).1 - (P v).1) + g.2 * ((P u).2 - (P v).2))| ≤
              polarRadius g / (8 * (R : ℝ)) := by
          intro u hu_lk
          have ⟨hu_lt, hPu_d2, hPu_pr⟩ := hLink_bounds v hv_int u hu_lk
          have h_dot : g.1 * ((P u).1 - (P v).1) + g.2 * ((P u).2 - (P v).2) =
              (fderiv ℝ Δ (P v) (P u - P v)).2 :=
            hfderiv_snd (P v) (P u - P v)
          rw [h_dot]
          have h_split : (X u).2 - (X v).2 - (fderiv ℝ Δ (P v) (P u - P v)).2 =
              ((X u - X₀ u).2 - (X v - X₀ v).2) +
              (Δ (P u) - Δ (P v) - fderiv ℝ Δ (P v) (P u - P v)).2 := by
            dsimp [X₀]
            ring
          rw [h_split]
          have ha1 : |(X u - X₀ u).2| ≤ δ_gp :=
            le_trans (Real.norm_eq_abs _ ▸ norm_snd_le (X u - X₀ u)) (hX_dist u hu_lt)
          have ha2 : |(X v - X₀ v).2| ≤ δ_gp :=
            le_trans (Real.norm_eq_abs _ ▸ norm_snd_le (X v - X₀ v)) (hX_dist v hv_lt_V)
          have ha3 : |(Δ (P u) - Δ (P v) - fderiv ℝ Δ (P v) (P u - P v)).2| ≤
              4 * M₂ / ((R : ℝ) ^ 2) := by
            have htay := (hΔ_lip_taylor (P v) hPv_d2 (P u) hPu_d2).2.2
            have hsq : (polarRadius (P u - P v)) ^ 2 ≤ (2 / (R : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (h_pr_nonneg (P u - P v)) hPu_pr 2
            calc |(Δ (P u) - Δ (P v) - fderiv ℝ Δ (P v) (P u - P v)).2|
                ≤ ‖Δ (P u) - Δ (P v) - fderiv ℝ Δ (P v) (P u - P v)‖ :=
                  Real.norm_eq_abs _ ▸ norm_snd_le _
              _ ≤ M₂ * (polarRadius (P u - P v)) ^ 2 := htay
              _ ≤ M₂ * (2 / (R : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hM₂_pos)
              _ = 4 * M₂ / ((R : ℝ) ^ 2) := by ring
          have hb1 : 2 * δ_gp ≤ c_grad / (16 * (R : ℝ)) := by
            calc 2 * δ_gp ≤ 2 * (c_grad / (32 * (R : ℝ))) :=
                  mul_le_mul_of_nonneg_left hδ_le_grad (by norm_num)
              _ = c_grad / (16 * (R : ℝ)) := by ring
          have hb2 : 4 * M₂ / ((R : ℝ) ^ 2) ≤ c_grad / (16 * (R : ℝ)) := by
            have h1 : 64 * M₂ < (R : ℝ) * c_grad := (div_lt_iff₀ hc_grad_pos).mp hB_grad
            rw [div_le_div_iff₀ (pow_pos hR_pos 2) (by positivity)]
            have hprod := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hR_pos)
            have hlhs : 4 * M₂ * (16 * (R : ℝ)) = (64 * M₂) * (R : ℝ) := by ring
            have hrhs : ((R : ℝ) * c_grad) * (R : ℝ) = c_grad * (R : ℝ) ^ 2 := by ring
            linarith only [hprod, hlhs, hrhs]
          have h_abs_tri : |((X u - X₀ u).2 - (X v - X₀ v).2) +
              (Δ (P u) - Δ (P v) - fderiv ℝ Δ (P v) (P u - P v)).2| ≤
              |(X u - X₀ u).2| + |(X v - X₀ v).2| +
              |(Δ (P u) - Δ (P v) - fderiv ℝ Δ (P v) (P u - P v)).2| :=
            le_trans (abs_add_le _ _) (add_le_add (abs_sub _ _) le_rfl)
          have h_cgrad_le_g : c_grad / (8 * (R : ℝ)) ≤ polarRadius g / (8 * (R : ℝ)) :=
            div_le_div_of_nonneg_right hg_lb (by positivity)
          have h_sum_eq : c_grad / (16 * (R : ℝ)) + c_grad / (16 * (R : ℝ)) =
              c_grad / (8 * (R : ℝ)) := by ring
          linarith only [h_abs_tri, ha1, ha2, ha3, hb1, hb2, h_cgrad_le_g, h_sum_eq]
        exact hSignNe (hM_sign v hv_int X g hg_pos h_link_err)
      obtain ⟨p, hp_mem, hPv_dist⟩ := h_loc
      have hv_lt_ringRm1 : v < hexPolarRingStart (R - 1) := by
        by_contra hv_ge
        push_neg at hv_ge
        have hk_lt : v - hexPolarRingStart (R - 1) < 6 * (R - 1) := by omega
        have hv_eq : v = hexPolarRingStart (R - 1) + (v - hexPolarRingStart (R - 1)) := by omega
        have hPv_coord := hM_ringRm1 (v - hexPolarRingStart (R - 1)) hk_lt
        rw [← hv_eq] at hPv_coord
        have hPv_rad_sq : (P v).1 ^ 2 + (P v).2 ^ 2 = (1 - 1 / (R : ℝ)) ^ 2 := by
          let α := θ₀ + 2 * Real.pi * ((v - hexPolarRingStart (R - 1) : ℕ) : ℝ) /
            (6 * ((R - 1 : ℕ) : ℝ))
          have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
          dsimp [P]
          rw [hPv_coord]
          dsimp only
          calc ((((R - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos α) ^ 2 +
                ((((R - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin α) ^ 2
              = (((R - 1 : ℕ) : ℝ) / (R : ℝ)) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
            _ = (1 - 1 / (R : ℝ)) ^ 2 := by rw [hcs, mul_one, hrR_eq]
        have hPv_ball : P v ∈ Metric.closedBall p ρ := by
          rw [Metric.mem_closedBall]
          linarith only [hPv_dist, hρ_pos]
        have hPv_in_col := hCrits_ball p hp_mem (P v) hPv_ball
        have hPv_in_col' : (P v).1 ^ 2 + (P v).2 ^ 2 < (1 - δ₁) ^ 2 := hPv_in_col
        rw [hPv_rad_sq] at hPv_in_col'
        have h_pos1 : 0 < 1 - δ₁ := by linarith only [hδ₁_lt]
        have h_lt_base : 1 - δ₁ < 1 - 1 / (R : ℝ) := by linarith only [h1_div_R_lt_δ₁]
        have hsq_lt : (1 - δ₁) ^ 2 < (1 - 1 / (R : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ h_lt_base (le_of_lt h_pos1) two_ne_zero
        linarith only [hPv_in_col', hsq_lt]
      have ⟨⟨s_p, hs_p_sign, hs_p_det⟩, _h_crit_cxy⟩ := hΔ_crit_xy p hp_mem
      refine ⟨?_, h_near_crit_xy_inj v p hp_mem hPv_dist, hX_remote v hv_lt_ringRm1⟩
      refine ⟨s_p, hs_p_sign, ?_⟩
      intro t ht hv_in_t
      have ⟨ht1_lt, ht21_lt, ht22_lt, _, he12, _, he31, harea⟩ := hM_tri t ht
      have ⟨hPt1_d2, hPt21_d2, hPt22_d2⟩ := hVert_mem_disk2 t ht
      have hPt1_ball : P t.1 ∈ Metric.closedBall p ρ := by
        rw [Metric.mem_closedBall]
        have hd1 : dist (P t.1) (P v) ≤ 2 / (R : ℝ) := by
          rw [dist_eq_norm]
          exact le_trans (h_norm_le_pr _) (hVert_pr_sub t ht t.1 (by simp) v hv_in_t)
        have htri := dist_triangle (P t.1) (P v) p
        linarith only [hd1, htri, hPv_dist, h_2_lt_ρ2]
      let e₁ : ℝ × ℝ := P t.2.1 - P t.1
      let e₂ : ℝ × ℝ := P t.2.2 - P t.1
      have he₂_pr : polarRadius e₂ ≤ 2 / (R : ℝ) := by
        dsimp [e₂]
        rw [h_pr_sub_comm]
        exact he31
      let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) (P t.1)
      let W₁ : ℝ × ℝ := projXY (X t.2.1).1 - projXY (X t.1).1
      let W₂ : ℝ × ℝ := projXY (X t.2.2).1 - projXY (X t.1).1
      let ε : ℝ := 2 * δ_gp + 4 * M₂ / ((R : ℝ) ^ 2)
      have hε_nonneg : 0 ≤ ε := by positivity
      have hL_ub : ∀ u : ℝ × ℝ, polarRadius (L u) ≤ M₁ * polarRadius u := by
        intro u
        dsimp [L]
        rw [hfderiv_xy (P t.1) u]
        calc polarRadius (projXY (fderiv ℝ Δ (P t.1) u).1)
            ≤ ‖(fderiv ℝ Δ (P t.1) u).1‖ := h_pr_projXY_le _
          _ ≤ ‖fderiv ℝ Δ (P t.1) u‖ := norm_fst_le _
          _ ≤ M₁ * polarRadius u := hΔ_fderiv_ub (P t.1) hPt1_d2 u
      have hW_err : ∀ (u : ℕ), u < hexPolarNumVerts R → P u ∈ disk2 →
          polarRadius (P u - P t.1) ≤ 2 / (R : ℝ) →
          polarRadius ((projXY (X u).1 - projXY (X t.1).1) - L (P u - P t.1)) ≤ ε := by
        intro u hu_lt hPu_d2 hPu_pr
        dsimp [L]
        rw [hfderiv_xy (P t.1) (P u - P t.1), ← h_projXY_sub, ← h_projXY_sub]
        have h_eq_fst : (X u).1 - (X t.1).1 - (fderiv ℝ Δ (P t.1) (P u - P t.1)).1 =
            ((X u - X₀ u) - (X t.1 - X₀ t.1) +
             (Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1))).1 := by
          dsimp [X₀]
          abel
        rw [h_eq_fst]
        have htay := (hΔ_lip_taylor (P t.1) hPt1_d2 (P u) hPu_d2).2.2
        have hsq : (polarRadius (P u - P t.1)) ^ 2 ≤ (2 / (R : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (h_pr_nonneg (P u - P t.1)) hPu_pr 2
        have hn_tay : ‖Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1)‖ ≤
            4 * M₂ / ((R : ℝ) ^ 2) := by
          calc ‖Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1)‖
              ≤ M₂ * (polarRadius (P u - P t.1)) ^ 2 := htay
            _ ≤ M₂ * (2 / (R : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hM₂_pos)
            _ = 4 * M₂ / ((R : ℝ) ^ 2) := by ring
        calc polarRadius (projXY (((X u - X₀ u) - (X t.1 - X₀ t.1) +
              (Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1))).1))
            ≤ ‖((X u - X₀ u) - (X t.1 - X₀ t.1) +
                (Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1))).1‖ :=
              h_pr_projXY_le _
          _ ≤ ‖(X u - X₀ u) - (X t.1 - X₀ t.1) +
                (Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1))‖ := norm_fst_le _
          _ ≤ ‖(X u - X₀ u) - (X t.1 - X₀ t.1)‖ +
                ‖Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1)‖ := norm_add_le _ _
          _ ≤ (‖X u - X₀ u‖ + ‖X t.1 - X₀ t.1‖) +
                ‖Δ (P u) - Δ (P t.1) - fderiv ℝ Δ (P t.1) (P u - P t.1)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ (δ_gp + δ_gp) + 4 * M₂ / ((R : ℝ) ^ 2) :=
              add_le_add (add_le_add (hX_dist u hu_lt) (hX_dist t.1 ht1_lt)) hn_tay
          _ = ε := by dsimp [ε]; ring
      have hε_ub : ε ≤ min (M₁ / (R : ℝ)) (c_det / (24 * M₁ * (R : ℝ))) := by
        have h_tay_mdet : 4 * M₂ / ((R : ℝ) ^ 2) ≤ m_det / (R : ℝ) := by
          have h1 : 4 * M₂ < (R : ℝ) * m_det := (div_lt_iff₀ hm_det_pos).mp hB_det
          rw [div_le_div_iff₀ (pow_pos hR_pos 2) hR_pos]
          have hprod := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hR_pos)
          have heq : ((R : ℝ) * m_det) * (R : ℝ) = m_det * (R : ℝ) ^ 2 := by ring
          linarith only [hprod, heq]
        refine le_min ?_ ?_
        · have ht1 : 4 * M₂ / ((R : ℝ) ^ 2) ≤ (M₁ / 2) / (R : ℝ) :=
            le_trans h_tay_mdet (div_le_div_of_nonneg_right hm_det_le1 (le_of_lt hR_pos))
          have hd1 : 2 * δ_gp ≤ (M₁ / 2) / (R : ℝ) := by
            calc 2 * δ_gp ≤ 2 * (M₁ / (4 * (R : ℝ))) :=
                  mul_le_mul_of_nonneg_left hδ_le_M₁ (by norm_num)
              _ = (M₁ / 2) / (R : ℝ) := by ring
          have hsum : (M₁ / 2) / (R : ℝ) + (M₁ / 2) / (R : ℝ) = M₁ / (R : ℝ) := by ring
          dsimp [ε]
          linarith only [ht1, hd1, hsum]
        · have ht2 : 4 * M₂ / ((R : ℝ) ^ 2) ≤ (c_det / (48 * M₁)) / (R : ℝ) :=
            le_trans h_tay_mdet (div_le_div_of_nonneg_right hm_det_le2 (le_of_lt hR_pos))
          have ht2' : (c_det / (48 * M₁)) / (R : ℝ) = c_det / (48 * M₁ * (R : ℝ)) := by ring
          have hd2 : 2 * δ_gp ≤ c_det / (48 * M₁ * (R : ℝ)) := by
            calc 2 * δ_gp ≤ 2 * (c_det / (96 * M₁ * (R : ℝ))) :=
                  mul_le_mul_of_nonneg_left hδ_le_det (by norm_num)
              _ = c_det / (48 * M₁ * (R : ℝ)) := by ring
          have hsum : c_det / (48 * M₁ * (R : ℝ)) + c_det / (48 * M₁ * (R : ℝ)) =
              c_det / (24 * M₁ * (R : ℝ)) := by ring
          dsimp [ε]
          linarith only [ht2, ht2', hd2, hsum]
      have hpos := hDet2_pert e₁ e₂ L W₁ W₂ s_p c_det M₁ ε
        hs_p_sign hc_det_pos hM₁_ge hε_nonneg he12 he₂_pr harea
        (hs_p_det (P t.1) hPt1_ball) hL_ub
        (hW_err t.2.1 ht21_lt hPt21_d2 he12)
        (hW_err t.2.2 ht22_lt hPt22_d2 he₂_pr) hε_ub
      have hdet_eq : W₁.1 * W₂.2 - W₁.2 * W₂.1 =
          det2XY (X t.1).1 (X t.2.1).1 (X t.2.2).1 := rfl
      rw [← hdet_eq]
      exact hpos
    · 
      refine ⟨η₀, lt_min hη₁_pos hc_pos, ?_, ?_⟩
      · intro v hv
        exact lt_of_le_of_lt (min_le_right η₁ c_min) (hc_lt v (by omega))
      · intro η hη_pos hη_le
        exact hPoly η hη_pos (le_trans hη_le (min_le_left η₁ c_min))

  refine ⟨R, X, hValid, ?_⟩
  intro v hv_int _hSignEq
  by_cases h_near : ∃ p ∈ Crits, dist (P v) p < ρ / 2
  · 
    obtain ⟨p, hp_mem, hPv_dist⟩ := h_near
    exact Or.inl (h_near_crit_xy_inj v p hp_mem hPv_dist)
  · 
    right
    have h_far_all : ∀ p ∈ Crits, ρ / 2 ≤ dist (P v) p := by
      intro p hp
      by_contra hlt
      exact h_near ⟨p, hp, lt_of_not_ge hlt⟩
    let z : ℝ × ℝ := P v
    have hz_open1 : z ∈ openDisk2 1 := hM_int v hv_int
    have hz_d2 : z ∈ disk2 := by
      have hz_lt : z.1 ^ 2 + z.2 ^ 2 < 1 ^ 2 := hz_open1
      change z.1 ^ 2 + z.2 ^ 2 ≤ 1
      linarith only [hz_lt]
    let g : ℝ × ℝ :=
      (fderiv ℝ (Prod.snd ∘ Δ) z (1, 0), fderiv ℝ (Prod.snd ∘ Δ) z (0, 1))
    let r_g : ℝ := polarRadius g
    have hr_g_lb : c_grad ≤ r_g := hΔ_grad z hz_d2 h_far_all
    have hr_g_pos : 0 < r_g := lt_of_lt_of_le hc_grad_pos hr_g_lb
    have hr_g_ne : r_g ≠ 0 := ne_of_gt hr_g_pos
    have hr_g_sq : r_g ^ 2 = g.1 ^ 2 + g.2 ^ 2 := h_pr_sq g
    let e_par : ℝ × ℝ := (-g.2 / r_g, g.1 / r_g)
    have he_par_pr : polarRadius e_par = 1 := by
      unfold polarRadius
      have h_eq : e_par.1 ^ 2 + e_par.2 ^ 2 = 1 := by
        dsimp [e_par]
        have h1 : (-g.2 / r_g) ^ 2 + (g.1 / r_g) ^ 2 = (g.1 ^ 2 + g.2 ^ 2) / r_g ^ 2 := by ring
        rw [h1, ← hr_g_sq]
        exact div_self (pow_ne_zero 2 hr_g_ne)
      rw [h_eq, Real.sqrt_one]
    have hD_epar_snd : (fderiv ℝ Δ z e_par).2 = 0 := by
      have hs := hfderiv_snd z e_par
      dsimp [g, e_par] at hs
      have h0 : (fderiv ℝ (Prod.snd ∘ Δ) z (1, 0)) * (-fderiv ℝ (Prod.snd ∘ Δ) z (0, 1) / r_g) +
          (fderiv ℝ (Prod.snd ∘ Δ) z (0, 1)) * (fderiv ℝ (Prod.snd ∘ Δ) z (1, 0) / r_g) = 0 := by
        ring
      linarith only [hs, h0]
    let V : R3 := (fderiv ℝ Δ z e_par).1
    have hV_sq_lb : c_imm ^ 2 ≤ ‖V‖ ^ 2 := by
      have himm := hΔ_imm_lb z hz_d2 e_par
      rw [he_par_pr, one_pow, mul_one] at himm
      unfold normSq4 at himm
      rw [hD_epar_snd] at himm
      change c_imm ^ 2 ≤ ‖(fderiv ℝ Δ z e_par).1‖ ^ 2
      linarith only [himm]
    have h_exists_i : ∃ i : Fin 3, c_imm / 2 ≤ |V i| := by
      have hV_sum : ‖V‖ ^ 2 = (V 0) ^ 2 + (V 1) ^ 2 + (V 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      by_contra h_none
      push_neg at h_none
      have h0 : |V 0| < c_imm / 2 := h_none 0
      have h1 : |V 1| < c_imm / 2 := h_none 1
      have h2 : |V 2| < c_imm / 2 := h_none 2
      have hs0 : (V 0) ^ 2 < (c_imm / 2) ^ 2 := by
        rw [← sq_abs (V 0)]
        exact pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
      have hs1 : (V 1) ^ 2 < (c_imm / 2) ^ 2 := by
        rw [← sq_abs (V 1)]
        exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
      have hs2 : (V 2) ^ 2 < (c_imm / 2) ^ 2 := by
        rw [← sq_abs (V 2)]
        exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
      have h_pos_sq : 0 < c_imm ^ 2 := pow_pos hc_imm_pos 2
      linarith only [hV_sq_lb, hV_sum, hs0, hs1, hs2, h_pos_sq]
    obtain ⟨i, hVi_lb⟩ := h_exists_i
    let π_ih : (R3 × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearMap.prod
        ((inscribedProjR3 i).comp (ContinuousLinearMap.fst ℝ R3 ℝ))
        (ContinuousLinearMap.snd ℝ R3 ℝ)
    let L_i : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := π_ih.comp (fderiv ℝ Δ z)
    have hπ_ih_pr : ∀ q : R3 × ℝ, polarRadius (π_ih q) ≤ 2 * ‖q‖ := by
      intro q
      rw [polarRadius, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h_qi : |q.1 i| ≤ ‖q.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q.1 i
      have h1 : |q.1 i| ≤ ‖q‖ := le_trans h_qi (norm_fst_le q)
      have h2 : |q.2| ≤ ‖q‖ := by
        simpa [Real.norm_eq_abs] using norm_snd_le q
      have hs1 : (q.1 i) ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [← sq_abs (q.1 i)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs2 : q.2 ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [← sq_abs q.2]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hnn : 0 ≤ ‖q‖ ^ 2 := sq_nonneg ‖q‖
      have h4 : (2 * ‖q‖) ^ 2 = 4 * ‖q‖ ^ 2 := by ring
      change (q.1 i) ^ 2 + q.2 ^ 2 ≤ (2 * ‖q‖) ^ 2
      linarith only [hs1, hs2, hnn, h4]
    have hdet_Li : det2Linear L_i = -r_g * (V i) := by
      have hL10_snd : (L_i (1, 0)).2 = g.1 := by
        have hs := hfderiv_snd z (1, 0)
        dsimp [g] at hs ⊢
        change (fderiv ℝ Δ z (1, 0)).2 = _
        linarith only [hs]
      have hL01_snd : (L_i (0, 1)).2 = g.2 := by
        have hs := hfderiv_snd z (0, 1)
        dsimp [g] at hs ⊢
        change (fderiv ℝ Δ z (0, 1)).2 = _
        linarith only [hs]
      have he_decomp : e_par = (-g.2 / r_g) • ((1 : ℝ), (0 : ℝ)) + (g.1 / r_g) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [e_par]
      have hL_epar : L_i e_par = (-g.2 / r_g) • L_i (1, 0) + (g.1 / r_g) • L_i (0, 1) := by
        conv_lhs => rw [he_decomp]
        rw [map_add, map_smul, map_smul]
      have hL_epar_fst_def : (L_i e_par).1 = V i := rfl
      have hVi_eq : V i = (-g.2 / r_g) * (L_i (1, 0)).1 + (g.1 / r_g) * (L_i (0, 1)).1 := by
        have h1 := congrArg Prod.fst hL_epar
        rw [hL_epar_fst_def] at h1
        simpa [Prod.smul_fst, smul_eq_mul] using h1
      unfold det2Linear
      rw [hL10_snd, hL01_snd, hVi_eq]
      field_simp [hr_g_ne]
      ring
    let sv : ℝ := if 0 ≤ det2Linear L_i then 1 else -1
    have hsv_sign : sv = 1 ∨ sv = -1 := by
      by_cases h0 : 0 ≤ det2Linear L_i <;> simp [sv, h0]
    have hsv_det : c_det' ≤ sv * det2Linear L_i := by
      have hsv_abs : sv * det2Linear L_i = |det2Linear L_i| := by
        dsimp [sv]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · push_neg at h0
          rw [neg_one_mul, abs_of_neg h0]
      rw [hsv_abs, hdet_Li, abs_mul, abs_neg, abs_of_pos hr_g_pos]
      have hprod : c_grad * (c_imm / 2) ≤ r_g * |V i| :=
        mul_le_mul hr_g_lb hVi_lb (by positivity) (le_of_lt hr_g_pos)
      linarith only [hc_det'_def, hprod]
    let M₁' : ℝ := 2 * M₁
    have hM₁'_ge : 1 ≤ M₁' := by
      dsimp [M₁']
      linarith only [hM₁_ge]
    have hLi_ub : ∀ u : ℝ × ℝ, polarRadius (L_i u) ≤ M₁' * polarRadius u := by
      intro u
      calc polarRadius (L_i u)
          = polarRadius (π_ih (fderiv ℝ Δ z u)) := rfl
        _ ≤ 2 * ‖fderiv ℝ Δ z u‖ := hπ_ih_pr _
        _ ≤ 2 * (M₁ * polarRadius u) :=
            mul_le_mul_of_nonneg_left (hΔ_fderiv_ub z hz_d2 u) (by norm_num)
        _ = M₁' * polarRadius u := by dsimp [M₁']; ring
    let ε' : ℝ := 4 * δ_gp + 16 * M₂ / ((R : ℝ) ^ 2)
    have hε'_nonneg : 0 ≤ ε' := by positivity
    have hε'_ub : ε' ≤ min (M₁' / (R : ℝ)) (c_det' / (24 * M₁' * (R : ℝ))) := by
      have h_tay_mdet' : 16 * M₂ / ((R : ℝ) ^ 2) ≤ m_det' / (R : ℝ) := by
        have h1 : 16 * M₂ < (R : ℝ) * m_det' := (div_lt_iff₀ hm_det'_pos).mp hB_det'
        rw [div_le_div_iff₀ (pow_pos hR_pos 2) hR_pos]
        have hprod := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hR_pos)
        have heq : ((R : ℝ) * m_det') * (R : ℝ) = m_det' * (R : ℝ) ^ 2 := by ring
        linarith only [hprod, heq]
      have hd_mdet' : 4 * δ_gp ≤ m_det' / (R : ℝ) := by
        calc 4 * δ_gp ≤ 4 * (m_det' / (4 * (R : ℝ))) :=
              mul_le_mul_of_nonneg_left hδ_le_det' (by norm_num)
          _ = m_det' / (R : ℝ) := by ring
      refine le_min ?_ ?_
      · have h_le1 : m_det' / (R : ℝ) ≤ M₁ / (R : ℝ) :=
          div_le_div_of_nonneg_right hm_det'_le1 (le_of_lt hR_pos)
        have hsum : M₁ / (R : ℝ) + M₁ / (R : ℝ) = M₁' / (R : ℝ) := by
          dsimp [M₁']
          ring
        dsimp [ε']
        linarith only [h_tay_mdet', hd_mdet', h_le1, hsum]
      · have h_le2 : m_det' / (R : ℝ) ≤ (c_det' / (96 * M₁)) / (R : ℝ) :=
          div_le_div_of_nonneg_right hm_det'_le2 (le_of_lt hR_pos)
        have hsum : (c_det' / (96 * M₁)) / (R : ℝ) + (c_det' / (96 * M₁)) / (R : ℝ) =
            c_det' / (24 * M₁' * (R : ℝ)) := by
          dsimp [M₁']
          ring
        dsimp [ε']
        linarith only [h_tay_mdet', hd_mdet', h_le2, hsum]
    refine ⟨i, sv, hsv_sign, ?_⟩
    intro t ht hv_in_t
    have ⟨ht1_lt, ht21_lt, ht22_lt, _, he12, _, he31, harea⟩ := hM_tri t ht
    have ⟨hPt1_d2, hPt21_d2, hPt22_d2⟩ := hVert_mem_disk2 t ht
    let e₁ : ℝ × ℝ := P t.2.1 - P t.1
    let e₂ : ℝ × ℝ := P t.2.2 - P t.1
    have he₂_pr : polarRadius e₂ ≤ 2 / (R : ℝ) := by
      dsimp [e₂]
      rw [h_pr_sub_comm]
      exact he31
    let W₁ : ℝ × ℝ := π_ih (X t.2.1 - X t.1)
    let W₂ : ℝ × ℝ := π_ih (X t.2.2 - X t.1)
    have hPt1_z_pr : polarRadius (P t.1 - z) ≤ 2 / (R : ℝ) :=
      hVert_pr_sub t ht t.1 (by simp) v hv_in_t
    have htay_t1 : ‖Δ (P t.1) - Δ z - fderiv ℝ Δ z (P t.1 - z)‖ ≤ 4 * M₂ / ((R : ℝ) ^ 2) := by
      have htay := (hΔ_lip_taylor z hz_d2 (P t.1) hPt1_d2).2.2
      have hsq : (polarRadius (P t.1 - z)) ^ 2 ≤ (2 / (R : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (h_pr_nonneg (P t.1 - z)) hPt1_z_pr 2
      calc ‖Δ (P t.1) - Δ z - fderiv ℝ Δ z (P t.1 - z)‖
          ≤ M₂ * (polarRadius (P t.1 - z)) ^ 2 := htay
        _ ≤ M₂ * (2 / (R : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hM₂_pos)
        _ = 4 * M₂ / ((R : ℝ) ^ 2) := by ring
    have hW_err' : ∀ (u : ℕ), u < hexPolarNumVerts R → P u ∈ disk2 →
        u ∈ [t.1, t.2.1, t.2.2] →
        polarRadius (π_ih (X u - X t.1) - L_i (P u - P t.1)) ≤ ε' := by
      intro u hu_lt hPu_d2 hu_mem
      have hPu_z_pr : polarRadius (P u - z) ≤ 2 / (R : ℝ) :=
        hVert_pr_sub t ht u hu_mem v hv_in_t
      have htay_u : ‖Δ (P u) - Δ z - fderiv ℝ Δ z (P u - z)‖ ≤ 4 * M₂ / ((R : ℝ) ^ 2) := by
        have htay := (hΔ_lip_taylor z hz_d2 (P u) hPu_d2).2.2
        have hsq : (polarRadius (P u - z)) ^ 2 ≤ (2 / (R : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (h_pr_nonneg (P u - z)) hPu_z_pr 2
        calc ‖Δ (P u) - Δ z - fderiv ℝ Δ z (P u - z)‖
            ≤ M₂ * (polarRadius (P u - z)) ^ 2 := htay
          _ ≤ M₂ * (2 / (R : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hM₂_pos)
          _ = 4 * M₂ / ((R : ℝ) ^ 2) := by ring
      have h_lin_sub : fderiv ℝ Δ z (P u - P t.1) =
          fderiv ℝ Δ z (P u - z) - fderiv ℝ Δ z (P t.1 - z) := by
        have h_p : P u - P t.1 = (P u - z) - (P t.1 - z) := by abel
        rw [h_p, map_sub]
      have h_split4 : (X u - X t.1) - fderiv ℝ Δ z (P u - P t.1) =
          ((X u - X₀ u) - (X t.1 - X₀ t.1)) +
          ((Δ (P u) - Δ z - fderiv ℝ Δ z (P u - z)) -
           (Δ (P t.1) - Δ z - fderiv ℝ Δ z (P t.1 - z))) := by
        rw [h_lin_sub]
        dsimp [X₀]
        abel
      have hn_tot : ‖(X u - X t.1) - fderiv ℝ Δ z (P u - P t.1)‖ ≤
          2 * δ_gp + 8 * M₂ / ((R : ℝ) ^ 2) := by
        rw [h_split4]
        have hn_a : ‖(X u - X₀ u) - (X t.1 - X₀ t.1)‖ ≤ 2 * δ_gp := by
          calc ‖(X u - X₀ u) - (X t.1 - X₀ t.1)‖
              ≤ ‖X u - X₀ u‖ + ‖X t.1 - X₀ t.1‖ := norm_sub_le _ _
            _ ≤ δ_gp + δ_gp := add_le_add (hX_dist u hu_lt) (hX_dist t.1 ht1_lt)
            _ = 2 * δ_gp := by ring
        have hn_b : ‖(Δ (P u) - Δ z - fderiv ℝ Δ z (P u - z)) -
            (Δ (P t.1) - Δ z - fderiv ℝ Δ z (P t.1 - z))‖ ≤
            8 * M₂ / ((R : ℝ) ^ 2) := by
          calc ‖(Δ (P u) - Δ z - fderiv ℝ Δ z (P u - z)) -
                (Δ (P t.1) - Δ z - fderiv ℝ Δ z (P t.1 - z))‖
              ≤ ‖Δ (P u) - Δ z - fderiv ℝ Δ z (P u - z)‖ +
                ‖Δ (P t.1) - Δ z - fderiv ℝ Δ z (P t.1 - z)‖ := norm_sub_le _ _
            _ ≤ 4 * M₂ / ((R : ℝ) ^ 2) + 4 * M₂ / ((R : ℝ) ^ 2) :=
                add_le_add htay_u htay_t1
            _ = 8 * M₂ / ((R : ℝ) ^ 2) := by ring
        exact le_trans (norm_add_le _ _) (add_le_add hn_a hn_b)
      have h_map_eq : π_ih (X u - X t.1) - L_i (P u - P t.1) =
          π_ih ((X u - X t.1) - fderiv ℝ Δ z (P u - P t.1)) := by
        dsimp [L_i]
        rw [← map_sub]
      rw [h_map_eq]
      calc polarRadius (π_ih ((X u - X t.1) - fderiv ℝ Δ z (P u - P t.1)))
          ≤ 2 * ‖(X u - X t.1) - fderiv ℝ Δ z (P u - P t.1)‖ := hπ_ih_pr _
        _ ≤ 2 * (2 * δ_gp + 8 * M₂ / ((R : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hn_tot (by norm_num)
        _ = ε' := by dsimp [ε']; ring
    have hpos := hDet2_pert e₁ e₂ L_i W₁ W₂ sv c_det' M₁' ε'
      hsv_sign hc_det'_pos hM₁'_ge hε'_nonneg he12 he₂_pr harea
      hsv_det hLi_ub
      (hW_err' t.2.1 ht21_lt hPt21_d2 (by simp))
      (hW_err' t.2.2 ht22_lt hPt22_d2 (by simp)) hε'_ub
    have hW₁_eq : W₁ = ((X t.2.1).1 i - (X t.1).1 i, (X t.2.1).2 - (X t.1).2) := by
      change π_ih (X t.2.1 - X t.1) = _
      rw [map_sub]
      rfl
    have hW₂_eq : W₂ = ((X t.2.2).1 i - (X t.1).1 i, (X t.2.2).2 - (X t.1).2) := by
      change π_ih (X t.2.2 - X t.1) = _
      rw [map_sub]
      rfl
    rw [hW₁_eq, hW₂_eq] at hpos
    exact hpos


theorem hex_polar_dir_edges_and_collar_skeleton (R : ℕ) (hR : 2 ≤ R) :
    (hexPolarDirEdges R).Nodup ∧
    (∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R) ∧
    (∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2]) ∧
    (∀ m < 6 * R - 1,
      ∃ T ∈ hexPolarTriangles R,
        (hexPolarNumIntVerts R + m) ∈ [T.1, T.2.1, T.2.2] ∧
        (hexPolarNumIntVerts R + m + 1) ∈ [T.1, T.2.1, T.2.2]) ∧
    ((plCollarEdges R).length = 6 * (2 * R - 1) ∧
      (plCollarEdges R).Nodup ∧
      (plCollarEdges R).getD 0 (0, 0) = (hexPolarRingStart (R - 1), hexPolarRingStart R) ∧
      (∀ e ∈ plCollarEdges R,
        hexPolarRingStart (R - 1) ≤ e.1 ∧ e.1 < hexPolarNumIntVerts R ∧
        hexPolarNumIntVerts R ≤ e.2 ∧ e.2 < hexPolarNumVerts R)) ∧
    (∀ (X : ℕ → R3 × ℝ) (t : ℝ),
      (∀ v < hexPolarNumIntVerts R, t < (X v).2) →
      (∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 < t) →
      List.Perm (activeTransitionPairs R X t)
        ((List.range (plCollarEdges R).length).map (fun m =>
          ((plCollarEdges R).getD m (0, 0),
           (plCollarEdges R).getD ((m + 1) % (plCollarEdges R).length) (0, 0))))) :=
by
  let rs := hexPolarRingStart
  let V_int := hexPolarNumIntVerts R
  let V := hexPolarNumVerts R

  have hrs0 : rs 0 = 0 := rfl
  have hrs1 : rs 1 = 1 := rfl
  have hrs2 : rs 2 = 7 := rfl

  have hrs_succ : ∀ m : ℕ, 1 ≤ m → rs (m + 1) = rs m + 6 * m := by
    intro m hm
    rcases m with _ | d
    · omega
    · dsimp only [rs]
      unfold hexPolarRingStart
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring

  have hrs_lt_succ : ∀ m : ℕ, rs m < rs (m + 1) := by
    intro m
    rcases m with _ | d
    · decide
    · have h := hrs_succ (d + 1) (by omega)
      omega

  have hrs_mono : ∀ {a b : ℕ}, a ≤ b → rs a ≤ rs b := by
    intro a b hab
    induction b with
    | zero =>
        have ha : a = 0 := by omega
        subst ha; exact le_rfl
    | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ih (by omega)) (le_of_lt (hrs_lt_succ b))

  have hrs_R : rs R = V_int := by
    dsimp only [rs, V_int]
    unfold hexPolarRingStart hexPolarNumIntVerts
    rw [if_neg (by omega : R ≠ 0)]
    ring

  have hrs_R1 : rs (R + 1) = V := by
    dsimp only [rs, V]
    unfold hexPolarRingStart hexPolarNumVerts
    rw [if_neg (by omega : R + 1 ≠ 0)]
    have hsub : R + 1 - 1 = R := by omega
    rw [hsub]

  let InRing : ℕ → ℕ → Prop := fun m u => rs m ≤ u ∧ u < rs (m + 1)
  let ringV : ℕ → ℕ → ℕ := fun m x => rs m + x % (6 * m)
  let inV : ℕ → ℕ → ℕ → ℕ := fun j s k => ringV (j - 1) ((j - 1) * s + k)
  let outV : ℕ → ℕ → ℕ → ℕ := fun j s k => ringV j (j * s + k)

  have h_inRing_zero : InRing 0 0 := ⟨by decide, by decide⟩

  have h_inRing_ringV : ∀ m : ℕ, 1 ≤ m → ∀ x : ℕ, InRing m (ringV m x) := by
    intro m hm x
    dsimp only [InRing, ringV]
    have hmod : x % (6 * m) < 6 * m := Nat.mod_lt x (by omega)
    have hsucc := hrs_succ m hm
    omega

  have h_inRing_unique : ∀ {m₁ m₂ u : ℕ}, InRing m₁ u → InRing m₂ u → m₁ = m₂ := by
    intro m₁ m₂ u h1 h2
    dsimp only [InRing] at h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : rs (m₁ + 1) ≤ rs m₂ := hrs_mono (by omega)
      omega
    · have hle : rs (m₂ + 1) ≤ rs m₁ := hrs_mono (by omega)
      omega

  have h_ringV_sector_wrap : ∀ (m s : ℕ), 1 ≤ m → s < 6 →
      ringV m (m * s + m) = ringV m (m * ((s + 1) % 6) + 0) := by
    intro m s hm hs
    dsimp only [ringV]
    have h1 : m * s + m = m * (s + 1) := by ring
    have h2 : 6 * m = m * 6 := by ring
    rw [h1, h2, Nat.mul_mod_mul_left]
    have hs1 : (s + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hlt : m * ((s + 1) % 6) + 0 < m * 6 := by nlinarith
    rw [Nat.mod_eq_of_lt hlt]
    omega

  have h_ringV_prev_wrap : ∀ (m s : ℕ), 1 ≤ m → s < 6 →
      ringV m (m * ((s + 5) % 6) + m) = ringV m (m * s + 0) := by
    intro m s hm hs
    have hs5 : (s + 5) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hmod : ((s + 5) % 6 + 1) % 6 = s := by omega
    have hw := h_ringV_sector_wrap m ((s + 5) % 6) hm hs5
    rwa [hmod] at hw

  have h_mod_add_ne_self : ∀ (y d n : ℕ), 0 < d → d < n → (y + d) % n ≠ y % n := by
    intro y d n hd0 hdn heq
    have h1 := Nat.div_add_mod y n
    have h2 := Nat.div_add_mod (y + d) n
    rw [heq] at h2
    by_cases hle : (y + d) / n ≤ y / n
    · have hmul : n * ((y + d) / n) ≤ n * (y / n) := Nat.mul_le_mul_left n hle
      omega
    · have hmul : n * (y / n + 1) ≤ n * ((y + d) / n) := Nat.mul_le_mul_left n (by omega)
      have hexp : n * (y / n + 1) = n * (y / n) + n := by ring
      omega

  have h_mul_add_inj : ∀ (m : ℕ), 0 < m → ∀ {s₁ k₁ s₂ k₂ : ℕ},
      k₁ < m → k₂ < m → m * s₁ + k₁ = m * s₂ + k₂ → s₁ = s₂ ∧ k₁ = k₂ := by
    intro m hm s₁ k₁ s₂ k₂ hk1 hk2 heq
    have hd := congrArg (· / m) heq
    rw [Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt hk1, Nat.div_eq_of_lt hk2] at hd
    have hs_eq : s₁ = s₂ := by omega
    subst hs_eq
    exact ⟨rfl, by omega⟩

  have h_outV_no_wrap : ∀ (j s k : ℕ), 1 ≤ j → s < 6 → k < j →
      outV j s k = rs j + (j * s + k) := by
    intro j s k hj hs hk
    dsimp only [outV, ringV]
    have hlt : j * s + k < 6 * j := by nlinarith
    rw [Nat.mod_eq_of_lt hlt]

  have h_flatMap_assoc : ∀ {α β γ : Type} (L : List α) (f : α → List β) (g : β → List γ),
      (L.flatMap f).flatMap g = L.flatMap (fun a => (f a).flatMap g) := by
    intro α β γ L f g
    induction L with
    | nil => rfl
    | cons a as ih => rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]

  have h_nodup_flatMap_proj : ∀ {α β : Type} (L : List α) (f : α → List β) (π : β → α),
      L.Nodup →
      (∀ a ∈ L, (f a).Nodup) →
      (∀ a ∈ L, ∀ b ∈ f a, π b = a) →
      (L.flatMap f).Nodup := by
    intro α β L f π
    induction L with
    | nil => intros; simp
    | cons a as ih =>
        intro hL hf hπ
        rw [List.nodup_cons] at hL
        rcases hL with ⟨ha_not, has_nd⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hf a (by simp),
          ih has_nd (fun x hx => hf x (by simp [hx])) (fun x hx b hb => hπ x (by simp [hx]) b hb),
          ?_⟩
        intro b hb1 b' hb2 hbe
        subst hbe
        rcases List.mem_flatMap.mp hb2 with ⟨a', ha'_mem, hb_a'⟩
        have h1 : π b = a := hπ a (by simp) b hb1
        have h2 : π b = a' := hπ a' (by simp [ha'_mem]) b hb_a'
        rw [h1] at h2
        subst h2
        exact ha_not ha'_mem

  
  
  
  let triOfIdx : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
    let kind := x.1; let j := x.2.1; let s := x.2.2.1; let k := x.2.2.2.1
    bif (kind == 0) then (0, 1 + s, 1 + (s + 1) % 6)
    else bif (kind == 1) then (inV j s k, outV j s k, outV j s (k + 1))
    else (inV j s k, outV j s (k + 1), inV j s (k + 1))

  let evalDirEdge : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ := fun x =>
    let T := triOfIdx x
    let slot := x.2.2.2.2
    bif (slot == 0) then (T.1, T.2.1)
    else bif (slot == 1) then (T.2.1, T.2.2)
    else (T.2.2, T.1)

  let edgeRings : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ := fun x =>
    let kind := x.1; let j := x.2.1; let slot := x.2.2.2.2
    bif (kind == 0) then
      bif (slot == 0) then (0, 1) else bif (slot == 1) then (1, 1) else (1, 0)
    else bif (kind == 1) then
      bif (slot == 0) then (j - 1, j) else bif (slot == 1) then (j, j) else (j, j - 1)
    else
      bif (slot == 0) then (j - 1, j) else bif (slot == 1) then (j, j - 1) else (j - 1, j - 1)

  let isFwdIdx : ℕ × ℕ × ℕ × ℕ × ℕ → Bool := fun x =>
    let kind := x.1; let slot := x.2.2.2.2
    bif (kind == 0) then ((slot == 0) || (slot == 1))
    else bif (kind == 1) then ((slot == 0) || (slot == 1))
    else (slot == 0)

  let revEdgeIdx : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ := fun x =>
    let kind := x.1; let j := x.2.1; let s := x.2.2.1; let k := x.2.2.2.1; let slot := x.2.2.2.2
    bif (kind == 0) then
      bif (slot == 0) then (0, 1, (s + 5) % 6, 0, 2)
      else bif (slot == 1) then (2, 2, s, 0, 2)
      else (0, 1, (s + 1) % 6, 0, 0)
    else bif (kind == 1) then
      bif (slot == 0) then
        bif (k == 0) then (1, j, (s + 5) % 6, j - 1, 2)
        else (2, j, s, k - 1, 1)
      else bif (slot == 1) then
        bif (j == R) then (1, R, s, k, 1)
        else (2, j + 1, s, k, 2)
      else
        bif (k == j - 1) then (1, j, (s + 1) % 6, 0, 0)
        else (2, j, s, k, 0)
    else
      bif (slot == 0) then (1, j, s, k, 2)
      else bif (slot == 1) then (1, j, s, k + 1, 0)
      else
        bif (j == 2) then (0, 1, s, 0, 1)
        else (1, j - 1, s, k, 1)

  let ValidEdgeIdx : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun x =>
    x.2.2.2.2 < 3 ∧ x.2.2.1 < 6 ∧
    ((x.1 = 0 ∧ x.2.1 = 1 ∧ x.2.2.2.1 = 0) ∨
     (x.1 = 1 ∧ 2 ≤ x.2.1 ∧ x.2.1 ≤ R ∧ x.2.2.2.1 < x.2.1) ∨
     (x.1 = 2 ∧ 2 ≤ x.2.1 ∧ x.2.1 ≤ R ∧ x.2.2.2.1 < x.2.1 - 1))

  let isBdyChord : ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun x =>
    x.1 = 1 ∧ x.2.1 = R ∧ x.2.2.2.2 = 1

  let mkSlots : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) := fun kind j s k =>
    [(kind, j, s, k, 0), (kind, j, s, k, 1), (kind, j, s, k, 2)]

  let fanIdx := (List.range 6).flatMap (fun s => mkSlots 0 1 s 0)
  let stripSecIdx : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) := fun j s =>
    (List.range j).flatMap (fun k => mkSlots 1 j s k) ++
    (List.range (j - 1)).flatMap (fun k => mkSlots 2 j s k)
  let stripIdx := ((List.range (R - 1)).map (fun d => d + 2)).flatMap (fun j =>
    (List.range 6).flatMap (fun s => stripSecIdx j s))
  let allEdgeIdx := fanIdx ++ stripIdx

  have h_dirEdges_eq : allEdgeIdx.map evalDirEdge = hexPolarDirEdges R := by
    dsimp only [allEdgeIdx, fanIdx, stripIdx, stripSecIdx]
    unfold hexPolarDirEdges hexPolarTriangles
    rw [if_neg (by omega : R ≠ 0)]
    let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) := fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
    change List.map evalDirEdge
        ((List.range 6).flatMap (fun s => mkSlots 0 1 s 0) ++
          ((List.range (R - 1)).map (fun d => d + 2)).flatMap (fun j =>
            (List.range 6).flatMap (fun s =>
              (List.range j).flatMap (fun k => mkSlots 1 j s k) ++
              (List.range (j - 1)).flatMap (fun k => mkSlots 2 j s k))))
      = ((List.range 6).map (fun s => (0, 1 + s, 1 + (s + 1) % 6)) ++
          ((List.range (R - 1)).map (fun d => d + 2)).flatMap (fun j =>
            (List.range 6).flatMap (fun s =>
              (List.range j).map (fun k => (inV j s k, outV j s k, outV j s (k + 1))) ++
              (List.range (j - 1)).map (fun k => (inV j s k, outV j s (k + 1), inV j s (k + 1)))))).flatMap
          triEdges
    rw [List.map_append, List.flatMap_append]
    have h_fan_eq : List.map evalDirEdge ((List.range 6).flatMap (fun s => mkSlots 0 1 s 0)) =
        ((List.range 6).map (fun s => (0, 1 + s, 1 + (s + 1) % 6))).flatMap triEdges := by
      rw [List.map_flatMap, List.flatMap_map]
      rfl
    have h_strip_eq : List.map evalDirEdge
        (((List.range (R - 1)).map (fun d => d + 2)).flatMap (fun j =>
          (List.range 6).flatMap (fun s =>
            (List.range j).flatMap (fun k => mkSlots 1 j s k) ++
            (List.range (j - 1)).flatMap (fun k => mkSlots 2 j s k)))) =
        (((List.range (R - 1)).map (fun d => d + 2)).flatMap (fun j =>
          (List.range 6).flatMap (fun s =>
            (List.range j).map (fun k => (inV j s k, outV j s k, outV j s (k + 1))) ++
            (List.range (j - 1)).map (fun k => (inV j s k, outV j s (k + 1), inV j s (k + 1)))))).flatMap
          triEdges := by
      rw [List.map_flatMap, h_flatMap_assoc]
      apply List.flatMap_congr
      intro j _
      rw [List.map_flatMap, h_flatMap_assoc]
      apply List.flatMap_congr
      intro s _
      rw [List.map_append, List.flatMap_append,
        List.map_flatMap, List.flatMap_map,
        List.map_flatMap, List.flatMap_map]
      rfl
    rw [h_fan_eq, h_strip_eq]

  have h_mkSlots_nd : ∀ kind j s k : ℕ, (mkSlots kind j s k).Nodup := by
    intro kind j s k
    simp [mkSlots]

  have h_allEdgeIdx_nd : allEdgeIdx.Nodup := by
    dsimp only [allEdgeIdx]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fanIdx]
      exact h_nodup_flatMap_proj (List.range 6) _ (fun x => x.2.2.1)
        List.nodup_range (fun s _ => h_mkSlots_nd 0 1 s 0)
        (fun s _ b hb => by
          simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> rfl)
    · dsimp only [stripIdx]
      have h_j_nd : ((List.range (R - 1)).map (fun d => d + 2)).Nodup :=
        List.nodup_range.map (fun a b h => by omega)
      refine h_nodup_flatMap_proj _ _ (fun x => x.2.1) h_j_nd ?_ ?_
      · intro j _
        refine h_nodup_flatMap_proj (List.range 6) _ (fun x => x.2.2.1) List.nodup_range ?_ ?_
        · intro s _
          dsimp only [stripSecIdx]
          rw [List.nodup_append]
          refine ⟨?_, ?_, ?_⟩
          · exact h_nodup_flatMap_proj (List.range j) _ (fun x => x.2.2.2.1) List.nodup_range
              (fun k _ => h_mkSlots_nd 1 j s k)
              (fun k _ b hb => by
                simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl | rfl <;> rfl)
          · exact h_nodup_flatMap_proj (List.range (j - 1)) _ (fun x => x.2.2.2.1) List.nodup_range
              (fun k _ => h_mkSlots_nd 2 j s k)
              (fun k _ b hb => by
                simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl | rfl <;> rfl)
          · intro a ha b hb hab
            subst hab
            rcases List.mem_flatMap.mp ha with ⟨k₁, _, ha'⟩
            rcases List.mem_flatMap.mp hb with ⟨k₂, _, hb'⟩
            simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
            have h1 : a.1 = 1 := by rcases ha' with rfl | rfl | rfl <;> rfl
            have h2 : a.1 = 2 := by rcases hb' with rfl | rfl | rfl <;> rfl
            omega
        · intro s _ b hb
          dsimp only [stripSecIdx] at hb
          rcases List.mem_append.mp hb with hb1 | hb2
          · rcases List.mem_flatMap.mp hb1 with ⟨k, _, hb'⟩
            simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb'
            rcases hb' with rfl | rfl | rfl <;> rfl
          · rcases List.mem_flatMap.mp hb2 with ⟨k, _, hb'⟩
            simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb'
            rcases hb' with rfl | rfl | rfl <;> rfl
      · intro j _ b hb
        rcases List.mem_flatMap.mp hb with ⟨s, _, hbs⟩
        dsimp only [stripSecIdx] at hbs
        rcases List.mem_append.mp hbs with hb1 | hb2
        · rcases List.mem_flatMap.mp hb1 with ⟨k, _, hb'⟩
          simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl | rfl <;> rfl
        · rcases List.mem_flatMap.mp hb2 with ⟨k, _, hb'⟩
          simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl | rfl <;> rfl
    · intro a ha b hb hab
      subst hab
      dsimp only [fanIdx] at ha
      rcases List.mem_flatMap.mp ha with ⟨s₁, _, ha'⟩
      simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at ha'
      have ha0 : a.1 = 0 := by rcases ha' with rfl | rfl | rfl <;> rfl
      dsimp only [stripIdx] at hb
      rcases List.mem_flatMap.mp hb with ⟨j, _, hbj⟩
      rcases List.mem_flatMap.mp hbj with ⟨s₂, _, hbs⟩
      dsimp only [stripSecIdx] at hbs
      rcases List.mem_append.mp hbs with hb1 | hb2
      · rcases List.mem_flatMap.mp hb1 with ⟨k, _, hb'⟩
        simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb'
        have ha1 : a.1 = 1 := by rcases hb' with rfl | rfl | rfl <;> rfl
        omega
      · rcases List.mem_flatMap.mp hb2 with ⟨k, _, hb'⟩
        simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false] at hb'
        have ha2 : a.1 = 2 := by rcases hb' with rfl | rfl | rfl <;> rfl
        omega

  have h_mem_mkSlots : ∀ (x : ℕ × ℕ × ℕ × ℕ × ℕ) (kind j s k : ℕ),
      x ∈ mkSlots kind j s k ↔
        x.1 = kind ∧ x.2.1 = j ∧ x.2.2.1 = s ∧ x.2.2.2.1 = k ∧ x.2.2.2.2 < 3 := by
    rintro ⟨a, b, c, d, e⟩ kind j s k
    simp only [mkSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) <;>
        exact ⟨rfl, rfl, rfl, rfl, by omega⟩
    · rintro ⟨rfl, rfl, rfl, rfl, he⟩
      have he3 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases he3 with rfl | rfl | rfl <;> simp

  have h_mem_allEdgeIdx : ∀ x : ℕ × ℕ × ℕ × ℕ × ℕ, x ∈ allEdgeIdx ↔ ValidEdgeIdx x := by
    rintro ⟨kind, j, s, k, slot⟩
    dsimp only [allEdgeIdx, fanIdx, stripIdx, stripSecIdx, ValidEdgeIdx]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, h_mem_mkSlots]
    constructor
    · rintro (⟨s', hs', rfl, rfl, rfl, rfl, hslot⟩ |
              ⟨j', ⟨d, hd, rfl⟩, s', hs', hsec⟩)
      · exact ⟨hslot, hs', Or.inl ⟨rfl, rfl, rfl⟩⟩
      · rcases hsec with ⟨k', hk', rfl, rfl, rfl, rfl, hslot⟩ | ⟨k', hk', rfl, rfl, rfl, rfl, hslot⟩
        · exact ⟨hslot, hs', Or.inr (Or.inl ⟨rfl, by omega, by omega, hk'⟩)⟩
        · exact ⟨hslot, hs', Or.inr (Or.inr ⟨rfl, by omega, by omega, hk'⟩)⟩
    · rintro ⟨hslot, hs, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, hjR, hk⟩ | ⟨rfl, hj2, hjR, hk⟩⟩
      · exact Or.inl ⟨s, hs, rfl, rfl, rfl, rfl, hslot⟩
      · exact Or.inr ⟨j, ⟨j - 2, by omega, by omega⟩, s, hs, Or.inl ⟨k, hk, rfl, rfl, rfl, rfl, hslot⟩⟩
      · exact Or.inr ⟨j, ⟨j - 2, by omega, by omega⟩, s, hs, Or.inr ⟨k, hk, rfl, rfl, rfl, rfl, hslot⟩⟩

  have h_edgeRings_spec : ∀ x, ValidEdgeIdx x →
      InRing (edgeRings x).1 (evalDirEdge x).1 ∧ InRing (edgeRings x).2 (evalDirEdge x).2 := by
    rintro ⟨kind, j, s, k, slot⟩ hx
    dsimp only [ValidEdgeIdx] at hx
    rcases hx with ⟨hslot, hs, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, _, _⟩ | ⟨rfl, hj2, _, _⟩
    · have h1s : InRing 1 (1 + s) := by
        dsimp only [InRing]; rw [hrs1, hrs2]; omega
      have h1s1 : InRing 1 (1 + (s + 1) % 6) := by
        dsimp only [InRing]; rw [hrs1, hrs2]
        have hm : (s + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
        omega
      rcases hslot3 with rfl | rfl | rfl
      · exact ⟨h_inRing_zero, h1s⟩
      · exact ⟨h1s, h1s1⟩
      · exact ⟨h1s1, h_inRing_zero⟩
    · have hin : InRing (j - 1) (inV j s k) := h_inRing_ringV (j - 1) (by omega) _
      have hout0 : InRing j (outV j s k) := h_inRing_ringV j (by omega) _
      have hout1 : InRing j (outV j s (k + 1)) := h_inRing_ringV j (by omega) _
      rcases hslot3 with rfl | rfl | rfl
      · exact ⟨hin, hout0⟩
      · exact ⟨hout0, hout1⟩
      · exact ⟨hout1, hin⟩
    · have hin0 : InRing (j - 1) (inV j s k) := h_inRing_ringV (j - 1) (by omega) _
      have hout1 : InRing j (outV j s (k + 1)) := h_inRing_ringV j (by omega) _
      have hin1 : InRing (j - 1) (inV j s (k + 1)) := h_inRing_ringV (j - 1) (by omega) _
      rcases hslot3 with rfl | rfl | rfl
      · exact ⟨hin0, hout1⟩
      · exact ⟨hout1, hin1⟩
      · exact ⟨hin1, hin0⟩

  have h_edgeRings_eq : ∀ {x y}, ValidEdgeIdx x → ValidEdgeIdx y →
      evalDirEdge x = evalDirEdge y → edgeRings x = edgeRings y := by
    intro x y hx hy heq
    obtain ⟨hx1, hx2⟩ := h_edgeRings_spec x hx
    obtain ⟨hy1, hy2⟩ := h_edgeRings_spec y hy
    rw [heq] at hx1 hx2
    exact Prod.ext (h_inRing_unique hx1 hy1) (h_inRing_unique hx2 hy2)

  have h_rev_props : ∀ x, ValidEdgeIdx x → ¬ isBdyChord x →
      ValidEdgeIdx (revEdgeIdx x) ∧
      ¬ isBdyChord (revEdgeIdx x) ∧
      revEdgeIdx (revEdgeIdx x) = x ∧
      evalDirEdge (revEdgeIdx x) = ((evalDirEdge x).2, (evalDirEdge x).1) ∧
      isFwdIdx (revEdgeIdx x) = !isFwdIdx x := by
    rintro ⟨kind, j, s, k, slot⟩ hx hnbdy
    dsimp only [ValidEdgeIdx] at hx
    rcases hx with ⟨hslot, hs, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    have hs5_lt : (s + 5) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hs1_lt : (s + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hs51 : ((s + 5) % 6 + 1) % 6 = s := by omega
    have hs15 : ((s + 1) % 6 + 5) % 6 = s := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, hjR, hk⟩ | ⟨rfl, hj2, hjR, hk⟩
    · rcases hslot3 with rfl | rfl | rfl
      · have hrev1 : revEdgeIdx (0, 1, s, 0, 0) = (0, 1, (s + 5) % 6, 0, 2) := rfl
        rw [hrev1]
        dsimp only [ValidEdgeIdx, isBdyChord]
        refine ⟨⟨by omega, hs5_lt, Or.inl ⟨rfl, rfl, rfl⟩⟩,
          fun h => by omega, ?_, ?_, rfl⟩
        · change (0, 1, ((s + 5) % 6 + 1) % 6, 0, 0) = (0, 1, s, 0, 0)
          rw [hs51]
        · change (1 + ((s + 5) % 6 + 1) % 6, 0) = (1 + s, 0)
          rw [hs51]
      · have hrev1 : revEdgeIdx (0, 1, s, 0, 1) = (2, 2, s, 0, 2) := rfl
        rw [hrev1]
        dsimp only [ValidEdgeIdx, isBdyChord]
        refine ⟨⟨by omega, hs, Or.inr (Or.inr ⟨rfl, le_rfl, hR, by omega⟩)⟩,
          fun h => by omega, rfl, ?_, rfl⟩
        change (inV 2 s 1, inV 2 s 0) = (1 + (s + 1) % 6, 1 + s)
        dsimp only [inV, ringV]
        rw [show 2 - 1 = 1 from rfl, hrs1, show 1 * s + 1 = s + 1 by omega,
          show 1 * s + 0 = s by omega, show 6 * 1 = 6 from rfl, Nat.mod_eq_of_lt hs]
      · have hrev1 : revEdgeIdx (0, 1, s, 0, 2) = (0, 1, (s + 1) % 6, 0, 0) := rfl
        rw [hrev1]
        dsimp only [ValidEdgeIdx, isBdyChord]
        refine ⟨⟨by omega, hs1_lt, Or.inl ⟨rfl, rfl, rfl⟩⟩,
          fun h => by omega, ?_, rfl, rfl⟩
        change (0, 1, ((s + 1) % 6 + 5) % 6, 0, 2) = (0, 1, s, 0, 2)
        rw [hs15]
    · rcases hslot3 with rfl | rfl | rfl
      · by_cases hk0 : k = 0
        · subst hk0
          have hrev1 : revEdgeIdx (1, j, s, 0, 0) = (1, j, (s + 5) % 6, j - 1, 2) := rfl
          rw [hrev1]
          have hb_kj : ((j - 1) == (j - 1)) = true := beq_self_eq_true _
          dsimp only [ValidEdgeIdx, isBdyChord]
          refine ⟨⟨by omega, hs5_lt, Or.inr (Or.inl ⟨rfl, hj2, hjR, by omega⟩)⟩,
            fun h => by omega, ?_, ?_, rfl⟩
          · change (bif ((j - 1) == (j - 1)) then (1, j, ((s + 5) % 6 + 1) % 6, 0, 0)
              else (2, j, (s + 5) % 6, j - 1, 0)) = (1, j, s, 0, 0)
            rw [hb_kj]
            change (1, j, ((s + 5) % 6 + 1) % 6, 0, 0) = (1, j, s, 0, 0)
            rw [hs51]
          · change (outV j ((s + 5) % 6) (j - 1 + 1), inV j ((s + 5) % 6) (j - 1)) =
              (outV j s 0, inV j s 0)
            have hj_add : j - 1 + 1 = j := by omega
            rw [hj_add]
            dsimp only [outV, inV]
            rw [h_ringV_prev_wrap j s (by omega) hs, h_ringV_prev_wrap (j - 1) s (by omega) hs]
        · have hbk0 : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          have hrev1 : revEdgeIdx (1, j, s, k, 0) = (2, j, s, k - 1, 1) := by
            change (bif (k == 0) then (1, j, (s + 5) % 6, j - 1, 2) else (2, j, s, k - 1, 1)) = _
            rw [hbk0]; rfl
          rw [hrev1]
          have hk_add : k - 1 + 1 = k := by omega
          dsimp only [ValidEdgeIdx, isBdyChord]
          refine ⟨⟨by omega, hs, Or.inr (Or.inr ⟨rfl, hj2, hjR, by omega⟩)⟩,
            fun h => by omega, ?_, ?_, rfl⟩
          · change (1, j, s, k - 1 + 1, 0) = (1, j, s, k, 0)
            rw [hk_add]
          · change (outV j s (k - 1 + 1), inV j s (k - 1 + 1)) = (outV j s k, inV j s k)
            rw [hk_add]
      · have hj_ne_R : j ≠ R := fun heq => hnbdy ⟨rfl, heq, rfl⟩
        have hbjR : (j == R) = false := beq_eq_false_iff_ne.mpr hj_ne_R
        have hrev1 : revEdgeIdx (1, j, s, k, 1) = (2, j + 1, s, k, 2) := by
          change (bif (j == R) then (1, R, s, k, 1) else (2, j + 1, s, k, 2)) = _
          rw [hbjR]; rfl
        rw [hrev1]
        have hbj2 : ((j + 1) == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
        dsimp only [ValidEdgeIdx, isBdyChord]
        refine ⟨⟨by omega, hs, Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)⟩,
          fun h => by omega, ?_, rfl, rfl⟩
        change (bif ((j + 1) == 2) then (0, 1, s, 0, 1) else (1, (j + 1) - 1, s, k, 1)) =
          (1, j, s, k, 1)
        rw [hbj2]
        rfl
      · by_cases hkj : k = j - 1
        · subst hkj
          have hb_kj : ((j - 1) == (j - 1)) = true := beq_self_eq_true _
          have hrev1 : revEdgeIdx (1, j, s, j - 1, 2) = (1, j, (s + 1) % 6, 0, 0) := by
            change (bif ((j - 1) == (j - 1)) then (1, j, (s + 1) % 6, 0, 0)
              else (2, j, s, j - 1, 0)) = _
            rw [hb_kj]; rfl
          rw [hrev1]
          dsimp only [ValidEdgeIdx, isBdyChord]
          refine ⟨⟨by omega, hs1_lt, Or.inr (Or.inl ⟨rfl, hj2, hjR, by omega⟩)⟩,
            fun h => by omega, ?_, ?_, rfl⟩
          · change (1, j, ((s + 1) % 6 + 5) % 6, j - 1, 2) = (1, j, s, j - 1, 2)
            rw [hs15]
          · change (inV j ((s + 1) % 6) 0, outV j ((s + 1) % 6) 0) =
              (inV j s (j - 1), outV j s (j - 1 + 1))
            have hj_add : j - 1 + 1 = j := by omega
            rw [hj_add]
            dsimp only [inV, outV]
            rw [← h_ringV_sector_wrap (j - 1) s (by omega) hs,
                ← h_ringV_sector_wrap j s (by omega) hs]
        · have hb_kj : (k == j - 1) = false := beq_eq_false_iff_ne.mpr hkj
          have hrev1 : revEdgeIdx (1, j, s, k, 2) = (2, j, s, k, 0) := by
            change (bif (k == j - 1) then (1, j, (s + 1) % 6, 0, 0) else (2, j, s, k, 0)) = _
            rw [hb_kj]; rfl
          rw [hrev1]
          dsimp only [ValidEdgeIdx, isBdyChord]
          exact ⟨⟨by omega, hs, Or.inr (Or.inr ⟨rfl, hj2, hjR, by omega⟩)⟩,
            fun h => by omega, rfl, rfl, rfl⟩
    · rcases hslot3 with rfl | rfl | rfl
      · have hrev1 : revEdgeIdx (2, j, s, k, 0) = (1, j, s, k, 2) := rfl
        rw [hrev1]
        have hb_kj : (k == j - 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        dsimp only [ValidEdgeIdx, isBdyChord]
        refine ⟨⟨by omega, hs, Or.inr (Or.inl ⟨rfl, hj2, hjR, by omega⟩)⟩,
          fun h => by omega, ?_, rfl, rfl⟩
        change (bif (k == j - 1) then (1, j, (s + 1) % 6, 0, 0) else (2, j, s, k, 0)) =
          (2, j, s, k, 0)
        rw [hb_kj]
        rfl
      · have hrev1 : revEdgeIdx (2, j, s, k, 1) = (1, j, s, k + 1, 0) := rfl
        rw [hrev1]
        have hb_k1 : ((k + 1) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        dsimp only [ValidEdgeIdx, isBdyChord]
        refine ⟨⟨by omega, hs, Or.inr (Or.inl ⟨rfl, hj2, hjR, by omega⟩)⟩,
          fun h => by omega, ?_, rfl, rfl⟩
        change (bif ((k + 1) == 0) then (1, j, (s + 5) % 6, j - 1, 2) else (2, j, s, (k + 1) - 1, 1)) =
          (2, j, s, k, 1)
        rw [hb_k1]
        rfl
      · by_cases hj_eq2 : j = 2
        · subst hj_eq2
          have hk0 : k = 0 := by omega
          subst hk0
          have hrev1 : revEdgeIdx (2, 2, s, 0, 2) = (0, 1, s, 0, 1) := rfl
          rw [hrev1]
          dsimp only [ValidEdgeIdx, isBdyChord]
          refine ⟨⟨by omega, hs, Or.inl ⟨rfl, rfl, rfl⟩⟩,
            fun h => by omega, rfl, ?_, rfl⟩
          change (1 + s, 1 + (s + 1) % 6) = (inV 2 s 0, inV 2 s 1)
          dsimp only [inV, ringV]
          rw [show 2 - 1 = 1 from rfl, hrs1, show 1 * s + 0 = s by omega,
            show 1 * s + 1 = s + 1 by omega, show 6 * 1 = 6 from rfl, Nat.mod_eq_of_lt hs]
        · have hbj2 : (j == 2) = false := beq_eq_false_iff_ne.mpr hj_eq2
          have hrev1 : revEdgeIdx (2, j, s, k, 2) = (1, j - 1, s, k, 1) := by
            change (bif (j == 2) then (0, 1, s, 0, 1) else (1, j - 1, s, k, 1)) = _
            rw [hbj2]; rfl
          rw [hrev1]
          have hbjR : ((j - 1) == R) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hj_add : j - 1 + 1 = j := by omega
          dsimp only [ValidEdgeIdx, isBdyChord]
          refine ⟨⟨by omega, hs, Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)⟩,
            fun h => by omega, ?_, rfl, rfl⟩
          change (bif ((j - 1) == R) then (1, R, s, k, 1) else (2, j - 1 + 1, s, k, 2)) =
            (2, j, s, k, 2)
          rw [hbjR]
          change (2, j - 1 + 1, s, k, 2) = (2, j, s, k, 2)
          rw [hj_add]

  
  have hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (V_int ≤ e.1 ∧ V_int ≤ e.2) ∨ (e.2, e.1) ∈ hexPolarDirEdges R := by
    intro e he
    rw [← h_dirEdges_eq] at he ⊢
    rcases List.mem_map.mp he with ⟨x, hx_mem, rfl⟩
    have hx_val : ValidEdgeIdx x := (h_mem_allEdgeIdx x).mp hx_mem
    by_cases hbdy : isBdyChord x
    · left
      rcases x with ⟨kind, j, s, k, slot⟩
      dsimp only [isBdyChord] at hbdy
      rcases hbdy with ⟨rfl, hj_eq, rfl⟩
      rw [hj_eq]
      change V_int ≤ outV R s k ∧ V_int ≤ outV R s (k + 1)
      dsimp only [outV, ringV]
      rw [hrs_R]
      omega
    · right
      obtain ⟨hrev_val, _, _, hrev_eval, _⟩ := h_rev_props x hx_val hbdy
      rw [← hrev_eval]
      exact List.mem_map.mpr ⟨revEdgeIdx x, (h_mem_allEdgeIdx _).mpr hrev_val, rfl⟩

  
  have h_bkt_01 : ∀ y, ValidEdgeIdx y → isFwdIdx y = true → edgeRings y = (0, 1) →
      ∃ s < 6, y = (0, 1, s, 0, 0) := by
    rintro ⟨kind, j, s, k, slot⟩ hy hfwd hr
    dsimp only [ValidEdgeIdx] at hy
    rcases hy with ⟨hslot, hs, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, _, _⟩ | ⟨rfl, hj2, _, _⟩ <;>
      rcases hslot3 with rfl | rfl | rfl
    · exact ⟨s, hs, rfl⟩
    · cases hr
    · cases hfwd
    · change (j - 1, j) = (0, 1) at hr
      have := Prod.mk.inj hr; omega
    · change (j, j) = (0, 1) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · change (j - 1, j) = (0, 1) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · cases hfwd

  have h_bkt_11 : ∀ y, ValidEdgeIdx y → isFwdIdx y = true → edgeRings y = (1, 1) →
      ∃ s < 6, y = (0, 1, s, 0, 1) := by
    rintro ⟨kind, j, s, k, slot⟩ hy hfwd hr
    dsimp only [ValidEdgeIdx] at hy
    rcases hy with ⟨hslot, hs, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, _, _⟩ | ⟨rfl, hj2, _, _⟩ <;>
      rcases hslot3 with rfl | rfl | rfl
    · cases hr
    · exact ⟨s, hs, rfl⟩
    · cases hfwd
    · change (j - 1, j) = (1, 1) at hr
      have := Prod.mk.inj hr; omega
    · change (j, j) = (1, 1) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · change (j - 1, j) = (1, 1) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · cases hfwd

  have h_bkt_jj : ∀ (j₀ : ℕ), 2 ≤ j₀ → ∀ y, ValidEdgeIdx y → isFwdIdx y = true →
      edgeRings y = (j₀, j₀) → ∃ s < 6, ∃ k < j₀, y = (1, j₀, s, k, 1) := by
    intro j₀ hj₀
    rintro ⟨kind, j, s, k, slot⟩ hy hfwd hr
    dsimp only [ValidEdgeIdx] at hy
    rcases hy with ⟨hslot, hs, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, _, hk⟩ | ⟨rfl, hj2, _, _⟩ <;>
      rcases hslot3 with rfl | rfl | rfl
    · change (0, 1) = (j₀, j₀) at hr
      have := Prod.mk.inj hr; omega
    · change (1, 1) = (j₀, j₀) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · change (j - 1, j) = (j₀, j₀) at hr
      have := Prod.mk.inj hr; omega
    · change (j, j) = (j₀, j₀) at hr
      have hj_eq : j = j₀ := (Prod.mk.inj hr).1
      subst hj_eq
      exact ⟨s, hs, k, hk, rfl⟩
    · cases hfwd
    · change (j - 1, j) = (j₀, j₀) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · cases hfwd

  have h_bkt_step : ∀ (j₀ : ℕ), 2 ≤ j₀ → ∀ y, ValidEdgeIdx y → isFwdIdx y = true →
      edgeRings y = (j₀ - 1, j₀) →
      ∃ s < 6, (∃ k < j₀, y = (1, j₀, s, k, 0)) ∨ (∃ k < j₀ - 1, y = (2, j₀, s, k, 0)) := by
    intro j₀ hj₀
    rintro ⟨kind, j, s, k, slot⟩ hy hfwd hr
    dsimp only [ValidEdgeIdx] at hy
    rcases hy with ⟨hslot, hs, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, _, hk⟩ | ⟨rfl, hj2, _, hk⟩ <;>
      rcases hslot3 with rfl | rfl | rfl
    · change (0, 1) = (j₀ - 1, j₀) at hr
      have := Prod.mk.inj hr; omega
    · change (1, 1) = (j₀ - 1, j₀) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · change (j - 1, j) = (j₀ - 1, j₀) at hr
      have hj_eq : j = j₀ := (Prod.mk.inj hr).2
      subst hj_eq
      exact ⟨s, hs, Or.inl ⟨k, hk, rfl⟩⟩
    · change (j, j) = (j₀ - 1, j₀) at hr
      have := Prod.mk.inj hr; omega
    · cases hfwd
    · change (j - 1, j) = (j₀ - 1, j₀) at hr
      have hj_eq : j = j₀ := (Prod.mk.inj hr).2
      subst hj_eq
      exact ⟨s, hs, Or.inr ⟨k, hk, rfl⟩⟩
    · cases hfwd
    · cases hfwd

  have h_fwd_inj : ∀ x y, ValidEdgeIdx x → ValidEdgeIdx y →
      isFwdIdx x = true → isFwdIdx y = true → evalDirEdge x = evalDirEdge y → x = y := by
    intro x y hx hy hfx hfy heval
    have hrings : edgeRings y = edgeRings x := (h_edgeRings_eq hx hy heval).symm
    rcases x with ⟨kind, j, s₁, k₁, slot⟩
    dsimp only [ValidEdgeIdx] at hx
    rcases hx with ⟨hslot, hs₁, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hj2, _, hk₁⟩ | ⟨rfl, hj2, _, hk₁⟩ <;>
      rcases hslot3 with rfl | rfl | rfl
    · obtain ⟨s₂, _, rfl⟩ := h_bkt_01 y hy hfy hrings
      change (0, 1 + s₁) = (0, 1 + s₂) at heval
      have hs_eq : s₁ = s₂ := by have := (Prod.mk.inj heval).2; omega
      rw [hs_eq]
    · obtain ⟨s₂, _, rfl⟩ := h_bkt_11 y hy hfy hrings
      change (1 + s₁, 1 + (s₁ + 1) % 6) = (1 + s₂, 1 + (s₂ + 1) % 6) at heval
      have hs_eq : s₁ = s₂ := by have := (Prod.mk.inj heval).1; omega
      rw [hs_eq]
    · cases hfx
    · obtain ⟨s₂, hs₂, ⟨k₂, hk₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩⟩ := h_bkt_step j hj2 y hy hfy hrings
      · change (inV j s₁ k₁, outV j s₁ k₁) = (inV j s₂ k₂, outV j s₂ k₂) at heval
        have hout := (Prod.mk.inj heval).2
        rw [h_outV_no_wrap j s₁ k₁ (by omega) hs₁ hk₁,
            h_outV_no_wrap j s₂ k₂ (by omega) hs₂ hk₂] at hout
        obtain ⟨rfl, rfl⟩ := h_mul_add_inj j (by omega) hk₁ hk₂ (Nat.add_left_cancel hout)
        rfl
      · change (inV j s₁ k₁, outV j s₁ k₁) = (inV j s₂ k₂, outV j s₂ (k₂ + 1)) at heval
        have hout := (Prod.mk.inj heval).2
        rw [h_outV_no_wrap j s₁ k₁ (by omega) hs₁ hk₁,
            h_outV_no_wrap j s₂ (k₂ + 1) (by omega) hs₂ (by omega)] at hout
        obtain ⟨rfl, rfl⟩ := h_mul_add_inj j (by omega) hk₁ (by omega : k₂ + 1 < j)
          (Nat.add_left_cancel hout)
        have hin := (Prod.mk.inj heval).1
        dsimp only [inV, ringV] at hin
        rw [← Nat.add_assoc] at hin
        exact False.elim (h_mod_add_ne_self ((j - 1) * s₁ + k₂) 1 (6 * (j - 1))
          (by omega) (by omega) (Nat.add_left_cancel hin))
    · obtain ⟨s₂, hs₂, k₂, hk₂, rfl⟩ := h_bkt_jj j hj2 y hy hfy hrings
      change (outV j s₁ k₁, outV j s₁ (k₁ + 1)) = (outV j s₂ k₂, outV j s₂ (k₂ + 1)) at heval
      have hout := (Prod.mk.inj heval).1
      rw [h_outV_no_wrap j s₁ k₁ (by omega) hs₁ hk₁,
          h_outV_no_wrap j s₂ k₂ (by omega) hs₂ hk₂] at hout
      obtain ⟨rfl, rfl⟩ := h_mul_add_inj j (by omega) hk₁ hk₂ (Nat.add_left_cancel hout)
      rfl
    · cases hfx
    · obtain ⟨s₂, hs₂, ⟨k₂, hk₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩⟩ := h_bkt_step j hj2 y hy hfy hrings
      · change (inV j s₁ k₁, outV j s₁ (k₁ + 1)) = (inV j s₂ k₂, outV j s₂ k₂) at heval
        have hout := (Prod.mk.inj heval).2
        rw [h_outV_no_wrap j s₁ (k₁ + 1) (by omega) hs₁ (by omega),
            h_outV_no_wrap j s₂ k₂ (by omega) hs₂ hk₂] at hout
        obtain ⟨rfl, hk_eq⟩ := h_mul_add_inj j (by omega) (by omega : k₁ + 1 < j) hk₂
          (Nat.add_left_cancel hout)
        subst hk_eq
        have hin := (Prod.mk.inj heval).1
        dsimp only [inV, ringV] at hin
        rw [← Nat.add_assoc] at hin
        exact False.elim (h_mod_add_ne_self ((j - 1) * s₁ + k₁) 1 (6 * (j - 1))
          (by omega) (by omega) (Nat.add_left_cancel hin).symm)
      · change (inV j s₁ k₁, outV j s₁ (k₁ + 1)) = (inV j s₂ k₂, outV j s₂ (k₂ + 1)) at heval
        have hout := (Prod.mk.inj heval).2
        rw [h_outV_no_wrap j s₁ (k₁ + 1) (by omega) hs₁ (by omega),
            h_outV_no_wrap j s₂ (k₂ + 1) (by omega) hs₂ (by omega)] at hout
        obtain ⟨rfl, hk_eq⟩ := h_mul_add_inj j (by omega)
          (by omega : k₁ + 1 < j) (by omega : k₂ + 1 < j) (Nat.add_left_cancel hout)
        have hk12 : k₁ = k₂ := by omega
        rw [hk12]
    · cases hfx
    · cases hfx

  have h_fwd_le : ∀ x, ValidEdgeIdx x → isFwdIdx x = true → (edgeRings x).1 ≤ (edgeRings x).2 := by
    rintro ⟨kind, j, s, k, slot⟩ hx hfx
    dsimp only [ValidEdgeIdx] at hx
    rcases hx with ⟨hslot, _, hkind⟩
    have hslot3 : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
      rcases hslot3 with rfl | rfl | rfl
    · change 0 ≤ 1; omega
    · change 1 ≤ 1; omega
    · cases hfx
    · change j - 1 ≤ j; omega
    · change j ≤ j; omega
    · cases hfx
    · change j - 1 ≤ j; omega
    · cases hfx
    · cases hfx

  have h_fwd_not_rev : ∀ x y, ValidEdgeIdx x → ValidEdgeIdx y →
      isFwdIdx x = true → isFwdIdx y = false → evalDirEdge x ≠ evalDirEdge y := by
    intro x y hx hy hfx hfy heval
    have hrings : edgeRings x = edgeRings y := h_edgeRings_eq hx hy heval
    have hle : (edgeRings y).1 ≤ (edgeRings y).2 := by rw [← hrings]; exact h_fwd_le x hx hfx
    rcases y with ⟨ky, jy, sy, kry, sloty⟩
    have hy' : ValidEdgeIdx (ky, jy, sy, kry, sloty) := hy
    dsimp only [ValidEdgeIdx] at hy'
    rcases hy' with ⟨hsloty, hsy, hkindy⟩
    have hsloty3 : sloty = 0 ∨ sloty = 1 ∨ sloty = 2 := by omega
    have hy_cc : ky = 2 ∧ sloty = 2 ∧ 2 ≤ jy := by
      rcases hkindy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hjy2, _, _⟩ | ⟨rfl, hjy2, _, _⟩ <;>
        rcases hsloty3 with rfl | rfl | rfl
      · cases hfy
      · cases hfy
      · change 1 ≤ 0 at hle; omega
      · cases hfy
      · cases hfy
      · change jy ≤ jy - 1 at hle; omega
      · cases hfy
      · change jy ≤ jy - 1 at hle; omega
      · exact ⟨rfl, rfl, hjy2⟩
    rcases hy_cc with ⟨rfl, rfl, hjy2⟩
    let m := jy - 1
    have hm1 : 1 ≤ m := by omega
    let b := m * sy + kry
    have hy_rings : edgeRings (2, jy, sy, kry, 2) = (m, m) := rfl
    have hy_eval : evalDirEdge (2, jy, sy, kry, 2) = (ringV m (b + 1), ringV m b) := by
      change (inV jy sy (kry + 1), inV jy sy kry) = (ringV m (b + 1), ringV m b)
      dsimp only [inV, m, b]
      rw [Nat.add_assoc]
    have hx_ex : ∃ a : ℕ, evalDirEdge x = (ringV m a, ringV m (a + 1)) := by
      rw [hy_rings] at hrings
      by_cases hm_eq1 : m = 1
      · rw [hm_eq1] at hrings ⊢
        obtain ⟨sx, hsx, rfl⟩ := h_bkt_11 x hx hfx hrings
        refine ⟨sx, ?_⟩
        change (1 + sx, 1 + (sx + 1) % 6) = (ringV 1 sx, ringV 1 (sx + 1))
        dsimp only [ringV]
        rw [hrs1, show 6 * 1 = 6 from rfl, Nat.mod_eq_of_lt hsx]
      · obtain ⟨sx, _, kx, _, rfl⟩ := h_bkt_jj m (by omega) x hx hfx hrings
        exact ⟨m * sx + kx, by change (outV m sx kx, outV m sx (kx + 1)) = _; dsimp only [outV]; rw [Nat.add_assoc]⟩
    obtain ⟨a, hx_eval⟩ := hx_ex
    rw [hx_eval, hy_eval] at heval
    dsimp only [ringV] at heval
    have ha : a % (6 * m) = (b + 1) % (6 * m) := by have := (Prod.mk.inj heval).1; omega
    have hb : (a + 1) % (6 * m) = b % (6 * m) := by have := (Prod.mk.inj heval).2; omega
    have hc : (b + 2) % (6 * m) = b % (6 * m) := by
      calc (b + 2) % (6 * m)
        _ = ((b + 1) + 1) % (6 * m) := rfl
        _ = (((b + 1) % (6 * m)) + (1 % (6 * m))) % (6 * m) := Nat.add_mod _ _ _
        _ = ((a % (6 * m)) + (1 % (6 * m))) % (6 * m) := by rw [← ha]
        _ = (a + 1) % (6 * m) := (Nat.add_mod _ _ _).symm
        _ = b % (6 * m) := hb
    exact h_mod_add_ne_self b 2 (6 * m) (by omega) (by omega) hc

  have hDirNd : (hexPolarDirEdges R).Nodup := by
    rw [← h_dirEdges_eq]
    refine List.Nodup.map_on ?_ h_allEdgeIdx_nd
    intro x hx_mem y hy_mem heval
    have hx : ValidEdgeIdx x := (h_mem_allEdgeIdx x).mp hx_mem
    have hy : ValidEdgeIdx y := (h_mem_allEdgeIdx y).mp hy_mem
    cases hfx : isFwdIdx x <;> cases hfy : isFwdIdx y
    · have hnbx : ¬ isBdyChord x := by
        rintro ⟨hk, _, hsl⟩
        have : isFwdIdx x = true := by
          rcases x with ⟨_, _, _, _, _⟩
          dsimp only at hk hsl; subst hk hsl; rfl
        rw [hfx] at this; cases this
      have hnby : ¬ isBdyChord y := by
        rintro ⟨hk, _, hsl⟩
        have : isFwdIdx y = true := by
          rcases y with ⟨_, _, _, _, _⟩
          dsimp only at hk hsl; subst hk hsl; rfl
        rw [hfy] at this; cases this
      obtain ⟨hrx_val, _, hrx_inv, hrx_ev, hrx_fwd⟩ := h_rev_props x hx hnbx
      obtain ⟨hry_val, _, hry_inv, hry_ev, hry_fwd⟩ := h_rev_props y hy hnby
      rw [hfx] at hrx_fwd
      rw [hfy] at hry_fwd
      have heval_rev : evalDirEdge (revEdgeIdx x) = evalDirEdge (revEdgeIdx y) := by
        rw [hrx_ev, hry_ev, heval]
      have hrev_eq := h_fwd_inj _ _ hrx_val hry_val hrx_fwd hry_fwd heval_rev
      rw [← hrx_inv, ← hry_inv, hrev_eq]
    · exact False.elim (h_fwd_not_rev y x hy hx hfy hfx heval.symm)
    · exact False.elim (h_fwd_not_rev x y hx hy hfx hfy heval)
    · exact h_fwd_inj x y hx hy hfx hfy heval

  
  
  
  have h_fan_mem : ∀ s < 6, (0, 1 + s, 1 + (s + 1) % 6) ∈ hexPolarTriangles R := by
    intro s hs
    unfold hexPolarTriangles
    rw [if_neg (by omega : R ≠ 0)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)

  have h_upTri_mem : ∀ (j s k : ℕ), 2 ≤ j → j ≤ R → s < 6 → k < j →
      (inV j s k, outV j s k, outV j s (k + 1)) ∈ hexPolarTriangles R := by
    intro j s k hj2 hjR hs hk
    unfold hexPolarTriangles
    rw [if_neg (by omega : R ≠ 0)]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨s, List.mem_range.mpr hs, ?_⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

  have h_ring_loc : ∀ (d u : ℕ), 7 ≤ u → u < rs (d + 3) →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ d + 2 ∧ rs j ≤ u ∧ u < rs (j + 1) := by
    intro d
    induction d with
    | zero =>
        intro u h7 hu
        exact ⟨2, le_rfl, le_rfl, by rw [hrs2]; exact h7, hu⟩
    | succ d ih =>
        intro u h7 hu
        by_cases hlt : u < rs (d + 3)
        · obtain ⟨j, hj2, hjd, hlo, hhi⟩ := ih u h7 hlt
          exact ⟨j, hj2, by omega, hlo, hhi⟩
        · exact ⟨d + 3, by omega, le_rfl, by omega, hu⟩

  have hDesc : ∀ u : ℕ, 0 < u → u < V →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2] := by
    intro u hu0 huV
    by_cases hu7 : u < 7
    · let s := u - 1
      have hs6 : s < 6 := by omega
      have hus : 1 + s = u := by omega
      refine ⟨0, hu0, (0, 1 + s, 1 + (s + 1) % 6), h_fan_mem s hs6, ?_, by simp⟩
      simp [hus]
    · have hu_rs : u < rs ((R - 2) + 3) := by
        have hr_add : (R - 2) + 3 = R + 1 := by omega
        rwa [hr_add, hrs_R1]
      obtain ⟨j, hj2, hjR', hlo, hhi⟩ := h_ring_loc (R - 2) u (by omega) hu_rs
      have hjR : j ≤ R := by omega
      have hsucc := hrs_succ j (by omega)
      let m := u - rs j
      have hm_lt : m < 6 * j := by omega
      let s := m / j
      let k := m % j
      have hk_lt : k < j := Nat.mod_lt m (by omega)
      have hdiv : j * s + k = m := Nat.div_add_mod m j
      have hs_lt : s < 6 := by
        by_contra hge
        have hmul : j * 6 ≤ j * s := Nat.mul_le_mul_left j (by omega)
        omega
      have hout_eq : outV j s k = u := by
        rw [h_outV_no_wrap j s k (by omega) hs_lt hk_lt, hdiv]
        omega
      have hin_lt : inV j s k < u := by
        have hin_ring := h_inRing_ringV (j - 1) (by omega) ((j - 1) * s + k)
        dsimp only [InRing] at hin_ring
        have hj_sub : j - 1 + 1 = j := by omega
        rw [hj_sub] at hin_ring
        exact lt_of_lt_of_le hin_ring.2 hlo
      refine ⟨inV j s k, hin_lt, (inV j s k, outV j s k, outV j s (k + 1)),
        h_upTri_mem j s k hj2 hjR hs_lt hk_lt, ?_, by simp⟩
      simp [hout_eq]

  have hBdyStep : ∀ m < 6 * R - 1,
      ∃ T ∈ hexPolarTriangles R,
        (V_int + m) ∈ [T.1, T.2.1, T.2.2] ∧
        (V_int + m + 1) ∈ [T.1, T.2.1, T.2.2] := by
    intro m hm
    let s := m / R
    let k := m % R
    have hk_lt : k < R := Nat.mod_lt m (by omega)
    have hdiv : R * s + k = m := Nat.div_add_mod m R
    have hs_lt : s < 6 := by
      by_contra hge
      have hmul : R * 6 ≤ R * s := Nat.mul_le_mul_left R (by omega)
      omega
    have hout0 : outV R s k = V_int + m := by
      dsimp only [outV, ringV]
      rw [hrs_R, hdiv, Nat.mod_eq_of_lt (by omega : m < 6 * R)]
    have hout1 : outV R s (k + 1) = V_int + m + 1 := by
      dsimp only [outV, ringV]
      have hdiv1 : R * s + (k + 1) = m + 1 := by omega
      rw [hrs_R, hdiv1, Nat.mod_eq_of_lt (by omega : m + 1 < 6 * R), Nat.add_assoc]
    refine ⟨(inV R s k, outV R s k, outV R s (k + 1)),
      h_upTri_mem R s k hR le_rfl hs_lt hk_lt, ?_, ?_⟩
    · simp [hout0]
    · simp [hout1]

  
  
  
  let W := 2 * R - 1
  have hW_pos : 0 < W := by omega
  let colIn : ℕ → ℕ → ℕ := fun s k => inV R s k
  let colOut : ℕ → ℕ → ℕ := fun s k => outV R s k
  let colEdgeAt : ℕ → ℕ × ℕ := fun m =>
    (colIn (m / W) ((m % W) / 2), colOut (m / W) (((m % W) + 1) / 2))

  have h_pair_halving : ∀ (a b : ℕ → ℕ) (n : ℕ),
      (List.range n).flatMap (fun k => [(a k, b k), (a k, b (k + 1))]) =
        (List.range (2 * n)).map (fun r => (a (r / 2), b ((r + 1) / 2))) := by
    intro a b n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.range_succ, List.flatMap_append, ih,
          show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          List.range_succ, List.range_succ, List.map_append, List.map_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
        have h1 : (2 * n) / 2 = n := by omega
        have h2 : (2 * n + 1) / 2 = n := by omega
        have h3 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
        rw [h1, h2, h3]

  have h_flatMap_grid : ∀ {α : Type} (S : ℕ) (g : ℕ → ℕ → α),
      (List.range S).flatMap (fun s => (List.range W).map (g s)) =
        (List.range (S * W)).map (fun m => g (m / W) (m % W)) := by
    intro α S g
    induction S with
    | zero => simp
    | succ S ih =>
        rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
        congr 1
        apply List.map_congr_left
        intro r hr
        have hrW : r < W := List.mem_range.mp hr
        have hcomm : S * W + r = W * S + r := by ring
        have hdiv : (S * W + r) / W = S := by
          rw [hcomm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hrW, Nat.add_zero]
        have hmod : (S * W + r) % W = r := by
          rw [hcomm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrW]
        dsimp only [Function.comp]
        rw [hdiv, hmod]

  have hColEq : plCollarEdges R = (List.range (6 * W)).map colEdgeAt := by
    unfold plCollarEdges
    rw [if_neg (by omega : ¬ R < 2)]
    change (List.range 6).flatMap (fun s =>
        ((List.range (R - 1)).flatMap (fun k => [(colIn s k, colOut s k), (colIn s k, colOut s (k + 1))])) ++
          [(colIn s (R - 1), colOut s (R - 1))]) =
      (List.range (6 * W)).map colEdgeAt
    have h_sec : ∀ s : ℕ,
        ((List.range (R - 1)).flatMap (fun k => [(colIn s k, colOut s k), (colIn s k, colOut s (k + 1))])) ++
          [(colIn s (R - 1), colOut s (R - 1))] =
        (List.range W).map (fun r => (colIn s (r / 2), colOut s ((r + 1) / 2))) := by
      intro s
      rw [h_pair_halving (colIn s) (colOut s) (R - 1),
        show W = 2 * (R - 1) + 1 by omega, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil]
      have h1 : (2 * (R - 1)) / 2 = R - 1 := by omega
      have h2 : (2 * (R - 1) + 1) / 2 = R - 1 := by omega
      rw [h1, h2]
    rw [show (fun s =>
        ((List.range (R - 1)).flatMap (fun k => [(colIn s k, colOut s k), (colIn s k, colOut s (k + 1))])) ++
          [(colIn s (R - 1), colOut s (R - 1))]) =
        (fun s => (List.range W).map (fun r => (colIn s (r / 2), colOut s ((r + 1) / 2)))) from
        funext h_sec]
    exact h_flatMap_grid 6 (fun s r => (colIn s (r / 2), colOut s ((r + 1) / 2)))

  have hColLen : (plCollarEdges R).length = 6 * (2 * R - 1) := by
    rw [hColEq, List.length_map, List.length_range]

  have hColGetD : ∀ m < 6 * W, (plCollarEdges R).getD m (0, 0) = colEdgeAt m := by
    intro m hm
    have hm_len : m < (plCollarEdges R).length := by rw [hColLen]; exact hm
    rw [List.getD_eq_getElem _ (0, 0) hm_len]
    simp only [hColEq, List.getElem_map, List.getElem_range]

  have hColHead : (plCollarEdges R).getD 0 (0, 0) = (rs (R - 1), rs R) := by
    rw [hColGetD 0 (by omega)]
    dsimp only [colEdgeAt, colIn, colOut, inV, outV, ringV]
    simp

  have hColBounds : ∀ e ∈ plCollarEdges R,
      rs (R - 1) ≤ e.1 ∧ e.1 < V_int ∧ V_int ≤ e.2 ∧ e.2 < V := by
    intro e he
    rw [hColEq] at he
    rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    have hin := h_inRing_ringV (R - 1) (by omega) ((R - 1) * (m / W) + (m % W) / 2)
    have hout := h_inRing_ringV R (by omega) (R * (m / W) + ((m % W) + 1) / 2)
    dsimp only [InRing] at hin hout
    have hr_sub : R - 1 + 1 = R := by omega
    rw [hr_sub, hrs_R] at hin
    rw [hrs_R, hrs_R1] at hout
    exact ⟨hin.1, hin.2, hout.1, hout.2⟩

  have hColNd : (plCollarEdges R).Nodup := by
    rw [hColEq]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁_lt : m₁ < 6 * W := List.mem_range.mp hm₁
    have hm₂_lt : m₂ < 6 * W := List.mem_range.mp hm₂
    let s₁ := m₁ / W
    let r₁ := m₁ % W
    let s₂ := m₂ / W
    let r₂ := m₂ % W
    have hr₁_lt : r₁ < W := Nat.mod_lt m₁ hW_pos
    have hr₂_lt : r₂ < W := Nat.mod_lt m₂ hW_pos
    have hdiv₁ : W * s₁ + r₁ = m₁ := Nat.div_add_mod m₁ W
    have hdiv₂ : W * s₂ + r₂ = m₂ := Nat.div_add_mod m₂ W
    have hs₁_lt : s₁ < 6 := by
      by_contra hge
      have hmul : W * 6 ≤ W * s₁ := Nat.mul_le_mul_left W (by omega)
      omega
    have hs₂_lt : s₂ < 6 := by
      by_contra hge
      have hmul : W * 6 ≤ W * s₂ := Nat.mul_le_mul_left W (by omega)
      omega
    have hq₁_lt : (r₁ + 1) / 2 < R := by omega
    have hq₂_lt : (r₂ + 1) / 2 < R := by omega
    have hout_eq : colOut s₁ ((r₁ + 1) / 2) = colOut s₂ ((r₂ + 1) / 2) := (Prod.mk.inj heq).2
    dsimp only [colOut] at hout_eq
    rw [h_outV_no_wrap R s₁ ((r₁ + 1) / 2) (by omega) hs₁_lt hq₁_lt,
        h_outV_no_wrap R s₂ ((r₂ + 1) / 2) (by omega) hs₂_lt hq₂_lt] at hout_eq
    obtain ⟨hs_eq, hq_eq⟩ := h_mul_add_inj R (by omega) hq₁_lt hq₂_lt (Nat.add_left_cancel hout_eq)
    have hr_eq : r₁ = r₂ := by
      by_contra hr_ne
      have hin_eq : colIn s₁ (r₁ / 2) = colIn s₂ (r₂ / 2) := (Prod.mk.inj heq).1
      rw [← hs_eq] at hin_eq
      dsimp only [colIn, inV, ringV] at hin_eq
      have hhalf : r₂ / 2 = r₁ / 2 + 1 ∨ r₁ / 2 = r₂ / 2 + 1 := by omega
      rcases hhalf with h12 | h21
      · rw [h12, ← Nat.add_assoc] at hin_eq
        exact h_mod_add_ne_self ((R - 1) * s₁ + r₁ / 2) 1 (6 * (R - 1))
          (by omega) (by omega) (Nat.add_left_cancel hin_eq).symm
      · rw [h21, ← Nat.add_assoc] at hin_eq
        exact h_mod_add_ne_self ((R - 1) * s₁ + r₂ / 2) 1 (6 * (R - 1))
          (by omega) (by omega) (Nat.add_left_cancel hin_eq)
    rw [← hdiv₁, ← hdiv₂, hs_eq, hr_eq]

  
  have cdec_true : ∀ {P : Prop}, P → @decide P (Classical.propDecidable _) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have cdec_false : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable _) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h

  have h_filterMap_map_some : ∀ {α β γ : Type} (L : List α) (f : α → β)
      (g : β → Option γ) (h : α → γ),
      (∀ a ∈ L, g (f a) = some (h a)) → (L.map f).filterMap g = L.map h := by
    intro α β γ L f g h hfg
    induction L with
    | nil => rfl
    | cons a as ih =>
        rw [List.map_cons, List.filterMap_cons, hfg a (by simp),
          ih (fun x hx => hfg x (by simp [hx])), List.map_cons]

  have hColPerm : ∀ (X : ℕ → R3 × ℝ) (t : ℝ),
      (∀ v < V_int, t < (X v).2) →
      (∀ w, V_int ≤ w → w < V → (X w).2 < t) →
      List.Perm (activeTransitionPairs R X t)
        ((List.range (plCollarEdges R).length).map (fun m =>
          ((plCollarEdges R).getD m (0, 0),
           (plCollarEdges R).getD ((m + 1) % (plCollarEdges R).length) (0, 0)))) := by
    intro X t hInt hBdy
    let pIn : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
    let pOut : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
    let actFn : ℕ × ℕ × ℕ → Option ((ℕ × ℕ) × (ℕ × ℕ)) := fun T =>
      let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
      match eds.find? pIn, eds.find? pOut with
      | some (x, y), some (z, w) => some ((x, y), (w, z))
      | _, _ => none

    have h_act_3int : ∀ {a b c : ℕ}, a < V_int → b < V_int → c < V_int →
        actFn (a, b, c) = none := by
      intro a b c ha hb hc
      have ha_gt : t < (X a).2 := hInt a ha
      have hb_gt : t < (X b).2 := hInt b hb
      have hc_gt : t < (X c).2 := hInt c hc
      have hi1 : pIn (a, b) = false := cdec_false (fun h => not_lt_of_gt hb_gt h.2)
      have hi2 : pIn (b, c) = false := cdec_false (fun h => not_lt_of_gt hc_gt h.2)
      have hi3 : pIn (c, a) = false := cdec_false (fun h => not_lt_of_gt ha_gt h.2)
      dsimp only [actFn, List.find?]
      rw [hi1, hi2, hi3]

    have h_act_upR : ∀ {a b c : ℕ}, a < V_int → V_int ≤ b → b < V → V_int ≤ c → c < V →
        actFn (a, b, c) = some ((a, b), (a, c)) := by
      intro a b c ha hb1 hb2 hc1 hc2
      have ha_gt : t < (X a).2 := hInt a ha
      have hb_lt : (X b).2 < t := hBdy b hb1 hb2
      have hc_lt : (X c).2 < t := hBdy c hc1 hc2
      have hi1 : pIn (a, b) = true := cdec_true ⟨ha_gt, hb_lt⟩
      have ho1 : pOut (a, b) = false := cdec_false (fun h => not_lt_of_gt ha_gt h.1)
      have ho2 : pOut (b, c) = false := cdec_false (fun h => not_lt_of_gt hc_lt h.2)
      have ho3 : pOut (c, a) = true := cdec_true ⟨hc_lt, ha_gt⟩
      dsimp only [actFn, List.find?]
      rw [hi1, ho1, ho2, ho3]

    have h_act_dnR : ∀ {a b c : ℕ}, a < V_int → V_int ≤ b → b < V → c < V_int →
        actFn (a, b, c) = some ((a, b), (c, b)) := by
      intro a b c ha hb1 hb2 hc
      have ha_gt : t < (X a).2 := hInt a ha
      have hb_lt : (X b).2 < t := hBdy b hb1 hb2
      have hc_gt : t < (X c).2 := hInt c hc
      have hi1 : pIn (a, b) = true := cdec_true ⟨ha_gt, hb_lt⟩
      have ho1 : pOut (a, b) = false := cdec_false (fun h => not_lt_of_gt ha_gt h.1)
      have ho2 : pOut (b, c) = true := cdec_true ⟨hb_lt, hc_gt⟩
      dsimp only [actFn, List.find?]
      rw [hi1, ho1, ho2]

    let stripAt : ℕ → List (ℕ × ℕ × ℕ) := fun j =>
      (List.range 6).flatMap (fun s =>
        (List.range j).map (fun k => (inV j s k, outV j s k, outV j s (k + 1))) ++
        (List.range (j - 1)).map (fun k => (inV j s k, outV j s (k + 1), inV j s (k + 1))))

    let upAct : ℕ → List ((ℕ × ℕ) × (ℕ × ℕ)) := fun s =>
      (List.range R).map (fun k => ((colIn s k, colOut s k), (colIn s k, colOut s (k + 1))))
    let dnAct : ℕ → List ((ℕ × ℕ) × (ℕ × ℕ)) := fun s =>
      (List.range (R - 1)).map (fun k =>
        ((colIn s k, colOut s (k + 1)), (colIn s (k + 1), colOut s (k + 1))))
    let expectedAct := (List.range 6).flatMap (fun s => upAct s ++ dnAct s)

    have hV_int_ge7 : 7 ≤ V_int := by
      rw [← hrs_R, ← hrs2]
      exact hrs_mono hR

    have h_colIn_lt : ∀ s k : ℕ, colIn s k < V_int := by
      intro s k
      have hin := h_inRing_ringV (R - 1) (by omega) ((R - 1) * s + k)
      dsimp only [InRing] at hin
      have hr_sub : R - 1 + 1 = R := by omega
      rw [hr_sub, hrs_R] at hin
      exact hin.2

    have h_colOut_bdy : ∀ s k : ℕ, V_int ≤ colOut s k ∧ colOut s k < V := by
      intro s k
      have hout := h_inRing_ringV R (by omega) (R * s + k)
      dsimp only [InRing] at hout
      rwa [hrs_R, hrs_R1] at hout

    have hActEq : activeTransitionPairs R X t = expectedAct := by
      unfold activeTransitionPairs
      change (hexPolarTriangles R).filterMap actFn = expectedAct
      unfold hexPolarTriangles
      rw [if_neg (by omega : R ≠ 0)]
      change ((List.range 6).map (fun s => (0, 1 + s, 1 + (s + 1) % 6)) ++
          ((List.range (R - 1)).map (fun d => d + 2)).flatMap stripAt).filterMap actFn = expectedAct
      have hr_split : List.range (R - 1) = List.range (R - 2) ++ [R - 2] := by
        rw [show R - 1 = (R - 2) + 1 by omega, List.range_succ]
      rw [List.filterMap_append, hr_split, List.map_append, List.flatMap_append, List.filterMap_append]
      have h_fan_nil : ((List.range 6).map (fun s => (0, 1 + s, 1 + (s + 1) % 6))).filterMap actFn = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro T hT
        rcases List.mem_map.mp hT with ⟨s, hs, rfl⟩
        have hs6 : s < 6 := List.mem_range.mp hs
        have hm6 : (s + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
        exact h_act_3int (by omega) (by omega) (by omega)
      have h_mid_nil : (((List.range (R - 2)).map (fun d => d + 2)).flatMap stripAt).filterMap actFn = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro T hT
        rcases List.mem_flatMap.mp hT with ⟨j, hj_mem, hTj⟩
        rcases List.mem_map.mp hj_mem with ⟨d, hd, rfl⟩
        have hd_lt : d < R - 2 := List.mem_range.mp hd
        have h_ub : rs ((d + 2) + 1) ≤ V_int := by
          rw [← hrs_R]
          exact hrs_mono (by omega)
        have h_in_lt : ∀ s k : ℕ, inV (d + 2) s k < V_int := by
          intro s k
          have hin := h_inRing_ringV (d + 1) (by omega) ((d + 1) * s + k)
          dsimp only [InRing] at hin
          have hle : rs (d + 2) ≤ rs ((d + 2) + 1) := hrs_mono (by omega)
          exact lt_of_lt_of_le hin.2 (le_trans hle h_ub)
        have h_out_lt : ∀ s k : ℕ, outV (d + 2) s k < V_int := by
          intro s k
          have hout := h_inRing_ringV (d + 2) (by omega) ((d + 2) * s + k)
          dsimp only [InRing] at hout
          exact lt_of_lt_of_le hout.2 h_ub
        dsimp only [stripAt] at hTj
        rcases List.mem_flatMap.mp hTj with ⟨s, _, hsT⟩
        rcases List.mem_append.mp hsT with hup | hdn
        · rcases List.mem_map.mp hup with ⟨k, _, rfl⟩
          exact h_act_3int (h_in_lt s k) (h_out_lt s k) (h_out_lt s (k + 1))
        · rcases List.mem_map.mp hdn with ⟨k, _, rfl⟩
          exact h_act_3int (h_in_lt s k) (h_out_lt s (k + 1)) (h_in_lt s (k + 1))
      rw [h_fan_nil, h_mid_nil, List.nil_append, List.nil_append]
      have h_last_strip : (([R - 2].map (fun d => d + 2)).flatMap stripAt) = stripAt R := by
        simp [show R - 2 + 2 = R by omega]
      rw [h_last_strip]
      dsimp only [stripAt, expectedAct]
      rw [List.filterMap_flatMap]
      apply List.flatMap_congr
      intro s _
      rw [List.filterMap_append]
      congr 1
      · exact h_filterMap_map_some (List.range R) _ actFn _ (fun k _ =>
          h_act_upR (h_colIn_lt s k) (h_colOut_bdy s k).1 (h_colOut_bdy s k).2
            (h_colOut_bdy s (k + 1)).1 (h_colOut_bdy s (k + 1)).2)
      · exact h_filterMap_map_some (List.range (R - 1)) _ actFn _ (fun k _ =>
          h_act_dnR (h_colIn_lt s k) (h_colOut_bdy s (k + 1)).1 (h_colOut_bdy s (k + 1)).2
            (h_colIn_lt s (k + 1)))

    have hExpLen : expectedAct.length = 6 * W := by
      dsimp only [expectedAct]
      have h_sec_len : ∀ s : ℕ, (upAct s ++ dnAct s).length = W := by
        intro s
        dsimp only [upAct, dnAct, W]
        rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range]
        omega
      have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
      rw [hr6]
      simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, h_sec_len]
      omega

    set col := plCollarEdges R
    let colPairs := (List.range col.length).map (fun m =>
      (col.getD m (0, 0), col.getD ((m + 1) % col.length) (0, 0)))

    have hColPairsFst : colPairs.map Prod.fst = col := by
      apply List.ext_getElem (by simp [colPairs])
      intro m _ hm2
      simp only [colPairs, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem col (0, 0) hm2

    have hColPairsNd : colPairs.Nodup := by
      have hnd : (colPairs.map Prod.fst).Nodup := by rwa [hColPairsFst]
      exact List.Nodup.of_map Prod.fst hnd

    have hColPairsSub : colPairs ⊆ expectedAct := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨m, hm_range, rfl⟩
      have hm_lt : m < 6 * W := by rw [List.mem_range, hColLen] at hm_range; exact hm_range
      have hm1_lt : (m + 1) % (6 * W) < 6 * W := Nat.mod_lt _ (by omega)
      have hlen_eq : col.length = 6 * W := hColLen
      rw [hlen_eq, hColGetD m hm_lt, hColGetD ((m + 1) % (6 * W)) hm1_lt]
      let s := m / W
      let r := m % W
      have hr_lt : r < W := Nat.mod_lt m hW_pos
      have hdiv : W * s + r = m := Nat.div_add_mod m W
      have hs_lt : s < 6 := by
        by_contra hge
        have hmul : W * 6 ≤ W * s := Nat.mul_le_mul_left W (by omega)
        omega
      dsimp only [expectedAct]
      rw [List.mem_flatMap]
      refine ⟨s, List.mem_range.mpr hs_lt, ?_⟩
      by_cases hr_last : r = 2 * R - 2
      · apply List.mem_append_left
        have hr_half1 : r / 2 = R - 1 := by omega
        have hr_half2 : (r + 1) / 2 = R - 1 := by omega
        have hm1_val : m + 1 = W * (s + 1) := by
          have : r + 1 = W := by omega
          calc m + 1 = W * s + (r + 1) := by omega
          _ = W * s + W := by rw [this]
          _ = W * (s + 1) := by ring
        have hm1_mod : (m + 1) % (6 * W) = W * ((s + 1) % 6) := by
          rw [hm1_val, show 6 * W = W * 6 by ring, Nat.mul_mod_mul_left]
        have hm1_div : ((m + 1) % (6 * W)) / W = (s + 1) % 6 := by
          rw [hm1_mod, Nat.mul_div_right _ hW_pos]
        have hm1_rem : ((m + 1) % (6 * W)) % W = 0 := by
          rw [hm1_mod, Nat.mul_mod_right]
        dsimp only [colEdgeAt, upAct]
        change ((colIn s (r / 2), colOut s ((r + 1) / 2)),
          (colIn (((m + 1) % (6 * W)) / W) ((((m + 1) % (6 * W)) % W) / 2),
           colOut (((m + 1) % (6 * W)) / W) (((((m + 1) % (6 * W)) % W) + 1) / 2))) ∈ _
        rw [hr_half1, hr_half2, hm1_div, hm1_rem]
        simp only [Nat.zero_div, Nat.zero_add, show 1 / 2 = 0 from rfl]
        have hin_w : colIn ((s + 1) % 6) 0 = colIn s (R - 1) := by
          dsimp only [colIn, inV]
          exact (h_ringV_sector_wrap (R - 1) s (by omega) hs_lt).symm
        have hout_w : colOut ((s + 1) % 6) 0 = colOut s R := by
          dsimp only [colOut, outV]
          exact (h_ringV_sector_wrap R s (by omega) hs_lt).symm
        rw [hin_w, hout_w]
        have hr_add : R - 1 + 1 = R := by omega
        exact List.mem_map.mpr ⟨R - 1, List.mem_range.mpr (by omega), by rw [hr_add]⟩
      · have hr1_lt_W : r + 1 < W := by omega
        have hWs_le : W * s ≤ W * 5 := Nat.mul_le_mul_left W (by omega)
        have hm1_lt_6W : m + 1 < 6 * W := by omega
        have hm1_mod : (m + 1) % (6 * W) = W * s + (r + 1) := by
          rw [Nat.mod_eq_of_lt hm1_lt_6W]
          omega
        have hm1_div : ((m + 1) % (6 * W)) / W = s := by
          rw [hm1_mod, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hr1_lt_W, Nat.add_zero]
        have hm1_rem : ((m + 1) % (6 * W)) % W = r + 1 := by
          rw [hm1_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt_W]
        dsimp only [colEdgeAt]
        change ((colIn s (r / 2), colOut s ((r + 1) / 2)),
          (colIn (((m + 1) % (6 * W)) / W) ((((m + 1) % (6 * W)) % W) / 2),
           colOut (((m + 1) % (6 * W)) / W) (((((m + 1) % (6 * W)) % W) + 1) / 2))) ∈ _
        rw [hm1_div, hm1_rem]
        by_cases hpar : r % 2 = 0
        · apply List.mem_append_left
          let k := r / 2
          have hk_lt : k < R := by omega
          have h1 : (r + 1) / 2 = k := by omega
          have h2 : (r + 1 + 1) / 2 = k + 1 := by omega
          rw [h1, h2]
          exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩
        · apply List.mem_append_right
          let k := r / 2
          have hk_lt : k < R - 1 := by omega
          have h1 : (r + 1) / 2 = k + 1 := by omega
          have h2 : (r + 1 + 1) / 2 = k + 1 := by omega
          rw [h1, h2]
          exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩

    rw [hActEq]
    exact ((hColPairsNd.subperm hColPairsSub).perm_of_length_le
      (by simp [colPairs, hColLen, hExpLen, W])).symm

  exact ⟨hDirNd, hDirRev, hDesc, hBdyStep, ⟨hColLen, hColNd, hColHead, hColBounds⟩, hColPerm⟩


theorem regular_slice_surf_labeling_and_collar (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ)
    (hR : 2 ≤ R) (ht : 0 < t)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hReg : ∀ v < hexPolarNumIntVerts R, t ≠ (X v).2)
    (hHi : ∃ v < hexPolarNumIntVerts R, t < (X v).2)
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2])
    (hBdyStep : ∀ m < 6 * R - 1,
      ∃ T ∈ hexPolarTriangles R,
        (hexPolarNumIntVerts R + m) ∈ [T.1, T.2.1, T.2.2] ∧
        (hexPolarNumIntVerts R + m + 1) ∈ [T.1, T.2.1, T.2.2])
    (hColSpec : (plCollarEdges R).length = 6 * (2 * R - 1) ∧
      (plCollarEdges R).Nodup ∧
      (plCollarEdges R).getD 0 (0, 0) = (hexPolarRingStart (R - 1), hexPolarRingStart R) ∧
      (∀ e ∈ plCollarEdges R,
        hexPolarRingStart (R - 1) ≤ e.1 ∧ e.1 < hexPolarNumIntVerts R ∧
        hexPolarNumIntVerts R ≤ e.2 ∧ e.2 < hexPolarNumVerts R))
    (hColPerm : (∀ v < hexPolarNumIntVerts R, t < (X v).2) →
      List.Perm (activeTransitionPairs R X t)
        ((List.range (plCollarEdges R).length).map (fun m =>
          ((plCollarEdges R).getD m (0, 0),
           (plCollarEdges R).getD ((m + 1) % (plCollarEdges R).length) (0, 0))))) :
    IsValidSurfLabeling
      (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t) ∧
    ((∀ v < hexPolarNumIntVerts R, t < (X v).2) →
      rawSlicePolys R X t = [plCollarPolygon R X t] ∧
      rawSliceSurfComps R X t = [0] ∧
      rawSliceNumSecond R X t = 0) :=
by
  have cdec_true : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true := by
    intro P hP
    simp only [decide_eq_true_eq]
    exact hP
  have cdec_false : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false := by
    intro P hP
    simp only [decide_eq_false_iff_not]
    exact hP
  have cdec_of_true : ∀ {P : Prop}, @decide P (Classical.propDecidable P) = true → P := by
    intro P h
    by_contra hnot
    rw [cdec_false hnot] at h
    cases h
  have hdec_iff : ∀ {P Q : Prop}, (P ↔ Q) →
      @decide P (Classical.propDecidable P) = @decide Q (Classical.propDecidable Q) := by
    intro P Q h
    by_cases hp : P
    · rw [cdec_true hp, cdec_true (h.mp hp)]
    · rw [cdec_false hp, cdec_false (fun hq => hp (h.mpr hq))]

  let N := hexPolarNumIntVerts R
  let V := hexPolarNumVerts R
  have hV_eq : V = N + 6 * R := by
    dsimp only [V, N, hexPolarNumVerts, hexPolarNumIntVerts]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR
    have hsub : 2 + d - 1 = 1 + d := by omega
    rw [hsub]
    ring
  have hN_lt_V : N < V := by omega
  have hRingR : hexPolarRingStart R = N := by
    dsimp only [N, hexPolarRingStart, hexPolarNumIntVerts]
    rw [if_neg (by omega : R ≠ 0)]
    ring

  have hVertDich : ∀ u < V, (X u).2 < t ∨ t < (X u).2 := by
    intro u huV
    by_cases huN : u < N
    · rcases lt_or_gt_of_ne (hReg u huN) with hgt | hlt
      · exact Or.inr hgt
      · exact Or.inl hlt
    · have h0 : (X u).2 = 0 := hBdy u (by omega) huV
      exact Or.inl (by linarith)

  have hHiInt : ∀ u < V, t < (X u).2 → u < N := by
    intro u huV htu
    by_contra hnot
    have h0 : (X u).2 = 0 := hBdy u (by omega) huV
    linarith

  have hDirBounds : ∀ e ∈ hexPolarDirEdges R, e.1 < V ∧ e.2 < V := by
    intro e he
    unfold hexPolarDirEdges at he
    rw [List.mem_flatMap] at he
    obtain ⟨T, hT, heT⟩ := he
    obtain ⟨h1, h2, h3, _⟩ := hTriV T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heT
    rcases heT with rfl | rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩

  let pIn : ℕ × ℕ → Bool := fun e =>
    @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
  let pOut : ℕ × ℕ → Bool := fun e =>
    @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
  let triEds : ℕ × ℕ × ℕ → List (ℕ × ℕ) := fun T =>
    [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
  let triPair : ℕ × ℕ × ℕ → Option ((ℕ × ℕ) × (ℕ × ℕ)) := fun T =>
    let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
    let eIn := eds.find? pIn
    let eOut := eds.find? pOut
    match eIn, eOut with
    | some (x, y), some (z, w) => some ((x, y), (w, z))
    | _, _ => none

  have hin_t : ∀ {u v : ℕ}, t < (X u).2 → (X v).2 < t → pIn (u, v) = true :=
    fun hu hv => cdec_true ⟨hu, hv⟩
  have hin_f1 : ∀ {u v : ℕ}, (X u).2 < t → pIn (u, v) = false :=
    fun hu => cdec_false (fun h => by linarith [h.1])
  have hin_f2 : ∀ {u v : ℕ}, t < (X v).2 → pIn (u, v) = false :=
    fun hv => cdec_false (fun h => by linarith [h.2])
  have hout_t : ∀ {u v : ℕ}, (X u).2 < t → t < (X v).2 → pOut (u, v) = true :=
    fun hu hv => cdec_true ⟨hu, hv⟩
  have hout_f1 : ∀ {u v : ℕ}, t < (X u).2 → pOut (u, v) = false :=
    fun hu => cdec_false (fun h => by linarith [h.1])
  have hout_f2 : ∀ {u v : ℕ}, (X v).2 < t → pOut (u, v) = false :=
    fun hv => cdec_false (fun h => by linarith [h.2])

  have hTriCases : ∀ T ∈ hexPolarTriangles R,
      (triPair T = none ∧ (triEds T).filter pIn = [] ∧
        ((triEds T).filter pOut).map Prod.swap = []) ∨
      (∃ e₁ e₂ : ℕ × ℕ,
        triPair T = some (e₁, e₂) ∧
        (triEds T).filter pIn = [e₁] ∧
        ((triEds T).filter pOut).map Prod.swap = [e₂] ∧
        Relation.ReflTransGen (SublevelStep R X t) e₁.2 e₂.2) := by
    rintro ⟨a, b, c⟩ hT
    obtain ⟨haV, hbV, hcV, _⟩ := hTriV (a, b, c) hT
    dsimp only at haV hbV hcV
    rcases hVertDich a haV with ha | ha <;>
      rcases hVertDich b hbV with hb | hb <;>
      rcases hVertDich c hcV with hc | hc
    · dsimp only [triPair, triEds]
      simp only [hin_f1 ha, hin_f1 hb, hin_f1 hc, hout_f2 hb, hout_f2 hc, hout_f2 ha,
        List.find?, List.filter]
      refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp
    · dsimp only [triPair, triEds]
      simp only [hin_f1 ha, hin_f1 hb, hin_t hc ha, hout_f2 hb, hout_t hb hc, hout_f1 hc,
        List.find?, List.filter, List.map]
      exact Or.inr ⟨(c, a), (c, b), rfl, rfl, rfl,
        .single ⟨haV, hbV, ha, hb, (a, b, c), hT, Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩
    · dsimp only [triPair, triEds]
      simp only [hin_f1 ha, hin_t hb hc, hin_f1 hc, hout_t ha hb, hout_f1 hb, hout_f2 ha,
        List.find?, List.filter, List.map]
      exact Or.inr ⟨(b, c), (b, a), rfl, rfl, rfl,
        .single ⟨hcV, haV, hc, ha, (a, b, c), hT, Or.inr (Or.inr rfl), Or.inl rfl⟩⟩
    · dsimp only [triPair, triEds]
      simp only [hin_f1 ha, hin_f2 hc, hin_t hc ha, hout_t ha hb, hout_f1 hb, hout_f1 hc,
        List.find?, List.filter, List.map]
      exact Or.inr ⟨(c, a), (b, a), rfl, rfl, rfl, .refl⟩
    · dsimp only [triPair, triEds]
      simp only [hin_t ha hb, hin_f1 hb, hin_f1 hc, hout_f1 ha, hout_f2 hc, hout_t hc ha,
        List.find?, List.filter, List.map]
      exact Or.inr ⟨(a, b), (a, c), rfl, rfl, rfl,
        .single ⟨hbV, hcV, hb, hc, (a, b, c), hT, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩
    · dsimp only [triPair, triEds]
      simp only [hin_t ha hb, hin_f1 hb, hin_f2 ha, hout_f1 ha, hout_t hb hc, hout_f1 hc,
        List.find?, List.filter, List.map]
      exact Or.inr ⟨(a, b), (c, b), rfl, rfl, rfl, .refl⟩
    · dsimp only [triPair, triEds]
      simp only [hin_f2 hb, hin_t hb hc, hin_f1 hc, hout_f1 ha, hout_f1 hb, hout_t hc ha,
        List.find?, List.filter, List.map]
      exact Or.inr ⟨(b, c), (a, c), rfl, rfl, rfl, .refl⟩
    · dsimp only [triPair, triEds]
      simp only [hin_f2 hb, hin_f2 hc, hin_f2 ha, hout_f1 ha, hout_f1 hb, hout_f1 hc,
        List.find?, List.filter]
      refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp

  have hFilterIdent : ∀ ts : List (ℕ × ℕ × ℕ),
      (∀ T ∈ ts, T ∈ hexPolarTriangles R) →
      (ts.filterMap triPair).map Prod.fst = (ts.flatMap triEds).filter pIn ∧
      (ts.filterMap triPair).map Prod.snd = ((ts.flatMap triEds).filter pOut).map Prod.swap := by
    intro ts
    induction ts with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons T ts' ih =>
        intro hSub
        obtain ⟨ih1, ih2⟩ := ih (fun T' hT' => hSub T' (by simp [hT']))
        rcases hTriCases T (hSub T (by simp)) with
          ⟨hNone, hInNil, hOutNil⟩ | ⟨e₁, e₂, hSome, hInEq, hOutEq, _⟩
        · simp only [List.filterMap_cons, hNone, List.flatMap_cons, List.filter_append,
            List.map_append, hInNil, hOutNil, List.nil_append]
          exact ⟨ih1, ih2⟩
        · simp only [List.filterMap_cons, hSome, List.map_cons, List.flatMap_cons,
            List.filter_append, List.map_append, hInEq, hOutEq, List.singleton_append]
          exact ⟨congrArg (e₁ :: ·) ih1, congrArg (e₂ :: ·) ih2⟩

  let pairs := activeTransitionPairs R X t
  have hPairsEq : pairs = (hexPolarTriangles R).filterMap triPair := rfl
  obtain ⟨hPairsFstFilter, hPairsSndFilter⟩ :=
    hFilterIdent (hexPolarTriangles R) (fun _ h => h)
  have hDirFlat : (hexPolarTriangles R).flatMap triEds = hexPolarDirEdges R := rfl
  rw [← hPairsEq, hDirFlat] at hPairsFstFilter hPairsSndFilter

  have hPairsFstNd : (pairs.map Prod.fst).Nodup := by
    rw [hPairsFstFilter]
    exact hDirNd.filter pIn

  have hPairsSndNd : (pairs.map Prod.snd).Nodup := by
    rw [hPairsSndFilter]
    exact (hDirNd.filter pOut).map Prod.swap_injective

  have hMemPairsFst : ∀ e : ℕ × ℕ,
      e ∈ pairs.map Prod.fst ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2 := by
    intro e
    rw [hPairsFstFilter, List.mem_filter]
    exact ⟨fun ⟨he, hp⟩ => ⟨he, cdec_of_true hp⟩, fun ⟨he, hp⟩ => ⟨he, cdec_true hp⟩⟩

  have hMemPairsSnd : ∀ e : ℕ × ℕ,
      e ∈ pairs.map Prod.snd ↔ e ∈ pairs.map Prod.fst := by
    intro ⟨x, y⟩
    rw [hMemPairsFst, hPairsSndFilter, List.mem_map]
    constructor
    · rintro ⟨⟨z, w⟩, hzw, hswap⟩
      dsimp only [Prod.swap] at hswap
      rcases Prod.mk.inj hswap.symm with ⟨rfl, rfl⟩
      rw [List.mem_filter] at hzw
      obtain ⟨hyx_dir, hpout⟩ := hzw
      obtain ⟨hyt, htx⟩ := cdec_of_true hpout
      have hxV : x < V := (hDirBounds (y, x) hyx_dir).2
      have hxN : x < N := hHiInt x hxV htx
      have hxy_dir : (x, y) ∈ hexPolarDirEdges R := by
        rcases hDirRev (y, x) hyx_dir with ⟨_, hxge⟩ | hrev
        · omega
        · exact hrev
      exact ⟨hxy_dir, htx, hyt⟩
    · rintro ⟨hxy_dir, htx, hyt⟩
      have hxV : x < V := (hDirBounds (x, y) hxy_dir).1
      have hxN : x < N := hHiInt x hxV htx
      have hyx_dir : (y, x) ∈ hexPolarDirEdges R := by
        rcases hDirRev (x, y) hxy_dir with ⟨hxge, _⟩ | hrev
        · omega
        · exact hrev
      exact ⟨(y, x), List.mem_filter.mpr ⟨hyx_dir, cdec_true ⟨hyt, htx⟩⟩, rfl⟩

  have h_dedup_id : ∀ L : List (ℕ × ℕ), L.Nodup → dedupNatPairs L = L := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hx, hxs⟩
        dsimp only [dedupNatPairs]
        rw [ih hxs]
        have hnot : xs.contains x = false :=
          Bool.eq_false_iff.mpr (fun hc => hx (List.contains_iff_mem.mp hc))
        rw [hnot]
        rfl

  let eds := activeMeshEdges R X t
  let nxt := nextActiveEdge R X t

  have hEdsMerge : eds = (pairs.map Prod.fst).mergeSort lexNatPairLe := by
    dsimp only [eds, activeMeshEdges, pairs]
    rw [h_dedup_id _ hPairsFstNd]

  have hEdsPermFst : List.Perm eds (pairs.map Prod.fst) := by
    rw [hEdsMerge]
    exact List.mergeSort_perm _ lexNatPairLe

  have hEdsNd : eds.Nodup := hEdsPermFst.nodup_iff.mpr hPairsFstNd

  have hMemEds : ∀ e : ℕ × ℕ,
      e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2 := by
    intro e
    rw [hEdsPermFst.mem_iff, hMemPairsFst]

  have hPairOfMem : ∀ e ∈ eds, (e, nxt e) ∈ pairs := by
    intro e he
    have he_fst : e ∈ pairs.map Prod.fst := hEdsPermFst.mem_iff.mp he
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := List.mem_map.mp he_fst
    have hisSome : (pairs.find? (fun p => p.1 == e)).isSome = true :=
      List.find?_isSome.mpr ⟨p₀, hp₀_mem, beq_iff_eq.mpr hp₀_eq⟩
    obtain ⟨q, hfind⟩ := Option.isSome_iff_exists.mp hisSome
    have hq_mem : q ∈ pairs := List.mem_of_find?_eq_some hfind
    have hq_fst : q.1 = e := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hfind).1
    have hnxt_eq : nxt e = q.2 := by
      dsimp only [nxt, nextActiveEdge, pairs] at hfind ⊢
      rw [hfind]
      rfl
    rw [hnxt_eq, ← hq_fst]
    exact hq_mem

  have hNxtMem : ∀ e ∈ eds, nxt e ∈ eds := by
    intro e he
    have hp := hPairOfMem e he
    have hsnd : nxt e ∈ pairs.map Prod.snd := List.mem_map.mpr ⟨(e, nxt e), hp, rfl⟩
    exact hEdsPermFst.mem_iff.mpr ((hMemPairsSnd (nxt e)).mp hsnd)

  have hNxtInj : ∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have hp₁ := hPairOfMem e₁ he₁
    have hp₂ := hPairOfMem e₂ he₂
    have hp_eq := List.inj_on_of_nodup_map hPairsSndNd hp₁ hp₂ heq
    exact (Prod.mk.inj hp_eq).1

  have hNxtSubStep : ∀ e ∈ eds,
      Relation.ReflTransGen (SublevelStep R X t) e.2 (nxt e).2 := by
    intro e he
    have hp : (e, nxt e) ∈ (hexPolarTriangles R).filterMap triPair := hPairOfMem e he
    obtain ⟨T, hT, hTP⟩ := List.mem_filterMap.mp hp
    rcases hTriCases T hT with ⟨hNone, _, _⟩ | ⟨e₁, e₂, hSome, _, _, hStep⟩
    · rw [hNone] at hTP; cases hTP
    · rw [hSome] at hTP
      injection hTP with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact hStep

  have trace_periodic_orbit_aux : ∀ (f : (ℕ × ℕ) → (ℕ × ℕ)) (e : ℕ × ℕ) (p : ℕ),
      1 ≤ p → (f^[p]) e = e → (∀ m, 1 ≤ m → m < p → (f^[m]) e ≠ e) →
      ∀ d : ℕ, d < p → ∀ fuel : ℕ, d + 1 ≤ fuel →
        traceEdgeCycle f e fuel ((f^[p - 1 - d]) e) =
          (List.range (d + 1)).map (fun m => (f^[p - 1 - d + m]) e) := by
    intro f e p hp1 hper hmin d
    induction d with
    | zero =>
        intro _ fuel hfuel
        cases fuel with
        | zero => omega
        | succ fl =>
            have hcur' : f ((f^[p - 1 - 0]) e) = e := by
              have h1 : (p - 1 - 0) + 1 = p := by omega
              calc f ((f^[p - 1 - 0]) e)
                  = (f^[(p - 1 - 0) + 1]) e := (Function.iterate_succ_apply' f (p - 1 - 0) e).symm
                _ = (f^[p]) e := by rw [h1]
                _ = e := hper
            simp only [traceEdgeCycle, hcur', beq_self_eq_true, ↓reduceIte]
            rfl
    | succ d ih =>
        intro hd1 fuel hfuel
        cases fuel with
        | zero => omega
        | succ fl =>
            let r := p - 1 - (d + 1)
            have hr1 : r + 1 = p - 1 - d := by omega
            have hcur_eq : f ((f^[r]) e) = (f^[p - 1 - d]) e := by
              calc f ((f^[r]) e)
                  = (f^[r + 1]) e := (Function.iterate_succ_apply' f r e).symm
                _ = (f^[p - 1 - d]) e := by rw [hr1]
            have hne : (f^[p - 1 - d]) e ≠ e := hmin (p - 1 - d) (by omega) (by omega)
            have hbeq : (f ((f^[r]) e) == e) = false := by
              rw [hcur_eq]
              exact beq_eq_false_iff_ne.mpr hne
            change (if (f ((f^[r]) e) == e) then [(f^[r]) e]
              else (f^[r]) e :: traceEdgeCycle f e fl (f ((f^[r]) e))) =
              (List.range (d + 1 + 1)).map (fun m => (f^[r + m]) e)
            rw [hbeq, if_neg Bool.false_ne_true, hcur_eq, ih (by omega) fl (by omega),
              @List.range_succ_eq_map (d + 1), List.map_cons, List.map_map]
            congr 1
            apply List.map_congr_left
            intro m _
            dsimp only [Function.comp]
            have hidx : p - 1 - d + m = r + (m + 1) := by omega
            rw [hidx]

  have trace_periodic_orbit : ∀ (f : (ℕ × ℕ) → (ℕ × ℕ)) (e : ℕ × ℕ) (p maxFuel : ℕ),
      1 ≤ p → p ≤ maxFuel → (f^[p]) e = e → (∀ m, 1 ≤ m → m < p → (f^[m]) e ≠ e) →
      traceEdgeCycle f e maxFuel e = (List.range p).map (fun m => (f^[m]) e) := by
    intro f e p maxFuel hp1 hpM hper hmin
    have h0 : p - 1 - (p - 1) = 0 := by omega
    have h1 : p - 1 + 1 = p := by omega
    have h := trace_periodic_orbit_aux f e p hp1 hper hmin (p - 1) (by omega) maxFuel (by omega)
    simpa only [h0, h1, Function.iterate_zero_apply, Nat.zero_add] using h

  have hIterMem : ∀ k : ℕ, ∀ e ∈ eds, (nxt^[k]) e ∈ eds := by
    intro k
    induction k with
    | zero => intro e he; exact he
    | succ k ih =>
        intro e he
        rw [Function.iterate_succ_apply']
        exact hNxtMem _ (ih e he)

  have hIterInj : ∀ k : ℕ, ∀ x ∈ eds, ∀ y ∈ eds, (nxt^[k]) x = (nxt^[k]) y → x = y := by
    intro k
    induction k with
    | zero => intro x _ y _ h; exact h
    | succ k ih =>
        intro x hx y hy h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
        have hnxt := ih (nxt x) (hNxtMem x hx) (nxt y) (hNxtMem y hy) h
        exact hNxtInj x hx y hy hnxt

  have hIterSubStep : ∀ k : ℕ, ∀ e ∈ eds,
      Relation.ReflTransGen (SublevelStep R X t) e.2 ((nxt^[k]) e).2 := by
    intro k
    induction k with
    | zero => intro e _; exact .refl
    | succ k ih =>
        intro e he
        rw [Function.iterate_succ_apply']
        exact (ih e he).trans (hNxtSubStep _ (hIterMem k e he))

  have hOrbitCyc : ∀ e ∈ eds,
      let cyc := traceEdgeCycle nxt e eds.length e
      (∃ xs, cyc = e :: xs) ∧
      e ∈ cyc ∧
      (∀ y ∈ cyc, ∃ k : ℕ, (nxt^[k]) e = y) ∧
      (∀ z ∈ eds, z ∈ cyc ↔ nxt z ∈ cyc) := by
    intro e he
    let M := eds.length
    let s : Finset ℕ := Finset.range (M + 1)
    let tSet : Finset (ℕ × ℕ) := eds.toFinset
    have hcard : tSet.card < s.card := by
      have ht_card : tSet.card = M := List.toFinset_card_of_nodup hEdsNd
      have hs_card : s.card = M + 1 := Finset.card_range (M + 1)
      omega
    have hmaps : Set.MapsTo (fun k => (nxt^[k]) e) (s : Set ℕ) (tSet : Set (ℕ × ℕ)) := by
      intro k _
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hIterMem k e he))
    obtain ⟨a, ha_s, b, hb_s, hab_ne, hab_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have ha_lt : a < M + 1 := Finset.mem_range.mp ha_s
    have hb_lt : b < M + 1 := Finset.mem_range.mp hb_s
    have hExPer : ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ (nxt^[m]) e = e := by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨b - a, by omega, by omega, ?_⟩
        have hb_split : b = a + (b - a) := by omega
        rw [hb_split, Function.iterate_add_apply] at hab_eq
        exact (hIterInj a e he ((nxt^[b - a]) e) (hIterMem (b - a) e he) hab_eq).symm
      · exact False.elim (hab_ne rfl)
      · refine ⟨a - b, by omega, by omega, ?_⟩
        have ha_split : a = b + (a - b) := by omega
        rw [ha_split, Function.iterate_add_apply] at hab_eq
        exact hIterInj b ((nxt^[a - b]) e) (hIterMem (a - b) e he) e he hab_eq
    obtain ⟨m₀, hm₀_1, hm₀_M, hm₀_per⟩ := hExPer
    letI : DecidablePred (fun m : ℕ => 1 ≤ m ∧ (nxt^[m]) e = e) := Classical.decPred _
    have hExFind : ∃ m : ℕ, 1 ≤ m ∧ (nxt^[m]) e = e := ⟨m₀, hm₀_1, hm₀_per⟩
    let p := Nat.find hExFind
    obtain ⟨hp1, hper⟩ := Nat.find_spec hExFind
    have hpM : p ≤ M := (Nat.find_min' hExFind ⟨hm₀_1, hm₀_per⟩).trans hm₀_M
    have hmin : ∀ m, 1 ≤ m → m < p → (nxt^[m]) e ≠ e := by
      intro m hm1 hmp hmeq
      exact Nat.find_min hExFind hmp ⟨hm1, hmeq⟩
    have hCycEq : traceEdgeCycle nxt e M e = (List.range p).map (fun m => (nxt^[m]) e) :=
      trace_periodic_orbit nxt e p M hp1 hpM hper hmin
    have hCons : ∃ xs, traceEdgeCycle nxt e M e = e :: xs := by
      have hp_succ : p = (p - 1) + 1 := by omega
      rw [hCycEq, hp_succ, List.range_succ_eq_map, List.map_cons]
      exact ⟨_, rfl⟩
    obtain ⟨xs, hxs⟩ := hCons
    refine ⟨⟨xs, hxs⟩, ?_, ?_, ?_⟩
    · rw [hxs]
      exact List.mem_cons_self
    · intro y hy
      rw [hCycEq, List.mem_map] at hy
      obtain ⟨k, _, hk⟩ := hy
      exact ⟨k, hk⟩
    · intro z hz
      rw [hCycEq]
      constructor
      · intro hz_mem
        obtain ⟨m, hm_r, rfl⟩ := List.mem_map.mp hz_mem
        have hm_lt : m < p := List.mem_range.mp hm_r
        by_cases hm1 : m + 1 < p
        · refine List.mem_map.mpr ⟨m + 1, List.mem_range.mpr hm1, ?_⟩
          exact Function.iterate_succ_apply' nxt m e
        · have hmp : m + 1 = p := by omega
          refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
          have hstep : nxt ((nxt^[m]) e) = (nxt^[p]) e := by
            rw [← hmp, Function.iterate_succ_apply']
          rw [hstep, hper]
          rfl
      · intro hnz_mem
        obtain ⟨m, hm_r, hnz_eq⟩ := List.mem_map.mp hnz_mem
        have hm_lt : m < p := List.mem_range.mp hm_r
        rcases m with _ | m'
        · have hprev : nxt ((nxt^[p - 1]) e) = e := by
            have hp_succ : (p - 1) + 1 = p := by omega
            calc nxt ((nxt^[p - 1]) e)
                = (nxt^[(p - 1) + 1]) e := (Function.iterate_succ_apply' nxt (p - 1) e).symm
              _ = (nxt^[p]) e := by rw [hp_succ]
              _ = e := hper
          have hz_eq : z = (nxt^[p - 1]) e :=
            hNxtInj z hz ((nxt^[p - 1]) e) (hIterMem (p - 1) e he)
              (hnz_eq.symm.trans hprev.symm)
          exact List.mem_map.mpr ⟨p - 1, List.mem_range.mpr (by omega), hz_eq.symm⟩
        · have hprev : nxt ((nxt^[m']) e) = (nxt^[m' + 1]) e :=
            (Function.iterate_succ_apply' nxt m' e).symm
          have hz_eq : z = (nxt^[m']) e :=
            hNxtInj z hz ((nxt^[m']) e) (hIterMem m' e he)
              (hnz_eq.symm.trans hprev.symm)
          exact List.mem_map.mpr ⟨m', List.mem_range.mpr (by omega), hz_eq.symm⟩

  have hCollectCoverAux : ∀ (fuel : ℕ) (rem : List (ℕ × ℕ)),
      (∀ z ∈ rem, z ∈ eds) →
      rem.Nodup →
      rem.length ≤ fuel →
      (∀ z ∈ rem, nxt z ∈ rem) →
      ∀ x ∈ rem, ∃ (e₀ : ℕ × ℕ) (xs : List (ℕ × ℕ)) (k : ℕ),
        (e₀ :: xs) ∈ collectEdgeCyclesAux nxt eds.length fuel rem ∧
        e₀ ∈ eds ∧
        (nxt^[k]) e₀ = x := by
    intro fuel
    induction fuel with
    | zero =>
        intro rem _ _ hlen _ x hx
        have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        cases hx
    | succ fuel ih =>
        intro rem hSub hRemNd hLen hClosed x hx
        cases rem with
        | nil => cases hx
        | cons e rest =>
            have he_eds : e ∈ eds := hSub e (by simp)
            obtain ⟨⟨xs_e, hcyc_cons⟩, he_in_cyc, hcyc_orb, hcyc_bi⟩ := hOrbitCyc e he_eds
            let cyc := traceEdgeCycle nxt e eds.length e
            by_cases hx_cyc : x ∈ cyc
            · obtain ⟨k, hk⟩ := hcyc_orb x hx_cyc
              refine ⟨e, xs_e, k, ?_, he_eds, hk⟩
              unfold collectEdgeCyclesAux
              dsimp only
              rw [hcyc_cons]
              exact List.mem_cons_self
            · let rem' := (e :: rest).filter (fun z => !cyc.contains z)
              have he_cont : cyc.contains e = true := List.contains_iff_mem.mpr he_in_cyc
              have hrem'_eq : rem' = rest.filter (fun z => !cyc.contains z) := by
                dsimp only [rem', List.filter]
                rw [he_cont]
                rfl
              have hrem'_sub : ∀ z ∈ rem', z ∈ eds := by
                intro z hz
                exact hSub z (List.mem_filter.mp hz).1
              have hrem'_nd : rem'.Nodup := hRemNd.filter _
              have hrem'_len : rem'.length ≤ fuel := by
                rw [hrem'_eq]
                have h1 : (rest.filter (fun z => !cyc.contains z)).length ≤ rest.length :=
                  List.length_filter_le _ _
                simp only [List.length_cons] at hLen
                omega
              have hrem'_closed : ∀ z ∈ rem', nxt z ∈ rem' := by
                intro z hz
                obtain ⟨hz_rem, hz_nc⟩ := List.mem_filter.mp hz
                have hz_not_cyc : z ∉ cyc := by
                  intro hmem
                  rw [List.contains_iff_mem.mpr hmem] at hz_nc
                  cases hz_nc
                have hnz_not_cyc : nxt z ∉ cyc :=
                  fun hmem => hz_not_cyc ((hcyc_bi z (hSub z hz_rem)).mpr hmem)
                have hnz_nc : (!cyc.contains (nxt z)) = true := by
                  cases hc : cyc.contains (nxt z)
                  · rfl
                  · exact False.elim (hnz_not_cyc (List.contains_iff_mem.mp hc))
                exact List.mem_filter.mpr ⟨hClosed z hz_rem, hnz_nc⟩
              have hx_rem' : x ∈ rem' := by
                refine List.mem_filter.mpr ⟨hx, ?_⟩
                cases hc : cyc.contains x
                · rfl
                · exact False.elim (hx_cyc (List.contains_iff_mem.mp hc))
              obtain ⟨e₀, xs, k, hmem, he₀, hk⟩ :=
                ih rem' hrem'_sub hrem'_nd hrem'_len hrem'_closed x hx_rem'
              refine ⟨e₀, xs, k, ?_, he₀, hk⟩
              dsimp only [collectEdgeCyclesAux]
              exact List.mem_cons_of_mem _ hmem

  have hCollectCover : ∀ x ∈ eds, ∃ (e₀ : ℕ × ℕ) (xs : List (ℕ × ℕ)) (k : ℕ),
      (e₀ :: xs) ∈ rawSliceEdgeCycles R X t ∧ e₀ ∈ eds ∧ (nxt^[k]) e₀ = x :=
    hCollectCoverAux eds.length eds (fun _ h => h) hEdsNd le_rfl hNxtMem

  have hCollectSingle : ∀ (col : List (ℕ × ℕ)),
      1 ≤ col.length →
      col.Nodup →
      List.Perm eds col →
      eds.headD (0, 0) = col.getD 0 (0, 0) →
      (∀ m < col.length, nxt (col.getD m (0, 0)) = col.getD ((m + 1) % col.length) (0, 0)) →
      rawSliceEdgeCycles R X t = [col] := by
    intro col hCol1 hColNd hPermCol hHeadCol hNxtCol
    let L := col.length
    let e₀ := col.getD 0 (0, 0)
    have hIterCol : ∀ m : ℕ, (nxt^[m]) e₀ = col.getD (m % L) (0, 0) := by
      intro m
      induction m with
      | zero =>
          have h0 : 0 % L = 0 := Nat.zero_mod L
          rw [h0]
          rfl
      | succ m ih =>
          rw [Function.iterate_succ_apply', ih, hNxtCol (m % L) (Nat.mod_lt m (by omega))]
          congr 1
          exact Nat.mod_add_mod m L 1
    have hPerL : (nxt^[L]) e₀ = e₀ := by
      rw [hIterCol L, Nat.mod_self]
    have hMinL : ∀ m, 1 ≤ m → m < L → (nxt^[m]) e₀ ≠ e₀ := by
      intro m hm1 hmL heq
      rw [hIterCol m, Nat.mod_eq_of_lt hmL] at heq
      have hm_get : col.getD m (0, 0) = col[m]'hmL := List.getD_eq_getElem col (0, 0) hmL
      have h0_get : e₀ = col[0]'hCol1 := List.getD_eq_getElem col (0, 0) hCol1
      rw [hm_get, h0_get] at heq
      rw [List.nodup_iff_injective_get] at hColNd
      have hfin := hColNd (show col.get ⟨m, hmL⟩ = col.get ⟨0, hCol1⟩ from heq)
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      omega
    have hEdsLen : eds.length = L := hPermCol.length_eq
    have hTraceCol : traceEdgeCycle nxt e₀ eds.length e₀ = col := by
      rw [trace_periodic_orbit nxt e₀ L eds.length hCol1 (by omega) hPerL hMinL]
      apply List.ext_getElem (by simp [L])
      intro m hm1 hm2
      simp only [List.getElem_map, List.getElem_range]
      rw [hIterCol m, Nat.mod_eq_of_lt hm2, List.getD_eq_getElem col (0, 0) hm2]
    unfold rawSliceEdgeCycles
    change collectEdgeCyclesAux nxt eds.length eds.length eds = [col]
    cases heds : eds with
    | nil =>
        rw [heds] at hEdsLen
        simp only [List.length_nil] at hEdsLen
        omega
    | cons hd tl =>
        have hhd : hd = e₀ := by
          rw [heds] at hHeadCol
          exact hHeadCol
        subst hhd
        simp only [List.length_cons]
        dsimp only [collectEdgeCyclesAux]
        have hTraceCol' : traceEdgeCycle nxt e₀ (tl.length + 1) e₀ = col := by
          simpa [heds] using hTraceCol
        rw [hTraceCol']
        have hFiltNil : (e₀ :: tl).filter (fun x => !col.contains x) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have hx_col : x ∈ col := hPermCol.mem_iff.mp (by simpa [heds] using hx)
          rw [List.contains_iff_mem.mpr hx_col]
          decide
        rw [hFiltNil]
        cases tl.length <;> rfl

  let S := SublevelStep R X t
  let E := Relation.ReflTransGen S

  have hSSymm : ∀ {x y : ℕ}, S x y → S y x := by
    intro x y ⟨hxV, hyV, hxt, hyt, T, hT, hxT, hyT⟩
    exact ⟨hyV, hxV, hyt, hxt, T, hT, hyT, hxT⟩

  have hESymm : ∀ {x y : ℕ}, E x y → E y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hSSymm hbc)).trans ih

  have hCompLe : ∀ u : ℕ, sublevelCompIdx R X t u ≤ rawSliceNumSecond R X t := by
    intro u
    unfold sublevelCompIdx rawSliceNumSecond
    split_ifs
    · exact Nat.zero_le _
    · dsimp only
      match hfind : (List.range (sublevelNonRootReps R X t).length).find? _ with
      | none => exact Nat.zero_le _
      | some idx =>
          dsimp only
          have hmem := List.mem_of_find?_eq_some hfind
          have hlt := List.mem_range.mp hmem
          omega

  have hCompInv : ∀ {u₁ u₂ : ℕ}, E u₁ u₂ →
      sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂ := by
    intro u₁ u₂ h12
    have heqv : ∀ z : ℕ, E u₁ z ↔ E u₂ z :=
      fun z => ⟨fun h => (hESymm h12).trans h, fun h => h12.trans h⟩
    have hdN : @decide (E u₁ N) (Classical.propDecidable _) =
        @decide (E u₂ N) (Classical.propDecidable _) := hdec_iff (heqv N)
    let reps := sublevelNonRootReps R X t
    have hdf : (fun idx => @decide (E u₁ (reps.getD idx 0)) (Classical.propDecidable _)) =
        (fun idx => @decide (E u₂ (reps.getD idx 0)) (Classical.propDecidable _)) := by
      funext idx
      exact hdec_iff (heqv (reps.getD idx 0))
    unfold sublevelCompIdx
    change (if @decide (E u₁ N) (Classical.propDecidable _) then 0
      else match (List.range reps.length).find?
        (fun idx => @decide (E u₁ (reps.getD idx 0)) (Classical.propDecidable _)) with
        | some idx => idx + 1 | none => 0) = _
    rw [hdN, hdf]
    rfl

  have hRepRealize : ∀ α ≤ rawSliceNumSecond R X t,
      ∃ w < V, (X w).2 < t ∧ sublevelCompIdx R X t w = α := by
    intro α hα
    let low := sublevelLowVerts R X t
    let reps := sublevelNonRootReps R X t
    rcases α with _ | idx
    · refine ⟨N, hN_lt_V, ?_, ?_⟩
      · rw [hBdy N le_rfl hN_lt_V]
        exact ht
      · unfold sublevelCompIdx
        rw [cdec_true .refl]
        rfl
    · have hidx : idx < reps.length := by
        dsimp only [reps]
        unfold rawSliceNumSecond at hα
        omega
      let r := reps[idx]'hidx
      have hr_mem : r ∈ reps := List.getElem_mem hidx
      have hr_filt := List.mem_filter.mp hr_mem
      have hr_low : r ∈ low := hr_filt.1
      obtain ⟨hr_notN, hr_min⟩ := cdec_of_true hr_filt.2
      have hlow_filt := List.mem_filter.mp hr_low
      have hrV : r < V := List.mem_range.mp hlow_filt.1
      have hrt : (X r).2 < t := cdec_of_true hlow_filt.2
      have hRepsNd : reps.Nodup := (List.nodup_range.filter _).filter _
      refine ⟨r, hrV, hrt, ?_⟩
      unfold sublevelCompIdx
      change (if @decide (E r N) (Classical.propDecidable _) then 0
        else match (List.range reps.length).find?
          (fun j => @decide (E r (reps.getD j 0)) (Classical.propDecidable _)) with
          | some j => j + 1 | none => 0) = idx + 1
      rw [cdec_false hr_notN, if_neg Bool.false_ne_true]
      let pred : ℕ → Bool := fun j => @decide (E r (reps.getD j 0)) (Classical.propDecidable _)
      have hget_idx : reps.getD idx 0 = r := List.getD_eq_getElem reps 0 hidx
      have hisSome : ((List.range reps.length).find? pred).isSome = true := by
        refine List.find?_isSome.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩
        dsimp only [pred]
        rw [hget_idx]
        exact cdec_true .refl
      obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.mp hisSome
      have hj_lt : j < reps.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hj_pred : pred j = true := (List.find?_eq_some_iff_append.mp hfind).1
      have hErj : E r (reps.getD j 0) := cdec_of_true hj_pred
      have hget_j : reps.getD j 0 = reps[j]'hj_lt := List.getD_eq_getElem reps 0 hj_lt
      rw [hget_j] at hErj
      have hj_mem : reps[j]'hj_lt ∈ reps := List.getElem_mem hj_lt
      have hj_filt := List.mem_filter.mp hj_mem
      have hj_min := (cdec_of_true hj_filt.2).2
      have hle1 : r ≤ reps[j]'hj_lt := hr_min _ hj_filt.1 hErj
      have hle2 : reps[j]'hj_lt ≤ r := hj_min _ hr_low (hESymm hErj)
      have hrj_eq : r = reps[j]'hj_lt := le_antisymm hle1 hle2
      rw [List.nodup_iff_injective_get] at hRepsNd
      have hfin := hRepsNd (show reps.get ⟨idx, hidx⟩ = reps.get ⟨j, hj_lt⟩ from hrj_eq)
      have hj_eq : j = idx := (congrArg Fin.val hfin).symm
      change (match (List.range reps.length).find? pred with
        | some j => j + 1 | none => 0) = idx + 1
      rw [hfind, hj_eq]

  let MeshStep : ℕ → ℕ → Prop := fun w₁ w₂ =>
    w₁ < V ∧ w₂ < V ∧ ∃ T ∈ hexPolarTriangles R,
      w₁ ∈ [T.1, T.2.1, T.2.2] ∧ w₂ ∈ [T.1, T.2.1, T.2.2]

  have hMeshSymm : ∀ {x y : ℕ}, MeshStep x y → MeshStep y x := by
    intro x y ⟨hx, hy, T, hT, hxT, hyT⟩
    exact ⟨hy, hx, T, hT, hyT, hxT⟩

  have hMeshRTGSymm : ∀ {x y : ℕ},
      Relation.ReflTransGen MeshStep x y → Relation.ReflTransGen MeshStep y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hMeshSymm hbc)).trans ih

  have hMeshTo0 : ∀ u < V, Relation.ReflTransGen MeshStep u 0 := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
        intro huV
        rcases Nat.eq_zero_or_pos u with rfl | hpos
        · exact .refl
        · obtain ⟨u', hu'_lt, T, hT, huT, hu'T⟩ := hDesc u hpos huV
          have hstep : MeshStep u u' := ⟨huV, by omega, T, hT, huT, hu'T⟩
          exact (Relation.ReflTransGen.single hstep).trans (ih u' hu'_lt (by omega))

  obtain ⟨v_hi, hv_hi_N, hv_hi_t⟩ := hHi
  have hv_hi_V : v_hi < V := by omega

  have hExitWalk : ∀ {w : ℕ}, Relation.ReflTransGen MeshStep w v_hi → (X w).2 < t →
      ∃ e ∈ hexPolarDirEdges R, (X e.1).2 > t ∧ t > (X e.2).2 ∧ E w e.2 := by
    intro w hw
    refine Relation.ReflTransGen.head_induction_on hw ?_ ?_
    · intro hlt
      linarith
    · intro a c hac _ ih ha_lt
      by_cases hc_lt : (X c).2 < t
      · obtain ⟨e, he_dir, he1, he2, hEc⟩ := ih hc_lt
        rcases hac with ⟨haV, hcV, T, hT, haT, hcT⟩
        have hSac : S a c := ⟨haV, hcV, ha_lt, hc_lt, T, hT,
          by simpa only [List.mem_cons, List.not_mem_nil, or_false] using haT,
          by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hcT⟩
        exact ⟨e, he_dir, he1, he2, (Relation.ReflTransGen.single hSac).trans hEc⟩
      · rcases hac with ⟨haV, hcV, ⟨v₁, v₂, v₃⟩, hT, haT, hcT⟩
        have hc_gt : t < (X c).2 := by
          rcases hVertDich c hcV with hlt | hgt
          · exact False.elim (hc_lt hlt)
          · exact hgt
        obtain ⟨hv₁V, hv₂V, hv₃V, _⟩ := hTriV (v₁, v₂, v₃) hT
        dsimp only at hv₁V hv₂V hv₃V haT hcT
        have haT' : a = v₁ ∨ a = v₂ ∨ a = v₃ := by
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using haT
        have hcT' : c = v₁ ∨ c = v₂ ∨ c = v₃ := by
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using hcT
        rcases hVertDich v₁ hv₁V with hv₁ | hv₁ <;>
          rcases hVertDich v₂ hv₂V with hv₂ | hv₂ <;>
          rcases hVertDich v₃ hv₃V with hv₃ | hv₃
        · rcases hcT' with rfl | rfl | rfl <;> linarith
        · refine ⟨(v₃, v₁), List.mem_flatMap.mpr ⟨(v₁, v₂, v₃), hT, by simp⟩,
            hv₃, hv₁, .single ⟨haV, hv₁V, ha_lt, hv₁, (v₁, v₂, v₃), hT, haT', Or.inl rfl⟩⟩
        · refine ⟨(v₂, v₃), List.mem_flatMap.mpr ⟨(v₁, v₂, v₃), hT, by simp⟩,
            hv₂, hv₃, .single ⟨haV, hv₃V, ha_lt, hv₃, (v₁, v₂, v₃), hT, haT', Or.inr (Or.inr rfl)⟩⟩
        · refine ⟨(v₃, v₁), List.mem_flatMap.mpr ⟨(v₁, v₂, v₃), hT, by simp⟩,
            hv₃, hv₁, .single ⟨haV, hv₁V, ha_lt, hv₁, (v₁, v₂, v₃), hT, haT', Or.inl rfl⟩⟩
        · refine ⟨(v₁, v₂), List.mem_flatMap.mpr ⟨(v₁, v₂, v₃), hT, by simp⟩,
            hv₁, hv₂, .single ⟨haV, hv₂V, ha_lt, hv₂, (v₁, v₂, v₃), hT, haT', Or.inr (Or.inl rfl)⟩⟩
        · refine ⟨(v₁, v₂), List.mem_flatMap.mpr ⟨(v₁, v₂, v₃), hT, by simp⟩,
            hv₁, hv₂, .single ⟨haV, hv₂V, ha_lt, hv₂, (v₁, v₂, v₃), hT, haT', Or.inr (Or.inl rfl)⟩⟩
        · refine ⟨(v₂, v₃), List.mem_flatMap.mpr ⟨(v₁, v₂, v₃), hT, by simp⟩,
            hv₂, hv₃, .single ⟨haV, hv₃V, ha_lt, hv₃, (v₁, v₂, v₃), hT, haT', Or.inr (Or.inr rfl)⟩⟩
        · rcases haT' with rfl | rfl | rfl <;> linarith

  constructor
  · refine ⟨by simp [rawSliceSurfComps, rawSlicePolys], ?_, ?_⟩
    · intro α hα
      unfold rawSliceSurfComps at hα
      obtain ⟨cyc, _, rfl⟩ := List.mem_map.mp hα
      cases cyc with
      | nil => exact Nat.zero_le _
      | cons e _ => exact hCompLe e.2
    · intro α hα
      obtain ⟨w, hwV, hwt, hw_idx⟩ := hRepRealize α hα
      have hWalk : Relation.ReflTransGen MeshStep w v_hi :=
        (hMeshTo0 w hwV).trans (hMeshRTGSymm (hMeshTo0 v_hi hv_hi_V))
      obtain ⟨e, he_dir, he1, he2, hEw⟩ := hExitWalk hWalk hwt
      have he_eds : e ∈ eds := (hMemEds e).mpr ⟨he_dir, he1, he2⟩
      obtain ⟨e₀, xs, k, hcyc_mem, he₀_eds, hk_eq⟩ := hCollectCover e he_eds
      have hEe₀ : E e₀.2 e.2 := by
        rw [← hk_eq]
        exact hIterSubStep k e₀ he₀_eds
      have hIdxEq : sublevelCompIdx R X t e₀.2 = α := by
        rw [hCompInv hEe₀, ← hCompInv hEw, hw_idx]
      unfold rawSliceSurfComps
      exact List.mem_map.mpr ⟨e₀ :: xs, hcyc_mem, hIdxEq⟩
  · intro hAllHi
    obtain ⟨hColLen, hColNd, hCol0, hColBds⟩ := hColSpec
    let col := plCollarEdges R
    have hCol1 : 1 ≤ col.length := by
      dsimp only [col]
      omega
    have hBdyConn : ∀ m < 6 * R, E (N + m) N := by
      intro m
      induction m with
      | zero =>
          intro _
          rw [Nat.add_zero]
      | succ m ih =>
          intro hm
          obtain ⟨T, hT, hmT, hm1T⟩ := hBdyStep m (by omega)
          have hStep : S (N + (m + 1)) (N + m) := by
            refine ⟨by omega, by omega, ?_, ?_, T, hT, ?_, ?_⟩
            · rw [hBdy (N + (m + 1)) (by omega) (by omega)]
              exact ht
            · rw [hBdy (N + m) (by omega) (by omega)]
              exact ht
            · have hadd : N + (m + 1) = N + m + 1 := by omega
              rw [hadd]
              simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm1T
            · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hmT
          exact (Relation.ReflTransGen.single hStep).trans (ih (by omega))
    have hQ0 : rawSliceNumSecond R X t = 0 := by
      have hRepsNil : sublevelNonRootReps R X t = [] := by
        unfold sublevelNonRootReps
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        have hu_filt := List.mem_filter.mp hu
        have huV : u < V := List.mem_range.mp hu_filt.1
        have hut : (X u).2 < t := cdec_of_true hu_filt.2
        have hu_ge_N : N ≤ u := by
          by_contra hlt
          have hgt := hAllHi u (by omega)
          linarith
        have hEuN : E u N := by
          have hu_eq : u = N + (u - N) := by omega
          rw [hu_eq]
          exact hBdyConn (u - N) (by omega)
        rw [cdec_false (fun hbad => hbad.1 hEuN)]
        decide
      unfold rawSliceNumSecond
      rw [hRepsNil]
      rfl
    let cycCol := (List.range col.length).map (fun m =>
      (col.getD m (0, 0), col.getD ((m + 1) % col.length) (0, 0)))
    have hCycColFst : cycCol.map Prod.fst = col := by
      apply List.ext_getElem (by simp [cycCol])
      intro m _ hm2
      simp only [cycCol, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem col (0, 0) hm2
    have hPermPairsCol : List.Perm pairs cycCol := hColPerm hAllHi
    have hPermFstCol : List.Perm (pairs.map Prod.fst) col := by
      have hm := hPermPairsCol.map Prod.fst
      rwa [hCycColFst] at hm
    have hPermEdsCol : List.Perm eds col := hEdsPermFst.trans hPermFstCol
    have hLexIff : ∀ p q : ℕ × ℕ,
        lexNatPairLe p q = true ↔ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩
      unfold lexNatPairLe
      dsimp only
      by_cases h1 : p1 = q1
      · subst h1
        simp
      · have hb : (p1 == q1) = false := beq_eq_false_iff_ne.mpr h1
        rw [hb, if_neg Bool.false_ne_true, decide_eq_true_eq]
        omega
    have hLexTrans : ∀ a b c : ℕ × ℕ,
        lexNatPairLe a b = true → lexNatPairLe b c = true → lexNatPairLe a c = true := by
      intro a b c hab hbc
      rw [hLexIff] at hab hbc ⊢
      omega
    have hLexTotal : ∀ a b : ℕ × ℕ, (lexNatPairLe a b || lexNatPairLe b a) = true := by
      intro a b
      rw [Bool.or_eq_true, hLexIff, hLexIff]
      omega
    have hLexAnti : ∀ a b : ℕ × ℕ,
        lexNatPairLe a b = true → lexNatPairLe b a = true → a = b := by
      intro ⟨a1, a2⟩ ⟨b1, b2⟩ hab hba
      rw [hLexIff] at hab hba
      dsimp only at hab hba
      exact Prod.ext (by omega) (by omega)
    let e₀ := col.getD 0 (0, 0)
    have he₀_eq : e₀ = (hexPolarRingStart (R - 1), N) := by
      dsimp only [e₀, col]
      rw [hCol0, hRingR]
    have he₀_mem : e₀ ∈ col := by
      dsimp only [e₀]
      rw [List.getD_eq_getElem col (0, 0) hCol1]
      exact List.getElem_mem hCol1
    have he₀_min : ∀ e ∈ col, lexNatPairLe e₀ e = true := by
      intro e he
      obtain ⟨h1, _, h3, _⟩ := hColBds e he
      rw [hLexIff, he₀_eq]
      dsimp only
      omega
    have hSorted : List.Pairwise (fun a b => lexNatPairLe a b = true) eds := by
      rw [hEdsMerge]
      exact List.pairwise_mergeSort hLexTrans hLexTotal (pairs.map Prod.fst)
    have hHeadCol : eds.headD (0, 0) = e₀ := by
      cases heds : eds with
      | nil =>
          have hlen := hPermEdsCol.length_eq
          rw [heds] at hlen
          simp only [List.length_nil] at hlen
          omega
      | cons hd tl =>
          dsimp only [List.headD]
          rw [heds] at hSorted
          obtain ⟨hRel, _⟩ := List.pairwise_cons.mp hSorted
          have hhd_col : hd ∈ col := hPermEdsCol.mem_iff.mp (by simp [heds])
          have h1 : lexNatPairLe e₀ hd = true := he₀_min hd hhd_col
          have he₀_eds : e₀ ∈ hd :: tl := by
            rw [← heds]
            exact hPermEdsCol.mem_iff.mpr he₀_mem
          rcases List.mem_cons.mp he₀_eds with rfl | htl
          · rfl
          · exact hLexAnti hd e₀ (hRel e₀ htl) h1
    have hNxtCol : ∀ m < col.length,
        nxt (col.getD m (0, 0)) = col.getD ((m + 1) % col.length) (0, 0) := by
      intro m hm
      let em := col.getD m (0, 0)
      let qm : (ℕ × ℕ) × (ℕ × ℕ) := (em, col.getD ((m + 1) % col.length) (0, 0))
      have hqm_mem : qm ∈ pairs :=
        hPermPairsCol.mem_iff.mpr (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
      have hem_col : em ∈ col := by
        dsimp only [em]
        rw [List.getD_eq_getElem col (0, 0) hm]
        exact List.getElem_mem hm
      have hem_eds : em ∈ eds := hPermEdsCol.mem_iff.mpr hem_col
      have hp_em : (em, nxt em) ∈ pairs := hPairOfMem em hem_eds
      have hp_eq := List.inj_on_of_nodup_map hPairsFstNd hp_em hqm_mem rfl
      exact (Prod.mk.inj hp_eq).2
    have hRawCyc : rawSliceEdgeCycles R X t = [col] :=
      hCollectSingle col hCol1 hColNd hPermEdsCol hHeadCol hNxtCol
    have hPolysCol : rawSlicePolys R X t = [plCollarPolygon R X t] := by
      unfold rawSlicePolys plCollarPolygon
      rw [hRawCyc, List.map_singleton]
      congr 1
      apply List.map_congr_left
      intro e he
      obtain ⟨_, _, he2_lo, he2_hi⟩ := hColBds e he
      have he2_zero : (X e.2).2 = 0 := hBdy e.2 he2_lo he2_hi
      unfold plLevelPt
      simp [he2_zero]
    have hScsCol : rawSliceSurfComps R X t = [0] := by
      unfold rawSliceSurfComps
      rw [hRawCyc, List.map_singleton]
      congr 1
      cases col with
      | nil => rfl
      | cons c₀ _ =>
          dsimp only
          have hle := hCompLe c₀.2
          omega
    exact ⟨hPolysCol, hScsCol, hQ0⟩


theorem mesh_euler_and_sublevel_topology (R : ℕ) (X : ℕ → R3 × ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hIntPos : ∀ v, v < hexPolarNumIntVerts R → 0 < (X v).2)
    (hIntDist : ∀ v₁ v₂, v₁ < v₂ → v₂ < hexPolarNumIntVerts R → (X v₁).2 ≠ (X v₂).2) :
    (∀ v < hexPolarNumIntVerts R,
      (hexPolarLink R v).length = 6 ∧
      (hexPolarLink R v).Nodup ∧
      plSignChanges R X v ∈ ([0, 2, 4, 6] : List ℕ)) ∧
    (((List.range (hexPolarNumIntVerts R)).map
      (fun v => (1 : ℤ) - ((plSignChanges R X v : ℤ) / 2))).sum = 1) ∧
    (∀ v < hexPolarNumIntVerts R,
      (∀ u < hexPolarNumIntVerts R, u ≠ v → (X u).2 < (X v).2) →
      plSignChanges R X v = 0) ∧
    (∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsValidSurfLabeling
        (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t) ∧
      ((∀ v < hexPolarNumIntVerts R, t < (X v).2) →
        rawSlicePolys R X t = [plCollarPolygon R X t] ∧
        rawSliceSurfComps R X t = [0] ∧
        rawSliceNumSecond R X t = 0) ∧
      (∀ v_max < hexPolarNumIntVerts R,
        (∀ u < hexPolarNumIntVerts R, u ≠ v_max → (X u).2 < (X v_max).2) →
        (∀ u < hexPolarNumIntVerts R, u ≠ v_max → (X u).2 < t) →
        t < (X v_max).2 →
        ∃ (P_end : List R3) (T_of : ℝ → ℕ × ℕ × ℕ) (w_of : ℝ → ℝ × ℝ × ℝ),
          rawSlicePolys R X t = [P_end] ∧
          P_end.length = 6 ∧
          rawSliceSurfComps R X t = [0] ∧
          rawSliceNumSecond R X t = 0 ∧
          (∀ s ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
            T_of s ∈ hexPolarTriangles R ∧
            v_max ∈ [(T_of s).1, (T_of s).2.1, (T_of s).2.2] ∧
            IsBarycentric3 (w_of s) ∧
            plCurve P_end s = (plEvalTri X (T_of s) (w_of s)).1) ∧
          (∀ s₁ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
            ∀ s₂ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
            (∀ u : ℕ, plTriWeight (T_of s₁) (w_of s₁) u = plTriWeight (T_of s₂) (w_of s₂) u) →
            s₁ = s₂))) :=
by
  obtain ⟨_, _, _, hTri₀⟩ := hex_polar_ring_and_triangle_bounds R hR
  have hSix : ∀ v < hexPolarNumIntVerts R,
      (hexPolarLink R v).length = 6 ∧
      ∀ k < 6,
        let u₁ := (hexPolarLink R v).getD k 0
        let u₂ := (hexPolarLink R v).getD ((k + 1) % 6) 0
        (v, u₁, u₂) ∈ hexPolarTriangles R ∨
        (u₂, v, u₁) ∈ hexPolarTriangles R ∨
        (u₁, u₂, v) ∈ hexPolarTriangles R :=
    fun v hv => hex_polar_link_six_cycle R hR v hv
  obtain ⟨hDirNd, hDirRev, hDesc, hBdyStep, hColSpec, hColPerm⟩ :=
    hex_polar_dir_edges_and_collar_skeleton R hR
  have hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2] :=
    fun T hT => ⟨(hTri₀ T hT).1, (hTri₀ T hT).2.1, (hTri₀ T hT).2.2.1, (hTri₀ T hT).2.2.2.1⟩

  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have h_pr_sq : ∀ z : ℝ × ℝ, (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    fun z => Real.sq_sqrt (by positivity)
  have cdec_true : ∀ {P : Prop}, P → @decide P (Classical.propDecidable _) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have cdec_false : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable _) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h

  let pairFn : ℕ → ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun v T =>
    if T.1 == v then some (T.2.1, T.2.2)
    else if T.2.1 == v then some (T.2.2, T.1)
    else if T.2.2 == v then some (T.1, T.2.1)
    else none

  let linkPairs : ℕ → List (ℕ × ℕ) := fun v => (hexPolarTriangles R).filterMap (pairFn v)

  have h_walk_len : ∀ (ps : List (ℕ × ℕ)) (m cur : ℕ),
      (hexPolarLinkWalk ps m cur).length = m := by
    intro ps m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro cur; simp [hexPolarLinkWalk, ih]

  have h_outNbrs_nd : ∀ (v : ℕ) (L : List (ℕ × ℕ)), L.Nodup →
      (L.filterMap (fun e => if e.1 == v then some e.2 else none)).Nodup := by
    intro v L
    induction L with
    | nil => intro _; simp
    | cons e es ih =>
        rcases e with ⟨x, y⟩
        intro hnd
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hnotmem, hes_nd⟩
        by_cases hxv : (x == v) = true
        · have hx_eq : x = v := beq_iff_eq.mp hxv
          subst hx_eq
          rw [List.filterMap_cons]
          simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons]
          refine ⟨?_, ih hes_nd⟩
          intro hy
          rcases List.mem_filterMap.mp hy with ⟨⟨x', y'⟩, hmem, hfy⟩
          split_ifs at hfy with hx'
          injection hfy with hy_eq
          subst hy_eq
          have hx'_eq : x' = x := beq_iff_eq.mp hx'
          subst hx'_eq
          exact hnotmem hmem
        · rw [List.filterMap_cons]
          simp only [hxv, Bool.false_eq_true, ↓reduceIte]
          exact ih hes_nd

  have h_pairs_fst_eq : ∀ (v : ℕ) (ts : List (ℕ × ℕ × ℕ)),
      (∀ T ∈ ts, List.Nodup [T.1, T.2.1, T.2.2]) →
      ((ts.filterMap (pairFn v)).map Prod.fst) =
        (ts.flatMap (fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)])).filterMap
          (fun e => if e.1 == v then some e.2 else none) := by
    intro v ts
    induction ts with
    | nil => intro _; rfl
    | cons T rest ih =>
        rcases T with ⟨a, b, c⟩
        intro hnd_all
        have hnd_T : List.Nodup [a, b, c] := hnd_all (a, b, c) (by simp)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd_T
        rcases hnd_T with ⟨⟨hab, hac⟩, hbc⟩
        have h_head : ((pairFn v (a, b, c)).toList.map Prod.fst) =
            ([(a, b), (b, c), (c, a)]).filterMap (fun e => if e.1 == v then some e.2 else none) := by
          by_cases ha : a = v
          · subst ha
            have hba : b ≠ a := Ne.symm hab
            have hca : c ≠ a := Ne.symm hac
            simp [pairFn, hba, hca]
          · by_cases hb : b = v
            · subst hb
              have hcb : c ≠ b := Ne.symm hbc
              simp [pairFn, ha, hcb]
            · by_cases hc : c = v
              · subst hc
                simp [pairFn, ha, hb]
              · simp [pairFn, ha, hb, hc]
        have h_ih := ih (fun T' hT' => hnd_all T' (by simp [hT']))
        rw [List.flatMap_cons, List.filterMap_append, ← h_ih, ← h_head, List.filterMap_cons]
        cases pairFn v (a, b, c) <;> rfl

  have h_pairs_fst_nd : ∀ v : ℕ, ((linkPairs v).map Prod.fst).Nodup := by
    intro v
    dsimp only [linkPairs]
    rw [h_pairs_fst_eq v (hexPolarTriangles R) (fun t ht => (hTriV t ht).2.2.2)]
    exact h_outNbrs_nd v (hexPolarDirEdges R) hDirNd

  have h_filter_len_eq_sum : ∀ {α : Type} (L : List α) (p : α → Bool),
      (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum := by
    intro α L p
    induction L with
    | nil => rfl
    | cons hd tl ih =>
        cases h : p hd <;> simp [List.filter, h, ih, Nat.add_comm]

  let cycBoolChg : Bool → Bool → Bool → Bool → Bool → Bool → ℕ :=
    fun b0 b1 b2 b3 b4 b5 =>
      (if b0 != b1 then 1 else 0) + (if b1 != b2 then 1 else 0) +
      (if b2 != b3 then 1 else 0) + (if b3 != b4 then 1 else 0) +
      (if b4 != b5 then 1 else 0) + (if b5 != b0 then 1 else 0)

  let toZ : Bool → ℤ := fun b => if b then 1 else 0
  have h_xor_sq : ∀ x y : Bool,
      (if (x != y) then (1 : ℤ) else 0) = toZ x + toZ y - 2 * toZ x * toZ y := by
    intro x y
    cases x <;> cases y <;> decide

  have h_bool6_even : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      cycBoolChg b0 b1 b2 b3 b4 b5 ∈ ([0, 2, 4, 6] : List ℕ) := by
    intro b0 b1 b2 b3 b4 b5
    have h_le : cycBoolChg b0 b1 b2 b3 b4 b5 ≤ 6 := by
      dsimp only [cycBoolChg]
      have i0 : (if b0 != b1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have i1 : (if b1 != b2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have i2 : (if b2 != b3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have i3 : (if b3 != b4 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have i4 : (if b4 != b5 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have i5 : (if b5 != b0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    have h_even_z : ((cycBoolChg b0 b1 b2 b3 b4 b5 : ℕ) : ℤ) =
        2 * (toZ b0 + toZ b1 + toZ b2 + toZ b3 + toZ b4 + toZ b5 -
             (toZ b0 * toZ b1 + toZ b1 * toZ b2 + toZ b2 * toZ b3 +
              toZ b3 * toZ b4 + toZ b4 * toZ b5 + toZ b5 * toZ b0)) := by
      dsimp only [cycBoolChg]
      push_cast
      rw [h_xor_sq b0 b1, h_xor_sq b1 b2, h_xor_sq b2 b3,
          h_xor_sq b3 b4, h_xor_sq b4 b5, h_xor_sq b5 b0]
      ring
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

  have h_filter_range6 : ∀ p : ℕ → Bool,
      ((List.range 6).filter p).length =
        (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
        (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0) := by
    intro p
    rw [h_filter_len_eq_sum]
    have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
    rw [hr6]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

  
  have hLinkAll : ∀ v < hexPolarNumIntVerts R,
      (hexPolarLink R v).length = 6 ∧
      (hexPolarLink R v).Nodup ∧
      plSignChanges R X v ∈ ([0, 2, 4, 6] : List ℕ) ∧
      List.Perm (linkPairs v)
        ((List.range 6).map (fun k =>
          ((hexPolarLink R v).getD k 0, (hexPolarLink R v).getD ((k + 1) % 6) 0))) := by
    intro v hv
    obtain ⟨hLen, hCyc⟩ := hSix v hv
    set lk := hexPolarLink R v
    set pairs := linkPairs v
    set P₀ := hexPolarPoint R 0

    have hPairsLen : pairs.length = 6 := by
      have hlk_def : lk = match pairs with
        | [] => []
        | p0 :: _ => hexPolarLinkWalk pairs pairs.length p0.1 := rfl
      cases hp : pairs with
      | nil =>
          rw [hp] at hlk_def
          rw [hlk_def] at hLen
          cases hLen
      | cons p0 rest =>
          rw [hp] at hlk_def
          dsimp only at hlk_def
          have hw := h_walk_len (p0 :: rest) (p0 :: rest).length p0.1
          rw [← hlk_def] at hw
          rw [← hw, hLen]

    have hStepProps : ∀ k < 6,
        let u₁ := lk.getD k 0
        let u₂ := lk.getD ((k + 1) % 6) 0
        u₁ < hexPolarNumVerts R ∧ u₂ < hexPolarNumVerts R ∧
        v ≠ u₁ ∧ v ≠ u₂ ∧ u₁ ≠ u₂ ∧
        (u₁, u₂) ∈ pairs ∧
        1 / (R : ℝ) ≤ polarRadius (P₀ u₁ - P₀ v) ∧
        polarRadius (P₀ u₂ - P₀ u₁) ≤ 3 / (2 * (R : ℝ)) ∧
        3 / (4 * (R : ℝ) ^ 2) ≤
          ((P₀ u₁).1 - (P₀ v).1) * ((P₀ u₂).2 - (P₀ v).2) -
          ((P₀ u₁).2 - (P₀ v).2) * ((P₀ u₂).1 - (P₀ v).1) := by
      intro k hk
      dsimp only
      set u₁ := lk.getD k 0
      set u₂ := lk.getD ((k + 1) % 6) 0
      rcases hCyc k hk with h1 | h2 | h3
      · obtain ⟨ha_lt, hb_lt, hc_lt, hnd, ha_lb, _, hb_lb, hb_ub, _, _, hdet⟩ := hTri₀ (v, u₁, u₂) h1
        dsimp only at ha_lt hb_lt hc_lt hnd ha_lb hb_ub hdet
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        rcases hnd with ⟨⟨hvu1, hvu2⟩, hu12⟩
        have hmem : (u₁, u₂) ∈ pairs :=
          List.mem_filterMap.mpr ⟨(v, u₁, u₂), h1, by simp [pairFn]⟩
        exact ⟨hb_lt, hc_lt, hvu1, hvu2, hu12, hmem, ha_lb, hb_ub, hdet⟩
      · obtain ⟨ha_lt, hb_lt, hc_lt, hnd, _, _, hb_lb, _, _, hc_ub, hdet⟩ := hTri₀ (u₂, v, u₁) h2
        dsimp only at ha_lt hb_lt hc_lt hnd hb_lb hc_ub hdet
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        rcases hnd with ⟨⟨hu2v, hu2u1⟩, hvu1⟩
        have hmem : (u₁, u₂) ∈ pairs :=
          List.mem_filterMap.mpr ⟨(u₂, v, u₁), h2, by simp [pairFn, hu2v]⟩
        have hdet' : ((P₀ u₁).1 - (P₀ v).1) * ((P₀ u₂).2 - (P₀ v).2) -
            ((P₀ u₁).2 - (P₀ v).2) * ((P₀ u₂).1 - (P₀ v).1) =
            ((P₀ v).1 - (P₀ u₂).1) * ((P₀ u₁).2 - (P₀ u₂).2) -
            ((P₀ v).2 - (P₀ u₂).2) * ((P₀ u₁).1 - (P₀ u₂).1) := by ring
        rw [← hdet'] at hdet
        exact ⟨hc_lt, ha_lt, hvu1, Ne.symm hu2v, Ne.symm hu2u1, hmem, hb_lb, hc_ub, hdet⟩
      · obtain ⟨ha_lt, hb_lt, hc_lt, hnd, _, ha_ub, _, _, hc_lb, _, hdet⟩ := hTri₀ (u₁, u₂, v) h3
        dsimp only at ha_lt hb_lt hc_lt hnd ha_ub hc_lb hdet
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        rcases hnd with ⟨⟨hu12, hu1v⟩, hu2v⟩
        have hmem : (u₁, u₂) ∈ pairs :=
          List.mem_filterMap.mpr ⟨(u₁, u₂, v), h3, by simp [pairFn, hu1v, hu2v]⟩
        have hdet' : ((P₀ u₁).1 - (P₀ v).1) * ((P₀ u₂).2 - (P₀ v).2) -
            ((P₀ u₁).2 - (P₀ v).2) * ((P₀ u₂).1 - (P₀ v).1) =
            ((P₀ u₂).1 - (P₀ u₁).1) * ((P₀ v).2 - (P₀ u₁).2) -
            ((P₀ u₂).2 - (P₀ u₁).2) * ((P₀ v).1 - (P₀ u₁).1) := by ring
        rw [← hdet'] at hdet
        exact ⟨ha_lt, hb_lt, Ne.symm hu1v, Ne.symm hu2v, hu12, hmem, hc_lb, ha_ub, hdet⟩

    have hNextEq : ∀ a < 6, ∀ b < 6, lk.getD a 0 = lk.getD b 0 →
        lk.getD ((a + 1) % 6) 0 = lk.getD ((b + 1) % 6) 0 := by
      intro a ha b hb hab
      have hpa : (lk.getD a 0, lk.getD ((a + 1) % 6) 0) ∈ pairs := (hStepProps a ha).2.2.2.2.2.1
      have hpb : (lk.getD b 0, lk.getD ((b + 1) % 6) 0) ∈ pairs := (hStepProps b hb).2.2.2.2.2.1
      have hinj := List.inj_on_of_nodup_map (h_pairs_fst_nd v) hpa hpb hab
      exact (Prod.mk.inj hinj).2

    have hShiftEq : ∀ (i j : ℕ), i < 6 → j < 6 → lk.getD i 0 = lk.getD j 0 →
        ∀ r : ℕ, lk.getD ((i + r) % 6) 0 = lk.getD ((j + r) % 6) 0 := by
      intro i j hi hj hij r
      induction r with
      | zero => simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij
      | succ r ih =>
          have h1 : (i + (r + 1)) % 6 = ((i + r) % 6 + 1) % 6 := by omega
          have h2 : (j + (r + 1)) % 6 = ((j + r) % 6 + 1) % 6 := by omega
          rw [h1, h2]
          exact hNextEq ((i + r) % 6) (by omega) ((j + r) % 6) (by omega) ih

    have hNoDupIdx : ∀ i < 6, ∀ j < 6, i < j → lk.getD i 0 ≠ lk.getD j 0 := by
      intro i hi j hj hij h_eq
      set m := j - i
      have hm_lo : 1 ≤ m := by omega
      have hm_hi : m ≤ 5 := by omega
      have hPer : ∀ a < 6, lk.getD a 0 = lk.getD ((a + m) % 6) 0 := by
        intro a ha
        have h := hShiftEq i j hi hj h_eq (6 - i + a)
        have h1 : (i + (6 - i + a)) % 6 = a := by omega
        have h2 : (j + (6 - i + a)) % 6 = (a + m) % 6 := by omega
        rwa [h1, h2] at h
      have hPosArea : (0 : ℝ) < 3 / (4 * (R : ℝ) ^ 2) := by positivity
      interval_cases m
      · have h01 : lk.getD 0 0 = lk.getD 1 0 := hPer 0 (by omega)
        exact (hStepProps 0 (by omega)).2.2.2.2.1 h01
      · have h02 : lk.getD 0 0 = lk.getD 2 0 := hPer 0 (by omega)
        have hd0 := (hStepProps 0 (by omega)).2.2.2.2.2.2.2.2
        have hd1 := (hStepProps 1 (by omega)).2.2.2.2.2.2.2.2
        rw [← h02] at hd1
        linarith
      · have h03 : lk.getD 0 0 = lk.getD 3 0 := hPer 0 (by omega)
        set u0 := lk.getD 0 0
        set u1 := lk.getD 1 0
        set u2 := lk.getD 2 0
        have hp0 := (hStepProps 0 (by omega)).2.2.2.2.2.2
        have hp1 := (hStepProps 1 (by omega)).2.2.2.2.2.2
        have hp2 := (hStepProps 2 (by omega)).2.2.2.2.2.2
        rw [← h03] at hp2
        let q0 : ℝ × ℝ := ((R : ℝ) * ((P₀ u0).1 - (P₀ v).1), (R : ℝ) * ((P₀ u0).2 - (P₀ v).2))
        let q1 : ℝ × ℝ := ((R : ℝ) * ((P₀ u1).1 - (P₀ v).1), (R : ℝ) * ((P₀ u1).2 - (P₀ v).2))
        let q2 : ℝ × ℝ := ((R : ℝ) * ((P₀ u2).1 - (P₀ v).1), (R : ℝ) * ((P₀ u2).2 - (P₀ v).2))
        have h_scale_lb : ∀ w : ℕ, 1 / (R : ℝ) ≤ polarRadius (P₀ w - P₀ v) →
            1 ≤ ((R : ℝ) * ((P₀ w).1 - (P₀ v).1)) ^ 2 + ((R : ℝ) * ((P₀ w).2 - (P₀ v).2)) ^ 2 := by
          intro w hlb
          have hnn : 0 ≤ 1 / (R : ℝ) := by positivity
          have hsq : (1 / (R : ℝ)) ^ 2 ≤ (polarRadius (P₀ w - P₀ v)) ^ 2 := by nlinarith
          rw [h_pr_sq] at hsq
          have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (R : ℝ))
          have h1 : (R : ℝ) ^ 2 * (1 / (R : ℝ)) ^ 2 = 1 := by field_simp
          have h2 : (R : ℝ) ^ 2 * ((P₀ w - P₀ v).1 ^ 2 + (P₀ w - P₀ v).2 ^ 2) =
              ((R : ℝ) * ((P₀ w).1 - (P₀ v).1)) ^ 2 + ((R : ℝ) * ((P₀ w).2 - (P₀ v).2)) ^ 2 := by
            simp only [Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        have h_scale_ub : ∀ w₁ w₂ : ℕ, polarRadius (P₀ w₂ - P₀ w₁) ≤ 3 / (2 * (R : ℝ)) →
            (((R : ℝ) * ((P₀ w₂).1 - (P₀ v).1)) - ((R : ℝ) * ((P₀ w₁).1 - (P₀ v).1))) ^ 2 +
            (((R : ℝ) * ((P₀ w₂).2 - (P₀ v).2)) - ((R : ℝ) * ((P₀ w₁).2 - (P₀ v).2))) ^ 2 ≤ 9 / 4 := by
          intro w₁ w₂ hub
          have hnn : 0 ≤ polarRadius (P₀ w₂ - P₀ w₁) := Real.sqrt_nonneg _
          have hsq : (polarRadius (P₀ w₂ - P₀ w₁)) ^ 2 ≤ (3 / (2 * (R : ℝ))) ^ 2 := by nlinarith
          rw [h_pr_sq] at hsq
          have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (R : ℝ))
          have h1 : (R : ℝ) ^ 2 * (3 / (2 * (R : ℝ))) ^ 2 = 9 / 4 := by field_simp; ring
          have h2 : (R : ℝ) ^ 2 * ((P₀ w₂ - P₀ w₁).1 ^ 2 + (P₀ w₂ - P₀ w₁).2 ^ 2) =
              (((R : ℝ) * ((P₀ w₂).1 - (P₀ v).1)) - ((R : ℝ) * ((P₀ w₁).1 - (P₀ v).1))) ^ 2 +
              (((R : ℝ) * ((P₀ w₂).2 - (P₀ v).2)) - ((R : ℝ) * ((P₀ w₁).2 - (P₀ v).2))) ^ 2 := by
            simp only [Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        have h_scale_det : ∀ w₁ w₂ : ℕ,
            3 / (4 * (R : ℝ) ^ 2) ≤
              ((P₀ w₁).1 - (P₀ v).1) * ((P₀ w₂).2 - (P₀ v).2) -
              ((P₀ w₁).2 - (P₀ v).2) * ((P₀ w₂).1 - (P₀ v).1) →
            3 / 4 ≤ ((R : ℝ) * ((P₀ w₁).1 - (P₀ v).1)) * ((R : ℝ) * ((P₀ w₂).2 - (P₀ v).2)) -
                    ((R : ℝ) * ((P₀ w₁).2 - (P₀ v).2)) * ((R : ℝ) * ((P₀ w₂).1 - (P₀ v).1)) := by
          intro w₁ w₂ hdet
          have hmul := mul_le_mul_of_nonneg_left hdet (sq_nonneg (R : ℝ))
          have h1 : (R : ℝ) ^ 2 * (3 / (4 * (R : ℝ) ^ 2)) = 3 / 4 := by field_simp
          have h2 : (R : ℝ) ^ 2 * (((P₀ w₁).1 - (P₀ v).1) * ((P₀ w₂).2 - (P₀ v).2) -
              ((P₀ w₁).2 - (P₀ v).2) * ((P₀ w₂).1 - (P₀ v).1)) =
              ((R : ℝ) * ((P₀ w₁).1 - (P₀ v).1)) * ((R : ℝ) * ((P₀ w₂).2 - (P₀ v).2)) -
              ((R : ℝ) * ((P₀ w₁).2 - (P₀ v).2)) * ((R : ℝ) * ((P₀ w₂).1 - (P₀ v).1)) := by ring
          linarith
        have hq0 : 1 ≤ q0.1 ^ 2 + q0.2 ^ 2 := h_scale_lb u0 hp0.1
        have hq1 : 1 ≤ q1.1 ^ 2 + q1.2 ^ 2 := h_scale_lb u1 hp1.1
        have hq2 : 1 ≤ q2.1 ^ 2 + q2.2 ^ 2 := h_scale_lb u2 hp2.1
        have hd01 : (q1.1 - q0.1) ^ 2 + (q1.2 - q0.2) ^ 2 ≤ 9 / 4 := h_scale_ub u0 u1 hp0.2.1
        have hd12 : (q2.1 - q1.1) ^ 2 + (q2.2 - q1.2) ^ 2 ≤ 9 / 4 := h_scale_ub u1 u2 hp1.2.1
        have hd20 : (q0.1 - q2.1) ^ 2 + (q0.2 - q2.2) ^ 2 ≤ 9 / 4 := h_scale_ub u2 u0 hp2.2.1
        let lam0 : ℝ := q1.1 * q2.2 - q1.2 * q2.1
        let lam1 : ℝ := q2.1 * q0.2 - q2.2 * q0.1
        let lam2 : ℝ := q0.1 * q1.2 - q0.2 * q1.1
        have hlam0 : 3 / 4 ≤ lam0 := h_scale_det u1 u2 hp1.2.2
        have hlam1 : 3 / 4 ≤ lam1 := h_scale_det u2 u0 hp2.2.2
        have hlam2 : 3 / 4 ≤ lam2 := h_scale_det u0 u1 hp0.2.2
        have hcram_sq : (lam0 * q0.1 + lam1 * q1.1 + lam2 * q2.1) ^ 2 +
            (lam0 * q0.2 + lam1 * q1.2 + lam2 * q2.2) ^ 2 = 0 := by
          dsimp [lam0, lam1, lam2]
          ring
        have hexp_sq : (lam0 * q0.1 + lam1 * q1.1 + lam2 * q2.1) ^ 2 +
            (lam0 * q0.2 + lam1 * q1.2 + lam2 * q2.2) ^ 2 =
            lam0 ^ 2 * (q0.1 ^ 2 + q0.2 ^ 2) +
            lam1 ^ 2 * (q1.1 ^ 2 + q1.2 ^ 2) +
            lam2 ^ 2 * (q2.1 ^ 2 + q2.2 ^ 2) +
            lam0 * lam1 * ((q0.1 ^ 2 + q0.2 ^ 2) + (q1.1 ^ 2 + q1.2 ^ 2) - ((q1.1 - q0.1) ^ 2 + (q1.2 - q0.2) ^ 2)) +
            lam1 * lam2 * ((q1.1 ^ 2 + q1.2 ^ 2) + (q2.1 ^ 2 + q2.2 ^ 2) - ((q2.1 - q1.1) ^ 2 + (q2.2 - q1.2) ^ 2)) +
            lam2 * lam0 * ((q2.1 ^ 2 + q2.2 ^ 2) + (q0.1 ^ 2 + q0.2 ^ 2) - ((q0.1 - q2.1) ^ 2 + (q0.2 - q2.2) ^ 2)) := by
          ring
        have hsos : lam0 ^ 2 + lam1 ^ 2 + lam2 ^ 2 - (1 / 4) * (lam0 * lam1 + lam1 * lam2 + lam2 * lam0) =
            (3 / 4) * (lam0 ^ 2 + lam1 ^ 2 + lam2 ^ 2) +
            (1 / 8) * ((lam0 - lam1) ^ 2 + (lam1 - lam2) ^ 2 + (lam2 - lam0) ^ 2) := by ring
        nlinarith [sq_nonneg (lam0 - lam1), sq_nonneg (lam1 - lam2), sq_nonneg (lam2 - lam0)]
      · have h20 : lk.getD 2 0 = lk.getD 0 0 := hPer 2 (by omega)
        have hd0 := (hStepProps 0 (by omega)).2.2.2.2.2.2.2.2
        have hd1 := (hStepProps 1 (by omega)).2.2.2.2.2.2.2.2
        rw [h20] at hd1
        linarith
      · have h10 : lk.getD 1 0 = lk.getD 0 0 := hPer 1 (by omega)
        exact (hStepProps 0 (by omega)).2.2.2.2.1 h10.symm

    have hLkNd : lk.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.get_eq_getElem] at hij
      have hi6 : i < 6 := by omega
      have hj6 : j < 6 := by omega
      have hgi : lk[i]'hi = lk.getD i 0 := (List.getD_eq_getElem lk 0 hi).symm
      have hgj : lk[j]'hj = lk.getD j 0 := (List.getD_eq_getElem lk 0 hj).symm
      rw [hgi, hgj] at hij
      by_contra hne
      have hval_ne : i ≠ j := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hNoDupIdx i hi6 j hj6 hlt hij
      · exact hNoDupIdx j hj6 i hi6 hgt hij.symm

    let cycPairs := (List.range 6).map (fun k => (lk.getD k 0, lk.getD ((k + 1) % 6) 0))
    have hCycFst : cycPairs.map Prod.fst = lk := by
      apply List.ext_getElem (by simp [cycPairs, hLen])
      intro k hk1 hk2
      simp only [cycPairs, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem lk 0 hk2
    have hCycNd : cycPairs.Nodup := by
      have hnd_map : (cycPairs.map Prod.fst).Nodup := by rwa [hCycFst]
      exact List.Nodup.of_map Prod.fst hnd_map
    have hCycSub : cycPairs ⊆ pairs := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
      exact (hStepProps k (List.mem_range.mp hk)).2.2.2.2.2.1
    have hPerm : List.Perm pairs cycPairs :=
      ((hCycNd.subperm hCycSub).perm_of_length_le (by simp [cycPairs, hPairsLen])).symm

    have hSignMem : plSignChanges R X v ∈ ([0, 2, 4, 6] : List ℕ) := by
      unfold plSignChanges
      change ((List.range lk.length).filter _).length ∈ ([0, 2, 4, 6] : List ℕ)
      rw [hLen, h_filter_range6]
      exact h_bool6_even _ _ _ _ _ _

    exact ⟨hLen, hLkNd, hSignMem, hPerm⟩

  
  have hMaxZero : ∀ v < hexPolarNumIntVerts R,
      (∀ u < hexPolarNumIntVerts R, u ≠ v → (X u).2 < (X v).2) →
      plSignChanges R X v = 0 := by
    intro v hv hMax
    obtain ⟨hLen, hCyc⟩ := hSix v hv
    set lk := hexPolarLink R v
    have hFalseAt : ∀ k < 6,
        @decide ((X v).2 < (X (lk.getD k 0)).2) (Classical.propDecidable _) = false := by
      intro k hk
      set u₁ := lk.getD k 0
      set u₂ := lk.getD ((k + 1) % 6) 0
      have hu1_props : u₁ < hexPolarNumVerts R ∧ u₁ ≠ v := by
        rcases hCyc k hk with h1 | h2 | h3
        · obtain ⟨_, hb_lt, _, hnd⟩ := hTriV (v, u₁, u₂) h1
          simp only [List.nodup_cons, List.mem_cons] at hnd
          exact ⟨hb_lt, fun heq => hnd.1 (Or.inl heq.symm)⟩
        · obtain ⟨_, _, hc_lt, hnd⟩ := hTriV (u₂, v, u₁) h2
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
          exact ⟨hc_lt, Ne.symm hnd.2.1⟩
        · obtain ⟨ha_lt, _, _, hnd⟩ := hTriV (u₁, u₂, v) h3
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
          exact ⟨ha_lt, fun heq => hnd.1 (Or.inr heq)⟩
      apply cdec_false
      rw [not_lt]
      by_cases hu_int : u₁ < hexPolarNumIntVerts R
      · exact le_of_lt (hMax u₁ hu_int hu1_props.2)
      · rw [hBdy u₁ (by omega) hu1_props.1]
        exact le_of_lt (hIntPos v hv)
    unfold plSignChanges
    change ((List.range lk.length).filter _).length = 0
    rw [hLen]
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have hk6 : k < 6 := List.mem_range.mp hk
    have hk1 : (k + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
    rw [hFalseAt k hk6, hFalseAt ((k + 1) % 6) hk1]
    decide

  
  let pairChg : ℕ → ℕ × ℕ → ℕ := fun v p =>
    if (@decide ((X v).2 < (X p.1).2) (Classical.propDecidable _) !=
        @decide ((X v).2 < (X p.2).2) (Classical.propDecidable _)) then 1 else 0

  let triChg : ℕ × ℕ × ℕ → ℕ → ℕ := fun T v =>
    if T.1 == v then pairChg v (T.2.1, T.2.2)
    else if T.2.1 == v then pairChg v (T.2.2, T.1)
    else if T.2.2 == v then pairChg v (T.1, T.2.1)
    else 0

  have h_filterMap_sum : ∀ (v : ℕ) (ts : List (ℕ × ℕ × ℕ)),
      ((ts.filterMap (pairFn v)).map (pairChg v)).sum = (ts.map (fun T => triChg T v)).sum := by
    intro v ts
    induction ts with
    | nil => rfl
    | cons T rest ih =>
        rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
        by_cases h1 : T.1 = v
        · have hp : pairFn v T = some (T.2.1, T.2.2) := by simp [pairFn, h1]
          have ht : triChg T v = pairChg v (T.2.1, T.2.2) := by simp [triChg, h1]
          rw [hp, ht, List.map_cons, List.sum_cons]
        · by_cases h2 : T.2.1 = v
          · have hp : pairFn v T = some (T.2.2, T.1) := by simp [pairFn, h1, h2]
            have ht : triChg T v = pairChg v (T.2.2, T.1) := by simp [triChg, h1, h2]
            rw [hp, ht, List.map_cons, List.sum_cons]
          · by_cases h3 : T.2.2 = v
            · have hp : pairFn v T = some (T.1, T.2.1) := by simp [pairFn, h1, h2, h3]
              have ht : triChg T v = pairChg v (T.1, T.2.1) := by simp [triChg, h1, h2, h3]
              rw [hp, ht, List.map_cons, List.sum_cons]
            · have hp : pairFn v T = none := by simp [pairFn, h1, h2, h3]
              have ht : triChg T v = 0 := by simp [triChg, h1, h2, h3]
              rw [hp, ht, zero_add]

  have h_sign_as_tri_sum : ∀ v < hexPolarNumIntVerts R,
      plSignChanges R X v = ((hexPolarTriangles R).map (fun T => triChg T v)).sum := by
    intro v hv
    obtain ⟨hLen, _, _, hPerm⟩ := hLinkAll v hv
    unfold plSignChanges
    change ((List.range (hexPolarLink R v).length).filter _).length = _
    rw [hLen, h_filter_len_eq_sum]
    have h_map_eq : ((List.range 6).map (fun k =>
        if (@decide ((X v).2 < (X ((hexPolarLink R v).getD k 0)).2) (Classical.propDecidable _) !=
            @decide ((X v).2 < (X ((hexPolarLink R v).getD ((k + 1) % 6) 0)).2)
              (Classical.propDecidable _)) then 1 else 0)) =
        (((List.range 6).map (fun k =>
          ((hexPolarLink R v).getD k 0, (hexPolarLink R v).getD ((k + 1) % 6) 0))).map (pairChg v)) := by
      rw [List.map_map]
      rfl
    rw [h_map_eq, ← (hPerm.map (pairChg v)).sum_eq]
    exact h_filterMap_sum v (hexPolarTriangles R)

  have h_swap_sums : ∀ {β : Type} (vs : List ℕ) (ts : List β) (f : β → ℕ → ℕ),
      (vs.map (fun v => (ts.map (fun T => f T v)).sum)).sum =
      (ts.map (fun T => (vs.map (fun v => f T v)).sum)).sum := by
    intro β vs ts f
    induction vs with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        symm
        induction ts with
        | nil => rfl
        | cons _ tl ih_t => rw [List.map_cons, List.sum_cons, ih_t]; rfl
    | cons v vs' ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

  have h_range_indicator_sum : ∀ (n u c : ℕ),
      ((List.range n).map (fun v => if v = u then c else 0)).sum = if u < n then c else 0 := by
    intro n u c
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        by_cases h1 : u < n
        · have hne : n ≠ u := by omega
          have h2 : u < n + 1 := by omega
          simp [h1, h2, hne]
        · by_cases h2 : n = u
          · subst h2; simp
          · have h3 : ¬ (u < n + 1) := by omega
            simp [h1, h2, h3]

  let N := hexPolarNumIntVerts R

  have h_tri_inner_sum : ∀ (a b c : ℕ), List.Nodup [a, b, c] →
      ((List.range N).map (fun v => triChg (a, b, c) v)).sum =
        (if a < N then pairChg a (b, c) else 0) +
        (if b < N then pairChg b (c, a) else 0) +
        (if c < N then pairChg c (a, b) else 0) := by
    intro a b c hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨hab, hac⟩, hbc⟩
    have h_pt : ∀ v : ℕ, triChg (a, b, c) v =
        ((if v = a then pairChg a (b, c) else 0) +
         (if v = b then pairChg b (c, a) else 0)) +
         (if v = c then pairChg c (a, b) else 0) := by
      intro v
      dsimp only [triChg]
      by_cases hva : v = a
      · subst hva; simp [hab, hac]
      · have hav : (a == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hva)
        rw [hav]
        by_cases hvb : v = b
        · subst hvb; simp [hva, hbc]
        · have hbv : (b == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hvb)
          rw [hbv]
          by_cases hvc : v = c
          · subst hvc; simp [hva, hvb]
          · have hcv : (c == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hvc)
            simp [hcv, hva, hvb, hvc]
    have h_fn : (fun v => triChg (a, b, c) v) =
        (fun v => ((if v = a then pairChg a (b, c) else 0) +
          (if v = b then pairChg b (c, a) else 0)) +
          (if v = c then pairChg c (a, b) else 0)) := funext h_pt
    rw [h_fn, List.sum_map_add, List.sum_map_add,
      h_range_indicator_sum, h_range_indicator_sum, h_range_indicator_sum]

  have h_three_reals : ∀ (x y z : ℝ), x ≠ y → y ≠ z → x ≠ z →
      (if (@decide (x < y) (Classical.propDecidable _) !=
           @decide (x < z) (Classical.propDecidable _)) then 1 else 0) +
      (if (@decide (y < z) (Classical.propDecidable _) !=
           @decide (y < x) (Classical.propDecidable _)) then 1 else 0) +
      (if (@decide (z < x) (Classical.propDecidable _) !=
           @decide (z < y) (Classical.propDecidable _)) then 1 else 0) = 1 := by
    intro x y z hxy hyz hxz
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hxz with h3 | h3
    · have nhyx : ¬ (y < x) := not_lt.mpr (le_of_lt h1)
      have nhzy : ¬ (z < y) := not_lt.mpr (le_of_lt h2)
      have nhzx : ¬ (z < x) := not_lt.mpr (le_of_lt h3)
      simp [cdec_true h1, cdec_true h2, cdec_true h3,
        cdec_false nhyx, cdec_false nhzy, cdec_false nhzx]
    · linarith
    · have nhyx : ¬ (y < x) := not_lt.mpr (le_of_lt h1)
      have nhyz : ¬ (y < z) := not_lt.mpr (le_of_lt h2)
      have nhzx : ¬ (z < x) := not_lt.mpr (le_of_lt h3)
      simp [cdec_true h1, cdec_true h2, cdec_true h3,
        cdec_false nhyx, cdec_false nhyz, cdec_false nhzx]
    · have nhyx : ¬ (y < x) := not_lt.mpr (le_of_lt h1)
      have nhyz : ¬ (y < z) := not_lt.mpr (le_of_lt h2)
      have nhxz : ¬ (x < z) := not_lt.mpr (le_of_lt h3)
      simp [cdec_true h1, cdec_true h2, cdec_true h3,
        cdec_false nhyx, cdec_false nhyz, cdec_false nhxz]
    · have nhxy : ¬ (x < y) := not_lt.mpr (le_of_lt h1)
      have nhzy : ¬ (z < y) := not_lt.mpr (le_of_lt h2)
      have nhzx : ¬ (z < x) := not_lt.mpr (le_of_lt h3)
      simp [cdec_true h1, cdec_true h2, cdec_true h3,
        cdec_false nhxy, cdec_false nhzy, cdec_false nhzx]
    · have nhxy : ¬ (x < y) := not_lt.mpr (le_of_lt h1)
      have nhzy : ¬ (z < y) := not_lt.mpr (le_of_lt h2)
      have nhxz : ¬ (x < z) := not_lt.mpr (le_of_lt h3)
      simp [cdec_true h1, cdec_true h2, cdec_true h3,
        cdec_false nhxy, cdec_false nhzy, cdec_false nhxz]
    · linarith
    · have nhxy : ¬ (x < y) := not_lt.mpr (le_of_lt h1)
      have nhyz : ¬ (y < z) := not_lt.mpr (le_of_lt h2)
      have nhxz : ¬ (x < z) := not_lt.mpr (le_of_lt h3)
      simp [cdec_true h1, cdec_true h2, cdec_true h3,
        cdec_false nhxy, cdec_false nhyz, cdec_false nhxz]

  have h_int_ne : ∀ {u₁ u₂ : ℕ}, u₁ < N → u₂ < N → u₁ ≠ u₂ → (X u₁).2 ≠ (X u₂).2 := by
    intro u₁ u₂ h1 h2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hIntDist u₁ u₂ hlt h2
    · exact Ne.symm (hIntDist u₂ u₁ hgt h1)

  have h_case_3int : ∀ {a b c : ℕ}, List.Nodup [a, b, c] → a < N → b < N → c < N →
      ((List.range N).map (fun v => triChg (a, b, c) v)).sum = 1 := by
    intro a b c hnd ha hb hc
    rw [h_tri_inner_sum a b c hnd, ite_eq_left_iff.mpr (fun h => False.elim (h ha)),
      ite_eq_left_iff.mpr (fun h => False.elim (h hb)),
      ite_eq_left_iff.mpr (fun h => False.elim (h hc))]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨hab, hac⟩, hbc⟩
    exact h_three_reals (X a).2 (X b).2 (X c).2
      (h_int_ne ha hb hab) (h_int_ne hb hc hbc) (h_int_ne ha hc hac)

  have h_case_dnR : ∀ {a b c : ℕ}, List.Nodup [a, b, c] →
      a < N → N ≤ b → b < hexPolarNumVerts R → c < N →
      ((List.range N).map (fun v => triChg (a, b, c) v)).sum = 1 := by
    intro a b c hnd ha hb1 hb2 hc
    have hnb : ¬ (b < N) := by omega
    rw [h_tri_inner_sum a b c hnd, if_pos ha, if_neg hnb, if_pos hc]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨_, hac⟩, _⟩
    have hb0 : (X b).2 = 0 := hBdy b hb1 hb2
    have ha_pos : 0 < (X a).2 := hIntPos a ha
    have hc_pos : 0 < (X c).2 := hIntPos c hc
    have nhab : ¬ ((X a).2 < (X b).2) := by rw [hb0]; linarith
    have nhcb : ¬ ((X c).2 < (X b).2) := by rw [hb0]; linarith
    dsimp only [pairChg]
    rw [cdec_false nhab, cdec_false nhcb]
    rcases lt_or_gt_of_ne (h_int_ne ha hc hac) with hlt | hgt
    · have nhca : ¬ ((X c).2 < (X a).2) := not_lt.mpr (le_of_lt hlt)
      simp [cdec_true hlt, cdec_false nhca]
    · have nhac : ¬ ((X a).2 < (X c).2) := not_lt.mpr (le_of_lt hgt)
      simp [cdec_true hgt, cdec_false nhac]

  have h_case_upR : ∀ {a b c : ℕ}, List.Nodup [a, b, c] →
      a < N → N ≤ b → b < hexPolarNumVerts R → N ≤ c → c < hexPolarNumVerts R →
      ((List.range N).map (fun v => triChg (a, b, c) v)).sum = 0 := by
    intro a b c hnd ha hb1 hb2 hc1 hc2
    have hnb : ¬ (b < N) := by omega
    have hnc : ¬ (c < N) := by omega
    rw [h_tri_inner_sum a b c hnd, if_pos ha, if_neg hnb, if_neg hnc]
    have hb0 : (X b).2 = 0 := hBdy b hb1 hb2
    have hc0 : (X c).2 = 0 := hBdy c hc1 hc2
    have ha_pos : 0 < (X a).2 := hIntPos a ha
    have nhab : ¬ ((X a).2 < (X b).2) := by rw [hb0]; linarith
    have nhac : ¬ ((X a).2 < (X c).2) := by rw [hc0]; linarith
    dsimp only [pairChg]
    simp [cdec_false nhab, cdec_false nhac]

  have h_rs_succ : ∀ m : ℕ, 1 ≤ m → hexPolarRingStart (m + 1) = hexPolarRingStart m + 6 * m := by
    intro m hm
    rcases m with _ | d
    · omega
    · unfold hexPolarRingStart
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring

  have h_rs_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → hexPolarRingStart a ≤ hexPolarRingStart b := by
    intro a b ha hab
    unfold hexPolarRingStart
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    simp only [ha0, hb0, ↓reduceIte]
    have hmul : (a - 1) * a ≤ (b - 1) * b := Nat.mul_le_mul (by omega) hab
    nlinarith

  have h_rs_R : hexPolarRingStart R = N := by
    dsimp [N]
    unfold hexPolarRingStart hexPolarNumIntVerts
    rw [if_neg (by omega : R ≠ 0)]
    ring

  have h_rs_R1 : hexPolarRingStart (R + 1) = hexPolarNumVerts R := by
    unfold hexPolarRingStart hexPolarNumVerts
    rw [if_neg (by omega : R + 1 ≠ 0)]
    have s : R + 1 - 1 = R := by omega
    rw [s]

  have h_sum_const1 : ∀ {α : Type} (L : List α) (g : α → ℕ),
      (∀ x ∈ L, g x = 1) → (L.map g).sum = L.length := by
    intro α L g hg
    induction L with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, hg x (by simp),
          ih (fun y hy => hg y (by simp [hy]))]
        omega

  have h_sum_const0 : ∀ {α : Type} (L : List α) (g : α → ℕ),
      (∀ x ∈ L, g x = 0) → (L.map g).sum = 0 := by
    intro α L g hg
    induction L with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, hg x (by simp), ih (fun y hy => hg y (by simp [hy]))]

  let innerSum : ℕ × ℕ × ℕ → ℕ := fun T => ((List.range N).map (fun v => triChg T v)).sum
  let fan := (List.range 6).map (fun s => (0, 1 + s, 1 + (s + 1) % 6))
  let stripAt : ℕ → List (ℕ × ℕ × ℕ) := fun j =>
    (List.range 6).flatMap (fun s =>
      let inV := fun k => hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1))
      let outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
      let upTris := (List.range j).map (fun k => (inV k, outV k, outV (k + 1)))
      let dnTris := (List.range (j - 1)).map (fun k => (inV k, outV (k + 1), inV (k + 1)))
      upTris ++ dnTris)

  have h_tri_decomp : hexPolarTriangles R =
      fan ++ ((List.range (R - 1)).map (fun d => d + 2)).flatMap stripAt := by
    unfold hexPolarTriangles
    rw [if_neg (by omega : R ≠ 0)]

  have hN_ge7 : 7 ≤ N := by
    rw [← h_rs_R]
    have h2 : hexPolarRingStart 2 = 7 := rfl
    rw [← h2]
    exact h_rs_mono 2 R (by omega) hR

  have h_fan_sum : (fan.map innerSum).sum = 6 := by
    rw [h_sum_const1 fan innerSum]
    · simp [fan]
    · intro T hT
      have hT_all : T ∈ hexPolarTriangles R := by
        rw [h_tri_decomp]; exact List.mem_append_left _ hT
      have hnd := (hTriV T hT_all).2.2.2
      rcases List.mem_map.mp hT with ⟨s, hs, rfl⟩
      have hs6 : s < 6 := List.mem_range.mp hs
      exact h_case_3int hnd (by omega) (by omega) (by omega)

  have h_stripAt_len : ∀ j : ℕ, 2 ≤ j → (stripAt j).length = 6 * (2 * j - 1) := by
    intro j hj
    dsimp only [stripAt]
    have h_sec : ∀ s : ℕ,
        (let inV := fun k => hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1))
         let outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
         ((List.range j).map (fun k => (inV k, outV k, outV (k + 1))) ++
          (List.range (j - 1)).map (fun k => (inV k, outV (k + 1), inV (k + 1))))).length =
        2 * j - 1 := by
      intro s
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    have h6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
    rw [h6]
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, h_sec]
    omega

  have h_strip_int_sum : ∀ d < R - 2, ((stripAt (d + 2)).map innerSum).sum = 6 * (2 * d + 3) := by
    intro d hd
    set j := d + 2
    have hj_le : j + 1 ≤ R := by omega
    have h_ub : hexPolarRingStart (j + 1) ≤ N := by
      rw [← h_rs_R]
      exact h_rs_mono (j + 1) R (by omega) hj_le
    rw [h_sum_const1 (stripAt j) innerSum]
    · rw [h_stripAt_len j (by omega)]
      omega
    · intro T hT
      have hT_all : T ∈ hexPolarTriangles R := by
        rw [h_tri_decomp]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        exact ⟨j, List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩, hT⟩
      have hnd := (hTriV T hT_all).2.2.2
      have h_in_lt : ∀ x : ℕ, hexPolarRingStart (j - 1) + x % (6 * (j - 1)) < N := by
        intro x
        have hlt : x % (6 * (j - 1)) < 6 * (j - 1) := Nat.mod_lt x (by omega)
        have hrs := h_rs_succ (j - 1) (by omega)
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub] at hrs
        have hle := h_rs_mono j (j + 1) (by omega) (by omega)
        omega
      have h_out_lt : ∀ x : ℕ, hexPolarRingStart j + x % (6 * j) < N := by
        intro x
        have hlt : x % (6 * j) < 6 * j := Nat.mod_lt x (by omega)
        have hrs := h_rs_succ j (by omega)
        omega
      dsimp only [stripAt] at hT
      rcases List.mem_flatMap.mp hT with ⟨s, _, hsT⟩
      rcases List.mem_append.mp hsT with hup | hdn
      · rcases List.mem_map.mp hup with ⟨k, _, rfl⟩
        exact h_case_3int hnd (h_in_lt _) (h_out_lt _) (h_out_lt _)
      · rcases List.mem_map.mp hdn with ⟨k, _, rfl⟩
        exact h_case_3int hnd (h_in_lt _) (h_out_lt _) (h_in_lt _)

  have h_strip_R_sum : ((stripAt R).map innerSum).sum = 6 * (R - 1) := by
    have h_in_lt : ∀ x : ℕ, hexPolarRingStart (R - 1) + x % (6 * (R - 1)) < N := by
      intro x
      have hlt : x % (6 * (R - 1)) < 6 * (R - 1) := Nat.mod_lt x (by omega)
      have hrs := h_rs_succ (R - 1) (by omega)
      have hsub : R - 1 + 1 = R := by omega
      rw [hsub, h_rs_R] at hrs
      omega
    have h_out_bdy : ∀ x : ℕ,
        N ≤ hexPolarRingStart R + x % (6 * R) ∧
        hexPolarRingStart R + x % (6 * R) < hexPolarNumVerts R := by
      intro x
      have hlt : x % (6 * R) < 6 * R := Nat.mod_lt x (by omega)
      have hrs := h_rs_succ R (by omega)
      rw [h_rs_R1, h_rs_R] at hrs
      rw [h_rs_R]
      omega
    have h_sec_sum : ∀ s < 6,
        (let inV := fun k => hexPolarRingStart (R - 1) + ((R - 1) * s + k) % (6 * (R - 1))
         let outV := fun k => hexPolarRingStart R + (R * s + k) % (6 * R)
         (((List.range R).map (fun k => (inV k, outV k, outV (k + 1))) ++
           (List.range (R - 1)).map (fun k => (inV k, outV (k + 1), inV (k + 1)))).map innerSum).sum) =
        R - 1 := by
      intro s hs
      dsimp only
      set inV := fun k => hexPolarRingStart (R - 1) + ((R - 1) * s + k) % (6 * (R - 1))
      set outV := fun k => hexPolarRingStart R + (R * s + k) % (6 * R)
      set upL := (List.range R).map (fun k => (inV k, outV k, outV (k + 1)))
      set dnL := (List.range (R - 1)).map (fun k => (inV k, outV (k + 1), inV (k + 1)))
      have h_mem_R : ∀ T ∈ upL ++ dnL, T ∈ hexPolarTriangles R := by
        intro T hT
        rw [h_tri_decomp]
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨R, List.mem_map.mpr ⟨R - 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
        dsimp only [stripAt]
        rw [List.mem_flatMap]
        exact ⟨s, List.mem_range.mpr hs, hT⟩
      rw [List.map_append, List.sum_append]
      have hup0 : (upL.map innerSum).sum = 0 := by
        apply h_sum_const0
        intro T hT
        have hnd := (hTriV T (h_mem_R T (List.mem_append_left _ hT))).2.2.2
        rcases List.mem_map.mp hT with ⟨k, _, rfl⟩
        exact h_case_upR hnd (h_in_lt _) (h_out_bdy _).1 (h_out_bdy _).2 (h_out_bdy _).1 (h_out_bdy _).2
      have hdn1 : (dnL.map innerSum).sum = R - 1 := by
        rw [h_sum_const1 dnL innerSum]
        · simp [dnL]
        · intro T hT
          have hnd := (hTriV T (h_mem_R T (List.mem_append_right _ hT))).2.2.2
          rcases List.mem_map.mp hT with ⟨k, _, rfl⟩
          exact h_case_dnR hnd (h_in_lt _) (h_out_bdy _).1 (h_out_bdy _).2 (h_in_lt _)
      omega
    have h_flatMap_sum_const : ∀ {α β : Type} (L : List α) (f : α → List β) (g : β → ℕ) (c : ℕ),
        (∀ x ∈ L, ((f x).map g).sum = c) → ((L.flatMap f).map g).sum = L.length * c := by
      intro α β L f g c hc
      induction L with
      | nil => simp
      | cons x xs ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, hc x (by simp),
            ih (fun y hy => hc y (by simp [hy])), List.length_cons]
          ring
    dsimp only [stripAt]
    rw [h_flatMap_sum_const (List.range 6) _ innerSum (R - 1)
      (fun s hs => h_sec_sum s (List.mem_range.mp hs)), List.length_range]

  have h_arith_strips : ∀ m : ℕ,
      6 + ((List.range m).map (fun d => 6 * (2 * d + 3))).sum + 6 * (m + 1) =
        6 * (m + 2) * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        nlinarith

  have h_total_sign_sum :
      ((List.range N).map (fun v => plSignChanges R X v)).sum = 6 * R * (R - 1) := by
    have h_lhs_eq : ((List.range N).map (fun v => plSignChanges R X v)) =
        ((List.range N).map (fun v => ((hexPolarTriangles R).map (fun T => triChg T v)).sum)) := by
      apply List.map_congr_left
      intro v hv
      exact h_sign_as_tri_sum v (List.mem_range.mp hv)
    rw [h_lhs_eq, h_swap_sums]
    change ((hexPolarTriangles R).map innerSum).sum = 6 * R * (R - 1)
    rw [h_tri_decomp, List.map_append, List.sum_append, h_fan_sum]
    have h_range_split : List.range (R - 1) = List.range (R - 2) ++ [R - 2] := by
      have h_eq : R - 1 = (R - 2) + 1 := by omega
      rw [h_eq, List.range_succ]
    rw [h_range_split, List.map_append, List.flatMap_append, List.map_append, List.sum_append]
    have h_last : ((([R - 2].map (fun d => d + 2)).flatMap stripAt).map innerSum).sum = 6 * (R - 1) := by
      have hr2 : R - 2 + 2 = R := by omega
      simp [hr2, h_strip_R_sum]
    have h_mid : ∀ m ≤ R - 2,
        ((((List.range m).map (fun d => d + 2)).flatMap stripAt).map innerSum).sum =
          ((List.range m).map (fun d => 6 * (2 * d + 3))).sum := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.flatMap_append, List.map_append,
            List.sum_append, List.map_append, List.sum_append, ih (by omega)]
          simp [h_strip_int_sum m (by omega)]
    rw [h_mid (R - 2) le_rfl, h_last]
    have ha := h_arith_strips (R - 2)
    have hr1 : R - 2 + 1 = R - 1 := by omega
    have hr2 : R - 2 + 2 = R := by omega
    rw [hr1, hr2] at ha
    linarith

  have hEulerSum :
      (((List.range N).map (fun v => (1 : ℤ) - ((plSignChanges R X v : ℤ) / 2))).sum = 1) := by
    have h_double : ∀ (L : List ℕ),
        (∀ v ∈ L, plSignChanges R X v ∈ ([0, 2, 4, 6] : List ℕ)) →
        2 * (L.map (fun v => (1 : ℤ) - ((plSignChanges R X v : ℤ) / 2))).sum =
          2 * (L.length : ℤ) - (((L.map (fun v => plSignChanges R X v)).sum : ℕ) : ℤ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons v vs ih =>
          have hv_mem : plSignChanges R X v ∈ ([0, 2, 4, 6] : List ℕ) := hL v (by simp)
          have hv_eq : 2 * ((1 : ℤ) - ((plSignChanges R X v : ℤ) / 2)) =
              2 - ((plSignChanges R X v : ℕ) : ℤ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem
            rcases hv_mem with h0 | h2 | h4 | h6
            · rw [h0]; norm_num
            · rw [h2]; norm_num
            · rw [h4]; norm_num
            · rw [h6]; norm_num
          have h_ih := ih (fun u hu => hL u (by simp [hu]))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
    have hd := h_double (List.range N) (fun v hv => (hLinkAll v (List.mem_range.mp hv)).2.2.1)
    rw [List.length_range, h_total_sign_sum] at hd
    have hN_cast : (N : ℤ) = 1 + 3 * (R : ℤ) * ((R - 1 : ℕ) : ℤ) := by
      change ((1 + 3 * R * (R - 1) : ℕ) : ℤ) = _
      push_cast
      ring
    have h6_cast : ((6 * R * (R - 1) : ℕ) : ℤ) = 6 * (R : ℤ) * ((R - 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hN_cast, h6_cast] at hd
    have h_alg : 2 * (1 + 3 * (R : ℤ) * ((R - 1 : ℕ) : ℤ)) - 6 * (R : ℤ) * ((R - 1 : ℕ) : ℤ) = 2 := by ring
    rw [h_alg] at hd
    omega

  refine ⟨fun v hv => ⟨(hLinkAll v hv).1, (hLinkAll v hv).2.1, (hLinkAll v hv).2.2.1⟩,
    hEulerSum, hMaxZero, ?_⟩

  
  intro t ht hReg hHi
  obtain ⟨hSurfValid, hCollarSlice⟩ :=
    regular_slice_surf_labeling_and_collar R X t hR ht hBdy hReg hHi hTriV
      hDirNd hDirRev hDesc hBdyStep hColSpec
      (fun hAllHi => hColPerm X t hAllHi (fun w hw1 hw2 => by rw [hBdy w hw1 hw2]; exact ht))

  refine ⟨hSurfValid, hCollarSlice, ?_⟩
  intro v_max hv_max _hMax hBelow hAbove
  obtain ⟨hLkLen, hLkNd, _, hLkPerm⟩ := hLinkAll v_max hv_max
  let V := hexPolarNumVerts R
  let lk := hexPolarLink R v_max
  have hLkLen' : lk.length = 6 := hLkLen

  have hN_lt_V : N < V := by
    dsimp [N, V, hexPolarNumIntVerts, hexPolarNumVerts]
    have hmul : 3 * R * (R - 1) < 3 * R * (R + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

  have hLt_of_ne : ∀ u < V, u ≠ v_max → (X u).2 < t := by
    intro u hu hne
    by_cases hu_int : u < N
    · exact hBelow u hu_int hne
    · rw [hBdy u (by omega) hu]
      exact ht

  let actFn : ℕ × ℕ × ℕ → Option ((ℕ × ℕ) × (ℕ × ℕ)) := fun T =>
    let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
    let eIn := eds.find? (fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _))
    let eOut := eds.find? (fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _))
    match eIn, eOut with
    | some (x, y), some (z, w) => some ((x, y), (w, z))
    | _, _ => none

  have h_actFn_eq : ∀ T ∈ hexPolarTriangles R,
      actFn T = (pairFn v_max T).map (fun p => ((v_max, p.1), (v_max, p.2))) := by
    intro ⟨a, b, c⟩ hT
    obtain ⟨haV, hbV, hcV, hnd⟩ := hTriV (a, b, c) hT
    dsimp only at haV hbV hcV hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨hab, hac⟩, hbc⟩
    let pIn : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
    let pOut : ℕ × ℕ → Bool := fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
    change (match [(a, b), (b, c), (c, a)].find? pIn, [(a, b), (b, c), (c, a)].find? pOut with
      | some (x, y), some (z, w) => some ((x, y), (w, z))
      | _, _ => none) = (pairFn v_max (a, b, c)).map (fun p => ((v_max, p.1), (v_max, p.2)))
    by_cases ha : a = v_max
    · subst ha
      have hba : b ≠ a := Ne.symm hab
      have hca : c ≠ a := Ne.symm hac
      have hb_lt : (X b).2 < t := hLt_of_ne b hbV hba
      have hc_lt : (X c).2 < t := hLt_of_ne c hcV hca
      have hi1 : pIn (a, b) = true := cdec_true ⟨hAbove, hb_lt⟩
      have ho1 : pOut (a, b) = false := cdec_false (fun h => not_lt_of_gt hAbove h.1)
      have ho2 : pOut (b, c) = false := cdec_false (fun h => not_lt_of_gt hc_lt h.2)
      have ho3 : pOut (c, a) = true := cdec_true ⟨hc_lt, hAbove⟩
      dsimp only [List.find?, pairFn]
      rw [hi1, ho1, ho2, ho3, beq_self_eq_true]
      rfl
    · have hav : (a == v_max) = false := beq_eq_false_iff_ne.mpr ha
      have ha_lt : (X a).2 < t := hLt_of_ne a haV ha
      by_cases hb : b = v_max
      · subst hb
        have hcb : c ≠ b := Ne.symm hbc
        have hc_lt : (X c).2 < t := hLt_of_ne c hcV hcb
        have hi1 : pIn (a, b) = false := cdec_false (fun h => not_lt_of_gt ha_lt h.1)
        have hi2 : pIn (b, c) = true := cdec_true ⟨hAbove, hc_lt⟩
        have ho1 : pOut (a, b) = true := cdec_true ⟨ha_lt, hAbove⟩
        dsimp only [List.find?, pairFn]
        rw [hav, hi1, hi2, ho1, beq_self_eq_true]
        rfl
      · have hbv : (b == v_max) = false := beq_eq_false_iff_ne.mpr hb
        have hb_lt : (X b).2 < t := hLt_of_ne b hbV hb
        by_cases hc : c = v_max
        · subst hc
          have hi1 : pIn (a, b) = false := cdec_false (fun h => not_lt_of_gt ha_lt h.1)
          have hi2 : pIn (b, c) = false := cdec_false (fun h => not_lt_of_gt hb_lt h.1)
          have hi3 : pIn (c, a) = true := cdec_true ⟨hAbove, ha_lt⟩
          have ho1 : pOut (a, b) = false := cdec_false (fun h => not_lt_of_gt hb_lt h.2)
          have ho2 : pOut (b, c) = true := cdec_true ⟨hb_lt, hAbove⟩
          dsimp only [List.find?, pairFn]
          rw [hav, hbv, hi1, hi2, hi3, ho1, ho2, beq_self_eq_true]
          rfl
        · have hcv : (c == v_max) = false := beq_eq_false_iff_ne.mpr hc
          have hc_lt : (X c).2 < t := hLt_of_ne c hcV hc
          have hi1 : pIn (a, b) = false := cdec_false (fun h => not_lt_of_gt ha_lt h.1)
          have hi2 : pIn (b, c) = false := cdec_false (fun h => not_lt_of_gt hb_lt h.1)
          have hi3 : pIn (c, a) = false := cdec_false (fun h => not_lt_of_gt hc_lt h.1)
          dsimp only [List.find?, pairFn]
          rw [hav, hbv, hcv, hi1, hi2, hi3]
          rfl

  have h_filterMap_congr : ∀ {α β : Type} (L : List α) (f g : α → Option β),
      (∀ x ∈ L, f x = g x) → L.filterMap f = L.filterMap g := by
    intro α β L f g hfg
    induction L with
    | nil => rfl
    | cons x xs ih =>
        rw [List.filterMap_cons, List.filterMap_cons, hfg x (by simp),
          ih (fun y hy => hfg y (by simp [hy]))]

  have hActEq : activeTransitionPairs R X t =
      (linkPairs v_max).map (fun p => ((v_max, p.1), (v_max, p.2))) := by
    change (hexPolarTriangles R).filterMap actFn =
      ((hexPolarTriangles R).filterMap (pairFn v_max)).map (fun p => ((v_max, p.1), (v_max, p.2)))
    rw [List.map_filterMap]
    exact h_filterMap_congr (hexPolarTriangles R) actFn _ h_actFn_eq

  let cycPairs := (List.range 6).map (fun k => (lk.getD k 0, lk.getD ((k + 1) % 6) 0))
  have hCycFst : cycPairs.map Prod.fst = lk := by
    apply List.ext_getElem (by simp [cycPairs, hLkLen'])
    intro k _ hk2
    simp only [cycPairs, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem lk 0 hk2

  have hActFstPerm : List.Perm ((activeTransitionPairs R X t).map Prod.fst)
      (lk.map (fun u => (v_max, u))) := by
    rw [hActEq, List.map_map]
    have h1 := hLkPerm.map (fun p : ℕ × ℕ => (v_max, p.1))
    have h_rhs : cycPairs.map (fun p => (v_max, p.1)) = lk.map (fun u => (v_max, u)) := by
      rw [← hCycFst, List.map_map]
      rfl
    rwa [h_rhs] at h1

  have hLkEdgesNd : (lk.map (fun u => (v_max, u))).Nodup :=
    hLkNd.map (fun u₁ u₂ h => (Prod.mk.inj h).2)

  have hActFstNd : ((activeTransitionPairs R X t).map Prod.fst).Nodup :=
    hActFstPerm.nodup_iff.mpr hLkEdgesNd

  have h_dedup_id : ∀ L : List (ℕ × ℕ), L.Nodup → dedupNatPairs L = L := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hx, hxs⟩
        dsimp only [dedupNatPairs]
        rw [ih hxs]
        have hnot : xs.contains x = false :=
          Bool.eq_false_iff.mpr (fun hc => hx (List.contains_iff_mem.mp hc))
        rw [hnot]
        rfl

  let eds := activeMeshEdges R X t
  have hEdsPerm : List.Perm eds (lk.map (fun u => (v_max, u))) := by
    dsimp only [eds, activeMeshEdges]
    rw [h_dedup_id _ hActFstNd]
    exact (List.mergeSort_perm _ lexNatPairLe).trans hActFstPerm

  have hEdsLen : eds.length = 6 := by
    rw [hEdsPerm.length_eq, List.length_map, hLkLen]

  have hLkGetInj : ∀ i < 6, ∀ j < 6, lk.getD i 0 = lk.getD j 0 → i = j := by
    intro i hi j hj hij
    have hi' : i < lk.length := by omega
    have hj' : j < lk.length := by omega
    rw [List.getD_eq_getElem lk 0 hi', List.getD_eq_getElem lk 0 hj'] at hij
    rw [List.nodup_iff_injective_get] at hLkNd
    have hfin := hLkNd (show lk.get ⟨i, hi'⟩ = lk.get ⟨j, hj'⟩ from hij)
    exact congrArg Fin.val hfin

  have hNextAt : ∀ k < 6,
      nextActiveEdge R X t (v_max, lk.getD k 0) = (v_max, lk.getD ((k + 1) % 6) 0) := by
    intro k hk
    let q_k : (ℕ × ℕ) × (ℕ × ℕ) := ((v_max, lk.getD k 0), (v_max, lk.getD ((k + 1) % 6) 0))
    have hpk : (lk.getD k 0, lk.getD ((k + 1) % 6) 0) ∈ linkPairs v_max :=
      hLkPerm.mem_iff.mpr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hqk_mem : q_k ∈ activeTransitionPairs R X t := by
      rw [hActEq]
      exact List.mem_map.mpr ⟨_, hpk, rfl⟩
    have hisSome : ((activeTransitionPairs R X t).find?
        (fun p => p.1 == (v_max, lk.getD k 0))).isSome = true :=
      List.find?_isSome.mpr ⟨q_k, hqk_mem, beq_self_eq_true _⟩
    obtain ⟨q, hfind⟩ := Option.isSome_iff_exists.mp hisSome
    have hq_mem : q ∈ activeTransitionPairs R X t := List.mem_of_find?_eq_some hfind
    have hq_fst : q.1 = q_k.1 := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hfind).1
    have hq_eq : q = q_k := List.inj_on_of_nodup_map hActFstNd hq_mem hqk_mem hq_fst
    subst hq_eq
    unfold nextActiveEdge
    rw [hfind]
    rfl

  cases heds : eds with
  | nil =>
      rw [heds] at hEdsLen
      cases hEdsLen
  | cons e₀ eds_rest =>
      have he₀_mem : e₀ ∈ lk.map (fun u => (v_max, u)) :=
        hEdsPerm.mem_iff.mp (by simp [heds])
      obtain ⟨u₀, hu₀_mem, he₀_eq⟩ := List.mem_map.mp he₀_mem
      obtain ⟨i₀, hi₀_len, rfl⟩ := List.getElem_of_mem hu₀_mem
      have hi₀_lt6 : i₀ < 6 := by omega
      have hu₀_getD : lk[i₀] = lk.getD i₀ 0 := (List.getD_eq_getElem lk 0 hi₀_len).symm
      rw [hu₀_getD] at he₀_eq
      let uSeq : ℕ → ℕ := fun m => lk.getD ((i₀ + m) % 6) 0
      have he₀_u0 : e₀ = (v_max, uSeq 0) := by
        dsimp only [uSeq]
        rw [Nat.add_zero, Nat.mod_eq_of_lt hi₀_lt6]
        exact he₀_eq.symm
      have h_nxt_uSeq : ∀ m : ℕ,
          nextActiveEdge R X t (v_max, uSeq m) = (v_max, uSeq (m + 1)) := by
        intro m
        dsimp only [uSeq]
        have hmod : ((i₀ + m) % 6 + 1) % 6 = (i₀ + (m + 1)) % 6 := by omega
        rw [hNextAt ((i₀ + m) % 6) (Nat.mod_lt _ (by decide)), hmod]
      have h_uSeq_ne0 : ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
          ((v_max, uSeq m) == (v_max, uSeq 0)) = false := by
        intro m hm1 hm5
        apply beq_eq_false_iff_ne.mpr
        intro heq
        have hu_eq : uSeq m = uSeq 0 := (Prod.mk.inj heq).2
        have hidx := hLkGetInj ((i₀ + m) % 6) (by omega) ((i₀ + 0) % 6) (by omega) hu_eq
        omega
      have h_uSeq_eq6 : ((v_max, uSeq 6) == (v_max, uSeq 0)) = true := by
        apply beq_iff_eq.mpr
        congr 1
        dsimp only [uSeq]
        have hmod : (i₀ + 6) % 6 = (i₀ + 0) % 6 := by omega
        rw [hmod]

      let cyc_max : List (ℕ × ℕ) :=
        [(v_max, uSeq 0), (v_max, uSeq 1), (v_max, uSeq 2),
         (v_max, uSeq 3), (v_max, uSeq 4), (v_max, uSeq 5)]

      have h_trace : traceEdgeCycle (nextActiveEdge R X t) e₀ 6 e₀ = cyc_max := by
        rw [he₀_u0]
        simp only [traceEdgeCycle, h_nxt_uSeq 0, h_nxt_uSeq 1, h_nxt_uSeq 2,
          h_nxt_uSeq 3, h_nxt_uSeq 4, h_nxt_uSeq 5,
          h_uSeq_ne0 1 (by omega) (by omega), h_uSeq_ne0 2 (by omega) (by omega),
          h_uSeq_ne0 3 (by omega) (by omega), h_uSeq_ne0 4 (by omega) (by omega),
          h_uSeq_ne0 5 (by omega) (by omega), h_uSeq_eq6,
          Bool.false_eq_true, ↓reduceIte]
        rfl

      have h_filter_nil : (e₀ :: eds_rest).filter (fun x => !cyc_max.contains x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have hx_lk : x ∈ lk.map (fun u => (v_max, u)) := by
          apply hEdsPerm.mem_iff.mp
          simpa [heds] using hx
        obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hx_lk
        obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem hu_mem
        have hj6 : j < 6 := by omega
        have hget : lk[j] = lk.getD j 0 := (List.getD_eq_getElem lk 0 hj_len).symm
        rw [hget]
        let m := (j + 6 - i₀) % 6
        have hm6 : m < 6 := Nat.mod_lt _ (by decide)
        have hmod : (i₀ + m) % 6 = j := by omega
        have hu_eq : lk.getD j 0 = uSeq m := by
          dsimp only [uSeq]
          rw [hmod]
        rw [hu_eq]
        have hmem_cyc : (v_max, uSeq m) ∈ cyc_max := by
          dsimp only [cyc_max]
          interval_cases m <;> simp
        have hcont : cyc_max.contains (v_max, uSeq m) = true :=
          List.contains_iff_mem.mpr hmem_cyc
        rw [hcont]
        decide

      have hCyclesEq : rawSliceEdgeCycles R X t = [cyc_max] := by
        unfold rawSliceEdgeCycles
        change collectEdgeCyclesAux (nextActiveEdge R X t) eds.length eds.length eds = [cyc_max]
        rw [hEdsLen, heds]
        dsimp only [collectEdgeCyclesAux]
        rw [h_trace, h_filter_nil]
        rfl

      let P_end : List R3 := cyc_max.map (plLevelPt X t)
      have hPolysEq : rawSlicePolys R X t = [P_end] := by
        unfold rawSlicePolys
        rw [hCyclesEq]
        rfl
      have hPendLen : P_end.length = 6 := by simp [P_end, cyc_max]

      have hSubSymm : ∀ {x y : ℕ}, SublevelStep R X t x y → SublevelStep R X t y x := by
        intro x y ⟨hxV, hyV, hxt, hyt, T, hT, hxT, hyT⟩
        exact ⟨hyV, hxV, hyt, hxt, T, hT, hyT, hxT⟩

      have hRTGSymm : ∀ {x y : ℕ},
          Relation.ReflTransGen (SublevelStep R X t) x y →
          Relation.ReflTransGen (SublevelStep R X t) y x := by
        intro x y h
        induction h with
        | refl => exact .refl
        | tail _ hbc ih => exact (Relation.ReflTransGen.single (hSubSymm hbc)).trans ih

      have hPairTri : ∀ p ∈ linkPairs v_max,
          p.1 < V ∧ p.2 < V ∧ p.1 ≠ v_max ∧ p.2 ≠ v_max ∧
          ((v_max, p.1, p.2) ∈ hexPolarTriangles R ∨
           (p.2, v_max, p.1) ∈ hexPolarTriangles R ∨
           (p.1, p.2, v_max) ∈ hexPolarTriangles R) := by
        intro ⟨u₁, u₂⟩ hp
        obtain ⟨⟨a, b, c⟩, hT, hf⟩ := List.mem_filterMap.mp hp
        obtain ⟨haV, hbV, hcV, hnd⟩ := hTriV (a, b, c) hT
        dsimp only at haV hbV hcV hnd
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        rcases hnd with ⟨⟨hab, hac⟩, hbc⟩
        dsimp only [pairFn] at hf
        by_cases ha : a = v_max
        · subst ha
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
          rcases hf with ⟨rfl, rfl⟩
          exact ⟨hbV, hcV, Ne.symm hab, Ne.symm hac, Or.inl hT⟩
        · have hav : (a == v_max) = false := beq_eq_false_iff_ne.mpr ha
          rw [hav] at hf
          by_cases hb : b = v_max
          · subst hb
            simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
              Prod.mk.injEq] at hf
            rcases hf with ⟨rfl, rfl⟩
            exact ⟨hcV, haV, Ne.symm hbc, ha, Or.inr (Or.inl hT)⟩
          · have hbv : (b == v_max) = false := beq_eq_false_iff_ne.mpr hb
            rw [hbv] at hf
            by_cases hc : c = v_max
            · subst hc
              simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
                Prod.mk.injEq] at hf
              rcases hf with ⟨rfl, rfl⟩
              exact ⟨haV, hbV, hac, hbc, Or.inr (Or.inr hT)⟩
            · have hcv : (c == v_max) = false := beq_eq_false_iff_ne.mpr hc
              simp [hcv] at hf

      have hLkStep : ∀ k < 5,
          SublevelStep R X t (lk.getD k 0) (lk.getD (k + 1) 0) := by
        intro k hk
        have hk6 : k < 6 := by omega
        have hmod : (k + 1) % 6 = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hp_mem : (lk.getD k 0, lk.getD (k + 1) 0) ∈ linkPairs v_max := by
          rw [← hmod]
          exact hLkPerm.mem_iff.mpr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk6, rfl⟩)
        obtain ⟨hu1V, hu2V, hu1ne, hu2ne, htri⟩ := hPairTri _ hp_mem
        refine ⟨hu1V, hu2V, hLt_of_ne _ hu1V hu1ne, hLt_of_ne _ hu2V hu2ne, ?_⟩
        rcases htri with h1 | h2 | h3
        · exact ⟨_, h1, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨_, h2, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨_, h3, Or.inl rfl, Or.inr (Or.inl rfl)⟩

      have hLkConn0 : ∀ k < 6,
          Relation.ReflTransGen (SublevelStep R X t) (lk.getD 0 0) (lk.getD k 0) := by
        intro k hk
        induction k with
        | zero => exact .refl
        | succ k ih =>
            exact .tail (ih (by omega)) (hLkStep k (by omega))

      have hStarInLk : ∀ z < V, z ≠ v_max →
          (∃ T ∈ hexPolarTriangles R, v_max ∈ [T.1, T.2.1, T.2.2] ∧ z ∈ [T.1, T.2.1, T.2.2]) →
          ∃ k < 6, z = lk.getD k 0 := by
        intro z _ hzne ⟨⟨a, b, c⟩, hT, hvT, hzT⟩
        obtain ⟨_, _, _, hnd⟩ := hTriV (a, b, c) hT
        dsimp only at hnd hvT hzT
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd
        rcases hnd with ⟨⟨hab, hac⟩, hbc⟩
        have hp_ex : ∃ p ∈ linkPairs v_max, z = p.1 ∨ z = p.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvT hzT
          rcases hvT with hva | hvb | hvc
          · rw [← hva] at hT hzT
            have hmem : (b, c) ∈ linkPairs v_max :=
              List.mem_filterMap.mpr ⟨(v_max, b, c), hT, by simp [pairFn]⟩
            rcases hzT with h1 | h2 | h3
            · exact False.elim (hzne h1)
            · exact ⟨(b, c), hmem, Or.inl h2⟩
            · exact ⟨(b, c), hmem, Or.inr h3⟩
          · rw [← hvb] at hT hzT hab
            have hmem : (c, a) ∈ linkPairs v_max :=
              List.mem_filterMap.mpr ⟨(a, v_max, c), hT, by simp [pairFn, hab]⟩
            rcases hzT with h1 | h2 | h3
            · exact ⟨(c, a), hmem, Or.inr h1⟩
            · exact False.elim (hzne h2)
            · exact ⟨(c, a), hmem, Or.inl h3⟩
          · rw [← hvc] at hT hzT hac hbc
            have hmem : (a, b) ∈ linkPairs v_max :=
              List.mem_filterMap.mpr ⟨(a, b, v_max), hT, by simp [pairFn, hac, hbc]⟩
            rcases hzT with h1 | h2 | h3
            · exact ⟨(a, b), hmem, Or.inl h1⟩
            · exact ⟨(a, b), hmem, Or.inr h2⟩
            · exact False.elim (hzne h3)
        obtain ⟨p, hp_mem, hzp⟩ := hp_ex
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (hLkPerm.mem_iff.mp hp_mem)
        have hk6 : k < 6 := List.mem_range.mp hk
        rcases hzp with rfl | rfl
        · exact ⟨k, hk6, rfl⟩
        · exact ⟨(k + 1) % 6, Nat.mod_lt _ (by decide), rfl⟩

      let rep : ℕ → ℕ := fun w => if w = v_max then lk.getD 0 0 else w

      have hRepEdge : ∀ w₁ < V, ∀ w₂ < V,
          (∃ T ∈ hexPolarTriangles R, w₁ ∈ [T.1, T.2.1, T.2.2] ∧ w₂ ∈ [T.1, T.2.1, T.2.2]) →
          Relation.ReflTransGen (SublevelStep R X t) (rep w₁) (rep w₂) := by
        intro w₁ hw₁ w₂ hw₂ ⟨T, hT, hw₁T, hw₂T⟩
        dsimp only [rep]
        by_cases h1 : w₁ = v_max
        · subst h1
          rw [if_pos rfl]
          by_cases h2 : w₂ = w₁
          · rw [if_pos h2]
          · rw [if_neg h2]
            obtain ⟨k, hk6, rfl⟩ := hStarInLk w₂ hw₂ h2 ⟨T, hT, hw₁T, hw₂T⟩
            exact hLkConn0 k hk6
        · rw [if_neg h1]
          by_cases h2 : w₂ = v_max
          · subst h2
            rw [if_pos rfl]
            obtain ⟨k, hk6, rfl⟩ := hStarInLk w₁ hw₁ h1 ⟨T, hT, hw₂T, hw₁T⟩
            exact hRTGSymm (hLkConn0 k hk6)
          · rw [if_neg h2]
            refine .single ⟨hw₁, hw₂, hLt_of_ne w₁ hw₁ h1, hLt_of_ne w₂ hw₂ h2, T, hT, ?_, ?_⟩
            · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hw₁T
            · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hw₂T

      have hRepTo0 : ∀ u < V,
          Relation.ReflTransGen (SublevelStep R X t) (rep u) (rep 0) := by
        intro u
        induction u using Nat.strong_induction_on with
        | h u ih =>
            intro huV
            rcases Nat.eq_zero_or_pos u with rfl | hpos
            · exact .refl
            · obtain ⟨u', hu'_lt, T, hT, huT, hu'T⟩ := hDesc u hpos huV
              exact (hRepEdge u huV u' (by omega) ⟨T, hT, huT, hu'T⟩).trans
                (ih u' hu'_lt (by omega))

      have hConnN : ∀ u < V, u ≠ v_max →
          Relation.ReflTransGen (SublevelStep R X t) u N := by
        intro u huV hune
        have h1 := hRepTo0 u huV
        have h2 := hRTGSymm (hRepTo0 N hN_lt_V)
        have hru : rep u = u := if_neg hune
        have hrN : rep N = N := if_neg (by omega : N ≠ v_max)
        rw [hru] at h1
        rw [hrN] at h2
        exact h1.trans h2

      have hRepsNil : sublevelNonRootReps R X t = [] := by
        unfold sublevelNonRootReps
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        unfold sublevelLowVerts at hu
        rw [List.mem_filter] at hu
        have huV : u < V := List.mem_range.mp hu.1
        have hut : (X u).2 < t := of_decide_eq_true hu.2
        have hune : u ≠ v_max := fun heq => by subst heq; linarith
        have hconn : Relation.ReflTransGen (SublevelStep R X t) u N := hConnN u huV hune
        have hf : @decide
            (¬ Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) ∧
              ∀ u' ∈ sublevelLowVerts R X t, Relation.ReflTransGen (SublevelStep R X t) u u' → u ≤ u')
            (Classical.propDecidable _) = false :=
          cdec_false (fun hbad => hbad.1 hconn)
        rw [hf]
        decide

      have hNumSecZero : rawSliceNumSecond R X t = 0 := by
        unfold rawSliceNumSecond
        rw [hRepsNil]
        rfl

      have hu0_props : uSeq 0 < V ∧ uSeq 0 ≠ v_max := by
        have hp_mem : (uSeq 0, uSeq 1) ∈ linkPairs v_max := by
          dsimp only [uSeq]
          have hmod : (i₀ + 1) % 6 = ((i₀ + 0) % 6 + 1) % 6 := by omega
          rw [hmod]
          exact hLkPerm.mem_iff.mpr
            (List.mem_map.mpr ⟨(i₀ + 0) % 6, List.mem_range.mpr (by omega), rfl⟩)
        obtain ⟨h1, _, h3, _, _⟩ := hPairTri _ hp_mem
        exact ⟨h1, h3⟩

      have hSurfCompsEq : rawSliceSurfComps R X t = [0] := by
        unfold rawSliceSurfComps
        rw [hCyclesEq]
        change [sublevelCompIdx R X t (uSeq 0)] = [0]
        unfold sublevelCompIdx
        have hconn : Relation.ReflTransGen (SublevelStep R X t) (uSeq 0) N :=
          hConnN (uSeq 0) hu0_props.1 hu0_props.2
        rw [cdec_true hconn]
        rfl

      have huSeq_props : ∀ m : ℕ,
          uSeq m < V ∧ uSeq m ≠ v_max ∧
          ((v_max, uSeq m, uSeq ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
           (uSeq ((m + 1) % 6), v_max, uSeq m) ∈ hexPolarTriangles R ∨
           (uSeq m, uSeq ((m + 1) % 6), v_max) ∈ hexPolarTriangles R) := by
        intro m
        have hp_mem : (uSeq m, uSeq ((m + 1) % 6)) ∈ linkPairs v_max := by
          dsimp only [uSeq]
          have hmod : (i₀ + (m + 1) % 6) % 6 = ((i₀ + m) % 6 + 1) % 6 := by omega
          rw [hmod]
          exact hLkPerm.mem_iff.mpr
            (List.mem_map.mpr ⟨(i₀ + m) % 6, List.mem_range.mpr (by omega), rfl⟩)
        obtain ⟨h1, _, h3, _, htri⟩ := hPairTri _ hp_mem
        exact ⟨h1, h3, htri⟩

      let α_m : ℕ → ℝ := fun m =>
        (t - (X (uSeq m)).2) / ((X v_max).2 - (X (uSeq m)).2)

      have hα_bounds : ∀ m : ℕ, 0 < α_m m ∧ α_m m < 1 := by
        intro m
        obtain ⟨hmV, hm_ne, _⟩ := huSeq_props m
        have hm_lt : (X (uSeq m)).2 < t := hLt_of_ne (uSeq m) hmV hm_ne
        have hden : 0 < (X v_max).2 - (X (uSeq m)).2 := by linarith
        dsimp only [α_m]
        exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

      let k_of : ℝ → ℕ := fun s => (Int.floor s).toNat % 6
      let k1_of : ℝ → ℕ := fun s => (k_of s + 1) % 6
      let lam_of : ℝ → ℝ := fun s => s - (Int.floor s : ℝ)
      let wmax_of : ℝ → ℝ := fun s =>
        (1 - lam_of s) * α_m (k_of s) + lam_of s * α_m (k1_of s)
      let w1_of : ℝ → ℝ := fun s => (1 - lam_of s) * (1 - α_m (k_of s))
      let w2_of : ℝ → ℝ := fun s => lam_of s * (1 - α_m (k1_of s))

      let Tw_of : ℝ → (ℕ × ℕ × ℕ) × (ℝ × ℝ × ℝ) := fun s =>
        let u₁ := uSeq (k_of s)
        let u₂ := uSeq (k1_of s)
        let wm := wmax_of s
        let w₁ := w1_of s
        let w₂ := w2_of s
        if @decide ((v_max, u₁, u₂) ∈ hexPolarTriangles R) (Classical.propDecidable _) then
          ((v_max, u₁, u₂), (wm, w₁, w₂))
        else if @decide ((u₂, v_max, u₁) ∈ hexPolarTriangles R) (Classical.propDecidable _) then
          ((u₂, v_max, u₁), (w₂, wm, w₁))
        else
          ((u₁, u₂, v_max), (w₁, w₂, wm))

      let T_of : ℝ → ℕ × ℕ × ℕ := fun s => (Tw_of s).1
      let w_of : ℝ → ℝ × ℝ × ℝ := fun s => (Tw_of s).2

      have hPend_elem : ∀ k : ℕ, (hk : k < 6) →
          P_end[k]'(by rw [hPendLen]; exact hk) = plLevelPt X t (v_max, uSeq k) := by
        intro k hk
        dsimp only [P_end, cyc_max]
        interval_cases k <;> rfl

      have hS_decomp : ∀ s ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
          k_of s < 6 ∧
          (Int.floor s).toNat = k_of s ∧
          ((k_of s : ℝ) + lam_of s) = s ∧
          0 ≤ lam_of s ∧ lam_of s < 1 := by
        intro s hs
        rw [hPendLen] at hs
        rcases hs with ⟨hs0, hs6⟩
        have hs6' : s < 6 := by simpa using hs6
        have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
        have hfl_le : (Int.floor s : ℝ) ≤ s := Int.floor_le s
        have hs_lt_fl1 : s < (Int.floor s : ℝ) + 1 := Int.lt_floor_add_one s
        have hfl_lt6_real : (Int.floor s : ℝ) < ((6 : ℤ) : ℝ) := by norm_num; linarith
        have hfl_lt6 : Int.floor s < 6 := by exact_mod_cast hfl_lt6_real
        have htonat_z : ((Int.floor s).toNat : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl0
        have htonat_lt6 : (Int.floor s).toNat < 6 := by omega
        have hk_eq : (Int.floor s).toNat = k_of s := by
          dsimp only [k_of]
          exact (Nat.mod_eq_of_lt htonat_lt6).symm
        have hk_real : (k_of s : ℝ) = (Int.floor s : ℝ) := by
          rw [← hk_eq]
          exact_mod_cast htonat_z
        refine ⟨by omega, hk_eq, ?_, ?_, ?_⟩
        · dsimp only [lam_of]
          rw [hk_real]
          ring
        · dsimp only [lam_of]
          linarith
        · dsimp only [lam_of]
          linarith

      have hTw_props : ∀ s : ℝ,
          T_of s ∈ hexPolarTriangles R ∧
          v_max ∈ [(T_of s).1, (T_of s).2.1, (T_of s).2.2] ∧
          (plEvalTri X (T_of s) (w_of s)).1 =
            wmax_of s • (X v_max).1 + w1_of s • (X (uSeq (k_of s))).1 +
              w2_of s • (X (uSeq (k1_of s))).1 ∧
          (∀ u : ℕ, plTriWeight (T_of s) (w_of s) u =
            (if u = v_max then wmax_of s else 0) +
            (if u = uSeq (k_of s) then w1_of s else 0) +
            (if u = uSeq (k1_of s) then w2_of s else 0)) := by
        intro s
        have htri_s :
            (v_max, uSeq (k_of s), uSeq (k1_of s)) ∈ hexPolarTriangles R ∨
            (uSeq (k1_of s), v_max, uSeq (k_of s)) ∈ hexPolarTriangles R ∨
            (uSeq (k_of s), uSeq (k1_of s), v_max) ∈ hexPolarTriangles R :=
          (huSeq_props (k_of s)).2.2
        dsimp only [T_of, w_of, Tw_of]
        by_cases h1 : (v_max, uSeq (k_of s), uSeq (k1_of s)) ∈ hexPolarTriangles R
        · rw [cdec_true h1]
          simp only [↓reduceIte]
          refine ⟨h1, by simp, ?_, fun u => rfl⟩
          unfold plEvalTri
          simp only [Prod.fst_add, Prod.smul_fst]
        · rw [cdec_false h1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (uSeq (k1_of s), v_max, uSeq (k_of s)) ∈ hexPolarTriangles R
          · rw [cdec_true h2]
            simp only [↓reduceIte]
            refine ⟨h2, by simp, ?_, ?_⟩
            · unfold plEvalTri
              simp only [Prod.fst_add, Prod.smul_fst]
              abel
            · intro u
              unfold plTriWeight
              dsimp only
              ring
          · rw [cdec_false h2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h3 : (uSeq (k_of s), uSeq (k1_of s), v_max) ∈ hexPolarTriangles R := by
              rcases htri_s with ha | hb | hc
              · exact False.elim (h1 ha)
              · exact False.elim (h2 hb)
              · exact hc
            refine ⟨h3, by simp, ?_, ?_⟩
            · unfold plEvalTri
              simp only [Prod.fst_add, Prod.smul_fst]
              abel
            · intro u
              unfold plTriWeight
              dsimp only
              ring

      have hBaryAndCurve : ∀ s ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
          T_of s ∈ hexPolarTriangles R ∧
          v_max ∈ [(T_of s).1, (T_of s).2.1, (T_of s).2.2] ∧
          IsBarycentric3 (w_of s) ∧
          plCurve P_end s = (plEvalTri X (T_of s) (w_of s)).1 := by
        intro s hs
        obtain ⟨hk6, htonat_eq, hk_lam, hlam0, hlam1⟩ := hS_decomp s hs
        obtain ⟨hT_mem, hv_in, heval_eq, _⟩ := hTw_props s
        obtain ⟨hα0_lo, hα0_hi⟩ := hα_bounds (k_of s)
        obtain ⟨hα1_lo, hα1_hi⟩ := hα_bounds (k1_of s)
        have hwm_nn : 0 ≤ wmax_of s := by dsimp [wmax_of]; nlinarith
        have hw1_nn : 0 ≤ w1_of s := by dsimp [w1_of]; nlinarith
        have hw2_nn : 0 ≤ w2_of s := by dsimp [w2_of]; nlinarith
        have hw_sum : wmax_of s + w1_of s + w2_of s = 1 := by
          dsimp only [wmax_of, w1_of, w2_of]
          ring
        have hBary : IsBarycentric3 (w_of s) := by
          dsimp only [w_of, Tw_of]
          split_ifs
          · exact ⟨hwm_nn, hw1_nn, hw2_nn, hw_sum⟩
          · exact ⟨hw2_nn, hwm_nn, hw1_nn, by linarith⟩
          · exact ⟨hw1_nn, hw2_nn, hwm_nn, by linarith⟩
        refine ⟨hT_mem, hv_in, hBary, ?_⟩
        have hPend_ne : P_end.length ≠ 0 := by rw [hPendLen]; decide
        unfold plCurve
        rw [dif_neg hPend_ne]
        dsimp only
        have hs_div_0 : Int.floor (s / (P_end.length : ℝ)) = 0 := by
          have hs0 : 0 ≤ s := hs.1
          have hs6 : s < 6 := by simpa [hPendLen] using hs.2
          rw [hPendLen, Nat.cast_ofNat]
          exact Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
        have hs_sub0 : s - (P_end.length : ℝ) * (Int.floor (s / (P_end.length : ℝ)) : ℝ) = s := by
          rw [hs_div_0]
          simp
        let k_pl : ℕ := (Int.floor (s - (P_end.length : ℝ) *
          (Int.floor (s / (P_end.length : ℝ)) : ℝ))).toNat
        have hk_pl_eq : k_pl = k_of s := by
          dsimp only [k_pl]
          rw [hs_sub0]
          exact htonat_eq
        have hα_pl_eq : (s - (P_end.length : ℝ) * (Int.floor (s / (P_end.length : ℝ)) : ℝ)) -
            (k_pl : ℝ) = lam_of s := by
          rw [hs_sub0, hk_pl_eq]
          linarith
        have hget1 : P_end[k_pl % P_end.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hPend_ne)) =
            plLevelPt X t (v_max, uSeq (k_of s)) := by
          have hidx : k_pl % P_end.length = k_of s := by
            rw [hk_pl_eq, hPendLen]
            exact Nat.mod_eq_of_lt hk6
          have hlt' : k_of s < P_end.length := by rw [hPendLen]; exact hk6
          have heq_elem : P_end[k_pl % P_end.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hPend_ne)) =
              P_end[k_of s]'hlt' := by congr 1
          rw [heq_elem]
          exact hPend_elem (k_of s) hk6
        have hget2 : P_end[(k_pl + 1) % P_end.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hPend_ne)) =
            plLevelPt X t (v_max, uSeq (k1_of s)) := by
          have hk1_lt6 : k1_of s < 6 := Nat.mod_lt _ (by decide)
          have hidx : (k_pl + 1) % P_end.length = k1_of s := by
            rw [hk_pl_eq, hPendLen]
          have hlt' : k1_of s < P_end.length := by rw [hPendLen]; exact hk1_lt6
          have heq_elem : P_end[(k_pl + 1) % P_end.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hPend_ne)) =
              P_end[k1_of s]'hlt' := by congr 1
          rw [heq_elem]
          exact hPend_elem (k1_of s) hk1_lt6
        change (1 - ((s - (P_end.length : ℝ) * (Int.floor (s / (P_end.length : ℝ)) : ℝ)) - (k_pl : ℝ))) •
            P_end[k_pl % P_end.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hPend_ne)) +
          ((s - (P_end.length : ℝ) * (Int.floor (s / (P_end.length : ℝ)) : ℝ)) - (k_pl : ℝ)) •
            P_end[(k_pl + 1) % P_end.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hPend_ne)) =
          (plEvalTri X (T_of s) (w_of s)).1
        rw [hα_pl_eq, hget1, hget2, heval_eq]
        dsimp only [plLevelPt, wmax_of, w1_of, w2_of, α_m]
        simp only [smul_add, add_smul, mul_smul]
        abel

      have huSeq_inj : ∀ m₁ < 6, ∀ m₂ < 6, uSeq m₁ = uSeq m₂ → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hidx := hLkGetInj ((i₀ + m₁) % 6) (by omega) ((i₀ + m₂) % 6) (by omega) heq
        omega

      have hWeightAtU : ∀ s ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ), ∀ m < 6,
          plTriWeight (T_of s) (w_of s) (uSeq m) =
            (if m = k_of s then w1_of s else 0) +
            (if m = k1_of s then w2_of s else 0) := by
        intro s hs m hm6
        obtain ⟨hk6, _, _, _, _⟩ := hS_decomp s hs
        have hk1_lt6 : k1_of s < 6 := Nat.mod_lt _ (by decide)
        rw [(hTw_props s).2.2.2 (uSeq m)]
        have hne_vmax : uSeq m ≠ v_max := (huSeq_props m).2.1
        have hiff1 : (uSeq m = uSeq (k_of s)) ↔ (m = k_of s) :=
          ⟨fun h => huSeq_inj m hm6 (k_of s) hk6 h, fun h => by rw [h]⟩
        have hiff2 : (uSeq m = uSeq (k1_of s)) ↔ (m = k1_of s) :=
          ⟨fun h => huSeq_inj m hm6 (k1_of s) hk1_lt6 h, fun h => by rw [h]⟩
        simp [hne_vmax, hiff1, hiff2]

      have hWeightInj : ∀ s₁ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
          ∀ s₂ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
          (∀ u : ℕ, plTriWeight (T_of s₁) (w_of s₁) u = plTriWeight (T_of s₂) (w_of s₂) u) →
          s₁ = s₂ := by
        intro s₁ hs₁ s₂ hs₂ hW
        obtain ⟨hk₁_6, _, hk₁_lam, hlam₁_0, hlam₁_1⟩ := hS_decomp s₁ hs₁
        obtain ⟨hk₂_6, _, hk₂_lam, hlam₂_0, hlam₂_1⟩ := hS_decomp s₂ hs₂
        have hw1_s₁_pos : 0 < w1_of s₁ := by
          dsimp only [w1_of]
          exact mul_pos (by linarith) (by linarith [(hα_bounds (k_of s₁)).2])
        have hw1_s₂_pos : 0 < w1_of s₂ := by
          dsimp only [w1_of]
          exact mul_pos (by linarith) (by linarith [(hα_bounds (k_of s₂)).2])
        have hk₁_ne_k1 : k_of s₁ ≠ k1_of s₁ := by dsimp [k1_of]; omega
        have hk₂_ne_k1 : k_of s₂ ≠ k1_of s₂ := by dsimp [k1_of]; omega

        have h_at_k1 : k_of s₁ = k_of s₂ ∨ k_of s₁ = k1_of s₂ := by
          by_contra hnot
          push_neg at hnot
          have hw := hW (uSeq (k_of s₁))
          rw [hWeightAtU s₁ hs₁ (k_of s₁) hk₁_6, hWeightAtU s₂ hs₂ (k_of s₁) hk₁_6] at hw
          simp only [↓reduceIte, hk₁_ne_k1, hnot.1, hnot.2] at hw
          linarith

        have h_at_k2 : k_of s₂ = k_of s₁ ∨ k_of s₂ = k1_of s₁ := by
          by_contra hnot
          push_neg at hnot
          have hw := hW (uSeq (k_of s₂))
          rw [hWeightAtU s₁ hs₁ (k_of s₂) hk₂_6, hWeightAtU s₂ hs₂ (k_of s₂) hk₂_6] at hw
          simp only [↓reduceIte, hk₂_ne_k1, hnot.1, hnot.2] at hw
          linarith

        have hk_eq : k_of s₁ = k_of s₂ := by
          dsimp only [k1_of] at h_at_k1 h_at_k2
          omega

        have hw_same := hW (uSeq (k_of s₁))
        rw [hWeightAtU s₁ hs₁ (k_of s₁) hk₁_6, hWeightAtU s₂ hs₂ (k_of s₁) hk₁_6] at hw_same
        have hk₁_ne_k1_s₂ : k_of s₁ ≠ k1_of s₂ := by
          dsimp only [k1_of]
          rw [← hk_eq]
          exact hk₁_ne_k1
        rw [if_pos rfl, if_neg hk₁_ne_k1, if_pos hk_eq, if_neg hk₁_ne_k1_s₂,
          add_zero, add_zero] at hw_same
        dsimp only [w1_of] at hw_same
        rw [hk_eq] at hw_same
        have h1mα_pos : 0 < 1 - α_m (k_of s₂) := by linarith [(hα_bounds (k_of s₂)).2]
        have hlam_eq : lam_of s₁ = lam_of s₂ := by nlinarith
        rw [← hk₁_lam, ← hk₂_lam, hk_eq, hlam_eq]

      exact ⟨P_end, T_of, w_of, hPolysEq, hPendLen, hSurfCompsEq, hNumSecZero,
        hBaryAndCurve, hWeightInj⟩


theorem ray_color_local_constancy_and_flip : (∀ (polys : List (List R3)),
      (∀ P ∈ polys, 3 ≤ P.length) →
      (∀ pt : ℝ × ℝ, AvoidsLinkEdges2D polys pt →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ q : ℝ × ℝ, dist q pt < δ →
            AvoidsLinkEdges2D polys q ∧ rayColor polys q = rayColor polys pt) ∧
      (∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t)) →
        rayColor polys (γ 0) = rayColor polys (γ 1))) ∧
    (∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      ∀ (i : Fin polys.length) (k : Fin (polys[i.val]'i.isLt).length) (α : ℝ),
        IsIsolatedEdgeInteriorPt2D polys i k α →
        let P := polys[i.val]'i.isLt
        let qa := projXY (P[k.val]'k.isLt)
        let qb := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let pStar := (1 - α) • qa + α • qb
        let d := qb - qa
        ∀ v₁ v₂ : ℝ × ℝ,
          0 < d.1 * v₁.2 - d.2 * v₁.1 →
          d.1 * v₂.2 - d.2 * v₂.1 < 0 →
          rayGermColor polys pStar v₁ = !rayGermColor polys pStar v₂) :=
by
  have cdecide_true : ∀ {Q : Prop}, Q → @decide Q (Classical.propDecidable _) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have cdecide_false : ∀ {Q : Prop}, ¬ Q → @decide Q (Classical.propDecidable _) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h

  
  
  
  have hClearSeg : ∀ (a b pt : ℝ × ℝ), pt ∉ segment ℝ a b →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ q : ℝ × ℝ, dist q pt < δ → q ∉ segment ℝ a b) ∧
        (a.2 ≠ pt.2 → δ ≤ |a.2 - pt.2|) ∧
        (b.2 ≠ pt.2 → δ ≤ |b.2 - pt.2|) := by
    intro a b pt hpt
    have h_img : segment ℝ a b = (fun θ : ℝ => (1 - θ) • a + θ • b) '' Set.Icc (0 : ℝ) 1 :=
      segment_eq_image ℝ a b
    have h_comp : IsCompact (segment ℝ a b) := by
      rw [h_img]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have h_ne : (segment ℝ a b).Nonempty := ⟨a, left_mem_segment ℝ a b⟩
    have h_cont : ContinuousOn (fun z : ℝ × ℝ => dist z pt) (segment ℝ a b) :=
      (continuous_id.dist continuous_const).continuousOn
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := h_comp.exists_isMinOn h_ne h_cont
    have hz₀_ne : z₀ ≠ pt := fun heq => hpt (heq ▸ hz₀_mem)
    have hz₀_pos : 0 < dist z₀ pt := dist_pos.mpr hz₀_ne
    let da : ℝ := if a.2 = pt.2 then 1 else |a.2 - pt.2|
    let db : ℝ := if b.2 = pt.2 then 1 else |b.2 - pt.2|
    have hda_pos : 0 < da := by
      dsimp [da]; split_ifs with h
      · norm_num
      · exact abs_pos.mpr (sub_ne_zero.mpr h)
    have hdb_pos : 0 < db := by
      dsimp [db]; split_ifs with h
      · norm_num
      · exact abs_pos.mpr (sub_ne_zero.mpr h)
    refine ⟨min (dist z₀ pt) (min da db), lt_min hz₀_pos (lt_min hda_pos hdb_pos), ?_, ?_, ?_⟩
    · intro q hq hq_mem
      have h1 : dist z₀ pt ≤ dist q pt := isMinOn_iff.mp hz₀_min q hq_mem
      have h2 : min (dist z₀ pt) (min da db) ≤ dist z₀ pt := min_le_left _ _
      linarith
    · intro ha
      have h1 : min (dist z₀ pt) (min da db) ≤ da :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hda_eq : da = |a.2 - pt.2| := by simp [da, ha]
      linarith
    · intro hb
      have h1 : min (dist z₀ pt) (min da db) ≤ db :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hdb_eq : db = |b.2 - pt.2| := by simp [db, hb]
      linarith

  have hClearList : ∀ (es : List ((ℝ × ℝ) × (ℝ × ℝ))) (pt : ℝ × ℝ),
      (∀ e ∈ es, pt ∉ segment ℝ e.1 e.2) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ e ∈ es,
          (∀ q : ℝ × ℝ, dist q pt < δ → q ∉ segment ℝ e.1 e.2) ∧
          (e.1.2 ≠ pt.2 → δ ≤ |e.1.2 - pt.2|) ∧
          (e.2.2 ≠ pt.2 → δ ≤ |e.2.2 - pt.2|) := by
    intro es pt hAvoid
    induction es with
    | nil =>
        exact ⟨1, one_pos, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons hd tl ih =>
        obtain ⟨δ₁, hδ₁_pos, hδ₁_disj, hδ₁_a, hδ₁_b⟩ :=
          hClearSeg hd.1 hd.2 pt (hAvoid hd (by simp))
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := ih (fun e he => hAvoid e (by simp [he]))
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he_tl
        · exact ⟨fun q hq => hδ₁_disj q (lt_of_lt_of_le hq (min_le_left _ _)),
            fun h => le_trans (min_le_left _ _) (hδ₁_a h),
            fun h => le_trans (min_le_left _ _) (hδ₁_b h)⟩
        · obtain ⟨h1, h2, h3⟩ := hδ₂ e he_tl
          exact ⟨fun q hq => h1 q (lt_of_lt_of_le hq (min_le_right _ _)),
            fun h => le_trans (min_le_right _ _) (h2 h),
            fun h => le_trans (min_le_right _ _) (h3 h)⟩

  
  
  
  have bne_comm_bool : ∀ a b : Bool, (a != b) = (b != a) := by
    intro a b; cases a <;> cases b <;> rfl

  have rayEdgeCross_symm : ∀ (qa qb r : ℝ × ℝ),
      rayEdgeCross qa qb r = rayEdgeCross qb qa r := by
    intro qa qb r
    unfold rayEdgeCross
    apply decide_eq_decide.mpr
    constructor <;> rintro ⟨hy, hx⟩
    · refine ⟨hy.symm, ?_⟩
      have hne : qb.2 - qa.2 ≠ 0 := by rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hne' : qa.2 - qb.2 ≠ 0 := by intro h; apply hne; linarith
      have heq : qa.1 + (r.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2) =
          qb.1 + (r.2 - qb.2) * (qa.1 - qb.1) / (qa.2 - qb.2) := by
        field_simp [hne, hne']; ring
      linarith
    · refine ⟨hy.symm, ?_⟩
      have hne : qa.2 - qb.2 ≠ 0 := by rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hne' : qb.2 - qa.2 ≠ 0 := by intro h; apply hne; linarith
      have heq : qb.1 + (r.2 - qb.2) * (qa.1 - qb.1) / (qa.2 - qb.2) =
          qa.1 + (r.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2) := by
        field_simp [hne, hne']; ring
      linarith

  have xInt_mem_seg : ∀ (qa qb : ℝ × ℝ) (y : ℝ),
      qa.2 < qb.2 → qa.2 ≤ y → y ≤ qb.2 →
      (qa.1 + (y - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2), y) ∈ segment ℝ qa qb := by
    intro qa qb y hlt h1 h2
    rw [segment_eq_image]
    have hd : 0 < qb.2 - qa.2 := by linarith
    have hd_ne : qb.2 - qa.2 ≠ 0 := ne_of_gt hd
    let θ : ℝ := (y - qa.2) / (qb.2 - qa.2)
    refine ⟨θ, ⟨div_nonneg (by linarith) (le_of_lt hd), (div_le_one hd).mpr (by linarith)⟩, ?_⟩
    ext <;> dsimp [θ] <;> field_simp [hd_ne] <;> ring

  have seg_right_iff : ∀ (qa qb pt : ℝ × ℝ) (δ : ℝ),
      0 < δ →
      (∀ q : ℝ × ℝ, dist q pt < δ → q ∉ segment ℝ qa qb) →
      (∀ w ∈ segment ℝ qa qb, |w.2 - pt.2| < δ →
        (w.1 ≤ pt.1 - δ ∨ pt.1 + δ ≤ w.1) ∧
        ∀ r : ℝ × ℝ, |r.1 - pt.1| < δ → (r.1 < w.1 ↔ pt.1 + δ ≤ w.1)) ∧
      (∀ w₁ ∈ segment ℝ qa qb, ∀ w₂ ∈ segment ℝ qa qb,
        |w₁.2 - pt.2| < δ → |w₂.2 - pt.2| < δ →
        (pt.1 + δ ≤ w₁.1 ↔ pt.1 + δ ≤ w₂.1)) := by
    intro qa qb pt δ hδ hDisj
    have h_side : ∀ w ∈ segment ℝ qa qb, |w.2 - pt.2| < δ →
        (w.1 ≤ pt.1 - δ ∨ pt.1 + δ ≤ w.1) ∧
        ∀ r : ℝ × ℝ, |r.1 - pt.1| < δ → (r.1 < w.1 ↔ pt.1 + δ ≤ w.1) := by
      intro w hw hw2
      have hw1_ge : δ ≤ |w.1 - pt.1| := by
        by_contra hlt
        have hlt' : |w.1 - pt.1| < δ := lt_of_not_ge hlt
        apply hDisj w _ hw
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hlt' hw2
      have hor : w.1 ≤ pt.1 - δ ∨ pt.1 + δ ≤ w.1 := by
        rcases le_or_gt (w.1 - pt.1) 0 with hneg | hpos
        · rw [abs_of_nonpos hneg] at hw1_ge; left; linarith
        · rw [abs_of_pos hpos] at hw1_ge; right; linarith
      refine ⟨hor, ?_⟩
      intro r hr1
      have hr_lo : pt.1 - δ < r.1 := by linarith [(abs_lt.mp hr1).1]
      have hr_hi : r.1 < pt.1 + δ := by linarith [(abs_lt.mp hr1).2]
      constructor
      · intro hrw
        rcases hor with h | h
        · linarith
        · exact h
      · intro h
        linarith
    refine ⟨h_side, ?_⟩
    have h_imp : ∀ u₁ ∈ segment ℝ qa qb, ∀ u₂ ∈ segment ℝ qa qb,
        |u₁.2 - pt.2| < δ → |u₂.2 - pt.2| < δ →
        pt.1 + δ ≤ u₁.1 → pt.1 + δ ≤ u₂.1 := by
      intro u₁ hu₁ u₂ hu₂ hu1_y hu2_y hu1_hi
      by_contra hu2_not_hi
      have hu2_lo : u₂.1 ≤ pt.1 - δ := by
        rcases (h_side u₂ hu₂ hu2_y).1 with h | h
        · exact h
        · exact False.elim (hu2_not_hi h)
      have h_diff_pos : 0 < u₁.1 - u₂.1 := by linarith
      let θ : ℝ := (pt.1 - u₂.1) / (u₁.1 - u₂.1)
      have hθ_pos : 0 < θ := div_pos (by linarith) h_diff_pos
      have hθ_lt1 : θ < 1 := (div_lt_one h_diff_pos).mpr (by linarith)
      let w : ℝ × ℝ := (1 - θ) • u₂ + θ • u₁
      have hw_mem : w ∈ segment ℝ qa qb :=
        (convex_segment qa qb) hu₂ hu₁ (by linarith) (by linarith) (by ring)
      have hw1 : w.1 = pt.1 := by
        dsimp [w, θ]
        field_simp [ne_of_gt h_diff_pos]
        ring
      have hw2_eq : w.2 - pt.2 = (1 - θ) * (u₂.2 - pt.2) + θ * (u₁.2 - pt.2) := by
        dsimp [w]; ring
      have hw2_lt : |w.2 - pt.2| < δ := by
        rw [hw2_eq]
        calc |(1 - θ) * (u₂.2 - pt.2) + θ * (u₁.2 - pt.2)|
          _ ≤ |(1 - θ) * (u₂.2 - pt.2)| + |θ * (u₁.2 - pt.2)| := abs_add_le _ _
          _ = (1 - θ) * |u₂.2 - pt.2| + θ * |u₁.2 - pt.2| := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hθ_pos]
          _ < (1 - θ) * δ + θ * δ :=
              add_lt_add (mul_lt_mul_of_pos_left hu2_y (by linarith))
                (mul_lt_mul_of_pos_left hu1_y hθ_pos)
          _ = δ := by ring
      have hw_dist : dist w pt < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hw1, sub_self, abs_zero]
        exact max_lt hδ hw2_lt
      exact hDisj w hw_dist hw_mem
    intro w₁ hw₁ w₂ hw₂ hw1_y hw2_y
    exact ⟨h_imp w₁ hw₁ w₂ hw₂ hw1_y hw2_y, h_imp w₂ hw₂ w₁ hw₁ hw2_y hw1_y⟩

  have hBoxJumpOrd : ∀ (qa qb pt : ℝ × ℝ) (δ : ℝ),
      qa.2 ≤ qb.2 →
      0 < δ →
      (∀ q : ℝ × ℝ, dist q pt < δ → q ∉ segment ℝ qa qb) →
      (qa.2 ≠ pt.2 → δ ≤ |qa.2 - pt.2|) →
      (qb.2 ≠ pt.2 → δ ≤ |qb.2 - pt.2|) →
      let isMR : ℝ × ℝ → Bool :=
        fun v => @decide (v.2 = pt.2 ∧ pt.1 + δ ≤ v.1) (Classical.propDecidable _)
      ∀ q : ℝ × ℝ, dist q pt < δ →
        (pt.2 ≤ q.2 → rayEdgeCross qa qb q = rayEdgeCross qa qb pt) ∧
        (q.2 < pt.2 → (rayEdgeCross qa qb q != rayEdgeCross qa qb pt) = (isMR qa != isMR qb)) := by
    intro qa qb pt δ hle hδ hDisj h_qa_y h_qb_y isMR q hq
    have hq_pair : max |q.1 - pt.1| |q.2 - pt.2| < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hq
    have hq1 : |q.1 - pt.1| < δ := lt_of_le_of_lt (le_max_left _ _) hq_pair
    have hq2 : |q.2 - pt.2| < δ := lt_of_le_of_lt (le_max_right _ _) hq_pair
    have hq2_lo : pt.2 - δ < q.2 := by linarith [(abs_lt.mp hq2).1]
    have hq2_hi : q.2 < pt.2 + δ := by linarith [(abs_lt.mp hq2).2]
    have hpt1 : |pt.1 - pt.1| < δ := by simpa using hδ
    have hpt2 : |pt.2 - pt.2| < δ := by simpa using hδ
    have cross_false_of_not_y : ∀ r : ℝ × ℝ,
        ¬ (qa.2 ≤ r.2 ∧ r.2 < qb.2) → rayEdgeCross qa qb r = false := by
      intro r hny
      unfold rayEdgeCross
      apply cdecide_false
      rintro ⟨h1 | h2, _⟩
      · exact hny h1
      · linarith [h2.1, h2.2]
    have cross_eq_ref : ∀ w₀ ∈ segment ℝ qa qb, |w₀.2 - pt.2| < δ →
        ∀ r : ℝ × ℝ, qa.2 ≤ r.2 → r.2 < qb.2 → |r.1 - pt.1| < δ → |r.2 - pt.2| < δ →
        rayEdgeCross qa qb r = @decide (pt.1 + δ ≤ w₀.1) (Classical.propDecidable _) := by
      intro w₀ hw₀ hw₀_y r hr_lo hr_hi hr1 hr2
      have hlt : qa.2 < qb.2 := lt_of_le_of_lt hr_lo hr_hi
      let wr : ℝ × ℝ := (qa.1 + (r.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2), r.2)
      have hwr_mem : wr ∈ segment ℝ qa qb := xInt_mem_seg qa qb r.2 hlt hr_lo (le_of_lt hr_hi)
      have h_iff1 : r.1 < wr.1 ↔ pt.1 + δ ≤ wr.1 :=
        ((seg_right_iff qa qb pt δ hδ hDisj).1 wr hwr_mem hr2).2 r hr1
      have h_iff2 : pt.1 + δ ≤ wr.1 ↔ pt.1 + δ ≤ w₀.1 :=
        (seg_right_iff qa qb pt δ hδ hDisj).2 wr hwr_mem w₀ hw₀ hr2 hw₀_y
      unfold rayEdgeCross
      apply decide_eq_decide.mpr
      exact ⟨fun h => h_iff2.mp (h_iff1.mp h.2),
             fun h => ⟨Or.inl ⟨hr_lo, hr_hi⟩, h_iff1.mpr (h_iff2.mpr h)⟩⟩
    have tri_y : ∀ v : ℝ × ℝ, (v.2 ≠ pt.2 → δ ≤ |v.2 - pt.2|) →
        v.2 ≤ pt.2 - δ ∨ v.2 = pt.2 ∨ pt.2 + δ ≤ v.2 := by
      intro v hv
      by_cases heq : v.2 = pt.2
      · exact Or.inr (Or.inl heq)
      · have hge := hv heq
        rcases le_or_gt (v.2 - pt.2) 0 with hneg | hpos
        · rw [abs_of_nonpos hneg] at hge; exact Or.inl (by linarith)
        · rw [abs_of_pos hpos] at hge; exact Or.inr (Or.inr (by linarith))
    rcases tri_y qa h_qa_y with hqa_lo | hqa_mid | hqa_hi <;>
      rcases tri_y qb h_qb_y with hqb_lo | hqb_mid | hqb_hi
    · 
      have hc_q : rayEdgeCross qa qb q = false := cross_false_of_not_y q (fun ⟨_, _⟩ => by linarith)
      have hc_pt : rayEdgeCross qa qb pt = false := cross_false_of_not_y pt (fun ⟨_, _⟩ => by linarith)
      have hmr_a : isMR qa = false := cdecide_false (by intro h; linarith [h.1])
      have hmr_b : isMR qb = false := cdecide_false (by intro h; linarith [h.1])
      simp [hc_q, hc_pt, hmr_a, hmr_b]
    · 
      have hmr_a : isMR qa = false := cdecide_false (by intro h; linarith [h.1])
      have hmr_b : isMR qb = @decide (pt.1 + δ ≤ qb.1) (Classical.propDecidable _) :=
        decide_eq_decide.mpr ⟨fun h => h.2, fun h => ⟨hqb_mid, h⟩⟩
      have hc_pt : rayEdgeCross qa qb pt = false := cross_false_of_not_y pt (fun ⟨_, _⟩ => by linarith)
      constructor
      · intro hqp
        rw [cross_false_of_not_y q (fun ⟨_, _⟩ => by linarith), hc_pt]
      · intro hqp
        have hqb_y : |qb.2 - pt.2| < δ := by simpa [hqb_mid] using hδ
        have hc_q : rayEdgeCross qa qb q = isMR qb := by
          rw [hmr_b]
          exact cross_eq_ref qb (right_mem_segment ℝ qa qb) hqb_y q (by linarith) (by linarith) hq1 hq2
        rw [hc_q, hc_pt, hmr_a]
        cases isMR qb <;> rfl
    · 
      have hlt : qa.2 < qb.2 := by linarith
      let w₀ : ℝ × ℝ := (qa.1 + (pt.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2), pt.2)
      have hw₀_mem : w₀ ∈ segment ℝ qa qb := xInt_mem_seg qa qb pt.2 hlt (by linarith) (by linarith)
      have hw₀_y : |w₀.2 - pt.2| < δ := by simpa [w₀] using hδ
      have hc_q : rayEdgeCross qa qb q = @decide (pt.1 + δ ≤ w₀.1) (Classical.propDecidable _) :=
        cross_eq_ref w₀ hw₀_mem hw₀_y q (by linarith) (by linarith) hq1 hq2
      have hc_pt : rayEdgeCross qa qb pt = @decide (pt.1 + δ ≤ w₀.1) (Classical.propDecidable _) :=
        cross_eq_ref w₀ hw₀_mem hw₀_y pt (by linarith) (by linarith) hpt1 hpt2
      have hmr_a : isMR qa = false := cdecide_false (by intro h; linarith [h.1])
      have hmr_b : isMR qb = false := cdecide_false (by intro h; linarith [h.1])
      simp [hc_q, hc_pt, hmr_a, hmr_b]
    · 
      linarith
    · 
      have hc_q : rayEdgeCross qa qb q = false := cross_false_of_not_y q (fun ⟨_, _⟩ => by linarith)
      have hc_pt : rayEdgeCross qa qb pt = false := cross_false_of_not_y pt (fun ⟨_, _⟩ => by linarith)
      have hqa_y : |qa.2 - pt.2| < δ := by simpa [hqa_mid] using hδ
      have hqb_y : |qb.2 - pt.2| < δ := by simpa [hqb_mid] using hδ
      have hmr_eq : isMR qa = isMR qb := by
        apply decide_eq_decide.mpr
        have hiff := (seg_right_iff qa qb pt δ hδ hDisj).2
          qa (left_mem_segment ℝ qa qb) qb (right_mem_segment ℝ qa qb) hqa_y hqb_y
        exact ⟨fun h => ⟨hqb_mid, hiff.mp h.2⟩, fun h => ⟨hqa_mid, hiff.mpr h.2⟩⟩
      simp [hc_q, hc_pt, hmr_eq]
    · 
      have hmr_a : isMR qa = @decide (pt.1 + δ ≤ qa.1) (Classical.propDecidable _) :=
        decide_eq_decide.mpr ⟨fun h => h.2, fun h => ⟨hqa_mid, h⟩⟩
      have hmr_b : isMR qb = false := cdecide_false (by intro h; linarith [h.1])
      have hqa_y : |qa.2 - pt.2| < δ := by simpa [hqa_mid] using hδ
      have hc_pt : rayEdgeCross qa qb pt = isMR qa := by
        rw [hmr_a]
        exact cross_eq_ref qa (left_mem_segment ℝ qa qb) hqa_y pt (by linarith) (by linarith) hpt1 hpt2
      constructor
      · intro hqp
        have hc_q : rayEdgeCross qa qb q = isMR qa := by
          rw [hmr_a]
          exact cross_eq_ref qa (left_mem_segment ℝ qa qb) hqa_y q (by linarith) (by linarith) hq1 hq2
        rw [hc_q, hc_pt]
      · intro hqp
        have hc_q : rayEdgeCross qa qb q = false := cross_false_of_not_y q (fun ⟨_, _⟩ => by linarith)
        rw [hc_q, hc_pt, hmr_b]
        cases isMR qa <;> rfl
    · 
      linarith
    · 
      linarith
    · 
      have hc_q : rayEdgeCross qa qb q = false := cross_false_of_not_y q (fun ⟨_, _⟩ => by linarith)
      have hc_pt : rayEdgeCross qa qb pt = false := cross_false_of_not_y pt (fun ⟨_, _⟩ => by linarith)
      have hmr_a : isMR qa = false := cdecide_false (by intro h; linarith [h.1])
      have hmr_b : isMR qb = false := cdecide_false (by intro h; linarith [h.1])
      simp [hc_q, hc_pt, hmr_a, hmr_b]

  have hBoxJump : ∀ (qa qb pt : ℝ × ℝ) (δ : ℝ),
      0 < δ →
      (∀ q : ℝ × ℝ, dist q pt < δ → q ∉ segment ℝ qa qb) →
      (qa.2 ≠ pt.2 → δ ≤ |qa.2 - pt.2|) →
      (qb.2 ≠ pt.2 → δ ≤ |qb.2 - pt.2|) →
      let isMR : ℝ × ℝ → Bool :=
        fun v => @decide (v.2 = pt.2 ∧ pt.1 + δ ≤ v.1) (Classical.propDecidable _)
      ∀ q : ℝ × ℝ, dist q pt < δ →
        (pt.2 ≤ q.2 → rayEdgeCross qa qb q = rayEdgeCross qa qb pt) ∧
        (q.2 < pt.2 → (rayEdgeCross qa qb q != rayEdgeCross qa qb pt) = (isMR qa != isMR qb)) := by
    intro qa qb pt δ hδ hDisj h_qa_y h_qb_y isMR q hq
    rcases le_total qa.2 qb.2 with hle | hle
    · exact hBoxJumpOrd qa qb pt δ hle hδ hDisj h_qa_y h_qb_y q hq
    · have hDisj' : ∀ r : ℝ × ℝ, dist r pt < δ → r ∉ segment ℝ qb qa := by
        intro r hr; rw [segment_symm]; exact hDisj r hr
      obtain ⟨h1, h2⟩ := hBoxJumpOrd qb qa pt δ hle hδ hDisj' h_qb_y h_qa_y q hq
      rw [rayEdgeCross_symm qb qa q, rayEdgeCross_symm qb qa pt] at h1 h2
      refine ⟨h1, fun hqp => ?_⟩
      rw [h2 hqp]
      exact bne_comm_bool (isMR qb) (isMR qa)

  have hHorizNudge : ∀ (qa qb : ℝ × ℝ) (α ε : ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 → qa.2 ≠ qb.2 → 0 < ε →
      let pStar := (1 - α) • qa + α • qb
      rayEdgeCross qa qb (pStar.1 - ε, pStar.2) = true ∧
      rayEdgeCross qa qb (pStar.1 + ε, pStar.2) = false := by
    intro qa qb α ε hα hne hε pStar
    have hα0 : 0 < α := hα.1
    have hα1 : α < 1 := hα.2
    have hd2 : qb.2 - qa.2 ≠ 0 := sub_ne_zero.mpr hne.symm
    have hy_guard : (qa.2 ≤ pStar.2 ∧ pStar.2 < qb.2) ∨ (qb.2 ≤ pStar.2 ∧ pStar.2 < qa.2) := by
      have hp2 : pStar.2 = (1 - α) * qa.2 + α * qb.2 := rfl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; constructor <;> nlinarith
      · right; constructor <;> nlinarith
    have hx_val : qa.1 + (pStar.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2) = pStar.1 := by
      have hp1 : pStar.1 = (1 - α) * qa.1 + α * qb.1 := rfl
      have hp2 : pStar.2 = (1 - α) * qa.2 + α * qb.2 := rfl
      rw [hp1, hp2]; field_simp [hd2]; ring
    constructor
    · unfold rayEdgeCross
      apply cdecide_true
      exact ⟨hy_guard, by dsimp; rw [hx_val]; linarith⟩
    · unfold rayEdgeCross
      apply cdecide_false
      rintro ⟨_, hx⟩
      dsimp at hx; rw [hx_val] at hx; linarith

  
  
  
  have filter_odd_eq_foldr : ∀ {α : Type} (l : List α) (p : α → Bool),
      ((l.filter p).length % 2 == 1) = (l.map p).foldr bne false := by
    intro α l p
    induction l with
    | nil => rfl
    | cons x xs ih =>
        cases hpx : p x
        · simp [hpx, ih]
        · simp only [List.filter_cons_of_pos hpx, List.length_cons, List.map_cons,
            List.foldr_cons, hpx, ← ih]
          rcases Nat.mod_two_eq_zero_or_one (xs.filter p).length with hm | hm
          · have hm1 : ((xs.filter p).length + 1) % 2 = 1 := by omega
            rw [hm, hm1]; rfl
          · have hm1 : ((xs.filter p).length + 1) % 2 = 0 := by omega
            rw [hm, hm1]; rfl

  have foldr_bne_append : ∀ a b : List Bool,
      (a ++ b).foldr bne false = bne (a.foldr bne false) (b.foldr bne false) := by
    intro a b
    induction a with
    | nil =>
        simp only [List.nil_append, List.foldr_nil]
        cases b.foldr bne false <;> rfl
    | cons x xs ih =>
        simp only [List.cons_append, List.foldr_cons, ih]
        cases x <;> cases xs.foldr bne false <;> cases b.foldr bne false <;> rfl

  have foldr_bne_flatMap : ∀ {α : Type} (l : List α) (g : α → List Bool),
      (l.flatMap g).foldr bne false = (l.map (fun x => (g x).foldr bne false)).foldr bne false := by
    intro α l g
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, foldr_bne_append, ih]

  have bne_foldr_map : ∀ {α : Type} (l : List α) (p₁ p₂ : α → Bool),
      bne ((l.map p₁).foldr bne false) ((l.map p₂).foldr bne false) =
        (l.map (fun x => bne (p₁ x) (p₂ x))).foldr bne false := by
    intro α l p₁ p₂
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.foldr_cons, ← ih]
        cases p₁ x <;> cases p₂ x <;>
          cases (xs.map p₁).foldr bne false <;> cases (xs.map p₂).foldr bne false <;> rfl

  have foldr_bne_const_false : ∀ {α : Type} (l : List α),
      (l.map (fun _ => false)).foldr bne false = false := by
    intro α l
    induction l with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl

  have cyclic_foldr_bne_zero : ∀ (L : ℕ) (g : ℕ → Bool),
      ((List.range L).map (fun r => bne (g r) (g ((r + 1) % L)))).foldr bne false = false := by
    intro L g
    cases L with
    | zero => rfl
    | succ n =>
        rw [← bne_foldr_map (List.range (n + 1)) g (fun r => g ((r + 1) % (n + 1)))]
        have h_lhs : ((List.range (n + 1)).map g).foldr bne false =
            bne (g 0) (((List.range n).map (fun r => g (r + 1))).foldr bne false) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons]
          rfl
        have h_rhs : ((List.range (n + 1)).map (fun r => g ((r + 1) % (n + 1)))).foldr bne false =
            bne (((List.range n).map (fun r => g (r + 1))).foldr bne false) (g 0) := by
          rw [List.range_succ, List.map_append, List.map_singleton, Nat.mod_self,
            foldr_bne_append, List.foldr_cons, List.foldr_nil]
          have h_map_eq : (List.range n).map (fun r => g ((r + 1) % (n + 1))) =
              (List.range n).map (fun r => g (r + 1)) := by
            apply List.map_congr_left
            intro r hr
            rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (List.mem_range.mp hr))]
          rw [h_map_eq]
          cases g 0 <;> rfl
        rw [h_lhs, h_rhs]
        cases g 0 <;> cases ((List.range n).map (fun r => g (r + 1))).foldr bne false <;> rfl

  have finRange_foldr_single : ∀ {n : ℕ} (x₀ : Fin n),
      ((List.finRange n).map (fun x => decide (x = x₀))).foldr bne false = true := by
    intro n
    induction n with
    | zero => intro x₀; exact Fin.elim0 x₀
    | succ n ih =>
        intro x₀
        rw [List.finRange_succ, List.map_cons, List.map_map, List.foldr_cons]
        refine Fin.cases ?_ ?_ x₀
        · have h_map : (List.finRange n).map ((fun x => decide (x = (0 : Fin (n + 1)))) ∘ Fin.succ) =
              (List.finRange n).map (fun _ => false) := by
            apply List.map_congr_left
            intro y _
            simp [Function.comp, Fin.succ_ne_zero]
          rw [h_map, foldr_bne_const_false]
          rfl
        · intro j
          have h0 : decide ((0 : Fin (n + 1)) = j.succ) = false :=
            decide_eq_false (Fin.succ_ne_zero j).symm
          have h_map : (List.finRange n).map ((fun x => decide (x = j.succ)) ∘ Fin.succ) =
              (List.finRange n).map (fun y => decide (y = j)) := by
            apply List.map_congr_left
            intro y _
            simp [Function.comp, Fin.succ_inj]
          rw [h0, h_map, ih j]
          rfl

  have polyEdges2D_eq_finRange : ∀ P : List R3,
      polyEdges2D P = (List.finRange P.length).map (fun m =>
        (projXY (P[m.val]'m.isLt),
         projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))))) := by
    intro P
    apply List.ext_getElem
    · simp [polyEdges2D]
    · intro idx h₁ h₂
      have h_lt : idx < P.length := by simpa [polyEdges2D] using h₁
      have h_mod : (idx + 1) % P.length < P.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt h_lt)
      simp [polyEdges2D, List.getD, List.getElem?_eq_getElem h_lt, List.getElem?_eq_getElem h_mod]

  have polys_eq_finRange : ∀ polys : List (List R3),
      polys = (List.finRange polys.length).map (fun j => polys[j.val]'j.isLt) := by
    intro polys
    apply List.ext_getElem (by simp)
    intro idx _ _; simp

  have rayColor_eq_nested_foldr : ∀ (polys : List (List R3)) (q : ℝ × ℝ),
      rayColor polys q =
        ((List.finRange polys.length).map (fun j =>
          let P := polys[j.val]'j.isLt
          ((List.finRange P.length).map (fun m =>
            rayEdgeCross (projXY (P[m.val]'m.isLt))
              (projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) q
          )).foldr bne false)).foldr bne false := by
    intro polys q
    unfold rayColor linkEdges2D
    rw [filter_odd_eq_foldr, List.map_flatMap, foldr_bne_flatMap]
    conv_lhs => rw [polys_eq_finRange polys]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    dsimp [Function.comp]
    rw [polyEdges2D_eq_finRange, List.map_map]
    rfl

  have bne_rayColor_eq_nested : ∀ (polys : List (List R3)) (q₁ q₂ : ℝ × ℝ),
      bne (rayColor polys q₁) (rayColor polys q₂) =
        ((List.finRange polys.length).map (fun j =>
          let P := polys[j.val]'j.isLt
          ((List.finRange P.length).map (fun m =>
            let qa := projXY (P[m.val]'m.isLt)
            let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
            bne (rayEdgeCross qa qb q₁) (rayEdgeCross qa qb q₂)
          )).foldr bne false)).foldr bne false := by
    intro polys q₁ q₂
    rw [rayColor_eq_nested_foldr polys q₁, rayColor_eq_nested_foldr polys q₂, bne_foldr_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact bne_foldr_map _ _ _

  have hZeroDefect : ∀ (polys : List (List R3)) (q₁ q₂ : ℝ × ℝ) (f : ℝ × ℝ → Bool),
      (∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
        let P := polys[j.val]'j.isLt
        let qa := projXY (P[m.val]'m.isLt)
        let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
        bne (rayEdgeCross qa qb q₁) (rayEdgeCross qa qb q₂) = bne (f qa) (f qb)) →
      rayColor polys q₁ = rayColor polys q₂ := by
    intro polys q₁ q₂ f hCob
    have h_bne_zero : bne (rayColor polys q₁) (rayColor polys q₂) = false := by
      rw [bne_rayColor_eq_nested]
      have h_outer : ((List.finRange polys.length).map (fun j =>
          let P := polys[j.val]'j.isLt
          ((List.finRange P.length).map (fun m =>
            let qa := projXY (P[m.val]'m.isLt)
            let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
            bne (rayEdgeCross qa qb q₁) (rayEdgeCross qa qb q₂)
          )).foldr bne false)) = (List.finRange polys.length).map (fun _ => false) := by
        apply List.map_congr_left
        intro j _
        let P := polys[j.val]'j.isLt
        have h_inner_eq : ((List.finRange P.length).map (fun m =>
            let qa := projXY (P[m.val]'m.isLt)
            let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
            bne (rayEdgeCross qa qb q₁) (rayEdgeCross qa qb q₂))) =
            (List.range P.length).map (fun r =>
              bne (f (projXY (P.getD r 0))) (f (projXY (P.getD ((r + 1) % P.length) 0)))) := by
          apply List.ext_getElem (by simp)
          intro r hr₁ hr₂
          have hr_lt : r < P.length := by simpa using hr₁
          have hr_mod : (r + 1) % P.length < P.length :=
            Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)
          have h_idx : (List.finRange P.length)[r]'(by simp [hr_lt]) = ⟨r, hr_lt⟩ := by
            ext; simp
          simp only [List.getElem_map, List.getElem_range, h_idx]
          have h_step := hCob j ⟨r, hr_lt⟩
          dsimp only at h_step
          rw [h_step]
          simp [P, List.getD, List.getElem?_eq_getElem hr_lt, List.getElem?_eq_getElem hr_mod]
        change ((List.finRange P.length).map _).foldr bne false = false
        rw [h_inner_eq]
        exact cyclic_foldr_bne_zero P.length (fun r => f (projXY (P.getD r 0)))
      rw [h_outer, foldr_bne_const_false]
    cases h1 : rayColor polys q₁ <;> cases h2 : rayColor polys q₂ <;>
      simp [h1, h2] at h_bne_zero ⊢

  have hSingleDefect : ∀ (polys : List (List R3))
      (i : Fin polys.length) (k : Fin (polys[i.val]'i.isLt).length)
      (q₁ q₂ : ℝ × ℝ) (f : ℝ × ℝ → Bool),
      (∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
        let P := polys[j.val]'j.isLt
        let qa := projXY (P[m.val]'m.isLt)
        let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
        bne (rayEdgeCross qa qb q₁) (rayEdgeCross qa qb q₂) =
          bne (decide (j = i ∧ m.val = k.val)) (bne (f qa) (f qb))) →
      rayColor polys q₁ = !rayColor polys q₂ := by
    intro polys i k q₁ q₂ f hDef
    have h_bne_one : bne (rayColor polys q₁) (rayColor polys q₂) = true := by
      rw [bne_rayColor_eq_nested]
      let fnD : Fin polys.length → Bool := fun j =>
        let P := polys[j.val]'j.isLt
        ((List.finRange P.length).map (fun m => decide (j = i ∧ m.val = k.val))).foldr bne false
      let fnC : Fin polys.length → Bool := fun j =>
        let P := polys[j.val]'j.isLt
        ((List.finRange P.length).map (fun m =>
          let qa := projXY (P[m.val]'m.isLt)
          let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
          bne (f qa) (f qb))).foldr bne false
      have h_split : ((List.finRange polys.length).map (fun j =>
          let P := polys[j.val]'j.isLt
          ((List.finRange P.length).map (fun m =>
            let qa := projXY (P[m.val]'m.isLt)
            let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
            bne (rayEdgeCross qa qb q₁) (rayEdgeCross qa qb q₂)
          )).foldr bne false)) =
          (List.finRange polys.length).map (fun j => bne (fnD j) (fnC j)) := by
        apply List.map_congr_left
        intro j _
        dsimp only [fnD, fnC]
        rw [bne_foldr_map]
        congr 1
        apply List.map_congr_left
        intro m _
        exact hDef j m
      rw [h_split, ← bne_foldr_map (List.finRange polys.length) fnD fnC]
      have h_cob_zero : ((List.finRange polys.length).map fnC).foldr bne false = false := by
        have h_map_f : (List.finRange polys.length).map fnC =
            (List.finRange polys.length).map (fun _ => false) := by
          apply List.map_congr_left
          intro j _
          let P := polys[j.val]'j.isLt
          have h_inner_eq : ((List.finRange P.length).map (fun m =>
              let qa := projXY (P[m.val]'m.isLt)
              let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
              bne (f qa) (f qb))) =
              (List.range P.length).map (fun r =>
                bne (f (projXY (P.getD r 0))) (f (projXY (P.getD ((r + 1) % P.length) 0)))) := by
            apply List.ext_getElem (by simp)
            intro r hr₁ _
            have hr_lt : r < P.length := by simpa using hr₁
            have hr_mod : (r + 1) % P.length < P.length :=
              Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)
            simp [P, List.getD, List.getElem?_eq_getElem hr_lt, List.getElem?_eq_getElem hr_mod]
          dsimp only [fnC]
          change ((List.finRange P.length).map _).foldr bne false = false
          rw [h_inner_eq]
          exact cyclic_foldr_bne_zero P.length (fun r => f (projXY (P.getD r 0)))
        rw [h_map_f, foldr_bne_const_false]
      have h_def_one : ((List.finRange polys.length).map fnD).foldr bne false = true := by
        have h_map_d : (List.finRange polys.length).map fnD =
            (List.finRange polys.length).map (fun j => decide (j = i)) := by
          apply List.map_congr_left
          intro j _
          dsimp only [fnD]
          by_cases hj : j = i
          · subst hj
            have h_eq_m : ((List.finRange (polys[j.val]'j.isLt).length).map (fun m =>
                decide (j = j ∧ m.val = k.val))) =
                (List.finRange (polys[j.val]'j.isLt).length).map (fun m => decide (m = k)) := by
              apply List.map_congr_left
              intro m _
              exact decide_eq_decide.mpr ⟨fun h => Fin.ext h.2, fun h => ⟨rfl, congrArg Fin.val h⟩⟩
            rw [h_eq_m, finRange_foldr_single k]
            simp
          · have h_eq_m : ((List.finRange (polys[j.val]'j.isLt).length).map (fun m =>
                decide (j = i ∧ m.val = k.val))) =
                (List.finRange (polys[j.val]'j.isLt).length).map (fun _ => false) := by
              apply List.map_congr_left
              intro m _
              simp [hj]
            rw [h_eq_m, foldr_bne_const_false]
            simp [hj]
        rw [h_map_d]
        exact finRange_foldr_single i
      rw [h_def_one, h_cob_zero]
      rfl
    cases h1 : rayColor polys q₁ <;> cases h2 : rayColor polys q₂ <;>
      simp [h1, h2] at h_bne_one ⊢

  have edge_mem_linkEdges2D : ∀ (polys : List (List R3))
      (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
      let P := polys[j.val]'j.isLt
      (projXY (P[m.val]'m.isLt),
       projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∈
        linkEdges2D polys := by
    intro polys j m P
    unfold linkEdges2D
    rw [List.mem_flatMap]
    refine ⟨P, List.getElem_mem _, ?_⟩
    rw [polyEdges2D_eq_finRange]
    exact List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩

  
  
  
  have hConj1 : ∀ (polys : List (List R3)),
      (∀ P ∈ polys, 3 ≤ P.length) →
      (∀ pt : ℝ × ℝ, AvoidsLinkEdges2D polys pt →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ q : ℝ × ℝ, dist q pt < δ →
            AvoidsLinkEdges2D polys q ∧ rayColor polys q = rayColor polys pt) ∧
      (∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t)) →
        rayColor polys (γ 0) = rayColor polys (γ 1)) := by
    intro polys _
    have hBall : ∀ pt : ℝ × ℝ, AvoidsLinkEdges2D polys pt →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ q : ℝ × ℝ, dist q pt < δ →
            AvoidsLinkEdges2D polys q ∧ rayColor polys q = rayColor polys pt := by
      intro pt hAvoid
      obtain ⟨δ, hδ_pos, hδ⟩ := hClearList (linkEdges2D polys) pt hAvoid
      refine ⟨δ, hδ_pos, ?_⟩
      intro q hq
      refine ⟨fun e he => (hδ e he).1 q hq, ?_⟩
      rcases le_or_gt pt.2 q.2 with hqp | hqp
      · apply hZeroDefect polys q pt (fun _ => false)
        intro j m
        let P := polys[j.val]'j.isLt
        let qa := projXY (P[m.val]'m.isLt)
        let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
        obtain ⟨hd_seg, hd_a, hd_b⟩ := hδ (qa, qb) (edge_mem_linkEdges2D polys j m)
        have h_eq := (hBoxJump qa qb pt δ hδ_pos hd_seg hd_a hd_b q hq).1 hqp
        dsimp only
        rw [h_eq]
        cases rayEdgeCross qa qb pt <;> rfl
      · let isMR : ℝ × ℝ → Bool :=
          fun v => @decide (v.2 = pt.2 ∧ pt.1 + δ ≤ v.1) (Classical.propDecidable _)
        apply hZeroDefect polys q pt isMR
        intro j m
        let P := polys[j.val]'j.isLt
        let qa := projXY (P[m.val]'m.isLt)
        let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
        obtain ⟨hd_seg, hd_a, hd_b⟩ := hδ (qa, qb) (edge_mem_linkEdges2D polys j m)
        exact (hBoxJump qa qb pt δ hδ_pos hd_seg hd_a hd_b q hq).2 hqp
    refine ⟨hBall, ?_⟩
    intro γ hCont hAvoidPath
    let S : Set ℝ := Set.Icc (0 : ℝ) 1
    let g : ↥S → ℝ × ℝ := S.domRestrict γ
    have hg_cont : Continuous g := continuousOn_iff_continuous_domRestrict.mp hCont
    let F : ↥S → Bool := fun x => rayColor polys (g x)
    have hF_loc : IsLocallyConstant F := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := hBall (g x) (hAvoidPath x.val x.property)
      have h_nhds : g ⁻¹' Metric.ball (g x) δ ∈ nhds x :=
        hg_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g x) hδ_pos)
      filter_upwards [h_nhds] with y hy
      exact (hδ_ball (g y) hy).2
    have hPre : PreconnectedSpace ↥S := Subtype.preconnectedSpace isPreconnected_Icc
    exact @IsLocallyConstant.apply_eq_of_preconnectedSpace _ _ _ hPre F hF_loc
      ⟨0, by dsimp [S]; norm_num⟩ ⟨1, by dsimp [S]; norm_num⟩

  refine ⟨hConj1, ?_⟩

  
  
  
  have projXY_affine : ∀ (a b : ℝ) (u v : R3),
      projXY (a • u + b • v) = a • projXY u + b • projXY v := by
    intro a b u v
    ext <;> simp [projXY]

  have projXY_plCurve_unit : ∀ (Q : List R3) (hQ : Q.length ≠ 0)
      (r : Fin Q.length) (β : ℝ),
      β ∈ Set.Ico (0 : ℝ) 1 →
      (r.val : ℝ) + β ∈ Set.Ico (0 : ℝ) (Q.length : ℝ) ∧
      projXY (plCurve Q ((r.val : ℝ) + β)) =
        (1 - β) • projXY (Q[r.val]'r.isLt) +
        β • projXY (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
    intro Q hQ r β hβ
    have hβ0 : 0 ≤ β := hβ.1
    have hβ1 : β < 1 := hβ.2
    have hr_nonneg : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg r.val
    have hr1_le : (r.val : ℝ) + 1 ≤ (Q.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt r.isLt
    have hQ_pos : (0 : ℝ) < (Q.length : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    let t : ℝ := (r.val : ℝ) + β
    have ht_mem : t ∈ Set.Ico (0 : ℝ) (Q.length : ℝ) := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    refine ⟨ht_mem, ?_⟩
    have h_floor_div : Int.floor (t / (Q.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨div_nonneg ht_mem.1 (le_of_lt hQ_pos), by linarith [(div_lt_one hQ_pos).mpr ht_mem.2]⟩
    have h_s : t - (Q.length : ℝ) * (Int.floor (t / (Q.length : ℝ)) : ℝ) = t := by
      rw [h_floor_div]; ring
    have h_floor_t : Int.floor t = (r.val : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have h_toNat : (Int.floor t).toNat = r.val := by
      rw [h_floor_t, Int.toNat_natCast]
    unfold plCurve
    split_ifs with h_zero
    · exact False.elim (hQ h_zero)
    · dsimp only
      conv_lhs =>
        simp only [show (r.val : ℝ) + β = t from rfl, h_s, h_toNat, Nat.mod_eq_of_lt r.isLt]
      have h_sub : t - (r.val : ℝ) = β := by dsimp [t]; ring
      rw [h_sub, projXY_affine]

  have rayGermColor_eq_of_eventually : ∀ (polys : List (List R3)) (pStar v : ℝ × ℝ) (c : Bool),
      (∃ δ₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ₀,
        rayColor polys (pStar.1 + ε * v.1, pStar.2 + ε * v.2) = c) →
      rayGermColor polys pStar v = c := by
    intro polys pStar v c ⟨δ₀, hδ₀_pos, h_ev⟩
    unfold rayGermColor
    cases c
    · apply cdecide_false
      rintro ⟨δ', hδ'_pos, h_ev'⟩
      let ε : ℝ := min δ₀ δ' / 2
      have hε0 : 0 < ε := by dsimp [ε]; exact half_pos (lt_min hδ₀_pos hδ'_pos)
      have hε_δ₀ : ε < δ₀ := by
        dsimp [ε]; linarith [min_le_left δ₀ δ', lt_min hδ₀_pos hδ'_pos]
      have hε_δ' : ε < δ' := by
        dsimp [ε]; linarith [min_le_right δ₀ δ', lt_min hδ₀_pos hδ'_pos]
      have h_f := h_ev ε ⟨hε0, hε_δ₀⟩
      have h_t := h_ev' ε ⟨hε0, hε_δ'⟩
      rw [h_f] at h_t
      exact Bool.false_ne_true h_t
    · exact cdecide_true ⟨δ₀, hδ₀_pos, h_ev⟩

  intro polys hReg i k α hIso P qa qb pStar d v₁ v₂ hv₁ hv₂
  have hLen3 : ∀ Q ∈ polys, 3 ≤ Q.length := fun Q hQ => (hReg.1.2.1 Q hQ).1
  have hPath := (hConj1 polys hLen3).2
  have hα0 : 0 < α := hIso.1.1
  have hα1 : α < 1 := hIso.1.2

  have h_qa_ne_qb : qa ≠ qb :=
    (hReg.2.1 P (List.getElem_mem _) k).symm
  have hd_ne_zero : d ≠ 0 := sub_ne_zero.mpr h_qa_ne_qb.symm
  have h_qa_ne_pStar : qa ≠ pStar := by
    intro heq
    have h_sub : pStar - qa = α • d := by
      ext <;> dsimp [pStar, d] <;> ring
    rw [heq, sub_self] at h_sub
    exact smul_ne_zero (ne_of_gt hα0) hd_ne_zero h_sub.symm
  have h_qb_ne_pStar : qb ≠ pStar := by
    intro heq
    have h_sub : qb - pStar = (1 - α) • d := by
      ext <;> dsimp [pStar, d] <;> ring
    rw [← heq, sub_self] at h_sub
    exact smul_ne_zero (by linarith) hd_ne_zero h_sub.symm

  have h_seg_det_zero : ∀ w ∈ segment ℝ qa qb,
      d.1 * (w.2 - pStar.2) - d.2 * (w.1 - pStar.1) = 0 := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨β, _, rfl⟩
    dsimp [pStar, d]
    ring

  have h_mem_edges : ∀ e ∈ linkEdges2D polys,
      ∃ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
        let Pj := polys[j.val]'j.isLt
        e = (projXY (Pj[m.val]'m.isLt),
             projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro e he
    unfold linkEdges2D at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨Pj, hPj_mem, he_Pj⟩
    obtain ⟨j_val, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hPj_mem
    rw [polyEdges2D_eq_finRange] at he_Pj
    rcases List.mem_map.mp he_Pj with ⟨m, _, rfl⟩
    exact ⟨⟨j_val, hj_lt⟩, m, rfl⟩

  have h_other_disj : ∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
      ¬ (j = i ∧ m.val = k.val) →
      let Pj := polys[j.val]'j.isLt
      pStar ∉ segment ℝ (projXY (Pj[m.val]'m.isLt))
        (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro j m hne_jm Pj hp_mem
    have hPj_ne : Pj.length ≠ 0 := by
      have h3 := hLen3 Pj (List.getElem_mem _)
      omega
    rw [segment_eq_image] at hp_mem
    rcases hp_mem with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
    dsimp only at hβ_eq
    rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
    · obtain ⟨hs_mem, hs_eq⟩ := projXY_plCurve_unit Pj hPj_ne m β ⟨hβ0, hβ_lt⟩
      rw [hβ_eq] at hs_eq
      obtain ⟨hj_eq, hs_val⟩ := hIso.2 j ((m.val : ℝ) + β) hs_mem hs_eq
      have hfl1 : Int.floor ((m.val : ℝ) + β) = (m.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      have hfl2 : Int.floor ((k.val : ℝ) + α) = (k.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      rw [hs_val, hfl2] at hfl1
      have hmk_eq : m.val = k.val := by exact_mod_cast hfl1.symm
      exact hne_jm ⟨hj_eq, hmk_eq⟩
    · let m' : Fin Pj.length := ⟨(m.val + 1) % Pj.length, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      obtain ⟨_, hs_eq⟩ := projXY_plCurve_unit Pj hPj_ne m' 0 ⟨le_rfl, zero_lt_one⟩
      have hp_eq : projXY (Pj[m'.val]'m'.isLt) = pStar := by
        simpa [m'] using hβ_eq
      have hs_eq' : projXY (plCurve Pj (m'.val : ℝ)) = pStar := by
        simpa [hp_eq] using hs_eq
      obtain ⟨_, hs_val⟩ := hIso.2 j (m'.val : ℝ) ⟨Nat.cast_nonneg m'.val, Nat.cast_lt.mpr m'.isLt⟩ hs_eq'
      have hfl1 : Int.floor (m'.val : ℝ) = (m'.val : ℤ) := Int.floor_natCast m'.val
      have hfl2 : Int.floor ((k.val : ℝ) + α) = (k.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      rw [hs_val, hfl2] at hfl1
      have hm'_eq : (m'.val : ℝ) = (k.val : ℝ) := by exact_mod_cast hfl1.symm
      linarith

  let otherEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (List.finRange polys.length).flatMap (fun j =>
      let Pj := polys[j.val]'j.isLt
      (List.finRange Pj.length).filterMap (fun m =>
        if j = i ∧ m.val = k.val then none
        else some (projXY (Pj[m.val]'m.isLt),
                   projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))))))

  have h_other_avoid : ∀ e ∈ otherEdges, pStar ∉ segment ℝ e.1 e.2 := by
    intro e he
    dsimp [otherEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨j, _, he_j⟩
    rw [List.mem_filterMap] at he_j
    rcases he_j with ⟨m, _, hm_eq⟩
    split_ifs at hm_eq with hjm
    revert hm_eq; intro hm_eq
    injection hm_eq with h_pair
    rw [← h_pair]
    exact h_other_disj j m hjm

  have mem_otherEdges : ∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
      ¬ (j = i ∧ m.val = k.val) →
      let Pj := polys[j.val]'j.isLt
      (projXY (Pj[m.val]'m.isLt),
       projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∈ otherEdges := by
    intro j m hjm Pj
    dsimp [otherEdges]
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨m, List.mem_finRange m, by simp [hjm, Pj]⟩

  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hClearList otherEdges pStar h_other_avoid
  let ya_gap : ℝ := if qa.2 = pStar.2 then 1 else |qa.2 - pStar.2|
  let yb_gap : ℝ := if qb.2 = pStar.2 then 1 else |qb.2 - pStar.2|
  have hya_pos : 0 < ya_gap := by
    dsimp [ya_gap]; split_ifs with h
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  have hyb_pos : 0 < yb_gap := by
    dsimp [yb_gap]; split_ifs with h
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  let δ : ℝ := min δ₀ (min (dist qa pStar) (min (dist qb pStar) (min ya_gap yb_gap)))
  have hδ_pos : 0 < δ :=
    lt_min hδ₀_pos (lt_min (dist_pos.mpr h_qa_ne_pStar)
      (lt_min (dist_pos.mpr h_qb_ne_pStar) (lt_min hya_pos hyb_pos)))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_qa : δ ≤ dist qa pStar := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_qb : δ ≤ dist qb pStar :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))

  let side : ℝ × ℝ → ℝ := fun q => d.1 * (q.2 - pStar.2) - d.2 * (q.1 - pStar.1)

  have hAvoidBox : ∀ q : ℝ × ℝ, dist q pStar < δ → side q ≠ 0 → AvoidsLinkEdges2D polys q := by
    intro q hq hside e he hq_mem
    obtain ⟨j, m, rfl⟩ := h_mem_edges e he
    by_cases hjm : j = i ∧ m.val = k.val
    · rcases hjm with ⟨rfl, hmk⟩
      have hm_eq : m = k := Fin.ext hmk
      subst hm_eq
      exact hside (h_seg_det_zero q hq_mem)
    · exact (hδ₀ _ (mem_otherEdges j m hjm)).1 q (lt_of_lt_of_le hq hδ_le_δ₀) hq_mem

  have hSameSideConst : ∀ a b : ℝ × ℝ,
      dist a pStar < δ → dist b pStar < δ →
      ((0 < side a ∧ 0 < side b) ∨ (side a < 0 ∧ side b < 0)) →
      rayColor polys a = rayColor polys b := by
    intro a b ha hb h_signs
    let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • a + t • b
    have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
    have hγ_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have h_in_ball : γ t ∈ Metric.ball pStar δ :=
        (convex_ball pStar δ) ha hb (by linarith) ht0 (by ring)
      have h_side_eq : side (γ t) = (1 - t) * side a + t * side b := by
        dsimp [γ, side]; ring
      have h_side_ne : side (γ t) ≠ 0 := by
        rw [h_side_eq]
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · rcases h_signs with ⟨hsa, _⟩ | ⟨hsa, _⟩
          · exact ne_of_gt (by linarith)
          · exact ne_of_lt (by linarith)
        · rcases h_signs with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
          · exact ne_of_gt (by linarith [mul_nonneg (show 0 ≤ 1 - t by linarith) (le_of_lt hsa), mul_pos ht_pos hsb])
          · exact ne_of_lt (by linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - t by linarith) (le_of_lt hsa), mul_neg_of_pos_of_neg ht_pos hsb])
      exact hAvoidBox (γ t) h_in_ball h_side_ne
    have h_eq := hPath γ hγ_cont hγ_avoid
    have h0 : γ 0 = a := by simp [γ]
    have h1 : γ 1 = b := by simp [γ]
    rw [h0, h1] at h_eq
    exact h_eq

  have hWitnessPair : ∃ qPos qNeg : ℝ × ℝ,
      dist qPos pStar < δ ∧ 0 < side qPos ∧
      dist qNeg pStar < δ ∧ side qNeg < 0 ∧
      rayColor polys qPos = !rayColor polys qNeg := by
    by_cases h_horiz : qa.2 = qb.2
    · 
      have hp2_qa : pStar.2 = qa.2 := by
        change (1 - α) * qa.2 + α * qb.2 = qa.2
        rw [← h_horiz]; ring
      have hp2_qb : qb.2 = pStar.2 := by rw [← h_horiz, hp2_qa]
      have hd2_zero : d.2 = 0 := by dsimp [d]; linarith
      have h_qa1_ne_qb1 : qa.1 ≠ qb.1 := by
        intro hx; exact h_qa_ne_qb (Prod.ext hx h_horiz)
      have hd1_ne : d.1 ≠ 0 := sub_ne_zero.mpr h_qa1_ne_qb1.symm
      let qT : ℝ × ℝ := (pStar.1, pStar.2 + δ / 2)
      let qB : ℝ × ℝ := (pStar.1, pStar.2 - δ / 2)
      have hqT_dist : dist qT pStar < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [qT]
        have h_abs : |pStar.2 + δ / 2 - pStar.2| = δ / 2 := by
          rw [show pStar.2 + δ / 2 - pStar.2 = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
        rw [sub_self, abs_zero, h_abs]
        exact max_lt hδ_pos (half_lt_self hδ_pos)
      have hqB_dist : dist qB pStar < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [qB]
        have h_abs : |pStar.2 - δ / 2 - pStar.2| = δ / 2 := by
          rw [show pStar.2 - δ / 2 - pStar.2 = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ_pos)]
        rw [sub_self, abs_zero, h_abs]
        exact max_lt hδ_pos (half_lt_self hδ_pos)
      let isMR : ℝ × ℝ → Bool :=
        fun v => @decide (v.2 = pStar.2 ∧ pStar.1 + δ ≤ v.1) (Classical.propDecidable _)
      have h_qa_abs : δ ≤ |qa.1 - pStar.1| := by
        have hdist : dist qa pStar = |qa.1 - pStar.1| := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp2_qa, sub_self, abs_zero]
          exact max_eq_left (abs_nonneg _)
        linarith
      have h_qb_abs : δ ≤ |qb.1 - pStar.1| := by
        have hdist : dist qb pStar = |qb.1 - pStar.1| := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp2_qb, sub_self, abs_zero]
          exact max_eq_left (abs_nonneg _)
        linarith
      have h_qa_diff : qa.1 - pStar.1 = -α * (qb.1 - qa.1) := by
        change qa.1 - ((1 - α) * qa.1 + α * qb.1) = -α * (qb.1 - qa.1); ring
      have h_qb_diff : qb.1 - pStar.1 = (1 - α) * (qb.1 - qa.1) := by
        change qb.1 - ((1 - α) * qa.1 + α * qb.1) = (1 - α) * (qb.1 - qa.1); ring
      have h_mr_opp : bne (isMR qa) (isMR qb) = true := by
        rcases lt_or_gt_of_ne h_qa1_ne_qb1 with hlt | hgt
        · have h1 : qa.1 - pStar.1 < 0 := by rw [h_qa_diff]; nlinarith
          have h2 : 0 < qb.1 - pStar.1 := by rw [h_qb_diff]; nlinarith
          rw [abs_of_neg h1] at h_qa_abs
          rw [abs_of_pos h2] at h_qb_abs
          have hma : isMR qa = false := cdecide_false (by intro h; linarith [h.2])
          have hmb : isMR qb = true := cdecide_true ⟨hp2_qb, by linarith⟩
          rw [hma, hmb]; rfl
        · have h1 : 0 < qa.1 - pStar.1 := by rw [h_qa_diff]; nlinarith
          have h2 : qb.1 - pStar.1 < 0 := by rw [h_qb_diff]; nlinarith
          rw [abs_of_pos h1] at h_qa_abs
          rw [abs_of_neg h2] at h_qb_abs
          have hma : isMR qa = true := cdecide_true ⟨hp2_qa.symm, by linarith⟩
          have hmb : isMR qb = false := cdecide_false (by intro h; linarith [h.2])
          rw [hma, hmb]; rfl
      have h_flip_TB : rayColor polys qT = !rayColor polys qB := by
        apply hSingleDefect polys i k qT qB isMR
        intro j m
        by_cases hjm : j = i ∧ m.val = k.val
        · have hdec : decide (j = i ∧ m.val = k.val) = true := decide_eq_true hjm
          dsimp only
          rw [hdec]
          rcases hjm with ⟨rfl, hmk⟩
          have hm_eq : m = k := Fin.ext hmk
          subst hm_eq
          have hcT : rayEdgeCross qa qb qT = false := by
            unfold rayEdgeCross; apply cdecide_false
            rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> linarith
          have hcB : rayEdgeCross qa qb qB = false := by
            unfold rayEdgeCross; apply cdecide_false
            rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> linarith
          change bne (rayEdgeCross qa qb qT) (rayEdgeCross qa qb qB) =
            bne true (bne (isMR qa) (isMR qb))
          rw [hcT, hcB, h_mr_opp]
          rfl
        · have hdec : decide (j = i ∧ m.val = k.val) = false := decide_eq_false hjm
          let Pj := polys[j.val]'j.isLt
          let qa' := projXY (Pj[m.val]'m.isLt)
          let qb' := projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
          obtain ⟨hd_seg, hd_a, hd_b⟩ := hδ₀ (qa', qb') (mem_otherEdges j m hjm)
          have hd_seg' : ∀ r : ℝ × ℝ, dist r pStar < δ → r ∉ segment ℝ qa' qb' :=
            fun r hr => hd_seg r (lt_of_lt_of_le hr hδ_le_δ₀)
          have hd_a' : qa'.2 ≠ pStar.2 → δ ≤ |qa'.2 - pStar.2| :=
            fun h => le_trans hδ_le_δ₀ (hd_a h)
          have hd_b' : qb'.2 ≠ pStar.2 → δ ≤ |qb'.2 - pStar.2| :=
            fun h => le_trans hδ_le_δ₀ (hd_b h)
          have hT_eq : rayEdgeCross qa' qb' qT = rayEdgeCross qa' qb' pStar :=
            (hBoxJump qa' qb' pStar δ hδ_pos hd_seg' hd_a' hd_b' qT hqT_dist).1
              (by dsimp [qT]; linarith)
          have hB_bne : bne (rayEdgeCross qa' qb' qB) (rayEdgeCross qa' qb' pStar) =
              bne (isMR qa') (isMR qb') :=
            (hBoxJump qa' qb' pStar δ hδ_pos hd_seg' hd_a' hd_b' qB hqB_dist).2
              (by dsimp [qB]; linarith)
          dsimp only
          rw [hdec]
          change bne (rayEdgeCross qa' qb' qT) (rayEdgeCross qa' qb' qB) =
            bne false (bne (isMR qa') (isMR qb'))
          rw [hT_eq, bne_comm_bool (rayEdgeCross qa' qb' pStar), hB_bne]
          cases bne (isMR qa') (isMR qb') <;> rfl
      have h_side_T : side qT = d.1 * (δ / 2) := by dsimp [side, qT]; rw [hd2_zero]; ring
      have h_side_B : side qB = -d.1 * (δ / 2) := by dsimp [side, qB]; rw [hd2_zero]; ring
      rcases lt_or_gt_of_ne hd1_ne with hd1_neg | hd1_pos
      · refine ⟨qB, qT, hqB_dist, by rw [h_side_B]; nlinarith,
          hqT_dist, by rw [h_side_T]; nlinarith, ?_⟩
        rw [h_flip_TB]; simp
      · exact ⟨qT, qB, hqT_dist, by rw [h_side_T]; nlinarith,
          hqB_dist, by rw [h_side_B]; nlinarith, h_flip_TB⟩
    · 
      have hd2_ne : d.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h_horiz)
      let qL : ℝ × ℝ := (pStar.1 - δ / 2, pStar.2)
      let qR : ℝ × ℝ := (pStar.1 + δ / 2, pStar.2)
      have hqL_dist : dist qL pStar < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [qL]
        have h_abs : |pStar.1 - δ / 2 - pStar.1| = δ / 2 := by
          rw [show pStar.1 - δ / 2 - pStar.1 = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ_pos)]
        rw [h_abs, sub_self, abs_zero]
        exact max_lt (half_lt_self hδ_pos) hδ_pos
      have hqR_dist : dist qR pStar < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [qR]
        have h_abs : |pStar.1 + δ / 2 - pStar.1| = δ / 2 := by
          rw [show pStar.1 + δ / 2 - pStar.1 = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
        rw [h_abs, sub_self, abs_zero]
        exact max_lt (half_lt_self hδ_pos) hδ_pos
      have h_flip_LR : rayColor polys qL = !rayColor polys qR := by
        apply hSingleDefect polys i k qL qR (fun _ => false)
        intro j m
        by_cases hjm : j = i ∧ m.val = k.val
        · have hdec : decide (j = i ∧ m.val = k.val) = true := decide_eq_true hjm
          dsimp only
          rw [hdec]
          rcases hjm with ⟨rfl, hmk⟩
          have hm_eq : m = k := Fin.ext hmk
          subst hm_eq
          obtain ⟨hcL, hcR⟩ := hHorizNudge qa qb α (δ / 2) hIso.1 h_horiz (half_pos hδ_pos)
          change bne (rayEdgeCross qa qb qL) (rayEdgeCross qa qb qR) =
            bne true (bne false false)
          rw [hcL, hcR]
          rfl
        · have hdec : decide (j = i ∧ m.val = k.val) = false := decide_eq_false hjm
          let Pj := polys[j.val]'j.isLt
          let qa' := projXY (Pj[m.val]'m.isLt)
          let qb' := projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
          obtain ⟨hd_seg, hd_a, hd_b⟩ := hδ₀ (qa', qb') (mem_otherEdges j m hjm)
          have hd_seg' : ∀ r : ℝ × ℝ, dist r pStar < δ → r ∉ segment ℝ qa' qb' :=
            fun r hr => hd_seg r (lt_of_lt_of_le hr hδ_le_δ₀)
          have hd_a' : qa'.2 ≠ pStar.2 → δ ≤ |qa'.2 - pStar.2| :=
            fun h => le_trans hδ_le_δ₀ (hd_a h)
          have hd_b' : qb'.2 ≠ pStar.2 → δ ≤ |qb'.2 - pStar.2| :=
            fun h => le_trans hδ_le_δ₀ (hd_b h)
          have hL_eq : rayEdgeCross qa' qb' qL = rayEdgeCross qa' qb' pStar :=
            (hBoxJump qa' qb' pStar δ hδ_pos hd_seg' hd_a' hd_b' qL hqL_dist).1 le_rfl
          have hR_eq : rayEdgeCross qa' qb' qR = rayEdgeCross qa' qb' pStar :=
            (hBoxJump qa' qb' pStar δ hδ_pos hd_seg' hd_a' hd_b' qR hqR_dist).1 le_rfl
          dsimp only
          rw [hdec]
          change bne (rayEdgeCross qa' qb' qL) (rayEdgeCross qa' qb' qR) =
            bne false (bne false false)
          rw [hL_eq, hR_eq]
          cases rayEdgeCross qa' qb' pStar <;> rfl
      have h_side_L : side qL = d.2 * (δ / 2) := by dsimp [side, qL]; ring
      have h_side_R : side qR = -d.2 * (δ / 2) := by dsimp [side, qR]; ring
      rcases lt_or_gt_of_ne hd2_ne with hd2_neg | hd2_pos
      · refine ⟨qR, qL, hqR_dist, by rw [h_side_R]; nlinarith,
          hqL_dist, by rw [h_side_L]; nlinarith, ?_⟩
        rw [h_flip_LR]; simp
      · exact ⟨qL, qR, hqL_dist, by rw [h_side_L]; nlinarith,
          hqR_dist, by rw [h_side_R]; nlinarith, h_flip_LR⟩

  obtain ⟨qPos, qNeg, hqPos_dist, hqPos_side, hqNeg_dist, hqNeg_side, hqPos_flip⟩ := hWitnessPair

  have hRayStepDist : ∀ (v : ℝ × ℝ) (ε : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) (δ / (‖v‖ + 1)) →
      dist (pStar.1 + ε * v.1, pStar.2 + ε * v.2) pStar < δ ∧
      side (pStar.1 + ε * v.1, pStar.2 + ε * v.2) = ε * (d.1 * v.2 - d.2 * v.1) := by
    intro v ε ⟨hε_pos, hε_lt⟩
    have h_denom_pos : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
    have h_mul_lt : ε * (‖v‖ + 1) < δ := (lt_div_iff₀ h_denom_pos).mp hε_lt
    have h_pt_eq : (pStar.1 + ε * v.1, pStar.2 + ε * v.2) = pStar + ε • v := by
      ext <;> simp [smul_eq_mul]
    refine ⟨?_, by dsimp [side]; ring⟩
    rw [h_pt_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε_pos]
    nlinarith [norm_nonneg v]

  have hGerm₁ : rayGermColor polys pStar v₁ = rayColor polys qPos := by
    apply rayGermColor_eq_of_eventually
    refine ⟨δ / (‖v₁‖ + 1), div_pos hδ_pos (by linarith [norm_nonneg v₁]), ?_⟩
    intro ε hε
    obtain ⟨h_dist, h_side⟩ := hRayStepDist v₁ ε hε
    exact hSameSideConst _ qPos h_dist hqPos_dist
      (Or.inl ⟨by rw [h_side]; exact mul_pos hε.1 hv₁, hqPos_side⟩)

  have hGerm₂ : rayGermColor polys pStar v₂ = rayColor polys qNeg := by
    apply rayGermColor_eq_of_eventually
    refine ⟨δ / (‖v₂‖ + 1), div_pos hδ_pos (by linarith [norm_nonneg v₂]), ?_⟩
    intro ε hε
    obtain ⟨h_dist, h_side⟩ := hRayStepDist v₂ ε hε
    exact hSameSideConst _ qNeg h_dist hqNeg_dist
      (Or.inr ⟨by rw [h_side]; exact mul_neg_of_pos_of_neg hε.1 hv₂, hqNeg_side⟩)

  rw [hGerm₁, hGerm₂, hqPos_flip]

