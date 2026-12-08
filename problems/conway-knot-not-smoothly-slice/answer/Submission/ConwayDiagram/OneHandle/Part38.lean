import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part36
import Submission.ConwayDiagram.OneHandle.Part37

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem bicollared_annulus_cap_sphere_enclosure (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (m : ℕ) (hm : 1 ≤ m)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (α_m α_m_inv : R3 → R3)
    (hα :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let R_m : ℝ := (4 * m : ℝ)
      let C_ann : Set R3 := oneHandleAnnCollarDom c₁ δ_x R_m (1 / 8)
      IsPLHomeoOn C_ann (α_m '' C_ann) α_m α_m_inv ∧
      α_m '' C_ann ⊆ h_tilde '' {x : R3 | |x 0| ≤ c₁ + δ_x ∧
        R_m - 1 / 2 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < R_m + 1 / 2} ∧
      α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ⊆
        h_tilde '' {x : R3 | |x 0| ≤ c₁ ∧
          R_m - 1 / 32 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < R_m + 1 / 32} ∧
      (∀ x ∈ C_ann, c₁ - δ_x ≤ |x 0| → α_m x = h_tilde x) ∧
      (∀ x ∈ C_ann, |x 0| < c₁ - δ_x → |h_tilde_inv (α_m x) 0| < c₁ - δ_x) ∧
      (∀ x ∈ C_ann, |h_tilde_inv (α_m x) 0 - x 0| ≤ 2 ∧
        |h_tilde_inv (α_m x) 1 - x 1| ≤ 1 / 4 ∧
        |h_tilde_inv (α_m x) 2 - x 2| ≤ 1 / 4)) :
    ∃ (B_m : Set R3) (cells_Bm : List PolyCell3),
      IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv :=
by
  classical
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let R_m : ℝ := (4 * m : ℝ)
  have hc₁_eq : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hδx_eq : δ_x = η / 16 := rfl
  let C_ann : Set R3 := oneHandleAnnCollarDom c₁ δ_x R_m (1 / 8)
  let S_m : Set R3 :=
    α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ∪
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) ≤ R_m}
  let Φ_scale_inv : R3 → R3 := senc_phiScaleInv c₁ δ_x R_m

  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hδx_lt_c1 : δ_x < c₁ := by dsimp [δ_x, c₁]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hc1_sub_pos : 0 < c₁ - δ_x := by dsimp [c₁, δ_x]; linarith
  have h18_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have h18_lt_Rm : (1 / 8 : ℝ) < R_m := by linarith

  obtain ⟨hPL_Cann, hα_sub_Cann, hα_sub_core, hα_col, hα_guard_dx, hα_drift⟩ := hα

  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ y ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv y) = y := by
    rintro y ⟨x, _, rfl⟩
    rw [hLeft_ht]

  
  obtain ⟨_hPL_scale, hScale_iff, b_two, hPA_two, hPA_out, hInj_two, hb_bdry, hb_on_Cann, hb_on_ht⟩ :=
    two_sided_annulus_cap_sphere_collar _hTK η hη h_tilde h_tilde_inv m hm hLeft_ht hPA_ht
      α_m α_m_inv ⟨hPL_Cann, hα_sub_Cann, hα_sub_core, hα_col, hα_guard_dx, hα_drift⟩

  have hBdry_sub_Kshell : plCubeBdry 1 ⊆ closedCube3 (9 / 8) \ openCube3 (7 / 8) := by
    intro u ⟨hu_cl, hu_not_op⟩
    refine ⟨fun i => le_trans (hu_cl i) (by norm_num), fun hu_78 => hu_not_op ?_⟩
    intro i; exact lt_trans (hu_78 i) (by norm_num)

  obtain ⟨K_sph, hSphere_K, hSurf_K⟩ :=
    (collar_boundary_triangulation_and_cone_matching.2 b_two hPA_out
      (hInj_two.mono hBdry_sub_Kshell)).1
  have hConf_K : IsConformingTriList K_sph := hSphere_K.1
  have hMan_K : PolySphereManifoldSpec K_sph :=
    poly_sphere_connected_and_vertex_links K_sph hSphere_K
  have hSurf_Sm : surfCarrier K_sph = S_m := hSurf_K.trans hb_bdry
  have hb_surf : b_two '' plCubeBdry 1 = surfCarrier K_sph := hSurf_K.symm

  have hLoc : senc_LocalRayParityToolkitProp := generic_ray_tet_and_subdiv_parity
  obtain ⟨Ω_par, _hΩ_ray, hOpen0, hOpen1, hExt0, hJump, hNull0⟩ :=
    poly_sphere_ray_parity_invariance_and_nullhomotopy hLoc K_sph hConf_K hMan_K

  let B_m : Set R3 := surfCarrier K_sph ∪ {y : R3 | y ∉ surfCarrier K_sph ∧ Ω_par y = 1}
  let O_in : Set R3 := b_two '' (openCube3 1 \ closedCube3 (7 / 8))
  let O_out : Set R3 := b_two '' (openCube3 (9 / 8) \ closedCube3 1)

  obtain ⟨hComp_Bm, hInt_Bm, hCompl_Bm, hBdry_Bm, _hReg_Bm, hDichot, cells_Bm, hPart_Bm⟩ :=
    bicollar_parity_ball_and_chamber_partition _hTK K_sph hConf_K b_two hPA_two hInj_two
      hb_surf Ω_par hOpen0 hOpen1 hExt0 hJump

  have hOpen_Bm_compl : IsOpen B_mᶜ := by
    rw [hCompl_Bm]; exact hOpen0
  have hSurf_sub_Bm : surfCarrier K_sph ⊆ B_m := Set.subset_union_left
  have hSm_sub_Bm : S_m ⊆ B_m := hSurf_Sm ▸ hSurf_sub_Bm
  have hBm_eq_surf_or_int : ∀ y ∈ B_m, y ∈ surfCarrier K_sph ∨ y ∈ interior B_m := by
    intro y hy
    rcases hy with hS | h1
    · exact Or.inl hS
    · right; rw [hInt_Bm]; exact h1
  have hNotSurf_union : (surfCarrier K_sph)ᶜ ⊆ B_mᶜ ∪ interior B_m := by
    intro y hy_not_surf
    by_cases hyB : y ∈ B_m
    · rcases hBm_eq_surf_or_int y hyB with hS | hI
      · exact False.elim (hy_not_surf hS)
      · exact Or.inr hI
    · exact Or.inl hyB
  have hDisj_compl_int : Disjoint B_mᶜ (interior B_m) := by
    rw [Set.disjoint_left]
    intro y hy_c hy_i
    exact hy_c (interior_subset hy_i)

  
  have hInv_coord0 : ∀ x : R3, (Φ_scale_inv x) 0 = senc_sScale1DInv c₁ δ_x (x 0) :=
    fun _ => rfl
  have hInv_coord1 : ∀ x : R3, (Φ_scale_inv x) 1 = senc_sScale1DInv R_m (1 / 8) (x 1) :=
    fun _ => rfl
  have hInv_coord2 : ∀ x : R3, (Φ_scale_inv x) 2 = senc_sScale1DInv R_m (1 / 8) (x 2) :=
    fun _ => rfl

  have hInv_in_Kshell : ∀ x : R3,
      |x 0| ≤ c₁ + δ_x → max (|x 1|) (|x 2|) ≤ R_m + 1 / 8 →
      (c₁ - δ_x ≤ |x 0| ∨ R_m - 1 / 8 ≤ max (|x 1|) (|x 2|)) →
      Φ_scale_inv x ∈ closedCube3 (9 / 8) \ openCube3 (7 / 8) := by
    intro x hx0 hxr hlo
    have h0 := hScale_iff c₁ δ_x (x 0) hδx_pos hδx_lt_c1
    have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
    have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
    rcases max_le_iff.mp hxr with ⟨hx1_hi, hx2_hi⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change |senc_sScale1DInv c₁ δ_x (x 0)| ≤ 9 / 8; exact h0.2.2.2.2.1.mpr hx0
      · change |senc_sScale1DInv R_m (1 / 8) (x 1)| ≤ 9 / 8; exact h1.2.2.2.2.1.mpr hx1_hi
      · change |senc_sScale1DInv R_m (1 / 8) (x 2)| ≤ 9 / 8; exact h2.2.2.2.2.1.mpr hx2_hi
    · intro hop
      have hop0 : |senc_sScale1DInv c₁ δ_x (x 0)| < 7 / 8 := by simpa [hInv_coord0] using hop 0
      have hop1 : |senc_sScale1DInv R_m (1 / 8) (x 1)| < 7 / 8 := by simpa [hInv_coord1] using hop 1
      have hop2 : |senc_sScale1DInv R_m (1 / 8) (x 2)| < 7 / 8 := by simpa [hInv_coord2] using hop 2
      have hx0_lt := h0.2.1.mp hop0
      have hx1_lt := h1.2.1.mp hop1
      have hx2_lt := h2.2.1.mp hop2
      rcases hlo with h0_ge | hr_ge
      · linarith
      · linarith [max_lt hx1_lt hx2_lt]

  have hInv_in_Oin : ∀ x : R3,
      |x 0| < c₁ → max (|x 1|) (|x 2|) < R_m →
      (c₁ - δ_x < |x 0| ∨ R_m - 1 / 8 < max (|x 1|) (|x 2|)) →
      Φ_scale_inv x ∈ openCube3 1 \ closedCube3 (7 / 8) := by
    intro x hx0 hxr hlo
    have h0 := hScale_iff c₁ δ_x (x 0) hδx_pos hδx_lt_c1
    have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
    have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
    have hx1_lt : |x 1| < R_m := lt_of_le_of_lt (le_max_left _ _) hxr
    have hx2_lt : |x 2| < R_m := lt_of_le_of_lt (le_max_right _ _) hxr
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change |senc_sScale1DInv c₁ δ_x (x 0)| < 1; exact h0.2.2.2.1.mpr hx0
      · change |senc_sScale1DInv R_m (1 / 8) (x 1)| < 1; exact h1.2.2.2.1.mpr hx1_lt
      · change |senc_sScale1DInv R_m (1 / 8) (x 2)| < 1; exact h2.2.2.2.1.mpr hx2_lt
    · intro hcl
      have hcl0 : |senc_sScale1DInv c₁ δ_x (x 0)| ≤ 7 / 8 := by simpa [hInv_coord0] using hcl 0
      have hcl1 : |senc_sScale1DInv R_m (1 / 8) (x 1)| ≤ 7 / 8 := by simpa [hInv_coord1] using hcl 1
      have hcl2 : |senc_sScale1DInv R_m (1 / 8) (x 2)| ≤ 7 / 8 := by simpa [hInv_coord2] using hcl 2
      have hx0_le := h0.1.mp hcl0
      have hx1_le := h1.1.mp hcl1
      have hx2_le := h2.1.mp hcl2
      rcases hlo with h0_gt | hr_gt
      · linarith
      · linarith [max_le hx1_le hx2_le]

  have hInv_in_Oout : ∀ x : R3,
      |x 0| < c₁ + δ_x → max (|x 1|) (|x 2|) < R_m + 1 / 8 →
      (c₁ < |x 0| ∨ R_m < max (|x 1|) (|x 2|)) →
      Φ_scale_inv x ∈ openCube3 (9 / 8) \ closedCube3 1 := by
    intro x hx0 hxr hgt
    have h0 := hScale_iff c₁ δ_x (x 0) hδx_pos hδx_lt_c1
    have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
    have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
    have hx1_lt : |x 1| < R_m + 1 / 8 := lt_of_le_of_lt (le_max_left _ _) hxr
    have hx2_lt : |x 2| < R_m + 1 / 8 := lt_of_le_of_lt (le_max_right _ _) hxr
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change |senc_sScale1DInv c₁ δ_x (x 0)| < 9 / 8; exact h0.2.2.2.2.2.mpr hx0
      · change |senc_sScale1DInv R_m (1 / 8) (x 1)| < 9 / 8; exact h1.2.2.2.2.2.mpr hx1_lt
      · change |senc_sScale1DInv R_m (1 / 8) (x 2)| < 9 / 8; exact h2.2.2.2.2.2.mpr hx2_lt
    · intro hcl
      have hcl0 : |senc_sScale1DInv c₁ δ_x (x 0)| ≤ 1 := by simpa [hInv_coord0] using hcl 0
      have hcl1 : |senc_sScale1DInv R_m (1 / 8) (x 1)| ≤ 1 := by simpa [hInv_coord1] using hcl 1
      have hcl2 : |senc_sScale1DInv R_m (1 / 8) (x 2)| ≤ 1 := by simpa [hInv_coord2] using hcl 2
      have hx0_le := h0.2.2.1.mp hcl0
      have hx1_le := h1.2.2.1.mp hcl1
      have hx2_le := h2.2.2.1.mp hcl2
      rcases hgt with h0_gt | hr_gt
      · linarith
      · linarith [max_le hx1_le hx2_le]

  
  have hSm_u_bounds : S_m ⊆ h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ max (|u 1|) (|u 2|) < R_m + 1 / 32} := by
    rintro z (hz_ann | ⟨u, ⟨hu0, hur⟩, rfl⟩)
    · rcases hα_sub_core hz_ann with ⟨u, ⟨hu0, _, hur2⟩, rfl⟩
      exact ⟨u, ⟨hu0, hur2⟩, rfl⟩
    · exact ⟨u, ⟨le_of_eq hu0, by linarith⟩, rfl⟩

  have hSurf_sub_univ : surfCarrier K_sph ⊆ h_tilde '' Set.univ := by
    rw [hSurf_Sm]
    exact Set.Subset.trans hSm_u_bounds (Set.image_mono (Set.subset_univ _))

  have hBm_sub_univ : B_m ⊆ h_tilde '' Set.univ := by
    intro y hyB
    by_contra hy_not
    let H_con : ℝ × R3 → R3 := fun p => h_tilde ((1 - p.1) • h_tilde_inv p.2)
    let W_con : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ surfCarrier K_sph
    have hMaps_snd : Set.MapsTo Prod.snd W_con (h_tilde '' Set.univ) :=
      fun p hp => hSurf_sub_univ hp.2
    have hCont_inv_snd : ContinuousOn (fun p : ℝ × R3 => h_tilde_inv p.2) W_con :=
      hCont_inv.comp continuous_snd.continuousOn hMaps_snd
    have hCont_H : ContinuousOn H_con W_con :=
      hCont_ht.comp_continuousOn
        (((continuous_const.sub continuous_fst).continuousOn).smul hCont_inv_snd)
    have hAvoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ surfCarrier K_sph, H_con (s, z) ≠ y := by
      intro s _ z _ hEq
      exact hy_not ⟨(1 - s) • h_tilde_inv z, Set.mem_univ _, hEq⟩
    have hH0 : ∀ z ∈ surfCarrier K_sph, H_con (0, z) = z := by
      intro z hz
      change h_tilde ((1 - (0 : ℝ)) • h_tilde_inv z) = z
      rw [sub_zero, one_smul]
      exact hRight_ht z (hSurf_sub_univ hz)
    have hH1 : ∀ z ∈ surfCarrier K_sph, H_con (1, z) = h_tilde 0 := by
      intro z _
      change h_tilde ((1 - (1 : ℝ)) • h_tilde_inv z) = h_tilde 0
      rw [sub_self, zero_smul]
    obtain ⟨hy_not_surf, hΩ0⟩ := hNull0 y (h_tilde 0) H_con hCont_H hAvoid hH0 hH1
    have hy_compl : y ∈ B_mᶜ := by
      rw [hCompl_Bm]; exact ⟨hy_not_surf, hΩ0⟩
    exact hy_compl hyB

  
  let U_ext : Set R3 := {u : R3 | c₁ < |u 0| ∨ R_m + 1 / 32 < max (|u 1|) (|u 2|)}
  have hUext_disj_surf : Disjoint (h_tilde '' U_ext) (surfCarrier K_sph) := by
    rw [hSurf_Sm, Set.disjoint_left]
    rintro y ⟨u, hu_ext, rfl⟩ hy_Sm
    rcases hSm_u_bounds hy_Sm with ⟨u', ⟨hu'0, hu'r⟩, hEq⟩
    have hu_eq : u = u' := hInj_ht hEq.symm
    subst hu_eq
    rcases hu_ext with h0 | hr
    · linarith
    · linarith

  have hPreconn_Uext : IsPreconnected U_ext := by
    let H0p : Set R3 := {u : R3 | c₁ < u 0}
    let H1p : Set R3 := {u : R3 | R_m + 1 / 32 < u 1}
    let H1m : Set R3 := {u : R3 | u 1 < -(R_m + 1 / 32)}
    let H2p : Set R3 := {u : R3 | R_m + 1 / 32 < u 2}
    let H2m : Set R3 := {u : R3 | u 2 < -(R_m + 1 / 32)}
    let H0m : Set R3 := {u : R3 | u 0 < -c₁}
    have hConvGt : ∀ (i : Fin 3) (b : ℝ), Convex ℝ {u : R3 | b < u i} := by
      intro i b x hx y hy α β hα hβ hαβ
      change b < α * x i + β * y i
      have hx' : b < x i := hx
      have hy' : b < y i := hy
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [zero_mul, zero_add, hβ1, one_mul]; exact hy'
      · have hβ_le : β * b ≤ β * y i := mul_le_mul_of_nonneg_left (le_of_lt hy') hβ
        have hα_lt : α * b < α * x i := mul_lt_mul_of_pos_left hx' hα_pos
        calc b = (α + β) * b := by rw [hαβ, one_mul]
          _ = α * b + β * b := by ring
          _ < α * x i + β * y i := add_lt_add_of_lt_of_le hα_lt hβ_le
    have hConvLt : ∀ (i : Fin 3) (b : ℝ), Convex ℝ {u : R3 | u i < b} := by
      intro i b x hx y hy α β hα hβ hαβ
      change α * x i + β * y i < b
      have hx' : x i < b := hx
      have hy' : y i < b := hy
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [zero_mul, zero_add, hβ1, one_mul]; exact hy'
      · have hβ_le : β * y i ≤ β * b := mul_le_mul_of_nonneg_left (le_of_lt hy') hβ
        have hα_lt : α * x i < α * b := mul_lt_mul_of_pos_left hx' hα_pos
        calc α * x i + β * y i
            < α * b + β * b := add_lt_add_of_lt_of_le hα_lt hβ_le
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
    have hP0p : IsPreconnected H0p := (hConvGt 0 c₁).isPreconnected
    have hP1p : IsPreconnected H1p := (hConvGt 1 (R_m + 1 / 32)).isPreconnected
    have hP1m : IsPreconnected H1m := (hConvLt 1 (-(R_m + 1 / 32))).isPreconnected
    have hP2p : IsPreconnected H2p := (hConvGt 2 (R_m + 1 / 32)).isPreconnected
    have hP2m : IsPreconnected H2m := (hConvLt 2 (-(R_m + 1 / 32))).isPreconnected
    have hP0m : IsPreconnected H0m := (hConvLt 0 (-c₁)).isPreconnected
    have hU1 : IsPreconnected (H0p ∪ H1p) :=
      hP0p.union (BraidClosure.mkR3 (c₁ + 1) (R_m + 1) 0)
        (by show c₁ < c₁ + 1; linarith) (by show R_m + 1 / 32 < R_m + 1; linarith) hP1p
    have hU2 : IsPreconnected ((H0p ∪ H1p) ∪ H1m) :=
      hU1.union (BraidClosure.mkR3 (c₁ + 1) (-(R_m + 1)) 0)
        (Or.inl (by show c₁ < c₁ + 1; linarith))
        (by show -(R_m + 1) < -(R_m + 1 / 32); linarith) hP1m
    have hU3 : IsPreconnected (((H0p ∪ H1p) ∪ H1m) ∪ H2p) :=
      hU2.union (BraidClosure.mkR3 (c₁ + 1) 0 (R_m + 1))
        (Or.inl (Or.inl (by show c₁ < c₁ + 1; linarith)))
        (by show R_m + 1 / 32 < R_m + 1; linarith) hP2p
    have hU4 : IsPreconnected ((((H0p ∪ H1p) ∪ H1m) ∪ H2p) ∪ H2m) :=
      hU3.union (BraidClosure.mkR3 (c₁ + 1) 0 (-(R_m + 1)))
        (Or.inl (Or.inl (Or.inl (by show c₁ < c₁ + 1; linarith))))
        (by show -(R_m + 1) < -(R_m + 1 / 32); linarith) hP2m
    have hU5 : IsPreconnected (((((H0p ∪ H1p) ∪ H1m) ∪ H2p) ∪ H2m) ∪ H0m) :=
      hU4.union (BraidClosure.mkR3 (-(c₁ + 1)) (R_m + 1) 0)
        (Or.inl (Or.inl (Or.inl (Or.inr (by show R_m + 1 / 32 < R_m + 1; linarith)))))
        (by show -(c₁ + 1) < -c₁; linarith) hP0m
    have hEq_ext : U_ext = (((((H0p ∪ H1p) ∪ H1m) ∪ H2p) ∪ H2m) ∪ H0m) := by
      ext u
      simp only [U_ext, H0p, H1p, H1m, H2p, H2m, H0m, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro (h0 | hr)
        · rcases lt_abs.mp h0 with hp | hn
          · left; left; left; left; left; exact hp
          · right; linarith
        · rcases lt_max_iff.mp hr with h1 | h2
          · rcases lt_abs.mp h1 with hp | hn
            · left; left; left; left; right; exact hp
            · left; left; left; right; linarith
          · rcases lt_abs.mp h2 with hp | hn
            · left; left; right; exact hp
            · left; right; linarith
      · rintro (((((h0p | h1p) | h1m) | h2p) | h2m) | h0m)
        · exact Or.inl (lt_of_lt_of_le h0p (le_abs_self _))
        · exact Or.inr (lt_of_lt_of_le h1p (le_trans (le_abs_self _) (le_max_left _ _)))
        · exact Or.inr (lt_of_lt_of_le (by linarith : R_m + 1 / 32 < -(u 1))
            (le_trans (neg_le_abs _) (le_max_left _ _)))
        · exact Or.inr (lt_of_lt_of_le h2p (le_trans (le_abs_self _) (le_max_right _ _)))
        · exact Or.inr (lt_of_lt_of_le (by linarith : R_m + 1 / 32 < -(u 2))
            (le_trans (neg_le_abs _) (le_max_right _ _)))
        · exact Or.inl (lt_of_lt_of_le (by linarith : c₁ < -(u 0)) (neg_le_abs _))
    rw [hEq_ext]
    exact hU5

  have hImg_Uext_sub_compl : h_tilde '' U_ext ⊆ B_mᶜ := by
    have hPre_img : IsPreconnected (h_tilde '' U_ext) :=
      hPreconn_Uext.image h_tilde hCont_ht.continuousOn
    have hSub_union : h_tilde '' U_ext ⊆ B_mᶜ ∪ interior B_m := by
      intro y hy
      exact hNotSurf_union (Set.disjoint_left.mp hUext_disj_surf hy)
    have hComp_Kinv : IsCompact (h_tilde_inv '' B_m) :=
      hComp_Bm.image_of_continuousOn (hCont_inv.mono hBm_sub_univ)
    obtain ⟨R_inv, hBall_inv⟩ := hComp_Kinv.isBounded.subset_closedBall (0 : R3)
    let M_far : ℝ := max c₁ (max 0 R_inv) + 1
    let u_far : R3 := BraidClosure.mkR3 M_far 0 0
    have hM_gt_c1 : c₁ < M_far := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    have hM_gt_Rinv : R_inv < M_far :=
      lt_of_le_of_lt (le_trans (le_max_right 0 R_inv) (le_max_right _ _)) (by linarith)
    have hM_pos : 0 < M_far := lt_trans hc₁_pos hM_gt_c1
    have hufar_ext : u_far ∈ U_ext :=
      Or.inl (by show c₁ < |M_far|; rw [abs_of_pos hM_pos]; exact hM_gt_c1)
    have hufar_not_Bm : h_tilde u_far ∈ B_mᶜ := by
      intro hyB
      have hmem_inv : u_far ∈ h_tilde_inv '' B_m :=
        ⟨h_tilde u_far, hyB, hLeft_ht u_far⟩
      have hnorm_le : ‖u_far‖ ≤ R_inv := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hBall_inv hmem_inv
      have hcoord0 : M_far ≤ ‖u_far‖ := by
        have h := hCoord_le_norm u_far 0
        change |M_far| ≤ ‖u_far‖ at h
        rwa [abs_of_pos hM_pos] at h
      linarith
    exact hPre_img.subset_left_of_subset_union hOpen_Bm_compl isOpen_interior
      hDisj_compl_int hSub_union ⟨h_tilde u_far, ⟨u_far, hufar_ext, rfl⟩, hufar_not_Bm⟩

  
  have hBm_sub_core32 : B_m ⊆ h_tilde '' oneHandleCoreDom c₁ (R_m + 1 / 32) := by
    intro y hyB
    have hy_univ : y ∈ h_tilde '' Set.univ := hBm_sub_univ hyB
    let u : R3 := h_tilde_inv y
    have hu_eq : h_tilde u = y := hRight_ht y hy_univ
    have hu_not_ext : u ∉ U_ext := by
      intro hu_ext
      exact hImg_Uext_sub_compl ⟨u, hu_ext, hu_eq⟩ hyB
    simp only [U_ext, Set.mem_setOf_eq, not_or, not_lt] at hu_not_ext
    exact ⟨u, hu_not_ext, hu_eq⟩

  have hClause4 : B_m ⊆ h_tilde '' oneHandleCoreDom c₁ (R_m + 1 / 4) := by
    refine Set.Subset.trans hBm_sub_core32 (Set.image_mono ?_)
    rintro u ⟨hu0, hur⟩
    exact ⟨hu0, by linarith⟩

  
  have hPin : O_in ⊆ interior B_m ∧ Disjoint O_out B_m := by
    rcases hDichot with hGood | ⟨hBad_in, _⟩
    · exact hGood
    · exfalso
      let x_out : R3 := BraidClosure.mkR3 (c₁ + δ_x / 2) 0 0
      have hx_pos : 0 < c₁ + δ_x / 2 := by linarith
      have hx0_abs : |x_out 0| = c₁ + δ_x / 2 := abs_of_pos hx_pos
      have hxr_zero : max (|x_out 1|) (|x_out 2|) = 0 := by
        change max (|(0 : ℝ)|) (|(0 : ℝ)|) = 0; simp
      have hx_in_Uext : x_out ∈ U_ext := Or.inl (by rw [hx0_abs]; linarith)
      have hht_not_Bm : h_tilde x_out ∈ B_mᶜ :=
        hImg_Uext_sub_compl ⟨x_out, hx_in_Uext, rfl⟩
      have hx_inv_Oout : Φ_scale_inv x_out ∈ openCube3 (9 / 8) \ closedCube3 1 :=
        hInv_in_Oout x_out (by rw [hx0_abs]; linarith) (by rw [hxr_zero]; linarith)
          (Or.inl (by rw [hx0_abs]; linarith))
      have hb_eq : b_two (Φ_scale_inv x_out) = h_tilde x_out :=
        hb_on_ht x_out (by rw [hx0_abs]; linarith) (by rw [hx0_abs]; linarith)
          (by rw [hxr_zero]; linarith)
      have hht_in_Oout : h_tilde x_out ∈ O_out :=
        ⟨Φ_scale_inv x_out, hx_inv_Oout, hb_eq⟩
      exact hht_not_Bm (interior_subset (hBad_in hht_in_Oout))
  obtain ⟨hOin_sub, hOout_disj⟩ := hPin

  
  let U_core : Set R3 := {u : R3 | |u 0| < c₁ ∧ max (|u 1|) (|u 2|) < R_m - 1 / 32}
  have hUcore_disj_surf : Disjoint (h_tilde '' U_core) (surfCarrier K_sph) := by
    rw [hSurf_Sm, Set.disjoint_left]
    rintro y ⟨u, ⟨hu0, hur⟩, rfl⟩ (hy_ann | ⟨u', ⟨hu'0, _⟩, hEq⟩)
    · rcases hα_sub_core hy_ann with ⟨u', ⟨_, hu'r_lo, _⟩, hEq⟩
      have hu_eq : u = u' := hInj_ht hEq.symm
      subst hu_eq; linarith
    · have hu_eq : u = u' := hInj_ht hEq.symm
      subst hu_eq; linarith

  have hPreconn_Ucore : IsPreconnected U_core := by
    have hConv_Ucore : Convex ℝ U_core := by
      intro x ⟨hx0, hxr⟩ y ⟨hy0, hyr⟩ α β hα hβ hαβ
      have hComb : ∀ {a b B : ℝ}, 0 < B → |a| < B → |b| < B → |α * a + β * b| < B := by
        intro a b B _ ha hb
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          rw [zero_mul, zero_add, hβ1, one_mul]; exact hb
        · calc |α * a + β * b|
              ≤ |α * a| + |β * b| := abs_add_le _ _
            _ = α * |a| + β * |b| := by
                rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_nonneg hβ]
            _ < α * B + β * B := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left ha hα_pos) (mul_le_mul_of_nonneg_left (le_of_lt hb) hβ)
            _ = (α + β) * B := by ring
            _ = B := by rw [hαβ, one_mul]
      refine ⟨hComb hc₁_pos hx0 hy0, max_lt ?_ ?_⟩
      · exact hComb (by linarith) (lt_of_le_of_lt (le_max_left _ _) hxr)
          (lt_of_le_of_lt (le_max_left _ _) hyr)
      · exact hComb (by linarith) (lt_of_le_of_lt (le_max_right _ _) hxr)
          (lt_of_le_of_lt (le_max_right _ _) hyr)
    exact hConv_Ucore.isPreconnected

  have hImg_Ucore_sub_int : h_tilde '' U_core ⊆ interior B_m := by
    have hPre_img : IsPreconnected (h_tilde '' U_core) :=
      hPreconn_Ucore.image h_tilde hCont_ht.continuousOn
    have hSub_union : h_tilde '' U_core ⊆ interior B_m ∪ B_mᶜ := by
      intro y hy
      rcases hNotSurf_union (Set.disjoint_left.mp hUcore_disj_surf hy) with hC | hI
      · exact Or.inr hC
      · exact Or.inl hI
    let x_in : R3 := BraidClosure.mkR3 (c₁ - δ_x / 2) 0 0
    have hx_pos : 0 < c₁ - δ_x / 2 := by linarith
    have hx0_abs : |x_in 0| = c₁ - δ_x / 2 := abs_of_pos hx_pos
    have hxr_zero : max (|x_in 1|) (|x_in 2|) = 0 := by
      change max (|(0 : ℝ)|) (|(0 : ℝ)|) = 0; simp
    have hx_in_core : x_in ∈ U_core :=
      ⟨by rw [hx0_abs]; linarith, by rw [hxr_zero]; linarith⟩
    have hx_inv_Oin : Φ_scale_inv x_in ∈ openCube3 1 \ closedCube3 (7 / 8) :=
      hInv_in_Oin x_in (by rw [hx0_abs]; linarith) (by rw [hxr_zero]; linarith)
        (Or.inl (by rw [hx0_abs]; linarith))
    have hb_eq : b_two (Φ_scale_inv x_in) = h_tilde x_in :=
      hb_on_ht x_in (by rw [hx0_abs]; linarith) (by rw [hx0_abs]; linarith)
        (by rw [hxr_zero]; linarith)
    have hht_in_int : h_tilde x_in ∈ interior B_m :=
      hOin_sub ⟨Φ_scale_inv x_in, hx_inv_Oin, hb_eq⟩
    exact hPre_img.subset_left_of_subset_union isOpen_interior hOpen_Bm_compl
      hDisj_compl_int.symm hSub_union ⟨h_tilde x_in, ⟨x_in, hx_in_core, rfl⟩, hht_in_int⟩

  have hClause5 :
      h_tilde '' {x : R3 | |x 0| < c₁ ∧ max (|x 1|) (|x 2|) < R_m - 1 / 16} ⊆ interior B_m := by
    refine Set.Subset.trans (Set.image_mono ?_) hImg_Ucore_sub_int
    rintro x ⟨hx0, hxr⟩
    exact ⟨hx0, by linarith⟩

  have hClause3 : h_tilde '' oneHandleCoreDom c₁ (R_m - 1 / 16) ⊆ B_m := by
    rintro _ ⟨x, ⟨hx0, hxr⟩, rfl⟩
    by_contra hnot
    have hOpen_pre : IsOpen (h_tilde ⁻¹' B_mᶜ) := hOpen_Bm_compl.preimage hCont_ht
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre x hnot
    let t : ℝ := min (1 / 2) (ε / (4 * (R_m + 2)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ ε / (4 * (R_m + 2)) := min_le_right _ _
    have h1t_pos : 0 < 1 - t := by linarith
    let z : R3 := (1 - t) • x
    have hz_core : z ∈ U_core := by
      refine ⟨?_, ?_⟩
      · change |(1 - t) * x 0| < c₁
        rw [abs_mul, abs_of_pos h1t_pos]
        nlinarith [abs_nonneg (x 0)]
      · change max (|(1 - t) * x 1|) (|(1 - t) * x 2|) < R_m - 1 / 32
        rw [abs_mul, abs_mul, abs_of_pos h1t_pos,
          ← mul_max_of_nonneg _ _ (le_of_lt h1t_pos)]
        nlinarith [le_max_left (|x 1|) (|x 2|), abs_nonneg (x 1)]
    have hz_ball : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle_sup : ‖z - x‖ ≤ 2 * (t * (R_m + 1)) := by
        refine hNorm_le_two_sup (z - x) (t * (R_m + 1))
          (mul_nonneg (le_of_lt ht_pos) (by linarith)) (fun i => ?_)
        change |(1 - t) * x i - x i| ≤ t * (R_m + 1)
        have hEq_i : (1 - t) * x i - x i = -(t * x i) := by ring
        rw [hEq_i, abs_neg, abs_mul, abs_of_pos ht_pos]
        have hxi : |x i| ≤ R_m + 1 := by
          fin_cases i
          · change |x 0| ≤ R_m + 1; linarith
          · change |x 1| ≤ R_m + 1; linarith [le_max_left (|x 1|) (|x 2|)]
          · change |x 2| ≤ R_m + 1; linarith [le_max_right (|x 1|) (|x 2|)]
        exact mul_le_mul_of_nonneg_left hxi (le_of_lt ht_pos)
      have hprod : t * (4 * (R_m + 2)) ≤ ε :=
        (le_div_iff₀ (by linarith)).mp ht_le_div
      nlinarith
    exact hBall hz_ball (interior_subset (hImg_Ucore_sub_int ⟨z, hz_core, rfl⟩))

  
  have hClause6 : ∀ x : R3, c₁ - δ_x < |x 0| → |x 0| < c₁ →
      max (|x 1|) (|x 2|) < R_m → h_tilde x ∈ interior B_m := by
    intro x hx0_lo hx0_hi hxr
    have hx_inv : Φ_scale_inv x ∈ openCube3 1 \ closedCube3 (7 / 8) :=
      hInv_in_Oin x hx0_hi hxr (Or.inl hx0_lo)
    have hb_eq : b_two (Φ_scale_inv x) = h_tilde x :=
      hb_on_ht x (le_of_lt hx0_lo) (by linarith) (by linarith)
    exact hOin_sub ⟨Φ_scale_inv x, hx_inv, hb_eq⟩

  have hClause7 : ∀ x : R3, c₁ - δ_x ≤ |x 0| → |x 0| ≤ c₁ →
      (h_tilde x ∈ B_m ↔ max (|x 1|) (|x 2|) ≤ R_m) := by
    intro x hx0_lo hx0_hi
    constructor
    · intro hxB
      by_contra hgt
      rw [not_le] at hgt
      have hx_not_ext : x ∉ U_ext := fun hx_ext =>
        hImg_Uext_sub_compl ⟨x, hx_ext, rfl⟩ hxB
      simp only [U_ext, Set.mem_setOf_eq, not_or, not_lt] at hx_not_ext
      have hx_inv : Φ_scale_inv x ∈ openCube3 (9 / 8) \ closedCube3 1 :=
        hInv_in_Oout x (by linarith) (by linarith [hx_not_ext.2]) (Or.inr hgt)
      have hb_eq : b_two (Φ_scale_inv x) = h_tilde x :=
        hb_on_ht x hx0_lo (by linarith) (by linarith [hx_not_ext.2])
      exact Set.disjoint_left.mp hOout_disj ⟨Φ_scale_inv x, hx_inv, hb_eq⟩ hxB
    · intro hxr
      rcases eq_or_lt_of_le hx0_hi with hx0_eq | hx0_lt
      · exact hSm_sub_Bm (Or.inr ⟨x, ⟨hx0_eq, hxr⟩, rfl⟩)
      · rcases eq_or_lt_of_le hxr with hxr_eq | hxr_lt
        · have hx_Cann : x ∈ C_ann :=
            ⟨by linarith, by linarith, by linarith⟩
          rw [← hα_col x hx_Cann hx0_lo]
          exact hSm_sub_Bm (Or.inl ⟨x, ⟨hx0_hi, hxr_eq⟩, rfl⟩)
        · rcases lt_or_eq_of_le hx0_lo with hx0_gt | hx0_eq_lo
          · exact interior_subset (hClause6 x hx0_gt hx0_lt hxr_lt)
          · by_contra hnot
            have hOpen_pre : IsOpen (h_tilde ⁻¹' B_mᶜ) := hOpen_Bm_compl.preimage hCont_ht
            obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre x hnot
            let s : ℝ := min (δ_x / 2) (ε / 4)
            have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
            have hs_le_dx : s ≤ δ_x / 2 := min_le_left _ _
            have hs_le_eps : s ≤ ε / 4 := min_le_right _ _
            let x' : R3 := BraidClosure.mkR3 (if 0 ≤ x 0 then x 0 + s else x 0 - s) (x 1) (x 2)
            have hx'0_abs : |x' 0| = |x 0| + s := by
              change |if 0 ≤ x 0 then x 0 + s else x 0 - s| = |x 0| + s
              split_ifs with hnonneg
              · rw [abs_of_pos (by linarith), abs_of_nonneg hnonneg]
              · have hneg : x 0 < 0 := not_le.mp hnonneg
                rw [abs_of_neg (by linarith), abs_of_neg hneg]; ring
            have hx'_in_Bm : h_tilde x' ∈ B_m :=
              interior_subset (hClause6 x' (by rw [hx'0_abs]; linarith)
                (by rw [hx'0_abs, ← hx0_eq_lo]; linarith) hxr_lt)
            have hx'_ball : x' ∈ Metric.ball x ε := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hle_sup : ‖x' - x‖ ≤ 2 * s := by
                refine hNorm_le_two_sup (x' - x) s (le_of_lt hs_pos) (fun i => ?_)
                fin_cases i
                · change |(if 0 ≤ x 0 then x 0 + s else x 0 - s) - x 0| ≤ s
                  split_ifs
                  · rw [add_sub_cancel_left, abs_of_pos hs_pos]
                  · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
                · change |x 1 - x 1| ≤ s; rw [sub_self, abs_zero]; exact le_of_lt hs_pos
                · change |x 2 - x 2| ≤ s; rw [sub_self, abs_zero]; exact le_of_lt hs_pos
              linarith
            exact hBall hx'_ball hx'_in_Bm

  have hClause8 : ∀ y ∈ B_m, c₁ - δ_x ≤ |h_tilde_inv y 0| →
      max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) ≤ R_m := by
    intro y hyB hge
    let u : R3 := h_tilde_inv y
    have hu_eq : h_tilde u = y := hRight_ht y (hBm_sub_univ hyB)
    rcases hBm_sub_core32 hyB with ⟨u', ⟨hu'0, _⟩, hEq⟩
    have hu_same : u = u' := by
      dsimp [u]; rw [← hEq, hLeft_ht]
    have hu0_hi : |u 0| ≤ c₁ := hu_same ▸ hu'0
    exact (hClause7 u hge hu0_hi).mp (hu_eq ▸ hyB)

  
  have hClause13 : ∀ x ∈ C_ann, |x 0| < c₁ → |h_tilde_inv (α_m x) 0| < c₁ := by
    intro x hx hx0
    by_cases hlt : |x 0| < c₁ - δ_x
    · exact lt_trans (hα_guard_dx x hx hlt) (by linarith)
    · rw [hα_col x hx (not_lt.mp hlt), hLeft_ht]
      exact hx0

  have hClause15 : ∀ x ∈ C_ann, |x 0| < c₁ → max (|x 1|) (|x 2|) < R_m →
      α_m x ∈ interior B_m := by
    intro x hx hx0_lt hxr_lt
    set r : ℝ := max (|x 1|) (|x 2|)
    have hr_lo : R_m - 1 / 8 ≤ r := hx.2.1
    have hr_pos : 0 < r := by linarith
    have hx_inv_K : Φ_scale_inv x ∈ closedCube3 (9 / 8) \ openCube3 (7 / 8) :=
      hInv_in_Kshell x hx.1 (by linarith) (Or.inr hr_lo)
    have hx_inv_op1 : Φ_scale_inv x ∈ openCube3 1 := by
      have h0 := hScale_iff c₁ δ_x (x 0) hδx_pos hδx_lt_c1
      have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
      have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
      intro i
      fin_cases i
      · change |senc_sScale1DInv c₁ δ_x (x 0)| < 1; exact h0.2.2.2.1.mpr hx0_lt
      · change |senc_sScale1DInv R_m (1 / 8) (x 1)| < 1
        exact h1.2.2.2.1.mpr (lt_of_le_of_lt (le_max_left _ _) hxr_lt)
      · change |senc_sScale1DInv R_m (1 / 8) (x 2)| < 1
        exact h2.2.2.2.1.mpr (lt_of_le_of_lt (le_max_right _ _) hxr_lt)
    have hαx_not_surf : α_m x ∉ surfCarrier K_sph := by
      rw [← hb_surf, ← hb_on_Cann x hx]
      rintro ⟨u, hu_bdry, hEq⟩
      have hu_eq : u = Φ_scale_inv x :=
        hInj_two (hBdry_sub_Kshell hu_bdry) hx_inv_K hEq
      exact hu_bdry.2 (hu_eq ▸ hx_inv_op1)
    by_contra hnot_int
    have hαx_compl : α_m x ∈ B_mᶜ := by
      rcases hNotSurf_union hαx_not_surf with hC | hI
      · exact hC
      · exact absurd hI hnot_int
    obtain ⟨ε_y, hε_y, hBall_y⟩ := Metric.isOpen_iff.mp hOpen_Bm_compl (α_m x) hαx_compl
    obtain ⟨δ_c, hδ_c, hCont_c⟩ :=
      Metric.continuousOn_iff.mp hPL_Cann.1.1 x hx ε_y hε_y
    let t : ℝ := min ((R_m - r) / (2 * r)) (δ_c / (4 * (r + 1)))
    have ht_pos : 0 < t := lt_min (div_pos (by linarith) (by linarith))
      (div_pos hδ_c (by linarith))
    have ht_le1 : t ≤ (R_m - r) / (2 * r) := min_le_left _ _
    have ht_le2 : t ≤ δ_c / (4 * (r + 1)) := min_le_right _ _
    have h1t_pos : 0 < 1 + t := by linarith
    let x' : R3 := BraidClosure.mkR3 (x 0) ((1 + t) * x 1) ((1 + t) * x 2)
    have hxr'_eq : max (|x' 1|) (|x' 2|) = (1 + t) * r := by
      change max (|(1 + t) * x 1|) (|(1 + t) * x 2|) = (1 + t) * r
      rw [abs_mul, abs_mul, abs_of_pos h1t_pos,
        ← mul_max_of_nonneg _ _ (le_of_lt h1t_pos)]
    have htr_le : t * (2 * r) ≤ R_m - r := (le_div_iff₀ (by linarith)).mp ht_le1
    have hxr'_gt : R_m - 1 / 8 < max (|x' 1|) (|x' 2|) := by rw [hxr'_eq]; nlinarith
    have hxr'_lt : max (|x' 1|) (|x' 2|) < R_m := by rw [hxr'_eq]; nlinarith
    have hx'_Cann : x' ∈ C_ann := ⟨hx.1, le_of_lt hxr'_gt, by linarith⟩
    have hx'_dist : dist x' x < δ_c := by
      rw [dist_eq_norm]
      have hle_sup : ‖x' - x‖ ≤ 2 * (t * r) := by
        refine hNorm_le_two_sup (x' - x) (t * r)
          (mul_nonneg (le_of_lt ht_pos) (le_of_lt hr_pos)) (fun i => ?_)
        fin_cases i
        · change |x 0 - x 0| ≤ t * r; rw [sub_self, abs_zero]
          exact mul_nonneg (le_of_lt ht_pos) (le_of_lt hr_pos)
        · change |(1 + t) * x 1 - x 1| ≤ t * r
          have hEq1 : (1 + t) * x 1 - x 1 = t * x 1 := by ring
          rw [hEq1, abs_mul, abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt ht_pos)
        · change |(1 + t) * x 2 - x 2| ≤ t * r
          have hEq2 : (1 + t) * x 2 - x 2 = t * x 2 := by ring
          rw [hEq2, abs_mul, abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt ht_pos)
      have hprod : t * (4 * (r + 1)) ≤ δ_c := (le_div_iff₀ (by linarith)).mp ht_le2
      nlinarith
    have hαx'_compl : α_m x' ∈ B_mᶜ := hBall_y (hCont_c x' hx'_Cann hx'_dist)
    have hx'_inv_Oin : Φ_scale_inv x' ∈ openCube3 1 \ closedCube3 (7 / 8) :=
      hInv_in_Oin x' hx0_lt hxr'_lt (Or.inr hxr'_gt)
    have hαx'_int : α_m x' ∈ interior B_m :=
      hOin_sub ⟨Φ_scale_inv x', hx'_inv_Oin, hb_on_Cann x' hx'_Cann⟩
    exact hαx'_compl (interior_subset hαx'_int)

  have hClause14 : ∀ x ∈ C_ann, |x 0| ≤ c₁ →
      (α_m x ∈ B_m ↔ max (|x 1|) (|x 2|) ≤ R_m) := by
    intro x hx hx0_le
    set r : ℝ := max (|x 1|) (|x 2|)
    constructor
    · intro hαB
      by_contra hgt
      rw [not_le] at hgt
      have hr_pos : 0 < r := by linarith
      have hx_inv_K : Φ_scale_inv x ∈ closedCube3 (9 / 8) \ openCube3 (7 / 8) :=
        hInv_in_Kshell x hx.1 hx.2.2 (Or.inr hx.2.1)
      have hx_inv_not_cl1 : Φ_scale_inv x ∉ closedCube3 1 := by
        intro hcl
        have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
        have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
        have hx1_le := h1.2.2.1.mp (by simpa [hInv_coord1] using hcl 1)
        have hx2_le := h2.2.2.1.mp (by simpa [hInv_coord2] using hcl 2)
        linarith [max_le hx1_le hx2_le]
      have hαx_not_surf : α_m x ∉ surfCarrier K_sph := by
        rw [← hb_surf, ← hb_on_Cann x hx]
        rintro ⟨u, hu_bdry, hEq⟩
        have hu_eq : u = Φ_scale_inv x :=
          hInj_two (hBdry_sub_Kshell hu_bdry) hx_inv_K hEq
        exact hx_inv_not_cl1 (hu_eq ▸ hu_bdry.1)
      have hαx_int : α_m x ∈ interior B_m := by
        rcases hBm_eq_surf_or_int (α_m x) hαB with hS | hI
        · exact absurd hS hαx_not_surf
        · exact hI
      obtain ⟨ε_y, hε_y, hBall_y⟩ := Metric.isOpen_iff.mp isOpen_interior (α_m x) hαx_int
      obtain ⟨δ_c, hδ_c, hCont_c⟩ :=
        Metric.continuousOn_iff.mp hPL_Cann.1.1 x hx ε_y hε_y
      let t : ℝ := min ((r - R_m) / (2 * r)) (δ_c / (4 * (r + 1)))
      have ht_pos : 0 < t := lt_min (div_pos (by linarith) (by linarith))
        (div_pos hδ_c (by linarith))
      have ht_le1 : t ≤ (r - R_m) / (2 * r) := min_le_left _ _
      have ht_le2 : t ≤ δ_c / (4 * (r + 1)) := min_le_right _ _
      have htr_le : t * (2 * r) ≤ r - R_m := (le_div_iff₀ (by linarith)).mp ht_le1
      have h1t_pos : 0 < 1 - t := by nlinarith
      let x' : R3 := BraidClosure.mkR3 (x 0) ((1 - t) * x 1) ((1 - t) * x 2)
      have hxr'_eq : max (|x' 1|) (|x' 2|) = (1 - t) * r := by
        change max (|(1 - t) * x 1|) (|(1 - t) * x 2|) = (1 - t) * r
        rw [abs_mul, abs_mul, abs_of_pos h1t_pos,
          ← mul_max_of_nonneg _ _ (le_of_lt h1t_pos)]
      have hxr'_gt : R_m < max (|x' 1|) (|x' 2|) := by rw [hxr'_eq]; nlinarith
      have hxr'_lt : max (|x' 1|) (|x' 2|) < R_m + 1 / 8 := by
        rw [hxr'_eq]; nlinarith [hx.2.2]
      have hx'_Cann : x' ∈ C_ann := ⟨hx.1, by linarith, le_of_lt hxr'_lt⟩
      have hx'_dist : dist x' x < δ_c := by
        rw [dist_eq_norm]
        have hle_sup : ‖x' - x‖ ≤ 2 * (t * r) := by
          refine hNorm_le_two_sup (x' - x) (t * r)
            (mul_nonneg (le_of_lt ht_pos) (le_of_lt hr_pos)) (fun i => ?_)
          fin_cases i
          · change |x 0 - x 0| ≤ t * r; rw [sub_self, abs_zero]
            exact mul_nonneg (le_of_lt ht_pos) (le_of_lt hr_pos)
          · change |(1 - t) * x 1 - x 1| ≤ t * r
            have hEq1 : (1 - t) * x 1 - x 1 = -(t * x 1) := by ring
            rw [hEq1, abs_neg, abs_mul, abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt ht_pos)
          · change |(1 - t) * x 2 - x 2| ≤ t * r
            have hEq2 : (1 - t) * x 2 - x 2 = -(t * x 2) := by ring
            rw [hEq2, abs_neg, abs_mul, abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt ht_pos)
        have hprod : t * (4 * (r + 1)) ≤ δ_c := (le_div_iff₀ (by linarith)).mp ht_le2
        nlinarith
      have hαx'_Bm : α_m x' ∈ B_m :=
        interior_subset (hBall_y (hCont_c x' hx'_Cann hx'_dist))
      have hx'_inv_Oout : Φ_scale_inv x' ∈ openCube3 (9 / 8) \ closedCube3 1 :=
        hInv_in_Oout x' (show |x 0| < c₁ + δ_x by linarith) hxr'_lt (Or.inr hxr'_gt)
      have hαx'_Oout : α_m x' ∈ O_out :=
        ⟨Φ_scale_inv x', hx'_inv_Oout, hb_on_Cann x' hx'_Cann⟩
      exact Set.disjoint_left.mp hOout_disj hαx'_Oout hαx'_Bm
    · intro hle
      rcases eq_or_lt_of_le hle with hr_eq | hr_lt
      · exact hSm_sub_Bm (Or.inl ⟨x, ⟨hx0_le, hr_eq⟩, rfl⟩)
      · rcases eq_or_lt_of_le hx0_le with hx0_eq | hx0_lt
        · rw [hα_col x hx (by linarith)]
          exact hSm_sub_Bm (Or.inr ⟨x, ⟨hx0_eq, hle⟩, rfl⟩)
        · exact interior_subset (hClause15 x hx hx0_lt hr_lt)

  have hClause16 : ∀ x ∈ C_ann, c₁ < |x 0| → α_m x ∉ B_m := by
    intro x hx hx0_gt
    rw [hα_col x hx (by linarith)]
    exact hImg_Uext_sub_compl ⟨x, Or.inl hx0_gt, rfl⟩

  have hClause17 : B_m \ interior B_m = S_m :=
    hBdry_Bm.trans hSurf_Sm

  exact ⟨B_m, cells_Bm, hComp_Bm, hPart_Bm, hClause3, hClause4, hClause5,
    hClause6, hClause7, hClause8, hPL_Cann, hα_sub_Cann, hα_col, hα_guard_dx,
    hClause13, hClause14, hClause15, hClause16, hClause17, hα_drift⟩


theorem one_handle_tight_annulus_cut (_hLoop : StallingsLoopDiskProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (B_m : Set R3) (cells_Bm : List PolyCell3) (α_m α_m_inv : R3 → R3),
      IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv :=
by
  classical
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let R_m : ℝ := (4 * m : ℝ)
  let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
  let c_b : ℝ := c₁ - (3 / 2 : ℝ) * δ_x
  let c_m1 : ℝ := c₁ - (23 / 16 : ℝ) * δ_x
  let c_c : ℝ := c₁ - (11 / 8 : ℝ) * δ_x
  let c_d : ℝ := c₁ - (5 / 4 : ℝ) * δ_x
  let c_m2 : ℝ := c₁ - (19 / 16 : ℝ) * δ_x
  let c_e : ℝ := c₁ - (9 / 8 : ℝ) * δ_x

  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hce_pos : 0 < c_e := by dsimp [c_e, c₁, δ_x]; linarith
  have hCut1 : 1 - η < c_b ∧ c_b < c_m1 ∧ c_m1 < c₁ ∧ c₁ < c₁ + δ_x ∧
      c₁ + δ_x < 1 - (1 / 2 : ℝ) * η := by
    dsimp [c_b, c_m1, c₁, δ_x]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hCut2 : 1 - η < c_d ∧ c_d < c_m2 ∧ c_m2 < c₁ ∧ c₁ < c₁ + δ_x ∧
      c₁ + δ_x < 1 - (1 / 2 : ℝ) * η := by
    dsimp [c_d, c_m2, c₁, δ_x]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

  obtain ⟨hRestrPA, _⟩ := poly_cell_partition_restriction_and_pullback
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec, hMcShane⟩ :=
    global_pa_lattice_and_mcshane_approx
  obtain ⟨hCollarInv, hFarkasDom⟩ :=
    farkas_pa_extension_and_collar_inverse
  have hTK : PAOrientedToolkitProp := pa_oriented_open_map_and_chamber_toolkit

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ y ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv y) = y := by
    rintro y ⟨x, _, rfl⟩
    rw [hLeft_ht]
  have hOpenMap_ht : ∀ U : Set R3, IsOpen U → IsOpen (h_tilde '' U) := by
    intro U hU
    have hEq : h_tilde '' U = (h_tilde '' Set.univ) ∩ h_tilde_inv ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, Set.mem_univ x, rfl⟩, by rw [Set.mem_preimage, hLeft_ht]; exact hx⟩
      · rintro ⟨hy_univ, hy_pre⟩
        exact ⟨h_tilde_inv y, hy_pre, hRight_ht y hy_univ⟩
    rw [hEq]
    exact hCont_inv.isOpen_inter_preimage hOpen_ht hU

  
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
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hCompactBox : ∀ a b : R3, IsCompact (closedBox3 a b) := by
    intro a b
    let B : ℝ := max (max (|a 0|) (|b 0|)) (max (max (|a 1|) (|b 1|)) (max (|a 2|) (|b 2|)))
    refine IsCompact.of_isClosed_subset (hCompactCube B) (hClosedBox a b) ?_
    intro x hx i
    have hxi := hx i
    have ha_le : |a i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hb_le : |b i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha_le).1], by linarith [(abs_le.mp hb_le).2]⟩
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      IsCompact {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_, ?_⟩
    · induction L with
      | nil =>
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by
          ext x; simp
        rw [hEq]; exact isCompact_empty
      | cons a as ih =>
        rcases List.nodup_cons.mp hNodup with ⟨_, has_nd⟩
        have hEq : {x : R3 | ∃ b ∈ a :: as, x ∈ closedBox3 (lo b) (hi b)} =
            closedBox3 (lo a) (hi a) ∪ {x : R3 | ∃ b ∈ as, x ∈ closedBox3 (lo b) (hi b)} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hEq]
        exact (hCompactBox (lo a) (hi a)).union
          (ih has_nd (fun b hb => hLt b (List.mem_cons_of_mem a hb))
            (fun b hb c hc => hDisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc)))
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    · ext x
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, by rwa [← hBoxCellSet]⟩
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ → IsPolyCellPartition X₂ L₂ →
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
          have := i.isLt; simp only [List.length_append] at this; omega
        have hj2 : j.val - L₁.length < L₂.length := by
          have := j.isLt; simp only [List.length_append] at this; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h; have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hFrameSlab : ∀ (a₀ b₀ : ℝ) (p : ℝ × ℝ) (r₁ r₂ : ℝ),
      a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
      let S := {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂}
      IsCompact S ∧ ∃ cells : List PolyCell3, IsPolyCellPartition S cells := by
    intro a₀ b₀ p r₁ r₂ hab hr₁ hr₁₂
    let loF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 a₀ (p.1 + r₁) (p.2 - r₂)
      | 1 => BraidClosure.mkR3 a₀ (p.1 - r₂) (p.2 - r₂)
      | 2 => BraidClosure.mkR3 a₀ (p.1 - r₁) (p.2 + r₁)
      | _ => BraidClosure.mkR3 a₀ (p.1 - r₁) (p.2 - r₂)
    let hiF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 b₀ (p.1 + r₂) (p.2 + r₂)
      | 1 => BraidClosure.mkR3 b₀ (p.1 - r₁) (p.2 + r₂)
      | 2 => BraidClosure.mkR3 b₀ (p.1 + r₁) (p.2 + r₂)
      | _ => BraidClosure.mkR3 b₀ (p.1 + r₁) (p.2 - r₁)
    obtain ⟨hCompF, hPartF⟩ := hBoxListPart (List.finRange 4) loF hiF (List.nodup_finRange 4)
      (by intro k _ i; fin_cases k <;> fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> linarith)
      (by
        intro k₁ _ k₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hx1_1 := hx₁ 1; have hx1_2 := hx₁ 2; have hx2_1 := hx₂ 1; have hx2_2 := hx₂ 2
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [loF, hiF, BraidClosure.mkR3] at hne hx1_1 hx1_2 hx2_1 hx2_2 <;> linarith)
    have hSetEq : {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂} =
        {x : R3 | ∃ k ∈ List.finRange 4, x ∈ closedBox3 (loF k) (hiF k)} := by
      ext x
      simp only [List.mem_finRange, true_and]
      constructor
      · rintro ⟨hx0a, hx0b, hM_lo, hM_hi⟩
        have hx1_abs : |x 1 - p.1| ≤ r₂ := le_trans (le_max_left _ _) hM_hi
        have hx2_abs : |x 2 - p.2| ≤ r₂ := le_trans (le_max_right _ _) hM_hi
        rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx2_abs with ⟨hx2_lo, hx2_hi⟩
        by_cases hE : p.1 + r₁ ≤ x 1
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hW : x 1 ≤ p.1 - r₁
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · have hx2_big : r₁ ≤ |x 2 - p.2| := by
              rcases le_max_iff.mp hM_lo with h1 | h2
              · have : |x 1 - p.1| < r₁ := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
              · exact h2
            rcases le_abs.mp hx2_big with hN | hS
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, hk⟩
        have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
        fin_cases k <;> simp [loF, hiF, BraidClosure.mkR3] at h0 h1 h2
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 1 - p.1) (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 1 - p.1)) (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 2 - p.2) (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 2 - p.2)) (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    rw [hSetEq]
    exact ⟨hCompF, _, hPartF⟩

  have hShellPart : ∀ (c : ℝ) (p : ℝ × ℝ) (r₁ r₂ : ℝ),
      0 < c → 0 < r₁ → r₁ < r₂ →
      IsCompact (sqTubeShellDom c p r₁ r₂) ∧
      ∃ cells : List PolyCell3, IsPolyCellPartition (sqTubeShellDom c p r₁ r₂) cells := by
    intro c p r₁ r₂ hc hr₁ hr₁₂
    have hEq : sqTubeShellDom c p r₁ r₂ =
        {x : R3 | -c ≤ x 0 ∧ x 0 ≤ c ∧
          r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂} := by
      ext x
      change (|x 0| ≤ c ∧ _) ↔ (-c ≤ x 0 ∧ x 0 ≤ c ∧ _)
      rw [abs_le, and_assoc]
    rw [hEq]
    exact hFrameSlab (-c) c p r₁ r₂ (by linarith) hr₁ hr₁₂

  
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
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
    simpa only [neg_one_mul] using hGPA_smul (-1) f hf
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) (-f x)) := by
      funext x; exact abs_eq_max_neg
    rw [hEq]
    exact hGPA_max hf (hGPA_neg hf)
  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    let e_i : R3 := BraidClosure.mkR3
      (if i.val = 0 then 1 else 0) (if i.val = 1 then 1 else 0) (if i.val = 2 then 1 else 0)
    have hEq : (fun x : R3 => x i) = (fun x : R3 => inner ℝ e_i x + 0) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [e_i, BraidClosure.mkR3]
    rw [hEq]
    exact hGPA_aff e_i 0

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
        simpa only [sub_eq_add_neg] using hGPA_aff p.1 (-p.2)
      refine ⟨hGPA_max hp_aff ih.1, fun x => le_trans (ih.2.1 x) (le_max_right _ _), fun x => ?_⟩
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
        have hp_le : inner ℝ p.1 x - p.2 ≤ 0 := by linarith [hx p List.mem_cons_self]
        have hps_mem : x ∈ polyCellSet ps := fun q hq => hx q (List.mem_cons_of_mem _ hq)
        rw [(ih.2.2 x).mpr hps_mem]
        exact max_eq_right hp_le

  have hFoldMin : ∀ {α : Type} (g : α → R3 → ℝ) (a₀ : α) (as : List α),
      (∀ a ∈ a₀ :: as, IsGlobalPA (g a)) →
      let m_fn : R3 → ℝ := as.foldr (fun a acc x => min (g a x) (acc x)) (g a₀)
      IsGlobalPA m_fn ∧
      (∀ x : R3, ∀ a ∈ a₀ :: as, m_fn x ≤ g a x) ∧
      (∀ x : R3, ∃ a ∈ a₀ :: as, m_fn x = g a x) := by
    intro α g a₀ as
    induction as with
    | nil =>
      intro hg
      refine ⟨hg a₀ List.mem_cons_self, ?_, ?_⟩
      · intro x a ha; rcases List.mem_singleton.mp ha with rfl; exact le_rfl
      · intro x; exact ⟨a₀, List.mem_cons_self, rfl⟩
    | cons a₁ tail ih =>
      intro hg
      have hg_sub : ∀ a ∈ a₀ :: tail, IsGlobalPA (g a) := by
        intro a ha
        rcases List.mem_cons.mp ha with h_eq | htail
        · rw [h_eq]; exact hg a₀ List.mem_cons_self
        · exact hg a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail))
      obtain ⟨hGPA_tail, hLe_tail, hEx_tail⟩ := ih hg_sub
      have ha₁_mem : a₁ ∈ a₀ :: a₁ :: tail := List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨hGPA_min (hg a₁ ha₁_mem) hGPA_tail, ?_, ?_⟩
      · intro x a ha
        change min (g a₁ x) (tail.foldr (fun b acc y => min (g b y) (acc y)) (g a₀) x) ≤ g a x
        rcases List.mem_cons.mp ha with h_eq | ha_rest
        · rw [h_eq]; exact le_trans (min_le_right _ _) (hLe_tail x a₀ List.mem_cons_self)
        · rcases List.mem_cons.mp ha_rest with h_eq1 | ha_tail
          · rw [h_eq1]; exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hLe_tail x a (List.mem_cons_of_mem _ ha_tail))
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
        dsimp only [d_K]; rw [hEq]; exact (hCellDist H).2.1 x
      · intro x
        constructor
        · intro hd0
          obtain ⟨H, hH, hEq⟩ := hEx_dK x
          rw [hK_eq]
          exact ⟨H, hH, ((hCellDist H).2.2 x).mp (hEq.symm.trans hd0)⟩
        · intro hxK
          rw [hK_eq] at hxK
          rcases hxK with ⟨H, hH, hxH⟩
          have hcd0 : cellDist H x = 0 := ((hCellDist H).2.2 x).mpr hxH
          have hle : d_K x ≤ 0 := hcd0 ▸ hLe_dK x H hH
          obtain ⟨H', _, hEq'⟩ := hEx_dK x
          have hge : 0 ≤ d_K x := by dsimp only [d_K]; rw [hEq']; exact (hCellDist H').2.1 x
          exact le_antisymm hle hge
      · intro y hyK
        have hCoord : ∀ i : Fin 3, f_ext i y = F y i := by
          intro i
          obtain ⟨hDom, H₀, hH₀, hcd0, hEq0⟩ := hFarkas i y hyK
          obtain ⟨H₁, hH₁, hEx₁⟩ := (hFold_f i).2.2 y
          have hlo : F y i ≤ f_ext i y := hEx₁ ▸ hDom H₁ hH₁
          have hhi : f_ext i y ≤ F y i := by
            calc f_ext i y ≤ g_pen i H₀ y := (hFold_f i).2.1 y H₀ hH₀
              _ = inner ℝ (w i H₀) y + c i H₀ + M * 0 := by rw [← hcd0]
              _ = F y i := by rw [mul_zero, add_zero, hEq0]
          exact le_antisymm hhi hlo
        ext i; fin_cases i
        · exact hCoord 0
        · exact hCoord 1
        · exact hCoord 2

  
  
  
  let D_cov : Set R3 :=
    {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧ max (|x 1|) (|x 2|) ≤ R_m + 1}
  let K_cov : Set R3 := h_tilde '' D_cov
  have hDcov_eq_box : D_cov =
      closedBox3 (BraidClosure.mkR3 (-(c₁ + 2 * δ_x)) (-(R_m + 1)) (-(R_m + 1)))
                 (BraidClosure.mkR3 (c₁ + 2 * δ_x) (R_m + 1) (R_m + 1)) := by
    ext x
    change (|x 0| ≤ c₁ + 2 * δ_x ∧ max (|x 1|) (|x 2|) ≤ R_m + 1) ↔ _
    rw [max_le_iff, abs_le, abs_le, abs_le]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · change -(c₁ + 2 * δ_x) ≤ x 0 ∧ x 0 ≤ c₁ + 2 * δ_x; exact h0
      · change -(R_m + 1) ≤ x 1 ∧ x 1 ≤ R_m + 1; exact h1
      · change -(R_m + 1) ≤ x 2 ∧ x 2 ≤ R_m + 1; exact h2
    · intro h
      have h0 : -(c₁ + 2 * δ_x) ≤ x 0 ∧ x 0 ≤ c₁ + 2 * δ_x := h 0
      have h1 : -(R_m + 1) ≤ x 1 ∧ x 1 ≤ R_m + 1 := h 1
      have h2 : -(R_m + 1) ≤ x 2 ∧ x 2 ≤ R_m + 1 := h 2
      exact ⟨h0, h1, h2⟩
  have hComp_Dcov : IsCompact D_cov := by
    rw [hDcov_eq_box]; exact hCompactBox _ _
  have hComp_Kcov : IsCompact K_cov := hComp_Dcov.image hCont_ht
  have h0_in_Dcov : (0 : R3) ∈ D_cov := by
    change |(0 : R3) 0| ≤ c₁ + 2 * δ_x ∧ max (|(0 : R3) 1|) (|(0 : R3) 2|) ≤ R_m + 1
    simp
    exact ⟨by linarith, by linarith⟩
  have hNe_Kcov : K_cov.Nonempty := ⟨h_tilde 0, 0, h0_in_Dcov, rfl⟩

  obtain ⟨z_max, _, hz_max⟩ := hComp_Kcov.exists_isMaxOn hNe_Kcov continuous_norm.continuousOn
  have hz_max' : ∀ z ∈ K_cov, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max
  let M_K : ℝ := ‖z_max‖
  have hMK_nonneg : 0 ≤ M_K := norm_nonneg z_max

  let U_dom : Set R3 :=
    {x : R3 | |x 0| < 1 - (1 / 2 : ℝ) * η ∧ max (|x 1|) (|x 2|) < R_m + 2}
  have hOpen_Udom : IsOpen U_dom :=
    (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      (isOpen_lt ((hCont_coord 1).abs.max (hCont_coord 2).abs) continuous_const)
  let U_cov : Set R3 := h_tilde '' U_dom
  have hOpen_Ucov : IsOpen U_cov := hOpenMap_ht U_dom hOpen_Udom
  have hUcov_sub_univ : U_cov ⊆ h_tilde '' Set.univ :=
    Set.image_mono (Set.subset_univ _)
  have hKcov_sub_Ucov : K_cov ⊆ U_cov := by
    refine Set.image_mono ?_
    rintro x ⟨hx0, hxr⟩
    refine ⟨lt_of_le_of_lt hx0 ?_, lt_of_le_of_lt hxr (by linarith)⟩
    dsimp [c₁, δ_x]; linarith
  let F_out : Set R3 := U_covᶜ
  have hClosed_Fout : IsClosed F_out := isClosed_compl_iff.mpr hOpen_Ucov
  have hDisj_KF : Disjoint K_cov F_out := by
    rw [Set.disjoint_left]
    intro z hz hzF
    exact hzF (hKcov_sub_Ucov hz)
  let p_out : R3 := h_tilde (BraidClosure.mkR3 2 0 0)
  have hp_out_mem : p_out ∈ F_out := by
    rintro ⟨x, hx, hEq⟩
    have hx_eq : x = BraidClosure.mkR3 2 0 0 := hInj_ht hEq
    have hx0 : |x 0| < 1 - (1 / 2 : ℝ) * η := hx.1
    rw [hx_eq] at hx0
    change |(2 : ℝ)| < 1 - (1 / 2 : ℝ) * η at hx0
    rw [abs_of_pos (by norm_num)] at hx0
    linarith

  let R_F : ℝ := M_K + ‖p_out‖ + 2
  let F_near : Set R3 := F_out ∩ Metric.closedBall (0 : R3) R_F
  have hComp_Fnear : IsCompact F_near :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) R_F)
      (hClosed_Fout.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hNe_Fnear : F_near.Nonempty := by
    refine ⟨p_out, hp_out_mem, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R_F]; linarith
  obtain ⟨⟨z_s, w_s⟩, ⟨hz_s, hw_s⟩, hMin_KF⟩ :=
    (hComp_Kcov.prod hComp_Fnear).exists_isMinOn (hNe_Kcov.prod hNe_Fnear)
      continuous_dist.continuousOn
  have hMin_KF' : ∀ q ∈ K_cov ×ˢ F_near, dist z_s w_s ≤ dist q.1 q.2 :=
    isMinOn_iff.mp hMin_KF
  have hzw_ne : z_s ≠ w_s := fun hEq =>
    Set.disjoint_left.mp hDisj_KF hz_s (hEq ▸ hw_s.1)
  let δ_gap : ℝ := min (dist z_s w_s) 1
  have hδ_gap : 0 < δ_gap := lt_min (dist_pos.mpr hzw_ne) zero_lt_one
  have hSep_KF : ∀ z ∈ K_cov, ∀ w ∈ F_out, δ_gap ≤ ‖z - w‖ := by
    intro z hz w hw
    by_cases hw_ball : w ∈ Metric.closedBall (0 : R3) R_F
    · rw [← dist_eq_norm]
      exact le_trans (min_le_left _ _) (hMin_KF' (z, w) ⟨hz, hw, hw_ball⟩)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw_ball
      have hz_le : ‖z‖ ≤ M_K := hz_max' z hz
      have htri : ‖w‖ ≤ ‖z - w‖ + ‖z‖ := by
        calc ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z - w‖ + ‖z‖ := by rw [norm_sub_rev]
      have hgt1 : 1 ≤ ‖z - w‖ := by dsimp [R_F] at hw_ball; linarith [norm_nonneg p_out]
      exact le_trans (min_le_right _ _) hgt1

  let δ_g : ℝ := δ_gap / 8
  have hδ_g : 0 < δ_g := by dsimp [δ_g]; linarith
  let zCoord : (ℤ × ℤ × ℤ) → Fin 3 → ℤ := fun n i =>
    if i.val = 0 then n.1 else if i.val = 1 then n.2.1 else n.2.2
  have hzCoord_inj : ∀ n₁ n₂ : ℤ × ℤ × ℤ,
      (∀ i : Fin 3, zCoord n₁ i = zCoord n₂ i) → n₁ = n₂ := by
    intro n₁ n₂ h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rcases n₁ with ⟨a₀, a₁, a₂⟩; rcases n₂ with ⟨b₀, b₁, b₂⟩
    simp only [zCoord, Prod.mk.injEq] at h0 h1 h2 ⊢
    exact ⟨h0, h1, h2⟩
  let gridLo : (ℤ × ℤ × ℤ) → R3 := fun n =>
    BraidClosure.mkR3 ((n.1 : ℝ) * δ_g) ((n.2.1 : ℝ) * δ_g) ((n.2.2 : ℝ) * δ_g)
  let gridHi : (ℤ × ℤ × ℤ) → R3 := fun n =>
    BraidClosure.mkR3 (((n.1 : ℝ) + 1) * δ_g) (((n.2.1 : ℝ) + 1) * δ_g) (((n.2.2 : ℝ) + 1) * δ_g)
  let padLo : (ℤ × ℤ × ℤ) → R3 := fun n =>
    BraidClosure.mkR3 ((n.1 : ℝ) * δ_g - δ_g / 2) ((n.2.1 : ℝ) * δ_g - δ_g / 2)
      ((n.2.2 : ℝ) * δ_g - δ_g / 2)
  let padHi : (ℤ × ℤ × ℤ) → R3 := fun n =>
    BraidClosure.mkR3 (((n.1 : ℝ) + 1) * δ_g + δ_g / 2) (((n.2.1 : ℝ) + 1) * δ_g + δ_g / 2)
      (((n.2.2 : ℝ) + 1) * δ_g + δ_g / 2)
  have hgridLo_apply : ∀ n i, gridLo n i = (zCoord n i : ℝ) * δ_g := by
    intro n i; fin_cases i <;> rfl
  have hgridHi_apply : ∀ n i, gridHi n i = ((zCoord n i : ℝ) + 1) * δ_g := by
    intro n i; fin_cases i <;> rfl
  have hpadLo_apply : ∀ n i, padLo n i = (zCoord n i : ℝ) * δ_g - δ_g / 2 := by
    intro n i; fin_cases i <;> rfl
  have hpadHi_apply : ∀ n i, padHi n i = ((zCoord n i : ℝ) + 1) * δ_g + δ_g / 2 := by
    intro n i; fin_cases i <;> rfl

  let N_lat : ℕ := (Int.ceil ((M_K + δ_g) / δ_g)).toNat + 2
  let axisRange : List ℤ := (List.range (2 * N_lat + 1)).map (fun k : ℕ => (k : ℤ) - (N_lat : ℤ))
  have hAxisMem : ∀ z : ℤ, -(N_lat : ℤ) ≤ z → z ≤ (N_lat : ℤ) → z ∈ axisRange := by
    intro z hlo hhi
    rw [List.mem_map]
    refine ⟨(z + (N_lat : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩
  let allTriples : List (ℤ × ℤ × ℤ) :=
    axisRange.flatMap (fun n₀ => axisRange.flatMap (fun n₁ => axisRange.map (fun n₂ => (n₀, n₁, n₂))))
  let ℳ_g : List (ℤ × ℤ × ℤ) :=
    (allTriples.filter (fun n =>
      @decide ((closedBox3 (padLo n) (padHi n) ∩ K_cov).Nonempty) (Classical.propDecidable _))).dedup
  let Y_m : Set R3 := {y : R3 | ∃ n ∈ ℳ_g, y ∈ closedBox3 (gridLo n) (gridHi n)}
  let cells_Ym : List PolyCell3 := ℳ_g.map (fun n => boxPolyCell (gridLo n) (gridHi n))

  have hCompPart_Ym : IsCompact Y_m ∧ IsPolyCellPartition Y_m cells_Ym := by
    refine hBoxListPart ℳ_g gridLo gridHi (List.nodup_dedup _) ?_ ?_
    · intro n _ i
      rw [hgridLo_apply, hgridHi_apply]; linarith
    · intro n₁ _ n₂ _ hne
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      apply hne
      refine hzCoord_inj n₁ n₂ (fun i => ?_)
      have h1 := hy₁ i; have h2 := hy₂ i
      rw [hgridLo_apply, hgridHi_apply] at h1 h2
      have hlt1 : (zCoord n₁ i : ℝ) * δ_g < ((zCoord n₂ i : ℝ) + 1) * δ_g := by linarith
      have hlt2 : (zCoord n₂ i : ℝ) * δ_g < ((zCoord n₁ i : ℝ) + 1) * δ_g := by linarith
      have hz1 : zCoord n₁ i < zCoord n₂ i + 1 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ hδ_g).mp hlt1
      have hz2 : zCoord n₂ i < zCoord n₁ i + 1 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ hδ_g).mp hlt2
      omega
  obtain ⟨hComp_Y, hPart_Y⟩ := hCompPart_Ym

  have hSub_Y : Y_m ⊆ h_tilde '' Set.univ := by
    rintro y ⟨n, hn, hy_box⟩
    have hn_dec := (List.mem_filter.mp (List.mem_dedup.mp hn)).2
    have hn_inter : (closedBox3 (padLo n) (padHi n) ∩ K_cov).Nonempty := by
      simpa only [decide_eq_true_eq] using hn_dec
    rcases hn_inter with ⟨z, hz_pad, hz_K⟩
    have hdiff_le : ‖z - y‖ ≤ 2 * ((3 / 2 : ℝ) * δ_g) := by
      refine hNorm_le_two_sup (z - y) ((3 / 2 : ℝ) * δ_g) (by linarith) (fun i => ?_)
      have hyi := hy_box i; have hzi := hz_pad i
      rw [hgridLo_apply, hgridHi_apply] at hyi
      rw [hpadLo_apply, hpadHi_apply] at hzi
      change |z i - y i| ≤ (3 / 2 : ℝ) * δ_g
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlt_gap : ‖z - y‖ < δ_gap := by
      dsimp [δ_g] at hdiff_le; linarith
    have hy_not_F : y ∉ F_out := fun hyF => by
      linarith [hSep_KF z hz_K y hyF]
    have hy_Ucov : y ∈ U_cov := not_not.mp hy_not_F
    exact hUcov_sub_univ hy_Ucov

  have hKcov_sub_int : K_cov ⊆ interior Y_m := by
    intro z hz_K
    let bLo : R3 := BraidClosure.mkR3 (z 0 - δ_g / 2) (z 1 - δ_g / 2) (z 2 - δ_g / 2)
    let bHi : R3 := BraidClosure.mkR3 (z 0 + δ_g / 2) (z 1 + δ_g / 2) (z 2 + δ_g / 2)
    have hbLo_apply : ∀ i : Fin 3, bLo i = z i - δ_g / 2 := by intro i; fin_cases i <;> rfl
    have hbHi_apply : ∀ i : Fin 3, bHi i = z i + δ_g / 2 := by intro i; fin_cases i <;> rfl
    have hz_in_open : z ∈ openBox3 bLo bHi := by
      intro i; rw [hbLo_apply, hbHi_apply]; exact ⟨by linarith, by linarith⟩
    refine interior_maximal ?_ (hOpenBox bLo bHi) hz_in_open
    intro w hw
    let n : ℤ × ℤ × ℤ := (Int.floor (w 0 / δ_g), Int.floor (w 1 / δ_g), Int.floor (w 2 / δ_g))
    have hn_coord : ∀ i : Fin 3, zCoord n i = Int.floor (w i / δ_g) := by
      intro i; fin_cases i <;> rfl
    have hw_grid : w ∈ closedBox3 (gridLo n) (gridHi n) := by
      intro i
      rw [hgridLo_apply, hgridHi_apply, hn_coord i]
      exact ⟨(le_div_iff₀ hδ_g).mp (Int.floor_le (w i / δ_g)),
        le_of_lt ((div_lt_iff₀ hδ_g).mp (Int.lt_floor_add_one (w i / δ_g)))⟩
    have hz_pad : z ∈ closedBox3 (padLo n) (padHi n) := by
      intro i
      have hwi := hw i; rw [hbLo_apply, hbHi_apply] at hwi
      have hwg := hw_grid i; rw [hgridLo_apply, hgridHi_apply] at hwg
      rw [hpadLo_apply, hpadHi_apply]
      exact ⟨by linarith, by linarith⟩
    have hn_range : ∀ i : Fin 3, -(N_lat : ℤ) ≤ zCoord n i ∧ zCoord n i ≤ (N_lat : ℤ) := by
      intro i
      rw [hn_coord i]
      have hzi_abs : |z i| ≤ M_K := le_trans (hCoord_le_norm z i) (hz_max' z hz_K)
      rcases abs_le.mp hzi_abs with ⟨hzi_lo, hzi_hi⟩
      have hwi := hw i; rw [hbLo_apply, hbHi_apply] at hwi
      have hdiv_hi : w i / δ_g < (M_K + δ_g) / δ_g :=
        (div_lt_div_iff_of_pos_right hδ_g).mpr (by linarith)
      have hdiv_lo : -((M_K + δ_g) / δ_g) < w i / δ_g := by
        rw [← neg_div]; exact (div_lt_div_iff_of_pos_right hδ_g).mpr (by linarith)
      have hceil_nonneg : 0 ≤ Int.ceil ((M_K + δ_g) / δ_g) :=
        Int.ceil_nonneg (le_of_lt (div_pos (by linarith) hδ_g))
      have hN_ge : (M_K + δ_g) / δ_g ≤ (N_lat : ℝ) - 2 := by
        have h1 : (M_K + δ_g) / δ_g ≤ (Int.ceil ((M_K + δ_g) / δ_g) : ℝ) := Int.le_ceil _
        have h2 : ((Int.ceil ((M_K + δ_g) / δ_g)).toNat : ℤ) = Int.ceil ((M_K + δ_g) / δ_g) :=
          Int.toNat_of_nonneg hceil_nonneg
        have h3 : (N_lat : ℝ) = (Int.ceil ((M_K + δ_g) / δ_g) : ℝ) + 2 := by
          dsimp [N_lat]; exact_mod_cast congrArg (· + 2) h2
        linarith
      have hfl_le : (Int.floor (w i / δ_g) : ℝ) ≤ w i / δ_g := Int.floor_le _
      have hfl_gt : w i / δ_g - 1 < (Int.floor (w i / δ_g) : ℝ) := by
        linarith [Int.lt_floor_add_one (w i / δ_g)]
      have h_upper : (Int.floor (w i / δ_g) : ℝ) < (N_lat : ℝ) := by linarith
      have h_lower : -(N_lat : ℝ) < (Int.floor (w i / δ_g) : ℝ) := by linarith
      have h_up_z : Int.floor (w i / δ_g) < (N_lat : ℤ) := by exact_mod_cast h_upper
      have h_lo_z : -(N_lat : ℤ) < Int.floor (w i / δ_g) := by exact_mod_cast h_lower
      exact ⟨by omega, by omega⟩
    have hn_all : n ∈ allTriples := by
      simp only [allTriples, List.mem_flatMap, List.mem_map]
      exact ⟨n.1, hAxisMem n.1 (hn_range 0).1 (hn_range 0).2,
        n.2.1, hAxisMem n.2.1 (hn_range 1).1 (hn_range 1).2,
        n.2.2, hAxisMem n.2.2 (hn_range 2).1 (hn_range 2).2, rfl⟩
    have hn_M : n ∈ ℳ_g := by
      rw [List.mem_dedup, List.mem_filter]
      exact ⟨hn_all, @decide_eq_true _ (Classical.propDecidable _) ⟨z, hz_pad, hz_K⟩⟩
    exact ⟨n, hn_M, hw_grid⟩

  have hNe_Ym : Y_m.Nonempty := by
    rcases hNe_Kcov with ⟨z₀, hz₀⟩
    exact ⟨z₀, interior_subset (hKcov_sub_int hz₀)⟩

  
  let X_col_in : Set R3 :=
    {x : R3 | c₁ - 2 * δ_x ≤ |x 0| ∧ |x 0| ≤ c₁ + 2 * δ_x ∧ max (|x 1|) (|x 2|) ≤ R_m + 1}
  have hPart_Xcol_in : IsCompact X_col_in ∧
      ∃ cells : List PolyCell3, IsPolyCellPartition X_col_in cells := by
    let loC : Bool → R3 := fun b =>
      if b then BraidClosure.mkR3 (c₁ - 2 * δ_x) (-(R_m + 1)) (-(R_m + 1))
      else BraidClosure.mkR3 (-(c₁ + 2 * δ_x)) (-(R_m + 1)) (-(R_m + 1))
    let hiC : Bool → R3 := fun b =>
      if b then BraidClosure.mkR3 (c₁ + 2 * δ_x) (R_m + 1) (R_m + 1)
      else BraidClosure.mkR3 (-(c₁ - 2 * δ_x)) (R_m + 1) (R_m + 1)
    have hnd : ([false, true] : List Bool).Nodup := by decide
    obtain ⟨hCompC, hPartC⟩ := hBoxListPart [false, true] loC hiC hnd
      (by intro b _ i; cases b <;> fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> linarith)
      (by
        intro b₁ _ b₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have h1 := hx₁ 0; have h2 := hx₂ 0
        cases b₁ <;> cases b₂ <;> simp [loC, hiC, BraidClosure.mkR3] at hne h1 h2 <;>
          (dsimp [c₁, δ_x] at h1 h2; linarith))
    have hEq : X_col_in = {x : R3 | ∃ b ∈ ([false, true] : List Bool), x ∈ closedBox3 (loC b) (hiC b)} := by
      ext x
      simp only [X_col_in, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro ⟨h0lo, h0hi, hxr⟩
        rcases abs_le.mp h0hi with ⟨h0_ge, h0_le⟩
        rcases max_le_iff.mp hxr with ⟨h1_abs, h2_abs⟩
        rcases abs_le.mp h1_abs with ⟨h1_ge, h1_le⟩
        rcases abs_le.mp h2_abs with ⟨h2_ge, h2_le⟩
        rcases le_abs.mp h0lo with hpos | hneg
        · right; intro i; fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · left; intro i; fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · rintro (hL | hR)
        · have h0 : -(c₁ + 2 * δ_x) ≤ x 0 ∧ x 0 ≤ -(c₁ - 2 * δ_x) := hL 0
          have h1 : -(R_m + 1) ≤ x 1 ∧ x 1 ≤ R_m + 1 := hL 1
          have h2 : -(R_m + 1) ≤ x 2 ∧ x 2 ≤ R_m + 1 := hL 2
          exact ⟨le_trans (by linarith) (neg_le_abs (x 0)),
            abs_le.mpr ⟨h0.1, by dsimp [c₁, δ_x] at h0 ⊢; linarith⟩,
            max_le (abs_le.mpr h1) (abs_le.mpr h2)⟩
        · have h0 : c₁ - 2 * δ_x ≤ x 0 ∧ x 0 ≤ c₁ + 2 * δ_x := hR 0
          have h1 : -(R_m + 1) ≤ x 1 ∧ x 1 ≤ R_m + 1 := hR 1
          have h2 : -(R_m + 1) ≤ x 2 ∧ x 2 ≤ R_m + 1 := hR 2
          exact ⟨le_trans h0.1 (le_abs_self (x 0)),
            abs_le.mpr ⟨by dsimp [c₁, δ_x] at h0 ⊢; linarith, h0.2⟩,
            max_le (abs_le.mpr h1) (abs_le.mpr h2)⟩
    rw [hEq]
    exact ⟨hCompC, _, hPartC⟩
  obtain ⟨hComp_Xcol_in, cells_Xcol_in, hPart_Xcol⟩ := hPart_Xcol_in

  have hPA_Xcol_in : IsPiecewiseAffineMapOn X_col_in h_tilde := by
    refine hRestrPA X_col_in
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ ((4 * m + 1 : ℕ) : ℝ) ∧ |x 2| ≤ ((4 * m + 1 : ℕ) : ℝ)}
      cells_Xcol_in h_tilde hPart_Xcol ?_ (hPA_ht (4 * m + 1) (by omega))
    rintro x ⟨h0lo, h0hi, hxr⟩
    rcases max_le_iff.mp hxr with ⟨h1, h2⟩
    have hcast : ((4 * m + 1 : ℕ) : ℝ) = R_m + 1 := by dsimp [R_m]; push_cast; ring
    rw [hcast]
    exact ⟨by dsimp [c₁, δ_x] at h0lo; linarith, by dsimp [c₁, δ_x] at h0hi; linarith, h1, h2⟩

  let E_col_in : Set R3 := h_tilde '' X_col_in
  have hComp_Ecol_in : IsCompact E_col_in := hComp_Xcol_in.image hCont_ht
  have hNe_Ecol_in : E_col_in.Nonempty := by
    refine ⟨h_tilde (BraidClosure.mkR3 c₁ 0 0), BraidClosure.mkR3 c₁ 0 0, ?_, rfl⟩
    change c₁ - 2 * δ_x ≤ |c₁| ∧ |c₁| ≤ c₁ + 2 * δ_x ∧ max (|(0 : ℝ)|) (|(0 : ℝ)|) ≤ R_m + 1
    rw [abs_of_pos hc₁_pos, abs_zero, max_self]
    exact ⟨by linarith, by linarith, by linarith⟩

  obtain ⟨ht_in_inv, hPA_Ecol_in, hLeft_Ein, _⟩ :=
    hCollarInv X_col_in h_tilde hComp_Xcol_in hPA_Xcol_in hInj_ht.injOn
  obtain ⟨d_in, b₀, b₁, b₂, hGPA_din, hGPA_b0, hGPA_b1, hGPA_b2,
      hNonneg_din, hZero_din, hEq_Bhat_Ein⟩ :=
    hPenaltyExt E_col_in ht_in_inv hComp_Ecol_in hNe_Ecol_in hPA_Ecol_in

  let ε_m : ℝ := min (η / 64) (1 / 4096)
  have hεm_pos : 0 < ε_m := lt_min (by linarith) (by norm_num)
  have hContOn_inv_Y : ContinuousOn h_tilde_inv Y_m := hCont_inv.mono hSub_Y

  let err_in : R3 → ℝ := fun z =>
    max (|b₀ z - h_tilde_inv z 0|) (max (|b₁ z - h_tilde_inv z 1|) (|b₂ z - h_tilde_inv z 2|))
  have hCont_err_in : ContinuousOn err_in Y_m := by
    have hc0 : ContinuousOn (fun z => |b₀ z - h_tilde_inv z 0|) Y_m :=
      (hGPA_b0.1.continuousOn.sub ((hCont_coord 0).comp_continuousOn hContOn_inv_Y)).abs
    have hc1 : ContinuousOn (fun z => |b₁ z - h_tilde_inv z 1|) Y_m :=
      (hGPA_b1.1.continuousOn.sub ((hCont_coord 1).comp_continuousOn hContOn_inv_Y)).abs
    have hc2 : ContinuousOn (fun z => |b₂ z - h_tilde_inv z 2|) Y_m :=
      (hGPA_b2.1.continuousOn.sub ((hCont_coord 2).comp_continuousOn hContOn_inv_Y)).abs
    have hc12 : ContinuousOn (fun z => max (|b₁ z - h_tilde_inv z 1|) (|b₂ z - h_tilde_inv z 2|)) Y_m :=
      (continuous_fst.max continuous_snd).comp_continuousOn (hc1.prodMk hc2)
    exact (continuous_fst.max continuous_snd).comp_continuousOn (hc0.prodMk hc12)

  let K_far : Set R3 := {z ∈ Y_m | ε_m ≤ err_in z}
  have hComp_Kfar : IsCompact K_far := by
    have : CompactSpace Y_m := isCompact_iff_compactSpace.mp hComp_Y
    let S_sub : Set Y_m := {q : Y_m | ε_m ≤ err_in q.val}
    have hCont_sub : Continuous (fun q : Y_m => err_in q.val) :=
      hCont_err_in.comp_continuous continuous_subtype_val (fun q => q.2)
    have hClosed_sub : IsClosed S_sub := isClosed_le continuous_const hCont_sub
    have hEq_Kfar : K_far = Subtype.val '' S_sub := by
      ext z
      simp only [K_far, S_sub, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨hzY, herr⟩ => ⟨z, hzY, herr, rfl⟩, fun ⟨_, hzY, herr, rfl⟩ => ⟨hzY, herr⟩⟩
    rw [hEq_Kfar]
    exact hClosed_sub.isCompact.image continuous_subtype_val

  have hExists_μ₀ : ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ z ∈ Y_m, d_in z < μ₀ → err_in z < ε_m := by
    by_cases hNe_far : K_far.Nonempty
    · obtain ⟨z_min, hz_min, hMin⟩ :=
        hComp_Kfar.exists_isMinOn hNe_far hGPA_din.1.continuousOn
      have hMin' : ∀ z ∈ K_far, d_in z_min ≤ d_in z := isMinOn_iff.mp hMin
      have hPos_min : 0 < d_in z_min := by
        rcases lt_or_eq_of_le (hNonneg_din z_min) with hpos | hzero
        · exact hpos
        · exfalso
          rcases (hZero_din z_min).mp hzero.symm with ⟨x, hx_in, rfl⟩
          have hBeq : BraidClosure.mkR3 (b₀ (h_tilde x)) (b₁ (h_tilde x)) (b₂ (h_tilde x)) = x := by
            rw [hEq_Bhat_Ein (h_tilde x) ⟨x, hx_in, rfl⟩, hLeft_Ein x hx_in]
          have hb0 : b₀ (h_tilde x) = x 0 := congrArg (fun v : R3 => v 0) hBeq
          have hb1 : b₁ (h_tilde x) = x 1 := congrArg (fun v : R3 => v 1) hBeq
          have hb2 : b₂ (h_tilde x) = x 2 := congrArg (fun v : R3 => v 2) hBeq
          have herr0 : err_in (h_tilde x) = 0 := by
            dsimp only [err_in]; rw [hLeft_ht, hb0, hb1, hb2]; simp
          have hge : ε_m ≤ err_in (h_tilde x) := hz_min.2
          linarith
      refine ⟨d_in z_min, hPos_min, ?_⟩
      intro z hzY hd_lt
      by_contra hge
      linarith [hMin' z ⟨hzY, not_lt.mp hge⟩]
    · refine ⟨1, zero_lt_one, fun z hzY _ => ?_⟩
      by_contra hge
      exact hNe_far ⟨z, hzY, not_lt.mp hge⟩
  obtain ⟨μ₀, hμ₀_pos, hμ₀_margin⟩ := hExists_μ₀

  obtain ⟨ψ₀, ψ₁, ψ₂, hGPA_ψ0, hGPA_ψ1, hGPA_ψ2, hClose_ψ⟩ :=
    hMcShane Y_m h_tilde_inv ε_m hComp_Y hContOn_inv_Y hεm_pos

  let diff_ψb : R3 → ℝ := fun z =>
    max (|ψ₀ z - b₀ z|) (max (|ψ₁ z - b₁ z|) (|ψ₂ z - b₂ z|))
  have hCont_diff : Continuous diff_ψb :=
    (hGPA_ψ0.1.sub hGPA_b0.1).abs.max
      ((hGPA_ψ1.1.sub hGPA_b1.1).abs.max (hGPA_ψ2.1.sub hGPA_b2.1).abs)
  obtain ⟨z_max_d, _, hMax_diff⟩ :=
    hComp_Y.exists_isMaxOn hNe_Ym hCont_diff.continuousOn
  let M_diff : ℝ := max 0 (diff_ψb z_max_d)
  have hMdiff_nonneg : 0 ≤ M_diff := le_max_left _ _
  have hMdiff_bound : ∀ z ∈ Y_m, diff_ψb z ≤ M_diff :=
    fun z hz => le_trans (isMaxOn_iff.mp hMax_diff z hz) (le_max_right _ _)

  let C_lip : ℝ := 2 * (M_diff + 1) / μ₀
  have hClip_pos : 0 < C_lip := div_pos (by linarith) hμ₀_pos
  have hClip_nonneg : 0 ≤ C_lip := le_of_lt hClip_pos

  let clampFn : (R3 → ℝ) → (R3 → ℝ) → R3 → ℝ := fun bk ψk z =>
    max (bk z - C_lip * d_in z) (min (bk z + C_lip * d_in z) (ψk z))
  let φ_m0 : R3 → ℝ := clampFn b₀ ψ₀
  let φ_m1 : R3 → ℝ := clampFn b₁ ψ₁
  let φ_m2 : R3 → ℝ := clampFn b₂ ψ₂
  let Φ_m : R3 → R3 := fun z => BraidClosure.mkR3 (φ_m0 z) (φ_m1 z) (φ_m2 z)

  have hGPA_clamp : ∀ {bk ψk : R3 → ℝ}, IsGlobalPA bk → IsGlobalPA ψk →
      IsGlobalPA (clampFn bk ψk) := fun hbk hψk =>
    hGPA_max (hGPA_sub hbk (hGPA_smul C_lip _ hGPA_din))
      (hGPA_min (hGPA_add hbk (hGPA_smul C_lip _ hGPA_din)) hψk)
  have hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_m z i) := by
    intro i
    fin_cases i
    · exact hGPA_clamp hGPA_b0 hGPA_ψ0
    · exact hGPA_clamp hGPA_b1 hGPA_ψ1
    · exact hGPA_clamp hGPA_b2 hGPA_ψ2

  have hΦ_col_in : ∀ x : R3, c₁ - 2 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
      max (|x 1|) (|x 2|) ≤ R_m + 1 → Φ_m (h_tilde x) = x := by
    intro x h0lo h0hi hxr
    have hx_mem : x ∈ X_col_in := ⟨h0lo, h0hi, hxr⟩
    have hd0 : d_in (h_tilde x) = 0 := (hZero_din (h_tilde x)).mpr ⟨x, hx_mem, rfl⟩
    have hBeq : BraidClosure.mkR3 (b₀ (h_tilde x)) (b₁ (h_tilde x)) (b₂ (h_tilde x)) = x := by
      rw [hEq_Bhat_Ein (h_tilde x) ⟨x, hx_mem, rfl⟩, hLeft_Ein x hx_mem]
    have hClamp0 : ∀ b ψ : ℝ, max (b - 0) (min (b + 0) ψ) = b := by
      intro b ψ; rw [sub_zero, add_zero]; exact max_eq_left (min_le_left b ψ)
    ext i
    fin_cases i
    · change max (b₀ (h_tilde x) - C_lip * d_in (h_tilde x))
        (min (b₀ (h_tilde x) + C_lip * d_in (h_tilde x)) (ψ₀ (h_tilde x))) = x 0
      rw [hd0, mul_zero, hClamp0]; exact congrArg (fun v : R3 => v 0) hBeq
    · change max (b₁ (h_tilde x) - C_lip * d_in (h_tilde x))
        (min (b₁ (h_tilde x) + C_lip * d_in (h_tilde x)) (ψ₁ (h_tilde x))) = x 1
      rw [hd0, mul_zero, hClamp0]; exact congrArg (fun v : R3 => v 1) hBeq
    · change max (b₂ (h_tilde x) - C_lip * d_in (h_tilde x))
        (min (b₂ (h_tilde x) + C_lip * d_in (h_tilde x)) (ψ₂ (h_tilde x))) = x 2
      rw [hd0, mul_zero, hClamp0]; exact congrArg (fun v : R3 => v 2) hBeq

  have hΦ_err : ∀ z ∈ Y_m, ∀ i : Fin 3, |Φ_m z i - h_tilde_inv z i| < ε_m := by
    intro z hzY i
    have hr_nonneg : 0 ≤ C_lip * d_in z := mul_nonneg hClip_nonneg (hNonneg_din z)
    have hClamp_between : ∀ (b ψ r : ℝ), 0 ≤ r →
        min b ψ ≤ max (b - r) (min (b + r) ψ) ∧ max (b - r) (min (b + r) ψ) ≤ max b ψ := by
      intro b ψ r hr
      refine ⟨?_, ?_⟩
      · rcases le_total (b + r) ψ with hle | hge
        · rw [min_eq_left hle]
          exact le_trans (min_le_left b ψ) (le_trans (by linarith) (le_max_right _ _))
        · rw [min_eq_right hge]
          exact le_trans (min_le_right b ψ) (le_max_right _ _)
      · exact max_le (le_trans (by linarith) (le_max_left b ψ))
          (le_trans (min_le_right _ _) (le_max_right b ψ))
    have hCoord : ∀ (b ψ φ : ℝ), |ψ - φ| < ε_m → |ψ - b| ≤ M_diff →
        (d_in z < μ₀ → |b - φ| < ε_m) →
        |max (b - C_lip * d_in z) (min (b + C_lip * d_in z) ψ) - φ| < ε_m := by
      intro b ψ φ hψφ hψb hbφ_near
      by_cases hnear : d_in z < μ₀ / 2
      · have hbφ : |b - φ| < ε_m := hbφ_near (by linarith)
        obtain ⟨hlo_c, hhi_c⟩ := hClamp_between b ψ (C_lip * d_in z) hr_nonneg
        rcases abs_lt.mp hbφ with ⟨hb_lo, hb_hi⟩
        rcases abs_lt.mp hψφ with ⟨hψ_lo, hψ_hi⟩
        have hmin_gt : φ - ε_m < min b ψ := lt_min (by linarith) (by linarith)
        have hmax_lt : max b ψ < φ + ε_m := max_lt (by linarith) (by linarith)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hd_ge : μ₀ / 2 ≤ d_in z := not_lt.mp hnear
        have hprod_ge : M_diff + 1 ≤ C_lip * d_in z := by
          have hμ_ne : μ₀ ≠ 0 := ne_of_gt hμ₀_pos
          calc M_diff + 1 = (2 * (M_diff + 1) / μ₀) * (μ₀ / 2) := by field_simp [hμ_ne]
            _ ≤ C_lip * d_in z := mul_le_mul_of_nonneg_left hd_ge hClip_nonneg
        rcases abs_le.mp (show |ψ - b| ≤ C_lip * d_in z by linarith) with ⟨hlo, hhi⟩
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        exact hψφ
    have hdiff_le : diff_ψb z ≤ M_diff := hMdiff_bound z hzY
    have hd0_le : |ψ₀ z - b₀ z| ≤ M_diff := le_trans (le_max_left _ _) hdiff_le
    have hd1_le : |ψ₁ z - b₁ z| ≤ M_diff :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdiff_le)
    have hd2_le : |ψ₂ z - b₂ z| ≤ M_diff :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdiff_le)
    fin_cases i
    · exact hCoord (b₀ z) (ψ₀ z) (h_tilde_inv z 0) (hClose_ψ z hzY 0) hd0_le
        (fun hd => lt_of_le_of_lt (le_max_left _ _) (hμ₀_margin z hzY hd))
    · exact hCoord (b₁ z) (ψ₁ z) (h_tilde_inv z 1) (hClose_ψ z hzY 1) hd1_le
        (fun hd => lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
          (hμ₀_margin z hzY hd))
    · exact hCoord (b₂ z) (ψ₂ z) (h_tilde_inv z 2) (hClose_ψ z hzY 2) hd2_le
        (fun hd => lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
          (hμ₀_margin z hzY hd))

  
  
  
  obtain ⟨s7_part1, s7_part2⟩ :=
    neck_prism_circle_cleaning_and_strip_annulus_param hTK η hη h_tilde h_tilde_inv Φ_m
      Y_m cells_Ym m hm hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
      hComp_Y hPart_Y hSub_Y hGPA_Φ ⟨hKcov_sub_int, hΦ_col_in, hΦ_err⟩

  obtain ⟨K_big, hK_big⟩ :=
    square_tube_incompressible_pl_annulus _hLoop hTK η hη h_tilde h_tilde_inv Φ_m
      Y_m cells_Ym (0, 0) R_m (1 / 256)
      hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht hComp_Y hPart_Y hSub_Y hGPA_Φ
      (by norm_num) (by linarith)
      (by
        refine Set.Subset.trans (Set.image_mono ?_) hKcov_sub_int
        rintro x ⟨hx0, _, hhi⟩
        simp only [sub_zero] at hhi
        exact ⟨hx0, by linarith⟩)
      (fun x hx0lo hx0hi _ hhi =>
        hΦ_col_in x hx0lo hx0hi (by simp only [sub_zero] at hhi; linarith))
      (fun z hzY i => lt_of_lt_of_le (hΦ_err z hzY i)
        (min_le_min le_rfl (by norm_num)))

  have hNeckEach : ∀ (side : Fin 4) (k : Fin (128 * m - 1)),
      let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
      let p := neckCenter R_m side s_k
      ∃ (ε : ℝ) (β β_inv : R3 → R3),
        let C_n := sqTubeShellDom (c₁ + δ_x) p (1 / 128 - ε) (1 / 128 + ε)
        ε ∈ Set.Ioo (0 : ℝ) (1 / 512) ∧
        IsPLHomeoOn C_n (β '' C_n) β β_inv ∧
        (∀ x ∈ C_n, c_c ≤ |x 0| → β x = h_tilde x) ∧
        (∀ x ∈ C_n, |x 0| ≤ c_c → |h_tilde_inv (β x) 0| < c_d) ∧
        β '' sqTubeShellDom c₁ p (1 / 128 - ε) (1 / 128 + ε) ⊆
          h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} ∧
        (∀ x ∈ C_n, |x 0| ≤ c₁ →
          (match side.val with
           | 0 => x 2 = s_k ∧ x 1 ≤ R_m - 1 / 128 + ε
           | 1 => x 1 = s_k ∧ x 2 ≤ R_m - 1 / 128 + ε
           | 2 => x 2 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 1
           | _ => x 1 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 2) →
          max (|h_tilde_inv (β x) 1|) (|h_tilde_inv (β x) 2|) < R_m - 3 / 512) ∧
        (∀ x ∈ C_n, |x 0| ≤ c₁ →
          (match side.val with
           | 0 => x 2 = s_k ∧ R_m + 1 / 128 - ε ≤ x 1
           | 1 => x 1 = s_k ∧ R_m + 1 / 128 - ε ≤ x 2
           | 2 => x 2 = s_k ∧ x 1 ≤ -R_m - 1 / 128 + ε
           | _ => x 1 = s_k ∧ x 2 ≤ -R_m - 1 / 128 + ε) →
          R_m + 3 / 512 < max (|h_tilde_inv (β x) 1|) (|h_tilde_inv (β x) 2|)) := by
    intro side k
    let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
    let p := neckCenter R_m side s_k
    have hk_lo_nat : 1 ≤ k.val + 1 := by omega
    have hk_hi_nat : k.val + 1 ≤ 128 * m - 1 := by have := k.isLt; omega
    have hk_lo_real : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast hk_lo_nat
    have hk_hi_real : ((k.val + 1 : ℕ) : ℝ) ≤ 128 * (m : ℝ) - 1 := by
      have h_add : (128 * m - 1 : ℕ) + 1 = 128 * m := by omega
      have h_cast : (((128 * m - 1 : ℕ) + 1 : ℕ) : ℝ) = ((128 * m : ℕ) : ℝ) := by
        exact_mod_cast h_add
      push_cast at h_cast
      have hle : ((k.val + 1 : ℕ) : ℝ) ≤ ((128 * m - 1 : ℕ) : ℝ) := by exact_mod_cast hk_hi_nat
      linarith
    have hsk_bounds : -R_m + 1 / 16 ≤ s_k ∧ s_k ≤ R_m - 1 / 16 := by
      dsimp [s_k, R_m]
      exact ⟨by linarith, by linarith⟩
    have hp_bounds : |p.1| ≤ R_m ∧ |p.2| ≤ R_m := by
      change |(neckCenter R_m side s_k).1| ≤ R_m ∧ |(neckCenter R_m side s_k).2| ≤ R_m
      rcases side with ⟨sv, hsv⟩
      interval_cases sv <;> simp only [neckCenter] <;>
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hRing_max : ∀ x : R3,
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ (1 / 128 : ℝ) + 2 * (1 / 1024) →
        max (|x 1|) (|x 2|) ≤ R_m + 1 := by
      intro x hhi
      rcases max_le_iff.mp hhi with ⟨h1, h2⟩
      rcases abs_le.mp h1 with ⟨h1a, h1b⟩
      rcases abs_le.mp h2 with ⟨h2a, h2b⟩
      rcases abs_le.mp hp_bounds.1 with ⟨hp1a, hp1b⟩
      rcases abs_le.mp hp_bounds.2 with ⟨hp2a, hp2b⟩
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

    obtain ⟨K_neck, hK_neck⟩ :=
      square_tube_incompressible_pl_annulus _hLoop hTK η hη h_tilde h_tilde_inv Φ_m
        Y_m cells_Ym p (1 / 128) (1 / 1024)
        hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht hComp_Y hPart_Y hSub_Y hGPA_Φ
        (by norm_num) (by norm_num)
        (by
          refine Set.Subset.trans (Set.image_mono ?_) hKcov_sub_int
          rintro x ⟨hx0, _, hhi⟩
          exact ⟨hx0, hRing_max x hhi⟩)
        (fun x hx0lo hx0hi _ hhi => hΦ_col_in x hx0lo hx0hi (hRing_max x hhi))
        (fun z hzY i => lt_of_lt_of_le (hΦ_err z hzY i)
          (min_le_min le_rfl (by norm_num)))

    obtain ⟨domTris_n, f_n, hPA_fn, hInj_fn, hImg_fn, hCol_fn, hLe_fn, hInFoot_fn, hOutFoot_fn⟩ :=
      s7_part1 side k K_neck hK_neck

    let U_neck : Set R3 :=
      h_tilde '' {u : R3 | |u 0| < c₁ + δ_x ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024}
    have hOpen_Uneck : IsOpen U_neck := by
      refine hOpenMap_ht _ ?_
      exact (isOpen_lt (hCont_coord 0).abs continuous_const).inter
        ((isOpen_lt ((hCont_coord 1).sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((hCont_coord 2).sub continuous_const).abs continuous_const))
    have hSub_Kneck_U : annSurfCarrier K_neck ⊆ U_neck := by
      refine Set.Subset.trans hK_neck.2.2.2.2.1 (Set.image_mono ?_)
      rintro u ⟨hu0, _, huhi⟩
      have huhi' : max (|u 1 - p.1|) (|u 2 - p.2|) < 9 / 1024 := by linarith
      exact ⟨by dsimp [c₁, δ_x]; linarith,
        lt_of_le_of_lt (le_max_left _ _) huhi',
        lt_of_le_of_lt (le_max_right _ _) huhi'⟩
    have hMid_fn : ∀ x ∈ sqTubeDom c₁ p (1 / 128),
        |x 0| < c_m1 → f_n x ∈ h_tilde '' {u : R3 | |u 0| < c_m1} := by
      intro x hx hlt
      rcases le_total (|x 0|) c_b with hle_cb | hge_cb
      · rcases hLe_fn x hx hle_cb with ⟨u, hu, hEq⟩
        exact ⟨u, lt_of_le_of_lt hu hCut1.2.1, hEq⟩
      · rw [hCol_fn x hx hge_cb]
        exact ⟨x, hlt, rfl⟩

    obtain ⟨ε_raw, β_raw, β_raw_inv, hε_raw, hPL_raw, hOnDom_raw, hCol_raw, hSubU_raw⟩ :=
      embedded_annulus_pl_bicollar_in_r3 hTK η hη h_tilde h_tilde_inv
        c_b c_m1 (c₁ + δ_x) p (1 / 128) U_neck K_neck domTris_n f_n
        hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht hCut1 (by norm_num) hOpen_Uneck
        hK_neck.1 hK_neck.2.1 hK_neck.2.2.1 hSub_Kneck_U
        hPA_fn hInj_fn hImg_fn hCol_fn hMid_fn

    have hε_raw_pos : 0 < ε_raw := hε_raw.1
    have hε_raw_lt : ε_raw < 1 / 512 := lt_of_lt_of_le hε_raw.2 (by norm_num)

    let S_raw : Set R3 := sqTubeShellDom c₁ p (1 / 128 - ε_raw) (1 / 128 + ε_raw)
    have hComp_Sraw : IsCompact S_raw :=
      (hShellPart c₁ p (1 / 128 - ε_raw) (1 / 128 + ε_raw) hc₁_pos
        (by linarith) (by linarith)).1
    have hSub_Sraw_Cout : S_raw ⊆ sqTubeShellDom (c₁ + δ_x) p (1 / 128 - ε_raw) (1 / 128 + ε_raw) :=
      fun _ hx => ⟨by linarith [hx.1], hx.2⟩
    have hMaps_βraw_univ : Set.MapsTo β_raw S_raw (h_tilde '' Set.univ) := by
      intro x hx
      rcases hSubU_raw (Set.mem_image_of_mem β_raw hx) with ⟨u, _, hEq⟩
      exact ⟨u, Set.mem_univ u, hEq⟩
    let g_raw : R3 → R3 := h_tilde_inv ∘ β_raw
    have hCont_graw : ContinuousOn g_raw S_raw :=
      hCont_inv.comp (hPL_raw.1.1.mono hSub_Sraw_Cout) hMaps_βraw_univ

    let τ₁ : ℝ := min ((c_d - c_c) / 2) (1 / 1024)
    have hτ₁_pos : 0 < τ₁ := lt_min (by dsimp [c_d, c_c]; linarith) (by norm_num)
    obtain ⟨δ_uc1, hδ_uc1_pos, hUC1⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hComp_Sraw.uniformContinuousOn_of_continuous hCont_graw) τ₁ hτ₁_pos

    let ε : ℝ := min ε_raw (δ_uc1 / 4)
    have hε_pos : 0 < ε := lt_min hε_raw_pos (by linarith)
    have hε_le_raw : ε ≤ ε_raw := min_le_left _ _
    have hε_le_uc : ε ≤ δ_uc1 / 4 := min_le_right _ _
    have hε_lt_512 : ε < 1 / 512 := lt_of_le_of_lt hε_le_raw hε_raw_lt

    let C_n : Set R3 := sqTubeShellDom (c₁ + δ_x) p (1 / 128 - ε) (1 / 128 + ε)
    obtain ⟨hComp_Cn, cells_Cn, hPart_Cn⟩ :=
      hShellPart (c₁ + δ_x) p (1 / 128 - ε) (1 / 128 + ε) (by linarith) (by linarith) (by linarith)
    have hSub_Cn_raw : C_n ⊆ sqTubeShellDom (c₁ + δ_x) p (1 / 128 - ε_raw) (1 / 128 + ε_raw) :=
      fun _ hx => ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hPA_β_Cn : IsPiecewiseAffineMapOn C_n β_raw :=
      hRestrPA C_n _ cells_Cn β_raw hPart_Cn hSub_Cn_raw hPL_raw.1
    have hInj_β_Cn : Set.InjOn β_raw C_n := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = β_raw_inv (β_raw x₁) := (hPL_raw.2.2.2.2.1 x₁ (hSub_Cn_raw hx₁)).symm
        _ = β_raw_inv (β_raw x₂) := by rw [hEq]
        _ = x₂ := hPL_raw.2.2.2.2.1 x₂ (hSub_Cn_raw hx₂)
    obtain ⟨β_inv, hPA_βinv, hLeft_β, hRight_β⟩ :=
      hCollarInv C_n β_raw hComp_Cn hPA_β_Cn hInj_β_Cn
    have hPL_Cn : IsPLHomeoOn C_n (β_raw '' C_n) β_raw β_inv :=
      ⟨hPA_β_Cn, hPA_βinv, Set.mapsTo_image _ _,
        by rintro y ⟨x, hx, rfl⟩; rwa [hLeft_β x hx], hLeft_β, hRight_β⟩

    
    let proj_p : R3 → R3 := fun x =>
      let r := max (|x 1 - p.1|) (|x 2 - p.2|)
      let c_s := (1 / 128 : ℝ) / r
      BraidClosure.mkR3 (x 0) (p.1 + c_s * (x 1 - p.1)) (p.2 + c_s * (x 2 - p.2))

    have hProj_props : ∀ x ∈ C_n, |x 0| ≤ c₁ →
        x ∈ S_raw ∧
        proj_p x ∈ sqTubeDom c₁ p (1 / 128) ∧
        proj_p x ∈ S_raw ∧
        (∀ i : Fin 3, |g_raw x i - h_tilde_inv (f_n (proj_p x)) i| < τ₁) := by
      intro x hx hx0_le
      have hr_lo : 1 / 128 - ε ≤ max (|x 1 - p.1|) (|x 2 - p.2|) := hx.2.1
      have hr_hi : max (|x 1 - p.1|) (|x 2 - p.2|) ≤ 1 / 128 + ε := hx.2.2
      set r : ℝ := max (|x 1 - p.1|) (|x 2 - p.2|)
      have hr_pos : 0 < r := by linarith
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hc_pos : 0 < (1 / 128 : ℝ) / r := div_pos (by norm_num) hr_pos
      have hx_Sraw : x ∈ S_raw := ⟨hx0_le, by linarith, by linarith⟩
      have hproj_dom : proj_p x ∈ sqTubeDom c₁ p (1 / 128) := by
        refine ⟨hx0_le, ?_⟩
        change max (|p.1 + ((1 / 128 : ℝ) / r) * (x 1 - p.1) - p.1|)
          (|p.2 + ((1 / 128 : ℝ) / r) * (x 2 - p.2) - p.2|) = 1 / 128
        rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul,
          abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
        exact div_mul_cancel₀ _ hr_ne
      have hproj_Sraw : proj_p x ∈ S_raw :=
        ⟨hx0_le, by rw [hproj_dom.2]; linarith, by rw [hproj_dom.2]; linarith⟩
      have hdist_lt : dist x (proj_p x) < δ_uc1 := by
        rw [dist_eq_norm]
        have hle_sup : ‖x - proj_p x‖ ≤ 2 * ε := by
          refine hNorm_le_two_sup (x - proj_p x) ε (le_of_lt hε_pos) (fun j => ?_)
          fin_cases j
          · change |x 0 - x 0| ≤ ε; simp [le_of_lt hε_pos]
          · change |x 1 - (p.1 + ((1 / 128 : ℝ) / r) * (x 1 - p.1))| ≤ ε
            have hEq1 : x 1 - (p.1 + ((1 / 128 : ℝ) / r) * (x 1 - p.1)) =
                ((r - 1 / 128) / r) * (x 1 - p.1) := by field_simp [hr_ne]; ring
            rw [hEq1, abs_mul, abs_div, abs_of_pos hr_pos, div_mul_eq_mul_div,
              div_le_iff₀ hr_pos]
            have h1_le : |x 1 - p.1| ≤ r := le_max_left _ _
            have hr_diff : |r - 1 / 128| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
            exact le_trans (mul_le_mul_of_nonneg_left h1_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hr_diff (le_of_lt hr_pos))
          · change |x 2 - (p.2 + ((1 / 128 : ℝ) / r) * (x 2 - p.2))| ≤ ε
            have hEq2 : x 2 - (p.2 + ((1 / 128 : ℝ) / r) * (x 2 - p.2)) =
                ((r - 1 / 128) / r) * (x 2 - p.2) := by field_simp [hr_ne]; ring
            rw [hEq2, abs_mul, abs_div, abs_of_pos hr_pos, div_mul_eq_mul_div,
              div_le_iff₀ hr_pos]
            have h2_le : |x 2 - p.2| ≤ r := le_max_right _ _
            have hr_diff : |r - 1 / 128| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
            exact le_trans (mul_le_mul_of_nonneg_left h2_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hr_diff (le_of_lt hr_pos))
        linarith
      refine ⟨hx_Sraw, hproj_dom, hproj_Sraw, fun i => ?_⟩
      have huc_dist : dist (g_raw x) (g_raw (proj_p x)) < τ₁ :=
        hUC1 x hx_Sraw (proj_p x) hproj_Sraw hdist_lt
      rw [dist_eq_norm] at huc_dist
      have hEq_fn : g_raw (proj_p x) = h_tilde_inv (f_n (proj_p x)) := by
        change h_tilde_inv (β_raw (proj_p x)) = h_tilde_inv (f_n (proj_p x))
        rw [hOnDom_raw (proj_p x) hproj_dom]
      rw [← hEq_fn]
      exact lt_of_le_of_lt (hCoord_le_norm (g_raw x - g_raw (proj_p x)) i) huc_dist

    have hCol_cc : ∀ x ∈ C_n, c_c ≤ |x 0| → β_raw x = h_tilde x := by
      intro x hx hge
      exact hCol_raw x (hSub_Cn_raw hx) (le_trans (by dsimp [c_m1, c_c]; linarith) hge)

    have hGuard_cc : ∀ x ∈ C_n, |x 0| ≤ c_c → |h_tilde_inv (β_raw x) 0| < c_d := by
      intro x hx hle_cc
      have hx0_le_c1 : |x 0| ≤ c₁ := le_trans hle_cc (by dsimp [c_c]; linarith)
      obtain ⟨_, hproj_dom, _, hClose0⟩ := hProj_props x hx hx0_le_c1
      have hproj0 : (proj_p x) 0 = x 0 := rfl
      have hfn0_le : |h_tilde_inv (f_n (proj_p x)) 0| ≤ c_c := by
        rcases le_total (|x 0|) c_b with hle_cb | hge_cb
        · rcases hLe_fn (proj_p x) hproj_dom (by rwa [hproj0]) with ⟨u, hu, hEq⟩
          rw [← hEq, hLeft_ht]; exact le_trans hu (by dsimp [c_b, c_c, c₁, δ_x]; linarith)
        · rw [hCol_fn (proj_p x) hproj_dom (by rwa [hproj0]), hLeft_ht, hproj0]
          exact hle_cc
      have hd0_lt : |h_tilde_inv (β_raw x) 0 - h_tilde_inv (f_n (proj_p x)) 0| < (c_d - c_c) / 2 :=
        lt_of_lt_of_le (hClose0 0) (min_le_left _ _)
      rcases abs_lt.mp hd0_lt with ⟨_, hhi⟩
      have h_abs : |h_tilde_inv (β_raw x) 0| ≤
          |h_tilde_inv (f_n (proj_p x)) 0| +
          |h_tilde_inv (β_raw x) 0 - h_tilde_inv (f_n (proj_p x)) 0| := by
        calc |h_tilde_inv (β_raw x) 0|
            = |h_tilde_inv (f_n (proj_p x)) 0 +
               (h_tilde_inv (β_raw x) 0 - h_tilde_inv (f_n (proj_p x)) 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hcd_gt : c_c < c_d := by dsimp [c_c, c_d]; linarith
      linarith

    have hImg_c1 : β_raw '' sqTubeShellDom c₁ p (1 / 128 - ε) (1 / 128 + ε) ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} := by
      rintro y ⟨x, hx, rfl⟩
      have hx_Cn : x ∈ C_n := ⟨by linarith [hx.1], hx.2⟩
      have hx_Sraw : x ∈ S_raw := ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
      rcases hSubU_raw (Set.mem_image_of_mem β_raw hx_Sraw) with ⟨u, ⟨_, hu1, hu2⟩, hEq_u⟩
      have hu_eq : h_tilde_inv (β_raw x) = u := by rw [← hEq_u, hLeft_ht]
      have hu0_le : |u 0| ≤ c₁ := by
        rw [← hu_eq]
        rcases le_total (|x 0|) c_c with hle | hge
        · exact le_of_lt (lt_trans (hGuard_cc x hx_Cn hle) (by dsimp [c_d]; linarith))
        · rw [hCol_cc x hx_Cn hge, hLeft_ht]; exact hx.1
      exact ⟨u, ⟨hu0_le, hu1, hu2⟩, hEq_u⟩

    
    have hProj_1_neg : ∀ x : R3, x 2 = p.2 → x 1 ≤ p.1 - 1 / 128 + ε →
        (proj_p x) 2 = p.2 ∧ (proj_p x) 1 = p.1 - 1 / 128 := by
      intro x hx2 hx1
      have hneg : x 1 - p.1 < 0 := by linarith
      have hr_eq : max (|x 1 - p.1|) (|x 2 - p.2|) = -(x 1 - p.1) := by
        rw [hx2, sub_self, abs_zero, abs_of_neg hneg, max_eq_left (by linarith)]
      refine ⟨?_, ?_⟩
      · change p.2 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 2 - p.2) = p.2
        rw [hx2, sub_self, mul_zero, add_zero]
      · change p.1 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 1 - p.1) = p.1 - 1 / 128
        rw [hr_eq]
        have hne : x 1 - p.1 ≠ 0 := ne_of_lt hneg
        field_simp [hne]; ring
    have hProj_1_pos : ∀ x : R3, x 2 = p.2 → p.1 + 1 / 128 - ε ≤ x 1 →
        (proj_p x) 2 = p.2 ∧ (proj_p x) 1 = p.1 + 1 / 128 := by
      intro x hx2 hx1
      have hpos : 0 < x 1 - p.1 := by linarith
      have hr_eq : max (|x 1 - p.1|) (|x 2 - p.2|) = x 1 - p.1 := by
        rw [hx2, sub_self, abs_zero, abs_of_pos hpos, max_eq_left (by linarith)]
      refine ⟨?_, ?_⟩
      · change p.2 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 2 - p.2) = p.2
        rw [hx2, sub_self, mul_zero, add_zero]
      · change p.1 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 1 - p.1) = p.1 + 1 / 128
        rw [hr_eq, div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hProj_2_neg : ∀ x : R3, x 1 = p.1 → x 2 ≤ p.2 - 1 / 128 + ε →
        (proj_p x) 1 = p.1 ∧ (proj_p x) 2 = p.2 - 1 / 128 := by
      intro x hx1 hx2
      have hneg : x 2 - p.2 < 0 := by linarith
      have hr_eq : max (|x 1 - p.1|) (|x 2 - p.2|) = -(x 2 - p.2) := by
        rw [hx1, sub_self, abs_zero, abs_of_neg hneg, max_eq_right (by linarith)]
      refine ⟨?_, ?_⟩
      · change p.1 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 1 - p.1) = p.1
        rw [hx1, sub_self, mul_zero, add_zero]
      · change p.2 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 2 - p.2) = p.2 - 1 / 128
        rw [hr_eq]
        have hne : x 2 - p.2 ≠ 0 := ne_of_lt hneg
        field_simp [hne]; ring
    have hProj_2_pos : ∀ x : R3, x 1 = p.1 → p.2 + 1 / 128 - ε ≤ x 2 →
        (proj_p x) 1 = p.1 ∧ (proj_p x) 2 = p.2 + 1 / 128 := by
      intro x hx1 hx2
      have hpos : 0 < x 2 - p.2 := by linarith
      have hr_eq : max (|x 1 - p.1|) (|x 2 - p.2|) = x 2 - p.2 := by
        rw [hx1, sub_self, abs_zero, abs_of_pos hpos, max_eq_right (by linarith)]
      refine ⟨?_, ?_⟩
      · change p.1 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 1 - p.1) = p.1
        rw [hx1, sub_self, mul_zero, add_zero]
      · change p.2 + ((1 / 128 : ℝ) / max (|x 1 - p.1|) (|x 2 - p.2|)) * (x 2 - p.2) = p.2 + 1 / 128
        rw [hr_eq, div_mul_cancel₀ _ (ne_of_gt hpos)]

    refine ⟨ε, β_raw, β_inv, ⟨hε_pos, hε_lt_512⟩, hPL_Cn, hCol_cc, hGuard_cc, hImg_c1, ?_, ?_⟩
    · intro x hx hx0_le hFoot
      obtain ⟨_, hproj_dom, _, hClose⟩ := hProj_props x hx hx0_le
      have hArc : max (|h_tilde_inv (f_n (proj_p x)) 1|) (|h_tilde_inv (f_n (proj_p x)) 2|) <
          R_m - 7 / 1024 := by
        apply hInFoot_fn (proj_p x) hproj_dom
        fin_cases side <;> dsimp [p, neckCenter] at hFoot hProj_1_neg hProj_1_pos hProj_2_neg hProj_2_pos ⊢
        · exact hProj_1_neg x hFoot.1 hFoot.2
        · exact hProj_2_neg x hFoot.1 hFoot.2
        · exact hProj_1_pos x hFoot.1 hFoot.2
        · exact hProj_2_pos x hFoot.1 hFoot.2
      have hd1 : |h_tilde_inv (β_raw x) 1 - h_tilde_inv (f_n (proj_p x)) 1| < 1 / 1024 :=
        lt_of_lt_of_le (hClose 1) (min_le_right _ _)
      have hd2 : |h_tilde_inv (β_raw x) 2 - h_tilde_inv (f_n (proj_p x)) 2| < 1 / 1024 :=
        lt_of_lt_of_le (hClose 2) (min_le_right _ _)
      have h1_lt : |h_tilde_inv (β_raw x) 1| < R_m - 3 / 512 := by
        have htri : |h_tilde_inv (β_raw x) 1| ≤
            |h_tilde_inv (f_n (proj_p x)) 1| +
            |h_tilde_inv (β_raw x) 1 - h_tilde_inv (f_n (proj_p x)) 1| := by
          calc |h_tilde_inv (β_raw x) 1|
              = |h_tilde_inv (f_n (proj_p x)) 1 +
                 (h_tilde_inv (β_raw x) 1 - h_tilde_inv (f_n (proj_p x)) 1)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have hm1 : |h_tilde_inv (f_n (proj_p x)) 1| < R_m - 7 / 1024 :=
          lt_of_le_of_lt (le_max_left _ _) hArc
        linarith
      have h2_lt : |h_tilde_inv (β_raw x) 2| < R_m - 3 / 512 := by
        have htri : |h_tilde_inv (β_raw x) 2| ≤
            |h_tilde_inv (f_n (proj_p x)) 2| +
            |h_tilde_inv (β_raw x) 2 - h_tilde_inv (f_n (proj_p x)) 2| := by
          calc |h_tilde_inv (β_raw x) 2|
              = |h_tilde_inv (f_n (proj_p x)) 2 +
                 (h_tilde_inv (β_raw x) 2 - h_tilde_inv (f_n (proj_p x)) 2)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have hm2 : |h_tilde_inv (f_n (proj_p x)) 2| < R_m - 7 / 1024 :=
          lt_of_le_of_lt (le_max_right _ _) hArc
        linarith
      exact max_lt h1_lt h2_lt
    · intro x hx hx0_le hFoot
      obtain ⟨_, hproj_dom, _, hClose⟩ := hProj_props x hx hx0_le
      have hArc : R_m + 7 / 1024 <
          max (|h_tilde_inv (f_n (proj_p x)) 1|) (|h_tilde_inv (f_n (proj_p x)) 2|) := by
        apply hOutFoot_fn (proj_p x) hproj_dom
        fin_cases side <;> dsimp [p, neckCenter] at hFoot hProj_1_neg hProj_1_pos hProj_2_neg hProj_2_pos ⊢
        · exact hProj_1_pos x hFoot.1 hFoot.2
        · exact hProj_2_pos x hFoot.1 hFoot.2
        · exact hProj_1_neg x hFoot.1 hFoot.2
        · exact hProj_2_neg x hFoot.1 hFoot.2
      have hd1 : |h_tilde_inv (β_raw x) 1 - h_tilde_inv (f_n (proj_p x)) 1| < 1 / 1024 :=
        lt_of_lt_of_le (hClose 1) (min_le_right _ _)
      have hd2 : |h_tilde_inv (β_raw x) 2 - h_tilde_inv (f_n (proj_p x)) 2| < 1 / 1024 :=
        lt_of_lt_of_le (hClose 2) (min_le_right _ _)
      rcases lt_max_iff.mp hArc with hm1 | hm2
      · refine lt_of_lt_of_le ?_ (le_max_left _ _)
        have htri : |h_tilde_inv (f_n (proj_p x)) 1| ≤
            |h_tilde_inv (β_raw x) 1| +
            |h_tilde_inv (β_raw x) 1 - h_tilde_inv (f_n (proj_p x)) 1| := by
          calc |h_tilde_inv (f_n (proj_p x)) 1|
              = |h_tilde_inv (β_raw x) 1 -
                 (h_tilde_inv (β_raw x) 1 - h_tilde_inv (f_n (proj_p x)) 1)| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
      · refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have htri : |h_tilde_inv (f_n (proj_p x)) 2| ≤
            |h_tilde_inv (β_raw x) 2| +
            |h_tilde_inv (β_raw x) 2 - h_tilde_inv (f_n (proj_p x)) 2| := by
          calc |h_tilde_inv (f_n (proj_p x)) 2|
              = |h_tilde_inv (β_raw x) 2 -
                 (h_tilde_inv (β_raw x) 2 - h_tilde_inv (f_n (proj_p x)) 2)| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith

  choose ε_n β_n β_n_inv hNeck_spec using hNeckEach
  obtain ⟨K_clean, domTris_c, f_c, hKc_ne, hOri_Kc, hConn_Kc, hSub_Kc,
      hPA_fc, hInj_fc, hImg_fc, hCol_fc, hLe_fc, hDrift_fc⟩ :=
    s7_part2 K_big ε_n β_n β_n_inv hK_big hNeck_spec

  
  
  
  let U_big : Set R3 :=
    h_tilde '' {u : R3 | |u 0| < 1 - (1 / 2 : ℝ) * η ∧
      R_m - 1 / 32 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 1 / 32}
  have hOpen_Ubig : IsOpen U_big := by
    refine hOpenMap_ht _ ?_
    exact (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      ((isOpen_lt continuous_const ((hCont_coord 1).abs.max (hCont_coord 2).abs)).inter
        (isOpen_lt ((hCont_coord 1).abs.max (hCont_coord 2).abs) continuous_const))
  have hSub_Kc_Ubig : annSurfCarrier K_clean ⊆ U_big := by
    refine Set.Subset.trans hSub_Kc (Set.image_mono ?_)
    rintro u ⟨hu0, hr1, hr2⟩
    exact ⟨lt_of_le_of_lt hu0 (by dsimp [c₁]; linarith), hr1, hr2⟩
  have hMid_fc : ∀ x ∈ sqTubeDom c₁ (0, 0) R_m,
      |x 0| < c_m2 → f_c x ∈ h_tilde '' {u : R3 | |u 0| < c_m2} := by
    intro x hx hlt
    rcases le_total (|x 0|) c_d with hle_cd | hge_cd
    · rcases hLe_fc x hx hle_cd with ⟨u, hu, hEq⟩
      exact ⟨u, lt_of_le_of_lt hu hCut2.2.1, hEq⟩
    · rw [hCol_fc x hx hge_cd]
      exact ⟨x, hlt, rfl⟩

  obtain ⟨ε_bi_raw, β_big, β_big_inv, hε_bi_raw, hPL_big, hOnDom_big, hCol_big, hSubU_big⟩ :=
    embedded_annulus_pl_bicollar_in_r3 hTK η hη h_tilde h_tilde_inv
      c_d c_m2 (c₁ + δ_x) (0, 0) R_m U_big K_clean domTris_c f_c
      hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht hCut2 (by linarith) hOpen_Ubig
      hKc_ne hOri_Kc hConn_Kc hSub_Kc_Ubig
      hPA_fc hInj_fc hImg_fc hCol_fc hMid_fc

  have hε_bi_raw_pos : 0 < ε_bi_raw := hε_bi_raw.1
  have hε_bi_raw_lt : ε_bi_raw < 1 / 8 := lt_of_lt_of_le hε_bi_raw.2 (min_le_right _ _)

  let S_big_raw : Set R3 := sqTubeShellDom c₁ (0, 0) (R_m - ε_bi_raw) (R_m + ε_bi_raw)
  have hComp_Sbig_raw : IsCompact S_big_raw :=
    (hShellPart c₁ (0, 0) (R_m - ε_bi_raw) (R_m + ε_bi_raw) hc₁_pos
      (by linarith) (by linarith)).1
  have hSub_Sbig_Cout : S_big_raw ⊆
      sqTubeShellDom (c₁ + δ_x) (0, 0) (R_m - ε_bi_raw) (R_m + ε_bi_raw) :=
    fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  have hMaps_βbig_univ : Set.MapsTo β_big S_big_raw (h_tilde '' Set.univ) := by
    intro x hx
    rcases hSubU_big (Set.mem_image_of_mem β_big hx) with ⟨u, _, hEq⟩
    exact ⟨u, Set.mem_univ u, hEq⟩
  let g_big : R3 → R3 := h_tilde_inv ∘ β_big
  have hCont_gbig : ContinuousOn g_big S_big_raw :=
    hCont_inv.comp (hPL_big.1.1.mono hSub_Sbig_Cout) hMaps_βbig_univ

  let τ₂ : ℝ := min ((c_e - c_m2) / 2) (1 / 64)
  have hτ₂_pos : 0 < τ₂ := lt_min (by dsimp [c_e, c_m2]; linarith) (by norm_num)
  obtain ⟨δ_uc2, hδ_uc2_pos, hUC2⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_Sbig_raw.uniformContinuousOn_of_continuous hCont_gbig) τ₂ hτ₂_pos

  let ε_bi : ℝ := min ε_bi_raw (min (δ_uc2 / 4) (1 / 64))
  have hε_bi_pos : 0 < ε_bi := lt_min hε_bi_raw_pos (lt_min (by linarith) (by norm_num))
  have hε_bi_le_raw : ε_bi ≤ ε_bi_raw := min_le_left _ _
  have hε_bi_le_uc : ε_bi ≤ δ_uc2 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_bi_le_64 : ε_bi ≤ 1 / 64 := le_trans (min_le_right _ _) (min_le_right _ _)

  let C_ann : Set R3 := oneHandleAnnCollarDom c₁ δ_x R_m (1 / 8)
  have hCann_eq : C_ann = sqTubeShellDom (c₁ + δ_x) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8) := by
    ext x
    simp [C_ann, oneHandleAnnCollarDom, sqTubeShellDom]
  have hCompPart_Cann : IsCompact C_ann ∧
      ∃ cells_Cann : List PolyCell3, IsPolyCellPartition C_ann cells_Cann := by
    rw [hCann_eq]
    exact hShellPart (c₁ + δ_x) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8)
      (by linarith) (by linarith) (by linarith)
  obtain ⟨hComp_Cann, cells_Cann, hPart_Cann⟩ := hCompPart_Cann

  let S_thin_mid : Set R3 := sqTubeShellDom c_e (0, 0) (R_m - ε_bi) (R_m + ε_bi)
  let E_ann : Set R3 := {y : R3 | y ∈ C_ann ∧ c_e ≤ |y 0|}
  let D_ext : Set R3 := S_thin_mid ∪ E_ann

  obtain ⟨hComp_Sthin, cells_Sthin, hPart_Sthin⟩ :=
    hShellPart c_e (0, 0) (R_m - ε_bi) (R_m + ε_bi) hce_pos (by linarith) (by linarith)
  have hSub_Sthin_Cout : S_thin_mid ⊆
      sqTubeShellDom (c₁ + δ_x) (0, 0) (R_m - ε_bi_raw) (R_m + ε_bi_raw) := by
    rintro y ⟨hy0, hlo, hhi⟩
    exact ⟨by dsimp [c_e] at hy0; linarith, by linarith, by linarith⟩
  have hPA_Sthin : IsPiecewiseAffineMapOn S_thin_mid β_big :=
    hRestrPA S_thin_mid _ cells_Sthin β_big hPart_Sthin hSub_Sthin_Cout hPL_big.1

  have hCompPart_Eann : IsCompact E_ann ∧
      ∃ cells_Eann : List PolyCell3, IsPolyCellPartition E_ann cells_Eann := by
    let E_neg := {y : R3 | -(c₁ + δ_x) ≤ y 0 ∧ y 0 ≤ -c_e ∧
      R_m - 1 / 8 ≤ max (|y 1 - 0|) (|y 2 - 0|) ∧ max (|y 1 - 0|) (|y 2 - 0|) ≤ R_m + 1 / 8}
    let E_pos := {y : R3 | c_e ≤ y 0 ∧ y 0 ≤ c₁ + δ_x ∧
      R_m - 1 / 8 ≤ max (|y 1 - 0|) (|y 2 - 0|) ∧ max (|y 1 - 0|) (|y 2 - 0|) ≤ R_m + 1 / 8}
    have hlt_ce : c_e < c₁ + δ_x := by dsimp [c_e]; linarith
    obtain ⟨hComp_neg, cells_neg, hPart_neg⟩ :=
      hFrameSlab (-(c₁ + δ_x)) (-c_e) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8)
        (by linarith) (by linarith) (by linarith)
    obtain ⟨hComp_pos, cells_pos, hPart_pos⟩ :=
      hFrameSlab c_e (c₁ + δ_x) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8)
        hlt_ce (by linarith) (by linarith)
    have hDisj_np : Disjoint E_neg E_pos := by
      rw [Set.disjoint_left]
      intro y hneg hpos
      linarith [hneg.2.1, hpos.1, hce_pos]
    have hEq_Eann : E_ann = E_neg ∪ E_pos := by
      ext y
      simp only [E_ann, hCann_eq, sqTubeShellDom, E_neg, E_pos, sub_zero,
        Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨hy0_hi, hr_lo, hr_hi⟩, hy0_lo⟩
        rcases abs_le.mp hy0_hi with ⟨h0a, h0b⟩
        rcases le_abs.mp hy0_lo with hpos | hneg
        · exact Or.inr ⟨hpos, h0b, hr_lo, hr_hi⟩
        · exact Or.inl ⟨h0a, by linarith, hr_lo, hr_hi⟩
      · rintro (⟨h0a, h0b, hr_lo, hr_hi⟩ | ⟨h0a, h0b, hr_lo, hr_hi⟩)
        · exact ⟨⟨abs_le.mpr ⟨h0a, by linarith⟩, hr_lo, hr_hi⟩,
            le_trans (by linarith) (neg_le_abs (y 0))⟩
        · exact ⟨⟨abs_le.mpr ⟨by linarith, h0b⟩, hr_lo, hr_hi⟩,
            le_trans h0a (le_abs_self (y 0))⟩
    rw [hEq_Eann]
    exact ⟨hComp_neg.union hComp_pos, cells_neg ++ cells_pos,
      hAppendPart hPart_neg hPart_pos (hDisj_np.mono interior_subset interior_subset)⟩
  obtain ⟨hComp_Eann, cells_Eann, hPart_Eann⟩ := hCompPart_Eann

  have hPA_Eann : IsPiecewiseAffineMapOn E_ann h_tilde := by
    refine hRestrPA E_ann
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ ((4 * m + 1 : ℕ) : ℝ) ∧ |x 2| ≤ ((4 * m + 1 : ℕ) : ℝ)}
      cells_Eann h_tilde hPart_Eann ?_ (hPA_ht (4 * m + 1) (by omega))
    rintro y ⟨⟨hy0_hi, _, hr_hi⟩, hy0_lo⟩
    rcases max_le_iff.mp hr_hi with ⟨h1, h2⟩
    have hcast : ((4 * m + 1 : ℕ) : ℝ) = R_m + 1 := by dsimp [R_m]; push_cast; ring
    rw [hcast]
    exact ⟨by dsimp [c_e, c₁, δ_x] at hy0_lo; linarith,
      by dsimp [c₁, δ_x] at hy0_hi; linarith, by linarith, by linarith⟩

  have hDisj_int_Dext : Disjoint (interior S_thin_mid) (interior E_ann) := by
    rw [Set.disjoint_left]
    intro y hy_S hy_E
    have hy0_le : |y 0| ≤ c_e := (interior_subset hy_S).1
    obtain ⟨δ_b, hδ_b, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_E
    let t_s : ℝ := min (1 / 2) (δ_b / (2 * (c_e + 1)))
    have ht_pos : 0 < t_s := lt_min (by norm_num) (div_pos hδ_b (by linarith))
    have ht_le_half : t_s ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t_s ≤ δ_b / (2 * (c_e + 1)) := min_le_right _ _
    let z : R3 := BraidClosure.mkR3 ((1 - t_s) * y 0) (y 1) (y 2)
    have hz_ball : z ∈ Metric.ball y δ_b := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖z - y‖ ≤ 2 * (t_s * c_e) := by
        refine hNorm_le_two_sup (z - y) (t_s * c_e) (mul_nonneg (le_of_lt ht_pos) (le_of_lt hce_pos))
          (fun i => ?_)
        fin_cases i
        · change |(1 - t_s) * y 0 - y 0| ≤ t_s * c_e
          have hEq0 : (1 - t_s) * y 0 - y 0 = -(t_s * y 0) := by ring
          rw [hEq0, abs_neg, abs_mul, abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_left hy0_le (le_of_lt ht_pos)
        · change |y 1 - y 1| ≤ t_s * c_e
          rw [sub_self, abs_zero]; exact mul_nonneg (le_of_lt ht_pos) (le_of_lt hce_pos)
        · change |y 2 - y 2| ≤ t_s * c_e
          rw [sub_self, abs_zero]; exact mul_nonneg (le_of_lt ht_pos) (le_of_lt hce_pos)
      have hprod : t_s * (2 * (c_e + 1)) ≤ δ_b :=
        (le_div_iff₀ (by linarith)).mp ht_le_div
      nlinarith
    have hz_E : z ∈ E_ann := interior_subset (hBall hz_ball)
    have hz0_ge : c_e ≤ |z 0| := hz_E.2
    change c_e ≤ |(1 - t_s) * y 0| at hz0_ge
    rw [abs_mul, abs_of_pos (by linarith)] at hz0_ge
    nlinarith

  let β_ext : R3 → R3 := fun y => if c_e ≤ |y 0| then h_tilde y else β_big y
  have hEqOn_Eann : Set.EqOn β_ext h_tilde E_ann := by
    intro y hy; dsimp only [β_ext]; simp only [hy.2, ↓reduceIte]
  have hEqOn_Sthin : Set.EqOn β_ext β_big S_thin_mid := by
    intro y hy
    by_cases hge : c_e ≤ |y 0|
    · dsimp only [β_ext]; simp only [hge, ↓reduceIte]
      exact (hCol_big y (hSub_Sthin_Cout hy)
        (le_trans (by dsimp [c_m2, c_e]; linarith) hge)).symm
    · dsimp only [β_ext]; simp only [hge, ↓reduceIte]
  have hPA_βext : IsPiecewiseAffineMapOn D_ext β_ext :=
    hTK.2.1 S_thin_mid E_ann β_ext β_big h_tilde
      hComp_Sthin.isClosed hComp_Eann.isClosed hDisj_int_Dext
      hPA_Sthin hPA_Eann hEqOn_Sthin hEqOn_Eann

  
  let proj_0 : R3 → R3 := fun y =>
    let r := max (|y 1|) (|y 2|)
    let c_s := R_m / r
    BraidClosure.mkR3 (y 0) (c_s * y 1) (c_s * y 2)

  have hBig_thin_props : ∀ y ∈ S_thin_mid,
      (|y 0| < c_e → |h_tilde_inv (β_big y) 0| < c_e) ∧
      |h_tilde_inv (β_big y) 0| < c₁ - δ_x ∧
      β_big y ∈ U_big ∧
      |h_tilde_inv (β_big y) 1 - y 1| ≤ 57 / 512 ∧
      |h_tilde_inv (β_big y) 2 - y 2| ≤ 57 / 512 := by
    intro y hy
    have hy0_le_ce : |y 0| ≤ c_e := hy.1
    have hy0_le_c1 : |y 0| ≤ c₁ := le_trans hy0_le_ce (by dsimp [c_e]; linarith)
    have hr_lo : R_m - ε_bi ≤ max (|y 1|) (|y 2|) := by simpa [sub_zero] using hy.2.1
    have hr_hi : max (|y 1|) (|y 2|) ≤ R_m + ε_bi := by simpa [sub_zero] using hy.2.2
    set r : ℝ := max (|y 1|) (|y 2|)
    have hr_pos : 0 < r := by linarith
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hc_pos : 0 < R_m / r := div_pos (by linarith) hr_pos
    have hy_Sraw : y ∈ S_big_raw := ⟨hy0_le_c1,
      by simp only [sub_zero]; linarith, by simp only [sub_zero]; linarith⟩
    have hproj_dom : proj_0 y ∈ sqTubeDom c₁ (0, 0) R_m := by
      refine ⟨hy0_le_c1, ?_⟩
      change max (|(R_m / r) * y 1 - 0|) (|(R_m / r) * y 2 - 0|) = R_m
      simp only [sub_zero, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
      exact div_mul_cancel₀ _ hr_ne
    have hproj_Sraw : proj_0 y ∈ S_big_raw :=
      ⟨hy0_le_c1, by rw [hproj_dom.2]; linarith, by rw [hproj_dom.2]; linarith⟩
    have hproj_diff : ∀ j : Fin 3, |y j - (proj_0 y) j| ≤ ε_bi := by
      intro j
      fin_cases j
      · change |y 0 - y 0| ≤ ε_bi; simp [le_of_lt hε_bi_pos]
      · change |y 1 - (R_m / r) * y 1| ≤ ε_bi
        have hEq1 : y 1 - (R_m / r) * y 1 = ((r - R_m) / r) * y 1 := by field_simp [hr_ne]
        rw [hEq1, abs_mul, abs_div, abs_of_pos hr_pos, div_mul_eq_mul_div, div_le_iff₀ hr_pos]
        have h1_le : |y 1| ≤ r := le_max_left _ _
        have hr_d : |r - R_m| ≤ ε_bi := abs_le.mpr ⟨by linarith, by linarith⟩
        exact le_trans (mul_le_mul_of_nonneg_left h1_le (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hr_d (le_of_lt hr_pos))
      · change |y 2 - (R_m / r) * y 2| ≤ ε_bi
        have hEq2 : y 2 - (R_m / r) * y 2 = ((r - R_m) / r) * y 2 := by field_simp [hr_ne]
        rw [hEq2, abs_mul, abs_div, abs_of_pos hr_pos, div_mul_eq_mul_div, div_le_iff₀ hr_pos]
        have h2_le : |y 2| ≤ r := le_max_right _ _
        have hr_d : |r - R_m| ≤ ε_bi := abs_le.mpr ⟨by linarith, by linarith⟩
        exact le_trans (mul_le_mul_of_nonneg_left h2_le (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hr_d (le_of_lt hr_pos))
    have hdist_lt : dist y (proj_0 y) < δ_uc2 := by
      rw [dist_eq_norm]
      have hle : ‖y - proj_0 y‖ ≤ 2 * ε_bi :=
        hNorm_le_two_sup (y - proj_0 y) ε_bi (le_of_lt hε_bi_pos) hproj_diff
      linarith
    have huc_dist : dist (g_big y) (g_big (proj_0 y)) < τ₂ :=
      hUC2 y hy_Sraw (proj_0 y) hproj_Sraw hdist_lt
    rw [dist_eq_norm] at huc_dist
    have hEq_fc : g_big (proj_0 y) = h_tilde_inv (f_c (proj_0 y)) := by
      change h_tilde_inv (β_big (proj_0 y)) = h_tilde_inv (f_c (proj_0 y))
      rw [hOnDom_big (proj_0 y) hproj_dom]
    have hClose : ∀ i : Fin 3, |h_tilde_inv (β_big y) i - h_tilde_inv (f_c (proj_0 y)) i| < τ₂ := by
      intro i
      rw [← hEq_fc]
      exact lt_of_le_of_lt (hCoord_le_norm (g_big y - g_big (proj_0 y)) i) huc_dist
    have hGuard_ce : |y 0| ≤ c_m2 → |h_tilde_inv (β_big y) 0| < c_e := by
      intro hle_m2
      have hproj0 : (proj_0 y) 0 = y 0 := rfl
      have hfc0_le : |h_tilde_inv (f_c (proj_0 y)) 0| ≤ c_m2 := by
        rcases le_total (|y 0|) c_d with hle_cd | hge_cd
        · rcases hLe_fc (proj_0 y) hproj_dom (by rwa [hproj0]) with ⟨u, hu, hEq⟩
          rw [← hEq, hLeft_ht]; exact le_trans hu (le_of_lt hCut2.2.1)
        · rw [hCol_fc (proj_0 y) hproj_dom (by rwa [hproj0]), hLeft_ht, hproj0]
          exact hle_m2
      have hd0_lt : |h_tilde_inv (β_big y) 0 - h_tilde_inv (f_c (proj_0 y)) 0| < (c_e - c_m2) / 2 :=
        lt_of_lt_of_le (hClose 0) (min_le_left _ _)
      have htri : |h_tilde_inv (β_big y) 0| ≤
          |h_tilde_inv (f_c (proj_0 y)) 0| +
          |h_tilde_inv (β_big y) 0 - h_tilde_inv (f_c (proj_0 y)) 0| := by
        calc |h_tilde_inv (β_big y) 0|
            = |h_tilde_inv (f_c (proj_0 y)) 0 +
               (h_tilde_inv (β_big y) 0 - h_tilde_inv (f_c (proj_0 y)) 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hlt_m2_ce : c_m2 < c_e := by dsimp [c_m2, c_e]; linarith
      linarith
    have h0_lt_ce : |y 0| < c_e → |h_tilde_inv (β_big y) 0| < c_e := by
      intro hlt_ce
      rcases le_total (|y 0|) c_m2 with hle_m2 | hge_m2
      · exact hGuard_ce hle_m2
      · rw [hCol_big y (hSub_Sthin_Cout hy) hge_m2, hLeft_ht]; exact hlt_ce
    have h0_lt_c1dx : |h_tilde_inv (β_big y) 0| < c₁ - δ_x := by
      rcases le_total (|y 0|) c_m2 with hle_m2 | hge_m2
      · exact lt_trans (hGuard_ce hle_m2) (by dsimp [c_e]; linarith)
      · rw [hCol_big y (hSub_Sthin_Cout hy) hge_m2, hLeft_ht]
        exact lt_of_le_of_lt hy0_le_ce (by dsimp [c_e]; linarith)
    obtain ⟨hfc1, hfc2⟩ := hDrift_fc (proj_0 y) hproj_dom
    have hDrift1 : |h_tilde_inv (β_big y) 1 - y 1| ≤ 57 / 512 := by
      have hc1_lt : |h_tilde_inv (β_big y) 1 - h_tilde_inv (f_c (proj_0 y)) 1| < 1 / 64 :=
        lt_of_lt_of_le (hClose 1) (min_le_right _ _)
      have hp1_le : |(proj_0 y) 1 - y 1| ≤ 1 / 64 := by
        rw [abs_sub_comm]; exact le_trans (hproj_diff 1) hε_bi_le_64
      have htri : |h_tilde_inv (β_big y) 1 - y 1| ≤
          |h_tilde_inv (β_big y) 1 - h_tilde_inv (f_c (proj_0 y)) 1| +
          |h_tilde_inv (f_c (proj_0 y)) 1 - (proj_0 y) 1| +
          |(proj_0 y) 1 - y 1| := by
        calc |h_tilde_inv (β_big y) 1 - y 1|
            = |(h_tilde_inv (β_big y) 1 - h_tilde_inv (f_c (proj_0 y)) 1) +
               ((h_tilde_inv (f_c (proj_0 y)) 1 - (proj_0 y) 1) + ((proj_0 y) 1 - y 1))| := by ring_nf
          _ ≤ |h_tilde_inv (β_big y) 1 - h_tilde_inv (f_c (proj_0 y)) 1| +
              |(h_tilde_inv (f_c (proj_0 y)) 1 - (proj_0 y) 1) + ((proj_0 y) 1 - y 1)| := abs_add_le _ _
          _ ≤ _ := by linarith [abs_add_le (h_tilde_inv (f_c (proj_0 y)) 1 - (proj_0 y) 1) ((proj_0 y) 1 - y 1)]
      linarith
    have hDrift2 : |h_tilde_inv (β_big y) 2 - y 2| ≤ 57 / 512 := by
      have hc2_lt : |h_tilde_inv (β_big y) 2 - h_tilde_inv (f_c (proj_0 y)) 2| < 1 / 64 :=
        lt_of_lt_of_le (hClose 2) (min_le_right _ _)
      have hp2_le : |(proj_0 y) 2 - y 2| ≤ 1 / 64 := by
        rw [abs_sub_comm]; exact le_trans (hproj_diff 2) hε_bi_le_64
      have htri : |h_tilde_inv (β_big y) 2 - y 2| ≤
          |h_tilde_inv (β_big y) 2 - h_tilde_inv (f_c (proj_0 y)) 2| +
          |h_tilde_inv (f_c (proj_0 y)) 2 - (proj_0 y) 2| +
          |(proj_0 y) 2 - y 2| := by
        calc |h_tilde_inv (β_big y) 2 - y 2|
            = |(h_tilde_inv (β_big y) 2 - h_tilde_inv (f_c (proj_0 y)) 2) +
               ((h_tilde_inv (f_c (proj_0 y)) 2 - (proj_0 y) 2) + ((proj_0 y) 2 - y 2))| := by ring_nf
          _ ≤ |h_tilde_inv (β_big y) 2 - h_tilde_inv (f_c (proj_0 y)) 2| +
              |(h_tilde_inv (f_c (proj_0 y)) 2 - (proj_0 y) 2) + ((proj_0 y) 2 - y 2)| := abs_add_le _ _
          _ ≤ _ := by linarith [abs_add_le (h_tilde_inv (f_c (proj_0 y)) 2 - (proj_0 y) 2) ((proj_0 y) 2 - y 2)]
      linarith
    exact ⟨h0_lt_ce, h0_lt_c1dx, hSubU_big (Set.mem_image_of_mem β_big hy_Sraw), hDrift1, hDrift2⟩

  have hInj_βext : Set.InjOn β_ext D_ext := by
    intro y₁ hy₁ y₂ hy₂ hEq
    by_cases h1 : c_e ≤ |y₁ 0| <;> by_cases h2 : c_e ≤ |y₂ 0|
    · dsimp only [β_ext] at hEq; simp only [h1, h2, ↓reduceIte] at hEq
      exact hInj_ht hEq
    · exfalso
      have hy₂_S : y₂ ∈ S_thin_mid := by
        rcases hy₂ with hS | hE
        · exact hS
        · exact absurd hE.2 h2
      dsimp only [β_ext] at hEq; simp only [h1, h2, ↓reduceIte] at hEq
      have hlt : |h_tilde_inv (β_big y₂) 0| < c_e :=
        (hBig_thin_props y₂ hy₂_S).1 (not_le.mp h2)
      rw [← hEq, hLeft_ht] at hlt
      linarith
    · exfalso
      have hy₁_S : y₁ ∈ S_thin_mid := by
        rcases hy₁ with hS | hE
        · exact hS
        · exact absurd hE.2 h1
      dsimp only [β_ext] at hEq; simp only [h1, h2, ↓reduceIte] at hEq
      have hlt : |h_tilde_inv (β_big y₁) 0| < c_e :=
        (hBig_thin_props y₁ hy₁_S).1 (not_le.mp h1)
      rw [hEq, hLeft_ht] at hlt
      linarith
    · have hy₁_S : y₁ ∈ S_thin_mid := by
        rcases hy₁ with hS | hE; exact hS; exact absurd hE.2 h1
      have hy₂_S : y₂ ∈ S_thin_mid := by
        rcases hy₂ with hS | hE; exact hS; exact absurd hE.2 h2
      dsimp only [β_ext] at hEq; simp only [h1, h2, ↓reduceIte] at hEq
      calc y₁ = β_big_inv (β_big y₁) := (hPL_big.2.2.2.2.1 y₁ (hSub_Sthin_Cout hy₁_S)).symm
        _ = β_big_inv (β_big y₂) := by rw [hEq]
        _ = y₂ := hPL_big.2.2.2.2.1 y₂ (hSub_Sthin_Cout hy₂_S)

  
  let sqFlarePos : ℝ → ℝ → ℝ → ℝ := fun M Mp u =>
    max ((1 / 2 : ℝ) * u) (min (2 * u) (u + Mp - M))
  let sqFlareCoord : ℝ → ℝ → ℝ → ℝ := fun M Mp t =>
    sqFlarePos M Mp (max 0 t) - sqFlarePos M Mp (max 0 (-t))

  have hSqFlarePos_props : ∀ M Mp t : ℝ, 0 ≤ t →
      0 ≤ sqFlarePos M Mp t ∧
      (t = 0 → sqFlarePos M Mp t = 0) ∧
      sqFlarePos Mp M (sqFlarePos M Mp t) = t ∧
      |sqFlarePos M Mp t - t| ≤ |Mp - M| := by
    intro M Mp t ht
    dsimp only [sqFlarePos]
    refine ⟨le_trans (by linarith) (le_max_left _ _), ?_, ?_, ?_⟩
    · rintro rfl
      have hm : min ((2 : ℝ) * 0) (0 + Mp - M) ≤ 0 := le_trans (min_le_left _ _) (by norm_num)
      simpa using max_eq_left hm
    · rcases le_total (Mp - M) (-(1 / 2 : ℝ) * t) with h1 | h1
      · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
        have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = (1 / 2 : ℝ) * t := by
          rw [hm1]; exact max_eq_left (by linarith)
        rw [hx1]
        have hm2 : min (2 * ((1 / 2 : ℝ) * t)) ((1 / 2 : ℝ) * t + M - Mp) = t := by
          have : 2 * ((1 / 2 : ℝ) * t) = t := by ring
          rw [this]; exact min_eq_left (by linarith)
        rw [hm2]; exact max_eq_right (by linarith)
      · rcases le_total (Mp - M) t with h2 | h2
        · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = t + Mp - M := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hsub : (t + Mp - M) + M - Mp = t := by ring
          rw [hsub]
          have hm2 : min (2 * (t + Mp - M)) t = t := min_eq_right (by linarith)
          rw [hm2]; exact max_eq_right (by linarith)
        · have hm1 : min (2 * t) (t + Mp - M) = 2 * t := min_eq_left (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = 2 * t := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hm2 : min (2 * (2 * t)) (2 * t + M - Mp) = 2 * t + M - Mp :=
            min_eq_right (by linarith)
          rw [hm2]
          have hhalf : (1 / 2 : ℝ) * (2 * t) = t := by ring
          rw [hhalf]; exact max_eq_left (by linarith)
    · rcases le_total (Mp - M) (-(1 / 2 : ℝ) * t) with h1 | h1
      · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
        rw [hm1, max_eq_left (by linarith)]
        have habs : |Mp - M| = -(Mp - M) := abs_of_nonpos (by linarith)
        rw [habs, abs_le]; constructor <;> linarith
      · rcases le_total (Mp - M) t with h2 | h2
        · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
          rw [hm1, max_eq_right (by linarith)]
          have hsub : t + Mp - M - t = Mp - M := by ring
          exact le_of_eq (congrArg abs hsub)
        · have hm1 : min (2 * t) (t + Mp - M) = 2 * t := min_eq_left (by linarith)
          rw [hm1, max_eq_right (by linarith)]
          have habs : |Mp - M| = Mp - M := abs_of_nonneg (by linarith)
          rw [habs, abs_le]; constructor <;> linarith

  have hSqFlareCoord_props : ∀ M Mp t : ℝ,
      |sqFlareCoord M Mp t| = sqFlarePos M Mp (|t|) ∧
      sqFlareCoord Mp M (sqFlareCoord M Mp t) = t ∧
      sqFlareCoord M M t = t ∧
      |sqFlareCoord M Mp t - t| ≤ |Mp - M| := by
    intro M Mp t
    have h0_fwd := (hSqFlarePos_props M Mp 0 le_rfl).2.1 rfl
    have h0_inv := (hSqFlarePos_props Mp M 0 le_rfl).2.1 rfl
    have h0_id := (hSqFlarePos_props M M 0 le_rfl).2.1 rfl
    rcases le_total 0 t with ht | ht
    · obtain ⟨hnonneg, _, hinv, hlip⟩ := hSqFlarePos_props M Mp t ht
      have heq : sqFlareCoord M Mp t = sqFlarePos M Mp t := by
        dsimp only [sqFlareCoord]
        rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), h0_fwd, sub_zero]
      rw [heq, abs_of_nonneg ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_, ?_, hlip⟩
      · dsimp only [sqFlareCoord]
        rw [max_eq_right hnonneg, max_eq_left (by linarith : -sqFlarePos M Mp t ≤ 0),
          h0_inv, sub_zero, hinv]
      · dsimp only [sqFlareCoord]
        rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), h0_id, sub_zero]
        dsimp only [sqFlarePos]
        have hsub : t + M - M = t := by ring
        rw [hsub, min_eq_right (by linarith), max_eq_right (by linarith)]
    · obtain ⟨hnonneg, _, hinv, hlip⟩ := hSqFlarePos_props M Mp (-t) (by linarith)
      have heq : sqFlareCoord M Mp t = -sqFlarePos M Mp (-t) := by
        dsimp only [sqFlareCoord]
        rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), h0_fwd, zero_sub]
      rw [heq, abs_neg, abs_of_nonpos ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · dsimp only [sqFlareCoord]
        rw [max_eq_left (by linarith : -sqFlarePos M Mp (-t) ≤ 0),
          neg_neg, max_eq_right hnonneg, h0_inv, zero_sub, hinv, neg_neg]
      · dsimp only [sqFlareCoord]
        rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), h0_id, zero_sub]
        dsimp only [sqFlarePos]
        have hsub : -t + M - M = -t := by ring
        rw [hsub, min_eq_right (by linarith), max_eq_right (by linarith), neg_neg]
      · have hrev : -sqFlarePos M Mp (-t) - t = -(sqFlarePos M Mp (-t) - (-t)) := by ring
        rw [hrev, abs_neg]; exact hlip

  have hSqFlareMax : ∀ M Mp x₁ x₂ : ℝ,
      0 ≤ M → (1 / 2 : ℝ) * M ≤ Mp → Mp ≤ 2 * M →
      max (|x₁|) (|x₂|) = M →
      max (|sqFlareCoord M Mp x₁|) (|sqFlareCoord M Mp x₂|) = Mp := by
    intro M Mp x₁ x₂ hM0 hMp_lo hMp_hi hMax
    rw [(hSqFlareCoord_props M Mp x₁).1, (hSqFlareCoord_props M Mp x₂).1]
    have hMono : ∀ a b : ℝ, a ≤ b → sqFlarePos M Mp a ≤ sqFlarePos M Mp b := by
      intro a b hab
      dsimp only [sqFlarePos]
      exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))
    have hAtM : sqFlarePos M Mp M = Mp := by
      dsimp only [sqFlarePos]
      have hsub : M + Mp - M = Mp := by ring
      rw [hsub, min_eq_right hMp_hi, max_eq_right hMp_lo]
    rcases le_total (|x₁|) (|x₂|) with h12 | h21
    · have hM2 : |x₂| = M := by rw [← hMax, max_eq_right h12]
      rw [max_eq_right (hMono _ _ h12), hM2, hAtM]
    · have hM1 : |x₁| = M := by rw [← hMax, max_eq_left h21]
      rw [max_eq_left (hMono _ _ h21), hM1, hAtM]

  let s_fl : ℝ := 8 * ε_bi
  have hs_fl_pos : 0 < s_fl := by dsimp [s_fl]; linarith
  have hs_fl_lt1 : s_fl < 1 := by dsimp [s_fl]; linarith

  let u_fl : ℝ → ℝ := fun t₀ =>
    max 0 (min 1 (((δ_x / 8)⁻¹) * (|t₀| - c_e)))
  let collarFlareRadFwd : ℝ → ℝ → ℝ := fun u M =>
    let d := M - R_m
    let dp := max 0 d
    let dm := max 0 (-d)
    let θ := (1 / 8 : ℝ) * (1 - u)
    R_m + max (s_fl * dp) (dp - θ) - max (s_fl * dm) (dm - θ)
  let collarFlareRadInv : ℝ → ℝ → ℝ := fun u Mp =>
    let w := Mp - R_m
    let wp := max 0 w
    let wm := max 0 (-w)
    let θ := (1 / 8 : ℝ) * (1 - u)
    R_m + min (wp / s_fl) (wp + θ) - min (wm / s_fl) (wm + θ)

  have hRad_props : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ M ∈ Set.Icc (R_m - 1 / 8) (R_m + 1 / 8),
      let Mp := collarFlareRadFwd u M
      collarFlareRadInv u Mp = M ∧
      Mp ∈ Set.Icc (R_m - 1 / 8) (R_m + 1 / 8) ∧
      |Mp - M| ≤ 1 / 8 ∧
      (u = 0 → Mp ∈ Set.Icc (R_m - ε_bi) (R_m + ε_bi)) ∧
      (u = 1 → Mp = M) ∧
      (M = R_m → Mp = R_m) := by
    intro u ⟨hu0, hu1⟩ M ⟨hM_lo, hM_hi⟩
    dsimp only
    let θ : ℝ := (1 / 8 : ℝ) * (1 - u)
    have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ_le : θ ≤ 1 / 8 := by dsimp [θ]; linarith
    have hs_ne : s_fl ≠ 0 := ne_of_gt hs_fl_pos
    have hHalf_inv : ∀ v : ℝ, 0 ≤ v →
        min ((max (s_fl * v) (v - θ)) / s_fl) ((max (s_fl * v) (v - θ)) + θ) = v := by
      intro v hv
      set w := max (s_fl * v) (v - θ)
      have hw_div : v ≤ w / s_fl :=
        (le_div_iff₀ hs_fl_pos).mpr (by rw [mul_comm]; exact le_max_left _ _)
      have hw_add : v ≤ w + θ := by linarith [le_max_right (s_fl * v) (v - θ)]
      have hge : v ≤ min (w / s_fl) (w + θ) := le_min hw_div hw_add
      have hle : min (w / s_fl) (w + θ) ≤ v := by
        rcases max_choice (s_fl * v) (v - θ) with hw1 | hw2
        · refine le_trans (min_le_left _ _) (le_of_eq ?_)
          dsimp only [w]; rw [hw1, mul_div_cancel_left₀ v hs_ne]
        · refine le_trans (min_le_right _ _) ?_
          dsimp only [w]; rw [hw2]; linarith
      exact le_antisymm hle hge
    have hHalf0_fwd : max (s_fl * (0 : ℝ)) ((0 : ℝ) - θ) = 0 := by
      rw [mul_zero, zero_sub]; exact max_eq_left (by linarith)
    have hHalf0_inv : min ((0 : ℝ) / s_fl) ((0 : ℝ) + θ) = 0 := by
      rw [zero_div, zero_add]; exact min_eq_left hθ_nonneg
    set d : ℝ := M - R_m
    rcases le_total 0 d with hd | hd
    · have hv_le : d ≤ 1 / 8 := by dsimp [d]; linarith
      let w := max (s_fl * d) (d - θ)
      have hw_nonneg : 0 ≤ w := le_trans (mul_nonneg (le_of_lt hs_fl_pos) hd) (le_max_left _ _)
      have hw_le_d : w ≤ d := max_le (by nlinarith) (by linarith)
      have hMp_eq : collarFlareRadFwd u M = R_m + w := by
        dsimp only [collarFlareRadFwd]
        rw [max_eq_right hd, max_eq_left (by linarith : -d ≤ 0), hHalf0_fwd, sub_zero]
      rw [hMp_eq]
      refine ⟨?_, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
      · dsimp only [collarFlareRadInv]
        have hsub : R_m + w - R_m = w := by ring
        rw [hsub, max_eq_right hw_nonneg, max_eq_left (by linarith : -w ≤ 0),
          hHalf0_inv, sub_zero, hHalf_inv d hd]
        dsimp [d]; ring
      · have hdiff : R_m + w - M = w - d := by dsimp [d]; ring
        rw [hdiff, abs_le]; constructor <;> linarith
      · intro hu_zero
        have hθ_eq : θ = 1 / 8 := by dsimp [θ]; rw [hu_zero]; ring
        have hw_eq : w = s_fl * d := by
          dsimp [w]; rw [hθ_eq]; exact max_eq_left (by nlinarith)
        rw [hw_eq]; dsimp [s_fl]
        exact ⟨by nlinarith, by nlinarith⟩
      · intro hu_one
        have hθ_eq : θ = 0 := by dsimp [θ]; rw [hu_one]; ring
        have hw_eq : w = d := by
          dsimp [w]; rw [hθ_eq, sub_zero]; exact max_eq_right (by nlinarith)
        rw [hw_eq]; dsimp [d]; ring
      · intro hM_eq
        have hd0 : d = 0 := by dsimp [d]; linarith
        have hw0 : w = 0 := le_antisymm (hd0 ▸ hw_le_d) hw_nonneg
        rw [hw0, add_zero]
    · set v : ℝ := -d
      have hv_nonneg : 0 ≤ v := by dsimp [v]; linarith
      have hv_le : v ≤ 1 / 8 := by dsimp [v, d]; linarith
      let w := max (s_fl * v) (v - θ)
      have hw_nonneg : 0 ≤ w :=
        le_trans (mul_nonneg (le_of_lt hs_fl_pos) hv_nonneg) (le_max_left _ _)
      have hw_le_v : w ≤ v := max_le (by nlinarith) (by linarith)
      have hMp_eq : collarFlareRadFwd u M = R_m - w := by
        dsimp only [collarFlareRadFwd]
        rw [max_eq_left hd, show -(M - R_m) = v from rfl, max_eq_right hv_nonneg, hHalf0_fwd]
        ring
      rw [hMp_eq]
      refine ⟨?_, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
      · dsimp only [collarFlareRadInv]
        have hsub : R_m - w - R_m = -w := by ring
        rw [hsub, max_eq_left (by linarith : -w ≤ 0), neg_neg, max_eq_right hw_nonneg,
          hHalf0_inv, hHalf_inv v hv_nonneg]
        dsimp [v, d]; ring
      · have hdiff : R_m - w - M = v - w := by dsimp [v, d]; ring
        rw [hdiff, abs_le]; constructor <;> linarith
      · intro hu_zero
        have hθ_eq : θ = 1 / 8 := by dsimp [θ]; rw [hu_zero]; ring
        have hw_eq : w = s_fl * v := by
          dsimp [w]; rw [hθ_eq]; exact max_eq_left (by nlinarith)
        rw [hw_eq]; dsimp [s_fl]
        exact ⟨by nlinarith, by nlinarith⟩
      · intro hu_one
        have hθ_eq : θ = 0 := by dsimp [θ]; rw [hu_one]; ring
        have hw_eq : w = v := by
          dsimp [w]; rw [hθ_eq, sub_zero]; exact max_eq_right (by nlinarith)
        rw [hw_eq]; dsimp [v, d]; ring
      · intro hM_eq
        have hv0 : v = 0 := by dsimp [v, d]; linarith
        have hw0 : w = 0 := le_antisymm (hv0 ▸ hw_le_v) hw_nonneg
        rw [hw0, sub_zero]

  let collarFlare3DFwd : R3 → R3 := fun x =>
    let M := max (|x 1|) (|x 2|)
    let Mp := collarFlareRadFwd (u_fl (x 0)) M
    BraidClosure.mkR3 (x 0) (sqFlareCoord M Mp (x 1)) (sqFlareCoord M Mp (x 2))
  let collarFlare3DInv : R3 → R3 := fun y =>
    let Mp := max (|y 1|) (|y 2|)
    let M := collarFlareRadInv (u_fl (y 0)) Mp
    BraidClosure.mkR3 (y 0) (sqFlareCoord Mp M (y 1)) (sqFlareCoord Mp M (y 2))

  have hu_fl_props : ∀ t₀ : ℝ,
      u_fl t₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      (|t₀| ≤ c_e → u_fl t₀ = 0) ∧
      (c₁ - δ_x ≤ |t₀| → u_fl t₀ = 1) := by
    intro t₀
    have hdx8_pos : 0 < δ_x / 8 := by linarith
    refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, ?_⟩
    · intro hle
      dsimp only [u_fl]
      have hnonpos : ((δ_x / 8)⁻¹) * (|t₀| - c_e) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hdx8_pos)) (by linarith)
      rw [min_eq_right (by linarith), max_eq_left hnonpos]
    · intro hge
      dsimp only [u_fl]
      have hdiff_ge : δ_x / 8 ≤ |t₀| - c_e := by dsimp [c_e]; linarith
      have hdx8_ne : δ_x / 8 ≠ 0 := ne_of_gt hdx8_pos
      have hge1 : 1 ≤ ((δ_x / 8)⁻¹) * (|t₀| - c_e) := by
        calc (1 : ℝ) = ((δ_x / 8)⁻¹) * (δ_x / 8) := (inv_mul_cancel₀ hdx8_ne).symm
          _ ≤ ((δ_x / 8)⁻¹) * (|t₀| - c_e) :=
            mul_le_mul_of_nonneg_left hdiff_ge (inv_nonneg.mpr (le_of_lt hdx8_pos))
      rw [min_eq_left hge1, max_eq_right zero_le_one]

  have hFlare_on_Cann : ∀ x ∈ C_ann,
      collarFlare3DInv (collarFlare3DFwd x) = x ∧
      collarFlare3DFwd x ∈ D_ext ∧
      (c₁ - δ_x ≤ |x 0| → collarFlare3DFwd x = x) ∧
      (max (|x 1|) (|x 2|) = R_m → collarFlare3DFwd x = x) ∧
      |(collarFlare3DFwd x) 1 - x 1| ≤ 1 / 8 ∧
      |(collarFlare3DFwd x) 2 - x 2| ≤ 1 / 8 := by
    intro x hx
    have hx' : x ∈ sqTubeShellDom (c₁ + δ_x) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8) := hCann_eq ▸ hx
    have hx0_hi : |x 0| ≤ c₁ + δ_x := hx'.1
    set M : ℝ := max (|x 1|) (|x 2|)
    have hM_Icc : M ∈ Set.Icc (R_m - 1 / 8) (R_m + 1 / 8) :=
      ⟨by simpa only [sub_zero] using hx'.2.1, by simpa only [sub_zero] using hx'.2.2⟩
    obtain ⟨hu_Icc, hu_le_ce, hu_ge_col⟩ := hu_fl_props (x 0)
    obtain ⟨hRad_inv, hMp_Icc, hMp_diff, hMp_u0, hMp_u1, hMp_Rm⟩ :=
      hRad_props (u_fl (x 0)) hu_Icc M hM_Icc
    set Mp : ℝ := collarFlareRadFwd (u_fl (x 0)) M
    have hMax_y : max (|(collarFlare3DFwd x) 1|) (|(collarFlare3DFwd x) 2|) = Mp :=
      hSqFlareMax M Mp (x 1) (x 2) (by linarith [hM_Icc.1])
        (by linarith [hM_Icc.2, hMp_Icc.1]) (by linarith [hM_Icc.1, hMp_Icc.2]) rfl
    have hy0_eq : (collarFlare3DFwd x) 0 = x 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · rfl
      · dsimp only [collarFlare3DInv]
        rw [hy0_eq, hMax_y, hRad_inv]
        exact (hSqFlareCoord_props M Mp (x 1)).2.1
      · dsimp only [collarFlare3DInv]
        rw [hy0_eq, hMax_y, hRad_inv]
        exact (hSqFlareCoord_props M Mp (x 2)).2.1
    · rcases le_total (|x 0|) c_e with hle_ce | hge_ce
      · left
        obtain ⟨hlo_bi, hhi_bi⟩ := hMp_u0 (hu_le_ce hle_ce)
        exact ⟨hle_ce, by simp only [sub_zero, hMax_y]; exact hlo_bi,
          by simp only [sub_zero, hMax_y]; exact hhi_bi⟩
      · right
        refine ⟨hCann_eq.symm ▸ ⟨hx0_hi, ?_, ?_⟩, hge_ce⟩
        · simp only [sub_zero, hMax_y]; exact hMp_Icc.1
        · simp only [sub_zero, hMax_y]; exact hMp_Icc.2
    · intro hcol
      have hMp_id : Mp = M := hMp_u1 (hu_ge_col hcol)
      ext i; fin_cases i
      · rfl
      · change sqFlareCoord M Mp (x 1) = x 1
        rw [hMp_id]; exact (hSqFlareCoord_props M M (x 1)).2.2.1
      · change sqFlareCoord M Mp (x 2) = x 2
        rw [hMp_id]; exact (hSqFlareCoord_props M M (x 2)).2.2.1
    · intro hMRm
      have hMp_id : Mp = M := (hMp_Rm hMRm).trans hMRm.symm
      ext i; fin_cases i
      · rfl
      · change sqFlareCoord M Mp (x 1) = x 1
        rw [hMp_id]; exact (hSqFlareCoord_props M M (x 1)).2.2.1
      · change sqFlareCoord M Mp (x 2) = x 2
        rw [hMp_id]; exact (hSqFlareCoord_props M M (x 2)).2.2.1
    · exact le_trans (hSqFlareCoord_props M Mp (x 1)).2.2.2 hMp_diff
    · exact le_trans (hSqFlareCoord_props M Mp (x 2)).2.2.2 hMp_diff

  have hPA_flare : IsPiecewiseAffineMapOn C_ann collarFlare3DFwd := by
    have hGPA_ufl : IsGlobalPA (fun x : R3 => u_fl (x 0)) :=
      hGPA_max (hGPA_const 0)
        (hGPA_min (hGPA_const 1)
          (hGPA_smul ((δ_x / 8)⁻¹) _
            (hGPA_sub (hGPA_abs (hGPA_coord 0)) (hGPA_const c_e))))
    let M_fn : R3 → ℝ := fun x => max (|x 1|) (|x 2|)
    have hGPA_M : IsGlobalPA M_fn :=
      hGPA_max (hGPA_abs (hGPA_coord 1)) (hGPA_abs (hGPA_coord 2))
    let d_fn : R3 → ℝ := fun x => M_fn x - R_m
    have hGPA_d : IsGlobalPA d_fn := hGPA_sub hGPA_M (hGPA_const R_m)
    let dp_fn : R3 → ℝ := fun x => max 0 (d_fn x)
    let dm_fn : R3 → ℝ := fun x => max 0 (-d_fn x)
    have hGPA_dp : IsGlobalPA dp_fn := hGPA_max (hGPA_const 0) hGPA_d
    have hGPA_dm : IsGlobalPA dm_fn := hGPA_max (hGPA_const 0) (hGPA_neg hGPA_d)
    let θ_fn : R3 → ℝ := fun x => (1 / 8 : ℝ) * (1 - u_fl (x 0))
    have hGPA_θ : IsGlobalPA θ_fn :=
      hGPA_smul (1 / 8) _ (hGPA_sub (hGPA_const 1) hGPA_ufl)
    let Mp_fn : R3 → ℝ := fun x => collarFlareRadFwd (u_fl (x 0)) (M_fn x)
    have hGPA_Mp : IsGlobalPA Mp_fn :=
      hGPA_sub
        (hGPA_add (hGPA_const R_m)
          (hGPA_max (hGPA_smul s_fl _ hGPA_dp) (hGPA_sub hGPA_dp hGPA_θ)))
        (hGPA_max (hGPA_smul s_fl _ hGPA_dm) (hGPA_sub hGPA_dm hGPA_θ))
    have hGPA_sqPos : ∀ {g : R3 → ℝ}, IsGlobalPA g →
        IsGlobalPA (fun x => sqFlarePos (M_fn x) (Mp_fn x) (g x)) := fun hg =>
      hGPA_max (hGPA_smul (1 / 2) _ hg)
        (hGPA_min (hGPA_smul 2 _ hg) (hGPA_sub (hGPA_add hg hGPA_Mp) hGPA_M))
    have hGPA_sqCoord : ∀ k : Fin 3,
        IsGlobalPA (fun x => sqFlareCoord (M_fn x) (Mp_fn x) (x k)) := fun k =>
      hGPA_sub (hGPA_sqPos (hGPA_max (hGPA_const 0) (hGPA_coord k)))
        (hGPA_sqPos (hGPA_max (hGPA_const 0) (hGPA_neg (hGPA_coord k))))
    exact hGPA_vec C_ann cells_Cann (fun x => x 0)
      (fun x => sqFlareCoord (M_fn x) (Mp_fn x) (x 1))
      (fun x => sqFlareCoord (M_fn x) (Mp_fn x) (x 2))
      hPart_Cann (hGPA_coord 0) (hGPA_sqCoord 1) (hGPA_sqCoord 2)

  have hInj_flare : Set.InjOn collarFlare3DFwd C_ann := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = collarFlare3DInv (collarFlare3DFwd x₁) := (hFlare_on_Cann x₁ hx₁).1.symm
      _ = collarFlare3DInv (collarFlare3DFwd x₂) := by rw [hEq]
      _ = x₂ := (hFlare_on_Cann x₂ hx₂).1

  have hMaps_flare : Set.MapsTo collarFlare3DFwd C_ann D_ext :=
    fun x hx => (hFlare_on_Cann x hx).2.1

  let α_m : R3 → R3 := fun x => β_ext (collarFlare3DFwd x)
  have hPA_αm : IsPiecewiseAffineMapOn C_ann α_m :=
    hTK.1 C_ann D_ext collarFlare3DFwd β_ext hPA_flare hMaps_flare hPA_βext
  have hInj_αm : Set.InjOn α_m C_ann :=
    hInj_βext.comp hInj_flare hMaps_flare

  obtain ⟨α_m_inv, hPA_αm_inv, hLeft_αm, hRight_αm⟩ :=
    hCollarInv C_ann α_m hComp_Cann hPA_αm hInj_αm
  have hPL_αm : IsPLHomeoOn C_ann (α_m '' C_ann) α_m α_m_inv :=
    ⟨hPA_αm, hPA_αm_inv, Set.mapsTo_image _ _,
      by rintro z ⟨x, hx, rfl⟩; rwa [hLeft_αm x hx], hLeft_αm, hRight_αm⟩

  
  have hα_bundle :
      IsPLHomeoOn C_ann (α_m '' C_ann) α_m α_m_inv ∧
      α_m '' C_ann ⊆ h_tilde '' {x : R3 | |x 0| ≤ c₁ + δ_x ∧
        R_m - 1 / 2 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < R_m + 1 / 2} ∧
      α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ⊆
        h_tilde '' {x : R3 | |x 0| ≤ c₁ ∧
          R_m - 1 / 32 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < R_m + 1 / 32} ∧
      (∀ x ∈ C_ann, c₁ - δ_x ≤ |x 0| → α_m x = h_tilde x) ∧
      (∀ x ∈ C_ann, |x 0| < c₁ - δ_x → |h_tilde_inv (α_m x) 0| < c₁ - δ_x) ∧
      (∀ x ∈ C_ann, |h_tilde_inv (α_m x) 0 - x 0| ≤ 2 ∧
        |h_tilde_inv (α_m x) 1 - x 1| ≤ 1 / 4 ∧
        |h_tilde_inv (α_m x) 2 - x 2| ≤ 1 / 4) := by
    refine ⟨hPL_αm, ?_, ?_, ?_, ?_, ?_⟩
    · rintro z ⟨x, hx, rfl⟩
      set y := collarFlare3DFwd x
      have hα_y : α_m x = if c_e ≤ |y 0| then h_tilde y else β_big y := rfl
      have hy_D : y ∈ D_ext := (hFlare_on_Cann x hx).2.1
      have hy0_eq : y 0 = x 0 := rfl
      by_cases hce : c_e ≤ |y 0|
      · have hy_E : y ∈ E_ann := by
          rcases hy_D with hS | hE
          · have hx' : x ∈ sqTubeShellDom (c₁ + δ_x) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8) := hCann_eq ▸ hx
            exact ⟨hCann_eq.symm ▸ ⟨hx'.1, by linarith [hS.2.1], by linarith [hS.2.2]⟩, hce⟩
          · exact hE
        have hy_Cann : y ∈ sqTubeShellDom (c₁ + δ_x) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8) :=
          hCann_eq ▸ hy_E.1
        rw [hα_y, if_pos hce]
        exact ⟨y, ⟨hy_Cann.1,
          by have := hy_Cann.2.1; simp only [sub_zero] at this; linarith,
          by have := hy_Cann.2.2; simp only [sub_zero] at this; linarith⟩, rfl⟩
      · have hy_S : y ∈ S_thin_mid := by
          rcases hy_D with hS | hE; exact hS; exact absurd hE.2 hce
        obtain ⟨_, h0_lt, hInU, _, _⟩ := hBig_thin_props y hy_S
        rcases hInU with ⟨u, ⟨_, hr1, hr2⟩, hEq_u⟩
        have hu_eq : h_tilde_inv (β_big y) = u := by rw [← hEq_u, hLeft_ht]
        rw [hα_y, if_neg hce]
        refine ⟨u, ⟨?_, by linarith, by linarith⟩, hEq_u⟩
        rw [← hu_eq]; linarith
    · rintro z ⟨x, ⟨hx0, hxr⟩, rfl⟩
      have hx_Cann : x ∈ C_ann := hCann_eq.symm ▸ ⟨by linarith,
        by simp only [sub_zero]; linarith, by simp only [sub_zero]; linarith⟩
      have hy_eq : collarFlare3DFwd x = x := (hFlare_on_Cann x hx_Cann).2.2.2.1 hxr
      dsimp only [α_m]
      rw [hy_eq]
      by_cases hce : c_e ≤ |x 0|
      · dsimp only [β_ext]; simp only [hce, ↓reduceIte]
        exact ⟨x, ⟨hx0, by linarith, by linarith⟩, rfl⟩
      · dsimp only [β_ext]; simp only [hce, ↓reduceIte]
        have hx_dom : x ∈ sqTubeDom c₁ (0, 0) R_m := ⟨hx0, by simpa [sub_zero] using hxr⟩
        rw [hOnDom_big x hx_dom]
        exact hSub_Kc (hImg_fc ▸ Set.mem_image_of_mem f_c hx_dom)
    · intro x hx hcol
      have hy_eq : collarFlare3DFwd x = x := (hFlare_on_Cann x hx).2.2.1 hcol
      have hce : c_e ≤ |x 0| := le_trans (by dsimp [c_e]; linarith) hcol
      dsimp only [α_m, β_ext]
      rw [hy_eq]
      simp only [hce, ↓reduceIte]
    · intro x hx hlt
      set y := collarFlare3DFwd x
      have hα_y : α_m x = if c_e ≤ |y 0| then h_tilde y else β_big y := rfl
      have hy_D : y ∈ D_ext := (hFlare_on_Cann x hx).2.1
      have hy0_eq : y 0 = x 0 := rfl
      by_cases hce : c_e ≤ |y 0|
      · rw [hα_y, if_pos hce, hLeft_ht, hy0_eq]; exact hlt
      · have hy_S : y ∈ S_thin_mid := by
          rcases hy_D with hS | hE; exact hS; exact absurd hE.2 hce
        rw [hα_y, if_neg hce]
        exact (hBig_thin_props y hy_S).2.1
    · intro x hx
      obtain ⟨_, hy_D, _, _, hd_fl1, hd_fl2⟩ := hFlare_on_Cann x hx
      set y := collarFlare3DFwd x
      have hα_y : α_m x = if c_e ≤ |y 0| then h_tilde y else β_big y := rfl
      have hy0_eq : y 0 = x 0 := rfl
      have hx' : x ∈ sqTubeShellDom (c₁ + δ_x) (0, 0) (R_m - 1 / 8) (R_m + 1 / 8) := hCann_eq ▸ hx
      have hx0_lt1 : |x 0| ≤ 1 := le_trans hx'.1 (by dsimp [c₁, δ_x]; linarith)
      by_cases hce : c_e ≤ |y 0|
      · rw [hα_y, if_pos hce, hLeft_ht, hy0_eq, sub_self, abs_zero]
        exact ⟨by norm_num, by linarith, by linarith⟩
      · have hy_S : y ∈ S_thin_mid := by
          rcases hy_D with hS | hE; exact hS; exact absurd hE.2 hce
        obtain ⟨_, h0_lt, _, hd_b1, hd_b2⟩ := hBig_thin_props y hy_S
        rw [hα_y, if_neg hce]
        have hu0_le1 : |h_tilde_inv (β_big y) 0| ≤ 1 :=
          le_of_lt (lt_trans h0_lt (by dsimp [c₁, δ_x]; linarith))
        have htri0 : |h_tilde_inv (β_big y) 0 - x 0| ≤
            |h_tilde_inv (β_big y) 0| + |x 0| := abs_sub _ _
        have htri1 : |h_tilde_inv (β_big y) 1 - x 1| ≤
            |h_tilde_inv (β_big y) 1 - y 1| + |y 1 - x 1| := by
          calc |h_tilde_inv (β_big y) 1 - x 1|
              = |(h_tilde_inv (β_big y) 1 - y 1) + (y 1 - x 1)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have htri2 : |h_tilde_inv (β_big y) 2 - x 2| ≤
            |h_tilde_inv (β_big y) 2 - y 2| + |y 2 - x 2| := by
          calc |h_tilde_inv (β_big y) 2 - x 2|
              = |(h_tilde_inv (β_big y) 2 - y 2) + (y 2 - x 2)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        exact ⟨by linarith, by linarith, by linarith⟩

  obtain ⟨B_m, cells_Bm, hCut_out⟩ :=
    bicollared_annulus_cap_sphere_enclosure hTK η hη h_tilde h_tilde_inv m hm
      hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht α_m α_m_inv hα_bundle
  exact ⟨B_m, cells_Bm, α_m, α_m_inv, hCut_out⟩


theorem shell_topology_collar_and_clamped_pa (_hTK : PAOrientedToolkitProp)
    (hLat : pcut_GlobalPALatticeSpec)
    (hMcShane : ∀ (W : Set R3) (Φ : R3 → R3) (ε : ℝ),
      IsCompact W → ContinuousOn Φ W → 0 < ε →
      ∃ ψ₀ ψ₁ ψ₂ : R3 → ℝ,
        IsGlobalPA ψ₀ ∧ IsGlobalPA ψ₁ ∧ IsGlobalPA ψ₂ ∧
        ∀ y ∈ W, ∀ i : Fin 3,
          |(BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)) i - Φ y i| < ε)
    (hFarkas :
      (∀ (X : Set R3) (b : R3 → R3),
        IsCompact X → IsPiecewiseAffineMapOn X b → Set.InjOn b X →
        ∃ b_inv : R3 → R3,
          IsPiecewiseAffineMapOn (b '' X) b_inv ∧
          (∀ u ∈ X, b_inv (b u) = u) ∧
          (∀ y ∈ b '' X, b (b_inv y) = y)) ∧
      (∀ (K : Set R3) (F : R3 → R3),
        IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
        ∃ (cells_b : List PolyCell3) (M : ℝ) (w : Fin 3 → PolyCell3 → R3)
          (c : Fin 3 → PolyCell3 → ℝ),
          cells_b ≠ [] ∧
          0 ≤ M ∧
          K = {x : R3 | ∃ H ∈ cells_b, x ∈ polyCellSet H} ∧
          ∀ i : Fin 3, ∀ y ∈ K,
            (∀ H ∈ cells_b, F y i ≤ inner ℝ (w i H) y + c i H + M * cellDist H y) ∧
            (∃ H₀ ∈ cells_b, cellDist H₀ y = 0 ∧ F y i = inner ℝ (w i H₀) y + c i H₀)))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Bm cells_Bm1 : List PolyCell3)
    (α_m α_m_inv α_m1 α_m1_inv : R3 → R3)
    (hCut_m : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv)
    (hCut_m1 : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv (m + 1) B_m1 cells_Bm1 α_m1 α_m1_inv) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    B_m ⊆ B_m1 ∧
    B_m ∪ W_m = B_m1 ∧
    B_m ∩ W_m = α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm} ∧
    ∃ (cells_Wm : List PolyCell3) (β_sh β_sh_inv : R3 → R3) (Pi_m : R3 → ℝ × ℝ),
      IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
        cells_Wm β_sh β_sh_inv Pi_m :=
by
  classical
  intro c₁ Rm W_m
  obtain ⟨hTK_comp, hTK_paste, hTK_open, _hTK_ori, hTK_chamber⟩ := _hTK
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec⟩ := hLat
  obtain ⟨hPAInv, hFarkasEnv⟩ := hFarkas

  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let δ_x : ℝ := η / 16
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hRm_def : Rm = (4 * m : ℝ) := rfl
  have hδx_def : δ_x = η / 16 := rfl
  have hδx_pos : 0 < δ_x := by rw [hδx_def]; linarith
  have hδx_lt : δ_x < 1 / 32 := by rw [hδx_def]; linarith
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; linarith
  have hc₁_lt : c₁ < 1 := by rw [hc₁_def]; linarith
  have hc₁_sub_pos : 0 < c₁ - δ_x := by rw [hc₁_def, hδx_def]; linarith
  have hc₁_sub2_pos : 0 < c₁ - δ_x / 2 := by linarith
  have hc₁_add_lt : c₁ + δ_x < 1 := by rw [hc₁_def, hδx_def]; linarith
  have h1mη_le : 1 - η ≤ c₁ - δ_x := by rw [hc₁_def, hδx_def]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : 4 ≤ Rm := by rw [hRm_def]; linarith
  have hRm_pos : 0 < Rm := by linarith
  have hRm1 : (4 * (m + 1 : ℕ) : ℝ) = Rm + 4 := by rw [hRm_def]; push_cast; ring

  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_rxy : Continuous (fun x : R3 => max (|x 1|) (|x 2|)) :=
    (hCont_coord 1).abs.max (hCont_coord 2).abs

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hMk_id : (fun x : R3 => BraidClosure.mkR3 (x 0) (x 1) (x 2)) = id := by
    ext x i; fin_cases i <;> rfl

  have hInnerMk : ∀ (d₀ d₁ d₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
    intro d₀ d₁ d₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
    ring

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : ℝ → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun t : ℝ => BraidClosure.mkR3 (f₀ t) (f₁ t) (f₂ t)) := by
    intro f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [hc0, hc1, hc2]

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B _ hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCompactCube : ∀ B : ℝ, 0 ≤ B → IsCompact (closedCube3 B) := by
    intro B hB
    have hClosedCube : IsClosed (closedCube3 B) := by
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B hB hx

  
  have hCut_m' := hCut_m
  dsimp only [IsOneHandleTightAnnulusCut] at hCut_m'
  obtain ⟨hComp_Bm, hPart_Bm, hCoreIn_Bm, hBm_sub_Core, hOpenCore_Bm,
      hEndInt_Bm, hEndMem_Bm, hEndInv_Bm, hPL_αm, hImg_αm,
      hSeam_αm, hGuard_αm, hLtC1_αm, hMem_αm, hInt_αm, hOut_αm,
      hBdry_Bm, hDrift_αm⟩ := hCut_m'

  have hCut_m1' := hCut_m1
  dsimp only [IsOneHandleTightAnnulusCut] at hCut_m1'
  rw [hRm1] at hCut_m1'
  obtain ⟨hComp_Bm1, hPart_Bm1, hCoreIn_Bm1, hBm1_sub_Core, hOpenCore_Bm1,
      hEndInt_Bm1, hEndMem_Bm1, hEndInv_Bm1, hPL_αm1, hImg_αm1,
      hSeam_αm1, hGuard_αm1, hLtC1_αm1, hMem_αm1, hInt_αm1, hOut_αm1,
      hBdry_Bm1, hDrift_αm1⟩ := hCut_m1'

  let C_ann_m : Set R3 := oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8)
  let C_ann_m1 : Set R3 := oneHandleAnnCollarDom c₁ δ_x (Rm + 4) (1 / 8)
  let Cap_lt : Set R3 := h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm}
  let F_in : Set R3 := α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm}
  let F_out : Set R3 := α_m1 '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm + 4}
  let F_cap : Set R3 :=
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ Rm ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4}

  
  
  
  have hSub_Bm_Bm1 : B_m ⊆ B_m1 := by
    intro y hy
    rcases hBm_sub_Core hy with ⟨x, ⟨hx0, hxr⟩, rfl⟩
    exact hCoreIn_Bm1 ⟨x, ⟨hx0, by linarith⟩, rfl⟩

  have hCap_sub_Bm : Cap_lt ⊆ B_m := by
    rintro y ⟨x, ⟨hx0, hxr⟩, rfl⟩
    have hy_bdry : h_tilde x ∈ B_m \ interior B_m := by
      rw [hBdry_Bm]
      exact Or.inr ⟨x, ⟨hx0, le_of_lt hxr⟩, rfl⟩
    exact hy_bdry.1

  have hDiff_sub_Wm : B_m1 \ B_m ⊆ W_m := by
    rintro y ⟨hy1, hyn0⟩
    refine ⟨hy1, ?_⟩
    rintro (hy_int | hy_cap)
    · exact hyn0 (interior_subset hy_int)
    · exact hyn0 (hCap_sub_Bm hy_cap)

  have hUnion_Bm_Wm : B_m ∪ W_m = B_m1 := by
    ext y
    constructor
    · rintro (hyB | hyW)
      · exact hSub_Bm_Bm1 hyB
      · exact hyW.1
    · intro hy1
      by_cases hyB : y ∈ B_m
      · exact Or.inl hyB
      · exact Or.inr (hDiff_sub_Wm ⟨hy1, hyB⟩)

  have hInter_Bm_Wm : B_m ∩ W_m = F_in := by
    ext y
    constructor
    · rintro ⟨hyB, _, hyn_exc⟩
      have hy_bdry : y ∈ B_m \ interior B_m := ⟨hyB, fun hi => hyn_exc (Or.inl hi)⟩
      rw [hBdry_Bm] at hy_bdry
      rcases hy_bdry with hy_in | ⟨x, ⟨hx0, hxr⟩, rfl⟩
      · exact hy_in
      · have hxr_eq : max (|x 1|) (|x 2|) = Rm := by
          rcases lt_or_eq_of_le hxr with hlt | heq
          · exact False.elim (hyn_exc (Or.inr ⟨x, ⟨hx0, hlt⟩, rfl⟩))
          · exact heq
        have hx_ann : x ∈ C_ann_m := ⟨by linarith, by linarith, by linarith⟩
        rw [← hSeam_αm x hx_ann (by linarith)]
        exact ⟨x, ⟨le_of_eq hx0, hxr_eq⟩, rfl⟩
    · rintro ⟨x, ⟨hx0, hxr⟩, rfl⟩
      have hy_bdry : α_m x ∈ B_m \ interior B_m := by
        rw [hBdry_Bm]
        exact Or.inl ⟨x, ⟨hx0, hxr⟩, rfl⟩
      refine ⟨hy_bdry.1, hSub_Bm_Bm1 hy_bdry.1, ?_⟩
      rintro (hy_int | ⟨u, ⟨hu0, hur⟩, hEq⟩)
      · exact hy_bdry.2 hy_int
      · have hx_ann : x ∈ C_ann_m := ⟨by linarith, by linarith, by linarith⟩
        rcases lt_or_eq_of_le hx0 with hx0_lt | hx0_eq
        · have hlt := hLtC1_αm x hx_ann hx0_lt
          rw [← hEq, hLeft_ht] at hlt
          dsimp [c₁] at hu0
          linarith
        · have hα_eq : α_m x = h_tilde x := hSeam_αm x hx_ann (by linarith)
          rw [hα_eq] at hEq
          have hux : u = x := hInj_ht hEq
          rw [hux] at hur
          linarith

  have hComp_Wm : IsCompact W_m := by
    let U_dom : Set R3 :=
      {w : R3 | c₁ - δ_x < |w 0| ∧ |w 0| < c₁ + δ_x ∧ max (|w 1|) (|w 2|) < Rm}
    have hOpen_Udom : IsOpen U_dom :=
      (isOpen_lt continuous_const (hCont_coord 0).abs).inter
        ((isOpen_lt (hCont_coord 0).abs continuous_const).inter
          (isOpen_lt hCont_rxy continuous_const))
    let V_cap : Set R3 := (h_tilde '' Set.univ) ∩ h_tilde_inv ⁻¹' U_dom
    have hOpen_Vcap : IsOpen V_cap :=
      hCont_inv.isOpen_inter_preimage hOpen_ht hOpen_Udom
    have hWm_eq : W_m = B_m1 \ (interior B_m ∪ V_cap) := by
      ext y
      constructor
      · rintro ⟨hy1, hyn⟩
        refine ⟨hy1, ?_⟩
        rintro (hy_int | ⟨_, hu_dom⟩)
        · exact hyn (Or.inl hy_int)
        · rcases hBm1_sub_Core hy1 with ⟨w, ⟨hw0, _⟩, rfl⟩
          change h_tilde_inv (h_tilde w) ∈ U_dom at hu_dom
          rw [hLeft_ht] at hu_dom
          rcases lt_or_eq_of_le hw0 with hw0_lt | hw0_eq
          · exact hyn (Or.inl (hEndInt_Bm w hu_dom.1 hw0_lt hu_dom.2.2))
          · exact hyn (Or.inr ⟨w, ⟨hw0_eq, hu_dom.2.2⟩, rfl⟩)
      · rintro ⟨hy1, hyn⟩
        refine ⟨hy1, ?_⟩
        rintro (hy_int | ⟨x, ⟨hx0, hxr⟩, rfl⟩)
        · exact hyn (Or.inl hy_int)
        · apply hyn
          right
          refine ⟨⟨x, Set.mem_univ x, rfl⟩, ?_⟩
          change h_tilde_inv (h_tilde x) ∈ U_dom
          rw [hLeft_ht]
          exact ⟨by linarith, by linarith, hxr⟩
    rw [hWm_eq]
    exact hComp_Bm1.diff (isOpen_interior.union hOpen_Vcap)

  have hCellClosedConvex : ∀ H : PolyCell3,
      IsClosed (polyCellSet H) ∧ Convex ℝ (polyCellSet H) := by
    intro H
    refine ⟨?_, ?_⟩
    · induction H with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons p hs ih =>
        have hEq : polyCellSet (p :: hs) =
            {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet hs := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    · intro x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hpx : inner ℝ p.1 x ≤ p.2 := hx p hp
      have hpy : inner ℝ p.1 y ≤ p.2 := hy p hp
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hpy hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]

  have hRegClosed_Bm : closure (interior B_m) = B_m := by
    apply Set.Subset.antisymm
    · exact hComp_Bm.isClosed.closure_subset_iff.mpr interior_subset
    · intro y hy
      have hy' : y ∈ {x : R3 | ∃ H ∈ cells_Bm, x ∈ polyCellSet H} := by
        rwa [← hPart_Bm.2.2]
      rcases hy' with ⟨H, hH, hyH⟩
      obtain ⟨hCl_H, hConv_H⟩ := hCellClosedConvex H
      have hSub_H : polyCellSet H ⊆ B_m := by
        intro z hz; rw [hPart_Bm.2.2]; exact ⟨H, hH, hz⟩
      have hEq_cl : closure (interior (polyCellSet H)) = polyCellSet H :=
        (hConv_H.closure_interior_eq_closure_of_nonempty_interior (hPart_Bm.1 H hH)).trans
          hCl_H.closure_eq
      have hy_cl : y ∈ closure (interior (polyCellSet H)) := by rwa [hEq_cl]
      exact closure_mono (interior_mono hSub_H) hy_cl

  have hInt_Wm : interior W_m = interior B_m1 \ B_m := by
    apply Set.Subset.antisymm
    · intro y hy
      have hy_int1 : y ∈ interior B_m1 :=
        interior_mono (fun z (hz : z ∈ W_m) => hz.1) hy
      have hDisj_int : Disjoint (interior W_m) (interior B_m) := by
        rw [Set.disjoint_left]
        intro z hzW hzB
        exact (interior_subset hzW).2 (Or.inl hzB)
      have hDisj_Bm : Disjoint (interior W_m) B_m := by
        rw [← hRegClosed_Bm]
        exact hDisj_int.closure_right isOpen_interior
      exact ⟨hy_int1, Set.disjoint_left.mp hDisj_Bm hy⟩
    · exact interior_maximal
        (fun y ⟨hy_int1, hynB⟩ => hDiff_sub_Wm ⟨interior_subset hy_int1, hynB⟩)
        (isOpen_interior.sdiff hComp_Bm.isClosed)

  have hAlpha1_not_Bm : ∀ x ∈ C_ann_m1, α_m1 x ∉ B_m := by
    intro x hx hInBm
    rcases hImg_αm1 ⟨x, hx, rfl⟩ with ⟨u, ⟨_, hur_lo, _⟩, hEq1⟩
    rcases hBm_sub_Core hInBm with ⟨v, ⟨_, hvr_hi⟩, hEq0⟩
    have huv : u = v := hInj_ht (hEq1.trans hEq0.symm)
    rw [huv] at hur_lo
    dsimp [Rm] at hur_lo
    linarith

  have hFrontier_Wm : W_m \ interior W_m = F_in ∪ F_out ∪ F_cap := by
    rw [hInt_Wm]
    ext y
    constructor
    · rintro ⟨hyW, hyn_int⟩
      by_cases hyB : y ∈ B_m
      · exact Or.inl (Or.inl (by rw [← hInter_Bm_Wm]; exact ⟨hyB, hyW⟩))
      · have hyn_int1 : y ∉ interior B_m1 := fun hi1 => hyn_int ⟨hi1, hyB⟩
        have hy_bdry1 : y ∈ B_m1 \ interior B_m1 := ⟨hyW.1, hyn_int1⟩
        rw [hBdry_Bm1] at hy_bdry1
        rcases hy_bdry1 with hy_out | ⟨x, ⟨hx0, hxr⟩, rfl⟩
        · exact Or.inl (Or.inr hy_out)
        · right
          have hxr_ge : Rm ≤ max (|x 1|) (|x 2|) := by
            by_contra hlt
            rw [not_le] at hlt
            exact hyW.2 (Or.inr ⟨x, ⟨hx0, hlt⟩, rfl⟩)
          exact ⟨x, ⟨hx0, hxr_ge, hxr⟩, rfl⟩
    · rintro ((hy_in | ⟨x, ⟨hx0, hxr⟩, rfl⟩) | ⟨x, ⟨hx0, hxr_lo, hxr_hi⟩, rfl⟩)
      · rw [← hInter_Bm_Wm] at hy_in
        exact ⟨hy_in.2, fun h => h.2 hy_in.1⟩
      · have hy_bdry1 : α_m1 x ∈ B_m1 \ interior B_m1 := by
          rw [hBdry_Bm1]; exact Or.inl ⟨x, ⟨hx0, hxr⟩, rfl⟩
        have hx_ann1 : x ∈ C_ann_m1 := ⟨by linarith, by linarith, by linarith⟩
        have hynB : α_m1 x ∉ B_m := hAlpha1_not_Bm x hx_ann1
        exact ⟨hDiff_sub_Wm ⟨hy_bdry1.1, hynB⟩, fun h => hy_bdry1.2 h.1⟩
      · have hy_bdry1 : h_tilde x ∈ B_m1 \ interior B_m1 := by
          rw [hBdry_Bm1]; exact Or.inr ⟨x, ⟨hx0, hxr_hi⟩, rfl⟩
        refine ⟨⟨hy_bdry1.1, ?_⟩, fun h => hy_bdry1.2 h.1⟩
        rintro (hy_int0 | ⟨u, ⟨_, hur⟩, hEq⟩)
        · rcases eq_or_lt_of_le hxr_lo with heq | hgt
          · have hy_bdry0 : h_tilde x ∈ B_m \ interior B_m := by
              rw [hBdry_Bm]; exact Or.inr ⟨x, ⟨hx0, le_of_eq heq.symm⟩, rfl⟩
            exact hy_bdry0.2 hy_int0
          · have hynB : h_tilde x ∉ B_m := by
              rw [hEndMem_Bm x (by linarith) (le_of_eq hx0)]
              linarith
            exact hynB (interior_subset hy_int0)
        · have hux : u = x := hInj_ht hEq
          rw [hux] at hur
          linarith

  have hMax_scale : ∀ (s a b : ℝ), 0 ≤ s →
      max (|s * a|) (|s * b|) = s * max (|a|) (|b|) := by
    intro s a b hs
    rw [abs_mul, abs_mul, abs_of_nonneg hs]
    rcases le_total (|a|) (|b|) with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hs)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hs)]

  have hCurveClosure : ∀ {y : R3} (γ : ℝ → R3),
      ContinuousOn γ (Set.Icc 0 1) →
      γ 0 = y →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ interior B_m1 \ B_m) →
      y ∈ closure (interior W_m) := by
    intro y γ hContγ hγ0 hγInt
    rw [Metric.mem_closure_iff]
    intro ε hε
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨δ, hδ, hClose⟩ :=
      Metric.continuousWithinAt_iff.mp (hContγ.continuousWithinAt h0_mem) ε hε
    let t₀ : ℝ := min (1 / 2) (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by linarith)
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₀_pos, le_of_lt ht₀_lt1⟩
    have hdist_t₀ : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨γ t₀, ?_, ?_⟩
    · rw [hInt_Wm]; exact hγInt t₀ ⟨ht₀_pos, ht₀_lt1⟩
    · rw [dist_comm, ← hγ0]
      exact hClose ht₀_Icc hdist_t₀

  have hRegClosed_Wm : closure (interior W_m) = W_m := by
    apply Set.Subset.antisymm
    · exact hComp_Wm.isClosed.closure_subset_iff.mpr interior_subset
    · intro y hy
      by_cases hy_int : y ∈ interior W_m
      · exact subset_closure hy_int
      · have hy_fr : y ∈ W_m \ interior W_m := ⟨hy, hy_int⟩
        rw [hFrontier_Wm] at hy_fr
        rcases hy_fr with ((⟨x, ⟨hx0, hxr⟩, rfl⟩ | ⟨x, ⟨hx0, hxr⟩, rfl⟩) | ⟨x, ⟨hx0, hlo, hhi⟩, rfl⟩)
        · 
          let g : ℝ → R3 := fun t =>
            BraidClosure.mkR3 ((1 - t) * x 0)
              ((1 + t / (16 * Rm)) * x 1) ((1 + t / (16 * Rm)) * x 2)
          have hCont_g : Continuous g := hCont_mkR3
            ((continuous_const.sub continuous_id).mul continuous_const)
            ((continuous_const.add (continuous_id.div_const _)).mul continuous_const)
            ((continuous_const.add (continuous_id.div_const _)).mul continuous_const)
          have hg_rxy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              max (|(g t) 1|) (|(g t) 2|) = Rm + t / 16 := by
            intro t ⟨ht0, _⟩
            have hs_nonneg : 0 ≤ 1 + t / (16 * Rm) :=
              add_nonneg zero_le_one (div_nonneg ht0 (by linarith))
            dsimp [g]
            rw [hMk1, hMk2, hMax_scale _ _ _ hs_nonneg, hxr]
            have hRm_ne : Rm ≠ 0 := ne_of_gt hRm_pos
            field_simp [hRm_ne]
          have hg_maps : Set.MapsTo g (Set.Icc (0 : ℝ) 1) C_ann_m := by
            intro t ht
            have h0_le : |(g t) 0| ≤ c₁ := by
              dsimp [g]; rw [hMk0, abs_mul, abs_of_nonneg (by linarith [ht.2])]
              exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1]) |>.trans hx0
            have hr_eq := hg_rxy t ht
            exact ⟨by linarith, by linarith [ht.1], by linarith [ht.2]⟩
          refine hCurveClosure (fun t => α_m (g t))
            (hPL_αm.1.1.comp hCont_g.continuousOn hg_maps) ?_ ?_
          · have hg0 : g 0 = x := by
              ext i; fin_cases i <;> simp [g, BraidClosure.mkR3]
            rw [hg0]
          · intro t ⟨ht0, ht1⟩
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, le_of_lt ht1⟩
            have hgt_ann : g t ∈ C_ann_m := hg_maps ht_Icc
            have h0_lt : |(g t) 0| < c₁ := by
              dsimp [g]; rw [hMk0, abs_mul, abs_of_pos (by linarith)]
              nlinarith [abs_nonneg (x 0)]
            have hr_eq := hg_rxy t ht_Icc
            have h_not_Bm : α_m (g t) ∉ B_m := by
              rw [hMem_αm (g t) hgt_ann (le_of_lt h0_lt)]
              linarith
            rcases hImg_αm ⟨g t, hgt_ann, rfl⟩ with ⟨u, ⟨_, _, hur_hi⟩, hEq⟩
            have hu0_lt : |u 0| < c₁ := by
              have hlt := hLtC1_αm (g t) hgt_ann h0_lt
              rwa [← hEq, hLeft_ht] at hlt
            have h_in_int1 : α_m (g t) ∈ interior B_m1 := by
              rw [← hEq]
              exact hOpenCore_Bm1 ⟨u, ⟨hu0_lt, by linarith⟩, rfl⟩
            exact ⟨h_in_int1, h_not_Bm⟩
        · 
          let g : ℝ → R3 := fun t =>
            BraidClosure.mkR3 ((1 - t) * x 0)
              ((1 - t / (16 * (Rm + 4))) * x 1) ((1 - t / (16 * (Rm + 4))) * x 2)
          have hCont_g : Continuous g := hCont_mkR3
            ((continuous_const.sub continuous_id).mul continuous_const)
            ((continuous_const.sub (continuous_id.div_const _)).mul continuous_const)
            ((continuous_const.sub (continuous_id.div_const _)).mul continuous_const)
          have hg_rxy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              max (|(g t) 1|) (|(g t) 2|) = Rm + 4 - t / 16 := by
            intro t ⟨_, ht1⟩
            have hdiv_le : t / (16 * (Rm + 4)) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by linarith)]
              linarith
            have hs_nonneg : 0 ≤ 1 - t / (16 * (Rm + 4)) := by linarith
            dsimp [g]
            rw [hMk1, hMk2, hMax_scale _ _ _ hs_nonneg, hxr]
            have hRm4_ne : Rm + 4 ≠ 0 := by linarith
            field_simp [hRm4_ne]
          have hg_maps : Set.MapsTo g (Set.Icc (0 : ℝ) 1) C_ann_m1 := by
            intro t ht
            have h0_le : |(g t) 0| ≤ c₁ := by
              dsimp [g]; rw [hMk0, abs_mul, abs_of_nonneg (by linarith [ht.2])]
              exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1]) |>.trans hx0
            have hr_eq := hg_rxy t ht
            exact ⟨by linarith, by linarith [ht.2], by linarith [ht.1]⟩
          refine hCurveClosure (fun t => α_m1 (g t))
            (hPL_αm1.1.1.comp hCont_g.continuousOn hg_maps) ?_ ?_
          · have hg0 : g 0 = x := by
              ext i; fin_cases i <;> simp [g, BraidClosure.mkR3]
            rw [hg0]
          · intro t ⟨ht0, ht1⟩
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, le_of_lt ht1⟩
            have hgt_ann1 : g t ∈ C_ann_m1 := hg_maps ht_Icc
            have h0_lt : |(g t) 0| < c₁ := by
              dsimp [g]; rw [hMk0, abs_mul, abs_of_pos (by linarith)]
              nlinarith [abs_nonneg (x 0)]
            have hr_eq := hg_rxy t ht_Icc
            exact ⟨hInt_αm1 (g t) hgt_ann1 h0_lt (by linarith), hAlpha1_not_Bm (g t) hgt_ann1⟩
        · 
          let Mx : ℝ := max (|x 1|) (|x 2|)
          have hMx_pos : 0 < Mx := by dsimp [Mx]; linarith
          have hMx_ne : Mx ≠ 0 := ne_of_gt hMx_pos
          have hc₁_ne : c₁ ≠ 0 := ne_of_gt hc₁_pos
          let lam : ℝ → ℝ := fun t => ((1 - t) * Mx + t * (Rm + 2)) / Mx
          let g : ℝ → R3 := fun t =>
            BraidClosure.mkR3 ((1 - (δ_x / (2 * c₁)) * t) * x 0)
              (lam t * x 1) (lam t * x 2)
          have hCont_lam : Continuous lam :=
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).div_const _
          have hCont_g : Continuous g := hCont_mkR3
            ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const)
            (hCont_lam.mul continuous_const)
            (hCont_lam.mul continuous_const)
          refine hCurveClosure (fun t => h_tilde (g t))
            (hCont_ht.comp hCont_g).continuousOn ?_ ?_
          · have hg0 : g 0 = x := by
              have hlam0 : lam 0 = 1 := by dsimp [lam]; simp [hMx_ne]
              ext i; fin_cases i <;> simp [g, hlam0, BraidClosure.mkR3]
            rw [hg0]
          · intro t ⟨ht0, ht1⟩
            have h_fac_pos : 0 < 1 - (δ_x / (2 * c₁)) * t := by
              have hdiv_lt : (δ_x / (2 * c₁)) * t < 1 / 2 := by
                rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
                nlinarith
              linarith
            have hg0_abs : |(g t) 0| = c₁ - (δ_x / 2) * t := by
              dsimp [g]; rw [hMk0, abs_mul, abs_of_pos h_fac_pos, hx0]
              field_simp [hc₁_ne]
            have hnum_pos : 0 < (1 - t) * Mx + t * (Rm + 2) :=
              add_pos (mul_pos (by linarith) hMx_pos) (mul_pos ht0 (by linarith))
            have hlam_nonneg : 0 ≤ lam t := le_of_lt (div_pos hnum_pos hMx_pos)
            have hgr_eq : max (|(g t) 1|) (|(g t) 2|) = (1 - t) * Mx + t * (Rm + 2) := by
              dsimp [g]
              rw [hMk1, hMk2, hMax_scale _ _ _ hlam_nonneg]
              change lam t * Mx = _
              dsimp [lam]
              exact div_mul_cancel₀ _ hMx_ne
            have hgr_gt : Rm < max (|(g t) 1|) (|(g t) 2|) := by
              rw [hgr_eq]
              have hMx_ge : Rm ≤ Mx := hlo
              nlinarith
            have hgr_lt : max (|(g t) 1|) (|(g t) 2|) < Rm + 4 := by
              rw [hgr_eq]
              have hMx_le : Mx ≤ Rm + 4 := hhi
              nlinarith
            have h_in_int1 : h_tilde (g t) ∈ interior B_m1 :=
              hEndInt_Bm1 (g t) (by rw [hg0_abs]; nlinarith) (by rw [hg0_abs]; nlinarith) hgr_lt
            have h_not_Bm : h_tilde (g t) ∉ B_m := by
              rw [hEndMem_Bm (g t) (by rw [hg0_abs]; nlinarith) (by rw [hg0_abs]; nlinarith)]
              linarith
            exact ⟨h_in_int1, h_not_Bm⟩

  obtain ⟨R₀_wm, hWm_ball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : R3)).mp hComp_Wm.isBounded
  let R_box : ℝ := max 1 R₀_wm
  have hRbox_pos : 0 < R_box := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hWm_sub_box : W_m ⊆ closedCube3 R_box := by
    intro y hy i
    have hy_ball : y ∈ Metric.closedBall (0 : R3) R₀_wm := hWm_ball hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
    have hcoord : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact le_trans hcoord (le_trans hy_ball (le_max_right 1 R₀_wm))

  have hSignSub : ∀ (Q H : PolyCell3) (z : R3),
      z ∈ interior (polyCellSet Q) →
      z ∈ polyCellSet H →
      (∀ p ∈ H, p.1 ≠ 0 →
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) →
      polyCellSet Q ⊆ polyCellSet H := by
    intro Q H z hz_int hz_H hSign x hxQ p hp
    by_cases hp0 : p.1 = 0
    · rw [hp0, inner_zero_left]
      have hz_p : inner ℝ p.1 z ≤ p.2 := hz_H p hp
      rwa [hp0, inner_zero_left] at hz_p
    · rcases hSign p hp hp0 with hLe | hGe
      · exact hLe x hxQ
      · exfalso
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
        have hp_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
        let s : ℝ := ε / (2 * ‖p.1‖)
        have hs_pos : 0 < s := div_pos hε (mul_pos zero_lt_two hp_norm)
        let z' : R3 := z - s • p.1
        have hz'_ball : z' ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : z' - z = -(s • p.1) := by dsimp [z']; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hmul : s * ‖p.1‖ = ε / 2 := by
            dsimp [s]
            have hne : ‖p.1‖ ≠ 0 := ne_of_gt hp_norm
            field_simp [hne]
          rw [hmul]
          linarith
        have hz'_Q : z' ∈ polyCellSet Q := interior_subset (hBall hz'_ball)
        have hz'_ge : p.2 ≤ inner ℝ p.1 z' := hGe z' hz'_Q
        have hz_le : inner ℝ p.1 z ≤ p.2 := hz_H p hp
        have hInner_z' : inner ℝ p.1 z' = inner ℝ p.1 z - s * ‖p.1‖ ^ 2 := by
          dsimp [z']
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hpos_sq : 0 < s * ‖p.1‖ ^ 2 := mul_pos hs_pos (pow_pos hp_norm 2)
        linarith

  obtain ⟨cells_Wm, hPart_Wm⟩ : ∃ cells_Wm : List PolyCell3, IsPolyCellPartition W_m cells_Wm := by
    refine hTK_chamber W_m R_box (cells_Bm1 ++ cells_Bm) hRbox_pos
      hComp_Wm.isClosed hWm_sub_box hRegClosed_Wm ?_
    intro Q _ _ hSign ⟨x₀, hx₀_Q, hx₀_W⟩
    rw [hInt_Wm] at hx₀_W ⊢
    have hx₀_Bm1 : x₀ ∈ B_m1 := interior_subset hx₀_W.1
    rw [hPart_Bm1.2.2] at hx₀_Bm1
    rcases hx₀_Bm1 with ⟨H₁, hH₁, hx₀_H₁⟩
    have hQ_sub_H₁ : polyCellSet Q ⊆ polyCellSet H₁ :=
      hSignSub Q H₁ x₀ hx₀_Q hx₀_H₁
        (fun p hp hp0 => hSign H₁ (List.mem_append_left _ hH₁) p hp hp0)
    have hH₁_sub_Bm1 : polyCellSet H₁ ⊆ B_m1 := by
      intro z hz; rw [hPart_Bm1.2.2]; exact ⟨H₁, hH₁, hz⟩
    have hIntQ_sub_Bm1 : interior (polyCellSet Q) ⊆ interior B_m1 :=
      interior_mono (hQ_sub_H₁.trans hH₁_sub_Bm1)
    intro z hz_Q
    refine ⟨hIntQ_sub_Bm1 hz_Q, fun hz_Bm => ?_⟩
    rw [hPart_Bm.2.2] at hz_Bm
    rcases hz_Bm with ⟨H₀, hH₀, hz_H₀⟩
    have hQ_sub_H₀ : polyCellSet Q ⊆ polyCellSet H₀ :=
      hSignSub Q H₀ z hz_Q hz_H₀
        (fun p hp hp0 => hSign H₀ (List.mem_append_right _ hH₀) p hp hp0)
    have hx₀_Bm : x₀ ∈ B_m := by
      rw [hPart_Bm.2.2]
      exact ⟨H₀, hH₀, hQ_sub_H₀ (interior_subset hx₀_Q)⟩
    exact hx₀_W.2 hx₀_Bm

  
  
  
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c

  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    fin_cases i
    · change IsGlobalPA (fun x : R3 => x 0)
      have h := hGPA_aff (BraidClosure.mkR3 1 0 0) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h
    · change IsGlobalPA (fun x : R3 => x 1)
      have h := hGPA_aff (BraidClosure.mkR3 0 1 0) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h
    · change IsGlobalPA (fun x : R3 => x 2)
      have h := hGPA_aff (BraidClosure.mkR3 0 0 1) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h

  have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
      Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
    intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hPA_restr : ∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
      IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn X F := by
    intro X Y cells_X F hPart hSub hPA
    have hPA_id : IsPiecewiseAffineMapOn X id := by
      have h := hGPA_vec X cells_X (fun x => x 0) (fun x => x 1) (fun x => x 2) hPart
        (hGPA_coord 0) (hGPA_coord 1) (hGPA_coord 2)
      rwa [hMk_id] at h
    exact hTK_comp X Y id F hPA_id hSub hPA

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq, hInnerMk]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)

  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)

  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩

  have hSingleBoxPart : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      IsPolyCellPartition (closedBox3 a b) [boxPolyCell a b] := by
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hBoxCellSet, (hIntBox a b hab).1]
      exact (hIntBox a b hab).2
    · intro i j hij
      have hi_lt : i.val < 1 := i.isLt
      have hj_lt : j.val < 1 := j.isLt
      exact False.elim (hij (Fin.ext (by omega)))
    · ext x
      simp [hBoxCellSet]

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hDisj hP₁ hP₂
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
        exact hDisj.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisj.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi2 : i.val - L₁.length < L₂.length := by
          have := i.isLt; simp only [List.length_append] at this; omega
        have hj2 : j.val - L₁.length < L₂.length := by
          have := j.isLt; simp only [List.length_append] at this; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h; have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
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

  
  let sqSlabAnn : ℝ → ℝ → ℝ → ℝ → Set R3 := fun x0_lo x0_hi A B =>
    {x : R3 | x0_lo ≤ x 0 ∧ x 0 ≤ x0_hi ∧ A ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ B}

  have hSqSlabAnn : ∀ (x0_lo x0_hi A B : ℝ),
      x0_lo < x0_hi → 0 < A → A < B →
      IsClosed (sqSlabAnn x0_lo x0_hi A B) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (sqSlabAnn x0_lo x0_hi A B) cells) ∧
      (∀ x ∈ interior (sqSlabAnn x0_lo x0_hi A B), x0_lo < x 0 ∧ x 0 < x0_hi) := by
    intro x0_lo x0_hi A B hx0 hA hAB
    let B_E := closedBox3 (BraidClosure.mkR3 x0_lo A (-B)) (BraidClosure.mkR3 x0_hi B B)
    let B_W := closedBox3 (BraidClosure.mkR3 x0_lo (-B) (-B)) (BraidClosure.mkR3 x0_hi (-A) B)
    let B_N := closedBox3 (BraidClosure.mkR3 x0_lo (-A) A) (BraidClosure.mkR3 x0_hi A B)
    let B_S := closedBox3 (BraidClosure.mkR3 x0_lo (-A) (-B)) (BraidClosure.mkR3 x0_hi A (-A))
    have hLtE : ∀ i : Fin 3,
        (BraidClosure.mkR3 x0_lo A (-B)) i < (BraidClosure.mkR3 x0_hi B B) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLtW : ∀ i : Fin 3,
        (BraidClosure.mkR3 x0_lo (-B) (-B)) i < (BraidClosure.mkR3 x0_hi (-A) B) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLtN : ∀ i : Fin 3,
        (BraidClosure.mkR3 x0_lo (-A) A) i < (BraidClosure.mkR3 x0_hi A B) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLtS : ∀ i : Fin 3,
        (BraidClosure.mkR3 x0_lo (-A) (-B)) i < (BraidClosure.mkR3 x0_hi A (-A)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hDisjEW : Disjoint (interior B_E) (interior B_W) := by
      rw [(hIntBox _ _ hLtW).1, Set.disjoint_left]
      intro x hxE hxW
      have h1 : A ≤ x 1 := ((interior_subset hxE) 1).1
      have h2 : x 1 < -A := (hxW 1).2
      linarith
    have hDisjEW_N : Disjoint (interior (B_E ∪ B_W)) (interior B_N) := by
      rw [(hIntBox _ _ hLtN).1, Set.disjoint_left]
      intro x hxEW hxN
      have hN1 : -A < x 1 ∧ x 1 < A := hxN 1
      rcases interior_subset hxEW with hE | hW
      · have : A ≤ x 1 := (hE 1).1; linarith
      · have : x 1 ≤ -A := (hW 1).2; linarith
    have hDisjEWN_S : Disjoint (interior ((B_E ∪ B_W) ∪ B_N)) (interior B_S) := by
      rw [(hIntBox _ _ hLtS).1, Set.disjoint_left]
      intro x hxEWN hxS
      have hS1 : -A < x 1 ∧ x 1 < A := hxS 1
      have hS2 : x 2 < -A := (hxS 2).2
      rcases interior_subset hxEWN with (hE | hW) | hN
      · have : A ≤ x 1 := (hE 1).1; linarith
      · have : x 1 ≤ -A := (hW 1).2; linarith
      · have : A ≤ x 2 := (hN 2).1; linarith
    have hEqUnion : sqSlabAnn x0_lo x0_hi A B = ((B_E ∪ B_W) ∪ B_N) ∪ B_S := by
      ext x
      simp only [sqSlabAnn, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hx0a, hx0b, hrA, hrB⟩
        rcases abs_le.mp (le_trans (le_max_left _ _) hrB) with ⟨h1a, h1b⟩
        rcases abs_le.mp (le_trans (le_max_right _ _) hrB) with ⟨h2a, h2b⟩
        by_cases hc1 : A ≤ |x 1|
        · rcases le_abs.mp hc1 with hp1 | hn1
          · left; left; left
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · left; left; right
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · have hx1_lt : |x 1| < A := lt_of_not_ge hc1
          rcases abs_lt.mp hx1_lt with ⟨hx1_lo, hx1_hi⟩
          have hc2 : A ≤ |x 2| := (le_max_iff.mp hrA).resolve_left hc1
          rcases le_abs.mp hc2 with hp2 | hn2
          · left; right
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · right
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · have hBoxSub : ∀ {p q : R3}, p 0 = x0_lo → q 0 = x0_hi →
            -B ≤ p 1 → q 1 ≤ B → -B ≤ p 2 → q 2 ≤ B →
            (A ≤ p 1 ∨ q 1 ≤ -A ∨ A ≤ p 2 ∨ q 2 ≤ -A) →
            ∀ y ∈ closedBox3 p q, y ∈ sqSlabAnn x0_lo x0_hi A B := by
          intro p q hp0 hq0 hp1 hq1 hp2 hq2 hside y hy
          have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
          rw [hp0, hq0] at y0
          have hy1 : |y 1| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
          have hy2 : |y 2| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨y0.1, y0.2, ?_, max_le hy1 hy2⟩
          rcases hside with hs | hs | hs | hs
          · exact le_trans (by linarith [le_abs_self (y 1)]) (le_max_left _ _)
          · exact le_trans (by linarith [neg_le_abs (y 1)]) (le_max_left _ _)
          · exact le_trans (by linarith [le_abs_self (y 2)]) (le_max_right _ _)
          · exact le_trans (by linarith [neg_le_abs (y 2)]) (le_max_right _ _)
        rintro (((hE | hW) | hN) | hS)
        · exact hBoxSub rfl rfl (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inl (by simp [BraidClosure.mkR3])) x hE
        · exact hBoxSub rfl rfl (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))) x hW
        · exact hBoxSub rfl rfl (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))) x hN
        · exact hBoxSub rfl rfl (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; linarith)
            (Or.inr (Or.inr (Or.inr (by simp [BraidClosure.mkR3])))) x hS
    refine ⟨?_, ?_, ?_⟩
    · rw [hEqUnion]
      exact (((hClosedBox _ _).union (hClosedBox _ _)).union (hClosedBox _ _)).union (hClosedBox _ _)
    · rw [hEqUnion]
      exact ⟨_, hAppendPart hDisjEWN_S
        (hAppendPart hDisjEW_N
          (hAppendPart hDisjEW (hSingleBoxPart _ _ hLtE) (hSingleBoxPart _ _ hLtW))
          (hSingleBoxPart _ _ hLtN))
        (hSingleBoxPart _ _ hLtS)⟩
    · intro x hx
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let v : R3 := BraidClosure.mkR3 (ε / 4) 0 0
      have hv_norm : ‖v‖ < ε := by
        have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
          refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
          fin_cases j <;> simp [v, BraidClosure.mkR3]
          · rw [abs_of_pos (by linarith)]
          · linarith
          · linarith
        linarith
      have h_plus : x + v ∈ sqSlabAnn x0_lo x0_hi A B :=
        interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
      have h_minus : x - v ∈ sqSlabAnn x0_lo x0_hi A B :=
        interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
      have h1 : x0_lo ≤ (x - v) 0 := h_minus.1
      have h2 : (x + v) 0 ≤ x0_hi := h_plus.2.1
      change x0_lo ≤ x 0 - v 0 at h1; change x 0 + v 0 ≤ x0_hi at h2
      have hv0 : v 0 = ε / 4 := rfl
      rw [hv0] at h1 h2
      exact ⟨by linarith, by linarith⟩

  
  have hFourStrataCollar : ∀ (a₀ b₀ r₁ r₂ s₁ s₂ : ℝ),
      0 < a₀ → a₀ < b₀ → 0 < r₁ → r₁ < s₁ → s₁ < s₂ → s₂ < r₂ →
      let S : Set R3 := {x : R3 | |x 0| ≤ b₀ ∧ r₁ ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ r₂ ∧
        (a₀ ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ s₁ ∨ s₂ ≤ max (|x 1|) (|x 2|))}
      let P_top := sqSlabAnn a₀ b₀ r₁ r₂
      let P_bot := sqSlabAnn (-b₀) (-a₀) r₁ r₂
      let P_in := sqSlabAnn (-a₀) a₀ r₁ s₁
      let P_out := sqSlabAnn (-a₀) a₀ s₂ r₂
      IsCompact S ∧
      (∃ cells_S : List PolyCell3, IsPolyCellPartition S cells_S) ∧
      (∀ F : R3 → R3,
        IsPiecewiseAffineMapOn P_top F →
        IsPiecewiseAffineMapOn P_bot F →
        IsPiecewiseAffineMapOn P_in F →
        IsPiecewiseAffineMapOn P_out F →
        IsPiecewiseAffineMapOn S F) := by
    intro a₀ b₀ r₁ r₂ s₁ s₂ ha₀ hab₀ hr₁ hrs₁ hs₁₂ hsr₂ S P_top P_bot P_in P_out
    obtain ⟨hCl_top, ⟨L_top, hPt_top⟩, _⟩ := hSqSlabAnn a₀ b₀ r₁ r₂ hab₀ hr₁ (by linarith)
    obtain ⟨hCl_bot, ⟨L_bot, hPt_bot⟩, _⟩ :=
      hSqSlabAnn (-b₀) (-a₀) r₁ r₂ (by linarith) hr₁ (by linarith)
    obtain ⟨hCl_in, ⟨L_in, hPt_in⟩, hInt_in⟩ :=
      hSqSlabAnn (-a₀) a₀ r₁ s₁ (by linarith) hr₁ hrs₁
    obtain ⟨hCl_out, ⟨L_out, hPt_out⟩, hInt_out⟩ :=
      hSqSlabAnn (-a₀) a₀ s₂ r₂ (by linarith) (by linarith) hsr₂
    have hDisj_tb : Disjoint (interior P_top) (interior P_bot) := by
      rw [Set.disjoint_left]
      intro x hxt hxb
      have h1 : a₀ ≤ x 0 := (interior_subset hxt).1
      have h2 : x 0 ≤ -a₀ := (interior_subset hxb).2.1
      linarith
    have hDisj_tb_in : Disjoint (interior (P_top ∪ P_bot)) (interior P_in) := by
      rw [Set.disjoint_left]
      intro x hxtb hxin
      obtain ⟨hx_gt, hx_lt⟩ := hInt_in x hxin
      rcases interior_subset hxtb with htop | hbot
      · linarith [htop.1]
      · linarith [hbot.2.1]
    have hDisj_tbi_out : Disjoint (interior ((P_top ∪ P_bot) ∪ P_in)) (interior P_out) := by
      rw [Set.disjoint_left]
      intro x hxtbi hxout
      obtain ⟨hx_gt, hx_lt⟩ := hInt_out x hxout
      have h_out_r : s₂ ≤ max (|x 1|) (|x 2|) := (interior_subset hxout).2.2.1
      rcases interior_subset hxtbi with (htop | hbot) | hin
      · linarith [htop.1]
      · linarith [hbot.2.1]
      · linarith [hin.2.2.2]
    have hEqS : S = ((P_top ∪ P_bot) ∪ P_in) ∪ P_out := by
      ext x
      simp only [S, P_top, P_bot, P_in, P_out, sqSlabAnn, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hx0, hr1, hr2, hcol⟩
        rcases abs_le.mp hx0 with ⟨h0a, h0b⟩
        by_cases hc0 : a₀ ≤ |x 0|
        · rcases le_abs.mp hc0 with hp0 | hn0
          · exact Or.inl (Or.inl (Or.inl ⟨hp0, h0b, hr1, hr2⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨h0a, by linarith, hr1, hr2⟩))
        · have hx0_lt : |x 0| < a₀ := lt_of_not_ge hc0
          rcases abs_lt.mp hx0_lt with ⟨hx0_lo, hx0_hi⟩
          rcases hcol.resolve_left hc0 with hin | hout
          · exact Or.inl (Or.inr ⟨le_of_lt hx0_lo, le_of_lt hx0_hi, hr1, hin⟩)
          · exact Or.inr ⟨le_of_lt hx0_lo, le_of_lt hx0_hi, hout, hr2⟩
      · rintro (((htop | hbot) | hin) | hout)
        · exact ⟨abs_le.mpr ⟨by linarith [htop.1], htop.2.1⟩, htop.2.2.1, htop.2.2.2,
            Or.inl (le_trans htop.1 (le_abs_self _))⟩
        · exact ⟨abs_le.mpr ⟨hbot.1, by linarith [hbot.2.1]⟩, hbot.2.2.1, hbot.2.2.2,
            Or.inl (le_trans (by linarith [hbot.2.1]) (neg_le_abs _))⟩
        · exact ⟨abs_le.mpr ⟨by linarith [hin.1], by linarith [hin.2.1]⟩,
            hin.2.2.1, by linarith [hin.2.2.2], Or.inr (Or.inl hin.2.2.2)⟩
        · exact ⟨abs_le.mpr ⟨by linarith [hout.1], by linarith [hout.2.1]⟩,
            by linarith [hout.2.2.1], hout.2.2.2, Or.inr (Or.inr hout.2.2.1)⟩
    have hCl_S : IsClosed S := by
      rw [hEqS]
      exact ((hCl_top.union hCl_bot).union hCl_in).union hCl_out
    have hComp_S : IsCompact S := by
      let B_max : ℝ := max b₀ r₂
      refine IsCompact.of_isClosed_subset
        (hCompactCube B_max (le_trans (by linarith) (le_max_left b₀ r₂))) hCl_S ?_
      intro x hx i
      fin_cases i
      · change |x 0| ≤ B_max; exact le_trans hx.1 (le_max_left _ _)
      · change |x 1| ≤ B_max
        exact le_trans (le_trans (le_max_left _ _) hx.2.2.1) (le_max_right _ _)
      · change |x 2| ≤ B_max
        exact le_trans (le_trans (le_max_right _ _) hx.2.2.1) (le_max_right _ _)
    refine ⟨hComp_S, ?_, ?_⟩
    · rw [hEqS]
      exact ⟨_, hAppendPart hDisj_tbi_out
        (hAppendPart hDisj_tb_in (hAppendPart hDisj_tb hPt_top hPt_bot) hPt_in) hPt_out⟩
    · intro F hPA1 hPA2 hPA3 hPA4
      rw [hEqS]
      have h12 := hTK_paste P_top P_bot F F F hCl_top hCl_bot hDisj_tb hPA1 hPA2
        (Set.eqOn_refl F _) (Set.eqOn_refl F _)
      have h123 := hTK_paste _ P_in F F F (hCl_top.union hCl_bot) hCl_in hDisj_tb_in h12 hPA3
        (Set.eqOn_refl F _) (Set.eqOn_refl F _)
      exact hTK_paste _ P_out F F F ((hCl_top.union hCl_bot).union hCl_in) hCl_out hDisj_tbi_out
        h123 hPA4 (Set.eqOn_refl F _) (Set.eqOn_refl F _)

  let C_two : Set R3 := shellCollarTwoDom c₁ δ_x Rm
  let C_sh : Set R3 := shellCollarDom c₁ δ_x Rm
  let C_in : Set R3 := shellCollarInnerDom c₁ δ_x Rm

  have hCtwo_inst := hFourStrataCollar (c₁ - δ_x) (c₁ + δ_x)
    (Rm - 1 / 8) (Rm + 4 + 1 / 8) (Rm + 1 / 8) (Rm + 4 - 1 / 8)
    hc₁_sub_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hComp_Ctwo : IsCompact C_two := hCtwo_inst.1

  have hCsh_eq : C_sh = {x : R3 | |x 0| ≤ c₁ ∧ Rm ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4 ∧
      (c₁ - δ_x ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm + 1 / 8 ∨ Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|))} := by
    ext x; simp only [C_sh, shellCollarDom, oneHandleShellDom, Set.mem_ofPred_eq]; tauto
  have hCsh_inst := hFourStrataCollar (c₁ - δ_x) c₁ Rm (Rm + 4) (Rm + 1 / 8) (Rm + 4 - 1 / 8)
    hc₁_sub_pos (by linarith) hRm_pos (by linarith) (by linarith) (by linarith)
  have hComp_Csh : IsCompact C_sh := by rw [hCsh_eq]; exact hCsh_inst.1
  obtain ⟨cells_Csh, hPart_Csh⟩ : ∃ cells_Csh : List PolyCell3, IsPolyCellPartition C_sh cells_Csh := by
    rw [hCsh_eq]; exact hCsh_inst.2.1

  have hCin_eq : C_in = {x : R3 | |x 0| ≤ c₁ ∧ Rm ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4 ∧
      (c₁ - δ_x / 2 ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm + 1 / 16 ∨ Rm + 4 - 1 / 16 ≤ max (|x 1|) (|x 2|))} := by
    ext x; simp only [C_in, shellCollarInnerDom, oneHandleShellDom, Set.mem_ofPred_eq]; tauto
  have hCin_inst := hFourStrataCollar (c₁ - δ_x / 2) c₁ Rm (Rm + 4) (Rm + 1 / 16) (Rm + 4 - 1 / 16)
    hc₁_sub2_pos (by linarith) hRm_pos (by linarith) (by linarith) (by linarith)
  have hComp_Cin : IsCompact C_in := by rw [hCin_eq]; exact hCin_inst.1
  obtain ⟨cells_Cin, hPart_Cin⟩ : ∃ cells_Cin : List PolyCell3, IsPolyCellPartition C_in cells_Cin := by
    rw [hCin_eq]; exact hCin_inst.2.1

  have hCsh_sub_Ctwo : C_sh ⊆ C_two := by
    intro x ⟨⟨hx0, hr1, hr2⟩, hcol⟩
    exact ⟨by linarith, by linarith, by linarith, hcol⟩

  have hCin_sub_Csh : C_in ⊆ C_sh := by
    intro x ⟨hdom, hcol⟩
    refine ⟨hdom, ?_⟩
    rcases hcol with hc0 | hin | hout
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  
  let β_sh : R3 → R3 := fun x =>
    if c₁ - δ_x ≤ |x 0| then h_tilde x
    else if max (|x 1|) (|x 2|) ≤ Rm + 2 then α_m x
    else α_m1 x

  have hβ_on_ht : ∀ x : R3, c₁ - δ_x ≤ |x 0| → β_sh x = h_tilde x := by
    intro x hc; dsimp [β_sh]; simp [hc]

  have hβ_on_αm : ∀ x ∈ C_ann_m, β_sh x = α_m x := by
    intro x hx
    by_cases hc : c₁ - δ_x ≤ |x 0|
    · rw [hβ_on_ht x hc, hSeam_αm x hx hc]
    · have hr : max (|x 1|) (|x 2|) ≤ Rm + 2 := by linarith [hx.2.2]
      dsimp [β_sh]; simp [hc, hr]

  have hβ_on_αm1 : ∀ x ∈ C_ann_m1, β_sh x = α_m1 x := by
    intro x hx
    by_cases hc : c₁ - δ_x ≤ |x 0|
    · rw [hβ_on_ht x hc, hSeam_αm1 x hx hc]
    · have hr : ¬ (max (|x 1|) (|x 2|) ≤ Rm + 2) := by linarith [hx.2.1]
      dsimp [β_sh]; simp [hc, hr]

  have hPA_Ctwo : IsPiecewiseAffineMapOn C_two β_sh := by
    refine hCtwo_inst.2.2 β_sh ?_ ?_ ?_ ?_
    · 
      obtain ⟨_, ⟨L_top, hPt_top⟩, _⟩ := hSqSlabAnn (c₁ - δ_x) (c₁ + δ_x)
        (Rm - 1 / 8) (Rm + 4 + 1 / 8) (by linarith) (by linarith) (by linarith)
      let N_box : ℕ := 4 * m + 5
      have hSub_top : sqSlabAnn (c₁ - δ_x) (c₁ + δ_x) (Rm - 1 / 8) (Rm + 4 + 1 / 8) ⊆
          {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_box : ℝ) ∧ |x 2| ≤ (N_box : ℝ)} := by
        intro x ⟨hx0a, hx0b, _, hxr⟩
        have hx0_abs : |x 0| = x 0 := abs_of_pos (by linarith)
        have hN_ge : Rm + 4 + 1 / 8 ≤ (N_box : ℝ) := by
          dsimp [N_box]; rw [hRm_def]; push_cast; linarith
        exact ⟨by rw [hx0_abs]; linarith, by rw [hx0_abs]; linarith,
          le_trans (le_max_left _ _) (le_trans hxr hN_ge),
          le_trans (le_max_right _ _) (le_trans hxr hN_ge)⟩
      exact hPA_congr (fun x hx => hβ_on_ht x (le_trans hx.1 (le_abs_self _)))
        (hPA_restr _ _ L_top h_tilde hPt_top hSub_top (hPA_ht N_box (by omega)))
    · 
      obtain ⟨_, ⟨L_bot, hPt_bot⟩, _⟩ := hSqSlabAnn (-(c₁ + δ_x)) (-(c₁ - δ_x))
        (Rm - 1 / 8) (Rm + 4 + 1 / 8) (by linarith) (by linarith) (by linarith)
      let N_box : ℕ := 4 * m + 5
      have hSub_bot : sqSlabAnn (-(c₁ + δ_x)) (-(c₁ - δ_x)) (Rm - 1 / 8) (Rm + 4 + 1 / 8) ⊆
          {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_box : ℝ) ∧ |x 2| ≤ (N_box : ℝ)} := by
        intro x ⟨hx0a, hx0b, _, hxr⟩
        have hx0_abs : |x 0| = -x 0 := abs_of_neg (by linarith)
        have hN_ge : Rm + 4 + 1 / 8 ≤ (N_box : ℝ) := by
          dsimp [N_box]; rw [hRm_def]; push_cast; linarith
        exact ⟨by rw [hx0_abs]; linarith, by rw [hx0_abs]; linarith,
          le_trans (le_max_left _ _) (le_trans hxr hN_ge),
          le_trans (le_max_right _ _) (le_trans hxr hN_ge)⟩
      exact hPA_congr (fun x hx => hβ_on_ht x (le_trans (by linarith [hx.2.1]) (neg_le_abs _)))
        (hPA_restr _ _ L_bot h_tilde hPt_bot hSub_bot (hPA_ht N_box (by omega)))
    · 
      obtain ⟨_, ⟨L_in, hPt_in⟩, _⟩ := hSqSlabAnn (-(c₁ - δ_x)) (c₁ - δ_x)
        (Rm - 1 / 8) (Rm + 1 / 8) (by linarith) (by linarith) (by linarith)
      have hSub_in : sqSlabAnn (-(c₁ - δ_x)) (c₁ - δ_x) (Rm - 1 / 8) (Rm + 1 / 8) ⊆ C_ann_m := by
        intro x ⟨hx0a, hx0b, hr1, hr2⟩
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hr1, hr2⟩
      exact hPA_congr (fun x hx => hβ_on_αm x (hSub_in hx))
        (hPA_restr _ _ L_in α_m hPt_in hSub_in hPL_αm.1)
    · 
      obtain ⟨_, ⟨L_out, hPt_out⟩, _⟩ := hSqSlabAnn (-(c₁ - δ_x)) (c₁ - δ_x)
        (Rm + 4 - 1 / 8) (Rm + 4 + 1 / 8) (by linarith) (by linarith) (by linarith)
      have hSub_out : sqSlabAnn (-(c₁ - δ_x)) (c₁ - δ_x) (Rm + 4 - 1 / 8) (Rm + 4 + 1 / 8) ⊆ C_ann_m1 := by
        intro x ⟨hx0a, hx0b, hr1, hr2⟩
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hr1, hr2⟩
      exact hPA_congr (fun x hx => hβ_on_αm1 x (hSub_out hx))
        (hPA_restr _ _ L_out α_m1 hPt_out hSub_out hPL_αm1.1)

  have hPA_Csh : IsPiecewiseAffineMapOn C_sh β_sh :=
    hPA_restr C_sh C_two cells_Csh β_sh hPart_Csh hCsh_sub_Ctwo hPA_Ctwo

  have hPA_Cin : IsPiecewiseAffineMapOn C_in β_sh :=
    hPA_restr C_in C_two cells_Cin β_sh hPart_Cin (hCin_sub_Csh.trans hCsh_sub_Ctwo) hPA_Ctwo

  
  have hBranch_Ctwo : ∀ x ∈ C_two,
      c₁ - δ_x ≤ |x 0| ∨
      (|x 0| < c₁ - δ_x ∧ x ∈ C_ann_m) ∨
      (|x 0| < c₁ - δ_x ∧ x ∈ C_ann_m1) := by
    intro x ⟨hx0, hr1, hr2, hcol⟩
    by_cases hc : c₁ - δ_x ≤ |x 0|
    · exact Or.inl hc
    · have hlt : |x 0| < c₁ - δ_x := lt_of_not_ge hc
      rcases hcol.resolve_left hc with hin | hout
      · exact Or.inr (Or.inl ⟨hlt, hx0, hr1, hin⟩)
      · exact Or.inr (Or.inr ⟨hlt, hx0, hout, hr2⟩)

  have hBranch_sep : ∀ x ∈ C_two,
      (c₁ - δ_x ≤ |x 0| → c₁ - δ_x ≤ |h_tilde_inv (β_sh x) 0|) ∧
      (|x 0| < c₁ - δ_x → x ∈ C_ann_m →
        |h_tilde_inv (β_sh x) 0| < c₁ - δ_x ∧
        max (|h_tilde_inv (β_sh x) 1|) (|h_tilde_inv (β_sh x) 2|) < Rm + 1 / 2) ∧
      (|x 0| < c₁ - δ_x → x ∈ C_ann_m1 →
        |h_tilde_inv (β_sh x) 0| < c₁ - δ_x ∧
        Rm + 7 / 2 < max (|h_tilde_inv (β_sh x) 1|) (|h_tilde_inv (β_sh x) 2|)) := by
    intro x _
    refine ⟨?_, ?_, ?_⟩
    · intro hc; rw [hβ_on_ht x hc, hLeft_ht]; exact hc
    · intro hc hx_m
      rw [hβ_on_αm x hx_m]
      refine ⟨hGuard_αm x hx_m hc, ?_⟩
      rcases hImg_αm ⟨x, hx_m, rfl⟩ with ⟨u, ⟨_, _, hur_hi⟩, hEq⟩
      rw [← hEq, hLeft_ht]
      exact hur_hi
    · intro hc hx_m1
      rw [hβ_on_αm1 x hx_m1]
      refine ⟨hGuard_αm1 x hx_m1 hc, ?_⟩
      rcases hImg_αm1 ⟨x, hx_m1, rfl⟩ with ⟨u, ⟨_, hur_lo, _⟩, hEq⟩
      rw [← hEq, hLeft_ht]
      linarith

  have hInj_Ctwo : Set.InjOn β_sh C_two := by
    intro x hx y hy hEq
    have hwx := hBranch_sep x hx
    have hwy := hBranch_sep y hy
    rcases hBranch_Ctwo x hx with hcx | ⟨hcx, hxm⟩ | ⟨hcx, hxm1⟩ <;>
      rcases hBranch_Ctwo y hy with hcy | ⟨hcy, hym⟩ | ⟨hcy, hym1⟩
    · rw [hβ_on_ht x hcx, hβ_on_ht y hcy] at hEq
      exact hInj_ht hEq
    · exfalso; have h1 := hwx.1 hcx; have h2 := (hwy.2.1 hcy hym).1; rw [hEq] at h1; linarith
    · exfalso; have h1 := hwx.1 hcx; have h2 := (hwy.2.2 hcy hym1).1; rw [hEq] at h1; linarith
    · exfalso; have h1 := (hwx.2.1 hcx hxm).1; have h2 := hwy.1 hcy; rw [hEq] at h1; linarith
    · rw [hβ_on_αm x hxm, hβ_on_αm y hym] at hEq
      calc x = α_m_inv (α_m x) := (hPL_αm.2.2.2.2.1 x hxm).symm
        _ = α_m_inv (α_m y) := by rw [hEq]
        _ = y := hPL_αm.2.2.2.2.1 y hym
    · exfalso; have h1 := (hwx.2.1 hcx hxm).2; have h2 := (hwy.2.2 hcy hym1).2; rw [hEq] at h1; linarith
    · exfalso; have h1 := (hwx.2.2 hcx hxm1).1; have h2 := hwy.1 hcy; rw [hEq] at h1; linarith
    · exfalso; have h1 := (hwx.2.2 hcx hxm1).2; have h2 := (hwy.2.1 hcy hym).2; rw [hEq] at h1; linarith
    · rw [hβ_on_αm1 x hxm1, hβ_on_αm1 y hym1] at hEq
      calc x = α_m1_inv (α_m1 x) := (hPL_αm1.2.2.2.2.1 x hxm1).symm
        _ = α_m1_inv (α_m1 y) := by rw [hEq]
        _ = y := hPL_αm1.2.2.2.2.1 y hym1

  
  obtain ⟨β_sh_inv, hPA_inv_two, hLeft_two, hRight_two⟩ :=
    hPAInv C_two β_sh hComp_Ctwo hPA_Ctwo hInj_Ctwo
  obtain ⟨b_inv_sh, hPA_inv_sh_raw, hLeft_sh_raw, _⟩ :=
    hPAInv C_sh β_sh hComp_Csh hPA_Csh (hInj_Ctwo.mono hCsh_sub_Ctwo)

  have hPL_two : IsPLHomeoOn C_two (β_sh '' C_two) β_sh β_sh_inv := by
    refine ⟨hPA_Ctwo, hPA_inv_two, fun x hx => ⟨x, hx, rfl⟩, ?_, hLeft_two, hRight_two⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hLeft_two x hx]
    exact hx

  have hPA_inv_sh : IsPiecewiseAffineMapOn (β_sh '' C_sh) β_sh_inv := by
    refine hPA_congr (fun y hy => ?_) hPA_inv_sh_raw
    rcases hy with ⟨u, hu, rfl⟩
    rw [hLeft_two u (hCsh_sub_Ctwo hu), hLeft_sh_raw u hu]

  have hPL_sh : IsPLHomeoOn C_sh (β_sh '' C_sh) β_sh β_sh_inv := by
    refine ⟨hPA_Csh, hPA_inv_sh, fun x hx => ⟨x, hx, rfl⟩, ?_,
      fun x hx => hLeft_two x (hCsh_sub_Ctwo hx),
      fun y hy => hRight_two y (Set.image_mono hCsh_sub_Ctwo hy)⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hLeft_two x (hCsh_sub_Ctwo hx)]
    exact hx

  
  have hS9 : ∀ x ∈ C_two, c₁ - δ_x ≤ |x 0| → β_sh x = h_tilde x :=
    fun x _ hc => hβ_on_ht x hc

  have hS10 : ∀ x ∈ C_two, |x 0| ≤ c₁ - δ_x → max (|x 1|) (|x 2|) ≤ Rm + 1 / 8 →
      β_sh x = α_m x := by
    intro x hx _ hxr
    exact hβ_on_αm x ⟨hx.1, hx.2.1, hxr⟩

  have hS11 : ∀ x ∈ C_two, |x 0| ≤ c₁ - δ_x → Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|) →
      β_sh x = α_m1 x := by
    intro x hx _ hxr
    exact hβ_on_αm1 x ⟨hx.1, hxr, hx.2.2.1⟩

  have hS12 : ∀ x ∈ C_sh, |x 0| = c₁ → β_sh x = h_tilde x :=
    fun x _ hx0 => hβ_on_ht x (by linarith)

  have hS13 : ∀ x ∈ C_sh, max (|x 1|) (|x 2|) = Rm → β_sh x = α_m x := by
    intro x hx hxr
    exact hβ_on_αm x ⟨by linarith [hx.1.1], by linarith, by linarith⟩

  have hS14 : ∀ x ∈ C_sh, max (|x 1|) (|x 2|) = Rm + 4 → β_sh x = α_m1 x := by
    intro x hx hxr
    exact hβ_on_αm1 x ⟨by linarith [hx.1.1], by linarith, by linarith⟩

  
  have hStrictInt_sh : ∀ x ∈ C_sh,
      |x 0| < c₁ → Rm < max (|x 1|) (|x 2|) → max (|x 1|) (|x 2|) < Rm + 4 →
      β_sh x ∈ interior W_m := by
    intro x hx hx0_lt hxr_gt hxr_lt
    rw [hInt_Wm]
    rcases hBranch_Ctwo x (hCsh_sub_Ctwo hx) with hc | ⟨_, hxm⟩ | ⟨_, hxm1⟩
    · rw [hβ_on_ht x hc]
      have h_not_Bm : h_tilde x ∉ B_m := by
        rw [hEndMem_Bm x hc (le_of_lt hx0_lt)]
        linarith
      have h_in_int1 : h_tilde x ∈ interior B_m1 := by
        by_cases hlt16 : max (|x 1|) (|x 2|) < Rm + 4 - 1 / 16
        · exact hOpenCore_Bm1 ⟨x, ⟨hx0_lt, hlt16⟩, rfl⟩
        · have hx_ann1 : x ∈ C_ann_m1 :=
            ⟨by linarith, by linarith [not_lt.mp hlt16], by linarith⟩
          rw [← hSeam_αm1 x hx_ann1 hc]
          exact hInt_αm1 x hx_ann1 hx0_lt hxr_lt
      exact ⟨h_in_int1, h_not_Bm⟩
    · rw [hβ_on_αm x hxm]
      have h_not_Bm : α_m x ∉ B_m := by
        rw [hMem_αm x hxm (le_of_lt hx0_lt)]
        linarith
      rcases hImg_αm ⟨x, hxm, rfl⟩ with ⟨u, ⟨_, _, hur_hi⟩, hEq⟩
      have hu0_lt : |u 0| < c₁ := by
        have hlt := hLtC1_αm x hxm hx0_lt
        rwa [← hEq, hLeft_ht] at hlt
      have h_in_int1 : α_m x ∈ interior B_m1 := by
        rw [← hEq]
        exact hOpenCore_Bm1 ⟨u, ⟨hu0_lt, by linarith⟩, rfl⟩
      exact ⟨h_in_int1, h_not_Bm⟩
    · rw [hβ_on_αm1 x hxm1]
      exact ⟨hInt_αm1 x hxm1 hx0_lt hxr_lt, hAlpha1_not_Bm x hxm1⟩

  have hBdry_iff_sh : ∀ x ∈ C_sh,
      (β_sh x ∈ W_m ∧
        (β_sh x ∈ W_m \ interior W_m ↔
          |x 0| = c₁ ∨ max (|x 1|) (|x 2|) = Rm ∨ max (|x 1|) (|x 2|) = Rm + 4)) := by
    intro x hx
    rcases hx.1 with ⟨hx0_le, hxr_lo, hxr_hi⟩
    by_cases hb : |x 0| = c₁ ∨ max (|x 1|) (|x 2|) = Rm ∨ max (|x 1|) (|x 2|) = Rm + 4
    · have hmem_fr : β_sh x ∈ W_m \ interior W_m := by
        rw [hFrontier_Wm]
        rcases hb with h0 | hr | hr4
        · rw [hS12 x hx h0]; exact Or.inr ⟨x, ⟨h0, hxr_lo, hxr_hi⟩, rfl⟩
        · rw [hS13 x hx hr]; exact Or.inl (Or.inl ⟨x, ⟨hx0_le, hr⟩, rfl⟩)
        · rw [hS14 x hx hr4]; exact Or.inl (Or.inr ⟨x, ⟨hx0_le, hr4⟩, rfl⟩)
      exact ⟨hmem_fr.1, ⟨fun _ => hb, fun _ => hmem_fr⟩⟩
    · push_neg at hb
      have hx_int : β_sh x ∈ interior W_m :=
        hStrictInt_sh x hx (lt_of_le_of_ne hx0_le hb.1)
          (lt_of_le_of_ne hxr_lo hb.2.1.symm) (lt_of_le_of_ne hxr_hi hb.2.2)
      refine ⟨interior_subset hx_int, ⟨fun hfr => False.elim (hfr.2 hx_int), ?_⟩⟩
      rintro (h0 | hr | hr4)
      · exact False.elim (hb.1 h0)
      · exact False.elim (hb.2.1 hr)
      · exact False.elim (hb.2.2 hr4)

  have hS8 : β_sh '' C_sh ⊆ W_m := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBdry_iff_sh x hx).1

  have hS15 : ∀ x ∈ C_sh, β_sh x ∈ W_m \ interior W_m ↔
      |x 0| = c₁ ∨ max (|x 1|) (|x 2|) = Rm ∨ max (|x 1|) (|x 2|) = Rm + 4 :=
    fun x hx => (hBdry_iff_sh x hx).2

  have hS7 : W_m ∩ (β_sh '' C_two) = β_sh '' C_sh := by
    apply Set.Subset.antisymm
    · rintro _ ⟨hyW, x, hx_two, rfl⟩
      refine ⟨x, ⟨⟨?_, ?_, ?_⟩, hx_two.2.2.2⟩, rfl⟩
      · by_contra hgt
        rw [not_le] at hgt
        have hβ : β_sh x = h_tilde x := hβ_on_ht x (by linarith)
        rw [hβ] at hyW
        rcases hBm1_sub_Core hyW.1 with ⟨u, ⟨hu0, _⟩, hEq⟩
        have hux : u = x := hInj_ht hEq
        rw [hux] at hu0
        linarith
      · by_contra hlt
        rw [not_le] at hlt
        have hx0_le : |x 0| ≤ c₁ := by
          by_contra hgt
          rw [not_le] at hgt
          have hβ : β_sh x = h_tilde x := hβ_on_ht x (by linarith)
          rw [hβ] at hyW
          rcases hBm1_sub_Core hyW.1 with ⟨u, ⟨hu0, _⟩, hEq⟩
          have hux : u = x := hInj_ht hEq; rw [hux] at hu0; linarith
        have hx_m : x ∈ C_ann_m := ⟨hx_two.1, hx_two.2.1, by linarith⟩
        rw [hβ_on_αm x hx_m] at hyW
        rcases lt_or_eq_of_le hx0_le with hx0_lt | hx0_eq
        · exact hyW.2 (Or.inl (hInt_αm x hx_m hx0_lt hlt))
        · rw [hSeam_αm x hx_m (by linarith)] at hyW
          exact hyW.2 (Or.inr ⟨x, ⟨hx0_eq, hlt⟩, rfl⟩)
      · by_contra hgt
        rw [not_le] at hgt
        have hx0_le : |x 0| ≤ c₁ := by
          by_contra hgt0
          rw [not_le] at hgt0
          have hβ : β_sh x = h_tilde x := hβ_on_ht x (by linarith)
          rw [hβ] at hyW
          rcases hBm1_sub_Core hyW.1 with ⟨u, ⟨hu0, _⟩, hEq⟩
          have hux : u = x := hInj_ht hEq; rw [hux] at hu0; linarith
        have hx_m1 : x ∈ C_ann_m1 := ⟨hx_two.1, by linarith, hx_two.2.2.1⟩
        rw [hβ_on_αm1 x hx_m1] at hyW
        have h_not_Bm1 : α_m1 x ∉ B_m1 := by
          rw [hMem_αm1 x hx_m1 hx0_le]
          linarith
        exact h_not_Bm1 hyW.1
    · rintro y hy
      exact ⟨hS8 hy, Set.image_mono hCsh_sub_Ctwo hy⟩

  
  have hColDrift : ∀ x ∈ C_sh,
      |x 1 - h_tilde_inv (β_sh x) 1| ≤ 1 / 4 ∧ |x 2 - h_tilde_inv (β_sh x) 2| ≤ 1 / 4 := by
    intro x hx
    rcases hBranch_Ctwo x (hCsh_sub_Ctwo hx) with hc | ⟨_, hxm⟩ | ⟨_, hxm1⟩
    · rw [hβ_on_ht x hc, hLeft_ht, sub_self, sub_self, abs_zero]
      exact ⟨by norm_num, by norm_num⟩
    · rw [hβ_on_αm x hxm]
      obtain ⟨_, hd1, hd2⟩ := hDrift_αm x hxm
      rw [abs_sub_comm (x 1), abs_sub_comm (x 2)]
      exact ⟨hd1, hd2⟩
    · rw [hβ_on_αm1 x hxm1]
      obtain ⟨_, hd1, hd2⟩ := hDrift_αm1 x hxm1
      rw [abs_sub_comm (x 1), abs_sub_comm (x 2)]
      exact ⟨hd1, hd2⟩

  
  let U_two : Set R3 :=
    {x : R3 | |x 0| < c₁ + δ_x ∧
      Rm - 1 / 8 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < Rm + 4 + 1 / 8 ∧
      (c₁ - δ_x < |x 0| ∨ max (|x 1|) (|x 2|) < Rm + 1 / 8 ∨
        Rm + 4 - 1 / 8 < max (|x 1|) (|x 2|))}
  have hOpen_Utwo : IsOpen U_two :=
    (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      ((isOpen_lt continuous_const hCont_rxy).inter
        ((isOpen_lt hCont_rxy continuous_const).inter
          ((isOpen_lt continuous_const (hCont_coord 0).abs).union
            ((isOpen_lt hCont_rxy continuous_const).union
              (isOpen_lt continuous_const hCont_rxy)))))
  have hUtwo_sub_Ctwo : U_two ⊆ C_two := by
    intro x ⟨h0, h1, h2, hcol⟩
    refine ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, ?_⟩
    rcases hcol with hc | hi | ho
    · exact Or.inl (le_of_lt hc)
    · exact Or.inr (Or.inl (le_of_lt hi))
    · exact Or.inr (Or.inr (le_of_lt ho))
  have hCin_sub_Utwo : C_in ⊆ U_two := by
    intro x ⟨⟨hx0, hr1, hr2⟩, hcol⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rcases hcol with hc | hi | ho
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  let V_two : Set R3 := β_sh '' U_two
  have hOpen_Vtwo : IsOpen V_two :=
    hTK_open C_two U_two β_sh hComp_Ctwo hPA_Ctwo hInj_Ctwo
      hOpen_Utwo (interior_maximal hUtwo_sub_Ctwo hOpen_Utwo)

  
  
  
  let x_wit : R3 := BraidClosure.mkR3 0 Rm 0
  have hx_wit_Cin : x_wit ∈ C_in := by
    have hr_wit : max (|x_wit 1|) (|x_wit 2|) = Rm := by
      dsimp [x_wit]; rw [hMk1, hMk2, abs_zero, abs_of_pos hRm_pos, max_eq_left (le_of_lt hRm_pos)]
    have h0_wit : |x_wit 0| = 0 := by dsimp [x_wit]; rw [hMk0, abs_zero]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inr (Or.inl (by linarith))⟩

  let K_col : Set R3 := β_sh '' C_sh
  let K_in : Set R3 := β_sh '' C_in
  have hComp_Kcol : IsCompact K_col := hComp_Csh.image_of_continuousOn hPA_Csh.1
  have hComp_Kin : IsCompact K_in := hComp_Cin.image_of_continuousOn hPA_Cin.1
  have hNe_Kin : K_in.Nonempty := ⟨β_sh x_wit, x_wit, hx_wit_Cin, rfl⟩
  have hNe_Kcol : K_col.Nonempty := ⟨β_sh x_wit, x_wit, hCin_sub_Csh hx_wit_Cin, rfl⟩
  have hNe_Wm : W_m.Nonempty := ⟨β_sh x_wit, hS8 ⟨x_wit, hCin_sub_Csh hx_wit_Cin, rfl⟩⟩

  
  have hGPA_cd : ∀ H : PolyCell3, IsGlobalPA (cellDist H) := by
    intro H
    induction H with
    | nil => exact hGPA_const 0
    | cons p hs ih =>
      have hAff_sub : IsGlobalPA (fun z : R3 => inner ℝ p.1 z - p.2) := by
        have hEq : (fun z : R3 => inner ℝ p.1 z - p.2) =
            (fun z : R3 => inner ℝ p.1 z + (-p.2)) := by funext z; ring
        rw [hEq]; exact hGPA_aff p.1 (-p.2)
      exact (hGPA_bin _ _ hAff_sub ih).2.2.1

  have hNonneg_cd : ∀ (H : PolyCell3) (z : R3), 0 ≤ cellDist H z := by
    intro H z
    induction H with
    | nil => exact le_rfl
    | cons p hs ih => exact le_trans ih (le_max_right _ _)

  have hLeZero_cd : ∀ (H : PolyCell3) (z : R3), cellDist H z ≤ 0 ↔ z ∈ polyCellSet H := by
    intro H z
    induction H with
    | nil => simp [cellDist, polyCellSet]
    | cons p hs ih =>
      change max (inner ℝ p.1 z - p.2) (cellDist hs z) ≤ 0 ↔
        ∀ q ∈ p :: hs, inner ℝ q.1 z ≤ q.2
      rw [max_le_iff, ih, List.forall_mem_cons]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

  have hCellDist_props : ∀ H : PolyCell3,
      IsGlobalPA (cellDist H) ∧
      (∀ z : R3, 0 ≤ cellDist H z) ∧
      (∀ z : R3, cellDist H z = 0 ↔ z ∈ polyCellSet H) := by
    intro H
    refine ⟨hGPA_cd H, hNonneg_cd H, fun z => ?_⟩
    rw [← hLeZero_cd H z]
    exact ⟨le_of_eq, fun h => le_antisymm h (hNonneg_cd H z)⟩

  
  have hExistsMinPA : ∀ (L : List PolyCell3) (g : PolyCell3 → R3 → ℝ),
      L ≠ [] →
      (∀ H ∈ L, IsGlobalPA (g H)) →
      ∃ m_fn : R3 → ℝ,
        IsGlobalPA m_fn ∧
        (∀ H ∈ L, ∀ z : R3, m_fn z ≤ g H z) ∧
        (∀ z : R3, ∃ H ∈ L, m_fn z = g H z) := by
    intro L g hL_ne hg
    induction L with
    | nil => exact False.elim (hL_ne rfl)
    | cons H₀ tl ih =>
      cases tl with
      | nil =>
        refine ⟨g H₀, hg H₀ (by simp), ?_, ?_⟩
        · intro H hH z; rcases List.mem_singleton.mp hH with rfl; exact le_rfl
        · intro z; exact ⟨H₀, by simp, rfl⟩
      | cons H₁ rest =>
        obtain ⟨m_tl, hGPA_tl, hLe_tl, hEx_tl⟩ :=
          ih (List.cons_ne_nil H₁ rest) (fun H hH => hg H (by simp [hH]))
        refine ⟨fun z => min (g H₀ z) (m_tl z),
          (hGPA_bin _ _ (hg H₀ (by simp)) hGPA_tl).2.2.2, ?_, ?_⟩
        · intro H hH z
          rcases List.mem_cons.mp hH with rfl | hmem
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hLe_tl H hmem z)
        · intro z
          rcases le_total (g H₀ z) (m_tl z) with hle | hge
          · exact ⟨H₀, by simp, min_eq_left hle⟩
          · obtain ⟨H_star, hH_star, hEq_star⟩ := hEx_tl z
            exact ⟨H_star, by simp [hH_star], (min_eq_right hge).trans hEq_star⟩

  
  obtain ⟨cells_b, M_fk, w_fk, c_fk, hCells_b_ne, _, _, hFk_env⟩ :=
    hFarkasEnv K_col β_sh_inv hComp_Kcol hNe_Kcol hPA_inv_sh

  have hExtCoord : ∀ i : Fin 3,
      ∃ b_i : R3 → ℝ, IsGlobalPA b_i ∧ ∀ y ∈ K_col, b_i y = β_sh_inv y i := by
    intro i
    let g_i : PolyCell3 → R3 → ℝ :=
      fun H z => (inner ℝ (w_fk i H) z + c_fk i H) + M_fk * cellDist H z
    have hg_GPA : ∀ H ∈ cells_b, IsGlobalPA (g_i H) := fun H _ =>
      (hGPA_bin _ _ (hGPA_aff (w_fk i H) (c_fk i H))
        (hGPA_smul M_fk _ (hCellDist_props H).1)).1
    obtain ⟨b_i, hGPA_bi, hLe_bi, hEx_bi⟩ := hExistsMinPA cells_b g_i hCells_b_ne hg_GPA
    refine ⟨b_i, hGPA_bi, fun y hy => ?_⟩
    obtain ⟨hUpper, H₀, hH₀_mem, hH₀_zero, hH₀_eq⟩ := hFk_env i y hy
    apply le_antisymm
    · calc b_i y ≤ g_i H₀ y := hLe_bi H₀ hH₀_mem y
        _ = inner ℝ (w_fk i H₀) y + c_fk i H₀ := by dsimp [g_i]; rw [hH₀_zero]; ring
        _ = β_sh_inv y i := hH₀_eq.symm
    · obtain ⟨H_star, hH_star, hEq_star⟩ := hEx_bi y
      rw [hEq_star]
      simpa only [g_i, add_assoc] using hUpper H_star hH_star

  obtain ⟨b_ext1, hGPA_b1, hEq_b1⟩ := hExtCoord 1
  obtain ⟨b_ext2, hGPA_b2, hEq_b2⟩ := hExtCoord 2

  
  obtain ⟨b_inv_in, hPA_inv_in, _, _⟩ :=
    hPAInv C_in β_sh hComp_Cin hPA_Cin (hInj_Ctwo.mono (hCin_sub_Csh.trans hCsh_sub_Ctwo))
  obtain ⟨cells_in, _, _, _, hCells_in_ne, _, hKin_cells, _⟩ :=
    hFarkasEnv K_in b_inv_in hComp_Kin hNe_Kin hPA_inv_in
  obtain ⟨D_in, hGPA_Din, hLe_Din, hEx_Din⟩ :=
    hExistsMinPA cells_in cellDist hCells_in_ne (fun H _ => (hCellDist_props H).1)

  have hDin_nonneg : ∀ z : R3, 0 ≤ D_in z := by
    intro z
    obtain ⟨H, _, hEq⟩ := hEx_Din z
    rw [hEq]; exact (hCellDist_props H).2.1 z

  have hDin_zero_on_Kin : ∀ z ∈ K_in, D_in z = 0 := by
    intro z hz
    rw [hKin_cells] at hz
    rcases hz with ⟨H, hH, hzH⟩
    have hle : D_in z ≤ cellDist H z := hLe_Din H hH z
    rw [((hCellDist_props H).2.2 z).mpr hzH] at hle
    exact le_antisymm hle (hDin_nonneg z)

  have hDin_pos_outside : ∀ z : R3, z ∉ K_in → 0 < D_in z := by
    intro z hzn
    obtain ⟨H, hH, hEq⟩ := hEx_Din z
    rw [hEq]
    rcases lt_or_eq_of_le ((hCellDist_props H).2.1 z) with hpos | hzero
    · exact hpos
    · exfalso
      have hzH : z ∈ polyCellSet H := ((hCellDist_props H).2.2 z).mp hzero.symm
      apply hzn
      rw [hKin_cells]
      exact ⟨H, hH, hzH⟩

  let K_out : Set R3 := W_m \ V_two
  have hComp_Kout : IsCompact K_out := hComp_Wm.diff hOpen_Vtwo
  have hExists_dcut : ∃ d_cut : R3 → ℝ,
      IsGlobalPA d_cut ∧
      (∀ z : R3, 0 ≤ d_cut z) ∧
      (∀ z ∈ K_in, d_cut z = 0) ∧
      (∀ z ∈ K_out, 1 ≤ d_cut z) := by
    by_cases hNe_out : K_out.Nonempty
    · obtain ⟨z_min, hz_min, hMin⟩ :=
        hComp_Kout.exists_isMinOn hNe_out hGPA_Din.1.continuousOn
      have hMin' : ∀ z ∈ K_out, D_in z_min ≤ D_in z := isMinOn_iff.mp hMin
      have hz_min_not_Kin : z_min ∉ K_in := fun hmem =>
        hz_min.2 (Set.image_mono hCin_sub_Utwo hmem)
      have hδ_pos : 0 < D_in z_min := hDin_pos_outside z_min hz_min_not_Kin
      refine ⟨fun z => (D_in z_min)⁻¹ * D_in z,
        hGPA_smul (D_in z_min)⁻¹ D_in hGPA_Din, ?_, ?_, ?_⟩
      · intro z
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hδ_pos)) (hDin_nonneg z)
      · intro z hz
        dsimp only
        rw [hDin_zero_on_Kin z hz, mul_zero]
      · intro z hz
        calc (1 : ℝ) = (D_in z_min)⁻¹ * D_in z_min := (inv_mul_cancel₀ (ne_of_gt hδ_pos)).symm
          _ ≤ (D_in z_min)⁻¹ * D_in z :=
              mul_le_mul_of_nonneg_left (hMin' z hz) (inv_nonneg.mpr (le_of_lt hδ_pos))
    · rw [Set.not_nonempty_iff_eq_empty] at hNe_out
      refine ⟨fun _ => 0, hGPA_const 0, fun _ => le_rfl, fun _ _ => rfl, ?_⟩
      intro z hz
      rw [hNe_out] at hz
      exact False.elim hz

  obtain ⟨d_cut, hGPA_dcut, hdcut_nonneg, hdcut_Kin, hdcut_Kout⟩ := hExists_dcut

  
  have hWm_sub_univ : W_m ⊆ h_tilde '' Set.univ := by
    intro z hz
    rcases hBm1_sub_Core hz.1 with ⟨u, _, rfl⟩
    exact ⟨u, Set.mem_univ u, rfl⟩
  obtain ⟨_ψ₀, ψ₁, ψ₂, _, hGPA_ψ1, hGPA_ψ2, hClose_ψ⟩ :=
    hMcShane W_m h_tilde_inv (1 / 32) hComp_Wm (hCont_inv.mono hWm_sub_univ) (by norm_num)

  
  let err_fn : R3 → ℝ := fun z => max (|b_ext1 z - ψ₁ z|) (|b_ext2 z - ψ₂ z|)
  have hCont_err : Continuous err_fn :=
    ((hGPA_b1.1.sub hGPA_ψ1.1).abs).max ((hGPA_b2.1.sub hGPA_ψ2.1).abs)
  obtain ⟨z_max, _, hMax_err⟩ :=
    hComp_Wm.exists_isMaxOn hNe_Wm hCont_err.continuousOn
  let M_err : ℝ := err_fn z_max
  have hMerr_nonneg : 0 ≤ M_err := le_trans (abs_nonneg _) (le_max_left _ _)
  have hErr_le : ∀ z ∈ W_m, |b_ext1 z - ψ₁ z| ≤ M_err ∧ |b_ext2 z - ψ₂ z| ≤ M_err := by
    intro z hz
    have hle : err_fn z ≤ M_err := isMaxOn_iff.mp hMax_err z hz
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

  
  let pi1 : R3 → ℝ := fun z =>
    max (b_ext1 z - M_err * d_cut z) (min (b_ext1 z + M_err * d_cut z) (ψ₁ z))
  let pi2 : R3 → ℝ := fun z =>
    max (b_ext2 z - M_err * d_cut z) (min (b_ext2 z + M_err * d_cut z) (ψ₂ z))
  let Pi_m : R3 → ℝ × ℝ := fun z => (pi1 z, pi2 z)

  have hGPA_pi1 : IsGlobalPA pi1 := by
    have hrad : IsGlobalPA (fun z => M_err * d_cut z) := hGPA_smul M_err d_cut hGPA_dcut
    exact (hGPA_bin _ _ ((hGPA_bin _ _ hGPA_b1 hrad).2.1)
      ((hGPA_bin _ _ ((hGPA_bin _ _ hGPA_b1 hrad).1) hGPA_ψ1).2.2.2)).2.2.1

  have hGPA_pi2 : IsGlobalPA pi2 := by
    have hrad : IsGlobalPA (fun z => M_err * d_cut z) := hGPA_smul M_err d_cut hGPA_dcut
    exact (hGPA_bin _ _ ((hGPA_bin _ _ hGPA_b2 hrad).2.1)
      ((hGPA_bin _ _ ((hGPA_bin _ _ hGPA_b2 hrad).1) hGPA_ψ2).2.2.2)).2.2.1

  have hS18 : ∀ x ∈ C_in, Pi_m (β_sh x) = (x 1, x 2) := by
    intro x hx
    have hz_Kin : β_sh x ∈ K_in := ⟨x, hx, rfl⟩
    have hz_Kcol : β_sh x ∈ K_col := ⟨x, hCin_sub_Csh hx, rfl⟩
    have hd0 : d_cut (β_sh x) = 0 := hdcut_Kin (β_sh x) hz_Kin
    have hLeft_x : β_sh_inv (β_sh x) = x :=
      hLeft_two x (hCsh_sub_Ctwo (hCin_sub_Csh hx))
    have hp1 : pi1 (β_sh x) = x 1 := by
      dsimp [pi1]
      rw [hd0, mul_zero, sub_zero, add_zero, max_eq_left (min_le_left _ _),
        hEq_b1 _ hz_Kcol, hLeft_x]
    have hp2 : pi2 (β_sh x) = x 2 := by
      dsimp [pi2]
      rw [hd0, mul_zero, sub_zero, add_zero, max_eq_left (min_le_left _ _),
        hEq_b2 _ hz_Kcol, hLeft_x]
    exact Prod.ext hp1 hp2

  have hClampBound1D : ∀ {b p t r : ℝ},
      0 ≤ r → |b - t| ≤ 1 / 4 → |p - t| ≤ 1 / 4 →
      |max (b - r) (min (b + r) p) - t| ≤ 1 / 4 := by
    intro b p t r hr hb hp
    rcases abs_le.mp hb with ⟨hb_lo, hb_hi⟩
    rcases abs_le.mp hp with ⟨hp_lo, hp_hi⟩
    have hmin_lo : t - 1 / 4 ≤ min (b + r) p := le_min (by linarith) (by linarith)
    have hmin_hi : min (b + r) p ≤ t + 1 / 4 := le_trans (min_le_right _ _) (by linarith)
    have hmax_lo : t - 1 / 4 ≤ max (b - r) (min (b + r) p) :=
      le_trans hmin_lo (le_max_right _ _)
    have hmax_hi : max (b - r) (min (b + r) p) ≤ t + 1 / 4 :=
      max_le (by linarith) hmin_hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hClampExactPsi : ∀ {b p d : ℝ},
      0 ≤ M_err → 1 ≤ d → |b - p| ≤ M_err →
      max (b - M_err * d) (min (b + M_err * d) p) = p := by
    intro b p d hM hd hbp
    have hMd : M_err ≤ M_err * d := le_mul_of_one_le_right hM hd
    rcases abs_le.mp hbp with ⟨hlo, hhi⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

  have hS19 : ∀ z ∈ W_m,
      |(Pi_m z).1 - h_tilde_inv z 1| ≤ 1 / 4 ∧ |(Pi_m z).2 - h_tilde_inv z 2| ≤ 1 / 4 := by
    intro z hz
    have hψ1_bd : |ψ₁ z - h_tilde_inv z 1| ≤ 1 / 4 := by
      have h := hClose_ψ z hz 1
      rw [hMk1] at h
      linarith
    have hψ2_bd : |ψ₂ z - h_tilde_inv z 2| ≤ 1 / 4 := by
      have h := hClose_ψ z hz 2
      rw [hMk2] at h
      linarith
    by_cases hzV : z ∈ V_two
    · have hz_Kcol : z ∈ K_col := by
        dsimp only [K_col]
        rw [← hS7]
        exact ⟨hz, Set.image_mono hUtwo_sub_Ctwo hzV⟩
      rcases hz_Kcol with ⟨x, hx_sh, rfl⟩
      have hLeft_x : β_sh_inv (β_sh x) = x := hLeft_two x (hCsh_sub_Ctwo hx_sh)
      have hb1_eq : b_ext1 (β_sh x) = x 1 := by
        rw [hEq_b1 _ ⟨x, hx_sh, rfl⟩, hLeft_x]
      have hb2_eq : b_ext2 (β_sh x) = x 2 := by
        rw [hEq_b2 _ ⟨x, hx_sh, rfl⟩, hLeft_x]
      obtain ⟨hd1, hd2⟩ := hColDrift x hx_sh
      have hr_nonneg : 0 ≤ M_err * d_cut (β_sh x) :=
        mul_nonneg hMerr_nonneg (hdcut_nonneg (β_sh x))
      refine ⟨?_, ?_⟩
      · change |max (b_ext1 (β_sh x) - M_err * d_cut (β_sh x))
          (min (b_ext1 (β_sh x) + M_err * d_cut (β_sh x)) (ψ₁ (β_sh x))) -
          h_tilde_inv (β_sh x) 1| ≤ 1 / 4
        exact hClampBound1D hr_nonneg (by rwa [hb1_eq]) hψ1_bd
      · change |max (b_ext2 (β_sh x) - M_err * d_cut (β_sh x))
          (min (b_ext2 (β_sh x) + M_err * d_cut (β_sh x)) (ψ₂ (β_sh x))) -
          h_tilde_inv (β_sh x) 2| ≤ 1 / 4
        exact hClampBound1D hr_nonneg (by rwa [hb2_eq]) hψ2_bd
    · have hz_out : z ∈ K_out := ⟨hz, hzV⟩
      have hd_ge1 : 1 ≤ d_cut z := hdcut_Kout z hz_out
      obtain ⟨he1, he2⟩ := hErr_le z hz
      have hp1_eq : pi1 z = ψ₁ z := hClampExactPsi hMerr_nonneg hd_ge1 he1
      have hp2_eq : pi2 z = ψ₂ z := hClampExactPsi hMerr_nonneg hd_ge1 he2
      exact ⟨by dsimp [Pi_m]; rw [hp1_eq]; exact hψ1_bd,
        by dsimp [Pi_m]; rw [hp2_eq]; exact hψ2_bd⟩

  refine ⟨hSub_Bm_Bm1, hUnion_Bm_Wm, hInter_Bm_Wm, cells_Wm, β_sh, β_sh_inv, Pi_m, ?_⟩
  dsimp only [IsShellCollarAndClampedPA]
  exact ⟨hComp_Wm, hPart_Wm, hInt_Wm, hFrontier_Wm, hPL_two, hPL_sh, hS7, hS8,
    hS9, hS10, hS11, hS12, hS13, hS14, hS15, hGPA_pi1, hGPA_pi2, hS18, hS19⟩

