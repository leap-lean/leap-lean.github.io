import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part87
import Submission.ConwayDiagram.SharedPL.Part88
import Submission.ConwayDiagram.SharedPL.Part89
import Submission.ConwayDiagram.OneHandle.Part11
import Submission.ConwayDiagram.OneHandle.Part18
import Submission.ConwayDiagram.OneHandle.Part19

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem square_tube_slanted_sleeve_gluing_and_retract (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_step : R3 → R3) (Y_m : Set R3)
    (p : ℝ × ℝ) (r₀ δ_r δ_col μ_r c_shell c_slit r_slit ε_top' ε_bot' sgn_side : ℝ)
    (Ψ_K Φ_bic : R3 → ℝ) (S_raw K : List AnnTri3) (O_B M_K : Set R3) :
    Continuous h_tilde →
    ContinuousOn h_tilde_inv (h_tilde '' Set.univ) →
    (∀ x : R3, h_tilde_inv (h_tilde x) = x) →
    (∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde) →
    0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
    0 < δ_col →
    δ_col ≤ ((1 - (3 / 4 : ℝ) * η) - (1 - (3 / 4 : ℝ) * η - (7 / 4 : ℝ) * (η / 16))) / 7 →
    0 < r_slit → r_slit < δ_r - (15 / 8 : ℝ) * μ_r →
    c_shell ∈ Set.Ioo (δ_r - (11 / 8 : ℝ) * μ_r) (δ_r - (10 / 8 : ℝ) * μ_r) →
    (ε_top' = 1 ∨ ε_top' = -1) →
    (ε_bot' = 1 ∨ ε_bot' = -1) →
    (sgn_side = 1 ∨ sgn_side = -1) →
    (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
    (let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
     let δ_x : ℝ := η / 16
     ∀ x : R3, c₁ - 3 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
       r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
       max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
       Φ_step (h_tilde x) = x) →
    (let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
     let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
     let ℓ_b : ℝ := c_a - (10 / 16 : ℝ) * δ_col
     let ℓ₁' : ℝ := c_a - (8 / 16 : ℝ) * δ_col
     let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
     let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
     let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
     let U_win : Set R3 :=
       {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₁' ∧ |ρ_step z - r₀| < δ_r - (11 / 8 : ℝ) * μ_r}
     let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
     (∀ z ∈ W_core, z ∈ h_tilde '' {x : R3 | |x 0| ≤ ℓ₂ ∧
       r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
       max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r}) ∧
     (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |ρ_step y - r₀| < δ_r - (11 / 8 : ℝ) * μ_r) ∧
     W_core ⊆ interior Y_m ∧
     IsOrientedTriSurf2 S_raw ∧
     IsPreconnected (annSurfCarrier S_raw) ∧
     annSurfCarrier S_raw = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn_side * c_slit} ∧
     annSurfCarrier S_raw ⊆ M_K \ interior M_K ∧
     annBdryCarrier S_raw =
       h_tilde '' ({x : R3 | x 0 = ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_top' * r_slit} ∪
                   {x : R3 | x 0 = -ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_bot' * r_slit}) ∧
     {y : R3 | y ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step y 0|} =
       h_tilde '' ({x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧
                     max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_top' * r_slit} ∪
                   {x : R3 | -ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
                     max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + ε_bot' * r_slit}) ∧
     (∀ t ∈ S_raw,
       |Φ_step t.1 0| < ℓ₂ ∧
       (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
       ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
        ((∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|) ∧
         ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' annTriSet t)))) ∧
     (∀ t ∈ S_raw, ∀ y ∈ annTriSet t,
       Φ_step y 0 = ℓ₂ ∨ Φ_step y 0 = -ℓ₂ → y ∈ annBdryCarrier S_raw) ∧
     (∀ e ∈ annBdryEdges S_raw,
       (Φ_step e.1 0 = ℓ₂ ∧ Φ_step e.2 0 = ℓ₂) ∨
       (Φ_step e.1 0 = -ℓ₂ ∧ Φ_step e.2 0 = -ℓ₂)) ∧
     annNegTwoChi S_raw = annNegTwoChi K ∧
     O_B ∩ (M_K \ interior M_K) =
       {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn_side * c_slit} →
     ∃ S_fin K_ext_fin : List AnnTri3,
       IsOrientedTriSurf2 S_fin ∧
       IsOrientedTriSurf2 K_ext_fin ∧
       annSurfCarrier S_fin = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn_side * c_slit} ∧
       annSurfCarrier S_fin ⊆ M_K \ interior M_K ∧
       annSurfCarrier K_ext_fin ⊆ {z : R3 | ℓ₂ ≤ |Φ_step z 0|} ∧
       annSurfCarrier S_fin ∩ annSurfCarrier K_ext_fin = annBdryCarrier S_fin ∧
       (∀ y ∈ annBdryCarrier S_fin, |Φ_step y 0| = ℓ₂) ∧
       (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext_fin →
         IsClosed C → IsClosed (annSurfCarrier K_ext_fin \ C) →
         (C ∩ annBdryCarrier (S_fin ++ K_ext_fin)).Nonempty) ∧
       IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r (S_fin ++ K_ext_fin) ∧
       {z : R3 | z ∈ annSurfCarrier (S_fin ++ K_ext_fin) ∧ ℓ₃ ≤ |h_tilde_inv z 0|} =
         h_tilde '' {x : R3 | ℓ₃ ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
           max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
       annNegTwoChi (S_fin ++ K_ext_fin) = annNegTwoChi K ∧
       (∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
         Set.MapsTo α (Set.Icc (0 : ℝ) 1) (O_B ∩ (M_K \ interior M_K)) →
         IsNullhomotopicLoopIn (annSurfCarrier S_fin) α →
         IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α)) :=
by
  classical
  intro hCont_ht _hCont_inv hLeft_ht hPA_ht
    hδ_pos hr₀_ge hμ_pos hμ_le
    hδcol_pos hδcol_le hr_slit_pos hr_slit_lt hc_shell
    hε_top hε_bot _hsgn_side hGPA_Φ hΦ_col
  intro c₁ c_a ℓ_b ℓ₁' ℓ₂ ℓ₃ ρ_step U_win W_core hRaw
  obtain ⟨hW_in_tube, hRad_on_34, hW_sub_intY,
    hOri_raw, hConn_raw, hCar_raw, hRaw_sub_bdry,
    hBdry_raw, hCol_raw, hTriAff_raw, hTouch_raw, hEdges_raw,
    hChi_raw, hOB_eq⟩ := hRaw

  
  let δ_x : ℝ := η / 16
  let R_top : ℝ := r₀ + ε_top' * r_slit
  let R_bot : ℝ := r₀ + ε_bot' * r_slit
  let δ_col' : ℝ := δ_col / 4
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hr_slit_lt_δr : r_slit < δ_r := by linarith
  have hRtop_lo : r₀ - δ_r < R_top := by
    dsimp [R_top]; rcases hε_top with h | h <;> rw [h] <;> linarith
  have hRtop_hi : R_top < r₀ + δ_r := by
    dsimp [R_top]; rcases hε_top with h | h <;> rw [h] <;> linarith
  have hRbot_lo : r₀ - δ_r < R_bot := by
    dsimp [R_bot]; rcases hε_bot with h | h <;> rw [h] <;> linarith
  have hRbot_hi : R_bot < r₀ + δ_r := by
    dsimp [R_bot]; rcases hε_bot with h | h <;> rw [h] <;> linarith
  have hRtop_pos : 0 < R_top := by linarith
  have hRbot_pos : 0 < R_bot := by linarith
  have hℓb_pos : 0 < ℓ_b := by dsimp [ℓ_b, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
  have hℓb_lt_ℓ1 : ℓ_b < ℓ₁' := by dsimp [ℓ_b, ℓ₁']; linarith
  have hℓ1_lt_ℓ2 : ℓ₁' < ℓ₂ := by dsimp [ℓ₁', ℓ₂]; linarith
  have hℓ2_lt_ℓ3 : ℓ₂ < ℓ₃ := by dsimp [ℓ₂, ℓ₃]; linarith
  have hℓ3_lt_ca : ℓ₃ < c_a := by dsimp [ℓ₃]; linarith
  have hca_lt_c1 : c_a < c₁ := by dsimp [c_a, δ_x]; linarith
  have hc1_lt_one : c₁ < 1 := by dsimp [c₁]; linarith
  have hℓ2_pos : 0 < ℓ₂ := lt_trans hℓb_pos (lt_trans hℓb_lt_ℓ1 hℓ1_lt_ℓ2)
  have hℓ3_pos : 0 < ℓ₃ := lt_trans hℓ2_pos hℓ2_lt_ℓ3
  have hc1_pos : 0 < c₁ := lt_trans hℓ3_pos (lt_trans hℓ3_lt_ca hca_lt_c1)
  have h1η_lt_ℓ2 : 1 - η < ℓ₂ := by dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
  have hδcol'_pos : 0 < δ_col' := by dsimp [δ_col']; linarith
  have hδcol'_le : δ_col' ≤ (c₁ - c_a) / 7 := by
    dsimp [δ_col', c₁, c_a] at hδcol_le ⊢; linarith
  have hca_sub_δcol' : c_a - δ_col' = ℓ₃ := by dsimp [δ_col', ℓ₃]; ring

  
  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  let B_col : ℝ := |p.1| + |p.2| + r₀ + δ_r
  have hBcol_nonneg : 0 ≤ B_col := by
    dsimp [B_col]; linarith [abs_nonneg p.1, abs_nonneg p.2]
  let N_col : ℕ := (Int.ceil B_col).toNat + 1
  have hNcol_ge1 : 1 ≤ N_col := by omega
  have hBcol_le_Ncol : B_col ≤ (N_col : ℝ) := by
    have hceil_nn : 0 ≤ Int.ceil B_col := Int.ceil_nonneg hBcol_nonneg
    have h1 : B_col ≤ (Int.ceil B_col : ℝ) := Int.le_ceil B_col
    have h2 : ((Int.ceil B_col).toNat : ℤ) = Int.ceil B_col := Int.toNat_of_nonneg hceil_nn
    have h3 : (N_col : ℝ) = (Int.ceil B_col : ℝ) + 1 := by
      dsimp [N_col]; exact_mod_cast congrArg (· + 1) h2
    linarith
  let D_ht : Set R3 :=
    {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)}
  have hPA_Dht : IsPiecewiseAffineMapOn D_ht h_tilde := hPA_ht N_col hNcol_ge1

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]; exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i; have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  let sqLoopDom : ℝ → ℝ → Set R3 := fun s r =>
    {x : R3 | x 0 = s ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r}
  have hLoopClosedNe : ∀ (s r : ℝ), 0 < r →
      IsClosed (h_tilde '' sqLoopDom s r) ∧ (h_tilde '' sqLoopDom s r).Nonempty := by
    intro s r hr_pos
    have hCont_mp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
      (((hCont_coord 1).sub continuous_const).abs).max (((hCont_coord 2).sub continuous_const).abs)
    have hCl_dom : IsClosed (sqLoopDom s r) :=
      (isClosed_eq (hCont_coord 0) continuous_const).inter (isClosed_eq hCont_mp continuous_const)
    let B_sr : ℝ := |s| + |p.1| + |p.2| + r
    have hComp_dom : IsCompact (sqLoopDom s r) := by
      refine IsCompact.of_isClosed_subset (hCompactCube B_sr) hCl_dom ?_
      rintro x ⟨hx0, hxm⟩ i
      have hx1_le : |x 1 - p.1| ≤ r := hxm ▸ le_max_left _ _
      have hx2_le : |x 2 - p.2| ≤ r := hxm ▸ le_max_right _ _
      fin_cases i
      · change |x 0| ≤ B_sr; rw [hx0]; dsimp [B_sr]
        linarith [abs_nonneg p.1, abs_nonneg p.2]
      · change |x 1| ≤ B_sr
        have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
          calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
            _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
        dsimp [B_sr]; linarith [abs_nonneg s, abs_nonneg p.2]
      · change |x 2| ≤ B_sr
        have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
          calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
            _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
        dsimp [B_sr]; linarith [abs_nonneg s, abs_nonneg p.1]
    let x_wit : R3 := BraidClosure.mkR3 s (p.1 + r) p.2
    have hwit_mem : x_wit ∈ sqLoopDom s r := by
      refine ⟨rfl, ?_⟩
      change max (|(p.1 + r) - p.1|) (|p.2 - p.2|) = r
      rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr_pos, max_eq_left (le_of_lt hr_pos)]
    exact ⟨(hComp_dom.image hCont_ht).isClosed, ⟨h_tilde x_wit, x_wit, hwit_mem, rfl⟩⟩

  have hLoopDisj : ∀ (s₁ r₁ s₂ r₂ : ℝ), s₁ ≠ s₂ →
      Disjoint (h_tilde '' sqLoopDom s₁ r₁) (h_tilde '' sqLoopDom s₂ r₂) := by
    intro s₁ r₁ s₂ r₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, ⟨hx₁0, _⟩, rfl⟩ ⟨x₂, ⟨hx₂0, _⟩, hEq⟩
    have hx_eq : x₁ = x₂ := hInj_ht hEq.symm
    exact hne (hx₁0.symm.trans (congrArg (fun u : R3 => u 0) hx_eq |>.trans hx₂0))

  let S_seam_pos : Set R3 := h_tilde '' sqLoopDom ℓ₂ R_top
  let S_seam_neg : Set R3 := h_tilde '' sqLoopDom (-ℓ₂) R_bot
  let C_end_pos : Set R3 := h_tilde '' sqLoopDom c₁ r₀
  let C_end_neg : Set R3 := h_tilde '' sqLoopDom (-c₁) r₀
  obtain ⟨hCl_sp, hNe_sp⟩ := hLoopClosedNe ℓ₂ R_top hRtop_pos
  obtain ⟨hCl_sn, _⟩ := hLoopClosedNe (-ℓ₂) R_bot hRbot_pos
  obtain ⟨hCl_ep, hNe_ep⟩ := hLoopClosedNe c₁ r₀ hr₀_pos
  obtain ⟨hCl_en, hNe_en⟩ := hLoopClosedNe (-c₁) r₀ hr₀_pos
  have hDisj_sp_sn : Disjoint S_seam_pos S_seam_neg := hLoopDisj ℓ₂ R_top (-ℓ₂) R_bot (by linarith)
  have hDisj_sp_ep : Disjoint S_seam_pos C_end_pos := hLoopDisj ℓ₂ R_top c₁ r₀ (by linarith)
  have hDisj_sn_ep : Disjoint S_seam_neg C_end_pos := hLoopDisj (-ℓ₂) R_bot c₁ r₀ (by linarith)
  have hDisj_sn_en : Disjoint S_seam_neg C_end_neg := hLoopDisj (-ℓ₂) R_bot (-c₁) r₀ (by linarith)
  have hDisj_sn_sp : Disjoint S_seam_neg S_seam_pos := hDisj_sp_sn.symm

  
  have hSegLeftOfDisjClosed : ∀ {U V : Set R3} {a b x₀ : R3},
      IsClosed U → IsClosed V → Disjoint U V →
      segment ℝ a b ⊆ U ∪ V → x₀ ∈ segment ℝ a b → x₀ ∈ U →
      segment ℝ a b ⊆ U := by
    intro U V a b x₀ hU hV hDisj hSub hx₀_seg hx₀_U
    have hInter : segment ℝ a b ∩ (U ∩ V) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hDisj, Set.inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (convex_segment a b).isPreconnected U V hU hV hSub hInter with hL | hR
    · exact hL
    · exfalso; exact Set.disjoint_left.mp hDisj hx₀_U (hR hx₀_seg)

  
  have hSquareEdgeAffSideOfBdrySub : ∀ {s R : ℝ} {e : R3 × R3},
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        h_tilde_inv ((1 - α) • e.1 + α • e.2) =
          (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2) →
      segment ℝ e.1 e.2 ⊆ h_tilde '' sqLoopDom s R →
      HasSquareEdgeAffSide h_tilde_inv p R e := by
    intro s R e hAff hSub
    refine ⟨hAff, ?_⟩
    rcases hSub (left_mem_segment ℝ e.1 e.2) with ⟨x₁, ⟨_, hx₁m⟩, hx₁_eq⟩
    rcases hSub (right_mem_segment ℝ e.1 e.2) with ⟨x₂, ⟨_, hx₂m⟩, hx₂_eq⟩
    have hu_m : max (|h_tilde_inv e.1 1 - p.1|) (|h_tilde_inv e.1 2 - p.2|) = R := by
      rw [← hx₁_eq, hLeft_ht]; exact hx₁m
    have hw_m : max (|h_tilde_inv e.2 1 - p.1|) (|h_tilde_inv e.2 2 - p.2|) = R := by
      rw [← hx₂_eq, hLeft_ht]; exact hx₂m
    rcases abs_le.mp (hu_m ▸ le_max_left _ _) with ⟨hu1_lo, hu1_hi⟩
    rcases abs_le.mp (hu_m ▸ le_max_right _ _) with ⟨hu2_lo, hu2_hi⟩
    rcases abs_le.mp (hw_m ▸ le_max_left _ _) with ⟨hw1_lo, hw1_hi⟩
    rcases abs_le.mp (hw_m ▸ le_max_right _ _) with ⟨hw2_lo, hw2_hi⟩
    let m : R3 := (1 - (1 / 2 : ℝ)) • e.1 + (1 / 2 : ℝ) • e.2
    have hm_seg : m ∈ segment ℝ e.1 e.2 := by
      rw [segment_eq_image_lineMap]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, AffineMap.lineMap_apply_module e.1 e.2 (1 / 2)⟩
    rcases hSub hm_seg with ⟨xm, ⟨_, hxmm⟩, hxm_eq⟩
    have hm_max : max (|h_tilde_inv m 1 - p.1|) (|h_tilde_inv m 2 - p.2|) = R := by
      rw [← hxm_eq, hLeft_ht]; exact hxmm
    have hm_inv : h_tilde_inv m = (1 - (1 / 2 : ℝ)) • h_tilde_inv e.1 + (1 / 2 : ℝ) • h_tilde_inv e.2 :=
      hAff (1 / 2) ⟨by norm_num, by norm_num⟩
    have hm1 : h_tilde_inv m 1 = (1 - (1 / 2 : ℝ)) * h_tilde_inv e.1 1 + (1 / 2 : ℝ) * h_tilde_inv e.2 1 := by
      rw [hm_inv]; rfl
    have hm2 : h_tilde_inv m 2 = (1 - (1 / 2 : ℝ)) * h_tilde_inv e.1 2 + (1 / 2 : ℝ) * h_tilde_inv e.2 2 := by
      rw [hm_inv]; rfl
    have hLinSeg : ∀ (i : Fin 3) (c : ℝ),
        h_tilde_inv e.1 i - (if i = 1 then p.1 else p.2) = c →
        h_tilde_inv e.2 i - (if i = 1 then p.1 else p.2) = c →
        ∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z i - (if i = 1 then p.1 else p.2) = c := by
      intro i c hc1 hc2 z hz
      rw [segment_eq_image_lineMap] at hz
      rcases hz with ⟨α, hα, rfl⟩
      rw [AffineMap.lineMap_apply_module, hAff α hα]
      change (1 - α) * h_tilde_inv e.1 i + α * h_tilde_inv e.2 i - (if i = 1 then p.1 else p.2) = c
      calc (1 - α) * h_tilde_inv e.1 i + α * h_tilde_inv e.2 i - (if i = 1 then p.1 else p.2)
          = (1 - α) * (h_tilde_inv e.1 i - (if i = 1 then p.1 else p.2)) +
              α * (h_tilde_inv e.2 i - (if i = 1 then p.1 else p.2)) := by ring
        _ = (1 - α) * c + α * c := by rw [hc1, hc2]
        _ = c := by ring
    rcases max_choice (|h_tilde_inv m 1 - p.1|) (|h_tilde_inv m 2 - p.2|) with hc1 | hc2
    · rw [hc1] at hm_max
      rcases le_total 0 (h_tilde_inv m 1 - p.1) with hnn | hnp
      · rw [abs_of_nonneg hnn] at hm_max
        left
        simpa using hLinSeg 1 R (by dsimp; linarith) (by dsimp; linarith)
      · rw [abs_of_nonpos hnp] at hm_max
        right; left
        simpa using hLinSeg 1 (-R) (by dsimp; linarith) (by dsimp; linarith)
    · rw [hc2] at hm_max
      rcases le_total 0 (h_tilde_inv m 2 - p.2) with hnn | hnp
      · rw [abs_of_nonneg hnn] at hm_max
        right; right; left
        simpa using hLinSeg 2 R (by dsimp; linarith) (by dsimp; linarith)
      · rw [abs_of_nonpos hnp] at hm_max
        right; right; right
        simpa using hLinSeg 2 (-R) (by dsimp; linarith) (by dsimp; linarith)

  
  have hAffSubseg : ∀ {r : ℝ} {e e' : R3 × R3} {α₁ α₂ : ℝ},
      HasSquareEdgeAffSide h_tilde_inv p r e →
      α₁ ∈ Set.Icc (0 : ℝ) 1 → α₂ ∈ Set.Icc (0 : ℝ) 1 →
      e'.1 = (1 - α₁) • e.1 + α₁ • e.2 →
      e'.2 = (1 - α₂) • e.1 + α₂ • e.2 →
      segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 →
      HasSquareEdgeAffSide h_tilde_inv p r e' := by
    intro r e e' α₁ α₂ hAff hα₁ hα₂ he'1 he'2 hSub
    refine ⟨?_, ?_⟩
    · intro β hβ
      let γ : ℝ := (1 - β) * α₁ + β * α₂
      have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨add_nonneg (mul_nonneg (by linarith [hβ.2]) hα₁.1) (mul_nonneg hβ.1 hα₂.1), ?_⟩
        calc (1 - β) * α₁ + β * α₂
            ≤ (1 - β) * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hα₁.2 (by linarith [hβ.2]))
                (mul_le_mul_of_nonneg_left hα₂.2 hβ.1)
          _ = 1 := by ring
      have hComb : (1 - β) • e'.1 + β • e'.2 = (1 - γ) • e.1 + γ • e.2 := by
        rw [he'1, he'2]; ext i
        change (1 - β) * ((1 - α₁) * e.1 i + α₁ * e.2 i) + β * ((1 - α₂) * e.1 i + α₂ * e.2 i) =
          (1 - ((1 - β) * α₁ + β * α₂)) * e.1 i + ((1 - β) * α₁ + β * α₂) * e.2 i
        ring
      rw [hComb, hAff.1 γ hγ, he'1, he'2, hAff.1 α₁ hα₁, hAff.1 α₂ hα₂]
      ext i
      change (1 - ((1 - β) * α₁ + β * α₂)) * h_tilde_inv e.1 i +
          ((1 - β) * α₁ + β * α₂) * h_tilde_inv e.2 i =
        (1 - β) * ((1 - α₁) * h_tilde_inv e.1 i + α₁ * h_tilde_inv e.2 i) +
        β * ((1 - α₂) * h_tilde_inv e.1 i + α₂ * h_tilde_inv e.2 i)
      ring
    · rcases hAff.2 with h1 | h2 | h3 | h4
      · exact Or.inl (fun z hz => h1 z (hSub hz))
      · exact Or.inr (Or.inl (fun z hz => h2 z (hSub hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => h3 z (hSub hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => h4 z (hSub hz))))

  
  have hBdry_raw_eq : annBdryCarrier S_raw = S_seam_pos ∪ S_seam_neg := by
    rw [hBdry_raw, Set.image_union]
  have hNe_raw : S_raw ≠ [] := by
    intro hEmpty
    rcases hNe_sp with ⟨z₀, hz₀⟩
    have hz₀_bdry : z₀ ∈ annBdryCarrier S_raw := by rw [hBdry_raw_eq]; exact Or.inl hz₀
    rw [hEmpty] at hz₀_bdry
    rcases hz₀_bdry with ⟨e, he, _⟩
    simp [annBdryEdges, annDirEdges] at he

  have hRaw_inv_bounds : ∀ z ∈ annSurfCarrier S_raw,
      ∃ x : R3, |x 0| ≤ ℓ₂ ∧
        r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r ∧ z = h_tilde x := by
    intro z hz
    have hzW : z ∈ W_core := by rw [hCar_raw] at hz; exact hz.1
    rcases hW_in_tube z hzW with ⟨x, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨x, h1, h2, h3, rfl⟩

  have hSeam_raw_pos : ∀ z ∈ annSurfCarrier S_raw,
      h_tilde_inv z 0 = ℓ₂ ↔ z ∈ S_seam_pos := by
    intro z hz
    constructor
    · intro hz0
      obtain ⟨x, _, hxm_lo, hxm_hi, rfl⟩ := hRaw_inv_bounds z hz
      rw [hLeft_ht] at hz0
      have hΦx : Φ_step (h_tilde x) = x := by
        apply hΦ_col x
        · rw [hz0, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · rw [hz0, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · linarith
        · linarith
      rcases hz with ⟨t, ht, hzt⟩
      have hz_bdry : h_tilde x ∈ annBdryCarrier S_raw :=
        hTouch_raw t ht (h_tilde x) hzt (Or.inl (by rw [hΦx]; exact hz0))
      rw [hBdry_raw_eq] at hz_bdry
      rcases hz_bdry with hpos | ⟨x', ⟨hx'0, _⟩, hEq⟩
      · exact hpos
      · exfalso; have hEqx := hInj_ht hEq; subst hEqx; linarith
    · rintro ⟨x, ⟨hx0, _⟩, rfl⟩; rw [hLeft_ht, hx0]

  have hSeam_raw_neg : ∀ z ∈ annSurfCarrier S_raw,
      h_tilde_inv z 0 = -ℓ₂ ↔ z ∈ S_seam_neg := by
    intro z hz
    constructor
    · intro hz0
      obtain ⟨x, _, hxm_lo, hxm_hi, rfl⟩ := hRaw_inv_bounds z hz
      rw [hLeft_ht] at hz0
      have hΦx : Φ_step (h_tilde x) = x := by
        apply hΦ_col x
        · rw [hz0, abs_neg, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · rw [hz0, abs_neg, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · linarith
        · linarith
      rcases hz with ⟨t, ht, hzt⟩
      have hz_bdry : h_tilde x ∈ annBdryCarrier S_raw :=
        hTouch_raw t ht (h_tilde x) hzt (Or.inr (by rw [hΦx]; exact hz0))
      rw [hBdry_raw_eq] at hz_bdry
      rcases hz_bdry with ⟨x', ⟨hx'0, _⟩, hEq⟩ | hneg
      · exfalso; have hEqx := hInj_ht hEq; subst hEqx; linarith
      · exact hneg
    · rintro ⟨x, ⟨hx0, _⟩, rfl⟩; rw [hLeft_ht, hx0]

  have hRaw_edge_aff_inv : ∀ e ∈ annBdryEdges S_raw, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      h_tilde_inv ((1 - α) • e.1 + α • e.2) =
        (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2 := by
    intro e he α hα
    have he_dir : e ∈ annDirEdges S_raw := List.mem_of_mem_filter he
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he_dir
    rcases he_dir with ⟨t, ht, he_tri⟩
    have he1_in : e.1 ∈ annTriSet t := by
      apply subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      rcases he_tri with rfl | rfl | rfl <;> simp
    have he2_in : e.2 ∈ annTriSet t := by
      apply subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      rcases he_tri with rfl | rfl | rfl <;> simp
    have he1_abs : |Φ_step e.1 0| = ℓ₂ := by
      rcases hEdges_raw e he with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1, abs_of_pos hℓ2_pos]
      · rw [h1, abs_neg, abs_of_pos hℓ2_pos]
    obtain ⟨_, ⟨B, hEqB⟩, hBranch⟩ := hTriAff_raw t ht
    have hge_ℓb : ∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0| := by
      rcases hBranch with hle | ⟨hge, _⟩
      · exfalso; have := hle e.1 he1_in; linarith
      · exact hge
    have hInvEqB : ∀ y ∈ annTriSet t, h_tilde_inv y = B y := by
      intro y hy
      have hy_col : y ∈ {z : R3 | z ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step z 0|} :=
        ⟨⟨t, ht, hy⟩, hge_ℓb y hy⟩
      rw [hCol_raw] at hy_col
      rcases hy_col with ⟨x, hxm, rfl⟩
      have hΦx : Φ_step (h_tilde x) = x := by
        rcases hxm with ⟨hx0_lo, hx0_hi, hxm_eq⟩ | ⟨hx0_lo, hx0_hi, hxm_eq⟩
        · apply hΦ_col x
          · rw [abs_of_nonneg (by linarith)]; dsimp [ℓ_b, c_a, c₁, δ_x] at hδcol_le hx0_lo ⊢; linarith
          · rw [abs_of_nonneg (by linarith)]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hx0_hi ⊢; linarith
          · rw [hxm_eq]; linarith
          · rw [hxm_eq]; linarith
        · apply hΦ_col x
          · rw [abs_of_nonpos (by linarith)]; dsimp [ℓ_b, c_a, c₁, δ_x] at hδcol_le hx0_hi ⊢; linarith
          · rw [abs_of_nonpos (by linarith)]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hx0_lo ⊢; linarith
          · rw [hxm_eq]; linarith
          · rw [hxm_eq]; linarith
      calc h_tilde_inv (h_tilde x) = x := hLeft_ht x
        _ = Φ_step (h_tilde x) := hΦx.symm
        _ = B (h_tilde x) := hEqB hy
    have hz_in : (1 - α) • e.1 + α • e.2 ∈ annTriSet t :=
      (convex_convexHull ℝ _).segment_subset he1_in he2_in
        (by rw [segment_eq_image_lineMap]; exact ⟨α, hα, AffineMap.lineMap_apply_module e.1 e.2 α⟩)
    rw [hInvEqB _ hz_in, hInvEqB _ he1_in, hInvEqB _ he2_in]
    rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]

  have hAff_raw_pos : ∀ e ∈ annBdryEdges S_raw, e.1 ∈ S_seam_pos →
      HasSquareEdgeAffSide h_tilde_inv p R_top e := by
    intro e he he1_sp
    have hSeg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_pos ∪ S_seam_neg := by
      rw [← hBdry_raw_eq]; exact fun z hz => ⟨e, he, hz⟩
    have hSeg_sp : segment ℝ e.1 e.2 ⊆ S_seam_pos :=
      hSegLeftOfDisjClosed hCl_sp hCl_sn hDisj_sp_sn hSeg_bdry (left_mem_segment ℝ e.1 e.2) he1_sp
    exact hSquareEdgeAffSideOfBdrySub (hRaw_edge_aff_inv e he) hSeg_sp

  have hAff_raw_neg : ∀ e ∈ annBdryEdges S_raw, e.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p R_bot e := by
    intro e he he1_sn
    have hSeg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_neg ∪ S_seam_pos := by
      rw [Set.union_comm, ← hBdry_raw_eq]; exact fun z hz => ⟨e, he, hz⟩
    have hSeg_sn : segment ℝ e.1 e.2 ⊆ S_seam_neg :=
      hSegLeftOfDisjClosed hCl_sn hCl_sp hDisj_sn_sp hSeg_bdry (left_mem_segment ℝ e.1 e.2) he1_sn
    exact hSquareEdgeAffSideOfBdrySub (hRaw_edge_aff_inv e he) hSeg_sn

  
  have hBary3 : ∀ (t : AnnTri3) (A : R3 →ᵃ[ℝ] R3) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • t.1 + β • t.2.1 + γ • t.2.2 ∈ annTriSet t ∧
      A (α • t.1 + β • t.2.1 + γ • t.2.2) = α • A t.1 + β • A t.2.1 + γ • A t.2.2 := by
    intro t A α β γ hα hβ hγ hsum
    have ht1 : t.1 ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
    have ht2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
    have ht3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
    by_cases hβγ : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      subst hβ0; subst hγ0; subst hα1
      simp [ht1]
    · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
      let θ : ℝ := γ / (β + γ)
      have hθ0 : 0 ≤ θ := div_nonneg hγ (le_of_lt hβγ_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hβγ_pos).mpr (by linarith)
      have h1θ : 1 - θ = β / (β + γ) := by
        dsimp [θ]; rw [one_sub_div (ne_of_gt hβγ_pos)]; ring_nf
      let m : R3 := AffineMap.lineMap t.2.1 t.2.2 θ
      have hm_in : m ∈ annTriSet t :=
        (convex_convexHull ℝ _).segment_subset ht2 ht3 (by rw [segment_eq_image_lineMap]; exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩)
      have hpt_eq : α • t.1 + β • t.2.1 + γ • t.2.2 = AffineMap.lineMap t.1 m (β + γ) := by
        rw [AffineMap.lineMap_apply_module, show 1 - (β + γ) = α by linarith]
        dsimp [m]; rw [AffineMap.lineMap_apply_module, h1θ, smul_add, smul_smul, smul_smul]
        rw [mul_div_cancel₀ _ (ne_of_gt hβγ_pos), mul_div_cancel₀ _ (ne_of_gt hβγ_pos), ← add_assoc]
      refine ⟨?_, ?_⟩
      · rw [hpt_eq]
        exact (convex_convexHull ℝ _).segment_subset ht1 hm_in
          (by rw [segment_eq_image_lineMap]; exact ⟨β + γ, ⟨le_of_lt hβγ_pos, by linarith⟩, rfl⟩)
      · rw [hpt_eq, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
            show 1 - (β + γ) = α by linarith]
        dsimp [m]; rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, h1θ,
          smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ (ne_of_gt hβγ_pos), mul_div_cancel₀ _ (ne_of_gt hβγ_pos), ← add_assoc]

  have hPaCutPush : ∀ (S_dom : List AnnTri3),
      S_dom ≠ [] → IsOrientedTriSurf2 S_dom →
      IsPreconnected (annSurfCarrier S_dom) →
      annSurfCarrier S_dom ⊆ D_ht →
      ∃ S_push : List AnnTri3,
        S_push ≠ [] ∧
        IsOrientedTriSurf2 S_push ∧
        IsPreconnected (annSurfCarrier S_push) ∧
        annNegTwoChi S_push = annNegTwoChi S_dom ∧
        annSurfCarrier S_push = h_tilde '' annSurfCarrier S_dom ∧
        annBdryCarrier S_push = h_tilde '' annBdryCarrier S_dom ∧
        (∀ e ∈ annBdryEdges S_push, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          h_tilde_inv ((1 - α) • e.1 + α • e.2) =
            (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2) := by
    intro S_dom hNe_dom hOri_dom hConn_dom hSub_dom
    obtain ⟨_, cells_ht, hPart_ht, hAff_ht⟩ := hPA_Dht
    let planes_ht : List (R3 × ℝ) := cells_ht.flatten
    let S_cut : List AnnTri3 := cutSurfByPlanes planes_ht S_dom
    obtain ⟨hNe_cut_fn, hOri_cut, hCar_cut, hBdry_cut, hChi_cut, _, hSide_cut⟩ :=
      hCutPlanes planes_ht S_dom hOri_dom
    have hNe_cut : S_cut ≠ [] := hNe_cut_fn hNe_dom

    have hTriAff_cut : ∀ t' ∈ S_cut, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (annTriSet t') := by
      intro t' ht'
      let g : R3 := (1 / 3 : ℝ) • t'.1 + (1 / 3 : ℝ) • t'.2.1 + (1 / 3 : ℝ) • t'.2.2
      have hg_tri : g ∈ annTriSet t' :=
        (hBary3 t' (AffineMap.id ℝ R3) (1 / 3) (1 / 3) (1 / 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      have hg_D : g ∈ D_ht := hSub_dom (hCar_cut ▸ ⟨t', ht', hg_tri⟩)
      rw [hPart_ht.2.2] at hg_D
      rcases hg_D with ⟨H₀, hH₀, hg_H₀⟩
      obtain ⟨A, hEqA⟩ := hAff_ht H₀ hH₀
      refine ⟨A, hEqA.mono ?_⟩
      intro y hy q hq
      have hq_pl : q ∈ planes_ht := List.mem_flatten.mpr ⟨H₀, hH₀, hq⟩
      rcases hSide_cut t' ht' q hq_pl with hle | hge
      · exact hle y hy
      · have ha : q.2 ≤ inner ℝ q.1 t'.1 :=
          hge t'.1 (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
        have hb : q.2 ≤ inner ℝ q.1 t'.2.1 :=
          hge t'.2.1 (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
        have hc : q.2 ≤ inner ℝ q.1 t'.2.2 :=
          hge t'.2.2 (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
        have hg_le : inner ℝ q.1 g ≤ q.2 := hg_H₀ q hq
        have hg_exp : inner ℝ q.1 g =
            (1 / 3 : ℝ) * inner ℝ q.1 t'.1 + (1 / 3 : ℝ) * inner ℝ q.1 t'.2.1 +
            (1 / 3 : ℝ) * inner ℝ q.1 t'.2.2 := by
          dsimp [g]; simp only [inner_add_right, inner_smul_right]
        have ha_le : inner ℝ q.1 t'.1 ≤ q.2 := by linarith
        have hb_le : inner ℝ q.1 t'.2.1 ≤ q.2 := by linarith
        have hc_le : inner ℝ q.1 t'.2.2 ≤ q.2 := by linarith
        have hConv_hs : Convex ℝ {z : R3 | inner ℝ q.1 z ≤ q.2} := by
          intro z₁ hz₁ z₂ hz₂ u v hu hv huv
          change inner ℝ q.1 (u • z₁ + v • z₂) ≤ q.2
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc u * inner ℝ q.1 z₁ + v * inner ℝ q.1 z₂
              ≤ u * q.2 + v * q.2 :=
                add_le_add (mul_le_mul_of_nonneg_left hz₁ hu) (mul_le_mul_of_nonneg_left hz₂ hv)
            _ = (u + v) * q.2 := by ring
            _ = q.2 := by rw [huv, one_mul]
        have hSub_hs : ({t'.1, t'.2.1, t'.2.2} : Set R3) ⊆ {z : R3 | inner ℝ q.1 z ≤ q.2} := by
          rintro z (rfl | rfl | rfl)
          · exact ha_le
          · exact hb_le
          · exact hc_le
        exact convexHull_min hSub_hs hConv_hs hy

    let mapTri : AnnTri3 → AnnTri3 := fun t => (h_tilde t.1, h_tilde t.2.1, h_tilde t.2.2)
    let mapEdge : R3 × R3 → R3 × R3 := fun e => (h_tilde e.1, h_tilde e.2)
    have hInj_tri : Function.Injective mapTri := by
      rintro ⟨a₁, b₁, c₁'⟩ ⟨a₂, b₂, c₂'⟩ hEq
      simp only [mapTri, Prod.mk.injEq] at hEq
      exact Prod.ext (hInj_ht hEq.1) (Prod.ext (hInj_ht hEq.2.1) (hInj_ht hEq.2.2))
    have hInj_edge : Function.Injective mapEdge := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
      simp only [mapEdge, Prod.mk.injEq] at hEq
      exact Prod.ext (hInj_ht hEq.1) (hInj_ht hEq.2)

    let S_push : List AnnTri3 := S_cut.map mapTri
    have hTriSet_push : ∀ t' ∈ S_cut, annTriSet (mapTri t') = h_tilde '' annTriSet t' := by
      intro t' ht'
      obtain ⟨A, hEqA⟩ := hTriAff_cut t' ht'
      have hSubV : ({t'.1, t'.2.1, t'.2.2} : Set R3) ⊆ annTriSet t' :=
        subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3)
      have hImgV : ({h_tilde t'.1, h_tilde t'.2.1, h_tilde t'.2.2} : Set R3) =
          A '' ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
        rw [Set.image_insert_eq, Set.image_pair,
          ← hEqA (hSubV (by simp)), ← hEqA (hSubV (by simp)), ← hEqA (hSubV (by simp))]
      calc annTriSet (mapTri t')
          = convexHull ℝ (A '' ({t'.1, t'.2.1, t'.2.2} : Set R3)) := by
              dsimp [annTriSet, mapTri]; rw [hImgV]
        _ = A '' annTriSet t' := (AffineMap.image_convexHull A _).symm
        _ = h_tilde '' annTriSet t' := hEqA.symm.image_eq

    have hCar_push : annSurfCarrier S_push = h_tilde '' annSurfCarrier S_dom := by
      rw [← hCar_cut]
      ext z; simp only [annSurfCarrier, S_push, List.mem_map, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨t', ht', rfl⟩, hzt⟩
        rw [hTriSet_push t' ht'] at hzt
        rcases hzt with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨t', ht', hx⟩, rfl⟩
      · rintro ⟨x, ⟨t', ht', hx⟩, rfl⟩
        refine ⟨mapTri t', ⟨t', ht', rfl⟩, ?_⟩
        rw [hTriSet_push t' ht']
        exact ⟨x, hx, rfl⟩

    have hDir_push : ∀ L : List AnnTri3,
        annDirEdges (L.map mapTri) = (annDirEdges L).map mapEdge := by
      intro L; induction L with
      | nil => rfl
      | cons t ts ih =>
        change [(h_tilde t.1, h_tilde t.2.1), (h_tilde t.2.1, h_tilde t.2.2), (h_tilde t.2.2, h_tilde t.1)] ++
            annDirEdges (ts.map mapTri) =
          [mapEdge (t.1, t.2.1), mapEdge (t.2.1, t.2.2), mapEdge (t.2.2, t.1)] ++
            (annDirEdges ts).map mapEdge
        rw [ih]

    have hBdryEdges_push : annBdryEdges S_push = (annBdryEdges S_cut).map mapEdge := by
      dsimp only [annBdryEdges, S_push]
      rw [hDir_push, List.filter_map]
      congr 1
      apply List.filter_congr
      intro e₀ _
      have hSwap_mem : (h_tilde e₀.2, h_tilde e₀.1) ∈ (annDirEdges S_cut).map mapEdge ↔
          (e₀.2, e₀.1) ∈ annDirEdges S_cut := by
        change mapEdge (e₀.2, e₀.1) ∈ (annDirEdges S_cut).map mapEdge ↔ _
        exact List.mem_map_of_injective hInj_edge
      by_cases hm : (e₀.2, e₀.1) ∈ annDirEdges S_cut <;> simp [Function.comp, mapEdge, hSwap_mem, hm]

    have hDirEdge_seg : ∀ e₀ ∈ annDirEdges S_cut,
        segment ℝ (h_tilde e₀.1) (h_tilde e₀.2) = h_tilde '' segment ℝ e₀.1 e₀.2 ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          h_tilde_inv ((1 - α) • h_tilde e₀.1 + α • h_tilde e₀.2) =
            (1 - α) • e₀.1 + α • e₀.2) := by
      intro e₀ he₀
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he₀
      rcases he₀ with ⟨t', ht', he_tri⟩
      obtain ⟨A, hEqA⟩ := hTriAff_cut t' ht'
      have he1_in : e₀.1 ∈ annTriSet t' := by
        apply subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3)
        rcases he_tri with rfl | rfl | rfl <;> simp
      have he2_in : e₀.2 ∈ annTriSet t' := by
        apply subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3)
        rcases he_tri with rfl | rfl | rfl <;> simp
      have hSeg_sub : segment ℝ e₀.1 e₀.2 ⊆ annTriSet t' :=
        (convex_convexHull ℝ _).segment_subset he1_in he2_in
      refine ⟨?_, ?_⟩
      · calc segment ℝ (h_tilde e₀.1) (h_tilde e₀.2)
            = convexHull ℝ ({A e₀.1, A e₀.2} : Set R3) := by
                rw [← convexHull_pair, hEqA he1_in, hEqA he2_in]
          _ = convexHull ℝ (A '' ({e₀.1, e₀.2} : Set R3)) := by simp
          _ = A '' convexHull ℝ ({e₀.1, e₀.2} : Set R3) := (AffineMap.image_convexHull A _).symm
          _ = A '' segment ℝ e₀.1 e₀.2 := by rw [convexHull_pair]
          _ = h_tilde '' segment ℝ e₀.1 e₀.2 := (hEqA.mono hSeg_sub).symm.image_eq
      · intro α hα
        have hz_seg : (1 - α) • e₀.1 + α • e₀.2 ∈ segment ℝ e₀.1 e₀.2 := by
          rw [segment_eq_image_lineMap]
          exact ⟨α, hα, AffineMap.lineMap_apply_module e₀.1 e₀.2 α⟩
        have hMap_eq : (1 - α) • h_tilde e₀.1 + α • h_tilde e₀.2 =
            h_tilde ((1 - α) • e₀.1 + α • e₀.2) := by
          rw [hEqA he1_in, hEqA he2_in, hEqA (hSeg_sub hz_seg)]
          rw [← AffineMap.lineMap_apply_module e₀.1 e₀.2 α, AffineMap.apply_lineMap,
              AffineMap.lineMap_apply_module]
        rw [hMap_eq, hLeft_ht]

    have hBdryCar_push : annBdryCarrier S_push = h_tilde '' annBdryCarrier S_dom := by
      rw [← hBdry_cut]
      ext z; simp only [annBdryCarrier, hBdryEdges_push, List.mem_map, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨e₀, he₀, rfl⟩, hz⟩
        have he₀_dir : e₀ ∈ annDirEdges S_cut := List.mem_of_mem_filter he₀
        change z ∈ segment ℝ (h_tilde e₀.1) (h_tilde e₀.2) at hz
        rw [(hDirEdge_seg e₀ he₀_dir).1] at hz
        rcases hz with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨e₀, he₀, hx⟩, rfl⟩
      · rintro ⟨x, ⟨e₀, he₀, hx⟩, rfl⟩
        have he₀_dir : e₀ ∈ annDirEdges S_cut := List.mem_of_mem_filter he₀
        refine ⟨mapEdge e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
        change h_tilde x ∈ segment ℝ (h_tilde e₀.1) (h_tilde e₀.2)
        rw [(hDirEdge_seg e₀ he₀_dir).1]
        exact ⟨x, hx, rfl⟩

    have hFlatVerts_map : ∀ L : List AnnTri3,
        (L.map mapTri).flatMap (fun t => [t.1, t.2.1, t.2.2]) =
          (L.flatMap (fun t => [t.1, t.2.1, t.2.2])).map h_tilde := by
      intro L; induction L with
      | nil => rfl
      | cons t ts ih => simp [mapTri, ih]

    have hVerts_perm : (annSurfVerts S_push).Perm ((annSurfVerts S_cut).map h_tilde) := by
      letI : DecidableEq R3 := Classical.decEq R3
      refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _)
        ((List.nodup_dedup _).map hInj_ht)).mpr ?_
      intro v
      dsimp only [annSurfVerts, S_push]
      rw [List.mem_dedup, hFlatVerts_map, List.mem_map, List.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, List.mem_dedup.mpr hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, List.mem_dedup.mp hu, rfl⟩

    have hChi_push : annNegTwoChi S_push = annNegTwoChi S_dom := by
      rw [← hChi_cut]
      dsimp only [annNegTwoChi, S_push]
      rw [List.length_map, hBdryEdges_push, List.length_map,
          hVerts_perm.length_eq, List.length_map]

    have hLink_map : ∀ (L : List AnnTri3) (u : R3),
        annLinkArrows (L.map mapTri) (h_tilde u) = (annLinkArrows L u).map mapEdge := by
      let stepArrow : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
        if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
        else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
        else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
        else none
      have hStep : ∀ (u : R3) (t : AnnTri3),
          stepArrow (h_tilde u) (mapTri t) = (stepArrow u t).map mapEdge := by
        intro u t
        simp only [stepArrow, mapTri, mapEdge, decide_eq_true_eq]
        by_cases c1 : u = t.1
        · rw [if_pos (congrArg h_tilde c1), if_pos c1]; rfl
        · rw [if_neg (mt hInj_ht.eq_iff.mp c1), if_neg c1]
          by_cases c2 : u = t.2.1
          · rw [if_pos (congrArg h_tilde c2), if_pos c2]; rfl
          · rw [if_neg (mt hInj_ht.eq_iff.mp c2), if_neg c2]
            by_cases c3 : u = t.2.2
            · rw [if_pos (congrArg h_tilde c3), if_pos c3]; rfl
            · rw [if_neg (mt hInj_ht.eq_iff.mp c3), if_neg c3]; rfl
      intro L u; induction L with
      | nil => rfl
      | cons t ts ih =>
        change List.filterMap (stepArrow (h_tilde u)) (mapTri t :: ts.map mapTri) =
          List.map mapEdge (List.filterMap (stepArrow u) (t :: ts))
        rw [List.filterMap_cons, List.filterMap_cons, hStep u t]
        cases stepArrow u t with
        | none => exact ih
        | some b => exact congrArg (mapEdge b :: ·) ih

    have hOri_push : IsOrientedTriSurf2 S_push := by
      refine ⟨hOri_cut.1.map hInj_tri, ?_, ?_, ?_, ?_⟩
      · dsimp only [S_push]; rw [hDir_push]; exact hOri_cut.2.1.map hInj_edge
      · intro τ hτ hCol
        rcases List.mem_map.mp hτ with ⟨t', ht', rfl⟩
        have hNC : ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := hOri_cut.2.2.1 t' ht'
        obtain ⟨A, hEqA⟩ := hTriAff_cut t' ht'
        have ha_eq : h_tilde t'.1 = A t'.1 :=
          hEqA (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
        have hb_eq : h_tilde t'.2.1 = A t'.2.1 :=
          hEqA (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
        have hc_eq : h_tilde t'.2.2 = A t'.2.2 :=
          hEqA (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
        dsimp [mapTri] at hCol
        rw [ha_eq, hb_eq, hc_eq] at hCol
        obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (A t'.1) _)).mp hCol
        obtain ⟨r_b, hr_b⟩ := hv (A t'.2.1) (by simp)
        obtain ⟨r_c, hr_c⟩ := hv (A t'.2.2) (by simp)
        change A t'.2.1 = r_b • v + A t'.1 at hr_b
        change A t'.2.2 = r_c • v + A t'.1 at hr_c
        by_cases hrb0 : r_b = 0
        · rw [hrb0, zero_smul, zero_add] at hr_b
          have hab : t'.2.1 = t'.1 := hInj_ht (hb_eq.trans (hr_b.trans ha_eq.symm))
          have hPair : ({t'.1, t'.2.1, t'.2.2} : Set R3) = {t'.1, t'.2.2} := by
            rw [hab, Set.insert_idem]
          rw [hPair] at hNC
          exact hNC (collinear_pair ℝ t'.1 t'.2.2)
        · let M : ℝ := |r_b| + |r_c| + 1
          have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg r_b, abs_nonneg r_c]
          let w_a : ℝ := (r_b - r_c) / (3 * M)
          let w_b : ℝ := r_c / (3 * M)
          let w_c : ℝ := -r_b / (3 * M)
          have hα_nn : 0 ≤ (1 / 3 : ℝ) + w_a := by
            have h3M : 0 < 3 * M := by linarith
            have hle : (-M) / (3 * M) ≤ (r_b - r_c) / (3 * M) :=
              div_le_div_of_nonneg_right
                (by dsimp [M]; linarith [neg_le_abs r_b, le_abs_self r_c]) (le_of_lt h3M)
            have heq : (-M) / (3 * M) = -(1 / 3 : ℝ) := by field_simp
            dsimp [w_a]; linarith
          have hβ_nn : 0 ≤ (1 / 3 : ℝ) + w_b := by
            have h3M : 0 < 3 * M := by linarith
            have hle : (-M) / (3 * M) ≤ r_c / (3 * M) :=
              div_le_div_of_nonneg_right (by dsimp [M]; linarith [neg_le_abs r_c, abs_nonneg r_b]) (le_of_lt h3M)
            have heq : (-M) / (3 * M) = -(1 / 3 : ℝ) := by field_simp
            dsimp [w_b]; linarith
          have hγ_nn : 0 ≤ (1 / 3 : ℝ) + w_c := by
            have h3M : 0 < 3 * M := by linarith
            have hle : (-M) / (3 * M) ≤ (-r_b) / (3 * M) :=
              div_le_div_of_nonneg_right (by dsimp [M]; linarith [le_abs_self r_b, abs_nonneg r_c]) (le_of_lt h3M)
            have heq : (-M) / (3 * M) = -(1 / 3 : ℝ) := by field_simp
            dsimp [w_c]; linarith
          have hsum_q : ((1 / 3 : ℝ) + w_a) + ((1 / 3 : ℝ) + w_b) + ((1 / 3 : ℝ) + w_c) = 1 := by
            dsimp [w_a, w_b, w_c]; ring
          obtain ⟨hp_in, hp_aff⟩ := hBary3 t' A (1 / 3) (1 / 3) (1 / 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          obtain ⟨hq_in, hq_aff⟩ := hBary3 t' A
            ((1 / 3 : ℝ) + w_a) ((1 / 3 : ℝ) + w_b) ((1 / 3 : ℝ) + w_c)
            hα_nn hβ_nn hγ_nn hsum_q
          have hAq_eq_Ap :
              A (((1 / 3 : ℝ) + w_a) • t'.1 + ((1 / 3 : ℝ) + w_b) • t'.2.1 +
                 ((1 / 3 : ℝ) + w_c) • t'.2.2) =
              A ((1 / 3 : ℝ) • t'.1 + (1 / 3 : ℝ) • t'.2.1 + (1 / 3 : ℝ) • t'.2.2) := by
            rw [hq_aff, hp_aff, hr_b, hr_c]
            have hw_sum : w_a + w_b + w_c = 0 := by dsimp [w_a, w_b, w_c]; ring
            have hw_v : w_b * r_b + w_c * r_c = 0 := by dsimp [w_b, w_c]; ring
            ext i
            change ((1 / 3 : ℝ) + w_a) * (A t'.1) i +
                ((1 / 3 : ℝ) + w_b) * (r_b * v i + (A t'.1) i) +
                ((1 / 3 : ℝ) + w_c) * (r_c * v i + (A t'.1) i) =
              (1 / 3 : ℝ) * (A t'.1) i + (1 / 3 : ℝ) * (r_b * v i + (A t'.1) i) +
              (1 / 3 : ℝ) * (r_c * v i + (A t'.1) i)
            linear_combination ((A t'.1) i) * hw_sum + (v i) * hw_v
          have hht_eq := (hEqA hq_in).trans (hAq_eq_Ap.trans (hEqA hp_in).symm)
          have hqp_eq := hInj_ht hht_eq
          have hwc_ne : r_b / (3 * M) ≠ 0 := div_ne_zero hrb0 (by linarith)
          have hc_rel : t'.2.2 = (r_c / r_b) • (t'.2.1 - t'.1) + t'.1 := by
            ext i
            have hi := congrArg (fun u : R3 => u i) hqp_eq
            change ((1 / 3 : ℝ) + w_a) * t'.1 i + ((1 / 3 : ℝ) + w_b) * t'.2.1 i +
                ((1 / 3 : ℝ) + w_c) * t'.2.2 i =
              (1 / 3 : ℝ) * t'.1 i + (1 / 3 : ℝ) * t'.2.1 i + (1 / 3 : ℝ) * t'.2.2 i at hi
            have hi' : (r_b / (3 * M)) * (t'.2.2 i - t'.1 i) = (r_c / (3 * M)) * (t'.2.1 i - t'.1 i) := by
              dsimp [w_a, w_b, w_c] at hi; linear_combination -hi
            have hi'' : r_b * (t'.2.2 i - t'.1 i) = r_c * (t'.2.1 i - t'.1 i) := by
              have h3M_ne : (3 * M : ℝ) ≠ 0 := by linarith
              field_simp [h3M_ne] at hi'
              linarith
            change t'.2.2 i = (r_c / r_b) * (t'.2.1 i - t'.1 i) + t'.1 i
            field_simp [hrb0]
            linarith
          apply hNC
          rw [collinear_iff_of_mem (Set.mem_insert t'.1 _)]
          refine ⟨t'.2.1 - t'.1, ?_⟩
          rintro z (rfl | rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · exact ⟨r_c / r_b, hc_rel⟩
      · intro τ₁ hτ₁ τ₂ hτ₂
        rcases List.mem_map.mp hτ₁ with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hτ₂ with ⟨t₂, ht₂, rfl⟩
        obtain ⟨A₁, hEqA₁⟩ := hTriAff_cut t₁ ht₁
        have hSub_inter : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆ annTriSet t₁ :=
          Set.inter_subset_left.trans (subset_convexHull ℝ _)
        have hSub_ch : convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆
            annTriSet t₁ :=
          convexHull_min hSub_inter (convex_convexHull ℝ _)
        calc annTriSet (mapTri t₁) ∩ annTriSet (mapTri t₂)
            = (h_tilde '' annTriSet t₁) ∩ (h_tilde '' annTriSet t₂) := by
                rw [hTriSet_push t₁ ht₁, hTriSet_push t₂ ht₂]
          _ = h_tilde '' (annTriSet t₁ ∩ annTriSet t₂) := (Set.image_inter hInj_ht).symm
          _ = h_tilde '' convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
                rw [hOri_cut.2.2.2.1 t₁ ht₁ t₂ ht₂]
          _ = A₁ '' convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) :=
                (hEqA₁.mono hSub_ch).image_eq
          _ = convexHull ℝ (A₁ '' (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})) :=
                AffineMap.image_convexHull A₁ _
          _ = convexHull ℝ (h_tilde '' (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})) := by
                rw [(hEqA₁.mono hSub_inter).symm.image_eq]
          _ = convexHull ℝ ((h_tilde '' ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)) ∩
                (h_tilde '' ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) := by
                rw [Set.image_inter hInj_ht]
          _ = convexHull ℝ (({(mapTri t₁).1, (mapTri t₁).2.1, (mapTri t₁).2.2} : Set R3) ∩
                {(mapTri t₂).1, (mapTri t₂).2.1, (mapTri t₂).2.2}) := by
                simp [mapTri]
      · intro v hv
        have hv_map : v ∈ (annSurfVerts S_cut).map h_tilde := hVerts_perm.subset hv
        rcases List.mem_map.mp hv_map with ⟨u, hu, rfl⟩
        obtain ⟨us, hus_nd, hu_not_mem, hFan⟩ := hOri_cut.2.2.2.2 u hu
        dsimp only [S_push]
        rw [hLink_map]
        refine ⟨us.map h_tilde, hus_nd.map hInj_ht, ?_, ?_⟩
        · intro hm
          rcases List.mem_map.mp hm with ⟨w, hw, hEq⟩
          exact hu_not_mem (hInj_ht hEq ▸ hw)
        · rcases hFan with ⟨hLen3, hPerm⟩ | ⟨hLen2, hPerm⟩
          · left
            refine ⟨by simpa using hLen3, ?_⟩
            refine (hPerm.map mapEdge).trans (List.Perm.of_eq ?_)
            apply List.ext_getElem
            · simp
            · intro n h₁ h₂; simp [mapEdge]
          · right
            refine ⟨by simpa using hLen2, ?_⟩
            refine (hPerm.map mapEdge).trans (List.Perm.of_eq ?_)
            apply List.ext_getElem
            · simp
            · intro n h₁ h₂; simp [mapEdge]

    have hNe_push : S_push ≠ [] := by
      cases h : S_cut with
      | nil => exact absurd h hNe_cut
      | cons _ _ => simp [S_push, h]

    refine ⟨S_push, hNe_push, hOri_push,
      by rw [hCar_push]; exact hConn_dom.image h_tilde hCont_ht.continuousOn,
      hChi_push, hCar_push, hBdryCar_push, ?_⟩
    intro e he α hα
    rw [hBdryEdges_push] at he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have he₀_dir : e₀ ∈ annDirEdges S_cut := List.mem_of_mem_filter he₀
    change h_tilde_inv ((1 - α) • h_tilde e₀.1 + α • h_tilde e₀.2) =
      (1 - α) • h_tilde_inv (h_tilde e₀.1) + α • h_tilde_inv (h_tilde e₀.2)
    rw [(hDirEdge_seg e₀ he₀_dir).2 α hα, hLeft_ht, hLeft_ht]

  
  let T_dom_pos := buildSquareSleeve p ℓ₂ R_top ℓ₃ r₀ c₁ r₀
  obtain ⟨hNe_Tpos, hOri_Tpos, hConn_Tpos, hChi_Tpos, hCar_Tpos, hBdry_Tpos⟩ :=
    slit_domain_two_band_square_sleeve p ℓ₂ R_top ℓ₃ r₀ c₁ r₀
      hℓ2_lt_ℓ3 (lt_trans hℓ3_lt_ca hca_lt_c1) hRtop_pos hr₀_pos hr₀_pos

  have hTpos_bounds : ∀ x ∈ annSurfCarrier T_dom_pos,
      ℓ₂ ≤ x 0 ∧ x 0 ≤ c₁ ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r := by
    intro x hx; rw [hCar_Tpos] at hx
    rcases hx with ⟨hx_lo, hx_hi, hxm⟩ | ⟨hx_lo, hx_hi, hxm⟩
    · let lam₀ : ℝ := (x 0 - ℓ₂) / (ℓ₃ - ℓ₂)
      have hlam0 : 0 ≤ lam₀ := div_nonneg (by linarith) (by linarith)
      have hlam1 : lam₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨hx_lo, by linarith, ?_, ?_⟩
      · rw [hxm]; change r₀ - δ_r < (1 - lam₀) * R_top + lam₀ * r₀
        calc r₀ - δ_r = (1 - lam₀) * (r₀ - δ_r) + lam₀ * (r₀ - δ_r) := by ring
          _ < (1 - lam₀) * R_top + lam₀ * r₀ := by
              rcases eq_or_lt_of_le hlam0 with h0 | hpos
              · rw [← h0]; simp [hRtop_lo]
              · exact add_lt_add_of_le_of_lt
                  (mul_le_mul_of_nonneg_left (le_of_lt hRtop_lo) (by linarith))
                  (mul_lt_mul_of_pos_left (by linarith) hpos)
      · rw [hxm]; change (1 - lam₀) * R_top + lam₀ * r₀ < r₀ + δ_r
        calc (1 - lam₀) * R_top + lam₀ * r₀
            < (1 - lam₀) * (r₀ + δ_r) + lam₀ * (r₀ + δ_r) := by
              rcases eq_or_lt_of_le hlam0 with h0 | hpos
              · rw [← h0]; simp [hRtop_hi]
              · exact add_lt_add_of_le_of_lt
                  (mul_le_mul_of_nonneg_left (le_of_lt hRtop_hi) (by linarith))
                  (mul_lt_mul_of_pos_left (by linarith) hpos)
          _ = r₀ + δ_r := by ring
    · refine ⟨by linarith, hx_hi, ?_, ?_⟩
      · rw [hxm]; ring_nf; linarith
      · rw [hxm]; ring_nf; linarith

  have hTpos_in_Dht : annSurfCarrier T_dom_pos ⊆ D_ht := by
    intro x hx
    obtain ⟨hx_lo, hx_hi, _, hxm_hi⟩ := hTpos_bounds x hx
    have hx0_nn : 0 ≤ x 0 := by linarith
    have hx1_le : |x 1| ≤ B_col := by
      have h1 : |x 1 - p.1| ≤ r₀ + δ_r := le_trans (le_max_left _ _) (le_of_lt hxm_hi)
      have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.2]
    have hx2_le : |x 2| ≤ B_col := by
      have h2 : |x 2 - p.2| ≤ r₀ + δ_r := le_trans (le_max_right _ _) (le_of_lt hxm_hi)
      have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.1]
    exact ⟨by rw [abs_of_nonneg hx0_nn]; linarith,
      by rw [abs_of_nonneg hx0_nn]; linarith,
      le_trans hx1_le hBcol_le_Ncol, le_trans hx2_le hBcol_le_Ncol⟩

  obtain ⟨S_col_pos, hNe_Spos, hOri_Spos, hConn_Spos, hChi_Spos,
      hCar_Spos, hBdry_Spos, hEdgeAff_Spos⟩ :=
    hPaCutPush T_dom_pos hNe_Tpos hOri_Tpos hConn_Tpos hTpos_in_Dht
  have hBdry_Spos_eq : annBdryCarrier S_col_pos = S_seam_pos ∪ C_end_pos := by
    rw [hBdry_Spos, hBdry_Tpos, Set.image_union]
  have hAff_Spos : ∀ e ∈ annBdryEdges S_col_pos, e.1 ∈ S_seam_pos →
      HasSquareEdgeAffSide h_tilde_inv p R_top e := by
    intro e he he1_sp
    have hSeg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_pos ∪ C_end_pos := by
      rw [← hBdry_Spos_eq]; exact fun z hz => ⟨e, he, hz⟩
    have hSeg_sp : segment ℝ e.1 e.2 ⊆ S_seam_pos :=
      hSegLeftOfDisjClosed hCl_sp hCl_ep hDisj_sp_ep hSeg_bdry (left_mem_segment ℝ e.1 e.2) he1_sp
    exact hSquareEdgeAffSideOfBdrySub (hEdgeAff_Spos e he) hSeg_sp

  let T_dom_neg := buildSquareSleeve p (-c₁) r₀ (-ℓ₃) r₀ (-ℓ₂) R_bot
  obtain ⟨hNe_Tneg, hOri_Tneg, hConn_Tneg, hChi_Tneg, hCar_Tneg, hBdry_Tneg⟩ :=
    slit_domain_two_band_square_sleeve p (-c₁) r₀ (-ℓ₃) r₀ (-ℓ₂) R_bot
      (by linarith) (by linarith) hr₀_pos hr₀_pos hRbot_pos

  have hTneg_bounds : ∀ x ∈ annSurfCarrier T_dom_neg,
      -c₁ ≤ x 0 ∧ x 0 ≤ -ℓ₂ ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r := by
    intro x hx; rw [hCar_Tneg] at hx
    rcases hx with ⟨hx_lo, hx_hi, hxm⟩ | ⟨hx_lo, hx_hi, hxm⟩
    · refine ⟨hx_lo, by linarith, ?_, ?_⟩
      · rw [hxm]; ring_nf; linarith
      · rw [hxm]; ring_nf; linarith
    · let lam₁ : ℝ := (x 0 - -ℓ₃) / (-ℓ₂ - -ℓ₃)
      have hlam0 : 0 ≤ lam₁ := div_nonneg (by linarith) (by linarith)
      have hlam1 : lam₁ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨by linarith, hx_hi, ?_, ?_⟩
      · rw [hxm]; change r₀ - δ_r < (1 - lam₁) * r₀ + lam₁ * R_bot
        calc r₀ - δ_r = (1 - lam₁) * (r₀ - δ_r) + lam₁ * (r₀ - δ_r) := by ring
          _ < (1 - lam₁) * r₀ + lam₁ * R_bot := by
              rcases eq_or_lt_of_le hlam0 with h0 | hpos
              · rw [← h0]; simp [hδ_pos]
              · exact add_lt_add_of_le_of_lt
                  (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
                  (mul_lt_mul_of_pos_left hRbot_lo hpos)
      · rw [hxm]; change (1 - lam₁) * r₀ + lam₁ * R_bot < r₀ + δ_r
        calc (1 - lam₁) * r₀ + lam₁ * R_bot
            < (1 - lam₁) * (r₀ + δ_r) + lam₁ * (r₀ + δ_r) := by
              rcases eq_or_lt_of_le hlam0 with h0 | hpos
              · rw [← h0]; simp [hδ_pos]
              · exact add_lt_add_of_le_of_lt
                  (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
                  (mul_lt_mul_of_pos_left hRbot_hi hpos)
          _ = r₀ + δ_r := by ring

  have hTneg_in_Dht : annSurfCarrier T_dom_neg ⊆ D_ht := by
    intro x hx
    obtain ⟨hx_lo, hx_hi, _, hxm_hi⟩ := hTneg_bounds x hx
    have hx0_np : x 0 ≤ 0 := by linarith
    have hx1_le : |x 1| ≤ B_col := by
      have h1 : |x 1 - p.1| ≤ r₀ + δ_r := le_trans (le_max_left _ _) (le_of_lt hxm_hi)
      have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.2]
    have hx2_le : |x 2| ≤ B_col := by
      have h2 : |x 2 - p.2| ≤ r₀ + δ_r := le_trans (le_max_right _ _) (le_of_lt hxm_hi)
      have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.1]
    exact ⟨by rw [abs_of_nonpos hx0_np]; linarith,
      by rw [abs_of_nonpos hx0_np]; linarith,
      le_trans hx1_le hBcol_le_Ncol, le_trans hx2_le hBcol_le_Ncol⟩

  obtain ⟨S_col_neg, hNe_Sneg, hOri_Sneg, hConn_Sneg, hChi_Sneg,
      hCar_Sneg, hBdry_Sneg, hEdgeAff_Sneg⟩ :=
    hPaCutPush T_dom_neg hNe_Tneg hOri_Tneg hConn_Tneg hTneg_in_Dht
  have hBdry_Sneg_eq : annBdryCarrier S_col_neg = S_seam_neg ∪ C_end_neg := by
    rw [hBdry_Sneg, hBdry_Tneg, Set.image_union, Set.union_comm]
  have hAff_Sneg : ∀ e ∈ annBdryEdges S_col_neg, e.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p R_bot e := by
    intro e he he1_sn
    have hSeg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_neg ∪ C_end_neg := by
      rw [← hBdry_Sneg_eq]; exact fun z hz => ⟨e, he, hz⟩
    have hSeg_sn : segment ℝ e.1 e.2 ⊆ S_seam_neg :=
      hSegLeftOfDisjClosed hCl_sn hCl_en hDisj_sn_en hSeg_bdry (left_mem_segment ℝ e.1 e.2) he1_sn
    exact hSquareEdgeAffSideOfBdrySub (hEdgeAff_Sneg e he) hSeg_sn

  
  let S₁ := barySubdivSurf S_raw
  obtain ⟨hSep_S1, hCar_S1, hBdry_S1, hChi_S1, hEdges_S1⟩ :=
    slit_bary_subdiv_bdry_sep_and_chi S_raw hNe_raw hOri_raw
  have hAff_S1_pos : ∀ e' ∈ annBdryEdges S₁, e'.1 ∈ S_seam_pos →
      HasSquareEdgeAffSide h_tilde_inv p R_top e' := by
    intro e' he' he'1_sp
    obtain ⟨e, he, α₁, hα₁, α₂, hα₂, he'1, he'2, hSeg_sub⟩ := hEdges_S1 e' he'
    have he_seg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_pos ∪ S_seam_neg := by
      rw [← hBdry_raw_eq]; exact fun z hz => ⟨e, he, hz⟩
    have he_sub_sp : segment ℝ e.1 e.2 ⊆ S_seam_pos :=
      hSegLeftOfDisjClosed hCl_sp hCl_sn hDisj_sp_sn he_seg_bdry
        (hSeg_sub (left_mem_segment ℝ e'.1 e'.2)) he'1_sp
    exact hAffSubseg (hAff_raw_pos e he (he_sub_sp (left_mem_segment ℝ e.1 e.2)))
      hα₁ hα₂ he'1 he'2 hSeg_sub
  have hAff_S1_neg : ∀ e' ∈ annBdryEdges S₁, e'.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p R_bot e' := by
    intro e' he' he'1_sn
    obtain ⟨e, he, α₁, hα₁, α₂, hα₂, he'1, he'2, hSeg_sub⟩ := hEdges_S1 e' he'
    have he_seg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_neg ∪ S_seam_pos := by
      rw [Set.union_comm, ← hBdry_raw_eq]; exact fun z hz => ⟨e, he, hz⟩
    have he_sub_sn : segment ℝ e.1 e.2 ⊆ S_seam_neg :=
      hSegLeftOfDisjClosed hCl_sn hCl_sp hDisj_sn_sp he_seg_bdry
        (hSeg_sub (left_mem_segment ℝ e'.1 e'.2)) he'1_sn
    exact hAffSubseg (hAff_raw_neg e he (he_sub_sn (left_mem_segment ℝ e.1 e.2)))
      hα₁ hα₂ he'1 he'2 hSeg_sub

  let K₁_pos := barySubdivSurf S_col_pos
  obtain ⟨hSep_K1pos, hCar_K1pos, hBdry_K1pos, hChi_K1pos, hEdges_K1pos⟩ :=
    slit_bary_subdiv_bdry_sep_and_chi S_col_pos hNe_Spos hOri_Spos
  have hAff_K1pos : ∀ e' ∈ annBdryEdges K₁_pos, e'.1 ∈ S_seam_pos →
      HasSquareEdgeAffSide h_tilde_inv p R_top e' := by
    intro e' he' he'1_sp
    obtain ⟨e, he, α₁, hα₁, α₂, hα₂, he'1, he'2, hSeg_sub⟩ := hEdges_K1pos e' he'
    have he_seg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_pos ∪ C_end_pos := by
      rw [← hBdry_Spos_eq]; exact fun z hz => ⟨e, he, hz⟩
    have he_sub_sp : segment ℝ e.1 e.2 ⊆ S_seam_pos :=
      hSegLeftOfDisjClosed hCl_sp hCl_ep hDisj_sp_ep he_seg_bdry
        (hSeg_sub (left_mem_segment ℝ e'.1 e'.2)) he'1_sp
    exact hAffSubseg (hAff_Spos e he (he_sub_sp (left_mem_segment ℝ e.1 e.2)))
      hα₁ hα₂ he'1 he'2 hSeg_sub

  let K₁_neg := barySubdivSurf S_col_neg
  obtain ⟨hSep_K1neg, hCar_K1neg, hBdry_K1neg, hChi_K1neg, hEdges_K1neg⟩ :=
    slit_bary_subdiv_bdry_sep_and_chi S_col_neg hNe_Sneg hOri_Sneg
  have hAff_K1neg : ∀ e' ∈ annBdryEdges K₁_neg, e'.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p R_bot e' := by
    intro e' he' he'1_sn
    obtain ⟨e, he, α₁, hα₁, α₂, hα₂, he'1, he'2, hSeg_sub⟩ := hEdges_K1neg e' he'
    have he_seg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_neg ∪ C_end_neg := by
      rw [← hBdry_Sneg_eq]; exact fun z hz => ⟨e, he, hz⟩
    have he_sub_sn : segment ℝ e.1 e.2 ⊆ S_seam_neg :=
      hSegLeftOfDisjClosed hCl_sn hCl_en hDisj_sn_en he_seg_bdry
        (hSeg_sub (left_mem_segment ℝ e'.1 e'.2)) he'1_sn
    exact hAffSubseg (hAff_Sneg e he (he_sub_sn (left_mem_segment ℝ e.1 e.2)))
      hα₁ hα₂ he'1 he'2 hSeg_sub

  
  have hSub_S1_pos : annSurfCarrier S₁ ⊆ h_tilde '' {x : R3 | (1 : ℝ) * x 0 ≤ (1 : ℝ) * ℓ₂} := by
    rw [hCar_S1]; intro z hz
    obtain ⟨x, hx0, _, _, rfl⟩ := hRaw_inv_bounds z hz
    exact ⟨x, show (1 : ℝ) * x 0 ≤ (1 : ℝ) * ℓ₂ by linarith [(abs_le.mp hx0).2], rfl⟩
  have hSeam_S1_pos : ∀ z ∈ annSurfCarrier S₁, h_tilde_inv z 0 = ℓ₂ ↔ z ∈ S_seam_pos := by
    intro z hz; rw [hCar_S1] at hz; exact hSeam_raw_pos z hz
  have hSub_K1pos_lo : annSurfCarrier K₁_pos ⊆ h_tilde '' {x : R3 | (1 : ℝ) * ℓ₂ ≤ (1 : ℝ) * x 0} := by
    rw [hCar_K1pos, hCar_Spos]; rintro z ⟨x, hx, rfl⟩
    exact ⟨x, show (1 : ℝ) * ℓ₂ ≤ (1 : ℝ) * x 0 by linarith [(hTpos_bounds x hx).1], rfl⟩
  have hSeam_K1pos : ∀ z ∈ annSurfCarrier K₁_pos, h_tilde_inv z 0 = ℓ₂ ↔ z ∈ S_seam_pos := by
    intro z hz; rw [hCar_K1pos, hCar_Spos] at hz
    rcases hz with ⟨x, hx, rfl⟩
    constructor
    · intro hx0; rw [hLeft_ht] at hx0
      rw [hCar_Tpos] at hx
      rcases hx with ⟨_, _, hxm⟩ | ⟨hx_lo, _, _⟩
      · refine ⟨x, ⟨hx0, ?_⟩, rfl⟩
        rw [hxm, hx0, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
      · exfalso; linarith
    · rintro ⟨x', ⟨hx'0, _⟩, hEq⟩
      have hx_eq := hInj_ht hEq.symm; subst hx_eq; rw [hLeft_ht, hx'0]

  obtain ⟨V_top, K_ext_pos,
      _hVtop_in, hSep_S2, hCar_S2, hBdry_S2, hChi_S2, hEdges_S2_rem,
      hSep_Kep, hConn_Kep, hCar_Kep, hBdry_Kep, hChi_Kep,
      hSep_S2Kep, hConn_S2Kep, hCar_S2Kep, hBdry_S2Kep, hChi_S2Kep,
      hEdges_S2Kep, _⟩ :=
    slit_square_seam_pair_gluing h_tilde h_tilde_inv p 1 ℓ₂ R_top
      S_seam_neg C_end_pos S₁ K₁_pos
      hCont_ht hLeft_ht (Or.inl rfl) hRtop_pos
      hCl_sn hCl_ep hDisj_sp_sn hDisj_sp_ep
      hSep_S1 (by rwa [hCar_S1]) (by rw [hBdry_S1]; exact hBdry_raw_eq)
      hSep_K1pos (by rwa [hCar_K1pos]) (by rw [hBdry_K1pos]; exact hBdry_Spos_eq)
      hSub_S1_pos hSeam_S1_pos hSub_K1pos_lo hSeam_K1pos
      hAff_S1_pos hAff_K1pos
  let S₂ := slitFanSeamSurf S_seam_pos V_top S₁

  
  have hSub_S2Kep_neg : annSurfCarrier (S₂ ++ K_ext_pos) ⊆
      h_tilde '' {x : R3 | (-1 : ℝ) * x 0 ≤ (-1 : ℝ) * (-ℓ₂)} := by
    rw [hCar_S2Kep]
    rintro z (hzS1 | hzKp)
    · rw [hCar_S1] at hzS1
      obtain ⟨x, hx0, _, _, rfl⟩ := hRaw_inv_bounds z hzS1
      exact ⟨x, show (-1 : ℝ) * x 0 ≤ (-1 : ℝ) * (-ℓ₂) by linarith [(abs_le.mp hx0).1], rfl⟩
    · rw [hCar_K1pos, hCar_Spos] at hzKp
      rcases hzKp with ⟨x, hx, rfl⟩
      exact ⟨x, show (-1 : ℝ) * x 0 ≤ (-1 : ℝ) * (-ℓ₂) by linarith [(hTpos_bounds x hx).1], rfl⟩
  have hSeam_S2Kep_neg : ∀ z ∈ annSurfCarrier (S₂ ++ K_ext_pos),
      h_tilde_inv z 0 = -ℓ₂ ↔ z ∈ S_seam_neg := by
    intro z hz; rw [hCar_S2Kep] at hz
    constructor
    · intro hz0
      rcases hz with hzS1 | hzKp
      · rw [hCar_S1] at hzS1; exact (hSeam_raw_neg z hzS1).mp hz0
      · exfalso
        rw [hCar_K1pos, hCar_Spos] at hzKp
        rcases hzKp with ⟨x, hx, rfl⟩
        rw [hLeft_ht] at hz0
        linarith [(hTpos_bounds x hx).1]
    · rintro ⟨x, ⟨hx0, _⟩, rfl⟩; rw [hLeft_ht, hx0]
  have hSub_K1neg_hi : annSurfCarrier K₁_neg ⊆
      h_tilde '' {x : R3 | (-1 : ℝ) * (-ℓ₂) ≤ (-1 : ℝ) * x 0} := by
    rw [hCar_K1neg, hCar_Sneg]; rintro z ⟨x, hx, rfl⟩
    exact ⟨x, show (-1 : ℝ) * (-ℓ₂) ≤ (-1 : ℝ) * x 0 by linarith [(hTneg_bounds x hx).2.1], rfl⟩
  have hSeam_K1neg : ∀ z ∈ annSurfCarrier K₁_neg, h_tilde_inv z 0 = -ℓ₂ ↔ z ∈ S_seam_neg := by
    intro z hz; rw [hCar_K1neg, hCar_Sneg] at hz
    rcases hz with ⟨x, hx, rfl⟩
    constructor
    · intro hx0; rw [hLeft_ht] at hx0
      rw [hCar_Tneg] at hx
      rcases hx with ⟨_, hx_hi, _⟩ | ⟨_, _, hxm⟩
      · exfalso; linarith
      · refine ⟨x, ⟨hx0, ?_⟩, rfl⟩
        have hdiv1 : (-ℓ₂ - -ℓ₃) / (-ℓ₂ - -ℓ₃) = 1 := div_self (by linarith)
        rw [hxm, hx0, hdiv1]; ring
    · rintro ⟨x', ⟨hx'0, _⟩, hEq⟩
      have hx_eq := hInj_ht hEq.symm; subst hx_eq; rw [hLeft_ht, hx'0]
  have hAff_S2Kep_neg : ∀ e ∈ annBdryEdges (S₂ ++ K_ext_pos), e.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p R_bot e := by
    intro e he he1_sn
    rcases hEdges_S2Kep e he with ⟨heS1, _⟩ | ⟨_, he1_ep⟩
    · exact hAff_S1_neg e heS1 he1_sn
    · exfalso; exact Set.disjoint_left.mp hDisj_sn_ep he1_sn he1_ep

  obtain ⟨V_bot, K_ext_neg,
      _hVbot_in, _hSep_Lin2, _hCar_Lin2, _hBdry_Lin2, _hChi_Lin2, _hEdges_Lin2_rem,
      hSep_Ken, hConn_Ken, hCar_Ken, hBdry_Ken, hChi_Ken,
      hSep_All, hConn_All, hCar_All, hBdry_All, hChi_All,
      _hEdges_All, hSubSurf_bot⟩ :=
    slit_square_seam_pair_gluing h_tilde h_tilde_inv p (-1) (-ℓ₂) R_bot
      C_end_pos C_end_neg (S₂ ++ K_ext_pos) K₁_neg
      hCont_ht hLeft_ht (Or.inr rfl) hRbot_pos
      hCl_ep hCl_en hDisj_sn_ep hDisj_sn_en
      hSep_S2Kep hConn_S2Kep hBdry_S2Kep
      hSep_K1neg (by rwa [hCar_K1neg]) (by rw [hBdry_K1neg]; exact hBdry_Sneg_eq)
      hSub_S2Kep_neg hSeam_S2Kep_neg hSub_K1neg_hi hSeam_K1neg
      hAff_S2Kep_neg hAff_K1neg

  
  let S_fin : List AnnTri3 := slitFanSeamSurf S_seam_neg V_bot S₂
  let K_ext_fin : List AnnTri3 := K_ext_pos ++ K_ext_neg

  have hFanId_Kep : slitFanSeamSurf S_seam_neg V_bot K_ext_pos = K_ext_pos := by
    have hNoSeam : ∀ τ ∈ K_ext_pos, slitFanTri S_seam_neg V_bot τ = [τ] := by
      intro τ hτ
      have hτ21_mem : τ.2.1 ∈ annSurfCarrier K_ext_pos :=
        ⟨τ, hτ, subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp)⟩
      rw [hCar_Kep, hCar_K1pos, hCar_Spos] at hτ21_mem
      rcases hτ21_mem with ⟨x, hx, hEqx⟩
      have hNotIn : ¬ (τ.2.1 ∈ S_seam_neg ∧ τ.2.2 ∈ S_seam_neg) := by
        rintro ⟨⟨x', ⟨hx'0, _⟩, hEq'⟩, _⟩
        have hxx' : x = x' := hInj_ht (hEqx.trans hEq'.symm)
        subst hxx'
        linarith [(hTpos_bounds x hx).1]
      dsimp [slitFanTri]
      simp [hNotIn]
    dsimp [slitFanSeamSurf]
    have hIdFlat : ∀ L : List AnnTri3,
        (∀ τ ∈ L, slitFanTri S_seam_neg V_bot τ = [τ]) →
        L.flatMap (slitFanTri S_seam_neg V_bot) = L := by
      intro L hL; induction L with
      | nil => rfl
      | cons τ τs ih =>
        simp only [List.flatMap_cons]
        rw [hL τ (List.mem_cons.mpr (Or.inl rfl)), List.singleton_append,
            ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
    exact hIdFlat K_ext_pos hNoSeam

  have hList_eq : slitFanSeamSurf S_seam_neg V_bot (S₂ ++ K_ext_pos) ++ K_ext_neg =
      S_fin ++ K_ext_fin := by
    dsimp only [S_fin, K_ext_fin, slitFanSeamSurf]
    rw [List.flatMap_append]
    change slitFanSeamSurf S_seam_neg V_bot S₂ ++
        slitFanSeamSurf S_seam_neg V_bot K_ext_pos ++ K_ext_neg = _
    rw [hFanId_Kep, List.append_assoc]; rfl

  
  have hVerts_S2_sub : ∀ v ∈ annSurfVerts S₂, v ∈ S_seam_neg → v ∈ annSurfVerts (S₂ ++ K_ext_pos) := by
    letI : DecidableEq R3 := Classical.decEq R3
    intro v hv _
    dsimp only [annSurfVerts] at hv ⊢
    rw [List.mem_dedup] at hv ⊢
    rw [List.flatMap_append, List.mem_append]
    exact Or.inl hv
  have hAff_S2_neg : ∀ e ∈ annBdryEdges S₂, e.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p R_bot e := by
    intro e he he1_sn
    exact hAff_S1_neg e (hEdges_S2_rem e he he1_sn) he1_sn

  obtain ⟨hSep_Sfin, hCar_Sfin_S2, hBdry_Sfin_S2, _hChi_Sfin_S2⟩ :=
    hSubSurf_bot S₂ S_seam_pos hCl_sp hDisj_sn_sp hSep_S2
      (by rw [hBdry_S2, Set.union_comm]) hVerts_S2_sub hAff_S2_neg

  have hCar_Sfin_raw : annSurfCarrier S_fin = annSurfCarrier S_raw := by
    rw [hCar_Sfin_S2, hCar_S2, hCar_S1]
  have hBdry_Sfin_raw : annBdryCarrier S_fin = S_seam_pos ∪ S_seam_neg := by
    rw [hBdry_Sfin_S2, Set.union_comm]

  
  have hCar_append : ∀ L₁ L₂ : List AnnTri3,
      annSurfCarrier (L₁ ++ L₂) = annSurfCarrier L₁ ∪ annSurfCarrier L₂ := by
    intro L₁ L₂; ext z; simp [annSurfCarrier, List.mem_append, or_and_right, exists_or]
  have hBdry_sub_Car : ∀ L : List AnnTri3, annBdryCarrier L ⊆ annSurfCarrier L := by
    intro L z ⟨e, he, hz⟩
    have he_dir : e ∈ annDirEdges L := List.mem_of_mem_filter he
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he_dir
    rcases he_dir with ⟨t, ht, he_tri⟩
    have he1_in : e.1 ∈ annTriSet t := by
      apply subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      rcases he_tri with rfl | rfl | rfl <;> simp
    have he2_in : e.2 ∈ annTriSet t := by
      apply subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      rcases he_tri with rfl | rfl | rfl <;> simp
    exact ⟨t, ht, (convex_convexHull ℝ _).segment_subset he1_in he2_in hz⟩
  have hVert_in_Car : ∀ (L : List AnnTri3) (v : R3), v ∈ annSurfVerts L → v ∈ annSurfCarrier L := by
    letI : DecidableEq R3 := Classical.decEq R3
    intro L v hv
    dsimp only [annSurfVerts] at hv
    rw [List.mem_dedup, List.mem_flatMap] at hv
    rcases hv with ⟨t, ht, hv_t⟩
    refine ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t
    rcases hv_t with rfl | rfl | rfl <;> simp

  
  have hDisj_Kep_Ken : Disjoint (annSurfCarrier K_ext_pos) (annSurfCarrier K_ext_neg) := by
    rw [Set.disjoint_left]
    intro z hzP hzN
    rw [hCar_Kep, hCar_K1pos, hCar_Spos] at hzP
    rw [hCar_Ken, hCar_K1neg, hCar_Sneg] at hzN
    rcases hzP with ⟨x₁, hx₁, rfl⟩
    rcases hzN with ⟨x₂, hx₂, hEq⟩
    have hEqx := hInj_ht hEq.symm; subst hEqx
    linarith [(hTpos_bounds x₁ hx₁).1, (hTneg_bounds x₁ hx₂).2.1]

  have hLinkEmptyOfNotCar : ∀ (L : List AnnTri3) (v : R3),
      v ∉ annSurfCarrier L → annLinkArrows L v = [] := by
    intro L v hv; induction L with
    | nil => rfl
    | cons t ts ih =>
      have hv1 : v ≠ t.1 := fun h => hv ⟨t, List.mem_cons.mpr (Or.inl rfl),
        h ▸ subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)⟩
      have hv2 : v ≠ t.2.1 := fun h => hv ⟨t, List.mem_cons.mpr (Or.inl rfl),
        h ▸ subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)⟩
      have hv3 : v ≠ t.2.2 := fun h => hv ⟨t, List.mem_cons.mpr (Or.inl rfl),
        h ▸ subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)⟩
      have hv_ts : v ∉ annSurfCarrier ts := fun ⟨t', ht', hz⟩ =>
        hv ⟨t', List.mem_cons_of_mem _ ht', hz⟩
      have hStepNone : (if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
          else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
          else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
          else none) = none := by
        simp [hv1, hv2, hv3]
      dsimp only [annLinkArrows]
      rw [List.filterMap_cons, hStepNone]
      exact ih hv_ts

  have hOri_Kext : IsOrientedTriSurf2 K_ext_fin := by
    dsimp only [K_ext_fin]
    have hOriP := hSep_Kep.2.1
    have hOriN := hSep_Ken.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hOriP.1, hOriN.1, fun t₁ htP t₂ htN hEq => ?_⟩
      subst hEq
      have ht1_mem : t₁.1 ∈ annTriSet t₁ :=
        subset_convexHull ℝ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) (Set.mem_insert t₁.1 _)
      have ht1_P : t₁.1 ∈ annSurfCarrier K_ext_pos := ⟨t₁, htP, ht1_mem⟩
      have ht1_N : t₁.1 ∈ annSurfCarrier K_ext_neg := ⟨t₁, htN, ht1_mem⟩
      exact Set.disjoint_left.mp hDisj_Kep_Ken ht1_P ht1_N
    · dsimp only [annDirEdges]; rw [List.flatMap_append]
      refine List.nodup_append.mpr ⟨hOriP.2.1, hOriN.2.1, fun e₁ heP e₂ heN hEq => ?_⟩
      subst hEq
      have he1P : e₁.1 ∈ annSurfCarrier K_ext_pos := by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at heP
        rcases heP with ⟨t, ht, h⟩
        exact ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
          (by rcases h with rfl | rfl | rfl <;> simp)⟩
      have he1N : e₁.1 ∈ annSurfCarrier K_ext_neg := by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at heN
        rcases heN with ⟨t, ht, h⟩
        exact ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
          (by rcases h with rfl | rfl | rfl <;> simp)⟩
      exact Set.disjoint_left.mp hDisj_Kep_Ken he1P he1N
    · intro t ht
      rcases List.mem_append.mp ht with htP | htN
      · exact hOriP.2.2.1 t htP
      · exact hOriN.2.2.1 t htN
    · intro t₁ ht₁ t₂ ht₂
      rcases List.mem_append.mp ht₁ with ht₁P | ht₁N <;>
        rcases List.mem_append.mp ht₂ with ht₂P | ht₂N
      · exact hOriP.2.2.2.1 t₁ ht₁P t₂ ht₂P
      · have hEmp1 : annTriSet t₁ ∩ annTriSet t₂ = ∅ :=
          Set.eq_empty_of_subset_empty (fun z ⟨hz1, hz2⟩ =>
            Set.disjoint_left.mp hDisj_Kep_Ken ⟨t₁, ht₁P, hz1⟩ ⟨t₂, ht₂N, hz2⟩)
        have hEmp2 : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅ :=
          Set.eq_empty_of_subset_empty (fun z ⟨hz1, hz2⟩ => by
            have : z ∈ annTriSet t₁ ∩ annTriSet t₂ :=
              ⟨subset_convexHull ℝ _ hz1, subset_convexHull ℝ _ hz2⟩
            rwa [hEmp1] at this)
        rw [hEmp1, hEmp2, convexHull_empty]
      · have hEmp1 : annTriSet t₁ ∩ annTriSet t₂ = ∅ :=
          Set.eq_empty_of_subset_empty (fun z ⟨hz1, hz2⟩ =>
            Set.disjoint_left.mp hDisj_Kep_Ken ⟨t₂, ht₂P, hz2⟩ ⟨t₁, ht₁N, hz1⟩)
        have hEmp2 : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅ :=
          Set.eq_empty_of_subset_empty (fun z ⟨hz1, hz2⟩ => by
            have : z ∈ annTriSet t₁ ∩ annTriSet t₂ :=
              ⟨subset_convexHull ℝ _ hz1, subset_convexHull ℝ _ hz2⟩
            rwa [hEmp1] at this)
        rw [hEmp1, hEmp2, convexHull_empty]
      · exact hOriN.2.2.2.1 t₁ ht₁N t₂ ht₂N
    · intro v hv
      letI : DecidableEq R3 := Classical.decEq R3
      dsimp only [annLinkArrows]; rw [List.filterMap_append]
      change IsValidVertexFan (annLinkArrows K_ext_pos v ++ annLinkArrows K_ext_neg v) v
      dsimp only [annSurfVerts] at hv
      rw [List.mem_dedup, List.flatMap_append, List.mem_append] at hv
      rcases hv with hvP | hvN
      · have hvP' : v ∈ annSurfVerts K_ext_pos := List.mem_dedup.mpr hvP
        have hvNotN : v ∉ annSurfCarrier K_ext_neg :=
          Set.disjoint_left.mp hDisj_Kep_Ken (hVert_in_Car K_ext_pos v hvP')
        rw [hLinkEmptyOfNotCar K_ext_neg v hvNotN, List.append_nil]
        exact hOriP.2.2.2.2 v hvP'
      · have hvN' : v ∈ annSurfVerts K_ext_neg := List.mem_dedup.mpr hvN
        have hvNotP : v ∉ annSurfCarrier K_ext_pos :=
          Set.disjoint_left.mp hDisj_Kep_Ken.symm (hVert_in_Car K_ext_neg v hvN')
        rw [hLinkEmptyOfNotCar K_ext_pos v hvNotP, List.nil_append]
        exact hOriN.2.2.2.2 v hvN'

  
  have hKext_ge_ℓ2 : annSurfCarrier K_ext_fin ⊆ {z : R3 | ℓ₂ ≤ |Φ_step z 0|} := by
    dsimp only [K_ext_fin]; rw [hCar_append]
    rintro z (hzP | hzN)
    · rw [hCar_Kep, hCar_K1pos, hCar_Spos] at hzP
      rcases hzP with ⟨x, hx, rfl⟩
      obtain ⟨hx_lo, hx_hi, hxm_lo, hxm_hi⟩ := hTpos_bounds x hx
      have hΦx : Φ_step (h_tilde x) = x := by
        apply hΦ_col x
        · rw [abs_of_nonneg (by linarith)]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hx_lo ⊢; linarith
        · rw [abs_of_nonneg (by linarith)]; dsimp [c₁, δ_x] at hx_hi ⊢; linarith
        · linarith
        · linarith
      change ℓ₂ ≤ |Φ_step (h_tilde x) 0|
      rw [hΦx, abs_of_nonneg (by linarith)]; exact hx_lo
    · rw [hCar_Ken, hCar_K1neg, hCar_Sneg] at hzN
      rcases hzN with ⟨x, hx, rfl⟩
      obtain ⟨hx_lo, hx_hi, hxm_lo, hxm_hi⟩ := hTneg_bounds x hx
      have hΦx : Φ_step (h_tilde x) = x := by
        apply hΦ_col x
        · rw [abs_of_nonpos (by linarith)]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hx_hi ⊢; linarith
        · rw [abs_of_nonpos (by linarith)]; dsimp [c₁, δ_x] at hx_lo ⊢; linarith
        · linarith
        · linarith
      change ℓ₂ ≤ |Φ_step (h_tilde x) 0|
      rw [hΦx, abs_of_nonpos (by linarith)]; linarith

  
  have hCar_All_eq : annSurfCarrier (S_fin ++ K_ext_fin) =
      annSurfCarrier S_raw ∪ annSurfCarrier S_col_pos ∪ annSurfCarrier S_col_neg := by
    rw [← hList_eq, hCar_All, hCar_S2Kep, hCar_S1, hCar_K1pos, hCar_K1neg]
  have hBdry_All_eq : annBdryCarrier (S_fin ++ K_ext_fin) = C_end_pos ∪ C_end_neg := by
    rw [← hList_eq, hBdry_All]

  have hCollar_ℓ3 : {z : R3 | z ∈ annSurfCarrier (S_fin ++ K_ext_fin) ∧ ℓ₃ ≤ |h_tilde_inv z 0|} =
      h_tilde '' {x : R3 | ℓ₃ ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    ext z; constructor
    · rintro ⟨hz, hz_col⟩
      rw [hCar_All_eq] at hz
      rcases hz with (hzRaw | hzP) | hzN
      · exfalso
        obtain ⟨x, hx0, _, _, rfl⟩ := hRaw_inv_bounds z hzRaw
        rw [hLeft_ht] at hz_col; linarith
      · rw [hCar_Spos] at hzP
        rcases hzP with ⟨x, hx, rfl⟩
        rw [hLeft_ht] at hz_col
        obtain ⟨hx_lo, hx_hi, _, _⟩ := hTpos_bounds x hx
        have hx0_ge : ℓ₃ ≤ x 0 := by rwa [abs_of_nonneg (by linarith)] at hz_col
        refine ⟨x, ⟨hz_col, abs_le.mpr ⟨by linarith, hx_hi⟩, ?_⟩, rfl⟩
        rw [hCar_Tpos] at hx
        rcases hx with ⟨_, hx_b0_hi, hxm⟩ | ⟨_, _, hxm⟩
        · have hx_eq : x 0 = ℓ₃ := le_antisymm hx_b0_hi hx0_ge
          have hdiv1 : (ℓ₃ - ℓ₂) / (ℓ₃ - ℓ₂) = 1 := div_self (by linarith)
          rw [hxm, hx_eq, hdiv1]; ring
        · rw [hxm]; ring
      · rw [hCar_Sneg] at hzN
        rcases hzN with ⟨x, hx, rfl⟩
        rw [hLeft_ht] at hz_col
        obtain ⟨hx_lo, hx_hi, _, _⟩ := hTneg_bounds x hx
        have hx0_le : x 0 ≤ -ℓ₃ := by
          rw [abs_of_nonpos (by linarith)] at hz_col; linarith
        refine ⟨x, ⟨hz_col, abs_le.mpr ⟨hx_lo, by linarith⟩, ?_⟩, rfl⟩
        rw [hCar_Tneg] at hx
        rcases hx with ⟨_, _, hxm⟩ | ⟨hx_b1_lo, _, hxm⟩
        · rw [hxm]; ring
        · have hx_eq : x 0 = -ℓ₃ := le_antisymm hx0_le hx_b1_lo
          rw [hxm, hx_eq, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
    · rintro ⟨x, ⟨hx_col, hx_hi, hxm⟩, rfl⟩
      refine ⟨?_, by rwa [hLeft_ht]⟩
      rw [hCar_All_eq]
      rcases le_abs.mp hx_col with hx_pos | hx_neg
      · left; right; rw [hCar_Spos]
        refine ⟨x, ?_, rfl⟩
        rw [hCar_Tpos]; right
        refine ⟨hx_pos, (abs_le.mp hx_hi).2, ?_⟩
        rw [hxm]; ring
      · right; rw [hCar_Sneg]
        refine ⟨x, ?_, rfl⟩
        rw [hCar_Tneg]; left
        refine ⟨(abs_le.mp hx_hi).1, by linarith, ?_⟩
        rw [hxm]; ring

  
  refine ⟨S_fin, K_ext_fin,
    hSep_Sfin.2.1,
    hOri_Kext,
    by rw [hCar_Sfin_raw, hCar_raw],
    by rw [hCar_Sfin_raw]; exact hRaw_sub_bdry,
    hKext_ge_ℓ2,
    ?_, ?_, ?_, ?_,
    hCollar_ℓ3,
    ?_, ?_⟩
  · 
    apply Set.Subset.antisymm
    · rintro z ⟨hzS, hzK⟩
      rw [hCar_Sfin_raw] at hzS
      have hzW : z ∈ W_core := by rw [hCar_raw] at hzS; exact hzS.1
      have hle : |Φ_step z 0| ≤ ℓ₂ := hzW.2.1
      have hge : ℓ₂ ≤ |Φ_step z 0| := hKext_ge_ℓ2 hzK
      have heq_abs : |Φ_step z 0| = ℓ₂ := le_antisymm hle hge
      rcases hzS with ⟨t, ht, hzt⟩
      have hz_bdry := hTouch_raw t ht z hzt ((abs_eq (le_of_lt hℓ2_pos)).mp heq_abs)
      rwa [hBdry_Sfin_raw, ← hBdry_raw_eq]
    · intro z hz
      refine ⟨hBdry_sub_Car S_fin hz, ?_⟩
      dsimp only [K_ext_fin]; rw [hCar_append]
      rw [hBdry_Sfin_raw] at hz
      rcases hz with hzP | hzN
      · left; apply hBdry_sub_Car K_ext_pos; rw [hBdry_Kep]; exact Or.inl hzP
      · right; apply hBdry_sub_Car K_ext_neg; rw [hBdry_Ken]; exact Or.inl hzN
  · 
    intro y hy
    rw [hBdry_Sfin_raw] at hy
    rcases hy with ⟨x, ⟨hx0, hxm⟩, rfl⟩ | ⟨x, ⟨hx0, hxm⟩, rfl⟩
    · have hΦx : Φ_step (h_tilde x) = x := by
        apply hΦ_col x
        · rw [hx0, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · rw [hx0, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · rw [hxm]; linarith
        · rw [hxm]; linarith
      rw [hΦx, hx0, abs_of_pos hℓ2_pos]
    · have hΦx : Φ_step (h_tilde x) = x := by
        apply hΦ_col x
        · rw [hx0, abs_neg, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · rw [hx0, abs_neg, abs_of_pos hℓ2_pos]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le ⊢; linarith
        · rw [hxm]; linarith
        · rw [hxm]; linarith
      rw [hΦx, hx0, abs_neg, abs_of_pos hℓ2_pos]
  · 
    intro C hC_ne hC_sub hCl_C hCl_diff
    let D : Set R3 := annSurfCarrier K_ext_fin \ C
    have hUnion_CD : C ∪ D = annSurfCarrier K_ext_fin := Set.union_diff_cancel hC_sub
    have hDisj_CD : C ∩ D = ∅ :=
      Set.eq_empty_of_subset_empty (fun z ⟨hzC, _, hzNotC⟩ => hzNotC hzC)
    rcases hC_ne with ⟨z₀, hz₀_C⟩
    have hz₀_K : z₀ ∈ annSurfCarrier K_ext_pos ∪ annSurfCarrier K_ext_neg := by
      rw [← hCar_append]; exact hC_sub hz₀_C
    rcases hz₀_K with hz₀_P | hz₀_N
    · have hSub_P : annSurfCarrier K_ext_pos ⊆ C ∪ D := by
        rw [hUnion_CD]; dsimp only [K_ext_fin]; rw [hCar_append]; exact Set.subset_union_left
      have hInter_P : annSurfCarrier K_ext_pos ∩ (C ∩ D) = ∅ := by rw [hDisj_CD, Set.inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        hConn_Kep C D hCl_C hCl_diff hSub_P hInter_P with hP_in_C | hP_in_D
      · rcases hNe_ep with ⟨w, hw_ep⟩
        have hw_Kep : w ∈ annSurfCarrier K_ext_pos := by
          apply hBdry_sub_Car K_ext_pos; rw [hBdry_Kep]; exact Or.inr hw_ep
        exact ⟨w, hP_in_C hw_Kep, by rw [hBdry_All_eq]; exact Or.inl hw_ep⟩
      · exfalso; exact (hP_in_D hz₀_P).2 hz₀_C
    · have hSub_N : annSurfCarrier K_ext_neg ⊆ C ∪ D := by
        rw [hUnion_CD]; dsimp only [K_ext_fin]; rw [hCar_append]; exact Set.subset_union_right
      have hInter_N : annSurfCarrier K_ext_neg ∩ (C ∩ D) = ∅ := by rw [hDisj_CD, Set.inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        hConn_Ken C D hCl_C hCl_diff hSub_N hInter_N with hN_in_C | hN_in_D
      · rcases hNe_en with ⟨w, hw_en⟩
        have hw_Ken : w ∈ annSurfCarrier K_ext_neg := by
          apply hBdry_sub_Car K_ext_neg; rw [hBdry_Ken]; exact Or.inr hw_en
        exact ⟨w, hN_in_C hw_Ken, by rw [hBdry_All_eq]; exact Or.inr hw_en⟩
      · exfalso; exact (hN_in_D hz₀_N).2 hz₀_C
  · 
    have hSep_All' : IsBdrySeparatedSurf (S_fin ++ K_ext_fin) := hList_eq ▸ hSep_All
    have hConn_All' : IsPreconnected (annSurfCarrier (S_fin ++ K_ext_fin)) := hList_eq ▸ hConn_All
    refine ⟨hSep_All'.1, hSep_All'.2.1, hConn_All', ?_, ?_, δ_col', hδcol'_pos, hδcol'_le, ?_⟩
    · intro z hz
      rw [hCar_All_eq] at hz
      rcases hz with (hzRaw | hzP) | hzN
      · obtain ⟨x, hx0, hlo, hhi, rfl⟩ := hRaw_inv_bounds z hzRaw
        exact ⟨x, ⟨le_trans hx0 (by linarith), hlo, hhi⟩, rfl⟩
      · rw [hCar_Spos] at hzP; rcases hzP with ⟨x, hx, rfl⟩
        obtain ⟨hx_lo, hx_hi, hlo, hhi⟩ := hTpos_bounds x hx
        exact ⟨x, ⟨abs_le.mpr ⟨by linarith, hx_hi⟩, hlo, hhi⟩, rfl⟩
      · rw [hCar_Sneg] at hzN; rcases hzN with ⟨x, hx, rfl⟩
        obtain ⟨hx_lo, hx_hi, hlo, hhi⟩ := hTneg_bounds x hx
        exact ⟨x, ⟨abs_le.mpr ⟨hx_lo, by linarith⟩, hlo, hhi⟩, rfl⟩
    · rw [hBdry_All_eq]
      ext z; constructor
      · rintro (⟨x, ⟨hx0, hxm⟩, rfl⟩ | ⟨x, ⟨hx0, hxm⟩, rfl⟩)
        · exact ⟨x, ⟨by rw [hx0, abs_of_pos hc1_pos], hxm⟩, rfl⟩
        · exact ⟨x, ⟨by rw [hx0, abs_neg, abs_of_pos hc1_pos], hxm⟩, rfl⟩
      · rintro ⟨x, ⟨hx0, hxm⟩, rfl⟩
        rcases (abs_eq (le_of_lt hc1_pos)).mp hx0 with hp | hn
        · exact Or.inl ⟨x, ⟨hp, hxm⟩, rfl⟩
        · exact Or.inr ⟨x, ⟨hn, hxm⟩, rfl⟩
    · rw [hca_sub_δcol']; exact hCollar_ℓ3
  · 
    rw [← hList_eq, hChi_All, hChi_S2Kep, hChi_S1, hChi_K1pos, hChi_K1neg,
        hChi_Spos, hChi_Sneg, hChi_Tpos, hChi_Tneg, hChi_raw]
    ring
  · 
    intro α hCont_α hLoop_α hMaps_α hNull_α
    let X_S : Set R3 := annSurfCarrier S_fin
    have hXS_raw : X_S = annSurfCarrier S_raw := hCar_Sfin_raw
    have hOB_XS : O_B ∩ (M_K \ interior M_K) = {y : R3 | y ∈ X_S ∧ |Φ_step y 0| < ℓ₁'} := by
      rw [hOB_eq, hXS_raw, hCar_raw]
      ext y; constructor
      · rintro ⟨⟨hy_intY, hy_lt, hy_ρ⟩, hy_Ψ, hy_bic⟩
        refine ⟨⟨⟨interior_subset hy_intY, le_of_lt (lt_trans hy_lt hℓ1_lt_ℓ2), ?_⟩,
          hy_Ψ, hy_bic⟩, hy_lt⟩
        linarith [hc_shell.1]
      · rintro ⟨⟨hyW, hy_Ψ, hy_bic⟩, hy_lt⟩
        exact ⟨⟨hW_sub_intY hyW, hy_lt, hRad_on_34 y hyW hy_Ψ⟩, hy_Ψ, hy_bic⟩

    have hSurfComp : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
      intro L; induction L with
      | nil =>
        have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEq]; exact isCompact_empty
      | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
        exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih
    have hClosed_XS : IsClosed X_S := (hSurfComp S_fin).isClosed

    have hCont_Φ0 : Continuous (fun z => Φ_step z 0) := (hGPA_Φ 0).1
    have hCont_Φ1 : Continuous (fun z => Φ_step z 1) := (hGPA_Φ 1).1
    have hCont_Φ2 : Continuous (fun z => Φ_step z 2) := (hGPA_Φ 2).1

    rw [hOB_XS] at hMaps_α ⊢
    have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    have hCont_fα : ContinuousOn (fun t : ℝ => |Φ_step (α t) 0|) (Set.Icc (0 : ℝ) 1) :=
      (hCont_Φ0.comp_continuousOn hCont_α).abs
    obtain ⟨t_star, ht_star, hMax_t⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hCont_fα
    let m_α : ℝ := |Φ_step (α t_star) 0|
    have hmα_lt : m_α < ℓ₁' := (hMaps_α ht_star).2
    have hmα_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Φ_step (α t) 0| ≤ m_α := isMaxOn_iff.mp hMax_t

    let ℓ_α : ℝ := max ℓ_b ((m_α + ℓ₁') / 2)
    have hℓb_le_ℓα : ℓ_b ≤ ℓ_α := le_max_left _ _
    have hmα_lt_ℓα : m_α < ℓ_α := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hℓα_lt_ℓ1 : ℓ_α < ℓ₁' := max_lt hℓb_lt_ℓ1 (by linarith)
    have hℓα_pos : 0 < ℓ_α := lt_of_lt_of_le hℓb_pos hℓb_le_ℓα
    have hℓα_le_ℓ2 : ℓ_α ≤ ℓ₂ := le_of_lt (lt_trans hℓα_lt_ℓ1 hℓ1_lt_ℓ2)

    let clamp_α : ℝ → ℝ := fun s => max (-ℓ_α) (min ℓ_α s)
    let g_α : R3 → R3 := fun y =>
      h_tilde (BraidClosure.mkR3 (clamp_α (Φ_step y 0)) (Φ_step y 1) (Φ_step y 2))
    let ρ_α : R3 → R3 := fun y =>
      if |Φ_step y 0| ≤ ℓ_α then y else g_α y

    have hCont_gα : Continuous g_α := by
      refine hCont_ht.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i <;> dsimp [BraidClosure.mkR3, clamp_α]
      · exact continuous_const.max (continuous_const.min hCont_Φ0)
      · exact hCont_Φ1
      · exact hCont_Φ2

    let X_lo : Set R3 := {y : R3 | y ∈ X_S ∧ |Φ_step y 0| ≤ ℓ_α}
    let X_hi : Set R3 := {y : R3 | y ∈ X_S ∧ ℓ_α ≤ |Φ_step y 0|}
    have hClosed_lo : IsClosed X_lo := hClosed_XS.inter (isClosed_le hCont_Φ0.abs continuous_const)
    have hClosed_hi : IsClosed X_hi := hClosed_XS.inter (isClosed_le continuous_const hCont_Φ0.abs)
    have hXS_union : X_S = X_lo ∪ X_hi := by
      ext y; constructor
      · intro hy; rcases le_total (|Φ_step y 0|) ℓ_α with hle | hge
        · exact Or.inl ⟨hy, hle⟩
        · exact Or.inr ⟨hy, hge⟩
      · rintro (h | h) <;> exact h.1

    have hXhi_collar : ∀ y ∈ X_hi,
        ∃ x : R3,
          ((ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = R_top) ∨
           (-ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = R_bot)) ∧
          y = h_tilde x ∧ Φ_step y = x := by
      rintro y ⟨hyXS, hy_ge⟩
      have hy_col : y ∈ {z : R3 | z ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step z 0|} :=
        ⟨hXS_raw ▸ hyXS, le_trans hℓb_le_ℓα hy_ge⟩
      rw [hCol_raw] at hy_col
      rcases hy_col with ⟨x, hxm, rfl⟩
      have hΦx : Φ_step (h_tilde x) = x := by
        rcases hxm with ⟨hx0_lo, hx0_hi, hxm_eq⟩ | ⟨hx0_lo, hx0_hi, hxm_eq⟩
        · apply hΦ_col x
          · rw [abs_of_nonneg (by linarith)]; dsimp [ℓ_b, c_a, c₁, δ_x] at hδcol_le hx0_lo ⊢; linarith
          · rw [abs_of_nonneg (by linarith)]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hx0_hi ⊢; linarith
          · change r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|); rw [hxm_eq]; linarith
          · change max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r; rw [hxm_eq]; linarith
        · apply hΦ_col x
          · rw [abs_of_nonpos (by linarith)]; dsimp [ℓ_b, c_a, c₁, δ_x] at hδcol_le hx0_hi ⊢; linarith
          · rw [abs_of_nonpos (by linarith)]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hx0_lo ⊢; linarith
          · change r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|); rw [hxm_eq]; linarith
          · change max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r; rw [hxm_eq]; linarith
      exact ⟨x, hxm, rfl, hΦx⟩

    have hEqOn_lo : Set.EqOn ρ_α id X_lo := by
      rintro y ⟨_, hle⟩; dsimp only [ρ_α]; simp only [hle, ↓reduceIte, id_eq]
    have hEqOn_hi : Set.EqOn ρ_α g_α X_hi := by
      intro y hy
      by_cases hle : |Φ_step y 0| ≤ ℓ_α
      · dsimp only [ρ_α]; simp only [hle, ↓reduceIte]
        obtain ⟨x, _, rfl, hΦx⟩ := hXhi_collar y hy
        have hx_abs : |x 0| = ℓ_α := le_antisymm (hΦx ▸ hle) (hΦx ▸ hy.2)
        rcases abs_le.mp (le_of_eq hx_abs) with ⟨hx_lo, hx_hi⟩
        have hcl : clamp_α (x 0) = x 0 := by
          dsimp only [clamp_α]; rw [min_eq_right hx_hi, max_eq_right hx_lo]
        have hmk : BraidClosure.mkR3 (clamp_α (Φ_step (h_tilde x) 0))
            (Φ_step (h_tilde x) 1) (Φ_step (h_tilde x) 2) = x := by
          rw [hΦx, hcl]; ext i; fin_cases i <;> rfl
        dsimp only [g_α]; rw [hmk]
      · dsimp only [ρ_α]; simp only [hle, ↓reduceIte]

    have hCont_ρα : ContinuousOn ρ_α X_S := by
      rw [hXS_union]
      exact (continuousOn_id.congr hEqOn_lo).union_of_isClosed
        (hCont_gα.continuousOn.congr hEqOn_hi) hClosed_lo hClosed_hi

    have hMaps_ρα : Set.MapsTo ρ_α X_S {y : R3 | y ∈ X_S ∧ |Φ_step y 0| < ℓ₁'} := by
      intro y hy; rw [hXS_union] at hy
      rcases hy with hlo | hhi
      · rw [hEqOn_lo hlo]; exact ⟨hlo.1, lt_of_le_of_lt hlo.2 hℓα_lt_ℓ1⟩
      · rw [hEqOn_hi hhi]
        obtain ⟨x, hxm, rfl, hΦx⟩ := hXhi_collar y hhi
        have hx0_ge : ℓ_α ≤ |x 0| := hΦx ▸ hhi.2
        let x' : R3 := BraidClosure.mkR3 (clamp_α (x 0)) (x 1) (x 2)
        have hg_eq : g_α (h_tilde x) = h_tilde x' := by dsimp [g_α, x']; rw [hΦx]
        rw [hg_eq]
        rcases hxm with ⟨hx0_lo, _, hxm_top⟩ | ⟨_, hx0_hi, hxm_bot⟩
        · have hx0_pos : ℓ_α ≤ x 0 := by rwa [abs_of_nonneg (by linarith)] at hx0_ge
          have hcl_eq : clamp_α (x 0) = ℓ_α := by
            dsimp only [clamp_α]; rw [min_eq_left hx0_pos, max_eq_right (by linarith)]
          have hx'_col : h_tilde x' ∈
              h_tilde '' ({u : R3 | ℓ_b ≤ u 0 ∧ u 0 ≤ ℓ₂ ∧
                            max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ + ε_top' * r_slit} ∪
                          {u : R3 | -ℓ₂ ≤ u 0 ∧ u 0 ≤ -ℓ_b ∧
                            max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ + ε_bot' * r_slit}) := by
            refine ⟨x', Or.inl ⟨?_, ?_, ?_⟩, rfl⟩
            · change ℓ_b ≤ clamp_α (x 0); rw [hcl_eq]; exact hℓb_le_ℓα
            · change clamp_α (x 0) ≤ ℓ₂; rw [hcl_eq]; exact hℓα_le_ℓ2
            · exact hxm_top
          rw [← hCol_raw] at hx'_col
          have hΦx' : Φ_step (h_tilde x') = x' := by
            apply hΦ_col x'
            · change c₁ - 3 * δ_x ≤ |clamp_α (x 0)|
              rw [hcl_eq, abs_of_pos hℓα_pos]
              dsimp [ℓ_b, c_a, c₁, δ_x] at hδcol_le hℓb_le_ℓα ⊢; linarith
            · change |clamp_α (x 0)| ≤ c₁ + 2 * δ_x
              rw [hcl_eq, abs_of_pos hℓα_pos]
              dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hℓα_le_ℓ2 ⊢; linarith
            · change r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|); rw [hxm_top]; linarith
            · change max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r; rw [hxm_top]; linarith
          refine ⟨hXS_raw.symm ▸ hx'_col.1, ?_⟩
          rw [hΦx']; change |clamp_α (x 0)| < ℓ₁'
          rw [hcl_eq, abs_of_pos hℓα_pos]; exact hℓα_lt_ℓ1
        · have hx0_neg : x 0 ≤ -ℓ_α := by
            rw [abs_of_nonpos (by linarith)] at hx0_ge; linarith
          have hcl_eq : clamp_α (x 0) = -ℓ_α := by
            dsimp only [clamp_α]; rw [min_eq_right (by linarith), max_eq_left hx0_neg]
          have hx'_col : h_tilde x' ∈
              h_tilde '' ({u : R3 | ℓ_b ≤ u 0 ∧ u 0 ≤ ℓ₂ ∧
                            max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ + ε_top' * r_slit} ∪
                          {u : R3 | -ℓ₂ ≤ u 0 ∧ u 0 ≤ -ℓ_b ∧
                            max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ + ε_bot' * r_slit}) := by
            refine ⟨x', Or.inr ⟨?_, ?_, ?_⟩, rfl⟩
            · change -ℓ₂ ≤ clamp_α (x 0); rw [hcl_eq]; linarith
            · change clamp_α (x 0) ≤ -ℓ_b; rw [hcl_eq]; linarith
            · exact hxm_bot
          rw [← hCol_raw] at hx'_col
          have hΦx' : Φ_step (h_tilde x') = x' := by
            apply hΦ_col x'
            · change c₁ - 3 * δ_x ≤ |clamp_α (x 0)|
              rw [hcl_eq, abs_neg, abs_of_pos hℓα_pos]
              dsimp [ℓ_b, c_a, c₁, δ_x] at hδcol_le hℓb_le_ℓα ⊢; linarith
            · change |clamp_α (x 0)| ≤ c₁ + 2 * δ_x
              rw [hcl_eq, abs_neg, abs_of_pos hℓα_pos]
              dsimp [ℓ₂, c_a, c₁, δ_x] at hδcol_le hℓα_le_ℓ2 ⊢; linarith
            · change r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|); rw [hxm_bot]; linarith
            · change max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r; rw [hxm_bot]; linarith
          refine ⟨hXS_raw.symm ▸ hx'_col.1, ?_⟩
          rw [hΦx']; change |clamp_α (x 0)| < ℓ₁'
          rw [hcl_eq, abs_neg, abs_of_pos hℓα_pos]; exact hℓα_lt_ℓ1

    rcases hNull_α with ⟨H, hContH, hMapsH, hEndH, hPerH⟩
    refine ⟨ρ_α ∘ H, hCont_ρα.comp hContH (fun q hq => hMapsH q.1 hq.1 q.2 hq.2),
      fun s hs t ht => hMaps_ρα (hMapsH s hs t ht), ?_,
      fun s hs => by simp only [Function.comp_apply, hPerH s hs]⟩
    intro t ht
    have hαt_le : |Φ_step (α t) 0| ≤ ℓ_α := le_of_lt (lt_of_le_of_lt (hmα_ge t ht) hmα_lt_ℓα)
    have hα0_le : |Φ_step (α 0) 0| ≤ ℓ_α :=
      le_of_lt (lt_of_le_of_lt (hmα_ge 0 ⟨le_rfl, zero_le_one⟩) hmα_lt_ℓα)
    simp only [Function.comp_apply, (hEndH t ht).1, (hEndH t ht).2]
    dsimp only [ρ_α]
    simp only [hαt_le, hα0_le, ↓reduceIte, and_self]


theorem square_tube_core_unsigned_slit_manifold (_hTK : PAOrientedToolkitProp)
    (hArr : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid)
    (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_step : R3 → R3)
    (Y_m : Set R3) (cells_Ym : List PolyCell3)
    (p : ℝ × ℝ) (r₀ δ_r δ_col μ_r : ℝ)
    (K : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hComp_Y : IsCompact Y_m)
    (hPart_Y : IsPolyCellPartition Y_m cells_Ym)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hμ_pos : 0 < μ_r)
    (hμ_le : 2 * μ_r ≤ δ_r)
    (hRing_in_Y :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      h_tilde '' {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r} ⊆ interior Y_m)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i))
    (hΦ_col :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      ∀ x : R3, c₁ - 3 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
        Φ_step (h_tilde x) = x)
    (hΦ_err : ∀ z ∈ Y_m, ∀ i : Fin 3,
      |Φ_step z i - h_tilde_inv z i| < min (δ_col / 16) (μ_r / 8))
    (hK :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K ∧
      0 < δ_col ∧ δ_col ≤ (c₁ - c_a) / 7 ∧
      {z : R3 | z ∈ annSurfCarrier K ∧ c_a - δ_col ≤ |h_tilde_inv z 0|} =
        h_tilde '' {x : R3 | c_a - δ_col ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      (∀ z ∈ annSurfCarrier K,
        |max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) - r₀| ≤ δ_r - 2 * μ_r)) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
    let ℓ₁' : ℝ := c_a - (8 / 16 : ℝ) * δ_col
    let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
    let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    let U_win : Set R3 :=
      {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₁' ∧
        |ρ_step z - r₀| < δ_r - (11 / 8 : ℝ) * μ_r}
    ∃ (c_shell c_slit : ℝ) (Ψ_K Φ_bic : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3) (O_Bp O_Bm : Set R3)
      (S_pos K_ext_pos S_neg K_ext_neg : List AnnTri3),
      let W_core : Set R3 :=
        {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
      let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
      let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}
      c_shell ∈ Set.Ioo (δ_r - (11 / 8 : ℝ) * μ_r) (δ_r - (10 / 8 : ℝ) * μ_r) ∧
      c_slit ∈ Set.Ioo (15 / 32 : ℝ) (17 / 32) ∧
      IsCompact W_core ∧
      IsPolyCellPartition W_core cells_core ∧
      U_win ⊆ W_core ∧
      F_core ⊆ W_core ∧
      (∀ z ∈ W_core, z ∈ h_tilde '' {x : R3 | |x 0| ≤ ℓ₂ ∧
        r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r}) ∧
      ContinuousOn Ψ_K W_core ∧
      (∀ y ∈ W_core, 0 ≤ Ψ_K y) ∧
      (∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
      (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) ∧
      ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} ∧
      (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) ∧
      IsCompact M_K ∧
      IsPolyCellPartition M_K cells_MK ∧
      IsPLManifoldWithBdry3 M_K ∧
      (∀ z ∈ interior M_K, |Φ_step z 0| < ℓ₂) ∧
      IsOpen O_Bp ∧
      IsOpen O_Bm ∧
      O_Bp ∩ (M_K \ interior M_K) =
        {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = c_slit} ∧
      O_Bm ∩ (M_K \ interior M_K) =
        {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -c_slit} ∧
      ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} ∧
      Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} F_core ∧
      (∀ q ∈ F_core, π₀ q = q) ∧
      ContinuousOn ρ_out (W_core \ F_core) ∧
      Set.MapsTo ρ_out (W_core \ F_core) M_K ∧
      (∀ y ∈ M_K, ρ_out y = y) ∧
      (∀ y ∈ U_win, Ψ_K y ≤ c_slit → 0 < Φ_bic y →
        ρ_out y ∈ O_Bp ∩ (M_K \ interior M_K) ∧ π₀ (ρ_out y) = π₀ y) ∧
      (∀ y ∈ U_win, Ψ_K y ≤ c_slit → Φ_bic y < 0 →
        ρ_out y ∈ O_Bm ∩ (M_K \ interior M_K) ∧ π₀ (ρ_out y) = π₀ y) ∧
      IsOrientedTriSurf2 S_pos ∧
      IsOrientedTriSurf2 K_ext_pos ∧
      annSurfCarrier S_pos = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = c_slit} ∧
      annSurfCarrier S_pos ⊆ M_K \ interior M_K ∧
      annSurfCarrier K_ext_pos ⊆ {z : R3 | ℓ₂ ≤ |Φ_step z 0|} ∧
      annSurfCarrier S_pos ∩ annSurfCarrier K_ext_pos = annBdryCarrier S_pos ∧
      (∀ y ∈ annBdryCarrier S_pos, |Φ_step y 0| = ℓ₂) ∧
      (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext_pos →
        IsClosed C → IsClosed (annSurfCarrier K_ext_pos \ C) →
        (C ∩ annBdryCarrier (S_pos ++ K_ext_pos)).Nonempty) ∧
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r (S_pos ++ K_ext_pos) ∧
      {z : R3 | z ∈ annSurfCarrier (S_pos ++ K_ext_pos) ∧ ℓ₃ ≤ |h_tilde_inv z 0|} =
        h_tilde '' {x : R3 | ℓ₃ ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      annNegTwoChi (S_pos ++ K_ext_pos) = annNegTwoChi K ∧
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc (0 : ℝ) 1) (O_Bp ∩ (M_K \ interior M_K)) →
        (IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
          IsNullhomotopicLoopIn (O_Bp ∩ (M_K \ interior M_K)) α) ∧
        (IsNullhomotopicLoopIn (annSurfCarrier S_pos) α →
          IsNullhomotopicLoopIn (O_Bp ∩ (M_K \ interior M_K)) α)) ∧
      IsOrientedTriSurf2 S_neg ∧
      IsOrientedTriSurf2 K_ext_neg ∧
      annSurfCarrier S_neg = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -c_slit} ∧
      annSurfCarrier S_neg ⊆ M_K \ interior M_K ∧
      annSurfCarrier K_ext_neg ⊆ {z : R3 | ℓ₂ ≤ |Φ_step z 0|} ∧
      annSurfCarrier S_neg ∩ annSurfCarrier K_ext_neg = annBdryCarrier S_neg ∧
      (∀ y ∈ annBdryCarrier S_neg, |Φ_step y 0| = ℓ₂) ∧
      (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext_neg →
        IsClosed C → IsClosed (annSurfCarrier K_ext_neg \ C) →
        (C ∩ annBdryCarrier (S_neg ++ K_ext_neg)).Nonempty) ∧
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r (S_neg ++ K_ext_neg) ∧
      {z : R3 | z ∈ annSurfCarrier (S_neg ++ K_ext_neg) ∧ ℓ₃ ≤ |h_tilde_inv z 0|} =
        h_tilde '' {x : R3 | ℓ₃ ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      annNegTwoChi (S_neg ++ K_ext_neg) = annNegTwoChi K ∧
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc (0 : ℝ) 1) (O_Bm ∩ (M_K \ interior M_K)) →
        (IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
          IsNullhomotopicLoopIn (O_Bm ∩ (M_K \ interior M_K)) α) ∧
        (IsNullhomotopicLoopIn (annSurfCarrier S_neg) α →
          IsNullhomotopicLoopIn (O_Bm ∩ (M_K \ interior M_K)) α)) :=
by
  classical
  intro c₁ c_a ℓ₁' ℓ₂ ℓ₃ ρ_step U_win
  let δ_x : ℝ := η / 16
  let ℓ_a : ℝ := c_a - (12 / 16 : ℝ) * δ_col
  let ℓ_b : ℝ := c_a - (10 / 16 : ℝ) * δ_col

  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  obtain ⟨hK_surf, hδ_col_pos, hδ_col_le, hK_col, hK_rad_margin⟩ := hK
  have hK_conn : IsPreconnected (annSurfCarrier K) := hK_surf.2.2.1
  have hK_rad := hK_surf.2.2.2.1
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hℓa_pos : 0 < ℓ_a := by dsimp [ℓ_a, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
  have hℓa_lt_ℓb : ℓ_a < ℓ_b := by dsimp [ℓ_a, ℓ_b]; linarith
  have hℓb_lt_ℓ1 : ℓ_b < ℓ₁' := by dsimp [ℓ_b, ℓ₁']; linarith
  have hℓ1_lt_ℓ2 : ℓ₁' < ℓ₂ := by dsimp [ℓ₁', ℓ₂]; linarith
  have hℓ2_lt_ℓ3 : ℓ₂ < ℓ₃ := by dsimp [ℓ₂, ℓ₃]; linarith
  have hℓb_pos : 0 < ℓ_b := lt_trans hℓa_pos hℓa_lt_ℓb
  have hℓ2_pos : 0 < ℓ₂ := lt_trans hℓb_pos (lt_trans hℓb_lt_ℓ1 hℓ1_lt_ℓ2)

  obtain ⟨hRestrPA, _⟩ := poly_cell_partition_restriction_and_pullback

  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ z ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv z) = z := by
    rintro z ⟨x, _, rfl⟩
    rw [hLeft_ht]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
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

  have hCont_Φ0 : Continuous (fun z => Φ_step z 0) := (hGPA_Φ 0).1
  have hCont_Φ1 : Continuous (fun z => Φ_step z 1) := (hGPA_Φ 1).1
  have hCont_Φ2 : Continuous (fun z => Φ_step z 2) := (hGPA_Φ 2).1
  have hCont_ρs : Continuous ρ_step :=
    ((hCont_Φ1.sub continuous_const).abs).max ((hCont_Φ2.sub continuous_const).abs)
  have hOpen_Uwin : IsOpen U_win :=
    isOpen_interior.inter
      ((isOpen_lt hCont_Φ0.abs continuous_const).inter
        (isOpen_lt (hCont_ρs.sub continuous_const).abs continuous_const))

  have hRho_diff : ∀ z ∈ Y_m,
      |ρ_step z - max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)| < μ_r / 8 := by
    intro z hzY
    have hd1 : |Φ_step z 1 - h_tilde_inv z 1| < μ_r / 8 :=
      lt_of_lt_of_le (hΦ_err z hzY 1) (min_le_right _ _)
    have hd2 : |Φ_step z 2 - h_tilde_inv z 2| < μ_r / 8 :=
      lt_of_lt_of_le (hΦ_err z hzY 2) (min_le_right _ _)
    have ha1 : |(|Φ_step z 1 - p.1| - |h_tilde_inv z 1 - p.1|)| < μ_r / 8 := by
      refine lt_of_le_of_lt ?_ hd1
      calc |(|Φ_step z 1 - p.1| - |h_tilde_inv z 1 - p.1|)|
          ≤ |(Φ_step z 1 - p.1) - (h_tilde_inv z 1 - p.1)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |Φ_step z 1 - h_tilde_inv z 1| := by ring_nf
    have ha2 : |(|Φ_step z 2 - p.2| - |h_tilde_inv z 2 - p.2|)| < μ_r / 8 := by
      refine lt_of_le_of_lt ?_ hd2
      calc |(|Φ_step z 2 - p.2| - |h_tilde_inv z 2 - p.2|)|
          ≤ |(Φ_step z 2 - p.2) - (h_tilde_inv z 2 - p.2)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |Φ_step z 2 - h_tilde_inv z 2| := by ring_nf
    rcases abs_lt.mp ha1 with ⟨h1lo, h1hi⟩
    rcases abs_lt.mp ha2 with ⟨h2lo, h2hi⟩
    dsimp only [ρ_step]
    refine abs_lt.mpr ⟨?_, ?_⟩
    · rcases max_choice (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) with hm1 | hm2
      · rw [hm1]; linarith [le_max_left (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)]
      · rw [hm2]; linarith [le_max_right (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)]
    · rcases max_choice (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) with hm1 | hm2
      · rw [hm1]; linarith [le_max_left (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)]
      · rw [hm2]; linarith [le_max_right (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)]

  have hDeepCol : ∀ z ∈ Y_m,
      c_a - (15 / 16 : ℝ) * δ_col ≤ |Φ_step z 0| →
      |Φ_step z 0| ≤ c₁ + δ_x →
      |ρ_step z - r₀| ≤ δ_r →
      Φ_step z = h_tilde_inv z ∧ h_tilde (Φ_step z) = z := by
    intro z hzY h0_lo h0_hi hρ_le
    let x : R3 := h_tilde_inv z
    have hzx : h_tilde x = z := hRight_ht z (hSub_Y hzY)
    have hd0 : |Φ_step z 0 - x 0| < δ_col / 16 :=
      lt_of_lt_of_le (hΦ_err z hzY 0) (min_le_left _ _)
    have hdρ : |ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)| < μ_r / 8 :=
      hRho_diff z hzY
    have hx0_lo : c₁ - 3 * δ_x ≤ |x 0| := by
      have htri : |Φ_step z 0| ≤ |x 0| + |Φ_step z 0 - x 0| := by
        calc |Φ_step z 0| = |x 0 + (Φ_step z 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [c_a, c₁, δ_x] at hδ_col_le h0_lo ⊢; linarith
    have hx0_hi : |x 0| ≤ c₁ + 2 * δ_x := by
      have htri : |x 0| ≤ |Φ_step z 0| + |Φ_step z 0 - x 0| := by
        calc |x 0| = |Φ_step z 0 - (Φ_step z 0 - x 0)| := by ring_nf
          _ ≤ |Φ_step z 0| + |-(Φ_step z 0 - x 0)| := abs_add_le _ _
          _ = |Φ_step z 0| + |Φ_step z 0 - x 0| := by rw [abs_neg]
      dsimp [c_a, c₁, δ_x] at hδ_col_le h0_hi ⊢; linarith
    have hM_diff : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ 2 * δ_r := by
      have htri : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤
          |ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)| + |ρ_step z - r₀| := by
        calc |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀|
            = |-(ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)) + (ρ_step z - r₀)| := by ring_nf
          _ ≤ |-(ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|))| + |ρ_step z - r₀| := abs_add_le _ _
          _ = |ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)| + |ρ_step z - r₀| := by rw [abs_neg]
      linarith
    rcases abs_le.mp hM_diff with ⟨hM_lo, hM_hi⟩
    have hΦx : Φ_step z = x := by
      rw [← hzx]
      exact hΦ_col x hx0_lo hx0_hi (by linarith) (by linarith)
    exact ⟨hΦx, by rw [hΦx, hzx]⟩

  obtain ⟨c_shell, c_slit, η₀, R_box, ε_top, ε_bot,
      Ψ_K, Φ_bic, f₂_fn, π₀, ρ_out, cells_core, cells_MK,
      K₀, V_S₀, S₀, sideOfSimp, cellsOfTet₁, planes_1, planes_2, G₁, hBundle⟩ :=
    square_tube_sd2_unsigned_distance_and_retractions _hTK hArr hCutPlanes
      w_ray_engine_and_triangle punctured_cube_bdry_18tri_frustum_chart
      planar_square_frame_tri_surf_zero_chi
      η hη h_tilde h_tilde_inv Φ_step Y_m cells_Ym p r₀ δ_r δ_col μ_r K
      hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
      hComp_Y hPart_Y hSub_Y hδ_pos hr₀_ge hμ_pos hμ_le hRing_in_Y
      hGPA_Φ hΦ_col hΦ_err
      ⟨hK_surf, hδ_col_pos, hδ_col_le, hK_col, hK_rad_margin⟩

  let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
  let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
  let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}

  have hBundle_unpack := hBundle
  obtain ⟨hc_shell, hc_slit, hη₀_pos, hη₀_slit_lt, hRbox_pos, hY_in_box,
      hε_top, hε_bot,
      _hLoc_K0, _hInj_K0, _hImg_K0, _hBdry_K0, _hOldBdry_K0, _hBdryFull_K0,
      _hLoc_K1, _hInj_K1, _hImg_K1, _hBdry_K1,
      _hVS0_mem, _hVS0_bdry, _hVS0_full,
      _hOri_S0, _hCar_S0, _hChi_S0, _hSimp3_S0, _hCoOri_S0,
      _hSide_val, _hSide_mono, _hLkConn_S0, _hCollar_u,
      hCont_f2, _hf2_bary, _hΨ_eq_tilt, hCont_Ψ, hBounds_Ψ, hZero_Ψ, hGuard_Ψ,
      _hCol_inv_W, hSlit_bdry, hCol_Ψ,
      hCont_bic, hAbs_bic, _hBic_tet,
      _hCells_eq, hPart_W, _hTet1_props, hCell_props,
      hComp_MK, hPart_MK,
      hGPA_G1, hG1_eq, hGrid_p1, hCells_G1, hAvoid_p1,
      hGrid_p2, hCells_G2, hAvoid_p2,
      hCont_π, hMaps_π, hId_π, _hπ_bary,
      hCont_ρ, hMaps_ρ, hId_ρ, hPos_ρ, hNeg_ρ⟩ := hBundle_unpack

  have hComp_W : IsCompact W_core := by
    refine IsCompact.of_isClosed_subset hComp_Y ?_ (fun _ hz => hz.1)
    have hEq : W_core = Y_m ∩ ({z : R3 | |Φ_step z 0| ≤ ℓ₂} ∩ {z : R3 | |ρ_step z - r₀| ≤ c_shell}) := by
      ext z; rfl
    rw [hEq]
    exact hComp_Y.isClosed.inter
      ((isClosed_le hCont_Φ0.abs continuous_const).inter
        (isClosed_le (hCont_ρs.sub continuous_const).abs continuous_const))

  have hSub_UW : U_win ⊆ W_core := by
    rintro z ⟨hz_intY, hz0_lt, hzρ_lt⟩
    exact ⟨interior_subset hz_intY, le_of_lt (lt_trans hz0_lt hℓ1_lt_ℓ2),
      le_of_lt (lt_trans hzρ_lt hc_shell.1)⟩

  have hK_in_intY : annSurfCarrier K ⊆ interior Y_m := by
    intro z hz
    rcases hK_rad hz with ⟨x, ⟨hx0, hlo, hhi⟩, rfl⟩
    exact hRing_in_Y ⟨x, ⟨by dsimp [c₁, δ_x] at hx0 ⊢; linarith, by linarith, by linarith⟩, rfl⟩
  have hK_in_Y : annSurfCarrier K ⊆ Y_m := fun z hz => interior_subset (hK_in_intY hz)

  have hSub_FW : F_core ⊆ W_core := by
    rintro z ⟨hzK, hz0_le⟩
    have hzY : z ∈ Y_m := hK_in_Y hzK
    have hdρ := hRho_diff z hzY
    have hm := hK_rad_margin z hzK
    have hρ_lt : |ρ_step z - r₀| < δ_r - (15 / 8 : ℝ) * μ_r := by
      have htri : |ρ_step z - r₀| ≤
          |ρ_step z - max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)| +
          |max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) - r₀| := by
        calc |ρ_step z - r₀|
            = |(ρ_step z - max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)) +
               (max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) - r₀)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    exact ⟨hzY, hz0_le, le_of_lt (lt_trans hρ_lt (by linarith [hc_shell.1]))⟩

  have hW_in_tube : ∀ z ∈ W_core, z ∈ h_tilde '' {x : R3 | |x 0| ≤ ℓ₂ ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r} := by
    rintro z ⟨hzY, hz0_le, hzρ_le⟩
    let x : R3 := h_tilde_inv z
    have hzx : h_tilde x = z := hRight_ht z (hSub_Y hzY)
    have hdρ := hRho_diff z hzY
    have hM_lt : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| < δ_r := by
      have htri : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤
          |ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)| + |ρ_step z - r₀| := by
        calc |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀|
            = |-(ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)) + (ρ_step z - r₀)| := by ring_nf
          _ ≤ |-(ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|))| + |ρ_step z - r₀| := abs_add_le _ _
          _ = |ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)| + |ρ_step z - r₀| := by rw [abs_neg]
      linarith [hc_shell.2]
    rcases abs_lt.mp hM_lt with ⟨hM_lo, hM_hi⟩
    have hx0_le : |x 0| ≤ ℓ₂ := by
      by_cases hlow : |Φ_step z 0| ≤ ℓ₂ - δ_col / 16
      · have hd0 : |Φ_step z 0 - x 0| < δ_col / 16 :=
          lt_of_lt_of_le (hΦ_err z hzY 0) (min_le_left _ _)
        have htri : |x 0| ≤ |Φ_step z 0| + |Φ_step z 0 - x 0| := by
          calc |x 0| = |Φ_step z 0 - (Φ_step z 0 - x 0)| := by ring_nf
            _ ≤ |Φ_step z 0| + |-(Φ_step z 0 - x 0)| := abs_add_le _ _
            _ = |Φ_step z 0| + |Φ_step z 0 - x 0| := by rw [abs_neg]
        linarith
      · have hgt : ℓ₂ - δ_col / 16 < |Φ_step z 0| := not_le.mp hlow
        have hEq_Φ : Φ_step z = x := (hDeepCol z hzY
          (by dsimp [ℓ₂] at hgt; linarith)
          (by dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le hz0_le ⊢; linarith)
          (by linarith [hc_shell.2])).1
        rwa [← hEq_Φ]
    exact ⟨x, ⟨hx0_le, by linarith, by linarith⟩, hzx⟩

  have hW_sub_intY : W_core ⊆ interior Y_m := by
    intro z hzW
    rcases hW_in_tube z hzW with ⟨x, ⟨hx0_le, hM_lo, hM_hi⟩, rfl⟩
    apply hRing_in_Y
    refine ⟨x, ⟨?_, by linarith, by linarith⟩, rfl⟩
    dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le hx0_le ⊢; linarith

  have hComp_K : IsCompact (annSurfCarrier K) := by
    have hSurfComp : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
      intro L; induction L with
      | nil =>
        have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEmpty]; exact isCompact_empty
      | cons t ts ih =>
        have hUnion : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hUnion]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
        exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih
    exact hSurfComp K

  have hPre_Fcore : IsPreconnected F_core := by
    let clamp2 : ℝ → ℝ := fun s => max (-ℓ₂) (min ℓ₂ s)
    let g_hi : R3 → R3 := fun z =>
      h_tilde (BraidClosure.mkR3 (clamp2 (Φ_step z 0)) (Φ_step z 1) (Φ_step z 2))
    let ρ_KF : R3 → R3 := fun z =>
      if |Φ_step z 0| ≤ ℓ₂ then z else g_hi z
    have hCont_ghi : Continuous g_hi := by
      refine hCont_ht.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i <;> dsimp [BraidClosure.mkR3, clamp2]
      · exact continuous_const.max (continuous_const.min hCont_Φ0)
      · exact hCont_Φ1
      · exact hCont_Φ2
    have hClosed_K : IsClosed (annSurfCarrier K) := hComp_K.isClosed
    let K_lo : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
    let K_hi : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ ℓ₂ ≤ |Φ_step z 0|}
    have hClosed_Klo : IsClosed K_lo :=
      hClosed_K.inter (isClosed_le hCont_Φ0.abs continuous_const)
    have hClosed_Khi : IsClosed K_hi :=
      hClosed_K.inter (isClosed_le continuous_const hCont_Φ0.abs)
    have hK_union : annSurfCarrier K = K_lo ∪ K_hi := by
      ext z; constructor
      · intro hz; rcases le_total (|Φ_step z 0|) ℓ₂ with hle | hge
        · exact Or.inl ⟨hz, hle⟩
        · exact Or.inr ⟨hz, hge⟩
      · rintro (h | h) <;> exact h.1
    have hKhi_collar : ∀ z ∈ K_hi,
        ∃ x : R3, c_a - δ_col ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ ∧ z = h_tilde x ∧ Φ_step z = x := by
      rintro z ⟨hzK, hz_ge⟩
      have hzY : z ∈ Y_m := hK_in_Y hzK
      have hd0 : |Φ_step z 0 - h_tilde_inv z 0| < δ_col / 16 :=
        lt_of_lt_of_le (hΦ_err z hzY 0) (min_le_left _ _)
      have hinv0_ge : c_a - δ_col ≤ |h_tilde_inv z 0| := by
        have htri : |Φ_step z 0| ≤ |h_tilde_inv z 0| + |Φ_step z 0 - h_tilde_inv z 0| := by
          calc |Φ_step z 0| = |h_tilde_inv z 0 + (Φ_step z 0 - h_tilde_inv z 0)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        dsimp [ℓ₂] at hz_ge; linarith
      have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier K ∧ c_a - δ_col ≤ |h_tilde_inv w 0|} :=
        ⟨hzK, hinv0_ge⟩
      rw [hK_col] at hmem
      rcases hmem with ⟨x, ⟨hx0_lo, hx0_hi, hxm⟩, rfl⟩
      have hΦx : Φ_step (h_tilde x) = x := by
        apply hΦ_col x
        · dsimp [c_a, c₁, δ_x] at hδ_col_le hx0_lo ⊢; linarith
        · dsimp [c₁, δ_x] at hx0_hi ⊢; linarith
        · rw [hxm]; linarith
        · rw [hxm]; linarith
      exact ⟨x, hx0_lo, hx0_hi, hxm, rfl, hΦx⟩
    have hEqOn_Klo : Set.EqOn ρ_KF id K_lo := by
      rintro z ⟨_, hle⟩; dsimp only [ρ_KF]; simp only [hle, ↓reduceIte, id_eq]
    have hEqOn_Khi : Set.EqOn ρ_KF g_hi K_hi := by
      intro z hz
      by_cases hle : |Φ_step z 0| ≤ ℓ₂
      · dsimp only [ρ_KF]; simp only [hle, ↓reduceIte]
        obtain ⟨x, _, _, _, rfl, hΦx⟩ := hKhi_collar z hz
        have hx_abs : |x 0| = ℓ₂ := le_antisymm (hΦx ▸ hle) (hΦx ▸ hz.2)
        rcases abs_le.mp (le_of_eq hx_abs) with ⟨hx_lo, hx_hi⟩
        have hcl : clamp2 (x 0) = x 0 := by
          dsimp only [clamp2]; rw [min_eq_right hx_hi, max_eq_right hx_lo]
        have hmk : BraidClosure.mkR3 (clamp2 (Φ_step (h_tilde x) 0))
            (Φ_step (h_tilde x) 1) (Φ_step (h_tilde x) 2) = x := by
          rw [hΦx, hcl]; ext i; fin_cases i <;> rfl
        dsimp only [g_hi]; rw [hmk]
      · dsimp only [ρ_KF]; simp only [hle, ↓reduceIte]
    have hCont_ρKF : ContinuousOn ρ_KF (annSurfCarrier K) := by
      rw [hK_union]
      exact (continuousOn_id.congr hEqOn_Klo).union_of_isClosed
        (hCont_ghi.continuousOn.congr hEqOn_Khi) hClosed_Klo hClosed_Khi
    have hMaps_ρKF : Set.MapsTo ρ_KF (annSurfCarrier K) F_core := by
      intro z hz; rw [hK_union] at hz
      rcases hz with hlo | hhi
      · rw [hEqOn_Klo hlo]; exact hlo
      · rw [hEqOn_Khi hhi]
        obtain ⟨x, _, _, hxm, rfl, hΦx⟩ := hKhi_collar z hhi
        have hx0_ge : ℓ₂ ≤ |x 0| := hΦx ▸ hhi.2
        have hcl_abs : |clamp2 (x 0)| = ℓ₂ := by
          dsimp only [clamp2]
          rcases le_abs.mp hx0_ge with hpos | hneg
          · rw [min_eq_left hpos, max_eq_right (by linarith), abs_of_pos hℓ2_pos]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos hℓ2_pos]
        let x' : R3 := BraidClosure.mkR3 (clamp2 (x 0)) (x 1) (x 2)
        have hghi_eq : g_hi (h_tilde x) = h_tilde x' := by dsimp [g_hi, x']; rw [hΦx]
        rw [hghi_eq]
        have hx'0 : x' 0 = clamp2 (x 0) := rfl
        have hx'1 : x' 1 = x 1 := rfl
        have hx'2 : x' 2 = x 2 := rfl
        have hx'_col_mem : h_tilde x' ∈
            h_tilde '' {u : R3 | c_a - δ_col ≤ |u 0| ∧ |u 0| ≤ c₁ ∧
              max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
          refine ⟨x', ⟨?_, ?_, ?_⟩, rfl⟩
          · rw [hx'0, hcl_abs]; dsimp [ℓ₂]; linarith
          · rw [hx'0, hcl_abs]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
          · rw [hx'1, hx'2]; exact hxm
        rw [← hK_col] at hx'_col_mem
        have hΦx' : Φ_step (h_tilde x') = x' := by
          apply hΦ_col x'
          · rw [hx'0, hcl_abs]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
          · rw [hx'0, hcl_abs]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
          · rw [hx'1, hx'2, hxm]; linarith
          · rw [hx'1, hx'2, hxm]; linarith
        refine ⟨hx'_col_mem.1, ?_⟩
        rw [hΦx', hx'0, hcl_abs]
    have hImg_eq : ρ_KF '' (annSurfCarrier K) = F_core := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hMaps_ρKF hz
      · intro z hz
        exact ⟨z, hz.1, hEqOn_Klo hz⟩
    rw [← hImg_eq]
    exact hK_conn.image ρ_KF hCont_ρKF

  
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]; exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B; let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]; exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]; exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter (isOpen_lt (hCont_coord i) continuous_const)
  have hCompactBox : ∀ a b : R3, IsCompact (closedBox3 a b) := by
    intro a b
    let B : ℝ := max (max (|a 0|) (|b 0|)) (max (max (|a 1|) (|b 1|)) (max (|a 2|) (|b 2|)))
    refine IsCompact.of_isClosed_subset (hCompactCube B) (hClosedBox a b) ?_
    intro x hx i; have hxi := hx i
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
    intro a b; ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂; rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2; ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i; fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab; refine ⟨?_, ?_⟩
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
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2; exact ⟨by linarith, by linarith⟩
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
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by ext x; simp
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
      rw [hBoxCellSet]; obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha); rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1, (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      exact hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL)
        (fun hEq => hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq)))
    · ext x; simp only [List.mem_map]; constructor
      · rintro ⟨a, ha, hx⟩; exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ha, by rwa [← hBoxCellSet]⟩
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ → IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH; rcases List.mem_append.mp hH with h1 | h2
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
    · ext x; simp only [Set.mem_union, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩
  have hFrameSlab : ∀ (a₀ b₀ : ℝ) (r₁ r₂ : ℝ),
      a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
      let S := {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂}
      IsCompact S ∧ ∃ cells : List PolyCell3, IsPolyCellPartition S cells := by
    intro a₀ b₀ r₁ r₂ hab hr₁ hr₁₂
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
      ext x; simp only [List.mem_finRange, true_and]; constructor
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
    rw [hSetEq]; exact ⟨hCompF, _, hPartF⟩

  let X_end : Set R3 :=
    {x : R3 | ℓ_b ≤ |x 0| ∧ |x 0| ≤ ℓ₂ + (ℓ₂ - ℓ_b) / 2 ∧
      r₀ - δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + δ_r}
  have hℓ_end_eq : ℓ₂ + (ℓ₂ - ℓ_b) / 2 = ℓ₃ := by
    dsimp [ℓ_b, ℓ₂, ℓ₃]; ring
  have hCompPart_Xend : IsCompact X_end ∧ ∃ cells : List PolyCell3, IsPolyCellPartition X_end cells := by
    let S_neg := {x : R3 | -(ℓ₂ + (ℓ₂ - ℓ_b) / 2) ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
      r₀ - δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + δ_r}
    let S_pos := {x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ + (ℓ₂ - ℓ_b) / 2 ∧
      r₀ - δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + δ_r}
    obtain ⟨hComp_neg, cells_neg, hPart_neg⟩ :=
      hFrameSlab (-(ℓ₂ + (ℓ₂ - ℓ_b) / 2)) (-ℓ_b) (r₀ - δ_r) (r₀ + δ_r)
        (by linarith) (by linarith) (by linarith)
    obtain ⟨hComp_pos, cells_pos, hPart_pos⟩ :=
      hFrameSlab ℓ_b (ℓ₂ + (ℓ₂ - ℓ_b) / 2) (r₀ - δ_r) (r₀ + δ_r)
        (by linarith) (by linarith) (by linarith)
    have hDisj_np : Disjoint S_neg S_pos := by
      rw [Set.disjoint_left]; intro y hneg hpos; linarith [hneg.2.1, hpos.1]
    have hEq_Xend : X_end = S_neg ∪ S_pos := by
      ext y; simp only [X_end, S_neg, S_pos, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy0_lo, hy0_hi, hr_lo, hr_hi⟩
        rcases abs_le.mp hy0_hi with ⟨h0a, h0b⟩
        rcases le_abs.mp hy0_lo with hpos | hneg
        · exact Or.inr ⟨hpos, h0b, hr_lo, hr_hi⟩
        · exact Or.inl ⟨h0a, by linarith, hr_lo, hr_hi⟩
      · rintro (⟨h0a, h0b, hr_lo, hr_hi⟩ | ⟨h0a, h0b, hr_lo, hr_hi⟩)
        · exact ⟨le_trans (by linarith) (neg_le_abs (y 0)),
            abs_le.mpr ⟨h0a, by linarith⟩, hr_lo, hr_hi⟩
        · exact ⟨le_trans h0a (le_abs_self (y 0)),
            abs_le.mpr ⟨by linarith, h0b⟩, hr_lo, hr_hi⟩
    rw [hEq_Xend]
    exact ⟨hComp_neg.union hComp_pos, cells_neg ++ cells_pos,
      hAppendPart hPart_neg hPart_pos (hDisj_np.mono interior_subset interior_subset)⟩
  obtain ⟨hComp_Xend, cells_Xend, hPart_Xend⟩ := hCompPart_Xend

  let B_col : ℝ := |p.1| + |p.2| + r₀ + 2 * δ_r
  have hBcol_nonneg : 0 ≤ B_col := by
    dsimp [B_col]; linarith [abs_nonneg p.1, abs_nonneg p.2]
  let N_col : ℕ := (Int.ceil B_col).toNat + 1
  have hNcol_ge1 : 1 ≤ N_col := by omega
  have hBcol_le_Ncol : B_col ≤ (N_col : ℝ) := by
    have hceil_nn : 0 ≤ Int.ceil B_col := Int.ceil_nonneg hBcol_nonneg
    have h1 : B_col ≤ (Int.ceil B_col : ℝ) := Int.le_ceil B_col
    have h2 : ((Int.ceil B_col).toNat : ℤ) = Int.ceil B_col := Int.toNat_of_nonneg hceil_nn
    have h3 : (N_col : ℝ) = (Int.ceil B_col : ℝ) + 1 := by
      dsimp [N_col]; exact_mod_cast congrArg (· + 1) h2
    linarith

  have hPA_Xend : IsPiecewiseAffineMapOn X_end h_tilde := by
    refine hRestrPA X_end
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)}
      cells_Xend h_tilde hPart_Xend ?_ (hPA_ht N_col hNcol_ge1)
    rintro x ⟨h0lo, h0hi, _, hr_hi⟩
    rcases max_le_iff.mp hr_hi with ⟨h1, h2⟩
    have hx1 : |x 1| ≤ B_col := by
      have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.2]
    have hx2 : |x 2| ≤ B_col := by
      have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.1]
    exact ⟨by dsimp [ℓ_b, c_a, c₁, δ_x] at hδ_col_le h0lo ⊢; linarith,
      by rw [hℓ_end_eq] at h0hi; dsimp [ℓ₃, c_a, c₁, δ_x] at hδ_col_le h0hi ⊢; linarith,
      le_trans hx1 hBcol_le_Ncol, le_trans hx2 hBcol_le_Ncol⟩

  have hMan3_MK : IsPLManifoldWithBdry3 M_K :=
    slit_core_pl_manifold_with_bdry_charts _hTK hArr
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_b ℓ₂ c_shell c_slit η₀ R_box
      Ψ_K f₂_fn G₁ planes_1 planes_2
      hRbox_pos hY_in_box hW_sub_intY
      hδ_pos hr₀_ge hμ_pos hμ_le
      hℓb_pos (lt_trans hℓb_lt_ℓ1 hℓ1_lt_ℓ2)
      hc_shell hc_slit hη₀_pos hη₀_slit_lt
      hGPA_Φ hCont_Ψ hCont_f2 (fun y hy => (hBounds_Ψ y hy).1) hGuard_Ψ
      ⟨hComp_Xend, hPA_Xend, hInj_ht.injOn,
       fun x hx => hΦ_col x
         (by dsimp [ℓ_b, c_a, c₁, δ_x] at hδ_col_le hx ⊢; linarith [hx.1])
         (by have h0hi := hx.2.1; rw [hℓ_end_eq] at h0hi; dsimp [ℓ₃, c_a, c₁, δ_x] at hδ_col_le h0hi ⊢; linarith)
         (by linarith [hx.2.2.1])
         (by linarith [hx.2.2.2]),
       fun z hzY hlo hhi hρ => by
         obtain ⟨hΦz, hhtz⟩ := hDeepCol z hzY
           (by dsimp [ℓ_b] at hlo; linarith)
           (by rw [hℓ_end_eq] at hhi; dsimp [ℓ₃, c_a, c₁, δ_x] at hδ_col_le hhi ⊢; linarith)
           (le_of_lt hρ)
         have hM_lt : |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| < δ_r := hρ
         rcases abs_lt.mp hM_lt with ⟨hM1, hM2⟩
         exact ⟨⟨le_of_lt hlo, le_of_lt hhi, by linarith, by linarith⟩, hhtz⟩,
       fun x h0lo h0hi hMle => ⟨(hCol_Ψ x h0lo h0hi hMle).1, (hCol_Ψ x h0lo h0hi hMle).2.2⟩⟩
      hGPA_G1 hG1_eq hGrid_p1 hCells_G1 hAvoid_p1 hGrid_p2 hCells_G2 hAvoid_p2

  have hInt_MK_lt : ∀ z ∈ interior M_K, |Φ_step z 0| < ℓ₂ := by
    intro z hz_int
    have hzW : z ∈ W_core := (interior_subset hz_int).1
    rcases lt_or_eq_of_le hzW.2.1 with hlt | heq
    · exact hlt
    · exfalso
      rcases hW_in_tube z hzW with ⟨x, ⟨_, hM_lo, hM_hi⟩, rfl⟩
      have hΦx : Φ_step (h_tilde x) = x := by
        have hEq := (hDeepCol (h_tilde x) hzW.1
          (by rw [heq]; dsimp [ℓ₂]; linarith)
          (by rw [heq]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith)
          (by linarith [hzW.2.2, hc_shell.2])).1
        rwa [hLeft_ht] at hEq
      have hx0_abs : |x 0| = ℓ₂ := by rwa [← hΦx]
      obtain ⟨ε₀, hε₀_pos, hBall_MK⟩ := Metric.isOpen_iff.mp isOpen_interior (h_tilde x) hz_int
      obtain ⟨δ₀, hδ₀_pos, hBall_ht⟩ := Metric.continuousAt_iff.mp hCont_ht.continuousAt ε₀ hε₀_pos
      let δ_s : ℝ := min (δ₀ / 2) (δ_col / 16)
      have hδs_pos : 0 < δ_s := lt_min (by linarith) (by linarith)
      have hδs_lt : δ_s < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδs_le_col : δ_s ≤ δ_col / 16 := min_le_right _ _
      let sgn0 : ℝ := if 0 ≤ x 0 then 1 else -1
      let x' : R3 := BraidClosure.mkR3 (x 0 + sgn0 * δ_s) (x 1) (x 2)
      have hdiff_eq : x' - x = BraidClosure.mkR3 (sgn0 * δ_s) 0 0 := by
        ext i; fin_cases i <;> simp [x', BraidClosure.mkR3]
      have hnorm_diff : ‖x' - x‖ = δ_s := by
        rw [hdiff_eq]
        have hsq : ‖BraidClosure.mkR3 (sgn0 * δ_s) 0 0‖ ^ 2 = δ_s ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          dsimp [BraidClosure.mkR3, sgn0]
          split_ifs <;> simp
        have hnn1 : 0 ≤ ‖BraidClosure.mkR3 (sgn0 * δ_s) 0 0‖ := norm_nonneg _
        nlinarith
      have hdist_lt : dist x' x < δ₀ := by rw [dist_eq_norm, hnorm_diff]; exact hδs_lt
      have hx'_in_MK : h_tilde x' ∈ M_K :=
        interior_subset (hBall_MK (hBall_ht hdist_lt))
      have hx'0_abs : |x' 0| = ℓ₂ + δ_s := by
        change |x 0 + sgn0 * δ_s| = ℓ₂ + δ_s
        dsimp only [sgn0]
        by_cases hx_nn : 0 ≤ x 0
        · simp only [hx_nn, ↓reduceIte, one_mul]
          have hx0_eq : x 0 = ℓ₂ := by rwa [abs_of_nonneg hx_nn] at hx0_abs
          rw [hx0_eq, abs_of_pos (by linarith)]
        · simp only [hx_nn, ↓reduceIte, neg_one_mul]
          have hx0_neg : x 0 < 0 := not_le.mp hx_nn
          have hx0_eq : x 0 = -ℓ₂ := by
            have := abs_of_neg hx0_neg; linarith
          rw [hx0_eq, show -ℓ₂ + -δ_s = -(ℓ₂ + δ_s) by ring, abs_neg, abs_of_pos (by linarith)]
      have hΦx' : Φ_step (h_tilde x') = x' := by
        apply hΦ_col x'
        · rw [hx'0_abs]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
        · rw [hx'0_abs]; dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le hδs_le_col ⊢; linarith
        · change r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|); linarith
        · change max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r; linarith
      have hle_ℓ2 : |Φ_step (h_tilde x') 0| ≤ ℓ₂ := hx'_in_MK.1.2.1
      rw [hΦx', hx'0_abs] at hle_ℓ2
      linarith

  let U_34 : Set R3 := U_win ∩ Ψ_K ⁻¹' Set.Iio (3 / 4 : ℝ)
  have hOpen_U34 : IsOpen U_34 :=
    (hCont_Ψ.mono hSub_UW).isOpen_inter_preimage hOpen_Uwin isOpen_Iio
  have hSub_U34 : U_34 ⊆ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} :=
    fun _ hy => ⟨hSub_UW hy.1, le_of_lt hy.2⟩
  let O_Bp : Set R3 := U_34 ∩ Φ_bic ⁻¹' Set.Ioi (0 : ℝ)
  let O_Bm : Set R3 := U_34 ∩ Φ_bic ⁻¹' Set.Iio (0 : ℝ)
  have hOpen_OBp : IsOpen O_Bp :=
    (hCont_bic.mono hSub_U34).isOpen_inter_preimage hOpen_U34 isOpen_Ioi
  have hOpen_OBm : IsOpen O_Bm :=
    (hCont_bic.mono hSub_U34).isOpen_inter_preimage hOpen_U34 isOpen_Iio

  have hOBp_eq : O_Bp ∩ (M_K \ interior M_K) =
      {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = c_slit} := by
    ext y; constructor
    · rintro ⟨⟨⟨hy_U, hy_lt34⟩, hy_pos⟩, ⟨hy_W, hy_ge⟩, hy_nint⟩
      have hΨ_eq : Ψ_K y = c_slit := by
        rcases lt_or_eq_of_le hy_ge with hgt | heq
        · exfalso
          let V_gt : Set R3 := U_win ∩ Ψ_K ⁻¹' Set.Ioi c_slit
          have hOpen_Vgt : IsOpen V_gt :=
            (hCont_Ψ.mono hSub_UW).isOpen_inter_preimage hOpen_Uwin isOpen_Ioi
          have hSub_Vgt : V_gt ⊆ M_K :=
            fun z hz => ⟨hSub_UW hz.1, le_of_lt hz.2⟩
          exact hy_nint (interior_maximal hSub_Vgt hOpen_Vgt ⟨hy_U, hgt⟩)
        · exact heq.symm
      have hAbs : |Φ_bic y| = c_slit := by
        rw [hAbs_bic y hy_W (le_of_lt hy_lt34), hΨ_eq]
      rw [abs_of_pos hy_pos] at hAbs
      exact ⟨hy_U, le_of_lt hy_lt34, hAbs⟩
    · rintro ⟨hy_U, hy_le34, hy_bic⟩
      have hy_W : y ∈ W_core := hSub_UW hy_U
      have hc_pos : 0 < c_slit := by linarith [hc_slit.1]
      have hΨ_eq : Ψ_K y = c_slit := by
        have hAbs := hAbs_bic y hy_W hy_le34
        rw [hy_bic, abs_of_pos hc_pos] at hAbs
        exact hAbs.symm
      have hy_lt34 : Ψ_K y < 3 / 4 := by rw [hΨ_eq]; linarith [hc_slit.2]
      have hy_pos : 0 < Φ_bic y := by rw [hy_bic]; exact hc_pos
      exact ⟨⟨⟨hy_U, hy_lt34⟩, hy_pos⟩, ⟨hy_W, le_of_eq hΨ_eq.symm⟩, (hSlit_bdry y hy_W hΨ_eq).1⟩

  have hOBm_eq : O_Bm ∩ (M_K \ interior M_K) =
      {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -c_slit} := by
    ext y; constructor
    · rintro ⟨⟨⟨hy_U, hy_lt34⟩, hy_neg⟩, ⟨hy_W, hy_ge⟩, hy_nint⟩
      have hΨ_eq : Ψ_K y = c_slit := by
        rcases lt_or_eq_of_le hy_ge with hgt | heq
        · exfalso
          let V_gt : Set R3 := U_win ∩ Ψ_K ⁻¹' Set.Ioi c_slit
          have hOpen_Vgt : IsOpen V_gt :=
            (hCont_Ψ.mono hSub_UW).isOpen_inter_preimage hOpen_Uwin isOpen_Ioi
          have hSub_Vgt : V_gt ⊆ M_K :=
            fun z hz => ⟨hSub_UW hz.1, le_of_lt hz.2⟩
          exact hy_nint (interior_maximal hSub_Vgt hOpen_Vgt ⟨hy_U, hgt⟩)
        · exact heq.symm
      have hAbs : |Φ_bic y| = c_slit := by
        rw [hAbs_bic y hy_W (le_of_lt hy_lt34), hΨ_eq]
      rw [abs_of_neg hy_neg] at hAbs
      exact ⟨hy_U, le_of_lt hy_lt34, by linarith⟩
    · rintro ⟨hy_U, hy_le34, hy_bic⟩
      have hy_W : y ∈ W_core := hSub_UW hy_U
      have hc_pos : 0 < c_slit := by linarith [hc_slit.1]
      have hΨ_eq : Ψ_K y = c_slit := by
        have hAbs := hAbs_bic y hy_W hy_le34
        rw [hy_bic, abs_neg, abs_of_pos hc_pos] at hAbs
        exact hAbs.symm
      have hy_lt34 : Ψ_K y < 3 / 4 := by rw [hΨ_eq]; linarith [hc_slit.2]
      have hy_neg : Φ_bic y < 0 := by rw [hy_bic]; linarith
      exact ⟨⟨⟨hy_U, hy_lt34⟩, hy_neg⟩, ⟨hy_W, le_of_eq hΨ_eq.symm⟩, (hSlit_bdry y hy_W hΨ_eq).1⟩

  obtain ⟨S_pos_raw, S_neg_raw,
      hOri_Spr, hPre_Spr, hCar_Spr, hBdry_Spr, hCol_Spr, hTriAff_Spr, hTouch_Spr, hEdges_Spr,
      hChi_Spr, hLift_Spr,
      hOri_Smr, hPre_Smr, hCar_Smr, hBdry_Smr, hCol_Smr, hTriAff_Smr, hTouch_Smr, hEdges_Smr,
      hChi_Smr, hLift_Smr⟩ :=
    sd2_level_sheets_homotopy_and_euler_chi
      convex_slice_polygon_centroid_triangulation
      w_ray_engine_and_triangle
      punctured_cube_bdry_18tri_frustum_chart
      hCutPlanes
      (meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle)
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
      hCont_ht hInj_ht hGPA_Φ
      hδ_pos hr₀_ge hμ_pos hμ_le
      hℓa_pos hℓa_lt_ℓb hℓb_lt_ℓ1 hℓ1_lt_ℓ2
      hPre_Fcore hBundle

  let r_slit : ℝ := 2 * c_slit * η₀
  have hc_slit_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hr_slit_pos : 0 < r_slit := mul_pos (mul_pos zero_lt_two hc_slit_pos) hη₀_pos

  have hRad_on_34 : ∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |ρ_step y - r₀| < δ_r - (11 / 8 : ℝ) * μ_r := by
    intro y hyW hy_le
    by_contra hge
    have hge' : δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀| := by
      linarith [not_lt.mp hge]
    have h1 : Ψ_K y = 1 := hGuard_Ψ y hyW hge'
    linarith

  have hSpr_sub_bdry : annSurfCarrier S_pos_raw ⊆ M_K \ interior M_K := by
    intro y hy
    rw [hCar_Spr] at hy
    rcases hy with ⟨hyW, hy_le34, hy_bic⟩
    have hΨ_eq : Ψ_K y = c_slit := by
      have hAbs := hAbs_bic y hyW hy_le34
      rw [hy_bic, abs_of_pos hc_slit_pos] at hAbs
      exact hAbs.symm
    exact ⟨⟨hyW, le_of_eq hΨ_eq.symm⟩, (hSlit_bdry y hyW hΨ_eq).1⟩

  have hSmr_sub_bdry : annSurfCarrier S_neg_raw ⊆ M_K \ interior M_K := by
    intro y hy
    rw [hCar_Smr] at hy
    rcases hy with ⟨hyW, hy_le34, hy_bic⟩
    have hΨ_eq : Ψ_K y = c_slit := by
      have hAbs := hAbs_bic y hyW hy_le34
      rw [hy_bic, abs_neg, abs_of_pos hc_slit_pos] at hAbs
      exact hAbs.symm
    exact ⟨⟨hyW, le_of_eq hΨ_eq.symm⟩, (hSlit_bdry y hyW hΨ_eq).1⟩

  obtain ⟨S_pos, K_ext_pos,
      hOri_Sp, hOri_Kep, hCar_Sp_raw, hSp_in_bdry, hKep_ge, hInter_Sp, hBdry_Sp_eq,
      hClopen_Kep, hCol_Sp, hCol_ℓ3_Sp, hChi_Sp, hRet_Bp⟩ :=
    square_tube_slanted_sleeve_gluing_and_retract
      hCutPlanes η hη h_tilde h_tilde_inv Φ_step Y_m
      p r₀ δ_r δ_col μ_r c_shell c_slit r_slit ε_top ε_bot 1
      Ψ_K Φ_bic S_pos_raw K O_Bp M_K
      hCont_ht hCont_inv hLeft_ht hPA_ht
      hδ_pos hr₀_ge hμ_pos hμ_le
      hδ_col_pos hδ_col_le
      hr_slit_pos hη₀_slit_lt hc_shell
      hε_top hε_bot (Or.inl rfl)
      hGPA_Φ hΦ_col
      ⟨hW_in_tube, hRad_on_34, hW_sub_intY,
       hOri_Spr, hPre_Spr, by simpa only [one_mul] using hCar_Spr, hSpr_sub_bdry,
       hBdry_Spr, hCol_Spr, hTriAff_Spr, hTouch_Spr, hEdges_Spr, hChi_Spr,
       by simpa only [one_mul] using hOBp_eq⟩

  have hNeg_εtop : -ε_top = 1 ∨ -ε_top = -1 := by
    rcases hε_top with h | h <;> [right; left] <;> linarith
  have hNeg_εbot : -ε_bot = 1 ∨ -ε_bot = -1 := by
    rcases hε_bot with h | h <;> [right; left] <;> linarith

  obtain ⟨S_neg, K_ext_neg,
      hOri_Sm, hOri_Kem, hCar_Sm_raw, hSm_in_bdry, hKem_ge, hInter_Sm, hBdry_Sm_eq,
      hClopen_Kem, hCol_Sm, hCol_ℓ3_Sm, hChi_Sm, hRet_Bm⟩ :=
    square_tube_slanted_sleeve_gluing_and_retract
      hCutPlanes η hη h_tilde h_tilde_inv Φ_step Y_m
      p r₀ δ_r δ_col μ_r c_shell c_slit r_slit (-ε_top) (-ε_bot) (-1)
      Ψ_K Φ_bic S_neg_raw K O_Bm M_K
      hCont_ht hCont_inv hLeft_ht hPA_ht
      hδ_pos hr₀_ge hμ_pos hμ_le
      hδ_col_pos hδ_col_le
      hr_slit_pos hη₀_slit_lt hc_shell
      hNeg_εtop hNeg_εbot (Or.inr rfl)
      hGPA_Φ hΦ_col
      ⟨hW_in_tube, hRad_on_34, hW_sub_intY,
       hOri_Smr, hPre_Smr, by simpa only [neg_one_mul] using hCar_Smr, hSmr_sub_bdry,
       by simpa only [neg_mul, ← sub_eq_add_neg] using hBdry_Smr,
       by simpa only [neg_mul, ← sub_eq_add_neg] using hCol_Smr,
       hTriAff_Smr, hTouch_Smr, hEdges_Smr, hChi_Smr,
       by simpa only [neg_one_mul] using hOBm_eq⟩

  have hCar_Sp : annSurfCarrier S_pos = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = c_slit} := by
    simpa only [one_mul] using hCar_Sp_raw
  have hCar_Sm : annSurfCarrier S_neg = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -c_slit} := by
    simpa only [neg_one_mul] using hCar_Sm_raw

  refine ⟨c_shell, c_slit, Ψ_K, Φ_bic, π₀, ρ_out, cells_core, cells_MK,
    O_Bp, O_Bm, S_pos, K_ext_pos, S_neg, K_ext_neg,
    hc_shell, hc_slit, hComp_W, hPart_W, hSub_UW, hSub_FW, hW_in_tube,
    hCont_Ψ,
    fun y hy => le_trans (hBounds_Ψ y hy).1 (hBounds_Ψ y hy).2.1,
    fun H hH => (hCell_props H hH).2.2.2.2.1,
    hZero_Ψ, hCont_bic, hAbs_bic,
    hComp_MK, hPart_MK, hMan3_MK, hInt_MK_lt,
    hOpen_OBp, hOpen_OBm, hOBp_eq, hOBm_eq,
    hCont_π, hMaps_π, hId_π, hCont_ρ, hMaps_ρ, hId_ρ,
    fun y hyU hy_le hy_pos => by
      obtain ⟨h1, h2, h3, h4⟩ := hPos_ρ y hyU hy_le hy_pos
      rw [hOBp_eq]
      exact ⟨⟨h1, by linarith [hc_slit.2], h3⟩, h4⟩,
    fun y hyU hy_le hy_neg => by
      obtain ⟨h1, h2, h3, h4⟩ := hNeg_ρ y hyU hy_le hy_neg
      rw [hOBm_eq]
      exact ⟨⟨h1, by linarith [hc_slit.2], h3⟩, h4⟩,
    hOri_Sp, hOri_Kep, hCar_Sp, hSp_in_bdry, hKep_ge, hInter_Sp, hBdry_Sp_eq,
    hClopen_Kep, hCol_Sp, hCol_ℓ3_Sp, hChi_Sp,
    fun α hCont_α hLoop_α hMaps_α => ⟨
      fun hNull_F => by
        have hMaps_Spr : Set.MapsTo α (Set.Icc (0 : ℝ) 1) (annSurfCarrier S_pos_raw) := by
          intro t ht
          have hm := hMaps_α ht
          rw [hOBp_eq] at hm
          rw [hCar_Spr]
          exact ⟨hSub_UW hm.1, hm.2.1, hm.2.2⟩
        have hNull_Sp : IsNullhomotopicLoopIn (annSurfCarrier S_pos) α := by
          rw [hCar_Sp, ← hCar_Spr]
          exact hLift_Spr α hCont_α hLoop_α hMaps_Spr hNull_F
        exact hRet_Bp α hCont_α hLoop_α hMaps_α hNull_Sp,
      hRet_Bp α hCont_α hLoop_α hMaps_α⟩,
    hOri_Sm, hOri_Kem, hCar_Sm, hSm_in_bdry, hKem_ge, hInter_Sm, hBdry_Sm_eq,
    hClopen_Kem, hCol_Sm, hCol_ℓ3_Sm, hChi_Sm,
    fun α hCont_α hLoop_α hMaps_α => ⟨
      fun hNull_F => by
        have hMaps_Smr : Set.MapsTo α (Set.Icc (0 : ℝ) 1) (annSurfCarrier S_neg_raw) := by
          intro t ht
          have hm := hMaps_α ht
          rw [hOBm_eq] at hm
          rw [hCar_Smr]
          exact ⟨hSub_UW hm.1, hm.2.1, hm.2.2⟩
        have hNull_Sm : IsNullhomotopicLoopIn (annSurfCarrier S_neg) α := by
          rw [hCar_Sm, ← hCar_Smr]
          exact hLift_Smr α hCont_α hLoop_α hMaps_Smr hNull_F
        exact hRet_Bm α hCont_α hLoop_α hMaps_α hNull_Sm,
      hRet_Bm α hCont_α hLoop_α hMaps_α⟩⟩


theorem rim_band_plane_cut_and_centroid_partition (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (E_Δ : R3 → R3)
    (S K_ext T_rim : List AnnTri3)
    (V_pin : List R3)
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hOri_S : IsOrientedTriSurf2 S)
    (hOri_Kext : IsOrientedTriSurf2 K_ext)
    (hOri_pre : IsOrientedTriSurf2 (S ++ K_ext))
    (hOri_rim : IsOrientedTriSurf2 T_rim)
    (hCar_rim : annSurfCarrier T_rim = sreCubeRimSet)
    (hAff_E_rim : ∀ τ ∈ T_rim, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ))
    (hRim_tri_S : ∀ τ ∈ T_rim, ∃ t ∈ S, E_Δ '' annTriSet τ ⊆ annTriSet t) :
    ∃ (S_band S_rem K_ext₁ K₁ : List AnnTri3),
      IsOrientedTriSurf2 K₁ ∧
      annSurfCarrier K₁ = annSurfCarrier (S ++ K_ext) ∧
      annBdryCarrier K₁ = annBdryCarrier (S ++ K_ext) ∧
      annNegTwoChi K₁ = annNegTwoChi (S ++ K_ext) ∧
      K₁.Perm (S_band ++ (S_rem ++ K_ext₁)) ∧
      annSurfCarrier K_ext₁ = annSurfCarrier K_ext ∧
      annSurfCarrier S_rem ⊆ annSurfCarrier S ∧
      annSurfCarrier (S ++ K_ext) = annSurfCarrier (S_rem ++ K_ext₁) ∪ E_Δ '' sreCubeRimSet ∧
      S_band.Nodup ∧
      (annDirEdges S_band).Nodup ∧
      (∀ σ ∈ S_band, ¬ Collinear ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3)) ∧
      (∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band, σ₁ ≠ σ₂ →
        ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ≠ {σ₂.1, σ₂.2.1, σ₂.2.2}) ∧
      (∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band,
        annTriSet σ₁ ∩ annTriSet σ₂ =
          convexHull ℝ (({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3))) ∧
      annSurfCarrier S_band = E_Δ '' sreCubeRimSet ∧
      (∀ σ ∈ S_band, ∃ τ ∈ T_rim, annTriSet σ ⊆ E_Δ '' annTriSet τ) ∧
      (∀ u ∈ V_pin, u ∈ sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) → E_Δ u ∈ annSurfVerts S_band) :=
by
  classical
  let triHalfspaces : AnnTri3 → List (R3 × ℝ) := fun t =>
    let q₀ := t.1
    let u := t.2.1 - q₀
    let v := t.2.2 - q₀
    let n := crossR3 u v
    let D := inner ℝ n n
    let w₁ := crossR3 v n
    let w₂ := crossR3 n u
    [(n, inner ℝ n q₀),
     (-n, inner ℝ (-n) q₀),
     (-w₁, inner ℝ (-w₁) q₀),
     (-w₂, inner ℝ (-w₂) q₀),
     (w₁ + w₂, inner ℝ (w₁ + w₂) q₀ + D)]
  let coordPlanes : R3 → List (R3 × ℝ) := fun z =>
    [(BraidClosure.mkR3 1 0 0, z 0),
     (BraidClosure.mkR3 0 1 0, z 1),
     (BraidClosure.mkR3 0 0 1, z 2)]
  let planes_seam : List (R3 × ℝ) :=
    (T_rim.flatMap fun τ => triHalfspaces (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2)) ++
    (V_pin.flatMap fun u => coordPlanes (E_Δ u))
  let S₁ : List AnnTri3 := cutSurfByPlanes planes_seam S
  let K_ext₁ : List AnnTri3 := cutSurfByPlanes planes_seam K_ext
  let K₁ : List AnnTri3 := cutSurfByPlanes planes_seam (S ++ K_ext)
  let p_rim : AnnTri3 → Bool := fun σ =>
    @decide (triCentroid σ ∈ E_Δ '' sreCubeRimSet) (Classical.propDecidable _)
  let S_band : List AnnTri3 := S₁.filter p_rim
  let S_rem : List AnnTri3 := S₁.filter (fun σ => !p_rim σ)

  
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hAddC : ∀ (u v : R3) (i : Fin 3), (u + v) i = u i + v i := fun _ _ _ => rfl
  have hSubC : ∀ (u v : R3) (i : Fin 3), (u - v) i = u i - v i := fun _ _ _ => rfl
  have hSmulC : ∀ (c : ℝ) (u : R3) (i : Fin 3), (c • u) i = c * u i := fun _ _ _ => rfl
  have hZeroC : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hCross0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hCross1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hCross2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hHalfConv : ∀ (w : R3) (b : ℝ), Convex ℝ {z : R3 | inner ℝ w z ≤ b} := by
    intro w b x hx y hy a c ha hc hac
    change inner ℝ w (a • x + c • y) ≤ b
    have hx' : inner ℝ w x ≤ b := hx
    have hy' : inner ℝ w y ≤ b := hy
    calc inner ℝ w (a • x + c • y)
        = a * inner ℝ w x + c * inner ℝ w y := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ ≤ a * b + c * b :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hc)
      _ = (a + c) * b := by ring
      _ = b := by rw [hac, one_mul]

  
  have hTriVertsMem : ∀ t : AnnTri3,
      t.1 ∈ annTriSet t ∧ t.2.1 ∈ annTriSet t ∧ t.2.2 ∈ annTriSet t := by
    intro t
    exact ⟨subset_convexHull ℝ _ (by simp),
           subset_convexHull ℝ _ (by simp),
           subset_convexHull ℝ _ (by simp)⟩
  have hTriBary : ∀ (t : AnnTri3) (y : R3),
      y ∈ annTriSet t ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
    intro t y
    constructor
    · intro hy
      let B : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2}
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ B := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvB : Convex ℝ B := by
        rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum_u, rfl⟩
               z ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hsum_v, rfl⟩ a b ha hb hab
        refine ⟨a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext i
        simp only [hAddC, hSmulC]
        ring
      exact convexHull_min hSub hConvB hy
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      obtain ⟨hm0, hm1, hm2⟩ := hTriVertsMem t
      have hConvT : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
      by_cases hs : w₁ + w₂ = 0
      · have hw1_0 : w₁ = 0 := by linarith
        have hw2_0 : w₂ = 0 := by linarith
        have hw0_1 : w₀ = 1 := by linarith
        rw [hw0_1, hw1_0, hw2_0]
        simpa using hm0
      · have hs_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
        let s : ℝ := w₁ + w₂
        let q : R3 := (w₁ / s) • t.2.1 + (w₂ / s) • t.2.2
        have hq_mem : q ∈ annTriSet t := by
          refine hConvT hm1 hm2 (div_nonneg hw₁ (le_of_lt hs_pos))
            (div_nonneg hw₂ (le_of_lt hs_pos)) ?_
          dsimp only [s]
          field_simp
        have hEq : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 = w₀ • t.1 + s • q := by
          dsimp only [q]
          ext i
          simp only [hAddC, hSmulC]
          have hs_ne : s ≠ 0 := hs
          field_simp
          ring
        rw [hEq]
        exact hConvT hm0 hq_mem hw₀ (le_of_lt hs_pos) (by dsimp only [s]; linarith)
  have hCentroidMem : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    rw [hTriBary]
    refine ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only [triCentroid]
    ext i
    simp only [hAddC, hSmulC]
    ring
  have hTriCompact : ∀ t : AnnTri3, IsCompact (annTriSet t) := by
    intro t
    let Δ₂ : Set (ℝ × ℝ × ℝ) :=
      ((Set.Icc (0 : ℝ) 1) ×ˢ ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1))) ∩
        {w : ℝ × ℝ × ℝ | w.1 + w.2.1 + w.2.2 = 1}
    have hCompΔ : IsCompact Δ₂ :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_eq
          ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd))
          continuous_const)
    let φ : ℝ × ℝ × ℝ → R3 := fun w => w.1 • t.1 + w.2.1 • t.2.1 + w.2.2 • t.2.2
    have hContφ : Continuous φ :=
      ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hImgEq : annTriSet t = φ '' Δ₂ := by
      ext y
      rw [hTriBary]
      constructor
      · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
        exact ⟨(w₀, w₁, w₂),
          ⟨⟨⟨hw₀, by linarith⟩, ⟨hw₁, by linarith⟩, ⟨hw₂, by linarith⟩⟩, hsum⟩, rfl⟩
      · rintro ⟨⟨w₀, w₁, w₂⟩, ⟨⟨⟨hw₀, _⟩, ⟨hw₁, _⟩, ⟨hw₂, _⟩⟩, hsum⟩, rfl⟩
        exact ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    rw [hImgEq]
    exact hCompΔ.image hContφ
  have hCarrierCompact : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hEmpty : annSurfCarrier [] = ∅ := by
          ext y; simp [annSurfCarrier]
        rw [hEmpty]
        exact isCompact_empty
    | cons hd tl ih =>
        have hCons : annSurfCarrier (hd :: tl) = annTriSet hd ∪ annSurfCarrier tl := by
          ext y
          simp only [annSurfCarrier, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · rintro ⟨t, rfl | ht, hy⟩
            · exact Or.inl hy
            · exact Or.inr ⟨t, ht, hy⟩
          · rintro (hy | ⟨t, ht, hy⟩)
            · exact ⟨hd, Or.inl rfl, hy⟩
            · exact ⟨t, Or.inr ht, hy⟩
        rw [hCons]
        exact (hTriCompact hd).union ih

  
  have hCutPlanesAppend : ∀ (ps : List (R3 × ℝ)) (A B : List AnnTri3),
      cutSurfByPlanes ps (A ++ B) = cutSurfByPlanes ps A ++ cutSurfByPlanes ps B := by
    intro ps
    induction ps with
    | nil =>
        intro A B; rfl
    | cons p tl ih =>
        intro A B
        simp only [cutSurfByPlanes, List.foldl_cons, cutSurfByPlane, List.flatMap_append]
        exact ih (A.flatMap (cutTriByPlane p.1 p.2)) (B.flatMap (cutTriByPlane p.1 p.2))
  obtain ⟨_, _, hCar_S₁, _, _, hSub_S₁, hSign_S₁⟩ :=
    hCutPlanes planes_seam S hOri_S
  obtain ⟨_, _, hCar_Kext₁, _, _, _, _⟩ :=
    hCutPlanes planes_seam K_ext hOri_Kext
  obtain ⟨_, hOri_K₁, hCar_K₁, hBdry_K₁, hChi_K₁, _, _⟩ :=
    hCutPlanes planes_seam (S ++ K_ext) hOri_pre
  have hK₁_eq : K₁ = S₁ ++ K_ext₁ := hCutPlanesAppend planes_seam S K_ext
  have hPerm_S₁ : S₁.Perm (S_band ++ S_rem) :=
    (List.filter_append_perm p_rim S₁).symm
  have hPerm_K₁ : K₁.Perm (S_band ++ (S_rem ++ K_ext₁)) := by
    rw [hK₁_eq, ← List.append_assoc]
    exact hPerm_S₁.append_right K_ext₁

  
  have ⟨hNodup_K₁, hDirNodup_K₁, hNonCol_K₁, hConf_K₁, hFans_K₁⟩ := hOri_K₁
  have hMem_band_K₁ : ∀ σ ∈ S_band, σ ∈ K₁ := by
    intro σ hσ
    exact hPerm_K₁.mem_iff.mpr (List.mem_append_left _ hσ)
  have hNodup_band : S_band.Nodup :=
    (List.nodup_append.mp (hPerm_K₁.nodup_iff.mp hNodup_K₁)).1
  have hPermFlatMap : ∀ {α β : Type} (g : α → List β) {l₁ l₂ : List α},
      l₁.Perm l₂ → (l₁.flatMap g).Perm (l₂.flatMap g) := by
    intro α β g l₁ l₂ hp
    induction hp with
    | nil => exact List.Perm.refl _
    | cons x _ ih => exact ih.append_left (g x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right (l.flatMap g)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hDirNodup_band : (annDirEdges S_band).Nodup := by
    have hPermEdges : (annDirEdges K₁).Perm
        (annDirEdges S_band ++ annDirEdges (S_rem ++ K_ext₁)) := by
      simpa only [annDirEdges, List.flatMap_append] using
        hPermFlatMap (fun t : AnnTri3 => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) hPerm_K₁
    exact (List.nodup_append.mp (hPermEdges.nodup_iff.mp hDirNodup_K₁)).1
  have hNonCol_band : ∀ σ ∈ S_band, ¬ Collinear ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3) :=
    fun σ hσ => hNonCol_K₁ σ (hMem_band_K₁ σ hσ)
  have hConf_band : ∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band,
      annTriSet σ₁ ∩ annTriSet σ₂ =
        convexHull ℝ (({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) :=
    fun σ₁ hσ₁ σ₂ hσ₂ => hConf_K₁ σ₁ (hMem_band_K₁ σ₁ hσ₁) σ₂ (hMem_band_K₁ σ₂ hσ₂)
  have hCar_split_K₁ :
      annSurfCarrier K₁ = annSurfCarrier S_band ∪ annSurfCarrier (S_rem ++ K_ext₁) := by
    ext y
    simp only [annSurfCarrier, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht, hy⟩
      rcases List.mem_append.mp (hPerm_K₁.mem_iff.mp ht) with htb | htr
      · exact Or.inl ⟨t, htb, hy⟩
      · exact Or.inr ⟨t, htr, hy⟩
    · rintro (⟨t, htb, hy⟩ | ⟨t, htr, hy⟩)
      · exact ⟨t, hPerm_K₁.mem_iff.mpr (List.mem_append_left _ htb), hy⟩
      · exact ⟨t, hPerm_K₁.mem_iff.mpr (List.mem_append_right _ htr), hy⟩
  have hNonColVertsNe : ∀ {a b c : R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) → a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c hnc
    refine ⟨?_, ?_, ?_⟩
    · intro hab; apply hnc; refine (collinear_pair ℝ b c).subset ?_
      rintro w (rfl | rfl | rfl) <;> simp [hab]
    · intro hbc; apply hnc; refine (collinear_pair ℝ a c).subset ?_
      rintro w (rfl | rfl | rfl) <;> simp [hbc]
    · intro hca; apply hnc; refine (collinear_pair ℝ a b).subset ?_
      rintro w (rfl | rfl | rfl) <;> simp [hca]
  have hNoSharedAppend : ∀ {β : Type} {u v : List β},
      (u ++ v).Nodup → ∀ {e : β}, e ∈ u → e ∉ v := by
    intro β u v hnod
    induction u with
    | nil => intro e he; cases he
    | cons a tl ih =>
        rw [List.cons_append, List.nodup_cons] at hnod
        intro e he hev
        rcases List.mem_cons.mp he with rfl | hetl
        · exact hnod.1 (List.mem_append_right tl hev)
        · exact ih hnod.2 hetl hev
  have hDisjFlatMap : ∀ {α β : Type} (g : α → List β) {L : List α},
      L.Nodup → (L.flatMap g).Nodup →
      ∀ {x y : α}, x ∈ L → y ∈ L → x ≠ y → ∀ e ∈ g x, e ∉ g y := by
    intro α β g L hNodL hNodF
    induction L with
    | nil => intro x _ hx; cases hx
    | cons hd tl ih =>
        rw [List.nodup_cons] at hNodL
        rw [List.flatMap_cons] at hNodF
        intro x y hx hy hne e hex hey
        rcases List.mem_cons.mp hx with rfl | hxtl <;>
          rcases List.mem_cons.mp hy with rfl | hytl
        · exact hne rfl
        · exact hNoSharedAppend hNodF hex (List.mem_flatMap.mpr ⟨y, hytl, hey⟩)
        · exact hNoSharedAppend hNodF hey (List.mem_flatMap.mpr ⟨x, hxtl, hex⟩)
        · exact ih hNodL.2 (List.nodup_append.mp hNodF).2.1 hxtl hytl hne e hex hey
  have hFanNoTwoCycle : ∀ {arrows : List (R3 × R3)} {a b c : R3},
      IsValidVertexFan arrows a → (b, c) ∈ arrows → (c, b) ∈ arrows → False := by
    intro arrows a b c hFan hbc hcb
    rcases hFan with ⟨us, hus_nodup, _, hCase⟩
    rcases hCase with ⟨hk3, hPermFan⟩ | ⟨_, hPermFan⟩
    · have hbc' := hPermFan.mem_iff.mp hbc
      have hcb' := hPermFan.mem_iff.mp hcb
      rcases List.mem_map.mp hbc' with ⟨i, _, hi_eq⟩
      rcases List.mem_map.mp hcb' with ⟨j, _, hj_eq⟩
      rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
      rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
      have hji : j.val = (i.val + 1) % us.length :=
        (hus_nodup.getElem_inj_iff).mp (hjc.trans hic.symm)
      have hij : i.val = (j.val + 1) % us.length :=
        (hus_nodup.getElem_inj_iff).mp (hib.trans hjb.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      by_cases hi1 : i.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hi1] at hji
        by_cases hj1 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hj1] at hij; omega
        · have hj_end : j.val + 1 = us.length := by omega
          rw [hj_end, Nat.mod_self] at hij; omega
      · have hi_end : i.val + 1 = us.length := by omega
        rw [hi_end, Nat.mod_self] at hji
        have hj1 : j.val + 1 < us.length := by omega
        rw [Nat.mod_eq_of_lt hj1] at hij; omega
    · have hbc' := hPermFan.mem_iff.mp hbc
      have hcb' := hPermFan.mem_iff.mp hcb
      rcases List.mem_map.mp hbc' with ⟨i, _, hi_eq⟩
      rcases List.mem_map.mp hcb' with ⟨j, _, hj_eq⟩
      rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
      rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
      have hji : j.val = i.val + 1 :=
        (hus_nodup.getElem_inj_iff).mp (hjc.trans hic.symm)
      have hij : i.val = j.val + 1 :=
        (hus_nodup.getElem_inj_iff).mp (hib.trans hjb.symm)
      omega
  have hMemSurfVerts : ∀ {K : List AnnTri3} {v : R3} {t : AnnTri3},
      t ∈ K → (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → v ∈ annSurfVerts K := by
    intro K v t ht hv
    unfold annSurfVerts
    exact (@List.mem_dedup R3 (Classical.decEq R3) _ _).mpr
      (List.mem_flatMap.mpr ⟨t, ht, by rcases hv with rfl | rfl | rfl <;> simp⟩)
  have hNoPillow_K₁ : ∀ t₁ ∈ K₁, ∀ t₂ ∈ K₁, t₁ ≠ t₂ →
      ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ≠ {t₂.1, t₂.2.1, t₂.2.2} := by
    rintro ⟨a, b, c⟩ ht₁ ⟨x, y, z⟩ ht₂ hne hSetEq
    obtain ⟨hab, _, hca⟩ := hNonColVertsNe (hNonCol_K₁ (a, b, c) ht₁)
    obtain ⟨hxy, hyz, hzx⟩ := hNonColVertsNe (hNonCol_K₁ (x, y, z) ht₂)
    have hx : x = a ∨ x = b ∨ x = c := by
      have hxm : x ∈ ({a, b, c} : Set R3) := by rw [hSetEq]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxm
    have hy : y = a ∨ y = b ∨ y = c := by
      have hym : y ∈ ({a, b, c} : Set R3) := by rw [hSetEq]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hym
    have hz : z = a ∨ z = b ∨ z = c := by
      have hzm : z ∈ ({a, b, c} : Set R3) := by rw [hSetEq]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hzm
    have ha_vert : a ∈ annSurfVerts K₁ := hMemSurfVerts ht₁ (Or.inl rfl)
    have hArrow_t₁ : (b, c) ∈ annLinkArrows K₁ a := by
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(a, b, c), ht₁, by simp⟩
    rcases hx with ex | ex | ex <;>
      rcases hy with ey | ey | ey <;>
      rcases hz with ez | ez | ez
    all_goals
      try exact hxy (ex.trans ey.symm)
      try exact hyz (ey.trans ez.symm)
      try exact hzx (ez.trans ex.symm)
    · exact hne (by rw [ex, ey, ez])
    · rw [ex, ey, ez] at ht₂
      exact hFanNoTwoCycle (hFans_K₁ a ha_vert) hArrow_t₁
        (by unfold annLinkArrows
            exact List.mem_filterMap.mpr ⟨(a, c, b), ht₂, by simp⟩)
    · rw [ex, ey, ez] at ht₂
      exact hFanNoTwoCycle (hFans_K₁ a ha_vert) hArrow_t₁
        (by unfold annLinkArrows
            exact List.mem_filterMap.mpr ⟨(b, a, c), ht₂, by simp [hab]⟩)
    · rw [ex, ey, ez] at ht₂ hne
      exact hDisjFlatMap (fun t : AnnTri3 => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
        hNodup_K₁ hDirNodup_K₁ ht₁ ht₂ hne (a, b) (by simp) (by simp)
    · rw [ex, ey, ez] at ht₂ hne
      exact hDisjFlatMap (fun t : AnnTri3 => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
        hNodup_K₁ hDirNodup_K₁ ht₁ ht₂ hne (a, b) (by simp) (by simp)
    · rw [ex, ey, ez] at ht₂
      exact hFanNoTwoCycle (hFans_K₁ a ha_vert) hArrow_t₁
        (by unfold annLinkArrows
            exact List.mem_filterMap.mpr ⟨(c, b, a), ht₂, by simp [hab, hca.symm]⟩)
  have hNoPillow_band : ∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band, σ₁ ≠ σ₂ →
      ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ≠ {σ₂.1, σ₂.2.1, σ₂.2.2} :=
    fun σ₁ hσ₁ σ₂ hσ₂ hne =>
      hNoPillow_K₁ σ₁ (hMem_band_K₁ σ₁ hσ₁) σ₂ (hMem_band_K₁ σ₂ hσ₂) hne
  have hBaryPinScalar : ∀ {u₀ u₁ u₂ : ℝ} (x₀ x₁ x₂ val : ℝ),
      0 < u₀ → 0 ≤ u₁ → 0 ≤ u₂ → u₀ + u₁ + u₂ = 1 →
      val = u₀ * x₀ + u₁ * x₁ + u₂ * x₂ →
      ((x₀ ≤ val ∧ x₁ ≤ val ∧ x₂ ≤ val) ∨ (val ≤ x₀ ∧ val ≤ x₁ ∧ val ≤ x₂)) →
      val = x₀ := by
    intro u₀ u₁ u₂ x₀ x₁ x₂ val hu₀ hu₁ hu₂ hsum hval hcases
    have hdiff : u₀ * (val - x₀) + u₁ * (val - x₁) + u₂ * (val - x₂) = 0 := by
      calc u₀ * (val - x₀) + u₁ * (val - x₁) + u₂ * (val - x₂)
          = (u₀ + u₁ + u₂) * val - (u₀ * x₀ + u₁ * x₁ + u₂ * x₂) := by ring
        _ = 1 * val - val := by rw [hsum, ← hval]
        _ = 0 := by ring
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have p1 : 0 ≤ u₁ * (val - x₁) := mul_nonneg hu₁ (sub_nonneg.mpr h1)
      have p2 : 0 ≤ u₂ * (val - x₂) := mul_nonneg hu₂ (sub_nonneg.mpr h2)
      have p0 : u₀ * (val - x₀) ≤ 0 := by linarith
      have hle : val - x₀ ≤ 0 := nonpos_of_mul_nonpos_right p0 hu₀
      linarith
    · have p1 : u₁ * (val - x₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu₁ (sub_nonpos.mpr h1)
      have p2 : u₂ * (val - x₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu₂ (sub_nonpos.mpr h2)
      have p0 : 0 ≤ u₀ * (val - x₀) := by linarith
      have hge : 0 ≤ val - x₀ := nonneg_of_mul_nonneg_right p0 hu₀
      linarith
  have hCoordPin : ∀ z : R3, z ∈ annSurfCarrier S_band →
      (∀ σ ∈ S_band, ∀ p ∈ coordPlanes z,
        (∀ y ∈ annTriSet σ, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet σ, p.2 ≤ inner ℝ p.1 y)) →
      z ∈ annSurfVerts S_band := by
    intro z hz_band hSignCoord
    rcases hz_band with ⟨σ, hσ, hz_σ⟩
    rcases (hTriBary σ z).mp hz_σ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hz_eq⟩
    obtain ⟨hm0, hm1, hm2⟩ := hTriVertsMem σ
    have hCoord0 :
        (σ.1 0 ≤ z 0 ∧ σ.2.1 0 ≤ z 0 ∧ σ.2.2 0 ≤ z 0) ∨
        (z 0 ≤ σ.1 0 ∧ z 0 ≤ σ.2.1 0 ∧ z 0 ≤ σ.2.2 0) := by
      have hp : (BraidClosure.mkR3 1 0 0, z 0) ∈ coordPlanes z := List.mem_cons_self
      have hIn0 : ∀ y : R3, inner ℝ (BraidClosure.mkR3 1 0 0) y = y 0 := by
        intro y; rw [hInnerR3, hMk0, hMk1, hMk2]; ring
      rcases hSignCoord σ hσ _ hp with hle | hge
      · exact Or.inl ⟨by simpa only [hIn0] using hle σ.1 hm0,
                      by simpa only [hIn0] using hle σ.2.1 hm1,
                      by simpa only [hIn0] using hle σ.2.2 hm2⟩
      · exact Or.inr ⟨by simpa only [hIn0] using hge σ.1 hm0,
                      by simpa only [hIn0] using hge σ.2.1 hm1,
                      by simpa only [hIn0] using hge σ.2.2 hm2⟩
    have hCoord1 :
        (σ.1 1 ≤ z 1 ∧ σ.2.1 1 ≤ z 1 ∧ σ.2.2 1 ≤ z 1) ∨
        (z 1 ≤ σ.1 1 ∧ z 1 ≤ σ.2.1 1 ∧ z 1 ≤ σ.2.2 1) := by
      have hp : (BraidClosure.mkR3 0 1 0, z 1) ∈ coordPlanes z :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have hIn1 : ∀ y : R3, inner ℝ (BraidClosure.mkR3 0 1 0) y = y 1 := by
        intro y; rw [hInnerR3, hMk0, hMk1, hMk2]; ring
      rcases hSignCoord σ hσ _ hp with hle | hge
      · exact Or.inl ⟨by simpa only [hIn1] using hle σ.1 hm0,
                      by simpa only [hIn1] using hle σ.2.1 hm1,
                      by simpa only [hIn1] using hle σ.2.2 hm2⟩
      · exact Or.inr ⟨by simpa only [hIn1] using hge σ.1 hm0,
                      by simpa only [hIn1] using hge σ.2.1 hm1,
                      by simpa only [hIn1] using hge σ.2.2 hm2⟩
    have hCoord2 :
        (σ.1 2 ≤ z 2 ∧ σ.2.1 2 ≤ z 2 ∧ σ.2.2 2 ≤ z 2) ∨
        (z 2 ≤ σ.1 2 ∧ z 2 ≤ σ.2.1 2 ∧ z 2 ≤ σ.2.2 2) := by
      have hp : (BraidClosure.mkR3 0 0 1, z 2) ∈ coordPlanes z :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hIn2 : ∀ y : R3, inner ℝ (BraidClosure.mkR3 0 0 1) y = y 2 := by
        intro y; rw [hInnerR3, hMk0, hMk1, hMk2]; ring
      rcases hSignCoord σ hσ _ hp with hle | hge
      · exact Or.inl ⟨by simpa only [hIn2] using hle σ.1 hm0,
                      by simpa only [hIn2] using hle σ.2.1 hm1,
                      by simpa only [hIn2] using hle σ.2.2 hm2⟩
      · exact Or.inr ⟨by simpa only [hIn2] using hge σ.1 hm0,
                      by simpa only [hIn2] using hge σ.2.1 hm1,
                      by simpa only [hIn2] using hge σ.2.2 hm2⟩
    have hz_coord : ∀ i : Fin 3, z i = w₀ * σ.1 i + w₁ * σ.2.1 i + w₂ * σ.2.2 i := by
      intro i; rw [hz_eq]; simp only [hAddC, hSmulC]
    have hw_pos : 0 < w₀ ∨ 0 < w₁ ∨ 0 < w₂ := by
      by_contra! h; linarith
    rcases hw_pos with hw₀_pos | hw₁_pos | hw₂_pos
    · refine hMemSurfVerts hσ (Or.inl (hExtR3 ?_ ?_ ?_))
      · exact hBaryPinScalar (σ.1 0) (σ.2.1 0) (σ.2.2 0) (z 0) hw₀_pos hw₁ hw₂ hsum (hz_coord 0) hCoord0
      · exact hBaryPinScalar (σ.1 1) (σ.2.1 1) (σ.2.2 1) (z 1) hw₀_pos hw₁ hw₂ hsum (hz_coord 1) hCoord1
      · exact hBaryPinScalar (σ.1 2) (σ.2.1 2) (σ.2.2 2) (z 2) hw₀_pos hw₁ hw₂ hsum (hz_coord 2) hCoord2
    · refine hMemSurfVerts hσ (Or.inr (Or.inl (hExtR3 ?_ ?_ ?_)))
      · exact hBaryPinScalar (σ.2.1 0) (σ.1 0) (σ.2.2 0) (z 0) hw₁_pos hw₀ hw₂ (by linarith)
          (by linarith [hz_coord 0])
          (by rcases hCoord0 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
              · exact Or.inl ⟨h1, h0, h2⟩
              · exact Or.inr ⟨h1, h0, h2⟩)
      · exact hBaryPinScalar (σ.2.1 1) (σ.1 1) (σ.2.2 1) (z 1) hw₁_pos hw₀ hw₂ (by linarith)
          (by linarith [hz_coord 1])
          (by rcases hCoord1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
              · exact Or.inl ⟨h1, h0, h2⟩
              · exact Or.inr ⟨h1, h0, h2⟩)
      · exact hBaryPinScalar (σ.2.1 2) (σ.1 2) (σ.2.2 2) (z 2) hw₁_pos hw₀ hw₂ (by linarith)
          (by linarith [hz_coord 2])
          (by rcases hCoord2 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
              · exact Or.inl ⟨h1, h0, h2⟩
              · exact Or.inr ⟨h1, h0, h2⟩)
    · refine hMemSurfVerts hσ (Or.inr (Or.inr (hExtR3 ?_ ?_ ?_)))
      · exact hBaryPinScalar (σ.2.2 0) (σ.1 0) (σ.2.1 0) (z 0) hw₂_pos hw₀ hw₁ (by linarith)
          (by linarith [hz_coord 0])
          (by rcases hCoord0 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
              · exact Or.inl ⟨h2, h0, h1⟩
              · exact Or.inr ⟨h2, h0, h1⟩)
      · exact hBaryPinScalar (σ.2.2 1) (σ.1 1) (σ.2.1 1) (z 1) hw₂_pos hw₀ hw₁ (by linarith)
          (by linarith [hz_coord 1])
          (by rcases hCoord1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
              · exact Or.inl ⟨h2, h0, h1⟩
              · exact Or.inr ⟨h2, h0, h1⟩)
      · exact hBaryPinScalar (σ.2.2 2) (σ.1 2) (σ.2.1 2) (z 2) hw₂_pos hw₀ hw₁ (by linarith)
          (by linarith [hz_coord 2])
          (by rcases hCoord2 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
              · exact Or.inl ⟨h2, h0, h1⟩
              · exact Or.inr ⟨h2, h0, h1⟩)

  
  have hRimPush : ∀ τ ∈ T_rim,
      E_Δ '' annTriSet τ = annTriSet (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2) ∧
      ¬ Collinear ℝ ({E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2} : Set R3) := by
    intro τ hτ
    have hSubCube_τ : annTriSet τ ⊆ closedCube3 1 := by
      intro x hx
      have hx_rim : x ∈ sreCubeRimSet := by
        rw [← hCar_rim]; exact ⟨τ, hτ, hx⟩
      exact hx_rim.1
    have hNonCol_τ : ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := hOri_rim.2.2.1 τ hτ
    obtain ⟨A, hEqA⟩ := hAff_E_rim τ hτ
    obtain ⟨hm0, hm1, hm2⟩ := hTriVertsMem τ
    have hImg_τ : E_Δ '' annTriSet τ = annTriSet (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2) := by
      calc E_Δ '' annTriSet τ
          = A '' convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := hEqA.image_eq
        _ = convexHull ℝ (A '' ({τ.1, τ.2.1, τ.2.2} : Set R3)) :=
            AffineMap.image_convexHull A _
        _ = convexHull ℝ ({E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2} : Set R3) := by
            rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
                ← hEqA hm0, ← hEqA hm1, ← hEqA hm2]
        _ = annTriSet (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2) := rfl
    refine ⟨hImg_τ, ?_⟩
    intro hCol_hat
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol_hat
    rcases hCol_hat with ⟨z₀, v, hLine⟩
    obtain ⟨r₀, hr₀⟩ := hLine (E_Δ τ.1) (by simp)
    obtain ⟨r₁, hr₁⟩ := hLine (E_Δ τ.2.1) (by simp)
    obtain ⟨r₂, hr₂⟩ := hLine (E_Δ τ.2.2) (by simp)
    rw [vadd_eq_add] at hr₀ hr₁ hr₂
    have hAffDecomp : ∀ x : R3, A x = A.linear x + A 0 := by
      intro x
      have hx : x = x +ᵥ (0 : R3) := by simp
      conv_lhs => rw [hx]
      rw [A.map_vadd, vadd_eq_add]
    have hSorted : ∀ (q_lo q_mid q_hi : R3) (s_lo s_mid s_hi : ℝ),
        q_lo ∈ annTriSet τ → q_mid ∈ annTriSet τ → q_hi ∈ annTriSet τ →
        s_lo ≤ s_mid → s_mid ≤ s_hi →
        E_Δ q_lo = s_lo • v + z₀ →
        E_Δ q_mid = s_mid • v + z₀ →
        E_Δ q_hi = s_hi • v + z₀ →
        Collinear ℝ ({q_lo, q_mid, q_hi} : Set R3) := by
      intro q_lo q_mid q_hi s_lo s_mid s_hi hql_in hqm_in hqh_in hlo_mid hmid_hi hEl hEm hEh
      rcases eq_or_lt_of_le (le_trans hlo_mid hmid_hi) with hEq_s | hLt_s
      · have hs1 : s_mid = s_lo := by linarith
        have hqm : q_mid = q_lo :=
          hInj_E (hSubCube_τ hqm_in) (hSubCube_τ hql_in) (by rw [hEm, hEl, hs1])
        have hqh : q_hi = q_lo :=
          hInj_E (hSubCube_τ hqh_in) (hSubCube_τ hql_in) (by rw [hEh, hEl, ← hEq_s])
        refine (collinear_pair ℝ q_lo q_lo).subset ?_
        rintro w (rfl | rfl | rfl) <;> simp [hqm, hqh]
      · let lam : ℝ := (s_mid - s_lo) / (s_hi - s_lo)
        have hden : 0 < s_hi - s_lo := by linarith
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden)
        have h1lam0 : 0 ≤ 1 - lam := by
          dsimp only [lam]
          rw [one_sub_div (ne_of_gt hden)]
          exact div_nonneg (by linarith) (le_of_lt hden)
        let x_lam : R3 := (1 - lam) • q_lo + lam • q_hi
        have hx_in : x_lam ∈ annTriSet τ :=
          (convex_convexHull ℝ _) hql_in hqh_in h1lam0 hlam0 (by ring)
        have hEx : E_Δ x_lam = E_Δ q_mid := by
          rw [hEqA hx_in, hAffDecomp x_lam]
          dsimp only [x_lam]
          rw [map_add, map_smul, map_smul, hEm]
          have hAl : A.linear q_lo + A 0 = s_lo • v + z₀ := by
            rw [← hAffDecomp q_lo, ← hEqA hql_in, hEl]
          have hAh : A.linear q_hi + A 0 = s_hi • v + z₀ := by
            rw [← hAffDecomp q_hi, ← hEqA hqh_in, hEh]
          have hcomb : (1 - lam) * s_lo + lam * s_hi = s_mid := by
            dsimp only [lam]
            have hne_den : s_hi - s_lo ≠ 0 := ne_of_gt hden
            field_simp
            ring
          ext i
          simp only [hAddC, hSmulC]
          have hAl_i : (A.linear q_lo) i + (A 0) i = s_lo * v i + z₀ i := by
            simpa only [hAddC, hSmulC] using congrArg (fun w : R3 => w i) hAl
          have hAh_i : (A.linear q_hi) i + (A 0) i = s_hi * v i + z₀ i := by
            simpa only [hAddC, hSmulC] using congrArg (fun w : R3 => w i) hAh
          linear_combination (1 - lam) * hAl_i + lam * hAh_i + v i * hcomb
        have hqx : x_lam = q_mid := hInj_E (hSubCube_τ hx_in) (hSubCube_τ hqm_in) hEx
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨q_lo, q_hi - q_lo, ?_⟩
        rintro w (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · refine ⟨lam, ?_⟩
          rw [← hqx, vadd_eq_add]
          dsimp only [x_lam]
          ext i
          simp only [hAddC, hSubC, hSmulC]
          ring
        · refine ⟨1, ?_⟩
          rw [vadd_eq_add]
          ext i
          simp only [hAddC, hSubC, hSmulC]
          ring
    apply hNonCol_τ
    rcases le_total r₀ r₁ with h01 | h10 <;>
      rcases le_total r₁ r₂ with h12 | h21 <;>
      rcases le_total r₀ r₂ with h02 | h20
    · exact (hSorted τ.1 τ.2.1 τ.2.2 r₀ r₁ r₂ hm0 hm1 hm2 h01 h12 hr₀ hr₁ hr₂).subset
        (by intro w hw; simpa using hw)
    · exact (hSorted τ.1 τ.2.1 τ.2.2 r₀ r₁ r₂ hm0 hm1 hm2 h01 h12 hr₀ hr₁ hr₂).subset
        (by intro w hw; simpa using hw)
    · exact (hSorted τ.1 τ.2.2 τ.2.1 r₀ r₂ r₁ hm0 hm2 hm1 h02 h21 hr₀ hr₂ hr₁).subset
        (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    · exact (hSorted τ.2.2 τ.1 τ.2.1 r₂ r₀ r₁ hm2 hm0 hm1 h20 h01 hr₂ hr₀ hr₁).subset
        (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    · exact (hSorted τ.2.1 τ.1 τ.2.2 r₁ r₀ r₂ hm1 hm0 hm2 h10 h02 hr₁ hr₀ hr₂).subset
        (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    · exact (hSorted τ.2.1 τ.2.2 τ.1 r₁ r₂ r₀ hm1 hm2 hm0 h12 h20 hr₁ hr₂ hr₀).subset
        (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    · exact (hSorted τ.2.2 τ.2.1 τ.1 r₂ r₁ r₀ hm2 hm1 hm0 h21 h10 hr₂ hr₁ hr₀).subset
        (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    · exact (hSorted τ.2.2 τ.2.1 τ.1 r₂ r₁ r₀ hm2 hm1 hm0 h21 h10 hr₂ hr₁ hr₀).subset
        (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)

  have hFiveHalfspaces : ∀ t : AnnTri3,
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      0 < inner ℝ (crossR3 (t.2.1 - t.1) (t.2.2 - t.1)) (crossR3 (t.2.1 - t.1) (t.2.2 - t.1)) ∧
      (∀ z : R3, z ∈ annTriSet t ↔ ∀ p ∈ triHalfspaces t, inner ℝ p.1 z ≤ p.2) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
        ∀ p ∈ (triHalfspaces t).drop 2,
          inner ℝ p.1 (α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2) < p.2) ∧
      (∀ σ : AnnTri3,
        (∀ p ∈ triHalfspaces t,
          (∀ y ∈ annTriSet σ, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ annTriSet σ, p.2 ≤ inner ℝ p.1 y)) →
        triCentroid σ ∈ annTriSet t →
        annTriSet σ ⊆ annTriSet t) := by
    intro t hnc
    let q₀ : R3 := t.1
    let q₁ : R3 := t.2.1
    let q₂ : R3 := t.2.2
    let u : R3 := q₁ - q₀
    let v : R3 := q₂ - q₀
    let n : R3 := crossR3 u v
    let D : ℝ := inner ℝ n n
    let w₁ : R3 := crossR3 v n
    let w₂ : R3 := crossR3 n u
    have hD_pos : 0 < D := by
      have hD_eq : D = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := hInnerR3 n n
      by_contra! hD_le
      have hn0 : n 0 = 0 := by nlinarith
      have hn1 : n 1 = 0 := by nlinarith
      have hn2 : n 2 = 0 := by nlinarith
      let U : ℝ := u 0 * u 0 + u 1 * u 1 + u 2 * u 2
      by_cases hU : U ≤ 0
      · have hu0 : u 0 = 0 := by dsimp only [U] at hU; nlinarith
        have hu1 : u 1 = 0 := by dsimp only [U] at hU; nlinarith
        have hu2 : u 2 = 0 := by dsimp only [U] at hU; nlinarith
        have hq10 : q₁ = q₀ := by
          refine hExtR3 ?_ ?_ ?_
          · dsimp only [u] at hu0; rw [hSubC] at hu0; linarith
          · dsimp only [u] at hu1; rw [hSubC] at hu1; linarith
          · dsimp only [u] at hu2; rw [hSubC] at hu2; linarith
        exact hnc ((collinear_pair ℝ q₀ q₂).subset
          (by rintro w (rfl | rfl | rfl) <;> simp [q₀, q₁, q₂, hq10]))
      · have hU_pos : 0 < U := lt_of_not_ge hU
        let c : ℝ := (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / U
        have hU_ne : U ≠ 0 := ne_of_gt hU_pos
        have hv0 : U * v 0 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 0 =
            u 2 * n 1 - u 1 * n 2 := by
          dsimp only [U, n]; rw [hCross1, hCross2]; ring
        have hv1 : U * v 1 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 1 =
            u 0 * n 2 - u 2 * n 0 := by
          dsimp only [U, n]; rw [hCross2, hCross0]; ring
        have hv2 : U * v 2 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 2 =
            u 1 * n 0 - u 0 * n 1 := by
          dsimp only [U, n]; rw [hCross0, hCross1]; ring
        have hv_eq : v = c • u := by
          refine hExtR3 ?_ ?_ ?_
          · simp only [hSmulC]; dsimp only [c]; rw [hn1, hn2] at hv0; field_simp; linarith
          · simp only [hSmulC]; dsimp only [c]; rw [hn2, hn0] at hv1; field_simp; linarith
          · simp only [hSmulC]; dsimp only [c]; rw [hn0, hn1] at hv2; field_simp; linarith
        have hq2_eq : q₂ = c • u + q₀ := by
          rw [← hv_eq]; dsimp only [v]; ext i; simp only [hAddC, hSubC]; ring
        apply hnc
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨q₀, u, ?_⟩
        rintro w (rfl | rfl | rfl)
        · exact ⟨0, by simp [q₀]⟩
        · refine ⟨1, ?_⟩; rw [vadd_eq_add]; dsimp only [q₀, q₁, u]
          ext i; simp only [hAddC, hSubC, hSmulC]; ring
        · exact ⟨c, by rw [vadd_eq_add]; exact hq2_eq⟩
    have hnu : inner ℝ n u = 0 := by
      dsimp only [n]; simp only [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hnv : inner ℝ n v = 0 := by
      dsimp only [n]; simp only [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hw1u : inner ℝ w₁ u = D := by
      dsimp only [w₁, D, n]; simp only [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hw1v : inner ℝ w₁ v = 0 := by
      dsimp only [w₁, n]; simp only [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hw2u : inner ℝ w₂ u = 0 := by
      dsimp only [w₂, n]; simp only [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hw2v : inner ℝ w₂ v = D := by
      dsimp only [w₂, D, n]; simp only [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hLagrange : ∀ x : R3,
        D • x = (inner ℝ w₁ x) • u + (inner ℝ w₂ x) • v + (inner ℝ n x) • n := by
      intro x
      refine hExtR3 ?_ ?_ ?_ <;>
        { dsimp only [D, w₁, w₂, n]
          simp only [hAddC, hSmulC, hInnerR3, hCross0, hCross1, hCross2]
          ring }
    have hq1_u : q₁ = q₀ + u := by
      dsimp only [u]; ext i; simp only [hAddC, hSubC]; ring
    have hq2_v : q₂ = q₀ + v := by
      dsimp only [v]; ext i; simp only [hAddC, hSubC]; ring
    have hTH_def : triHalfspaces t =
        [(n, inner ℝ n q₀),
         (-n, inner ℝ (-n) q₀),
         (-w₁, inner ℝ (-w₁) q₀),
         (-w₂, inner ℝ (-w₂) q₀),
         (w₁ + w₂, inner ℝ (w₁ + w₂) q₀ + D)] := rfl
    have hHalf_iff : ∀ z : R3, z ∈ annTriSet t ↔ ∀ p ∈ triHalfspaces t, inner ℝ p.1 z ≤ p.2 := by
      intro z
      constructor
      · intro hz p hp
        refine convexHull_min ?_ (hHalfConv p.1 p.2) hz
        rw [hTH_def] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        intro y hy
        change inner ℝ p.1 y ≤ p.2
        have hy_cases : y = q₀ ∨ y = q₁ ∨ y = q₂ := by
          simpa only [q₀, q₁, q₂, Set.mem_insert_iff, Set.mem_singleton_iff] using hy
        rcases hy_cases with rfl | rfl | rfl <;>
          rcases hp with rfl | rfl | rfl | rfl | rfl
        · linarith
        · linarith
        · linarith
        · linarith
        · linarith
        · change inner ℝ n q₁ ≤ inner ℝ n q₀
          rw [hq1_u, inner_add_right, hnu]; linarith
        · change inner ℝ (-n) q₁ ≤ inner ℝ (-n) q₀
          rw [hq1_u, inner_add_right, inner_neg_left, inner_neg_left, hnu]; linarith
        · change inner ℝ (-w₁) q₁ ≤ inner ℝ (-w₁) q₀
          rw [hq1_u, inner_add_right, inner_neg_left, inner_neg_left, hw1u]; linarith
        · change inner ℝ (-w₂) q₁ ≤ inner ℝ (-w₂) q₀
          rw [hq1_u, inner_add_right, inner_neg_left, inner_neg_left, hw2u]; linarith
        · change inner ℝ (w₁ + w₂) q₁ ≤ inner ℝ (w₁ + w₂) q₀ + D
          rw [hq1_u, inner_add_right, inner_add_left w₁ w₂ u, hw1u, hw2u]; linarith
        · change inner ℝ n q₂ ≤ inner ℝ n q₀
          rw [hq2_v, inner_add_right, hnv]; linarith
        · change inner ℝ (-n) q₂ ≤ inner ℝ (-n) q₀
          rw [hq2_v, inner_add_right, inner_neg_left, inner_neg_left, hnv]; linarith
        · change inner ℝ (-w₁) q₂ ≤ inner ℝ (-w₁) q₀
          rw [hq2_v, inner_add_right, inner_neg_left, inner_neg_left, hw1v]; linarith
        · change inner ℝ (-w₂) q₂ ≤ inner ℝ (-w₂) q₀
          rw [hq2_v, inner_add_right, inner_neg_left, inner_neg_left, hw2v]; linarith
        · change inner ℝ (w₁ + w₂) q₂ ≤ inner ℝ (w₁ + w₂) q₀ + D
          rw [hq2_v, inner_add_right, inner_add_left w₁ w₂ v, hw1v, hw2v]; linarith
      · intro hAll
        have h1 : inner ℝ n z ≤ inner ℝ n q₀ :=
          hAll (n, inner ℝ n q₀) (by rw [hTH_def]; exact List.mem_cons_self)
        have h2 : inner ℝ (-n) z ≤ inner ℝ (-n) q₀ :=
          hAll (-n, inner ℝ (-n) q₀)
            (by rw [hTH_def]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have h3 : inner ℝ (-w₁) z ≤ inner ℝ (-w₁) q₀ :=
          hAll (-w₁, inner ℝ (-w₁) q₀)
            (by rw [hTH_def]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have h4 : inner ℝ (-w₂) z ≤ inner ℝ (-w₂) q₀ :=
          hAll (-w₂, inner ℝ (-w₂) q₀) (by
            rw [hTH_def]
            exact List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have h5 : inner ℝ (w₁ + w₂) z ≤ inner ℝ (w₁ + w₂) q₀ + D :=
          hAll (w₁ + w₂, inner ℝ (w₁ + w₂) q₀ + D) (by
            rw [hTH_def]
            exact List.mem_cons_of_mem _
              (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        let x : R3 := z - q₀
        have hnx : inner ℝ n x = 0 := by
          dsimp only [x]
          rw [inner_sub_right]
          rw [inner_neg_left, inner_neg_left] at h2
          linarith
        have hw1x : 0 ≤ inner ℝ w₁ x := by
          dsimp only [x]
          rw [inner_sub_right]
          rw [inner_neg_left, inner_neg_left] at h3
          linarith
        have hw2x : 0 ≤ inner ℝ w₂ x := by
          dsimp only [x]
          rw [inner_sub_right]
          rw [inner_neg_left, inner_neg_left] at h4
          linarith
        have hw12x : inner ℝ w₁ x + inner ℝ w₂ x ≤ D := by
          dsimp only [x]
          rw [inner_sub_right, inner_sub_right]
          rw [inner_add_left, inner_add_left] at h5
          linarith
        let lam₁ : ℝ := inner ℝ w₁ x / D
        let lam₂ : ℝ := inner ℝ w₂ x / D
        let lam₀ : ℝ := 1 - lam₁ - lam₂
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        have hlam₁ : 0 ≤ lam₁ := div_nonneg hw1x (le_of_lt hD_pos)
        have hlam₂ : 0 ≤ lam₂ := div_nonneg hw2x (le_of_lt hD_pos)
        have hlam₀ : 0 ≤ lam₀ := by
          dsimp only [lam₀, lam₁, lam₂]
          have hsum_le : (inner ℝ w₁ x + inner ℝ w₂ x) / D ≤ 1 :=
            (div_le_one hD_pos).mpr hw12x
          rw [add_div] at hsum_le
          linarith
        rw [hTriBary]
        refine ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, hlam₂, by dsimp only [lam₀]; ring, ?_⟩
        have hLag_x := hLagrange x
        rw [hnx, zero_smul, add_zero] at hLag_x
        ext i
        have hLag_i : D * (z i - q₀ i) =
            inner ℝ w₁ x * (q₁ i - q₀ i) + inner ℝ w₂ x * (q₂ i - q₀ i) := by
          simpa only [x, u, v, hAddC, hSubC, hSmulC] using congrArg (fun w : R3 => w i) hLag_x
        simp only [hAddC, hSmulC]
        dsimp only [q₀, q₁, q₂, lam₀, lam₁, lam₂] at hLag_i ⊢
        field_simp
        linear_combination hLag_i
    refine ⟨hD_pos, hHalf_iff, ?_, ?_⟩
    · intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum p hp
      let y : R3 := α₀ • q₀ + α₁ • q₁ + α₂ • q₂
      have hy_eq : y = q₀ + α₁ • u + α₂ • v := by
        have hα0_eq : α₀ = 1 - α₁ - α₂ := by linarith
        dsimp only [y, u, v]
        rw [hα0_eq]
        ext i
        simp only [hAddC, hSubC, hSmulC]
        ring
      rw [hTH_def] at hp
      simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · change inner ℝ (-w₁) y < inner ℝ (-w₁) q₀
        rw [hy_eq, inner_neg_left, inner_neg_left, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, hw1u, hw1v]
        nlinarith
      · change inner ℝ (-w₂) y < inner ℝ (-w₂) q₀
        rw [hy_eq, inner_neg_left, inner_neg_left, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, hw2u, hw2v]
        nlinarith
      · change inner ℝ (w₁ + w₂) y < inner ℝ (w₁ + w₂) q₀ + D
        rw [hy_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_add_left (w₁) (w₂) u, inner_add_left (w₁) (w₂) v, hw1u, hw2u, hw1v, hw2v]
        nlinarith
    · intro σ hSign_σ hCent_σ y hy
      rw [hHalf_iff]
      intro p hp
      have hCent_le : inner ℝ p.1 (triCentroid σ) ≤ p.2 :=
        (hHalf_iff (triCentroid σ)).mp hCent_σ p hp
      rcases hSign_σ p hp with hle | hge
      · exact hle y hy
      · obtain ⟨hms0, hms1, hms2⟩ := hTriVertsMem σ
        have hg0 : p.2 ≤ inner ℝ p.1 σ.1 := hge σ.1 hms0
        have hg1 : p.2 ≤ inner ℝ p.1 σ.2.1 := hge σ.2.1 hms1
        have hg2 : p.2 ≤ inner ℝ p.1 σ.2.2 := hge σ.2.2 hms2
        have hCent_exp : inner ℝ p.1 (triCentroid σ) =
            (1 / 3 : ℝ) * (inner ℝ p.1 σ.1 + inner ℝ p.1 σ.2.1 + inner ℝ p.1 σ.2.2) := by
          dsimp only [triCentroid]
          rw [inner_smul_right, inner_add_right, inner_add_right]
        have hl0 : inner ℝ p.1 σ.1 ≤ p.2 := by linarith
        have hl1 : inner ℝ p.1 σ.2.1 ≤ p.2 := by linarith
        have hl2 : inner ℝ p.1 σ.2.2 ≤ p.2 := by linarith
        refine convexHull_min ?_ (hHalfConv p.1 p.2) hy
        rintro w (rfl | rfl | rfl)
        · exact hl0
        · exact hl1
        · exact hl2

  
  have hAffIndepFirst : ∀ {p₀ p₁ p₂ : R3} {d₀ d₁ d₂ : ℝ},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      d₀ + d₁ + d₂ = 0 →
      d₀ • p₀ + d₁ • p₁ + d₂ • p₂ = 0 →
      d₀ = 0 := by
    intro p₀ p₁ p₂ d₀ d₁ d₂ hnc hsum hcomb
    by_contra hd₀
    let r : ℝ := -d₁ / d₀
    have hp₀_eq : p₀ = r • (p₁ - p₂) + p₂ := by
      have hc0 := congrArg (fun w : R3 => w 0) hcomb
      have hc1 := congrArg (fun w : R3 => w 1) hcomb
      have hc2 := congrArg (fun w : R3 => w 2) hcomb
      simp only [hAddC, hSmulC, hZeroC] at hc0 hc1 hc2
      refine hExtR3 ?_ ?_ ?_
      · simp only [hAddC, hSubC, hSmulC]; dsimp only [r]; field_simp
        linear_combination hc0 - p₂ 0 * hsum
      · simp only [hAddC, hSubC, hSmulC]; dsimp only [r]; field_simp
        linear_combination hc1 - p₂ 1 * hsum
      · simp only [hAddC, hSubC, hSmulC]; dsimp only [r]; field_simp
        linear_combination hc2 - p₂ 2 * hsum
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₂, p₁ - p₂, ?_⟩
    rintro w (rfl | rfl | rfl)
    · exact ⟨r, by rw [vadd_eq_add]; exact hp₀_eq⟩
    · refine ⟨1, ?_⟩; rw [vadd_eq_add]; ext i; simp only [hAddC, hSubC, hSmulC]; ring
    · exact ⟨0, by simp⟩

  have hCoverRimTri : ∀ τ ∈ T_rim,
      annTriSet (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2) ⊆ annSurfCarrier S_band := by
    intro τ hτ
    let τ_hat : AnnTri3 := (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2)
    obtain ⟨hImg_τ, hNonCol_hat⟩ := hRimPush τ hτ
    obtain ⟨_, hHalf_hat, hStrict_hat, _⟩ := hFiveHalfspaces τ_hat hNonCol_hat
    obtain ⟨t_rim, ht_rim, hSub_τ_t⟩ := hRim_tri_S τ hτ
    rw [hImg_τ] at hSub_τ_t
    have hNonCol_t : ¬ Collinear ℝ ({t_rim.1, t_rim.2.1, t_rim.2.2} : Set R3) :=
      hOri_S.2.2.1 t_rim ht_rim
    obtain ⟨hDt_pos, hHalf_t, _, _⟩ := hFiveHalfspaces t_rim hNonCol_t
    have hStrictCover : ∀ α₀ α₁ α₂ : ℝ,
        0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
        α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2 ∈ annSurfCarrier S_band := by
      intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum_α
      let y : R3 := α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2
      have hy_hat : y ∈ annTriSet τ_hat :=
        (hTriBary τ_hat y).mpr ⟨α₀, α₁, α₂, le_of_lt hα₀, le_of_lt hα₁, le_of_lt hα₂, hsum_α, rfl⟩
      have hy_S₁ : y ∈ annSurfCarrier S₁ := by
        rw [hCar_S₁]
        exact ⟨t_rim, ht_rim, hSub_τ_t hy_hat⟩
      rcases hy_S₁ with ⟨σ, hσ_S₁, hy_σ⟩
      obtain ⟨t_σ, ht_σ, hSub_σ⟩ := hSub_S₁ σ hσ_S₁
      have hy_inter : y ∈ convexHull ℝ
          (({t_rim.1, t_rim.2.1, t_rim.2.2} : Set R3) ∩ ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3)) := by
        rw [← hOri_S.2.2.2.1 t_rim ht_rim t_σ ht_σ]
        exact ⟨hSub_τ_t hy_hat, hSub_σ hy_σ⟩
      obtain ⟨ha0_hat, ha1_hat, ha2_hat⟩ := hTriVertsMem τ_hat
      have hVertexMustMem : ∀ (p₀ p₁ p₂ : R3),
          ({p₀, p₁, p₂} : Set R3) = {t_rim.1, t_rim.2.1, t_rim.2.2} →
          p₀ ∈ ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3) := by
        intro p₀ p₁ p₂ hPermSet
        have hnc_p : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := by rwa [hPermSet]
        have hEqTri_p : annTriSet (p₀, p₁, p₂) = annTriSet t_rim := by
          simp only [annTriSet, hPermSet]
        have ha0_p : τ_hat.1 ∈ annTriSet (p₀, p₁, p₂) := by
          rw [hEqTri_p]; exact hSub_τ_t ha0_hat
        have ha1_p : τ_hat.2.1 ∈ annTriSet (p₀, p₁, p₂) := by
          rw [hEqTri_p]; exact hSub_τ_t ha1_hat
        have ha2_p : τ_hat.2.2 ∈ annTriSet (p₀, p₁, p₂) := by
          rw [hEqTri_p]; exact hSub_τ_t ha2_hat
        obtain ⟨b₀₀, b₀₁, b₀₂, hb₀₀, _, _, hsum_b₀, ha₀_eq⟩ :=
          (hTriBary (p₀, p₁, p₂) τ_hat.1).mp ha0_p
        obtain ⟨b₁₀, b₁₁, b₁₂, hb₁₀, _, _, hsum_b₁, ha₁_eq⟩ :=
          (hTriBary (p₀, p₁, p₂) τ_hat.2.1).mp ha1_p
        obtain ⟨b₂₀, b₂₁, b₂₂, hb₂₀, _, _, hsum_b₂, ha₂_eq⟩ :=
          (hTriBary (p₀, p₁, p₂) τ_hat.2.2).mp ha2_p
        by_contra hp₀_not
        have hInterSub : ({t_rim.1, t_rim.2.1, t_rim.2.2} : Set R3) ∩
            ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3) ⊆ ({p₁, p₁, p₂} : Set R3) := by
          intro w ⟨hw_q, hw_σ⟩
          rw [← hPermSet] at hw_q
          rcases hw_q with rfl | rfl | rfl
          · exact False.elim (hp₀_not hw_σ)
          · simp
          · simp
        have hy_deg_mem : y ∈ annTriSet (p₁, p₁, p₂) :=
          convexHull_mono hInterSub hy_inter
        obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum_μ, hy_deg⟩ :=
          (hTriBary (p₁, p₁, p₂) y).mp hy_deg_mem
        let d₀ : ℝ := α₀ * b₀₀ + α₁ * b₁₀ + α₂ * b₂₀
        let d₁ : ℝ := α₀ * b₀₁ + α₁ * b₁₁ + α₂ * b₂₁ - (μ₀ + μ₁)
        let d₂ : ℝ := α₀ * b₀₂ + α₁ * b₁₂ + α₂ * b₂₂ - μ₂
        have hd_sum : d₀ + d₁ + d₂ = 0 := by
          dsimp only [d₀, d₁, d₂]; nlinarith
        have hd_comb : d₀ • p₀ + d₁ • p₁ + d₂ • p₂ = 0 := by
          ext i
          have hy_zero : (α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2) i -
              (μ₀ • p₁ + μ₁ • p₁ + μ₂ • p₂) i = 0 := by
            have hy_eq_deg : (α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2 : R3) =
                μ₀ • p₁ + μ₁ • p₁ + μ₂ • p₂ := hy_deg
            rw [hy_eq_deg, sub_self]
          rw [ha₀_eq, ha₁_eq, ha₂_eq] at hy_zero
          dsimp only [d₀, d₁, d₂] at hy_zero ⊢
          simp only [hAddC, hSmulC, hZeroC] at hy_zero ⊢
          linarith
        have hd₀_zero : d₀ = 0 := hAffIndepFirst hnc_p hd_sum hd_comb
        have hb0_z : b₀₀ = 0 := by dsimp only [d₀] at hd₀_zero; nlinarith
        have hb1_z : b₁₀ = 0 := by dsimp only [d₀] at hd₀_zero; nlinarith
        have hb2_z : b₂₀ = 0 := by dsimp only [d₀] at hd₀_zero; nlinarith
        dsimp only [τ_hat] at ha₀_eq ha₁_eq ha₂_eq
        apply hNonCol_hat
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨p₂, p₁ - p₂, ?_⟩
        rintro w (rfl | rfl | rfl)
        · refine ⟨b₀₁, ?_⟩
          have hb02_eq : b₀₂ = 1 - b₀₁ := by linarith
          rw [ha₀_eq, hb0_z, hb02_eq, vadd_eq_add]
          ext i; simp only [hAddC, hSubC, hSmulC]; ring
        · refine ⟨b₁₁, ?_⟩
          have hb12_eq : b₁₂ = 1 - b₁₁ := by linarith
          rw [ha₁_eq, hb1_z, hb12_eq, vadd_eq_add]
          ext i; simp only [hAddC, hSubC, hSmulC]; ring
        · refine ⟨b₂₁, ?_⟩
          have hb22_eq : b₂₂ = 1 - b₂₁ := by linarith
          rw [ha₂_eq, hb2_z, hb22_eq, vadd_eq_add]
          ext i; simp only [hAddC, hSubC, hSmulC]; ring
      have hq0_in : t_rim.1 ∈ ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3) :=
        hVertexMustMem t_rim.1 t_rim.2.1 t_rim.2.2 rfl
      have hq1_in : t_rim.2.1 ∈ ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3) :=
        hVertexMustMem t_rim.2.1 t_rim.1 t_rim.2.2
          (by ext w; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
      have hq2_in : t_rim.2.2 ∈ ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3) :=
        hVertexMustMem t_rim.2.2 t_rim.1 t_rim.2.1
          (by ext w; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
      obtain ⟨hq01, hq12, hq20⟩ := hNonColVertsNe hNonCol_t
      have hThreeSetEq : ∀ {q₀ q₁ q₂ s₀ s₁ s₂ : R3},
          q₀ ≠ q₁ → q₁ ≠ q₂ → q₂ ≠ q₀ →
          q₀ ∈ ({s₀, s₁, s₂} : Set R3) →
          q₁ ∈ ({s₀, s₁, s₂} : Set R3) →
          q₂ ∈ ({s₀, s₁, s₂} : Set R3) →
          ({s₀, s₁, s₂} : Set R3) = {q₀, q₁, q₂} := by
        intro q₀ q₁ q₂ s₀ s₁ s₂ h01 h12 h20 hq0 hq1 hq2
        apply Set.Subset.antisymm
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq0 hq1 hq2 hw ⊢
          rcases hq0 with e0 | e0 | e0 <;>
            rcases hq1 with e1 | e1 | e1 <;>
            rcases hq2 with e2 | e2 | e2
          all_goals
            try exact False.elim (h01 (e0.trans e1.symm))
            try exact False.elim (h12 (e1.trans e2.symm))
            try exact False.elim (h20 (e2.trans e0.symm))
          · rcases hw with rfl | rfl | rfl
            · exact Or.inl e0.symm
            · exact Or.inr (Or.inl e1.symm)
            · exact Or.inr (Or.inr e2.symm)
          · rcases hw with rfl | rfl | rfl
            · exact Or.inl e0.symm
            · exact Or.inr (Or.inr e2.symm)
            · exact Or.inr (Or.inl e1.symm)
          · rcases hw with rfl | rfl | rfl
            · exact Or.inr (Or.inl e1.symm)
            · exact Or.inl e0.symm
            · exact Or.inr (Or.inr e2.symm)
          · rcases hw with rfl | rfl | rfl
            · exact Or.inr (Or.inr e2.symm)
            · exact Or.inl e0.symm
            · exact Or.inr (Or.inl e1.symm)
          · rcases hw with rfl | rfl | rfl
            · exact Or.inr (Or.inl e1.symm)
            · exact Or.inr (Or.inr e2.symm)
            · exact Or.inl e0.symm
          · rcases hw with rfl | rfl | rfl
            · exact Or.inr (Or.inr e2.symm)
            · exact Or.inr (Or.inl e1.symm)
            · exact Or.inl e0.symm
        · rintro w (rfl | rfl | rfl)
          · exact hq0
          · exact hq1
          · exact hq2
      have hSetEq_σ : ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3) = {t_rim.1, t_rim.2.1, t_rim.2.2} :=
        hThreeSetEq hq01 hq12 hq20 hq0_in hq1_in hq2_in
      have hTriEq_σ : annTriSet t_σ = annTriSet t_rim := by
        simp only [annTriSet, hSetEq_σ]
      let c_σ : R3 := triCentroid σ
      have hc_σ_mem : c_σ ∈ annTriSet σ := hCentroidMem σ
      have hc_σ_trim : c_σ ∈ annTriSet t_rim := by
        rw [← hTriEq_σ]; exact hSub_σ hc_σ_mem
      let n_t : R3 := crossR3 (t_rim.2.1 - t_rim.1) (t_rim.2.2 - t_rim.1)
      let D_t : ℝ := inner ℝ n_t n_t
      have hPlane_t : ∀ z ∈ annTriSet t_rim, inner ℝ n_t z = inner ℝ n_t t_rim.1 := by
        intro z hz
        have h1 : inner ℝ n_t z ≤ inner ℝ n_t t_rim.1 :=
          (hHalf_t z).mp hz (n_t, inner ℝ n_t t_rim.1)
            (by dsimp only [triHalfspaces, n_t]; exact List.mem_cons_self)
        have h2 : inner ℝ (-n_t) z ≤ inner ℝ (-n_t) t_rim.1 :=
          (hHalf_t z).mp hz (-n_t, inner ℝ (-n_t) t_rim.1)
            (by dsimp only [triHalfspaces, n_t]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [inner_neg_left, inner_neg_left] at h2
        linarith
      let u_h : R3 := τ_hat.2.1 - τ_hat.1
      let v_h : R3 := τ_hat.2.2 - τ_hat.1
      let n_h : R3 := crossR3 u_h v_h
      have hnt_u : inner ℝ n_t u_h = 0 := by
        dsimp only [u_h]
        rw [inner_sub_right, hPlane_t τ_hat.2.1 (hSub_τ_t ha1_hat),
            hPlane_t τ_hat.1 (hSub_τ_t ha0_hat), sub_self]
      have hnt_v : inner ℝ n_t v_h = 0 := by
        dsimp only [v_h]
        rw [inner_sub_right, hPlane_t τ_hat.2.2 (hSub_τ_t ha2_hat),
            hPlane_t τ_hat.1 (hSub_τ_t ha0_hat), sub_self]
      have hnt_c : inner ℝ n_t (c_σ - τ_hat.1) = 0 := by
        rw [inner_sub_right, hPlane_t c_σ hc_σ_trim,
            hPlane_t τ_hat.1 (hSub_τ_t ha0_hat), sub_self]
      have hParId : D_t • n_h - (inner ℝ n_t n_h) • n_t =
          (inner ℝ n_t u_h) • crossR3 n_t v_h - (inner ℝ n_t v_h) • crossR3 n_t u_h := by
        refine hExtR3 ?_ ?_ ?_ <;>
          { dsimp only [D_t, n_h]
            simp only [hSubC, hSmulC, hInnerR3, hCross0, hCross1, hCross2]
            ring }
      rw [hnt_u, hnt_v, zero_smul, zero_smul, sub_self] at hParId
      have hParEq : D_t • n_h = (inner ℝ n_t n_h) • n_t := sub_eq_zero.mp hParId
      have hnh_c : inner ℝ n_h (c_σ - τ_hat.1) = 0 := by
        have hmul : D_t * inner ℝ n_h (c_σ - τ_hat.1) = 0 := by
          calc D_t * inner ℝ n_h (c_σ - τ_hat.1)
              = inner ℝ (D_t • n_h) (c_σ - τ_hat.1) := by rw [inner_smul_left]; simp
            _ = inner ℝ ((inner ℝ n_t n_h) • n_t) (c_σ - τ_hat.1) := by rw [hParEq]
            _ = inner ℝ n_t n_h * inner ℝ n_t (c_σ - τ_hat.1) := by rw [inner_smul_left]; simp
            _ = 0 := by rw [hnt_c, mul_zero]
        have hDt_pos' : 0 < D_t := hDt_pos
        nlinarith
      have hnh_eq : inner ℝ n_h c_σ = inner ℝ n_h τ_hat.1 := by
        rw [inner_sub_right] at hnh_c; linarith
      have hc_σ_hat : c_σ ∈ annTriSet τ_hat := by
        rw [hHalf_hat]
        intro p hp
        have hp_seam : p ∈ planes_seam :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨τ, hτ, hp⟩)
        rcases List.mem_cons.mp hp with rfl | hp1
        · change inner ℝ n_h c_σ ≤ inner ℝ n_h τ_hat.1
          linarith
        · rcases List.mem_cons.mp hp1 with rfl | hp_drop
          · change inner ℝ (-n_h) c_σ ≤ inner ℝ (-n_h) τ_hat.1
            rw [inner_neg_left, inner_neg_left]; linarith
          · have hy_lt : inner ℝ p.1 y < p.2 :=
              hStrict_hat α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum_α p hp_drop
            rcases hSign_S₁ σ hσ_S₁ p hp_seam with hle | hge
            · exact hle c_σ hc_σ_mem
            · exfalso; linarith [hge y hy_σ]
      have hc_σ_rim : c_σ ∈ E_Δ '' sreCubeRimSet := by
        rw [← hImg_τ] at hc_σ_hat
        rcases hc_σ_hat with ⟨x, hx, hx_eq⟩
        refine ⟨x, ?_, hx_eq⟩
        rw [← hCar_rim]
        exact ⟨τ, hτ, hx⟩
      have hσ_band : σ ∈ S_band := by
        exact List.mem_filter.mpr ⟨hσ_S₁, by simpa only [p_rim, decide_eq_true_eq] using hc_σ_rim⟩
      exact ⟨σ, hσ_band, hy_σ⟩
    
    have hClosed_band : IsClosed (annSurfCarrier S_band) :=
      (hCarrierCompact S_band).isClosed
    intro z hz
    obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, hlam₂, hsum_lam, hz_eq⟩ :=
      (hTriBary τ_hat z).mp hz
    rw [← hClosed_band.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let g : R3 := (1 / 3 : ℝ) • τ_hat.1 + (1 / 3 : ℝ) • τ_hat.2.1 + (1 / 3 : ℝ) • τ_hat.2.2
    have hden_pos : 0 < 2 * (‖g - z‖ + 1) := by
      linarith [norm_nonneg (g - z)]
    let θ : ℝ := min (1 / 2) (ε / (2 * (‖g - z‖ + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε hden_pos)
    have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
    have hθ_eps : θ ≤ ε / (2 * (‖g - z‖ + 1)) := min_le_right _ _
    let α₀ : ℝ := (1 - θ) * lam₀ + θ / 3
    let α₁ : ℝ := (1 - θ) * lam₁ + θ / 3
    let α₂ : ℝ := (1 - θ) * lam₂ + θ / 3
    have hα₀ : 0 < α₀ := by dsimp only [α₀]; nlinarith
    have hα₁ : 0 < α₁ := by dsimp only [α₁]; nlinarith
    have hα₂ : 0 < α₂ := by dsimp only [α₂]; nlinarith
    have hsum_α : α₀ + α₁ + α₂ = 1 := by dsimp only [α₀, α₁, α₂]; nlinarith
    let y_θ : R3 := α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2
    refine ⟨y_θ, hStrictCover α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum_α, ?_⟩
    have hyz_eq : y_θ - z = θ • (g - z) := by
      dsimp only [y_θ, g, α₀, α₁, α₂]
      rw [hz_eq]
      ext i
      simp only [hAddC, hSubC, hSmulC]
      ring
    rw [dist_eq_norm, norm_sub_rev, hyz_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos hθ_pos]
    have hmul_le : θ * (2 * (‖g - z‖ + 1)) ≤ ε :=
      (le_div_iff₀ hden_pos).mp hθ_eps
    nlinarith [norm_nonneg (g - z)]

  
  have hSub_band_rim : ∀ σ ∈ S_band, ∃ τ ∈ T_rim, annTriSet σ ⊆ E_Δ '' annTriSet τ := by
    intro σ hσ
    obtain ⟨hσ_S₁, hp_true⟩ := List.mem_filter.mp hσ
    have hc_rim : triCentroid σ ∈ E_Δ '' sreCubeRimSet := by
      simpa only [p_rim, decide_eq_true_eq] using hp_true
    rw [← hCar_rim] at hc_rim
    rcases hc_rim with ⟨x, ⟨τ, hτ, hx_τ⟩, hEx⟩
    obtain ⟨hImg_τ, hNonCol_hat⟩ := hRimPush τ hτ
    let τ_hat : AnnTri3 := (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2)
    have hc_hat : triCentroid σ ∈ annTriSet τ_hat := by
      rw [← hImg_τ]
      exact ⟨x, hx_τ, hEx⟩
    have hSign_hat : ∀ p ∈ triHalfspaces τ_hat,
        (∀ y ∈ annTriSet σ, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet σ, p.2 ≤ inner ℝ p.1 y) := by
      intro p hp
      exact hSign_S₁ σ hσ_S₁ p (List.mem_append_left _ (List.mem_flatMap.mpr ⟨τ, hτ, hp⟩))
    refine ⟨τ, hτ, ?_⟩
    rw [hImg_τ]
    exact (hFiveHalfspaces τ_hat hNonCol_hat).2.2.2 σ hSign_hat hc_hat

  have hCar_band_eq : annSurfCarrier S_band = E_Δ '' sreCubeRimSet := by
    apply Set.Subset.antisymm
    · rintro z ⟨σ, hσ, hz_σ⟩
      obtain ⟨τ, hτ, hSub_στ⟩ := hSub_band_rim σ hσ
      rcases hSub_στ hz_σ with ⟨x, hx_τ, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [← hCar_rim]
      exact ⟨τ, hτ, hx_τ⟩
    · rintro z ⟨x, hx_rim, rfl⟩
      rw [← hCar_rim] at hx_rim
      rcases hx_rim with ⟨τ, hτ, hx_τ⟩
      have hz_hat : E_Δ x ∈ annTriSet (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2) := by
        rw [← (hRimPush τ hτ).1]
        exact ⟨x, hx_τ, rfl⟩
      exact hCoverRimTri τ hτ hz_hat

  have hSub_Srem : annSurfCarrier S_rem ⊆ annSurfCarrier S := by
    rintro z ⟨σ, hσ, hz_σ⟩
    rw [← hCar_S₁]
    exact ⟨σ, List.mem_of_mem_filter hσ, hz_σ⟩

  have hCar_pre_split :
      annSurfCarrier (S ++ K_ext) = annSurfCarrier (S_rem ++ K_ext₁) ∪ E_Δ '' sreCubeRimSet := by
    rw [← hCar_K₁, hCar_split_K₁, hCar_band_eq, Set.union_comm]

  have hPin_verts : ∀ u ∈ V_pin,
      u ∈ sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) → E_Δ u ∈ annSurfVerts S_band := by
    intro u hu_pin hu_cap
    have hu_rim : u ∈ sreCubeRimSet := by
      rcases hu_cap with hu1 | hum1
      · exact ⟨hu1.1, hu1.2.1⟩
      · exact ⟨hum1.1, hum1.2.1⟩
    have hEu_band : E_Δ u ∈ annSurfCarrier S_band := by
      rw [hCar_band_eq]
      exact ⟨u, hu_rim, rfl⟩
    refine hCoordPin (E_Δ u) hEu_band ?_
    intro σ hσ p hp
    have hσ_S₁ : σ ∈ S₁ := List.mem_of_mem_filter hσ
    exact hSign_S₁ σ hσ_S₁ p
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu_pin, hp⟩))

  exact ⟨S_band, S_rem, K_ext₁, K₁,
    hOri_K₁, hCar_K₁, hBdry_K₁, hChi_K₁, hPerm_K₁,
    hCar_Kext₁, hSub_Srem, hCar_pre_split,
    hNodup_band, hDirNodup_band, hNonCol_band, hNoPillow_band, hConf_band,
    hCar_band_eq, hSub_band_rim, hPin_verts⟩


theorem rim_band_plane_cut_excision_and_zero_chi (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (hFrameZero : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ →
      r₁ < r₂ →
      IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0)
    (E_Δ Λ_rim : R3 → R3)
    (S K_ext T_rim : List AnnTri3)
    (V_pin : List R3)
    (hCont_E : ContinuousOn E_Δ (closedCube3 1))
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hDisj_E_Kext : Disjoint (E_Δ '' closedCube3 1) (annSurfCarrier K_ext))
    (hDisj_S_bdryPre : Disjoint (annSurfCarrier S) (annBdryCarrier (S ++ K_ext)))
    (hInter_E_S : (E_Δ '' closedCube3 1) ∩ annSurfCarrier S = E_Δ '' sreCubeRimSet)
    (hOri_S : IsOrientedTriSurf2 S)
    (hOri_Kext : IsOrientedTriSurf2 K_ext)
    (hOri_pre : IsOrientedTriSurf2 (S ++ K_ext))
    (hOri_rim : IsOrientedTriSurf2 T_rim)
    (hCar_rim : annSurfCarrier T_rim = sreCubeRimSet)
    (hBdry_rim : annBdryCarrier T_rim = sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1))
    (hAff_E_rim : ∀ τ ∈ T_rim, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ))
    (hRim_tri_S : ∀ τ ∈ T_rim, ∃ t ∈ S, E_Δ '' annTriSet τ ⊆ annTriSet t)
    (hBij_Λ : Set.BijOn Λ_rim sreCubeRimSet (planarFrame 0 1 2))
    (hBdry_Λ :
      Λ_rim '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2)
    (hAff_Λ : ∀ τ ∈ T_rim, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Λ_rim B (annTriSet τ)) :
    ∃ (S_rem K_ext₁ : List AnnTri3) (B_ext B_seam_pos B_seam_neg : List (R3 × R3)),
      let K_rem₀ := S_rem ++ K_ext₁
      IsOrientedTriSurf2 K_rem₀ ∧
      annNegTwoChi K_rem₀ = annNegTwoChi (S ++ K_ext) ∧
      annSurfCarrier K_ext₁ = annSurfCarrier K_ext ∧
      annSurfCarrier S_rem ⊆ annSurfCarrier S ∧
      annSurfCarrier (S ++ K_ext) = annSurfCarrier K_rem₀ ∪ E_Δ '' sreCubeRimSet ∧
      annSurfCarrier K_rem₀ ∩ (E_Δ '' sreCubeRimSet) =
        E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) ∧
      (annBdryEdges K_rem₀).Perm (B_ext ++ B_seam_pos ++ B_seam_neg) ∧
      {z : R3 | ∃ e ∈ B_ext, z ∈ segment ℝ e.1 e.2} = annBdryCarrier (S ++ K_ext) ∧
      sreIsCapSeamEdges E_Δ 1 V_pin B_seam_pos ∧
      sreIsCapSeamEdges E_Δ (-1) V_pin B_seam_neg :=
by
  obtain ⟨S_band, S_rem, K_ext₁, K₁,
      hOri_K₁, _hCar_K₁, hBdryCar_K₁, hChi_K₁, hPerm_K₁,
      hCar_Kext₁, hSub_Srem, hCar_split,
      hNodup_band, hDirNodup_band, hNonCol_band, hNoPillow_band, hConf_band,
      hCar_band, hSub_band, hPin_verts⟩ :=
    rim_band_plane_cut_and_centroid_partition hCutPlanes E_Δ S K_ext T_rim V_pin
      hInj_E hOri_S hOri_Kext hOri_pre hOri_rim hCar_rim hAff_E_rim hRim_tri_S
  obtain ⟨hSeg_bdry, hBdryCar_band, hDeg2_band, hZeroChi_imp⟩ :=
    rim_band_planar_frame_unfold_bdry_and_zero_chi hFrameZero E_Δ Λ_rim T_rim S_band
      hInj_E hCar_rim hAff_E_rim hBij_Λ hBdry_Λ hAff_Λ
      hNodup_band hDirNodup_band hNonCol_band hNoPillow_band hConf_band hCar_band hSub_band
  have hDisj_band_bdryK₁ : Disjoint (annSurfCarrier S_band) (annBdryCarrier K₁) := by
    rw [hCar_band, hBdryCar_K₁, Set.disjoint_left]
    intro z hz_rim hz_bdry
    have hRim_sub_S : E_Δ '' sreCubeRimSet ⊆ annSurfCarrier S := by
      rw [← hInter_E_S]
      exact Set.inter_subset_right
    exact Set.disjoint_left.mp hDisj_S_bdryPre (hRim_sub_S hz_rim) hz_bdry
  let K_rem₀ : List AnnTri3 := S_rem ++ K_ext₁
  let B_ext : List (R3 × R3) := annBdryEdges K₁
  obtain ⟨hOri_band, hOri_rem₀, hPerm_bdry₀, hChi_sum, hInter_car₀⟩ :=
    oriented_surf_band_excision_fan_split_and_chi K₁ S_band K_rem₀
      hOri_K₁ hPerm_K₁ hDisj_band_bdryK₁ hDeg2_band
  obtain ⟨B_seam_pos, B_seam_neg, hPerm_seams, hSeam_pos, hSeam_neg⟩ :=
    rim_band_bdry_split_to_cap_seam_edges E_Δ T_rim S_band V_pin
      hInj_E hCar_rim hAff_E_rim hOri_band hSub_band hSeg_bdry hBdryCar_band hPin_verts
  have hChi_band : annNegTwoChi S_band = 0 := hZeroChi_imp hOri_band
  have hChi_rem₀ : annNegTwoChi K_rem₀ = annNegTwoChi (S ++ K_ext) := by
    omega
  have hInter_rem₀_rim :
      annSurfCarrier K_rem₀ ∩ (E_Δ '' sreCubeRimSet) =
        E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) := by
    rw [← hCar_band, hInter_car₀, hBdryCar_band]
  have hPerm_bdry : (annBdryEdges K_rem₀).Perm (B_ext ++ B_seam_pos ++ B_seam_neg) := by
    rw [List.append_assoc]
    exact hPerm_bdry₀.trans (hPerm_seams.append_left B_ext)
  exact ⟨S_rem, K_ext₁, B_ext, B_seam_pos, B_seam_neg,
    hOri_rem₀, hChi_rem₀, hCar_Kext₁, hSub_Srem, hCar_split,
    hInter_rem₀_rim, hPerm_bdry, hBdryCar_K₁, hSeam_pos, hSeam_neg⟩


theorem surface_rim_excision_and_barysubdiv_cap_gluing (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (hFrameZero : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ →
      r₁ < r₂ →
      IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0)
    (W_core : Set R3) (h_tilde_inv E_Δ Λ_rim : R3 → R3) (ℓ₃ : ℝ)
    (S K_ext T_top T_rim T_bot : List AnnTri3)
    (hCont_E : ContinuousOn E_Δ (closedCube3 1))
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hE_in_W : E_Δ '' closedCube3 1 ⊆ W_core)
    (hW_lt_ℓ3 : ∀ z ∈ W_core, |h_tilde_inv z 0| < ℓ₃)
    (hDisj_E_Kext : Disjoint (E_Δ '' closedCube3 1) (annSurfCarrier K_ext))
    (hDisj_E_bdryS : Disjoint (E_Δ '' closedCube3 1) (annBdryCarrier S))
    (hDisj_S_bdryPre : Disjoint (annSurfCarrier S) (annBdryCarrier (S ++ K_ext)))
    (hInter_E_S :
      (E_Δ '' closedCube3 1) ∩ annSurfCarrier S =
        E_Δ '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1})
    (hOri_S : IsOrientedTriSurf2 S)
    (hOri_Kext : IsOrientedTriSurf2 K_ext)
    (hOri_pre : IsOrientedTriSurf2 (S ++ K_ext))
    (hConn_pre : IsPreconnected (annSurfCarrier (S ++ K_ext)))
    (hInter_S_Kext : annSurfCarrier S ∩ annSurfCarrier K_ext = annBdryCarrier S)
    (hClopen_Kext : ∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext →
      IsClosed C → IsClosed (annSurfCarrier K_ext \ C) →
      (C ∩ annBdryCarrier (S ++ K_ext)).Nonempty)
    (hEss_rim : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (cubeRimLoop E_Δ))
    (hNe_top : T_top ≠ [])
    (hNe_bot : T_bot ≠ [])
    (hOri_top : IsOrientedTriSurf2 T_top)
    (hOri_rim : IsOrientedTriSurf2 T_rim)
    (hOri_bot : IsOrientedTriSurf2 T_bot)
    (hConn_top : IsPreconnected (annSurfCarrier T_top))
    (hConn_bot : IsPreconnected (annSurfCarrier T_bot))
    (hCar_top : annSurfCarrier T_top = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 1})
    (hCar_bot : annSurfCarrier T_bot = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = -1})
    (hCar_rim : annSurfCarrier T_rim = {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1})
    (hBdry_top :
      annBdryCarrier T_top = {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = 1})
    (hBdry_bot :
      annBdryCarrier T_bot = {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = -1})
    (hBdry_rim : annBdryCarrier T_rim = annBdryCarrier T_top ∪ annBdryCarrier T_bot)
    (hChi_top : annNegTwoChi T_top = -2)
    (hChi_bot : annNegTwoChi T_bot = -2)
    (hAff_E : ∀ τ ∈ T_top ++ T_rim ++ T_bot, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ))
    (hRim_tri_S : ∀ τ ∈ T_rim, ∃ t ∈ S, E_Δ '' annTriSet τ ⊆ annTriSet t)
    (hBij_Λ :
      Set.BijOn Λ_rim {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} (planarFrame 0 1 2))
    (hBdry_Λ :
      Λ_rim '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2)
    (hAff_Λ : ∀ τ ∈ T_rim, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Λ_rim B (annTriSet τ)) :
    ∃ (K_rem D_pos D_neg : List AnnTri3) (P_pos P_neg : List R3),
      IsTubeSurgeredSplit W_core h_tilde_inv ℓ₃ (S ++ K_ext) S K_rem D_pos D_neg P_pos P_neg :=
by
  have hCar_append : ∀ A B : List AnnTri3,
      annSurfCarrier (A ++ B) = annSurfCarrier A ∪ annSurfCarrier B := by
    intro A B
    ext z
    simp only [annSurfCarrier, List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht | ht, hz⟩
      · exact Or.inl ⟨t, ht, hz⟩
      · exact Or.inr ⟨t, ht, hz⟩
    · rintro (⟨t, ht, hz⟩ | ⟨t, ht, hz⟩)
      · exact ⟨t, Or.inl ht, hz⟩
      · exact ⟨t, Or.inr ht, hz⟩

  have hBdry_sub_Car : ∀ K : List AnnTri3, annBdryCarrier K ⊆ annSurfCarrier K := by
    rintro K z ⟨e, he_bdry, hz_seg⟩
    have he_dir : e ∈ annDirEdges K := (List.mem_filter.mp he_bdry).1
    dsimp only [annDirEdges] at he_dir
    rw [List.mem_flatMap] at he_dir
    rcases he_dir with ⟨t, ht, he_mem⟩
    refine ⟨t, ht, ?_⟩
    have hConv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ annTriSet t := subset_convexHull ℝ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl
    · exact hConv.segment_subset (hSub (by simp)) (hSub (by simp)) hz_seg
    · exact hConv.segment_subset (hSub (by simp)) (hSub (by simp)) hz_seg
    · exact hConv.segment_subset (hSub (by simp)) (hSub (by simp)) hz_seg

  have hClosed_Car : ∀ K : List AnnTri3, IsClosed (annSurfCarrier K) := by
    intro K
    suffices hComp : IsCompact (annSurfCarrier K) from hComp.isClosed
    induction K with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEmpty]
      exact isCompact_empty
    | cons t ts ih =>
      have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hCons]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_cube1 ?_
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
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hComp_rimDom : IsCompact sreCubeRimSet := by
    refine IsCompact.of_isClosed_subset hComp_cube1 ?_ (fun _ hx => hx.1)
    exact hClosed_cube1.inter
      (isClosed_eq ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const)
  have hClosed_RimImg : IsClosed (E_Δ '' sreCubeRimSet) :=
    (hComp_rimDom.image_of_continuousOn (hCont_E.mono fun _ hx => hx.1)).isClosed

  let V_pin : List R3 := annSurfVerts (T_top ++ T_rim ++ T_bot)
  have hPin_top : ∀ u ∈ annSurfVerts T_top, u ∈ sreCubeCapBdry 1 → u ∈ V_pin := by
    intro u hu _
    dsimp only [V_pin, annSurfVerts] at hu ⊢
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hu ⊢
    rcases hu with ⟨τ, hτ, huτ⟩
    exact ⟨τ, by simp [hτ], huτ⟩
  have hPin_bot : ∀ u ∈ annSurfVerts T_bot, u ∈ sreCubeCapBdry (-1) → u ∈ V_pin := by
    intro u hu _
    dsimp only [V_pin, annSurfVerts] at hu ⊢
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hu ⊢
    rcases hu with ⟨τ, hτ, huτ⟩
    exact ⟨τ, by simp [hτ], huτ⟩

  have hAff_top : ∀ τ ∈ T_top, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ) :=
    fun τ hτ => hAff_E τ (by simp [hτ])
  have hAff_rim : ∀ τ ∈ T_rim, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ) :=
    fun τ hτ => hAff_E τ (by simp [hτ])
  have hAff_bot : ∀ τ ∈ T_bot, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ) :=
    fun τ hτ => hAff_E τ (by simp [hτ])
  have hBdry_rim' : annBdryCarrier T_rim = sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) := by
    rw [hBdry_rim, hBdry_top, hBdry_bot]
    rfl

  obtain ⟨S_rem, K_ext₁, B_ext, B_seam_pos, B_seam_neg,
      hOri_rem0, hChi_rem0, hCar_Kext1, hSub_Srem, hCar_pre_split,
      hInter_rem0_rim, hPerm_rem0, hCar_Bext, hSeam_pos, hSeam_neg⟩ :=
    rim_band_plane_cut_excision_and_zero_chi hCutPlanes hFrameZero E_Δ Λ_rim S K_ext T_rim V_pin
      hCont_E hInj_E hDisj_E_Kext hDisj_S_bdryPre hInter_E_S
      hOri_S hOri_Kext hOri_pre hOri_rim hCar_rim hBdry_rim'
      hAff_rim hRim_tri_S hBij_Λ hBdry_Λ hAff_Λ

  obtain ⟨D_pos₁, U_pos, Q_pos,
      hNe_Dpos1, hOri_Dpos1, hConn_Dpos1, hChi_Dpos1, hCar_Dpos1, hBdry_Dpos1,
      hLen_Upos, _hNodup_Upos, hMem_Upos, hSort_Upos, hCorners_Upos, hAff_Upos,
      hQpos_cases, hLen_Qpos, hNodup_Qpos, hBdry_Qpos, hSeam_Qpos⟩ :=
    cap_bdry_one_edge_split_and_cycle_pushforward E_Δ 1 T_top V_pin B_seam_pos
      (Or.inl rfl) hCont_E hInj_E hNe_top hOri_top hConn_top hCar_top hBdry_top hChi_top
      hAff_top hPin_top hSeam_pos

  obtain ⟨D_neg₁, U_neg, Q_neg,
      hNe_Dneg1, hOri_Dneg1, hConn_Dneg1, hChi_Dneg1, hCar_Dneg1, hBdry_Dneg1,
      hLen_Uneg, _hNodup_Uneg, hMem_Uneg, hSort_Uneg, hCorners_Uneg, hAff_Uneg,
      hQneg_cases, hLen_Qneg, hNodup_Qneg, hBdry_Qneg, hSeam_Qneg⟩ :=
    cap_bdry_one_edge_split_and_cycle_pushforward E_Δ (-1) T_bot V_pin B_seam_neg
      (Or.inr rfl) hCont_E hInj_E hNe_bot hOri_bot hConn_bot hCar_bot hBdry_bot hChi_bot
      hAff_bot hPin_bot hSeam_neg

  let K_rem₀ : List AnnTri3 := S_rem ++ K_ext₁

  have hPerm_rem0_Q :
      (annBdryEdges K_rem₀).Perm
        (B_ext ++ compRevCycEdges Q_pos ++ compRevCycEdges Q_neg) :=
    hPerm_rem0.trans (((List.Perm.refl B_ext).append hSeam_Qpos).append hSeam_Qneg)

  have hCapSub_cube : ∀ c₂ : ℝ, E_Δ '' sreCubeCapSet c₂ ⊆ E_Δ '' closedCube3 1 :=
    fun _ => Set.image_mono fun _ hx => hx.1

  have hDisj_Bext_caps :
      Disjoint {z : R3 | ∃ e ∈ B_ext, z ∈ segment ℝ e.1 e.2}
        (annSurfCarrier D_pos₁ ∪ annSurfCarrier D_neg₁) := by
    rw [hCar_Bext, hCar_Dpos1, hCar_Dneg1, Set.disjoint_left]
    intro z hz_bdry hz_caps
    have hz_pre : z ∈ annSurfCarrier S ∪ annSurfCarrier K_ext := by
      rw [← hCar_append]
      exact hBdry_sub_Car (S ++ K_ext) hz_bdry
    have hz_Kext : z ∈ annSurfCarrier K_ext := by
      rcases hz_pre with hzS | hzK
      · exact False.elim (Set.disjoint_left.mp hDisj_S_bdryPre hzS hz_bdry)
      · exact hzK
    have hz_E : z ∈ E_Δ '' closedCube3 1 := by
      rcases hz_caps with hpos | hneg
      · exact hCapSub_cube 1 hpos
      · exact hCapSub_cube (-1) hneg
    exact Set.disjoint_left.mp hDisj_E_Kext hz_E hz_Kext

  have hDisj_caps1 : Disjoint (annSurfCarrier D_pos₁) (annSurfCarrier D_neg₁) := by
    rw [hCar_Dpos1, hCar_Dneg1, Set.disjoint_left]
    rintro _ ⟨x, ⟨hx_c, hx2⟩, rfl⟩ ⟨y, ⟨hy_c, hy2⟩, hEq⟩
    have hxy : x = y := hInj_E hx_c hy_c hEq.symm
    rw [hxy] at hx2
    linarith

  have hInter_Dpos1_rem0 :
      annSurfCarrier D_pos₁ ∩ annSurfCarrier K_rem₀ = annBdryCarrier D_pos₁ := by
    rw [hCar_Dpos1, hBdry_Dpos1]
    ext z
    constructor
    · rintro ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, hz_rem0⟩
      have hz_E : E_Δ x ∈ E_Δ '' closedCube3 1 := ⟨x, hx_c, rfl⟩
      have hz_union : E_Δ x ∈ annSurfCarrier S_rem ∪ annSurfCarrier K_ext₁ := by
        rwa [← hCar_append]
      have hz_S : E_Δ x ∈ annSurfCarrier S := by
        rcases hz_union with hzSr | hzKe
        · exact hSub_Srem hzSr
        · rw [hCar_Kext1] at hzKe
          exact False.elim (Set.disjoint_left.mp hDisj_E_Kext hz_E hzKe)
      have hz_rim : E_Δ x ∈ E_Δ '' sreCubeRimSet := by
        have hmem : E_Δ x ∈ (E_Δ '' closedCube3 1) ∩ annSurfCarrier S := ⟨hz_E, hz_S⟩
        rwa [hInter_E_S] at hmem
      have hz_inter : E_Δ x ∈ annSurfCarrier K_rem₀ ∩ (E_Δ '' sreCubeRimSet) :=
        ⟨hz_rem0, hz_rim⟩
      rw [hInter_rem0_rim] at hz_inter
      rcases hz_inter with ⟨y, hy_bdry, hy_eq⟩
      rcases hy_bdry with hy_top | hy_bot
      · exact ⟨y, hy_top, hy_eq⟩
      · exfalso
        have hyx : y = x := hInj_E hy_bot.1 hx_c hy_eq
        have hy2 : y 2 = -1 := hy_bot.2.2
        rw [hyx] at hy2
        linarith
    · rintro ⟨x, ⟨hx_c, hxm, hx2⟩, rfl⟩
      refine ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, ?_⟩
      have hmem : E_Δ x ∈ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) :=
        ⟨x, Or.inl ⟨hx_c, hxm, hx2⟩, rfl⟩
      rw [← hInter_rem0_rim] at hmem
      exact hmem.1

  have hInter_Dneg1_rem0 :
      annSurfCarrier D_neg₁ ∩ annSurfCarrier K_rem₀ = annBdryCarrier D_neg₁ := by
    rw [hCar_Dneg1, hBdry_Dneg1]
    ext z
    constructor
    · rintro ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, hz_rem0⟩
      have hz_E : E_Δ x ∈ E_Δ '' closedCube3 1 := ⟨x, hx_c, rfl⟩
      have hz_union : E_Δ x ∈ annSurfCarrier S_rem ∪ annSurfCarrier K_ext₁ := by
        rwa [← hCar_append]
      have hz_S : E_Δ x ∈ annSurfCarrier S := by
        rcases hz_union with hzSr | hzKe
        · exact hSub_Srem hzSr
        · rw [hCar_Kext1] at hzKe
          exact False.elim (Set.disjoint_left.mp hDisj_E_Kext hz_E hzKe)
      have hz_rim : E_Δ x ∈ E_Δ '' sreCubeRimSet := by
        have hmem : E_Δ x ∈ (E_Δ '' closedCube3 1) ∩ annSurfCarrier S := ⟨hz_E, hz_S⟩
        rwa [hInter_E_S] at hmem
      have hz_inter : E_Δ x ∈ annSurfCarrier K_rem₀ ∩ (E_Δ '' sreCubeRimSet) :=
        ⟨hz_rem0, hz_rim⟩
      rw [hInter_rem0_rim] at hz_inter
      rcases hz_inter with ⟨y, hy_bdry, hy_eq⟩
      rcases hy_bdry with hy_top | hy_bot
      · exfalso
        have hyx : y = x := hInj_E hy_top.1 hx_c hy_eq
        have hy2 : y 2 = 1 := hy_top.2.2
        rw [hyx] at hy2
        linarith
      · exact ⟨y, hy_bot, hy_eq⟩
    · rintro ⟨x, ⟨hx_c, hxm, hx2⟩, rfl⟩
      refine ⟨⟨x, ⟨hx_c, hx2⟩, rfl⟩, ?_⟩
      have hmem : E_Δ x ∈ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) :=
        ⟨x, Or.inr ⟨hx_c, hxm, hx2⟩, rfl⟩
      rw [← hInter_rem0_rim] at hmem
      exact hmem.1

  obtain ⟨hOri_surg, hOri_rem, hOri_Dpos, hOri_Dneg,
      hChi_surg0, hChi_Dpos, hChi_Dneg, hNe_Dpos, hNe_Dneg,
      hConn_Dpos, hConn_Dneg,
      hLen_Ppos, hNodup_Ppos, hBdry_Ppos,
      hLen_Pneg, hNodup_Pneg, hBdry_Pneg,
      hPerm_rem_surg,
      hCar_rem, hCar_Dpos, hCar_Dneg,
      hBdryCar_Dpos, hBdryCar_Dneg, hBdryCar_surg,
      hDisj_Dpm, hInter_Dpos_rem, hInter_Dneg_rem,
      hVerts_pos, hVerts_neg, hVerts_disj⟩ :=
    barysubdiv_cap_gluing_oriented_surf_and_chi K_rem₀ D_pos₁ D_neg₁ Q_pos Q_neg B_ext
      hOri_rem0 hOri_Dpos1 hOri_Dneg1 hNe_Dpos1 hNe_Dneg1
      hChi_Dpos1 hChi_Dneg1 hConn_Dpos1 hConn_Dneg1
      hLen_Qpos hNodup_Qpos hBdry_Qpos
      hLen_Qneg hNodup_Qneg hBdry_Qneg
      hPerm_rem0_Q hDisj_Bext_caps hDisj_caps1
      hInter_Dpos1_rem0 hInter_Dneg1_rem0

  let K_rem : List AnnTri3 := sreBarySubdivSurf K_rem₀
  let D_pos : List AnnTri3 := sreBarySubdivSurf D_pos₁
  let D_neg : List AnnTri3 := sreBarySubdivSurf D_neg₁
  let P_pos : List R3 := sreMidDoubledCycle Q_pos
  let P_neg : List R3 := sreMidDoubledCycle Q_neg
  let K_surg : List AnnTri3 := K_rem ++ D_pos ++ D_neg

  have hRim_in_S : E_Δ '' sreCubeRimSet ⊆ annSurfCarrier S := by
    change E_Δ '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} ⊆ annSurfCarrier S
    rw [← hInter_E_S]
    exact Set.inter_subset_right

  have hEss_Ppos : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_pos) :=
    square_perim_mid_doubled_loop_essential_transfer E_Δ (annSurfCarrier S) 1 U_pos Q_pos
      (Or.inl rfl) hCont_E hRim_in_S hEss_rim
      hLen_Upos hMem_Upos hSort_Upos hCorners_Upos hAff_Upos hQpos_cases

  have hEss_Pneg : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_neg) :=
    square_perim_mid_doubled_loop_essential_transfer E_Δ (annSurfCarrier S) (-1) U_neg Q_neg
      (Or.inr rfl) hCont_E hRim_in_S hEss_rim
      hLen_Uneg hMem_Uneg hSort_Uneg hCorners_Uneg hAff_Uneg hQneg_cases

  have hCaps_in_E : annSurfCarrier D_pos ∪ annSurfCarrier D_neg ⊆ E_Δ '' closedCube3 1 := by
    rw [hCar_Dpos, hCar_Dneg, hCar_Dpos1, hCar_Dneg1]
    rintro z (hz | hz)
    · exact hCapSub_cube 1 hz
    · exact hCapSub_cube (-1) hz

  refine ⟨K_rem, D_pos, D_neg, P_pos, P_neg,
    hOri_surg, hOri_rem, hOri_Dpos, hOri_Dneg,
    hChi_surg0.trans hChi_rem0, hChi_Dpos, hChi_Dneg,
    hNe_Dpos, hNe_Dneg, hConn_Dpos, hConn_Dneg,
    hLen_Ppos, hNodup_Ppos, hBdry_Ppos,
    hLen_Pneg, hNodup_Pneg, hBdry_Pneg,
    hPerm_rem_surg, hDisj_Dpm, hInter_Dpos_rem, hInter_Dneg_rem,
    hVerts_pos, hVerts_neg, hVerts_disj,
    ?_, ?_, ?_, ?_, hBdryCar_surg.trans hCar_Bext, ?_,
    hEss_Ppos, hEss_Pneg⟩
  · intro C hC_ne hC_sub hClosed_C hClosed_diff
    by_contra hNotNe
    have hPre_eq : annSurfCarrier (S ++ K_ext) =
        annSurfCarrier K_rem ∪ E_Δ '' sreCubeRimSet := by
      rw [hCar_rem]
      exact hCar_pre_split
    have hInter_eq : annSurfCarrier K_rem ∩ (E_Δ '' sreCubeRimSet) =
        annBdryCarrier D_pos ∪ annBdryCarrier D_neg := by
      rw [hCar_rem, hInter_rem0_rim, Set.image_union,
        hBdryCar_Dpos, hBdryCar_Dneg, hBdry_Dpos1, hBdry_Dneg1]
    let V : Set R3 := (annSurfCarrier K_rem \ C) ∪ E_Δ '' sreCubeRimSet
    have hClosed_V : IsClosed V := hClosed_diff.union hClosed_RimImg
    have hSub_UV : annSurfCarrier (S ++ K_ext) ⊆ C ∪ V := by
      intro z hz
      rw [hPre_eq] at hz
      rcases hz with hz_rem | hz_rim
      · by_cases hzC : z ∈ C
        · exact Or.inl hzC
        · exact Or.inr (Or.inl ⟨hz_rem, hzC⟩)
      · exact Or.inr (Or.inr hz_rim)
    have hDisj_UV : Disjoint C V := by
      rw [Set.disjoint_left]
      rintro z hzC (⟨_, hnzC⟩ | hz_rim)
      · exact hnzC hzC
      · have hz_int : z ∈ annSurfCarrier K_rem ∩ (E_Δ '' sreCubeRimSet) :=
          ⟨hC_sub hzC, hz_rim⟩
        rw [hInter_eq] at hz_int
        exact hNotNe ⟨z, hzC, hz_int⟩
    have hSplit_pre :=
      (isPreconnected_iff_subset_of_fully_disjoint_closed (hClosed_Car (S ++ K_ext))).mp
        hConn_pre C V hClosed_C hClosed_V hSub_UV hDisj_UV
    rcases hSplit_pre with hPre_in_C | hPre_in_V
    · let x₀ : R3 := BraidClosure.mkR3 1 (-1) 0
      have hx₀_rim : x₀ ∈ sreCubeRimSet := by
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> simp [x₀, BraidClosure.mkR3]
        · change max (|(1 : ℝ)|) (|(-1 : ℝ)|) = 1
          norm_num
      have hz₀_R : E_Δ x₀ ∈ E_Δ '' sreCubeRimSet := ⟨x₀, hx₀_rim, rfl⟩
      have hz₀_pre : E_Δ x₀ ∈ annSurfCarrier (S ++ K_ext) := by
        rw [hPre_eq]
        exact Or.inr hz₀_R
      exact Set.disjoint_left.mp hDisj_UV (hPre_in_C hz₀_pre) (Or.inr hz₀_R)
    · rcases hC_ne with ⟨z₀, hz₀_C⟩
      have hz₀_pre : z₀ ∈ annSurfCarrier (S ++ K_ext) := by
        rw [hPre_eq]
        exact Or.inl (hC_sub hz₀_C)
      exact Set.disjoint_left.mp hDisj_UV hz₀_C (hPre_in_V hz₀_pre)
  · intro C hC_sub hClosed_C hClosed_diff hDisj_bdry
    have hKext_sub_rem : annSurfCarrier K_ext ⊆ annSurfCarrier K_rem := by
      rw [hCar_rem, ← hCar_Kext1]
      intro z hz
      rw [show annSurfCarrier K_rem₀ = annSurfCarrier S_rem ∪ annSurfCarrier K_ext₁ from
        hCar_append S_rem K_ext₁]
      exact Or.inr hz
    have hRem_sub_union : annSurfCarrier K_rem ⊆ annSurfCarrier S ∪ annSurfCarrier K_ext := by
      rw [hCar_rem, show annSurfCarrier K_rem₀ = annSurfCarrier S_rem ∪ annSurfCarrier K_ext₁ from
        hCar_append S_rem K_ext₁, hCar_Kext1]
      rintro z (hzSr | hzKe)
      · exact Or.inl (hSub_Srem hzSr)
      · exact Or.inr hzKe
    let C_ext : Set R3 := C ∩ annSurfCarrier K_ext
    have hClosed_Cext : IsClosed C_ext := hClosed_C.inter (hClosed_Car K_ext)
    have hDiff_eq :
        annSurfCarrier K_ext \ C_ext =
          (annSurfCarrier K_rem \ C) ∩ annSurfCarrier K_ext := by
      ext y
      simp only [C_ext, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hyK, hny⟩
        exact ⟨⟨hKext_sub_rem hyK, fun hyC => hny ⟨hyC, hyK⟩⟩, hyK⟩
      · rintro ⟨⟨_, hnyC⟩, hyK⟩
        exact ⟨hyK, fun h => hnyC h.1⟩
    have hClosed_Cext_diff : IsClosed (annSurfCarrier K_ext \ C_ext) := by
      rw [hDiff_eq]
      exact hClosed_diff.inter (hClosed_Car K_ext)
    intro z hzC
    rcases hRem_sub_union (hC_sub hzC) with hzS | hzK
    · exact hzS
    · exfalso
      obtain ⟨w, ⟨hwC, _⟩, hwBdry⟩ :=
        hClopen_Kext C_ext ⟨z, hzC, hzK⟩ Set.inter_subset_right hClosed_Cext hClosed_Cext_diff
      exact Set.disjoint_left.mp hDisj_bdry hwC hwBdry
  · intro z hz
    have hz_u : z ∈ (annSurfCarrier K_rem ∪ annSurfCarrier D_pos) ∪ annSurfCarrier D_neg := by
      rwa [show annSurfCarrier K_surg =
          (annSurfCarrier K_rem ∪ annSurfCarrier D_pos) ∪ annSurfCarrier D_neg from by
        dsimp only [K_surg]
        rw [hCar_append, hCar_append]] at hz
    rcases hz_u with (hz_rem | hz_pos) | hz_neg
    · left
      rw [hCar_pre_split, ← hCar_rem]
      exact Or.inl hz_rem
    · exact Or.inr (Or.inl hz_pos)
    · exact Or.inr (Or.inr hz_neg)
  · exact hCaps_in_E.trans hE_in_W
  · ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz_surg, hge⟩
      have hz_not_W : z ∉ W_core := fun hzW => not_lt_of_ge hge (hW_lt_ℓ3 z hzW)
      have hz_not_caps : z ∉ annSurfCarrier D_pos ∪ annSurfCarrier D_neg :=
        fun hzc => hz_not_W (hE_in_W (hCaps_in_E hzc))
      have hz_u : z ∈ (annSurfCarrier K_rem ∪ annSurfCarrier D_pos) ∪ annSurfCarrier D_neg := by
        rwa [show annSurfCarrier K_surg =
            (annSurfCarrier K_rem ∪ annSurfCarrier D_pos) ∪ annSurfCarrier D_neg from by
          dsimp only [K_surg]
          rw [hCar_append, hCar_append]] at hz_surg
      have hz_rem : z ∈ annSurfCarrier K_rem := by
        rcases hz_u with (hzr | hzp) | hzn
        · exact hzr
        · exact False.elim (hz_not_caps (Or.inl hzp))
        · exact False.elim (hz_not_caps (Or.inr hzn))
      refine ⟨?_, hge⟩
      rw [hCar_pre_split, ← hCar_rem]
      exact Or.inl hz_rem
    · rintro ⟨hz_pre, hge⟩
      have hz_not_W : z ∉ W_core := fun hzW => not_lt_of_ge hge (hW_lt_ℓ3 z hzW)
      have hz_not_rim : z ∉ E_Δ '' sreCubeRimSet := by
        rintro ⟨x, hx, rfl⟩
        exact hz_not_W (hE_in_W ⟨x, hx.1, rfl⟩)
      rw [hCar_pre_split, ← hCar_rem] at hz_pre
      have hz_rem : z ∈ annSurfCarrier K_rem := by
        rcases hz_pre with hzr | hzm
        · exact hzr
        · exact False.elim (hz_not_rim hzm)
      refine ⟨?_, hge⟩
      rw [hCar_append, hCar_append]
      exact Or.inl (Or.inl hz_rem)

