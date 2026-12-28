import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_tsl_collar_bdry_charts_and_det_sign : PAOpenAndSubPartitionProp →
    PAOrientedToolkitProp →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      ∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        (plTorusDist (Φ_col p) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col p)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsCollarHalfChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore p ε
              V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg :=
by
  classical
  intro _hPAOpen hTK
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore
    hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    hPA_Φcol _hMaps_Φcol hInv_βout hInv_βin
    hc hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hF_sub_W p hp hp_col ε hε

  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}

  obtain ⟨_, _, _, _, hInt_W,
      hPart_βin, hDet_βin, hPart_βout, hDet_βout, _,
      _, _, _, hOri_Kf, hCarr_Kf, _, _, hTriProps_Kf⟩ := id hTrim

  
  have hr₁_pos : 0 < r₁ := by linarith
  have hrB_eq : csus_rB r₁' δ_col = (1 / 3 : ℝ) * r₁' + (2 / 3 : ℝ) * (39 / 128 + δ_col) := rfl
  have hrC_eq : csus_rC r₂' δ_col = (2 / 3 : ℝ) * (57 / 128 - δ_col) + (1 / 3 : ℝ) * r₂' := rfl
  have hr₁'_lt_rB : r₁' < csus_rB r₁' δ_col := by rw [hrB_eq]; linarith
  have hrB_lt_col : csus_rB r₁' δ_col < 39 / 128 + δ_col := by rw [hrB_eq]; linarith
  have hcol_in_hi : 39 / 128 + δ_col < 5 / 16 := by linarith
  have hcol_out_lo : 7 / 16 < 57 / 128 - δ_col := by linarith
  have hcol_lt_rC : 57 / 128 - δ_col < csus_rC r₂' δ_col := by rw [hrC_eq]; linarith
  have hrC_lt_r₂' : csus_rC r₂' δ_col < r₂' := by rw [hrC_eq]; linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by linarith
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩

  have hPA_βin : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (5 / 16)) β_in := by
    rcases hOri_βin with ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩
  have hPA_βout : IsPiecewiseAffineMapOn (plTorusShell (7 / 16) (1 / 2)) β_out := by
    rcases hOri_βout with ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  have hAff_add : ∀ (A : R3 →ᵃ[ℝ] R3) (x v : R3), A (x + v) = A x + A.linear v := by
    intro A x v
    have hv : x + v = v +ᵥ x := by rw [vadd_eq_add, add_comm]
    rw [hv, AffineMap.map_vadd, vadd_eq_add, add_comm]

  
  have hStep_BoxAndStar :
      ∀ (β : R3 → R3) (r_sh_lo r_sh_hi r_al_lo r_al_hi r_cut : ℝ),
        1 / 4 ≤ r_sh_lo →
        r_sh_lo ≤ r_al_lo →
        r_al_hi ≤ r_sh_hi →
        r_sh_hi ≤ 1 / 2 →
        IsPiecewiseAffineMapOn (plTorusShell r_sh_lo r_sh_hi) β →
        Set.InjOn β (plTorusShell r_sh_lo r_sh_hi) →
        Set.MapsTo β (plTorusShell r_sh_lo r_sh_hi) (V_out \ O_sub) →
        (∀ u ∈ plTorusShell r_sh_lo r_sh_hi, Φ_col (β u) = u) →
        (∀ y : R3, r_al_lo < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < r_al_hi →
          (y ∈ annSurfCarrier K ↔
            y ∈ β '' {u : R3 | u ∈ plTorusShell r_al_lo r_al_hi ∧ 0 ≤ u 0 ∧ u 1 = c})) →
        β (Φ_col p) = p →
        0 ≤ (Φ_col p) 0 →
        (Φ_col p) 1 = c →
        r_al_lo < plTorusDist (Φ_col p) →
        plTorusDist (Φ_col p) < r_al_hi →
        ∃ (U_mod V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3)
          (H_pos H_neg : ℝ × R3 → R3),
          IsOpen U_mod ∧ Φ_col p ∈ U_mod ∧ U_mod ⊆ plTorusShell r_sh_lo r_sh_hi ∧
          V_p = β '' U_mod ∧
          O_pos = β '' {u : R3 | u ∈ U_mod ∧ c < u 1} ∧
          O_neg = β '' {u : R3 | u ∈ U_mod ∧ u 1 < c} ∧
          IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
          IsOpen O_pos ∧ IsOpen O_neg ∧ Disjoint O_pos O_neg ∧
          O_pos ⊆ V_p ∧ O_neg ⊆ V_p ∧
          (∀ y ∈ O_pos, c < (Φ_col y) 1) ∧
          (∀ y ∈ O_neg, (Φ_col y) 1 < c) ∧
          (plTorusDist (Φ_col p) < r_cut → ∀ y ∈ V_p, plTorusDist (Φ_col y) < r_cut) ∧
          (r_cut < plTorusDist (Φ_col p) → ∀ y ∈ V_p, r_cut < plTorusDist (Φ_col y)) ∧
          U_pos = W_core ∩ O_pos ∧ U_neg = W_core ∩ O_neg ∧
          Disjoint U_pos U_neg ∧
          V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg ∧
          y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
          (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
          y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
          (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg) := by
    intro β r_sh_lo r_sh_hi r_al_lo r_al_hi r_cut
      hr_sh_lo hr_lo_al hr_al_hi hr_sh_hi
      hPA_β hInj_β hMaps_β hInv_β hCol_band
      hβ_up hup_0_nonneg hup_1_eq hup_al_lo hup_al_hi
    let u_p : R3 := Φ_col p
    let rad02 : R3 → ℝ := fun u => max (|u 0 - 2|) (|u 2|)
    have hup_lt_half : plTorusDist u_p < 1 / 2 := by linarith
    have hup_0_gt : 3 / 2 < u_p 0 := by
      have h1 : |max (|u_p 0|) (|u_p 1|) - 2| < 1 / 2 :=
        lt_of_le_of_lt (le_max_left _ _) hup_lt_half
      have hm : 3 / 2 < max (|u_p 0|) (|u_p 1|) := by linarith [(abs_lt.mp h1).1]
      have hc1 : |u_p 1| < 1 / 64 := by rw [show u_p 1 = c from hup_1_eq]; exact hc_abs
      rcases lt_max_iff.mp hm with h0 | h1'
      · rw [abs_of_nonneg hup_0_nonneg] at h0; exact h0
      · linarith
    have hEast_dist : ∀ u : R3, |u 0 - u_p 0| < 1 / 8 → |u 1 - c| < 1 / 8 →
        0 < u 0 ∧ plTorusDist u = rad02 u := by
      intro u hu0 hu1
      have hu0_lo : 11 / 8 < u 0 := by linarith [(abs_lt.mp hu0).1]
      have hu1_abs : |u 1| < 9 / 64 := by
        have htri : |u 1| ≤ |u 1 - c| + |c| := by
          have : u 1 = (u 1 - c) + c := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        linarith
      have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [abs_of_pos (by linarith)]
        exact max_eq_left (by linarith)
      refine ⟨by linarith, ?_⟩
      unfold plTorusDist
      rw [hmax01]
    have hup_dist : plTorusDist u_p = rad02 u_p :=
      (hEast_dist u_p (by simp) (by rw [show u_p 1 = c from hup_1_eq]; simp)).2
    have hrad_lip : ∀ (u v : R3) (d : ℝ), |u 0 - v 0| < d → |u 2 - v 2| < d →
        rad02 v - d < rad02 u ∧ rad02 u < rad02 v + d := by
      intro u v d h0 h2
      have h0_hi : |u 0 - 2| < rad02 v + d := by
        have htri : |u 0 - 2| ≤ |v 0 - 2| + |u 0 - v 0| := by
          have : u 0 - 2 = (v 0 - 2) + (u 0 - v 0) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        linarith [le_max_left (|v 0 - 2|) (|v 2|)]
      have h2_hi : |u 2| < rad02 v + d := by
        have htri : |u 2| ≤ |v 2| + |u 2 - v 2| := by
          have : u 2 = v 2 + (u 2 - v 2) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        linarith [le_max_right (|v 0 - 2|) (|v 2|)]
      have h0_lo : |v 0 - 2| - d < rad02 u := by
        have htri : |v 0 - 2| ≤ |u 0 - 2| + |u 0 - v 0| := by
          have : v 0 - 2 = (u 0 - 2) - (u 0 - v 0) := by ring
          conv_lhs => rw [this]
          exact le_trans (abs_sub _ _) (by simp)
        linarith [le_max_left (|u 0 - 2|) (|u 2|)]
      have h2_lo : |v 2| - d < rad02 u := by
        have htri : |v 2| ≤ |u 2| + |u 2 - v 2| := by
          have : v 2 = u 2 - (u 2 - v 2) := by ring
          conv_lhs => rw [this]
          exact le_trans (abs_sub _ _) (by simp)
        linarith [le_max_right (|u 0 - 2|) (|u 2|)]
      refine ⟨?_, max_lt h0_hi h2_hi⟩
      rcases max_choice (|v 0 - 2|) (|v 2|) with hv0 | hv2
      · change max (|v 0 - 2|) (|v 2|) - d < rad02 u; rw [hv0]; exact h0_lo
      · change max (|v 0 - 2|) (|v 2|) - d < rad02 u; rw [hv2]; exact h2_lo

    
    have hComp_sh : IsCompact (plTorusShell r_sh_lo r_sh_hi) := by
      have hCl : IsClosed (plTorusShell r_sh_lo r_sh_hi) :=
        (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hCl ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_hi : plTorusDist x ≤ 1 / 2 := le_trans hx.2 hr_sh_hi
      have h1 : |max (|x 0|) (|x 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hx_hi
      have h2 : |x 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hx_hi
      have hm : max (|x 0|) (|x 1|) ≤ 5 / 2 := by linarith [(abs_le.mp h1).2]
      have hx0 : |x 0| ≤ 5 / 2 := le_trans (le_max_left _ _) hm
      have hx1 : |x 1| ≤ 5 / 2 := le_trans (le_max_right _ _) hm
      have hsq0 : (x 0) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
      have hsq1 : (x 1) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1), sq_abs (x 1)]
      have hsq2 : (x 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 2), sq_abs (x 2)]
      have hnsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnsq
      have hn0 : ‖x.ofLp 0‖ ^ 2 = (x 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have hn1 : ‖x.ofLp 1‖ ^ 2 = (x 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have hn2 : ‖x.ofLp 2‖ ^ 2 = (x 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x]

    
    let δ_al : ℝ := min (1 / 8) (min (rad02 u_p - r_al_lo) (r_al_hi - rad02 u_p))
    have hup_rad_lo : r_al_lo < rad02 u_p := by rwa [← hup_dist]
    have hup_rad_hi : rad02 u_p < r_al_hi := by rwa [← hup_dist]
    have hδ_al_pos : 0 < δ_al :=
      lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    let B_al : Set R3 :=
      {u : R3 | |u 0 - u_p 0| < δ_al ∧ |u 1 - c| < δ_al ∧ |u 2 - u_p 2| < δ_al}
    have hOpen_Bal : IsOpen B_al :=
      (isOpen_lt ((hCont_coord 0).sub continuous_const).abs continuous_const).inter
        ((isOpen_lt ((hCont_coord 1).sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((hCont_coord 2).sub continuous_const).abs continuous_const))
    have hup_in_Bal : u_p ∈ B_al := by
      refine ⟨by simp [hδ_al_pos], ?_, by simp [hδ_al_pos]⟩
      rw [show u_p 1 = c from hup_1_eq, sub_self, abs_zero]
      exact hδ_al_pos
    have hBal_al : ∀ u ∈ B_al,
        0 < u 0 ∧ plTorusDist u = rad02 u ∧
        r_al_lo < plTorusDist u ∧ plTorusDist u < r_al_hi := by
      intro u ⟨h0, h1, h2⟩
      have hle18 : δ_al ≤ 1 / 8 := min_le_left _ _
      have hle_lo : δ_al ≤ rad02 u_p - r_al_lo :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hle_hi : δ_al ≤ r_al_hi - rad02 u_p :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      obtain ⟨hu0_pos, hdist_eq⟩ :=
        hEast_dist u (lt_of_lt_of_le h0 hle18) (lt_of_lt_of_le h1 hle18)
      obtain ⟨hr_lo, hr_hi⟩ := hrad_lip u u_p δ_al h0 h2
      exact ⟨hu0_pos, hdist_eq, by rw [hdist_eq]; linarith, by rw [hdist_eq]; linarith⟩
    have hBal_sub_sh : B_al ⊆ plTorusShell r_sh_lo r_sh_hi := by
      intro u hu
      obtain ⟨_, _, hlo, hhi⟩ := hBal_al u hu
      exact ⟨by linarith, by linarith⟩
    have hContAt_β : ContinuousAt β u_p :=
      hPA_β.1.continuousAt (Filter.mem_of_superset (hOpen_Bal.mem_nhds hup_in_Bal) hBal_sub_sh)
    obtain ⟨δ_ε, hδ_ε_pos, hδ_ε_ball⟩ := Metric.continuousAt_iff.mp hContAt_β ε hε

    
    let g_cut_hi : ℝ := if rad02 u_p < r_cut then r_cut - rad02 u_p else 1
    let g_cut_lo : ℝ := if r_cut < rad02 u_p then rad02 u_p - r_cut else 1
    let g_r1_rad : ℝ := if r₁ < rad02 u_p then rad02 u_p - r₁ else 1
    let g_r1_0 : ℝ := if |u_p 0 - 2| < r₁ then r₁ - |u_p 0 - 2| else 1
    let g_r1_2 : ℝ := if |u_p 2| < r₁ then r₁ - |u_p 2| else 1
    have hg1 : 0 < g_cut_hi := by dsimp only [g_cut_hi]; split_ifs <;> linarith
    have hg2 : 0 < g_cut_lo := by dsimp only [g_cut_lo]; split_ifs <;> linarith
    have hg3 : 0 < g_r1_rad := by dsimp only [g_r1_rad]; split_ifs <;> linarith
    have hg4 : 0 < g_r1_0 := by dsimp only [g_r1_0]; split_ifs <;> linarith
    have hg5 : 0 < g_r1_2 := by dsimp only [g_r1_2]; split_ifs <;> linarith
    let m_guard : ℝ :=
      min δ_al (min δ_ε (min r₁ (min g_cut_hi (min g_cut_lo (min g_r1_rad (min g_r1_0 g_r1_2))))))
    have hm_pos : 0 < m_guard :=
      lt_min hδ_al_pos (lt_min hδ_ε_pos (lt_min hr₁_pos
        (lt_min hg1 (lt_min hg2 (lt_min hg3 (lt_min hg4 hg5))))))
    let δ : ℝ := (1 / 2 : ℝ) * m_guard
    have hδ_box_pos : 0 < δ := by dsimp only [δ]; linarith
    have h2δ_le_m : 2 * δ = m_guard := by dsimp only [δ]; ring
    have hδ_lt_al : δ < δ_al := by linarith [min_le_left δ_al (min δ_ε (min r₁ (min g_cut_hi (min g_cut_lo (min g_r1_rad (min g_r1_0 g_r1_2))))))]
    have h2δ_le_ε : 2 * δ ≤ δ_ε := by
      rw [h2δ_le_m]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_lt_r1 : δ < r₁ := by
      have : m_guard ≤ r₁ :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hδ_lt_gcut_hi : δ < g_cut_hi := by
      have : m_guard ≤ g_cut_hi :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _)))
      linarith
    have hδ_lt_gcut_lo : δ < g_cut_lo := by
      have : m_guard ≤ g_cut_lo :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      linarith
    have hδ_lt_gr1_rad : δ < g_r1_rad := by
      have : m_guard ≤ g_r1_rad :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_left _ _)))))
      linarith
    have hδ_lt_gr1_0 : δ < g_r1_0 := by
      have : m_guard ≤ g_r1_0 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
      linarith
    have hδ_lt_gr1_2 : δ < g_r1_2 := by
      have : m_guard ≤ g_r1_2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
      linarith

    let U_mod : Set R3 :=
      {u : R3 | |u 0 - u_p 0| < δ ∧ |u 1 - c| < δ ∧ |u 2 - u_p 2| < δ}
    let U_mod_pos : Set R3 := {u : R3 | u ∈ U_mod ∧ c < u 1}
    let U_mod_neg : Set R3 := {u : R3 | u ∈ U_mod ∧ u 1 < c}
    have hOpen_Umod : IsOpen U_mod :=
      (isOpen_lt ((hCont_coord 0).sub continuous_const).abs continuous_const).inter
        ((isOpen_lt ((hCont_coord 1).sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((hCont_coord 2).sub continuous_const).abs continuous_const))
    have hOpen_Umod_pos : IsOpen U_mod_pos :=
      hOpen_Umod.inter (isOpen_lt continuous_const (hCont_coord 1))
    have hOpen_Umod_neg : IsOpen U_mod_neg :=
      hOpen_Umod.inter (isOpen_lt (hCont_coord 1) continuous_const)
    have hup_in_Umod : u_p ∈ U_mod := by
      refine ⟨by simp [hδ_box_pos], ?_, by simp [hδ_box_pos]⟩
      rw [show u_p 1 = c from hup_1_eq, sub_self, abs_zero]
      exact hδ_box_pos
    have hUmod_sub_Bal : U_mod ⊆ B_al := fun u ⟨h0, h1, h2⟩ =>
      ⟨lt_trans h0 hδ_lt_al, lt_trans h1 hδ_lt_al, lt_trans h2 hδ_lt_al⟩
    have hUmod_sub_sh : U_mod ⊆ plTorusShell r_sh_lo r_sh_hi :=
      Set.Subset.trans hUmod_sub_Bal hBal_sub_sh
    have hUmod_sub_int : U_mod ⊆ interior (plTorusShell r_sh_lo r_sh_hi) :=
      interior_maximal hUmod_sub_sh hOpen_Umod

    let V_p : Set R3 := β '' U_mod
    let O_pos : Set R3 := β '' U_mod_pos
    let O_neg : Set R3 := β '' U_mod_neg
    let U_pos : Set R3 := W_core ∩ O_pos
    let U_neg : Set R3 := W_core ∩ O_neg

    have hOpen_Vp : IsOpen V_p :=
      hTK.2.2.1 _ U_mod β hComp_sh hPA_β hInj_β hOpen_Umod hUmod_sub_int
    have hOpen_Opos : IsOpen O_pos :=
      hTK.2.2.1 _ U_mod_pos β hComp_sh hPA_β hInj_β hOpen_Umod_pos
        (Set.Subset.trans (fun _ hu => hu.1) hUmod_sub_int)
    have hOpen_Oneg : IsOpen O_neg :=
      hTK.2.2.1 _ U_mod_neg β hComp_sh hPA_β hInj_β hOpen_Umod_neg
        (Set.Subset.trans (fun _ hu => hu.1) hUmod_sub_int)
    have hp_in_Vp : p ∈ V_p := ⟨u_p, hup_in_Umod, hβ_up⟩
    have hVp_sub_ball : V_p ⊆ Metric.ball p ε := by
      rintro _ ⟨u, ⟨h0, h1, h2⟩, rfl⟩
      rw [Metric.mem_ball, ← hβ_up]
      apply hδ_ε_ball
      rw [dist_eq_norm]
      have h1' : |u 1 - u_p 1| < δ := by rwa [show u_p 1 = c from hup_1_eq]
      have hsq0 : (u 0 - u_p 0) ^ 2 < δ ^ 2 := by nlinarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2]
      have hsq1 : (u 1 - u_p 1) ^ 2 < δ ^ 2 := by nlinarith [(abs_lt.mp h1').1, (abs_lt.mp h1').2]
      have hsq2 : (u 2 - u_p 2) ^ 2 < δ ^ 2 := by nlinarith [(abs_lt.mp h2).1, (abs_lt.mp h2).2]
      have hnsq : ‖u - u_p‖ ^ 2 = ∑ i : Fin 3, ‖(u - u_p).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u - u_p)
      rw [Fin.sum_univ_three] at hnsq
      have hn0 : ‖(u - u_p).ofLp 0‖ ^ 2 = (u 0 - u_p 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have hn1 : ‖(u - u_p).ofLp 1‖ ^ 2 = (u 1 - u_p 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have hn2 : ‖(u - u_p).ofLp 2‖ ^ 2 = (u 2 - u_p 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have h2δ_sq : (2 * δ) ^ 2 ≤ δ_ε ^ 2 := by nlinarith
      nlinarith [norm_nonneg (u - u_p)]
    have hOpos_sub_Vp : O_pos ⊆ V_p := Set.image_mono (fun _ hu => hu.1)
    have hOneg_sub_Vp : O_neg ⊆ V_p := Set.image_mono (fun _ hu => hu.1)
    have hOpos_c : ∀ y ∈ O_pos, c < (Φ_col y) 1 := by
      rintro _ ⟨u, ⟨hu_mod, hc_lt⟩, rfl⟩
      rw [hInv_β u (hUmod_sub_sh hu_mod)]
      exact hc_lt
    have hOneg_c : ∀ y ∈ O_neg, (Φ_col y) 1 < c := by
      rintro _ ⟨u, ⟨hu_mod, hlt_c⟩, rfl⟩
      rw [hInv_β u (hUmod_sub_sh hu_mod)]
      exact hlt_c
    have hDisj_O : Disjoint O_pos O_neg := by
      rw [Set.disjoint_left]
      intro y hy_pos hy_neg
      linarith [hOpos_c y hy_pos, hOneg_c y hy_neg]
    have hDisj_U : Disjoint U_pos U_neg :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right hDisj_O
    have hCut_hi : plTorusDist u_p < r_cut → ∀ y ∈ V_p, plTorusDist (Φ_col y) < r_cut := by
      rintro hlt _ ⟨u, hu_mod, rfl⟩
      rw [hInv_β u (hUmod_sub_sh hu_mod)]
      have hup_rad_lt : rad02 u_p < r_cut := by rwa [← hup_dist]
      have hg_eq : g_cut_hi = r_cut - rad02 u_p := by simp only [g_cut_hi, hup_rad_lt, ↓reduceIte]
      have hu_rad := (hBal_al u (hUmod_sub_Bal hu_mod)).2.1
      have hlip := (hrad_lip u u_p δ hu_mod.1 hu_mod.2.2).2
      rw [hu_rad]; linarith
    have hCut_lo : r_cut < plTorusDist u_p → ∀ y ∈ V_p, r_cut < plTorusDist (Φ_col y) := by
      rintro hgt _ ⟨u, hu_mod, rfl⟩
      rw [hInv_β u (hUmod_sub_sh hu_mod)]
      have hup_rad_gt : r_cut < rad02 u_p := by rwa [← hup_dist]
      have hg_eq : g_cut_lo = rad02 u_p - r_cut := by simp only [g_cut_lo, hup_rad_gt, ↓reduceIte]
      have hu_rad := (hBal_al u (hUmod_sub_Bal hu_mod)).2.1
      have hlip := (hrad_lip u u_p δ hu_mod.1 hu_mod.2.2).1
      rw [hu_rad]; linarith

    
    have hPart_Vp : V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg := by
      ext y
      constructor
      · rintro ⟨⟨u, hu_mod, rfl⟩, hy_W, hy_not_F⟩
        obtain ⟨hu0_pos, _, hu_lo, hu_hi⟩ := hBal_al u (hUmod_sub_Bal hu_mod)
        have hΦ : Φ_col (β u) = u := hInv_β u (hUmod_sub_sh hu_mod)
        have hu1_ne : u 1 ≠ c := by
          intro hu1_eq
          apply hy_not_F
          refine ⟨?_, hy_W.2.1, hy_W.2.2⟩
          rw [hCol_band (β u) (by rwa [hΦ]) (by rwa [hΦ])]
          exact ⟨u, ⟨⟨le_of_lt hu_lo, le_of_lt hu_hi⟩, le_of_lt hu0_pos, hu1_eq⟩, rfl⟩
        rcases lt_or_gt_of_ne hu1_ne with hlt | hgt
        · exact Or.inr ⟨hy_W, ⟨u, ⟨hu_mod, hlt⟩, rfl⟩⟩
        · exact Or.inl ⟨hy_W, ⟨u, ⟨hu_mod, hgt⟩, rfl⟩⟩
      · have hSide_sub : ∀ {u : R3}, u ∈ U_mod → u 1 ≠ c → β u ∈ W_core →
            β u ∈ V_p ∩ (W_core \ F_core) := by
          intro u hu_mod hu1_ne hy_W
          obtain ⟨_, _, hu_lo, hu_hi⟩ := hBal_al u (hUmod_sub_Bal hu_mod)
          have hΦ : Φ_col (β u) = u := hInv_β u (hUmod_sub_sh hu_mod)
          refine ⟨⟨u, hu_mod, rfl⟩, hy_W, ?_⟩
          rintro ⟨hy_K, _, _⟩
          rw [hCol_band (β u) (by rwa [hΦ]) (by rwa [hΦ])] at hy_K
          rcases hy_K with ⟨v, ⟨hv_sh, _, hv1⟩, hv_eq⟩
          have hv_sh' : v ∈ plTorusShell r_sh_lo r_sh_hi :=
            ⟨le_trans hr_lo_al hv_sh.1, le_trans hv_sh.2 hr_al_hi⟩
          have huv : v = u := by
            calc v = Φ_col (β v) := (hInv_β v hv_sh').symm
              _ = Φ_col (β u) := by rw [hv_eq]
              _ = u := hΦ
          exact hu1_ne (huv ▸ hv1)
        rintro (⟨hy_W, ⟨u, ⟨hu_mod, hgt⟩, rfl⟩⟩ | ⟨hy_W, ⟨u, ⟨hu_mod, hlt⟩, rfl⟩⟩)
        · exact hSide_sub hu_mod (ne_of_gt hgt) hy_W
        · exact hSide_sub hu_mod (ne_of_lt hlt) hy_W

    
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    have he₁_0 : e₁ 0 = 0 := by simp [e₁, BraidClosure.mkR3]
    have he₁_1 : e₁ 1 = 1 := by simp [e₁, BraidClosure.mkR3]
    have he₁_2 : e₁ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
    have hup_r1 : r₁ ≤ rad02 u_p := by rw [← hup_dist]; exact hp.2.1
    have hup_r2 : rad02 u_p ≤ r₂ := by rw [← hup_dist]; exact hp.2.2

    have hStarContr : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        let U_mod_s : Set R3 := {u : R3 | u ∈ U_mod ∧ 0 < sgn * (u 1 - c)}
        let U_s : Set R3 := W_core ∩ (β '' U_mod_s)
        ∃ (y_s : R3) (H_s : ℝ × R3 → R3),
          y_s ∈ U_s ∧
          ContinuousOn H_s (Set.Icc (0 : ℝ) 1 ×ˢ U_s) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_s, H_s (s, y) ∈ U_s) ∧
          (∀ y ∈ U_s, H_s (0, y) = y ∧ H_s (1, y) = y_s) := by
      intro sgn hsgn U_mod_s U_s
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      let u_star : R3 := u_p + ((δ / 2) * sgn) • e₁
      have hustar_0 : u_star 0 = u_p 0 := by simp [u_star, he₁_0]
      have hustar_1 : u_star 1 = c + (δ / 2) * sgn := by
        simp [u_star, he₁_1, show u_p 1 = c from hup_1_eq]
      have hustar_2 : u_star 2 = u_p 2 := by simp [u_star, he₁_2]
      have hustar_mod_s : u_star ∈ U_mod_s := by
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hustar_0, sub_self, abs_zero]; exact hδ_box_pos
        · rw [hustar_1, add_sub_cancel_left, abs_mul, hsgn_abs, mul_one,
            abs_of_pos (by linarith)]
          linarith
        · rw [hustar_2, sub_self, abs_zero]; exact hδ_box_pos
        · rw [hustar_1, add_sub_cancel_left]
          calc (0 : ℝ) < δ / 2 := by linarith
            _ = (δ / 2) * (sgn * sgn) := by rw [hsgn_sq, mul_one]
            _ = sgn * (δ / 2 * sgn) := by ring
      have hustar_rad : rad02 u_star = rad02 u_p := by
        dsimp only [rad02]; rw [hustar_0, hustar_2]
      let y_s : R3 := β u_star
      let g_s : ℝ × R3 → R3 := fun q => (1 - q.1) • Φ_col q.2 + q.1 • u_star
      let H_s : ℝ × R3 → R3 := fun q => β (g_s q)
      have hys_mem : y_s ∈ U_s := by
        have hush : u_star ∈ plTorusShell r_sh_lo r_sh_hi := hUmod_sub_sh hustar_mod_s.1
        have hdist_st : plTorusDist u_star = rad02 u_star :=
          (hBal_al u_star (hUmod_sub_Bal hustar_mod_s.1)).2.1
        refine ⟨⟨hMaps_β hush, ?_, ?_⟩, ⟨u_star, hustar_mod_s, rfl⟩⟩
        · rw [hInv_β u_star hush, hdist_st, hustar_rad]; exact hup_r1
        · rw [hInv_β u_star hush, hdist_st, hustar_rad]; exact hup_r2
      have hStep_w : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ {y : R3}, y ∈ U_s →
          g_s (s, y) ∈ U_mod_s ∧ r₁ ≤ plTorusDist (g_s (s, y)) ∧
            plTorusDist (g_s (s, y)) ≤ r₂ := by
        rintro s ⟨hs0, hs1⟩ _ ⟨hy_W, ⟨u, ⟨hu_mod, hu_sgn⟩, rfl⟩⟩
        have hs10 : 0 ≤ 1 - s := by linarith
        have hush : u ∈ plTorusShell r_sh_lo r_sh_hi := hUmod_sub_sh hu_mod
        have hΦu : Φ_col (β u) = u := hInv_β u hush
        have hu_dist : plTorusDist u = rad02 u := (hBal_al u (hUmod_sub_Bal hu_mod)).2.1
        have hu_r1 : r₁ ≤ rad02 u := by rw [← hu_dist, ← hΦu]; exact hy_W.2.1
        have hu_r2 : rad02 u ≤ r₂ := by rw [← hu_dist, ← hΦu]; exact hy_W.2.2
        let w : R3 := (1 - s) • u + s • u_star
        have hw_eq : g_s (s, β u) = w := by dsimp only [g_s, w]; rw [hΦu]
        rw [hw_eq]
        have hw0_up : w 0 - u_p 0 = (1 - s) * (u 0 - u_p 0) := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hustar_0]; ring
        have hw2_up : w 2 - u_p 2 = (1 - s) * (u 2 - u_p 2) := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hustar_2]; ring
        have hw1_c : w 1 - c = (1 - s) * (u 1 - c) + s * ((δ / 2) * sgn) := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hustar_1]; ring
        have hw_mod : w ∈ U_mod := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hw0_up, abs_mul, abs_of_nonneg hs10]
            calc (1 - s) * |u 0 - u_p 0| ≤ 1 * |u 0 - u_p 0| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ < δ := by linarith [hu_mod.1]
          · rw [hw1_c]
            have htri : |(1 - s) * (u 1 - c) + s * ((δ / 2) * sgn)| ≤
                (1 - s) * |u 1 - c| + s * (δ / 2) := by
              calc |(1 - s) * (u 1 - c) + s * ((δ / 2) * sgn)|
                  ≤ |(1 - s) * (u 1 - c)| + |s * ((δ / 2) * sgn)| := abs_add_le _ _
                _ = (1 - s) * |u 1 - c| + s * (δ / 2) := by
                    have h1 : |(1 - s) * (u 1 - c)| = (1 - s) * |u 1 - c| := by
                      rw [abs_mul, abs_of_nonneg hs10]
                    have h2 : |s * ((δ / 2) * sgn)| = s * (δ / 2) := by
                      rw [abs_mul, abs_of_nonneg hs0, abs_mul, hsgn_abs, mul_one,
                        abs_of_pos (show (0 : ℝ) < δ / 2 by linarith)]
                    rw [h1, h2]
            rcases eq_or_lt_of_le hs0 with rfl | hs_pos
            · simp only [sub_zero, one_mul, zero_mul, add_zero]
              exact hu_mod.2.1
            · have hle1 : (1 - s) * |u 1 - c| ≤ (1 - s) * δ :=
                mul_le_mul_of_nonneg_left (le_of_lt hu_mod.2.1) hs10
              have hlt2 : s * (δ / 2) < s * δ :=
                mul_lt_mul_of_pos_left (by linarith) hs_pos
              linarith
          · rw [hw2_up, abs_mul, abs_of_nonneg hs10]
            calc (1 - s) * |u 2 - u_p 2| ≤ 1 * |u 2 - u_p 2| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ < δ := by linarith [hu_mod.2.2]
        have hw_sgn : 0 < sgn * (w 1 - c) := by
          rw [hw1_c]
          have hcalc : sgn * ((1 - s) * (u 1 - c) + s * (δ / 2 * sgn)) =
              (1 - s) * (sgn * (u 1 - c)) + s * ((δ / 2) * (sgn * sgn)) := by ring
          rw [hcalc, hsgn_sq, mul_one]
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · linarith
          · have h1 : 0 ≤ (1 - s) * (sgn * (u 1 - c)) :=
              mul_nonneg hs10 (le_of_lt hu_sgn)
            have h2 : 0 < s * (δ / 2) := mul_pos hs_pos (by linarith)
            linarith
        have hw_dist : plTorusDist w = rad02 w :=
          (hBal_al w (hUmod_sub_Bal hw_mod)).2.1
        have hw0_2 : w 0 - 2 = (1 - s) * (u 0 - 2) + s * (u_p 0 - 2) := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hustar_0]; ring
        have hw2_eq : w 2 = (1 - s) * u 2 + s * u_p 2 := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hustar_2]
        have hw_r2 : rad02 w ≤ r₂ := by
          refine max_le ?_ ?_
          · rw [hw0_2]
            calc |(1 - s) * (u 0 - 2) + s * (u_p 0 - 2)|
                ≤ |(1 - s) * (u 0 - 2)| + |s * (u_p 0 - 2)| := abs_add_le _ _
              _ = (1 - s) * |u 0 - 2| + s * |u_p 0 - 2| := by
                  rw [abs_mul, abs_of_nonneg hs10, abs_mul, abs_of_nonneg hs0]
              _ ≤ (1 - s) * r₂ + s * r₂ :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hu_r2) hs10)
                    (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hup_r2) hs0)
              _ = r₂ := by ring
          · rw [hw2_eq]
            calc |(1 - s) * u 2 + s * u_p 2|
                ≤ |(1 - s) * u 2| + |s * u_p 2| := abs_add_le _ _
              _ = (1 - s) * |u 2| + s * |u_p 2| := by
                  rw [abs_mul, abs_of_nonneg hs10, abs_mul, abs_of_nonneg hs0]
              _ ≤ (1 - s) * r₂ + s * r₂ :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hu_r2) hs10)
                    (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hup_r2) hs0)
              _ = r₂ := by ring
        have hw_r1 : r₁ ≤ rad02 w := by
          rcases lt_or_eq_of_le hup_r1 with hgt_r1 | heq_r1
          · have hg_eq : g_r1_rad = rad02 u_p - r₁ := by simp only [g_r1_rad, hgt_r1, ↓reduceIte]
            have hlip := (hrad_lip w u_p δ hw_mod.1 hw_mod.2.2).1
            linarith
          · rcases le_max_iff.mp hu_r1 with hu0_ge | hu2_ge
            · have hup0_le : |u_p 0 - 2| ≤ r₁ := by
                linarith [le_max_left (|u_p 0 - 2|) (|u_p 2|), heq_r1.symm]
              have hup0_eq : |u_p 0 - 2| = r₁ := by
                rcases lt_or_eq_of_le hup0_le with hlt0 | heq0
                · exfalso
                  have hg_eq : g_r1_0 = r₁ - |u_p 0 - 2| := by simp only [g_r1_0, hlt0, ↓reduceIte]
                  have htri : |u 0 - 2| ≤ |u 0 - u_p 0| + |u_p 0 - 2| := by
                    have : u 0 - 2 = (u 0 - u_p 0) + (u_p 0 - 2) := by ring
                    conv_lhs => rw [this]
                    exact abs_add_le _ _
                  linarith [hu_mod.1]
                · exact heq0
              have hw0_ge : r₁ ≤ |w 0 - 2| := by
                rcases eq_or_eq_neg_of_abs_eq hup0_eq with hpos | hneg
                · have hu0_pos' : 0 < u 0 - 2 := by
                    linarith [(abs_lt.mp hu_mod.1).1, hδ_lt_r1]
                  have hu0_val : r₁ ≤ u 0 - 2 := by rwa [abs_of_pos hu0_pos'] at hu0_ge
                  have hw0_val : r₁ ≤ w 0 - 2 := by
                    rw [hw0_2, hpos]
                    calc r₁ = (1 - s) * r₁ + s * r₁ := by ring
                      _ ≤ (1 - s) * (u 0 - 2) + s * r₁ :=
                        add_le_add (mul_le_mul_of_nonneg_left hu0_val hs10) le_rfl
                  exact le_trans hw0_val (le_abs_self _)
                · have hu0_neg' : u 0 - 2 < 0 := by
                    linarith [(abs_lt.mp hu_mod.1).2, hδ_lt_r1]
                  have hu0_val : r₁ ≤ -(u 0 - 2) := by rwa [abs_of_neg hu0_neg'] at hu0_ge
                  have hw0_val : r₁ ≤ -(w 0 - 2) := by
                    rw [hw0_2, hneg]
                    calc r₁ = (1 - s) * r₁ + s * r₁ := by ring
                      _ ≤ (1 - s) * (-(u 0 - 2)) + s * r₁ :=
                        add_le_add (mul_le_mul_of_nonneg_left hu0_val hs10) le_rfl
                      _ = -((1 - s) * (u 0 - 2) + s * (-r₁)) := by ring
                  exact le_trans hw0_val (neg_le_abs _)
              exact le_trans hw0_ge (le_max_left _ _)
            · have hup2_le : |u_p 2| ≤ r₁ := by
                linarith [le_max_right (|u_p 0 - 2|) (|u_p 2|), heq_r1.symm]
              have hup2_eq : |u_p 2| = r₁ := by
                rcases lt_or_eq_of_le hup2_le with hlt2 | heq2
                · exfalso
                  have hg_eq : g_r1_2 = r₁ - |u_p 2| := by simp only [g_r1_2, hlt2, ↓reduceIte]
                  have htri : |u 2| ≤ |u 2 - u_p 2| + |u_p 2| := by
                    have : u 2 = (u 2 - u_p 2) + u_p 2 := by ring
                    conv_lhs => rw [this]
                    exact abs_add_le _ _
                  linarith [hu_mod.2.2]
                · exact heq2
              have hw2_ge : r₁ ≤ |w 2| := by
                rcases eq_or_eq_neg_of_abs_eq hup2_eq with hpos | hneg
                · have hu2_pos' : 0 < u 2 := by
                    linarith [(abs_lt.mp hu_mod.2.2).1, hδ_lt_r1]
                  have hu2_val : r₁ ≤ u 2 := by rwa [abs_of_pos hu2_pos'] at hu2_ge
                  have hw2_val : r₁ ≤ w 2 := by
                    rw [hw2_eq, hpos]
                    calc r₁ = (1 - s) * r₁ + s * r₁ := by ring
                      _ ≤ (1 - s) * u 2 + s * r₁ :=
                        add_le_add (mul_le_mul_of_nonneg_left hu2_val hs10) le_rfl
                  exact le_trans hw2_val (le_abs_self _)
                · have hu2_neg' : u 2 < 0 := by
                    linarith [(abs_lt.mp hu_mod.2.2).2, hδ_lt_r1]
                  have hu2_val : r₁ ≤ -(u 2) := by rwa [abs_of_neg hu2_neg'] at hu2_ge
                  have hw2_val : r₁ ≤ -(w 2) := by
                    rw [hw2_eq, hneg]
                    calc r₁ = (1 - s) * r₁ + s * r₁ := by ring
                      _ ≤ (1 - s) * (-(u 2)) + s * r₁ :=
                        add_le_add (mul_le_mul_of_nonneg_left hu2_val hs10) le_rfl
                      _ = -((1 - s) * u 2 + s * (-r₁)) := by ring
                  exact le_trans hw2_val (neg_le_abs _)
              exact le_trans hw2_ge (le_max_right _ _)
        exact ⟨⟨hw_mod, hw_sgn⟩, by rw [hw_dist]; exact hw_r1, by rw [hw_dist]; exact hw_r2⟩

      have hMaps_Hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_s, H_s (s, y) ∈ U_s := by
        intro s hs y hy
        obtain ⟨hw_mods, hw_r1, hw_r2⟩ := hStep_w hs hy
        have hw_sh : g_s (s, y) ∈ plTorusShell r_sh_lo r_sh_hi := hUmod_sub_sh hw_mods.1
        refine ⟨⟨hMaps_β hw_sh, ?_, ?_⟩, ⟨g_s (s, y), hw_mods, rfl⟩⟩
        · rwa [hInv_β _ hw_sh]
        · rwa [hInv_β _ hw_sh]
      have hCont_Hs : ContinuousOn H_s (Set.Icc (0 : ℝ) 1 ×ˢ U_s) := by
        have hCont_Φsnd : ContinuousOn (fun q : ℝ × R3 => Φ_col q.2)
            (Set.Icc (0 : ℝ) 1 ×ˢ U_s) :=
          hPA_Φcol.1.comp continuousOn_snd (fun q hq => hq.2.1.1)
        have hCont_gs : ContinuousOn g_s (Set.Icc (0 : ℝ) 1 ×ˢ U_s) :=
          ((continuousOn_const.sub continuousOn_fst).smul hCont_Φsnd).add
            (continuousOn_fst.smul continuousOn_const)
        exact hPA_β.1.comp hCont_gs
          (fun q hq => hUmod_sub_sh (hStep_w hq.1 hq.2).1.1)
      have hEnd_Hs : ∀ y ∈ U_s, H_s (0, y) = y ∧ H_s (1, y) = y_s := by
        rintro _ ⟨_, ⟨u, hu_mods, rfl⟩⟩
        have hΦu : Φ_col (β u) = u := hInv_β u (hUmod_sub_sh hu_mods.1)
        refine ⟨?_, ?_⟩
        · dsimp only [H_s, g_s]; rw [hΦu]; simp
        · dsimp only [H_s, g_s, y_s]; simp
      exact ⟨y_s, H_s, hys_mem, hCont_Hs, hMaps_Hs, hEnd_Hs⟩

    obtain ⟨y_pos, H_pos, hy_pos_mem, hCont_Hpos, hMaps_Hpos, hEnd_Hpos⟩ :=
      hStarContr 1 (Or.inl rfl)
    obtain ⟨y_neg, H_neg, hy_neg_mem, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩ :=
      hStarContr (-1) (Or.inr rfl)
    have hEq_Upos : W_core ∩ (β '' {u : R3 | u ∈ U_mod ∧ 0 < (1 : ℝ) * (u 1 - c)}) = U_pos := by
      dsimp only [U_pos, O_pos, U_mod_pos]
      congr 2; ext u; simp only [Set.mem_ofPred_eq, one_mul, sub_pos]
    have hEq_Uneg : W_core ∩ (β '' {u : R3 | u ∈ U_mod ∧ 0 < (-1 : ℝ) * (u 1 - c)}) = U_neg := by
      dsimp only [U_neg, O_neg, U_mod_neg]
      congr 2; ext u; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [hEq_Upos] at hy_pos_mem hCont_Hpos hMaps_Hpos hEnd_Hpos
    rw [hEq_Uneg] at hy_neg_mem hCont_Hneg hMaps_Hneg hEnd_Hneg

    exact ⟨U_mod, V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
      hOpen_Umod, hup_in_Umod, hUmod_sub_sh, rfl, rfl, rfl,
      hOpen_Vp, hp_in_Vp, hVp_sub_ball,
      hOpen_Opos, hOpen_Oneg, hDisj_O, hOpos_sub_Vp, hOneg_sub_Vp,
      hOpos_c, hOneg_c, hCut_hi, hCut_lo,
      rfl, rfl, hDisj_U, hPart_Vp,
      hy_pos_mem, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
      hy_neg_mem, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩

  
  have hStep_RegHalfBall :
      ∀ (r_sh_lo r_sh_hi δ_q : ℝ) (β : R3 → R3) (cells_β : List PolyCell3)
        (G₀ : Set R3) (u_q u₀ u₁ u₂ p₀ p₁ p₂ : R3) (L_τ : R3 →ᵃ[ℝ] R3),
        0 < δ_q →
        IsPolyCellPartition (plTorusShell r_sh_lo r_sh_hi) cells_β →
        (∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3,
          0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β B (polyCellSet H)) →
        IsOpen G₀ →
        u_q ∈ G₀ →
        u_q 1 = c →
        G₀ ⊆ plTorusShell r_sh_lo r_sh_hi →
        u₀ 1 = c → u₁ 1 = c → u₂ 1 = c →
        0 < (u₁ 0 - u₀ 0) * (u₂ 2 - u₀ 2) - (u₁ 2 - u₀ 2) * (u₂ 0 - u₀ 0) →
        L_τ u₀ = p₀ → L_τ u₁ = p₁ → L_τ u₂ = p₂ →
        (∀ u ∈ G₀, u 1 = c → β u = L_τ u) →
        csus_tsl_triNormal σ_ori (p₀, p₁, p₂) ≠ 0 ∧
        ∃ (u_reg : R3) (s_reg : ℝ) (w_pos w_neg : R3),
          u_reg ∈ G₀ ∧ u_reg 1 = c ∧ s_reg ∈ Set.Ioo (0 : ℝ) δ_q ∧
          w_pos ∈ G₀ ∧ c < w_pos 1 ∧
          β w_pos = L_τ u_reg + s_reg • csus_tsl_triNormal σ_ori (p₀, p₁, p₂) ∧
          w_neg ∈ G₀ ∧ w_neg 1 < c ∧
          β w_neg = L_τ u_reg - s_reg • csus_tsl_triNormal σ_ori (p₀, p₁, p₂) := by
    intro r_sh_lo r_sh_hi δ_q β cells_β G₀ u_q u₀ u₁ u₂ p₀ p₁ p₂ L_τ
      hδ_q_pos hPart_β hDet_β hOpen_G₀ hu_q_G₀ hu_q_1 hG₀_sub
      hu₀_1 hu₁_1 hu₂_1 hD₂_pos hL₀ hL₁ hL₂ hEq_slice
    let L_all : List (R3 × ℝ) := cells_β.flatMap id

    
    have hOpen_avoid : ∀ M : List (R3 × ℝ),
        IsOpen {u : R3 | ∀ q ∈ M, (q.1 0 ≠ 0 ∨ q.1 2 ≠ 0) → inner ℝ q.1 u ≠ q.2} := by
      intro M
      induction M with
      | nil =>
        have : {u : R3 | ∀ q ∈ ([] : List (R3 × ℝ)),
            (q.1 0 ≠ 0 ∨ q.1 2 ≠ 0) → inner ℝ q.1 u ≠ q.2} = Set.univ := by
          ext u; simp
        rw [this]; exact isOpen_univ
      | cons q qs ih =>
        have hEq : {u : R3 | ∀ r ∈ q :: qs,
            (r.1 0 ≠ 0 ∨ r.1 2 ≠ 0) → inner ℝ r.1 u ≠ r.2} =
            {u : R3 | (q.1 0 ≠ 0 ∨ q.1 2 ≠ 0) → inner ℝ q.1 u ≠ q.2} ∩
            {u : R3 | ∀ r ∈ qs, (r.1 0 ≠ 0 ∨ r.1 2 ≠ 0) → inner ℝ r.1 u ≠ r.2} := by
          ext u; simp [forall_eq_or_imp]
        rw [hEq]
        refine IsOpen.inter ?_ ih
        by_cases hq : q.1 0 ≠ 0 ∨ q.1 2 ≠ 0
        · have : {u : R3 | (q.1 0 ≠ 0 ∨ q.1 2 ≠ 0) → inner ℝ q.1 u ≠ q.2} =
              {u : R3 | inner ℝ q.1 u ≠ q.2} := by ext u; simp [hq]
          rw [this]
          exact isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
        · have : {u : R3 | (q.1 0 ≠ 0 ∨ q.1 2 ≠ 0) → inner ℝ q.1 u ≠ q.2} = Set.univ := by
            ext u; simp [hq]
          rw [this]; exact isOpen_univ

    have hAvoidWalls : ∀ M : List (R3 × ℝ),
        ∃ u ∈ G₀, u 1 = c ∧ ∀ q ∈ M, (q.1 0 ≠ 0 ∨ q.1 2 ≠ 0) → inner ℝ q.1 u ≠ q.2 := by
      intro M
      induction M with
      | nil => exact ⟨u_q, hu_q_G₀, hu_q_1, by simp⟩
      | cons h L' ih =>
        obtain ⟨u', hu'_G₀, hu'_1, hu'_L'⟩ := ih
        by_cases h_tr : h.1 0 ≠ 0 ∨ h.1 2 ≠ 0
        · by_cases h_hit : inner ℝ h.1 u' = h.2
          · let G' : Set R3 :=
              G₀ ∩ {u : R3 | ∀ q ∈ L', (q.1 0 ≠ 0 ∨ q.1 2 ≠ 0) → inner ℝ q.1 u ≠ q.2}
            have hOpen_G' : IsOpen G' := hOpen_G₀.inter (hOpen_avoid L')
            obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hOpen_G' u' ⟨hu'_G₀, hu'_L'⟩
            let d_h : R3 := BraidClosure.mkR3 (h.1 0) 0 (h.1 2)
            have hdh_0 : d_h 0 = h.1 0 := by simp [d_h, BraidClosure.mkR3]
            have hdh_1 : d_h 1 = 0 := by simp [d_h, BraidClosure.mkR3]
            have hdh_2 : d_h 2 = h.1 2 := by simp [d_h, BraidClosure.mkR3]
            have hsq_pos : 0 < (h.1 0) ^ 2 + (h.1 2) ^ 2 := by
              rcases h_tr with h0 | h2
              · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
              · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
            have hdh_nsq : ‖d_h‖ ^ 2 = (h.1 0) ^ 2 + (h.1 2) ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) d_h, Fin.sum_univ_three]
              have hn0 : ‖d_h.ofLp 0‖ ^ 2 = (d_h 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
              have hn1 : ‖d_h.ofLp 1‖ ^ 2 = (d_h 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
              have hn2 : ‖d_h.ofLp 2‖ ^ 2 = (d_h 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
              rw [hn0, hn1, hn2, hdh_0, hdh_1, hdh_2]; ring
            have hdh_norm_pos : 0 < ‖d_h‖ := by
              have hne : ‖d_h‖ ≠ 0 := by intro hz; rw [hz] at hdh_nsq; linarith
              exact lt_of_le_of_ne (norm_nonneg d_h) hne.symm
            let t_s : ℝ := η / (2 * ‖d_h‖)
            have hts_pos : 0 < t_s := div_pos hη_pos (by linarith)
            let u_new : R3 := u' + t_s • d_h
            have hu_ball : u_new ∈ Metric.ball u' η := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hdiff : u_new - u' = t_s • d_h := by dsimp only [u_new]; abel
              rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hts_pos)]
              have hmul : t_s * ‖d_h‖ = η / 2 := by
                dsimp only [t_s]; field_simp [ne_of_gt hdh_norm_pos]
              linarith
            obtain ⟨hun_G₀, hun_L'⟩ := hη_sub hu_ball
            have hun_1 : u_new 1 = c := by
              simp [u_new, hu'_1, hdh_1]
            have hun_hit : inner ℝ h.1 u_new ≠ h.2 := by
              have hdot : inner ℝ h.1 d_h = (h.1 0) ^ 2 + (h.1 2) ^ 2 := by
                rw [PiLp.inner_apply, Fin.sum_univ_three]
                simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
                change d_h 0 * h.1 0 + d_h 1 * h.1 1 + d_h 2 * h.1 2 = _
                rw [hdh_0, hdh_1, hdh_2]; ring
              have hexp : inner ℝ h.1 u_new = h.2 + t_s * ((h.1 0) ^ 2 + (h.1 2) ^ 2) := by
                dsimp only [u_new]
                rw [inner_add_right, inner_smul_right, h_hit, hdot]
              have hpos_prod : 0 < t_s * ((h.1 0) ^ 2 + (h.1 2) ^ 2) := mul_pos hts_pos hsq_pos
              linarith
            refine ⟨u_new, hun_G₀, hun_1, ?_⟩
            intro q hq hq_tr
            rcases List.mem_cons.mp hq with rfl | hq_mem
            · exact hun_hit
            · exact hun_L' q hq_mem hq_tr
          · refine ⟨u', hu'_G₀, hu'_1, ?_⟩
            intro q hq hq_tr
            rcases List.mem_cons.mp hq with rfl | hq_mem
            · exact h_hit
            · exact hu'_L' q hq_mem hq_tr
        · refine ⟨u', hu'_G₀, hu'_1, ?_⟩
          intro q hq hq_tr
          rcases List.mem_cons.mp hq with rfl | hq_mem
          · exact False.elim (h_tr hq_tr)
          · exact hu'_L' q hq_mem hq_tr

    obtain ⟨u_reg, hureg_G₀, hureg_1, hureg_avoid⟩ := hAvoidWalls L_all

    
    have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [this]; exact isClosed_univ
      | cons h hs ih =>
        have : polyCellSet (h :: hs) =
            {x : R3 | inner ℝ h.1 x ≤ h.2} ∩ polyCellSet hs := by
          ext x; simp [polyCellSet, forall_eq_or_imp]
        rw [this]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

    have hOpen_Wcells : ∀ cs : List PolyCell3,
        IsOpen {w : R3 | ∀ H ∈ cs, u_reg ∉ polyCellSet H → w ∉ polyCellSet H} := by
      intro cs
      induction cs with
      | nil =>
        have : {w : R3 | ∀ H ∈ ([] : List PolyCell3),
            u_reg ∉ polyCellSet H → w ∉ polyCellSet H} = Set.univ := by ext w; simp
        rw [this]; exact isOpen_univ
      | cons H Hs ih =>
        have : {w : R3 | ∀ C ∈ H :: Hs, u_reg ∉ polyCellSet C → w ∉ polyCellSet C} =
            {w : R3 | u_reg ∉ polyCellSet H → w ∉ polyCellSet H} ∩
            {w : R3 | ∀ C ∈ Hs, u_reg ∉ polyCellSet C → w ∉ polyCellSet C} := by
          ext w; simp [forall_eq_or_imp]
        rw [this]
        refine IsOpen.inter ?_ ih
        by_cases huH : u_reg ∈ polyCellSet H
        · have : {w : R3 | u_reg ∉ polyCellSet H → w ∉ polyCellSet H} = Set.univ := by
            ext w; simp [huH]
          rw [this]; exact isOpen_univ
        · have : {w : R3 | u_reg ∉ polyCellSet H → w ∉ polyCellSet H} = (polyCellSet H)ᶜ := by
            ext w; simp [huH]
          rw [this]; exact (hClosed_cell H).isOpen_compl

    have hOpen_Wslack : ∀ M : List (R3 × ℝ),
        IsOpen {w : R3 | ∀ h ∈ M, inner ℝ h.1 u_reg < h.2 → inner ℝ h.1 w < h.2} := by
      intro M
      induction M with
      | nil =>
        have : {w : R3 | ∀ h ∈ ([] : List (R3 × ℝ)),
            inner ℝ h.1 u_reg < h.2 → inner ℝ h.1 w < h.2} = Set.univ := by ext w; simp
        rw [this]; exact isOpen_univ
      | cons h hs ih =>
        have : {w : R3 | ∀ q ∈ h :: hs, inner ℝ q.1 u_reg < q.2 → inner ℝ q.1 w < q.2} =
            {w : R3 | inner ℝ h.1 u_reg < h.2 → inner ℝ h.1 w < h.2} ∩
            {w : R3 | ∀ q ∈ hs, inner ℝ q.1 u_reg < q.2 → inner ℝ q.1 w < q.2} := by
          ext w; simp [forall_eq_or_imp]
        rw [this]
        refine IsOpen.inter ?_ ih
        by_cases hh : inner ℝ h.1 u_reg < h.2
        · have : {w : R3 | inner ℝ h.1 u_reg < h.2 → inner ℝ h.1 w < h.2} =
              {w : R3 | inner ℝ h.1 w < h.2} := by ext w; simp [hh]
          rw [this]
          exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
        · have : {w : R3 | inner ℝ h.1 u_reg < h.2 → inner ℝ h.1 w < h.2} = Set.univ := by
            ext w; simp [hh]
          rw [this]; exact isOpen_univ

    let W_reg : Set R3 :=
      G₀ ∩ ({w : R3 | ∀ H ∈ cells_β, u_reg ∉ polyCellSet H → w ∉ polyCellSet H} ∩
        {w : R3 | ∀ h ∈ L_all, inner ℝ h.1 u_reg < h.2 → inner ℝ h.1 w < h.2})
    have hOpen_Wreg : IsOpen W_reg :=
      hOpen_G₀.inter ((hOpen_Wcells cells_β).inter (hOpen_Wslack L_all))
    have hureg_Wreg : u_reg ∈ W_reg :=
      ⟨hureg_G₀, fun _ _ hnu hu => hnu hu, fun _ _ hlt => hlt⟩
    obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hOpen_Wreg u_reg hureg_Wreg

    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    have he₁_0 : e₁ 0 = 0 := by simp [e₁, BraidClosure.mkR3]
    have he₁_1 : e₁ 1 = 1 := by simp [e₁, BraidClosure.mkR3]
    have he₁_2 : e₁ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
    have he₁_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₁, Fin.sum_univ_three]
        have hn0 : ‖e₁.ofLp 0‖ ^ 2 = (e₁ 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        have hn1 : ‖e₁.ofLp 1‖ ^ 2 = (e₁ 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        have hn2 : ‖e₁.ofLp 2‖ ^ 2 = (e₁ 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        rw [hn0, hn1, hn2, he₁_0, he₁_1, he₁_2]; norm_num
      nlinarith [norm_nonneg e₁]

    let w_seed_pos : R3 := u_reg + (ε₀ / 2) • e₁
    let w_seed_neg : R3 := u_reg - (ε₀ / 2) • e₁
    have hseed_pos_ball : w_seed_pos ∈ Metric.ball u_reg ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w_seed_pos - u_reg = (ε₀ / 2) • e₁ := by dsimp only [w_seed_pos]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm]; linarith
    have hseed_neg_ball : w_seed_neg ∈ Metric.ball u_reg ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w_seed_neg - u_reg = (-(ε₀ / 2)) • e₁ := by
        dsimp only [w_seed_neg]; rw [neg_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), he₁_norm]; linarith

    have hseed_pos_sh : w_seed_pos ∈ plTorusShell r_sh_lo r_sh_hi :=
      hG₀_sub (hε₀_sub hseed_pos_ball).1
    have hseed_neg_sh : w_seed_neg ∈ plTorusShell r_sh_lo r_sh_hi :=
      hG₀_sub (hε₀_sub hseed_neg_ball).1
    rw [hPart_β.2.2] at hseed_pos_sh hseed_neg_sh
    obtain ⟨H_pos_c, hHp_mem, hseed_Hp⟩ := hseed_pos_sh
    obtain ⟨H_neg_c, hHn_mem, hseed_Hn⟩ := hseed_neg_sh
    have hureg_Hp : u_reg ∈ polyCellSet H_pos_c := by
      by_contra hnu
      exact (hε₀_sub hseed_pos_ball).2.1 H_pos_c hHp_mem hnu hseed_Hp
    have hureg_Hn : u_reg ∈ polyCellSet H_neg_c := by
      by_contra hnu
      exact (hε₀_sub hseed_neg_ball).2.1 H_neg_c hHn_mem hnu hseed_Hn

    have hHalf_pos : ∀ w ∈ Metric.ball u_reg ε₀, c ≤ w 1 → w ∈ polyCellSet H_pos_c := by
      intro w hw_ball hw_1 h hh
      have hh_all : h ∈ L_all := List.mem_flatMap.mpr ⟨H_pos_c, hHp_mem, hh⟩
      rcases lt_or_eq_of_le (hureg_Hp h hh) with hlt | heq
      · exact le_of_lt ((hε₀_sub hw_ball).2.2 h hh_all hlt)
      · have hnot_tr : ¬ (h.1 0 ≠ 0 ∨ h.1 2 ≠ 0) :=
          fun htr => hureg_avoid h hh_all htr heq
        have h0_eq : h.1 0 = 0 := not_ne_iff.mp (fun h0 => hnot_tr (Or.inl h0))
        have h2_eq : h.1 2 = 0 := not_ne_iff.mp (fun h2 => hnot_tr (Or.inr h2))
        have hinner_z : ∀ z : R3, inner ℝ h.1 z = (h.1 1) * (z 1) := by
          intro z
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
          change z 0 * h.1 0 + z 1 * h.1 1 + z 2 * h.1 2 = _
          rw [h0_eq, h2_eq]; ring
        have hc_eq : (h.1 1) * c = h.2 := by
          have := heq; rw [hinner_z u_reg, hureg_1] at this; exact this
        have hseed_le : (h.1 1) * (c + ε₀ / 2) ≤ h.2 := by
          have := hseed_Hp h hh
          rw [hinner_z w_seed_pos] at this
          have hw1 : w_seed_pos 1 = c + ε₀ / 2 := by simp [w_seed_pos, hureg_1, he₁_1]
          rwa [hw1] at this
        have hh1_nonpos : h.1 1 ≤ 0 := by nlinarith
        have hprod : (h.1 1) * (w 1 - c) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hh1_nonpos (by linarith)
        rw [hinner_z w]; linarith

    have hHalf_neg : ∀ w ∈ Metric.ball u_reg ε₀, w 1 ≤ c → w ∈ polyCellSet H_neg_c := by
      intro w hw_ball hw_1 h hh
      have hh_all : h ∈ L_all := List.mem_flatMap.mpr ⟨H_neg_c, hHn_mem, hh⟩
      rcases lt_or_eq_of_le (hureg_Hn h hh) with hlt | heq
      · exact le_of_lt ((hε₀_sub hw_ball).2.2 h hh_all hlt)
      · have hnot_tr : ¬ (h.1 0 ≠ 0 ∨ h.1 2 ≠ 0) :=
          fun htr => hureg_avoid h hh_all htr heq
        have h0_eq : h.1 0 = 0 := not_ne_iff.mp (fun h0 => hnot_tr (Or.inl h0))
        have h2_eq : h.1 2 = 0 := not_ne_iff.mp (fun h2 => hnot_tr (Or.inr h2))
        have hinner_z : ∀ z : R3, inner ℝ h.1 z = (h.1 1) * (z 1) := by
          intro z
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
          change z 0 * h.1 0 + z 1 * h.1 1 + z 2 * h.1 2 = _
          rw [h0_eq, h2_eq]; ring
        have hc_eq : (h.1 1) * c = h.2 := by
          have := heq; rw [hinner_z u_reg, hureg_1] at this; exact this
        have hseed_le : (h.1 1) * (c - ε₀ / 2) ≤ h.2 := by
          have := hseed_Hn h hh
          rw [hinner_z w_seed_neg] at this
          have hw1 : w_seed_neg 1 = c - ε₀ / 2 := by simp [w_seed_neg, hureg_1, he₁_1]
          rwa [hw1] at this
        have hh1_nonneg : 0 ≤ h.1 1 := by nlinarith
        have hprod : (h.1 1) * (w 1 - c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hh1_nonneg (by linarith)
        rw [hinner_z w]; linarith

    
    obtain ⟨B_pos, hdet_Bp, heq_Bp⟩ := hDet_β H_pos_c hHp_mem
    obtain ⟨B_neg, hdet_Bn, heq_Bn⟩ := hDet_β H_neg_c hHn_mem
    let d₁ : R3 := u₁ - u₀
    let d₂ : R3 := u₂ - u₀
    let D₂ : ℝ := d₁ 0 * d₂ 2 - d₁ 2 * d₂ 0
    have hd₁_1 : d₁ 1 = 0 := by simp [d₁, hu₁_1, hu₀_1]
    have hd₂_1 : d₂ 1 = 0 := by simp [d₂, hu₂_1, hu₀_1]
    have hD₂_pos' : 0 < D₂ := hD₂_pos
    have hL_d1 : L_τ.linear d₁ = p₁ - p₀ := by
      have : u₁ = u₀ + d₁ := by dsimp only [d₁]; abel
      have happ := hAff_add L_τ u₀ d₁
      rw [← this, hL₁, hL₀] at happ
      calc L_τ.linear d₁ = (L_τ u₀ + L_τ.linear d₁) - L_τ u₀ := by abel
        _ = p₁ - p₀ := by rw [hL₀, ← happ]
    have hL_d2 : L_τ.linear d₂ = p₂ - p₀ := by
      have : u₂ = u₀ + d₂ := by dsimp only [d₂]; abel
      have happ := hAff_add L_τ u₀ d₂
      rw [← this, hL₂, hL₀] at happ
      calc L_τ.linear d₂ = (L_τ u₀ + L_τ.linear d₂) - L_τ u₀ := by abel
        _ = p₂ - p₀ := by rw [hL₀, ← happ]

    let t₀ : ℝ := ε₀ / (2 * (‖d₁‖ + ‖d₂‖ + 1))
    have ht₀_pos : 0 < t₀ :=
      div_pos hε₀_pos (by linarith [norm_nonneg d₁, norm_nonneg d₂])
    have ht₀_ne : t₀ ≠ 0 := ne_of_gt ht₀_pos
    have hd_ball : ∀ d : R3, ‖d‖ ≤ ‖d₁‖ + ‖d₂‖ → u_reg + t₀ • d ∈ Metric.ball u_reg ε₀ := by
      intro d hd_le
      rw [Metric.mem_ball, dist_eq_norm]
      have : u_reg + t₀ • d - u_reg = t₀ • d := by abel
      rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt ht₀_pos)]
      have hden_pos : 0 < ‖d₁‖ + ‖d₂‖ + 1 := by linarith [norm_nonneg d₁, norm_nonneg d₂]
      have hlt1 : ‖d‖ / (‖d₁‖ + ‖d₂‖ + 1) < 1 := (div_lt_one hden_pos).mpr (by linarith)
      have hcalc_t₀ : t₀ * ‖d‖ = (ε₀ / 2) * (‖d‖ / (‖d₁‖ + ‖d₂‖ + 1)) := by
        change (ε₀ / (2 * (‖d₁‖ + ‖d₂‖ + 1))) * ‖d‖ = _
        field_simp [ne_of_gt hden_pos]
      calc t₀ * ‖d‖ = (ε₀ / 2) * (‖d‖ / (‖d₁‖ + ‖d₂‖ + 1)) := hcalc_t₀
        _ < (ε₀ / 2) * 1 := mul_lt_mul_of_pos_left hlt1 (by linarith)
        _ < ε₀ := by linarith

    have hMatch_cell : ∀ (H_c : PolyCell3) (B : R3 →ᵃ[ℝ] R3),
        u_reg ∈ polyCellSet H_c →
        Set.EqOn β B (polyCellSet H_c) →
        (∀ w ∈ Metric.ball u_reg ε₀, w 1 = c → w ∈ polyCellSet H_c) →
        B u_reg = L_τ u_reg ∧ B.linear d₁ = p₁ - p₀ ∧ B.linear d₂ = p₂ - p₀ := by
      intro H_c B hureg_H heq_B hSlice_H
      have hB_ureg : B u_reg = L_τ u_reg := by
        rw [← heq_B hureg_H, hEq_slice u_reg hureg_G₀ hureg_1]
      have hB_dk : ∀ (d : R3), d 1 = 0 → ‖d‖ ≤ ‖d₁‖ + ‖d₂‖ → B.linear d = L_τ.linear d := by
        intro d hd1 hd_le
        have hball := hd_ball d hd_le
        have hc_eq : (u_reg + t₀ • d) 1 = c := by simp [hureg_1, hd1]
        have hmem_H := hSlice_H (u_reg + t₀ • d) hball hc_eq
        have hmem_G₀ := (hε₀_sub hball).1
        have hEq1 : B (u_reg + t₀ • d) = L_τ (u_reg + t₀ • d) := by
          rw [← heq_B hmem_H, hEq_slice _ hmem_G₀ hc_eq]
        rw [hAff_add B, hAff_add L_τ, hB_ureg, LinearMap.map_smul, LinearMap.map_smul] at hEq1
        have hsmul : t₀ • B.linear d = t₀ • L_τ.linear d := add_left_cancel hEq1
        exact (smul_right_inj ht₀_ne).mp hsmul
      exact ⟨hB_ureg,
        (hB_dk d₁ hd₁_1 (by linarith [norm_nonneg d₂])).trans hL_d1,
        (hB_dk d₂ hd₂_1 (by linarith [norm_nonneg d₁])).trans hL_d2⟩

    obtain ⟨hBp_ureg, hBp_d1, hBp_d2⟩ :=
      hMatch_cell H_pos_c B_pos hureg_Hp heq_Bp (fun w hw h1 => hHalf_pos w hw (le_of_eq h1.symm))
    obtain ⟨hBn_ureg, hBn_d1, hBn_d2⟩ :=
      hMatch_cell H_neg_c B_neg hureg_Hn heq_Bn (fun w hw h1 => hHalf_neg w hw (le_of_eq h1))

    let ν : R3 := csus_tsl_triNormal σ_ori (p₀, p₁, p₂)
    have hDetId : ∀ (B : R3 →ᵃ[ℝ] R3),
        B.linear d₁ = p₁ - p₀ → B.linear d₂ = p₂ - p₀ →
        ∀ ξ : R3, inner ℝ ν (B.linear ξ) =
          (σ_ori * LinearMap.det B.linear) * D₂ * (ξ 1) := by
      intro B hB₁ hB₂ ξ
      let b : Module.Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      have hb_apply : ∀ (j i : Fin 3), (b j) i = if i = j then 1 else 0 := by
        intro j i
        simp [b, EuclideanSpace.basisFun_apply, eq_comm]
      have hb_decomp : ∀ x : R3, x = x 0 • b 0 + x 1 • b 1 + x 2 • b 2 := by
        intro x; ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_apply]
        fin_cases i <;> simp
      let v₀ : R3 := B.linear (b 0)
      let v₁ : R3 := B.linear (b 1)
      let v₂ : R3 := B.linear (b 2)
      have hp₁ : p₁ - p₀ = d₁ 0 • v₀ + d₁ 2 • v₂ := by
        calc p₁ - p₀ = B.linear d₁ := hB₁.symm
          _ = B.linear (d₁ 0 • b 0 + d₁ 1 • b 1 + d₁ 2 • b 2) :=
                congrArg B.linear (hb_decomp d₁)
          _ = d₁ 0 • v₀ + d₁ 2 • v₂ := by
                rw [hd₁_1, zero_smul, add_zero, map_add, map_smul, map_smul]
      have hp₂ : p₂ - p₀ = d₂ 0 • v₀ + d₂ 2 • v₂ := by
        calc p₂ - p₀ = B.linear d₂ := hB₂.symm
          _ = B.linear (d₂ 0 • b 0 + d₂ 1 • b 1 + d₂ 2 • b 2) :=
                congrArg B.linear (hb_decomp d₂)
          _ = d₂ 0 • v₀ + d₂ 2 • v₂ := by
                rw [hd₂_1, zero_smul, add_zero, map_add, map_smul, map_smul]
      have hBξ : B.linear ξ = ξ 0 • v₀ + ξ 1 • v₁ + ξ 2 • v₂ := by
        calc B.linear ξ = B.linear (ξ 0 • b 0 + ξ 1 • b 1 + ξ 2 • b 2) :=
                congrArg B.linear (hb_decomp ξ)
          _ = ξ 0 • v₀ + ξ 1 • v₁ + ξ 2 • v₂ := by
                rw [map_add, map_add, map_smul, map_smul, map_smul]
      have hdet : LinearMap.det B.linear =
          v₀ 0 * (v₁ 1 * v₂ 2 - v₂ 1 * v₁ 2) -
          v₁ 0 * (v₀ 1 * v₂ 2 - v₂ 1 * v₀ 2) +
          v₂ 0 * (v₀ 1 * v₁ 2 - v₁ 1 * v₀ 2) := by
        rw [← LinearMap.det_toMatrix b B.linear, Matrix.det_fin_three]
        have hM : ∀ i j : Fin 3, LinearMap.toMatrix b b B.linear i j = (B.linear (b j)) i := by
          intro i j
          rw [LinearMap.toMatrix_apply]
          simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
        simp only [Fin.isValue, hM]
        dsimp only [v₀, v₁, v₂]
        ring
      dsimp only [ν, csus_tsl_triNormal, D₂]
      rw [hp₁, hp₂, hBξ, hdet]
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, crossR3, BraidClosure.mkR3]
      norm_num
      ring

    have hν_ne : ν ≠ 0 := by
      intro hν0
      have hpos : 0 < (σ_ori * LinearMap.det B_pos.linear) * D₂ * 1 :=
        mul_pos (mul_pos hdet_Bp hD₂_pos') one_pos
      have hid := hDetId B_pos hBp_d1 hBp_d2 e₁
      rw [hν0, inner_zero_left, he₁_1] at hid
      linarith
    have hν_inner_pos : 0 < inner ℝ ν ν := by
      rw [real_inner_self_eq_norm_mul_norm]
      have hpos := norm_pos_iff.mpr hν_ne
      exact mul_pos hpos hpos

    have hSolvePre : ∀ (B : R3 →ᵃ[ℝ] R3),
        0 < σ_ori * LinearMap.det B.linear →
        B.linear d₁ = p₁ - p₀ → B.linear d₂ = p₂ - p₀ →
        ∃ ξ : R3, B.linear ξ = ν ∧ 0 < ξ 1 := by
      intro B hdet_B hB₁ hB₂
      have hdet_ne : LinearMap.det B.linear ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hdet_B; linarith
      have hu : IsUnit B.linear :=
        (LinearMap.isUnit_iff_isUnit_det B.linear).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
      obtain ⟨g, hg⟩ := hu.exists_right_inv
      let ξ : R3 := g ν
      have hBξ : B.linear ξ = ν := by
        calc B.linear (g ν) = (B.linear * g) ν := rfl
          _ = (1 : R3 →ₗ[ℝ] R3) ν := by rw [hg]
          _ = ν := rfl
      have hid := hDetId B hB₁ hB₂ ξ
      rw [hBξ] at hid
      have hξ1_pos : 0 < ξ 1 :=
        pos_of_mul_pos_right (by linarith) (le_of_lt (mul_pos hdet_B hD₂_pos'))
      exact ⟨ξ, hBξ, hξ1_pos⟩

    obtain ⟨ξ_pos, hB_ξp, hξp_1⟩ := hSolvePre B_pos hdet_Bp hBp_d1 hBp_d2
    obtain ⟨ξ_neg, hB_ξn, hξn_1⟩ := hSolvePre B_neg hdet_Bn hBn_d1 hBn_d2

    let denom_ξ : ℝ := ‖ξ_pos‖ + ‖ξ_neg‖ + 1
    have hdenom_ξ_pos : 0 < denom_ξ := by
      dsimp only [denom_ξ]; linarith [norm_nonneg ξ_pos, norm_nonneg ξ_neg]
    let s_reg : ℝ := (1 / 2 : ℝ) * min δ_q (ε₀ / denom_ξ)
    have hmin_sreg_pos : 0 < min δ_q (ε₀ / denom_ξ) :=
      lt_min hδ_q_pos (div_pos hε₀_pos hdenom_ξ_pos)
    have hsreg_pos : 0 < s_reg := by
      dsimp only [s_reg]; linarith
    have hsreg_lt_δq : s_reg < δ_q := by
      have : min δ_q (ε₀ / denom_ξ) ≤ δ_q := min_le_left _ _
      dsimp only [s_reg]; linarith
    have hsreg_lt_step : s_reg < ε₀ / denom_ξ := by
      have : min δ_q (ε₀ / denom_ξ) ≤ ε₀ / denom_ξ := min_le_right _ _
      dsimp only [s_reg]; linarith

    let w_pos : R3 := u_reg + s_reg • ξ_pos
    let w_neg : R3 := u_reg - s_reg • ξ_neg
    have hwp_ball : w_pos ∈ Metric.ball u_reg ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w_pos - u_reg = s_reg • ξ_pos := by dsimp only [w_pos]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt hsreg_pos)]
      have hlt1 : ‖ξ_pos‖ ≤ denom_ξ := by dsimp only [denom_ξ]; linarith [norm_nonneg ξ_neg]
      calc s_reg * ‖ξ_pos‖ ≤ s_reg * denom_ξ :=
            mul_le_mul_of_nonneg_left hlt1 (le_of_lt hsreg_pos)
        _ < (ε₀ / denom_ξ) * denom_ξ := mul_lt_mul_of_pos_right hsreg_lt_step hdenom_ξ_pos
        _ = ε₀ := div_mul_cancel₀ ε₀ (ne_of_gt hdenom_ξ_pos)
    have hwn_ball : w_neg ∈ Metric.ball u_reg ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w_neg - u_reg = (-s_reg) • ξ_neg := by
        dsimp only [w_neg]; rw [neg_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsreg_pos]
      have hlt1 : ‖ξ_neg‖ ≤ denom_ξ := by dsimp only [denom_ξ]; linarith [norm_nonneg ξ_pos]
      calc s_reg * ‖ξ_neg‖ ≤ s_reg * denom_ξ :=
            mul_le_mul_of_nonneg_left hlt1 (le_of_lt hsreg_pos)
        _ < (ε₀ / denom_ξ) * denom_ξ := mul_lt_mul_of_pos_right hsreg_lt_step hdenom_ξ_pos
        _ = ε₀ := div_mul_cancel₀ ε₀ (ne_of_gt hdenom_ξ_pos)

    have hwp_1 : c < w_pos 1 := by
      have : w_pos 1 = c + s_reg * (ξ_pos 1) := by simp [w_pos, hureg_1]
      rw [this]; linarith [mul_pos hsreg_pos hξp_1]
    have hwn_1 : w_neg 1 < c := by
      have : w_neg 1 = c - s_reg * (ξ_neg 1) := by simp [w_neg, hureg_1]
      rw [this]; linarith [mul_pos hsreg_pos hξn_1]

    have hβ_wp : β w_pos = L_τ u_reg + s_reg • ν := by
      rw [heq_Bp (hHalf_pos w_pos hwp_ball (le_of_lt hwp_1))]
      dsimp only [w_pos]
      rw [hAff_add, hBp_ureg, LinearMap.map_smul, hB_ξp]
    have hβ_wn : β w_neg = L_τ u_reg - s_reg • ν := by
      rw [heq_Bn (hHalf_neg w_neg hwn_ball (le_of_lt hwn_1))]
      have hsub : w_neg = u_reg + (-(s_reg • ξ_neg)) := by dsimp only [w_neg]; abel
      rw [hsub, hAff_add, hBn_ureg, map_neg, LinearMap.map_smul, hB_ξn, ← sub_eq_add_neg]

    exact ⟨hν_ne, u_reg, s_reg, w_pos, w_neg,
      hureg_G₀, hureg_1, ⟨hsreg_pos, hsreg_lt_δq⟩,
      (hε₀_sub hwp_ball).1, hwp_1, hβ_wp,
      (hε₀_sub hwn_ball).1, hwn_1, hβ_wn⟩

  
  have hStep_TriAlign :
      ∀ (r_sh_lo r_sh_hi : ℝ) (β : R3 → R3) (cells_β : List PolyCell3)
        (U_mod V_p O_pos O_neg U_pos U_neg : Set R3)
        (τ : AnnTri3) (q : R3) (A_τ : R3 →ᵃ[ℝ] R3),
        IsPolyCellPartition (plTorusShell r_sh_lo r_sh_hi) cells_β →
        (∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3,
          0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β B (polyCellSet H)) →
        IsOpen U_mod →
        U_mod ⊆ plTorusShell r_sh_lo r_sh_hi →
        V_p = β '' U_mod →
        O_pos = β '' {u : R3 | u ∈ U_mod ∧ c < u 1} →
        O_neg = β '' {u : R3 | u ∈ U_mod ∧ u 1 < c} →
        IsOpen V_p → IsOpen O_pos → IsOpen O_neg → Disjoint O_pos O_neg →
        U_pos = W_core ∩ O_pos → U_neg = W_core ∩ O_neg →
        V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg →
        (∀ u ∈ plTorusShell r_sh_lo r_sh_hi, Φ_col (β u) = u) →
        τ ∈ K_fcore →
        q ∈ V_p ∩ csus_tsl_triRelInt τ →
        q ∈ interior W_core →
        Set.EqOn Φ_col A_τ (annTriSet τ) →
        (∀ y ∈ annTriSet τ, (Φ_col y) 1 = c ∧ β (Φ_col y) = y) →
        0 < ((Φ_col τ.2.1) 0 - (Φ_col τ.1) 0) * ((Φ_col τ.2.2) 2 - (Φ_col τ.1) 2) -
            ((Φ_col τ.2.1) 2 - (Φ_col τ.1) 2) * ((Φ_col τ.2.2) 0 - (Φ_col τ.1) 0) →
        ∃ δ_q : ℝ, 0 < δ_q ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_q,
          q + s • csus_tsl_triNormal σ_ori τ ∈ U_pos ∧
          q - s • csus_tsl_triNormal σ_ori τ ∈ U_neg := by
    intro r_sh_lo r_sh_hi β cells_β U_mod V_p O_pos O_neg U_pos U_neg τ q A_τ
      hPart_β hDet_β hOpen_Umod hUmod_sub hVp_eq hOpos_eq hOneg_eq
      hOpen_Vp hOpen_Opos hOpen_Oneg hDisj_O hUpos_eq hUneg_eq hPart_Vp hInv_β
      hτ_mem ⟨hq_Vp, hq_rel⟩ hq_intW hEq_Aτ hTri_slice hD₂_pos

    let p₀ : R3 := τ.1
    let p₁ : R3 := τ.2.1
    let p₂ : R3 := τ.2.2
    let ν_τ : R3 := csus_tsl_triNormal σ_ori τ
    let u₀ : R3 := Φ_col p₀
    let u₁ : R3 := Φ_col p₁
    let u₂ : R3 := Φ_col p₂
    let D₂ : ℝ := (u₁ 0 - u₀ 0) * (u₂ 2 - u₀ 2) - (u₁ 2 - u₀ 2) * (u₂ 0 - u₀ 0)
    have hD₂_gt : 0 < D₂ := hD₂_pos

    have hp₀_mem_τ : p₀ ∈ annTriSet τ :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp)
    have hp₁_mem_τ : p₁ ∈ annTriSet τ :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp)
    have hp₂_mem_τ : p₂ ∈ annTriSet τ :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp)

    
    have hp01_ne : p₀ ≠ p₁ := by
      intro heq
      have hu : u₀ = u₁ := congrArg Φ_col heq
      have h0 : D₂ = 0 := by dsimp only [D₂]; rw [hu]; ring
      linarith
    have hp12_ne : p₁ ≠ p₂ := by
      intro heq
      have hu : u₁ = u₂ := congrArg Φ_col heq
      have h0 : D₂ = 0 := by dsimp only [D₂]; rw [hu]; ring
      linarith
    have hp20_ne : p₂ ≠ p₀ := by
      intro heq
      have hu : u₂ = u₀ := congrArg Φ_col heq
      have h0 : D₂ = 0 := by dsimp only [D₂]; rw [hu]; ring
      linarith

    
    have hOrth_τ : ∀ z ∈ annTriSet τ, inner ℝ ν_τ (z - p₀) = 0 := by
      let S_orth : Set R3 := {z : R3 | inner ℝ ν_τ (z - p₀) = 0}
      have hSub_verts : ({p₀, p₁, p₂} : Set R3) ⊆ S_orth := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · simp [S_orth]
        · change inner ℝ ν_τ (p₁ - p₀) = 0
          dsimp only [ν_τ, csus_tsl_triNormal]
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [Fin.isValue, RCLike.inner_apply, conj_trivial,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, crossR3, BraidClosure.mkR3]
          norm_num; ring
        · change inner ℝ ν_τ (p₂ - p₀) = 0
          dsimp only [ν_τ, csus_tsl_triNormal]
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [Fin.isValue, RCLike.inner_apply, conj_trivial,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, crossR3, BraidClosure.mkR3]
          norm_num; ring
      have hConv_orth : Convex ℝ S_orth := by
        intro x hx y hy a b _ _ hab
        change inner ℝ ν_τ ((a • x + b • y) - p₀) = 0
        have hlin : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
          have hp0_one : p₀ = (a + b) • p₀ := by rw [hab, one_smul]
          conv_lhs => rw [hp0_one]
          module
        rw [hlin, inner_add_right, inner_smul_right, inner_smul_right,
          show inner ℝ ν_τ (x - p₀) = 0 from hx,
          show inner ℝ ν_τ (y - p₀) = 0 from hy]
        ring
      exact fun z hz => convexHull_min hSub_verts hConv_orth hz

    
    have hIso_τ : ∀ τ' ∈ K_fcore, q ∈ annTriSet τ' → annTriSet τ' = annTriSet τ := by
      intro τ' hτ' hq_τ'
      have hInter := hOri_Kf.2.2.2.1 τ hτ_mem τ' hτ'
      have hq_in : q ∈ convexHull ℝ
          (({p₀, p₁, p₂} : Set R3) ∩ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3)) := by
        change q ∈ convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2})
        rw [← hInter]
        exact ⟨hq_rel.1, hq_τ'⟩
      have hp0_in : p₀ ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) := by
        by_contra hnot
        have hsub : (({p₀, p₁, p₂} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2}) ⊆ {p₁, p₂} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · exact False.elim (hnot hx2)
          · simp
          · simp
        have hseg : q ∈ segment ℝ p₁ p₂ := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub hq_in
        exact hq_rel.2.2.1 hseg
      have hp1_in : p₁ ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) := by
        by_contra hnot
        have hsub : (({p₀, p₁, p₂} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2}) ⊆ {p₂, p₀} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · simp
          · exact False.elim (hnot hx2)
          · simp
        have hseg : q ∈ segment ℝ p₂ p₀ := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub hq_in
        exact hq_rel.2.2.2 hseg
      have hp2_in : p₂ ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) := by
        by_contra hnot
        have hsub : (({p₀, p₁, p₂} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2}) ⊆ {p₀, p₁} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (hnot hx2)
        have hseg : q ∈ segment ℝ p₀ p₁ := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub hq_in
        exact hq_rel.2.1 hseg
      let A_fin : Finset R3 := {p₀, p₁, p₂}
      let B_fin : Finset R3 := {τ'.1, τ'.2.1, τ'.2.2}
      have hsub_fin : A_fin ⊆ B_fin := by
        intro x hx
        simp only [A_fin, B_fin, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · simpa using hp0_in
        · simpa using hp1_in
        · simpa using hp2_in
      have hcardA : A_fin.card = 3 := by
        have h0_not : p₀ ∉ ({p₁, p₂} : Finset R3) := by simp [hp01_ne, hp20_ne.symm]
        rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair hp12_ne]
      have hcardB : B_fin.card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
      have hEq_fin : A_fin = B_fin := Finset.eq_of_subset_of_card_le hsub_fin (by omega)
      have hEq_set : ({τ.1, τ.2.1, τ.2.2} : Set R3) = {τ'.1, τ'.2.1, τ'.2.2} := by
        simpa [A_fin, B_fin, p₀, p₁, p₂] using
          congrArg (fun s : Finset R3 => (s : Set R3)) hEq_fin
      dsimp only [annTriSet]
      rw [hEq_set]

    have hClosed_other : ∀ M : List AnnTri3,
        IsClosed {y : R3 | ∃ τ' ∈ M, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} := by
      intro M
      induction M with
      | nil =>
        have : {y : R3 | ∃ τ' ∈ ([] : List AnnTri3),
            q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} = ∅ := by ext y; simp
        rw [this]; exact isClosed_empty
      | cons t ts ih =>
        have hEq : {y : R3 | ∃ τ' ∈ t :: ts, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} =
            {y : R3 | q ∉ annTriSet t ∧ y ∈ annTriSet t} ∪
            {y : R3 | ∃ τ' ∈ ts, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} := by
          ext y; simp [or_and_right, exists_or]
        rw [hEq]
        refine IsClosed.union ?_ ih
        by_cases hqt : q ∈ annTriSet t
        · have : {y : R3 | q ∉ annTriSet t ∧ y ∈ annTriSet t} = ∅ := by ext y; simp [hqt]
          rw [this]; exact isClosed_empty
        · have : {y : R3 | q ∉ annTriSet t ∧ y ∈ annTriSet t} = annTriSet t := by
            ext y; simp [hqt]
          rw [this]
          have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
          exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed

    let C_other : Set R3 := {y : R3 | ∃ τ' ∈ K_fcore, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'}
    have hOpen_ball_tgt : IsOpen ((V_p ∩ interior W_core) ∩ C_otherᶜ) :=
      (hOpen_Vp.inter isOpen_interior).inter (hClosed_other K_fcore).isOpen_compl
    have hq_in_tgt : q ∈ (V_p ∩ interior W_core) ∩ C_otherᶜ :=
      ⟨⟨hq_Vp, hq_intW⟩, fun ⟨_, _, hnq, hq'⟩ => hnq hq'⟩
    obtain ⟨R_q, hRq_pos, hRq_sub⟩ := Metric.isOpen_iff.mp hOpen_ball_tgt q hq_in_tgt

    have hBall_iso : ∀ z ∈ Metric.ball q R_q,
        z ∈ V_p ∧ z ∈ interior W_core ∧ (z ∈ F_core → z ∈ annTriSet τ) := by
      intro z hz
      obtain ⟨⟨hz_Vp, hz_intW⟩, hz_nother⟩ := hRq_sub hz
      refine ⟨hz_Vp, hz_intW, ?_⟩
      intro hz_F
      have hz_Kf : z ∈ annSurfCarrier K_fcore := by rw [hCarr_Kf]; exact hz_F
      rcases hz_Kf with ⟨τ', hτ', hz_τ'⟩
      have hq_τ' : q ∈ annTriSet τ' := by
        by_contra hnq
        exact hz_nother ⟨τ', hτ', hnq, hz_τ'⟩
      rwa [← hIso_τ τ' hτ' hq_τ']

    
    let Δ_bary : Set R3 := {y : R3 | ∃ a₀ a₁ a₂ : ℝ,
      0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧ y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂}
    have hTri_eq_bary : annTriSet τ = Δ_bary := by
      apply Set.Subset.antisymm
      · have hVerts : ({p₀, p₁, p₂} : Set R3) ⊆ Δ_bary := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
        have hConv : Convex ℝ Δ_bary := by
          rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩
            y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩ α β hα hβ hαβ
          refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
            by positivity, by positivity, by positivity, by nlinarith, ?_⟩
          module
        exact convexHull_min hVerts hConv
      · rintro y ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
        by_cases h12 : a₁ + a₂ = 0
        · have ha₁_0 : a₁ = 0 := by linarith
          have ha₂_0 : a₂ = 0 := by linarith
          have ha₀_1 : a₀ = 1 := by linarith
          rw [ha₀_1, ha₁_0, ha₂_0]; simp [hp₀_mem_τ]
        · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
          have h12_ne : a₁ + a₂ ≠ 0 := ne_of_gt h12_pos
          let w : R3 := (a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂
          have hw_mem : w ∈ annTriSet τ :=
            (convex_convexHull ℝ _) hp₁_mem_τ hp₂_mem_τ
              (div_nonneg ha₁ (le_of_lt h12_pos)) (div_nonneg ha₂ (le_of_lt h12_pos))
              (by field_simp [h12_ne])
          have hy_comb : a₀ • p₀ + (a₁ + a₂) • w = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
            dsimp only [w]
            rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ h12_ne, mul_div_cancel₀ _ h12_ne, add_assoc]
          rw [← hy_comb]
          exact (convex_convexHull ℝ _) hp₀_mem_τ hw_mem ha₀ (le_of_lt h12_pos) (by linarith)

    have hq_bary : ∃ a₀ a₁ a₂ : ℝ,
        0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ a₀ + a₁ + a₂ = 1 ∧ q = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
      have hq_mem_b : q ∈ Δ_bary := by rw [← hTri_eq_bary]; exact hq_rel.1
      rcases hq_mem_b with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, hq_eq⟩
      have ha₀_pos : 0 < a₀ := by
        rcases eq_or_lt_of_le ha₀ with rfl | hpos
        · exfalso
          apply hq_rel.2.2.1
          rw [segment_eq_image ℝ p₁ p₂]
          refine ⟨a₂, ⟨ha₂, by linarith⟩, ?_⟩
          dsimp only
          rw [hq_eq, zero_smul, zero_add, show 1 - a₂ = a₁ by linarith]
        · exact hpos
      have ha₁_pos : 0 < a₁ := by
        rcases eq_or_lt_of_le ha₁ with rfl | hpos
        · exfalso
          apply hq_rel.2.2.2
          rw [segment_eq_image ℝ p₂ p₀]
          refine ⟨a₀, ⟨ha₀, by linarith⟩, ?_⟩
          dsimp only
          rw [hq_eq, zero_smul, add_zero, show 1 - a₀ = a₂ by linarith, add_comm]
        · exact hpos
      have ha₂_pos : 0 < a₂ := by
        rcases eq_or_lt_of_le ha₂ with rfl | hpos
        · exfalso
          apply hq_rel.2.1
          rw [segment_eq_image ℝ p₀ p₁]
          refine ⟨a₁, ⟨ha₁, by linarith⟩, ?_⟩
          dsimp only
          rw [hq_eq, zero_smul, add_zero, show 1 - a₁ = a₀ by linarith]
        · exact hpos
      exact ⟨a₀, a₁, a₂, ha₀_pos, ha₁_pos, ha₂_pos, hsum, hq_eq⟩

    obtain ⟨a₀, a₁, a₂, ha₀_pos, ha₁_pos, ha₂_pos, ha_sum, hq_comb⟩ := hq_bary

    have hAff_bary3 : ∀ (A : R3 →ᵃ[ℝ] R3) (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        A (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) = c₀ • A p₀ + c₁ • A p₁ + c₂ • A p₂ := by
      intro A c₀ c₁ c₂ hcsum
      have hsplit : c₀ • p₀ + c₁ • p₁ + c₂ • p₂ =
          p₀ + (c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀)) := by
        have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
        rw [hc₀]; module
      rw [hsplit, hAff_add, map_add, map_smul, map_smul]
      have hA1 : A.linear (p₁ - p₀) = A p₁ - A p₀ := by
        have : p₁ = p₀ + (p₁ - p₀) := by abel
        have h := hAff_add A p₀ (p₁ - p₀)
        rw [← this] at h
        calc A.linear (p₁ - p₀) = (A p₀ + A.linear (p₁ - p₀)) - A p₀ := by abel
          _ = A p₁ - A p₀ := by rw [← h]
      have hA2 : A.linear (p₂ - p₀) = A p₂ - A p₀ := by
        have : p₂ = p₀ + (p₂ - p₀) := by abel
        have h := hAff_add A p₀ (p₂ - p₀)
        rw [← this] at h
        calc A.linear (p₂ - p₀) = (A p₀ + A.linear (p₂ - p₀)) - A p₀ := by abel
          _ = A p₂ - A p₀ := by rw [← h]
      rw [hA1, hA2]
      have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
      rw [hc₀]; module

    have hu₀_A : A_τ p₀ = u₀ := (hEq_Aτ hp₀_mem_τ).symm
    have hu₁_A : A_τ p₁ = u₁ := (hEq_Aτ hp₁_mem_τ).symm
    have hu₂_A : A_τ p₂ = u₂ := (hEq_Aτ hp₂_mem_τ).symm
    have hu₀_1 : u₀ 1 = c := (hTri_slice p₀ hp₀_mem_τ).1
    have hu₁_1 : u₁ 1 = c := (hTri_slice p₁ hp₁_mem_τ).1
    have hu₂_1 : u₂ 1 = c := (hTri_slice p₂ hp₂_mem_τ).1

    let u_q : R3 := Φ_col q
    have huq_mod : u_q ∈ U_mod := by
      rw [hVp_eq] at hq_Vp
      rcases hq_Vp with ⟨u_q', huq'_mod, hβ_uq'⟩
      have : u_q = u_q' := by
        dsimp only [u_q]; rw [← hβ_uq', hInv_β u_q' (hUmod_sub huq'_mod)]
      rwa [this]
    have huq_comb : u_q = a₀ • u₀ + a₁ • u₁ + a₂ • u₂ := by
      calc u_q = A_τ q := hEq_Aτ hq_rel.1
        _ = A_τ (a₀ • p₀ + a₁ • p₁ + a₂ • p₂) := by rw [hq_comb]
        _ = a₀ • u₀ + a₁ • u₁ + a₂ • u₂ := by
              rw [hAff_bary3 A_τ a₀ a₁ a₂ ha_sum, hu₀_A, hu₁_A, hu₂_A]
    have huq_1 : u_q 1 = c := by
      rw [huq_comb]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₀_1, hu₁_1, hu₂_1]
      calc a₀ * c + a₁ * c + a₂ * c = (a₀ + a₁ + a₂) * c := by ring
        _ = 1 * c := by rw [ha_sum]
        _ = c := one_mul c

    
    have hD₂_ne : D₂ ≠ 0 := ne_of_gt hD₂_gt
    let l₁_fn : R3 → ℝ := fun v => (v 0 * (u₂ 2 - u₀ 2) - v 2 * (u₂ 0 - u₀ 0)) / D₂
    let l₂_fn : R3 → ℝ := fun v => ((u₁ 0 - u₀ 0) * v 2 - (u₁ 2 - u₀ 2) * v 0) / D₂
    let L_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => l₁_fn v • (p₁ - p₀) + l₂_fn v • (p₂ - p₀)
      map_add' := fun x y => by
        dsimp only [l₁_fn, l₂_fn]
        simp only [PiLp.add_apply]
        have h1 : ((x 0 + y 0) * (u₂ 2 - u₀ 2) - (x 2 + y 2) * (u₂ 0 - u₀ 0)) / D₂ =
            (x 0 * (u₂ 2 - u₀ 2) - x 2 * (u₂ 0 - u₀ 0)) / D₂ +
            (y 0 * (u₂ 2 - u₀ 2) - y 2 * (u₂ 0 - u₀ 0)) / D₂ := by ring
        have h2 : ((u₁ 0 - u₀ 0) * (x 2 + y 2) - (u₁ 2 - u₀ 2) * (x 0 + y 0)) / D₂ =
            ((u₁ 0 - u₀ 0) * x 2 - (u₁ 2 - u₀ 2) * x 0) / D₂ +
            ((u₁ 0 - u₀ 0) * y 2 - (u₁ 2 - u₀ 2) * y 0) / D₂ := by ring
        rw [h1, h2, add_smul, add_smul]
        abel
      map_smul' := fun r x => by
        dsimp only [l₁_fn, l₂_fn]
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : (r * x 0 * (u₂ 2 - u₀ 2) - r * x 2 * (u₂ 0 - u₀ 0)) / D₂ =
            r * ((x 0 * (u₂ 2 - u₀ 2) - x 2 * (u₂ 0 - u₀ 0)) / D₂) := by ring
        have h2 : ((u₁ 0 - u₀ 0) * (r * x 2) - (u₁ 2 - u₀ 2) * (r * x 0)) / D₂ =
            r * (((u₁ 0 - u₀ 0) * x 2 - (u₁ 2 - u₀ 2) * x 0) / D₂) := by ring
        rw [h1, h2, mul_smul, mul_smul, smul_add]
    }
    let L_τ : R3 →ᵃ[ℝ] R3 := {
      toFun := fun u => p₀ + L_lin (u - u₀)
      linear := L_lin
      map_vadd' := fun u v => by
        simp only [vadd_eq_add]
        have : v + u - u₀ = v + (u - u₀) := by abel
        rw [this, map_add]
        abel
    }

    let lam₁ : R3 → ℝ := fun u => l₁_fn (u - u₀)
    let lam₂ : R3 → ℝ := fun u => l₂_fn (u - u₀)
    let lam₀ : R3 → ℝ := fun u => 1 - lam₁ u - lam₂ u

    have hLτ_bary : ∀ u : R3, L_τ u = lam₀ u • p₀ + lam₁ u • p₁ + lam₂ u • p₂ := by
      intro u
      change p₀ + (lam₁ u • (p₁ - p₀) + lam₂ u • (p₂ - p₀)) =
        (1 - lam₁ u - lam₂ u) • p₀ + lam₁ u • p₁ + lam₂ u • p₂
      module

    have hLτ_u0 : L_τ u₀ = p₀ := by
      change p₀ + L_lin (u₀ - u₀) = p₀
      rw [sub_self, map_zero, add_zero]
    have hLτ_u1 : L_τ u₁ = p₁ := by
      have hl1 : lam₁ u₁ = 1 := by
        dsimp only [lam₁, l₁_fn]
        simp only [PiLp.sub_apply]
        exact div_self hD₂_ne
      have hl2 : lam₂ u₁ = 0 := by
        dsimp only [lam₂, l₂_fn]
        simp only [PiLp.sub_apply]
        have : (u₁ 0 - u₀ 0) * (u₁ 2 - u₀ 2) - (u₁ 2 - u₀ 2) * (u₁ 0 - u₀ 0) = 0 := by ring
        rw [this, zero_div]
      rw [hLτ_bary u₁]
      have hl0 : lam₀ u₁ = 0 := by dsimp only [lam₀]; linarith
      rw [hl0, hl1, hl2]; simp
    have hLτ_u2 : L_τ u₂ = p₂ := by
      have hl1 : lam₁ u₂ = 0 := by
        dsimp only [lam₁, l₁_fn]
        simp only [PiLp.sub_apply]
        have : (u₂ 0 - u₀ 0) * (u₂ 2 - u₀ 2) - (u₂ 2 - u₀ 2) * (u₂ 0 - u₀ 0) = 0 := by ring
        rw [this, zero_div]
      have hl2 : lam₂ u₂ = 1 := by
        dsimp only [lam₂, l₂_fn]
        simp only [PiLp.sub_apply]
        exact div_self hD₂_ne
      rw [hLτ_bary u₂]
      have hl0 : lam₀ u₂ = 0 := by dsimp only [lam₀]; linarith
      rw [hl0, hl1, hl2]; simp

    have huq_diff : u_q - u₀ = a₁ • (u₁ - u₀) + a₂ • (u₂ - u₀) := by
      rw [huq_comb]
      have ha₀_eq : a₀ = 1 - a₁ - a₂ := by linarith
      rw [ha₀_eq]; module
    have hlam1_uq : lam₁ u_q = a₁ := by
      dsimp only [lam₁, l₁_fn]
      rw [huq_diff]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hD₂_ne]
      dsimp only [D₂]; ring
    have hlam2_uq : lam₂ u_q = a₂ := by
      dsimp only [lam₂, l₂_fn]
      rw [huq_diff]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hD₂_ne]
      dsimp only [D₂]; ring
    have hlam0_uq : lam₀ u_q = a₀ := by
      dsimp only [lam₀]; rw [hlam1_uq, hlam2_uq]; linarith
    have hLτ_uq : L_τ u_q = q := by
      rw [hLτ_bary u_q, hlam0_uq, hlam1_uq, hlam2_uq, ← hq_comb]

    have hLτ_on_slice : ∀ u : R3, u 1 = c →
        0 ≤ lam₀ u → 0 ≤ lam₁ u → 0 ≤ lam₂ u →
        L_τ u ∈ annTriSet τ ∧ β u = L_τ u := by
      intro u hu1 hl0 hl1 hl2
      have hmem : L_τ u ∈ annTriSet τ := by
        rw [hTri_eq_bary]
        exact ⟨lam₀ u, lam₁ u, lam₂ u, hl0, hl1, hl2, by dsimp only [lam₀]; ring, hLτ_bary u⟩
      have hΦ_L : Φ_col (L_τ u) = u := by
        rw [hEq_Aτ hmem, hLτ_bary u,
          hAff_bary3 A_τ (lam₀ u) (lam₁ u) (lam₂ u) (by dsimp only [lam₀]; ring),
          hu₀_A, hu₁_A, hu₂_A]
        ext i
        fin_cases i
        · change (lam₀ u • u₀ + lam₁ u • u₁ + lam₂ u • u₂) 0 = u 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            lam₀, lam₁, lam₂, l₁_fn, l₂_fn, PiLp.sub_apply]
          field_simp [hD₂_ne]
          dsimp only [D₂]; ring
        · change (lam₀ u • u₀ + lam₁ u • u₁ + lam₂ u • u₂) 1 = u 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hu₀_1, hu₁_1, hu₂_1, hu1, lam₀]
          ring
        · change (lam₀ u • u₀ + lam₁ u • u₁ + lam₂ u • u₂) 2 = u 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            lam₀, lam₁, lam₂, l₁_fn, l₂_fn, PiLp.sub_apply]
          field_simp [hD₂_ne]
          dsimp only [D₂]; ring
      refine ⟨hmem, ?_⟩
      calc β u = β (Φ_col (L_τ u)) := by rw [hΦ_L]
        _ = L_τ u := (hTri_slice (L_τ u) hmem).2

    
    have hCont_lam1 : Continuous lam₁ := by
      dsimp only [lam₁, l₁_fn]
      exact ((((hCont_coord 0).comp (continuous_id.sub continuous_const)).mul continuous_const).sub
        (((hCont_coord 2).comp (continuous_id.sub continuous_const)).mul continuous_const)).div_const _
    have hCont_lam2 : Continuous lam₂ := by
      dsimp only [lam₂, l₂_fn]
      exact ((continuous_const.mul ((hCont_coord 2).comp (continuous_id.sub continuous_const))).sub
        (continuous_const.mul ((hCont_coord 0).comp (continuous_id.sub continuous_const)))).div_const _
    have hCont_lam0 : Continuous lam₀ :=
      (continuous_const.sub hCont_lam1).sub hCont_lam2
    have hCont_Lτ : Continuous L_τ := by
      have : (L_τ : R3 → R3) = fun u => lam₀ u • p₀ + lam₁ u • p₁ + lam₂ u • p₂ := by
        funext u; exact hLτ_bary u
      rw [this]
      exact ((hCont_lam0.smul continuous_const).add (hCont_lam1.smul continuous_const)).add
        (hCont_lam2.smul continuous_const)

    let W_u : Set R3 :=
      U_mod ∩ ({u : R3 | 0 < lam₀ u} ∩ {u : R3 | 0 < lam₁ u} ∩
        {u : R3 | 0 < lam₂ u} ∩ {u : R3 | ‖L_τ u - q‖ < R_q / 2})
    have hOpen_Wu : IsOpen W_u :=
      hOpen_Umod.inter ((((isOpen_lt continuous_const hCont_lam0).inter
        (isOpen_lt continuous_const hCont_lam1)).inter
        (isOpen_lt continuous_const hCont_lam2)).inter
        (isOpen_lt (hCont_Lτ.sub continuous_const).norm continuous_const))
    have huq_Wu : u_q ∈ W_u := by
      refine ⟨huq_mod, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · change 0 < lam₀ u_q; rw [hlam0_uq]; exact ha₀_pos
      · change 0 < lam₁ u_q; rw [hlam1_uq]; exact ha₁_pos
      · change 0 < lam₂ u_q; rw [hlam2_uq]; exact ha₂_pos
      · change ‖L_τ u_q - q‖ < R_q / 2; rw [hLτ_uq, sub_self, norm_zero]; linarith
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hOpen_Wu u_q huq_Wu

    let G₀ : Set R3 := Metric.ball u_q ρ₁
    have hG₀_sub_Umod : G₀ ⊆ U_mod := fun u hu => (hρ₁_sub hu).1
    have hG₀_sub_sh : G₀ ⊆ plTorusShell r_sh_lo r_sh_hi :=
      Set.Subset.trans hG₀_sub_Umod hUmod_sub
    let δ_q : ℝ := R_q / (2 * (‖ν_τ‖ + 1))
    have hδ_q_pos : 0 < δ_q :=
      div_pos hRq_pos (by linarith [norm_nonneg ν_τ])

    obtain ⟨hν_ne, u_reg, s_reg, w_pos, w_neg,
        hureg_G₀, hureg_1, hsreg_Ioo,
        hwp_G₀, hwp_1, hβ_wp, hwn_G₀, hwn_1, hβ_wn⟩ :=
      hStep_RegHalfBall r_sh_lo r_sh_hi δ_q β cells_β G₀ u_q u₀ u₁ u₂ p₀ p₁ p₂ L_τ
        hδ_q_pos hPart_β hDet_β Metric.isOpen_ball (Metric.mem_ball_self hρ₁_pos) huq_1
        hG₀_sub_sh hu₀_1 hu₁_1 hu₂_1 hD₂_gt hLτ_u0 hLτ_u1 hLτ_u2
        (fun u hu hu1 =>
          let ⟨_, ⟨⟨⟨h0, h1⟩, h2⟩, _⟩⟩ := hρ₁_sub hu
          (hLτ_on_slice u hu1 (le_of_lt h0) (le_of_lt h1) (le_of_lt h2)).2)

    have hν_inner_pos : 0 < inner ℝ ν_τ ν_τ := by
      rw [real_inner_self_eq_norm_mul_norm]
      have hpos := norm_pos_iff.mpr hν_ne
      exact mul_pos hpos hpos

    let D_ρ₁ : Set R3 := {u : R3 | u ∈ G₀ ∧ u 1 = c}
    let Ω : Set (R3 × ℝ) := D_ρ₁ ×ˢ Set.Ioo (0 : ℝ) δ_q
    have hConv_D : Convex ℝ D_ρ₁ := by
      refine (convex_ball u_q ρ₁).inter ?_
      intro x hx y hy a b _ _ hab
      change (a • x + b • y) 1 = c
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        show x 1 = c from hx, show y 1 = c from hy]
      calc a * c + b * c = (a + b) * c := by ring
        _ = 1 * c := by rw [hab]
        _ = c := one_mul c
    have hPre_Ω : IsPreconnected Ω :=
      (hConv_D.prod (convex_Ioo (0 : ℝ) δ_q)).isPreconnected

    let G_pos : Set R3 := interior W_core ∩ O_pos
    let G_neg : Set R3 := interior W_core ∩ O_neg
    have hOpen_Gpos : IsOpen G_pos := isOpen_interior.inter hOpen_Opos
    have hOpen_Gneg : IsOpen G_neg := isOpen_interior.inter hOpen_Oneg
    have hDisj_G : Disjoint G_pos G_neg :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right hDisj_O
    have hGpos_sub_Upos : G_pos ⊆ U_pos := by
      rw [hUpos_eq]
      exact Set.inter_subset_inter_left _ interior_subset
    have hGneg_sub_Uneg : G_neg ⊆ U_neg := by
      rw [hUneg_eq]
      exact Set.inter_subset_inter_left _ interior_subset

    let Ψ_pos : R3 × ℝ → R3 := fun x => L_τ x.1 + x.2 • ν_τ
    let Ψ_neg : R3 × ℝ → R3 := fun x => L_τ x.1 - x.2 • ν_τ
    have hCont_Ψp : Continuous Ψ_pos :=
      (hCont_Lτ.comp continuous_fst).add (continuous_snd.smul continuous_const)
    have hCont_Ψn : Continuous Ψ_neg :=
      (hCont_Lτ.comp continuous_fst).sub (continuous_snd.smul continuous_const)

    have hΩ_union : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        ∀ x ∈ Ω, L_τ x.1 + (sgn * x.2) • ν_τ ∈ G_pos ∪ G_neg := by
      rintro sgn hsgn ⟨u, s⟩ ⟨⟨hu_G₀, hu1⟩, ⟨hs_pos, hs_lt⟩⟩
      obtain ⟨_, ⟨⟨⟨hl0, hl1⟩, hl2⟩, hL_dist⟩⟩ := hρ₁_sub hu_G₀
      have hL_dist' : ‖L_τ u - q‖ < R_q / 2 := hL_dist
      have hLu_mem : L_τ u ∈ annTriSet τ :=
        (hLτ_on_slice u hu1 (le_of_lt hl0) (le_of_lt hl1) (le_of_lt hl2)).1
      let z : R3 := L_τ u + (sgn * s) • ν_τ
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hz_ball : z ∈ Metric.ball q R_q := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsplit : z - q = (L_τ u - q) + (sgn * s) • ν_τ := by dsimp only [z]; abel
        rw [hsplit]
        have hstep_norm : ‖(sgn * s) • ν_τ‖ < R_q / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul, abs_of_pos hs_pos]
          have hden_pos : 0 < ‖ν_τ‖ + 1 := by linarith [norm_nonneg ν_τ]
          have hlt1 : ‖ν_τ‖ / (‖ν_τ‖ + 1) < 1 := (div_lt_one hden_pos).mpr (by linarith)
          have hcalc_δq : δ_q * ‖ν_τ‖ = (R_q / 2) * (‖ν_τ‖ / (‖ν_τ‖ + 1)) := by
            change (R_q / (2 * (‖ν_τ‖ + 1))) * ‖ν_τ‖ = _
            field_simp [ne_of_gt hden_pos]
          calc s * ‖ν_τ‖ < δ_q * ‖ν_τ‖ := by
                rcases eq_or_lt_of_le (norm_nonneg ν_τ) with h0 | hpos_n
                · exfalso; exact hν_ne (norm_eq_zero.mp h0.symm)
                · exact mul_lt_mul_of_pos_right hs_lt hpos_n
            _ = (R_q / 2) * (‖ν_τ‖ / (‖ν_τ‖ + 1)) := hcalc_δq
            _ < (R_q / 2) * 1 := mul_lt_mul_of_pos_left hlt1 (by linarith)
            _ = R_q / 2 := mul_one _
        linarith [norm_add_le (L_τ u - q) ((sgn * s) • ν_τ)]
      obtain ⟨hz_Vp, hz_intW, hz_F_imp⟩ := hBall_iso z hz_ball
      have hz_not_τ : z ∉ annTriSet τ := by
        intro hz_τ
        have h0 := hOrth_τ z hz_τ
        have hLu_0 := hOrth_τ (L_τ u) hLu_mem
        have hcalc : inner ℝ ν_τ (z - p₀) = (sgn * s) * inner ℝ ν_τ ν_τ := by
          have : z - p₀ = (L_τ u - p₀) + (sgn * s) • ν_τ := by dsimp only [z]; abel
          rw [this, inner_add_right, inner_smul_right, hLu_0, zero_add]
        rw [hcalc] at h0
        have hsgn_ne : sgn * s ≠ 0 :=
          mul_ne_zero (by rcases hsgn with rfl | rfl <;> norm_num) (ne_of_gt hs_pos)
        exact mul_ne_zero hsgn_ne (ne_of_gt hν_inner_pos) h0
      have hz_not_F : z ∉ F_core := fun hz_F => hz_not_τ (hz_F_imp hz_F)
      have hz_part : z ∈ U_pos ∪ U_neg := by
        rw [← hPart_Vp]
        exact ⟨hz_Vp, interior_subset hz_intW, hz_not_F⟩
      rcases hz_part with hz_up | hz_un
      · rw [hUpos_eq] at hz_up; exact Or.inl ⟨hz_intW, hz_up.2⟩
      · rw [hUneg_eq] at hz_un; exact Or.inr ⟨hz_intW, hz_un.2⟩

    have hReg_in_Ω : (u_reg, s_reg) ∈ Ω := ⟨⟨hureg_G₀, hureg_1⟩, hsreg_Ioo⟩

    
    have hCov_pos : Ω ⊆ Ψ_pos ⁻¹' G_pos ∪ Ψ_pos ⁻¹' G_neg := by
      intro x hx
      have hm := hΩ_union 1 (Or.inl rfl) x hx
      simpa only [Set.mem_union, Set.mem_preimage, Ψ_pos, one_mul] using hm
    have hHit_pos : (Ω ∩ Ψ_pos ⁻¹' G_pos).Nonempty := by
      refine ⟨(u_reg, s_reg), hReg_in_Ω, ?_⟩
      have hm := hCov_pos hReg_in_Ω
      have h_in_Opos : Ψ_pos (u_reg, s_reg) ∈ O_pos := by
        dsimp only [Ψ_pos]
        rw [← hβ_wp, hOpos_eq]
        exact ⟨w_pos, ⟨hG₀_sub_Umod hwp_G₀, hwp_1⟩, rfl⟩
      rcases hm with hp_hit | hn_hit
      · exact hp_hit
      · exfalso; exact Set.disjoint_left.mp hDisj_O h_in_Opos hn_hit.2
    have hAll_pos : Ω ⊆ Ψ_pos ⁻¹' G_pos :=
      hPre_Ω.subset_left_of_subset_union
        (hOpen_Gpos.preimage hCont_Ψp) (hOpen_Gneg.preimage hCont_Ψp)
        (hDisj_G.preimage Ψ_pos) hCov_pos hHit_pos

    
    have hCov_neg : Ω ⊆ Ψ_neg ⁻¹' G_neg ∪ Ψ_neg ⁻¹' G_pos := by
      intro x hx
      have hm := hΩ_union (-1) (Or.inr rfl) x hx
      have heq_neg : L_τ x.1 + ((-1 : ℝ) * x.2) • ν_τ = Ψ_neg x := by
        dsimp only [Ψ_neg]; rw [neg_one_mul, neg_smul, ← sub_eq_add_neg]
      rw [heq_neg] at hm
      exact hm.symm
    have hHit_neg : (Ω ∩ Ψ_neg ⁻¹' G_neg).Nonempty := by
      refine ⟨(u_reg, s_reg), hReg_in_Ω, ?_⟩
      have hm := hCov_neg hReg_in_Ω
      have h_in_Oneg : Ψ_neg (u_reg, s_reg) ∈ O_neg := by
        dsimp only [Ψ_neg]
        rw [← hβ_wn, hOneg_eq]
        exact ⟨w_neg, ⟨hG₀_sub_Umod hwn_G₀, hwn_1⟩, rfl⟩
      rcases hm with hn_hit | hp_hit
      · exact hn_hit
      · exfalso; exact Set.disjoint_left.mp hDisj_O hp_hit.2 h_in_Oneg
    have hAll_neg : Ω ⊆ Ψ_neg ⁻¹' G_neg :=
      hPre_Ω.subset_left_of_subset_union
        (hOpen_Gneg.preimage hCont_Ψn) (hOpen_Gpos.preimage hCont_Ψn)
        (hDisj_G.symm.preimage Ψ_neg) hCov_neg hHit_neg

    refine ⟨δ_q, hδ_q_pos, ?_⟩
    intro s hs_Ioo
    have huq_Ω : (u_q, s) ∈ Ω := ⟨⟨Metric.mem_ball_self hρ₁_pos, huq_1⟩, hs_Ioo⟩
    have hpos_mem : Ψ_pos (u_q, s) ∈ U_pos := hGpos_sub_Upos (hAll_pos huq_Ω)
    have hneg_mem : Ψ_neg (u_q, s) ∈ U_neg := hGneg_sub_Uneg (hAll_neg huq_Ω)
    dsimp only [Ψ_pos, Ψ_neg] at hpos_mem hneg_mem
    rw [hLτ_uq] at hpos_mem hneg_mem
    exact ⟨hpos_mem, hneg_mem⟩

  
  rcases hp_col with hp_in | hp_out
  · 
    have hp_col_in : p ∈ {y : R3 | y ∈ annSurfCarrier K ∧
        plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} :=
      ⟨hp.1, by linarith⟩
    rw [hCol_in] at hp_col_in
    rcases hp_col_in with ⟨v_p, ⟨hv_sh, hv0, hv1⟩, hβ_vp⟩
    have hv_sh_full : v_p ∈ plTorusShell (1 / 4) (5 / 16) :=
      ⟨by linarith [hv_sh.1], by linarith [hv_sh.2]⟩
    have hvp_eq : Φ_col p = v_p := by rw [← hβ_vp, hInv_βin v_p hv_sh_full]
    have hBand_in : ∀ y : R3,
        19 / 64 < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < 39 / 128 + δ_col →
        (y ∈ annSurfCarrier K ↔ y ∈ β_in '' {v : R3 |
          v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c}) := by
      intro y _ hhi
      have hiff : y ∈ annSurfCarrier K ↔
          y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} :=
        ⟨fun hy => ⟨hy, le_of_lt hhi⟩, fun hy => hy.1⟩
      rw [hiff, hCol_in]

    obtain ⟨U_mod, V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
        hOpen_Umod, _, hUmod_sub_sh, hVp_eq, hOpos_eq, hOneg_eq,
        hOpen_Vp, hp_in_Vp, hVp_sub_ball,
        hOpen_Opos, hOpen_Oneg, hDisj_O, hOpos_sub_Vp, hOneg_sub_Vp,
        hOpos_c, hOneg_c, hCut_rB, _,
        hUpos_eq, hUneg_eq, hDisj_U, hPart_Vp,
        hy_pos_mem, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
        hy_neg_mem, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩ :=
      hStep_BoxAndStar β_in (1 / 4) (5 / 16) (19 / 64) (39 / 128 + δ_col) (csus_rB r₁' δ_col)
        le_rfl (by norm_num) (le_of_lt hcol_in_hi) (by norm_num)
        hPA_βin hInj_βin hMaps_βin hInv_βin hBand_in
        (by rwa [hvp_eq]) (by rwa [hvp_eq]) (by rwa [hvp_eq])
        (by linarith [hp.2.1]) (by linarith)

    have hCut_rC_vac : csus_rC r₂' δ_col < plTorusDist (Φ_col p) →
        ∀ y ∈ V_p, csus_rC r₂' δ_col < plTorusDist (Φ_col y) := by
      intro hlt; exfalso; linarith

    refine ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
      hOpen_Vp, hp_in_Vp, hVp_sub_ball,
      hOpen_Opos, hOpen_Oneg, hDisj_O, hOpos_sub_Vp, hOneg_sub_Vp,
      hOpos_c, hOneg_c, hCut_rB, hCut_rC_vac,
      hUpos_eq, hUneg_eq, hDisj_U, hPart_Vp,
      hy_pos_mem, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
      hy_neg_mem, hCont_Hneg, hMaps_Hneg, hEnd_Hneg, ?_⟩
    intro τ hτ_mem q hq_mem hq_r1 hq_r2 hq_col
    have hq_W : q ∈ W_core := hF_sub_W (by
      have hq_Kf : q ∈ annSurfCarrier K_fcore := ⟨τ, hτ_mem, hq_mem.2.1⟩
      rwa [hCarr_Kf] at hq_Kf)
    have hq_intW : q ∈ interior W_core := by
      rw [hInt_W]; exact ⟨hq_W.1, hq_r1, hq_r2⟩
    have hq_lt_rB : plTorusDist (Φ_col q) < csus_rB r₁' δ_col := by
      rcases hq_col with hlt | hgt
      · exact hlt
      · exfalso
        have hq_Vp := hq_mem.1; rw [hVp_eq] at hq_Vp
        rcases hq_Vp with ⟨u, hu_mod, rfl⟩
        have hu_sh := hUmod_sub_sh hu_mod
        rw [hInv_βin u hu_sh] at hgt
        linarith [hu_sh.2]
    obtain ⟨⟨A_τ, hEq_Aτ⟩, _, _, _, hDich_rB, _, hDet_pos_imp⟩ := hTriProps_Kf τ hτ_mem
    have hAll_le_rB : ∀ y ∈ annTriSet τ, plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col := by
      rcases hDich_rB with hle | hge
      · exact hle
      · exfalso; linarith [hge q hq_mem.2.1]
    have hTri_slice_in : ∀ y ∈ annTriSet τ, (Φ_col y) 1 = c ∧ β_in (Φ_col y) = y := by
      intro y hy_τ
      have hy_Kf : y ∈ annSurfCarrier K_fcore := ⟨τ, hτ_mem, hy_τ⟩
      rw [hCarr_Kf] at hy_Kf
      have hy_col : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
          plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} :=
        ⟨hy_Kf.1, le_trans (hAll_le_rB y hy_τ) (le_of_lt hrB_lt_col)⟩
      rw [hCol_in] at hy_col
      rcases hy_col with ⟨v, ⟨hv_sh', _, hv1'⟩, rfl⟩
      have hv_full : v ∈ plTorusShell (1 / 4) (5 / 16) :=
        ⟨by linarith [hv_sh'.1], by linarith [hv_sh'.2]⟩
      rw [hInv_βin v hv_full]
      exact ⟨hv1', rfl⟩
    exact hStep_TriAlign (1 / 4) (5 / 16) β_in cells_βin
      U_mod V_p O_pos O_neg U_pos U_neg τ q A_τ
      hPart_βin hDet_βin hOpen_Umod hUmod_sub_sh hVp_eq hOpos_eq hOneg_eq
      hOpen_Vp hOpen_Opos hOpen_Oneg hDisj_O hUpos_eq hUneg_eq hPart_Vp hInv_βin
      hτ_mem hq_mem hq_intW hEq_Aτ hTri_slice_in (hDet_pos_imp (Or.inl hAll_le_rB))

  · 
    have hp_col_out : p ∈ {y : R3 | y ∈ annSurfCarrier K ∧
        57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} :=
      ⟨hp.1, by linarith⟩
    rw [hCol_out] at hp_col_out
    rcases hp_col_out with ⟨u_p0, ⟨hu_sh, hu0, hu1⟩, hβ_up0⟩
    have hu_sh_full : u_p0 ∈ plTorusShell (7 / 16) (1 / 2) :=
      ⟨by linarith [hu_sh.1], by linarith [hu_sh.2]⟩
    have hup0_eq : Φ_col p = u_p0 := by rw [← hβ_up0, hInv_βout u_p0 hu_sh_full]
    have hBand_out : ∀ y : R3,
        57 / 128 - δ_col < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < 29 / 64 →
        (y ∈ annSurfCarrier K ↔ y ∈ β_out '' {u : R3 |
          u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) := by
      intro y hlo _
      have hiff : y ∈ annSurfCarrier K ↔
          y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} :=
        ⟨fun hy => ⟨hy, le_of_lt hlo⟩, fun hy => hy.1⟩
      rw [hiff, hCol_out]

    obtain ⟨U_mod, V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
        hOpen_Umod, _, hUmod_sub_sh, hVp_eq, hOpos_eq, hOneg_eq,
        hOpen_Vp, hp_in_Vp, hVp_sub_ball,
        hOpen_Opos, hOpen_Oneg, hDisj_O, hOpos_sub_Vp, hOneg_sub_Vp,
        hOpos_c, hOneg_c, _, hCut_rC,
        hUpos_eq, hUneg_eq, hDisj_U, hPart_Vp,
        hy_pos_mem, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
        hy_neg_mem, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩ :=
      hStep_BoxAndStar β_out (7 / 16) (1 / 2) (57 / 128 - δ_col) (29 / 64) (csus_rC r₂' δ_col)
        (by norm_num) (le_of_lt hcol_out_lo) (by norm_num) le_rfl
        hPA_βout hInj_βout hMaps_βout hInv_βout hBand_out
        (by rwa [hup0_eq]) (by rwa [hup0_eq]) (by rwa [hup0_eq])
        (by linarith) (by linarith [hp.2.2])

    have hCut_rB_vac : plTorusDist (Φ_col p) < csus_rB r₁' δ_col →
        ∀ y ∈ V_p, plTorusDist (Φ_col y) < csus_rB r₁' δ_col := by
      intro hlt; exfalso; linarith

    refine ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
      hOpen_Vp, hp_in_Vp, hVp_sub_ball,
      hOpen_Opos, hOpen_Oneg, hDisj_O, hOpos_sub_Vp, hOneg_sub_Vp,
      hOpos_c, hOneg_c, hCut_rB_vac, hCut_rC,
      hUpos_eq, hUneg_eq, hDisj_U, hPart_Vp,
      hy_pos_mem, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
      hy_neg_mem, hCont_Hneg, hMaps_Hneg, hEnd_Hneg, ?_⟩
    intro τ hτ_mem q hq_mem hq_r1 hq_r2 hq_col
    have hq_W : q ∈ W_core := hF_sub_W (by
      have hq_Kf : q ∈ annSurfCarrier K_fcore := ⟨τ, hτ_mem, hq_mem.2.1⟩
      rwa [hCarr_Kf] at hq_Kf)
    have hq_intW : q ∈ interior W_core := by
      rw [hInt_W]; exact ⟨hq_W.1, hq_r1, hq_r2⟩
    have hq_gt_rC : csus_rC r₂' δ_col < plTorusDist (Φ_col q) := by
      rcases hq_col with hlt | hgt
      · exfalso
        have hq_Vp := hq_mem.1; rw [hVp_eq] at hq_Vp
        rcases hq_Vp with ⟨u, hu_mod, rfl⟩
        have hu_sh := hUmod_sub_sh hu_mod
        rw [hInv_βout u hu_sh] at hlt
        linarith [hu_sh.1]
      · exact hgt
    obtain ⟨⟨A_τ, hEq_Aτ⟩, _, _, _, _, hDich_rC, hDet_pos_imp⟩ := hTriProps_Kf τ hτ_mem
    have hAll_ge_rC : ∀ y ∈ annTriSet τ, csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) := by
      rcases hDich_rC with hle | hge
      · exfalso; linarith [hle q hq_mem.2.1]
      · exact hge
    have hTri_slice_out : ∀ y ∈ annTriSet τ, (Φ_col y) 1 = c ∧ β_out (Φ_col y) = y := by
      intro y hy_τ
      have hy_Kf : y ∈ annSurfCarrier K_fcore := ⟨τ, hτ_mem, hy_τ⟩
      rw [hCarr_Kf] at hy_Kf
      have hy_col : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
          57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} :=
        ⟨hy_Kf.1, le_trans (le_of_lt hcol_lt_rC) (hAll_ge_rC y hy_τ)⟩
      rw [hCol_out] at hy_col
      rcases hy_col with ⟨u, ⟨hu_sh', _, hu1'⟩, rfl⟩
      have hu_full : u ∈ plTorusShell (7 / 16) (1 / 2) :=
        ⟨by linarith [hu_sh'.1], by linarith [hu_sh'.2]⟩
      rw [hInv_βout u hu_full]
      exact ⟨hu1', rfl⟩
    exact hStep_TriAlign (7 / 16) (1 / 2) β_out cells_βout
      U_mod V_p O_pos O_neg U_pos U_neg τ q A_τ
      hPart_βout hDet_βout hOpen_Umod hUmod_sub_sh hVp_eq hOpos_eq hOneg_eq
      hOpen_Vp hOpen_Opos hOpen_Oneg hDisj_O hUpos_eq hUneg_eq hPart_Vp hInv_βout
      hτ_mem hq_mem hq_intW hEq_Aτ hTri_slice_out (hDet_pos_imp (Or.inr hAll_ge_rC))


theorem csus_coh_unified_calibrated_charts_and_nesting : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3),
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        r₁ < plTorusDist (Φ_col p) →
        plTorusDist (Φ_col p) < r₂ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (ρ : ℝ) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3) (ε_p : ℝ)
            (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsInteriorConeChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col r₁ r₂ K_fcore p ε
              ρ V_γ α_hat α_hat_inv ε_p V_p U_pos U_neg y_pos y_neg H_pos H_neg) →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        (plTorusDist (Φ_col p) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col p)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsCollarHalfChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore p ε
              V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg) →
      csus_coh_HasUnifiedHalfCharts
        (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore :=
by
  classical
  intro V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box cells_βin cells_βout
    K K_fcore hOri_βout hMaps_βout hOri_βin hMaps_βin hInv_βout hInv_βin hc hδ_pos hδ_le
    hCol_out hCol_in hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi hTrim hIntCone hColCharts
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  have hCont_βout : ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) := hOri_βout.1
  have hCont_βin : ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) := hOri_βin.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOri_Kf, hCarr_Kf, _, _, hTriProps_Kf⟩ := hTrim
  have hPF_shell : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b → b ≤ 1 / 2 →
      {u : R3 | u ∈ plTorusShell a b ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c a b ∧
      ∀ u ∈ planarFrame c a b, plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro a b _ _ hb
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
    have hDist : ∀ u ∈ planarFrame c a b, 0 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      intro u ⟨_, hu_hi, hu1⟩
      have h_u0_2 : |u 0 - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) (le_trans hu_hi hb)
      have h_u0_ge : 3 / 2 ≤ u 0 := by
        have h1 := (abs_le.mp h_u0_2).1
        linarith only [h1]
      have h_u0_nn : 0 ≤ u 0 := by linarith only [h_u0_ge]
      have h_abs_u0 : |u 0| = u 0 := abs_of_nonneg h_u0_nn
      have h_abs_u1 : |u 1| < 1 / 64 := by rw [hu1]; exact hc_abs
      have h_max01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [h_abs_u0]
        exact max_eq_left (by linarith only [h_u0_ge, h_abs_u1])
      refine ⟨h_u0_nn, ?_⟩
      dsimp [plTorusDist]
      rw [h_max01]
    refine ⟨?_, fun u hu => (hDist u hu).2⟩
    ext u
    constructor
    · rintro ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩
      have h_m_2 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) (le_trans hu_hi hb)
      have h_m_ge : 3 / 2 ≤ max (|u 0|) (|u 1|) := by
        have h1 := (abs_le.mp h_m_2).1
        linarith only [h1]
      have h_abs_u1 : |u 1| < 1 / 64 := by rw [hu1]; exact hc_abs
      have h_u0_ge : 3 / 2 ≤ |u 0| := by
        rcases le_max_iff.mp h_m_ge with h0 | h1
        · exact h0
        · exfalso; linarith only [h1, h_abs_u1]
      have h_max01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [max_eq_left (by linarith only [h_u0_ge, h_abs_u1]), abs_of_nonneg hu0]
      have h_dist_eq : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        dsimp [plTorusDist]; rw [h_max01]
      exact ⟨by rwa [← h_dist_eq], by rwa [← h_dist_eq], hu1⟩
    · intro hu_pf
      obtain ⟨hu0_nn, hu_dist⟩ := hDist u hu_pf
      exact ⟨⟨by rw [hu_dist]; exact hu_pf.1, by rw [hu_dist]; exact hu_pf.2.1⟩, hu0_nn, hu_pf.2.2⟩
  have hrb_def : r_b = (1 / 3 : ℝ) * r₁' + (2 / 3 : ℝ) * (39 / 128 + δ_col) := rfl
  have hrc_def : r_c = (2 / 3 : ℝ) * (57 / 128 - δ_col) + (1 / 3 : ℝ) * r₂' := rfl
  have hr₁_lt_rb : r₁ < r_b := by linarith only [hrb_def, hr₁_r₁', hr₁'_col]
  have hrb_lt_col : r_b < 39 / 128 + δ_col := by linarith only [hrb_def, hr₁'_col]
  have hrb_gt_14 : 1 / 4 < r_b := by linarith only [hr₁_lo, hr₁_lt_rb]
  have hrb_lt_516 : r_b < 5 / 16 := by linarith only [hrb_lt_col, hδ_le]
  have hrb_pos : 0 < r_b := by linarith only [hrb_gt_14]
  have hcol_lt_rc : 57 / 128 - δ_col < r_c := by linarith only [hrc_def, hcol_r₂']
  have hrc_lt_r₂ : r_c < r₂ := by linarith only [hrc_def, hcol_r₂', hr₂'_r₂]
  have hrc_gt_716 : 7 / 16 < r_c := by linarith only [hcol_lt_rc, hδ_le]
  have hrc_lt_12 : r_c < 1 / 2 := by linarith only [hrc_lt_r₂, hr₂_hi]
  have hrc_pos : 0 < r_c := by linarith only [hrc_gt_716]
  have hrb_lt_rc : r_b < r_c := by linarith only [hrb_lt_516, hrc_gt_716]
  have hr₁_gt_1964 : 19 / 64 < r₁ := by linarith only [hr₁_lo]
  have hcol_in_le_516 : 39 / 128 + δ_col ≤ 5 / 16 := by linarith only [hδ_le]
  have hcol_out_ge_716 : 7 / 16 ≤ 57 / 128 - δ_col := by linarith only [hδ_le]
  have hr₂_lt_2964 : r₂ < 29 / 64 := by linarith only [hr₂_hi]
  have hrb_lt_r₂ : r_b < r₂ := by linarith only [hrb_lt_rc, hrc_lt_r₂]
  have hr₁_lt_rc : r₁ < r_c := by linarith only [hr₁_lt_rb, hrb_lt_rc]
  have hNotSeg : ∀ (u v w q : R3) (cu cv cw : ℝ),
      ¬ Collinear ℝ ({u, v, w} : Set R3) →
      cu + cv + cw = 1 → 0 < cw →
      q = cu • u + cv • v + cw • w →
      q ∉ segment ℝ u v := by
    intro u v w q cu cv cw hNC hsum hcw hq hmem
    rw [segment_eq_image] at hmem
    rcases hmem with ⟨t, _, hseg⟩
    dsimp only at hseg
    have hcu : cu = 1 - cv - cw := by linarith only [hsum]
    have hrel : cw • (w - u) = (t - cv) • (v - u) := by
      calc cw • (w - u)
          = (cu • u + cv • v + cw • w) - ((1 - t) • u + t • v) + (t - cv) • (v - u) := by
              rw [hcu]; module
        _ = q - q + (t - cv) • (v - u) := by rw [← hq, hseg]
        _ = (t - cv) • (v - u) := by simp
    have hcw_ne : cw ≠ 0 := ne_of_gt hcw
    have hw_eq : w = (cw⁻¹ * (t - cv)) • (v - u) + u := by
      have h1 : w - u = cw⁻¹ • ((t - cv) • (v - u)) := by
        rw [← hrel, inv_smul_smul₀ hcw_ne]
      rw [smul_smul] at h1
      exact eq_add_of_sub_eq h1
    apply hNC
    rw [collinear_iff_of_mem (by simp : u ∈ ({u, v, w} : Set R3))]
    refine ⟨v - u, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · exact ⟨cw⁻¹ * (t - cv), by simpa [vadd_eq_add] using hw_eq⟩
  have hNudge : ∀ τ ∈ K_fcore, ∀ y₀ ∈ annTriSet τ,
      r₁ ≤ plTorusDist (Φ_col y₀) → plTorusDist (Φ_col y₀) ≤ r₂ →
      ∀ r₀ : ℝ, 0 < r₀ →
        ∃ q ∈ Metric.ball y₀ r₀ ∩ csus_tsl_triRelInt τ,
          r₁ < plTorusDist (Φ_col q) ∧
          plTorusDist (Φ_col q) < r₂ ∧
          (plTorusDist (Φ_col y₀) < r_b → plTorusDist (Φ_col q) < r_b) ∧
          (r_c < plTorusDist (Φ_col y₀) → r_c < plTorusDist (Φ_col q)) := by
    intro τ hτ y₀ hy₀ hy₀_lo hy₀_hi r₀ hr₀
    have hNC_τ : ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := hOri_Kf.2.2.1 τ hτ
    obtain ⟨_, ⟨g_r, hg_r⟩, hm_lo, hm_hi, hCut_b, hCut_c, _⟩ := hTriProps_Kf τ hτ
    let a := τ.1
    let b := τ.2.1
    let d := τ.2.2
    let m_τ : R3 := (1 / 3 : ℝ) • (a + b + d)
    have hm_mem : m_τ ∈ annTriSet τ := by
      have ha_mem : a ∈ annTriSet τ := subset_convexHull ℝ _ (by simp [a])
      have hb_mem : b ∈ annTriSet τ := subset_convexHull ℝ _ (by simp [b])
      have hd_mem : d ∈ annTriSet τ := subset_convexHull ℝ _ (by simp [d])
      have hbd_mem : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • d ∈ annTriSet τ :=
        (convex_convexHull ℝ _) hb_mem hd_mem (by norm_num) (by norm_num) (by norm_num)
      have hm_eq : m_τ = (1 / 3 : ℝ) • a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • d) := by
        dsimp [m_τ]; module
      rw [hm_eq]
      exact (convex_convexHull ℝ _) ha_mem hbd_mem (by norm_num) (by norm_num) (by norm_num)
    have hbary_sub : annTriSet τ ⊆ {y : R3 | ∃ l₀ l₁ l₂ : ℝ,
        0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ l₀ + l₁ + l₂ = 1 ∧ y = l₀ • a + l₁ • b + l₂ • d} := by
      refine convexHull_min ?_ ?_
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [a]⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [b]⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp [d]⟩
      · rintro y₁ ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩
          y₂ ⟨k₀, k₁, k₂, hk₀, hk₁, hk₂, hksum, rfl⟩ u v hu hv huv
        refine ⟨u * l₀ + v * k₀, u * l₁ + v * k₁, u * l₂ + v * k₂,
          add_nonneg (mul_nonneg hu hl₀) (mul_nonneg hv hk₀),
          add_nonneg (mul_nonneg hu hl₁) (mul_nonneg hv hk₁),
          add_nonneg (mul_nonneg hu hl₂) (mul_nonneg hv hk₂),
          by linear_combination u * hlsum + v * hksum + huv, ?_⟩
        module
    obtain ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, hy₀_eq⟩ := hbary_sub hy₀
    let den : ℝ := ‖m_τ - y₀‖ + 1
    have hnorm_nn : 0 ≤ ‖m_τ - y₀‖ := norm_nonneg _
    have hden_pos : 0 < den := by dsimp [den]; linarith only [hnorm_nn]
    let μ : ℝ := (1 / 2 : ℝ) * min 1 (r₀ / den)
    have hμ_pos : 0 < μ := by
      dsimp [μ]
      exact mul_pos (by norm_num) (lt_min zero_lt_one (div_pos hr₀ hden_pos))
    have hμ_le : μ ≤ 1 / 2 := by
      dsimp [μ]
      have hmin_le : min 1 (r₀ / den) ≤ 1 := min_le_left _ _
      linarith only [hmin_le]
    have h1μ_pos : 0 < 1 - μ := by linarith only [hμ_le]
    let q : R3 := (1 - μ) • y₀ + μ • m_τ
    have hq_ball : q ∈ Metric.ball y₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hq_sub : q - y₀ = μ • (m_τ - y₀) := by dsimp [q]; module
      rw [hq_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hμ_pos)]
      have hμ_div : μ ≤ (1 / 2 : ℝ) * (r₀ / den) := by
        dsimp [μ]
        have hmin_r : min 1 (r₀ / den) ≤ r₀ / den := min_le_right _ _
        linarith only [hmin_r]
      have hmul1 : μ * ‖m_τ - y₀‖ ≤ ((1 / 2 : ℝ) * (r₀ / den)) * ‖m_τ - y₀‖ :=
        mul_le_mul_of_nonneg_right hμ_div hnorm_nn
      have hfrac_le : ‖m_τ - y₀‖ / den ≤ 1 := by
        rw [div_le_one hden_pos]
        dsimp [den]; linarith only
      have hmul2 : ((1 / 2 : ℝ) * (r₀ / den)) * ‖m_τ - y₀‖ = (r₀ / 2) * (‖m_τ - y₀‖ / den) := by
        ring
      have hmul3 : (r₀ / 2) * (‖m_τ - y₀‖ / den) ≤ (r₀ / 2) * 1 :=
        mul_le_mul_of_nonneg_left hfrac_le (by linarith only [hr₀])
      linarith only [hmul1, hmul2, hmul3, hr₀]
    have hq_tri : q ∈ annTriSet τ :=
      (convex_convexHull ℝ _) hy₀ hm_mem (le_of_lt h1μ_pos) (le_of_lt hμ_pos) (by ring)
    let α₀ : ℝ := (1 - μ) * l₀ + μ / 3
    let α₁ : ℝ := (1 - μ) * l₁ + μ / 3
    let α₂ : ℝ := (1 - μ) * l₂ + μ / 3
    have hμ3_pos : 0 < μ / 3 := div_pos hμ_pos (by norm_num)
    have hα₀ : 0 < α₀ := add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1μ_pos) hl₀) hμ3_pos
    have hα₁ : 0 < α₁ := add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1μ_pos) hl₁) hμ3_pos
    have hα₂ : 0 < α₂ := add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h1μ_pos) hl₂) hμ3_pos
    have hα_sum : α₀ + α₁ + α₂ = 1 := by
      dsimp [α₀, α₁, α₂]; linear_combination (1 - μ) * hlsum
    have hq_bary : q = α₀ • a + α₁ • b + α₂ • d := by
      dsimp [q, m_τ, α₀, α₁, α₂]
      rw [hy₀_eq]
      module
    have hq_rel : q ∈ csus_tsl_triRelInt τ := by
      refine ⟨hq_tri, ?_, ?_, ?_⟩
      · exact hNotSeg a b d q α₀ α₁ α₂ hNC_τ hα_sum hα₂ hq_bary
      · have hNC_bda : ¬ Collinear ℝ ({b, d, a} : Set R3) := by
          have hset : ({b, d, a} : Set R3) = {a, b, d} := by ext x; simp; tauto
          rw [hset]; exact hNC_τ
        have hq_bda : q = α₁ • b + α₂ • d + α₀ • a := by rw [hq_bary]; abel
        exact hNotSeg b d a q α₁ α₂ α₀ hNC_bda (by linarith only [hα_sum]) hα₀ hq_bda
      · have hNC_dab : ¬ Collinear ℝ ({d, a, b} : Set R3) := by
          have hset : ({d, a, b} : Set R3) = {a, b, d} := by ext x; simp; tauto
          rw [hset]; exact hNC_τ
        have hq_dab : q = α₂ • d + α₀ • a + α₁ • b := by rw [hq_bary]; abel
        exact hNotSeg d a b q α₂ α₀ α₁ hNC_dab (by linarith only [hα_sum]) hα₁ hq_dab
    have hq_rad : plTorusDist (Φ_col q) =
        (1 - μ) * plTorusDist (Φ_col y₀) + μ * plTorusDist (Φ_col m_τ) := by
      have hgq : plTorusDist (Φ_col q) = g_r q := hg_r hq_tri
      have hgy₀ : plTorusDist (Φ_col y₀) = g_r y₀ := hg_r hy₀
      have hgm : plTorusDist (Φ_col m_τ) = g_r m_τ := hg_r hm_mem
      rw [hgq, hgy₀, hgm]
      have hlm : q = AffineMap.lineMap y₀ m_τ μ := by
        dsimp [q]; rw [AffineMap.lineMap_apply_module]
      rw [hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp [smul_eq_mul]
    refine ⟨q, ⟨hq_ball, hq_rel⟩, ?_, ?_, ?_, ?_⟩
    · rw [hq_rad]
      calc r₁ = (1 - μ) * r₁ + μ * r₁ := by ring
        _ < (1 - μ) * plTorusDist (Φ_col y₀) + μ * plTorusDist (Φ_col m_τ) :=
          add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left hy₀_lo (le_of_lt h1μ_pos))
            (mul_lt_mul_of_pos_left hm_lo hμ_pos)
    · rw [hq_rad]
      calc (1 - μ) * plTorusDist (Φ_col y₀) + μ * plTorusDist (Φ_col m_τ)
          < (1 - μ) * r₂ + μ * r₂ :=
            add_lt_add_of_le_of_lt
              (mul_le_mul_of_nonneg_left hy₀_hi (le_of_lt h1μ_pos))
              (mul_lt_mul_of_pos_left hm_hi hμ_pos)
        _ = r₂ := by ring
    · intro hy₀_lt_rb
      have hm_le_rb : plTorusDist (Φ_col m_τ) ≤ r_b := by
        rcases hCut_b with h_le | h_ge
        · exact h_le m_τ hm_mem
        · exfalso
          have hge := h_ge y₀ hy₀
          linarith only [hy₀_lt_rb, hge]
      rw [hq_rad]
      calc (1 - μ) * plTorusDist (Φ_col y₀) + μ * plTorusDist (Φ_col m_τ)
          < (1 - μ) * r_b + μ * r_b :=
            add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left hy₀_lt_rb h1μ_pos)
              (mul_le_mul_of_nonneg_left hm_le_rb (le_of_lt hμ_pos))
        _ = r_b := by ring
    · intro hy₀_gt_rc
      have hm_ge_rc : r_c ≤ plTorusDist (Φ_col m_τ) := by
        rcases hCut_c with h_le | h_ge
        · exfalso
          have hle := h_le y₀ hy₀
          linarith only [hy₀_gt_rc, hle]
        · exact h_ge m_τ hm_mem
      rw [hq_rad]
      calc r_c = (1 - μ) * r_c + μ * r_c := by ring
        _ < (1 - μ) * plTorusDist (Φ_col y₀) + μ * plTorusDist (Φ_col m_τ) :=
          add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hy₀_gt_rc h1μ_pos)
            (mul_le_mul_of_nonneg_left hm_ge_rc (le_of_lt hμ_pos))
  have hPushHalf : ∀ (O₁ O₂ U' : Set R3) (y₀' z₀ : R3) (H' : ℝ × R3 → R3),
      IsOpen O₁ → IsOpen O₂ → Disjoint O₁ O₂ →
      U' ⊆ O₁ ∪ O₂ →
      ContinuousOn H' (Set.Icc (0 : ℝ) 1 ×ˢ U') →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U', H' (s, y) ∈ U') →
      (∀ y ∈ U', H' (0, y) = y ∧ H' (1, y) = y₀') →
      z₀ ∈ U' → z₀ ∈ O₁ →
      U' ⊆ O₁ := by
    intro O₁ O₂ U' y₀' z₀ H' hO₁ hO₂ hDisj hSub hCont hMaps hEnd hz₀_U hz₀_O₁
    have hPath : ∀ y ∈ U',
        ((fun s : ℝ => H' (s, y)) '' Set.Icc (0 : ℝ) 1 ∩ O₁).Nonempty →
        (fun s : ℝ => H' (s, y)) '' Set.Icc (0 : ℝ) 1 ⊆ O₁ := by
      intro y hy hne
      have hCont_γ : ContinuousOn (fun s : ℝ => H' (s, y)) (Set.Icc (0 : ℝ) 1) :=
        hCont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨hs, hy⟩)
      have hPre : IsPreconnected ((fun s : ℝ => H' (s, y)) '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image _ hCont_γ
      have hSubP : (fun s : ℝ => H' (s, y)) '' Set.Icc (0 : ℝ) 1 ⊆ O₁ ∪ O₂ := by
        rintro _ ⟨s, hs, rfl⟩
        exact hSub (hMaps s hs y hy)
      exact hPre.subset_left_of_subset_union hO₁ hO₂ hDisj hSubP hne
    have hy₀'_O₁ : y₀' ∈ O₁ := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hSubZ := hPath z₀ hz₀_U ⟨z₀, ⟨0, h0_mem, (hEnd z₀ hz₀_U).1⟩, hz₀_O₁⟩
      exact hSubZ ⟨1, h1_mem, (hEnd z₀ hz₀_U).2⟩
    intro y hy
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hSubY := hPath y hy ⟨y₀', ⟨1, h1_mem, (hEnd y hy).2⟩, hy₀'_O₁⟩
    exact hSubY ⟨0, h0_mem, (hEnd y hy).1⟩
  have hConj1 : ∀ p' ∈ F_core, ∀ p ∈ F_core, ∀ (ε' ε : ℝ),
      ∀ (V' O_pos' O_neg' U_pos' U_neg' : Set R3) (y_pos' y_neg' : R3) (H_pos' H_neg' : ℝ × R3 → R3),
      ∀ (V O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
        csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p' ε'
          V' O_pos' O_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg' →
        csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
          V O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg →
        V' ⊆ V →
        U_pos' ⊆ U_pos ∧ U_neg' ⊆ U_neg := by
    intro p' hp' p _ ε' ε V' O_pos' O_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg'
      V O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg hCal' hCal hV_sub
    obtain ⟨hOpen_V', hp'_V', _, _, _, _, _, _, hUp'_eq, hUn'_eq, _, hPart_U',
      _, hCont_Hp', hMaps_Hp', hEnd_Hp', _, hCont_Hn', hMaps_Hn', hEnd_Hn', hNorm'⟩ := hCal'
    obtain ⟨_, _, _, hOpen_Op, hOpen_On, hDisj_O, _, _, hUp_eq, hUn_eq, _, hPart_U,
      _, _, _, _, _, _, _, _, hNorm⟩ := hCal
    have hp'_carr : p' ∈ annSurfCarrier K_fcore := by rw [hCarr_Kf]; exact hp'
    obtain ⟨τ, hτ, hp'_τ⟩ := hp'_carr
    obtain ⟨r₀, hr₀, hball_V'⟩ := Metric.isOpen_iff.mp hOpen_V' p' hp'_V'
    obtain ⟨q_star, ⟨hq_ball, hq_rel⟩, hq_lo, hq_hi, _, _⟩ :=
      hNudge τ hτ p' hp'_τ hp'.2.1 hp'.2.2 r₀ hr₀
    have hq_V' : q_star ∈ V' := hball_V' hq_ball
    have hq_V : q_star ∈ V := hV_sub hq_V'
    obtain ⟨δ₁, hδ₁_pos, hRay₁⟩ := hNorm' τ hτ q_star ⟨hq_V', hq_rel⟩ hq_lo hq_hi
    obtain ⟨δ₂, hδ₂_pos, hRay₂⟩ := hNorm τ hτ q_star ⟨hq_V, hq_rel⟩ hq_lo hq_hi
    let s_star : ℝ := (1 / 2 : ℝ) * min δ₁ δ₂
    have hs_pos : 0 < s_star := mul_pos (by norm_num) (lt_min hδ₁_pos hδ₂_pos)
    have hs_lt₁ : s_star < δ₁ := by
      have hmin₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
      dsimp [s_star]; linarith only [hδ₁_pos, hmin₁]
    have hs_lt₂ : s_star < δ₂ := by
      have hmin₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
      dsimp [s_star]; linarith only [hδ₂_pos, hmin₂]
    obtain ⟨hzp_U', hzn_U'⟩ := hRay₁ s_star ⟨hs_pos, hs_lt₁⟩
    obtain ⟨hzp_U, hzn_U⟩ := hRay₂ s_star ⟨hs_pos, hs_lt₂⟩
    have hzp_Op : q_star + s_star • csus_tsl_triNormal σ_ori τ ∈ O_pos := by
      rw [hUp_eq] at hzp_U; exact hzp_U.2
    have hzn_On : q_star - s_star • csus_tsl_triNormal σ_ori τ ∈ O_neg := by
      rw [hUn_eq] at hzn_U; exact hzn_U.2
    have hUnion_sub : U_pos' ∪ U_neg' ⊆ O_pos ∪ O_neg := by
      intro y hy
      rw [← hPart_U'] at hy
      have hy_V : y ∈ V ∩ (W_core \ F_core) := ⟨hV_sub hy.1, hy.2⟩
      rw [hPart_U, hUp_eq, hUn_eq] at hy_V
      rcases hy_V with ⟨_, hy_Op⟩ | ⟨_, hy_On⟩
      · exact Or.inl hy_Op
      · exact Or.inr hy_On
    have hSub_Up_Op : U_pos' ⊆ O_pos :=
      hPushHalf O_pos O_neg U_pos' y_pos' (q_star + s_star • csus_tsl_triNormal σ_ori τ) H_pos'
        hOpen_Op hOpen_On hDisj_O
        (fun y hy => hUnion_sub (Or.inl hy))
        hCont_Hp' hMaps_Hp' hEnd_Hp' hzp_U' hzp_Op
    have hSub_Un_On : U_neg' ⊆ O_neg :=
      hPushHalf O_neg O_pos U_neg' y_neg' (q_star - s_star • csus_tsl_triNormal σ_ori τ) H_neg'
        hOpen_On hOpen_Op hDisj_O.symm
        (fun y hy => (Set.union_comm O_pos O_neg) ▸ hUnion_sub (Or.inr hy))
        hCont_Hn' hMaps_Hn' hEnd_Hn' hzn_U' hzn_On
    refine ⟨?_, ?_⟩
    · intro y hy
      have hy_W : y ∈ W_core := by rw [hUp'_eq] at hy; exact hy.1
      rw [hUp_eq]; exact ⟨hy_W, hSub_Up_Op hy⟩
    · intro y hy
      have hy_W : y ∈ W_core := by rw [hUn'_eq] at hy; exact hy.1
      rw [hUn_eq]; exact ⟨hy_W, hSub_Un_On hy⟩
  have hConj2 : ∀ p ∈ F_core, r₁ < plTorusDist (Φ_col p) → plTorusDist (Φ_col p) < r₂ →
      ∀ ε : ℝ, 0 < ε →
        ∃ (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          Convex ℝ V_p ∧
          csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
            V_p U_pos U_neg U_pos U_neg y_pos y_neg H_pos H_neg := by
    intro p hp hr₁_p hr₂_p ε hε
    obtain ⟨ρ, V_γ, α_hat, α_hat_inv, ε_p, V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hCone⟩ :=
      hIntCone p hp hr₁_p hr₂_p ε hε
    obtain ⟨_, _, hVp_eq, _, _, _, _, _, _, _, _, _, _, hCal⟩ := hCone
    have hConv_Vp : Convex ℝ V_p := by
      rw [hVp_eq]
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab i
      have hu₁ : |(y₁ - p) i| < ρ := hy₁ i
      have hu₂ : |(y₂ - p) i| < ρ := hy₂ i
      have hp_ab : p = a • p + b • p := by
        rw [← add_smul, hab, one_smul]
      have hvec : (a • y₁ + b • y₂) - p = a • (y₁ - p) + b • (y₂ - p) := by
        nth_rw 1 [hp_ab]
        module
      have hcoord : ((a • y₁ + b • y₂) - p) i = a * ((y₁ - p) i) + b * ((y₂ - p) i) := by
        rw [hvec]
        simp [smul_eq_mul]
      rw [hcoord]
      have htri : |a * ((y₁ - p) i) + b * ((y₂ - p) i)| ≤ a * |(y₁ - p) i| + b * |(y₂ - p) i| := by
        calc |a * ((y₁ - p) i) + b * ((y₂ - p) i)|
            ≤ |a * ((y₁ - p) i)| + |b * ((y₂ - p) i)| := abs_add_le _ _
          _ = a * |(y₁ - p) i| + b * |(y₂ - p) i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hab_ρ : a * ρ + b * ρ = ρ := by linear_combination ρ * hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith only [hab]
        subst hb1
        linarith only [htri, hu₂]
      · have h1 : a * |(y₁ - p) i| < a * ρ := mul_lt_mul_of_pos_left hu₁ ha_pos
        have h2 : b * |(y₂ - p) i| ≤ b * ρ := mul_le_mul_of_nonneg_left (le_of_lt hu₂) hb
        linarith only [htri, h1, h2, hab_ρ]
    exact ⟨V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hConv_Vp, hCal⟩
  let γ_rad : R3 → ℝ → ℝ → R3 := fun u_p r_star s =>
    BraidClosure.mkR3 (2 + (s / r_star) * (u_p 0 - 2)) c ((s / r_star) * u_p 2)
  have hCont_γrad : ∀ (u_p : R3) (r_star : ℝ), Continuous (γ_rad u_p r_star) := by
    intro u_p r_star
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [γ_rad, BraidClosure.mkR3]
    · exact continuous_const.add ((continuous_id.div_const r_star).mul continuous_const)
    · exact continuous_const
    · exact (continuous_id.div_const r_star).mul continuous_const
  have hId_γrad : ∀ (u_p : R3) (r_star : ℝ), 0 < r_star → u_p 1 = c →
      γ_rad u_p r_star r_star = u_p := by
    intro u_p r_star hr_pos hup1
    have hr_ne : r_star ≠ 0 := ne_of_gt hr_pos
    ext i
    fin_cases i <;> simp [γ_rad, BraidClosure.mkR3, hup1, hr_ne]
  have hShell_γrad : ∀ (u_p : R3) (r_star : ℝ), 0 < r_star → u_p 1 = c →
      max (|u_p 0 - 2|) (|u_p 2|) = r_star →
      ∀ (a b s : ℝ), 1 / 4 ≤ a → a ≤ s → s ≤ b → b ≤ 1 / 2 →
        γ_rad u_p r_star s ∈ plTorusShell a b ∧
        0 ≤ (γ_rad u_p r_star s) 0 ∧
        (γ_rad u_p r_star s) 1 = c ∧
        plTorusDist (γ_rad u_p r_star s) = s := by
    intro u_p r_star hr_pos _ hup_rad a b s ha has hsb hb
    have hs_pos : 0 < s := by linarith only [ha, has]
    have hlam_pos : 0 < s / r_star := div_pos hs_pos hr_pos
    have hr_ne : r_star ≠ 0 := ne_of_gt hr_pos
    let w : R3 := γ_rad u_p r_star s
    have hw0 : w 0 - 2 = (s / r_star) * (u_p 0 - 2) := by
      change (2 + (s / r_star) * (u_p 0 - 2)) - 2 = (s / r_star) * (u_p 0 - 2)
      ring
    have hw1 : w 1 = c := rfl
    have hw2 : w 2 = (s / r_star) * u_p 2 := rfl
    have hw_max : max (|w 0 - 2|) (|w 2|) = s := by
      rw [hw0, hw2, abs_mul, abs_mul, abs_of_pos hlam_pos,
          ← mul_max_of_nonneg _ _ (le_of_lt hlam_pos), hup_rad, div_mul_cancel₀ s hr_ne]
    have hw_pf : w ∈ planarFrame c a b := ⟨by rw [hw_max]; exact has, by rw [hw_max]; exact hsb, hw1⟩
    obtain ⟨hPF_eq, hPF_dist⟩ := hPF_shell a b ha (le_trans has hsb) hb
    have hw_set : w ∈ {u : R3 | u ∈ plTorusShell a b ∧ 0 ≤ u 0 ∧ u 1 = c} := by
      rw [hPF_eq]; exact hw_pf
    exact ⟨hw_set.1, hw_set.2.1, hw_set.2.2, by rw [hPF_dist w hw_pf, hw_max]⟩
  have hSeamSignTransfer :
      ∀ (p : R3) (ε₁ ε : ℝ)
        (V' U_pos' U_neg' : Set R3) (y_pos' y_neg' : R3) (H_pos' H_neg' : ℝ × R3 → R3)
        (V_col O_pos_c O_neg_c U_pos_c U_neg_c : Set R3)
        (y_pos_c y_neg_c : R3) (H_pos_c H_neg_c : ℝ × R3 → R3)
        (y₀ : R3),
        csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε₁
          V' U_pos' U_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg' →
        csus_tsl_IsCollarHalfChart W_core F_core σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore p ε
          V_col O_pos_c O_neg_c U_pos_c U_neg_c y_pos_c y_neg_c H_pos_c H_neg_c →
        V' ⊆ V_col →
        V' ⊆ Metric.ball p ε →
        y₀ ∈ V' →
        y₀ ∈ F_core →
        (plTorusDist (Φ_col y₀) < r_b ∨ r_c < plTorusDist (Φ_col y₀)) →
        (∀ y ∈ U_pos', c < (Φ_col y) 1) ∧
        (∀ y ∈ U_neg', (Φ_col y) 1 < c) ∧
        csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
          V' U_pos' U_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg' := by
    intro p ε₁ ε V' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg'
      V_col O_pos_c O_neg_c U_pos_c U_neg_c y_pos_c y_neg_c H_pos_c H_neg_c y₀
      hCal' hCol_c hV'_sub_col hV'_sub_ball hy₀_V' hy₀_F hy₀_guard
    have hCal'_ε : csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
        V' U_pos' U_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg' := by
      obtain ⟨h1, h2, _, hRest⟩ := hCal'
      exact ⟨h1, h2, hV'_sub_ball, hRest⟩
    obtain ⟨hOpen_V', _, _, _, _, _, _, _, _, _, _, hPart_U',
      _, hCont_Hp', hMaps_Hp', hEnd_Hp', _, hCont_Hn', hMaps_Hn', hEnd_Hn', hNorm'⟩ := hCal'
    obtain ⟨_, _, _, hOpen_Op_c, hOpen_On_c, hDisj_O_c, _, _, hSign_p, hSign_n, _, _,
      hUp_c_eq, hUn_c_eq, _, hPart_U_c, _, _, _, _, _, _, _, _, hNorm_c⟩ := hCol_c
    have hy₀_carr : y₀ ∈ annSurfCarrier K_fcore := by rw [hCarr_Kf]; exact hy₀_F
    obtain ⟨τ, hτ, hy₀_τ⟩ := hy₀_carr
    obtain ⟨r₀, hr₀, hball_V'⟩ := Metric.isOpen_iff.mp hOpen_V' y₀ hy₀_V'
    obtain ⟨q_star, ⟨hq_ball, hq_rel⟩, hq_lo, hq_hi, hq_imp_b, hq_imp_c⟩ :=
      hNudge τ hτ y₀ hy₀_τ hy₀_F.2.1 hy₀_F.2.2 r₀ hr₀
    have hq_guard : plTorusDist (Φ_col q_star) < r_b ∨ r_c < plTorusDist (Φ_col q_star) :=
      hy₀_guard.imp hq_imp_b hq_imp_c
    have hq_V' : q_star ∈ V' := hball_V' hq_ball
    have hq_Vcol : q_star ∈ V_col := hV'_sub_col hq_V'
    obtain ⟨δ₁, hδ₁_pos, hRay₁⟩ := hNorm' τ hτ q_star ⟨hq_V', hq_rel⟩ hq_lo hq_hi
    obtain ⟨δ₂, hδ₂_pos, hRay₂⟩ := hNorm_c τ hτ q_star ⟨hq_Vcol, hq_rel⟩ hq_lo hq_hi hq_guard
    let s_star : ℝ := (1 / 2 : ℝ) * min δ₁ δ₂
    have hs_pos : 0 < s_star := mul_pos (by norm_num) (lt_min hδ₁_pos hδ₂_pos)
    have hs_lt₁ : s_star < δ₁ := by
      have hmin₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
      dsimp [s_star]; linarith only [hδ₁_pos, hmin₁]
    have hs_lt₂ : s_star < δ₂ := by
      have hmin₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
      dsimp [s_star]; linarith only [hδ₂_pos, hmin₂]
    obtain ⟨hzp_U', hzn_U'⟩ := hRay₁ s_star ⟨hs_pos, hs_lt₁⟩
    obtain ⟨hzp_Uc, hzn_Uc⟩ := hRay₂ s_star ⟨hs_pos, hs_lt₂⟩
    have hzp_Opc : q_star + s_star • csus_tsl_triNormal σ_ori τ ∈ O_pos_c := by
      rw [hUp_c_eq] at hzp_Uc; exact hzp_Uc.2
    have hzn_Onc : q_star - s_star • csus_tsl_triNormal σ_ori τ ∈ O_neg_c := by
      rw [hUn_c_eq] at hzn_Uc; exact hzn_Uc.2
    have hUnion_sub : U_pos' ∪ U_neg' ⊆ O_pos_c ∪ O_neg_c := by
      intro y hy
      rw [← hPart_U'] at hy
      have hy_Vc : y ∈ V_col ∩ (W_core \ F_core) := ⟨hV'_sub_col hy.1, hy.2⟩
      rw [hPart_U_c, hUp_c_eq, hUn_c_eq] at hy_Vc
      rcases hy_Vc with ⟨_, hy_Op⟩ | ⟨_, hy_On⟩
      · exact Or.inl hy_Op
      · exact Or.inr hy_On
    have hSub_Up : U_pos' ⊆ O_pos_c :=
      hPushHalf O_pos_c O_neg_c U_pos' y_pos' (q_star + s_star • csus_tsl_triNormal σ_ori τ) H_pos'
        hOpen_Op_c hOpen_On_c hDisj_O_c
        (fun y hy => hUnion_sub (Or.inl hy))
        hCont_Hp' hMaps_Hp' hEnd_Hp' hzp_U' hzp_Opc
    have hSub_Un : U_neg' ⊆ O_neg_c :=
      hPushHalf O_neg_c O_pos_c U_neg' y_neg' (q_star - s_star • csus_tsl_triNormal σ_ori τ) H_neg'
        hOpen_On_c hOpen_Op_c hDisj_O_c.symm
        (fun y hy => (Set.union_comm O_pos_c O_neg_c) ▸ hUnion_sub (Or.inr hy))
        hCont_Hn' hMaps_Hn' hEnd_Hn' hzn_U' hzn_Onc
    exact ⟨fun y hy => hSign_p y (hSub_Up hy), fun y hy => hSign_n y (hSub_Un hy), hCal'_ε⟩
  have hConj3 : ∀ p ∈ F_core,
      (plTorusDist (Φ_col p) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col p)) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          (∀ y ∈ O_pos, c < (Φ_col y) 1) ∧
          (∀ y ∈ O_neg, (Φ_col y) 1 < c) ∧
          csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
            V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg := by
    intro p hp hp_col ε hε
    rcases hp_col with hp_le_rb | hp_ge_rc
    · rcases lt_or_eq_of_le hp_le_rb with hlt_b | heq_b
      · obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hCol⟩ :=
          hColCharts p hp (Or.inl hp_le_rb) ε hε
        obtain ⟨hOpen_V, hp_V, hV_ball, hOpen_Op, hOpen_On, hDisj_O, hOp_sub, hOn_sub,
          hSign_p, hSign_n, hStab_b, _, hUp_eq, hUn_eq, hDisj_U, hPart_U,
          hyp_mem, hCont_Hp, hMaps_Hp, hEnd_Hp,
          hyn_mem, hCont_Hn, hMaps_Hn, hEnd_Hn, hNorm_c⟩ := hCol
        have hAll_b : ∀ y ∈ V_p, plTorusDist (Φ_col y) < r_b := hStab_b hlt_b
        refine ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hSign_p, hSign_n,
          hOpen_V, hp_V, hV_ball, hOpen_Op, hOpen_On, hDisj_O, hOp_sub, hOn_sub,
          hUp_eq, hUn_eq, hDisj_U, hPart_U, hyp_mem, hCont_Hp, hMaps_Hp, hEnd_Hp,
          hyn_mem, hCont_Hn, hMaps_Hn, hEnd_Hn, ?_⟩
        intro τ hτ q hq hq_lo hq_hi
        exact hNorm_c τ hτ q hq hq_lo hq_hi (Or.inl (hAll_b q hq.1))
      · obtain ⟨V_col, O_pos_c, O_neg_c, U_pos_c, U_neg_c, y_pos_c, y_neg_c, H_pos_c, H_neg_c, hCol_c⟩ :=
          hColCharts p hp (Or.inl hp_le_rb) ε hε
        obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hCol_c.1 p hCol_c.2.1
        let ε₁ : ℝ := min ε ε₀
        have hε₁_pos : 0 < ε₁ := lt_min hε hε₀_pos
        obtain ⟨_, _, _, _, _, V', U_pos', U_neg', y_pos', y_neg', H_pos', H_neg', hCone'⟩ :=
          hIntCone p hp (by linarith only [heq_b, hr₁_lt_rb]) (by linarith only [heq_b, hrb_lt_r₂]) ε₁ hε₁_pos
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCal'⟩ := hCone'
        have hV'_sub_ball : V' ⊆ Metric.ball p ε :=
          Set.Subset.trans hCal'.2.2.1 (Metric.ball_subset_ball (min_le_left ε ε₀))
        have hV'_sub_col : V' ⊆ V_col :=
          Set.Subset.trans hCal'.2.2.1
            (Set.Subset.trans (Metric.ball_subset_ball (min_le_right ε ε₀)) hε₀_sub)
        have hp_in_lhs : p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} :=
          ⟨hp.1, by linarith only [heq_b, hrb_lt_col]⟩
        rw [hCol_in] at hp_in_lhs
        rcases hp_in_lhs with ⟨v, ⟨hv_sh, hv0, hv1⟩, hβ_v⟩
        have hv_sh_wide : v ∈ plTorusShell (1 / 4) (5 / 16) := by
          have hv1_lo := hv_sh.1
          have hv1_hi := hv_sh.2
          exact ⟨by linarith only [hv1_lo], by linarith only [hv1_hi, hcol_in_le_516]⟩
        let u_p : R3 := Φ_col p
        have hup_eq_v : u_p = v := by dsimp [u_p]; rw [← hβ_v, hInv_βin v hv_sh_wide]
        have hβ_up : β_in u_p = p := by rw [hup_eq_v, hβ_v]
        have hup1 : u_p 1 = c := by rw [hup_eq_v]; exact hv1
        obtain ⟨hPF_in_eq, hPF_in_dist⟩ :=
          hPF_shell (19 / 64) (39 / 128 + δ_col) (by norm_num)
            (by linarith only [hδ_pos]) (by linarith only [hcol_in_le_516])
        have hup_pf : u_p ∈ planarFrame c (19 / 64) (39 / 128 + δ_col) := by
          rw [← hPF_in_eq, hup_eq_v]; exact ⟨hv_sh, hv0, hv1⟩
        have hup_rad : max (|u_p 0 - 2|) (|u_p 2|) = r_b := by
          rw [← hPF_in_dist u_p hup_pf]; exact heq_b
        let g_in : ℝ → R3 := fun s => β_in (γ_rad u_p r_b s)
        have hCont_gin : ContinuousOn g_in (Set.Icc (1 / 4 : ℝ) (5 / 16)) :=
          hCont_βin.comp (hCont_γrad u_p r_b).continuousOn (fun s hs =>
            (hShell_γrad u_p r_b hrb_pos hup1 hup_rad (1 / 4) (5 / 16) s
              le_rfl hs.1 hs.2 (by norm_num)).1)
        have hContAt_gin : ContinuousAt g_in r_b :=
          hCont_gin.continuousAt (Icc_mem_nhds hrb_gt_14 hrb_lt_516)
        have hgin_rb : g_in r_b = p := by
          dsimp [g_in]; rw [hId_γrad u_p r_b hrb_pos hup1, hβ_up]
        have hV'_nhds : V' ∈ nhds (g_in r_b) := by
          rw [hgin_rb]; exact hCal'.1.mem_nhds hCal'.2.1
        obtain ⟨δ_s, hδ_s_pos, hδ_s_sub⟩ :=
          Metric.mem_nhds_iff.mp (hContAt_gin.preimage_mem_nhds hV'_nhds)
        let s₀ : ℝ := max ((r₁ + r_b) / 2) (r_b - δ_s / 2)
        have hs₀_ge1 : (r₁ + r_b) / 2 ≤ s₀ := le_max_left _ _
        have hs₀_ge2 : r_b - δ_s / 2 ≤ s₀ := le_max_right _ _
        have hs₀_lt_rb : s₀ < r_b :=
          max_lt (by linarith only [hr₁_lt_rb]) (by linarith only [hδ_s_pos])
        have hs₀_gt_r₁ : r₁ < s₀ := by linarith only [hr₁_lt_rb, hs₀_ge1]
        have hs₀_ball : s₀ ∈ Metric.ball r_b δ_s := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith only [hs₀_ge2, hδ_s_pos], by linarith only [hs₀_lt_rb, hδ_s_pos]⟩
        let y₀ : R3 := g_in s₀
        have hy₀_V' : y₀ ∈ V' := hδ_s_sub hs₀_ball
        obtain ⟨hu₀_sh, hu₀_0, hu₀_1, hu₀_dist⟩ :=
          hShell_γrad u_p r_b hrb_pos hup1 hup_rad (19 / 64) (39 / 128 + δ_col) s₀
            (by norm_num) (by linarith only [hr₁_gt_1964, hs₀_gt_r₁])
            (by linarith only [hs₀_lt_rb, hrb_lt_col]) (by linarith only [hcol_in_le_516])
        have hy₀_in_rhs : y₀ ∈ β_in ''
            {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} :=
          ⟨γ_rad u_p r_b s₀, ⟨hu₀_sh, hu₀_0, hu₀_1⟩, rfl⟩
        rw [← hCol_in] at hy₀_in_rhs
        have hu₀_sh_wide : γ_rad u_p r_b s₀ ∈ plTorusShell (1 / 4) (5 / 16) := by
          have hu1_lo := hu₀_sh.1
          have hu1_hi := hu₀_sh.2
          exact ⟨by linarith only [hu1_lo], by linarith only [hu1_hi, hcol_in_le_516]⟩
        have hy₀_dist : plTorusDist (Φ_col y₀) = s₀ := by
          dsimp [y₀, g_in]; rw [hInv_βin _ hu₀_sh_wide, hu₀_dist]
        have hy₀_F : y₀ ∈ F_core :=
          ⟨hy₀_in_rhs.1, by linarith only [hy₀_dist, hs₀_gt_r₁],
            by linarith only [hy₀_dist, hs₀_lt_rb, hrb_lt_r₂]⟩
        obtain ⟨hSign_p', hSign_n', hCal'_ε⟩ :=
          hSeamSignTransfer p ε₁ ε V' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg'
            V_col O_pos_c O_neg_c U_pos_c U_neg_c y_pos_c y_neg_c H_pos_c H_neg_c y₀
            hCal' hCol_c hV'_sub_col hV'_sub_ball hy₀_V' hy₀_F
            (Or.inl (by linarith only [hy₀_dist, hs₀_lt_rb]))
        exact ⟨V', U_pos', U_neg', U_pos', U_neg', y_pos', y_neg', H_pos', H_neg',
          hSign_p', hSign_n', hCal'_ε⟩
    · rcases lt_or_eq_of_le hp_ge_rc with hgt_c | heq_c
      · obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hCol⟩ :=
          hColCharts p hp (Or.inr hp_ge_rc) ε hε
        obtain ⟨hOpen_V, hp_V, hV_ball, hOpen_Op, hOpen_On, hDisj_O, hOp_sub, hOn_sub,
          hSign_p, hSign_n, _, hStab_c, hUp_eq, hUn_eq, hDisj_U, hPart_U,
          hyp_mem, hCont_Hp, hMaps_Hp, hEnd_Hp,
          hyn_mem, hCont_Hn, hMaps_Hn, hEnd_Hn, hNorm_c⟩ := hCol
        have hAll_c : ∀ y ∈ V_p, r_c < plTorusDist (Φ_col y) := hStab_c hgt_c
        refine ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hSign_p, hSign_n,
          hOpen_V, hp_V, hV_ball, hOpen_Op, hOpen_On, hDisj_O, hOp_sub, hOn_sub,
          hUp_eq, hUn_eq, hDisj_U, hPart_U, hyp_mem, hCont_Hp, hMaps_Hp, hEnd_Hp,
          hyn_mem, hCont_Hn, hMaps_Hn, hEnd_Hn, ?_⟩
        intro τ hτ q hq hq_lo hq_hi
        exact hNorm_c τ hτ q hq hq_lo hq_hi (Or.inr (hAll_c q hq.1))
      · obtain ⟨V_col, O_pos_c, O_neg_c, U_pos_c, U_neg_c, y_pos_c, y_neg_c, H_pos_c, H_neg_c, hCol_c⟩ :=
          hColCharts p hp (Or.inr hp_ge_rc) ε hε
        obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hCol_c.1 p hCol_c.2.1
        let ε₁ : ℝ := min ε ε₀
        have hε₁_pos : 0 < ε₁ := lt_min hε hε₀_pos
        obtain ⟨_, _, _, _, _, V', U_pos', U_neg', y_pos', y_neg', H_pos', H_neg', hCone'⟩ :=
          hIntCone p hp (by linarith only [heq_c, hr₁_lt_rc]) (by linarith only [heq_c, hrc_lt_r₂]) ε₁ hε₁_pos
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCal'⟩ := hCone'
        have hV'_sub_ball : V' ⊆ Metric.ball p ε :=
          Set.Subset.trans hCal'.2.2.1 (Metric.ball_subset_ball (min_le_left ε ε₀))
        have hV'_sub_col : V' ⊆ V_col :=
          Set.Subset.trans hCal'.2.2.1
            (Set.Subset.trans (Metric.ball_subset_ball (min_le_right ε ε₀)) hε₀_sub)
        have hp_out_lhs : p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} :=
          ⟨hp.1, by linarith only [heq_c, hcol_lt_rc]⟩
        rw [hCol_out] at hp_out_lhs
        rcases hp_out_lhs with ⟨u, ⟨hu_sh, hu0, hu1⟩, hβ_u⟩
        have hu_sh_wide : u ∈ plTorusShell (7 / 16) (1 / 2) := by
          have hu1_lo := hu_sh.1
          have hu1_hi := hu_sh.2
          exact ⟨by linarith only [hu1_lo, hcol_out_ge_716], by linarith only [hu1_hi]⟩
        let u_p : R3 := Φ_col p
        have hup_eq_u : u_p = u := by dsimp [u_p]; rw [← hβ_u, hInv_βout u hu_sh_wide]
        have hβ_up : β_out u_p = p := by rw [hup_eq_u, hβ_u]
        have hup1 : u_p 1 = c := by rw [hup_eq_u]; exact hu1
        obtain ⟨hPF_out_eq, hPF_out_dist⟩ :=
          hPF_shell (57 / 128 - δ_col) (29 / 64)
            (by linarith only [hcol_out_ge_716]) (by linarith only [hδ_pos]) (by norm_num)
        have hup_pf : u_p ∈ planarFrame c (57 / 128 - δ_col) (29 / 64) := by
          rw [← hPF_out_eq, hup_eq_u]; exact ⟨hu_sh, hu0, hu1⟩
        have hup_rad : max (|u_p 0 - 2|) (|u_p 2|) = r_c := by
          rw [← hPF_out_dist u_p hup_pf]; exact heq_c.symm
        let g_out : ℝ → R3 := fun s => β_out (γ_rad u_p r_c s)
        have hCont_gout : ContinuousOn g_out (Set.Icc (7 / 16 : ℝ) (1 / 2)) :=
          hCont_βout.comp (hCont_γrad u_p r_c).continuousOn (fun s hs =>
            (hShell_γrad u_p r_c hrc_pos hup1 hup_rad (7 / 16) (1 / 2) s
              (by norm_num) hs.1 hs.2 le_rfl).1)
        have hContAt_gout : ContinuousAt g_out r_c :=
          hCont_gout.continuousAt (Icc_mem_nhds hrc_gt_716 hrc_lt_12)
        have hgout_rc : g_out r_c = p := by
          dsimp [g_out]; rw [hId_γrad u_p r_c hrc_pos hup1, hβ_up]
        have hV'_nhds : V' ∈ nhds (g_out r_c) := by
          rw [hgout_rc]; exact hCal'.1.mem_nhds hCal'.2.1
        obtain ⟨δ_s, hδ_s_pos, hδ_s_sub⟩ :=
          Metric.mem_nhds_iff.mp (hContAt_gout.preimage_mem_nhds hV'_nhds)
        let s₀ : ℝ := min ((r_c + r₂) / 2) (r_c + δ_s / 2)
        have hs₀_le1 : s₀ ≤ (r_c + r₂) / 2 := min_le_left _ _
        have hs₀_le2 : s₀ ≤ r_c + δ_s / 2 := min_le_right _ _
        have hs₀_gt_rc : r_c < s₀ :=
          lt_min (by linarith only [hrc_lt_r₂]) (by linarith only [hδ_s_pos])
        have hs₀_lt_r₂ : s₀ < r₂ := by linarith only [hs₀_le1, hrc_lt_r₂]
        have hs₀_ball : s₀ ∈ Metric.ball r_c δ_s := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith only [hs₀_gt_rc, hδ_s_pos], by linarith only [hs₀_le2, hδ_s_pos]⟩
        let y₀ : R3 := g_out s₀
        have hy₀_V' : y₀ ∈ V' := hδ_s_sub hs₀_ball
        obtain ⟨hu₀_sh, hu₀_0, hu₀_1, hu₀_dist⟩ :=
          hShell_γrad u_p r_c hrc_pos hup1 hup_rad (57 / 128 - δ_col) (29 / 64) s₀
            (by linarith only [hcol_out_ge_716]) (by linarith only [hcol_lt_rc, hs₀_gt_rc])
            (by linarith only [hs₀_lt_r₂, hr₂_lt_2964]) (by norm_num)
        have hy₀_out_rhs : y₀ ∈ β_out ''
            {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} :=
          ⟨γ_rad u_p r_c s₀, ⟨hu₀_sh, hu₀_0, hu₀_1⟩, rfl⟩
        rw [← hCol_out] at hy₀_out_rhs
        have hu₀_sh_wide : γ_rad u_p r_c s₀ ∈ plTorusShell (7 / 16) (1 / 2) := by
          have hu1_lo := hu₀_sh.1
          have hu1_hi := hu₀_sh.2
          exact ⟨by linarith only [hu1_lo, hcol_out_ge_716], by linarith only [hu1_hi]⟩
        have hy₀_dist : plTorusDist (Φ_col y₀) = s₀ := by
          dsimp [y₀, g_out]; rw [hInv_βout _ hu₀_sh_wide, hu₀_dist]
        have hy₀_F : y₀ ∈ F_core :=
          ⟨hy₀_out_rhs.1, by linarith only [hy₀_dist, hr₁_lt_rc, hs₀_gt_rc],
            by linarith only [hy₀_dist, hs₀_lt_r₂]⟩
        obtain ⟨hSign_p', hSign_n', hCal'_ε⟩ :=
          hSeamSignTransfer p ε₁ ε V' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg'
            V_col O_pos_c O_neg_c U_pos_c U_neg_c y_pos_c y_neg_c H_pos_c H_neg_c y₀
            hCal' hCol_c hV'_sub_col hV'_sub_ball hy₀_V' hy₀_F
            (Or.inr (by linarith only [hy₀_dist, hs₀_gt_rc]))
        exact ⟨V', U_pos', U_neg', U_pos', U_neg', y_pos', y_neg', H_pos', H_neg',
          hSign_p', hSign_n', hCal'_ε⟩
  have hConj4 : ∀ p ∈ F_core, ∀ ε : ℝ, 0 < ε →
      ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
        csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
          V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg := by
    intro p hp ε hε
    have hp_lo := hp.2.1
    have hp_hi := hp.2.2
    rcases lt_or_eq_of_le hp_lo with hr₁_lt | hr₁_eq
    · rcases lt_or_eq_of_le hp_hi with hr₂_lt | hr₂_eq
      · obtain ⟨V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, _, hCal⟩ :=
          hConj2 p hp hr₁_lt hr₂_lt ε hε
        exact ⟨V_p, U_pos, U_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hCal⟩
      · obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, _, _, hCal⟩ :=
          hConj3 p hp (Or.inr (by linarith only [hr₂_eq, hrc_lt_r₂])) ε hε
        exact ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hCal⟩
    · obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, _, _, hCal⟩ :=
        hConj3 p hp (Or.inl (by linarith only [hr₁_eq, hr₁_lt_rb])) ε hε
      exact ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hCal⟩
  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem csus_coh_simplex_side_synthesis_and_chart_compat : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n)),
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      csus_coh_HasUnifiedHalfCharts
        (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore →
      ∃ sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ,
        csus_coh_IsTetCalibratedSide
          (compCoreShell V_out O_sub Φ_col r₁ r₂)
          {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
          σ_ori Φ_col r₁ r₂ K_fcore (arrBuildCombMan3 planes R_box chambers) V_S₀ sideOfSimp :=
by
  intro hArr V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore planes chambers V_S₀
    hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hFlag _hF_sub_W hUnified

  have hFreeMan : ∀ (W₀ F₀ : Set R3) (M₀ : CombMan3) (V₀ : Finset (Fin M₀.n)),
      (∀ w ∈ M₀.carrier, M₀.geomMap w ∈ W₀) →
      (∀ t₀ ∈ M₀.tets, tetFinset t₀ ∈ sdVertFinset M₀ ∧ ¬ (tetFinset t₀ ⊆ V₀)) →
      (∀ w ∈ M₀.carrier, M₀.geomMap w ∈ F₀ ↔ ∀ v : Fin M₀.n, 0 < w v → v ∈ V₀) →
      (∀ t₀ ∈ M₀.tets,
        (∀ y ∈ M₀.geomMap '' simplexCarrier M₀.n (tetFinset t₀), (Φ_col y) 1 ≤ c) ∨
        (∀ y ∈ M₀.geomMap '' simplexCarrier M₀.n (tetFinset t₀), c ≤ (Φ_col y) 1)) →
      csus_coh_HasUnifiedHalfCharts W₀ F₀ σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore →
      ∃ sideOfSimp : Finset (Fin M₀.n) → ℝ,
        csus_coh_IsTetCalibratedSide W₀ F₀ σ_ori Φ_col r₁ r₂ K_fcore M₀ V₀ sideOfSimp := by
    intro W₀ F₀ M₀ V₀ hM0_in_W hTetNotSub hV0_full hTetColSign hUni

    
    have hGeomLin : ∀ (a b : ℝ) (z₁ z₂ : Fin M₀.n → ℝ),
        M₀.geomMap (a • z₁ + b • z₂) = a • M₀.geomMap z₁ + b • M₀.geomMap z₂ := by
      intro a b z₁ z₂
      unfold CombMan3.geomMap
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, Finset.smul_sum]

    let eVec : Fin M₀.n → (Fin M₀.n → ℝ) := fun x i => if i = x then 1 else 0
    have heVec_simp : ∀ {x : Fin M₀.n} {s : Finset (Fin M₀.n)},
        x ∈ s → eVec x ∈ simplexCarrier M₀.n s := by
      intro x s hx
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [eVec]; split_ifs <;> norm_num
      · dsimp only [eVec]; simp
      · dsimp only [eVec]; rw [if_neg]; rintro rfl; exact hi hx
    have heVec_geom : ∀ x : Fin M₀.n, M₀.geomMap (eVec x) = M₀.pos x := by
      intro x
      unfold CombMan3.geomMap
      dsimp only [eVec]
      simp [ite_smul]
    have heVec_pos_iff : ∀ (x v : Fin M₀.n), 0 < eVec x v ↔ v = x := by
      intro x v
      dsimp only [eVec]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => zero_lt_one⟩
      · exact ⟨fun hlt => absurd hlt (by norm_num), fun hv => absurd hv h⟩

    have hConv_simp : ∀ s : Finset (Fin M₀.n), Convex ℝ (simplexCarrier M₀.n s) := by
      intro s z₁ hz₁ z₂ hz₂ a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hz₁.1 i)) (mul_nonneg hb (hz₂.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hz₁.2.1, hz₂.2.1]
        linarith
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz₁.2.2 i hi, hz₂.2.2 i hi,
          mul_zero, add_zero]

    have hMono_simp : ∀ {s₁ s₂ : Finset (Fin M₀.n)}, s₁ ⊆ s₂ →
        simplexCarrier M₀.n s₁ ⊆ simplexCarrier M₀.n s₂ := by
      intro s₁ s₂ hsub z hz
      exact ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h1 => hi (hsub h1))⟩

    let B_wt : Finset (Fin M₀.n) → Set (Fin M₀.n → ℝ) := fun s =>
      {z ∈ simplexCarrier M₀.n s | ∀ v : Fin M₀.n, 0 < z v → v ∈ V₀}
    let C_wt : Finset (Fin M₀.n) → Set (Fin M₀.n → ℝ) := fun s =>
      {z ∈ simplexCarrier M₀.n s | ∃ v : Fin M₀.n, v ∉ V₀ ∧ 0 < z v}

    have hConv_B : ∀ s : Finset (Fin M₀.n), Convex ℝ (B_wt s) := by
      intro s z₁ hz₁ z₂ hz₂ a b ha hb hab
      refine ⟨hConv_simp s hz₁.1 hz₂.1 ha hb hab, fun v hv => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
      by_cases h1 : 0 < z₁ v
      · exact hz₁.2 v h1
      · have h2 : 0 < z₂ v := by
          have hz1_le : z₁ v ≤ 0 := not_lt.mp h1
          have hz1_nn : 0 ≤ z₁ v := hz₁.1.1 v
          have hz2_nn : 0 ≤ z₂ v := hz₂.1.1 v
          by_contra h2'
          have hz2_le : z₂ v ≤ 0 := not_lt.mp h2'
          nlinarith
        exact hz₂.2 v h2

    have hConv_C : ∀ s : Finset (Fin M₀.n), Convex ℝ (C_wt s) := by
      intro s z₁ hz₁ z₂ hz₂ a b ha hb hab
      rcases hz₁.2 with ⟨v₁, hv₁_not, hv₁_pos⟩
      rcases hz₂.2 with ⟨v₂, hv₂_not, hv₂_pos⟩
      refine ⟨hConv_simp s hz₁.1 hz₂.1 ha hb hab, ?_⟩
      by_cases ha_pos : 0 < a
      · refine ⟨v₁, hv₁_not, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hnn : 0 ≤ b * z₂ v₁ := mul_nonneg hb (hz₂.1.1 v₁)
        nlinarith
      · have hb_pos : 0 < b := by linarith
        refine ⟨v₂, hv₂_not, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hnn : 0 ≤ a * z₁ v₂ := mul_nonneg ha (hz₁.1.1 v₂)
        nlinarith

    have hMono_C : ∀ {s₁ s₂ : Finset (Fin M₀.n)}, s₁ ⊆ s₂ → C_wt s₁ ⊆ C_wt s₂ :=
      fun hsub _ hz => ⟨hMono_simp hsub hz.1, hz.2⟩

    
    have hAffRay : ∀ (s : Finset (Fin M₀.n)) (z_p z₁ : Fin M₀.n → ℝ) (r₀ : ℝ),
        z_p ∈ simplexCarrier M₀.n s →
        z₁ ∈ C_wt s →
        0 < r₀ →
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ 1 ∧
          (∀ lam ∈ Set.Icc lam₀ 1,
            (1 - lam) • z_p + lam • z₁ ∈ C_wt s ∧
            M₀.geomMap ((1 - lam) • z_p + lam • z₁) =
              (1 - lam) • M₀.geomMap z_p + lam • M₀.geomMap z₁) ∧
          M₀.geomMap ((1 - lam₀) • z_p + lam₀ • z₁) ∈ Metric.ball (M₀.geomMap z_p) r₀ := by
      intro s z_p z₁ r₀ hz_p hz₁ hr₀
      let p : R3 := M₀.geomMap z_p
      let y₁ : R3 := M₀.geomMap z₁
      let D : ℝ := 2 * (‖y₁ - p‖ + 1)
      have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg (y₁ - p)]
      let lam₀ : ℝ := min 1 (r₀ / D)
      have hlam₀_pos : 0 < lam₀ := lt_min zero_lt_one (div_pos hr₀ hD_pos)
      have hlam₀_le1 : lam₀ ≤ 1 := min_le_left _ _
      have hSeg : ∀ lam ∈ Set.Icc lam₀ 1,
          (1 - lam) • z_p + lam • z₁ ∈ C_wt s ∧
          M₀.geomMap ((1 - lam) • z_p + lam • z₁) = (1 - lam) • p + lam • y₁ := by
        intro lam ⟨hlo, hhi⟩
        have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀_pos hlo
        have h1lam_nn : 0 ≤ 1 - lam := by linarith
        rcases hz₁.2 with ⟨w_v, hw_not, hw_pos⟩
        refine ⟨⟨hConv_simp s hz_p hz₁.1 h1lam_nn (le_of_lt hlam_pos) (by ring),
          w_v, hw_not, ?_⟩, hGeomLin (1 - lam) lam z_p z₁⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hnn : 0 ≤ (1 - lam) * z_p w_v := mul_nonneg h1lam_nn (hz_p.1 w_v)
        nlinarith
      refine ⟨lam₀, hlam₀_pos, hlam₀_le1, hSeg, ?_⟩
      have hgeom0 := (hSeg lam₀ ⟨le_rfl, hlam₀_le1⟩).2
      have hdiff : (1 - lam₀) • p + lam₀ • y₁ - p = lam₀ • (y₁ - p) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [Metric.mem_ball, dist_eq_norm, hgeom0, hdiff, norm_smul,
        Real.norm_eq_abs, abs_of_pos hlam₀_pos]
      have hle_div : lam₀ * ‖y₁ - p‖ ≤ (r₀ / D) * ‖y₁ - p‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      have hdiv_lt : (r₀ / D) * ‖y₁ - p‖ < r₀ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]
        dsimp only [D]
        nlinarith [norm_nonneg (y₁ - p)]
      exact lt_of_le_of_lt hle_div hdiv_lt

    
    let Δ : (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) → Set R3 :=
      fun t₀ => M₀.geomMap '' simplexCarrier M₀.n (tetFinset t₀)
    let ΔF : (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) → Set R3 :=
      fun t₀ => M₀.geomMap '' B_wt (tetFinset t₀)
    let ΔC : (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) → Set R3 :=
      fun t₀ => M₀.geomMap '' C_wt (tetFinset t₀)
    let S_slice : (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) → R3 → ℝ → Set R3 :=
      fun t₀ p r₀ => Metric.ball p r₀ ∩ ΔC t₀

    have hConv_ΔF : ∀ t₀, Convex ℝ (ΔF t₀) := by
      rintro t₀ _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
      exact ⟨a • z₁ + b • z₂, hConv_B (tetFinset t₀) hz₁ hz₂ ha hb hab,
        hGeomLin a b z₁ z₂⟩

    have hConv_ΔC : ∀ t₀, Convex ℝ (ΔC t₀) := by
      rintro t₀ _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
      exact ⟨a • z₁ + b • z₂, hConv_C (tetFinset t₀) hz₁ hz₂ ha hb hab,
        hGeomLin a b z₁ z₂⟩

    have hΔF_eq : ∀ {t₀}, t₀ ∈ M₀.tets → ΔF t₀ = Δ t₀ ∩ F₀ := by
      intro t₀ ht₀
      ext y
      constructor
      · rintro ⟨z, ⟨hz_s, hz_in⟩, rfl⟩
        exact ⟨⟨z, hz_s, rfl⟩, (hV0_full z ⟨t₀, ht₀, hz_s⟩).mpr hz_in⟩
      · rintro ⟨⟨z, hz_s, rfl⟩, hyF⟩
        exact ⟨z, ⟨hz_s, (hV0_full z ⟨t₀, ht₀, hz_s⟩).mp hyF⟩, rfl⟩

    have hΔC_eq : ∀ {t₀}, t₀ ∈ M₀.tets → ΔC t₀ = Δ t₀ ∩ (W₀ \ F₀) := by
      intro t₀ ht₀
      ext y
      constructor
      · rintro ⟨z, ⟨hz_s, v, hv_not, hv_pos⟩, rfl⟩
        have hz_car : z ∈ M₀.carrier := ⟨t₀, ht₀, hz_s⟩
        refine ⟨⟨z, hz_s, rfl⟩, hM0_in_W z hz_car, fun hyF => ?_⟩
        exact hv_not ((hV0_full z hz_car).mp hyF v hv_pos)
      · rintro ⟨⟨z, hz_s, rfl⟩, _, hyNotF⟩
        have hz_car : z ∈ M₀.carrier := ⟨t₀, ht₀, hz_s⟩
        have hnot_all : ¬ (∀ v : Fin M₀.n, 0 < z v → v ∈ V₀) :=
          fun hall => hyNotF ((hV0_full z hz_car).mpr hall)
        push_neg at hnot_all
        rcases hnot_all with ⟨v, hv_pos, hv_not⟩
        exact ⟨z, ⟨hz_s, v, hv_not, hv_pos⟩, rfl⟩

    have hC_WnotF : ∀ {t₀}, t₀ ∈ M₀.tets → ∀ {z : Fin M₀.n → ℝ},
        z ∈ C_wt (tetFinset t₀) → M₀.geomMap z ∈ W₀ \ F₀ := by
      intro t₀ ht₀ z hz
      have hm : M₀.geomMap z ∈ ΔC t₀ := ⟨z, hz, rfl⟩
      rw [hΔC_eq ht₀] at hm
      exact hm.2

    have hSlice_ne : ∀ {t₀}, t₀ ∈ M₀.tets → ∀ {p : R3} {r₀ : ℝ},
        p ∈ ΔF t₀ → 0 < r₀ → (S_slice t₀ p r₀).Nonempty := by
      intro t₀ ht₀ p r₀ hp hr₀
      rcases hp with ⟨z_p, hz_p, rfl⟩
      obtain ⟨w_out, hw_in_t, hw_not_V⟩ := Finset.not_subset.mp (hTetNotSub t₀ ht₀).2
      have hw_C : eVec w_out ∈ C_wt (tetFinset t₀) :=
        ⟨heVec_simp hw_in_t, w_out, hw_not_V, (heVec_pos_iff w_out w_out).mpr rfl⟩
      obtain ⟨lam₀, _, hlam₀_le1, hSeg, hInBall⟩ :=
        hAffRay (tetFinset t₀) z_p (eVec w_out) r₀ hz_p.1 hw_C hr₀
      exact ⟨M₀.geomMap ((1 - lam₀) • z_p + lam₀ • eVec w_out),
        hInBall, _, (hSeg lam₀ ⟨le_rfl, hlam₀_le1⟩).1, rfl⟩

    have hSlice_dich : ∀ {t₀}, t₀ ∈ M₀.tets → ∀ {p : R3} {ε r₀ : ℝ},
        ∀ {V_p O_pos O_neg U_pos U_neg : Set R3} {y_pos y_neg : R3}
          {H_pos H_neg : ℝ × R3 → R3},
        csus_tsl_IsCalibratedHalfChart W₀ F₀ σ_ori Φ_col r₁ r₂ K_fcore p ε
          V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg →
        Metric.ball p r₀ ⊆ V_p →
        S_slice t₀ p r₀ ⊆ U_pos ∨ S_slice t₀ p r₀ ⊆ U_neg := by
      intro t₀ ht₀ p ε r₀ V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg hChart hBall
      obtain ⟨_, _, _, hOpen_Opos, hOpen_Oneg, hDisj_O, _, _,
        hUpos_eq, hUneg_eq, _, hSplit_Vp, _⟩ := hChart
      have hSub_U : S_slice t₀ p r₀ ⊆ U_pos ∪ U_neg := by
        rw [← hSplit_Vp]
        rintro y ⟨hy_ball, hy_C⟩
        rw [hΔC_eq ht₀] at hy_C
        exact ⟨hBall hy_ball, hy_C.2⟩
      have hSub_W : S_slice t₀ p r₀ ⊆ W₀ := by
        rintro y ⟨_, hy_C⟩
        rw [hΔC_eq ht₀] at hy_C
        exact hy_C.2.1
      have hSub_O : S_slice t₀ p r₀ ⊆ O_pos ∪ O_neg := by
        intro y hy
        rcases hSub_U hy with hy_p | hy_n
        · rw [hUpos_eq] at hy_p; exact Or.inl hy_p.2
        · rw [hUneg_eq] at hy_n; exact Or.inr hy_n.2
      have hPre_S : IsPreconnected (S_slice t₀ p r₀) :=
        ((convex_ball p r₀).inter (hConv_ΔC t₀)).isPreconnected
      rcases hPre_S.subset_or_subset hOpen_Opos hOpen_Oneg hDisj_O hSub_O with hO_p | hO_n
      · left; intro y hy; rw [hUpos_eq]; exact ⟨hSub_W hy, hO_p hy⟩
      · right; intro y hy; rw [hUneg_eq]; exact ⟨hSub_W hy, hO_n hy⟩

    let HasLocalSide : (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) → Bool → R3 → ℝ → Prop :=
      fun t₀ isPos p r₀ =>
        ∃ (ε : ℝ) (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3)
          (H_pos H_neg : ℝ × R3 → R3),
          csus_tsl_IsCalibratedHalfChart W₀ F₀ σ_ori Φ_col r₁ r₂ K_fcore p ε
            V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg ∧
          Metric.ball p r₀ ⊆ V_p ∧
          (if isPos then S_slice t₀ p r₀ ⊆ U_pos else S_slice t₀ p r₀ ⊆ U_neg)

    let G_side : (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) → Bool → Set R3 :=
      fun t₀ isPos =>
        ⋃ p ∈ ΔF t₀, ⋃ (r₀ : ℝ) (_ : 0 < r₀ ∧ HasLocalSide t₀ isPos p r₀), Metric.ball p r₀

    have hOpen_G : ∀ t₀ isPos, IsOpen (G_side t₀ isPos) :=
      fun t₀ isPos => isOpen_biUnion fun _ _ => isOpen_biUnion fun _ _ => Metric.isOpen_ball

    have hPropagateBall : ∀ {t₀} (ht₀ : t₀ ∈ M₀.tets) {isPos : Bool}
        {p : R3} (hp : p ∈ ΔF t₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
        (hLoc : HasLocalSide t₀ isPos p r₀)
        {p' : R3} (hp' : p' ∈ ΔF t₀) (hp'_ball : p' ∈ Metric.ball p r₀)
        {ε' r' : ℝ} (hr' : 0 < r')
        {V_p' O_pos' O_neg' U_pos' U_neg' : Set R3} {y_pos' y_neg' : R3}
        {H_pos' H_neg' : ℝ × R3 → R3}
        (hChart' : csus_tsl_IsCalibratedHalfChart W₀ F₀ σ_ori Φ_col r₁ r₂ K_fcore p' ε'
          V_p' O_pos' O_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg')
        (hBall' : Metric.ball p' r' ⊆ V_p'),
        if isPos then S_slice t₀ p' r' ⊆ U_pos' else S_slice t₀ p' r' ⊆ U_neg' := by
      intro t₀ ht₀ isPos p hp r₀ hr₀ hLoc p' hp' hp'_ball ε' r' hr'
        V_p' O_pos' O_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg' hChart' hBall'
      rcases hLoc with ⟨ε, V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
        hChart, hBall, hSide_p⟩
      have hp_F : p ∈ F₀ := ((hΔF_eq ht₀) ▸ hp).2
      have hp'_F : p' ∈ F₀ := ((hΔF_eq ht₀) ▸ hp').2
      have hdist_lt : dist p' p < r₀ := Metric.mem_ball.mp hp'_ball
      let r_in : ℝ := min r' (r₀ - dist p' p)
      have hr_in : 0 < r_in := lt_min hr' (by linarith)
      have hrin_sub_p' : Metric.ball p' r_in ⊆ Metric.ball p' r' :=
        Metric.ball_subset_ball (min_le_left _ _)
      have hrin_sub_p : Metric.ball p' r_in ⊆ Metric.ball p r₀ := by
        intro x hx
        rw [Metric.mem_ball] at hx ⊢
        have hle : r_in ≤ r₀ - dist p' p := min_le_right _ _
        linarith [dist_triangle x p' p]
      obtain ⟨V'', O_pos'', O_neg'', U_pos'', U_neg'', y_pos'', y_neg'', H_pos'', H_neg'',
        hChart''⟩ := hUni.2.2.2 p' hp'_F r_in hr_in
      have hV''_sub_Vp : V'' ⊆ V_p :=
        Set.Subset.trans hChart''.2.2.1 (Set.Subset.trans hrin_sub_p hBall)
      have hV''_sub_Vp' : V'' ⊆ V_p' :=
        Set.Subset.trans hChart''.2.2.1 (Set.Subset.trans hrin_sub_p' hBall')
      have hMono1 := hUni.1 p' hp'_F p hp_F r_in ε
        V'' O_pos'' O_neg'' U_pos'' U_neg'' y_pos'' y_neg'' H_pos'' H_neg''
        V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg
        hChart'' hChart hV''_sub_Vp
      have hMono2 := hUni.1 p' hp'_F p' hp'_F r_in ε'
        V'' O_pos'' O_neg'' U_pos'' U_neg'' y_pos'' y_neg'' H_pos'' H_neg''
        V_p' O_pos' O_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg'
        hChart'' hChart' hV''_sub_Vp'
      obtain ⟨r_sub, hr_sub, hBall_sub⟩ := Metric.isOpen_iff.mp hChart''.1 p' hChart''.2.1
      let r'' : ℝ := min r_sub r_in
      have hr'' : 0 < r'' := lt_min hr_sub hr_in
      obtain ⟨q_test, hq_ball'', hq_C⟩ := hSlice_ne ht₀ hp' hr''
      have hq_V'' : q_test ∈ V'' :=
        hBall_sub (Metric.ball_subset_ball (min_le_left _ _) hq_ball'')
      have hq_rin : q_test ∈ Metric.ball p' r_in :=
        Metric.ball_subset_ball (min_le_right _ _) hq_ball''
      have hq_Sp : q_test ∈ S_slice t₀ p r₀ := ⟨hrin_sub_p hq_rin, hq_C⟩
      have hq_Sp' : q_test ∈ S_slice t₀ p' r' := ⟨hrin_sub_p' hq_rin, hq_C⟩
      have hq_WnotF : q_test ∈ W₀ \ F₀ := ((hΔC_eq ht₀) ▸ hq_C).2
      have hq_U'' : q_test ∈ U_pos'' ∪ U_neg'' :=
        hChart''.2.2.2.2.2.2.2.2.2.2.2.1 ▸ ⟨hq_V'', hq_WnotF⟩
      have hDisj_U : Disjoint U_pos U_neg := hChart.2.2.2.2.2.2.2.2.2.2.1
      have hDisj_U' : Disjoint U_pos' U_neg' := hChart'.2.2.2.2.2.2.2.2.2.2.1
      have hDich' := hSlice_dich ht₀ hChart' hBall'
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hSide_p ⊢
        have hq_neg : q_test ∈ U_neg := hSide_p hq_Sp
        have hq_not_pos'' : q_test ∉ U_pos'' :=
          fun h => Set.disjoint_left.mp hDisj_U (hMono1.1 h) hq_neg
        have hq_neg'' : q_test ∈ U_neg'' := by
          rcases hq_U'' with h | h
          · exact absurd h hq_not_pos''
          · exact h
        have hq_neg' : q_test ∈ U_neg' := hMono2.2 hq_neg''
        rcases hDich' with h_p' | h_n'
        · exact absurd hq_neg' (Set.disjoint_left.mp hDisj_U' (h_p' hq_Sp'))
        · exact h_n'
      · simp only [↓reduceIte] at hSide_p ⊢
        have hq_pos : q_test ∈ U_pos := hSide_p hq_Sp
        have hq_not_neg'' : q_test ∉ U_neg'' :=
          fun h => Set.disjoint_left.mp hDisj_U hq_pos (hMono1.2 h)
        have hq_pos'' : q_test ∈ U_pos'' := by
          rcases hq_U'' with h | h
          · exact h
          · exact absurd h hq_not_neg''
        have hq_pos' : q_test ∈ U_pos' := hMono2.1 hq_pos''
        rcases hDich' with h_p' | h_n'
        · exact h_p'
        · exact absurd (h_n' hq_Sp') (Set.disjoint_left.mp hDisj_U' hq_pos')

    have hCover_ΔF : ∀ {t₀}, t₀ ∈ M₀.tets →
        ΔF t₀ ⊆ G_side t₀ true ∨ ΔF t₀ ⊆ G_side t₀ false := by
      intro t₀ ht₀
      have hPre_F : IsPreconnected (ΔF t₀) := (hConv_ΔF t₀).isPreconnected
      refine (isPreconnected_iff_subset_of_disjoint.mp hPre_F)
        (G_side t₀ true) (G_side t₀ false) (hOpen_G t₀ true) (hOpen_G t₀ false) ?_ ?_
      · intro p hp
        have hp_F : p ∈ F₀ := ((hΔF_eq ht₀) ▸ hp).2
        obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hChart⟩ :=
          hUni.2.2.2 p hp_F 1 zero_lt_one
        obtain ⟨r₀, hr₀, hBall⟩ := Metric.isOpen_iff.mp hChart.1 p hChart.2.1
        rcases hSlice_dich ht₀ hChart hBall with h_p | h_n
        · left
          refine Set.mem_biUnion hp (Set.mem_iUnion₂.mpr ⟨r₀, ⟨hr₀, ?_⟩, Metric.mem_ball_self hr₀⟩)
          exact ⟨1, V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
            hChart, hBall, by simp [h_p]⟩
        · right
          refine Set.mem_biUnion hp (Set.mem_iUnion₂.mpr ⟨r₀, ⟨hr₀, ?_⟩, Metric.mem_ball_self hr₀⟩)
          exact ⟨1, V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
            hChart, hBall, by simp [h_n]⟩
      · ext p'
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hp' hG_p hG_n
        have hp'_F : p' ∈ F₀ := ((hΔF_eq ht₀) ▸ hp').2
        obtain ⟨V_p', O_pos', O_neg', U_pos', U_neg', y_pos', y_neg', H_pos', H_neg', hChart'⟩ :=
          hUni.2.2.2 p' hp'_F 1 zero_lt_one
        obtain ⟨r', hr', hBall'⟩ := Metric.isOpen_iff.mp hChart'.1 p' hChart'.2.1
        simp only [G_side, Set.mem_iUnion] at hG_p hG_n
        rcases hG_p with ⟨p₁, hp₁, r₁_0, ⟨hr₁_0, hLoc₁⟩, hball₁⟩
        rcases hG_n with ⟨p₂, hp₂, r₂_0, ⟨hr₂_0, hLoc₂⟩, hball₂⟩
        have hSub_pos : S_slice t₀ p' r' ⊆ U_pos' := by
          simpa using hPropagateBall ht₀ hp₁ hr₁_0 hLoc₁ hp' hball₁ hr' hChart' hBall'
        have hSub_neg : S_slice t₀ p' r' ⊆ U_neg' := by
          simpa using hPropagateBall ht₀ hp₂ hr₂_0 hLoc₂ hp' hball₂ hr' hChart' hBall'
        obtain ⟨q, hq⟩ := hSlice_ne ht₀ hp' hr'
        exact Set.disjoint_left.mp hChart'.2.2.2.2.2.2.2.2.2.2.1 (hSub_pos hq) (hSub_neg hq)

    let sideOfTet : (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) → ℝ :=
      fun t₀ => @ite ℝ (ΔF t₀ ⊆ G_side t₀ true) (Classical.propDecidable _) 1 (-1)

    have hTetVal : ∀ t₀, sideOfTet t₀ = 1 ∨ sideOfTet t₀ = -1 := by
      intro t₀
      dsimp only [sideOfTet]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

    have hTetBallCalib : ∀ {t₀}, t₀ ∈ M₀.tets →
        ∀ p ∈ Δ t₀ ∩ F₀, ∀ (ε r₀ : ℝ), 0 < r₀ →
        ∀ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          csus_tsl_IsCalibratedHalfChart W₀ F₀ σ_ori Φ_col r₁ r₂ K_fcore p ε
            V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg →
          Metric.ball p r₀ ⊆ V_p →
          ∀ z ∈ simplexCarrier M₀.n (tetFinset t₀),
            M₀.geomMap z ∈ Metric.ball p r₀ ∩ (W₀ \ F₀) →
            (sideOfTet t₀ = 1 ↔ M₀.geomMap z ∈ U_pos) ∧
            (sideOfTet t₀ = -1 ↔ M₀.geomMap z ∈ U_neg) := by
      intro t₀ ht₀ p hp ε r₀ hr₀ V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg
        hChart hBall z hz hy
      have hp_ΔF : p ∈ ΔF t₀ := (hΔF_eq ht₀).symm ▸ hp
      have hy_C : M₀.geomMap z ∈ ΔC t₀ :=
        (hΔC_eq ht₀).symm ▸ ⟨⟨z, hz, rfl⟩, hy.2⟩
      have hy_S : M₀.geomMap z ∈ S_slice t₀ p r₀ := ⟨hy.1, hy_C⟩
      have hDisj_U : Disjoint U_pos U_neg := hChart.2.2.2.2.2.2.2.2.2.2.1
      by_cases hSub_p : ΔF t₀ ⊆ G_side t₀ true
      · have hSide1 : sideOfTet t₀ = 1 := if_pos hSub_p
        have hp_G : p ∈ G_side t₀ true := hSub_p hp_ΔF
        simp only [G_side, Set.mem_iUnion] at hp_G
        rcases hp_G with ⟨p₁, hp₁, r₁_0, ⟨hr₁_0, hLoc₁⟩, hball₁⟩
        have hSlice_pos : S_slice t₀ p r₀ ⊆ U_pos := by
          simpa using hPropagateBall ht₀ hp₁ hr₁_0 hLoc₁ hp_ΔF hball₁ hr₀ hChart hBall
        have hy_pos : M₀.geomMap z ∈ U_pos := hSlice_pos hy_S
        have hy_not_neg : M₀.geomMap z ∉ U_neg := Set.disjoint_left.mp hDisj_U hy_pos
        rw [hSide1]
        exact ⟨⟨fun _ => hy_pos, fun _ => rfl⟩,
          ⟨fun h => absurd h (by norm_num), fun h => absurd h hy_not_neg⟩⟩
      · have hSide_m1 : sideOfTet t₀ = -1 := if_neg hSub_p
        have hSub_n : ΔF t₀ ⊆ G_side t₀ false := by
          rcases hCover_ΔF ht₀ with h | h
          · exact absurd h hSub_p
          · exact h
        have hp_G : p ∈ G_side t₀ false := hSub_n hp_ΔF
        simp only [G_side, Set.mem_iUnion] at hp_G
        rcases hp_G with ⟨p₂, hp₂, r₂_0, ⟨hr₂_0, hLoc₂⟩, hball₂⟩
        have hSlice_neg : S_slice t₀ p r₀ ⊆ U_neg := by
          simpa using hPropagateBall ht₀ hp₂ hr₂_0 hLoc₂ hp_ΔF hball₂ hr₀ hChart hBall
        have hy_neg : M₀.geomMap z ∈ U_neg := hSlice_neg hy_S
        have hy_not_pos : M₀.geomMap z ∉ U_pos :=
          fun h => Set.disjoint_left.mp hDisj_U h hy_neg
        rw [hSide_m1]
        exact ⟨⟨fun h => absurd h (by norm_num), fun h => absurd h hy_not_pos⟩,
          ⟨fun _ => hy_neg, fun _ => rfl⟩⟩

    have hCrossCoh : ∀ {t₁ t₂} (ht₁ : t₁ ∈ M₀.tets) (ht₂ : t₂ ∈ M₀.tets)
        {s : Finset (Fin M₀.n)} (hs₁ : s ⊆ tetFinset t₁) (hs₂ : s ⊆ tetFinset t₂)
        (hne : (s ∩ V₀).Nonempty) (hnsub : ¬ (s ⊆ V₀)),
        sideOfTet t₁ = sideOfTet t₂ := by
      intro t₁ t₂ ht₁ ht₂ s hs₁ hs₂ ⟨v, hv⟩ hnsub
      rcases Finset.mem_inter.mp hv with ⟨hv_s, hv_V⟩
      obtain ⟨w, hw_s, hw_not_V⟩ := Finset.not_subset.mp hnsub
      let p_v : R3 := M₀.geomMap (eVec v)
      have hpv_B1 : eVec v ∈ B_wt (tetFinset t₁) :=
        ⟨heVec_simp (hs₁ hv_s), fun u hu => ((heVec_pos_iff v u).mp hu) ▸ hv_V⟩
      have hpv_B2 : eVec v ∈ B_wt (tetFinset t₂) :=
        ⟨heVec_simp (hs₂ hv_s), fun u hu => ((heVec_pos_iff v u).mp hu) ▸ hv_V⟩
      have hpv_1 : p_v ∈ Δ t₁ ∩ F₀ := (hΔF_eq ht₁) ▸ ⟨eVec v, hpv_B1, rfl⟩
      have hpv_2 : p_v ∈ Δ t₂ ∩ F₀ := (hΔF_eq ht₂) ▸ ⟨eVec v, hpv_B2, rfl⟩
      obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hChart⟩ :=
        hUni.2.2.2 p_v hpv_1.2 1 zero_lt_one
      obtain ⟨r₀, hr₀, hBall⟩ := Metric.isOpen_iff.mp hChart.1 p_v hChart.2.1
      have hw_Cs : eVec w ∈ C_wt s :=
        ⟨heVec_simp hw_s, w, hw_not_V, (heVec_pos_iff w w).mpr rfl⟩
      obtain ⟨lam₀, _, hlam₀_le1, hSeg, hInBall⟩ :=
        hAffRay s (eVec v) (eVec w) r₀ (heVec_simp hv_s) hw_Cs hr₀
      let z₀ := (1 - lam₀) • eVec v + lam₀ • eVec w
      have hz₀_Cs : z₀ ∈ C_wt s := (hSeg lam₀ ⟨le_rfl, hlam₀_le1⟩).1
      have hz₀_C1 : z₀ ∈ C_wt (tetFinset t₁) := hMono_C hs₁ hz₀_Cs
      have hz₀_C2 : z₀ ∈ C_wt (tetFinset t₂) := hMono_C hs₂ hz₀_Cs
      have hy₀_WnotF : M₀.geomMap z₀ ∈ W₀ \ F₀ := hC_WnotF ht₁ hz₀_C1
      have hCal1 := (hTetBallCalib ht₁ p_v hpv_1 1 r₀ hr₀
        V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg hChart hBall
        z₀ hz₀_C1.1 ⟨hInBall, hy₀_WnotF⟩).1
      have hCal2 := (hTetBallCalib ht₂ p_v hpv_2 1 r₀ hr₀
        V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg hChart hBall
        z₀ hz₀_C2.1 ⟨hInBall, hy₀_WnotF⟩).1
      rcases hTetVal t₁ with h1 | h1 <;> rcases hTetVal t₂ with h2 | h2
      · rw [h1, h2]
      · exfalso
        have hpos : M₀.geomMap z₀ ∈ U_pos := hCal1.mp h1
        have h1' : sideOfTet t₂ = 1 := hCal2.mpr hpos
        linarith
      · exfalso
        have hpos : M₀.geomMap z₀ ∈ U_pos := hCal2.mp h2
        have h2' : sideOfTet t₁ = 1 := hCal1.mpr hpos
        linarith
      · rw [h1, h2]

    let HasStarTet : Finset (Fin M₀.n) → Prop :=
      fun s => ∃ t ∈ M₀.tets, s ⊆ tetFinset t ∧ (tetFinset t ∩ V₀).Nonempty
    let sideOfSimp : Finset (Fin M₀.n) → ℝ :=
      fun s => @dite ℝ (HasStarTet s) (Classical.propDecidable _)
        (fun h => sideOfTet (Classical.choose h)) (fun _ => 0)

    have hC4 : ∀ s ∈ sdVertFinset M₀, (s ∩ V₀).Nonempty → ¬ (s ⊆ V₀) →
        (sideOfSimp s = 1 ∨ sideOfSimp s = -1) := by
      intro s hs ⟨v, hv⟩ _
      rcases (Finset.mem_filter.mp hs).2.2 with ⟨t₀, ht₀, hs_sub⟩
      rcases Finset.mem_inter.mp hv with ⟨hv_s, hv_V⟩
      have hex : HasStarTet s :=
        ⟨t₀, ht₀, hs_sub, v, Finset.mem_inter.mpr ⟨hs_sub hv_s, hv_V⟩⟩
      dsimp only [sideOfSimp]
      rw [dif_pos hex]
      exact hTetVal (Classical.choose hex)

    have hC5 : ∀ s₁ ∈ sdVertFinset M₀, ∀ s₂ ∈ sdVertFinset M₀,
        s₁ ⊆ s₂ → (s₁ ∩ V₀).Nonempty → ¬ (s₁ ⊆ V₀) →
        sideOfSimp s₁ = sideOfSimp s₂ := by
      intro s₁ hs₁ s₂ hs₂ hsub hne₁ hnsub₁
      rcases hne₁ with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hv_1, hv_V⟩
      rcases (Finset.mem_filter.mp hs₁).2.2 with ⟨t₁, ht₁, hsub_t₁⟩
      rcases (Finset.mem_filter.mp hs₂).2.2 with ⟨t₂, ht₂, hsub_t₂⟩
      have hex₁ : HasStarTet s₁ :=
        ⟨t₁, ht₁, hsub_t₁, v, Finset.mem_inter.mpr ⟨hsub_t₁ hv_1, hv_V⟩⟩
      have hex₂ : HasStarTet s₂ :=
        ⟨t₂, ht₂, hsub_t₂, v, Finset.mem_inter.mpr ⟨hsub_t₂ (hsub hv_1), hv_V⟩⟩
      dsimp only [sideOfSimp]
      rw [dif_pos hex₁, dif_pos hex₂]
      obtain ⟨ht₁', hs₁_t₁', _⟩ := Classical.choose_spec hex₁
      obtain ⟨ht₂', hs₂_t₂', _⟩ := Classical.choose_spec hex₂
      exact hCrossCoh ht₁' ht₂' hs₁_t₁' (Finset.Subset.trans hsub hs₂_t₂') ⟨v, hv⟩ hnsub₁

    have hSimpEqTet : ∀ {t₀}, t₀ ∈ M₀.tets → (tetFinset t₀ ∩ V₀).Nonempty →
        sideOfSimp (tetFinset t₀) = sideOfTet t₀ := by
      intro t₀ ht₀ hne
      have hex : HasStarTet (tetFinset t₀) := ⟨t₀, ht₀, Finset.Subset.rfl, hne⟩
      dsimp only [sideOfSimp]
      rw [dif_pos hex]
      obtain ⟨ht', hsub', _⟩ := Classical.choose_spec hex
      exact hCrossCoh ht' ht₀ hsub' Finset.Subset.rfl hne (hTetNotSub t₀ ht₀).2

    have hBallCalib : ∀ t₀ ∈ M₀.tets, (tetFinset t₀ ∩ V₀).Nonempty →
        ∀ p ∈ Δ t₀ ∩ F₀, ∀ (ε r₀ : ℝ), 0 < r₀ →
        ∀ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          csus_tsl_IsCalibratedHalfChart W₀ F₀ σ_ori Φ_col r₁ r₂ K_fcore p ε
            V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg →
          Metric.ball p r₀ ⊆ V_p →
          ∀ z ∈ simplexCarrier M₀.n (tetFinset t₀),
            M₀.geomMap z ∈ Metric.ball p r₀ ∩ (W₀ \ F₀) →
            (sideOfSimp (tetFinset t₀) = 1 ↔ M₀.geomMap z ∈ U_pos) ∧
            (sideOfSimp (tetFinset t₀) = -1 ↔ M₀.geomMap z ∈ U_neg) := by
      intro t₀ ht₀ hne p hp ε r₀ hr₀ V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg
        hChart hBall z hz hy
      rw [hSimpEqTet ht₀ hne]
      exact hTetBallCalib ht₀ p hp ε r₀ hr₀ V_p O_pos O_neg U_pos U_neg y_pos y_neg
        H_pos H_neg hChart hBall z hz hy

    
    have hC7 : ∀ t₁ ∈ (sdCombMan M₀).tets,
        (tetFinset t₁ ∩ csus_VS1 M₀ V₀).Nonempty →
        ¬ (tetFinset t₁ ⊆ csus_VS1 M₀ V₀) →
        ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
          ∀ u ∈ tetFinset t₁ \ csus_VS1 M₀ V₀,
            u ∈ csus_blockVerts M₀ V₀ sideOfSimp sgn ∅ := by
      intro t₁ ht₁ h_in h_out
      have hVS1_iff : ∀ u : Fin (sdCombMan M₀).n,
          u ∈ csus_VS1 M₀ V₀ ↔ sdSimplexDef M₀ u ⊆ V₀ := by
        intro u
        unfold csus_VS1
        exact ⟨fun h => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2,
          fun h => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u, h⟩⟩
      change t₁ ∈ sdTets M₀ at ht₁
      unfold sdTets at ht₁
      rcases List.mem_flatMap.mp ht₁ with ⟨⟨t₀, ht₀⟩, _, ht₁_emit⟩
      let mk := sdMkInTet M₀ t₀ ht₀
      have hMkDef : ∀ s : Finset (Fin M₀.n), s.Nonempty → s ⊆ tetFinset t₀ →
          sdSimplexDef M₀ (mk s) = s := by
        intro s hs_ne hs_sub
        have hs_mem : s ∈ sdVertFinset M₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t₀, ht₀, hs_sub⟩
        dsimp only [mk, sdMkInTet, sdSimplexDef]
        rw [dif_pos hs_mem, Equiv.symm_apply_apply]
      have hQuadChain : ∀ x₀ x₁ x₂ x₃ : Fin M₀.n,
          x₀ ∈ tetFinset t₀ → x₁ ∈ tetFinset t₀ →
          x₂ ∈ tetFinset t₀ → x₃ ∈ tetFinset t₀ →
          ∀ q : Fin (sdVertCard M₀) × Fin (sdVertCard M₀) ×
                Fin (sdVertCard M₀) × Fin (sdVertCard M₀),
            (q = (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}) ∨
             q = (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂})) →
            (∀ u ∈ tetFinset q, sdSimplexDef M₀ u ⊆ tetFinset t₀) ∧
            (∀ u₁ ∈ tetFinset q, ∀ u₂ ∈ tetFinset q,
              sdSimplexDef M₀ u₁ ⊆ sdSimplexDef M₀ u₂ ∨
              sdSimplexDef M₀ u₂ ⊆ sdSimplexDef M₀ u₁) := by
        intro x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ q hq
        let s₀ : Finset (Fin M₀.n) := {x₀}
        let s₁ : Finset (Fin M₀.n) := {x₀, x₁}
        let s₂ : Finset (Fin M₀.n) := {x₀, x₁, x₂}
        let s₃ : Finset (Fin M₀.n) := {x₀, x₁, x₂, x₃}
        have hs01 : s₀ ⊆ s₁ := by intro z hz; simp [s₀, s₁] at hz ⊢; tauto
        have hs12 : s₁ ⊆ s₂ := by intro z hz; simp [s₁, s₂] at hz ⊢; tauto
        have hs23 : s₂ ⊆ s₃ := by intro z hz; simp [s₂, s₃] at hz ⊢; tauto
        have hs3t : s₃ ⊆ tetFinset t₀ := by
          intro z hz
          simp only [s₃, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hs0t : s₀ ⊆ tetFinset t₀ :=
          Finset.Subset.trans hs01 (Finset.Subset.trans hs12 (Finset.Subset.trans hs23 hs3t))
        have hs1t : s₁ ⊆ tetFinset t₀ :=
          Finset.Subset.trans hs12 (Finset.Subset.trans hs23 hs3t)
        have hs2t : s₂ ⊆ tetFinset t₀ := Finset.Subset.trans hs23 hs3t
        have hd0 : sdSimplexDef M₀ (mk s₀) = s₀ := hMkDef s₀ ⟨x₀, by simp [s₀]⟩ hs0t
        have hd1 : sdSimplexDef M₀ (mk s₁) = s₁ := hMkDef s₁ ⟨x₀, by simp [s₁]⟩ hs1t
        have hd2 : sdSimplexDef M₀ (mk s₂) = s₂ := hMkDef s₂ ⟨x₀, by simp [s₂]⟩ hs2t
        have hd3 : sdSimplexDef M₀ (mk s₃) = s₃ := hMkDef s₃ ⟨x₀, by simp [s₃]⟩ hs3t
        have hu_mem : ∀ u ∈ tetFinset q,
            sdSimplexDef M₀ u = s₀ ∨ sdSimplexDef M₀ u = s₁ ∨
            sdSimplexDef M₀ u = s₂ ∨ sdSimplexDef M₀ u = s₃ := by
          intro u hu
          have hu4 : u = mk s₀ ∨ u = mk s₁ ∨ u = mk s₂ ∨ u = mk s₃ := by
            rcases hq with rfl | rfl <;>
              simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu <;>
              dsimp only [s₀, s₁, s₂, s₃] <;> tauto
          rcases hu4 with rfl | rfl | rfl | rfl
          · exact Or.inl hd0
          · exact Or.inr (Or.inl hd1)
          · exact Or.inr (Or.inr (Or.inl hd2))
          · exact Or.inr (Or.inr (Or.inr hd3))
        refine ⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ => ?_⟩
        · rcases hu_mem u hu with h | h | h | h <;> rw [h] <;> assumption
        · rcases hu_mem u₁ hu₁ with h1 | h1 | h1 | h1 <;>
            rcases hu_mem u₂ hu₂ with h2 | h2 | h2 | h2 <;>
            rw [h1, h2]
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl hs01
          · exact Or.inl (Finset.Subset.trans hs01 hs12)
          · exact Or.inl (Finset.Subset.trans hs01 (Finset.Subset.trans hs12 hs23))
          · exact Or.inr hs01
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl hs12
          · exact Or.inl (Finset.Subset.trans hs12 hs23)
          · exact Or.inr (Finset.Subset.trans hs01 hs12)
          · exact Or.inr hs12
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl hs23
          · exact Or.inr (Finset.Subset.trans hs01 (Finset.Subset.trans hs12 hs23))
          · exact Or.inr (Finset.Subset.trans hs12 hs23)
          · exact Or.inr hs23
          · exact Or.inl Finset.Subset.rfl
      let t₁' : Fin (sdVertCard M₀) × Fin (sdVertCard M₀) ×
          Fin (sdVertCard M₀) × Fin (sdVertCard M₀) := t₁
      have ht₁'_emit : t₁' ∈ sdTetEmit M₀ t₀ ht₀ := ht₁_emit
      have hChain_t1 :
          (∀ u ∈ tetFinset t₁', sdSimplexDef M₀ u ⊆ tetFinset t₀) ∧
          (∀ u₁ ∈ tetFinset t₁', ∀ u₂ ∈ tetFinset t₁',
            sdSimplexDef M₀ u₁ ⊆ sdSimplexDef M₀ u₂ ∨
            sdSimplexDef M₀ u₂ ⊆ sdSimplexDef M₀ u₁) := by
        let a := t₀.1; let b := t₀.2.1; let c₀ := t₀.2.2.1; let d := t₀.2.2.2
        have ha : a ∈ tetFinset t₀ := by simp [a, tetFinset]
        have hb : b ∈ tetFinset t₀ := by simp [b, tetFinset]
        have hc : c₀ ∈ tetFinset t₀ := by simp [c₀, tetFinset]
        have hd : d ∈ tetFinset t₀ := by simp [d, tetFinset]
        dsimp only [sdTetEmit] at ht₁'_emit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁'_emit
        rcases ht₁'_emit with h | h | h | h | h | h | h | h | h | h | h | h |
            h | h | h | h | h | h | h | h | h | h | h | h
        · exact hQuadChain a b c₀ d ha hb hc hd t₁' (Or.inl h)
        · exact hQuadChain a c₀ d b ha hc hd hb t₁' (Or.inl h)
        · exact hQuadChain a d b c₀ ha hd hb hc t₁' (Or.inl h)
        · exact hQuadChain b a d c₀ hb ha hd hc t₁' (Or.inl h)
        · exact hQuadChain b c₀ a d hb hc ha hd t₁' (Or.inl h)
        · exact hQuadChain b d c₀ a hb hd hc ha t₁' (Or.inl h)
        · exact hQuadChain c₀ a b d hc ha hb hd t₁' (Or.inl h)
        · exact hQuadChain c₀ b d a hc hb hd ha t₁' (Or.inl h)
        · exact hQuadChain c₀ d a b hc hd ha hb t₁' (Or.inl h)
        · exact hQuadChain d a c₀ b hd ha hc hb t₁' (Or.inl h)
        · exact hQuadChain d b a c₀ hd hb ha hc t₁' (Or.inl h)
        · exact hQuadChain d c₀ b a hd hc hb ha t₁' (Or.inl h)
        · exact hQuadChain a b d c₀ ha hb hd hc t₁' (Or.inr h)
        · exact hQuadChain a d c₀ b ha hd hc hb t₁' (Or.inr h)
        · exact hQuadChain a c₀ b d ha hc hb hd t₁' (Or.inr h)
        · exact hQuadChain b a c₀ d hb ha hc hd t₁' (Or.inr h)
        · exact hQuadChain b d a c₀ hb hd ha hc t₁' (Or.inr h)
        · exact hQuadChain b c₀ d a hb hc hd ha t₁' (Or.inr h)
        · exact hQuadChain c₀ a d b hc ha hd hb t₁' (Or.inr h)
        · exact hQuadChain c₀ d b a hc hd hb ha t₁' (Or.inr h)
        · exact hQuadChain c₀ b a d hc hb ha hd t₁' (Or.inr h)
        · exact hQuadChain d a b c₀ hd ha hb hc t₁' (Or.inr h)
        · exact hQuadChain d c₀ a b hd hc ha hb t₁' (Or.inr h)
        · exact hQuadChain d b c₀ a hd hb hc ha t₁' (Or.inr h)
      rcases h_in with ⟨u_in, hu_in_inter⟩
      rcases Finset.mem_inter.mp hu_in_inter with ⟨hu_in_t1, hu_in_VS1⟩
      let s_in := sdSimplexDef M₀ u_in
      have hs_in_V0 : s_in ⊆ V₀ := (hVS1_iff u_in).mp hu_in_VS1
      have hs_in_mem : s_in ∈ sdVertFinset M₀ := ((sdVertEquiv M₀).symm u_in).2
      obtain ⟨v₀, hv₀_sin⟩ := (Finset.mem_filter.mp hs_in_mem).2.1
      have hv₀_V0 : v₀ ∈ V₀ := hs_in_V0 hv₀_sin
      have hv₀_t0 : v₀ ∈ tetFinset t₀ := hChain_t1.1 u_in hu_in_t1 hv₀_sin
      have ht0_ne_V0 : (tetFinset t₀ ∩ V₀).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t0, hv₀_V0⟩⟩
      obtain ⟨ht0_sd, ht0_nsub⟩ := hTetNotSub t₀ ht₀
      let sgn := sideOfSimp (tetFinset t₀)
      refine ⟨sgn, hC4 (tetFinset t₀) ht0_sd ht0_ne_V0 ht0_nsub, fun u hu_diff => ?_⟩
      rcases Finset.mem_sdiff.mp hu_diff with ⟨hu_t1, hu_not_VS1⟩
      let s := sdSimplexDef M₀ u
      have hs_mem : s ∈ sdVertFinset M₀ := ((sdVertEquiv M₀).symm u).2
      have hs_nsub : ¬ (s ⊆ V₀) := fun h => hu_not_VS1 ((hVS1_iff u).mpr h)
      have hs_in_sub_s : s_in ⊆ s := by
        rcases hChain_t1.2 u_in hu_in_t1 u hu_t1 with h | h
        · exact h
        · exact absurd (Finset.Subset.trans h hs_in_V0) hs_nsub
      have hv₀_s : v₀ ∈ s := hs_in_sub_s hv₀_sin
      have hs_ne_V0 : (s ∩ V₀).Nonempty := ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_s, hv₀_V0⟩⟩
      have hSide_eq : sideOfSimp s = sgn :=
        hC5 s hs_mem (tetFinset t₀) ht0_sd (hChain_t1.1 u hu_t1) hs_ne_V0 hs_nsub
      unfold csus_blockVerts
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ u, Finset.empty_subset _, ?_, hs_nsub, hSide_eq⟩
      exact ⟨v₀, (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr
        ⟨hv₀_s, hv₀_V0⟩⟩

    
    have hCont_geom : Continuous M₀.geomMap := by
      unfold CombMan3.geomMap
      exact continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).smul continuous_const

    have hClosed_Δ : ∀ t₀, IsClosed (Δ t₀) := by
      intro t₀
      let s := tetFinset t₀
      have hEq_simp : simplexCarrier M₀.n s =
          (⋂ i : Fin M₀.n, {w : Fin M₀.n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin M₀.n → ℝ | ∑ i : Fin M₀.n, w i = 1} ∩
           ⋂ (i : Fin M₀.n) (_ : i ∉ s), {w : Fin M₀.n → ℝ | w i = 0}) := by
        ext w
        simp [simplexCarrier]
      have hCl_simp : IsClosed (simplexCarrier M₀.n s) := by
        rw [hEq_simp]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          ((isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
            continuous_const).inter
           (isClosed_iInter fun i => isClosed_iInter fun _ =>
             isClosed_eq (continuous_apply i) continuous_const))
      have hComp_box : IsCompact (Set.univ.pi fun _ : Fin M₀.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hSub_box : simplexCarrier M₀.n s ⊆
          Set.univ.pi fun _ : Fin M₀.n => Set.Icc (0 : ℝ) 1 := by
        intro w hw i _
        exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
      exact ((hComp_box.of_isClosed_subset hCl_simp hSub_box).image hCont_geom).isClosed

    have hr1_lt_rB : r₁ < csus_rB r₁' δ_col := by
      unfold csus_rB; linarith
    have hrC_lt_r2 : csus_rC r₂' δ_col < r₂ := by
      unfold csus_rC; linarith

    have hC9 : ∀ p ∈ F₀, ∀ ε : ℝ, 0 < ε →
        ∃ (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
          Disjoint U_pos U_neg ∧
          V_p ∩ (W₀ \ F₀) = U_pos ∪ U_neg ∧
          (∀ t₀ ∈ M₀.tets, (tetFinset t₀ ∩ V₀).Nonempty →
            ∀ z ∈ simplexCarrier M₀.n (tetFinset t₀),
              M₀.geomMap z ∈ V_p ∩ (W₀ \ F₀) →
              (sideOfSimp (tetFinset t₀) = 1 ↔ M₀.geomMap z ∈ U_pos) ∧
              (sideOfSimp (tetFinset t₀) = -1 ↔ M₀.geomMap z ∈ U_neg)) ∧
          y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
          (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
          y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
          (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg) := by
      intro p hp ε hε
      let X_avoid : Set R3 :=
        ⋃ i : Fin M₀.tets.length,
          @ite (Set R3) (p ∈ Δ (M₀.tets[i.val]'i.isLt)) (Classical.propDecidable _)
            ∅ (Δ (M₀.tets[i.val]'i.isLt))
      have hClosed_avoid : IsClosed X_avoid := by
        refine isClosed_iUnion_of_finite fun i => ?_
        split_ifs
        · exact isClosed_empty
        · exact hClosed_Δ _
      have hp_not_avoid : p ∉ X_avoid := by
        simp only [X_avoid, Set.mem_iUnion]
        rintro ⟨i, hi⟩
        split_ifs at hi with hp_in
        · exact hi
        · exact hp_in hi
      obtain ⟨δ_avoid, hδ_avoid, hBall_avoid⟩ :=
        Metric.isOpen_iff.mp hClosed_avoid.isOpen_compl p hp_not_avoid
      let ε' : ℝ := min ε δ_avoid
      have hε' : 0 < ε' := lt_min hε hδ_avoid
      have hBall_ε' : Metric.ball p ε' ⊆ Metric.ball p ε :=
        Metric.ball_subset_ball (min_le_left _ _)
      have hInc_of_ball : ∀ {t₀}, t₀ ∈ M₀.tets → ∀ {y : R3},
          y ∈ Δ t₀ → y ∈ Metric.ball p ε' → p ∈ Δ t₀ := by
        intro t₀ ht₀ y hy_Δ hy_ball
        have hy_not_av : y ∉ X_avoid :=
          hBall_avoid (Metric.ball_subset_ball (min_le_right _ _) hy_ball)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht₀
        let idx : Fin M₀.tets.length := ⟨k, hk⟩
        by_contra hp_not_Δ
        apply hy_not_av
        refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
        dsimp only [idx]
        rw [if_neg hp_not_Δ]
        exact hy_Δ

      by_cases hCol :
          plTorusDist (Φ_col p) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col p)
      · 
        obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
          hPos_c, hNeg_c, hChart⟩ := hUni.2.2.1 p hp hCol ε' hε'
        obtain ⟨hOpen_Vp, hp_Vp, hSub_Vp_ball, _, _, _, _, _,
          hUpos_eq, hUneg_eq, hDisj_U, hSplit_Vp,
          hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
          hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg, _⟩ := id hChart
        obtain ⟨r₀, hr₀, hBall_r0⟩ := Metric.isOpen_iff.mp hOpen_Vp p hp_Vp
        refine ⟨V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
          hOpen_Vp, hp_Vp, Set.Subset.trans hSub_Vp_ball hBall_ε',
          hDisj_U, hSplit_Vp, ?_,
          hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
          hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩
        intro t₀ ht₀ hne z hz hy
        let y := M₀.geomMap z
        have hy_Δ : y ∈ Δ t₀ := ⟨z, hz, rfl⟩
        have hp_Δ : p ∈ Δ t₀ := hInc_of_ball ht₀ hy_Δ (hSub_Vp_ball hy.1)
        rcases hp_Δ with ⟨z_p, hz_p, hp_eq⟩
        have hz_C : z ∈ C_wt (tetFinset t₀) := by
          have hz_car : z ∈ M₀.carrier := ⟨t₀, ht₀, hz⟩
          have hnot_all : ¬ (∀ v : Fin M₀.n, 0 < z v → v ∈ V₀) :=
            fun hall => hy.2.2 ((hV0_full z hz_car).mpr hall)
          push_neg at hnot_all
          rcases hnot_all with ⟨v, hv_pos, hv_not⟩
          exact ⟨hz, v, hv_not, hv_pos⟩
        obtain ⟨lam₀, _, hlam₀_le1, hSeg, hInBall0⟩ :=
          hAffRay (tetFinset t₀) z_p z r₀ hz_p hz_C hr₀
        rw [hp_eq] at hInBall0
        let z₀ := (1 - lam₀) • z_p + lam₀ • z
        let y₀ := M₀.geomMap z₀
        have hz₀_C : z₀ ∈ C_wt (tetFinset t₀) := (hSeg lam₀ ⟨le_rfl, hlam₀_le1⟩).1
        have hy₀_Δ : y₀ ∈ Δ t₀ := ⟨z₀, hz₀_C.1, rfl⟩
        have hy₀_WnotF : y₀ ∈ W₀ \ F₀ := hC_WnotF ht₀ hz₀_C
        have hY0 := hBallCalib t₀ ht₀ hne p ⟨⟨z_p, hz_p, hp_eq⟩, hp⟩ ε' r₀ hr₀
          V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg hChart hBall_r0
          z₀ hz₀_C.1 ⟨hInBall0, hy₀_WnotF⟩
        have hVal := hC4 (tetFinset t₀) (hTetNotSub t₀ ht₀).1 hne (hTetNotSub t₀ ht₀).2
        have hy_U : y ∈ U_pos ∪ U_neg := hSplit_Vp ▸ hy
        rcases hVal with hS1 | hSm1
        · have hy₀_pos : y₀ ∈ U_pos := hY0.1.mp hS1
          have hy₀_Opos : y₀ ∈ O_pos := (hUpos_eq ▸ hy₀_pos).2
          have hc_lt_y0 : c < (Φ_col y₀) 1 := hPos_c y₀ hy₀_Opos
          have hc_le_y : c ≤ (Φ_col y) 1 := by
            rcases hTetColSign t₀ ht₀ with hle_all | hge_all
            · exact absurd (hle_all y₀ hy₀_Δ) (by linarith)
            · exact hge_all y hy_Δ
          have hy_not_neg : y ∉ U_neg := by
            intro hy_neg'
            have hy_Oneg : y ∈ O_neg := (hUneg_eq ▸ hy_neg').2
            linarith [hNeg_c y hy_Oneg]
          have hy_pos' : y ∈ U_pos := by
            rcases hy_U with h | h
            · exact h
            · exact absurd h hy_not_neg
          rw [hS1]
          exact ⟨⟨fun _ => hy_pos', fun _ => rfl⟩,
            ⟨fun h => absurd h (by norm_num), fun h => absurd h hy_not_neg⟩⟩
        · have hy₀_neg : y₀ ∈ U_neg := hY0.2.mp hSm1
          have hy₀_Oneg : y₀ ∈ O_neg := (hUneg_eq ▸ hy₀_neg).2
          have hy0_lt_c : (Φ_col y₀) 1 < c := hNeg_c y₀ hy₀_Oneg
          have hy_le_c : (Φ_col y) 1 ≤ c := by
            rcases hTetColSign t₀ ht₀ with hle_all | hge_all
            · exact hle_all y hy_Δ
            · exact absurd (hge_all y₀ hy₀_Δ) (by linarith)
          have hy_not_pos : y ∉ U_pos := by
            intro hy_pos'
            have hy_Opos : y ∈ O_pos := (hUpos_eq ▸ hy_pos').2
            linarith [hPos_c y hy_Opos]
          have hy_neg' : y ∈ U_neg := by
            rcases hy_U with h | h
            · exact absurd h hy_not_pos
            · exact h
          rw [hSm1]
          exact ⟨⟨fun h => absurd h (by norm_num), fun h => absurd h hy_not_pos⟩,
            ⟨fun _ => hy_neg', fun _ => rfl⟩⟩

      · 
        push_neg at hCol
        have hr1_lt : r₁ < plTorusDist (Φ_col p) := lt_trans hr1_lt_rB hCol.1
        have hr2_lt : plTorusDist (Φ_col p) < r₂ := lt_trans hCol.2 hrC_lt_r2
        obtain ⟨V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hConv_Vp, hChart⟩ :=
          hUni.2.1 p hp hr1_lt hr2_lt ε' hε'
        obtain ⟨hOpen_Vp, hp_Vp, hSub_Vp_ball, hOpen_Upos, hOpen_Uneg, _, _, _,
          _, _, hDisj_U, hSplit_Vp,
          hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
          hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg, _⟩ := id hChart
        obtain ⟨r₀, hr₀, hBall_r0⟩ := Metric.isOpen_iff.mp hOpen_Vp p hp_Vp
        refine ⟨V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
          hOpen_Vp, hp_Vp, Set.Subset.trans hSub_Vp_ball hBall_ε',
          hDisj_U, hSplit_Vp, ?_,
          hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
          hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩
        intro t₀ ht₀ hne z hz hy
        let y := M₀.geomMap z
        have hy_Δ : y ∈ Δ t₀ := ⟨z, hz, rfl⟩
        have hp_Δ : p ∈ Δ t₀ := hInc_of_ball ht₀ hy_Δ (hSub_Vp_ball hy.1)
        rcases hp_Δ with ⟨z_p, hz_p, hp_eq⟩
        have hz_C : z ∈ C_wt (tetFinset t₀) := by
          have hz_car : z ∈ M₀.carrier := ⟨t₀, ht₀, hz⟩
          have hnot_all : ¬ (∀ v : Fin M₀.n, 0 < z v → v ∈ V₀) :=
            fun hall => hy.2.2 ((hV0_full z hz_car).mpr hall)
          push_neg at hnot_all
          rcases hnot_all with ⟨v, hv_pos, hv_not⟩
          exact ⟨hz, v, hv_not, hv_pos⟩
        obtain ⟨lam₀, hlam₀_pos, hlam₀_le1, hSeg, hInBall0⟩ :=
          hAffRay (tetFinset t₀) z_p z r₀ hz_p hz_C hr₀
        rw [hp_eq] at hInBall0
        let z₀ := (1 - lam₀) • z_p + lam₀ • z
        let y₀ := M₀.geomMap z₀
        have hz₀_C : z₀ ∈ C_wt (tetFinset t₀) := (hSeg lam₀ ⟨le_rfl, hlam₀_le1⟩).1
        have hy₀_WnotF : y₀ ∈ W₀ \ F₀ := hC_WnotF ht₀ hz₀_C
        have hY0 := hBallCalib t₀ ht₀ hne p ⟨⟨z_p, hz_p, hp_eq⟩, hp⟩ ε' r₀ hr₀
          V_p U_pos U_neg U_pos U_neg y_pos y_neg H_pos H_neg hChart hBall_r0
          z₀ hz₀_C.1 ⟨hInBall0, hy₀_WnotF⟩
        let γ : ℝ → R3 := fun lam => (1 - lam) • p + lam • y
        have hCont_γ : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hSeg_U : γ '' Set.Icc lam₀ 1 ⊆ U_pos ∪ U_neg := by
          rw [← hSplit_Vp]
          rintro _ ⟨lam, hlam, rfl⟩
          have h1lam_nn : 0 ≤ 1 - lam := by linarith [hlam.2]
          have hlam_nn : 0 ≤ lam := le_trans (le_of_lt hlam₀_pos) hlam.1
          have hVp_lam : γ lam ∈ V_p :=
            hConv_Vp hp_Vp hy.1 h1lam_nn hlam_nn (by ring)
          obtain ⟨hz_lam_C, hgeom_lam⟩ := hSeg lam hlam
          rw [hp_eq] at hgeom_lam
          have hWnotF_lam : γ lam ∈ W₀ \ F₀ := by
            dsimp only [γ]
            rw [← hgeom_lam]
            exact hC_WnotF ht₀ hz_lam_C
          exact ⟨hVp_lam, hWnotF_lam⟩
        have hPre_seg : IsPreconnected (γ '' Set.Icc lam₀ 1) :=
          isPreconnected_Icc.image γ hCont_γ.continuousOn
        have hy₀_eq : γ lam₀ = y₀ := by
          dsimp only [γ, y₀, z₀]
          rw [(hSeg lam₀ ⟨le_rfl, hlam₀_le1⟩).2, hp_eq]
        have hy₁_eq : γ 1 = y := by
          dsimp only [γ]
          rw [sub_self, zero_smul, one_smul, zero_add]
        have hy₀_mem : y₀ ∈ γ '' Set.Icc lam₀ 1 :=
          ⟨lam₀, ⟨le_rfl, hlam₀_le1⟩, hy₀_eq⟩
        have hy_mem : y ∈ γ '' Set.Icc lam₀ 1 :=
          ⟨1, ⟨hlam₀_le1, le_rfl⟩, hy₁_eq⟩
        rcases hPre_seg.subset_or_subset hOpen_Upos hOpen_Uneg hDisj_U hSeg_U with hSub_p | hSub_n
        · have hy₀_pos : y₀ ∈ U_pos := hSub_p hy₀_mem
          have hy_pos' : y ∈ U_pos := hSub_p hy_mem
          have hy₀_nneg : y₀ ∉ U_neg := Set.disjoint_left.mp hDisj_U hy₀_pos
          have hy_nneg : y ∉ U_neg := Set.disjoint_left.mp hDisj_U hy_pos'
          exact ⟨hY0.1.trans ⟨fun _ => hy_pos', fun _ => hy₀_pos⟩,
            hY0.2.trans ⟨fun h => absurd h hy₀_nneg, fun h => absurd h hy_nneg⟩⟩
        · have hy₀_neg : y₀ ∈ U_neg := hSub_n hy₀_mem
          have hy_neg' : y ∈ U_neg := hSub_n hy_mem
          have hy₀_npos : y₀ ∉ U_pos := fun h => Set.disjoint_left.mp hDisj_U h hy₀_neg
          have hy_npos : y ∉ U_pos := fun h => Set.disjoint_left.mp hDisj_U h hy_neg'
          exact ⟨hY0.1.trans ⟨fun h => absurd h hy₀_npos, fun h => absurd h hy_npos⟩,
            hY0.2.trans ⟨fun _ => hy_neg', fun _ => hy₀_neg⟩⟩

    exact ⟨sideOfSimp, hC4, hC5, hC7, hC9,
      fun t₀ ht₀ hne => ⟨(hTetNotSub t₀ ht₀).1, (hTetNotSub t₀ ht₀).2, hBallCalib t₀ ht₀ hne⟩⟩

  
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ : CombMan3 := arrBuildCombMan3 planes R_box chambers

  obtain ⟨hGrid, _, hChNe, hChReal, _, hChProps,
    _, _, _, _, hK0_img, _, _, _, _, _, _, _, _, _,
    hVS0_dim2, hVS0_full, _⟩ := hFlag

  have hK0_in_W : ∀ w ∈ K₀.carrier, K₀.geomMap w ∈ W_core := by
    intro w hw
    change K₀.geomMap w ∈ compCoreShell V_out O_sub Φ_col r₁ r₂
    rw [← hK0_img]
    exact Set.mem_image_of_mem _ hw

  obtain ⟨hLeRefl, hLeTrans, _, _, _, hFaceSub, hFaceProps, _, _,
    hBaryProps, _, _, _, _, _, _, _, _, _, _, hComb⟩ := hArr planes R_box 1 hGrid

  obtain ⟨_, _, _, hPosEq, _, _, _, _, _, _, _, _, hTetFlag, _⟩ :=
    hComb chambers hChNe (fun τ hτ => ⟨(hChReal τ hτ).1, (hChReal τ hτ).2.1⟩)

  have hArrStep :
      (∀ t₀ ∈ K₀.tets, tetFinset t₀ ∈ sdVertFinset K₀ ∧ ¬ (tetFinset t₀ ⊆ V_S₀)) ∧
      (∀ t₀ ∈ K₀.tets,
        (∀ y ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀), (Φ_col y) 1 ≤ c) ∨
        (∀ y ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀), c ≤ (Φ_col y) 1)) := by
    refine ⟨fun t₀ ht₀ => ?_, fun t₀ ht₀ => ?_⟩
    · have ht₀_map : tetFinset t₀ ∈ K₀.tets.map tetFinset := List.mem_map.mpr ⟨t₀, ht₀, rfl⟩
      obtain ⟨hCard4, _⟩ := (hTetFlag (tetFinset t₀)).mp ht₀_map
      have ht₀_ne : (tetFinset t₀).Nonempty := Finset.card_pos.mp (by omega)
      have ht₀_sd : tetFinset t₀ ∈ sdVertFinset K₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀_ne, t₀, ht₀, Finset.Subset.rfl⟩
      refine ⟨ht₀_sd, fun hsub => ?_⟩
      obtain ⟨f, hf_card, _, ht₀_f, _⟩ := hVS0_dim2 (tetFinset t₀) ht₀_sd hsub
      have hle := Finset.card_le_card ht₀_f
      omega
    · have ht₀_map : tetFinset t₀ ∈ K₀.tets.map tetFinset := List.mem_map.mpr ⟨t₀, ht₀, rfl⟩
      obtain ⟨_, F, hF_mem, hImg⟩ := (hTetFlag (tetFinset t₀)).mp ht₀_map
      have hIsF : IsArrFlag4 planes R_box chambers F :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
      obtain ⟨hF0_r, hF1_r, hF2_r, hF3_ch, _, _, _, _, hle01, hle12, hle23⟩ := hIsF
      have hF3_r : F.2.2.2 ∈ arrRealizable planes R_box := (hChReal F.2.2.2 hF3_ch).1
      have hVertFace : ∀ v ∈ tetFinset t₀, K₀.pos v ∈ arrClosedFace planes R_box F.2.2.2 := by
        intro v hv
        let σ := arrVertOf planes R_box chambers v
        have hσ_in : σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)) := by
          rw [← hImg]
          exact Finset.mem_image_of_mem _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_in
        have hσ_r_le : σ ∈ arrRealizable planes R_box ∧ arrSignLe σ F.2.2.2 := by
          rcases hσ_in with h | h | h | h
          · rw [h]; exact ⟨hF0_r, hLeTrans _ _ _ hle01 (hLeTrans _ _ _ hle12 hle23)⟩
          · rw [h]; exact ⟨hF1_r, hLeTrans _ _ _ hle12 hle23⟩
          · rw [h]; exact ⟨hF2_r, hle23⟩
          · rw [h]; exact ⟨hF3_r, hLeRefl F.2.2.2⟩
        have hbary_in : arrBary planes R_box σ ∈ arrClosedFace planes R_box σ := by
          rw [(hBaryProps σ hσ_r_le.1).2.2.2]
          exact subset_closure (hBaryProps σ hσ_r_le.1).2.2.1
        have hpos_in_σ : K₀.pos v ∈ arrClosedFace planes R_box σ := by
          rw [(hPosEq v).2]
          exact hbary_in
        exact ((hFaceSub σ hσ_r_le.1 F.2.2.2 hF3_r).mpr hσ_r_le.2) hpos_in_σ
      have hSimpFace :
          K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆
            arrClosedFace planes R_box F.2.2.2 := by
        rintro y ⟨z, ⟨hz_nn, hz_sum, hz_supp⟩, rfl⟩
        have hsum_s : ∑ i ∈ tetFinset t₀, z i = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp i hi), hz_sum]
        have hgeom_s : K₀.geomMap z = ∑ i ∈ tetFinset t₀, z i • K₀.pos i := by
          unfold CombMan3.geomMap
          exact (Finset.sum_subset (Finset.subset_univ _)
            (fun i _ hi => by rw [hz_supp i hi, zero_smul])).symm
        rw [hgeom_s]
        exact (hFaceProps F.2.2.2 hF3_r).2.2.1.sum_mem (fun i _ => hz_nn i) hsum_s hVertFace
      rcases (hChProps F.2.2.2 hF3_ch).2.2.1 with hle_c | hge_c
      · exact Or.inl (fun y hy => hle_c y (hSimpFace hy))
      · exact Or.inr (fun y hy => hge_c y (hSimpFace hy))

  exact hFreeMan W_core F_core K₀ V_S₀ hK0_in_W hArrStep.1 hVS0_full hArrStep.2 hUnified


theorem csus_coh_two_simplex_opposite_tet_uniqueness : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
      (σ_ori = 1 ∨ σ_ori = -1) →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      csus_coh_HasUnifiedHalfCharts
        (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore →
      csus_coh_IsTetCalibratedSide
        (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        σ_ori Φ_col r₁ r₂ K_fcore (arrBuildCombMan3 planes R_box chambers) V_S₀ sideOfSimp →
      ∀ f : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n),
        f.card = 3 →
        (arrBuildCombMan3 planes R_box chambers).isSimplexOf f →
        f ⊆ V_S₀ →
        ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ∃! t₀ : Fin (arrBuildCombMan3 planes R_box chambers).n ×
              Fin (arrBuildCombMan3 planes R_box chambers).n ×
              Fin (arrBuildCombMan3 planes R_box chambers).n ×
              Fin (arrBuildCombMan3 planes R_box chambers).n,
            t₀ ∈ (arrBuildCombMan3 planes R_box chambers).tets ∧
            f ⊆ tetFinset t₀ ∧
            sideOfSimp (tetFinset t₀) = sgn :=
by
  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  let sqSum : R3 → ℝ := fun x => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
  have hInnerSelf : ∀ x : R3, inner ℝ x x = sqSum x := by
    intro x
    rw [hInner]
    dsimp [sqSum]
    ring
  have hSqSumPos : ∀ x : R3, x ≠ 0 → 0 < sqSum x := by
    intro x hx
    dsimp [sqSum]
    by_contra hle
    have h0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x 2) ^ 2 := sq_nonneg _
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    have hx2 : x 2 = 0 := by nlinarith
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  have hCross0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hCross1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hCross2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hInnerCross : ∀ u v x : R3, inner ℝ (crossR3 u v) x = det3Vec u v x := by
    intro u v x
    rw [hInner, hCross0, hCross1, hCross2]
    unfold det3Vec
    ring
  have hTriNormInner : ∀ (σ : ℝ) (τ : AnnTri3) (x : R3),
      inner ℝ (csus_tsl_triNormal σ τ) x = σ * det3Vec (τ.2.1 - τ.1) x (τ.2.2 - τ.1) := by
    intro σ τ x
    unfold csus_tsl_triNormal
    rw [real_inner_smul_left, hInnerCross]
    unfold det3Vec
    ring
  have hCrossSmul : ∀ (α β : ℝ) (u : R3), crossR3 (α • u) (β • u) = 0 := by
    intro α β u
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCrossSmulL : ∀ (α : ℝ) (u : R3), crossR3 (α • u) u = 0 := by
    intro α u
    simpa only [one_smul] using hCrossSmul α 1 u
  have hCrossSmulR : ∀ (β : ℝ) (u : R3), crossR3 u (β • u) = 0 := by
    intro β u
    simpa only [one_smul] using hCrossSmul 1 β u
  have hBacCab : ∀ e₁ e₂ ν : R3,
      crossR3 (crossR3 e₁ e₂) ν = (inner ℝ ν e₁) • e₂ - (inner ℝ ν e₂) • e₁ := by
    intro e₁ e₂ ν
    rw [hInner ν e₁, hInner ν e₂]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hLagrange : ∀ u v : R3,
      (inner ℝ u v) ^ 2 + sqSum (crossR3 u v) = sqSum u * sqSum v := by
    intro u v
    dsimp [sqSum]
    rw [hInner, hCross0, hCross1, hCross2]
    ring
  have hCramerRaw : ∀ e₁ e₂ ν x : R3,
      (det3Vec e₁ e₂ ν) • x =
        (det3Vec x e₂ ν) • e₁ + (det3Vec e₁ x ν) • e₂ + (det3Vec e₁ e₂ x) • ν := by
    intro e₁ e₂ ν x
    ext i
    fin_cases i <;> simp [det3Vec] <;> ring
  have hDetZero1 : ∀ v w : R3, det3Vec 0 v w = 0 := fun v w => by simp [det3Vec]
  have hDetZero2 : ∀ u w : R3, det3Vec u 0 w = 0 := fun u w => by simp [det3Vec]
  have hDetZero3 : ∀ u v : R3, det3Vec u v 0 = 0 := fun u v => by simp [det3Vec]
  have hDetSelf12 : ∀ u w : R3, det3Vec u u w = 0 := fun u w => by simp [det3Vec]; ring
  have hDetSelf13 : ∀ u v : R3, det3Vec u v u = 0 := fun u v => by simp [det3Vec]; ring
  have hDetSelf23 : ∀ u v : R3, det3Vec u v v = 0 := fun u v => by simp [det3Vec]; ring
  have hDetCyc : ∀ u v w : R3, det3Vec v w u = det3Vec u v w := fun u v w => by
    simp [det3Vec]; ring
  have hDetSwap12 : ∀ u v w : R3, det3Vec v u w = -det3Vec u v w := fun u v w => by
    simp [det3Vec]; ring
  have hDetFour : ∀ u₀ u₁ u₂ u₃ q₀ : R3,
      det3Vec (u₁ - u₀) (u₂ - u₀) (u₃ - u₀) =
        det3Vec (u₁ - q₀) (u₂ - q₀) (u₃ - q₀) -
        det3Vec (u₀ - q₀) (u₂ - q₀) (u₃ - q₀) +
        det3Vec (u₀ - q₀) (u₁ - q₀) (u₃ - q₀) -
        det3Vec (u₀ - q₀) (u₁ - q₀) (u₂ - q₀) := by
    intro u₀ u₁ u₂ u₃ q₀
    simp [det3Vec]
    ring
  have hMain : ∀ (K₀ : CombMan3) (W_core F_core : Set R3) (σ_ori r₁ r₂ : ℝ)
      (Φ_col : R3 → R3) (K_fcore : List AnnTri3)
      (V_S₀ : Finset (Fin K₀.n)) (sideOfSimp : Finset (Fin K₀.n) → ℝ),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (∀ y ∈ F_core, r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂) →
      annSurfCarrier K_fcore = F_core →
      (∀ t ∈ K_fcore,
        (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet t)) ∧
        r₁ < plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) ∧
        plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) < r₂) →
      (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) →
      K₀.geomMap '' K₀.carrier = W_core →
      (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
        ∃ τ ∈ K_fcore,
          (∀ v ∈ f, K₀.pos v ∈ annTriSet τ) ∧
          ∃ t_a t_b : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
            t_a ∈ K₀.tets ∧ t_b ∈ K₀.tets ∧ t_a ≠ t_b ∧
            f ⊆ tetFinset t_a ∧ f ⊆ tetFinset t_b ∧
            (∀ t₀ ∈ K₀.tets, f ⊆ tetFinset t₀ → t₀ = t_a ∨ t₀ = t_b) ∧
            (∀ w_a ∈ tetFinset t_a \ f, ∀ w_b ∈ tetFinset t_b \ f,
              0 < det3Vec (τ.2.1 - τ.1) (K₀.pos w_a - τ.1) (τ.2.2 - τ.1) *
                  (-det3Vec (τ.2.1 - τ.1) (K₀.pos w_b - τ.1) (τ.2.2 - τ.1)))) →
      (∀ p ∈ F_core, ∀ ε : ℝ, 0 < ε →
        ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
            V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg) →
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
        tetFinset t₀ ∈ sdVertFinset K₀ ∧ ¬ (tetFinset t₀ ⊆ V_S₀) ∧
        ∀ p ∈ (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀)) ∩ F_core,
        ∀ (ε r₀ : ℝ), 0 < r₀ →
        ∀ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
          csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
            V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg →
          Metric.ball p r₀ ⊆ V_p →
          ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
            K₀.geomMap z ∈ Metric.ball p r₀ ∩ (W_core \ F_core) →
            (sideOfSimp (tetFinset t₀) = 1 ↔ K₀.geomMap z ∈ U_pos) ∧
            (sideOfSimp (tetFinset t₀) = -1 ↔ K₀.geomMap z ∈ U_neg)) →
      ∀ f : Finset (Fin K₀.n),
        f.card = 3 →
        K₀.isSimplexOf f →
        f ⊆ V_S₀ →
        ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
            t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn := by
    intro K₀ W_core F_core σ_ori r₁ r₂ Φ_col K_fcore V_S₀ sideOfSimp
      hσ_ori hF_bounds hCarr_Kf hTriProps_Kf hK0_det hK0_img hVS0_full hTwoTets hChart hCalib
      f hf_card hf_simp hf_sub sgn hsgn
    obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hf_eq⟩ := Finset.card_eq_three.mp hf_card
    have hv₀_f : v₀ ∈ f := by rw [hf_eq]; simp
    have hv₁_f : v₁ ∈ f := by rw [hf_eq]; simp
    have hv₂_f : v₂ ∈ f := by rw [hf_eq]; simp
    let p₀ : R3 := K₀.pos v₀
    let p₁ : R3 := K₀.pos v₁
    let p₂ : R3 := K₀.pos v₂
    let e₁ : R3 := p₁ - p₀
    let e₂ : R3 := p₂ - p₀
    let q_f : R3 := (1 / 3 : ℝ) • (p₀ + p₁ + p₂)

    obtain ⟨τ, hτ_mem, hf_τ, t_a, t_b, ht_a, ht_b, _, hf_ta, hf_tb, h_only, h_opp⟩ :=
      hTwoTets f hf_card hf_simp hf_sub
    let a : R3 := τ.1
    let b : R3 := τ.2.1
    let d : R3 := τ.2.2
    let ν_τ : R3 := csus_tsl_triNormal σ_ori τ

    have hFourthVert : ∀ t₀ ∈ K₀.tets, f ⊆ tetFinset t₀ →
        (tetFinset t₀ ∩ V_S₀).Nonempty ∧
        ∃ w : Fin K₀.n, w ∈ tetFinset t₀ \ f ∧ w ∉ V_S₀ ∧ insert w f = tetFinset t₀ := by
      intro t₀ ht₀ hf_t₀
      have hne : (tetFinset t₀ ∩ V_S₀).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hf_t₀ hv₀_f, hf_sub hv₀_f⟩⟩
      have hnot_sub : ¬ (tetFinset t₀ ⊆ V_S₀) := (hCalib t₀ ht₀ hne).2.1
      obtain ⟨w, hw_mem, hw_not_V⟩ := Finset.not_subset.mp hnot_sub
      have hw_not_f : w ∉ f := fun hwf => hw_not_V (hf_sub hwf)
      have hsub_ins : insert w f ⊆ tetFinset t₀ := Finset.insert_subset_iff.mpr ⟨hw_mem, hf_t₀⟩
      have hcard_ins : (insert w f).card = 4 := by
        rw [Finset.card_insert_of_notMem hw_not_f, hf_card]
      have hcard_tet : (tetFinset t₀).card ≤ 4 := by
        unfold tetFinset
        calc ({t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset (Fin K₀.n)).card
            ≤ ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset (Fin K₀.n)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (({t₀.2.2.1, t₀.2.2.2} : Finset (Fin K₀.n)).card + 1) + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ ≤ ((({t₀.2.2.2} : Finset (Fin K₀.n)).card + 1) + 1) + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
      have heq_ins : insert w f = tetFinset t₀ :=
        Finset.eq_of_subset_of_card_le hsub_ins (by omega)
      exact ⟨hne, w, Finset.mem_sdiff.mpr ⟨hw_mem, hw_not_f⟩, hw_not_V, heq_ins⟩

    obtain ⟨_, w_a, hwa_sdiff, hwa_not_V, hta_eq⟩ := hFourthVert t_a ht_a hf_ta
    obtain ⟨_, w_b, hwb_sdiff, hwb_not_V, htb_eq⟩ := hFourthVert t_b ht_b hf_tb
    have hwa_mem : w_a ∈ tetFinset t_a := (Finset.mem_sdiff.mp hwa_sdiff).1
    have hwb_mem : w_b ∈ tetFinset t_b := (Finset.mem_sdiff.mp hwb_sdiff).1

    
    let N_f : R3 := crossR3 e₁ e₂
    have hNf_ne : N_f ≠ 0 := by
      intro hNf_zero
      let q₃ : R3 := K₀.pos w_a
      have h123 : det3Vec (p₁ - p₀) (p₂ - p₀) (q₃ - p₀) = 0 := by
        rw [← hInnerCross]
        change inner ℝ N_f (q₃ - p₀) = 0
        rw [hNf_zero, inner_zero_left]
      have h231 : det3Vec (p₂ - p₀) (q₃ - p₀) (p₁ - p₀) = 0 := by
        rw [hDetCyc]; exact h123
      have h312 : det3Vec (q₃ - p₀) (p₁ - p₀) (p₂ - p₀) = 0 := by
        rw [hDetCyc]; exact h231
      have h213 : det3Vec (p₂ - p₀) (p₁ - p₀) (q₃ - p₀) = 0 := by
        rw [hDetSwap12, h123, neg_zero]
      have h132 : det3Vec (p₁ - p₀) (q₃ - p₀) (p₂ - p₀) = 0 := by
        rw [hDetCyc]; exact h213
      have h321 : det3Vec (q₃ - p₀) (p₂ - p₀) (p₁ - p₀) = 0 := by
        rw [hDetCyc]; exact h132
      have hPosCases : ∀ u ∈ tetFinset t_a,
          K₀.pos u = p₀ ∨ K₀.pos u = p₁ ∨ K₀.pos u = p₂ ∨ K₀.pos u = q₃ := by
        intro u hu
        rw [← hta_eq, hf_eq] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      have hAllZero : ∀ x y z : R3,
          (x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = q₃) →
          (y = p₀ ∨ y = p₁ ∨ y = p₂ ∨ y = q₃) →
          (z = p₀ ∨ z = p₁ ∨ z = p₂ ∨ z = q₃) →
          det3Vec (x - p₀) (y - p₀) (z - p₀) = 0 := by
        intro x y z hx hy hz
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl | rfl <;>
          simp only [sub_self, hDetZero1, hDetZero2, hDetZero3,
            hDetSelf12, hDetSelf13, hDetSelf23,
            h123, h231, h312, h213, h132, h321]
      have hc0 := hPosCases t_a.1 (by simp [tetFinset])
      have hc1 := hPosCases t_a.2.1 (by simp [tetFinset])
      have hc2 := hPosCases t_a.2.2.1 (by simp [tetFinset])
      have hc3 := hPosCases t_a.2.2.2 (by simp [tetFinset])
      have hDetTaPos : 0 < det3Vec (K₀.pos t_a.2.1 - K₀.pos t_a.1)
          (K₀.pos t_a.2.2.1 - K₀.pos t_a.1) (K₀.pos t_a.2.2.2 - K₀.pos t_a.1) :=
        hK0_det t_a ht_a
      rw [hDetFour _ _ _ _ p₀,
        hAllZero _ _ _ hc1 hc2 hc3,
        hAllZero _ _ _ hc0 hc2 hc3,
        hAllZero _ _ _ hc0 hc1 hc3,
        hAllZero _ _ _ hc0 hc1 hc2] at hDetTaPos
      linarith

    have hOpp_ab : 0 < det3Vec (b - a) (K₀.pos w_a - a) (d - a) *
        (-det3Vec (b - a) (K₀.pos w_b - a) (d - a)) :=
      h_opp w_a hwa_sdiff w_b hwb_sdiff
    have hDet_wa_ne : det3Vec (b - a) (K₀.pos w_a - a) (d - a) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hOpp_ab
      exact lt_irrefl 0 hOpp_ab
    have hσ_ne : σ_ori ≠ 0 := by
      rcases hσ_ori with rfl | rfl <;> norm_num
    have hν_inner_wa_ne : inner ℝ ν_τ (K₀.pos w_a - a) ≠ 0 := by
      rw [hTriNormInner]
      exact mul_ne_zero hσ_ne hDet_wa_ne
    have hν_ne : ν_τ ≠ 0 := by
      intro h0
      apply hν_inner_wa_ne
      rw [h0, inner_zero_left]
    have hCross_τ_ne : crossR3 (d - a) (b - a) ≠ 0 := by
      intro h0
      apply hν_ne
      change σ_ori • crossR3 (d - a) (b - a) = 0
      rw [h0, smul_zero]

    
    let S_abd : Set R3 := {y : R3 | ∃ α β γ : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • d = y}
    have hSub_Sabd : annTriSet τ ⊆ S_abd := by
      refine convexHull_min ?_ ?_
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp [a]⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp [b]⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp [d]⟩
      · rintro y₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
          y₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc (u * α₁ + v * α₂) + (u * β₁ + v * β₂) + (u * γ₁ + v * γ₂)
              = u * (α₁ + β₁ + γ₁) + v * (α₂ + β₂ + γ₂) := by ring
            _ = u * 1 + v * 1 := by rw [hsum₁, hsum₂]
            _ = 1 := by linarith
        · module
    have hSabd_sub : S_abd ⊆ annTriSet τ := by
      rintro y ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hConvT : Convex ℝ (annTriSet τ) := convex_convexHull ℝ _
      have ha_T : a ∈ annTriSet τ := subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp [a])
      have hb_T : b ∈ annTriSet τ := subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp [b])
      have hd_T : d ∈ annTriSet τ := subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp [d])
      by_cases hαβ : α + β = 0
      · have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        have hγ1 : γ = 1 := by linarith
        rw [hα0, hβ0, hγ1]
        simpa using hd_T
      · have hαβ_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hαβ)
        let m : R3 := (α / (α + β)) • a + (β / (α + β)) • b
        have hm_T : m ∈ annTriSet τ :=
          hConvT ha_T hb_T (div_nonneg hα (le_of_lt hαβ_pos)) (div_nonneg hβ (le_of_lt hαβ_pos))
            (by rw [← add_div, div_self hαβ])
        have hcomb_T : (α + β) • m + γ • d ∈ annTriSet τ :=
          hConvT hm_T hd_T (le_of_lt hαβ_pos) hγ hsum
        have heq_comb : (α + β) • m + γ • d = α • a + β • b + γ • d := by
          dsimp [m]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hαβ, mul_div_cancel₀ _ hαβ]
        rwa [heq_comb] at hcomb_T
    have hTri_sub_F : annTriSet τ ⊆ F_core := by
      intro y hy
      rw [← hCarr_Kf]
      exact ⟨τ, hτ_mem, hy⟩

    obtain ⟨α₀_w, β₀_w, γ₀_w, hα₀_w, hβ₀_w, hγ₀_w, hsum₀_w, hp₀_eq⟩ := hSub_Sabd (hf_τ v₀ hv₀_f)
    obtain ⟨α₁_w, β₁_w, γ₁_w, hα₁_w, hβ₁_w, hγ₁_w, hsum₁_w, hp₁_eq⟩ := hSub_Sabd (hf_τ v₁ hv₁_f)
    obtain ⟨α₂_w, β₂_w, γ₂_w, hα₂_w, hβ₂_w, hγ₂_w, hsum₂_w, hp₂_eq⟩ := hSub_Sabd (hf_τ v₂ hv₂_f)
    change α₀_w • a + β₀_w • b + γ₀_w • d = p₀ at hp₀_eq
    change α₁_w • a + β₁_w • b + γ₁_w • d = p₁ at hp₁_eq
    change α₂_w • a + β₂_w • b + γ₂_w • d = p₂ at hp₂_eq

    let α_bar : ℝ := (α₀_w + α₁_w + α₂_w) / 3
    let β_bar : ℝ := (β₀_w + β₁_w + β₂_w) / 3
    let γ_bar : ℝ := (γ₀_w + γ₁_w + γ₂_w) / 3
    have hbar_sum : α_bar + β_bar + γ_bar = 1 := by
      dsimp [α_bar, β_bar, γ_bar]
      linarith
    have hqf_eq : α_bar • a + β_bar • b + γ_bar • d = q_f := by
      dsimp [α_bar, β_bar, γ_bar, q_f]
      rw [← hp₀_eq, ← hp₁_eq, ← hp₂_eq]
      module
    have hγ_bar_pos : 0 < γ_bar := by
      by_contra hle
      have hγ0_z : γ₀_w = 0 := by dsimp [γ_bar] at hle; linarith
      have hγ1_z : γ₁_w = 0 := by dsimp [γ_bar] at hle; linarith
      have hγ2_z : γ₂_w = 0 := by dsimp [γ_bar] at hle; linarith
      have he₁_eq : e₁ = (β₁_w - β₀_w) • (b - a) := by
        dsimp [e₁]
        rw [← hp₁_eq, ← hp₀_eq, hγ1_z, hγ0_z,
          show α₁_w = 1 - β₁_w by linarith, show α₀_w = 1 - β₀_w by linarith]
        module
      have he₂_eq : e₂ = (β₂_w - β₀_w) • (b - a) := by
        dsimp [e₂]
        rw [← hp₂_eq, ← hp₀_eq, hγ2_z, hγ0_z,
          show α₂_w = 1 - β₂_w by linarith, show α₀_w = 1 - β₀_w by linarith]
        module
      apply hNf_ne
      dsimp [N_f]
      rw [he₁_eq, he₂_eq]
      exact hCrossSmul _ _ _
    have hβ_bar_pos : 0 < β_bar := by
      by_contra hle
      have hβ0_z : β₀_w = 0 := by dsimp [β_bar] at hle; linarith
      have hβ1_z : β₁_w = 0 := by dsimp [β_bar] at hle; linarith
      have hβ2_z : β₂_w = 0 := by dsimp [β_bar] at hle; linarith
      have he₁_eq : e₁ = (γ₁_w - γ₀_w) • (d - a) := by
        dsimp [e₁]
        rw [← hp₁_eq, ← hp₀_eq, hβ1_z, hβ0_z,
          show α₁_w = 1 - γ₁_w by linarith, show α₀_w = 1 - γ₀_w by linarith]
        module
      have he₂_eq : e₂ = (γ₂_w - γ₀_w) • (d - a) := by
        dsimp [e₂]
        rw [← hp₂_eq, ← hp₀_eq, hβ2_z, hβ0_z,
          show α₂_w = 1 - γ₂_w by linarith, show α₀_w = 1 - γ₀_w by linarith]
        module
      apply hNf_ne
      dsimp [N_f]
      rw [he₁_eq, he₂_eq]
      exact hCrossSmul _ _ _
    have hα_bar_pos : 0 < α_bar := by
      by_contra hle
      have hα0_z : α₀_w = 0 := by dsimp [α_bar] at hle; linarith
      have hα1_z : α₁_w = 0 := by dsimp [α_bar] at hle; linarith
      have hα2_z : α₂_w = 0 := by dsimp [α_bar] at hle; linarith
      have he₁_eq : e₁ = (γ₁_w - γ₀_w) • (d - b) := by
        dsimp [e₁]
        rw [← hp₁_eq, ← hp₀_eq, hα1_z, hα0_z,
          show β₁_w = 1 - γ₁_w by linarith, show β₀_w = 1 - γ₀_w by linarith]
        module
      have he₂_eq : e₂ = (γ₂_w - γ₀_w) • (d - b) := by
        dsimp [e₂]
        rw [← hp₂_eq, ← hp₀_eq, hα2_z, hα0_z,
          show β₂_w = 1 - γ₂_w by linarith, show β₀_w = 1 - γ₀_w by linarith]
        module
      apply hNf_ne
      dsimp [N_f]
      rw [he₁_eq, he₂_eq]
      exact hCrossSmul _ _ _

    have hqf_Sabd : q_f ∈ S_abd :=
      ⟨α_bar, β_bar, γ_bar, le_of_lt hα_bar_pos, le_of_lt hβ_bar_pos, le_of_lt hγ_bar_pos,
        hbar_sum, hqf_eq⟩
    have hqf_tri : q_f ∈ annTriSet τ := hSabd_sub hqf_Sabd
    have hqf_F : q_f ∈ F_core := hTri_sub_F hqf_tri

    have hqf_sub_a : q_f - a = β_bar • (b - a) + γ_bar • (d - a) := by
      rw [← hqf_eq, show α_bar = 1 - β_bar - γ_bar by linarith]
      module
    have hqf_relInt : q_f ∈ csus_tsl_triRelInt τ := by
      refine ⟨hqf_tri, ?_, ?_, ?_⟩
      · rintro ⟨s, t, _, _, hst, hst_eq⟩
        have hseg_sub : q_f - a = t • (b - a) := by
          rw [← hst_eq, show s = 1 - t by linarith]
          module
        have hγ_eq : γ_bar • (d - a) = (t - β_bar) • (b - a) := by
          calc γ_bar • (d - a) = (q_f - a) - β_bar • (b - a) := by rw [hqf_sub_a]; module
            _ = t • (b - a) - β_bar • (b - a) := by rw [hseg_sub]
            _ = (t - β_bar) • (b - a) := by module
        have hda_eq : d - a = (γ_bar⁻¹ * (t - β_bar)) • (b - a) := by
          calc d - a = γ_bar⁻¹ • (γ_bar • (d - a)) := (inv_smul_smul₀ (ne_of_gt hγ_bar_pos) _).symm
            _ = γ_bar⁻¹ • ((t - β_bar) • (b - a)) := by rw [hγ_eq]
            _ = (γ_bar⁻¹ * (t - β_bar)) • (b - a) := smul_smul _ _ _
        apply hCross_τ_ne
        rw [hda_eq]
        exact hCrossSmulL _ _
      · rintro ⟨s, t, _, _, hst, hst_eq⟩
        have hseg_sub : q_f - a = s • (b - a) + t • (d - a) := by
          calc q_f - a = (s • b + t • d) - (s + t) • a := by rw [hst_eq, hst, one_smul]
            _ = s • (b - a) + t • (d - a) := by module
        have hlin_zero : (s - β_bar) • (b - a) + (t - γ_bar) • (d - a) = 0 := by
          calc (s - β_bar) • (b - a) + (t - γ_bar) • (d - a)
              = (s • (b - a) + t • (d - a)) - (β_bar • (b - a) + γ_bar • (d - a)) := by module
            _ = (q_f - a) - (q_f - a) := by rw [← hseg_sub, ← hqf_sub_a]
            _ = 0 := sub_self _
        by_cases htγ : t - γ_bar = 0
        · have hsβ_ne : s - β_bar ≠ 0 := by linarith
          have hs_zero : (s - β_bar) • (b - a) = 0 := by
            simpa [htγ] using hlin_zero
          have hba_zero : b - a = 0 := by
            calc b - a = (s - β_bar)⁻¹ • ((s - β_bar) • (b - a)) := (inv_smul_smul₀ hsβ_ne _).symm
              _ = 0 := by rw [hs_zero, smul_zero]
          have hba_smul : b - a = (0 : ℝ) • (d - a) := by rw [hba_zero]; simp
          apply hCross_τ_ne
          rw [hba_smul]
          exact hCrossSmulR _ _
        · have ht_eq : (t - γ_bar) • (d - a) = (-(s - β_bar)) • (b - a) := by
            calc (t - γ_bar) • (d - a)
                = ((s - β_bar) • (b - a) + (t - γ_bar) • (d - a)) - (s - β_bar) • (b - a) := by
                  module
              _ = 0 - (s - β_bar) • (b - a) := by rw [hlin_zero]
              _ = (-(s - β_bar)) • (b - a) := by module
          have hda_eq : d - a = ((t - γ_bar)⁻¹ * -(s - β_bar)) • (b - a) := by
            calc d - a = (t - γ_bar)⁻¹ • ((t - γ_bar) • (d - a)) := (inv_smul_smul₀ htγ _).symm
              _ = (t - γ_bar)⁻¹ • ((-(s - β_bar)) • (b - a)) := by rw [ht_eq]
              _ = ((t - γ_bar)⁻¹ * -(s - β_bar)) • (b - a) := smul_smul _ _ _
          apply hCross_τ_ne
          rw [hda_eq]
          exact hCrossSmulL _ _
      · rintro ⟨s, t, _, _, hst, hst_eq⟩
        have hseg_sub : q_f - a = s • (d - a) := by
          rw [← hst_eq, show t = 1 - s by linarith]
          module
        have hβ_eq : β_bar • (b - a) = (s - γ_bar) • (d - a) := by
          calc β_bar • (b - a) = (q_f - a) - γ_bar • (d - a) := by rw [hqf_sub_a]; module
            _ = s • (d - a) - γ_bar • (d - a) := by rw [hseg_sub]
            _ = (s - γ_bar) • (d - a) := by module
        have hba_eq : b - a = (β_bar⁻¹ * (s - γ_bar)) • (d - a) := by
          calc b - a = β_bar⁻¹ • (β_bar • (b - a)) := (inv_smul_smul₀ (ne_of_gt hβ_bar_pos) _).symm
            _ = β_bar⁻¹ • ((s - γ_bar) • (d - a)) := by rw [hβ_eq]
            _ = (β_bar⁻¹ * (s - γ_bar)) • (d - a) := smul_smul _ _ _
        apply hCross_τ_ne
        rw [hba_eq]
        exact hCrossSmulR _ _

    obtain ⟨⟨g_r, hg_eq⟩, hm_lo_raw, hm_hi_raw⟩ := hTriProps_Kf τ hτ_mem
    have hg_at : ∀ y ∈ annTriSet τ, plTorusDist (Φ_col y) = g_r y := fun y hy => hg_eq hy
    have hg_bary : ∀ α β γ : ℝ, α + β + γ = 1 →
        g_r (α • a + β • b + γ • d) = α * g_r a + β * g_r b + γ * g_r d := by
      intro α β γ hsum
      have hlin : ∀ y : R3, g_r y = g_r.linear y + g_r 0 := by
        intro y
        simpa [vadd_eq_add, add_zero] using g_r.map_vadd (0 : R3) y
      rw [hlin, hlin a, hlin b, hlin d, map_add, map_add,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      calc α * g_r.linear a + β * g_r.linear b + γ * g_r.linear d + g_r 0
          = α * g_r.linear a + β * g_r.linear b + γ * g_r.linear d + 1 * g_r 0 := by ring
        _ = α * g_r.linear a + β * g_r.linear b + γ * g_r.linear d + (α + β + γ) * g_r 0 := by
            rw [← hsum]
        _ = α * (g_r.linear a + g_r 0) + β * (g_r.linear b + g_r 0) +
            γ * (g_r.linear d + g_r 0) := by ring
    let m_τ : R3 := (1 / 3 : ℝ) • (a + b + d)
    have hm_τ_eq : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • d = m_τ := by
      dsimp [m_τ]; module
    have hm_τ_tri : m_τ ∈ annTriSet τ :=
      hSabd_sub ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, hm_τ_eq⟩
    have hm_gr : g_r m_τ = (1 / 3 : ℝ) * g_r a + (1 / 3 : ℝ) * g_r b + (1 / 3 : ℝ) * g_r d := by
      rw [← hm_τ_eq]
      exact hg_bary (1 / 3) (1 / 3) (1 / 3) (by norm_num)
    have hm_lo : r₁ < (1 / 3 : ℝ) * g_r a + (1 / 3 : ℝ) * g_r b + (1 / 3 : ℝ) * g_r d := by
      rw [← hm_gr, ← hg_at m_τ hm_τ_tri]
      exact hm_lo_raw
    have hm_hi : (1 / 3 : ℝ) * g_r a + (1 / 3 : ℝ) * g_r b + (1 / 3 : ℝ) * g_r d < r₂ := by
      rw [← hm_gr, ← hg_at m_τ hm_τ_tri]
      exact hm_hi_raw
    have ha_tri : a ∈ annTriSet τ := subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp [a])
    have hb_tri : b ∈ annTriSet τ := subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp [b])
    have hd_tri : d ∈ annTriSet τ := subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp [d])
    have ha_bds : r₁ ≤ g_r a ∧ g_r a ≤ r₂ := by
      rw [← hg_at a ha_tri]; exact hF_bounds a (hTri_sub_F ha_tri)
    have hb_bds : r₁ ≤ g_r b ∧ g_r b ≤ r₂ := by
      rw [← hg_at b hb_tri]; exact hF_bounds b (hTri_sub_F hb_tri)
    have hd_bds : r₁ ≤ g_r d ∧ g_r d ≤ r₂ := by
      rw [← hg_at d hd_tri]; exact hF_bounds d (hTri_sub_F hd_tri)
    have hqf_gr : g_r q_f = α_bar * g_r a + β_bar * g_r b + γ_bar * g_r d := by
      rw [← hqf_eq]
      exact hg_bary α_bar β_bar γ_bar hbar_sum
    have hqf_r1 : r₁ < plTorusDist (Φ_col q_f) := by
      rw [hg_at q_f hqf_tri, hqf_gr]
      by_contra hle
      have hdiff : α_bar * (g_r a - r₁) + β_bar * (g_r b - r₁) + γ_bar * (g_r d - r₁) ≤ 0 := by
        have h1 : α_bar * (g_r a - r₁) + β_bar * (g_r b - r₁) + γ_bar * (g_r d - r₁) =
            (α_bar * g_r a + β_bar * g_r b + γ_bar * g_r d) - (α_bar + β_bar + γ_bar) * r₁ := by
          ring
        rw [h1, hbar_sum, one_mul]
        linarith
      have hn1 : 0 ≤ α_bar * (g_r a - r₁) := mul_nonneg (le_of_lt hα_bar_pos) (by linarith [ha_bds.1])
      have hn2 : 0 ≤ β_bar * (g_r b - r₁) := mul_nonneg (le_of_lt hβ_bar_pos) (by linarith [hb_bds.1])
      have hn3 : 0 ≤ γ_bar * (g_r d - r₁) := mul_nonneg (le_of_lt hγ_bar_pos) (by linarith [hd_bds.1])
      have hz1 : g_r a - r₁ = 0 :=
        (mul_eq_zero.mp (by linarith : α_bar * (g_r a - r₁) = 0)).resolve_left (ne_of_gt hα_bar_pos)
      have hz2 : g_r b - r₁ = 0 :=
        (mul_eq_zero.mp (by linarith : β_bar * (g_r b - r₁) = 0)).resolve_left (ne_of_gt hβ_bar_pos)
      have hz3 : g_r d - r₁ = 0 :=
        (mul_eq_zero.mp (by linarith : γ_bar * (g_r d - r₁) = 0)).resolve_left (ne_of_gt hγ_bar_pos)
      linarith
    have hqf_r2 : plTorusDist (Φ_col q_f) < r₂ := by
      rw [hg_at q_f hqf_tri, hqf_gr]
      by_contra hge
      have hdiff : α_bar * (r₂ - g_r a) + β_bar * (r₂ - g_r b) + γ_bar * (r₂ - g_r d) ≤ 0 := by
        have h1 : α_bar * (r₂ - g_r a) + β_bar * (r₂ - g_r b) + γ_bar * (r₂ - g_r d) =
            (α_bar + β_bar + γ_bar) * r₂ - (α_bar * g_r a + β_bar * g_r b + γ_bar * g_r d) := by
          ring
        rw [h1, hbar_sum, one_mul]
        linarith
      have hn1 : 0 ≤ α_bar * (r₂ - g_r a) := mul_nonneg (le_of_lt hα_bar_pos) (by linarith [ha_bds.2])
      have hn2 : 0 ≤ β_bar * (r₂ - g_r b) := mul_nonneg (le_of_lt hβ_bar_pos) (by linarith [hb_bds.2])
      have hn3 : 0 ≤ γ_bar * (r₂ - g_r d) := mul_nonneg (le_of_lt hγ_bar_pos) (by linarith [hd_bds.2])
      have hz1 : r₂ - g_r a = 0 :=
        (mul_eq_zero.mp (by linarith : α_bar * (r₂ - g_r a) = 0)).resolve_left (ne_of_gt hα_bar_pos)
      have hz2 : r₂ - g_r b = 0 :=
        (mul_eq_zero.mp (by linarith : β_bar * (r₂ - g_r b) = 0)).resolve_left (ne_of_gt hβ_bar_pos)
      have hz3 : r₂ - g_r d = 0 :=
        (mul_eq_zero.mp (by linarith : γ_bar * (r₂ - g_r d) = 0)).resolve_left (ne_of_gt hγ_bar_pos)
      linarith

    
    have hν_orth_Sabd : ∀ y ∈ S_abd, inner ℝ ν_τ (y - a) = 0 := by
      rintro y ⟨α, β, γ, _, _, _, hsum, rfl⟩
      have hsub : (α • a + β • b + γ • d) - a = β • (b - a) + γ • (d - a) := by
        rw [show α = 1 - β - γ by linarith]
        module
      rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hTriNormInner, hTriNormInner, hDetSelf12, hDetSelf23]
      ring
    have hν_e1 : inner ℝ ν_τ e₁ = 0 := by
      have hsub : e₁ = (p₁ - a) - (p₀ - a) := by dsimp [e₁]; abel
      rw [hsub, inner_sub_right,
        hν_orth_Sabd p₁ (hSub_Sabd (hf_τ v₁ hv₁_f)),
        hν_orth_Sabd p₀ (hSub_Sabd (hf_τ v₀ hv₀_f)), sub_self]
    have hν_e2 : inner ℝ ν_τ e₂ = 0 := by
      have hsub : e₂ = (p₂ - a) - (p₀ - a) := by dsimp [e₂]; abel
      rw [hsub, inner_sub_right,
        hν_orth_Sabd p₂ (hSub_Sabd (hf_τ v₂ hv₂_f)),
        hν_orth_Sabd p₀ (hSub_Sabd (hf_τ v₀ hv₀_f)), sub_self]
    have hν_qf : inner ℝ ν_τ (q_f - a) = 0 := hν_orth_Sabd q_f hqf_Sabd

    have hCross_Nf_ν : crossR3 N_f ν_τ = 0 := by
      dsimp [N_f]
      rw [hBacCab, hν_e1, hν_e2, zero_smul, zero_smul, sub_self]
    let D : ℝ := det3Vec e₁ e₂ ν_τ
    have hD_sq : D ^ 2 = sqSum N_f * sqSum ν_τ := by
      have hLag := hLagrange N_f ν_τ
      have hSq0 : sqSum (crossR3 N_f ν_τ) = 0 := by
        rw [hCross_Nf_ν]; simp [sqSum]
      have hInEq : inner ℝ N_f ν_τ = D := hInnerCross e₁ e₂ ν_τ
      rw [hSq0, hInEq, add_zero] at hLag
      exact hLag
    have hSqNf_pos : 0 < sqSum N_f := hSqSumPos N_f hNf_ne
    have hSqν_pos : 0 < sqSum ν_τ := hSqSumPos ν_τ hν_ne
    have hD_ne : D ≠ 0 := by
      intro hD0
      have hpos : 0 < D ^ 2 := by rw [hD_sq]; exact mul_pos hSqNf_pos hSqν_pos
      rw [hD0] at hpos
      norm_num at hpos

    let c₁_of : Fin K₀.n → ℝ := fun w => det3Vec (K₀.pos w - q_f) e₂ ν_τ / D
    let c₂_of : Fin K₀.n → ℝ := fun w => det3Vec e₁ (K₀.pos w - q_f) ν_τ / D
    let κ_of : Fin K₀.n → ℝ := fun w => det3Vec e₁ e₂ (K₀.pos w - q_f) / D
    have hCramer_w : ∀ w : Fin K₀.n,
        K₀.pos w = q_f + c₁_of w • e₁ + c₂_of w • e₂ + κ_of w • ν_τ := by
      intro w
      let x : R3 := K₀.pos w - q_f
      have hx : x = c₁_of w • e₁ + c₂_of w • e₂ + κ_of w • ν_τ := by
        calc x = D⁻¹ • (D • x) := (inv_smul_smul₀ hD_ne x).symm
          _ = D⁻¹ • ((det3Vec x e₂ ν_τ) • e₁ + (det3Vec e₁ x ν_τ) • e₂ +
              (det3Vec e₁ e₂ x) • ν_τ) := by rw [hCramerRaw e₁ e₂ ν_τ x]
          _ = c₁_of w • e₁ + c₂_of w • e₂ + κ_of w • ν_τ := by
              dsimp [c₁_of, c₂_of, κ_of, x]
              simp only [smul_add, smul_smul, div_eq_inv_mul]
      calc K₀.pos w = q_f + x := by dsimp [x]; abel
        _ = q_f + c₁_of w • e₁ + c₂_of w • e₂ + κ_of w • ν_τ := by rw [hx]; abel

    have hκ_formula : ∀ w : Fin K₀.n,
        κ_of w * sqSum ν_τ = σ_ori * det3Vec (b - a) (K₀.pos w - a) (d - a) := by
      intro w
      have hSub_w : K₀.pos w - q_f = c₁_of w • e₁ + c₂_of w • e₂ + κ_of w • ν_τ := by
        calc K₀.pos w - q_f
            = (q_f + c₁_of w • e₁ + c₂_of w • e₂ + κ_of w • ν_τ) - q_f := by
              rw [← hCramer_w w]
          _ = c₁_of w • e₁ + c₂_of w • e₂ + κ_of w • ν_τ := by abel
      have hLHS : inner ℝ ν_τ (K₀.pos w - q_f) = κ_of w * sqSum ν_τ := by
        rw [hSub_w, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          hν_e1, hν_e2, hInnerSelf]
        ring
      have hRHS : inner ℝ ν_τ (K₀.pos w - q_f) =
          σ_ori * det3Vec (b - a) (K₀.pos w - a) (d - a) := by
        rw [show K₀.pos w - q_f = (K₀.pos w - a) - (q_f - a) by abel,
          inner_sub_right, hν_qf, sub_zero, hTriNormInner]
      exact hLHS.symm.trans hRHS

    have hσ_sq : σ_ori ^ 2 = 1 := by
      rcases hσ_ori with rfl | rfl <;> norm_num
    have hκ_prod_neg : κ_of w_a * κ_of w_b < 0 := by
      have hprod_eq : (κ_of w_a * κ_of w_b) * (sqSum ν_τ) ^ 2 =
          -(det3Vec (b - a) (K₀.pos w_a - a) (d - a) *
            (-det3Vec (b - a) (K₀.pos w_b - a) (d - a))) := by
        calc (κ_of w_a * κ_of w_b) * (sqSum ν_τ) ^ 2
            = (κ_of w_a * sqSum ν_τ) * (κ_of w_b * sqSum ν_τ) := by ring
          _ = (σ_ori * det3Vec (b - a) (K₀.pos w_a - a) (d - a)) *
              (σ_ori * det3Vec (b - a) (K₀.pos w_b - a) (d - a)) := by
              rw [hκ_formula w_a, hκ_formula w_b]
          _ = σ_ori ^ 2 * (det3Vec (b - a) (K₀.pos w_a - a) (d - a) *
              det3Vec (b - a) (K₀.pos w_b - a) (d - a)) := by ring
          _ = -(det3Vec (b - a) (K₀.pos w_a - a) (d - a) *
              (-det3Vec (b - a) (K₀.pos w_b - a) (d - a))) := by
              rw [hσ_sq]; ring
      have hprod_lt : (κ_of w_a * κ_of w_b) * (sqSum ν_τ) ^ 2 < 0 := by
        linarith [hOpp_ab]
      by_contra hge
      have hnn : 0 ≤ (κ_of w_a * κ_of w_b) * (sqSum ν_τ) ^ 2 :=
        mul_nonneg (not_lt.mp hge) (sq_nonneg _)
      linarith

    
    let e_std : Fin K₀.n → (Fin K₀.n → ℝ) := fun u i => if i = u then 1 else 0
    have hE_same : ∀ u : Fin K₀.n, e_std u u = 1 := fun u => by simp [e_std]
    have hE_ne : ∀ {u i : Fin K₀.n}, i ≠ u → e_std u i = 0 := fun hi => by simp [e_std, hi]
    have hSumSingle : ∀ u : Fin K₀.n, ∑ i : Fin K₀.n, e_std u i = 1 := by
      intro u
      rw [Fintype.sum_eq_single u (fun i hi => hE_ne hi), hE_same]
    have hSumSmul : ∀ (r : ℝ) (u : Fin K₀.n), ∑ i : Fin K₀.n, r * e_std u i = r := by
      intro r u
      rw [← Finset.mul_sum, hSumSingle, mul_one]
    have hSingleNonneg : ∀ u i : Fin K₀.n, 0 ≤ e_std u i := by
      intro u i
      by_cases h : i = u
      · subst h; rw [hE_same]; exact zero_le_one
      · rw [hE_ne h]
    have hGeomSingle : ∀ u : Fin K₀.n, K₀.geomMap (e_std u) = K₀.pos u := by
      intro u
      unfold CombMan3.geomMap
      rw [Fintype.sum_eq_single u (fun i hi => by rw [hE_ne hi, zero_smul]),
        hE_same, one_smul]
    have hGeomAdd : ∀ w₁ w₂ : Fin K₀.n → ℝ,
        K₀.geomMap (w₁ + w₂) = K₀.geomMap w₁ + K₀.geomMap w₂ := by
      intro w₁ w₂
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hGeomSmul : ∀ (r : ℝ) (w : Fin K₀.n → ℝ),
        K₀.geomMap (r • w) = r • K₀.geomMap w := by
      intro r w
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

    obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg, hCalChart⟩ :=
      hChart q_f hqf_F 1 zero_lt_one
    obtain ⟨hOpen_Vp, hqf_Vp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNormRay⟩ :=
      id hCalChart
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hOpen_Vp q_f hqf_Vp
    obtain ⟨δ_qf, hδ_pos, hRay_qf⟩ :=
      hNormRay τ hτ_mem q_f ⟨hqf_Vp, hqf_relInt⟩ hqf_r1 hqf_r2

    have hSignOfTet : ∀ t_s ∈ K₀.tets, ∀ w_s : Fin K₀.n,
        f ⊆ tetFinset t_s → w_s ∈ tetFinset t_s → w_s ∉ V_S₀ →
        (0 < κ_of w_s → sideOfSimp (tetFinset t_s) = 1) ∧
        (κ_of w_s < 0 → sideOfSimp (tetFinset t_s) = -1) := by
      intro t_s ht_s w_s hf_t hw_mem hw_not_V
      have hne_inter : (tetFinset t_s ∩ V_S₀).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hf_t hv₀_f, hf_sub hv₀_f⟩⟩
      let w_bar : Fin K₀.n → ℝ :=
        (1 / 3 : ℝ) • e_std v₀ + (1 / 3 : ℝ) • e_std v₁ + (1 / 3 : ℝ) • e_std v₂
      have hw_bar_simp : w_bar ∈ simplexCarrier K₀.n (tetFinset t_s) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [w_bar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h0 := hSingleNonneg v₀ i
          have h1 := hSingleNonneg v₁ i
          have h2 := hSingleNonneg v₂ i
          linarith
        · simp only [w_bar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, hSumSmul]
          norm_num
        · intro i hi_not
          have hi0 : i ≠ v₀ := fun h => hi_not (h ▸ hf_t hv₀_f)
          have hi1 : i ≠ v₁ := fun h => hi_not (h ▸ hf_t hv₁_f)
          have hi2 : i ≠ v₂ := fun h => hi_not (h ▸ hf_t hv₂_f)
          simp only [w_bar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hE_ne hi0, hE_ne hi1, hE_ne hi2]
          ring
      have hw_bar_geom : K₀.geomMap w_bar = q_f := by
        dsimp [w_bar, q_f, p₀, p₁, p₂]
        rw [hGeomAdd, hGeomAdd, hGeomSmul, hGeomSmul, hGeomSmul,
          hGeomSingle, hGeomSingle, hGeomSingle]
        module
      have hqf_in_tetF : q_f ∈ (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t_s)) ∩ F_core :=
        ⟨⟨w_bar, hw_bar_simp, hw_bar_geom⟩, hqf_F⟩

      let c₁ : ℝ := c₁_of w_s
      let c₂ : ℝ := c₂_of w_s
      let κ_s : ℝ := κ_of w_s
      let B₁ : ℝ := 2 * (1 + 3 * (|c₁| + |c₂|))
      let B₂ : ℝ := 2 * (|κ_s| + 1)
      let B₃ : ℝ := 2 * (|κ_s| * ‖ν_τ‖ + 1)
      have hB₁_pos : 0 < B₁ := by dsimp [B₁]; linarith [abs_nonneg c₁, abs_nonneg c₂]
      have hB₂_pos : 0 < B₂ := by dsimp [B₂]; linarith [abs_nonneg κ_s]
      have hB₃_pos : 0 < B₃ := by
        dsimp [B₃]
        linarith [mul_nonneg (abs_nonneg κ_s) (norm_nonneg ν_τ)]
      let lam : ℝ := min (1 / B₁) (min (δ_qf / B₂) (r₀ / B₃))
      have hlam_pos : 0 < lam :=
        lt_min (div_pos one_pos hB₁_pos)
          (lt_min (div_pos hδ_pos hB₂_pos) (div_pos hr₀_pos hB₃_pos))
      have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
      have hlam_B₁ : 2 * lam + 6 * (lam * |c₁|) + 6 * (lam * |c₂|) ≤ 1 := by
        calc 2 * lam + 6 * (lam * |c₁|) + 6 * (lam * |c₂|)
            = lam * B₁ := by dsimp [B₁]; ring
          _ ≤ 1 := (le_div_iff₀ hB₁_pos).mp (min_le_left _ _)
      have hlam_B₂ : 2 * (lam * |κ_s|) + 2 * lam ≤ δ_qf := by
        calc 2 * (lam * |κ_s|) + 2 * lam
            = lam * B₂ := by dsimp [B₂]; ring
          _ ≤ δ_qf := (le_div_iff₀ hB₂_pos).mp (le_trans (min_le_right _ _) (min_le_left _ _))
      have hlam_B₃ : 2 * (lam * (|κ_s| * ‖ν_τ‖)) + 2 * lam ≤ r₀ := by
        calc 2 * (lam * (|κ_s| * ‖ν_τ‖)) + 2 * lam
            = lam * B₃ := by dsimp [B₃]; ring
          _ ≤ r₀ := (le_div_iff₀ hB₃_pos).mp (le_trans (min_le_right _ _) (min_le_right _ _))

      let α₀_z : ℝ := (1 - lam) / 3 + lam * (c₁ + c₂)
      let α₁_z : ℝ := (1 - lam) / 3 - lam * c₁
      let α₂_z : ℝ := (1 - lam) / 3 - lam * c₂
      have hc₁_lo : -(lam * |c₁|) ≤ lam * c₁ := by
        have h := mul_le_mul_of_nonneg_left (neg_abs_le c₁) hlam_nonneg
        linarith
      have hc₁_hi : lam * c₁ ≤ lam * |c₁| :=
        mul_le_mul_of_nonneg_left (le_abs_self c₁) hlam_nonneg
      have hc₂_lo : -(lam * |c₂|) ≤ lam * c₂ := by
        have h := mul_le_mul_of_nonneg_left (neg_abs_le c₂) hlam_nonneg
        linarith
      have hc₂_hi : lam * c₂ ≤ lam * |c₂| :=
        mul_le_mul_of_nonneg_left (le_abs_self c₂) hlam_nonneg
      have hα₀_z_nn : 0 ≤ α₀_z := by
        dsimp [α₀_z]
        rw [mul_add]
        linarith
      have hα₁_z_nn : 0 ≤ α₁_z := by dsimp [α₁_z]; linarith
      have hα₂_z_nn : 0 ≤ α₂_z := by dsimp [α₂_z]; linarith

      let z : Fin K₀.n → ℝ :=
        α₀_z • e_std v₀ + α₁_z • e_std v₁ + α₂_z • e_std v₂ + lam • e_std w_s
      have hz_simp : z ∈ simplexCarrier K₀.n (tetFinset t_s) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h0 : 0 ≤ α₀_z * e_std v₀ i := mul_nonneg hα₀_z_nn (hSingleNonneg v₀ i)
          have h1 : 0 ≤ α₁_z * e_std v₁ i := mul_nonneg hα₁_z_nn (hSingleNonneg v₁ i)
          have h2 : 0 ≤ α₂_z * e_std v₂ i := mul_nonneg hα₂_z_nn (hSingleNonneg v₂ i)
          have h3 : 0 ≤ lam * e_std w_s i := mul_nonneg hlam_nonneg (hSingleNonneg w_s i)
          linarith
        · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, hSumSmul]
          dsimp [α₀_z, α₁_z, α₂_z]
          ring
        · intro i hi_not
          have hi0 : i ≠ v₀ := fun h => hi_not (h ▸ hf_t hv₀_f)
          have hi1 : i ≠ v₁ := fun h => hi_not (h ▸ hf_t hv₁_f)
          have hi2 : i ≠ v₂ := fun h => hi_not (h ▸ hf_t hv₂_f)
          have hiw : i ≠ w_s := fun h => hi_not (h ▸ hw_mem)
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hE_ne hi0, hE_ne hi1, hE_ne hi2, hE_ne hiw]
          ring
      have hz_carr : z ∈ K₀.carrier := ⟨t_s, ht_s, hz_simp⟩
      have hz_geom : K₀.geomMap z = q_f + (lam * κ_s) • ν_τ := by
        dsimp [z]
        rw [hGeomAdd, hGeomAdd, hGeomAdd,
          hGeomSmul, hGeomSmul, hGeomSmul, hGeomSmul,
          hGeomSingle, hGeomSingle, hGeomSingle, hGeomSingle,
          hCramer_w w_s]
        dsimp [α₀_z, α₁_z, α₂_z, c₁, c₂, κ_s, q_f, e₁, e₂, p₀, p₁, p₂]
        module
      have hz_ball : K₀.geomMap z ∈ Metric.ball q_f r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, hz_geom, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hlam_pos, mul_assoc]
        have hnn : 0 ≤ lam * (|κ_s| * ‖ν_τ‖) :=
          mul_nonneg hlam_nonneg (mul_nonneg (abs_nonneg κ_s) (norm_nonneg ν_τ))
        linarith
      have hz_Wcore : K₀.geomMap z ∈ W_core := by
        rw [← hK0_img]
        exact Set.mem_image_of_mem _ hz_carr
      have hz_not_F : K₀.geomMap z ∉ F_core := by
        intro hzF
        have hAllInV := (hVS0_full z hz_carr).mp hzF
        have hw0 : w_s ≠ v₀ := fun h => hw_not_V (h ▸ hf_sub hv₀_f)
        have hw1 : w_s ≠ v₁ := fun h => hw_not_V (h ▸ hf_sub hv₁_f)
        have hw2 : w_s ≠ v₂ := fun h => hw_not_V (h ▸ hf_sub hv₂_f)
        have hzw_eq : z w_s = lam := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hE_ne hw0, hE_ne hw1, hE_ne hw2, hE_same]
          ring
        exact hw_not_V (hAllInV w_s (hzw_eq ▸ hlam_pos))
      have hIff := (hCalib t_s ht_s hne_inter).2.2 q_f hqf_in_tetF 1 r₀ hr₀_pos
        V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg hCalChart hr₀_sub
        z hz_simp ⟨hz_ball, hz_Wcore, hz_not_F⟩
      have hlam_κ_lt : lam * |κ_s| < δ_qf := by
        have hnn : 0 ≤ lam * |κ_s| := mul_nonneg hlam_nonneg (abs_nonneg κ_s)
        linarith
      refine ⟨?_, ?_⟩
      · intro hκ_pos
        have hs_pos : 0 < lam * κ_s := mul_pos hlam_pos hκ_pos
        have hs_lt : lam * κ_s < δ_qf := by
          rwa [abs_of_pos hκ_pos] at hlam_κ_lt
        have hz_pos : K₀.geomMap z ∈ U_pos := by
          rw [hz_geom]
          exact (hRay_qf (lam * κ_s) ⟨hs_pos, hs_lt⟩).1
        exact hIff.1.mpr hz_pos
      · intro hκ_neg
        have hs_pos : 0 < -(lam * κ_s) := by
          have hlt : lam * κ_s < 0 := mul_neg_of_pos_of_neg hlam_pos hκ_neg
          linarith
        have hs_lt : -(lam * κ_s) < δ_qf := by
          rw [abs_of_neg hκ_neg] at hlam_κ_lt
          linarith
        have hz_neg : K₀.geomMap z ∈ U_neg := by
          rw [hz_geom, show q_f + (lam * κ_s) • ν_τ = q_f - (-(lam * κ_s)) • ν_τ by module]
          exact (hRay_qf (-(lam * κ_s)) ⟨hs_pos, hs_lt⟩).2
        exact hIff.2.mpr hz_neg

    obtain ⟨hSign_a_pos, hSign_a_neg⟩ := hSignOfTet t_a ht_a w_a hf_ta hwa_mem hwa_not_V
    obtain ⟨hSign_b_pos, hSign_b_neg⟩ := hSignOfTet t_b ht_b w_b hf_tb hwb_mem hwb_not_V

    rcases lt_trichotomy (κ_of w_a) 0 with hκa_neg | hκa_zero | hκa_pos
    · have hκb_pos : 0 < κ_of w_b := by
        by_contra hle
        have hnn := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hκa_neg) (not_lt.mp hle)
        linarith
      have hsa : sideOfSimp (tetFinset t_a) = -1 := hSign_a_neg hκa_neg
      have hsb : sideOfSimp (tetFinset t_b) = 1 := hSign_b_pos hκb_pos
      rcases hsgn with rfl | rfl
      · refine ExistsUnique.intro t_b ⟨ht_b, hf_tb, hsb⟩ ?_
        rintro t₀ ⟨ht₀, hf₀, hs₀⟩
        rcases h_only t₀ ht₀ hf₀ with rfl | rfl
        · linarith
        · rfl
      · refine ExistsUnique.intro t_a ⟨ht_a, hf_ta, hsa⟩ ?_
        rintro t₀ ⟨ht₀, hf₀, hs₀⟩
        rcases h_only t₀ ht₀ hf₀ with rfl | rfl
        · rfl
        · linarith
    · rw [hκa_zero, zero_mul] at hκ_prod_neg
      exact absurd hκ_prod_neg (lt_irrefl 0)
    · have hκb_neg : κ_of w_b < 0 := by
        by_contra hge
        have hnn := mul_nonneg (le_of_lt hκa_pos) (not_lt.mp hge)
        linarith
      have hsa : sideOfSimp (tetFinset t_a) = 1 := hSign_a_pos hκa_pos
      have hsb : sideOfSimp (tetFinset t_b) = -1 := hSign_b_neg hκb_neg
      rcases hsgn with rfl | rfl
      · refine ExistsUnique.intro t_a ⟨ht_a, hf_ta, hsa⟩ ?_
        rintro t₀ ⟨ht₀, hf₀, hs₀⟩
        rcases h_only t₀ ht₀ hf₀ with rfl | rfl
        · rfl
        · linarith
      · refine ExistsUnique.intro t_b ⟨ht_b, hf_tb, hsb⟩ ?_
        rintro t₀ ⟨ht₀, hf₀, hs₀⟩
        rcases h_only t₀ ht₀ hf₀ with rfl | rfl
        · linarith
        · rfl

  intro V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
    hσ_ori hTrim hFlag hUnified hSide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCarr_Kf, _, _, hTriProps_raw⟩ := id hTrim
  obtain ⟨_, _, _, _, _, _,
    _, _, hK0_det, _, hK0_img,
    _, _, _, _, _,
    _, _, _, _, _, hVS0_full, _, _,
    hTwoTets, _, _⟩ := id hFlag
  exact hMain (arrBuildCombMan3 planes R_box chambers)
    (compCoreShell V_out O_sub Φ_col r₁ r₂)
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
    σ_ori r₁ r₂ Φ_col K_fcore V_S₀ sideOfSimp
    hσ_ori
    (fun _ hy => ⟨hy.2.1, hy.2.2⟩)
    hCarr_Kf
    (fun t ht => ⟨(hTriProps_raw t ht).2.1, (hTriProps_raw t ht).2.2.1,
      (hTriProps_raw t ht).2.2.2.1⟩)
    hK0_det hK0_img hVS0_full hTwoTets hUnified.2.2.2 hSide.2.2.2.2


theorem csus_coh_collar_gap_and_margin_eta0 : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      csus_coh_HasUnifiedHalfCharts
        (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore →
      csus_coh_IsTetCalibratedSide
        (compCoreShell V_out O_sub Φ_col r₁ r₂)
        {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
        σ_ori Φ_col r₁ r₂ K_fcore (arrBuildCombMan3 planes R_box chambers) V_S₀ sideOfSimp →
      ∃ η₀ : ℝ,
        0 < η₀ ∧
        η₀ ≤ 1 / 1024 ∧
        (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → c + sgn * η₀ ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64)) ∧
        (∀ u ∈ Finset.univ \ csus_VS1 (arrBuildCombMan3 planes R_box chambers) V_S₀,
          let z := (sdCombMan (arrBuildCombMan3 planes R_box chambers)).pos u
          0 ≤ (Φ_col z) 0 →
          (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨
            csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
          4 * η₀ ≤ |(Φ_col z) 1 - c| ∧
            ((sdSimplexDef (arrBuildCombMan3 planes R_box chambers) u ∩ V_S₀).Nonempty →
              0 < sideOfSimp (sdSimplexDef (arrBuildCombMan3 planes R_box chambers) u) *
                ((Φ_col z) 1 - c))) :=
by
  have hBary_mem_simp : ∀ (K₀ : CombMan3) (s t : Finset (Fin K₀.n)),
      s.Nonempty → s ⊆ t → simpBarycenter K₀.n s ∈ simplexCarrier K₀.n t := by
    intro K₀ s t hs_ne hs_sub
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
    have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold simpBarycenter
      split_ifs
      · exact le_of_lt (div_pos (by norm_num) hcard_pos)
      · exact le_rfl
    · unfold simpBarycenter
      rw [Finset.sum_ite_mem Finset.univ s (fun _ => (1 : ℝ) / (s.card : ℝ)),
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
    · intro i hi
      unfold simpBarycenter
      exact if_neg (fun his => hi (hs_sub his))
  have hGeom_bary : ∀ (K₀ : CombMan3) (s : Finset (Fin K₀.n)),
      K₀.geomMap (simpBarycenter K₀.n s) = ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos x := by
    intro K₀ s
    unfold CombMan3.geomMap simpBarycenter
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem Finset.univ s (fun i => ((1 : ℝ) / (s.card : ℝ)) • K₀.pos i),
      Finset.univ_inter]
  have hGeom_bary_singleton : ∀ (K₀ : CombMan3) (v : Fin K₀.n),
      K₀.geomMap (simpBarycenter K₀.n {v}) = K₀.pos v := by
    intro K₀ v
    rw [hGeom_bary K₀ {v}, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one, one_smul]
  have hSignAlign_gen :
      ∀ (K₀ : CombMan3) (W_core F_core : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
        (c δ_col r₁ r₁' r₂' r₂ : ℝ) (K_fcore : List AnnTri3)
        (V_S₀ : Finset (Fin K₀.n)) (sideOfSimp : Finset (Fin K₀.n) → ℝ),
        K₀.geomMap '' K₀.carrier = W_core →
        (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) →
        (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) →
        csus_coh_HasUnifiedHalfCharts W_core F_core σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore →
        csus_coh_IsTetCalibratedSide W_core F_core σ_ori Φ_col r₁ r₂ K_fcore K₀ V_S₀ sideOfSimp →
        ∀ u ∈ Finset.univ \ csus_VS1 K₀ V_S₀,
          ∀ t₀ ∈ K₀.tets,
            sdSimplexDef K₀ u ⊆ tetFinset t₀ →
            (Φ_col ((sdCombMan K₀).pos u)) 1 ≠ c →
            (∃ v ∈ sdSimplexDef K₀ u ∩ V_S₀,
              plTorusDist (Φ_col (K₀.pos v)) ≤ csus_rB r₁' δ_col ∨
                csus_rC r₂' δ_col ≤ plTorusDist (Φ_col (K₀.pos v))) →
            ((∀ w ∈ simplexCarrier K₀.n (tetFinset t₀), (Φ_col (K₀.geomMap w)) 1 ≤ c) ∨
              (∀ w ∈ simplexCarrier K₀.n (tetFinset t₀), c ≤ (Φ_col (K₀.geomMap w)) 1)) →
            0 < sideOfSimp (sdSimplexDef K₀ u) * ((Φ_col ((sdCombMan K₀).pos u)) 1 - c) := by
    intro K₀ W_core F_core σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore V_S₀ sideOfSimp
      hK0_img hVS0_mem hVS0_full hUnified hSide u hu t₀ ht₀ hs_sub hNe_c
      ⟨v, hv_inter, hv_rad⟩ hTet_c
    let s : Finset (Fin K₀.n) := sdSimplexDef K₀ u
    let z : R3 := (sdCombMan K₀).pos u
    have hs_vert : s ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u).2
    have hs_ne : s.Nonempty := (Finset.mem_filter.mp hs_vert).2.1
    have hu_not : u ∉ csus_VS1 K₀ V_S₀ := (Finset.mem_sdiff.mp hu).2
    have hns_sub : ¬ (s ⊆ V_S₀) := by
      intro hsub
      apply hu_not
      unfold csus_VS1
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u, hsub⟩
    obtain ⟨w₀, hw₀_s, hw₀_not⟩ := Finset.not_subset.mp hns_sub
    rcases Finset.mem_inter.mp hv_inter with ⟨hv_s, hv_VS0⟩
    let p_v : R3 := K₀.pos v
    have hp_v_F : p_v ∈ F_core := (hVS0_mem v).mp hv_VS0
    have hv_tet : v ∈ tetFinset t₀ := hs_sub hv_s
    have hs_inter : (s ∩ V_S₀).Nonempty := ⟨v, hv_inter⟩
    have htet_inter : (tetFinset t₀ ∩ V_S₀).Nonempty :=
      ⟨v, Finset.mem_inter.mpr ⟨hv_tet, hv_VS0⟩⟩
    obtain ⟨hSide_val, hSide_mono, _, _, hSide_cal⟩ := id hSide
    obtain ⟨htet_vert, _, hBallCal⟩ := hSide_cal t₀ ht₀ htet_inter
    have hsgn_cases : sideOfSimp s = 1 ∨ sideOfSimp s = -1 :=
      hSide_val s hs_vert hs_inter hns_sub
    have hSide_eq : sideOfSimp s = sideOfSimp (tetFinset t₀) :=
      hSide_mono s hs_vert (tetFinset t₀) htet_vert hs_sub hs_inter hns_sub
    obtain ⟨V_p, O_pos, O_neg, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
        hO_pos, hO_neg, hCal⟩ :=
      hUnified.2.2.1 p_v hp_v_F hv_rad 1 (by norm_num)
    obtain ⟨hOpen_Vp, hp_v_Vp, _, _, _, _, _, _, hU_pos_eq, hU_neg_eq, _⟩ := id hCal
    obtain ⟨r₀, hr₀_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_Vp p_v hp_v_Vp
    let b_v : Fin K₀.n → ℝ := simpBarycenter K₀.n {v}
    let b_s : Fin K₀.n → ℝ := simpBarycenter K₀.n s
    have hb_v_simp : b_v ∈ simplexCarrier K₀.n (tetFinset t₀) :=
      hBary_mem_simp K₀ {v} (tetFinset t₀) (Finset.singleton_nonempty v)
        (Finset.singleton_subset_iff.mpr hv_tet)
    have hb_s_simp : b_s ∈ simplexCarrier K₀.n (tetFinset t₀) :=
      hBary_mem_simp K₀ s (tetFinset t₀) hs_ne hs_sub
    have hgeom_bv : K₀.geomMap b_v = p_v := hGeom_bary_singleton K₀ v
    have hgeom_bs : K₀.geomMap b_s = z := rfl
    have hp_v_tet : p_v ∈ (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀)) ∩ F_core :=
      ⟨⟨b_v, hb_v_simp, hgeom_bv⟩, hp_v_F⟩
    let lam0 : ℝ := min (1 / 2) (r₀ / (2 * (‖z - p_v‖ + 1)))
    have hnorm_nn : 0 ≤ ‖z - p_v‖ := norm_nonneg _
    have hD_pos : 0 < 2 * (‖z - p_v‖ + 1) := by linarith
    have hlam_pos : 0 < lam0 := lt_min (by norm_num) (div_pos hr₀_pos hD_pos)
    have hlam_le : lam0 ≤ 1 / 2 := min_le_left _ _
    have h1lam_nn : 0 ≤ 1 - lam0 := by linarith
    have hlam_bound : lam0 * (2 * (‖z - p_v‖ + 1)) ≤ r₀ := by
      calc lam0 * (2 * (‖z - p_v‖ + 1))
          ≤ (r₀ / (2 * (‖z - p_v‖ + 1))) * (2 * (‖z - p_v‖ + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hD_pos)
        _ = r₀ := div_mul_cancel₀ r₀ (ne_of_gt hD_pos)
    let w_lam : Fin K₀.n → ℝ := fun i => (1 - lam0) * b_v i + lam0 * b_s i
    let y_lam : R3 := K₀.geomMap w_lam
    have hw_simp : w_lam ∈ simplexCarrier K₀.n (tetFinset t₀) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (mul_nonneg h1lam_nn (hb_v_simp.1 i))
          (mul_nonneg (le_of_lt hlam_pos) (hb_s_simp.1 i))
      · dsimp only [w_lam]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hb_v_simp.2.1, hb_s_simp.2.1]
        ring
      · intro i hi
        dsimp only [w_lam]
        rw [hb_v_simp.2.2 i hi, hb_s_simp.2.2 i hi]
        ring
    have hw_carr : w_lam ∈ K₀.carrier := ⟨t₀, ht₀, hw_simp⟩
    have hy_W : y_lam ∈ W_core := by
      rw [← hK0_img]
      exact ⟨w_lam, hw_carr, rfl⟩
    have hy_eq : y_lam = (1 - lam0) • p_v + lam0 • z := by
      change ∑ i : Fin K₀.n, ((1 - lam0) * b_v i + lam0 * b_s i) • K₀.pos i =
        (1 - lam0) • p_v + lam0 • z
      simp only [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      exact congrArg₂ (· + ·) (congrArg ((1 - lam0) • ·) hgeom_bv)
        (congrArg (lam0 • ·) hgeom_bs)
    have hy_ball : y_lam ∈ Metric.ball p_v r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, hy_eq]
      have hdiff : ((1 - lam0) • p_v + lam0 • z) - p_v = lam0 • (z - p_v) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      nlinarith
    have hy_not_F : y_lam ∉ F_core := by
      intro hy_F
      have hall := (hVS0_full w_lam hw_carr).mp hy_F
      have hbs_w0 : 0 < b_s w₀ := by
        change 0 < simpBarycenter K₀.n s w₀
        unfold simpBarycenter
        rw [if_pos hw₀_s]
        exact div_pos (by norm_num) (Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne))
      have hbv_w0 : 0 ≤ (1 - lam0) * b_v w₀ := mul_nonneg h1lam_nn (hb_v_simp.1 w₀)
      have hw_pos : 0 < w_lam w₀ := by
        change 0 < (1 - lam0) * b_v w₀ + lam0 * b_s w₀
        nlinarith
      exact hw₀_not (hall w₀ hw_pos)
    have hy_ball_diff : y_lam ∈ Metric.ball p_v r₀ ∩ (W_core \ F_core) :=
      ⟨hy_ball, hy_W, hy_not_F⟩
    obtain ⟨hCal_pos, hCal_neg⟩ :=
      hBallCal p_v hp_v_tet 1 r₀ hr₀_pos V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg
        hCal hBall_sub w_lam hw_simp hy_ball_diff
    rcases hsgn_cases with hsgn1 | hsgn_neg1
    · have hy_Upos : y_lam ∈ U_pos := hCal_pos.mp (hSide_eq.symm.trans hsgn1)
      rw [hU_pos_eq] at hy_Upos
      have hy_gt : c < (Φ_col y_lam) 1 := hO_pos y_lam hy_Upos.2
      rcases hTet_c with hTet_le | hTet_ge
      · exfalso
        have hy_le : (Φ_col y_lam) 1 ≤ c := hTet_le w_lam hw_simp
        linarith
      · have hz_ge : c ≤ (Φ_col z) 1 := hTet_ge b_s hb_s_simp
        have hz_gt : c < (Φ_col z) 1 := lt_of_le_of_ne hz_ge (Ne.symm hNe_c)
        change 0 < sideOfSimp s * ((Φ_col z) 1 - c)
        rw [hsgn1]
        linarith
    · have hy_Uneg : y_lam ∈ U_neg := hCal_neg.mp (hSide_eq.symm.trans hsgn_neg1)
      rw [hU_neg_eq] at hy_Uneg
      have hy_lt : (Φ_col y_lam) 1 < c := hO_neg y_lam hy_Uneg.2
      rcases hTet_c with hTet_le | hTet_ge
      · have hz_le : (Φ_col z) 1 ≤ c := hTet_le b_s hb_s_simp
        have hz_lt : (Φ_col z) 1 < c := lt_of_le_of_ne hz_le hNe_c
        change 0 < sideOfSimp s * ((Φ_col z) 1 - c)
        rw [hsgn_neg1]
        linarith
      · exfalso
        have hy_ge : c ≤ (Φ_col y_lam) 1 := hTet_ge w_lam hw_simp
        linarith
  intro hArr
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
    hc hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag hUnified hSide
  let K₀ : CombMan3 := arrBuildCombMan3 planes R_box chambers
  let K₁ : CombMan3 := sdCombMan K₀
  let V_S₁ : Finset (Fin K₁.n) := csus_VS1 K₀ V_S₀
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  obtain ⟨_, _, _, _, _, _, _, _, _, hColInv, _⟩ := id hTrim
  obtain ⟨hGrid, _, hCh_ne, hCh_props, _, hCh_aff,
      _, _, _, _, hK0_img,
      _, _, _, _, _,
      _, hVS0_mem, _, _, _, hVS0_full, hVS1_mem, _⟩ := id hFlag
  have hPts : ∀ u ∈ Finset.univ \ V_S₁, K₁.pos u ∈ W_core ∧ K₁.pos u ∉ F_core := by
    intro u hu
    have hu_not : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
    have hnot_F : K₁.pos u ∉ F_core := fun hF => hu_not ((hVS1_mem u).mpr hF)
    have hs_vert : sdSimplexDef K₀ u ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u).2
    obtain ⟨_, hs_ne, t₀, ht₀, hs_sub⟩ := Finset.mem_filter.mp hs_vert
    have hb_carr : simpBarycenter K₀.n (sdSimplexDef K₀ u) ∈ K₀.carrier :=
      ⟨t₀, ht₀, hBary_mem_simp K₀ (sdSimplexDef K₀ u) (tetFinset t₀) hs_ne hs_sub⟩
    have h_in_W : K₁.pos u ∈ W_core := by
      dsimp only [W_core]
      rw [← hK0_img]
      exact ⟨simpBarycenter K₀.n (sdSimplexDef K₀ u), hb_carr, rfl⟩
    exact ⟨h_in_W, hnot_F⟩
  have hrB_hi : r_b < 39 / 128 + δ_col := by
    change (1 / 3 : ℝ) * r₁' + (2 / 3 : ℝ) * (39 / 128 + δ_col) < 39 / 128 + δ_col
    linarith
  have hrC_lo : 57 / 128 - δ_col < r_c := by
    change 57 / 128 - δ_col < (2 / 3 : ℝ) * (57 / 128 - δ_col) + (1 / 3 : ℝ) * r₂'
    linarith
  have hColExcl : ∀ y ∈ W_core, y ∉ F_core → 0 ≤ (Φ_col y) 0 →
      (plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y)) →
      0 < |(Φ_col y) 1 - c| := by
    intro y hy_W hy_not_F hz0 hrad
    have hNe : (Φ_col y) 1 ≠ c := by
      intro hEq_c
      rcases hy_W with ⟨hy_V, hr₁_le, hr₂_le⟩
      rcases hrad with hr_in | hr_out
      · have hβ_in : β_in (Φ_col y) = y := (hColInv y ⟨hy_V, hr₁_le, hr₂_le⟩).1 hr_in
        have hv_sh : Φ_col y ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) :=
          ⟨by linarith, by linarith⟩
        have hy_mem : y ∈ β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧
            0 ≤ v 0 ∧ v 1 = c} := ⟨Φ_col y, ⟨hv_sh, hz0, hEq_c⟩, hβ_in⟩
        rw [← hCol_in] at hy_mem
        exact hy_not_F ⟨hy_mem.1, hr₁_le, hr₂_le⟩
      · have hβ_out : β_out (Φ_col y) = y := (hColInv y ⟨hy_V, hr₁_le, hr₂_le⟩).2 hr_out
        have hw_sh : Φ_col y ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) :=
          ⟨by linarith, by linarith⟩
        have hy_mem : y ∈ β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧
            0 ≤ u 0 ∧ u 1 = c} := ⟨Φ_col y, ⟨hw_sh, hz0, hEq_c⟩, hβ_out⟩
        rw [← hCol_out] at hy_mem
        exact hy_not_F ⟨hy_mem.1, hr₁_le, hr₂_le⟩
    exact abs_pos.mpr (sub_ne_zero.mpr hNe)
  let P_col : Fin K₁.n → Prop := fun u =>
    0 ≤ (Φ_col (K₁.pos u)) 0 ∧
      (plTorusDist (Φ_col (K₁.pos u)) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col (K₁.pos u)))
  let U_col : Finset (Fin K₁.n) :=
    @Finset.filter (Fin K₁.n) P_col (Classical.decPred P_col) (Finset.univ \ V_S₁)
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
  let gap₀ : ℝ := min (1 / 256) (1 / 64 - |c|)
  have hgap0_pos : 0 < gap₀ := lt_min (by norm_num) (by linarith)
  let gap_fn : Fin K₁.n → ℝ := fun u => |(Φ_col (K₁.pos u)) 1 - c|
  let gap_all : ℝ :=
    if hU : U_col.Nonempty then min gap₀ (U_col.inf' hU gap_fn) else gap₀
  have hgap_all_pos : 0 < gap_all := by
    dsimp only [gap_all]
    split_ifs with hU
    · refine lt_min hgap0_pos ((Finset.lt_inf'_iff hU).mpr ?_)
      intro u hu_col
      obtain ⟨hu_sdiff, hz0, hrad⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred P_col) _ _).mp hu_col
      obtain ⟨hu_W, hu_not_F⟩ := hPts u hu_sdiff
      exact hColExcl (K₁.pos u) hu_W hu_not_F hz0 hrad
    · exact hgap0_pos
  have hgap_le_0 : gap_all ≤ gap₀ := by
    dsimp only [gap_all]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  let η₀ : ℝ := (1 / 4 : ℝ) * gap_all
  have hη_pos : 0 < η₀ := by
    dsimp only [η₀]
    linarith
  have hη_le : η₀ ≤ 1 / 1024 := by
    have h1 : gap_all ≤ 1 / 256 := le_trans hgap_le_0 (min_le_left _ _)
    dsimp only [η₀]
    linarith
  have hη_c : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      c + sgn * η₀ ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := by
    have h2 : gap_all ≤ 1 / 64 - |c| := le_trans hgap_le_0 (min_le_right _ _)
    have h_lo_c : -|c| ≤ c := neg_abs_le c
    have h_hi_c : c ≤ |c| := le_abs_self c
    intro sgn hsgn
    dsimp only [η₀]
    rcases hsgn with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hSpec := hArr planes R_box 1 hGrid
  obtain ⟨hLe_refl, hLe_trans, _, _, _, hFace_mono, hFace_props, _, _, hBary_props,
      _, _, _, _, _, _, _, _, _, _, hComb_fn⟩ := hSpec
  have hComb := hComb_fn chambers hCh_ne (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
  obtain ⟨_, _, _, hPos_bary, _, _, _, _, _, _, _, _, hTet_flags, _⟩ := hComb
  have hTetChamber : ∀ t₀ ∈ K₀.tets, ∃ τ₃ ∈ chambers,
      (∀ x ∈ tetFinset t₀, K₀.pos x ∈ arrClosedFace planes R_box τ₃) ∧
      (∀ w ∈ simplexCarrier K₀.n (tetFinset t₀),
        K₀.geomMap w ∈ arrClosedFace planes R_box τ₃) := by
    intro t₀ ht₀
    have hmem_map : tetFinset t₀ ∈ K₀.tets.map tetFinset :=
      List.mem_map.mpr ⟨t₀, ht₀, rfl⟩
    obtain ⟨_, F, hF_mem, hF_img⟩ := (hTet_flags (tetFinset t₀)).mp hmem_map
    have hIsFlag : IsArrFlag4 planes R_box chambers F :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
    obtain ⟨hF0_real, hF1_real, hF2_real, hF3_ch, _, _, _, _, hLe01, hLe12, hLe23⟩ := hIsFlag
    let τ₃ := F.2.2.2
    have hτ₃_real : τ₃ ∈ arrRealizable planes R_box := (hCh_props τ₃ hF3_ch).1
    have hVert_face : ∀ x ∈ tetFinset t₀, K₀.pos x ∈ arrClosedFace planes R_box τ₃ := by
      intro x hx
      let σ_x := arrVertOf planes R_box chambers x
      have hσ_in : σ_x ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)) := by
        rw [← hF_img]
        exact Finset.mem_image_of_mem _ hx
      have hσ_props : σ_x ∈ arrRealizable planes R_box ∧ arrSignLe σ_x τ₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_in
        rcases hσ_in with hEq | hEq | hEq | hEq
        · rw [hEq]; exact ⟨hF0_real, hLe_trans _ _ _ hLe01 (hLe_trans _ _ _ hLe12 hLe23)⟩
        · rw [hEq]; exact ⟨hF1_real, hLe_trans _ _ _ hLe12 hLe23⟩
        · rw [hEq]; exact ⟨hF2_real, hLe23⟩
        · rw [hEq]; exact ⟨hτ₃_real, hLe_refl _⟩
      have hpos_eq : K₀.pos x = arrBary planes R_box σ_x := (hPos_bary x).2
      obtain ⟨_, _, hBary_rel, hFace_cl⟩ := hBary_props σ_x hσ_props.1
      have hx_own : K₀.pos x ∈ arrClosedFace planes R_box σ_x := by
        rw [hpos_eq, hFace_cl]
        exact subset_closure hBary_rel
      exact ((hFace_mono σ_x hσ_props.1 τ₃ hτ₃_real).mpr hσ_props.2) hx_own
    refine ⟨τ₃, hF3_ch, hVert_face, ?_⟩
    intro w ⟨hw_nn, hw_sum, hw_supp⟩
    have hw_sum_sub : ∑ i ∈ tetFinset t₀, w i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (tetFinset t₀))
        (fun i _ hi => hw_supp i hi)]
      exact hw_sum
    have hgeom_sub : K₀.geomMap w = ∑ i ∈ tetFinset t₀, w i • K₀.pos i := by
      unfold CombMan3.geomMap
      exact (Finset.sum_subset (Finset.subset_univ (tetFinset t₀))
        (fun i _ hi => by rw [hw_supp i hi, zero_smul])).symm
    rw [hgeom_sub]
    exact (hFace_props τ₃ hτ₃_real).2.2.1.sum_mem
      (fun i _ => hw_nn i) hw_sum_sub (fun i hi => hVert_face i hi)
  refine ⟨η₀, hη_pos, hη_le, hη_c, ?_⟩
  intro u hu z hz0 hrad
  have hu_col : u ∈ U_col :=
    (@Finset.mem_filter _ _ (Classical.decPred P_col) _ _).mpr ⟨hu, hz0, hrad⟩
  have hU_ne : U_col.Nonempty := ⟨u, hu_col⟩
  have hgap_u : gap_all ≤ |(Φ_col (K₁.pos u)) 1 - c| := by
    dsimp only [gap_all]
    rw [dif_pos hU_ne]
    exact le_trans (min_le_right _ _) (Finset.inf'_le gap_fn hu_col)
  have h4η_le : 4 * η₀ ≤ |(Φ_col z) 1 - c| := by
    change 4 * η₀ ≤ |(Φ_col (K₁.pos u)) 1 - c|
    dsimp only [η₀]
    linarith
  refine ⟨h4η_le, ?_⟩
  rintro ⟨v, hv_inter⟩
  have hNe_c : (Φ_col (K₁.pos u)) 1 ≠ c := by
    intro hEq
    change 4 * η₀ ≤ |(Φ_col (K₁.pos u)) 1 - c| at h4η_le
    rw [hEq, sub_self, abs_zero] at h4η_le
    linarith
  let s := sdSimplexDef K₀ u
  have hs_vert : s ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u).2
  obtain ⟨_, hs_ne, t₀, ht₀, hs_sub⟩ := Finset.mem_filter.mp hs_vert
  obtain ⟨τ₃, hτ₃_ch, hVert_face, hSimp_face⟩ := hTetChamber t₀ ht₀
  obtain ⟨_, ⟨g_r, hg_r⟩, hCut_c, hCut_list⟩ := hCh_aff τ₃ hτ₃_ch
  have hg_r_eq : ∀ y ∈ arrClosedFace planes R_box τ₃, plTorusDist (Φ_col y) = g_r y :=
    fun y hy => hg_r hy
  have hTet_c :
      (∀ w ∈ simplexCarrier K₀.n (tetFinset t₀), (Φ_col (K₀.geomMap w)) 1 ≤ c) ∨
        (∀ w ∈ simplexCarrier K₀.n (tetFinset t₀), c ≤ (Φ_col (K₀.geomMap w)) 1) :=
    hCut_c.imp (fun h w hw => h (K₀.geomMap w) (hSimp_face w hw))
      (fun h w hw => h (K₀.geomMap w) (hSimp_face w hw))
  have hz_face : K₁.pos u ∈ arrClosedFace planes R_box τ₃ :=
    hSimp_face (simpBarycenter K₀.n s) (hBary_mem_simp K₀ s (tetFinset t₀) hs_ne hs_sub)
  have hAvgDiff : ∀ r_cut : ℝ,
      plTorusDist (Φ_col (K₁.pos u)) - r_cut =
        ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * (plTorusDist (Φ_col (K₀.pos x)) - r_cut) := by
    intro r_cut
    have h_aff : ∀ y : R3, g_r y = g_r.linear y + g_r 0 := fun y => by
      simpa only [vadd_eq_add, add_zero] using g_r.map_vadd 0 y
    have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs_ne)
    have hsum_inv : ∑ _x ∈ s, (1 : ℝ) / (s.card : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
    have hz_bary : K₁.pos u = ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos x :=
      hGeom_bary K₀ s
    rw [hg_r_eq (K₁.pos u) hz_face, hz_bary]
    calc g_r (∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos x) - r_cut
        = g_r.linear (∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos x) + g_r 0 - r_cut := by
            rw [h_aff]
      _ = (∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * g_r.linear (K₀.pos x)) +
            (∑ _x ∈ s, (1 : ℝ) / (s.card : ℝ)) * (g_r 0 - r_cut) := by
            rw [map_sum, hsum_inv, one_mul, add_sub_assoc]
            simp only [map_smul, smul_eq_mul]
      _ = ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * (g_r (K₀.pos x) - r_cut) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [h_aff (K₀.pos x)]
            ring
      _ = ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * (plTorusDist (Φ_col (K₀.pos x)) - r_cut) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [← hg_r_eq (K₀.pos x) (hVert_face x (hs_sub hx))]
  have hv_s : v ∈ s := (Finset.mem_inter.mp hv_inter).1
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
  have hinv_pos : 0 < (1 : ℝ) / (s.card : ℝ) := div_pos (by norm_num) hcard_pos
  have hv_rad : plTorusDist (Φ_col (K₀.pos v)) ≤ r_b ∨
      r_c ≤ plTorusDist (Φ_col (K₀.pos v)) := by
    rcases hrad with hr_in | hr_out
    · left
      have hmem_rb : r_b ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
          csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ) :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      rcases hCut_list r_b hmem_rb with h_le | h_ge
      · exact h_le (K₀.pos v) (hVert_face v (hs_sub hv_s))
      · have h_nn : ∀ x ∈ s,
            0 ≤ ((1 : ℝ) / (s.card : ℝ)) * (plTorusDist (Φ_col (K₀.pos x)) - r_b) := by
          intro x hx
          have hx_ge := h_ge (K₀.pos x) (hVert_face x (hs_sub hx))
          exact mul_nonneg (le_of_lt hinv_pos) (sub_nonneg.mpr hx_ge)
        have h_single := Finset.single_le_sum h_nn hv_s
        rw [← hAvgDiff r_b] at h_single
        have h_nonpos : ((1 : ℝ) / (s.card : ℝ)) *
            (plTorusDist (Φ_col (K₀.pos v)) - r_b) ≤ 0 := by
          linarith
        nlinarith
    · right
      have hmem_rc : r_c ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
          csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ) :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      rcases hCut_list r_c hmem_rc with h_le | h_ge
      · have h_nn : ∀ x ∈ s,
            0 ≤ ((1 : ℝ) / (s.card : ℝ)) * (r_c - plTorusDist (Φ_col (K₀.pos x))) := by
          intro x hx
          have hx_le := h_le (K₀.pos x) (hVert_face x (hs_sub hx))
          exact mul_nonneg (le_of_lt hinv_pos) (sub_nonneg.mpr hx_le)
        have h_single := Finset.single_le_sum h_nn hv_s
        have h_neg_sum : ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) *
            (r_c - plTorusDist (Φ_col (K₀.pos x))) =
              r_c - plTorusDist (Φ_col (K₁.pos u)) := by
          have h1 := hAvgDiff r_c
          have h2 : ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) *
              (r_c - plTorusDist (Φ_col (K₀.pos x))) =
                -(∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) *
                  (plTorusDist (Φ_col (K₀.pos x)) - r_c)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
          linarith
        rw [h_neg_sum] at h_single
        have h_nonpos : ((1 : ℝ) / (s.card : ℝ)) *
            (r_c - plTorusDist (Φ_col (K₀.pos v))) ≤ 0 := by
          linarith
        nlinarith
      · exact h_ge (K₀.pos v) (hVert_face v (hs_sub hv_s))
  exact hSignAlign_gen K₀ W_core F_core σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore V_S₀ sideOfSimp
    hK0_img hVS0_mem hVS0_full hUnified hSide u hu t₀ ht₀ hs_sub hNe_c
    ⟨v, hv_inter, hv_rad⟩ hTet_c


theorem csus_tsl_coherent_side_of_simp_and_margin : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n)),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        r₁ < plTorusDist (Φ_col p) →
        plTorusDist (Φ_col p) < r₂ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (ρ : ℝ) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3) (ε_p : ℝ)
            (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsInteriorConeChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col r₁ r₂ K_fcore p ε
              ρ V_γ α_hat α_hat_inv ε_p V_p U_pos U_neg y_pos y_neg H_pos H_neg) →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        (plTorusDist (Φ_col p) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col p)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsCollarHalfChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore p ε
              V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg) →
      ∃ (η₀ : ℝ) (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
        csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
          planes chambers V_S₀ sideOfSimp :=
by
  intro hArr
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore planes chambers V_S₀
    hσ_ori hOri_βout _hInj_βout hMaps_βout hOri_βin _hInj_βin hMaps_βin
    _hPA_Φcol _hMaps_Φcol hInv_βout hInv_βin
    hc hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag hF_sub_W hIntCone hColCharts
  have hUnified :=
    csus_coh_unified_calibrated_charts_and_nesting
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore
      hOri_βout hMaps_βout hOri_βin hMaps_βin
      hInv_βout hInv_βin
      hc hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hIntCone hColCharts
  obtain ⟨sideOfSimp, hSide⟩ :=
    csus_coh_simplex_side_synthesis_and_chart_compat
      hArr
      V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore planes chambers V_S₀
      hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂
      hFlag hF_sub_W hUnified
  have hC6 :=
    csus_coh_two_simplex_opposite_tet_uniqueness
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hσ_ori hTrim hFlag hUnified hSide
  obtain ⟨η₀, hC1, hC2, hC3, hC8⟩ :=
    csus_coh_collar_gap_and_margin_eta0
      hArr
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hc hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hUnified hSide
  obtain ⟨hC4, hC5, hC7, hC9, _⟩ := id hSide
  exact ⟨η₀, sideOfSimp, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9⟩

