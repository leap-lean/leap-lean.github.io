import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part21
import Submission.ConwayDiagram.SharedPL.Part24
import Submission.ConwayDiagram.SharedPL.Part47

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem innermost_double_circle_bicollar_surgery : ∀ (M O_B : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ))
      (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      IsOpen O_B →
      IsValidCombMan3 M V →
      ImmersedDiskBicollar M O_B V F cirPairs arcPairs →
      cirPairs ≠ [] →
      ∃ (F' : R3 → (Fin V.n → ℝ))
        (cirPairs' arcPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        cirPairs'.length + arcPairs'.length < cirPairs.length + arcPairs.length ∧
        ImmersedDiskBicollar M O_B V F' cirPairs' arcPairs' :=
by
  classical
  intro M O_B V F cirPairs arcPairs _hOpen hValid_V hImm hCirNe
  
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMk_inj : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
    intro p q hEq
    have h0 : p.1 = q.1 := congrArg (fun x : R3 => x 0) hEq
    have h1 : p.2 = q.2 := congrArg (fun x : R3 => x 1) hEq
    exact Prod.ext h0 h1
  have hMk_in_cube : ∀ {p : ℝ × ℝ} {z : ℝ}, p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
    intro p z hp hz i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact hz
  have hScale_0 : ∀ (ε : ℝ) (x : R3), (scaleZ3 ε x) 0 = x 0 := fun _ _ => rfl
  have hScale_1 : ∀ (ε : ℝ) (x : R3), (scaleZ3 ε x) 1 = x 1 := fun _ _ => rfl
  have hScale_2 : ∀ (ε : ℝ) (x : R3), (scaleZ3 ε x) 2 = ε * x 2 := fun _ _ => rfl
  have hScale_mk0 : ∀ (ε : ℝ) (p : ℝ × ℝ), scaleZ3 ε (mkCubePt p 0) = mkCubePt p 0 := by
    intro ε p
    ext i
    fin_cases i <;> simp [scaleZ3, mkCubePt, BraidClosure.mkR3]
  have hScale_cont : ∀ ε : ℝ, Continuous (scaleZ3 ε) := by
    intro ε
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    have hCoord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
      fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
    fin_cases i <;> dsimp [scaleZ3, BraidClosure.mkR3]
    · exact hCoord 0
    · exact hCoord 1
    · exact continuous_const.mul (hCoord 2)
  have hScale_maps : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
      Set.MapsTo (scaleZ3 ε) (closedCube3 1) (closedCube3 1) := by
    intro ε hε x hx i
    fin_cases i
    · exact hx 0
    · exact hx 1
    · change |ε * x 2| ≤ 1
      rw [abs_mul, abs_of_pos hε.1]
      have hx2 : |x 2| ≤ 1 := hx 2
      have h0 : 0 ≤ |x 2| := abs_nonneg _
      nlinarith [hε.2]
  have hScale_norm_le : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → ∀ x₁ x₂ : R3,
      ‖scaleZ3 ε x₁ - scaleZ3 ε x₂‖ ≤ ‖x₁ - x₂‖ := by
    intro ε hε x₁ x₂
    have hsq1 : ‖scaleZ3 ε x₁ - scaleZ3 ε x₂‖ ^ 2 =
        ∑ i : Fin 3, ‖(scaleZ3 ε x₁ - scaleZ3 ε x₂).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    have hsq2 : ‖x₁ - x₂‖ ^ 2 = ∑ i : Fin 3, ‖(x₁ - x₂).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    rw [Fin.sum_univ_three] at hsq1 hsq2
    have hc0 : ‖(scaleZ3 ε x₁ - scaleZ3 ε x₂).ofLp 0‖ ^ 2 = (x₁ 0 - x₂ 0) ^ 2 := by
      change |scaleZ3 ε x₁ 0 - scaleZ3 ε x₂ 0| ^ 2 = (x₁ 0 - x₂ 0) ^ 2
      rw [hScale_0, hScale_0, sq_abs]
    have hc1 : ‖(scaleZ3 ε x₁ - scaleZ3 ε x₂).ofLp 1‖ ^ 2 = (x₁ 1 - x₂ 1) ^ 2 := by
      change |scaleZ3 ε x₁ 1 - scaleZ3 ε x₂ 1| ^ 2 = (x₁ 1 - x₂ 1) ^ 2
      rw [hScale_1, hScale_1, sq_abs]
    have hc2 : ‖(scaleZ3 ε x₁ - scaleZ3 ε x₂).ofLp 2‖ ^ 2 = ε ^ 2 * (x₁ 2 - x₂ 2) ^ 2 := by
      change |scaleZ3 ε x₁ 2 - scaleZ3 ε x₂ 2| ^ 2 = ε ^ 2 * (x₁ 2 - x₂ 2) ^ 2
      rw [hScale_2, hScale_2, sq_abs]
      ring
    have hd0 : ‖(x₁ - x₂).ofLp 0‖ ^ 2 = (x₁ 0 - x₂ 0) ^ 2 := by
      change |x₁ 0 - x₂ 0| ^ 2 = (x₁ 0 - x₂ 0) ^ 2; exact sq_abs _
    have hd1 : ‖(x₁ - x₂).ofLp 1‖ ^ 2 = (x₁ 1 - x₂ 1) ^ 2 := by
      change |x₁ 1 - x₂ 1| ^ 2 = (x₁ 1 - x₂ 1) ^ 2; exact sq_abs _
    have hd2 : ‖(x₁ - x₂).ofLp 2‖ ^ 2 = (x₁ 2 - x₂ 2) ^ 2 := by
      change |x₁ 2 - x₂ 2| ^ 2 = (x₁ 2 - x₂ 2) ^ 2; exact sq_abs _
    rw [hc0, hc1, hc2] at hsq1
    rw [hd0, hd1, hd2] at hsq2
    have hε_sq_le : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    have hdiff_sq_nonneg : 0 ≤ (x₁ 2 - x₂ 2) ^ 2 := sq_nonneg _
    have hmul_le : ε ^ 2 * (x₁ 2 - x₂ 2) ^ 2 ≤ 1 * (x₁ 2 - x₂ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hε_sq_le hdiff_sq_nonneg
    have hsq_le : ‖scaleZ3 ε x₁ - scaleZ3 ε x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (scaleZ3 ε x₁ - scaleZ3 ε x₂), norm_nonneg (x₁ - x₂)]
  have hScale_inj : ∀ {ε : ℝ}, 0 < ε → Function.Injective (scaleZ3 ε) := by
    intro ε hε x₁ x₂ hEq
    have h0 : x₁ 0 = x₂ 0 := by rw [← hScale_0 ε x₁, hEq, hScale_0]
    have h1 : x₁ 1 = x₂ 1 := by rw [← hScale_1 ε x₁, hEq, hScale_1]
    have h2 : ε * x₁ 2 = ε * x₂ 2 := by rw [← hScale_2 ε x₁, hEq, hScale_2]
    have h2' : x₁ 2 = x₂ 2 := mul_left_cancel₀ (ne_of_gt hε) h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2'

  
  rcases hImm with ⟨hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hProp_F, hRim_F, hEss_F,
    ⟨r_loc, hr_loc, hLocInj_F, _hSingCov_F⟩, hNoTriple_F, hCir_F, hArc_F, _hPW_F, _hSingEq_F⟩
  have hBicF : IsLocallyInjCombBicollar V F r_loc :=
    ⟨hr_loc, hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hProp_F, hLocInj_F⟩

  
  obtain ⟨C₁, C₂, cirPairs', d_sep, hLen_lt, hSimp_C1, hNodup_C1, hSimp_C2, hNodup_C2,
      hSub_C1, hSub_C2, hComp_C1, hComp_C2, hOpen_C1, hOpen_C2, hNe_C1, hNe_C2,
      hMatch_12, hMatch_21, _hDisj_12, _hDisj_int1_sing, hInj_C1, hInj_C2, hDichot_12,
      hd_sep_pos, hC2_margin, hNoSing_near_C2, hSub_cirPairs',
      hPW_all', hSep_all', hExtSing_mem, hUnique_C1⟩ :=
    innermost_circle_selection_and_curve_filter M O_B V F cirPairs arcPairs
      ⟨hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hProp_F, hRim_F, hEss_F,
        ⟨r_loc, hr_loc, hLocInj_F, _hSingCov_F⟩, hNoTriple_F, hCir_F, hArc_F, _hPW_F, _hSingEq_F⟩
      hCirNe

  have hSurj_F := comb_bicollar_star_local_surjectivity M V F r_loc hValid_V hBicF

  obtain ⟨U₁_out, U₁_in, r_U1, η_out, η_in, ε₀, σ_side, C₂_rim, cells_col2, Φ₂₁,
      hr_U1, hη_in, hη_le, hη_out_lt, hε₀, hε₀_le, hσ_side, hU1_sub, hU1out_sub,
      hU1_nhd, hInj_P1out, hSimp_rim, hComp_rim, hOpen_rim, hC2_sub_rim, hRim_close,
      hComp_Bcol2, hPart_Wcol2, hPA_Φ21, hInj_Φ21, hMaps_Φ21, hEqF_Φ21, hImgC2_Φ21,
      hSign_Φ21, hFar_sep⟩ :=
    outer_collar_pa_pullback_and_sign M V F r_loc hValid_V hBicF hSurj_F C₁ C₂ d_sep
      hSimp_C1 hNodup_C1 hSimp_C2 hNodup_C2 hSub_C1 hSub_C2 hComp_C1 hComp_C2
      hOpen_C1 hOpen_C2 hNe_C1 hNe_C2 hMatch_12 hMatch_21 hInj_C1 hInj_C2
      hDichot_12 hUnique_C1 hd_sep_pos hC2_margin hNoSing_near_C2

  have hRim_sub : jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
    intro q hq
    obtain ⟨q₂, hq₂, hdist⟩ := hRim_close q hq
    obtain ⟨hq₂_1, hq₂_2⟩ := hC2_margin q₂ hq₂
    have hc0 : |q.1 - q₂.1| ≤ ‖mkCubePt q 0 - mkCubePt q₂ 0‖ := by
      have h := PiLp.norm_apply_le (mkCubePt q 0 - mkCubePt q₂ 0) 0
      rw [Real.norm_eq_abs] at h
      exact h
    have hc1 : |q.2 - q₂.2| ≤ ‖mkCubePt q 0 - mkCubePt q₂ 0‖ := by
      have h := PiLp.norm_apply_le (mkCubePt q 0 - mkCubePt q₂ 0) 1
      rw [Real.norm_eq_abs] at h
      exact h
    have hd0 : |q.1 - q₂.1| < d_sep := lt_of_le_of_lt hc0 hdist
    have hd1 : |q.2 - q₂.2| < d_sep := lt_of_le_of_lt hc1 hdist
    rcases abs_lt.mp hd0 with ⟨hd0_lo, hd0_hi⟩
    rcases abs_lt.mp hd1 with ⟨hd1_lo, hd1_hi⟩
    rcases abs_le.mp hq₂_1 with ⟨hq2_1_lo, hq2_1_hi⟩
    rcases abs_le.mp hq₂_2 with ⟨hq2_2_lo, hq2_2_hi⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

  have hε₀_lt1 : ε₀ < 1 := by linarith
  have hU1in_sub : U₁_in ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
    Set.Subset.trans hU1_sub hU1out_sub

  obtain ⟨ε, δ₀, d_rim, D_hole, W_keep_cube, cells_hole, cells_keep, Ψ_cap,
      hε_mem, hδ₀_pos, h4ε_lt, hδ₀_le_ηin, hd_rim_pos,
      hClosed_D, hClosed_W, hUnion_DW, hDisj_intDW,
      hPart_D, hPart_W, hD_sub_rim, hC2_in_D_diff_W, hNearD_in_Bcol2,
      hPA_cap, hInj_cap, hCap_props, hSeam_eq, hCross_inj⟩ :=
    inplace_wedge_lid_bicollar_cap C₁ C₂ C₂_rim U₁_in r_U1 η_in ε₀ σ_side cells_col2 Φ₂₁
      hSimp_C1 hSimp_C2 hSimp_rim hSub_C1 hRim_sub hComp_C1 hComp_C2 hComp_rim
      hOpen_C1 hOpen_C2 hOpen_rim hNe_C1 hC2_sub_rim hr_U1 hη_in hε₀ hε₀_lt1
      hσ_side hU1in_sub hU1_nhd hComp_Bcol2 hPart_Wcol2 hPA_Φ21 hInj_Φ21
      hImgC2_Φ21 hSign_Φ21

  
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
  let P₁_in : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_in ∧ |x 2| ≤ η_in}
  let P₁_out : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
  let F' : R3 → (Fin V.n → ℝ) := fun x =>
    if x ∈ D_hole then F (Ψ_cap x) else F (scaleZ3 ε x)
  let arcPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ)) := arcPairs

  have hε_Ioo1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_mem.1, lt_trans hε_mem.2 hε₀_lt1⟩
  have hD_sub_cube : D_hole ⊆ closedCube3 1 := fun x hx => (hD_sub_rim hx).1
  have hW_sub_cube : W_keep_cube ⊆ closedCube3 1 := by
    intro x hx
    rw [← hUnion_DW]
    exact Or.inr hx
  have hD_max_lt : ∀ x ∈ D_hole, max (|x 0|) (|x 1|) < 1 := by
    intro x hx
    have hxy_rim : (x 0, x 1) ∈ jordanDisk2D C₂_rim := Or.inr (hD_sub_rim hx).2
    obtain ⟨hx0, hx1⟩ := hRim_sub hxy_rim
    exact max_lt hx0 hx1
  have hCap_in_P1in : ∀ x ∈ D_hole, Ψ_cap x ∈ P₁_in :=
    fun x hx => ⟨(hCap_props x hx).1, (hCap_props x hx).2.1⟩
  have hP1in_sub_P1out : P₁_in ⊆ P₁_out :=
    fun x hx => ⟨hU1_sub hx.1, le_trans hx.2 hη_le⟩
  have hP1out_sub_open : P₁_out ⊆ openCube3 1 := by
    intro z hz i
    obtain ⟨hz0, hz1⟩ := hU1out_sub hz.1
    fin_cases i
    · exact hz0
    · exact hz1
    · exact lt_of_le_of_lt hz.2 hη_out_lt
  have hOpen_sub_cube : openCube3 1 ⊆ closedCube3 1 :=
    fun _ hx i => le_of_lt (hx i)
  have hCap_in_P1out : ∀ x ∈ D_hole, Ψ_cap x ∈ P₁_out :=
    fun x hx => hP1in_sub_P1out (hCap_in_P1in x hx)
  have hCap_in_open : ∀ x ∈ D_hole, Ψ_cap x ∈ openCube3 1 :=
    fun x hx => hP1out_sub_open (hCap_in_P1out x hx)
  have hCap_maps : Set.MapsTo Ψ_cap D_hole (closedCube3 1) :=
    fun x hx => hOpen_sub_cube (hCap_in_open x hx)

  have hScale_in_Wcol2 : ∀ y ∈ closedCube3 1, (y 0, y 1) ∈ B_col2 → scaleZ3 ε y ∈ W_col2 := by
    intro y hy hB
    refine ⟨hB, ?_⟩
    change |ε * y 2| ≤ ε₀
    rw [abs_mul, abs_of_pos hε_mem.1]
    have hy2 : |y 2| ≤ 1 := hy 2
    have h0 : 0 ≤ |y 2| := abs_nonneg _
    nlinarith [hε_mem.2]

  have hEqOn_D : Set.EqOn F' (fun x => F (Ψ_cap x)) D_hole := by
    intro x hx
    dsimp only [F']
    simp only [hx, ↓reduceIte]
  have hEqOn_W : Set.EqOn F' (fun x => F (scaleZ3 ε x)) W_keep_cube := by
    intro x hx
    by_cases hD : x ∈ D_hole
    · dsimp only [F']
      simp only [hD, ↓reduceIte]
      obtain ⟨hxB, hΨeq⟩ := hSeam_eq x ⟨hD, hx⟩
      rw [hΨeq]
      exact hEqF_Φ21 (scaleZ3 ε x) (hScale_in_Wcol2 x (hW_sub_cube hx) hxB)
    · dsimp only [F']
      simp only [hD, ↓reduceIte]

  
  have hCont_F'_D : ContinuousOn F' D_hole :=
    (hCont_F.comp hPA_cap.1 hCap_maps).congr hEqOn_D
  have hCont_F'_W : ContinuousOn F' W_keep_cube :=
    (hCont_F.comp (hScale_cont ε).continuousOn
      ((hScale_maps hε_Ioo1).mono_left hW_sub_cube)).congr hEqOn_W
  have hCont_F' : ContinuousOn F' (closedCube3 1) := by
    rw [← hUnion_DW]
    exact hCont_F'_D.union_of_isClosed hCont_F'_W hClosed_D hClosed_W

  have hMaps_F' : Set.MapsTo F' (closedCube3 1) V.carrier := by
    intro x hx
    by_cases hD : x ∈ D_hole
    · rw [hEqOn_D hD]
      exact hMaps_F (hCap_maps hD)
    · dsimp only [F']
      simp only [hD, ↓reduceIte]
      exact hMaps_F (hScale_maps hε_Ioo1 hx)

  have hCells_F' :=
    bicollar_cap_and_rescale_cell_partition V F F' ε D_hole W_keep_cube
      cells_F cells_hole cells_keep Ψ_cap hε_Ioo1 hCont_F' hPart_F hAff_F
      hUnion_DW hDisj_intDW hPart_D hPart_W hPA_cap hCap_maps hEqOn_D hEqOn_W

  
  have hProp_F' : ∀ x ∈ closedCube3 1, F' x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    by_cases hD : x ∈ D_hole
    · rw [hEqOn_D hD]
      have hlt_x : max (|x 0|) (|x 1|) < 1 := hD_max_lt x hD
      have hopen_z : Ψ_cap x ∈ openCube3 1 := hCap_in_open x hD
      have hlt_z : max (|(Ψ_cap x) 0|) (|(Ψ_cap x) 1|) < 1 := max_lt (hopen_z 0) (hopen_z 1)
      rw [hProp_F (Ψ_cap x) (hCap_maps hD)]
      exact ⟨fun h => absurd h (ne_of_lt hlt_z), fun h => absurd h (ne_of_lt hlt_x)⟩
    · dsimp only [F']
      simp only [hD, ↓reduceIte]
      rw [hProp_F (scaleZ3 ε x) (hScale_maps hε_Ioo1 hx), hScale_0, hScale_1]

  have hRim_F' : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      F' x ∉ V.newBdryCarrier ∧ V.geomMap (F' x) ∈ O_B := by
    intro x hx hmax
    have hnotD : x ∉ D_hole := fun hD => ne_of_lt (hD_max_lt x hD) hmax
    dsimp only [F']
    simp only [hnotD, ↓reduceIte]
    refine hRim_F (scaleZ3 ε x) (hScale_maps hε_Ioo1 hx) ?_
    rwa [hScale_0, hScale_1]

  have hEss_F' : ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
      (fun t => V.geomMap (F' (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0))) := by
    have hLoopEq :
        (fun t => V.geomMap (F' (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0))) =
        (fun t => V.geomMap (F (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0))) := by
      funext t
      let p := sqPerimParam 1 (8 * t)
      have hp_max : max (|p.1|) (|p.2|) ≥ 1 := by
        dsimp only [p, sqPerimParam]
        split_ifs with h0 h1 h2 h3
        · linarith
        · simp
        · simp
        · simp
        · simp
      have hnotD : BraidClosure.mkR3 p.1 p.2 0 ∉ D_hole := by
        intro hD
        have hlt := hD_max_lt _ hD
        rw [hMkR3_0, hMkR3_1] at hlt
        linarith
      change V.geomMap (F' (mkCubePt p 0)) = V.geomMap (F (mkCubePt p 0))
      dsimp only [F']
      simp only [show mkCubePt p 0 = BraidClosure.mkR3 p.1 p.2 0 from rfl, hnotD, ↓reduceIte]
      change V.geomMap (F (scaleZ3 ε (mkCubePt p 0))) = V.geomMap (F (mkCubePt p 0))
      rw [hScale_mk0]
    rw [hLoopEq]
    exact hEss_F

  
  let r'_0 : ℝ := min r_loc d_rim
  have hr'_0_pos : 0 < r'_0 := lt_min hr_loc hd_rim_pos
  have hCross_case : ∀ x₁ ∈ D_hole, ∀ x₂ ∈ closedCube3 1, x₂ ∉ D_hole →
      ‖x₁ - x₂‖ < r'_0 → F' x₁ = F' x₂ → x₁ = x₂ := by
    intro x₁ hx₁D x₂ hx₂_cube hx₂notD hdist hFeq
    have hx₂W : x₂ ∈ W_keep_cube := by
      rw [← hUnion_DW] at hx₂_cube
      rcases hx₂_cube with hD | hW
      · exact absurd hD hx₂notD
      · exact hW
    have hlt_rim : ‖x₁ - x₂‖ < d_rim := lt_of_lt_of_le hdist (min_le_right _ _)
    have hx₂_B : (x₂ 0, x₂ 1) ∈ B_col2 := hNearD_in_Bcol2 x₁ hx₁D x₂ hx₂W hlt_rim
    have hsc_W : scaleZ3 ε x₂ ∈ W_col2 := hScale_in_Wcol2 x₂ hx₂_cube hx₂_B
    have hF_eq : F (Ψ_cap x₁) = F (Φ₂₁ (scaleZ3 ε x₂)) :=
      (hEqOn_D hx₁D).symm.trans (hFeq.trans ((hEqOn_W hx₂W).trans (hEqF_Φ21 _ hsc_W).symm))
    have hΨ_eq : Ψ_cap x₁ = Φ₂₁ (scaleZ3 ε x₂) :=
      hInj_P1out (hCap_in_P1out x₁ hx₁D) (hMaps_Φ21 hsc_W) hF_eq
    exact hCross_inj x₁ hx₁D x₂ hx₂W hx₂_B hΨ_eq

  have hLocInj0 : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      ‖x₁ - x₂‖ < r'_0 → F' x₁ = F' x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hdist hFeq
    by_cases hD₁ : x₁ ∈ D_hole <;> by_cases hD₂ : x₂ ∈ D_hole
    · rw [hEqOn_D hD₁, hEqOn_D hD₂] at hFeq
      exact hInj_cap hD₁ hD₂ (hInj_P1out (hCap_in_P1out x₁ hD₁) (hCap_in_P1out x₂ hD₂) hFeq)
    · exact hCross_case x₁ hD₁ x₂ hx₂ hD₂ hdist hFeq
    · rw [norm_sub_rev] at hdist
      exact (hCross_case x₂ hD₂ x₁ hx₁ hD₁ hdist hFeq.symm).symm
    · dsimp only [F'] at hFeq
      simp only [hD₁, hD₂, ↓reduceIte] at hFeq
      have hsc_lt : ‖scaleZ3 ε x₁ - scaleZ3 ε x₂‖ < r_loc :=
        lt_of_le_of_lt (hScale_norm_le hε_Ioo1 x₁ x₂) (lt_of_lt_of_le hdist (min_le_left _ _))
      have hsc_eq : scaleZ3 ε x₁ = scaleZ3 ε x₂ :=
        hLocInj_F _ (hScale_maps hε_Ioo1 hx₁) _ (hScale_maps hε_Ioo1 hx₂) hsc_lt hFeq
      exact hScale_inj hε_mem.1 hsc_eq

  have hBicF' : IsLocallyInjCombBicollar V F' r'_0 :=
    ⟨hr'_0_pos, hCont_F', hMaps_F', hCells_F', hProp_F', hLocInj0⟩
  have hSurj_F' := comb_bicollar_star_local_surjectivity M V F' r'_0 hValid_V hBicF'

  let r'_loc : ℝ := r'_0 / 2
  have hr'_loc_pos : 0 < r'_loc := by dsimp [r'_loc]; linarith
  have hLocInj_F' : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      ‖x₁ - x₂‖ < r'_loc → F' x₁ = F' x₂ → x₁ = x₂ :=
    fun x₁ hx₁ x₂ hx₂ hlt hEq =>
      hLocInj0 x₁ hx₁ x₂ hx₂ (lt_trans hlt (by dsimp [r'_loc]; linarith)) hEq

  have hSingCov_F' : ∀ p ∈ diskSingSet F', ∀ q ∈ closedSquare2 1, q ≠ p →
      F' (mkCubePt p 0) = F' (mkCubePt q 0) →
      2 * r'_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
        |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
        ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r'_loc ∧ F' (mkCubePt q' s) = F' x₁ := by
    intro p hp q hq hqp hFeq
    have hp_cube : mkCubePt p 0 ∈ closedCube3 1 := hMk_in_cube hp.1 (by norm_num)
    have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_in_cube hq (by norm_num)
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hlt0 : ‖mkCubePt p 0 - mkCubePt q 0‖ < r'_0 := by
        dsimp only [r'_loc] at hlt
        linarith
      exact hqp (hMk_inj (hLocInj0 _ hp_cube _ hq_cube hlt0 hFeq)).symm
    · have hp_z : |(mkCubePt p 0) 2| < 1 := by
        rw [hMk_2]
        norm_num
      obtain ⟨η_open, hη_open, hSurj_p⟩ :=
        hSurj_F' (mkCubePt p 0) hp_cube hp_z r'_loc hr'_loc_pos (by dsimp [r'_loc]; linarith)
      obtain ⟨δ, hδ_pos, hCont_q⟩ :=
        Metric.continuousOn_iff.mp hCont_F' (mkCubePt q 0) hq_cube η_open hη_open
      refine ⟨δ, hδ_pos, ?_⟩
      intro q' hq' s hs hdist_q'
      have hq'_cube : mkCubePt q' s ∈ closedCube3 1 := hMk_in_cube hq' hs
      have hdist_F' : ‖F' (mkCubePt q' s) - F' (mkCubePt p 0)‖ < η_open := by
        rw [hFeq, ← dist_eq_norm]
        exact hCont_q (mkCubePt q' s) hq'_cube (by rwa [dist_eq_norm])
      obtain ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq⟩ :=
        hSurj_p (F' (mkCubePt q' s)) (hMaps_F' hq'_cube) hdist_F'
      exact ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq.symm⟩

  
  have hNoHoleSing : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      mkCubePt p 0 ∈ D_hole → F' (mkCubePt p 0) = F' (mkCubePt q 0) → p = q := by
    intro p _hp q hq hp_D hFeq
    by_cases hq_D : mkCubePt q 0 ∈ D_hole
    · rw [hEqOn_D hp_D, hEqOn_D hq_D] at hFeq
      have hΨ_eq : Ψ_cap (mkCubePt p 0) = Ψ_cap (mkCubePt q 0) :=
        hInj_P1out (hCap_in_P1out _ hp_D) (hCap_in_P1out _ hq_D) hFeq
      exact hMk_inj (hInj_cap hp_D hq_D hΨ_eq)
    · exfalso
      have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_in_cube hq (by norm_num)
      have hq_W : mkCubePt q 0 ∈ W_keep_cube := by
        rw [← hUnion_DW] at hq_cube
        rcases hq_cube with hD | hW
        · exact absurd hD hq_D
        · exact hW
      have hq_not_C2 : q ∉ jordanDisk2D C₂ := fun hqC2 =>
        (hC2_in_D_diff_W q hqC2).2 hq_W
      have hq_not_intC2 : q ∉ jordanInt2D C₂ := fun hqInt =>
        hq_not_C2 (Or.inr hqInt)
      have hF_eq : F (Ψ_cap (mkCubePt p 0)) = F (mkCubePt q 0) := by
        calc F (Ψ_cap (mkCubePt p 0))
            = F' (mkCubePt p 0) := (hEqOn_D hp_D).symm
          _ = F' (mkCubePt q 0) := hFeq
          _ = F (scaleZ3 ε (mkCubePt q 0)) := hEqOn_W hq_W
          _ = F (mkCubePt q 0) := by rw [hScale_mk0]
      by_cases hq_rim : q ∈ jordanDisk2D C₂_rim
      · have hq_B : q ∈ B_col2 := ⟨hq_rim, hq_not_intC2⟩
        have hsc_q : scaleZ3 ε (mkCubePt q 0) ∈ W_col2 :=
          hScale_in_Wcol2 (mkCubePt q 0) hq_cube hq_B
        have hF_Φ : F (Ψ_cap (mkCubePt p 0)) = F (Φ₂₁ (scaleZ3 ε (mkCubePt q 0))) := by
          calc F (Ψ_cap (mkCubePt p 0))
              = F (mkCubePt q 0) := hF_eq
            _ = F (scaleZ3 ε (mkCubePt q 0)) := by rw [hScale_mk0]
            _ = F (Φ₂₁ (scaleZ3 ε (mkCubePt q 0))) := (hEqF_Φ21 _ hsc_q).symm
        have hΨ_eq : Ψ_cap (mkCubePt p 0) = Φ₂₁ (scaleZ3 ε (mkCubePt q 0)) :=
          hInj_P1out (hCap_in_P1out _ hp_D) (hMaps_Φ21 hsc_q) hF_Φ
        have hpq_eq : mkCubePt p 0 = mkCubePt q 0 :=
          hCross_inj (mkCubePt p 0) hp_D (mkCubePt q 0) hq_W hq_B hΨ_eq
        exact hq_D (hpq_eq ▸ hp_D)
      · by_cases hq_U1 : q ∈ U₁_out
        · have hq_P1out : mkCubePt q 0 ∈ P₁_out :=
            ⟨hq_U1, by rw [hMk_2, abs_zero]; exact le_of_lt (lt_of_lt_of_le hη_in hη_le)⟩
          have hΨ_eq : Ψ_cap (mkCubePt p 0) = mkCubePt q 0 :=
            hInj_P1out (hCap_in_P1out _ hp_D) hq_P1out hF_eq
          have hz_zero : (Ψ_cap (mkCubePt p 0)) 2 = 0 := by
            rw [hΨ_eq, hMk_2]
          have hht_ge : δ₀ - ε ≤ σ_side * (Ψ_cap (mkCubePt p 0)) 2 :=
            (hCap_props (mkCubePt p 0) hp_D).2.2
          rw [hz_zero, mul_zero] at hht_ge
          linarith [hε_mem.1, h4ε_lt]
        · exact hFar_sep q ⟨hq, hq_rim⟩ hq_U1
            ⟨Ψ_cap (mkCubePt p 0), hCap_in_P1in _ hp_D, hF_eq⟩

  
  have hNoTriple_F' : ∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
      F' (mkCubePt p₁ 0) = F' (mkCubePt p₂ 0) →
      F' (mkCubePt p₁ 0) = F' (mkCubePt p₃ 0) →
      (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃) := by
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13
    by_cases hD₁ : mkCubePt p₁ 0 ∈ D_hole
    · exact Or.inl (hNoHoleSing p₁ hp₁ p₂ hp₂ hD₁ h12)
    · by_cases hD₂ : mkCubePt p₂ 0 ∈ D_hole
      · exact Or.inl (hNoHoleSing p₂ hp₂ p₁ hp₁ hD₂ h12.symm).symm
      · by_cases hD₃ : mkCubePt p₃ 0 ∈ D_hole
        · exact Or.inr (Or.inl (hNoHoleSing p₃ hp₃ p₁ hp₁ hD₃ h13.symm).symm)
        · have hF12 : F (mkCubePt p₁ 0) = F (mkCubePt p₂ 0) := by
            dsimp only [F'] at h12
            simp only [hD₁, hD₂, ↓reduceIte, hScale_mk0] at h12
            exact h12
          have hF13 : F (mkCubePt p₁ 0) = F (mkCubePt p₃ 0) := by
            dsimp only [F'] at h13
            simp only [hD₁, hD₃, ↓reduceIte, hScale_mk0] at h13
            exact h13
          exact hNoTriple_F p₁ hp₁ p₂ hp₂ p₃ hp₃ hF12 hF13

  
  let allCurves' : List (Set (ℝ × ℝ)) :=
    (cirPairs'.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
    (arcPairs'.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))
  have hExtNotHole : ∀ S ∈ allCurves', ∀ r ∈ S, mkCubePt r 0 ∉ D_hole := by
    intro S hS r hr hD
    have hr_rim : r ∈ jordanDisk2D C₂_rim := Or.inr (hD_sub_rim hD).2
    obtain ⟨q₂, hq₂, hlt⟩ := hRim_close r hr_rim
    have hge := hSep_all' S hS r hr q₂ hq₂
    linarith [hd_sep_pos]
  have hExtEqF : ∀ S ∈ allCurves', ∀ r ∈ S, F' (mkCubePt r 0) = F (mkCubePt r 0) := by
    intro S hS r hr
    have hnotD : mkCubePt r 0 ∉ D_hole := hExtNotHole S hS r hr
    dsimp only [F']
    simp only [hnotD, ↓reduceIte, hScale_mk0]

  have hPW_split : ∀ (A B : List (Set (ℝ × ℝ))),
      List.Pairwise Disjoint (A ++ B) → List.Pairwise Disjoint A ∧ List.Pairwise Disjoint B := by
    intro A B hPW
    induction A with
    | nil => exact ⟨List.Pairwise.nil, hPW⟩
    | cons hd tl ih =>
      rw [List.cons_append, List.pairwise_cons] at hPW
      obtain ⟨hA, hB⟩ := ih hPW.2
      exact ⟨List.pairwise_cons.mpr ⟨fun x hx => hPW.1 x (List.mem_append_left _ hx), hA⟩, hB⟩

  have hFlatPairDisj : ∀ (f g : (List (ℝ × ℝ) × List (ℝ × ℝ)) → Set (ℝ × ℝ))
      (L : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      List.Pairwise Disjoint (L.flatMap (fun P => [f P, g P])) →
      ∀ P ∈ L, Disjoint (f P) (g P) := by
    intro f g L hPW P hP
    induction L with
    | nil => cases hP
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        List.pairwise_cons] at hPW
      have hPW2 := List.pairwise_cons.mp hPW.2
      rcases List.mem_cons.mp hP with rfl | htl
      · exact hPW.1 (g P) List.mem_cons_self
      · exact ih hPW2.2 htl

  obtain ⟨hPW_cir', hPW_arc'⟩ := hPW_split _ _ hPW_all'

  have hCir_F' : ∀ P ∈ cirPairs',
      IsSimplePoly2D P.1 ∧ P.1.Nodup ∧
      polyEdgeSet2D P.1 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
      IsSimplePoly2D P.2 ∧ P.2.Nodup ∧
      polyEdgeSet2D P.2 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
      (∀ p ∈ polyEdgeSet2D P.1, ∃ q ∈ polyEdgeSet2D P.2, F' (mkCubePt p 0) = F' (mkCubePt q 0)) ∧
      (∀ q ∈ polyEdgeSet2D P.2, ∃ p ∈ polyEdgeSet2D P.1, F' (mkCubePt p 0) = F' (mkCubePt q 0)) := by
    intro P hP'
    obtain ⟨h1, h2, h3, h4, h5, h6, hM12, hM21⟩ := hCir_F P (hSub_cirPairs' P hP')
    have hMem1 : polyEdgeSet2D P.1 ∈ allCurves' :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨P, hP', List.mem_cons_self⟩)
    have hMem2 : polyEdgeSet2D P.2 ∈ allCurves' :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨P, hP', List.mem_cons_of_mem _ List.mem_cons_self⟩)
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, heq⟩ := hM12 p hp
      exact ⟨q, hq, by rw [hExtEqF _ hMem1 p hp, hExtEqF _ hMem2 q hq, heq]⟩
    · intro q hq
      obtain ⟨p, hp, heq⟩ := hM21 q hq
      exact ⟨p, hp, by rw [hExtEqF _ hMem1 p hp, hExtEqF _ hMem2 q hq, heq]⟩

  have hArc_F' : ∀ P ∈ arcPairs',
      IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
      (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2, F' (mkCubePt p 0) = F' (mkCubePt q 0)) ∧
      (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1, F' (mkCubePt p 0) = F' (mkCubePt q 0)) := by
    intro P hP
    obtain ⟨h1, h2, hM12, hM21⟩ := hArc_F P hP
    have hMem1 : polyArcSet2D P.1 ∈ allCurves' :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_self⟩)
    have hMem2 : polyArcSet2D P.2 ∈ allCurves' :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    refine ⟨h1, h2, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, heq⟩ := hM12 p hp
      exact ⟨q, hq, by rw [hExtEqF _ hMem1 p hp, hExtEqF _ hMem2 q hq, heq]⟩
    · intro q hq
      obtain ⟨p, hp, heq⟩ := hM21 q hq
      exact ⟨p, hp, by rw [hExtEqF _ hMem1 p hp, hExtEqF _ hMem2 q hq, heq]⟩

  have hSingEq_F' : diskSingSet F' = ⋃ S ∈ allCurves', S := by
    ext p
    constructor
    · rintro ⟨hp_sq, q, hq_sq, hqp, hFeq⟩
      have hp_notD : mkCubePt p 0 ∉ D_hole := fun hpD =>
        hqp (hNoHoleSing p hp_sq q hq_sq hpD hFeq).symm
      have hq_notD : mkCubePt q 0 ∉ D_hole := fun hqD =>
        hqp (hNoHoleSing q hq_sq p hp_sq hqD hFeq.symm)
      have hp_notC2 : p ∉ jordanDisk2D C₂ := fun hpC2 =>
        hp_notD (hC2_in_D_diff_W p hpC2).1
      have hq_notC2 : q ∉ jordanDisk2D C₂ := fun hqC2 =>
        hq_notD (hC2_in_D_diff_W q hqC2).1
      have hFeq0 : F (mkCubePt p 0) = F (mkCubePt q 0) := by
        dsimp only [F'] at hFeq
        simp only [hp_notD, hq_notD, ↓reduceIte, hScale_mk0] at hFeq
        exact hFeq
      exact hExtSing_mem p ⟨hp_sq, hp_notC2⟩ q ⟨hq_sq, hq_notC2⟩ (Ne.symm hqp) hFeq0
    · intro hp_union
      rcases Set.mem_iUnion₂.mp hp_union with ⟨S, hS, hpS⟩
      rcases List.mem_append.mp hS with hCirS | hArcS
      · rcases List.mem_flatMap.mp hCirS with ⟨P, hP', hSP⟩
        have hDisjP : Disjoint (polyEdgeSet2D P.1) (polyEdgeSet2D P.2) :=
          hFlatPairDisj (fun Q => polyEdgeSet2D Q.1) (fun Q => polyEdgeSet2D Q.2)
            cirPairs' hPW_cir' P hP'
        obtain ⟨_, _, hSubP1, _, _, hSubP2, hM12, hM21⟩ := hCir_F' P hP'
        have hOpen_sub_sq : {r : ℝ × ℝ | |r.1| < 1 ∧ |r.2| < 1} ⊆ closedSquare2 1 :=
          fun _ hr => ⟨le_of_lt hr.1, le_of_lt hr.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
        rcases hSP with rfl | rfl
        · obtain ⟨q, hq, heq⟩ := hM12 p hpS
          have hqp : q ≠ p := fun h => Set.disjoint_left.mp hDisjP hpS (h ▸ hq)
          exact ⟨hOpen_sub_sq (hSubP1 hpS), q, hOpen_sub_sq (hSubP2 hq), hqp, heq⟩
        · obtain ⟨q, hq, heq⟩ := hM21 p hpS
          have hqp : q ≠ p := fun h => Set.disjoint_left.mp hDisjP (h ▸ hq) hpS
          exact ⟨hOpen_sub_sq (hSubP2 hpS), q, hOpen_sub_sq (hSubP1 hq), hqp, heq.symm⟩
      · rcases List.mem_flatMap.mp hArcS with ⟨P, hP, hSP⟩
        have hDisjP : Disjoint (polyArcSet2D P.1) (polyArcSet2D P.2) :=
          hFlatPairDisj (fun Q => polyArcSet2D Q.1) (fun Q => polyArcSet2D Q.2)
            arcPairs' hPW_arc' P hP
        obtain ⟨hArc1, hArc2, hM12, hM21⟩ := hArc_F' P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
        rcases hSP with rfl | rfl
        · obtain ⟨q, hq, heq⟩ := hM12 p hpS
          have hqp : q ≠ p := fun h => Set.disjoint_left.mp hDisjP hpS (h ▸ hq)
          exact ⟨hArc1.2.2.2.2.1 hpS, q, hArc2.2.2.2.2.1 hq, hqp, heq⟩
        · obtain ⟨q, hq, heq⟩ := hM21 p hpS
          have hqp : q ≠ p := fun h => Set.disjoint_left.mp hDisjP (h ▸ hq) hpS
          exact ⟨hArc2.2.2.2.2.1 hpS, q, hArc1.2.2.2.2.1 hq, hqp, heq.symm⟩

  exact ⟨F', cirPairs', arcPairs', Nat.add_lt_add_right hLen_lt _,
    hCont_F', hMaps_F', hCells_F', hProp_F', hRim_F', hEss_F',
    ⟨r'_loc, hr'_loc_pos, hLocInj_F', hSingCov_F'⟩, hNoTriple_F',
    hCir_F', hArc_F', hPW_all', hSingEq_F'⟩


theorem pyab_pa_seam_pairing_extract : ∀ (V : CombMan3) (F : R3 → (Fin V.n → ℝ))
      (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ)
      (A₁ A₂ : List (ℝ × ℝ)),
      ContinuousOn F (closedCube3 1) →
      (∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 1) cells ∧
        ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F A (polyCellSet H)) →
      (∀ x ∈ closedCube3 1, F x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
        F (mkCubePt p₁ 0) = F (mkCubePt p₂ 0) →
        F (mkCubePt p₁ 0) = F (mkCubePt p₃ 0) →
        (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃)) →
      Disjoint (polyArcSet2D A₁) (polyArcSet2D A₂) →
      (∀ p ∈ polyArcSet2D A₁, ∃ q ∈ polyArcSet2D A₂, F (mkCubePt p 0) = F (mkCubePt q 0)) →
      (∀ q ∈ polyArcSet2D A₂, ∃ p ∈ polyArcSet2D A₁, F (mkCubePt p 0) = F (mkCubePt q 0)) →
      IsOrientPreservingSq2PLHomeo Φ Φ_inv →
      Φ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁ →
      Φ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂ →
      ∃ (σ_ori : ℝ) (ys zs : List ℝ) (ψ : ℝ → ℝ),
        (σ_ori = 1 ∨ σ_ori = -1) ∧
        2 ≤ ys.length ∧
        zs.length = ys.length ∧
        (∀ h0 : 0 < ys.length, ∀ hL : ys.length - 1 < ys.length,
          ys[0]'h0 = -1 ∧ ys[ys.length - 1]'hL = 1) ∧
        (∀ h0 : 0 < zs.length, ∀ hL : zs.length - 1 < zs.length,
          zs[0]'h0 = -1 ∧ zs[zs.length - 1]'hL = 1) ∧
        (∀ (k : ℕ) (hk : k + 1 < ys.length),
          ys[k]'(Nat.lt_of_succ_lt hk) < ys[k + 1]'hk) ∧
        (∀ (k : ℕ) (hk : k + 1 < zs.length),
          zs[k]'(Nat.lt_of_succ_lt hk) < zs[k + 1]'hk) ∧
        (∀ (k : ℕ) (hkY : k + 1 < ys.length) (hkZ : k + 1 < zs.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 →
          ψ ((1 - α) * (ys[k]'(Nat.lt_of_succ_lt hkY)) + α * (ys[k + 1]'hkY)) =
            (1 - α) * (zs[k]'(Nat.lt_of_succ_lt hkZ)) + α * (zs[k + 1]'hkZ)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          F (mkCubePt (Φ (-1 / 2, ψ y)) 0) = F (mkCubePt (Φ (1 / 2, σ_ori * y)) 0)) :=
by
  classical
  intro V F Φ Φ_inv A₁ A₂ hContF hCellsF hBdryF hNoTripleF hDisjA hPair₁₂ hPair₂₁ hPL hImg₁ hImg₂
  obtain ⟨cells, hPartF, hAffF⟩ := hCellsF
  obtain ⟨hContΦ, _hContΦinv, hMapsΦ, _hMapsΦinv, hLeftΦ, _hRightΦ, hBdryΦ,
    ⟨domTris, hSqDom, hAffΦ⟩, _hTgt, _hPerim⟩ := hPL

  have hVertSet : ∀ x₀ : ℝ,
      polyArcSet2D (vertArc2D x₀) = {p : ℝ × ℝ | p.1 = x₀ ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} := by
    intro x₀
    ext p
    constructor
    · intro hp
      unfold polyArcSet2D vertArc2D at hp
      rw [Set.mem_iUnion] at hp
      rcases hp with ⟨i, hpi⟩
      have hi0 : i.val = 0 := by
        have hi_lt : i.val < 1 := i.isLt
        omega
      have hseg : p ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) := by
        simpa [hi0] using hpi
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hp1 : ((1 - θ) • (x₀, (-1 : ℝ)) + θ • (x₀, (1 : ℝ))).1 = x₀ := by
        dsimp; ring
      have hp2 : ((1 - θ) • (x₀, (-1 : ℝ)) + θ • (x₀, (1 : ℝ))).2 = 2 * θ - 1 := by
        dsimp; ring
      exact ⟨hp1, ⟨by rw [hp2]; linarith, by rw [hp2]; linarith⟩⟩
    · rintro ⟨hp1, hlo, hhi⟩
      let θ : ℝ := (p.2 + 1) / 2
      have hseg : p ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) := by
        rw [segment_eq_image]
        refine ⟨θ, ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩, ?_⟩
        ext <;> dsimp [θ]
        · linarith
        · ring
      unfold polyArcSet2D vertArc2D
      rw [Set.mem_iUnion]
      exact ⟨⟨0, by simp⟩, by simpa using hseg⟩

  let I₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let embL : ℝ → ℝ × ℝ := fun z => (-1 / 2, z)
  let embR : ℝ → ℝ × ℝ := fun w => (1 / 2, w)
  let mk0 : ℝ × ℝ → R3 := fun q => mkCubePt q 0
  let g_L : ℝ → (Fin V.n → ℝ) := fun z => F (mk0 (Φ (embL z)))
  let g_R : ℝ → (Fin V.n → ℝ) := fun w => F (mk0 (Φ (embR w)))

  have hCont_embL : Continuous embL := continuous_const.prodMk continuous_id
  have hCont_embR : Continuous embR := continuous_const.prodMk continuous_id
  have hCont_mk0 : Continuous mk0 := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mk0, mkCubePt, BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hSqL : Set.MapsTo embL I₁ (closedSquare2 1) :=
    fun _ hz => ⟨by norm_num, abs_le.mpr ⟨hz.1, hz.2⟩⟩
  have hSqR : Set.MapsTo embR I₁ (closedSquare2 1) :=
    fun _ hw => ⟨by norm_num, abs_le.mpr ⟨hw.1, hw.2⟩⟩
  have hMaps_mk0 : Set.MapsTo mk0 (closedSquare2 1) (closedCube3 1) := by
    intro q hq i
    fin_cases i
    · change |q.1| ≤ 1; exact hq.1
    · change |q.2| ≤ 1; exact hq.2
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hCont_FΦ : ContinuousOn (fun p => F (mk0 (Φ p))) (closedSquare2 1) :=
    (hContF.comp hCont_mk0.continuousOn hMaps_mk0).comp hContΦ hMapsΦ
  have hContL : ContinuousOn g_L I₁ := hCont_FΦ.comp hCont_embL.continuousOn hSqL
  have hContR : ContinuousOn g_R I₁ := hCont_FΦ.comp hCont_embR.continuousOn hSqR

  have hMemA₂ : ∀ z ∈ I₁, Φ (embL z) ∈ polyArcSet2D A₂ := by
    intro z hz
    rw [← hImg₂]
    refine Set.mem_image_of_mem Φ ?_
    rw [hVertSet (-1 / 2)]
    exact ⟨rfl, hz⟩
  have hMemA₁ : ∀ w ∈ I₁, Φ (embR w) ∈ polyArcSet2D A₁ := by
    intro w hw
    rw [← hImg₁]
    refine Set.mem_image_of_mem Φ ?_
    rw [hVertSet (1 / 2)]
    exact ⟨rfl, hw⟩
  have hR_to_L : ∀ w ∈ I₁, ∃ z ∈ I₁, g_R w = g_L z := by
    intro w hw
    obtain ⟨q, hqA₂, hEq⟩ := hPair₁₂ (Φ (embR w)) (hMemA₁ w hw)
    rw [← hImg₂] at hqA₂
    rcases hqA₂ with ⟨⟨px, pz⟩, hp_vert, rfl⟩
    rw [hVertSet (-1 / 2)] at hp_vert
    rcases hp_vert with ⟨rfl, hpz⟩
    exact ⟨pz, hpz, hEq⟩
  have hL_to_R : ∀ z ∈ I₁, ∃ w ∈ I₁, g_R w = g_L z := by
    intro z hz
    obtain ⟨p, hpA₁, hEq⟩ := hPair₂₁ (Φ (embL z)) (hMemA₂ z hz)
    rw [← hImg₁] at hpA₁
    rcases hpA₁ with ⟨⟨px, pw⟩, hp_vert, rfl⟩
    rw [hVertSet (1 / 2)] at hp_vert
    rcases hp_vert with ⟨rfl, hpw⟩
    exact ⟨pw, hpw, hEq⟩
  have hR_in_L : ∀ w ∈ I₁, g_R w ∈ g_L '' I₁ :=
    fun w hw => let ⟨z, hz, hEq⟩ := hR_to_L w hw; ⟨z, hz, hEq.symm⟩

  have hInjL : Set.InjOn g_L I₁ := by
    intro z₁ hz₁ z₂ hz₂ hEq12
    obtain ⟨w, hw, hEqRw⟩ := hL_to_R z₁ hz₁
    have hq₁_sq : Φ (embL z₁) ∈ closedSquare2 1 := hMapsΦ (hSqL hz₁)
    have hq₂_sq : Φ (embL z₂) ∈ closedSquare2 1 := hMapsΦ (hSqL hz₂)
    have hp₃_sq : Φ (embR w) ∈ closedSquare2 1 := hMapsΦ (hSqR hw)
    rcases hNoTripleF (Φ (embL z₁)) hq₁_sq (Φ (embL z₂)) hq₂_sq (Φ (embR w)) hp₃_sq
        hEq12 hEqRw.symm with h12 | h13 | h23
    · have hInv : embL z₁ = embL z₂ := by
        calc embL z₁ = Φ_inv (Φ (embL z₁)) := (hLeftΦ (embL z₁) (hSqL hz₁)).symm
          _ = Φ_inv (Φ (embL z₂)) := by rw [h12]
          _ = embL z₂ := hLeftΦ (embL z₂) (hSqL hz₂)
      exact congrArg Prod.snd hInv
    · exfalso
      have hInA₁ : Φ (embL z₁) ∈ polyArcSet2D A₁ := by rw [h13]; exact hMemA₁ w hw
      exact Set.disjoint_left.mp hDisjA hInA₁ (hMemA₂ z₁ hz₁)
    · exfalso
      have hInA₁ : Φ (embL z₂) ∈ polyArcSet2D A₁ := by rw [h23]; exact hMemA₁ w hw
      exact Set.disjoint_left.mp hDisjA hInA₁ (hMemA₂ z₂ hz₂)

  have hInjR : Set.InjOn g_R I₁ := by
    intro w₁ hw₁ w₂ hw₂ hEq12
    obtain ⟨z, hz, hEqRz⟩ := hR_to_L w₁ hw₁
    have hp₁_sq : Φ (embR w₁) ∈ closedSquare2 1 := hMapsΦ (hSqR hw₁)
    have hp₂_sq : Φ (embR w₂) ∈ closedSquare2 1 := hMapsΦ (hSqR hw₂)
    have hq₃_sq : Φ (embL z) ∈ closedSquare2 1 := hMapsΦ (hSqL hz)
    rcases hNoTripleF (Φ (embR w₁)) hp₁_sq (Φ (embR w₂)) hp₂_sq (Φ (embL z)) hq₃_sq
        hEq12 hEqRz with h12 | h13 | h23
    · have hInv : embR w₁ = embR w₂ := by
        calc embR w₁ = Φ_inv (Φ (embR w₁)) := (hLeftΦ (embR w₁) (hSqR hw₁)).symm
          _ = Φ_inv (Φ (embR w₂)) := by rw [h12]
          _ = embR w₂ := hLeftΦ (embR w₂) (hSqR hw₂)
      exact congrArg Prod.snd hInv
    · exfalso
      have hInA₂ : Φ (embR w₁) ∈ polyArcSet2D A₂ := by rw [h13]; exact hMemA₂ z hz
      exact Set.disjoint_left.mp hDisjA (hMemA₁ w₁ hw₁) hInA₂
    · exfalso
      have hInA₂ : Φ (embR w₂) ∈ polyArcSet2D A₂ := by rw [h23]; exact hMemA₂ z hz
      exact Set.disjoint_left.mp hDisjA (hMemA₁ w₂ hw₂) hInA₂

  let f_L : ↥I₁ → ↥(g_L '' I₁) := fun z => ⟨g_L z.1, ⟨z.1, z.2, rfl⟩⟩
  have hCont_fL : Continuous f_L :=
    Continuous.subtype_mk (hContL.comp_continuous continuous_subtype_val (fun z => z.2)) _
  have hBij_fL : Function.Bijective f_L := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ hEq
      exact Subtype.ext (hInjL z₁.2 z₂.2 (congrArg Subtype.val hEq))
    · rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let e_L : ↥I₁ ≃ ↥(g_L '' I₁) := Equiv.ofBijective f_L hBij_fL
  have hEq_eL : (e_L : ↥I₁ → ↥(g_L '' I₁)) = f_L := by
    funext z
    exact Equiv.ofBijective_apply f_L hBij_fL z
  have hCont_eL : Continuous e_L := hEq_eL ▸ hCont_fL
  have : CompactSpace ↥I₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  have hCont_eL_symm : Continuous e_L.symm := hCont_eL.continuous_symm_of_equiv_compact_to_t2

  let f_R_to_L : ↥I₁ → ↥(g_L '' I₁) := fun w => ⟨g_R w.1, hR_in_L w.1 w.2⟩
  have hCont_fRL : Continuous f_R_to_L :=
    Continuous.subtype_mk (hContR.comp_continuous continuous_subtype_val (fun w => w.2)) _
  let φ_raw : ↥I₁ → ↥I₁ := fun w => e_L.symm (f_R_to_L w)
  have hCont_φraw : Continuous φ_raw := hCont_eL_symm.comp hCont_fRL
  have hφ_eq : ∀ w : ↥I₁, g_L (φ_raw w).1 = g_R w.1 := by
    intro w
    have hApp : e_L (φ_raw w) = f_R_to_L w := e_L.apply_symm_apply (f_R_to_L w)
    have hVal : (f_L (φ_raw w)).1 = (f_R_to_L w).1 := by
      rw [← hEq_eL, hApp]
    exact hVal
  have hInj_φraw : Function.Injective φ_raw := by
    intro w₁ w₂ hEq
    have hR_eq : g_R w₁.1 = g_R w₂.1 := by
      rw [← hφ_eq w₁, ← hφ_eq w₂, hEq]
    exact Subtype.ext (hInjR w₁.2 w₂.2 hR_eq)

  have hMaxHalf : ∀ (s u : ℝ), |s| = 1 / 2 → (max (|s|) (|u|) = 1 ↔ |u| = 1) := by
    intro s u hs
    rw [hs]
    constructor
    · intro hmax
      rcases max_choice (1 / 2 : ℝ) (|u|) with h1 | h2
      · rw [h1] at hmax; norm_num at hmax
      · rwa [h2] at hmax
    · intro hu
      rw [hu]
      norm_num

  have hSeamBdry : ∀ (s u : ℝ), |s| = 1 / 2 → u ∈ I₁ →
      (F (mk0 (Φ (s, u))) ∈ V.bdryCarrier ↔ |u| = 1) := by
    intro s u hs hu
    have hp_sq : (s, u) ∈ closedSquare2 1 := ⟨by linarith, abs_le.mpr ⟨hu.1, hu.2⟩⟩
    have hΦp_sq : Φ (s, u) ∈ closedSquare2 1 := hMapsΦ hp_sq
    have hmk_cube : mk0 (Φ (s, u)) ∈ closedCube3 1 := hMaps_mk0 hΦp_sq
    have hc0 : (mk0 (Φ (s, u))) 0 = (Φ (s, u)).1 := by simp [mk0, mkCubePt, BraidClosure.mkR3]
    have hc1 : (mk0 (Φ (s, u))) 1 = (Φ (s, u)).2 := by simp [mk0, mkCubePt, BraidClosure.mkR3]
    rw [hBdryF (mk0 (Φ (s, u))) hmk_cube, hc0, hc1, hBdryΦ (s, u) hp_sq]
    exact hMaxHalf s u hs

  have hφ_bdry : ∀ w : ↥I₁, |(φ_raw w).1| = 1 ↔ |w.1| = 1 := by
    intro w
    have hL := hSeamBdry (-1 / 2) (φ_raw w).1 (by norm_num) (φ_raw w).2
    have hR := hSeamBdry (1 / 2) w.1 (by norm_num) w.2
    exact hL.symm.trans ((iff_of_eq (congrArg (· ∈ V.bdryCarrier) (hφ_eq w))).trans hR)

  let p_pos : ↥I₁ := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  let p_neg : ↥I₁ := ⟨-1, ⟨by norm_num, by norm_num⟩⟩
  have hφ_pos_abs : |(φ_raw p_pos).1| = 1 := (hφ_bdry p_pos).mpr (by norm_num)
  have hφ_neg_abs : |(φ_raw p_neg).1| = 1 := (hφ_bdry p_neg).mpr (by norm_num)
  have hφ_pos_ne_neg : (φ_raw p_pos).1 ≠ (φ_raw p_neg).1 := by
    intro hEq
    have hp_eq : p_pos = p_neg := hInj_φraw (Subtype.ext hEq)
    have hval : (1 : ℝ) = -1 := congrArg Subtype.val hp_eq
    norm_num at hval

  let σ_ori : ℝ := if (φ_raw p_pos).1 = 1 then 1 else -1
  have hσ_ori : σ_ori = 1 ∨ σ_ori = -1 := by
    by_cases h : (φ_raw p_pos).1 = 1 <;> simp [σ_ori, h]
  have hσ_maps : ∀ y ∈ I₁, σ_ori * y ∈ I₁ := by
    intro y hy
    rcases hσ_ori with hσ1 | hσ2
    · rw [hσ1, one_mul]; exact hy
    · rw [hσ2]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

  let clamp1 : ℝ → ℝ := fun t => max (-1) (min 1 t)
  have hClamp_mem : ∀ t : ℝ, clamp1 t ∈ I₁ := by
    intro t
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hClamp_id : ∀ t ∈ I₁, clamp1 t = t := by
    intro t ht
    dsimp only [clamp1]
    rw [min_eq_right ht.2, max_eq_right ht.1]

  let ψ : ℝ → ℝ := fun y => (φ_raw ⟨clamp1 (σ_ori * y), hClamp_mem (σ_ori * y)⟩).1
  have hCont_ψ : Continuous ψ :=
    continuous_subtype_val.comp (hCont_φraw.comp
      (Continuous.subtype_mk
        (continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))) _))
  have hψ_mem : ∀ y : ℝ, ψ y ∈ I₁ := fun y => (φ_raw _).2
  have hPair_ψ : ∀ y ∈ I₁, g_L (ψ y) = g_R (σ_ori * y) := by
    intro y hy
    have hσy : σ_ori * y ∈ I₁ := hσ_maps y hy
    have hSubEq : (⟨clamp1 (σ_ori * y), hClamp_mem (σ_ori * y)⟩ : ↥I₁) = ⟨σ_ori * y, hσy⟩ :=
      Subtype.ext (hClamp_id (σ_ori * y) hσy)
    dsimp only [ψ]
    rw [hSubEq]
    exact hφ_eq ⟨σ_ori * y, hσy⟩

  have hψ_ends : ψ (-1) = -1 ∧ ψ 1 = 1 := by
    by_cases hpos : (φ_raw p_pos).1 = 1
    · have hσ1 : σ_ori = 1 := by simp [σ_ori, hpos]
      have hneg : (φ_raw p_neg).1 = -1 := by
        rcases eq_or_eq_neg_of_abs_eq hφ_neg_abs with h1 | h2
        · exact absurd (hpos.trans h1.symm) hφ_pos_ne_neg
        · exact h2
      have hSubNeg : (⟨clamp1 (σ_ori * (-1)), hClamp_mem (σ_ori * (-1))⟩ : ↥I₁) = p_neg := by
        apply Subtype.ext
        change clamp1 (σ_ori * (-1)) = -1
        rw [hσ1, one_mul, hClamp_id (-1) p_neg.2]
      have hSubPos : (⟨clamp1 (σ_ori * 1), hClamp_mem (σ_ori * 1)⟩ : ↥I₁) = p_pos := by
        apply Subtype.ext
        change clamp1 (σ_ori * 1) = 1
        rw [hσ1, one_mul, hClamp_id 1 p_pos.2]
      exact ⟨by dsimp only [ψ]; rw [hSubNeg]; exact hneg,
             by dsimp only [ψ]; rw [hSubPos]; exact hpos⟩
    · have hσ1 : σ_ori = -1 := by simp [σ_ori, hpos]
      have hpos_m1 : (φ_raw p_pos).1 = -1 := by
        rcases eq_or_eq_neg_of_abs_eq hφ_pos_abs with h1 | h2
        · exact absurd h1 hpos
        · exact h2
      have hneg_1 : (φ_raw p_neg).1 = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hφ_neg_abs with h1 | h2
        · exact h1
        · exact absurd (hpos_m1.trans h2.symm) hφ_pos_ne_neg
      have hSubNeg : (⟨clamp1 (σ_ori * (-1)), hClamp_mem (σ_ori * (-1))⟩ : ↥I₁) = p_pos := by
        apply Subtype.ext
        change clamp1 (σ_ori * (-1)) = 1
        have hmul : σ_ori * (-1) = 1 := by rw [hσ1]; norm_num
        rw [hmul, hClamp_id 1 p_pos.2]
      have hSubPos : (⟨clamp1 (σ_ori * 1), hClamp_mem (σ_ori * 1)⟩ : ↥I₁) = p_neg := by
        apply Subtype.ext
        change clamp1 (σ_ori * 1) = -1
        have hmul : σ_ori * 1 = -1 := by rw [hσ1]; norm_num
        rw [hmul, hClamp_id (-1) p_neg.2]
      exact ⟨by dsimp only [ψ]; rw [hSubNeg]; exact hpos_m1,
             by dsimp only [ψ]; rw [hSubPos]; exact hneg_1⟩

  have hInj_ψ : Set.InjOn ψ I₁ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hR_eq : g_R (σ_ori * y₁) = g_R (σ_ori * y₂) := by
      rw [← hPair_ψ y₁ hy₁, ← hPair_ψ y₂ hy₂, hEq]
    have hmul_eq : σ_ori * y₁ = σ_ori * y₂ := hInjR (hσ_maps y₁ hy₁) (hσ_maps y₂ hy₂) hR_eq
    rcases hσ_ori with hσ1 | hσ2
    · rw [hσ1] at hmul_eq; linarith
    · rw [hσ2] at hmul_eq; linarith

  have hStrictMono_ψ : StrictMonoOn ψ I₁ := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hnot
    have hle : ψ y₂ ≤ ψ y₁ := not_lt.mp hnot
    have hmem_ivt : ψ y₂ ∈ Set.Icc (ψ (-1)) (ψ y₁) :=
      ⟨by rw [hψ_ends.1]; exact (hψ_mem y₂).1, hle⟩
    obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc hy₁.1 hCont_ψ.continuousOn hmem_ivt
    have hw_I₁ : w ∈ I₁ := ⟨hw.1, le_trans hw.2 hy₁.2⟩
    have hwy₂ : w = y₂ := hInj_ψ hw_I₁ hy₂ hw_eq
    linarith [hw.2]

  let embLAff : ℝ →ᵃ[ℝ] (ℝ × ℝ) := {
    toFun := embL
    linear := LinearMap.inr ℝ ℝ ℝ
    map_vadd' := fun _ _ => by ext <;> simp [embL]
  }
  let embRAff : ℝ →ᵃ[ℝ] (ℝ × ℝ) := {
    toFun := fun y => embR (σ_ori * y)
    linear := σ_ori • LinearMap.inr ℝ ℝ ℝ
    map_vadd' := fun _ _ => by ext <;> simp [embR]; ring
  }
  let mk0Lin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := mk0
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp [mk0, mkCubePt, BraidClosure.mkR3]
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [mk0, mkCubePt, BraidClosure.mkR3]
  }
  let mk0Aff : (ℝ × ℝ) →ᵃ[ℝ] R3 := mk0Lin.toAffineMap

  have hClosedTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := fun T =>
    (Set.Finite.isCompact_convexHull ℝ (((Set.finite_singleton T.2.2).insert T.2.1).insert T.1)).isClosed
  have hConvTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), Convex ℝ (triHull2D T) := fun _ =>
    convex_convexHull ℝ _
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    have hx_p : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hy_p : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc inner ℝ p.1 (a • x + b • y)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_p ha) (mul_le_mul_of_nonneg_left hy_p hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  let I_L (T_L : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (H_L : PolyCell3) : Set ℝ :=
    {z : ℝ | embL z ∈ triHull2D T_L ∧ mk0 (Φ (embL z)) ∈ polyCellSet H_L}
  let I_R (T_R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (H_R : PolyCell3) : Set ℝ :=
    {y : ℝ | embR (σ_ori * y) ∈ triHull2D T_R ∧ mk0 (Φ (embR (σ_ori * y))) ∈ polyCellSet H_R}

  have hClosedConvIL : ∀ T_L ∈ domTris, ∀ H_L : PolyCell3,
      IsClosed (I_L T_L H_L) ∧ Convex ℝ (I_L T_L H_L) := by
    intro T_L hTL H_L
    obtain ⟨B_L, hEqBL⟩ := hAffΦ T_L hTL
    let M_L : ℝ →ᵃ[ℝ] R3 := mk0Aff.comp (B_L.comp embLAff)
    have hEqSet : I_L T_L H_L =
        (embLAff ⁻¹' triHull2D T_L) ∩ (M_L ⁻¹' polyCellSet H_L) := by
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        refine ⟨hz1, ?_⟩
        change mk0 (B_L (embL z)) ∈ polyCellSet H_L
        rwa [← hEqBL hz1]
      · rintro ⟨hz1, hz2⟩
        have hz1' : embL z ∈ triHull2D T_L := hz1
        have hz2' : mk0 (B_L (embL z)) ∈ polyCellSet H_L := hz2
        refine ⟨hz1', ?_⟩
        rwa [hEqBL hz1']
    rw [hEqSet]
    exact ⟨((hClosedTri T_L).preimage embLAff.continuous_of_finiteDimensional).inter
             ((hClosedCell H_L).preimage M_L.continuous_of_finiteDimensional),
           ((hConvTri T_L).affine_preimage embLAff).inter
             ((hConvCell H_L).affine_preimage M_L)⟩

  have hClosedConvIR : ∀ T_R ∈ domTris, ∀ H_R : PolyCell3,
      IsClosed (I_R T_R H_R) ∧ Convex ℝ (I_R T_R H_R) := by
    intro T_R hTR H_R
    obtain ⟨B_R, hEqBR⟩ := hAffΦ T_R hTR
    let M_R : ℝ →ᵃ[ℝ] R3 := mk0Aff.comp (B_R.comp embRAff)
    have hEqSet : I_R T_R H_R =
        (embRAff ⁻¹' triHull2D T_R) ∩ (M_R ⁻¹' polyCellSet H_R) := by
      ext y
      constructor
      · rintro ⟨hy1, hy2⟩
        refine ⟨hy1, ?_⟩
        change mk0 (B_R (embR (σ_ori * y))) ∈ polyCellSet H_R
        rwa [← hEqBR hy1]
      · rintro ⟨hy1, hy2⟩
        have hy1' : embR (σ_ori * y) ∈ triHull2D T_R := hy1
        have hy2' : mk0 (B_R (embR (σ_ori * y))) ∈ polyCellSet H_R := hy2
        refine ⟨hy1', ?_⟩
        rwa [hEqBR hy1']
    rw [hEqSet]
    exact ⟨((hClosedTri T_R).preimage embRAff.continuous_of_finiteDimensional).inter
             ((hClosedCell H_R).preimage M_R.continuous_of_finiteDimensional),
           ((hConvTri T_R).affine_preimage embRAff).inter
             ((hConvCell H_R).affine_preimage M_R)⟩

  let J (T_L : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (H_L : PolyCell3)
      (T_R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (H_R : PolyCell3) : Set ℝ :=
    {y : ℝ | y ∈ I₁ ∧ ψ y ∈ I_L T_L H_L ∧ y ∈ I_R T_R H_R}

  have hIccJ : ∀ T_L ∈ domTris, ∀ (H_L : PolyCell3), ∀ T_R ∈ domTris, ∀ (H_R : PolyCell3),
      (J T_L H_L T_R H_R).Nonempty →
      sInf (J T_L H_L T_R H_R) ∈ J T_L H_L T_R H_R ∧
      sSup (J T_L H_L T_R H_R) ∈ J T_L H_L T_R H_R ∧
      J T_L H_L T_R H_R =
        Set.Icc (sInf (J T_L H_L T_R H_R)) (sSup (J T_L H_L T_R H_R)) := by
    intro T_L hTL H_L T_R hTR H_R hNe
    have hCl : IsClosed (J T_L H_L T_R H_R) :=
      isClosed_Icc.inter (((hClosedConvIL T_L hTL H_L).1.preimage hCont_ψ).inter
        (hClosedConvIR T_R hTR H_R).1)
    have hComp : IsCompact (J T_L H_L T_R H_R) :=
      IsCompact.of_isClosed_subset isCompact_Icc hCl (fun _ hy => hy.1)
    have hOrd : (J T_L H_L T_R H_R).OrdConnected := by
      refine ⟨fun y₁ hy₁ y₂ hy₂ y hy => ?_⟩
      have hy_I₁ : y ∈ I₁ := ⟨le_trans hy₁.1.1 hy.1, le_trans hy.2 hy₂.1.2⟩
      have hψ_mid : ψ y ∈ Set.Icc (ψ y₁) (ψ y₂) :=
        ⟨hStrictMono_ψ.monotoneOn hy₁.1 hy_I₁ hy.1,
         hStrictMono_ψ.monotoneOn hy_I₁ hy₂.1 hy.2⟩
      exact ⟨hy_I₁,
        (hClosedConvIL T_L hTL H_L).2.ordConnected.out hy₁.2.1 hy₂.2.1 hψ_mid,
        (hClosedConvIR T_R hTR H_R).2.ordConnected.out hy₁.2.2 hy₂.2.2 hy⟩
    obtain ⟨hInf_mem, hInf_lb⟩ := hComp.isLeast_sInf hNe
    obtain ⟨hSup_mem, hSup_ub⟩ := hComp.isGreatest_sSup hNe
    refine ⟨hInf_mem, hSup_mem, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      exact ⟨hInf_lb hy, hSup_ub hy⟩
    · intro y hy
      exact hOrd.out hInf_mem hSup_mem hy

  have hCoverJ : ∀ y ∈ I₁,
      ∃ T_L ∈ domTris, ∃ H_L ∈ cells, ∃ T_R ∈ domTris, ∃ H_R ∈ cells,
        y ∈ J T_L H_L T_R H_R := by
    intro y hy
    have hpL_sq : embL (ψ y) ∈ closedSquare2 1 := hSqL (hψ_mem y)
    have hxL_cube : mk0 (Φ (embL (ψ y))) ∈ closedCube3 1 := hMaps_mk0 (hMapsΦ hpL_sq)
    have hpR_sq : embR (σ_ori * y) ∈ closedSquare2 1 := hSqR (hσ_maps y hy)
    have hxR_cube : mk0 (Φ (embR (σ_ori * y))) ∈ closedCube3 1 := hMaps_mk0 (hMapsΦ hpR_sq)
    rw [hSqDom.2.2] at hpL_sq hpR_sq
    rw [hPartF.2.2] at hxL_cube hxR_cube
    rcases hpL_sq with ⟨T_L, hTL, hMemTL⟩
    rcases hxL_cube with ⟨H_L, hHL, hMemHL⟩
    rcases hpR_sq with ⟨T_R, hTR, hMemTR⟩
    rcases hxR_cube with ⟨H_R, hHR, hMemHR⟩
    exact ⟨T_L, hTL, H_L, hHL, T_R, hTR, H_R, hHR,
      ⟨hy, ⟨hMemTL, hMemHL⟩, ⟨hMemTR, hMemHR⟩⟩⟩

  let quadKnots (T_L : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (H_L : PolyCell3)
      (T_R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (H_R : PolyCell3) : List ℝ :=
    if (J T_L H_L T_R H_R).Nonempty then
      [sInf (J T_L H_L T_R H_R), sSup (J T_L H_L T_R H_R)]
    else []
  let rawKnots : List ℝ :=
    [(-1 : ℝ), 1] ++
      domTris.flatMap (fun T_L =>
        cells.flatMap (fun H_L =>
          domTris.flatMap (fun T_R =>
            cells.flatMap (fun H_R => quadKnots T_L H_L T_R H_R))))
  let S_knots : Finset ℝ := rawKnots.toFinset
  let ys : List ℝ := S_knots.sort (· ≤ ·)
  let zs : List ℝ := ys.map ψ

  have hNeg1_mem : (-1 : ℝ) ∈ S_knots :=
    List.mem_toFinset.mpr (List.mem_append_left _ List.mem_cons_self)
  have hPos1_mem : (1 : ℝ) ∈ S_knots :=
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hCard2 : 2 ≤ S_knots.card := by
    have h1lt : 1 < S_knots.card :=
      Finset.one_lt_card_iff.mpr ⟨-1, 1, hNeg1_mem, hPos1_mem, by norm_num⟩
    omega
  have hLenY2 : 2 ≤ ys.length := by
    rw [Finset.length_sort]
    exact hCard2
  have hLenZY : zs.length = ys.length := List.length_map _

  have hKnots_I₁ : ∀ u ∈ ys, u ∈ I₁ := by
    intro u hu
    rw [Finset.mem_sort, List.mem_toFinset, List.mem_append] at hu
    rcases hu with hBase | hFlat
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with rfl | rfl
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num⟩
    · rw [List.mem_flatMap] at hFlat
      rcases hFlat with ⟨T_L, hTL, hFlat⟩
      rw [List.mem_flatMap] at hFlat
      rcases hFlat with ⟨H_L, _, hFlat⟩
      rw [List.mem_flatMap] at hFlat
      rcases hFlat with ⟨T_R, hTR, hFlat⟩
      rw [List.mem_flatMap] at hFlat
      rcases hFlat with ⟨H_R, _, hu_quad⟩
      dsimp only [quadKnots] at hu_quad
      by_cases hNe : (J T_L H_L T_R H_R).Nonempty
      · simp only [hNe, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hu_quad
        obtain ⟨hInf_mem, hSup_mem, _⟩ := hIccJ T_L hTL H_L T_R hTR H_R hNe
        rcases hu_quad with rfl | rfl
        · exact hInf_mem.1
        · exact hSup_mem.1
      · simp only [hNe, ↓reduceIte, List.not_mem_nil] at hu_quad

  have hStrictY : ∀ (i j : ℕ) (hj : j < ys.length) (hij : i < j),
      ys[i]'(Nat.lt_trans hij hj) < ys[j]'hj := by
    intro i j hj hij
    have hPair : ys.Pairwise (· ≤ ·) := S_knots.pairwise_sort (· ≤ ·)
    have hNodup : ys.Nodup := S_knots.sort_nodup (· ≤ ·)
    have hi : i < ys.length := Nat.lt_trans hij hj
    have hle : ys[i]'hi ≤ ys[j]'hj := List.pairwise_iff_getElem.mp hPair i j hi hj hij
    have hne : ys[i]'hi ≠ ys[j]'hj := fun hEq =>
      Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hNodup).mp hEq)
    exact lt_of_le_of_ne hle hne

  have hMonoY_le : ∀ (i j : ℕ) (hj : j < ys.length) (hij : i ≤ j),
      ys[i]'(Nat.lt_of_le_of_lt hij hj) ≤ ys[j]'hj := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hStrictY i j hj hlt)

  have hEndsY : ∀ h0 : 0 < ys.length, ∀ hL : ys.length - 1 < ys.length,
      ys[0]'h0 = -1 ∧ ys[ys.length - 1]'hL = 1 := by
    intro h0 hL
    have hNeg_ys : (-1 : ℝ) ∈ ys := (Finset.mem_sort (· ≤ ·)).mpr hNeg1_mem
    have hPos_ys : (1 : ℝ) ∈ ys := (Finset.mem_sort (· ≤ ·)).mpr hPos1_mem
    obtain ⟨i₀, hi₀, hEq0⟩ := List.mem_iff_getElem.mp hNeg_ys
    obtain ⟨i₁, hi₁, hEq1⟩ := List.mem_iff_getElem.mp hPos_ys
    refine ⟨le_antisymm ?_ (hKnots_I₁ _ (List.getElem_mem h0)).1,
            le_antisymm (hKnots_I₁ _ (List.getElem_mem hL)).2 ?_⟩
    · rw [← hEq0]
      exact hMonoY_le 0 i₀ hi₀ (Nat.zero_le _)
    · rw [← hEq1]
      exact hMonoY_le i₁ (ys.length - 1) hL (Nat.le_sub_one_of_lt hi₁)

  have hEndsZ : ∀ h0 : 0 < zs.length, ∀ hL : zs.length - 1 < zs.length,
      zs[0]'h0 = -1 ∧ zs[zs.length - 1]'hL = 1 := by
    intro h0 hL
    have h0Y : 0 < ys.length := by rwa [← hLenZY]
    have hLY : ys.length - 1 < ys.length := by omega
    have hIdxEq : zs.length - 1 = ys.length - 1 := by rw [hLenZY]
    refine ⟨?_, ?_⟩
    · dsimp only [zs]
      rw [List.getElem_map, (hEndsY h0Y hLY).1, hψ_ends.1]
    · have hGet : zs[zs.length - 1]'hL = ψ (ys[ys.length - 1]'hLY) := by
        simp only [zs, List.getElem_map, hIdxEq]
      rw [hGet, (hEndsY h0Y hLY).2, hψ_ends.2]

  have hMonoY : ∀ (k : ℕ) (hk : k + 1 < ys.length),
      ys[k]'(Nat.lt_of_succ_lt hk) < ys[k + 1]'hk :=
    fun k hk => hStrictY k (k + 1) hk (Nat.lt_succ_self k)

  have hMonoZ : ∀ (k : ℕ) (hk : k + 1 < zs.length),
      zs[k]'(Nat.lt_of_succ_lt hk) < zs[k + 1]'hk := by
    intro k hk
    have hkY : k + 1 < ys.length := by rwa [← hLenZY]
    have hkY0 : k < ys.length := Nat.lt_of_succ_lt hkY
    dsimp only [zs]
    rw [List.getElem_map, List.getElem_map]
    exact hStrictMono_ψ (hKnots_I₁ _ (List.getElem_mem hkY0))
      (hKnots_I₁ _ (List.getElem_mem hkY)) (hMonoY k hkY)

  have hQuad_in_ys : ∀ T_L ∈ domTris, ∀ H_L ∈ cells, ∀ T_R ∈ domTris, ∀ H_R ∈ cells,
      (J T_L H_L T_R H_R).Nonempty →
      sInf (J T_L H_L T_R H_R) ∈ ys ∧ sSup (J T_L H_L T_R H_R) ∈ ys := by
    intro T_L hTL H_L hHL T_R hTR H_R hHR hNe
    have hSub : ∀ u ∈ quadKnots T_L H_L T_R H_R, u ∈ ys := by
      intro u hu
      rw [Finset.mem_sort, List.mem_toFinset]
      refine List.mem_append_right _ ?_
      rw [List.mem_flatMap]; refine ⟨T_L, hTL, ?_⟩
      rw [List.mem_flatMap]; refine ⟨H_L, hHL, ?_⟩
      rw [List.mem_flatMap]; refine ⟨T_R, hTR, ?_⟩
      rw [List.mem_flatMap]; exact ⟨H_R, hHR, hu⟩
    dsimp only [quadKnots] at hSub
    simp only [hNe, ↓reduceIte] at hSub
    exact ⟨hSub _ List.mem_cons_self, hSub _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

  have hAff_ψ : ∀ (k : ℕ) (hkY : k + 1 < ys.length) (hkZ : k + 1 < zs.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 →
      ψ ((1 - α) * (ys[k]'(Nat.lt_of_succ_lt hkY)) + α * (ys[k + 1]'hkY)) =
        (1 - α) * (zs[k]'(Nat.lt_of_succ_lt hkZ)) + α * (zs[k + 1]'hkZ) := by
    intro k hkY hkZ α hα
    let hkY0 : k < ys.length := Nat.lt_of_succ_lt hkY
    let u₀ : ℝ := ys[k]'hkY0
    let u₁ : ℝ := ys[k + 1]'hkY
    have hu₀_I₁ : u₀ ∈ I₁ := hKnots_I₁ _ (List.getElem_mem hkY0)
    have hu₁_I₁ : u₁ ∈ I₁ := hKnots_I₁ _ (List.getElem_mem hkY)
    have hu₀₁ : u₀ < u₁ := hMonoY k hkY
    let m : ℝ := (u₀ + u₁) / 2
    have hm_lo : u₀ < m := by dsimp [m]; linarith
    have hm_hi : m < u₁ := by dsimp [m]; linarith
    have hm_I₁ : m ∈ I₁ := ⟨by linarith [hu₀_I₁.1], by linarith [hu₁_I₁.2]⟩
    obtain ⟨T_L, hTL, H_L, hHL, T_R, hTR, H_R, hHR, hmJ⟩ := hCoverJ m hm_I₁
    have hNeJ : (J T_L H_L T_R H_R).Nonempty := ⟨m, hmJ⟩
    obtain ⟨_, _, hJ_eq⟩ := hIccJ T_L hTL H_L T_R hTR H_R hNeJ
    obtain ⟨hInf_ys, hSup_ys⟩ := hQuad_in_ys T_L hTL H_L hHL T_R hTR H_R hHR hNeJ
    obtain ⟨i_lo, hi_lo, hEq_lo⟩ := List.mem_iff_getElem.mp hInf_ys
    obtain ⟨j_hi, hj_hi, hEq_hi⟩ := List.mem_iff_getElem.mp hSup_ys
    have hm_Icc : m ∈ Set.Icc (sInf (J T_L H_L T_R H_R)) (sSup (J T_L H_L T_R H_R)) := by
      rwa [← hJ_eq]
    have hi_le_k : i_lo ≤ k := by
      by_contra hnot
      have hk1_le : k + 1 ≤ i_lo := by omega
      have hu₁_le_a : u₁ ≤ sInf (J T_L H_L T_R H_R) := by
        rw [← hEq_lo]
        exact hMonoY_le (k + 1) i_lo hi_lo hk1_le
      linarith [hm_Icc.1]
    have hk1_le_j : k + 1 ≤ j_hi := by
      by_contra hnot
      have hj_le_k : j_hi ≤ k := by omega
      have hb_le_u₀ : sSup (J T_L H_L T_R H_R) ≤ u₀ := by
        rw [← hEq_hi]
        exact hMonoY_le j_hi k hkY0 hj_le_k
      linarith [hm_Icc.2]
    have ha_le_u₀ : sInf (J T_L H_L T_R H_R) ≤ u₀ := by
      rw [← hEq_lo]
      exact hMonoY_le i_lo k hkY0 hi_le_k
    have hu₁_le_b : u₁ ≤ sSup (J T_L H_L T_R H_R) := by
      rw [← hEq_hi]
      exact hMonoY_le (k + 1) j_hi hj_hi hk1_le_j
    have hSubJ : Set.Icc u₀ u₁ ⊆ J T_L H_L T_R H_R := by
      rw [hJ_eq]
      intro t ht
      exact ⟨le_trans ha_le_u₀ ht.1, le_trans ht.2 hu₁_le_b⟩
    have hu₀_J : u₀ ∈ J T_L H_L T_R H_R := hSubJ ⟨le_rfl, le_of_lt hu₀₁⟩
    have hu₁_J : u₁ ∈ J T_L H_L T_R H_R := hSubJ ⟨le_of_lt hu₀₁, le_rfl⟩

    let y : ℝ := (1 - α) * u₀ + α * u₁
    have h1α : 0 ≤ 1 - α := by linarith [hα.2]
    have hy_u : y ∈ Set.Icc u₀ u₁ :=
      (convex_Icc u₀ u₁) ⟨le_rfl, le_of_lt hu₀₁⟩ ⟨le_of_lt hu₀₁, le_rfl⟩ h1α hα.1 (by ring)
    have hy_J : y ∈ J T_L H_L T_R H_R := hSubJ hy_u

    let z_lin : ℝ := (1 - α) * ψ u₀ + α * ψ u₁
    have hz_lin_I₁ : z_lin ∈ I₁ :=
      (convex_Icc (-1 : ℝ) 1) (hψ_mem u₀) (hψ_mem u₁) h1α hα.1 (by ring)
    have hz_lin_IL : z_lin ∈ I_L T_L H_L :=
      (hClosedConvIL T_L hTL H_L).2 hu₀_J.2.1 hu₁_J.2.1 h1α hα.1 (by ring)

    obtain ⟨B_L, hEqBL⟩ := hAffΦ T_L hTL
    obtain ⟨A_L, hEqAL⟩ := hAffF H_L hHL
    obtain ⟨B_R, hEqBR⟩ := hAffΦ T_R hTR
    obtain ⟨A_R, hEqAR⟩ := hAffF H_R hHR
    let C_L : ℝ →ᵃ[ℝ] (Fin V.n → ℝ) := A_L.comp (mk0Aff.comp (B_L.comp embLAff))
    let C_R : ℝ →ᵃ[ℝ] (Fin V.n → ℝ) := A_R.comp (mk0Aff.comp (B_R.comp embRAff))

    have hgL_eq_CL : ∀ z ∈ I_L T_L H_L, g_L z = C_L z := by
      intro z hz
      change F (mk0 (Φ (embL z))) = A_L (mk0 (B_L (embL z)))
      rw [hEqAL hz.2, hEqBL hz.1]
    have hgR_eq_CR : ∀ t ∈ I_R T_R H_R, g_R (σ_ori * t) = C_R t := by
      intro t ht
      change F (mk0 (Φ (embR (σ_ori * t)))) = A_R (mk0 (B_R (embR (σ_ori * t))))
      rw [hEqAR ht.2, hEqBR ht.1]

    have hz_lm : z_lin = AffineMap.lineMap (ψ u₀) (ψ u₁) α :=
      (AffineMap.lineMap_apply_ring (ψ u₀) (ψ u₁) α).symm
    have hy_lm : y = AffineMap.lineMap u₀ u₁ α :=
      (AffineMap.lineMap_apply_ring u₀ u₁ α).symm

    have hEq_gL : g_L (ψ y) = g_L z_lin := by
      calc g_L (ψ y)
          = g_R (σ_ori * y) := hPair_ψ y hy_J.1
        _ = C_R y := hgR_eq_CR y hy_J.2.2
        _ = C_R (AffineMap.lineMap u₀ u₁ α) := by rw [hy_lm]
        _ = AffineMap.lineMap (C_R u₀) (C_R u₁) α := C_R.apply_lineMap u₀ u₁ α
        _ = AffineMap.lineMap (g_R (σ_ori * u₀)) (g_R (σ_ori * u₁)) α := by
            rw [← hgR_eq_CR u₀ hu₀_J.2.2, ← hgR_eq_CR u₁ hu₁_J.2.2]
        _ = AffineMap.lineMap (g_L (ψ u₀)) (g_L (ψ u₁)) α := by
            rw [← hPair_ψ u₀ hu₀_I₁, ← hPair_ψ u₁ hu₁_I₁]
        _ = AffineMap.lineMap (C_L (ψ u₀)) (C_L (ψ u₁)) α := by
            rw [hgL_eq_CL (ψ u₀) hu₀_J.2.1, hgL_eq_CL (ψ u₁) hu₁_J.2.1]
        _ = C_L (AffineMap.lineMap (ψ u₀) (ψ u₁) α) := (C_L.apply_lineMap (ψ u₀) (ψ u₁) α).symm
        _ = C_L z_lin := by rw [← hz_lm]
        _ = g_L z_lin := (hgL_eq_CL z_lin hz_lin_IL).symm

    have hψ_eq_zlin : ψ y = z_lin := hInjL (hψ_mem y) hz_lin_I₁ hEq_gL
    have hzk0 : zs[k]'(Nat.lt_of_succ_lt hkZ) = ψ u₀ := by
      dsimp only [zs, u₀]
      exact List.getElem_map _
    have hzk1 : zs[k + 1]'hkZ = ψ u₁ := by
      dsimp only [zs, u₁]
      exact List.getElem_map _
    rw [hzk0, hzk1]
    exact hψ_eq_zlin

  exact ⟨σ_ori, ys, zs, ψ, hσ_ori, hLenY2, hLenZY, hEndsY, hEndsZ,
    hMonoY, hMonoZ, hAff_ψ, hPair_ψ⟩


theorem pyab_wrap_y_shear_bdry_fix : ∀ (hClip : CommonTriRefinementProp) (ψ : ℝ → ℝ) (Ψ₀ Ψ₀_inv : ℝ × ℝ → ℝ × ℝ),
      IsOrientPreservingSq2PLHomeo Ψ₀ Ψ₀_inv →
      (∀ p ∈ closedSquare2 1, (Ψ₀ p).1 = p.1 ∧ (Ψ₀_inv p).1 = p.1) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        Ψ₀ (-1 / 2, y) = (-1 / 2, ψ y) ∧ Ψ₀ (1 / 2, y) = (1 / 2, y)) →
      ∃ (Ψ_y Ψ_y_inv : ℝ × ℝ → ℝ × ℝ),
        IsOrientPreservingSq2PLHomeo Ψ_y Ψ_y_inv ∧
        (∀ p ∈ closedSquare2 1, (Ψ_y p).1 = p.1 ∧ (Ψ_y_inv p).1 = p.1) ∧
        (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → Ψ_y p = p) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          Ψ_y (-1 / 2, y) = (-1 / 2, ψ y) ∧ Ψ_y (1 / 2, y) = (1 / 2, y)) :=
by
  classical
  intro hClip ψ Ψ₀ Ψ₀_inv hPL₀ hFst₀ hSeam₀
  obtain ⟨hCont₀, hContInv₀, hMaps₀, hMapsInv₀, hLeft₀, hRight₀, hBdryIff₀,
      ⟨domTris₀, hSqDom₀, hAffDom₀⟩, ⟨tgtTris₀, hSqTgt₀, hAffTgt₀⟩, _⟩ := hPL₀
  let slabSet : ℝ → ℝ → Set (ℝ × ℝ) := fun a b =>
    {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ |p.2| ≤ 1}
  let S_L : Set (ℝ × ℝ) := slabSet (-1) (-1 / 2)
  let S_M : Set (ℝ × ℝ) := slabSet (-1 / 2) (1 / 2)
  let S_R : Set (ℝ × ℝ) := slabSet (1 / 2) 1
  let foldPt : ℝ × ℝ → ℝ × ℝ := fun p => (-2 * p.1 - 3 / 2, p.2)
  let wrapFn : (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) := fun G p =>
    if p.1 ≤ -1 / 2 then (p.1, (G (foldPt p)).2)
    else if p.1 ≤ 1 / 2 then G p
    else p
  let Ψ_y : ℝ × ℝ → ℝ × ℝ := wrapFn Ψ₀
  let Ψ_y_inv : ℝ × ℝ → ℝ × ℝ := wrapFn Ψ₀_inv

  have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
      a ≤ α * c + β * d := by
    intro α β a c d hα hβ hαβ hc hd
    calc a = (α + β) * a := by rw [hαβ, one_mul]
      _ = α * a + β * a := by ring
      _ ≤ α * c + β * d :=
        add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
  have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
      α * c + β * d ≤ b := by
    intro α β b c d hα hβ hαβ hc hd
    calc α * c + β * d
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]

  
  have hClosedSlab : ∀ a b : ℝ, IsClosed (slabSet a b) := fun a b =>
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  have hConvSlab : ∀ a b : ℝ, Convex ℝ (slabSet a b) := by
    intro a b p hp q hq α β hα hβ hαβ
    rcases abs_le.mp hp.2.2 with ⟨hp2a, hp2b⟩
    rcases abs_le.mp hq.2.2 with ⟨hq2a, hq2b⟩
    exact ⟨hConvLo hα hβ hαβ hp.1 hq.1, hConvHi hα hβ hαβ hp.2.1 hq.2.1,
      abs_le.mpr ⟨hConvLo hα hβ hαβ hp2a hq2a, hConvHi hα hβ hαβ hp2b hq2b⟩⟩
  have hSlabSubSq : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → slabSet a b ⊆ closedSquare2 1 := by
    intro a b ha hb p hp
    exact ⟨abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩, hp.2.2⟩
  have hSqEqSlab : closedSquare2 1 = slabSet (-1) 1 := by
    ext p
    simp only [closedSquare2, slabSet, Set.mem_ofPred_eq, abs_le]
    tauto
  have hSqEqUnion : closedSquare2 1 = (S_L ∪ S_M) ∪ S_R := by
    ext p
    simp only [closedSquare2, S_L, S_M, S_R, slabSet, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp1 with ⟨hlo, hhi⟩
      by_cases hL : p.1 ≤ -1 / 2
      · exact Or.inl (Or.inl ⟨hlo, hL, hp2⟩)
      · by_cases hM : p.1 ≤ 1 / 2
        · exact Or.inl (Or.inr ⟨by linarith, hM, hp2⟩)
        · exact Or.inr ⟨by linarith, hhi, hp2⟩
    · rintro ((hp | hp) | hp) <;>
        exact ⟨abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩, hp.2.2⟩
  have hContFold : Continuous foldPt :=
    ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
  have hFoldMaps : Set.MapsTo foldPt S_L S_M := by
    intro p hp
    exact ⟨by dsimp [foldPt]; linarith [hp.2.1], by dsimp [foldPt]; linarith [hp.1], hp.2.2⟩

  
  have hAbsSnd₀ : ∀ (s : ℝ), |s| = 1 → ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |(Ψ₀ (t, s)).2| = 1 := by
    intro s hs t ht
    have ht_half : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hts_sq : (t, s) ∈ closedSquare2 1 := ⟨by linarith, by linarith⟩
    have hmax_in : max (|t|) (|s|) = 1 := by
      rw [hs, max_eq_right (by linarith)]
    have hmax_out : max (|(Ψ₀ (t, s)).1|) (|(Ψ₀ (t, s)).2|) = 1 :=
      (hBdryIff₀ (t, s) hts_sq).mpr hmax_in
    rw [(hFst₀ (t, s) hts_sq).1] at hmax_out
    rcases max_choice (|t|) (|(Ψ₀ (t, s)).2|) with h1 | h2
    · rw [h1] at hmax_out; linarith
    · rw [h2] at hmax_out; exact hmax_out

  have hTopBot₀ : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      Ψ₀ (x, 1) = (x, 1) ∧ Ψ₀ (x, -1) = (x, -1) := by
    intro x hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    constructor
    · let g₁ : ℝ → ℝ := fun t => (Ψ₀ (t, 1)).2
      have hCont_g₁ : ContinuousOn g₁ (Set.Icc x (1 / 2)) :=
        continuous_snd.comp_continuousOn
          (hCont₀.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨abs_le.mpr ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩, by norm_num⟩))
      have hg₁_half : g₁ (1 / 2) = 1 := congrArg Prod.snd (hSeam₀ 1 ⟨by norm_num, le_rfl⟩).2
      have hg₁_x : g₁ x = 1 := by
        have habs_x : |g₁ x| = 1 := hAbsSnd₀ 1 (by norm_num) x hx
        rcases eq_or_eq_neg_of_abs_eq habs_x with hpos | hneg
        · exact hpos
        · exfalso
          have h0_mem : (0 : ℝ) ∈ Set.Icc (g₁ x) (g₁ (1 / 2)) := by
            rw [hneg, hg₁_half]; norm_num
          rcases intermediate_value_Icc hx.2 hCont_g₁ h0_mem with ⟨w, hw, hw0⟩
          have hw_abs : |g₁ w| = 1 :=
            hAbsSnd₀ 1 (by norm_num) w ⟨by linarith [hx.1, hw.1], hw.2⟩
          rw [hw0] at hw_abs; norm_num at hw_abs
      exact Prod.ext ((hFst₀ (x, 1) ⟨hx_abs, by norm_num⟩).1) hg₁_x
    · let g₂ : ℝ → ℝ := fun t => (Ψ₀ (t, -1)).2
      have hCont_g₂ : ContinuousOn g₂ (Set.Icc x (1 / 2)) :=
        continuous_snd.comp_continuousOn
          (hCont₀.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨abs_le.mpr ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩, by norm_num⟩))
      have hg₂_half : g₂ (1 / 2) = -1 := congrArg Prod.snd (hSeam₀ (-1) ⟨le_rfl, by norm_num⟩).2
      have hg₂_x : g₂ x = -1 := by
        have habs_x : |g₂ x| = 1 := hAbsSnd₀ (-1) (by norm_num) x hx
        rcases eq_or_eq_neg_of_abs_eq habs_x with hpos | hneg
        · exfalso
          have h0_mem : (0 : ℝ) ∈ Set.Icc (g₂ (1 / 2)) (g₂ x) := by
            rw [hg₂_half, hpos]; norm_num
          rcases intermediate_value_Icc' hx.2 hCont_g₂ h0_mem with ⟨w, hw, hw0⟩
          have hw_abs : |g₂ w| = 1 :=
            hAbsSnd₀ (-1) (by norm_num) w ⟨by linarith [hx.1, hw.1], hw.2⟩
          rw [hw0] at hw_abs; norm_num at hw_abs
        · exact hneg
      exact Prod.ext ((hFst₀ (x, -1) ⟨hx_abs, by norm_num⟩).1) hg₂_x

  
  have hSeamG_Ψ₀ : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (Ψ₀ (-1 / 2, y)).1 = -1 / 2 ∧ Ψ₀ (1 / 2, y) = (1 / 2, y) :=
    fun y hy => ⟨congrArg Prod.fst (hSeam₀ y hy).1, (hSeam₀ y hy).2⟩

  have hSeamG_Ψ₀_inv : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (Ψ₀_inv (-1 / 2, y)).1 = -1 / 2 ∧ Ψ₀_inv (1 / 2, y) = (1 / 2, y) := by
    intro y hy
    have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    refine ⟨(hFst₀ (-1 / 2, y) ⟨by norm_num, hy_abs⟩).2, ?_⟩
    have hL := hLeft₀ (1 / 2, y) ⟨by norm_num, hy_abs⟩
    rwa [(hSeam₀ y hy).2] at hL

  have hWrapSlabs : ∀ (G : ℝ × ℝ → ℝ × ℝ),
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (G (-1 / 2, y)).1 = -1 / 2 ∧ G (1 / 2, y) = (1 / 2, y)) →
      Set.EqOn (wrapFn G) (fun p => (p.1, (G (foldPt p)).2)) S_L ∧
      Set.EqOn (wrapFn G) G S_M ∧
      Set.EqOn (wrapFn G) id S_R := by
    intro G hSG
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      dsimp only [wrapFn]
      simp only [hp.2.1, ↓reduceIte]
    · intro p hp
      dsimp only [wrapFn]
      by_cases h1 : p.1 ≤ -1 / 2
      · simp only [h1, ↓reduceIte]
        have hp1 : p.1 = -1 / 2 := le_antisymm h1 hp.1
        have hp_eq : p = (-1 / 2, p.2) := Prod.ext hp1 rfl
        have hfp : foldPt p = (-1 / 2, p.2) := by
          ext <;> dsimp [foldPt]; linarith
        rw [hfp, hp_eq]
        exact Prod.ext (hSG p.2 (abs_le.mp hp.2.2)).1.symm rfl
      · simp only [h1, hp.2.1, ↓reduceIte]
    · intro p hp
      dsimp only [wrapFn]
      have hnot1 : ¬ (p.1 ≤ -1 / 2) := by linarith [hp.1]
      simp only [hnot1, ↓reduceIte]
      by_cases h2 : p.1 ≤ 1 / 2
      · simp only [h2, ↓reduceIte]
        have hp1 : p.1 = 1 / 2 := le_antisymm h2 hp.1
        have hp_eq : p = (1 / 2, p.2) := Prod.ext hp1 rfl
        rw [hp_eq]
        exact (hSG p.2 (abs_le.mp hp.2.2)).2
      · simp only [h2, ↓reduceIte]; rfl

  have hWrapCont : ∀ (G : ℝ × ℝ → ℝ × ℝ),
      ContinuousOn G (closedSquare2 1) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (G (-1 / 2, y)).1 = -1 / 2 ∧ G (1 / 2, y) = (1 / 2, y)) →
      ContinuousOn (wrapFn G) (closedSquare2 1) := by
    intro G hCG hSG
    obtain ⟨hEqL, hEqM, hEqR⟩ := hWrapSlabs G hSG
    have hSM_sq : S_M ⊆ closedSquare2 1 := hSlabSubSq (by norm_num) (by norm_num)
    have hContL : ContinuousOn (wrapFn G) S_L :=
      (continuousOn_fst.prodMk
        (continuous_snd.comp_continuousOn
          (hCG.comp hContFold.continuousOn (hFoldMaps.mono_right hSM_sq)))).congr hEqL
    have hContM : ContinuousOn (wrapFn G) S_M := (hCG.mono hSM_sq).congr hEqM
    have hContR : ContinuousOn (wrapFn G) S_R := continuousOn_id.congr hEqR
    rw [hSqEqUnion]
    exact (hContL.union_of_isClosed hContM (hClosedSlab _ _) (hClosedSlab _ _)).union_of_isClosed
      hContR ((hClosedSlab _ _).union (hClosedSlab _ _)) (hClosedSlab _ _)

  have hWrapMapsAndFst : ∀ (G : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo G (closedSquare2 1) (closedSquare2 1) →
      (∀ p ∈ closedSquare2 1, (G p).1 = p.1) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (G (-1 / 2, y)).1 = -1 / 2 ∧ G (1 / 2, y) = (1 / 2, y)) →
      (∀ p ∈ closedSquare2 1, (wrapFn G p).1 = p.1) ∧
      Set.MapsTo (wrapFn G) S_L S_L ∧
      Set.MapsTo (wrapFn G) S_M S_M ∧
      Set.MapsTo (wrapFn G) S_R S_R ∧
      Set.MapsTo (wrapFn G) (closedSquare2 1) (closedSquare2 1) := by
    intro G hMG hFG hSG
    obtain ⟨hEqL, hEqM, hEqR⟩ := hWrapSlabs G hSG
    have hSM_sq : S_M ⊆ closedSquare2 1 := hSlabSubSq (by norm_num) (by norm_num)
    have hFstG' : ∀ p ∈ closedSquare2 1, (wrapFn G p).1 = p.1 := by
      intro p hp
      dsimp only [wrapFn]
      split_ifs
      · rfl
      · exact hFG p hp
      · rfl
    have hML : Set.MapsTo (wrapFn G) S_L S_L := by
      intro p hp
      rw [hEqL hp]
      have hfp_sq : foldPt p ∈ closedSquare2 1 := hSM_sq (hFoldMaps hp)
      exact ⟨hp.1, hp.2.1, (hMG hfp_sq).2⟩
    have hMM : Set.MapsTo (wrapFn G) S_M S_M := by
      intro p hp
      rw [hEqM hp]
      have hp_sq : p ∈ closedSquare2 1 := hSM_sq hp
      refine ⟨?_, ?_, (hMG hp_sq).2⟩
      · rw [hFG p hp_sq]; exact hp.1
      · rw [hFG p hp_sq]; exact hp.2.1
    have hMR : Set.MapsTo (wrapFn G) S_R S_R := by
      intro p hp; rw [hEqR hp]; exact hp
    refine ⟨hFstG', hML, hMM, hMR, ?_⟩
    intro p hp
    rw [hSqEqUnion] at hp ⊢
    rcases hp with (hpL | hpM) | hpR
    · exact Or.inl (Or.inl (hML hpL))
    · exact Or.inl (Or.inr (hMM hpM))
    · exact Or.inr (hMR hpR)

  have hWrapInv : ∀ (G₁ G₂ : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo G₁ (closedSquare2 1) (closedSquare2 1) →
      (∀ p ∈ closedSquare2 1, (G₁ p).1 = p.1) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (G₁ (-1 / 2, y)).1 = -1 / 2 ∧ G₁ (1 / 2, y) = (1 / 2, y)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (G₂ (-1 / 2, y)).1 = -1 / 2 ∧ G₂ (1 / 2, y) = (1 / 2, y)) →
      (∀ p ∈ closedSquare2 1, G₂ (G₁ p) = p) →
      ∀ p ∈ closedSquare2 1, wrapFn G₂ (wrapFn G₁ p) = p := by
    intro G₁ G₂ hMG₁ hFG₁ hSG₁ hSG₂ hInv p hp
    obtain ⟨hEqL₁, hEqM₁, hEqR₁⟩ := hWrapSlabs G₁ hSG₁
    obtain ⟨hEqL₂, hEqM₂, hEqR₂⟩ := hWrapSlabs G₂ hSG₂
    obtain ⟨_, hML₁, hMM₁, hMR₁, _⟩ := hWrapMapsAndFst G₁ hMG₁ hFG₁ hSG₁
    have hSM_sq : S_M ⊆ closedSquare2 1 := hSlabSubSq (by norm_num) (by norm_num)
    rw [hSqEqUnion] at hp
    rcases hp with (hpL | hpM) | hpR
    · have hwL : wrapFn G₁ p ∈ S_L := hML₁ hpL
      rw [hEqL₂ hwL, hEqL₁ hpL]
      dsimp only
      have hfp_sq : foldPt p ∈ closedSquare2 1 := hSM_sq (hFoldMaps hpL)
      have hfp_eq : foldPt (p.1, (G₁ (foldPt p)).2) = G₁ (foldPt p) := by
        refine Prod.ext ?_ rfl
        change (foldPt p).1 = (G₁ (foldPt p)).1
        exact (hFG₁ (foldPt p) hfp_sq).symm
      rw [hfp_eq, hInv (foldPt p) hfp_sq]
    · rw [hEqM₂ (hMM₁ hpM), hEqM₁ hpM]
      exact hInv p (hSM_sq hpM)
    · rw [hEqR₂ (hMR₁ hpR), hEqR₁ hpR]
      rfl

  obtain ⟨hFst_fwd, _, _, _, hMaps⟩ := hWrapMapsAndFst Ψ₀ hMaps₀ (fun p hp => (hFst₀ p hp).1) hSeamG_Ψ₀
  obtain ⟨hFst_inv, _, _, _, hMapsInv⟩ :=
    hWrapMapsAndFst Ψ₀_inv hMapsInv₀ (fun p hp => (hFst₀ p hp).2) hSeamG_Ψ₀_inv
  have hCont : ContinuousOn Ψ_y (closedSquare2 1) := hWrapCont Ψ₀ hCont₀ hSeamG_Ψ₀
  have hContInv : ContinuousOn Ψ_y_inv (closedSquare2 1) := hWrapCont Ψ₀_inv hContInv₀ hSeamG_Ψ₀_inv
  have hLeft : ∀ p ∈ closedSquare2 1, Ψ_y_inv (Ψ_y p) = p :=
    hWrapInv Ψ₀ Ψ₀_inv hMaps₀ (fun p hp => (hFst₀ p hp).1) hSeamG_Ψ₀ hSeamG_Ψ₀_inv hLeft₀
  have hRight : ∀ q ∈ closedSquare2 1, Ψ_y (Ψ_y_inv q) = q :=
    hWrapInv Ψ₀_inv Ψ₀ hMapsInv₀ (fun p hp => (hFst₀ p hp).2) hSeamG_Ψ₀_inv hSeamG_Ψ₀ hRight₀

  
  obtain ⟨hEqL_y, hEqM_y, hEqR_y⟩ := hWrapSlabs Ψ₀ hSeamG_Ψ₀

  have hSeam : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Ψ_y (-1 / 2, y) = (-1 / 2, ψ y) ∧ Ψ_y (1 / 2, y) = (1 / 2, y) := by
    intro y hy
    have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    constructor
    · change wrapFn Ψ₀ (-1 / 2, y) = (-1 / 2, ψ y)
      rw [hEqL_y ⟨by norm_num, le_rfl, hy_abs⟩]
      dsimp only
      have hfp : foldPt (-1 / 2, y) = (-1 / 2, y) := by ext <;> dsimp [foldPt]; ring
      rw [hfp, (hSeam₀ y hy).1]
    · change wrapFn Ψ₀ (1 / 2, y) = (1 / 2, y)
      exact hEqR_y ⟨le_rfl, by norm_num, hy_abs⟩

  have hFixBdry : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → Ψ_y p = p := by
    intro p hp hmax
    have hy_icc : p.2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hp.2
    rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
    · rw [hm1] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with hp1_pos | hp1_neg
      · have hpR : p ∈ S_R := ⟨by linarith, by linarith, hp.2⟩
        exact hEqR_y hpR
      · have hpL : p ∈ S_L := ⟨by linarith, by linarith, hp.2⟩
        change wrapFn Ψ₀ p = p
        rw [hEqL_y hpL]
        dsimp only
        have hfp : foldPt p = (1 / 2, p.2) := by
          ext <;> dsimp [foldPt]; linarith
        rw [hfp, (hSeam₀ p.2 hy_icc).2]
    · rw [hm2] at hmax
      have hp_u := hp
      rw [hSqEqUnion] at hp_u
      rcases hp_u with (hpL | hpM) | hpR
      · change wrapFn Ψ₀ p = p
        rw [hEqL_y hpL]
        dsimp only
        have hfpM : foldPt p ∈ S_M := hFoldMaps hpL
        have hu_icc : (foldPt p).1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hfpM.1, hfpM.2.1⟩
        rcases eq_or_eq_neg_of_abs_eq hmax with hp2_pos | hp2_neg
        · have htop := (hTopBot₀ (foldPt p).1 hu_icc).1
          have hfp_eq : foldPt p = ((foldPt p).1, 1) := Prod.ext rfl hp2_pos
          rw [hfp_eq, htop]
          exact Prod.ext rfl hp2_pos.symm
        · have hbot := (hTopBot₀ (foldPt p).1 hu_icc).2
          have hfp_eq : foldPt p = ((foldPt p).1, -1) := Prod.ext rfl hp2_neg
          rw [hfp_eq, hbot]
          exact Prod.ext rfl hp2_neg.symm
      · change wrapFn Ψ₀ p = p
        rw [hEqM_y hpM]
        rcases eq_or_eq_neg_of_abs_eq hmax with hp2_pos | hp2_neg
        · rw [show p = (p.1, 1) from Prod.ext rfl hp2_pos]
          exact (hTopBot₀ p.1 ⟨hpM.1, hpM.2.1⟩).1
        · rw [show p = (p.1, -1) from Prod.ext rfl hp2_neg]
          exact (hTopBot₀ p.1 ⟨hpM.1, hpM.2.1⟩).2
      · exact hEqR_y hpR

  have hBdryIff : ∀ p ∈ closedSquare2 1,
      max (|(Ψ_y p).1|) (|(Ψ_y p).2|) = 1 ↔ max (|p.1|) (|p.2|) = 1 := by
    intro p hp
    constructor
    · intro h
      have hFix2 : Ψ_y (Ψ_y p) = Ψ_y p := hFixBdry (Ψ_y p) (hMaps hp) h
      have hEqP : Ψ_y p = p := by
        calc Ψ_y p = Ψ_y_inv (Ψ_y (Ψ_y p)) := (hLeft (Ψ_y p) (hMaps hp)).symm
          _ = Ψ_y_inv (Ψ_y p) := by rw [hFix2]
          _ = p := hLeft p hp
      rwa [hEqP] at h
    · intro h
      rw [hFixBdry p hp h]
      exact h

  have hPerimBdry : ∀ s : ℝ,
      sqPerimParam 1 s ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    unfold sqPerimParam
    have hnot_le : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hnot_le, ↓reduceIte]
    let u : ℝ := s - 8 * 1 * (Int.floor (s / (8 * 1)) : ℝ)
    have hu_lo : 0 ≤ u := by
      dsimp [u]; linarith [Int.floor_le (s / (8 * 1))]
    have hu_hi : u < 8 := by
      dsimp [u]; linarith [Int.lt_floor_add_one (s / (8 * 1))]
    change (if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)) ∈ closedSquare2 1 ∧
      max (|(if u < 2 * 1 then ((1 : ℝ), -1 + u)
        else if u < 4 * 1 then (3 * 1 - u, 1)
        else if u < 6 * 1 then (-1, 5 * 1 - u)
        else (-7 * 1 + u, -1)).1|)
        (|(if u < 2 * 1 then ((1 : ℝ), -1 + u)
          else if u < 4 * 1 then (3 * 1 - u, 1)
          else if u < 6 * 1 then (-1, 5 * 1 - u)
          else (-7 * 1 + u, -1)).2|) = 1
    split_ifs with h1 h2 h3
    · have habs : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      dsimp; rw [abs_one, max_eq_left habs]
    · have habs : |3 * 1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨habs, by norm_num⟩, ?_⟩
      dsimp; rw [abs_one, max_eq_right habs]
    · have habs : |5 * 1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      dsimp; rw [abs_neg, abs_one, max_eq_left habs]
    · have habs : |-7 * 1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨habs, by norm_num⟩, ?_⟩
      dsimp; rw [abs_neg, abs_one, max_eq_right habs]

  
  let IsSlabTri : ℝ → ℝ → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Prop :=
    fun a b tris =>
      (∀ T ∈ tris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
      (∀ i j : Fin tris.length, i ≠ j →
        Disjoint (interior (triHull2D tris[i])) (interior (triHull2D tris[j]))) ∧
      slabSet a b = {p : ℝ × ℝ | ∃ T ∈ tris, p ∈ triHull2D T}

  have hIntSlab : ∀ {a b : ℝ} {S : Set (ℝ × ℝ)},
      S ⊆ {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b} →
      interior S ⊆ {p : ℝ × ℝ | a < p.1 ∧ p.1 < b} := by
    intro a b S hSub p hp
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hq1_mem : (p.1 - ε / 2, p.2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, show p.1 - ε / 2 - p.1 = -(ε / 2) by ring, abs_neg,
          abs_of_pos (by linarith)]
        linarith
      · dsimp; rw [dist_self]; exact hε
    have hq2_mem : (p.1 + ε / 2, p.2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, show p.1 + ε / 2 - p.1 = ε / 2 by ring,
          abs_of_pos (by linarith)]
        linarith
      · dsimp; rw [dist_self]; exact hε
    have h1 := (hSub (interior_subset (hBall hq1_mem))).1
    have h2 := (hSub (interior_subset (hBall hq2_mem))).2
    dsimp at h1 h2
    exact ⟨by linarith, by linarith⟩

  have hAppendSlabTris : ∀ {a m c : ℝ}
      {tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))},
      a ≤ m → m ≤ c →
      IsSlabTri a m tris₁ → IsSlabTri m c tris₂ →
      IsSlabTri a c (tris₁ ++ tris₂) := by
    intro a m c tris₁ tris₂ ham hmc hT₁ hT₂
    have hSub₁ : ∀ T ∈ tris₁, triHull2D T ⊆ {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ m} := by
      intro T hT p hp
      have hp_slab : p ∈ slabSet a m := by rw [hT₁.2.2]; exact ⟨T, hT, hp⟩
      exact ⟨hp_slab.1, hp_slab.2.1⟩
    have hSub₂ : ∀ T ∈ tris₂, triHull2D T ⊆ {p : ℝ × ℝ | m ≤ p.1 ∧ p.1 ≤ c} := by
      intro T hT p hp
      have hp_slab : p ∈ slabSet m c := by rw [hT₂.2.2]; exact ⟨T, hT, hp⟩
      exact ⟨hp_slab.1, hp_slab.2.1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hT₁.1 T h1
      · exact hT₂.1 T h2
    · intro i j hij
      have hi_len : i.val < tris₁.length + tris₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < tris₁.length + tris₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < tris₁.length <;> by_cases hj : j.val < tris₁.length
      · change Disjoint (interior (triHull2D ((tris₁ ++ tris₂)[i.val]'i.isLt)))
          (interior (triHull2D ((tris₁ ++ tris₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hT₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · change Disjoint (interior (triHull2D ((tris₁ ++ tris₂)[i.val]'i.isLt)))
          (interior (triHull2D ((tris₁ ++ tris₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        rw [Set.disjoint_left]
        intro p hp1 hp2
        have hlt1 : p.1 < m := (hIntSlab (hSub₁ _ (List.getElem_mem _)) hp1).2
        have hlt2 : m < p.1 := (hIntSlab (hSub₂ _ (List.getElem_mem _)) hp2).1
        linarith
      · change Disjoint (interior (triHull2D ((tris₁ ++ tris₂)[i.val]'i.isLt)))
          (interior (triHull2D ((tris₁ ++ tris₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        rw [Set.disjoint_left]
        intro p hp1 hp2
        have hlt1 : m < p.1 := (hIntSlab (hSub₂ _ (List.getElem_mem _)) hp1).1
        have hlt2 : p.1 < m := (hIntSlab (hSub₁ _ (List.getElem_mem _)) hp2).2
        linarith
      · change Disjoint (interior (triHull2D ((tris₁ ++ tris₂)[i.val]'i.isLt)))
          (interior (triHull2D ((tris₁ ++ tris₂)[j.val]'j.isLt)))
        have hi2 : i.val - tris₁.length < tris₂.length := by omega
        have hj2 : j.val - tris₁.length < tris₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hT₂.2.1 ⟨i.val - tris₁.length, hi2⟩ ⟨j.val - tris₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - tris₁.length = j.val - tris₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · have hSlabUnion : slabSet a c = slabSet a m ∪ slabSet m c := by
        ext p
        simp only [slabSet, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨ha, hc, hp2⟩
          by_cases hm : p.1 ≤ m
          · exact Or.inl ⟨ha, hm, hp2⟩
          · exact Or.inr ⟨by linarith, hc, hp2⟩
        · rintro (⟨ha, hm, hp2⟩ | ⟨hm, hc, hp2⟩)
          · exact ⟨ha, by linarith, hp2⟩
          · exact ⟨by linarith, hc, hp2⟩
      rw [hSlabUnion, hT₁.2.2, hT₂.2.2]
      ext p
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      constructor
      · rintro (⟨T, h1, hp⟩ | ⟨T, h2, hp⟩)
        · exact ⟨T, Or.inl h1, hp⟩
        · exact ⟨T, Or.inr h2, hp⟩
      · rintro ⟨T, h1 | h2, hp⟩
        · exact Or.inl ⟨T, h1, hp⟩
        · exact Or.inr ⟨T, h2, hp⟩

  have hMemTriHullBary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2 ∈ triHull2D T := by
    intro T w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    have hv₀ : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hv₁ : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hv₂ : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hConvT : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
    by_cases h12 : w₁ + w₂ = 0
    · have hw1_0 : w₁ = 0 := by linarith
      have hw2_0 : w₂ = 0 := by linarith
      have hw0_1 : w₀ = 1 := by linarith
      simpa [hw0_1, hw1_0, hw2_0] using hv₀
    · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      let q := (w₁ / (w₁ + w₂)) • T.2.1 + (w₂ / (w₁ + w₂)) • T.2.2
      have hq : q ∈ triHull2D T :=
        hConvT hv₁ hv₂ (div_nonneg hw₁ (le_of_lt h12_pos)) (div_nonneg hw₂ (le_of_lt h12_pos))
          (by field_simp)
      have hcomb : w₀ • T.1 + (w₁ + w₂) • q ∈ triHull2D T :=
        hConvT hv₀ hq hw₀ (le_of_lt h12_pos) (by linarith)
      have heq : w₀ • T.1 + (w₁ + w₂) • q = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2 := by
        dsimp [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12,
          ← add_assoc]
      rwa [heq] at hcomb

  have hRect2Tris : ∀ (a b : ℝ), a < b →
      IsSlabTri a b [((a, -1), (b, -1), (b, 1)), ((a, -1), (b, 1), (a, 1))] := by
    intro a b hab
    let T₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((a, -1), (b, -1), (b, 1))
    let T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((a, -1), (b, 1), (a, 1))
    have hHalf₁ : triHull2D T₁ ⊆ {p : ℝ × ℝ | (p.2 + 1) * (b - a) ≤ 2 * (p.1 - a)} := by
      refine convexHull_min ?_ ?_
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp [T₁] <;> nlinarith
      · intro p hp q hq α β hα hβ hαβ
        dsimp at hp hq ⊢
        have h1 : α * ((p.2 + 1) * (b - a)) ≤ α * (2 * (p.1 - a)) :=
          mul_le_mul_of_nonneg_left hp hα
        have h2 : β * ((q.2 + 1) * (b - a)) ≤ β * (2 * (q.1 - a)) :=
          mul_le_mul_of_nonneg_left hq hβ
        calc (α * p.2 + β * q.2 + 1) * (b - a)
            = (α * p.2 + β * q.2 + (α + β)) * (b - a) := by rw [hαβ]
          _ = α * ((p.2 + 1) * (b - a)) + β * ((q.2 + 1) * (b - a)) := by ring
          _ ≤ α * (2 * (p.1 - a)) + β * (2 * (q.1 - a)) := add_le_add h1 h2
          _ = 2 * (α * p.1 + β * q.1 - (α + β) * a) := by ring
          _ = 2 * (α * p.1 + β * q.1 - a) := by rw [hαβ, one_mul]
    have hHalf₂ : triHull2D T₂ ⊆ {p : ℝ × ℝ | 2 * (p.1 - a) ≤ (p.2 + 1) * (b - a)} := by
      refine convexHull_min ?_ ?_
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp [T₂] <;> nlinarith
      · intro p hp q hq α β hα hβ hαβ
        dsimp at hp hq ⊢
        have h1 : α * (2 * (p.1 - a)) ≤ α * ((p.2 + 1) * (b - a)) :=
          mul_le_mul_of_nonneg_left hp hα
        have h2 : β * (2 * (q.1 - a)) ≤ β * ((q.2 + 1) * (b - a)) :=
          mul_le_mul_of_nonneg_left hq hβ
        calc 2 * (α * p.1 + β * q.1 - a)
            = 2 * (α * p.1 + β * q.1 - (α + β) * a) := by rw [hαβ, one_mul]
          _ = α * (2 * (p.1 - a)) + β * (2 * (q.1 - a)) := by ring
          _ ≤ α * ((p.2 + 1) * (b - a)) + β * ((q.2 + 1) * (b - a)) := add_le_add h1 h2
          _ = (α * p.2 + β * q.2 + (α + β)) * (b - a) := by ring
          _ = (α * p.2 + β * q.2 + 1) * (b - a) := by rw [hαβ]
    have hDisj12 : Disjoint (interior (triHull2D T₁)) (interior (triHull2D T₂)) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp1
      have hq_mem : (p.1, p.2 + ε / 2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨by dsimp; rw [dist_self]; exact hε, ?_⟩
        rw [Real.dist_eq, show p.2 + ε / 2 - p.2 = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hle1 : (p.2 + ε / 2 + 1) * (b - a) ≤ 2 * (p.1 - a) :=
        hHalf₁ (interior_subset (hBall hq_mem))
      have hle2 : 2 * (p.1 - a) ≤ (p.2 + 1) * (b - a) := hHalf₂ (interior_subset hp2)
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> (dsimp [det2D]; linarith)
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hDisj12
      · exact hDisj12.symm
      · exact absurd rfl hij
    · refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        rcases abs_le.mp hp.2.2 with ⟨hy_lo, hy_hi⟩
        have hba_pos : 0 < b - a := by linarith
        have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
        let u : ℝ := (p.1 - a) / (b - a)
        let v : ℝ := (p.2 + 1) / 2
        have hu0 : 0 ≤ u := div_nonneg (by linarith [hp.1]) (le_of_lt hba_pos)
        have hu1 : u ≤ 1 := (div_le_one hba_pos).mpr (by linarith [hp.2.1])
        have hv0 : 0 ≤ v := by dsimp [v]; linarith
        have hv1 : v ≤ 1 := by dsimp [v]; linarith
        rcases le_total v u with hvu | huv
        · refine ⟨T₁, by simp [T₁], ?_⟩
          have hp_eq : (1 - u) • T₁.1 + (u - v) • T₁.2.1 + v • T₁.2.2 = p := by
            ext <;> dsimp [T₁, u, v]
            · field_simp; ring
            · ring
          rw [← hp_eq]
          exact hMemTriHullBary T₁ (1 - u) (u - v) v (by linarith) (by linarith) hv0 (by ring)
        · refine ⟨T₂, by simp [T₂], ?_⟩
          have hp_eq : (1 - v) • T₂.1 + u • T₂.2.1 + (v - u) • T₂.2.2 = p := by
            ext <;> dsimp [T₂, u, v]
            · field_simp; ring
            · ring
          rw [← hp_eq]
          exact hMemTriHullBary T₂ (1 - v) u (v - u) (by linarith) hu0 (by linarith) (by ring)
      · rintro p ⟨T, hT, hp⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · refine convexHull_min ?_ (hConvSlab a b) hp
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl <;>
            exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; norm_num⟩
        · refine convexHull_min ?_ (hConvSlab a b) hp
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl <;>
            exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; norm_num⟩

  let sixL : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    [((-1, -1), (-1 / 2, -1), (-1 / 2, 1)),
     ((-1, -1), (-1 / 2, 1), (-1, 1))]
  let sixM : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    [((-1 / 2, -1), (1 / 2, -1), (1 / 2, 1)),
     ((-1 / 2, -1), (1 / 2, 1), (-1 / 2, 1))]
  let rightTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    [((1 / 2, -1), (1, -1), (1, 1)),
     ((1 / 2, -1), (1, 1), (1 / 2, 1))]
  let sixSlabTris := (sixL ++ sixM) ++ rightTris

  have hSlabSixL : IsSlabTri (-1) (-1 / 2) sixL := hRect2Tris (-1) (-1 / 2) (by norm_num)
  have hSlabSixM : IsSlabTri (-1 / 2) (1 / 2) sixM := hRect2Tris (-1 / 2) (1 / 2) (by norm_num)
  have hSlabRight : IsSlabTri (1 / 2) 1 rightTris := hRect2Tris (1 / 2) 1 (by norm_num)
  have hSlabSix : IsSlabTri (-1) 1 sixSlabTris :=
    hAppendSlabTris (by norm_num) (by norm_num)
      (hAppendSlabTris (by norm_num) (by norm_num) hSlabSixL hSlabSixM) hSlabRight

  have hCovEq : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      {p : ℝ × ℝ | ∃ T ∈ L, p ∈ triHull2D T} = ⋃ T ∈ L, triHull2D T := by
    intro L; ext p; simp

  let foldAff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := pcr_mkAff2D (-2) 0 0 1 (-3 / 2) 0
  let unfoldAff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := pcr_mkAff2D (-1 / 2) 0 0 1 (-3 / 4) 0
  have hFoldAff_eq : ∀ p : ℝ × ℝ, foldAff p = foldPt p := by
    intro p; ext <;> dsimp [foldAff, foldPt, pcr_mkAff2D, pcr_mkLin2D] <;> ring
  have hUnfoldFold : ∀ p : ℝ × ℝ, unfoldAff (foldAff p) = p := by
    intro p; ext <;> dsimp [foldAff, unfoldAff, pcr_mkAff2D, pcr_mkLin2D] <;> ring
  have hFoldUnfold : ∀ q : ℝ × ℝ, foldAff (unfoldAff q) = q := by
    intro q; ext <;> dsimp [foldAff, unfoldAff, pcr_mkAff2D, pcr_mkLin2D] <;> ring
  let unfoldHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := unfoldAff
    invFun := foldAff
    left_inv := hFoldUnfold
    right_inv := hUnfoldFold
    continuous_toFun := unfoldAff.continuous_of_finiteDimensional
    continuous_invFun := foldAff.continuous_of_finiteDimensional
  }
  let flipUnfoldTri : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun τ => (unfoldAff τ.1, unfoldAff τ.2.2, unfoldAff τ.2.1)

  have hFlipProps : ∀ τ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D ((flipUnfoldTri τ).2.1 - (flipUnfoldTri τ).1)
            ((flipUnfoldTri τ).2.2 - (flipUnfoldTri τ).1) =
        (1 / 2) * det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) ∧
      triHull2D (flipUnfoldTri τ) = unfoldAff '' triHull2D τ ∧
      interior (triHull2D (flipUnfoldTri τ)) = unfoldAff '' interior (triHull2D τ) := by
    intro τ
    have hDetEq :
        det2D ((flipUnfoldTri τ).2.1 - (flipUnfoldTri τ).1)
              ((flipUnfoldTri τ).2.2 - (flipUnfoldTri τ).1) =
          (1 / 2) * det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) := by
      dsimp [flipUnfoldTri, unfoldAff, pcr_mkAff2D, pcr_mkLin2D, det2D]
      ring
    have hVertSet :
        ({unfoldAff τ.1, unfoldAff τ.2.2, unfoldAff τ.2.1} : Set (ℝ × ℝ)) =
          unfoldAff '' ({τ.1, τ.2.1, τ.2.2} : Set (ℝ × ℝ)) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.image_insert_eq,
        Set.image_singleton]
      tauto
    have hHullEq : triHull2D (flipUnfoldTri τ) = unfoldAff '' triHull2D τ := by
      unfold triHull2D
      dsimp only [flipUnfoldTri]
      rw [hVertSet, ← AffineMap.image_convexHull]
    have hIntEq : interior (triHull2D (flipUnfoldTri τ)) = unfoldAff '' interior (triHull2D τ) := by
      rw [hHullEq]
      exact (unfoldHomeo.image_interior (triHull2D τ)).symm
    exact ⟨hDetEq, hHullEq, hIntEq⟩

  have hWrapTri : ∀ (G : ℝ × ℝ → ℝ × ℝ)
      (baseTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSquareTri2 baseTris →
      (∀ T ∈ baseTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn G A (triHull2D T)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (G (-1 / 2, y)).1 = -1 / 2 ∧ G (1 / 2, y) = (1 / 2, y)) →
      ∃ wrapTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        IsSquareTri2 wrapTris ∧
        ∀ σ ∈ wrapTris, ∃ A' : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn (wrapFn G) A' (triHull2D σ) := by
    intro G baseTris hSqBase hAffBase hSG
    obtain ⟨hEqL_G, hEqM_G, hEqR_G⟩ := hWrapSlabs G hSG
    have hBaseCovUnion : closedSquare2 1 = ⋃ T ∈ baseTris, triHull2D T := by
      rw [hSqBase.2.2, hCovEq]
    have hSixCovUnion : closedSquare2 1 = ⋃ U ∈ sixSlabTris, triHull2D U := by
      rw [hSqEqSlab, hSlabSix.2.2, hCovEq]
    obtain ⟨hRefDet, hRefDisj, hRefCov, hRefSub⟩ :=
      hClip (closedSquare2 1) baseTris sixSlabTris
        hSqBase.1 hSqBase.2.1 hBaseCovUnion
        hSlabSix.1 hSlabSix.2.1 hSixCovUnion
    let refTris := baseTris.flatMap (fun T => sixSlabTris.flatMap (fun U => clipTriPair2D T U))
    let inMid : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → Bool := fun τ =>
      decide (-1 / 2 ≤ τ.1.1 ∧ τ.1.1 ≤ 1 / 2 ∧
              -1 / 2 ≤ τ.2.1.1 ∧ τ.2.1.1 ≤ 1 / 2 ∧
              -1 / 2 ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 1 / 2)
    let midTris := refTris.filter inMid
    have hMidSubSM : ∀ τ ∈ midTris, triHull2D τ ⊆ S_M := by
      intro τ hτ
      obtain ⟨hτ_ref, hτ_in⟩ := List.mem_filter.mp hτ
      obtain ⟨hb1a, hb1b, hb2a, hb2b, hb3a, hb3b⟩ := of_decide_eq_true hτ_in
      have hτ_sq : triHull2D τ ⊆ closedSquare2 1 := by
        intro p hp; rw [hRefCov]; exact Set.mem_biUnion hτ_ref hp
      refine convexHull_min ?_ (hConvSlab (-1 / 2) (1 / 2))
      intro v hv
      have hv_sq : v ∈ closedSquare2 1 := hτ_sq (subset_convexHull ℝ _ hv)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨hb1a, hb1b, hv_sq.2⟩
      · exact ⟨hb2a, hb2b, hv_sq.2⟩
      · exact ⟨hb3a, hb3b, hv_sq.2⟩
    have hPairRef : List.Pairwise
        (fun τ₁ τ₂ => Disjoint (interior (triHull2D τ₁)) (interior (triHull2D τ₂))) refTris :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hlt =>
        hRefDisj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hlt (Fin.mk.inj h))
    have hPairMid := hPairRef.filter inMid
    have hMidDisj : ∀ i j : Fin midTris.length, i ≠ j →
        Disjoint (interior (triHull2D midTris[i])) (interior (triHull2D midTris[j])) := by
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (List.pairwise_iff_getElem.mp hPairMid) i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact ((List.pairwise_iff_getElem.mp hPairMid) j.val i.val j.isLt i.isLt hgt).symm
    have hMidSlab : IsSlabTri (-1 / 2) (1 / 2) midTris := by
      refine ⟨fun τ hτ => hRefDet τ (List.mem_of_mem_filter hτ), hMidDisj, ?_⟩
      refine Set.Subset.antisymm ?_ (fun p ⟨τ, hτ, hp⟩ => hMidSubSM τ hτ hp)
      rw [hCovEq]
      have hOpenInMid : ∀ q : ℝ × ℝ, -1 / 2 < q.1 → q.1 < 1 / 2 → |q.2| ≤ 1 →
          q ∈ ⋃ τ ∈ midTris, triHull2D τ := by
        intro q hq1 hq2 hq_y
        have hq_sq : q ∈ closedSquare2 1 := ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hq_y⟩
        rw [hRefCov] at hq_sq
        rcases Set.mem_iUnion₂.mp hq_sq with ⟨τ, hτ_ref, hq_τ⟩
        obtain ⟨_, ⟨U, hU_mem, hτ_sub_U⟩⟩ := hRefSub τ hτ_ref
        have hq_U : q ∈ triHull2D U := hτ_sub_U hq_τ
        have hU_in_M : U ∈ sixM := by
          rcases List.mem_append.mp hU_mem with hLM | hR
          · rcases List.mem_append.mp hLM with hL | hM
            · exfalso
              have hq_SL : q ∈ S_L := by dsimp only [S_L]; rw [hSlabSixL.2.2]; exact ⟨U, hL, hq_U⟩
              linarith [hq_SL.2.1]
            · exact hM
          · exfalso
            have hq_SR : q ∈ S_R := by dsimp only [S_R]; rw [hSlabRight.2.2]; exact ⟨U, hR, hq_U⟩
            linarith [hq_SR.1]
        have hτ_SM : triHull2D τ ⊆ S_M := by
          intro r hr; dsimp only [S_M]; rw [hSlabSixM.2.2]; exact ⟨U, hU_in_M, hτ_sub_U hr⟩
        have hv1 := hτ_SM (subset_convexHull ℝ _ (by simp : τ.1 ∈ ({τ.1, τ.2.1, τ.2.2} : Set _)))
        have hv2 := hτ_SM (subset_convexHull ℝ _ (by simp : τ.2.1 ∈ ({τ.1, τ.2.1, τ.2.2} : Set _)))
        have hv3 := hτ_SM (subset_convexHull ℝ _ (by simp : τ.2.2 ∈ ({τ.1, τ.2.1, τ.2.2} : Set _)))
        have hτ_mid : τ ∈ midTris :=
          List.mem_filter.mpr ⟨hτ_ref, decide_eq_true ⟨hv1.1, hv1.2.1, hv2.1, hv2.2.1, hv3.1, hv3.2.1⟩⟩
        exact Set.mem_biUnion hτ_mid hq_τ
      have hClosedMidUnion : IsClosed (⋃ τ ∈ midTris, triHull2D τ) :=
        (List.finite_toSet midTris).isClosed_biUnion fun τ _ =>
          (Set.Finite.isCompact_convexHull ℝ
            (by simp : ({τ.1, τ.2.1, τ.2.2} : Set (ℝ × ℝ)).Finite)).isClosed
      intro p hp
      rw [Metric.mem_of_closed' hClosedMidUnion]
      intro ε hε
      let t : ℝ := min (ε / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
      have ht_le_eps : t ≤ ε / 2 := min_le_left _ _
      have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
      let q : ℝ × ℝ := ((1 - t) * p.1, p.2)
      have hq_mem : q ∈ ⋃ τ ∈ midTris, triHull2D τ :=
        hOpenInMid q (by dsimp [q]; nlinarith [hp.1]) (by dsimp [q]; nlinarith [hp.2.1]) hp.2.2
      refine ⟨q, hq_mem, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by dsimp [q]; rw [dist_self]; exact hε⟩
      dsimp [q]
      rw [Real.dist_eq, show p.1 - (1 - t) * p.1 = t * p.1 by ring, abs_mul,
        abs_of_pos ht_pos]
      have hp1_abs : |p.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp.1], hp.2.1⟩
      nlinarith
    let leftTris := midTris.map flipUnfoldTri
    have hLeftSlab : IsSlabTri (-1) (-1 / 2) leftTris := by
      refine ⟨?_, ?_, ?_⟩
      · intro σ hσ
        rcases List.mem_map.mp hσ with ⟨τ, hτ, rfl⟩
        rw [(hFlipProps τ).1]
        have hdet := hMidSlab.1 τ hτ
        linarith
      · intro i j hij
        have hi_mid : i.val < midTris.length := by simpa [leftTris] using i.isLt
        have hj_mid : j.val < midTris.length := by simpa [leftTris] using j.isLt
        change Disjoint (interior (triHull2D ((midTris.map flipUnfoldTri)[i.val]'i.isLt)))
          (interior (triHull2D ((midTris.map flipUnfoldTri)[j.val]'j.isLt)))
        rw [List.getElem_map, List.getElem_map,
          (hFlipProps (midTris[i.val]'hi_mid)).2.2,
          (hFlipProps (midTris[j.val]'hj_mid)).2.2]
        exact Set.disjoint_image_of_injective unfoldHomeo.injective
          (hMidDisj ⟨i.val, hi_mid⟩ ⟨j.val, hj_mid⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))))
      · ext p
        constructor
        · intro hp
          have hfp_M : foldAff p ∈ S_M := by
            rw [hFoldAff_eq p]; exact hFoldMaps hp
          dsimp only [S_M] at hfp_M
          rw [hMidSlab.2.2] at hfp_M
          rcases hfp_M with ⟨τ, hτ, hfp_τ⟩
          refine ⟨flipUnfoldTri τ, List.mem_map_of_mem hτ, ?_⟩
          rw [(hFlipProps τ).2.1]
          exact ⟨foldAff p, hfp_τ, hUnfoldFold p⟩
        · rintro ⟨σ, hσ, hp_σ⟩
          rcases List.mem_map.mp hσ with ⟨τ, hτ, rfl⟩
          rw [(hFlipProps τ).2.1] at hp_σ
          rcases hp_σ with ⟨q, hq_τ, rfl⟩
          have hq_M : q ∈ S_M := hMidSubSM τ hτ hq_τ
          dsimp [S_L, slabSet, unfoldAff, pcr_mkAff2D, pcr_mkLin2D]
          exact ⟨by linarith [hq_M.2.1], by linarith [hq_M.1], by simpa using hq_M.2.2⟩
    let wrapTris := (leftTris ++ midTris) ++ rightTris
    have hWrapSlab : IsSlabTri (-1) 1 wrapTris :=
      hAppendSlabTris (by norm_num) (by norm_num)
        (hAppendSlabTris (by norm_num) (by norm_num) hLeftSlab hMidSlab) hSlabRight
    have hWrapSq : IsSquareTri2 wrapTris := by
      refine ⟨hWrapSlab.1, hWrapSlab.2.1, ?_⟩
      rw [hSqEqSlab, hWrapSlab.2.2]
    refine ⟨wrapTris, hWrapSq, ?_⟩
    intro σ hσ
    rcases List.mem_append.mp hσ with hLM | hR
    · rcases List.mem_append.mp hLM with hL | hM
      · rcases List.mem_map.mp hL with ⟨τ, hτ_mid, rfl⟩
        have hτ_ref : τ ∈ refTris := List.mem_of_mem_filter hτ_mid
        obtain ⟨⟨T, hT, hτ_sub_T⟩, _⟩ := hRefSub τ hτ_ref
        obtain ⟨A, hGA⟩ := hAffBase T hT
        let A' : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
          (LinearMap.fst ℝ ℝ ℝ).toAffineMap.prod
            ((LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp (A.comp foldAff))
        refine ⟨A', ?_⟩
        intro p hp
        have hp_SL : p ∈ S_L := by
          dsimp only [S_L]; rw [hLeftSlab.2.2]; exact ⟨flipUnfoldTri τ, hL, hp⟩
        rw [hEqL_G hp_SL]
        dsimp only
        rw [(hFlipProps τ).2.1] at hp
        rcases hp with ⟨q, hq_τ, rfl⟩
        have hfq : foldPt (unfoldAff q) = q := by
          rw [← hFoldAff_eq, hFoldUnfold]
        have hq_T : q ∈ triHull2D T := hτ_sub_T hq_τ
        change ((unfoldAff q).1, (G (foldPt (unfoldAff q))).2) = A' (unfoldAff q)
        rw [hfq, hGA hq_T]
        dsimp [A']
        rw [hFoldUnfold]
      · have hσ_ref : σ ∈ refTris := List.mem_of_mem_filter hM
        obtain ⟨⟨T, hT, hσ_sub_T⟩, _⟩ := hRefSub σ hσ_ref
        obtain ⟨A, hGA⟩ := hAffBase T hT
        refine ⟨A, ?_⟩
        intro p hp
        rw [hEqM_G (hMidSubSM σ hM hp)]
        exact hGA (hσ_sub_T hp)
    · refine ⟨AffineMap.id ℝ (ℝ × ℝ), ?_⟩
      intro p hp
      have hp_SR : p ∈ S_R := by
        dsimp only [S_R]; rw [hSlabRight.2.2]; exact ⟨σ, hR, hp⟩
      exact hEqR_G hp_SR

  obtain ⟨domTris, hSqDom, hAffDom⟩ := hWrapTri Ψ₀ domTris₀ hSqDom₀ hAffDom₀ hSeamG_Ψ₀
  obtain ⟨tgtTris, hSqTgt, hAffTgt⟩ := hWrapTri Ψ₀_inv tgtTris₀ hSqTgt₀ hAffTgt₀ hSeamG_Ψ₀_inv

  refine ⟨Ψ_y, Ψ_y_inv,
    ⟨hCont, hContInv, hMaps, hMapsInv, hLeft, hRight, hBdryIff,
      ⟨domTris, hSqDom, hAffDom⟩, ⟨tgtTris, hSqTgt, hAffTgt⟩,
      ⟨fun t => t, continuousOn_id, by ring, fun t _ => ?_⟩⟩,
    fun p hp => ⟨hFst_fwd p hp, hFst_inv p hp⟩,
    hFixBdry,
    hSeam⟩
  obtain ⟨hSq_perim, hMax_perim⟩ := hPerimBdry (8 * t)
  exact hFixBdry (sqPerimParam 1 (8 * t)) hSq_perim hMax_perim


theorem pyab_sq2_pl_homeo_comp_bdry_id : ∀ (hClip : CommonTriRefinementProp) (Ψ Ψ_inv Φ Φ_inv : ℝ × ℝ → ℝ × ℝ),
      IsOrientPreservingSq2PLHomeo Ψ Ψ_inv →
      (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → Ψ p = p) →
      IsOrientPreservingSq2PLHomeo Φ Φ_inv →
      IsOrientPreservingSq2PLHomeo (fun p => Φ (Ψ p)) (fun q => Ψ_inv (Φ_inv q)) :=
by
  classical
  intro hClip Ψ Ψ_inv Φ Φ_inv hPL_Ψ hFix_Ψ hPL_Φ
  obtain ⟨hCont_Ψ, hCont_Ψinv, hMaps_Ψ, hMaps_Ψinv, hLeft_Ψ, hRight_Ψ, hMax_Ψ,
    ⟨domTris_Ψ, hSqDom_Ψ, hAff_Ψ⟩, ⟨tgtTris_Ψ, hSqTgt_Ψ, hAff_Ψinv⟩, _⟩ := hPL_Ψ
  obtain ⟨hCont_Φ, hCont_Φinv, hMaps_Φ, hMaps_Φinv, hLeft_Φ, hRight_Φ, hMax_Φ,
    ⟨domTris_Φ, hSqDom_Φ, hAff_Φ⟩, ⟨tgtTris_Φ, hSqTgt_Φ, hAff_Φinv⟩,
    ⟨θ_Φ, hCont_θΦ, hEnd_θΦ, hEq_θΦ⟩⟩ := hPL_Φ

  have hPerimBdry : ∀ s : ℝ,
      sqPerimParam 1 s ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ)
    have hfl_le : (Int.floor (s / (8 * (1 : ℝ))) : ℝ) ≤ s / (8 * (1 : ℝ)) :=
      Int.floor_le (s / (8 * (1 : ℝ)))
    have hlt_fl : s / (8 * (1 : ℝ)) < (Int.floor (s / (8 * (1 : ℝ))) : ℝ) + 1 :=
      Int.lt_floor_add_one (s / (8 * (1 : ℝ)))
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu8 : u < 8 := by dsimp [u]; linarith
    have hEq : sqPerimParam 1 s =
        if u < 2 * 1 then ((1 : ℝ), -(1 : ℝ) + u)
        else if u < 4 * 1 then (3 * (1 : ℝ) - u, (1 : ℝ))
        else if u < 6 * 1 then (-(1 : ℝ), 5 * (1 : ℝ) - u)
        else (-7 * (1 : ℝ) + u, -(1 : ℝ)) := by
      simp only [sqPerimParam, hr, ↓reduceIte]
      rfl
    rw [hEq]
    split_ifs with h2 h4 h6
    · have habs : |-(1 : ℝ) + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      dsimp only
      rw [abs_one, max_eq_left habs]
    · have habs : |3 * (1 : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨habs, by norm_num⟩, ?_⟩
      dsimp only
      rw [abs_one, max_eq_right habs]
    · have habs : |5 * (1 : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      dsimp only
      have hneg1 : |-(1 : ℝ)| = 1 := by norm_num
      rw [hneg1, max_eq_left habs]
    · have habs : |-7 * (1 : ℝ) + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨habs, by norm_num⟩, ?_⟩
      dsimp only
      have hneg1 : |-(1 : ℝ)| = 1 := by norm_num
      rw [hneg1, max_eq_right habs]

  have hCovTgt_Ψ : closedSquare2 1 = ⋃ T ∈ tgtTris_Ψ, triHull2D T := by
    rw [hSqTgt_Ψ.2.2]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  have hCovDom_Φ : closedSquare2 1 = ⋃ U ∈ domTris_Φ, triHull2D U := by
    rw [hSqDom_Φ.2.2]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  let midTris := tgtTris_Ψ.flatMap (fun T => domTris_Φ.flatMap (fun U => clipTriPair2D T U))
  obtain ⟨hDet_mid, hDisj_mid, hCov_mid_union, hSub_mid⟩ :=
    hClip (closedSquare2 1) tgtTris_Ψ domTris_Φ
      hSqTgt_Ψ.1 (by intro i j hij; simpa using hSqTgt_Ψ.2.1 i j hij) hCovTgt_Ψ
      hSqDom_Φ.1 (by intro i j hij; simpa using hSqDom_Φ.2.1 i j hij) hCovDom_Φ
  have hCov_mid : closedSquare2 1 = {p : ℝ × ℝ | ∃ σ ∈ midTris, p ∈ triHull2D σ} := by
    rw [hCov_mid_union]
    ext p
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    exact Iff.rfl
  have hMidSubSq : ∀ σ ∈ midTris, triHull2D σ ⊆ closedSquare2 1 := by
    intro σ hσ p hp
    rw [hCov_mid]
    exact ⟨σ, hσ, hp⟩

  have hBaryMem : ∀ (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2 ∈ triHull2D S := by
    intro S w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    have h0 : S.1 ∈ triHull2D S := subset_convexHull ℝ _ (by simp)
    have h1 : S.2.1 ∈ triHull2D S := subset_convexHull ℝ _ (by simp)
    have h2 : S.2.2 ∈ triHull2D S := subset_convexHull ℝ _ (by simp)
    let s : ℝ := w₁ + w₂
    have hs : 0 < s := by dsimp [s]; linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hm : (w₁ / s) • S.2.1 + (w₂ / s) • S.2.2 ∈ triHull2D S :=
      (convex_convexHull ℝ _) h1 h2
        (div_nonneg (le_of_lt hw₁) (le_of_lt hs))
        (div_nonneg (le_of_lt hw₂) (le_of_lt hs))
        (by dsimp [s]; field_simp [hs_ne])
    have hcomb : w₀ • S.1 + s • ((w₁ / s) • S.2.1 + (w₂ / s) • S.2.2) ∈ triHull2D S :=
      (convex_convexHull ℝ _) h0 hm hw₀ (le_of_lt hs) (by dsimp [s]; linarith)
    have heq : w₀ • S.1 + s • ((w₁ / s) • S.2.1 + (w₂ / s) • S.2.2) =
        w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2 := by
      ext <;> dsimp [s] <;> field_simp [hs_ne] <;> ring
    rwa [← heq]

  let orientTri2D : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun S => if 0 < det2D (S.2.1 - S.1) (S.2.2 - S.1) then S else (S.1, S.2.2, S.2.1)

  have hSingleTriPush : ∀ (σ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (G G_inv : ℝ × ℝ → ℝ × ℝ) (M : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)),
      0 < det2D (σ.2.1 - σ.1) (σ.2.2 - σ.1) →
      triHull2D σ ⊆ closedSquare2 1 →
      (∀ q ∈ closedSquare2 1, G_inv (G q) = q) →
      Set.EqOn G M (triHull2D σ) →
      let τ := orientTri2D (mapTri2D G σ)
      0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) ∧
      triHull2D τ = G '' triHull2D σ ∧
      interior (triHull2D τ) = G '' interior (triHull2D σ) ∧
      ∃ M_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        Set.EqOn G_inv M_inv (triHull2D τ) ∧
        ∀ z ∈ triHull2D τ, G_inv z ∈ triHull2D σ := by
    intro σ G G_inv M hΔ hSubSq hLeft_G hEq_M
    let m₀ : ℝ × ℝ := M ((0 : ℝ), (0 : ℝ))
    let u : ℝ × ℝ := M.linear ((1 : ℝ), (0 : ℝ))
    let v : ℝ × ℝ := M.linear ((0 : ℝ), (1 : ℝ))
    have hM_coord : ∀ p : ℝ × ℝ,
        M p = (u.1 * p.1 + v.1 * p.2 + m₀.1, u.2 * p.1 + v.2 * p.2 + m₀.2) := by
      intro p
      have hp0 : p = p +ᵥ ((0 : ℝ), (0 : ℝ)) := by simp [vadd_eq_add]
      have hp_lin : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hval : M p = p.1 • u + p.2 • v + m₀ := by
        calc M p
            = M (p +ᵥ ((0 : ℝ), (0 : ℝ))) := by conv_lhs => rw [hp0]
          _ = M.linear p +ᵥ m₀ := M.map_vadd ((0 : ℝ), (0 : ℝ)) p
          _ = M.linear (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) + m₀ := by
                rw [← hp_lin, vadd_eq_add]
          _ = p.1 • u + p.2 • v + m₀ := by
                rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
      rw [hval]
      ext <;> dsimp <;> ring
    let D_M : ℝ := u.1 * v.2 - v.1 * u.2
    have hDetMul : ∀ a b c : ℝ × ℝ,
        det2D (M b - M a) (M c - M a) = D_M * det2D (b - a) (c - a) := by
      intro a b c
      rw [hM_coord a, hM_coord b, hM_coord c]
      dsimp [det2D, D_M]
      ring
    have hDM_ne : D_M ≠ 0 := by
      intro hDM0
      have hKer : ∃ w : ℝ × ℝ, w ≠ (0, 0) ∧
          u.1 * w.1 + v.1 * w.2 = 0 ∧ u.2 * w.1 + v.2 * w.2 = 0 := by
        by_cases hu0 : u = (0, 0)
        · refine ⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h), ?_, ?_⟩
          · simp [hu0]
          · simp [hu0]
        · by_cases hu1 : u.1 = 0
          · have hu2 : u.2 ≠ 0 := by
              intro hu2
              apply hu0
              ext <;> simp [hu1, hu2]
            refine ⟨(-v.2, u.2), fun h => hu2 (congrArg Prod.snd h), ?_, by ring⟩
            dsimp [D_M] at hDM0
            rw [hu1, zero_mul] at hDM0
            rw [hu1]
            linarith
          · refine ⟨(-v.1, u.1), fun h => hu1 (congrArg Prod.snd h), by ring, ?_⟩
            dsimp [D_M] at hDM0
            linarith
      obtain ⟨w, hw_ne, hw_ker1, hw_ker2⟩ := hKer
      let e₁ : ℝ × ℝ := σ.2.1 - σ.1
      let e₂ : ℝ × ℝ := σ.2.2 - σ.1
      let Δ : ℝ := det2D e₁ e₂
      have hΔ_pos : 0 < Δ := hΔ
      have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
      let α₁ : ℝ := det2D w e₂ / Δ
      let α₂ : ℝ := det2D e₁ w / Δ
      have hα_comb : α₁ • e₁ + α₂ • e₂ = w := by
        ext
        · change (det2D w e₂ / Δ) * e₁.1 + (det2D e₁ w / Δ) * e₂.1 = w.1
          calc (det2D w e₂ / Δ) * e₁.1 + (det2D e₁ w / Δ) * e₂.1
              = (w.1 * Δ) / Δ := by dsimp [Δ, det2D]; ring
            _ = w.1 := mul_div_cancel_right₀ w.1 hΔ_ne
        · change (det2D w e₂ / Δ) * e₁.2 + (det2D e₁ w / Δ) * e₂.2 = w.2
          calc (det2D w e₂ / Δ) * e₁.2 + (det2D e₁ w / Δ) * e₂.2
              = (w.2 * Δ) / Δ := by dsimp [Δ, det2D]; ring
            _ = w.2 := mul_div_cancel_right₀ w.2 hΔ_ne
      let denom : ℝ := 6 * (|α₁| + |α₂| + 1)
      have hdenom_pos : 0 < denom := by
        dsimp [denom]
        linarith [abs_nonneg α₁, abs_nonneg α₂]
      let η : ℝ := 1 / denom
      have hη_pos : 0 < η := div_pos one_pos hdenom_pos
      have h6 : 6 * (η * |α₁| + η * |α₂|) ≤ 1 := by
        calc 6 * (η * |α₁| + η * |α₂|)
            ≤ 6 * (η * (|α₁| + |α₂| + 1)) := by nlinarith [hη_pos]
          _ = denom * η := by dsimp [denom]; ring
          _ = 1 := mul_one_div_cancel (ne_of_gt hdenom_pos)
      have hηa1_nonneg : 0 ≤ η * |α₁| := mul_nonneg (le_of_lt hη_pos) (abs_nonneg α₁)
      have hηa2_nonneg : 0 ≤ η * |α₂| := mul_nonneg (le_of_lt hη_pos) (abs_nonneg α₂)
      have h_lo1 : -(η * |α₁|) ≤ η * α₁ := by
        have h := mul_le_mul_of_nonneg_left (neg_abs_le α₁) (le_of_lt hη_pos)
        linarith
      have h_hi1 : η * α₁ ≤ η * |α₁| :=
        mul_le_mul_of_nonneg_left (le_abs_self α₁) (le_of_lt hη_pos)
      have h_lo2 : -(η * |α₂|) ≤ η * α₂ := by
        have h := mul_le_mul_of_nonneg_left (neg_abs_le α₂) (le_of_lt hη_pos)
        linarith
      have h_hi2 : η * α₂ ≤ η * |α₂| :=
        mul_le_mul_of_nonneg_left (le_abs_self α₂) (le_of_lt hη_pos)
      let c_σ : ℝ × ℝ := (1 / 3 : ℝ) • σ.1 + (1 / 3 : ℝ) • σ.2.1 + (1 / 3 : ℝ) • σ.2.2
      let q' : ℝ × ℝ :=
        (1 / 3 - η * α₁ - η * α₂) • σ.1 + (1 / 3 + η * α₁) • σ.2.1 + (1 / 3 + η * α₂) • σ.2.2
      have hc_mem : c_σ ∈ triHull2D σ :=
        hBaryMem σ (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by ring)
      have hq'_mem : q' ∈ triHull2D σ :=
        hBaryMem σ (1 / 3 - η * α₁ - η * α₂) (1 / 3 + η * α₁) (1 / 3 + η * α₂)
          (by linarith) (by linarith) (by linarith) (by ring)
      have hq'_diff : q' = c_σ + η • w := by
        have hlin : q' = c_σ + η • (α₁ • e₁ + α₂ • e₂) := by
          ext <;> dsimp [q', c_σ, e₁, e₂] <;> ring
        rw [hlin, hα_comb]
      have hq'_ne : q' ≠ c_σ := by
        intro heq
        apply hw_ne
        rw [hq'_diff] at heq
        have h1 : c_σ.1 + η * w.1 = c_σ.1 := congrArg Prod.fst heq
        have h2 : c_σ.2 + η * w.2 = c_σ.2 := congrArg Prod.snd heq
        ext
        · dsimp; nlinarith [hη_pos]
        · dsimp; nlinarith [hη_pos]
      have hMq_eq : M q' = M c_σ := by
        rw [hM_coord q', hM_coord c_σ, hq'_diff]
        ext
        · change u.1 * (c_σ.1 + η * w.1) + v.1 * (c_σ.2 + η * w.2) + m₀.1 =
            u.1 * c_σ.1 + v.1 * c_σ.2 + m₀.1
          have hid : u.1 * (c_σ.1 + η * w.1) + v.1 * (c_σ.2 + η * w.2) + m₀.1 =
              (u.1 * c_σ.1 + v.1 * c_σ.2 + m₀.1) + η * (u.1 * w.1 + v.1 * w.2) := by ring
          rw [hid, hw_ker1, mul_zero, add_zero]
        · change u.2 * (c_σ.1 + η * w.1) + v.2 * (c_σ.2 + η * w.2) + m₀.2 =
            u.2 * c_σ.1 + v.2 * c_σ.2 + m₀.2
          have hid : u.2 * (c_σ.1 + η * w.1) + v.2 * (c_σ.2 + η * w.2) + m₀.2 =
              (u.2 * c_σ.1 + v.2 * c_σ.2 + m₀.2) + η * (u.2 * w.1 + v.2 * w.2) := by ring
          rw [hid, hw_ker2, mul_zero, add_zero]
      have hGq_eq : G q' = G c_σ := by
        rw [hEq_M hq'_mem, hEq_M hc_mem, hMq_eq]
      have hq'_eq_c : q' = c_σ := by
        calc q' = G_inv (G q') := (hLeft_G q' (hSubSq hq'_mem)).symm
          _ = G_inv (G c_σ) := by rw [hGq_eq]
          _ = c_σ := hLeft_G c_σ (hSubSq hc_mem)
      exact hq'_ne hq'_eq_c

    let M_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := pcr_mkAffInv2D u.1 v.1 u.2 v.2 m₀.1 m₀.2
    have hMinv_coord : ∀ z : ℝ × ℝ,
        M_inv z = ((v.2 / D_M) * z.1 + (-v.1 / D_M) * z.2 + -(v.2 * m₀.1 - v.1 * m₀.2) / D_M,
                   (-u.2 / D_M) * z.1 + (u.1 / D_M) * z.2 + -(-u.2 * m₀.1 + u.1 * m₀.2) / D_M) := by
      intro z
      rfl
    have hLeft_M : ∀ p : ℝ × ℝ, M_inv (M p) = p := by
      intro p
      rw [hM_coord p, hMinv_coord]
      ext
      · dsimp only
        calc (v.2 / D_M) * (u.1 * p.1 + v.1 * p.2 + m₀.1) +
              (-v.1 / D_M) * (u.2 * p.1 + v.2 * p.2 + m₀.2) +
              -(v.2 * m₀.1 - v.1 * m₀.2) / D_M
            = (p.1 * D_M) / D_M := by dsimp [D_M]; ring
          _ = p.1 := mul_div_cancel_right₀ p.1 hDM_ne
      · dsimp only
        calc (-u.2 / D_M) * (u.1 * p.1 + v.1 * p.2 + m₀.1) +
              (u.1 / D_M) * (u.2 * p.1 + v.2 * p.2 + m₀.2) +
              -(-u.2 * m₀.1 + u.1 * m₀.2) / D_M
            = (p.2 * D_M) / D_M := by dsimp [D_M]; ring
          _ = p.2 := mul_div_cancel_right₀ p.2 hDM_ne
    have hRight_M : ∀ z : ℝ × ℝ, M (M_inv z) = z := by
      intro z
      rw [hM_coord (M_inv z), hMinv_coord z]
      ext
      · dsimp only
        calc u.1 * ((v.2 / D_M) * z.1 + (-v.1 / D_M) * z.2 + -(v.2 * m₀.1 - v.1 * m₀.2) / D_M) +
              v.1 * ((-u.2 / D_M) * z.1 + (u.1 / D_M) * z.2 + -(-u.2 * m₀.1 + u.1 * m₀.2) / D_M) + m₀.1
            = ((z.1 - m₀.1) * D_M) / D_M + m₀.1 := by dsimp [D_M]; ring
          _ = (z.1 - m₀.1) + m₀.1 := by rw [mul_div_cancel_right₀ (z.1 - m₀.1) hDM_ne]
          _ = z.1 := by ring
      · dsimp only
        calc u.2 * ((v.2 / D_M) * z.1 + (-v.1 / D_M) * z.2 + -(v.2 * m₀.1 - v.1 * m₀.2) / D_M) +
              v.2 * ((-u.2 / D_M) * z.1 + (u.1 / D_M) * z.2 + -(-u.2 * m₀.1 + u.1 * m₀.2) / D_M) + m₀.2
            = ((z.2 - m₀.2) * D_M) / D_M + m₀.2 := by dsimp [D_M]; ring
          _ = (z.2 - m₀.2) + m₀.2 := by rw [mul_div_cancel_right₀ (z.2 - m₀.2) hDM_ne]
          _ = z.2 := by ring
    let hM_homeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
      toFun := M
      invFun := M_inv
      left_inv := hLeft_M
      right_inv := hRight_M
      continuous_toFun := M.continuous_of_finiteDimensional
      continuous_invFun := M_inv.continuous_of_finiteDimensional
    }

    have hσ0 : σ.1 ∈ triHull2D σ := subset_convexHull ℝ _ (by simp)
    have hσ1 : σ.2.1 ∈ triHull2D σ := subset_convexHull ℝ _ (by simp)
    have hσ2 : σ.2.2 ∈ triHull2D σ := subset_convexHull ℝ _ (by simp)
    have hMapEq : mapTri2D G σ = mapTri2D M σ := by
      dsimp [mapTri2D]
      rw [hEq_M hσ0, hEq_M hσ1, hEq_M hσ2]
    let S := mapTri2D M σ
    have hDet_S_ne : det2D (S.2.1 - S.1) (S.2.2 - S.1) ≠ 0 := by
      dsimp [S, mapTri2D]
      rw [hDetMul σ.1 σ.2.1 σ.2.2]
      exact mul_ne_zero hDM_ne (ne_of_gt hΔ)
    have hOrientProps :
        0 < det2D ((orientTri2D S).2.1 - (orientTri2D S).1)
                  ((orientTri2D S).2.2 - (orientTri2D S).1) ∧
        triHull2D (orientTri2D S) = triHull2D S := by
      dsimp [orientTri2D]
      split_ifs with hpos
      · exact ⟨hpos, rfl⟩
      · have hneg : det2D (S.2.1 - S.1) (S.2.2 - S.1) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hDet_S_ne
        refine ⟨?_, ?_⟩
        · dsimp [det2D] at hneg ⊢
          linarith
        · unfold triHull2D
          congr 1
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
    have hHull_M : M '' triHull2D σ = triHull2D S := by
      unfold triHull2D
      rw [AffineMap.image_convexHull]
      congr 1
      ext x
      simp only [S, mapTri2D, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨σ.1, Or.inl rfl, rfl⟩
        · exact ⟨σ.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨σ.2.2, Or.inr (Or.inr rfl), rfl⟩
    have hHull_τ : triHull2D (orientTri2D (mapTri2D G σ)) = G '' triHull2D σ := by
      rw [hMapEq, hOrientProps.2, ← hHull_M, hEq_M.image_eq]
    have hInt_τ :
        interior (triHull2D (orientTri2D (mapTri2D G σ))) = G '' interior (triHull2D σ) := by
      have hHomeoInt : (M : ℝ × ℝ → ℝ × ℝ) '' interior (triHull2D σ) =
          interior ((M : ℝ × ℝ → ℝ × ℝ) '' triHull2D σ) :=
        hM_homeo.image_interior (triHull2D σ)
      rw [hHull_τ, hEq_M.image_eq, ← hHomeoInt]
      exact ((hEq_M.mono interior_subset).image_eq).symm
    refine ⟨by rw [hMapEq]; exact hOrientProps.1, hHull_τ, hInt_τ, M_inv, ?_, ?_⟩
    · intro z hz
      rw [hHull_τ] at hz
      rcases hz with ⟨q, hq, rfl⟩
      calc G_inv (G q) = q := hLeft_G q (hSubSq hq)
        _ = M_inv (M q) := (hLeft_M q).symm
        _ = M_inv (G q) := by rw [hEq_M hq]
    · intro z hz
      rw [hHull_τ] at hz
      rcases hz with ⟨q, hq, rfl⟩
      rw [hLeft_G q (hSubSq hq)]
      exact hq

  have hPushTri : ∀ (G G_inv : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo G (closedSquare2 1) (closedSquare2 1) →
      Set.MapsTo G_inv (closedSquare2 1) (closedSquare2 1) →
      (∀ q ∈ closedSquare2 1, G_inv (G q) = q) →
      (∀ z ∈ closedSquare2 1, G (G_inv z) = z) →
      (∀ σ ∈ midTris, ∃ M : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn G M (triHull2D σ)) →
      let outTris := midTris.map (fun σ => orientTri2D (mapTri2D G σ))
      IsSquareTri2 outTris ∧
      ∀ τ ∈ outTris, ∃ σ ∈ midTris, ∃ M_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        Set.EqOn G_inv M_inv (triHull2D τ) ∧
        ∀ z ∈ triHull2D τ, G_inv z ∈ triHull2D σ := by
    intro G G_inv hMaps_G hMaps_Ginv hLeft_G hRight_G hAff_G_mid
    let outTris := midTris.map (fun σ => orientTri2D (mapTri2D G σ))
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
      obtain ⟨M, hEq_M⟩ := hAff_G_mid σ hσ
      exact (hSingleTriPush σ G G_inv M (hDet_mid σ hσ) (hMidSubSq σ hσ) hLeft_G hEq_M).1
    · intro i j hij
      have hi_mid : i.val < midTris.length := by simpa [outTris] using i.isLt
      have hj_mid : j.val < midTris.length := by simpa [outTris] using j.isLt
      let i' : Fin midTris.length := ⟨i.val, hi_mid⟩
      let j' : Fin midTris.length := ⟨j.val, hj_mid⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hElem_i : outTris[i] = orientTri2D (mapTri2D G (midTris[i.val]'hi_mid)) := by
        simp [outTris]
      have hElem_j : outTris[j] = orientTri2D (mapTri2D G (midTris[j.val]'hj_mid)) := by
        simp [outTris]
      have hMem_i : midTris[i.val]'hi_mid ∈ midTris := List.getElem_mem hi_mid
      have hMem_j : midTris[j.val]'hj_mid ∈ midTris := List.getElem_mem hj_mid
      obtain ⟨M_i, hEq_Mi⟩ := hAff_G_mid _ hMem_i
      obtain ⟨M_j, hEq_Mj⟩ := hAff_G_mid _ hMem_j
      have hInt_i := (hSingleTriPush _ G G_inv M_i
        (hDet_mid _ hMem_i) (hMidSubSq _ hMem_i) hLeft_G hEq_Mi).2.2.1
      have hInt_j := (hSingleTriPush _ G G_inv M_j
        (hDet_mid _ hMem_j) (hMidSubSq _ hMem_j) hLeft_G hEq_Mj).2.2.1
      rw [hElem_i, hElem_j, hInt_i, hInt_j, Set.disjoint_left]
      rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hGeq⟩
      have hq₁_sq : q₁ ∈ closedSquare2 1 := hMidSubSq _ hMem_i (interior_subset hq₁)
      have hq₂_sq : q₂ ∈ closedSquare2 1 := hMidSubSq _ hMem_j (interior_subset hq₂)
      have hq_eq : q₁ = q₂ := by
        calc q₁ = G_inv (G q₁) := (hLeft_G q₁ hq₁_sq).symm
          _ = G_inv (G q₂) := by rw [hGeq.symm]
          _ = q₂ := hLeft_G q₂ hq₂_sq
      rw [hq_eq] at hq₁
      exact Set.disjoint_left.mp (hDisj_mid i' j' hij') hq₁ hq₂
    · ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hz
        have hq_sq : G_inv z ∈ closedSquare2 1 := hMaps_Ginv hz
        rw [hCov_mid] at hq_sq
        rcases hq_sq with ⟨σ, hσ, hq_σ⟩
        obtain ⟨M, hEq_M⟩ := hAff_G_mid σ hσ
        have hHull := (hSingleTriPush σ G G_inv M
          (hDet_mid σ hσ) (hMidSubSq σ hσ) hLeft_G hEq_M).2.1
        refine ⟨orientTri2D (mapTri2D G σ), List.mem_map_of_mem hσ, ?_⟩
        rw [hHull]
        exact ⟨G_inv z, hq_σ, hRight_G z hz⟩
      · rintro ⟨τ, hτ, hz_τ⟩
        rcases List.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
        obtain ⟨M, hEq_M⟩ := hAff_G_mid σ hσ
        have hHull := (hSingleTriPush σ G G_inv M
          (hDet_mid σ hσ) (hMidSubSq σ hσ) hLeft_G hEq_M).2.1
        rw [hHull] at hz_τ
        rcases hz_τ with ⟨q, hq_σ, rfl⟩
        exact hMaps_G (hMidSubSq σ hσ hq_σ)
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
      obtain ⟨M, hEq_M⟩ := hAff_G_mid σ hσ
      obtain ⟨M_inv, hEq_inv, hSub_inv⟩ := (hSingleTriPush σ G G_inv M
        (hDet_mid σ hσ) (hMidSubSq σ hσ) hLeft_G hEq_M).2.2.2
      exact ⟨σ, hσ, M_inv, hEq_inv, hSub_inv⟩

  have hAff_Ψinv_mid : ∀ σ ∈ midTris, ∃ M : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      Set.EqOn Ψ_inv M (triHull2D σ) := by
    intro σ hσ
    obtain ⟨T, hT, hSubT⟩ := (hSub_mid σ hσ).1
    obtain ⟨B_T, hBT⟩ := hAff_Ψinv T hT
    exact ⟨B_T, hBT.mono hSubT⟩

  have hAff_Φ_mid : ∀ σ ∈ midTris, ∃ M : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      Set.EqOn Φ M (triHull2D σ) := by
    intro σ hσ
    obtain ⟨U, hU, hSubU⟩ := (hSub_mid σ hσ).2
    obtain ⟨A_U, hAU⟩ := hAff_Φ U hU
    exact ⟨A_U, hAU.mono hSubU⟩

  obtain ⟨hSqDom_Θ, hDomInv_Θ⟩ :=
    hPushTri Ψ_inv Ψ hMaps_Ψinv hMaps_Ψ hRight_Ψ hLeft_Ψ hAff_Ψinv_mid
  obtain ⟨hSqTgt_Θ, hTgtInv_Θ⟩ :=
    hPushTri Φ Φ_inv hMaps_Φ hMaps_Φinv hLeft_Φ hRight_Φ hAff_Φ_mid

  refine ⟨hCont_Φ.comp hCont_Ψ hMaps_Ψ,
    hCont_Ψinv.comp hCont_Φinv hMaps_Φinv,
    hMaps_Φ.comp hMaps_Ψ,
    hMaps_Ψinv.comp hMaps_Φinv,
    fun p hp => by dsimp only; rw [hLeft_Φ (Ψ p) (hMaps_Ψ hp), hLeft_Ψ p hp],
    fun q hq => by dsimp only; rw [hRight_Ψ (Φ_inv q) (hMaps_Φinv hq), hRight_Φ q hq],
    fun p hp => (hMax_Φ (Ψ p) (hMaps_Ψ hp)).trans (hMax_Ψ p hp),
    ⟨midTris.map (fun σ => orientTri2D (mapTri2D Ψ_inv σ)), hSqDom_Θ, ?_⟩,
    ⟨midTris.map (fun σ => orientTri2D (mapTri2D Φ σ)), hSqTgt_Θ, ?_⟩,
    ⟨θ_Φ, hCont_θΦ, hEnd_θΦ, ?_⟩⟩
  · intro τ hτ
    obtain ⟨σ, hσ, B_inv, hEq_Ψ, hSub_Ψ⟩ := hDomInv_Θ τ hτ
    obtain ⟨U, hU, hSubU⟩ := (hSub_mid σ hσ).2
    obtain ⟨A_U, hAU⟩ := hAff_Φ U hU
    refine ⟨A_U.comp B_inv, ?_⟩
    intro p hp
    change Φ (Ψ p) = A_U (B_inv p)
    rw [hAU (hSubU (hSub_Ψ p hp)), hEq_Ψ hp]
  · intro υ hυ
    obtain ⟨σ, hσ, A_inv, hEq_Φinv, hSub_Φinv⟩ := hTgtInv_Θ υ hυ
    obtain ⟨T, hT, hSubT⟩ := (hSub_mid σ hσ).1
    obtain ⟨B_T, hBT⟩ := hAff_Ψinv T hT
    refine ⟨B_T.comp A_inv, ?_⟩
    intro q hq
    change Ψ_inv (Φ_inv q) = B_T (A_inv q)
    rw [hBT (hSubT (hSub_Φinv q hq)), hEq_Φinv hq]
  · intro t ht
    dsimp only
    obtain ⟨hbp_sq, hbp_max⟩ := hPerimBdry (8 * t)
    rw [hFix_Ψ (sqPerimParam 1 (8 * t)) hbp_sq hbp_max]
    exact hEq_θΦ t ht


theorem pyab_y_shear_and_sq2_pl_comp (V : CombMan3) (F : R3 → (Fin V.n → ℝ))
    (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ)
    (A₁ A₂ : List (ℝ × ℝ))
    (hContF : ContinuousOn F (closedCube3 1))
    (hCellsF : ∃ cells : List PolyCell3,
      IsPolyCellPartition (closedCube3 1) cells ∧
      ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F A (polyCellSet H))
    (hBdryF : ∀ x ∈ closedCube3 1, F x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1)
    (hNoTripleF : ∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
      F (mkCubePt p₁ 0) = F (mkCubePt p₂ 0) →
      F (mkCubePt p₁ 0) = F (mkCubePt p₃ 0) →
      (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃))
    (hProp₁ : IsProperSimpleArc2D A₁)
    (hProp₂ : IsProperSimpleArc2D A₂)
    (hDisjA : Disjoint (polyArcSet2D A₁) (polyArcSet2D A₂))
    (hPair₁₂ : ∀ p ∈ polyArcSet2D A₁, ∃ q ∈ polyArcSet2D A₂, F (mkCubePt p 0) = F (mkCubePt q 0))
    (hPair₂₁ : ∀ q ∈ polyArcSet2D A₂, ∃ p ∈ polyArcSet2D A₁, F (mkCubePt p 0) = F (mkCubePt q 0))
    (hPL : IsOrientPreservingSq2PLHomeo Φ Φ_inv)
    (hImg₁ : Φ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁)
    (hImg₂ : Φ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂) :
    ∃ (σ_ori : ℝ) (Ψ_y Ψ_y_inv Θ Θ_inv : ℝ × ℝ → ℝ × ℝ),
      (σ_ori = 1 ∨ σ_ori = -1) ∧
      IsOrientPreservingSq2PLHomeo Ψ_y Ψ_y_inv ∧
      IsOrientPreservingSq2PLHomeo Θ Θ_inv ∧
      (∀ p ∈ closedSquare2 1, (Ψ_y p).1 = p.1 ∧ (Ψ_y_inv p).1 = p.1) ∧
      (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → Ψ_y p = p) ∧
      (∀ p ∈ closedSquare2 1, Θ p = Φ (Ψ_y p) ∧ Θ_inv p = Ψ_y_inv (Φ_inv p)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F (mkCubePt (Θ (-1 / 2, y)) 0) = F (mkCubePt (Θ (1 / 2, σ_ori * y)) 0)) :=
by
  obtain ⟨σ_ori, ys, zs, ψ, hσ_ori, hys2, hzs_len, hys_end, hzs_end,
      hys_inc, hzs_inc, hAffψ, hPair_ψ⟩ :=
    pyab_pa_seam_pairing_extract V F Φ Φ_inv A₁ A₂
      hContF hCellsF hBdryF hNoTripleF hDisjA hPair₁₂ hPair₂₁ hPL hImg₁ hImg₂
  obtain ⟨Ψ₀, Ψ₀_inv, hPL₀, hFst₀, hSeam₀⟩ :=
    sq2_bdry_fixing_y_shear_pl_homeo ys zs ψ
      hys2 hzs_len hys_end hzs_end hys_inc hzs_inc hAffψ
  obtain ⟨Ψ_y, Ψ_y_inv, hPL_Ψy, hFst_Ψy, hFix_Ψy, hSeam_Ψy⟩ :=
    pyab_wrap_y_shear_bdry_fix clip_pair_common_triangulation_refinement
      ψ Ψ₀ Ψ₀_inv hPL₀ hFst₀ hSeam₀
  let Θ : ℝ × ℝ → ℝ × ℝ := fun p => Φ (Ψ_y p)
  let Θ_inv : ℝ × ℝ → ℝ × ℝ := fun q => Ψ_y_inv (Φ_inv q)
  have hPL_Θ : IsOrientPreservingSq2PLHomeo Θ Θ_inv :=
    pyab_sq2_pl_homeo_comp_bdry_id clip_pair_common_triangulation_refinement
      Ψ_y Ψ_y_inv Φ Φ_inv hPL_Ψy hFix_Ψy hPL
  refine ⟨σ_ori, Ψ_y, Ψ_y_inv, Θ, Θ_inv,
    hσ_ori, hPL_Ψy, hPL_Θ, hFst_Ψy, hFix_Ψy,
    fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro y hy
  have hσy : σ_ori * y ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hσ_ori with rfl | rfl <;>
      exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  dsimp only [Θ]
  rw [(hSeam_Ψy y hy).1, (hSeam_Ψy (σ_ori * y) hσy).2]
  exact hPair_ψ y hy


theorem nobs_arc_separation_and_collar_pa_pullback : ∀ (M O_B : Set R3) (V : CombMan3) (F_norm : R3 → (Fin V.n → ℝ))
      (σ_ori : ℝ)
      (pairsLeft' pairsMid' pairsStraddle' : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
      (σ_side_sel : Bool),
      IsValidCombMan3 M V →
      (σ_ori = 1 ∨ σ_ori = -1) →
      (∀ P ∈ pairsLeft',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2}) →
      (∀ P ∈ pairsMid',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ P ∈ pairsStraddle',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0)) →
      ImmersedDiskBicollar M O_B V F_norm []
        ((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
          (pairsLeft' ++ pairsMid' ++ pairsStraddle')) →
      (∀ r_loc : ℝ,
        IsLocallyInjCombBicollar V F_norm r_loc →
        ∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 →
        ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
        ∃ η_open : ℝ, 0 < η_open ∧
          ∀ w ∈ V.carrier, ‖w - F_norm x₀‖ < η_open →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F_norm x₁ = w) →
      ∃ (ρ₁ ρ₀ η_out η_in ε₀ σ_side : ℝ)
        (cells_X₂ : List PolyCell3) (Φ₂₁ : R3 → R3),
        ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
        ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
        0 < η_in ∧ η_in ≤ η_out ∧ η_out ≤ 1 / 2 ∧
        0 < ε₀ ∧ ε₀ ≤ η_in / 4 ∧
        (σ_side = 1 ∨ σ_side = -1) ∧
        (let σ := nobsSideSign σ_side_sel
         let arcPairs_cand := if σ_side_sel then pairsMid' else pairsLeft'
         let X₁ := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
         let X₁_in := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in}
         let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
         (∀ P ∈ arcPairs_cand, ∀ p ∈ polyArcSet2D P.1 ∪ polyArcSet2D P.2,
           2 * ρ₀ ≤ σ * (p.1 + 1 / 2)) ∧
         (∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
           p ≠ q → ρ₀ < σ * (p.1 + 1 / 2) → ρ₀ < σ * (q.1 + 1 / 2) →
           F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) →
           p ∈ ⋃ S ∈ arcPairs_cand.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), S) ∧
         Set.InjOn F_norm X₁ ∧
         Set.InjOn F_norm X₂ ∧
         (∀ q ∈ closedSquare2 1,
           ρ₀ ≤ σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
           F_norm (mkCubePt q 0) ∉ F_norm '' X₁_in) ∧
         (∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ closedSquare2 1,
           ρ₀ < σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
           ∀ s ∈ Set.Icc (-ε₀) ε₀, F_norm (mkCubePt p s) ≠ F_norm (mkCubePt q 0)) ∧
         IsPolyCellPartition X₂ cells_X₂ ∧
         IsPiecewiseAffineMapOn X₂ Φ₂₁ ∧
         Set.InjOn Φ₂₁ X₂ ∧
         (∀ x ∈ X₂, Φ₂₁ x ∈ X₁ ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)) ∧
         (∀ x ∈ X₂, F_norm (Φ₂₁ x) = F_norm x) ∧
         (∀ y ∈ Set.Icc (-1 : ℝ) 1,
           Φ₂₁ (mkCubePt (-1 / 2, y) 0) = mkCubePt (1 / 2, σ_ori * y) 0) ∧
         (∀ x ∈ X₂,
           ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
           ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
           (|(Φ₂₁ x) 1| < 1 ↔ |x 1| < 1)) ∧
         (∀ q ∈ nobsCollar2D σ ρ₀, q.1 ≠ -1 / 2 →
           0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2)) :=
by
  classical
  have h_s3 : ∀ {n : ℕ} (F_norm : R3 → (Fin n → ℝ)) (σ_ori : ℝ)
      (pairsLeft' pairsMid' pairsStraddle' : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
      (σ_side_sel : Bool),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (∀ P ∈ pairsLeft',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2}) →
      (∀ P ∈ pairsMid',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ P ∈ pairsStraddle',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0)) →
      (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
        F_norm (mkCubePt p₁ 0) = F_norm (mkCubePt p₂ 0) →
        F_norm (mkCubePt p₁ 0) = F_norm (mkCubePt p₃ 0) →
        (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃)) →
      (∀ P ∈ pairsLeft' ++ pairsMid' ++ pairsStraddle',
        (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2,
          F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0)) ∧
        (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1,
          F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0))) →
      diskSingSet F_norm =
        (⋃ S ∈ (((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
          (pairsLeft' ++ pairsMid' ++ pairsStraddle')).flatMap
          (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])), S) →
      ∃ ρ₁ : ℝ,
        ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
        (let σ := nobsSideSign σ_side_sel
         let arcPairs_cand := if σ_side_sel then pairsMid' else pairsLeft'
         Set.InjOn (fun p => F_norm (mkCubePt p 0)) {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1} ∧
         Set.InjOn (fun y => F_norm (mkCubePt (-1 / 2, y) 0)) (Set.Icc (-1 : ℝ) 1) ∧
         (∀ ρ₀ ∈ Set.Ioc (0 : ℝ) ρ₁,
           (∀ P ∈ arcPairs_cand, ∀ p ∈ polyArcSet2D P.1 ∪ polyArcSet2D P.2,
             2 * ρ₀ ≤ σ * (p.1 + 1 / 2)) ∧
           (∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
             p ≠ q → ρ₀ < σ * (p.1 + 1 / 2) → ρ₀ < σ * (q.1 + 1 / 2) →
             F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) →
             p ∈ ⋃ S ∈ arcPairs_cand.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), S) ∧
           (∀ p ∈ nobsCollar2D σ ρ₀, p ∈ diskSingSet F_norm → p.1 = -1 / 2) ∧
           (∀ q ∈ closedSquare2 1, ρ₀ ≤ σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
             ∀ p ∈ closedSquare2 1, 1 / 2 - ρ₁ / 2 ≤ p.1 →
               F_norm (mkCubePt q 0) ≠ F_norm (mkCubePt p 0)) ∧
           (∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ closedSquare2 1,
             p ≠ q → q.1 ≤ 1 / 2 - ρ₁ →
             F_norm (mkCubePt p 0) ≠ F_norm (mkCubePt q 0)))) := by
    intro n F_norm σ_ori pairsLeft' pairsMid' pairsStraddle' σ_side_sel
      hσ_ori hSubL hSubM hSubS hPairY hNoTriple hArcMatch hSingEq
    have hσ_ori_invol : ∀ y : ℝ, σ_ori * (σ_ori * y) = y := by
      intro y; rcases hσ_ori with rfl | rfl <;> ring
    have hσ_ori_Icc : ∀ {y : ℝ}, y ∈ Set.Icc (-1 : ℝ) 1 → σ_ori * y ∈ Set.Icc (-1 : ℝ) 1 := by
      intro y ⟨h1, h2⟩
      rcases hσ_ori with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hPairY_rev : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F_norm (mkCubePt (-1 / 2, σ_ori * y) 0) = F_norm (mkCubePt (1 / 2, y) 0) := by
      intro y hy
      rw [hPairY (σ_ori * y) (hσ_ori_Icc hy), hσ_ori_invol]
    have hVertArc : ∀ (x₀ : ℝ) {p : ℝ × ℝ},
        p ∈ polyArcSet2D (vertArc2D x₀) → p.1 = x₀ ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      intro x₀ p hp
      obtain ⟨i, hseg⟩ := Set.mem_iUnion.mp hp
      have hi_lt : i.val < 1 := by
        simpa [vertArc2D] using i.isLt
      have hi0 : i.val = 0 := by omega
      have h0_eq : (vertArc2D x₀)[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) = (x₀, -1) := by
        simp only [vertArc2D, hi0]; rfl
      have h1_eq : (vertArc2D x₀)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) = (x₀, 1) := by
        simp only [vertArc2D, hi0]; rfl
      rw [h0_eq, h1_eq] at hseg
      rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      exact ⟨by linear_combination x₀ * hab, ⟨by linarith, by linarith⟩⟩
    let remPairs := pairsLeft' ++ pairsMid' ++ pairsStraddle'
    let remCurves : List (Set (ℝ × ℝ)) :=
      remPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])
    let S_rem : Set (ℝ × ℝ) := ⋃ S ∈ remCurves, S
    have hCompArc : ∀ A : List (ℝ × ℝ), IsCompact (polyArcSet2D A) := by
      have hCompSeg : ∀ (a b : ℝ × ℝ), IsCompact (segment ℝ a b) := by
        intro a b
        have hEq : segment ℝ a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
          ext p
          constructor
          · rintro ⟨u, v, hu, hv, huv, rfl⟩
            refine ⟨v, ⟨hv, by linarith⟩, ?_⟩
            dsimp only
            rw [show 1 - v = u by linarith]
          · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
            exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
        rw [hEq]
        exact isCompact_Icc.image
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
      intro A
      unfold polyArcSet2D
      exact isCompact_iUnion fun _ => hCompSeg _ _
    have hCompList : ∀ L : List (Set (ℝ × ℝ)), (∀ S ∈ L, IsCompact S) → IsCompact (⋃ S ∈ L, S) := by
      intro L
      induction L with
      | nil => intro _; simp [isCompact_empty]
      | cons hd tl ih =>
        intro hL
        have hEq : (⋃ S ∈ (hd :: tl), S) = hd ∪ (⋃ S ∈ tl, S) := by
          ext p; simp
        rw [hEq]
        exact (hL hd List.mem_cons_self).union (ih fun S hS => hL S (List.mem_cons_of_mem _ hS))
    have hCompSrem : IsCompact S_rem := by
      refine hCompList remCurves ?_
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨P, _, hSP⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      rcases hSP with rfl | rfl <;> exact hCompArc _
    have hSingSplit : ∀ {p : ℝ × ℝ}, p ∈ diskSingSet F_norm →
        p ∈ polyArcSet2D (vertArc2D (1 / 2)) ∨
        p ∈ polyArcSet2D (vertArc2D (-1 / 2)) ∨
        p ∈ S_rem := by
      intro p hp
      rw [hSingEq] at hp
      rcases Set.mem_iUnion₂.mp hp with ⟨S, hS, hpS⟩
      rw [List.flatMap_cons] at hS
      rcases List.mem_append.mp hS with hVert | hRem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hVert
        rcases hVert with rfl | rfl
        · exact Or.inl hpS
        · exact Or.inr (Or.inl hpS)
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨S, hRem, hpS⟩))
    let f_sep : ℝ × ℝ → ℝ := fun p => min (|p.1 + 1 / 2|) (1 / 2 - p.1)
    have hCont_fsep : Continuous f_sep :=
      ((continuous_fst.add continuous_const).abs).min (continuous_const.sub continuous_fst)
    have hRemPos : ∀ p ∈ S_rem, 0 < f_sep p := by
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨S, hS, hpS⟩
      rcases List.mem_flatMap.mp hS with ⟨P, hP, hSP⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      have hBounds : p.1 < -1 / 2 ∨ (-1 / 2 < p.1 ∧ p.1 < 1 / 2) := by
        rcases List.mem_append.mp hP with hLM | hS'
        · rcases List.mem_append.mp hLM with hL' | hM'
          · rcases hSP with rfl | rfl
            · exact Or.inl ((hSubL P hL').1 hpS).2
            · exact Or.inl ((hSubL P hL').2 hpS).2
          · rcases hSP with rfl | rfl
            · exact Or.inr ((hSubM P hM').1 hpS).2
            · exact Or.inr ((hSubM P hM').2 hpS).2
        · rcases hSP with rfl | rfl
          · exact Or.inl ((hSubS P hS').1 hpS).2
          · exact Or.inr ((hSubS P hS').2 hpS).2
      rcases hBounds with hlt | ⟨hgt, hlt⟩
      · exact lt_min (by linarith [neg_le_abs (p.1 + 1 / 2)]) (by linarith)
      · exact lt_min (by linarith [le_abs_self (p.1 + 1 / 2)]) (by linarith)
    have hExistsρ₁ : ∃ ρ₁ : ℝ, ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
        ∀ p ∈ S_rem, 3 * ρ₁ ≤ |p.1 + 1 / 2| ∧ p.1 ≤ 1 / 2 - 3 * ρ₁ := by
      by_cases hNe : S_rem.Nonempty
      · obtain ⟨p_min, hp_min, hMin⟩ :=
          hCompSrem.exists_isMinOn hNe hCont_fsep.continuousOn
        have hMin' : ∀ p ∈ S_rem, f_sep p_min ≤ f_sep p := isMinOn_iff.mp hMin
        have hm_pos : 0 < f_sep p_min := hRemPos p_min hp_min
        let ρ₁ : ℝ := min (1 / 8) (f_sep p_min / 3)
        have hρ₁_pos : 0 < ρ₁ := lt_min (by norm_num) (by linarith)
        have hρ₁_le : ρ₁ ≤ 1 / 8 := min_le_left _ _
        have hρ₁_sep : 3 * ρ₁ ≤ f_sep p_min := by
          have := min_le_right (1 / 8) (f_sep p_min / 3)
          dsimp [ρ₁]; linarith
        refine ⟨ρ₁, ⟨hρ₁_pos, hρ₁_le⟩, ?_⟩
        intro p hp
        have hfp : f_sep p_min ≤ f_sep p := hMin' p hp
        have h1 : f_sep p ≤ |p.1 + 1 / 2| := min_le_left _ _
        have h2 : f_sep p ≤ 1 / 2 - p.1 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hNe
        refine ⟨1 / 8, ⟨by norm_num, le_rfl⟩, ?_⟩
        intro p hp
        rw [hNe] at hp
        exact False.elim hp
    obtain ⟨ρ₁, hρ₁, hRemMargin⟩ := hExistsρ₁
    let σ : ℝ := nobsSideSign σ_side_sel
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      cases σ_side_sel <;> simp [σ, nobsSideSign]
    have hσ_abs : |σ| = 1 := by
      rcases hσ_cases with h | h <;> simp [h]
    let U₁ : Set (ℝ × ℝ) := {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1}
    have hU₁Sing : ∀ {p : ℝ × ℝ}, p ∈ U₁ → p ∈ diskSingSet F_norm →
        p.1 = 1 / 2 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      intro p hpU hpSing
      rcases hSingSplit hpSing with hVpos | hVneg | hRem
      · exact hVertArc (1 / 2) hVpos
      · exfalso
        have hp1 := (hVertArc (-1 / 2) hVneg).1
        linarith [hpU.2, hρ₁.2]
      · exfalso
        have hle := (hRemMargin p hRem).2
        linarith [hpU.2, hρ₁.1]
    have hInjU₁ : Set.InjOn (fun p => F_norm (mkCubePt p 0)) U₁ := by
      intro p₁ hp₁ p₂ hp₂ hFeq
      by_contra hne
      have hp₁_sing : p₁ ∈ diskSingSet F_norm := ⟨hp₁.1, p₂, hp₂.1, Ne.symm hne, hFeq⟩
      have hp₂_sing : p₂ ∈ diskSingSet F_norm := ⟨hp₂.1, p₁, hp₁.1, hne, hFeq.symm⟩
      obtain ⟨hp₁_x, hp₁_y⟩ := hU₁Sing hp₁ hp₁_sing
      obtain ⟨hp₂_x, _⟩ := hU₁Sing hp₂ hp₂_sing
      let r : ℝ × ℝ := (-1 / 2, σ_ori * p₁.2)
      have hr_y : r.2 ∈ Set.Icc (-1 : ℝ) 1 := hσ_ori_Icc hp₁_y
      have hr_sq : r ∈ closedSquare2 1 := ⟨by dsimp [r]; norm_num, abs_le.mpr hr_y⟩
      have hp₁_eq_pair : p₁ = (1 / 2, p₁.2) := Prod.ext hp₁_x rfl
      have hFr : F_norm (mkCubePt p₁ 0) = F_norm (mkCubePt r 0) := by
        rw [hp₁_eq_pair]
        exact (hPairY_rev p₁.2 hp₁_y).symm
      rcases hNoTriple p₁ hp₁.1 p₂ hp₂.1 r hr_sq hFeq hFr with heq12 | heq1r | heq2r
      · exact hne heq12
      · have := congrArg Prod.fst heq1r
        dsimp [r] at this; linarith
      · have := congrArg Prod.fst heq2r
        dsimp [r] at this; linarith
    have hInjCenter : Set.InjOn (fun y => F_norm (mkCubePt (-1 / 2, y) 0)) (Set.Icc (-1 : ℝ) 1) := by
      intro y₁ hy₁ y₂ hy₂ hFeq
      dsimp only at hFeq
      rw [hPairY y₁ hy₁, hPairY y₂ hy₂] at hFeq
      have hq₁ : ((1 / 2 : ℝ), σ_ori * y₁) ∈ U₁ :=
        ⟨⟨by norm_num, abs_le.mpr (hσ_ori_Icc hy₁)⟩, by linarith [hρ₁.1]⟩
      have hq₂ : ((1 / 2 : ℝ), σ_ori * y₂) ∈ U₁ :=
        ⟨⟨by norm_num, abs_le.mpr (hσ_ori_Icc hy₂)⟩, by linarith [hρ₁.1]⟩
      have hpair_eq := hInjU₁ hq₁ hq₂ hFeq
      have hmul_eq : σ_ori * y₁ = σ_ori * y₂ := congrArg Prod.snd hpair_eq
      calc y₁ = σ_ori * (σ_ori * y₁) := (hσ_ori_invol y₁).symm
        _ = σ_ori * (σ_ori * y₂) := by rw [hmul_eq]
        _ = y₂ := hσ_ori_invol y₂
    refine ⟨ρ₁, hρ₁, hInjU₁, hInjCenter, ?_⟩
    intro ρ₀ hρ₀
    have hCollarSing : ∀ p ∈ nobsCollar2D σ ρ₀, p ∈ diskSingSet F_norm → p.1 = -1 / 2 := by
      intro p hpCol hpSing
      have habs : |p.1 + 1 / 2| ≤ ρ₀ := by
        have hmul : |σ * (p.1 + 1 / 2)| ≤ ρ₀ := by
          rw [abs_of_nonneg hpCol.2.1]
          exact hpCol.2.2
        rwa [abs_mul, hσ_abs, one_mul] at hmul
      rcases hSingSplit hpSing with hVpos | hVneg | hRem
      · exfalso
        have hp1 := (hVertArc (1 / 2) hVpos).1
        have hhi := (abs_le.mp habs).2
        linarith [hρ₀.2, hρ₁.2]
      · exact (hVertArc (-1 / 2) hVneg).1
      · exfalso
        have hge := (hRemMargin p hRem).1
        linarith [hρ₀.2, hρ₁.1]
    refine ⟨?_, ?_, hCollarSing, ?_, ?_⟩
    · intro P hP p hp
      cases σ_side_sel
      · dsimp [σ, nobsSideSign] at hP ⊢
        have hP_rem : P ∈ remPairs := List.mem_append_left _ (List.mem_append_left _ hP)
        have hp_rem : p ∈ S_rem := by
          rcases hp with hp1 | hp2
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.1,
              List.mem_flatMap.mpr ⟨P, hP_rem, List.mem_cons_self⟩, hp1⟩
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.2,
              List.mem_flatMap.mpr ⟨P, hP_rem, List.mem_cons_of_mem _ List.mem_cons_self⟩, hp2⟩
        have hlt : p.1 < -1 / 2 := by
          rcases hp with hp1 | hp2
          · exact ((hSubL P hP).1 hp1).2
          · exact ((hSubL P hP).2 hp2).2
        have hge := (hRemMargin p hp_rem).1
        rw [abs_of_neg (by linarith)] at hge
        linarith [hρ₀.2]
      · dsimp [σ, nobsSideSign] at hP ⊢
        have hP_rem : P ∈ remPairs := List.mem_append_left _ (List.mem_append_right _ hP)
        have hp_rem : p ∈ S_rem := by
          rcases hp with hp1 | hp2
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.1,
              List.mem_flatMap.mpr ⟨P, hP_rem, List.mem_cons_self⟩, hp1⟩
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.2,
              List.mem_flatMap.mpr ⟨P, hP_rem, List.mem_cons_of_mem _ List.mem_cons_self⟩, hp2⟩
        have hgt : -1 / 2 < p.1 := by
          rcases hp with hp1 | hp2
          · exact ((hSubM P hP).1 hp1).2.1
          · exact ((hSubM P hP).2 hp2).2.1
        have hge := (hRemMargin p hp_rem).1
        rw [abs_of_pos (by linarith)] at hge
        linarith [hρ₀.2]
    · intro p hp q hq hpq hp_far hq_far hFeq
      have hp_sing : p ∈ diskSingSet F_norm := ⟨hp, q, hq, hpq.symm, hFeq⟩
      rcases hSingSplit hp_sing with hVpos | hVneg | hRem
      · exfalso
        obtain ⟨hp_x, hp_y⟩ := hVertArc (1 / 2) hVpos
        let r : ℝ × ℝ := (-1 / 2, σ_ori * p.2)
        have hr_sq : r ∈ closedSquare2 1 :=
          ⟨by dsimp [r]; norm_num, abs_le.mpr (hσ_ori_Icc hp_y)⟩
        have hp_pair : p = (1 / 2, p.2) := Prod.ext hp_x rfl
        have hFr : F_norm (mkCubePt p 0) = F_norm (mkCubePt r 0) := by
          rw [hp_pair]
          exact (hPairY_rev p.2 hp_y).symm
        rcases hNoTriple p hp q hq r hr_sq hFeq hFr with heq_pq | heq_pr | rfl
        · exact hpq heq_pq
        · have := congrArg Prod.fst heq_pr; dsimp [r] at this; linarith
        · dsimp [r] at hq_far; linarith [hρ₀.1]
      · exfalso
        have hp_x := (hVertArc (-1 / 2) hVneg).1
        rw [hp_x] at hp_far
        linarith [hρ₀.1]
      · rcases Set.mem_iUnion₂.mp hRem with ⟨S, hS, hpS⟩
        rcases List.mem_flatMap.mp hS with ⟨P, hP, hSP⟩
        rcases List.mem_append.mp hP with hLM | hStrad
        · rcases List.mem_append.mp hLM with hL' | hM'
          · cases σ_side_sel
            · exact Set.mem_iUnion₂.mpr ⟨S, List.mem_flatMap.mpr ⟨P, hL', hSP⟩, hpS⟩
            · exfalso
              dsimp [σ, nobsSideSign] at hp_far
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
              have hlt : p.1 < -1 / 2 := by
                rcases hSP with rfl | rfl
                · exact ((hSubL P hL').1 hpS).2
                · exact ((hSubL P hL').2 hpS).2
              linarith [hρ₀.1]
          · cases σ_side_sel
            · exfalso
              dsimp [σ, nobsSideSign] at hp_far
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
              have hgt : -1 / 2 < p.1 := by
                rcases hSP with rfl | rfl
                · exact ((hSubM P hM').1 hpS).2.1
                · exact ((hSubM P hM').2 hpS).2.1
              linarith [hρ₀.1]
            · exact Set.mem_iUnion₂.mpr ⟨S, List.mem_flatMap.mpr ⟨P, hM', hSP⟩, hpS⟩
        · exfalso
          obtain ⟨hM12, hM21⟩ := hArcMatch P hP
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
          rcases hSP with rfl | rfl
          · have hp_lt : p.1 < -1 / 2 := ((hSubS P hStrad).1 hpS).2
            obtain ⟨r, hr_mem, hFpr⟩ := hM12 p hpS
            have hr_sub := (hSubS P hStrad).2 hr_mem
            have hr_gt : -1 / 2 < r.1 := hr_sub.2.1
            rcases hNoTriple p hp q hq r hr_sub.1 hFeq hFpr with heq_pq | heq_pr | rfl
            · exact hpq heq_pq
            · have := congrArg Prod.fst heq_pr; linarith
            · cases σ_side_sel <;> { dsimp [nobsSideSign] at hp_far hq_far; linarith [hρ₀.1] }
          · have hp_gt : -1 / 2 < p.1 := ((hSubS P hStrad).2 hpS).2.1
            obtain ⟨r, hr_mem, hFrp⟩ := hM21 p hpS
            have hr_sub := (hSubS P hStrad).1 hr_mem
            have hr_lt : r.1 < -1 / 2 := hr_sub.2
            rcases hNoTriple p hp q hq r hr_sub.1 hFeq hFrp.symm with heq_pq | heq_pr | rfl
            · exact hpq heq_pq
            · have := congrArg Prod.fst heq_pr; linarith
            · cases σ_side_sel <;> { dsimp [nobsSideSign] at hp_far hq_far; linarith [hρ₀.1] }
    · intro q hq hq_far hq_le p hp hp_ge hFeq
      have hqp : q ≠ p := fun heq => by
        have := congrArg Prod.fst heq; linarith [hρ₁.1]
      have hpU : p ∈ U₁ := ⟨hp, by linarith [hρ₁.1]⟩
      have hp_sing : p ∈ diskSingSet F_norm := ⟨hp, q, hq, hqp, hFeq.symm⟩
      obtain ⟨hp_x, hp_y⟩ := hU₁Sing hpU hp_sing
      let r : ℝ × ℝ := (-1 / 2, σ_ori * p.2)
      have hr_sq : r ∈ closedSquare2 1 :=
        ⟨by dsimp [r]; norm_num, abs_le.mpr (hσ_ori_Icc hp_y)⟩
      have hp_pair : p = (1 / 2, p.2) := Prod.ext hp_x rfl
      have hFpr : F_norm (mkCubePt p 0) = F_norm (mkCubePt r 0) := by
        rw [hp_pair]
        exact (hPairY_rev p.2 hp_y).symm
      rcases hNoTriple p hp q hq r hr_sq hFeq.symm hFpr with rfl | heq_pr | rfl
      · exact hqp rfl
      · have := congrArg Prod.fst heq_pr; dsimp [r] at this; linarith
      · dsimp [r] at hq_far; linarith [hρ₀.1]
    · intro p hpCol q hq hpq hq_le hFeq
      have hp_sing : p ∈ diskSingSet F_norm := ⟨hpCol.1, q, hq, hpq.symm, hFeq⟩
      have hp_x : p.1 = -1 / 2 := hCollarSing p hpCol hp_sing
      have hp_y : p.2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hpCol.1.2
      let r : ℝ × ℝ := (1 / 2, σ_ori * p.2)
      have hr_sq : r ∈ closedSquare2 1 :=
        ⟨by dsimp [r]; norm_num, abs_le.mpr (hσ_ori_Icc hp_y)⟩
      have hp_pair : p = (-1 / 2, p.2) := Prod.ext hp_x rfl
      have hFpr : F_norm (mkCubePt p 0) = F_norm (mkCubePt r 0) := by
        rw [hp_pair]
        exact hPairY p.2 hp_y
      rcases hNoTriple p hpCol.1 q hq r hr_sq hFeq hFpr with heq_pq | heq_pr | rfl
      · exact hpq heq_pq
      · have := congrArg Prod.fst heq_pr; dsimp [r] at this; linarith
      · dsimp [r] at hq_le; linarith [hρ₁.1]

  have h_s4 : ∀ {n : ℕ} (W_carr : Set (Fin n → ℝ)) (F_norm : R3 → (Fin n → ℝ))
      (r_loc σ_ori ρ₁ : ℝ) (σ_side_sel : Bool),
      0 < r_loc →
      ContinuousOn F_norm (closedCube3 1) →
      Set.MapsTo F_norm (closedCube3 1) W_carr →
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F_norm x₁ = F_norm x₂ → x₁ = x₂) →
      (∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
        ∃ η_open : ℝ, 0 < η_open ∧ ∀ w ∈ W_carr, ‖w - F_norm x₀‖ < η_open →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F_norm x₁ = w) →
      (σ_ori = 1 ∨ σ_ori = -1) →
      ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0)) →
      Set.InjOn (fun p => F_norm (mkCubePt p 0)) {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1} →
      Set.InjOn (fun y => F_norm (mkCubePt (-1 / 2, y) 0)) (Set.Icc (-1 : ℝ) 1) →
      (let σ := nobsSideSign σ_side_sel
       (∀ ρ₀ ∈ Set.Ioc (0 : ℝ) ρ₁,
         (∀ q ∈ closedSquare2 1, ρ₀ ≤ σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
           ∀ p ∈ closedSquare2 1, 1 / 2 - ρ₁ / 2 ≤ p.1 →
             F_norm (mkCubePt q 0) ≠ F_norm (mkCubePt p 0)) ∧
         (∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ closedSquare2 1,
           p ≠ q → q.1 ≤ 1 / 2 - ρ₁ →
           F_norm (mkCubePt p 0) ≠ F_norm (mkCubePt q 0))) →
       ∃ (ρ₀ η_out η_in ε₀ : ℝ),
         ρ₀ ∈ Set.Ioc (0 : ℝ) ρ₁ ∧
         0 < η_in ∧ η_in ≤ η_out ∧ η_out ≤ 1 / 2 ∧
         0 < ε₀ ∧ ε₀ ≤ η_in / 4 ∧
         (let X₁ := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
          let X₁_in := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in}
          let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
          Set.InjOn F_norm X₁ ∧
          Set.InjOn F_norm X₂ ∧
          F_norm '' X₂ ⊆ F_norm '' {x : R3 | x ∈ X₁ ∧ x 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)} ∧
          (∀ q ∈ closedSquare2 1,
            ρ₀ ≤ σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
            F_norm (mkCubePt q 0) ∉ F_norm '' X₁_in) ∧
          (∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ closedSquare2 1,
            ρ₀ < σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
            ∀ s ∈ Set.Icc (-ε₀) ε₀, F_norm (mkCubePt p s) ≠ F_norm (mkCubePt q 0)))) := by
    intro n W_carr F_norm r_loc σ_ori ρ₁ σ_side_sel
      hr_loc hContF hMapsF hLocInj hSurj hσ_ori hρ₁ hPairY hInjU₁ hInjCenter
    dsimp only
    intro hZ0Sep
    let σ : ℝ := nobsSideSign σ_side_sel
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      cases σ_side_sel <;> simp [σ, nobsSideSign]
    have hσ_abs : |σ| = 1 := by
      rcases hσ_cases with h | h <;> simp [h]
    have hσ_ori_abs : ∀ {y : ℝ}, y ∈ Set.Icc (-1 : ℝ) 1 → |σ_ori * y| ≤ 1 := by
      intro y ⟨h1, h2⟩
      rcases hσ_ori with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hContMk : Continuous (fun z : (ℝ × ℝ) × ℝ => mkCubePt z.1 z.2) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    have hContMk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) :=
      hContMk.comp (continuous_id.prodMk continuous_const)
    have hMk_inj : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
      intro p q hEq
      exact Prod.ext (congrArg (fun x : R3 => x 0) hEq) (congrArg (fun x : R3 => x 1) hEq)
    have hMk_in_cube : ∀ {p : ℝ × ℝ} {z : ℝ},
        p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
      intro p z hp hz i
      fin_cases i
      · exact hp.1
      · exact hp.2
      · exact hz
    have hCoordLeNorm3 : ∀ (x y : R3) (i : Fin 3), |x i - y i| ≤ ‖x - y‖ := by
      intro x y i
      have h := PiLp.norm_apply_le (x - y) i
      rw [Real.norm_eq_abs] at h
      exact h
    have hSplitNorm : ∀ (x : R3) (p : ℝ × ℝ),
        ‖mkCubePt (x 0, x 1) 0 - mkCubePt p 0‖ ≤ ‖x - mkCubePt p 0‖ ∧
        |x 2| ≤ ‖x - mkCubePt p 0‖ ∧
        ‖x - mkCubePt p 0‖ ≤ ‖mkCubePt (x 0, x 1) 0 - mkCubePt p 0‖ + |x 2| := by
      intro x p
      have hsq1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - mkCubePt p 0)
      have hsq2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt (x 0, x 1) 0 - mkCubePt p 0)
      rw [Fin.sum_univ_three] at hsq1 hsq2
      have ha0 : ‖(x - mkCubePt p 0).ofLp 0‖ ^ 2 = (x 0 - p.1) ^ 2 := by
        change |x 0 - p.1| ^ 2 = (x 0 - p.1) ^ 2; exact sq_abs _
      have ha1 : ‖(x - mkCubePt p 0).ofLp 1‖ ^ 2 = (x 1 - p.2) ^ 2 := by
        change |x 1 - p.2| ^ 2 = (x 1 - p.2) ^ 2; exact sq_abs _
      have ha2 : ‖(x - mkCubePt p 0).ofLp 2‖ ^ 2 = |x 2| ^ 2 := by
        change |x 2 - 0| ^ 2 = |x 2| ^ 2; simp
      have hb0 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt p 0).ofLp 0‖ ^ 2 = (x 0 - p.1) ^ 2 := by
        change |x 0 - p.1| ^ 2 = (x 0 - p.1) ^ 2; exact sq_abs _
      have hb1 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt p 0).ofLp 1‖ ^ 2 = (x 1 - p.2) ^ 2 := by
        change |x 1 - p.2| ^ 2 = (x 1 - p.2) ^ 2; exact sq_abs _
      have hb2 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt p 0).ofLp 2‖ ^ 2 = 0 := by
        change |(0 : ℝ) - 0| ^ 2 = 0; norm_num
      rw [ha0, ha1, ha2] at hsq1
      rw [hb0, hb1, hb2] at hsq2
      have hn1 : 0 ≤ ‖x - mkCubePt p 0‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖mkCubePt (x 0, x 1) 0 - mkCubePt p 0‖ := norm_nonneg _
      have hn3 : 0 ≤ |x 2| := abs_nonneg _
      exact ⟨by nlinarith [sq_nonneg (|x 2|)],
        by nlinarith [sq_nonneg ‖mkCubePt (x 0, x 1) 0 - mkCubePt p 0‖],
        by nlinarith⟩
    have hMkDiffSq : ∀ (p q : ℝ × ℝ),
        ‖mkCubePt p 0 - mkCubePt q 0‖ ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
      intro p q
      have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt p 0 - mkCubePt q 0)
      rw [Fin.sum_univ_three] at hsq
      have h0 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 0‖ ^ 2 = (p.1 - q.1) ^ 2 := by
        change |p.1 - q.1| ^ 2 = (p.1 - q.1) ^ 2; exact sq_abs _
      have h1 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 1‖ ^ 2 = (p.2 - q.2) ^ 2 := by
        change |p.2 - q.2| ^ 2 = (p.2 - q.2) ^ 2; exact sq_abs _
      have h2 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 2‖ ^ 2 = 0 := by
        change |(0 : ℝ) - 0| ^ 2 = 0; norm_num
      linarith
    have hCompSq1 : IsCompact (closedSquare2 1) := by
      have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
        ext p
        simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
      rw [hEq]
      exact isCompact_Icc.prod isCompact_Icc
    have hClosedSq1 : IsClosed (closedSquare2 1) := hCompSq1.isClosed
    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hsq
      have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 := by
        change |x 0| ^ 2 ≤ 1; nlinarith [hx 0, abs_nonneg (x 0)]
      have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 := by
        change |x 1| ^ 2 ≤ 1; nlinarith [hx 1, abs_nonneg (x 1)]
      have h2 : ‖x.ofLp 2‖ ^ 2 ≤ 1 := by
        change |x 2| ^ 2 ≤ 1; nlinarith [hx 2, abs_nonneg (x 2)]
      nlinarith [norm_nonneg x]
    let S_prod : Set (R3 × R3) := closedCube3 1 ×ˢ closedCube3 1
    have hCompS : IsCompact S_prod := hCompCube1.prod hCompCube1
    have hClosedS : IsClosed S_prod := hCompS.isClosed
    let g_F : R3 × R3 → ℝ := fun z => ‖F_norm z.1 - F_norm z.2‖
    have hCont_gF : ContinuousOn g_F S_prod :=
      continuous_norm.comp_continuousOn
        ((hContF.comp continuous_fst.continuousOn (fun z hz => hz.1)).sub
          (hContF.comp continuous_snd.continuousOn (fun z hz => hz.2)))
    let B_far : Set (R3 × R3) :=
      (S_prod ∩ g_F ⁻¹' Set.Iic 0) ∩ {z : R3 × R3 | r_loc ≤ ‖z.1 - z.2‖}
    have hClosedBfar : IsClosed B_far :=
      (hCont_gF.preimage_isClosed_of_isClosed hClosedS isClosed_Iic).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd)))
    have hCompBfar : IsCompact B_far :=
      IsCompact.of_isClosed_subset hCompS hClosedBfar (fun z hz => hz.1.1)
    have hTubeInj : ∀ K : Set R3, K.Nonempty → IsCompact K → K ⊆ closedCube3 1 → Set.InjOn F_norm K →
        ∃ δ : ℝ, 0 < δ ∧ Set.InjOn F_norm {x : R3 | x ∈ closedCube3 1 ∧ ∃ k ∈ K, ‖x - k‖ ≤ δ} := by
      intro K hNeK hCompK _hSubK hInjK
      by_cases hBne : B_far.Nonempty
      · let φ : (R3 × R3) × (R3 × R3) → ℝ := fun w => max ‖w.1.1 - w.2.1‖ ‖w.1.2 - w.2.2‖
        have hContφ : Continuous φ :=
          (continuous_norm.comp ((continuous_fst.comp continuous_fst).sub
            (continuous_fst.comp continuous_snd))).max
            (continuous_norm.comp ((continuous_snd.comp continuous_fst).sub
              (continuous_snd.comp continuous_snd)))
        obtain ⟨⟨z₀, k₀⟩, ⟨hz₀, hk₀⟩, hMin⟩ :=
          (hCompBfar.prod (hCompK.prod hCompK)).exists_isMinOn
            (hBne.prod (hNeK.prod hNeK)) hContφ.continuousOn
        have hMin' : ∀ w ∈ B_far ×ˢ (K ×ˢ K), φ (z₀, k₀) ≤ φ w := isMinOn_iff.mp hMin
        have hpos : 0 < φ (z₀, k₀) := by
          have hnonneg : 0 ≤ φ (z₀, k₀) := le_trans (norm_nonneg _) (le_max_left _ _)
          rcases lt_or_eq_of_le hnonneg with hlt | heq
          · exact hlt
          · exfalso
            have h1 : ‖z₀.1 - k₀.1‖ ≤ 0 := by
              have := le_max_left ‖z₀.1 - k₀.1‖ ‖z₀.2 - k₀.2‖
              dsimp [φ] at heq; linarith
            have h2 : ‖z₀.2 - k₀.2‖ ≤ 0 := by
              have := le_max_right ‖z₀.1 - k₀.1‖ ‖z₀.2 - k₀.2‖
              dsimp [φ] at heq; linarith
            have hz1 : z₀.1 = k₀.1 :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
            have hz2 : z₀.2 = k₀.2 :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _)))
            have hFn0 : ‖F_norm z₀.1 - F_norm z₀.2‖ ≤ 0 := hz₀.1.2
            have hFeq : F_norm z₀.1 = F_norm z₀.2 :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hFn0 (norm_nonneg _)))
            rw [hz1, hz2] at hFeq
            have hk_eq : k₀.1 = k₀.2 := hInjK hk₀.1 hk₀.2 hFeq
            have hd : r_loc ≤ ‖z₀.1 - z₀.2‖ := hz₀.2
            rw [hz1, hz2, hk_eq, sub_self, norm_zero] at hd
            linarith
        refine ⟨φ (z₀, k₀) / 2, by linarith, ?_⟩
        rintro x₁ ⟨hx₁_c, k₁, hk₁, hd₁⟩ x₂ ⟨hx₂_c, k₂, hk₂, hd₂⟩ hFeq
        have hlt_loc : ‖x₁ - x₂‖ < r_loc := by
          by_contra hge
          have hx_far : (x₁, x₂) ∈ B_far := by
            refine ⟨⟨⟨hx₁_c, hx₂_c⟩, ?_⟩, not_lt.mp hge⟩
            change ‖F_norm x₁ - F_norm x₂‖ ≤ 0
            rw [hFeq, sub_self, norm_zero]
          have hle := hMin' ((x₁, x₂), (k₁, k₂)) ⟨hx_far, ⟨hk₁, hk₂⟩⟩
          have hmax : φ ((x₁, x₂), (k₁, k₂)) ≤ φ (z₀, k₀) / 2 := max_le hd₁ hd₂
          linarith
        exact hLocInj x₁ hx₁_c x₂ hx₂_c hlt_loc hFeq
      · rw [Set.not_nonempty_iff_eq_empty] at hBne
        refine ⟨1, by norm_num, ?_⟩
        rintro x₁ ⟨hx₁_c, _⟩ x₂ ⟨hx₂_c, _⟩ hFeq
        have hlt_loc : ‖x₁ - x₂‖ < r_loc := by
          by_contra hge
          have hx_far : (x₁, x₂) ∈ B_far := by
            refine ⟨⟨⟨hx₁_c, hx₂_c⟩, ?_⟩, not_lt.mp hge⟩
            change ‖F_norm x₁ - F_norm x₂‖ ≤ 0
            rw [hFeq, sub_self, norm_zero]
          rw [hBne] at hx_far
          exact hx_far
        exact hLocInj x₁ hx₁_c x₂ hx₂_c hlt_loc hFeq
    
    let U₁_2d : Set (ℝ × ℝ) := {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1}
    have hCompU1 : IsCompact U₁_2d :=
      IsCompact.of_isClosed_subset hCompSq1
        (hClosedSq1.inter (isClosed_le continuous_const continuous_fst))
        Set.inter_subset_left
    have hNeU1 : U₁_2d.Nonempty :=
      ⟨(1 / 2, 0), ⟨by norm_num, by norm_num⟩, by linarith [hρ₁.1]⟩
    let K₁ : Set R3 := (fun p => mkCubePt p 0) '' U₁_2d
    have hInjK1 : Set.InjOn F_norm K₁ := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      rw [hInjU₁ hp₁ hp₂ hEq]
    obtain ⟨δ₁, hδ₁, hInjTube1⟩ := hTubeInj K₁ (hNeU1.image _) (hCompU1.image hContMk0)
      (by rintro _ ⟨p, hp, rfl⟩; exact hMk_in_cube hp.1 (by norm_num)) hInjK1
    let η_out : ℝ := min (1 / 2) (δ₁ / 2)
    have hη_out_pos : 0 < η_out := lt_min (by norm_num) (by linarith)
    have hη_out_le_half : η_out ≤ 1 / 2 := min_le_left _ _
    have hη_out_le_δ₁ : η_out ≤ δ₁ := by
      have := min_le_right (1 / 2) (δ₁ / 2); dsimp [η_out]; linarith
    let X₁ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
    have hInj_X₁ : Set.InjOn F_norm X₁ := by
      refine hInjTube1.mono ?_
      intro x ⟨hxc, hx0, hx2⟩
      refine ⟨hxc, mkCubePt (x 0, x 1) 0, Set.mem_image_of_mem _ ⟨⟨hxc 0, hxc 1⟩, hx0⟩, ?_⟩
      have hsp := (hSplitNorm x (x 0, x 1)).2.2
      rw [sub_self, norm_zero, zero_add] at hsp
      exact le_trans hsp (le_trans hx2 hη_out_le_δ₁)
    
    let K₂ : Set R3 := (fun y : ℝ => mkCubePt (-1 / 2, y) 0) '' Set.Icc (-1 : ℝ) 1
    have hContCenter : Continuous (fun y : ℝ => mkCubePt (-1 / 2, y) 0) :=
      hContMk0.comp (continuous_const.prodMk continuous_id)
    have hNeIcc : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
    have hInjK2 : Set.InjOn F_norm K₂ := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hEq
      rw [hInjCenter hy₁ hy₂ hEq]
    obtain ⟨δ₂, hδ₂, hInjTube2⟩ := hTubeInj K₂ (hNeIcc.image _) (isCompact_Icc.image hContCenter)
      (by rintro _ ⟨y, hy, rfl⟩; exact hMk_in_cube ⟨by norm_num, abs_le.mpr hy⟩ (by norm_num))
      hInjK2
    let X₁_mid : Set R3 := {z : R3 | z ∈ X₁ ∧ z 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)}
    let r₁ : ℝ := min r_loc (min (ρ₁ / 2) (min (1 / 4) η_out))
    have hr₁_pos : 0 < r₁ :=
      lt_min hr_loc (lt_min (by linarith [hρ₁.1]) (lt_min (by norm_num) hη_out_pos))
    have hr₁_le_loc : r₁ ≤ r_loc := min_le_left _ _
    have hr₁_le_ρ₁ : r₁ ≤ ρ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr₁_le_qtr : r₁ ≤ 1 / 4 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr₁_le_η : r₁ ≤ η_out :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hLocalPull : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ_y : ℝ, 0 < ρ_y ∧
        ∀ x ∈ closedCube3 1, ‖x - mkCubePt (-1 / 2, y) 0‖ < ρ_y →
          F_norm x ∈ F_norm '' X₁_mid := by
      intro y hy
      let x₀ : R3 := mkCubePt (1 / 2, σ_ori * y) 0
      have hx₀_cube : x₀ ∈ closedCube3 1 :=
        hMk_in_cube ⟨by norm_num, hσ_ori_abs hy⟩ (by norm_num)
      have hx₀_z : |x₀ 2| < 1 := by change |(0 : ℝ)| < 1; norm_num
      obtain ⟨η_open, hη_open, hSurj_y⟩ := hSurj x₀ hx₀_cube hx₀_z r₁ hr₁_pos hr₁_le_loc
      have hy_cube : mkCubePt (-1 / 2, y) 0 ∈ closedCube3 1 :=
        hMk_in_cube ⟨by norm_num, abs_le.mpr hy⟩ (by norm_num)
      obtain ⟨ρ_y, hρ_y, hCont_y⟩ :=
        Metric.continuousOn_iff.mp hContF (mkCubePt (-1 / 2, y) 0) hy_cube η_open hη_open
      refine ⟨ρ_y, hρ_y, ?_⟩
      intro x hx hdist
      have hdist_F : ‖F_norm x - F_norm x₀‖ < η_open := by
        rw [← hPairY y hy, ← dist_eq_norm]
        exact hCont_y x hx (by rwa [dist_eq_norm])
      obtain ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq⟩ := hSurj_y (F_norm x) (hMapsF hx) hdist_F
      refine ⟨x₁, ?_, hx₁_eq⟩
      have hc0 : |x₁ 0 - 1 / 2| < r₁ := lt_of_le_of_lt (hCoordLeNorm3 x₁ x₀ 0) hx₁_lt
      have hc2 : |x₁ 2| < r₁ := by
        have h := lt_of_le_of_lt (hCoordLeNorm3 x₁ x₀ 2) hx₁_lt
        simpa [x₀, mkCubePt, BraidClosure.mkR3] using h
      rcases abs_lt.mp hc0 with ⟨hc0_lo, hc0_hi⟩
      refine ⟨⟨hx₁_cube, by linarith [hρ₁.1], by linarith⟩, ⟨by linarith, by linarith⟩⟩
    let ρ_fn : ℝ → ℝ := fun y =>
      if hy : y ∈ Set.Icc (-1 : ℝ) 1 then Classical.choose (hLocalPull y hy) else 1
    have hρ_props : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 < ρ_fn y ∧
        ∀ x ∈ closedCube3 1, ‖x - mkCubePt (-1 / 2, y) 0‖ < ρ_fn y →
          F_norm x ∈ F_norm '' X₁_mid := by
      intro y hy
      dsimp only [ρ_fn]
      simp only [hy, ↓reduceDIte]
      exact Classical.choose_spec (hLocalPull y hy)
    obtain ⟨b', hb'_sub, hb'_fin, hCovIcc⟩ :=
      isCompact_Icc.elim_finite_subcover_image
        (c := fun y => Metric.ball y (ρ_fn y / 2))
        (fun y _ => Metric.isOpen_ball)
        (by
          intro y hy
          refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
          rw [Metric.mem_ball, dist_self]
          linarith [(hρ_props y hy).1])
    let Fb := hb'_fin.toFinset
    have hFb_ne : Fb.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hNeIcc
      obtain ⟨y_i, hy_i, _⟩ := Set.mem_iUnion₂.mp (hCovIcc hy₀)
      exact ⟨y_i, hb'_fin.mem_toFinset.mpr hy_i⟩
    let r_cov : ℝ := Fb.inf' hFb_ne (fun y => ρ_fn y / 2)
    have hr_cov_pos : 0 < r_cov :=
      (Finset.lt_inf'_iff hFb_ne).mpr fun y hy => by
        linarith [(hρ_props y (hb'_sub (hb'_fin.mem_toFinset.mp hy))).1]
    let r_pull_eff : ℝ := min δ₂ (r_cov / 2)
    have hr_pull_pos : 0 < r_pull_eff := lt_min hδ₂ (by linarith)
    have hr_pull_le_δ₂ : r_pull_eff ≤ δ₂ := min_le_left _ _
    have hr_pull_le_cov : r_pull_eff ≤ r_cov / 2 := min_le_right _ _
    let ρ₀ : ℝ := min ρ₁ (r_pull_eff / 2)
    have hρ₀_pos : 0 < ρ₀ := lt_min hρ₁.1 (by linarith)
    have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := min_le_left _ _
    have hρ₀_le_pull : ρ₀ ≤ r_pull_eff / 2 := min_le_right _ _
    have hρ₀ : ρ₀ ∈ Set.Ioc (0 : ℝ) ρ₁ := ⟨hρ₀_pos, hρ₀_le_ρ₁⟩
    obtain ⟨hFarZ0, hCollarFarZ0⟩ := hZ0Sep ρ₀ hρ₀
    
    let K_far : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧ ρ₀ ≤ σ * (q.1 + 1 / 2) ∧ q.1 ≤ 1 / 2 - ρ₁}
    have hClosedKfar : IsClosed K_far :=
      hClosedSq1.inter
        ((isClosed_le continuous_const (continuous_const.mul (continuous_fst.add continuous_const))).inter
          (isClosed_le continuous_fst continuous_const))
    have hCompKfar : IsCompact K_far :=
      IsCompact.of_isClosed_subset hCompSq1 hClosedKfar (fun _ hq => hq.1)
    let X₁_in_top : Set R3 :=
      {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_out}
    have hClosedX1top : IsClosed X₁_in_top :=
      hClosedCube1.inter
        ((isClosed_le continuous_const (hCont_coord 0)).inter
          (isClosed_le (hCont_coord 2).abs continuous_const))
    have hCompX1top : IsCompact X₁_in_top :=
      IsCompact.of_isClosed_subset hCompCube1 hClosedX1top (fun _ hx => hx.1)
    let S_fi : Set ((ℝ × ℝ) × R3) := K_far ×ˢ X₁_in_top
    have hCompSfi : IsCompact S_fi := hCompKfar.prod hCompX1top
    have hClosedSfi : IsClosed S_fi := hCompSfi.isClosed
    let g_fi : (ℝ × ℝ) × R3 → ℝ := fun z => ‖F_norm (mkCubePt z.1 0) - F_norm z.2‖
    have hCont_gfi : ContinuousOn g_fi S_fi :=
      continuous_norm.comp_continuousOn
        ((hContF.comp (hContMk0.comp continuous_fst).continuousOn
            (fun z hz => hMk_in_cube hz.1.1 (by norm_num))).sub
          (hContF.comp continuous_snd.continuousOn (fun z hz => hz.2.1)))
    let B_fi : Set ((ℝ × ℝ) × R3) := S_fi ∩ g_fi ⁻¹' Set.Iic 0
    have hClosedBfi : IsClosed B_fi :=
      hCont_gfi.preimage_isClosed_of_isClosed hClosedSfi isClosed_Iic
    have hCompBfi : IsCompact B_fi :=
      IsCompact.of_isClosed_subset hCompSfi hClosedBfi Set.inter_subset_left
    have hExistsη_in : ∃ η_in : ℝ, 0 < η_in ∧ η_in ≤ η_out ∧
        ∀ q ∈ K_far, F_norm (mkCubePt q 0) ∉
          F_norm '' {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in} := by
      by_cases hBfi_ne : B_fi.Nonempty
      · obtain ⟨⟨q₀, x₀⟩, hz₀, hMin⟩ :=
          hCompBfi.exists_isMinOn hBfi_ne (((hCont_coord 2).comp continuous_snd).abs).continuousOn
        have hMin' : ∀ z ∈ B_fi, |x₀ 2| ≤ |z.2 2| := isMinOn_iff.mp hMin
        have hz2_pos : 0 < |x₀ 2| := by
          rcases lt_or_eq_of_le (abs_nonneg (x₀ 2)) with hlt | heq
          · exact hlt
          · exfalso
            have hx₀2 : x₀ 2 = 0 := abs_eq_zero.mp heq.symm
            have hx₀_eq : x₀ = mkCubePt (x₀ 0, x₀ 1) 0 := by
              ext i
              fin_cases i
              · rfl
              · rfl
              · exact hx₀2
            have hFn0 : ‖F_norm (mkCubePt q₀ 0) - F_norm x₀‖ ≤ 0 := hz₀.2
            have hFeq : F_norm (mkCubePt q₀ 0) = F_norm x₀ :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hFn0 (norm_nonneg _)))
            rw [hx₀_eq] at hFeq
            exact hFarZ0 q₀ hz₀.1.1.1 hz₀.1.1.2.1 hz₀.1.1.2.2 (x₀ 0, x₀ 1)
              ⟨hz₀.1.2.1 0, hz₀.1.2.1 1⟩ hz₀.1.2.2.1 hFeq
        let η_in : ℝ := min η_out (|x₀ 2| / 2)
        refine ⟨η_in, lt_min hη_out_pos (by linarith), min_le_left _ _, ?_⟩
        rintro q hq ⟨x, ⟨hxc, hx0, hx2⟩, hFeq⟩
        have hx_top : x ∈ X₁_in_top := ⟨hxc, hx0, le_trans hx2 (min_le_left _ _)⟩
        have hz_B : (q, x) ∈ B_fi := by
          refine ⟨⟨hq, hx_top⟩, ?_⟩
          change ‖F_norm (mkCubePt q 0) - F_norm x‖ ≤ 0
          rw [hFeq, sub_self, norm_zero]
        have hle := hMin' (q, x) hz_B
        have hx2_half : |x 2| ≤ |x₀ 2| / 2 := le_trans hx2 (min_le_right _ _)
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hBfi_ne
        refine ⟨η_out, hη_out_pos, le_rfl, ?_⟩
        rintro q hq ⟨x, hx_in, hFeq⟩
        have hz_B : (q, x) ∈ B_fi := by
          refine ⟨⟨hq, hx_in⟩, ?_⟩
          change ‖F_norm (mkCubePt q 0) - F_norm x‖ ≤ 0
          rw [hFeq, sub_self, norm_zero]
        rw [hBfi_ne] at hz_B
        exact hz_B
    obtain ⟨η_in, hη_in_pos, hη_in_le_out, hFarNoHit⟩ := hExistsη_in
    
    have hClosedCol2D : IsClosed (nobsCollar2D σ ρ₀) :=
      hClosedSq1.inter
        ((isClosed_le continuous_const (continuous_const.mul (continuous_fst.add continuous_const))).inter
          (isClosed_le (continuous_const.mul (continuous_fst.add continuous_const)) continuous_const))
    have hCompCol2D : IsCompact (nobsCollar2D σ ρ₀) :=
      IsCompact.of_isClosed_subset hCompSq1 hClosedCol2D (fun _ hp => hp.1)
    let S_cf : Set ((ℝ × ℝ) × ((ℝ × ℝ) × ℝ)) :=
      nobsCollar2D σ ρ₀ ×ˢ (K_far ×ˢ Set.Icc (-1 : ℝ) 1)
    have hCompScf : IsCompact S_cf := hCompCol2D.prod (hCompKfar.prod isCompact_Icc)
    have hClosedScf : IsClosed S_cf := hCompScf.isClosed
    let g_cf : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) → ℝ :=
      fun z => ‖F_norm (mkCubePt z.1 z.2.2) - F_norm (mkCubePt z.2.1 0)‖
    have hCont_gcf : ContinuousOn g_cf S_cf := by
      have h1 : Continuous (fun z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) => mkCubePt z.1 z.2.2) :=
        hContMk.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have h2 : Continuous (fun z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) => mkCubePt z.2.1 0) :=
        hContMk0.comp (continuous_fst.comp continuous_snd)
      exact continuous_norm.comp_continuousOn
        ((hContF.comp h1.continuousOn (fun z hz => hMk_in_cube hz.1.1 (abs_le.mpr hz.2.2))).sub
          (hContF.comp h2.continuousOn (fun z hz => hMk_in_cube hz.2.1.1 (by norm_num))))
    let C_col : Set ((ℝ × ℝ) × ((ℝ × ℝ) × ℝ)) :=
      (S_cf ∩ g_cf ⁻¹' Set.Iic 0) ∩
      {z | r_loc / 2 ≤ ‖mkCubePt z.1 0 - mkCubePt z.2.1 0‖}
    have hClosedCcol : IsClosed C_col :=
      (hCont_gcf.preimage_isClosed_of_isClosed hClosedScf isClosed_Iic).inter
        (isClosed_le continuous_const
          (continuous_norm.comp
            ((hContMk0.comp continuous_fst).sub
              (hContMk0.comp (continuous_fst.comp continuous_snd)))))
    have hCompCcol : IsCompact C_col :=
      IsCompact.of_isClosed_subset hCompScf hClosedCcol (fun _ hz => hz.1.1)
    have hExistsε_far : ∃ ε_far : ℝ, 0 < ε_far ∧ ∀ z ∈ C_col, ε_far < |z.2.2| := by
      by_cases hCne : C_col.Nonempty
      · obtain ⟨⟨p₀, q₀, s₀⟩, hz₀, hMin⟩ :=
          hCompCcol.exists_isMinOn hCne ((continuous_snd.comp continuous_snd).abs).continuousOn
        have hMin' : ∀ z ∈ C_col, |s₀| ≤ |z.2.2| := isMinOn_iff.mp hMin
        have hs₀_pos : 0 < |s₀| := by
          rcases lt_or_eq_of_le (abs_nonneg s₀) with hlt | heq
          · exact hlt
          · exfalso
            have hs₀_zero : s₀ = 0 := abs_eq_zero.mp heq.symm
            have hd_ge : r_loc / 2 ≤ ‖mkCubePt p₀ 0 - mkCubePt q₀ 0‖ := hz₀.2
            have hpq_ne : p₀ ≠ q₀ := by
              intro hpq
              rw [hpq, sub_self, norm_zero] at hd_ge
              linarith
            have hFn0 : ‖F_norm (mkCubePt p₀ s₀) - F_norm (mkCubePt q₀ 0)‖ ≤ 0 := hz₀.1.2
            have hFeq : F_norm (mkCubePt p₀ s₀) = F_norm (mkCubePt q₀ 0) :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hFn0 (norm_nonneg _)))
            rw [hs₀_zero] at hFeq
            exact hCollarFarZ0 p₀ hz₀.1.1.1 q₀ hz₀.1.1.2.1.1 hpq_ne hz₀.1.1.2.1.2.2 hFeq
        refine ⟨|s₀| / 2, by linarith, ?_⟩
        intro z hz
        have hle := hMin' z hz
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hCne
        refine ⟨1, by norm_num, ?_⟩
        intro z hz
        rw [hCne] at hz
        exact False.elim hz
    obtain ⟨ε_far, hε_far_pos, hε_far_sep⟩ := hExistsε_far
    let ε₀ : ℝ := min (η_in / 4) (min (r_pull_eff / 2) (min (r_loc / 4) ε_far))
    have hε₀_pos : 0 < ε₀ :=
      lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) hε_far_pos))
    have hε₀_le_η : ε₀ ≤ η_in / 4 := min_le_left _ _
    have hε₀_le_pull : ε₀ ≤ r_pull_eff / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε₀_le_loc : ε₀ ≤ r_loc / 4 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₀_le_far : ε₀ ≤ ε_far :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hε₀_le_one : ε₀ ≤ 1 := by linarith
    let X₂ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
    have hX₂DistCenter : ∀ x ∈ X₂, ‖x - mkCubePt (-1 / 2, x 1) 0‖ ≤ r_pull_eff := by
      intro x ⟨_hxc, hxcol, hx2⟩
      have habs0 : |x 0 + 1 / 2| ≤ ρ₀ := by
        have hmul : |σ * (x 0 + 1 / 2)| ≤ ρ₀ := by
          rw [abs_of_nonneg hxcol.2.1]; exact hxcol.2.2
        rwa [abs_mul, hσ_abs, one_mul] at hmul
      have hxy_norm : ‖mkCubePt (x 0, x 1) 0 - mkCubePt (-1 / 2, x 1) 0‖ = |x 0 + 1 / 2| := by
        have hsq := hMkDiffSq (x 0, x 1) (-1 / 2, x 1)
        have hsq' : ‖mkCubePt (x 0, x 1) 0 - mkCubePt (-1 / 2, x 1) 0‖ ^ 2 = |x 0 + 1 / 2| ^ 2 := by
          rw [sq_abs]
          dsimp only at hsq
          linear_combination hsq
        nlinarith [norm_nonneg (mkCubePt (x 0, x 1) 0 - mkCubePt (-1 / 2, x 1) 0),
          abs_nonneg (x 0 + 1 / 2)]
      have hsp := (hSplitNorm x (-1 / 2, x 1)).2.2
      rw [hxy_norm] at hsp
      linarith
    have hInj_X₂ : Set.InjOn F_norm X₂ := by
      refine hInjTube2.mono ?_
      intro x hx
      exact ⟨hx.1, mkCubePt (-1 / 2, x 1) 0,
        Set.mem_image_of_mem _ (abs_le.mp (hx.1 1)),
        le_trans (hX₂DistCenter x hx) hr_pull_le_δ₂⟩
    have hImgSub_mid : F_norm '' X₂ ⊆ F_norm '' X₁_mid := by
      rintro _ ⟨x, hx, rfl⟩
      have hy : x 1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx.1 1)
      obtain ⟨y_i, hy_i_b, hy_ball⟩ := Set.mem_iUnion₂.mp (hCovIcc hy)
      have hy_i_Fb : y_i ∈ Fb := hb'_fin.mem_toFinset.mpr hy_i_b
      have hy_i_Icc : y_i ∈ Set.Icc (-1 : ℝ) 1 := hb'_sub hy_i_b
      have hrcov_le : r_cov ≤ ρ_fn y_i / 2 := Finset.inf'_le (fun y => ρ_fn y / 2) hy_i_Fb
      have hyy_lt : |x 1 - y_i| < ρ_fn y_i / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
      have hmk_yy : ‖mkCubePt (-1 / 2, x 1) 0 - mkCubePt (-1 / 2, y_i) 0‖ = |x 1 - y_i| := by
        have hsq := hMkDiffSq (-1 / 2, x 1) (-1 / 2, y_i)
        have hsq' : ‖mkCubePt (-1 / 2, x 1) 0 - mkCubePt (-1 / 2, y_i) 0‖ ^ 2 = |x 1 - y_i| ^ 2 := by
          rw [sq_abs]
          dsimp only at hsq
          linear_combination hsq
        nlinarith [norm_nonneg (mkCubePt (-1 / 2, x 1) 0 - mkCubePt (-1 / 2, y_i) 0),
          abs_nonneg (x 1 - y_i)]
      have hx_yi : ‖x - mkCubePt (-1 / 2, y_i) 0‖ < ρ_fn y_i := by
        have htri : ‖x - mkCubePt (-1 / 2, y_i) 0‖ ≤
            ‖x - mkCubePt (-1 / 2, x 1) 0‖ +
            ‖mkCubePt (-1 / 2, x 1) 0 - mkCubePt (-1 / 2, y_i) 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub x (mkCubePt (-1 / 2, x 1) 0) (mkCubePt (-1 / 2, y_i) 0)
        rw [hmk_yy] at htri
        have hd_x := hX₂DistCenter x hx
        linarith
      exact (hρ_props y_i hy_i_Icc).2 x hx.1 hx_yi
    refine ⟨ρ₀, η_out, η_in, ε₀, hρ₀, hη_in_pos, hη_in_le_out, hη_out_le_half,
      hε₀_pos, hε₀_le_η, hInj_X₁, hInj_X₂, hImgSub_mid,
      fun q hq hq_far hq_le => hFarNoHit q ⟨hq, hq_far, hq_le⟩, ?_⟩
    intro p hpCol q hq hq_gt hq_le s hs hFeq
    have hs_abs : |s| ≤ ε₀ := abs_le.mpr hs
    have hps_cube : mkCubePt p s ∈ closedCube3 1 :=
      hMk_in_cube hpCol.1 (le_trans hs_abs hε₀_le_one)
    have hq0_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_in_cube hq (by norm_num)
    by_cases hd : ‖mkCubePt p 0 - mkCubePt q 0‖ < r_loc / 2
    · have hps_p0 : ‖mkCubePt p s - mkCubePt p 0‖ ≤ |s| := by
        have hsp := (hSplitNorm (mkCubePt p s) p).2.2
        have hmk_eq : mkCubePt ((mkCubePt p s) 0, (mkCubePt p s) 1) 0 = mkCubePt p 0 := rfl
        have hz_eq : (mkCubePt p s) 2 = s := rfl
        rw [hmk_eq, hz_eq, sub_self, norm_zero, zero_add] at hsp
        exact hsp
      have htri : ‖mkCubePt p s - mkCubePt q 0‖ ≤
          ‖mkCubePt p s - mkCubePt p 0‖ + ‖mkCubePt p 0 - mkCubePt q 0‖ :=
        norm_sub_le_norm_sub_add_norm_sub (mkCubePt p s) (mkCubePt p 0) (mkCubePt q 0)
      have hlt_loc : ‖mkCubePt p s - mkCubePt q 0‖ < r_loc := by linarith
      have hmk_eq := hLocInj (mkCubePt p s) hps_cube (mkCubePt q 0) hq0_cube hlt_loc hFeq
      have hpq_x : p.1 = q.1 := congrArg (fun x : R3 => x 0) hmk_eq
      have hp_le := hpCol.2.2
      rw [hpq_x] at hp_le
      linarith
    · have hs_Icc1 : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_trans hs_abs hε₀_le_one)
      have hz_C : (p, (q, s)) ∈ C_col := by
        refine ⟨⟨⟨hpCol, ⟨⟨hq, le_of_lt hq_gt, hq_le⟩, hs_Icc1⟩⟩, ?_⟩, not_lt.mp hd⟩
        change ‖F_norm (mkCubePt p s) - F_norm (mkCubePt q 0)‖ ≤ 0
        rw [hFeq, sub_self, norm_zero]
      have hgt_far : ε_far < |s| := hε_far_sep (p, (q, s)) hz_C
      linarith

  have h_s5 : ∀ (M : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ)
      (P₁ W : Set R3) (cells_W : List PolyCell3),
      IsValidCombMan3 M V →
      IsLocallyInjCombBicollar V F r_loc →
      IsCompact P₁ →
      P₁ ⊆ closedCube3 1 →
      Set.InjOn F P₁ →
      W ⊆ closedCube3 1 →
      IsPolyCellPartition W cells_W →
      Set.InjOn F W →
      F '' W ⊆ F '' P₁ →
      ∃ Φ : R3 → R3,
        IsPiecewiseAffineMapOn W Φ ∧
        Set.InjOn Φ W ∧
        Set.MapsTo Φ W P₁ ∧
        (∀ y ∈ W, F (Φ y) = F y) := by
    intro M V F r_loc P₁ W cells_W hValidV hBic hCompP1 hP1Sub hInjP1 hWSub hPartW hInjW hImgSub
    rcases hBic with ⟨hr_loc, hContF, _hMapsF, ⟨cells_F, hPartF, hAffF⟩, _hPropF, hLocInj⟩
    haveI : CompactSpace P₁ := isCompact_iff_compactSpace.mp hCompP1
    let f_sub : P₁ → F '' P₁ := fun x => ⟨F x.1, Set.mem_image_of_mem F x.2⟩
    have hCont_fsub : Continuous f_sub :=
      Continuous.subtype_mk
        ((hContF.mono hP1Sub).comp_continuous continuous_subtype_val (fun x => x.2)) _
    have hBij_fsub : Function.Bijective f_sub := by
      refine ⟨?_, ?_⟩
      · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
        exact Subtype.ext (hInjP1 hx₁ hx₂ (Subtype.mk.inj hEq))
      · rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    let e_P1 : P₁ ≃ F '' P₁ := Equiv.ofBijective f_sub hBij_fsub
    have hCont_eP1 : Continuous e_P1 := hCont_fsub
    let hHomeo : P₁ ≃ₜ F '' P₁ := hCont_eP1.homeoOfEquivCompactToT2
    let Φ : R3 → R3 := fun y =>
      if hy : y ∈ W then (hHomeo.symm ⟨F y, hImgSub (Set.mem_image_of_mem F hy)⟩).1 else 0
    have hMapsΦ : Set.MapsTo Φ W P₁ := by
      intro y hy
      dsimp only [Φ]
      simp only [hy, ↓reduceDIte]
      exact (hHomeo.symm ⟨F y, hImgSub (Set.mem_image_of_mem F hy)⟩).2
    have hEqFΦ : ∀ y ∈ W, F (Φ y) = F y := by
      intro y hy
      dsimp only [Φ]
      simp only [hy, ↓reduceDIte]
      let z : F '' P₁ := ⟨F y, hImgSub (Set.mem_image_of_mem F hy)⟩
      have h1 : hHomeo (hHomeo.symm z) = z := hHomeo.apply_symm_apply z
      exact congrArg Subtype.val h1
    have hInjΦ : Set.InjOn Φ W := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hFeq : F y₁ = F y₂ := by
        rw [← hEqFΦ y₁ hy₁, ← hEqFΦ y₂ hy₂, hEq]
      exact hInjW hy₁ hy₂ hFeq
    have hContΦ : ContinuousOn Φ W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hDomEq : W.domRestrict Φ = fun y : W =>
          (hHomeo.symm ⟨F y.1, hImgSub (Set.mem_image_of_mem F y.2)⟩).1 := by
        funext y
        change Φ y.1 = _
        dsimp only [Φ]
        simp only [y.2, ↓reduceDIte]
      rw [hDomEq]
      exact continuous_subtype_val.comp (hHomeo.continuous_invFun.comp
        (Continuous.subtype_mk
          ((hContF.mono hWSub).comp_continuous continuous_subtype_val (fun y => y.2)) _))
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 := add_le_add
            (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hClosedW : IsClosed W := by
      have hEq : W = ⋃ H ∈ ({K : PolyCell3 | K ∈ cells_W} : Set PolyCell3), polyCellSet H := by
        rw [hPartW.2.2]
        ext x; simp
      rw [hEq]
      exact (List.finite_toSet cells_W).isClosed_biUnion fun H _ => hClosedCell H
    have hBallInClosedCover : ∀ (U : Set R3) (L : List (Set R3)),
        IsOpen U → U.Nonempty → (∀ S ∈ L, IsClosed S) → (∀ x ∈ U, ∃ S ∈ L, x ∈ S) →
        ∃ S ∈ L, ∃ (y : R3) (δ : ℝ), 0 < δ ∧ Metric.ball y δ ⊆ U ∧ Metric.ball y δ ⊆ S := by
      intro U L
      induction L generalizing U with
      | nil =>
        intro _ hNe _ hCov
        obtain ⟨x, hx⟩ := hNe
        obtain ⟨_, hmem, _⟩ := hCov x hx
        cases hmem
      | cons S₀ rest ih =>
        intro hOpenU hNeU hCl hCov
        by_cases hSub0 : U ⊆ S₀
        · obtain ⟨y, hy⟩ := hNeU
          obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hOpenU y hy
          exact ⟨S₀, List.mem_cons_self, y, δ, hδ, hB, Set.Subset.trans hB hSub0⟩
        · obtain ⟨x, hxU, hxNot0⟩ := Set.not_subset.mp hSub0
          let U' : Set R3 := U \ S₀
          have hOpenU' : IsOpen U' := hOpenU.sdiff (hCl S₀ List.mem_cons_self)
          have hNeU' : U'.Nonempty := ⟨x, hxU, hxNot0⟩
          have hCl' : ∀ S ∈ rest, IsClosed S := fun S hS => hCl S (List.mem_cons_of_mem _ hS)
          have hCov' : ∀ z ∈ U', ∃ S ∈ rest, z ∈ S := by
            intro z ⟨hzU, hzNot0⟩
            obtain ⟨S, hSL, hzS⟩ := hCov z hzU
            rcases List.mem_cons.mp hSL with rfl | hSrest
            · exact absurd hzS hzNot0
            · exact ⟨S, hSrest, hzS⟩
          obtain ⟨S, hSrest, y, δ, hδ, hBU', hBS⟩ := ih U' hOpenU' hNeU' hCl' hCov'
          exact ⟨S, List.mem_cons_of_mem _ hSrest, y, δ, hδ,
            Set.Subset.trans hBU' Set.sdiff_subset, hBS⟩
    let geomLin : (Fin V.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := V.geomMap
      map_add' := fun x y => by
        simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum]
    }
    have hCellInv : ∀ i : Fin cells_F.length,
        ∃ (A_H : R3 →ᵃ[ℝ] (Fin V.n → ℝ)) (L_H L_H_inv : R3 →ᵃ[ℝ] R3),
          Set.EqOn F A_H (polyCellSet (cells_F[i.val]'i.isLt)) ∧
          (∀ x : R3, L_H x = V.geomMap (A_H x)) ∧
          (∀ x : R3, L_H_inv (L_H x) = x) := by
      intro i
      let H := cells_F[i.val]'i.isLt
      have hH : H ∈ cells_F := List.getElem_mem i.isLt
      obtain ⟨⟨A_H, hEqA⟩, ⟨t_H, ht_H, hSubSimp⟩⟩ := hAffF H hH
      let L_H : R3 →ᵃ[ℝ] R3 := geomLin.toAffineMap.comp A_H
      obtain ⟨x₀, hx₀_int⟩ := hPartF.1 H hH
      obtain ⟨r₀, hr₀, hBall₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      let ρ : ℝ := min (r₀ / 2) (r_loc / 4)
      have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
      have hρ_le_r0 : ρ ≤ r₀ / 2 := min_le_left _ _
      have hρ_le_loc : ρ ≤ r_loc / 4 := min_le_right _ _
      have hCellSubCube : polyCellSet H ⊆ closedCube3 1 := by
        intro x hx
        rw [hPartF.2.2]
        exact ⟨H, hH, hx⟩
      have hBallSubH : Metric.ball x₀ ρ ⊆ polyCellSet H :=
        Set.Subset.trans (Metric.ball_subset_ball (by linarith))
          (Set.Subset.trans hBall₀ interior_subset)
      have hInjBall : Set.InjOn L_H (Metric.ball x₀ ρ) := by
        intro u hu v hv hLeq
        have huH : u ∈ polyCellSet H := hBallSubH hu
        have hvH : v ∈ polyCellSet H := hBallSubH hv
        have huStar : F u ∈ V.closedStar t_H.1 :=
          ⟨t_H, ht_H, by simp [tetFinset], hSubSimp (Set.mem_image_of_mem F huH)⟩
        have hvStar : F v ∈ V.closedStar t_H.1 :=
          ⟨t_H, ht_H, by simp [tetFinset], hSubSimp (Set.mem_image_of_mem F hvH)⟩
        have hGeomEq : V.geomMap (F u) = V.geomMap (F v) := by
          rw [hEqA huH, hEqA hvH]
          exact hLeq
        have hFeq : F u = F v := (hValidV.2.2.2.2.1 t_H.1) huStar hvStar hGeomEq
        have hdist_uv : ‖u - v‖ < r_loc := by
          have htri : ‖u - v‖ ≤ ‖u - x₀‖ + ‖x₀ - v‖ := norm_sub_le_norm_sub_add_norm_sub u x₀ v
          have hu_lt : ‖u - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          have hv_lt : ‖x₀ - v‖ < ρ := by
            rw [norm_sub_rev]
            simpa [Metric.mem_ball, dist_eq_norm] using hv
          linarith
        exact hLocInj u (hCellSubCube huH) v (hCellSubCube hvH) hdist_uv hFeq
      have hInjLin : Function.Injective L_H.linear := by
        intro d₁ d₂ hLinEq
        by_contra hne
        let d : R3 := d₁ - d₂
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
        have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        have hd_ker : L_H.linear d = 0 := by
          dsimp [d]; rw [map_sub, hLinEq, sub_self]
        let s : ℝ := ρ / (2 * ‖d‖)
        have hs_pos : 0 < s := div_pos hρ_pos (by linarith)
        have hx0_ball : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ_pos
        have hxd_ball : (s • d) +ᵥ x₀ ∈ Metric.ball x₀ ρ := by
          rw [vadd_eq_add, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_pos)]
          have : s * ‖d‖ = ρ / 2 := by dsimp [s]; field_simp [ne_of_gt hd_pos]
          linarith
        have hL_eq : L_H ((s • d) +ᵥ x₀) = L_H x₀ := by
          rw [L_H.map_vadd x₀ (s • d), map_smul, hd_ker, smul_zero, zero_vadd]
        have hvadd_eq : (s • d) +ᵥ x₀ = x₀ := hInjBall hxd_ball hx0_ball hL_eq
        have hsd0 : s • d = 0 := by
          rw [vadd_eq_add] at hvadd_eq
          simpa using congrArg (fun z : R3 => z - x₀) hvadd_eq
        rcases smul_eq_zero.mp hsd0 with hs0 | hd0
        · linarith
        · exact hd_ne hd0
      have hBijLin : Function.Bijective L_H.linear :=
        ⟨hInjLin, LinearMap.injective_iff_surjective.mp hInjLin⟩
      let e_H : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofBijective L_H.linear hBijLin
      let L_H_inv : R3 →ᵃ[ℝ] R3 :=
        e_H.symm.toAffineMap + AffineMap.const ℝ R3 (-e_H.symm (L_H 0))
      refine ⟨A_H, L_H, L_H_inv, hEqA, fun _ => rfl, ?_⟩
      intro x
      have hx_dec : L_H x = L_H.linear x + L_H 0 := by
        simpa using L_H.map_vadd (0 : R3) x
      change e_H.symm (L_H x) + -e_H.symm (L_H 0) = x
      rw [hx_dec, map_add]
      have hex : e_H.symm (L_H.linear x) = x := e_H.symm_apply_apply x
      rw [hex]
      abel
    let A_idx : Fin cells_F.length → (R3 →ᵃ[ℝ] (Fin V.n → ℝ)) :=
      fun i => Classical.choose (hCellInv i)
    let L_idx : Fin cells_F.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (Classical.choose_spec (hCellInv i))
    let Linv_idx : Fin cells_F.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hCellInv i)))
    have hIdxProps : ∀ i : Fin cells_F.length,
        Set.EqOn F (A_idx i) (polyCellSet (cells_F[i.val]'i.isLt)) ∧
        (∀ x : R3, L_idx i x = V.geomMap (A_idx i x)) ∧
        (∀ x : R3, Linv_idx i (L_idx i x) = x) :=
      fun i => Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hCellInv i)))
    have hPullPlaneIff : ∀ (M_aff : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (y : R3),
        inner ℝ (pullbackPlane3 M_aff q).1 y ≤ (pullbackPlane3 M_aff q).2 ↔
        inner ℝ q.1 (M_aff y) ≤ q.2 := by
      intro M_aff q y
      have hm : M_aff y = M_aff.linear y + M_aff 0 := by
        simpa using M_aff.map_vadd (0 : R3) y
      dsimp [pullbackPlane3]
      rw [LinearMap.adjoint_inner_left, hm, inner_add_right]
      constructor <;> intro hle <;> linarith
    have hSplitOneProps : ∀ (p : R3 × ℝ) (H : PolyCell3),
        (interior (polyCellSet H)).Nonempty →
        let S := ocSplitPolyCellByPlane p H
        (∀ K ∈ S, (interior (polyCellSet K)).Nonempty ∧
          polyCellSet K ⊆ polyCellSet H ∧
          ((∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y))) ∧
        (∀ i j : Fin S.length, i ≠ j →
          Disjoint (interior (polyCellSet (S[i.val]'i.isLt)))
                   (interior (polyCellSet (S[j.val]'j.isLt)))) ∧
        polyCellSet H = {x : R3 | ∃ K ∈ S, x ∈ polyCellSet K} := by
      intro p H hNeIntH
      by_cases hp0 : p.1 = 0
      · have hS_eq : ocSplitPolyCellByPlane p H = [H] := by
          simp [ocSplitPolyCellByPlane, hp0]
        refine ⟨?_, ?_, ?_⟩
        · intro K hK
          rw [hS_eq, List.mem_singleton] at hK
          subst hK
          refine ⟨hNeIntH, Set.Subset.rfl, ?_⟩
          rcases le_total 0 p.2 with hle | hge
          · left; intro y _; rw [hp0, inner_zero_left]; exact hle
          · right; intro y _; rw [hp0, inner_zero_left]; exact hge
        · intro i j hij
          have hlen : (ocSplitPolyCellByPlane p H).length = 1 := by rw [hS_eq]; rfl
          omega
        · rw [hS_eq]
          ext x; simp
      · let H₁ : PolyCell3 := H ++ [p]
        let H₂ : PolyCell3 := H ++ [(-p.1, -p.2)]
        have hSet1 : polyCellSet H₁ = {x ∈ polyCellSet H | inner ℝ p.1 x ≤ p.2} := by
          ext x
          simp only [H₁, polyCellSet, List.mem_append, List.mem_singleton, Set.mem_ofPred_eq]
          exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), h p (Or.inr rfl)⟩,
            fun ⟨hH', hp'⟩ q hq => hq.elim (hH' q) (fun hqp => hqp ▸ hp')⟩
        have hSet2 : polyCellSet H₂ = {x ∈ polyCellSet H | p.2 ≤ inner ℝ p.1 x} := by
          ext x
          simp only [H₂, polyCellSet, List.mem_append, List.mem_singleton, Set.mem_ofPred_eq,
            inner_neg_left]
          constructor
          · intro h
            refine ⟨fun q hq => h q (Or.inl hq), ?_⟩
            have := h (-p.1, -p.2) (Or.inr rfl)
            simp only [inner_neg_left] at this
            linarith
          · rintro ⟨hH', hp'⟩ q (hq | rfl)
            · exact hH' q hq
            · simp only [inner_neg_left]; linarith
        have hDisj12 : Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          have hle1 : inner ℝ p.1 x ≤ p.2 := by
            have := interior_subset hx1; rw [hSet1] at this; exact this.2
          have hle2 : p.2 ≤ inner ℝ p.1 x := by
            have := interior_subset hx2; rw [hSet2] at this; exact this.2
          have heq_px : inner ℝ p.1 x = p.2 := le_antisymm hle1 hle2
          obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx1
          have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let δ : ℝ := r / (2 * ‖p.1‖)
          have hδ : 0 < δ := div_pos hr (by linarith)
          have hy_ball : x + δ • p.1 ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ)]
            have : δ * ‖p.1‖ = r / 2 := by dsimp [δ]; field_simp [ne_of_gt hp_pos]
            linarith
          have hy_H1 : x + δ • p.1 ∈ polyCellSet H₁ := interior_subset (hBall hy_ball)
          rw [hSet1] at hy_H1
          have hy_le := hy_H1.2
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq_px] at hy_le
          have hsq_pos : 0 < ‖p.1‖ ^ 2 := sq_pos_of_pos hp_pos
          nlinarith
        have hEmpty1_imp : ¬ (interior (polyCellSet H₁)).Nonempty →
            ∀ y ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 y := by
          intro hNot1 y hy
          by_contra hlt_not
          have hlt : inner ℝ p.1 y < p.2 := not_le.mp hlt_not
          obtain ⟨x₀, hx₀⟩ := hNeIntH
          have hContLine : Continuous (fun t : ℝ => inner ℝ p.1 ((1 - t) • y + t • x₀)) :=
            continuous_const.inner
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))
          have hAt0 : inner ℝ p.1 (((1 : ℝ) - 0) • y + (0 : ℝ) • x₀) < p.2 := by simpa using hlt
          obtain ⟨δ, hδ, hBall_t⟩ :=
            Metric.isOpen_iff.mp ((isOpen_lt continuous_id continuous_const).preimage hContLine)
              0 hAt0
          let t₀ : ℝ := min (δ / 2) (1 / 2)
          have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
          have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
            linarith [min_le_left (δ / 2) (1 / 2)]
          have hz_lt : inner ℝ p.1 ((1 - t₀) • y + t₀ • x₀) < p.2 := hBall_t ht₀_ball
          have hz_intH : (1 - t₀) • y + t₀ • x₀ ∈ interior (polyCellSet H) :=
            Convex.combo_self_interior_mem_interior (hConvCell H) hy hx₀
              (by linarith) ht₀_pos (by ring)
          let O_sub : Set R3 := interior (polyCellSet H) ∩ {x : R3 | inner ℝ p.1 x < p.2}
          have hOpenO : IsOpen O_sub :=
            isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
          have hSubO : O_sub ⊆ polyCellSet H₁ := by
            rw [hSet1]
            intro x ⟨hx_i, hx_lt⟩
            exact ⟨interior_subset hx_i, le_of_lt hx_lt⟩
          exact hNot1 ⟨(1 - t₀) • y + t₀ • x₀, mem_interior.mpr ⟨O_sub, hSubO, hOpenO, hz_intH, hz_lt⟩⟩
        have hEmpty2_imp : ¬ (interior (polyCellSet H₂)).Nonempty →
            ∀ y ∈ polyCellSet H, inner ℝ p.1 y ≤ p.2 := by
          intro hNot2 y hy
          by_contra hgt_not
          have hgt : p.2 < inner ℝ p.1 y := not_le.mp hgt_not
          obtain ⟨x₀, hx₀⟩ := hNeIntH
          have hContLine : Continuous (fun t : ℝ => inner ℝ p.1 ((1 - t) • y + t • x₀)) :=
            continuous_const.inner
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))
          have hAt0 : p.2 < inner ℝ p.1 (((1 : ℝ) - 0) • y + (0 : ℝ) • x₀) := by simpa using hgt
          obtain ⟨δ, hδ, hBall_t⟩ :=
            Metric.isOpen_iff.mp ((isOpen_lt continuous_const continuous_id).preimage hContLine)
              0 hAt0
          let t₀ : ℝ := min (δ / 2) (1 / 2)
          have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
          have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
            linarith [min_le_left (δ / 2) (1 / 2)]
          have hz_gt : p.2 < inner ℝ p.1 ((1 - t₀) • y + t₀ • x₀) := hBall_t ht₀_ball
          have hz_intH : (1 - t₀) • y + t₀ • x₀ ∈ interior (polyCellSet H) :=
            Convex.combo_self_interior_mem_interior (hConvCell H) hy hx₀
              (by linarith) ht₀_pos (by ring)
          let O_sub : Set R3 := interior (polyCellSet H) ∩ {x : R3 | p.2 < inner ℝ p.1 x}
          have hOpenO : IsOpen O_sub :=
            isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
          have hSubO : O_sub ⊆ polyCellSet H₂ := by
            rw [hSet2]
            intro x ⟨hx_i, hx_gt⟩
            exact ⟨interior_subset hx_i, le_of_lt hx_gt⟩
          exact hNot2 ⟨(1 - t₀) • y + t₀ • x₀, mem_interior.mpr ⟨O_sub, hSubO, hOpenO, hz_intH, hz_gt⟩⟩
        by_cases h1 : (interior (polyCellSet H₁)).Nonempty <;>
          by_cases h2 : (interior (polyCellSet H₂)).Nonempty
        · have hS_eq : ocSplitPolyCellByPlane p H = [H₁, H₂] := by
            simp [ocSplitPolyCellByPlane, hp0, H₁, H₂, h1, h2]
          refine ⟨?_, ?_, ?_⟩
          · intro K hK
            rw [hS_eq] at hK
            rcases List.mem_cons.mp hK with rfl | hK2
            · exact ⟨h1, by rw [hSet1]; exact fun x hx => hx.1,
                Or.inl fun y hy => by rw [hSet1] at hy; exact hy.2⟩
            · rw [List.mem_singleton] at hK2; subst hK2
              exact ⟨h2, by rw [hSet2]; exact fun x hx => hx.1,
                Or.inr fun y hy => by rw [hSet2] at hy; exact hy.2⟩
          · intro i j hij
            have hi : i.val < 2 := by simpa [hS_eq] using i.isLt
            have hj : j.val < 2 := by simpa [hS_eq] using j.isLt
            change Disjoint (interior (polyCellSet ((ocSplitPolyCellByPlane p H)[i.val]'i.isLt)))
              (interior (polyCellSet ((ocSplitPolyCellByPlane p H)[j.val]'j.isLt)))
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1 <;>
              rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
            · exfalso; exact hij (Fin.ext (by omega))
            · simp only [hS_eq, hi0, hj1]; exact hDisj12
            · simp only [hS_eq, hi1, hj0]; exact hDisj12.symm
            · exfalso; exact hij (Fin.ext (by omega))
          · rw [hS_eq]
            ext x
            simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro hx
              rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
              · refine ⟨H₁, Or.inl rfl, ?_⟩
                rw [hSet1]; exact ⟨hx, hle⟩
              · refine ⟨H₂, Or.inr rfl, ?_⟩
                rw [hSet2]; exact ⟨hx, hge⟩
            · rintro ⟨K, rfl | rfl, hx⟩
              · rw [hSet1] at hx; exact hx.1
              · rw [hSet2] at hx; exact hx.1
        · have hS_eq : ocSplitPolyCellByPlane p H = [H₁] := by
            simp [ocSplitPolyCellByPlane, hp0, H₁, H₂, h1, h2]
          have hEqH1 : polyCellSet H = polyCellSet H₁ := by
            rw [hSet1]
            ext x
            exact ⟨fun hx => ⟨hx, hEmpty2_imp h2 x hx⟩, fun hx => hx.1⟩
          refine ⟨?_, ?_, ?_⟩
          · intro K hK
            rw [hS_eq, List.mem_singleton] at hK; subst hK
            exact ⟨h1, by rw [← hEqH1], Or.inl fun y hy => by rw [hSet1] at hy; exact hy.2⟩
          · intro i j hij
            have hi : i.val < 1 := by simpa [hS_eq] using i.isLt
            have hj : j.val < 1 := by simpa [hS_eq] using j.isLt
            exfalso; exact hij (Fin.ext (by omega))
          · rw [hS_eq]; ext x; simp [hEqH1]
        · have hS_eq : ocSplitPolyCellByPlane p H = [H₂] := by
            simp [ocSplitPolyCellByPlane, hp0, H₁, H₂, h1, h2]
          have hEqH2 : polyCellSet H = polyCellSet H₂ := by
            rw [hSet2]
            ext x
            exact ⟨fun hx => ⟨hx, hEmpty1_imp h1 x hx⟩, fun hx => hx.1⟩
          refine ⟨?_, ?_, ?_⟩
          · intro K hK
            rw [hS_eq, List.mem_singleton] at hK; subst hK
            exact ⟨h2, by rw [← hEqH2], Or.inr fun y hy => by rw [hSet2] at hy; exact hy.2⟩
          · intro i j hij
            have hi : i.val < 1 := by simpa [hS_eq] using i.isLt
            have hj : j.val < 1 := by simpa [hS_eq] using j.isLt
            exfalso; exact hij (Fin.ext (by omega))
          · rw [hS_eq]; ext x; simp [hEqH2]
        · exfalso
          have hEqH1 : polyCellSet H = polyCellSet H₁ := by
            rw [hSet1]
            ext x
            exact ⟨fun hx => ⟨hx, hEmpty2_imp h2 x hx⟩, fun hx => hx.1⟩
          rw [← hEqH1] at h1
          exact h1 hNeIntH
    have hPairwiseAppend : ∀ {L₁ L₂ : List PolyCell3},
        (∀ i j : Fin L₁.length, i ≠ j →
          Disjoint (interior (polyCellSet (L₁[i.val]'i.isLt)))
                   (interior (polyCellSet (L₁[j.val]'j.isLt)))) →
        (∀ i j : Fin L₂.length, i ≠ j →
          Disjoint (interior (polyCellSet (L₂[i.val]'i.isLt)))
                   (interior (polyCellSet (L₂[j.val]'j.isLt)))) →
        (∀ A ∈ L₁, ∀ B ∈ L₂, Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))) →
        ∀ i j : Fin (L₁ ++ L₂).length, i ≠ j →
          Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
                   (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt))) := by
      intro L₁ L₂ hP₁ hP₂ hCross i j hij
      have hi_len : i.val < L₁.length + L₂.length := by simpa [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by simpa [List.length_append] using j.isLt
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun h => hij (Fin.ext (Fin.mk.inj h))
      · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hCross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact (hCross _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
      · have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂ ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ fun h => ?_
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    have hSplitListProps : ∀ (p : R3 × ℝ) (L : List PolyCell3) (X : Set R3),
        IsPolyCellPartition X L →
        IsPolyCellPartition X (ocSplitPolyCellsList p L) ∧
        ∀ K ∈ ocSplitPolyCellsList p L,
          (∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
          ((∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y)) := by
      intro p L
      induction L with
      | nil =>
        intro X hPart
        refine ⟨⟨by simp [ocSplitPolyCellsList], by simp [ocSplitPolyCellsList], ?_⟩,
          by simp [ocSplitPolyCellsList]⟩
        simpa [ocSplitPolyCellsList] using hPart.2.2
      | cons H₀ rest ih =>
        intro X hPart
        have hNe0 : (interior (polyCellSet H₀)).Nonempty := hPart.1 H₀ List.mem_cons_self
        have hNeRest : ∀ H ∈ rest, (interior (polyCellSet H)).Nonempty :=
          fun H hH => hPart.1 H (List.mem_cons_of_mem _ hH)
        have hDisjRest : ∀ i j : Fin rest.length, i ≠ j →
            Disjoint (interior (polyCellSet (rest[i.val]'i.isLt)))
                     (interior (polyCellSet (rest[j.val]'j.isLt))) := by
          intro i j hij
          have h1 : i.val + 1 < (H₀ :: rest).length := Nat.succ_lt_succ i.isLt
          have h2 : j.val + 1 < (H₀ :: rest).length := Nat.succ_lt_succ j.isLt
          have hij' : (⟨i.val + 1, h1⟩ : Fin (H₀ :: rest).length) ≠ ⟨j.val + 1, h2⟩ := by
            intro h
            exact hij (Fin.ext (Nat.succ.inj (Fin.mk.inj h)))
          simpa using hPart.2.1 ⟨i.val + 1, h1⟩ ⟨j.val + 1, h2⟩ hij'
        let X_rest : Set R3 := {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H}
        have hPartRest : IsPolyCellPartition X_rest rest := ⟨hNeRest, hDisjRest, rfl⟩
        obtain ⟨hPartSplitRest, hSubRest⟩ := ih X_rest hPartRest
        obtain ⟨hOneMem, hOneDisj, hOneUnion⟩ := hSplitOneProps p H₀ hNe0
        have hCrossDisj : ∀ A ∈ ocSplitPolyCellByPlane p H₀, ∀ B ∈ ocSplitPolyCellsList p rest,
            Disjoint (interior (polyCellSet A)) (interior (polyCellSet B)) := by
          intro A hA B hB
          have hSubA : polyCellSet A ⊆ polyCellSet H₀ := (hOneMem A hA).2.1
          obtain ⟨⟨H_r, hHr_mem, hSubB⟩, _⟩ := hSubRest B hB
          obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hHr_mem
          have h0_lt : 0 < (H₀ :: rest).length := Nat.zero_lt_succ _
          have hk1_lt : k + 1 < (H₀ :: rest).length := Nat.succ_lt_succ hk_lt
          have hne : (⟨0, h0_lt⟩ : Fin (H₀ :: rest).length) ≠ ⟨k + 1, hk1_lt⟩ := by
            intro h; exact Nat.succ_ne_zero k (Fin.mk.inj h).symm
          have hDisj0 := hPart.2.1 ⟨0, h0_lt⟩ ⟨k + 1, hk1_lt⟩ hne
          exact hDisj0.mono (interior_mono hSubA) (interior_mono hSubB)
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro K hK
          dsimp [ocSplitPolyCellsList] at hK
          rcases List.mem_append.mp hK with hK0 | hKr
          · exact (hOneMem K hK0).1
          · exact hPartSplitRest.1 K hKr
        · dsimp [ocSplitPolyCellsList]
          exact hPairwiseAppend hOneDisj hPartSplitRest.2.1 hCrossDisj
        · rw [hPart.2.2]
          ext x
          simp only [ocSplitPolyCellsList, List.mem_cons, List.mem_append, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨H, rfl | hHr, hx⟩
            · rw [hOneUnion] at hx
              rcases hx with ⟨K, hK, hxK⟩
              exact ⟨K, Or.inl hK, hxK⟩
            · have hxR : x ∈ X_rest := ⟨H, hHr, hx⟩
              rw [hPartSplitRest.2.2] at hxR
              rcases hxR with ⟨K, hK, hxK⟩
              exact ⟨K, Or.inr hK, hxK⟩
          · rintro ⟨K, hK0 | hKr, hxK⟩
            · exact ⟨H₀, Or.inl rfl, (hOneMem K hK0).2.1 hxK⟩
            · obtain ⟨⟨H, hHr, hSubK⟩, _⟩ := hSubRest K hKr
              exact ⟨H, Or.inr hHr, hSubK hxK⟩
        · intro K hK
          dsimp [ocSplitPolyCellsList] at hK
          rcases List.mem_append.mp hK with hK0 | hKr
          · exact ⟨⟨H₀, List.mem_cons_self, (hOneMem K hK0).2.1⟩, (hOneMem K hK0).2.2⟩
          · obtain ⟨⟨H, hHr, hSubK⟩, hSign⟩ := hSubRest K hKr
            exact ⟨⟨H, List.mem_cons_of_mem _ hHr, hSubK⟩, hSign⟩
    have hSplitManyProps : ∀ (ps : List (R3 × ℝ)) (L : List PolyCell3),
        IsPolyCellPartition W L →
        IsPolyCellPartition W (ocSplitPolyCellsMany ps L) ∧
        ∀ K ∈ ocSplitPolyCellsMany ps L,
          (∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
          ∀ p ∈ ps,
            (∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2) ∨
            (∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y) := by
      intro ps
      induction ps with
      | nil =>
        intro L hPart
        exact ⟨hPart, fun K hK => ⟨⟨K, hK, Set.Subset.rfl⟩, fun _ hp => nomatch hp⟩⟩
      | cons p rest ih =>
        intro L hPart
        obtain ⟨hPart1, hProps1⟩ := hSplitListProps p L W hPart
        obtain ⟨hPart2, hProps2⟩ := ih (ocSplitPolyCellsList p L) hPart1
        refine ⟨hPart2, ?_⟩
        intro K hK
        obtain ⟨⟨H₁, hH₁, hSub1⟩, hSignsRest⟩ := hProps2 K hK
        obtain ⟨⟨H₀, hH₀, hSub0⟩, hSignP⟩ := hProps1 H₁ hH₁
        refine ⟨⟨H₀, hH₀, Set.Subset.trans hSub1 hSub0⟩, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · rcases hSignP with hle | hge
          · exact Or.inl fun y hy => hle y (hSub1 hy)
          · exact Or.inr fun y hy => hge y (hSub1 hy)
        · exact hSignsRest q hq_rest
    let M_pair : Fin cells_F.length → Fin cells_F.length → (R3 →ᵃ[ℝ] R3) :=
      fun i j => (Linv_idx j).comp (L_idx i)
    let allPlanes : List (R3 × ℝ) :=
      cells_F.flatten ++
      (List.finRange cells_F.length).flatMap (fun i =>
        (List.finRange cells_F.length).flatMap (fun j =>
          (cells_F[j.val]'j.isLt).map (pullbackPlane3 (M_pair i j))))
    let cells_ref : List PolyCell3 := ocSplitPolyCellsMany allPlanes cells_W
    obtain ⟨hPartRef, hRefProps⟩ := hSplitManyProps allPlanes cells_W hPartW
    refine ⟨Φ, ⟨hContΦ, cells_ref, hPartRef, ?_⟩, hInjΦ, hMapsΦ, hEqFΦ⟩
    intro K hK
    have hK_sub_W : polyCellSet K ⊆ W := by
      intro y hy
      rw [hPartRef.2.2]
      exact ⟨K, hK, hy⟩
    have hK_sub_cube : polyCellSet K ⊆ closedCube3 1 := Set.Subset.trans hK_sub_W hWSub
    have hK_signs := (hRefProps K hK).2
    obtain ⟨S_src, hS_src_mem, y₁, δ₁, hδ₁, hB1_intK, hB1_Ssrc⟩ :=
      hBallInClosedCover (interior (polyCellSet K)) (cells_F.map polyCellSet)
        isOpen_interior (hPartRef.1 K hK)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨H, _, rfl⟩
          exact hClosedCell H)
        (by
          intro x hx
          have hx_c : x ∈ closedCube3 1 := hK_sub_cube (interior_subset hx)
          rw [hPartF.2.2] at hx_c
          rcases hx_c with ⟨H, hH, hxH⟩
          exact ⟨polyCellSet H, List.mem_map.mpr ⟨H, hH, rfl⟩, hxH⟩)
    obtain ⟨H_src, hH_src_mem, rfl⟩ := List.mem_map.mp hS_src_mem
    obtain ⟨k_src, hk_src_lt, rfl⟩ := List.mem_iff_getElem.mp hH_src_mem
    let i_src : Fin cells_F.length := ⟨k_src, hk_src_lt⟩
    have hK_sub_src : polyCellSet K ⊆ polyCellSet (cells_F[i_src.val]'i_src.isLt) := by
      intro y hy p hp
      have hp_all : p ∈ allPlanes :=
        List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.getElem_mem i_src.isLt, hp⟩)
      rcases hK_signs p hp_all with hle | hge
      · exact hle y hy
      · have hy1_K : y₁ ∈ polyCellSet K := interior_subset (hB1_intK (Metric.mem_ball_self hδ₁))
        have hy1_le : inner ℝ p.1 y₁ ≤ p.2 := hB1_Ssrc (Metric.mem_ball_self hδ₁) p hp
        have hy1_ge : p.2 ≤ inner ℝ p.1 y₁ := hge y₁ hy1_K
        by_cases hp0 : p.1 = 0
        · rw [hp0, inner_zero_left] at hy1_le ⊢; exact hy1_le
        · exfalso
          have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let η : ℝ := δ₁ / (2 * ‖p.1‖)
          have hη : 0 < η := div_pos hδ₁ (by linarith)
          have hz_ball : y₁ + η • p.1 ∈ Metric.ball y₁ δ₁ := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hη)]
            have : η * ‖p.1‖ = δ₁ / 2 := by dsimp [η]; field_simp [ne_of_gt hp_pos]
            linarith
          have hz_le : inner ℝ p.1 (y₁ + η • p.1) ≤ p.2 := hB1_Ssrc hz_ball p hp
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hz_le
          have hsq_pos : 0 < ‖p.1‖ ^ 2 := sq_pos_of_pos hp_pos
          nlinarith
    let tgtSets : List (Set R3) := cells_F.map (fun H => W ∩ Φ ⁻¹' polyCellSet H)
    obtain ⟨S_tgt, hS_tgt_mem, y₂, δ₂, hδ₂, hB2_intK, hB2_Stgt⟩ :=
      hBallInClosedCover (interior (polyCellSet K)) tgtSets
        isOpen_interior (hPartRef.1 K hK)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨H, _, rfl⟩
          exact hContΦ.preimage_isClosed_of_isClosed hClosedW (hClosedCell H))
        (by
          intro x hx
          have hxW : x ∈ W := hK_sub_W (interior_subset hx)
          have hΦx_c : Φ x ∈ closedCube3 1 := hP1Sub (hMapsΦ hxW)
          rw [hPartF.2.2] at hΦx_c
          rcases hΦx_c with ⟨H, hH, hΦxH⟩
          exact ⟨W ∩ Φ ⁻¹' polyCellSet H, List.mem_map.mpr ⟨H, hH, rfl⟩, hxW, hΦxH⟩)
    obtain ⟨H_tgt, hH_tgt_mem, hStgt_eq⟩ := List.mem_map.mp hS_tgt_mem
    obtain ⟨k_tgt, hk_tgt_lt, rfl⟩ := List.mem_iff_getElem.mp hH_tgt_mem
    let i_tgt : Fin cells_F.length := ⟨k_tgt, hk_tgt_lt⟩
    let M_aff : R3 →ᵃ[ℝ] R3 := M_pair i_src i_tgt
    have hB2_Φ_in_tgt : ∀ u ∈ Metric.ball y₂ δ₂, Φ u ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := by
      intro u hu
      have huS := hB2_Stgt hu
      rw [← hStgt_eq] at huS
      exact huS.2
    have hEqOnBall : ∀ u ∈ Metric.ball y₂ δ₂, Φ u = M_aff u := by
      intro u hu
      have huK : u ∈ polyCellSet K := interior_subset (hB2_intK hu)
      have huW : u ∈ W := hK_sub_W huK
      have hu_src : u ∈ polyCellSet (cells_F[i_src.val]'i_src.isLt) := hK_sub_src huK
      have hΦu_tgt : Φ u ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := hB2_Φ_in_tgt u hu
      have hL_eq : L_idx i_tgt (Φ u) = L_idx i_src u := by
        rw [(hIdxProps i_tgt).2.1 (Φ u), (hIdxProps i_src).2.1 u,
          ← (hIdxProps i_tgt).1 hΦu_tgt, ← (hIdxProps i_src).1 hu_src, hEqFΦ u huW]
      calc Φ u = Linv_idx i_tgt (L_idx i_tgt (Φ u)) := ((hIdxProps i_tgt).2.2 (Φ u)).symm
        _ = Linv_idx i_tgt (L_idx i_src u) := by rw [hL_eq]
        _ = M_aff u := rfl
    have hM_in_tgt : ∀ y ∈ polyCellSet K, M_aff y ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := by
      intro y hy q hq
      let pq := pullbackPlane3 M_aff q
      have hpq_all : pq ∈ allPlanes := by
        refine List.mem_append_right _ ?_
        refine List.mem_flatMap.mpr ⟨i_src, List.mem_finRange i_src, ?_⟩
        refine List.mem_flatMap.mpr ⟨i_tgt, List.mem_finRange i_tgt, ?_⟩
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      rw [← hPullPlaneIff M_aff q y]
      rcases hK_signs pq hpq_all with hle | hge
      · exact hle y hy
      · have hy2_ball : y₂ ∈ Metric.ball y₂ δ₂ := Metric.mem_ball_self hδ₂
        have hy2_K : y₂ ∈ polyCellSet K := interior_subset (hB2_intK hy2_ball)
        have hy2_le : inner ℝ pq.1 y₂ ≤ pq.2 := by
          rw [hPullPlaneIff M_aff q y₂, ← hEqOnBall y₂ hy2_ball]
          exact hB2_Φ_in_tgt y₂ hy2_ball q hq
        by_cases hpq0 : pq.1 = 0
        · rw [hpq0, inner_zero_left] at hy2_le ⊢; exact hy2_le
        · exfalso
          have hpq_pos : 0 < ‖pq.1‖ := norm_pos_iff.mpr hpq0
          let η : ℝ := δ₂ / (2 * ‖pq.1‖)
          have hη : 0 < η := div_pos hδ₂ (by linarith)
          have hz_ball : y₂ + η • pq.1 ∈ Metric.ball y₂ δ₂ := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hη)]
            have : η * ‖pq.1‖ = δ₂ / 2 := by dsimp [η]; field_simp [ne_of_gt hpq_pos]
            linarith
          have hz_le : inner ℝ pq.1 (y₂ + η • pq.1) ≤ pq.2 := by
            rw [hPullPlaneIff M_aff q _, ← hEqOnBall _ hz_ball]
            exact hB2_Φ_in_tgt _ hz_ball q hq
          have hy2_ge : pq.2 ≤ inner ℝ pq.1 y₂ := hge y₂ hy2_K
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hz_le
          have hsq_pos : 0 < ‖pq.1‖ ^ 2 := sq_pos_of_pos hpq_pos
          nlinarith
    let B₁ : R3 →ᵃ[ℝ] (Fin V.n → ℝ) := (A_idx i_tgt).comp M_aff
    let B₂ : R3 →ᵃ[ℝ] (Fin V.n → ℝ) := A_idx i_src
    have hB12_ball : ∀ u ∈ Metric.ball y₂ δ₂, B₁ u = B₂ u := by
      intro u hu
      have huK : u ∈ polyCellSet K := interior_subset (hB2_intK hu)
      have huW : u ∈ W := hK_sub_W huK
      change A_idx i_tgt (M_aff u) = A_idx i_src u
      rw [← hEqOnBall u hu, ← (hIdxProps i_tgt).1 (hB2_Φ_in_tgt u hu),
        ← (hIdxProps i_src).1 (hK_sub_src huK), hEqFΦ u huW]
    have hB12_all : ∀ y : R3, B₁ y = B₂ y := by
      intro y
      have hy2_eq : B₁ y₂ = B₂ y₂ := hB12_ball y₂ (Metric.mem_ball_self hδ₂)
      let d : R3 := y - y₂
      have hy_vadd : d +ᵥ y₂ = y := sub_add_cancel y y₂
      by_cases hd0 : d = 0
      · rw [← hy_vadd, hd0, zero_vadd]; exact hy2_eq
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
        let s : ℝ := δ₂ / (2 * ‖d‖)
        have hs_pos : 0 < s := div_pos hδ₂ (by linarith)
        have hz_ball : (s • d) +ᵥ y₂ ∈ Metric.ball y₂ δ₂ := by
          rw [vadd_eq_add, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_pos)]
          have : s * ‖d‖ = δ₂ / 2 := by dsimp [s]; field_simp [ne_of_gt hd_pos]
          linarith
        have hz_eq : B₁ ((s • d) +ᵥ y₂) = B₂ ((s • d) +ᵥ y₂) := hB12_ball _ hz_ball
        rw [B₁.map_vadd y₂ (s • d), B₂.map_vadd y₂ (s • d), map_smul, map_smul,
          vadd_eq_add, vadd_eq_add, hy2_eq] at hz_eq
        have hsmul_eq : s • B₁.linear d = s • B₂.linear d := add_right_cancel hz_eq
        have hlin_eq : B₁.linear d = B₂.linear d :=
          (smul_right_inj (ne_of_gt hs_pos)).mp hsmul_eq
        rw [← hy_vadd, B₁.map_vadd y₂ d, B₂.map_vadd y₂ d, hlin_eq, hy2_eq]
    refine ⟨M_aff, ?_⟩
    intro y hy
    have hy2_K : y₂ ∈ polyCellSet K := interior_subset (hB2_intK (Metric.mem_ball_self hδ₂))
    let γ : ℝ → R3 := fun t => (1 - t) • y₂ + t • y
    have hγ_in_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyCellSet K :=
      fun t ht => hConvCell K hy2_K hy (by linarith [ht.2]) ht.1 (by ring)
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hCont_M : Continuous M_aff := M_aff.continuous_of_finiteDimensional
    let g_seg : ℝ → ℝ := fun t => ‖Φ (γ t) - M_aff (γ t)‖
    have hCont_gseg : ContinuousOn g_seg (Set.Icc (0 : ℝ) 1) :=
      continuous_norm.comp_continuousOn
        ((hContΦ.comp hCont_γ.continuousOn (fun t ht => hK_sub_W (hγ_in_K t ht))).sub
          (hCont_M.comp hCont_γ).continuousOn)
    have hZeroOrFar : ∀ t ∈ Set.Icc (0 : ℝ) 1, g_seg t < r_loc → Φ (γ t) = M_aff (γ t) := by
      intro t ht hlt
      have hzK : γ t ∈ polyCellSet K := hγ_in_K t ht
      have hzW : γ t ∈ W := hK_sub_W hzK
      have hΦ_cube : Φ (γ t) ∈ closedCube3 1 := hP1Sub (hMapsΦ hzW)
      have hM_tgt : M_aff (γ t) ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := hM_in_tgt (γ t) hzK
      have hM_cube : M_aff (γ t) ∈ closedCube3 1 := by
        rw [hPartF.2.2]
        exact ⟨_, List.getElem_mem i_tgt.isLt, hM_tgt⟩
      have hF_eq : F (Φ (γ t)) = F (M_aff (γ t)) := by
        rw [hEqFΦ (γ t) hzW, (hIdxProps i_src).1 (hK_sub_src hzK),
          (hIdxProps i_tgt).1 hM_tgt]
        exact (hB12_all (γ t)).symm
      exact hLocInj (Φ (γ t)) hΦ_cube (M_aff (γ t)) hM_cube hlt hF_eq
    have hg0 : g_seg 0 = 0 := by
      have hγ0 : γ 0 = y₂ := by simp [γ]
      dsimp [g_seg]
      rw [hγ0, hEqOnBall y₂ (Metric.mem_ball_self hδ₂), sub_self, norm_zero]
    have hImgUnion : g_seg '' Set.Icc (0 : ℝ) 1 ⊆ Set.Iio (r_loc / 2) ∪ Set.Ioi (r_loc / 2) := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hlt : g_seg t < r_loc
      · left
        have heq := hZeroOrFar t ht hlt
        dsimp [g_seg]
        rw [heq, sub_self, norm_zero]
        exact Set.mem_Iio.mpr (by linarith)
      · right
        exact Set.mem_Ioi.mpr (by linarith [not_lt.mp hlt])
    have hPreconnImg : IsPreconnected (g_seg '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image g_seg hCont_gseg
    have hDisjI : Disjoint (Set.Iio (r_loc / 2)) (Set.Ioi (r_loc / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2)
    have hMeetLeft : (g_seg '' Set.Icc (0 : ℝ) 1 ∩ Set.Iio (r_loc / 2)).Nonempty :=
      ⟨g_seg 0, Set.mem_image_of_mem g_seg ⟨le_rfl, by norm_num⟩,
        by rw [hg0]; exact Set.mem_Iio.mpr (by linarith)⟩
    have hSubLeft : g_seg '' Set.Icc (0 : ℝ) 1 ⊆ Set.Iio (r_loc / 2) :=
      hPreconnImg.subset_left_of_subset_union isOpen_Iio isOpen_Ioi hDisjI hImgUnion hMeetLeft
    have hg1_lt : g_seg 1 < r_loc / 2 :=
      hSubLeft (Set.mem_image_of_mem g_seg ⟨by norm_num, le_rfl⟩)
    have hEq1 := hZeroOrFar 1 ⟨by norm_num, le_rfl⟩ (by linarith)
    simpa [γ] using hEq1

  have h_s6 : ∀ {n : ℕ} (B_bdry : Set (Fin n → ℝ)) (F_norm : R3 → (Fin n → ℝ))
      (σ_ori ρ₁ ρ₀ η_out ε₀ : ℝ) (σ_side_sel : Bool),
      (σ_ori = 1 ∨ σ_ori = -1) →
      ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      η_out ∈ Set.Ioc (0 : ℝ) (1 / 2) →
      ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0)) →
      (∀ z ∈ closedCube3 1, F_norm z ∈ B_bdry ↔ max (|z 0|) (|z 1|) = 1) →
      (let σ := nobsSideSign σ_side_sel
       let X₁ := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
       let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
       Set.InjOn F_norm X₁ →
       (∀ q ∈ nobsCollar2D σ ρ₀, q ∈ diskSingSet F_norm → q.1 = -1 / 2) →
       IsCompact X₁ ∧
       (∃ cells_X₂ : List PolyCell3, IsPolyCellPartition X₂ cells_X₂) ∧
       (∀ Φ₂₁ : R3 → R3,
         ContinuousOn Φ₂₁ X₂ →
         (∀ x ∈ X₂, Φ₂₁ x ∈ X₁ ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)) →
         (∀ x ∈ X₂, F_norm (Φ₂₁ x) = F_norm x) →
         (∀ y ∈ Set.Icc (-1 : ℝ) 1,
           Φ₂₁ (mkCubePt (-1 / 2, y) 0) = mkCubePt (1 / 2, σ_ori * y) 0) ∧
         (∀ x ∈ X₂,
           ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
           ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
           (|(Φ₂₁ x) 1| < 1 ↔ |x 1| < 1)) ∧
         (∃ σ_side : ℝ, (σ_side = 1 ∨ σ_side = -1) ∧
           ∀ q ∈ nobsCollar2D σ ρ₀, q.1 ≠ -1 / 2 →
             0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2))) := by
    intro n B_bdry F_norm σ_ori ρ₁ ρ₀ η_out ε₀ σ_side_sel
      hσ_ori hρ₁ hρ₀ hη_out hε₀ hPairY hPropB
    dsimp only
    intro hInjX₁ hCollarSing
    let σ : ℝ := nobsSideSign σ_side_sel
    let X₁ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
    let X₂ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      cases σ_side_sel <;> simp [σ, nobsSideSign]
    have hσ_abs : |σ| = 1 := by
      rcases hσ_cases with h | h <;> simp [h]
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hContMk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hsq
      have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 := by
        change |x 0| ^ 2 ≤ 1; nlinarith [hx 0, abs_nonneg (x 0)]
      have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 := by
        change |x 1| ^ 2 ≤ 1; nlinarith [hx 1, abs_nonneg (x 1)]
      have h2 : ‖x.ofLp 2‖ ^ 2 ≤ 1 := by
        change |x 2| ^ 2 ≤ 1; nlinarith [hx 2, abs_nonneg (x 2)]
      nlinarith [norm_nonneg x]
    have hCompX₁ : IsCompact X₁ :=
      IsCompact.of_isClosed_subset hCompCube1
        (hClosedCube1.inter
          ((isClosed_le continuous_const (hCont_coord 0)).inter
            (isClosed_le (hCont_coord 2).abs continuous_const)))
        (fun _ hx => hx.1)
    let a₀ : ℝ := if σ_side_sel then -1 / 2 else -1 / 2 - ρ₀
    let b₀ : ℝ := if σ_side_sel then -1 / 2 + ρ₀ else -1 / 2
    have hab_lt : a₀ < b₀ := by
      cases σ_side_sel <;> { dsimp [a₀, b₀]; linarith [hρ₀.1] }
    have ha_ge : -1 ≤ a₀ := by
      cases σ_side_sel <;> { dsimp [a₀]; linarith [hρ₀.2] }
    have hb_le : b₀ ≤ 1 := by
      cases σ_side_sel <;> { dsimp [b₀]; linarith [hρ₀.2] }
    have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
        inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
      intro a b c x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * a + x 1 * b + x 2 * c = a * x 0 + b * x 1 + c * x 2
      ring
    let H_X₂ : PolyCell3 :=
      [(BraidClosure.mkR3 (-1) 0 0, -a₀),
       (BraidClosure.mkR3 1 0 0, b₀),
       (BraidClosure.mkR3 0 (-1) 0, 1),
       (BraidClosure.mkR3 0 1 0, 1),
       (BraidClosure.mkR3 0 0 (-1), ε₀),
       (BraidClosure.mkR3 0 0 1, ε₀)]
    have hPolyX₂_eq : polyCellSet H_X₂ = X₂ := by
      ext x
      simp only [H_X₂, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMkR3]
      constructor
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        have hx0_lo : a₀ ≤ x 0 := by linarith
        have hx0_hi : x 0 ≤ b₀ := by linarith
        have hx1_abs : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hx2_abs : |x 2| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
        have hx0_abs : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hcube : x ∈ closedCube3 1 := by
          intro i
          fin_cases i
          · exact hx0_abs
          · exact hx1_abs
          · exact le_trans hx2_abs (by linarith [hε₀.2])
        have hcol : (x 0, x 1) ∈ nobsCollar2D σ ρ₀ := by
          refine ⟨⟨hx0_abs, hx1_abs⟩, ?_, ?_⟩
          · cases σ_side_sel <;> { dsimp [σ, nobsSideSign, a₀, b₀] at hx0_lo hx0_hi ⊢; linarith }
          · cases σ_side_sel <;> { dsimp [σ, nobsSideSign, a₀, b₀] at hx0_lo hx0_hi ⊢; linarith }
        exact ⟨hcube, hcol, hx2_abs⟩
      · rintro ⟨hxc, hxcol, hx2⟩
        rcases abs_le.mp (hxc 1) with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx2 with ⟨hx2_lo, hx2_hi⟩
        have hx0_bounds : a₀ ≤ x 0 ∧ x 0 ≤ b₀ := by
          rcases hxcol with ⟨_, hc_lo, hc_hi⟩
          cases σ_side_sel <;>
            { dsimp [σ, nobsSideSign, a₀, b₀] at hc_lo hc_hi ⊢; exact ⟨by linarith, by linarith⟩ }
        exact ⟨by linarith [hx0_bounds.1], by linarith [hx0_bounds.2],
          by linarith, by linarith, by linarith, by linarith⟩
    have hPartX₂ : IsPolyCellPartition X₂ [H_X₂] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rw [List.mem_singleton] at hH; subst hH
        let O_box : Set R3 :=
          {x : R3 | a₀ < x 0 ∧ x 0 < b₀ ∧ -1 < x 1 ∧ x 1 < 1 ∧ -ε₀ < x 2 ∧ x 2 < ε₀}
        have hOpenO : IsOpen O_box :=
          (isOpen_lt continuous_const (hCont_coord 0)).inter
            ((isOpen_lt (hCont_coord 0) continuous_const).inter
              ((isOpen_lt continuous_const (hCont_coord 1)).inter
                ((isOpen_lt (hCont_coord 1) continuous_const).inter
                  ((isOpen_lt continuous_const (hCont_coord 2)).inter
                    (isOpen_lt (hCont_coord 2) continuous_const)))))
        have hSubO : O_box ⊆ polyCellSet H_X₂ := by
          intro x ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          simp only [H_X₂, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq, hInnerMkR3]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        let x_mid : R3 := BraidClosure.mkR3 ((a₀ + b₀) / 2) 0 0
        have hx_mid : x_mid ∈ O_box := by
          change a₀ < (a₀ + b₀) / 2 ∧ (a₀ + b₀) / 2 < b₀ ∧
            (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ -ε₀ < 0 ∧ 0 < ε₀
          exact ⟨by linarith, by linarith, by norm_num, by norm_num,
            by linarith [hε₀.1], hε₀.1⟩
        exact ⟨x_mid, mem_interior.mpr ⟨O_box, hSubO, hOpenO, hx_mid⟩⟩
      · intro i j hij
        have hi : i.val < 1 := by simpa using i.isLt
        have hj : j.val < 1 := by simpa using j.isLt
        exfalso; exact hij (Fin.ext (by omega))
      · ext x
        simp [hPolyX₂_eq]
    have hConvX₂ : Convex ℝ X₂ := by
      rw [← hPolyX₂_eq]
      intro x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 := add_le_add
            (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    refine ⟨hCompX₁, ⟨[H_X₂], hPartX₂⟩, ?_⟩
    intro Φ₂₁ hContΦ hBoundsΦ hEqFΦ
    have hMk_in_cube : ∀ {p : ℝ × ℝ} {z : ℝ},
        p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
      intro p z hp hz i
      fin_cases i
      · exact hp.1
      · exact hp.2
      · exact hz
    have hIdCenter : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        Φ₂₁ (mkCubePt (-1 / 2, y) 0) = mkCubePt (1 / 2, σ_ori * y) 0 := by
      intro y hy
      let x : R3 := mkCubePt (-1 / 2, y) 0
      let z : R3 := mkCubePt (1 / 2, σ_ori * y) 0
      have hx_X₂ : x ∈ X₂ := by
        refine ⟨hMk_in_cube ⟨by norm_num, abs_le.mpr hy⟩ (by norm_num),
          ⟨⟨by change |(-1 / 2 : ℝ)| ≤ 1; norm_num, abs_le.mpr hy⟩, ?_, ?_⟩, ?_⟩
        · change 0 ≤ σ * ((-1 / 2 : ℝ) + 1 / 2); norm_num
        · change σ * ((-1 / 2 : ℝ) + 1 / 2) ≤ ρ₀; linarith [hρ₀.1]
        · change |(0 : ℝ)| ≤ ε₀; rw [abs_zero]; exact le_of_lt hε₀.1
      have hz_y : |σ_ori * y| ≤ 1 := by
        rcases hσ_ori with rfl | rfl <;> exact abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
      have hz_X₁ : z ∈ X₁ := by
        refine ⟨hMk_in_cube ⟨by norm_num, hz_y⟩ (by norm_num), ?_, ?_⟩
        · change 1 / 2 - ρ₁ ≤ (1 / 2 : ℝ); linarith [hρ₁.1]
        · change |(0 : ℝ)| ≤ η_out; rw [abs_zero]; exact le_of_lt hη_out.1
      have hFeq : F_norm (Φ₂₁ x) = F_norm z := (hEqFΦ x hx_X₂).trans (hPairY y hy)
      exact hInjX₁ (hBoundsΦ x hx_X₂).1 hz_X₁ hFeq
    have hMaxEq1_right : ∀ {a b : ℝ}, a < 1 → (max a b = 1 ↔ b = 1) := by
      intro a b ha
      constructor
      · intro hm
        rcases le_total a b with hab | hba
        · rwa [max_eq_right hab] at hm
        · rw [max_eq_left hba] at hm; linarith
      · intro hb
        rw [hb]
        exact max_eq_right (le_of_lt ha)
    have hAbsEq1 : ∀ u : ℝ, |u| = 1 ↔ (u = 1 ∨ u = -1) := by
      intro u
      constructor
      · intro h
        rcases le_total 0 u with hu | hu
        · left; rw [abs_of_nonneg hu] at h; exact h
        · right; rw [abs_of_nonpos hu] at h; linarith
      · rintro (rfl | rfl) <;> norm_num
    have hAbsY_eq1 : ∀ x ∈ X₂, |(Φ₂₁ x) 1| = 1 ↔ |x 1| = 1 := by
      intro x hx
      have hx0_lt1 : |x 0| < 1 := by
        have habs_shift : |x 0 + 1 / 2| ≤ ρ₀ := by
          have hmul : |σ * (x 0 + 1 / 2)| ≤ ρ₀ := by
            rw [abs_of_nonneg hx.2.1.2.1]; exact hx.2.1.2.2
          rwa [abs_mul, hσ_abs, one_mul] at hmul
        rcases abs_le.mp habs_shift with ⟨hlo, hhi⟩
        exact abs_lt.mpr ⟨by linarith [hρ₀.2], by linarith [hρ₀.2]⟩
      obtain ⟨hΦ_X₁, hΦ_0⟩ := hBoundsΦ x hx
      have hΦ0_lt1 : |(Φ₂₁ x) 0| < 1 :=
        abs_lt.mpr ⟨by linarith [hΦ_0.1, hρ₁.2], by linarith [hΦ_0.2]⟩
      calc |(Φ₂₁ x) 1| = 1
          ↔ max (|(Φ₂₁ x) 0|) (|(Φ₂₁ x) 1|) = 1 := (hMaxEq1_right hΦ0_lt1).symm
        _ ↔ F_norm (Φ₂₁ x) ∈ B_bdry := (hPropB (Φ₂₁ x) hΦ_X₁.1).symm
        _ ↔ F_norm x ∈ B_bdry := by rw [hEqFΦ x hx]
        _ ↔ max (|x 0|) (|x 1|) = 1 := hPropB x hx.1
        _ ↔ |x 1| = 1 := hMaxEq1_right hx0_lt1
    have hFaceSign : ∀ (c sgn : ℝ),
        (c = -1 ∨ c = 1) →
        sgn = σ_ori * c →
        ∀ x ∈ X₂, x 1 = c → (Φ₂₁ x) 1 = sgn := by
      intro c sgn hc hsgn
      let F_c : Set R3 := {x : R3 | x ∈ X₂ ∧ x 1 = c}
      have hConvFc : Convex ℝ F_c := by
        intro x hx y hy a b ha hb hab
        refine ⟨hConvX₂ hx.1 hy.1 ha hb hab, ?_⟩
        change a * x 1 + b * y 1 = c
        rw [hx.2, hy.2]
        linear_combination c * hab
      have hPreFc : IsPreconnected F_c := hConvFc.isPreconnected
      let g_c : R3 → ℝ := fun x => sgn * (Φ₂₁ x) 1
      have hCont_gc : ContinuousOn g_c F_c :=
        continuous_const.continuousOn.mul
          ((hCont_coord 1).comp_continuousOn (hContΦ.mono (fun _ hx => hx.1)))
      have hsgn_cases : sgn = 1 ∨ sgn = -1 := by
        rw [hsgn]
        rcases hσ_ori with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
      have hImg_gc : g_c '' F_c ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
        rintro _ ⟨x, hx, rfl⟩
        have hc_abs : |x 1| = 1 := by
          rw [hx.2]; rcases hc with rfl | rfl <;> norm_num
        have hΦ1_abs : |(Φ₂₁ x) 1| = 1 := (hAbsY_eq1 x hx.1).mpr hc_abs
        have hprod_ne : sgn * (Φ₂₁ x) 1 ≠ 0 := by
          refine mul_ne_zero ?_ ?_
          · rcases hsgn_cases with rfl | rfl <;> norm_num
          · intro h0; rw [h0, abs_zero] at hΦ1_abs; norm_num at hΦ1_abs
        rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
        · exact Or.inr hlt
        · exact Or.inl hgt
      let x₀_c : R3 := mkCubePt (-1 / 2, c) 0
      have hc_Icc : c ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases hc with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
      have hx₀_Fc : x₀_c ∈ F_c := by
        refine ⟨⟨hMk_in_cube ⟨by norm_num, abs_le.mpr hc_Icc⟩ (by norm_num),
          ⟨⟨by change |(-1 / 2 : ℝ)| ≤ 1; norm_num, abs_le.mpr hc_Icc⟩, ?_, ?_⟩, ?_⟩, rfl⟩
        · change 0 ≤ σ * ((-1 / 2 : ℝ) + 1 / 2); norm_num
        · change σ * ((-1 / 2 : ℝ) + 1 / 2) ≤ ρ₀; linarith [hρ₀.1]
        · change |(0 : ℝ)| ≤ ε₀; rw [abs_zero]; exact le_of_lt hε₀.1
      have hg_x₀ : 0 < g_c x₀_c := by
        dsimp [g_c, x₀_c]
        rw [hIdCenter c hc_Icc]
        change 0 < sgn * (σ_ori * c)
        rw [← hsgn]
        rcases hsgn_cases with rfl | rfl <;> norm_num
      have hDisjI : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Iio.mp h2) (Set.mem_Ioi.mp h1)
      have hSubPos : g_c '' F_c ⊆ Set.Ioi (0 : ℝ) :=
        (hPreFc.image g_c hCont_gc).subset_left_of_subset_union
          isOpen_Ioi isOpen_Iio hDisjI hImg_gc
          ⟨g_c x₀_c, Set.mem_image_of_mem g_c hx₀_Fc, hg_x₀⟩
      intro x hx hxc
      have hpos : 0 < sgn * (Φ₂₁ x) 1 :=
        hSubPos (Set.mem_image_of_mem g_c ⟨hx, hxc⟩)
      have hc_abs : |x 1| = 1 := by
        rw [hxc]; rcases hc with rfl | rfl <;> norm_num
      have hΦ1_abs : |(Φ₂₁ x) 1| = 1 := (hAbsY_eq1 x hx).mpr hc_abs
      rcases hsgn_cases with rfl | rfl <;>
        rcases (hAbsEq1 _).mp hΦ1_abs with h1 | hneg <;>
        linarith
    have hBotFwd : ∀ x ∈ X₂, x 1 = -1 → (Φ₂₁ x) 1 = -σ_ori :=
      hFaceSign (-1) (-σ_ori) (Or.inl rfl) (by ring)
    have hTopFwd : ∀ x ∈ X₂, x 1 = 1 → (Φ₂₁ x) 1 = σ_ori :=
      hFaceSign 1 σ_ori (Or.inr rfl) (by ring)
    have hY_align : ∀ x ∈ X₂,
        ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
        ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
        (|(Φ₂₁ x) 1| < 1 ↔ |x 1| < 1) := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hΦ1
          have hΦ_abs : |(Φ₂₁ x) 1| = 1 := by
            rw [hΦ1]; rcases hσ_ori with rfl | rfl <;> norm_num
          have hx1_abs : |x 1| = 1 := (hAbsY_eq1 x hx).mp hΦ_abs
          rcases (hAbsEq1 _).mp hx1_abs with hx1_pos | hx1_neg
          · exfalso
            have htop := hTopFwd x hx hx1_pos
            rw [hΦ1] at htop
            rcases hσ_ori with rfl | rfl <;> linarith
          · exact hx1_neg
        · exact hBotFwd x hx
      · constructor
        · intro hΦ1
          have hΦ_abs : |(Φ₂₁ x) 1| = 1 := by
            rw [hΦ1]; rcases hσ_ori with rfl | rfl <;> norm_num
          have hx1_abs : |x 1| = 1 := (hAbsY_eq1 x hx).mp hΦ_abs
          rcases (hAbsEq1 _).mp hx1_abs with hx1_pos | hx1_neg
          · exact hx1_pos
          · exfalso
            have hbot := hBotFwd x hx hx1_neg
            rw [hΦ1] at hbot
            rcases hσ_ori with rfl | rfl <;> linarith
        · exact hTopFwd x hx
      · have hle_Φ : |(Φ₂₁ x) 1| ≤ 1 := (hBoundsΦ x hx).1.1 1
        have hle_x : |x 1| ≤ 1 := hx.1 1
        exact ⟨fun hlt => lt_of_le_of_ne hle_x fun h1 => (ne_of_lt hlt) ((hAbsY_eq1 x hx).mpr h1),
          fun hlt => lt_of_le_of_ne hle_Φ fun h1 => (ne_of_lt hlt) ((hAbsY_eq1 x hx).mp h1)⟩
    
    let S_punct : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ∈ nobsCollar2D σ ρ₀ ∧ q.1 ≠ -1 / 2}
    have hSpunct_char : ∀ q : ℝ × ℝ,
        q ∈ S_punct ↔ (q ∈ closedSquare2 1 ∧ 0 < σ * (q.1 + 1 / 2) ∧ σ * (q.1 + 1 / 2) ≤ ρ₀) := by
      intro q
      constructor
      · rintro ⟨⟨hq_sq, hge, hle⟩, hne⟩
        refine ⟨hq_sq, lt_of_le_of_ne hge fun h0 => hne ?_, hle⟩
        rcases hσ_cases with h1 | hneg
        · rw [h1] at h0; linarith
        · rw [hneg] at h0; linarith
      · rintro ⟨hq_sq, hpos, hle⟩
        refine ⟨⟨hq_sq, le_of_lt hpos, hle⟩, ?_⟩
        intro heq
        rw [heq] at hpos
        linarith
    have hConvSpunct : Convex ℝ S_punct := by
      intro p hp q hq a b ha hb hab
      rw [hSpunct_char] at hp hq ⊢
      have hLinIcc : ∀ {u v lo hi : ℝ}, lo ≤ u → u ≤ hi → lo ≤ v → v ≤ hi →
          lo ≤ a * u + b * v ∧ a * u + b * v ≤ hi := by
        intro u v lo hi hulo huhi hvlo hvhi
        refine ⟨?_, ?_⟩
        · calc lo = (a + b) * lo := by rw [hab, one_mul]
            _ = a * lo + b * lo := by ring
            _ ≤ a * u + b * v :=
              add_le_add (mul_le_mul_of_nonneg_left hulo ha)
                (mul_le_mul_of_nonneg_left hvlo hb)
        · calc a * u + b * v
              ≤ a * hi + b * hi :=
                add_le_add (mul_le_mul_of_nonneg_left huhi ha)
                  (mul_le_mul_of_nonneg_left hvhi hb)
            _ = (a + b) * hi := by ring
            _ = hi := by rw [hab, one_mul]
      have hSqConv : a • p + b • q ∈ closedSquare2 1 := by
        rcases abs_le.mp hp.1.1 with ⟨p1l, p1r⟩
        rcases abs_le.mp hp.1.2 with ⟨p2l, p2r⟩
        rcases abs_le.mp hq.1.1 with ⟨q1l, q1r⟩
        rcases abs_le.mp hq.1.2 with ⟨q2l, q2r⟩
        simp only [closedSquare2, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        exact ⟨abs_le.mpr (hLinIcc p1l p1r q1l q1r),
          abs_le.mpr (hLinIcc p2l p2r q2l q2r)⟩
      have hcomb : σ * ((a • p + b • q).1 + 1 / 2) =
          a * (σ * (p.1 + 1 / 2)) + b * (σ * (q.1 + 1 / 2)) := by
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        linear_combination σ * (1 / 2) * hab.symm
      rw [hcomb]
      have hpos_comb : 0 < a * (σ * (p.1 + 1 / 2)) + b * (σ * (q.1 + 1 / 2)) := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [zero_mul, hb1, one_mul, zero_add]
          exact hq.2.1
        · have hau : 0 < a * (σ * (p.1 + 1 / 2)) := mul_pos ha_pos hp.2.1
          have hbv : 0 ≤ b * (σ * (q.1 + 1 / 2)) := mul_nonneg hb (le_of_lt hq.2.1)
          linarith
      have hle_comb : a * (σ * (p.1 + 1 / 2)) + b * (σ * (q.1 + 1 / 2)) ≤ ρ₀ :=
        (hLinIcc (le_of_lt hp.2.1) hp.2.2 (le_of_lt hq.2.1) hq.2.2).2
      exact ⟨hSqConv, hpos_comb, hle_comb⟩
    have hPreSpunct : IsPreconnected S_punct := hConvSpunct.isPreconnected
    let q_test : ℝ × ℝ := (-1 / 2 + σ * ρ₀, 0)
    have hq_test_mem : q_test ∈ S_punct := by
      rw [hSpunct_char]
      have hprod : σ * (q_test.1 + 1 / 2) = ρ₀ := by
        dsimp [q_test]
        rcases hσ_cases with h1 | hneg
        · rw [h1]; ring
        · rw [hneg]; ring
      have hq_sq : q_test ∈ closedSquare2 1 := by
        dsimp [q_test, closedSquare2]
        rcases hσ_cases with h1 | hneg
        · rw [h1]; exact ⟨abs_le.mpr ⟨by linarith [hρ₀.1], by linarith [hρ₀.2]⟩, by norm_num⟩
        · rw [hneg]; exact ⟨abs_le.mpr ⟨by linarith [hρ₀.2], by linarith [hρ₀.1]⟩, by norm_num⟩
      rw [hprod]
      exact ⟨hq_sq, hρ₀.1, le_rfl⟩
    let h_z : ℝ × ℝ → ℝ := fun q => (Φ₂₁ (mkCubePt q 0)) 2
    have hMkSpunct_in_X₂ : ∀ q ∈ S_punct, mkCubePt q 0 ∈ X₂ := by
      intro q hq
      refine ⟨hMk_in_cube hq.1.1 (by norm_num), hq.1, ?_⟩
      change |(0 : ℝ)| ≤ ε₀; rw [abs_zero]; exact le_of_lt hε₀.1
    have hz_ne_zero : ∀ q ∈ S_punct, h_z q ≠ 0 := by
      intro q hq hz0
      have hx_X₂ : mkCubePt q 0 ∈ X₂ := hMkSpunct_in_X₂ q hq
      obtain ⟨hΦ_X₁, hΦ_0⟩ := hBoundsΦ (mkCubePt q 0) hx_X₂
      let p₁ : ℝ × ℝ := ((Φ₂₁ (mkCubePt q 0)) 0, (Φ₂₁ (mkCubePt q 0)) 1)
      have hp₁_sq : p₁ ∈ closedSquare2 1 := ⟨hΦ_X₁.1 0, hΦ_X₁.1 1⟩
      have hΦ_eq_mk : Φ₂₁ (mkCubePt q 0) = mkCubePt p₁ 0 := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hz0
      have hq_hi : q.1 ≤ -3 / 8 := by
        have habs_shift : |q.1 + 1 / 2| ≤ ρ₀ := by
          have hmul : |σ * (q.1 + 1 / 2)| ≤ ρ₀ := by
            rw [abs_of_nonneg hq.1.2.1]; exact hq.1.2.2
          rwa [abs_mul, hσ_abs, one_mul] at hmul
        linarith [(abs_le.mp habs_shift).2, hρ₀.2]
      have hp₁_lo : 7 / 16 ≤ p₁.1 := by
        have : 1 / 2 - ρ₁ / 2 ≤ p₁.1 := hΦ_0.1
        linarith [hρ₁.2]
      have hp₁_ne_q : p₁ ≠ q := fun heq => by
        have := congrArg Prod.fst heq; linarith
      have hFeq : F_norm (mkCubePt q 0) = F_norm (mkCubePt p₁ 0) := by
        rw [← hΦ_eq_mk, hEqFΦ (mkCubePt q 0) hx_X₂]
      have hq_sing : q ∈ diskSingSet F_norm := ⟨hq.1.1, p₁, hp₁_sq, hp₁_ne_q, hFeq⟩
      exact hq.2 (hCollarSing q hq.1 hq_sing)
    have hCont_hz : ContinuousOn h_z S_punct :=
      (hCont_coord 2).comp_continuousOn (hContΦ.comp hContMk0.continuousOn hMkSpunct_in_X₂)
    have hImg_hz : h_z '' S_punct ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      rcases lt_or_gt_of_ne (hz_ne_zero q hq) with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    have hPreImg_hz : IsPreconnected (h_z '' S_punct) := hPreSpunct.image h_z hCont_hz
    have hDisjI : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Iio.mp h2) (Set.mem_Ioi.mp h1)
    refine ⟨hIdCenter, hY_align, ?_⟩
    rcases lt_or_gt_of_ne (hz_ne_zero q_test hq_test_mem) with hneg | hpos
    · have hSub : h_z '' S_punct ⊆ Set.Iio (0 : ℝ) :=
        hPreImg_hz.subset_right_of_subset_union isOpen_Ioi isOpen_Iio hDisjI hImg_hz
          ⟨h_z q_test, Set.mem_image_of_mem h_z hq_test_mem, hneg⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      intro q hqCol hqNe
      have hlt : h_z q < 0 := hSub (Set.mem_image_of_mem h_z ⟨hqCol, hqNe⟩)
      linarith
    · have hSub : h_z '' S_punct ⊆ Set.Ioi (0 : ℝ) :=
        hPreImg_hz.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hDisjI hImg_hz
          ⟨h_z q_test, Set.mem_image_of_mem h_z hq_test_mem, hpos⟩
      refine ⟨1, Or.inl rfl, ?_⟩
      intro q hqCol hqNe
      have hgt : 0 < h_z q := hSub (Set.mem_image_of_mem h_z ⟨hqCol, hqNe⟩)
      linarith

  
  intro M O_B V F_norm σ_ori pairsLeft' pairsMid' pairsStraddle' σ_side_sel
    hValid hσ_ori hSubL' hSubM' hSubS' hPairY hImm hSurj_fn
  rcases hImm with ⟨hCont_F, hMaps_F, hCells_F, hProp_F, _hRim_F, _hEss_F,
    ⟨r_loc, hr_loc, hLocInj_F, _hSingCov_F⟩, hNoTriple_F, _hCir_F, hArc_F, _hPW_F, hSingEq_F⟩
  have hBic : IsLocallyInjCombBicollar V F_norm r_loc :=
    ⟨hr_loc, hCont_F, hMaps_F, hCells_F, hProp_F, hLocInj_F⟩
  have hSurj := hSurj_fn r_loc hBic
  have hSingEq_norm : diskSingSet F_norm =
      (⋃ S ∈ (((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
        (pairsLeft' ++ pairsMid' ++ pairsStraddle')).flatMap
        (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])), S) := by
    simpa only [List.flatMap_nil, List.nil_append] using hSingEq_F
  have hArcMatch_rem : ∀ P ∈ pairsLeft' ++ pairsMid' ++ pairsStraddle',
      (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2,
        F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0)) ∧
      (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1,
        F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0)) := by
    intro P hP
    have h := hArc_F P (List.mem_cons_of_mem _ hP)
    exact ⟨h.2.2.1, h.2.2.2⟩
  obtain ⟨ρ₁, hρ₁, hInjU₁, hInjCenter, hRho0Pack⟩ :=
    h_s3 F_norm σ_ori pairsLeft' pairsMid' pairsStraddle' σ_side_sel
      hσ_ori hSubL' hSubM' hSubS' hPairY hNoTriple_F hArcMatch_rem hSingEq_norm
  obtain ⟨ρ₀, η_out, η_in, ε₀,
      hρ₀_le_ρ₁, hη_in, hη_in_le_out, hη_out_le_half, hε₀, hε₀_le_η,
      hInj_X₁, hInj_X₂, hImgSub_mid, hFarSep, hCollarFarSep⟩ :=
    h_s4 V.carrier F_norm r_loc σ_ori ρ₁ σ_side_sel
      hr_loc hCont_F hMaps_F hLocInj_F hSurj hσ_ori hρ₁ hPairY hInjU₁ hInjCenter
      (fun r hr => ⟨(hRho0Pack r hr).2.2.2.1, (hRho0Pack r hr).2.2.2.2⟩)
  have hρ₀ : ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) := ⟨hρ₀_le_ρ₁.1, le_trans hρ₀_le_ρ₁.2 hρ₁.2⟩
  obtain ⟨hCandSep, hExtSing, hCollarSing, _, _⟩ := hRho0Pack ρ₀ hρ₀_le_ρ₁
  have hη_out_Ioc : η_out ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨lt_of_lt_of_le hη_in hη_in_le_out, hη_out_le_half⟩
  have hε₀_Ioc : ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hε₀, by linarith⟩
  obtain ⟨hComp_X₁, ⟨cells_X₂, hPart_X₂⟩, hPost_Φ₂₁⟩ :=
    h_s6 V.bdryCarrier F_norm σ_ori ρ₁ ρ₀ η_out ε₀ σ_side_sel
      hσ_ori hρ₁ hρ₀ hη_out_Ioc hε₀_Ioc hPairY hProp_F hInj_X₁ hCollarSing
  let σ := nobsSideSign σ_side_sel
  let X₁ := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
  let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
  have hImgSub_X₁ : F_norm '' X₂ ⊆ F_norm '' X₁ :=
    Set.Subset.trans hImgSub_mid (Set.image_mono (fun _ hx => hx.1))
  obtain ⟨Φ₂₁, hPA_Φ₂₁, hInj_Φ₂₁, hMaps_Φ₂₁, hEqF_Φ₂₁⟩ :=
    h_s5 M V F_norm r_loc X₁ X₂ cells_X₂
      hValid hBic hComp_X₁ (fun _ hx => hx.1) hInj_X₁
      (fun _ hx => hx.1) hPart_X₂ hInj_X₂ hImgSub_X₁
  have hBounds_Φ₂₁ : ∀ x ∈ X₂,
      Φ₂₁ x ∈ X₁ ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) := by
    intro x hx
    obtain ⟨z, ⟨hz_X₁, hz_0⟩, hz_Feq⟩ := hImgSub_mid (Set.mem_image_of_mem F_norm hx)
    have hΦ_eq_z : Φ₂₁ x = z :=
      hInj_X₁ (hMaps_Φ₂₁ hx) hz_X₁ ((hEqF_Φ₂₁ x hx).trans hz_Feq.symm)
    exact ⟨hMaps_Φ₂₁ hx, hΦ_eq_z ▸ hz_0⟩
  obtain ⟨hId_Φ₂₁, hY_Φ₂₁, ⟨σ_side, hσ_side, hSign_Φ₂₁⟩⟩ :=
    hPost_Φ₂₁ Φ₂₁ hPA_Φ₂₁.1 hBounds_Φ₂₁ hEqF_Φ₂₁
  exact ⟨ρ₁, ρ₀, η_out, η_in, ε₀, σ_side, cells_X₂, Φ₂₁,
    hρ₁, hρ₀, hη_in, hη_in_le_out, hη_out_le_half, hε₀, hε₀_le_η, hσ_side,
    hCandSep, hExtSing, hInj_X₁, hInj_X₂, hFarSep, hCollarFarSep,
    hPart_X₂, hPA_Φ₂₁, hInj_Φ₂₁, hBounds_Φ₂₁, hEqF_Φ₂₁, hId_Φ₂₁, hY_Φ₂₁, hSign_Φ₂₁⟩

