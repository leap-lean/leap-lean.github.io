import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part31
import Submission.ConwayDiagram.TorusShell.Part33

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem single_step_collar_aligned_surface_compression (hLoop : StallingsLoopDiskProp)
    (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3)
    (c : ℝ)
    (K : List AnnTri3)
    (γ₀ : ℝ → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K)
    (hCont_γ₀ : ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1))
    (hLoop_γ₀ : γ₀ 0 = γ₀ 1)
    (hMaps_γ₀ : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (annSurfCoreInt Φ_col K))
    (hEss_γ₀ : ¬ IsNullhomotopicLoopIn (annSurfCoreInt Φ_col K) γ₀)
    (hNull_γ₀ : IsNullhomotopicLoopIn (annSubShell V_out O_sub Φ_col) γ₀) :
    ∃ K' : List AnnTri3,
      IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K' ∧
      annNegTwoChi K' + 4 ≤ annNegTwoChi K :=
by
  classical
  let W : Set R3 := V_out \ O_sub
  let W_mid : Set R3 := annSubShell V_out O_sub Φ_col

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  have hStrict_out : ∀ y ∈ W, 7 / 16 < plTorusDist (Φ_col y) →
      Φ_col y ∈ plTorusShell (7 / 16) (1 / 2) ∧ β_out (Φ_col y) = y := by
    intro y hy hgt
    have hy_not_in :
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      rintro ⟨v, ⟨hv_sh, hv_lt⟩, rfl⟩
      rw [hInv_βin v hv_sh] at hgt
      linarith
    have hy_in_out :
        y ∈ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hnot hy_not_in).2
      linarith
    rcases hy_in_out with ⟨u, ⟨hu_sh, _⟩, rfl⟩
    rw [hInv_βout u hu_sh]
    exact ⟨hu_sh, rfl⟩

  have hStrict_in : ∀ y ∈ W, plTorusDist (Φ_col y) < 5 / 16 →
      Φ_col y ∈ plTorusShell (1 / 4) (5 / 16) ∧ β_in (Φ_col y) = y := by
    intro y hy hlt
    have hy_not_out :
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      rintro ⟨u, ⟨hu_sh, hu_gt⟩, rfl⟩
      rw [hInv_βout u hu_sh] at hlt
      linarith
    have hy_in_in :
        y ∈ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hy_not_out hnot).1
      linarith
    rcases hy_in_in with ⟨v, ⟨hv_sh, _⟩, rfl⟩
    rw [hInv_βin v hv_sh]
    exact ⟨hv_sh, rfl⟩

  obtain ⟨_, _, _, _, hSub_K_Wmid, _, ⟨δ_col, hδ_col_pos, hδ_col_le, hCol_out, hCol_in⟩, _⟩ := id hSurf

  have hCont_rΦ : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) W :=
    hCont_dist.comp_continuousOn hPA_Φcol.1

  have hMaps_γ₀_W : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) W := by
    intro t ht
    exact (hSub_K_Wmid (hMaps_γ₀ ht).1).1

  have hCont_rγ : ContinuousOn (fun t : ℝ => plTorusDist (Φ_col (γ₀ t))) (Set.Icc (0 : ℝ) 1) :=
    hCont_rΦ.comp hCont_γ₀ hMaps_γ₀_W

  obtain ⟨t_min, ht_min, hIsMin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hCont_rγ
  obtain ⟨t_max, ht_max, hIsMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hCont_rγ

  let r_min : ℝ := plTorusDist (Φ_col (γ₀ t_min))
  let r_max : ℝ := plTorusDist (Φ_col (γ₀ t_max))
  have hr_min_gt : 39 / 128 < r_min := (hMaps_γ₀ ht_min).2.1
  have hr_max_lt : r_max < 57 / 128 := (hMaps_γ₀ ht_max).2.2
  have hr_γ_lo : ∀ t ∈ Set.Icc (0 : ℝ) 1, r_min ≤ plTorusDist (Φ_col (γ₀ t)) :=
    isMinOn_iff.mp hIsMin
  have hr_γ_hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, plTorusDist (Φ_col (γ₀ t)) ≤ r_max :=
    isMaxOn_iff.mp hIsMax
  have hr_min_le_max : r_min ≤ r_max := hr_γ_lo t_max ht_max

  let δ₀ : ℝ := min δ_col (min ((r_min - 39 / 128) / 2) ((57 / 128 - r_max) / 2))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hδ_col_pos (lt_min (by linarith) (by linarith))
  have hδ₀_le_col : δ₀ ≤ δ_col := min_le_left _ _
  have hδ₀_le_min : δ₀ ≤ (r_min - 39 / 128) / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₀_le_max : δ₀ ≤ (57 / 128 - r_max) / 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)

  let r₀ : ℝ := 39 / 128 + δ₀ / 8
  let r₁ : ℝ := 39 / 128 + δ₀ / 4
  let r₁' : ℝ := 39 / 128 + δ₀ / 2
  let r_lo : ℝ := 39 / 128 + δ₀
  let r_hi : ℝ := 57 / 128 - δ₀
  let r₂' : ℝ := 57 / 128 - δ₀ / 2
  let r₂ : ℝ := 57 / 128 - δ₀ / 4
  let r₃ : ℝ := 57 / 128 - δ₀ / 8

  have hr₀_lo : 39 / 128 < r₀ := by dsimp [r₀]; linarith
  have hr₀_r₁ : r₀ < r₁ := by dsimp [r₀, r₁]; linarith
  have hr₁_r₁' : r₁ < r₁' := by dsimp [r₁, r₁']; linarith
  have hr₁'_rlo : r₁' < r_lo := by dsimp [r₁', r_lo]; linarith
  have hrlo_col : r_lo ≤ 39 / 128 + δ_col := by dsimp [r_lo]; linarith
  have hr₁'_col : r₁' < 39 / 128 + δ_col := lt_of_lt_of_le hr₁'_rlo hrlo_col
  have hcol_rhi : 57 / 128 - δ_col ≤ r_hi := by dsimp [r_hi]; linarith
  have hrhi_r₂' : r_hi < r₂' := by dsimp [r_hi, r₂']; linarith
  have hcol_r₂' : 57 / 128 - δ_col < r₂' := lt_of_le_of_lt hcol_rhi hrhi_r₂'
  have hr₂'_r₂ : r₂' < r₂ := by dsimp [r₂', r₂]; linarith
  have hr₂_r₃ : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have hr₃_hi : r₃ < 57 / 128 := by dsimp [r₃]; linarith
  have hrlo_rhi : r_lo < r_hi := by dsimp [r_lo, r_hi]; linarith
  have hr₁'_r₂' : r₁' < r₂' := by linarith
  have hr₀_r₃ : r₀ < r₃ := by linarith
  have hrlo_lt_rmin : r_lo < r_min := by dsimp [r_lo]; linarith
  have hrmax_lt_rhi : r_max < r_hi := by dsimp [r_hi]; linarith

  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let U_win : Set R3 :=
    {y : R3 | y ∈ O_in \ N_in ∧ r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'}
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}

  have hComp_W : IsCompact W := hComp_V.diff hOpen_Osub
  have hClosed_W : IsClosed W := hComp_W.isClosed
  have hClosed_Wcore : IsClosed W_core := by
    have hEq : W_core = W ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r₁ r₂ := rfl
    rw [hEq]
    exact hCont_rΦ.preimage_isClosed_of_isClosed hClosed_W isClosed_Icc
  have hComp_Wcore : IsCompact W_core :=
    hComp_W.of_isClosed_subset hClosed_Wcore (fun _ hy => hy.1)

  have hWcore_sub_Wmid : W_core ⊆ W_mid := by
    rintro y ⟨hyW, hr1, hr2⟩
    refine ⟨hyW, by linarith, by linarith⟩
  have hWcore_sub_OinNin : W_core ⊆ O_in \ N_in :=
    Set.Subset.trans hWcore_sub_Wmid hSub_mid
  have hOinNin_sub_W : O_in \ N_in ⊆ W := by
    rw [← hInt_W]
    exact interior_subset
  have hOpen_OinNin : IsOpen (O_in \ N_in) := by
    rw [← hInt_W]
    exact isOpen_interior

  have hOpen_Uwin : IsOpen U_win := by
    have hEq : U_win = (O_in \ N_in) ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ioo r₁' r₂' :=
      rfl
    rw [hEq]
    exact (hCont_rΦ.mono hOinNin_sub_W).isOpen_inter_preimage hOpen_OinNin isOpen_Ioo

  have hUwin_sub_Wcore : U_win ⊆ W_core := by
    rintro y ⟨hyO, hr1', hr2'⟩
    exact ⟨hOinNin_sub_W hyO, le_of_lt (lt_trans hr₁_r₁' hr1'), le_of_lt (lt_trans hr2' hr₂'_r₂)⟩

  have hFcore_sub_Wcore : F_core ⊆ W_core := by
    rintro y ⟨hyK, hr1, hr2⟩
    exact ⟨(hSub_K_Wmid hyK).1, hr1, hr2⟩

  have hFcore_sub_coreInt : F_core ⊆ annSurfCoreInt Φ_col K := by
    rintro y ⟨hyK, hr1, hr2⟩
    exact ⟨hyK, by linarith, by linarith⟩

  let radialClamp : ℝ → R3 → R3 := fun r_tgt u =>
    let r_safe : ℝ := max (plTorusDist u) (1 / 4)
    let M_safe : ℝ := max (max (|u 0|) (|u 1|)) (3 / 2)
    let lam : ℝ := r_tgt / r_safe
    let c_sc : ℝ := (2 + lam * (M_safe - 2)) / M_safe
    BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)

  have hCont_clamp : ∀ r_tgt : ℝ, Continuous (radialClamp r_tgt) := by
    intro r_tgt
    have hCont_r : Continuous (fun u : R3 => max (plTorusDist u) (1 / 4)) :=
      hCont_dist.max continuous_const
    have hCont_M : Continuous (fun u : R3 => max (max (|u 0|) (|u 1|)) (3 / 2)) :=
      ((hCont_coord 0).abs.max (hCont_coord 1).abs).max continuous_const
    have hNe_r : ∀ u : R3, max (plTorusDist u) (1 / 4) ≠ 0 :=
      fun u => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hNe_M : ∀ u : R3, max (max (|u 0|) (|u 1|)) (3 / 2) ≠ 0 :=
      fun u => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hCont_lam : Continuous (fun u : R3 => r_tgt / max (plTorusDist u) (1 / 4)) :=
      continuous_const.div hCont_r hNe_r
    have hCont_c : Continuous (fun u : R3 =>
        (2 + (r_tgt / max (plTorusDist u) (1 / 4)) *
          (max (max (|u 0|) (|u 1|)) (3 / 2) - 2)) /
          max (max (|u 0|) (|u 1|)) (3 / 2)) :=
      (continuous_const.add (hCont_lam.mul (hCont_M.sub continuous_const))).div hCont_M hNe_M
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [radialClamp, BraidClosure.mkR3]
    · exact hCont_c.mul (hCont_coord 0)
    · exact hCont_c.mul (hCont_coord 1)
    · exact hCont_lam.mul (hCont_coord 2)

  have hCont_clamp_s : ∀ u : R3, Continuous (fun s : ℝ => radialClamp s u) := by
    intro u
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [radialClamp, BraidClosure.mkR3]
    · exact (((continuous_const.add ((continuous_id.div_const _).mul continuous_const)).div_const
        _).mul continuous_const)
    · exact (((continuous_const.add ((continuous_id.div_const _).mul continuous_const)).div_const
        _).mul continuous_const)
    · exact (continuous_id.div_const _).mul continuous_const

  have hClamp_props : ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        plTorusDist (radialClamp r_tgt u) = r_tgt ∧
        (plTorusDist u = r_tgt → radialClamp r_tgt u = u) := by
    intro r_tgt ⟨hr_lo, hr_hi⟩ u ⟨hu_lo, hu_hi⟩
    let M : ℝ := max (|u 0|) (|u 1|)
    have hM_sub : |M - 2| ≤ plTorusDist u := le_max_left _ _
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_sub).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hr_pos : 0 < plTorusDist u := by linarith
    have hr_ne : plTorusDist u ≠ 0 := ne_of_gt hr_pos
    have hr_safe : max (plTorusDist u) (1 / 4) = plTorusDist u := max_eq_left hu_lo
    have hM_safe : max M (3 / 2) = M := max_eq_left hM_lo
    let lam : ℝ := r_tgt / plTorusDist u
    have hlam_pos : 0 < lam := div_pos (by linarith) hr_pos
    have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
    have hprod_lo : -r_tgt ≤ lam * (M - 2) := by
      have h1 : -(plTorusDist u) ≤ M - 2 := (abs_le.mp hM_sub).1
      have h2 : lam * -(plTorusDist u) ≤ lam * (M - 2) :=
        mul_le_mul_of_nonneg_left h1 hlam_nonneg
      have h3 : lam * -(plTorusDist u) = -r_tgt := by
        dsimp only [lam]
        field_simp [hr_ne]
      linarith
    have hnum_pos : 0 < 2 + lam * (M - 2) := by linarith
    let c_sc : ℝ := (2 + lam * (M - 2)) / M
    have hc_pos : 0 < c_sc := div_pos hnum_pos hM_pos
    have hc_nonneg : 0 ≤ c_sc := le_of_lt hc_pos
    have hrc0 : (radialClamp r_tgt u) 0 = c_sc * u 0 := by
      dsimp only [radialClamp, c_sc, lam, M]
      rw [hr_safe, hM_safe]
      dsimp [BraidClosure.mkR3, M]
    have hrc1 : (radialClamp r_tgt u) 1 = c_sc * u 1 := by
      dsimp only [radialClamp, c_sc, lam, M]
      rw [hr_safe, hM_safe]
      dsimp [BraidClosure.mkR3, M]
    have hrc2 : (radialClamp r_tgt u) 2 = lam * u 2 := by
      dsimp only [radialClamp, lam]
      rw [hr_safe]
      simp [BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · have hmax_c : max (|c_sc * u 0|) (|c_sc * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c_sc, M]
        exact div_mul_cancel₀ _ hM_ne
      dsimp only [plTorusDist]
      rw [hrc0, hrc1, hrc2, hmax_c,
        show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg]
      change lam * plTorusDist u = r_tgt
      dsimp only [lam]
      exact div_mul_cancel₀ _ hr_ne
    · intro hEq_r
      have hlam_one : lam = 1 := by
        dsimp only [lam]
        rw [← hEq_r, div_self hr_ne]
      have hc_one : c_sc = 1 := by
        dsimp only [c_sc]
        rw [hlam_one, show 2 + 1 * (M - 2) = M by ring, div_self hM_ne]
      ext i
      fin_cases i
      · change (radialClamp r_tgt u) 0 = u 0
        rw [hrc0, hc_one, one_mul]
      · change (radialClamp r_tgt u) 1 = u 1
        rw [hrc1, hc_one, one_mul]
      · change (radialClamp r_tgt u) 2 = u 2
        rw [hrc2, hlam_one, one_mul]

  have hInt_Wcore : ∀ y ∈ interior W_core,
      r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂ := by
    intro y hy_int
    rcases interior_subset hy_int with ⟨hyW, hr1_le, hr2_le⟩
    have hu_sh : Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol hyW
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le hr1_le with hlt | heq
      · exact hlt
      · exfalso
        have hr1_lt_516 : r₁ < 5 / 16 := by linarith
        have hr1_gt_14 : (1 / 4 : ℝ) < r₁ := by linarith
        have hβ_eq : β_in (Φ_col y) = y := (hStrict_in y hyW (by linarith)).2
        have hcl_eq : radialClamp r₁ (Φ_col y) = Φ_col y :=
          (hClamp_props r₁ ⟨by linarith, by linarith⟩ (Φ_col y) hu_sh).2 heq.symm
        let g_in : ℝ → R3 := fun s => β_in (radialClamp s (Φ_col y))
        have hMaps_gin : Set.MapsTo (fun s => radialClamp s (Φ_col y))
            (Set.Icc (1 / 4 : ℝ) (5 / 16)) (plTorusShell (1 / 4) (5 / 16)) := by
          intro s ⟨hs1, hs2⟩
          have hd := (hClamp_props s ⟨hs1, by linarith⟩ (Φ_col y) hu_sh).1
          exact ⟨by linarith, by linarith⟩
        have hContOn_gin : ContinuousOn g_in (Set.Icc (1 / 4 : ℝ) (5 / 16)) :=
          hOri_βin.1.comp (hCont_clamp_s (Φ_col y)).continuousOn hMaps_gin
        have hContAt_gin : ContinuousAt g_in r₁ :=
          hContOn_gin.continuousAt (Icc_mem_nhds hr1_gt_14 hr1_lt_516)
        have hNhds : g_in ⁻¹' (interior W_core) ∈ nhds r₁ := by
          refine hContAt_gin.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
          dsimp [g_in]
          rw [hcl_eq, hβ_eq]
          exact hy_int
        obtain ⟨ε_s, hε_pos, hBall_s⟩ := Metric.mem_nhds_iff.mp hNhds
        let s₀ : ℝ := max (1 / 4) (r₁ - ε_s / 2)
        have hs₀_lo : 1 / 4 ≤ s₀ := le_max_left _ _
        have hs₀_lt : s₀ < r₁ := max_lt hr1_gt_14 (by linarith)
        have hs₀_ball : s₀ ∈ Metric.ball r₁ ε_s := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          have hle : r₁ - ε_s / 2 ≤ s₀ := le_max_right _ _
          linarith
        have hgs₀_core : g_in s₀ ∈ W_core := interior_subset (hBall_s hs₀_ball)
        have hs₀_Icc : s₀ ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := ⟨hs₀_lo, by linarith⟩
        have hv₀_sh : radialClamp s₀ (Φ_col y) ∈ plTorusShell (1 / 4) (5 / 16) :=
          hMaps_gin hs₀_Icc
        have hd_s₀ : plTorusDist (Φ_col (g_in s₀)) = s₀ := by
          dsimp [g_in]
          rw [hInv_βin _ hv₀_sh, (hClamp_props s₀ ⟨hs₀_lo, by linarith⟩ (Φ_col y) hu_sh).1]
        have hge : r₁ ≤ plTorusDist (Φ_col (g_in s₀)) := hgs₀_core.2.1
        linarith
    · rcases lt_or_eq_of_le hr2_le with hlt | heq
      · exact hlt
      · exfalso
        have hr2_gt_716 : (7 / 16 : ℝ) < r₂ := by linarith
        have hr2_lt_12 : r₂ < 1 / 2 := by linarith
        have hβ_eq : β_out (Φ_col y) = y := (hStrict_out y hyW (by linarith)).2
        have hcl_eq : radialClamp r₂ (Φ_col y) = Φ_col y :=
          (hClamp_props r₂ ⟨by linarith, by linarith⟩ (Φ_col y) hu_sh).2 heq
        let g_out : ℝ → R3 := fun s => β_out (radialClamp s (Φ_col y))
        have hMaps_gout : Set.MapsTo (fun s => radialClamp s (Φ_col y))
            (Set.Icc (7 / 16 : ℝ) (1 / 2)) (plTorusShell (7 / 16) (1 / 2)) := by
          intro s ⟨hs1, hs2⟩
          have hd := (hClamp_props s ⟨by linarith, hs2⟩ (Φ_col y) hu_sh).1
          exact ⟨by linarith, by linarith⟩
        have hContOn_gout : ContinuousOn g_out (Set.Icc (7 / 16 : ℝ) (1 / 2)) :=
          hOri_βout.1.comp (hCont_clamp_s (Φ_col y)).continuousOn hMaps_gout
        have hContAt_gout : ContinuousAt g_out r₂ :=
          hContOn_gout.continuousAt (Icc_mem_nhds hr2_gt_716 hr2_lt_12)
        have hNhds : g_out ⁻¹' (interior W_core) ∈ nhds r₂ := by
          refine hContAt_gout.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
          dsimp [g_out]
          rw [hcl_eq, hβ_eq]
          exact hy_int
        obtain ⟨ε_s, hε_pos, hBall_s⟩ := Metric.mem_nhds_iff.mp hNhds
        let s₀ : ℝ := min (1 / 2) (r₂ + ε_s / 2)
        have hs₀_hi : s₀ ≤ 1 / 2 := min_le_left _ _
        have hs₀_gt : r₂ < s₀ := lt_min hr2_lt_12 (by linarith)
        have hs₀_ball : s₀ ∈ Metric.ball r₂ ε_s := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          have hle : s₀ ≤ r₂ + ε_s / 2 := min_le_right _ _
          linarith
        have hgs₀_core : g_out s₀ ∈ W_core := interior_subset (hBall_s hs₀_ball)
        have hs₀_Icc : s₀ ∈ Set.Icc (7 / 16 : ℝ) (1 / 2) := ⟨by linarith, hs₀_hi⟩
        have hu₀_sh : radialClamp s₀ (Φ_col y) ∈ plTorusShell (7 / 16) (1 / 2) :=
          hMaps_gout hs₀_Icc
        have hd_s₀ : plTorusDist (Φ_col (g_out s₀)) = s₀ := by
          dsimp [g_out]
          rw [hInv_βout _ hu₀_sh, (hClamp_props s₀ ⟨by linarith, hs₀_hi⟩ (Φ_col y) hu_sh).1]
        have hle : plTorusDist (Φ_col (g_out s₀)) ≤ r₂ := hgs₀_core.2.2
        linarith

  let W_win_cl : Set R3 :=
    {y : R3 | y ∈ W_mid ∧ r_lo ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_hi}
  let W_hi_cap : Set R3 := {y : R3 | y ∈ W_mid ∧ r_hi ≤ plTorusDist (Φ_col y)}
  let W_lo_cap : Set R3 := {y : R3 | y ∈ W_mid ∧ plTorusDist (Φ_col y) ≤ r_lo}
  let ret_win : R3 → R3 := fun y =>
    if r_hi < plTorusDist (Φ_col y) then β_out (radialClamp r_hi (Φ_col y))
    else if plTorusDist (Φ_col y) < r_lo then β_in (radialClamp r_lo (Φ_col y))
    else y

  have hSub_mid_W : W_mid ⊆ W := fun _ hy => hy.1
  have hClosed_mid : IsClosed W_mid := by
    have hEq : W_mid = W ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc (19 / 64 : ℝ) (29 / 64) :=
      rfl
    rw [hEq]
    exact hCont_rΦ.preimage_isClosed_of_isClosed hClosed_W isClosed_Icc
  have hCont_rΦ_mid : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) W_mid :=
    hCont_rΦ.mono hSub_mid_W
  have hClosed_win_cl : IsClosed W_win_cl := by
    have hEq : W_win_cl = W_mid ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r_lo r_hi :=
      rfl
    rw [hEq]
    exact hCont_rΦ_mid.preimage_isClosed_of_isClosed hClosed_mid isClosed_Icc
  have hClosed_hi_cap : IsClosed W_hi_cap := by
    have hEq : W_hi_cap = W_mid ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ici r_hi := rfl
    rw [hEq]
    exact hCont_rΦ_mid.preimage_isClosed_of_isClosed hClosed_mid isClosed_Ici
  have hClosed_lo_cap : IsClosed W_lo_cap := by
    have hEq : W_lo_cap = W_mid ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Iic r_lo := rfl
    rw [hEq]
    exact hCont_rΦ_mid.preimage_isClosed_of_isClosed hClosed_mid isClosed_Iic

  have hMid_union : W_mid = (W_win_cl ∪ W_hi_cap) ∪ W_lo_cap := by
    ext y
    constructor
    · intro hy
      rcases le_total r_hi (plTorusDist (Φ_col y)) with hhi | hhi
      · exact Or.inl (Or.inr ⟨hy, hhi⟩)
      · rcases le_total (plTorusDist (Φ_col y)) r_lo with hlo | hlo
        · exact Or.inr ⟨hy, hlo⟩
        · exact Or.inl (Or.inl ⟨hy, hlo, hhi⟩)
    · rintro ((hwin | hhi) | hlo)
      · exact hwin.1
      · exact hhi.1
      · exact hlo.1

  have hEqOn_ret_win : Set.EqOn ret_win (fun y => y) W_win_cl := by
    rintro y ⟨_, hlo, hhi⟩
    have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := not_lt.mpr hhi
    have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := not_lt.mpr hlo
    dsimp only [ret_win]
    simp only [hn1, hn2, ↓reduceIte]

  have hEqOn_ret_hi : Set.EqOn ret_win
      (fun y => β_out (radialClamp r_hi (Φ_col y))) W_hi_cap := by
    rintro y ⟨hy_mid, hhi⟩
    rcases lt_or_eq_of_le hhi with hgt | heq
    · dsimp only [ret_win]
      simp only [hgt, ↓reduceIte]
    · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := by linarith
      dsimp only [ret_win]
      simp only [hn1, hn2, ↓reduceIte]
      have hclamp_id := (hClamp_props r_hi ⟨by linarith, by linarith⟩
        (Φ_col y) (hMaps_Φcol hy_mid.1)).2 heq.symm
      have hβ_id := (hStrict_out y hy_mid.1 (by linarith)).2
      rw [hclamp_id, hβ_id]

  have hEqOn_ret_lo : Set.EqOn ret_win
      (fun y => β_in (radialClamp r_lo (Φ_col y))) W_lo_cap := by
    rintro y ⟨hy_mid, hlo⟩
    rcases lt_or_eq_of_le hlo with hlt | heq
    · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by linarith
      dsimp only [ret_win]
      simp only [hn1, hlt, ↓reduceIte]
    · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := by linarith
      dsimp only [ret_win]
      simp only [hn1, hn2, ↓reduceIte]
      have hclamp_id := (hClamp_props r_lo ⟨by linarith, by linarith⟩
        (Φ_col y) (hMaps_Φcol hy_mid.1)).2 heq
      have hβ_id := (hStrict_in y hy_mid.1 (by linarith)).2
      rw [hclamp_id, hβ_id]

  have hMaps_clamp_hi : Set.MapsTo (fun y => radialClamp r_hi (Φ_col y))
      W (plTorusShell (7 / 16) (1 / 2)) := by
    intro y hyW
    have hd := (hClamp_props r_hi ⟨by linarith, by linarith⟩ (Φ_col y) (hMaps_Φcol hyW)).1
    exact ⟨by linarith, by linarith⟩

  have hMaps_clamp_lo : Set.MapsTo (fun y => radialClamp r_lo (Φ_col y))
      W (plTorusShell (1 / 4) (5 / 16)) := by
    intro y hyW
    have hd := (hClamp_props r_lo ⟨by linarith, by linarith⟩ (Φ_col y) (hMaps_Φcol hyW)).1
    exact ⟨by linarith, by linarith⟩

  have hCont_ret_win : ContinuousOn ret_win W_mid := by
    have hCont_cl : ContinuousOn ret_win W_win_cl :=
      continuousOn_id.congr hEqOn_ret_win
    have hCont_hi : ContinuousOn ret_win W_hi_cap := by
      refine (hOri_βout.1.comp
        (((hCont_clamp r_hi).comp_continuousOn hPA_Φcol.1).mono
          (fun _ hy => hy.1.1))
        (hMaps_clamp_hi.mono_left (fun _ hy => hy.1.1))).congr hEqOn_ret_hi
    have hCont_lo : ContinuousOn ret_win W_lo_cap := by
      refine (hOri_βin.1.comp
        (((hCont_clamp r_lo).comp_continuousOn hPA_Φcol.1).mono
          (fun _ hy => hy.1.1))
        (hMaps_clamp_lo.mono_left (fun _ hy => hy.1.1))).congr hEqOn_ret_lo
    rw [hMid_union]
    exact (hCont_cl.union_of_isClosed hCont_hi hClosed_win_cl hClosed_hi_cap).union_of_isClosed
      hCont_lo (hClosed_win_cl.union hClosed_hi_cap) hClosed_lo_cap

  have hMaps_ret_win : Set.MapsTo ret_win W_mid U_win := by
    intro y hy_mid
    rw [hMid_union] at hy_mid
    rcases hy_mid with (hwin | hhi) | hlo
    · rw [hEqOn_ret_win hwin]
      exact ⟨hSub_mid hwin.1, lt_of_lt_of_le hr₁'_rlo hwin.2.1, lt_of_le_of_lt hwin.2.2 hrhi_r₂'⟩
    · rw [hEqOn_ret_hi hhi]
      have hu_sh := hMaps_clamp_hi hhi.1.1
      have hd := (hClamp_props r_hi ⟨by linarith, by linarith⟩
        (Φ_col y) (hMaps_Φcol hhi.1.1)).1
      have hβ_mid : β_out (radialClamp r_hi (Φ_col y)) ∈ W_mid :=
        ⟨hMaps_βout hu_sh, by rw [hInv_βout _ hu_sh, hd]; linarith,
          by rw [hInv_βout _ hu_sh, hd]; linarith⟩
      refine ⟨hSub_mid hβ_mid, ?_, ?_⟩
      · rw [hInv_βout _ hu_sh, hd]; linarith
      · rw [hInv_βout _ hu_sh, hd]; exact hrhi_r₂'
    · rw [hEqOn_ret_lo hlo]
      have hv_sh := hMaps_clamp_lo hlo.1.1
      have hd := (hClamp_props r_lo ⟨by linarith, by linarith⟩
        (Φ_col y) (hMaps_Φcol hlo.1.1)).1
      have hβ_mid : β_in (radialClamp r_lo (Φ_col y)) ∈ W_mid :=
        ⟨hMaps_βin hv_sh, by rw [hInv_βin _ hv_sh, hd]; linarith,
          by rw [hInv_βin _ hv_sh, hd]; linarith⟩
      refine ⟨hSub_mid hβ_mid, ?_, ?_⟩
      · rw [hInv_βin _ hv_sh, hd]; exact hr₁'_rlo
      · rw [hInv_βin _ hv_sh, hd]; linarith

  have hMaps_γ₀_win_cl : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) W_win_cl := by
    intro t ht
    exact ⟨hSub_K_Wmid (hMaps_γ₀ ht).1,
      le_of_lt (lt_of_lt_of_le hrlo_lt_rmin (hr_γ_lo t ht)),
      le_of_lt (lt_of_le_of_lt (hr_γ_hi t ht) hrmax_lt_rhi)⟩

  have hMaps_γ₀_Uwin_Fcore : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (U_win ∩ F_core) := by
    intro t ht
    have hcl := hMaps_γ₀_win_cl ht
    have hr1_le : r₁ ≤ plTorusDist (Φ_col (γ₀ t)) := by linarith [hcl.2.1]
    have hr2_le : plTorusDist (Φ_col (γ₀ t)) ≤ r₂ := by linarith [hcl.2.2]
    refine ⟨⟨hSub_mid hcl.1, lt_of_lt_of_le hr₁'_rlo hcl.2.1, lt_of_le_of_lt hcl.2.2 hrhi_r₂'⟩,
      ⟨(hMaps_γ₀ ht).1, hr1_le, hr2_le⟩⟩

  have hNull_Uwin : IsNullhomotopicLoopIn U_win γ₀ := by
    rcases hNull_γ₀ with ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
    refine ⟨fun p => ret_win (H p), ?_, ?_, ?_, ?_⟩
    · exact hCont_ret_win.comp hCont_H (fun p hp => hMaps_H p.1 hp.1 p.2 hp.2)
    · intro s hs t ht
      exact hMaps_ret_win (hMaps_H s hs t ht)
    · intro t ht
      dsimp only
      have h0 : H (0, t) = γ₀ t := (hEnd_H t ht).1
      have h1 : H (1, t) = γ₀ 0 := (hEnd_H t ht).2
      have ht_cl : γ₀ t ∈ W_win_cl := hMaps_γ₀_win_cl ht
      have h0_cl : γ₀ 0 ∈ W_win_cl := hMaps_γ₀_win_cl ⟨le_rfl, zero_le_one⟩
      exact ⟨by rw [h0, hEqOn_ret_win ht_cl], by rw [h1, hEqOn_ret_win h0_cl]⟩
    · intro s hs
      dsimp only
      rw [hPer_H s hs]

  have hEss_Fcore : ¬ IsNullhomotopicLoopIn F_core γ₀ := by
    rintro ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
    exact hEss_γ₀ ⟨H, hCont_H,
      fun s hs t ht => hFcore_sub_coreInt (hMaps_H s hs t ht), hEnd_H, hPer_H⟩

  obtain ⟨Ψ_K, Φ_bic, π₀, ρ_out, cells_core, cells_MK, O_Bp, O_Bm,
      S_pos, K_ext_pos, S_neg, K_ext_neg,
      hPart_Wcore, hCont_Ψ, hNonneg_Ψ, hAff_Ψ, hZero_Ψ, hCont_Φbic, hAbs_Φbic,
      hComp_MK, hPart_MK, hMan_MK, hOpen_OBp, hOpen_OBm, hBdry_OBp, hBdry_OBm,
      hCont_π₀, hMaps_π₀, hId_π₀, hCont_ρ, hMaps_ρ, hId_ρ,
      hRay_pos, hRay_neg, hRay_win,
      hOri_Spos, hOri_Kext_pos, hCarr_Spos, hSub_Spos_bdry, hSub_Kext_pos,
      hInter_pos, hBdryR_pos, hAdj_pos, hClopen_pos, hSurf_pos, hChi_pos, hLift_pos,
      hOri_Sneg, hOri_Kext_neg, hCarr_Sneg, hSub_Sneg_bdry, hSub_Kext_neg,
      hInter_neg, hBdryR_neg, hAdj_neg, hClopen_neg, hSurf_neg, hChi_neg, hLift_neg⟩ :=
    core_subshell_unsigned_slit_and_local_bicollar
      V_out O_in N_in O_sub cells_W σ_ori β_out β_in Φ_col c δ_col r₀ r₁ r₁' r₂' r₂ r₃ K
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hInt_W hSub_mid hPart_W hσ_ori
      hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin hDisj_β
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol hSurf
      hδ_col_pos hδ_col_le hCol_out hCol_in
      hr₀_lo hr₀_r₁ hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_r₃ hr₃_hi

  let M_K : Set R3 := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
  let Sig_p : Set R3 := O_Bp ∩ (M_K \ interior M_K)
  let Sig_m : Set R3 := O_Bm ∩ (M_K \ interior M_K)

  have hSig_p_eq : Sig_p = {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = 1 / 2} := by
    change O_Bp ∩ (M_K \ interior M_K) = _
    rw [hBdry_OBp]
    ext y
    constructor
    · rintro ⟨hy_core, hΨ, hΦ, hr1', hr2'⟩
      exact ⟨⟨hWcore_sub_OinNin hy_core, hr1', hr2'⟩, hΨ, hΦ⟩
    · rintro ⟨hy_win, hΨ, hΦ⟩
      exact ⟨hUwin_sub_Wcore hy_win, hΨ, hΦ, hy_win.2.1, hy_win.2.2⟩

  have hSig_m_eq : Sig_m = {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -(1 / 2)} := by
    change O_Bm ∩ (M_K \ interior M_K) = _
    rw [hBdry_OBm]
    ext y
    constructor
    · rintro ⟨hy_core, hΨ, hΦ, hr1', hr2'⟩
      exact ⟨⟨hWcore_sub_OinNin hy_core, hr1', hr2'⟩, hΨ, hΦ⟩
    · rintro ⟨hy_win, hΨ, hΦ⟩
      exact ⟨hUwin_sub_Wcore hy_win, hΨ, hΦ, hy_win.2.1, hy_win.2.2⟩

  have hPos_ρ : ∀ y ∈ U_win, Ψ_K y ≤ 1 / 2 → 0 < Φ_bic y →
      ρ_out y ∈ Sig_p ∧ π₀ (ρ_out y) = π₀ y := by
    intro y hy_win hΨ_le hΦ_pos
    have hy_core : y ∈ W_core := hUwin_sub_Wcore hy_win
    have hAbs : |Φ_bic y| = Ψ_K y := hAbs_Φbic y hy_core (by linarith)
    have hΨ_pos : 0 < Ψ_K y := by
      rw [← hAbs]
      exact abs_pos.mpr (ne_of_gt hΦ_pos)
    have hy_not_F : y ∉ F_core := fun hyF =>
      ne_of_gt hΨ_pos ((hZero_Ψ y hy_core).mpr hyF)
    have hρ_core : ρ_out y ∈ W_core := (hMaps_ρ ⟨hy_core, hy_not_F⟩).1
    obtain ⟨hΨ_ρ, hΦ_ρ, hπ_ρ⟩ := hRay_pos y hy_core hΨ_le hΦ_pos
    obtain ⟨hr1'_ρ, hr2'_ρ⟩ :=
      hRay_win y hy_core hy_win.2.1 hy_win.2.2 hΨ_pos hΨ_le
    refine ⟨?_, hπ_ρ⟩
    rw [hSig_p_eq]
    exact ⟨⟨hWcore_sub_OinNin hρ_core, hr1'_ρ, hr2'_ρ⟩, by linarith, hΦ_ρ⟩

  have hNeg_ρ : ∀ y ∈ U_win, Ψ_K y ≤ 1 / 2 → Φ_bic y < 0 →
      ρ_out y ∈ Sig_m ∧ π₀ (ρ_out y) = π₀ y := by
    intro y hy_win hΨ_le hΦ_neg
    have hy_core : y ∈ W_core := hUwin_sub_Wcore hy_win
    have hAbs : |Φ_bic y| = Ψ_K y := hAbs_Φbic y hy_core (by linarith)
    have hΨ_pos : 0 < Ψ_K y := by
      rw [← hAbs]
      exact abs_pos.mpr (ne_of_lt hΦ_neg)
    have hy_not_F : y ∉ F_core := fun hyF =>
      ne_of_gt hΨ_pos ((hZero_Ψ y hy_core).mpr hyF)
    have hρ_core : ρ_out y ∈ W_core := (hMaps_ρ ⟨hy_core, hy_not_F⟩).1
    obtain ⟨hΨ_ρ, hΦ_ρ, hπ_ρ⟩ := hRay_neg y hy_core hΨ_le hΦ_neg
    obtain ⟨hr1'_ρ, hr2'_ρ⟩ :=
      hRay_win y hy_core hy_win.2.1 hy_win.2.2 hΨ_pos hΨ_le
    refine ⟨?_, hπ_ρ⟩
    rw [hSig_m_eq]
    exact ⟨⟨hWcore_sub_OinNin hρ_core, hr1'_ρ, hr2'_ρ⟩, by linarith, hΦ_ρ⟩

  obtain ⟨γ_star, hCont_γstar, hLoop_γstar, hNull_γstar, hBranch_γstar⟩ :=
    nullhomotopy_unsigned_level_cut_innermost_loop
      W_core U_win F_core M_K Sig_p Sig_m cells_core (1 / 2) Ψ_K Φ_bic π₀ ρ_out γ₀
      ⟨by norm_num, by norm_num⟩
      hComp_Wcore hPart_Wcore hOpen_Uwin hUwin_sub_Wcore hFcore_sub_Wcore
      rfl hSig_p_eq hSig_m_eq
      hCont_Ψ hNonneg_Ψ hAff_Ψ hZero_Ψ hCont_Φbic hAbs_Φbic
      hCont_π₀ hMaps_π₀ hId_π₀ hCont_ρ hMaps_ρ hId_ρ
      hPos_ρ hNeg_ρ
      (fun α hC hL hM => (hLift_pos α hC hL hM).1)
      (fun α hC hL hM => (hLift_neg α hC hL hM).1)
      hCont_γ₀ hLoop_γ₀ hMaps_γ₀_Uwin_Fcore hEss_Fcore hNull_Uwin

  have hMK_sub_Wcore : M_K ⊆ W_core := fun _ hy => hy.1
  have hInt_MK : ∀ y ∈ interior M_K,
      r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂ :=
    fun y hy => hInt_Wcore y (interior_mono hMK_sub_Wcore hy)

  rcases model_torus_polar_coords_and_core_noncontractible with
    ⟨hMP_cont, _, hMP_proj, hMP_dist, hMP_left, hMP_right, _, _⟩
  have hPolar := And.intro hMP_cont (And.intro hMP_proj (And.intro hMP_dist (And.intro hMP_left hMP_right)))

  have hFinishSide : ∀ (O_B : Set R3) (S K_ext : List AnnTri3),
      IsOpen O_B →
      IsOrientedTriSurf2 S →
      IsOrientedTriSurf2 K_ext →
      annSurfCarrier S ⊆ W_core →
      annSurfCarrier S ⊆ M_K \ interior M_K →
      annSurfCarrier K_ext ⊆
        {y : R3 | y ∈ W_mid ∧ (plTorusDist (Φ_col y) ≤ r₁ ∨ r₂ ≤ plTorusDist (Φ_col y))} →
      annSurfCarrier S ∩ annSurfCarrier K_ext = annBdryCarrier S →
      (∀ y ∈ annBdryCarrier S, plTorusDist (Φ_col y) = r₁ ∨ plTorusDist (Φ_col y) = r₂) →
      (∀ t ∈ K_ext, (annTriSet t ∩ annBdryCarrier S).Nonempty →
        ∀ y ∈ annTriSet t, r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃) →
      (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext →
        IsClosed C → IsClosed (annSurfCarrier K_ext \ C) →
        (C ∩ annBdryCarrier (S ++ K_ext)).Nonempty) →
      IsCollarAlignedSurf W_mid β_out β_in Φ_col c (S ++ K_ext) →
      annNegTwoChi (S ++ K_ext) = annNegTwoChi K →
      O_B ∩ (M_K \ interior M_K) =
        {y : R3 | y ∈ annSurfCarrier S ∧ r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} →
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc 0 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc 0 1) (O_B ∩ (M_K \ interior M_K)) →
        IsNullhomotopicLoopIn (annSurfCarrier S) α →
        IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α) →
      Set.MapsTo γ_star (Set.Icc (0 : ℝ) 1) (O_B ∩ (M_K \ interior M_K)) →
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) γ_star →
      ∃ K' : List AnnTri3,
        IsCollarAlignedSurf W_mid β_out β_in Φ_col c K' ∧
        annNegTwoChi K' + 4 ≤ annNegTwoChi K := by
    intro O_B S K_ext hOpen_OB hOri_S hOri_Kext hSub_S_core hSub_S_bdry hSub_Kext
      hInter hBdryR hAdj hClopen hSurf_S hChi_S hBdry_OB_S hLift_S hMaps_γs hEss_γs
    obtain ⟨E_Δ, hPA_E, hInj_E, hSub_E, hBdry_E, hRim_E, hEss_rim⟩ :=
      hLoop M_K cells_MK O_B γ_star hComp_MK hPart_MK hMan_MK hOpen_OB
        hCont_γstar hLoop_γstar hMaps_γs hNull_γstar hEss_γs
    obtain ⟨K_rem, D_pos, D_neg, P_pos, P_neg, hSplit⟩ :=
      handle_rim_excision_and_barycentric_cap_surgery
        V_out O_sub β_out β_in Φ_col E_Δ c r₀ r₁ r₁' r₂' r₂ r₃ S K_ext M_K O_B
        hr₀_lo hr₀_r₁ hr₁_r₁' hr₁'_r₂' hr₂'_r₂ hr₂_r₃ hr₃_hi
        hComp_V hOpen_Osub hPA_Φcol.1 hOri_S hOri_Kext hSub_S_core hSub_S_bdry
        hSub_Kext hInter hBdryR hAdj hClopen hSurf_S hMK_sub_Wcore hInt_MK
        hBdry_OB_S hLift_S hPA_E hInj_E hSub_E hBdry_E hRim_E hEss_rim
    obtain ⟨K', hSurf_K', hChi_K'⟩ :=
      surgered_surface_component_and_sphere_exclusion
        hPolar V_out O_sub β_out β_in Φ_col c r₀ r₃
        (S ++ K_ext) S K_rem D_pos D_neg P_pos P_neg
        hr₀_lo hr₀_r₃ hr₃_hi hComp_V hOpen_Osub
        hInj_βout hMaps_βout hOri_βout.1 hInj_βin hMaps_βin hOri_βin.1 hDisj_β
        hPA_Φcol.1 hMaps_Φcol hInv_βout hInv_βin hSurf_S hSplit
    rw [hChi_S] at hChi_K'
    exact ⟨K', hSurf_K', hChi_K'⟩

  rcases hBranch_γstar with ⟨hMaps_p, hEss_p⟩ | ⟨hMaps_m, hEss_m⟩
  · refine hFinishSide O_Bp S_pos K_ext_pos hOpen_OBp hOri_Spos hOri_Kext_pos
      (fun y hy => by rw [hCarr_Spos] at hy; exact hy.1)
      hSub_Spos_bdry hSub_Kext_pos hInter_pos hBdryR_pos hAdj_pos hClopen_pos
      hSurf_pos hChi_pos ?_ (fun α hC hL hM => (hLift_pos α hC hL hM).2) hMaps_p hEss_p
    rw [hBdry_OBp, hCarr_Spos]
    ext y
    simp only [Set.mem_setOf_eq]
    tauto
  · refine hFinishSide O_Bm S_neg K_ext_neg hOpen_OBm hOri_Sneg hOri_Kext_neg
      (fun y hy => by rw [hCarr_Sneg] at hy; exact hy.1)
      hSub_Sneg_bdry hSub_Kext_neg hInter_neg hBdryR_neg hAdj_neg hClopen_neg
      hSurf_neg hChi_neg ?_ (fun α hC hL hM => (hLift_neg α hC hL hM).2) hMaps_m hEss_m
    rw [hBdry_OBm, hCarr_Sneg]
    ext y
    simp only [Set.mem_setOf_eq]
    tauto


theorem interior_surf_conical_cube_link_loop (domTris : List AnnTri3) (f_ann : R3 → R3)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (u₀ : R3) (hu₀ : u₀ ∈ annModelMid)
    (hLo : 19 / 64 < plTorusDist u₀) (hHi : plTorusDist u₀ < 29 / 64)
    (O_amb : Set R3) (hOpen_amb : IsOpen O_amb) (hy₀_amb : f_ann u₀ ∈ O_amb) :
    ∃ (δ₀ ρ : ℝ) (V_γ : List R3),
      0 < δ₀ ∧ 0 < ρ ∧
      let y₀ := f_ann u₀
      let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}
      let S_sq : Set R3 := {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| ≤ δ₀ ∧ |u 2 - u₀ 2| ≤ δ₀}
      let U_sq : Set R3 := {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| < δ₀ ∧ |u 2 - u₀ 2| < δ₀}
      U ⊆ O_amb ∧
      S_sq ⊆ {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} ∧
      (∀ d ∈ domTris, u₀ ∉ annTriSet d → Disjoint S_sq (annTriSet d)) ∧
      SegmentSimple V_γ ∧
      plEdgeUnion V_γ ⊆ plCubeBdry 1 ∧
      U ∩ (f_ann '' annModelMid) =
        {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = y₀ + (ρ * s) • q} ∧
      (∀ u ∈ annModelMid, f_ann u ∈ U → u ∈ U_sq) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => by
    simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => by
    simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => by
    simp [BraidClosure.mkR3]
  have hInner_mk : ∀ (x y z : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 x y z) v = x * v 0 + y * v 1 + z * v 2 := by
    intro x y z v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3, mul_comm]
  have hNormSq : ∀ v : R3, ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2 := by
    intro v
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
    rw [Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, add_assoc] using h
  let cubeNorm : R3 → ℝ := fun z => max (|z 0|) (max (|z 1|) (|z 2|))
  have hCont_cubeNorm : Continuous cubeNorm :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hCoord_le_cube : ∀ (z : R3) (i : Fin 3), |z i| ≤ cubeNorm z := by
    intro z i
    fin_cases i
    · exact le_max_left (|z 0|) _
    · exact le_trans (le_max_left (|z 1|) (|z 2|)) (le_max_right (|z 0|) _)
    · exact le_trans (le_max_right (|z 1|) (|z 2|)) (le_max_right (|z 0|) _)
  have hCubeNorm_nonneg : ∀ z : R3, 0 ≤ cubeNorm z :=
    fun z => le_trans (abs_nonneg (z 0)) (le_max_left _ _)
  have hCubeNorm_le_iff : ∀ (z : R3) (r : ℝ), cubeNorm z ≤ r ↔ ∀ i : Fin 3, |z i| ≤ r := by
    intro z r
    constructor
    · intro h i
      exact le_trans (hCoord_le_cube z i) h
    · intro h
      exact max_le (h 0) (max_le (h 1) (h 2))
  have hCubeNorm_smul : ∀ (c : ℝ) (z : R3), 0 ≤ c → cubeNorm (c • z) = c * cubeNorm z := by
    intro c z hc
    have h0 : (c • z) 0 = c * z 0 := by simp
    have h1 : (c • z) 1 = c * z 1 := by simp
    have h2 : (c • z) 2 = c * z 2 := by simp
    dsimp only [cubeNorm]
    rw [h0, h1, h2, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc,
      ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]
  have hget_eq : ∀ {α : Type} (xs : List α) {a b : ℕ} (h : a = b)
      (ha : a < xs.length) (hb : b < xs.length), xs[a]'ha = xs[b]'hb := by
    intro α xs a b h _ _
    subst h
    rfl
  have hgetD_R3 : ∀ (xs : List R3) (j : ℕ) (hj : j < xs.length),
      xs.getD j 0 = xs[j]'hj := by
    intro xs j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

  
  have hDist_plane : ∀ u : R3, 0 ≤ u 0 → u 1 = 0 → plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u h0 h1
    dsimp only [plTorusDist]
    rw [h1, abs_zero, abs_of_nonneg h0, max_eq_left h0]
  have hu₀_0_nonneg : 0 ≤ u₀ 0 := hu₀.1.2.1
  have hu₀_1 : u₀ 1 = 0 := hu₀.2.2.2
  have hDist_u₀ : plTorusDist u₀ = max (|u₀ 0 - 2|) (|u₀ 2|) :=
    hDist_plane u₀ hu₀_0_nonneg hu₀_1
  have hu₀_0_gt : 99 / 64 < u₀ 0 := by
    have hle : |u₀ 0 - 2| ≤ plTorusDist u₀ := by
      rw [hDist_u₀]
      exact le_max_left _ _
    have hlt : |u₀ 0 - 2| < 29 / 64 := lt_of_le_of_lt hle hHi
    linarith [(abs_lt.mp hlt).1]

  let η_rad : ℝ := (1 / 2 : ℝ) * min (plTorusDist u₀ - 19 / 64) (29 / 64 - plTorusDist u₀)
  have hη_rad_pos : 0 < η_rad := by
    dsimp only [η_rad]
    exact mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  have hη_rad_le1 : η_rad ≤ (plTorusDist u₀ - 19 / 64) / 2 := by
    dsimp only [η_rad]
    linarith [min_le_left (plTorusDist u₀ - 19 / 64) (29 / 64 - plTorusDist u₀)]
  have hη_rad_le2 : η_rad ≤ (29 / 64 - plTorusDist u₀) / 2 := by
    dsimp only [η_rad]
    linarith [min_le_right (plTorusDist u₀ - 19 / 64) (29 / 64 - plTorusDist u₀)]
  have hη_rad_bound : η_rad ≤ 5 / 128 := by linarith

  have hClosed_nonInc_list : ∀ L : List AnnTri3,
      IsClosed {x : R3 | ∃ d ∈ L, u₀ ∉ annTriSet d ∧ x ∈ annTriSet d} := by
    intro L
    induction L with
    | nil =>
      have hEmpty : {x : R3 | ∃ d ∈ ([] : List AnnTri3), u₀ ∉ annTriSet d ∧ x ∈ annTriSet d} = ∅ := by
        ext x; simp
      rw [hEmpty]
      exact isClosed_empty
    | cons d ds ih =>
      by_cases hu_in : u₀ ∈ annTriSet d
      · have hEq : {x : R3 | ∃ d' ∈ d :: ds, u₀ ∉ annTriSet d' ∧ x ∈ annTriSet d'} =
            {x : R3 | ∃ d' ∈ ds, u₀ ∉ annTriSet d' ∧ x ∈ annTriSet d'} := by
          ext x
          simp only [List.mem_cons, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨d', rfl | hd', hnot, hx⟩
            · exact absurd hu_in hnot
            · exact ⟨d', hd', hnot, hx⟩
          · rintro ⟨d', hd', hnot, hx⟩
            exact ⟨d', Or.inr hd', hnot, hx⟩
        rw [hEq]
        exact ih
      · have hEq : {x : R3 | ∃ d' ∈ d :: ds, u₀ ∉ annTriSet d' ∧ x ∈ annTriSet d'} =
            annTriSet d ∪ {x : R3 | ∃ d' ∈ ds, u₀ ∉ annTriSet d' ∧ x ∈ annTriSet d'} := by
          ext x
          simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · rintro ⟨d', rfl | hd', hnot, hx⟩
            · exact Or.inl hx
            · exact Or.inr ⟨d', hd', hnot, hx⟩
          · rintro (hx | ⟨d', hd', hnot, hx⟩)
            · exact ⟨d, Or.inl rfl, hu_in, hx⟩
            · exact ⟨d', Or.inr hd', hnot, hx⟩
        rw [hEq]
        have hFin : ({d.1, d.2.1, d.2.2} : Set R3).Finite := by simp
        exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed.union ih

  let C_nonInc : Set R3 := {x : R3 | ∃ d ∈ domTris, u₀ ∉ annTriSet d ∧ x ∈ annTriSet d}
  have hu₀_not_nonInc : u₀ ∈ C_nonIncᶜ := by
    rintro ⟨d, _, hnot, hin⟩
    exact hnot hin
  obtain ⟨r_bad, hr_bad_pos, hBall_bad⟩ :=
    Metric.isOpen_iff.mp (hClosed_nonInc_list domTris).isOpen_compl u₀ hu₀_not_nonInc

  let δ₀ : ℝ := min η_rad (r_bad / 4)
  have hδ₀ : 0 < δ₀ := lt_min hη_rad_pos (by linarith)
  have hδ₀_le_η : δ₀ ≤ η_rad := min_le_left _ _
  have hδ₀_le_r : δ₀ ≤ r_bad / 4 := min_le_right _ _

  let y₀ : R3 := f_ann u₀
  let S_sq : Set R3 := {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| ≤ δ₀ ∧ |u 2 - u₀ 2| ≤ δ₀}
  let U_sq : Set R3 := {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| < δ₀ ∧ |u 2 - u₀ 2| < δ₀}
  let B_sq : Set R3 := {u : R3 | u 1 = 0 ∧ max (|u 0 - u₀ 0|) (|u 2 - u₀ 2|) = δ₀}

  have hSsq_sub :
      S_sq ⊆ {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} := by
    rintro u ⟨hu1, hd0, hd2⟩
    rcases abs_le.mp hd0 with ⟨hd0_lo, hd0_hi⟩
    rcases abs_le.mp hd2 with ⟨hd2_lo, hd2_hi⟩
    have hu0_nonneg : 0 ≤ u 0 := by linarith
    have hdu : plTorusDist u = max (|u 0 - 2|) (|u 2|) := hDist_plane u hu0_nonneg hu1
    have hu₀_a : |u₀ 0 - 2| ≤ plTorusDist u₀ := by rw [hDist_u₀]; exact le_max_left _ _
    have hu₀_b : |u₀ 2| ≤ plTorusDist u₀ := by rw [hDist_u₀]; exact le_max_right _ _
    rcases abs_le.mp hu₀_a with ⟨hu₀_a1, hu₀_a2⟩
    rcases abs_le.mp hu₀_b with ⟨hu₀_b1, hu₀_b2⟩
    have hdu_hi : plTorusDist u ≤ plTorusDist u₀ + δ₀ := by
      rw [hdu]
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hu_a : |u 0 - 2| ≤ plTorusDist u := by rw [hdu]; exact le_max_left _ _
    have hu_b : |u 2| ≤ plTorusDist u := by rw [hdu]; exact le_max_right _ _
    rcases abs_le.mp hu_a with ⟨hu_a1, hu_a2⟩
    rcases abs_le.mp hu_b with ⟨hu_b1, hu_b2⟩
    have hdu_lo : plTorusDist u₀ ≤ plTorusDist u + δ₀ := by
      rw [hDist_u₀]
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h19 : 19 / 64 < plTorusDist u := by linarith
    have h29 : plTorusDist u < 29 / 64 := by linarith
    refine ⟨⟨⟨⟨by linarith, by linarith⟩, hu0_nonneg, ?_⟩, le_of_lt h19, le_of_lt h29, hu1⟩, h19, h29⟩
    rw [hu1, abs_zero]
    norm_num

  have hSsq_disj : ∀ d ∈ domTris, u₀ ∉ annTriSet d → Disjoint S_sq (annTriSet d) := by
    intro d hd hu₀_not
    rw [Set.disjoint_left]
    rintro u ⟨hu1, hd0, hd2⟩ hud
    have h0 : (u - u₀) 0 = u 0 - u₀ 0 := by simp
    have h1 : (u - u₀) 1 = 0 := by simp [hu1, hu₀_1]
    have h2 : (u - u₀) 2 = u 2 - u₀ 2 := by simp
    have hsq0 : |u 0 - u₀ 0| ^ 2 ≤ δ₀ ^ 2 := by nlinarith [abs_nonneg (u 0 - u₀ 0)]
    have hsq2 : |u 2 - u₀ 2| ^ 2 ≤ δ₀ ^ 2 := by nlinarith [abs_nonneg (u 2 - u₀ 2)]
    have hnorm_lt : ‖u - u₀‖ < r_bad := by
      have hns := hNormSq (u - u₀)
      rw [h0, h1, h2, abs_zero] at hns
      nlinarith [norm_nonneg (u - u₀)]
    have hInBall : u ∈ Metric.ball u₀ r_bad := by
      rwa [Metric.mem_ball, dist_eq_norm]
    exact hBall_bad hInBall ⟨d, hd, hu₀_not, hud⟩

  have hHomog : ∀ u ∈ S_sq, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f_ann ((1 - t) • u₀ + t • u) = y₀ + t • (f_ann u - y₀) := by
    intro u hu t ⟨ht0, ht1⟩
    have hu_mid : u ∈ annSurfCarrier domTris := by
      rw [hPA_f.2.1]
      exact (hSsq_sub hu).1
    rcases hu_mid with ⟨d, hd, hud⟩
    have hu₀_d : u₀ ∈ annTriSet d := by
      by_contra hnot
      exact Set.disjoint_left.mp (hSsq_disj d hd hnot) hu hud
    have hut_d : (1 - t) • u₀ + t • u ∈ annTriSet d :=
      (convex_convexHull ℝ _) hu₀_d hud (by linarith) ht0 (by ring)
    obtain ⟨A_d, hEq_d⟩ := hPA_f.2.2.2 d hd
    have hab : (1 - t) + t = 1 := by ring
    rw [hEq_d hut_d, Convex.combo_affine_apply hab, ← hEq_d hu₀_d, ← hEq_d hud]
    dsimp only [y₀]
    rw [sub_smul, one_smul, smul_sub]
    abel

  
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hComp_mid : IsCompact annModelMid := by
    have hCl_shell : IsClosed shellPieceAnn :=
      ((isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)).inter
        ((isClosed_le continuous_const (hCont_coord 0)).inter
          (isClosed_le (hCont_coord 1).abs continuous_const))
    have hCl_mid : IsClosed annModelMid :=
      hCl_shell.inter ((isClosed_le continuous_const hCont_dist).inter
        ((isClosed_le hCont_dist continuous_const).inter
          (isClosed_eq (hCont_coord 1) continuous_const)))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 4) hCl_mid ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu0_pos : 0 ≤ u 0 := hu.1.2.1
    have hu1_eq : u 1 = 0 := hu.2.2.2
    have hdu : max (|u 0 - 2|) (|u 2|) ≤ 29 / 64 := by
      rw [← hDist_plane u hu0_pos hu1_eq]
      exact hu.2.2.1
    have h1 : |u 0 - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hdu
    have h2 : |u 2| ≤ 29 / 64 := le_trans (le_max_right _ _) hdu
    have hu0_abs : |u 0| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp h1).2]⟩
    have hns := hNormSq u
    rw [hu1_eq, abs_zero] at hns
    have hsq0 : |u 0| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (u 0)]
    have hsq2 : |u 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (u 2)]
    nlinarith [norm_nonneg u]

  let O_cyl : Set R3 := {u : R3 | |u 0 - u₀ 0| < δ₀ ∧ |u 2 - u₀ 2| < δ₀}
  have hOpen_cyl : IsOpen O_cyl :=
    (isOpen_lt ((hCont_coord 0).sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((hCont_coord 2).sub continuous_const).abs continuous_const)
  let K_far : Set R3 := annModelMid \ O_cyl
  have hComp_Kfar : IsCompact K_far := hComp_mid.diff hOpen_cyl
  have hBsq_sub_Ssq : B_sq ⊆ S_sq :=
    fun _ ⟨hw1, hwm⟩ => ⟨hw1, hwm ▸ le_max_left _ _, hwm ▸ le_max_right _ _⟩
  have hBsq_sub_mid : B_sq ⊆ annModelMid :=
    fun _ hw => (hSsq_sub (hBsq_sub_Ssq hw)).1
  have hBsq_sub_Kfar : B_sq ⊆ K_far := by
    intro w hw
    refine ⟨hBsq_sub_mid hw, fun hc => ?_⟩
    have hlt : max (|w 0 - u₀ 0|) (|w 2 - u₀ 2|) < δ₀ := max_lt hc.1 hc.2
    linarith [hw.2]
  let q_east : R3 := BraidClosure.mkR3 (u₀ 0 + δ₀) 0 (u₀ 2)
  have hq_east_Bsq : q_east ∈ B_sq := by
    refine ⟨hMk1 _ _ _, ?_⟩
    rw [hMk0, hMk2, add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hδ₀,
      max_eq_left (le_of_lt hδ₀)]
  have hKfar_ne : K_far.Nonempty := ⟨q_east, hBsq_sub_Kfar hq_east_Bsq⟩
  have hCont_sep : ContinuousOn (fun u : R3 => cubeNorm (f_ann u - y₀)) K_far :=
    hCont_cubeNorm.comp_continuousOn ((hPA_f.2.2.1.mono Set.sdiff_subset).sub continuousOn_const)
  obtain ⟨u_min, hu_min, hMin_far⟩ := hComp_Kfar.exists_isMinOn hKfar_ne hCont_sep
  have hMin_far' : ∀ u ∈ K_far, cubeNorm (f_ann u_min - y₀) ≤ cubeNorm (f_ann u - y₀) :=
    isMinOn_iff.mp hMin_far
  let m_far : ℝ := cubeNorm (f_ann u_min - y₀)
  have hm_far_pos : 0 < m_far := by
    rcases lt_or_eq_of_le (hCubeNorm_nonneg (f_ann u_min - y₀)) with hpos | hzero
    · exact hpos
    · exfalso
      have hfeq : f_ann u_min = f_ann u₀ := by
        ext i
        have hi : |(f_ann u_min - y₀) i| ≤ 0 := by
          rw [hzero]
          exact hCoord_le_cube (f_ann u_min - y₀) i
        have hi_eq : (f_ann u_min - y₀) i = 0 :=
          abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
        have hi_sub : f_ann u_min i - f_ann u₀ i = 0 := by simpa [y₀] using hi_eq
        linarith
      have hueq : u_min = u₀ := hInj_f hu_min.1 hu₀ hfeq
      apply hu_min.2
      rw [hueq]
      exact ⟨by simp [hδ₀], by simp [hδ₀]⟩

  obtain ⟨r_amb, hr_amb_pos, hBall_amb⟩ := Metric.isOpen_iff.mp hOpen_amb y₀ hy₀_amb
  let ρ : ℝ := min (r_amb / 4) (m_far / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ_le_amb : ρ ≤ r_amb / 4 := min_le_left _ _
  have hρ_le_far : ρ ≤ m_far / 2 := min_le_right _ _
  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}

  have hU_sub : U ⊆ O_amb := by
    intro y hy
    apply hBall_amb
    rw [Metric.mem_ball, dist_eq_norm]
    have hd0 : (y - y₀) 0 = y 0 - y₀ 0 := by simp
    have hd1 : (y - y₀) 1 = y 1 - y₀ 1 := by simp
    have hd2 : (y - y₀) 2 = y 2 - y₀ 2 := by simp
    have h0 : |(y - y₀) 0| ^ 2 ≤ ρ ^ 2 := by
      rw [hd0]; have h : |y 0 - y₀ 0| ≤ ρ := hy 0; nlinarith [abs_nonneg (y 0 - y₀ 0)]
    have h1 : |(y - y₀) 1| ^ 2 ≤ ρ ^ 2 := by
      rw [hd1]; have h : |y 1 - y₀ 1| ≤ ρ := hy 1; nlinarith [abs_nonneg (y 1 - y₀ 1)]
    have h2 : |(y - y₀) 2| ^ 2 ≤ ρ ^ 2 := by
      rw [hd2]; have h : |y 2 - y₀ 2| ≤ ρ := hy 2; nlinarith [abs_nonneg (y 2 - y₀ 2)]
    have hns := hNormSq (y - y₀)
    nlinarith [norm_nonneg (y - y₀)]

  have hPre_sq : ∀ u ∈ annModelMid, f_ann u ∈ U → u ∈ U_sq := by
    intro u hu hfu
    have hle : cubeNorm (f_ann u - y₀) ≤ ρ :=
      (hCubeNorm_le_iff (f_ann u - y₀) ρ).mpr (fun i => by simpa using hfu i)
    have hnot_far : u ∉ K_far := by
      intro hkf
      have hge : m_far ≤ cubeNorm (f_ann u - y₀) := hMin_far' u hkf
      linarith
    have h_in_cyl : u ∈ O_cyl := by
      by_contra hnc
      exact hnot_far ⟨hu, hnc⟩
    exact ⟨hu.2.2.2, h_in_cyl.1, h_in_cyl.2⟩

  have hClear_B : ∀ w ∈ B_sq, 2 * ρ ≤ cubeNorm (f_ann w - y₀) := by
    intro w hw
    have hge : m_far ≤ cubeNorm (f_ann w - y₀) := hMin_far' w (hBsq_sub_Kfar hw)
    linarith

  
  have hVertSeg : ∀ c : ℝ,
      segment ℝ (BraidClosure.mkR3 c 0 (u₀ 2 - δ₀)) (BraidClosure.mkR3 c 0 (u₀ 2 + δ₀)) =
        {u : R3 | u 0 = c ∧ u 1 = 0 ∧ u₀ 2 - δ₀ ≤ u 2 ∧ u 2 ≤ u₀ 2 + δ₀} := by
    intro c
    ext u
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hc0 : (a • BraidClosure.mkR3 c 0 (u₀ 2 - δ₀) + b • BraidClosure.mkR3 c 0 (u₀ 2 + δ₀)) 0 =
          a * c + b * c := by simp [hMk0]
      have hc1 : (a • BraidClosure.mkR3 c 0 (u₀ 2 - δ₀) + b • BraidClosure.mkR3 c 0 (u₀ 2 + δ₀)) 1 =
          0 := by simp [hMk1]
      have hc2 : (a • BraidClosure.mkR3 c 0 (u₀ 2 - δ₀) + b • BraidClosure.mkR3 c 0 (u₀ 2 + δ₀)) 2 =
          a * (u₀ 2 - δ₀) + b * (u₀ 2 + δ₀) := by simp [hMk2]
      refine ⟨by rw [hc0]; linear_combination c * hab, hc1, ?_, ?_⟩
      · rw [hc2]
        calc u₀ 2 - δ₀ = (a + b) * (u₀ 2 - δ₀) := by rw [hab, one_mul]
          _ = a * (u₀ 2 - δ₀) + b * (u₀ 2 - δ₀) := add_mul _ _ _
          _ ≤ a * (u₀ 2 - δ₀) + b * (u₀ 2 + δ₀) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hb)
      · rw [hc2]
        calc a * (u₀ 2 - δ₀) + b * (u₀ 2 + δ₀)
            ≤ a * (u₀ 2 + δ₀) + b * (u₀ 2 + δ₀) :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) ha) le_rfl
          _ = (a + b) * (u₀ 2 + δ₀) := (add_mul _ _ _).symm
          _ = u₀ 2 + δ₀ := by rw [hab, one_mul]
    · rintro ⟨hu0, hu1, h2lo, h2hi⟩
      let b : ℝ := (u 2 - (u₀ 2 - δ₀)) / (2 * δ₀)
      let a : ℝ := 1 - b
      have h2δ_pos : 0 < 2 * δ₀ := by linarith
      have h2δ_ne : 2 * δ₀ ≠ 0 := ne_of_gt h2δ_pos
      have hb0 : 0 ≤ b := div_nonneg (by linarith) (le_of_lt h2δ_pos)
      have hb1 : b ≤ 1 := (div_le_one h2δ_pos).mpr (by linarith)
      have ha0 : 0 ≤ a := by dsimp only [a]; linarith
      have hab : a + b = 1 := by dsimp only [a]; ring
      refine ⟨a, b, ha0, hb0, hab, ?_⟩
      ext i
      fin_cases i
      · change a * (BraidClosure.mkR3 c 0 (u₀ 2 - δ₀)) 0 +
            b * (BraidClosure.mkR3 c 0 (u₀ 2 + δ₀)) 0 = u 0
        rw [hMk0, hMk0, hu0]
        linear_combination c * hab
      · change a * (BraidClosure.mkR3 c 0 (u₀ 2 - δ₀)) 1 +
            b * (BraidClosure.mkR3 c 0 (u₀ 2 + δ₀)) 1 = u 1
        rw [hMk1, hMk1, hu1]
        ring
      · change a * (BraidClosure.mkR3 c 0 (u₀ 2 - δ₀)) 2 +
            b * (BraidClosure.mkR3 c 0 (u₀ 2 + δ₀)) 2 = u 2
        rw [hMk2, hMk2]
        dsimp only [a, b]
        field_simp [h2δ_ne]
        ring

  have hHorizSeg : ∀ c : ℝ,
      segment ℝ (BraidClosure.mkR3 (u₀ 0 - δ₀) 0 c) (BraidClosure.mkR3 (u₀ 0 + δ₀) 0 c) =
        {u : R3 | u₀ 0 - δ₀ ≤ u 0 ∧ u 0 ≤ u₀ 0 + δ₀ ∧ u 1 = 0 ∧ u 2 = c} := by
    intro c
    ext u
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hc0 : (a • BraidClosure.mkR3 (u₀ 0 - δ₀) 0 c + b • BraidClosure.mkR3 (u₀ 0 + δ₀) 0 c) 0 =
          a * (u₀ 0 - δ₀) + b * (u₀ 0 + δ₀) := by simp [hMk0]
      have hc1 : (a • BraidClosure.mkR3 (u₀ 0 - δ₀) 0 c + b • BraidClosure.mkR3 (u₀ 0 + δ₀) 0 c) 1 =
          0 := by simp [hMk1]
      have hc2 : (a • BraidClosure.mkR3 (u₀ 0 - δ₀) 0 c + b • BraidClosure.mkR3 (u₀ 0 + δ₀) 0 c) 2 =
          a * c + b * c := by simp [hMk2]
      refine ⟨?_, ?_, hc1, ?_⟩
      · rw [hc0]
        calc u₀ 0 - δ₀ = (a + b) * (u₀ 0 - δ₀) := by rw [hab, one_mul]
          _ = a * (u₀ 0 - δ₀) + b * (u₀ 0 - δ₀) := add_mul _ _ _
          _ ≤ a * (u₀ 0 - δ₀) + b * (u₀ 0 + δ₀) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hb)
      · rw [hc0]
        calc a * (u₀ 0 - δ₀) + b * (u₀ 0 + δ₀)
            ≤ a * (u₀ 0 + δ₀) + b * (u₀ 0 + δ₀) :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) ha) le_rfl
          _ = (a + b) * (u₀ 0 + δ₀) := (add_mul _ _ _).symm
          _ = u₀ 0 + δ₀ := by rw [hab, one_mul]
      · rw [hc2]
        linear_combination c * hab
    · rintro ⟨h0lo, h0hi, hu1, hu2⟩
      let b : ℝ := (u 0 - (u₀ 0 - δ₀)) / (2 * δ₀)
      let a : ℝ := 1 - b
      have h2δ_pos : 0 < 2 * δ₀ := by linarith
      have h2δ_ne : 2 * δ₀ ≠ 0 := ne_of_gt h2δ_pos
      have hb0 : 0 ≤ b := div_nonneg (by linarith) (le_of_lt h2δ_pos)
      have hb1 : b ≤ 1 := (div_le_one h2δ_pos).mpr (by linarith)
      have ha0 : 0 ≤ a := by dsimp only [a]; linarith
      have hab : a + b = 1 := by dsimp only [a]; ring
      refine ⟨a, b, ha0, hb0, hab, ?_⟩
      ext i
      fin_cases i
      · change a * (BraidClosure.mkR3 (u₀ 0 - δ₀) 0 c) 0 +
            b * (BraidClosure.mkR3 (u₀ 0 + δ₀) 0 c) 0 = u 0
        rw [hMk0, hMk0]
        dsimp only [a, b]
        field_simp [h2δ_ne]
        ring
      · change a * (BraidClosure.mkR3 (u₀ 0 - δ₀) 0 c) 1 +
            b * (BraidClosure.mkR3 (u₀ 0 + δ₀) 0 c) 1 = u 1
        rw [hMk1, hMk1, hu1]
        ring
      · change a * (BraidClosure.mkR3 (u₀ 0 - δ₀) 0 c) 2 +
            b * (BraidClosure.mkR3 (u₀ 0 + δ₀) 0 c) 2 = u 2
        rw [hMk2, hMk2, hu2]
        linear_combination c * hab

  let q₀ : R3 := BraidClosure.mkR3 (u₀ 0 + δ₀) 0 (u₀ 2 - δ₀)
  let q₁ : R3 := BraidClosure.mkR3 (u₀ 0 + δ₀) 0 (u₀ 2 + δ₀)
  let q₂ : R3 := BraidClosure.mkR3 (u₀ 0 - δ₀) 0 (u₀ 2 + δ₀)
  let q₃ : R3 := BraidClosure.mkR3 (u₀ 0 - δ₀) 0 (u₀ 2 - δ₀)
  let V_sq : List R3 := [q₀, q₁, q₂, q₃]
  have hSeg_e0 : segment ℝ q₀ q₁ =
      {u : R3 | u 0 = u₀ 0 + δ₀ ∧ u 1 = 0 ∧ u₀ 2 - δ₀ ≤ u 2 ∧ u 2 ≤ u₀ 2 + δ₀} :=
    hVertSeg (u₀ 0 + δ₀)
  have hSeg_e1 : segment ℝ q₁ q₂ =
      {u : R3 | u₀ 0 - δ₀ ≤ u 0 ∧ u 0 ≤ u₀ 0 + δ₀ ∧ u 1 = 0 ∧ u 2 = u₀ 2 + δ₀} := by
    rw [segment_symm]
    exact hHorizSeg (u₀ 2 + δ₀)
  have hSeg_e2 : segment ℝ q₂ q₃ =
      {u : R3 | u 0 = u₀ 0 - δ₀ ∧ u 1 = 0 ∧ u₀ 2 - δ₀ ≤ u 2 ∧ u 2 ≤ u₀ 2 + δ₀} := by
    rw [segment_symm]
    exact hVertSeg (u₀ 0 - δ₀)
  have hSeg_e3 : segment ℝ q₃ q₀ =
      {u : R3 | u₀ 0 - δ₀ ≤ u 0 ∧ u 0 ≤ u₀ 0 + δ₀ ∧ u 1 = 0 ∧ u 2 = u₀ 2 - δ₀} :=
    hHorizSeg (u₀ 2 - δ₀)

  have hVsq_len : V_sq.length = 4 := rfl
  have hVsq_pos : 0 < V_sq.length := by rw [hVsq_len]; omega
  have hVsq_cases : ∀ i : Fin V_sq.length,
      (i.val = 0 ∧ (i.val + 1) % V_sq.length = 1 ∧ (i.val + 2) % V_sq.length = 2 ∧
        V_sq[i.val]'i.isLt = q₀ ∧
        V_sq[(i.val + 1) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₁ ∧
        V_sq[(i.val + 2) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₂) ∨
      (i.val = 1 ∧ (i.val + 1) % V_sq.length = 2 ∧ (i.val + 2) % V_sq.length = 3 ∧
        V_sq[i.val]'i.isLt = q₁ ∧
        V_sq[(i.val + 1) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₂ ∧
        V_sq[(i.val + 2) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₃) ∨
      (i.val = 2 ∧ (i.val + 1) % V_sq.length = 3 ∧ (i.val + 2) % V_sq.length = 0 ∧
        V_sq[i.val]'i.isLt = q₂ ∧
        V_sq[(i.val + 1) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₃ ∧
        V_sq[(i.val + 2) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₀) ∨
      (i.val = 3 ∧ (i.val + 1) % V_sq.length = 0 ∧ (i.val + 2) % V_sq.length = 1 ∧
        V_sq[i.val]'i.isLt = q₃ ∧
        V_sq[(i.val + 1) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₀ ∧
        V_sq[(i.val + 2) % V_sq.length]'(Nat.mod_lt _ hVsq_pos) = q₁) := by
    intro i
    have hi_lt : i.val < 4 := by rw [← hVsq_len]; exact i.isLt
    have h4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases h4 with h0 | h1 | h2 | h3
    · have hm1 : (i.val + 1) % V_sq.length = 1 := by rw [h0, hVsq_len]
      have hm2 : (i.val + 2) % V_sq.length = 2 := by rw [h0, hVsq_len]
      exact Or.inl ⟨h0, hm1, hm2,
        hget_eq V_sq h0 i.isLt (by rw [hVsq_len]; omega),
        hget_eq V_sq hm1 _ (by rw [hVsq_len]; omega),
        hget_eq V_sq hm2 _ (by rw [hVsq_len]; omega)⟩
    · have hm1 : (i.val + 1) % V_sq.length = 2 := by rw [h1, hVsq_len]
      have hm2 : (i.val + 2) % V_sq.length = 3 := by rw [h1, hVsq_len]
      exact Or.inr (Or.inl ⟨h1, hm1, hm2,
        hget_eq V_sq h1 i.isLt (by rw [hVsq_len]; omega),
        hget_eq V_sq hm1 _ (by rw [hVsq_len]; omega),
        hget_eq V_sq hm2 _ (by rw [hVsq_len]; omega)⟩)
    · have hm1 : (i.val + 1) % V_sq.length = 3 := by rw [h2, hVsq_len]
      have hm2 : (i.val + 2) % V_sq.length = 0 := by rw [h2, hVsq_len]
      exact Or.inr (Or.inr (Or.inl ⟨h2, hm1, hm2,
        hget_eq V_sq h2 i.isLt (by rw [hVsq_len]; omega),
        hget_eq V_sq hm1 _ (by rw [hVsq_len]; omega),
        hget_eq V_sq hm2 _ (by rw [hVsq_len]; omega)⟩))
    · have hm1 : (i.val + 1) % V_sq.length = 0 := by rw [h3, hVsq_len]
      have hm2 : (i.val + 2) % V_sq.length = 1 := by rw [h3, hVsq_len]
      exact Or.inr (Or.inr (Or.inr ⟨h3, hm1, hm2,
        hget_eq V_sq h3 i.isLt (by rw [hVsq_len]; omega),
        hget_eq V_sq hm1 _ (by rw [hVsq_len]; omega),
        hget_eq V_sq hm2 _ (by rw [hVsq_len]; omega)⟩))

  have hEdge_Vsq : plEdgeUnion V_sq = B_sq := by
    ext u
    simp only [plEdgeUnion, Set.mem_iUnion, B_sq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hu⟩
      rcases hVsq_cases i with
        ⟨_, _, _, hv0, hv1, _⟩ | ⟨_, _, _, hv0, hv1, _⟩ |
        ⟨_, _, _, hv0, hv1, _⟩ | ⟨_, _, _, hv0, hv1, _⟩
      · rw [hv0, hv1, hSeg_e0] at hu
        rcases hu with ⟨h0, h1, h2a, h2b⟩
        have ha0 : |u 0 - u₀ 0| = δ₀ := by rw [h0, add_sub_cancel_left, abs_of_pos hδ₀]
        have ha2 : |u 2 - u₀ 2| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨h1, by rw [ha0]; exact max_eq_left ha2⟩
      · rw [hv0, hv1, hSeg_e1] at hu
        rcases hu with ⟨h0a, h0b, h1, h2⟩
        have ha0 : |u 0 - u₀ 0| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
        have ha2 : |u 2 - u₀ 2| = δ₀ := by rw [h2, add_sub_cancel_left, abs_of_pos hδ₀]
        exact ⟨h1, by rw [ha2]; exact max_eq_right ha0⟩
      · rw [hv0, hv1, hSeg_e2] at hu
        rcases hu with ⟨h0, h1, h2a, h2b⟩
        have ha0 : |u 0 - u₀ 0| = δ₀ := by
          rw [show u 0 - u₀ 0 = -δ₀ by linarith, abs_neg, abs_of_pos hδ₀]
        have ha2 : |u 2 - u₀ 2| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨h1, by rw [ha0]; exact max_eq_left ha2⟩
      · rw [hv0, hv1, hSeg_e3] at hu
        rcases hu with ⟨h0a, h0b, h1, h2⟩
        have ha0 : |u 0 - u₀ 0| ≤ δ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
        have ha2 : |u 2 - u₀ 2| = δ₀ := by
          rw [show u 2 - u₀ 2 = -δ₀ by linarith, abs_neg, abs_of_pos hδ₀]
        exact ⟨h1, by rw [ha2]; exact max_eq_right ha0⟩
    · rintro ⟨hu1, hmax⟩
      have ha0 : |u 0 - u₀ 0| ≤ δ₀ := hmax ▸ le_max_left _ _
      have ha2 : |u 2 - u₀ 2| ≤ δ₀ := hmax ▸ le_max_right _ _
      rcases abs_le.mp ha0 with ⟨h0lo, h0hi⟩
      rcases abs_le.mp ha2 with ⟨h2lo, h2hi⟩
      rcases max_choice (|u 0 - u₀ 0|) (|u 2 - u₀ 2|) with hm0 | hm2
      · rw [hm0] at hmax
        rcases eq_or_eq_neg_of_abs_eq hmax with hpos | hneg
        · let idx0 : Fin V_sq.length := ⟨0, by rw [hVsq_len]; omega⟩
          refine ⟨idx0, ?_⟩
          have hm : (idx0.val + 1) % V_sq.length = 1 := by dsimp only [idx0]; rw [hVsq_len]
          rw [hget_eq V_sq hm _ (by rw [hVsq_len]; omega)]
          change u ∈ segment ℝ q₀ q₁
          rw [hSeg_e0]
          exact ⟨by linarith, hu1, by linarith, by linarith⟩
        · let idx2 : Fin V_sq.length := ⟨2, by rw [hVsq_len]; omega⟩
          refine ⟨idx2, ?_⟩
          have hm : (idx2.val + 1) % V_sq.length = 3 := by dsimp only [idx2]; rw [hVsq_len]
          rw [hget_eq V_sq hm _ (by rw [hVsq_len]; omega)]
          change u ∈ segment ℝ q₂ q₃
          rw [hSeg_e2]
          exact ⟨by linarith, hu1, by linarith, by linarith⟩
      · rw [hm2] at hmax
        rcases eq_or_eq_neg_of_abs_eq hmax with hpos | hneg
        · let idx1 : Fin V_sq.length := ⟨1, by rw [hVsq_len]; omega⟩
          refine ⟨idx1, ?_⟩
          have hm : (idx1.val + 1) % V_sq.length = 2 := by dsimp only [idx1]; rw [hVsq_len]
          rw [hget_eq V_sq hm _ (by rw [hVsq_len]; omega)]
          change u ∈ segment ℝ q₁ q₂
          rw [hSeg_e1]
          exact ⟨by linarith, by linarith, hu1, by linarith⟩
        · let idx3 : Fin V_sq.length := ⟨3, by rw [hVsq_len]; omega⟩
          refine ⟨idx3, ?_⟩
          have hm : (idx3.val + 1) % V_sq.length = 0 := by dsimp only [idx3]; rw [hVsq_len]
          rw [hget_eq V_sq hm _ (by rw [hVsq_len]; omega)]
          change u ∈ segment ℝ q₃ q₀
          rw [hSeg_e3]
          exact ⟨by linarith, by linarith, hu1, by linarith⟩

  have hSimp_Vsq : SegmentSimple V_sq := by
    refine ⟨by rw [hVsq_len]; omega, ?_, ?_, ?_⟩
    · intro i
      rcases hVsq_cases i with
        ⟨_, _, _, hv0, hv1, _⟩ | ⟨_, _, _, hv0, hv1, _⟩ |
        ⟨_, _, _, hv0, hv1, _⟩ | ⟨_, _, _, hv0, hv1, _⟩
      · rw [hv0, hv1]; intro h; have hc := congrArg (fun v : R3 => v 2) h
        dsimp only [q₀, q₁] at hc; rw [hMk2, hMk2] at hc; linarith
      · rw [hv0, hv1]; intro h; have hc := congrArg (fun v : R3 => v 0) h
        dsimp only [q₁, q₂] at hc; rw [hMk0, hMk0] at hc; linarith
      · rw [hv0, hv1]; intro h; have hc := congrArg (fun v : R3 => v 2) h
        dsimp only [q₂, q₃] at hc; rw [hMk2, hMk2] at hc; linarith
      · rw [hv0, hv1]; intro h; have hc := congrArg (fun v : R3 => v 0) h
        dsimp only [q₃, q₀] at hc; rw [hMk0, hMk0] at hc; linarith
    · intro i u ⟨huA, huB⟩
      rcases hVsq_cases i with
        ⟨_, _, _, hv0, hv1, hv2⟩ | ⟨_, _, _, hv0, hv1, hv2⟩ |
        ⟨_, _, _, hv0, hv1, hv2⟩ | ⟨_, _, _, hv0, hv1, hv2⟩
      · rw [hv0, hv1, hSeg_e0] at huA; rw [hv1, hv2, hSeg_e1] at huB
        rw [hv1, Set.mem_singleton_iff]
        ext k; fin_cases k
        · change u 0 = q₁ 0; rw [huA.1]; simp [q₁, hMk0]
        · change u 1 = q₁ 1; rw [huA.2.1]; simp [q₁, hMk1]
        · change u 2 = q₁ 2; rw [huB.2.2.2]; simp [q₁, hMk2]
      · rw [hv0, hv1, hSeg_e1] at huA; rw [hv1, hv2, hSeg_e2] at huB
        rw [hv1, Set.mem_singleton_iff]
        ext k; fin_cases k
        · change u 0 = q₂ 0; rw [huB.1]; simp [q₂, hMk0]
        · change u 1 = q₂ 1; rw [huB.2.1]; simp [q₂, hMk1]
        · change u 2 = q₂ 2; rw [huA.2.2.2]; simp [q₂, hMk2]
      · rw [hv0, hv1, hSeg_e2] at huA; rw [hv1, hv2, hSeg_e3] at huB
        rw [hv1, Set.mem_singleton_iff]
        ext k; fin_cases k
        · change u 0 = q₃ 0; rw [huA.1]; simp [q₃, hMk0]
        · change u 1 = q₃ 1; rw [huA.2.1]; simp [q₃, hMk1]
        · change u 2 = q₃ 2; rw [huB.2.2.2]; simp [q₃, hMk2]
      · rw [hv0, hv1, hSeg_e3] at huA; rw [hv1, hv2, hSeg_e0] at huB
        rw [hv1, Set.mem_singleton_iff]
        ext k; fin_cases k
        · change u 0 = q₀ 0; rw [huB.1]; simp [q₀, hMk0]
        · change u 1 = q₀ 1; rw [huB.2.1]; simp [q₀, hMk1]
        · change u 2 = q₀ 2; rw [huA.2.2.2]; simp [q₀, hMk2]
    · intro i j hij h12 h21
      rw [Set.disjoint_left]
      intro u huA huB
      rcases hVsq_cases i with
        ⟨hi0, hi1, _, hvi0, hvi1, _⟩ | ⟨hi0, hi1, _, hvi0, hvi1, _⟩ |
        ⟨hi0, hi1, _, hvi0, hvi1, _⟩ | ⟨hi0, hi1, _, hvi0, hvi1, _⟩ <;>
      rcases hVsq_cases j with
        ⟨hj0, hj1, _, hvj0, hvj1, _⟩ | ⟨hj0, hj1, _, hvj0, hvj1, _⟩ |
        ⟨hj0, hj1, _, hvj0, hvj1, _⟩ | ⟨hj0, hj1, _, hvj0, hvj1, _⟩
      · exact hij (hi0.trans hj0.symm)
      · exact h12 (hi1.trans hj0.symm)
      · rw [hvi0, hvi1, hSeg_e0] at huA; rw [hvj0, hvj1, hSeg_e2] at huB
        linarith [huA.1, huB.1]
      · exact h21 (hj1.trans hi0.symm)
      · exact h21 (hj1.trans hi0.symm)
      · exact hij (hi0.trans hj0.symm)
      · exact h12 (hi1.trans hj0.symm)
      · rw [hvi0, hvi1, hSeg_e1] at huA; rw [hvj0, hvj1, hSeg_e3] at huB
        linarith [huA.2.2.2, huB.2.2.2]
      · rw [hvi0, hvi1, hSeg_e2] at huA; rw [hvj0, hvj1, hSeg_e0] at huB
        linarith [huA.1, huB.1]
      · exact h21 (hj1.trans hi0.symm)
      · exact hij (hi0.trans hj0.symm)
      · exact h12 (hi1.trans hj0.symm)
      · exact h12 (hi1.trans hj0.symm)
      · rw [hvi0, hvi1, hSeg_e3] at huA; rw [hvj0, hvj1, hSeg_e1] at huB
        linarith [huA.2.2.2, huB.2.2.2]
      · exact h21 (hj1.trans hi0.symm)
      · exact hij (hi0.trans hj0.symm)

  
  let A_of : AnnTri3 → (R3 →ᵃ[ℝ] R3) := fun d =>
    if hd : d ∈ domTris then Classical.choose (hPA_f.2.2.2 d hd) else AffineMap.const ℝ R3 0
  have hA_of : ∀ d ∈ domTris, Set.EqOn f_ann (A_of d) (annTriSet d) := by
    intro d hd
    dsimp only [A_of]
    split_ifs
    exact Classical.choose_spec (hPA_f.2.2.2 d hd)
  have hAff_decomp : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 := by
    intro A x
    have h := A.map_vadd 0 x
    simpa [vadd_eq_add, add_comm] using h

  let n_a : AnnTri3 → R3 := fun d =>
    (annTriDet02 d)⁻¹ • BraidClosure.mkR3 (d.2.2 2 - d.2.1 2) 0 (-(d.2.2 0 - d.2.1 0))
  let n_b : AnnTri3 → R3 := fun d =>
    (annTriDet02 d)⁻¹ • BraidClosure.mkR3 (d.1 2 - d.2.2 2) 0 (-(d.1 0 - d.2.2 0))
  let n_c : AnnTri3 → R3 := fun d =>
    (annTriDet02 d)⁻¹ • BraidClosure.mkR3 (d.2.1 2 - d.1 2) 0 (-(d.2.1 0 - d.1 0))
  let edgePlanesOf : AnnTri3 → List (R3 × ℝ) := fun d =>
    [(n_a d, inner ℝ (n_a d) d.2.1),
     (n_b d, inner ℝ (n_b d) d.2.2),
     (n_c d, inner ℝ (n_c d) d.1)]
  let octPlane : AnnTri3 → Fin 3 → Fin 3 → ℝ → ℝ → R3 × ℝ := fun d k j σ τ =>
    let w : R3 := τ • EuclideanSpace.single j (1 : ℝ) - σ • EuclideanSpace.single k (1 : ℝ)
    (LinearMap.adjoint (A_of d).linear w, inner ℝ w (y₀ - A_of d 0))
  let octPlanesOf : AnnTri3 → List (R3 × ℝ) := fun d =>
    (List.finRange 3).flatMap fun k =>
      (List.finRange 3).flatMap fun j =>
        ([1, -1] : List ℝ).flatMap fun σ =>
          ([1, -1] : List ℝ).map fun τ => octPlane d k j σ τ
  let planes_dom : List (R3 × ℝ) :=
    domTris.flatMap fun d => edgePlanesOf d ++ octPlanesOf d

  have hEdgePlanes_mem : ∀ d ∈ domTris,
      (n_a d, inner ℝ (n_a d) d.2.1) ∈ planes_dom ∧
      (n_b d, inner ℝ (n_b d) d.2.2) ∈ planes_dom ∧
      (n_c d, inner ℝ (n_c d) d.1) ∈ planes_dom := by
    intro d hd
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [List.mem_flatMap]
      refine ⟨d, hd, List.mem_append_left _ ?_⟩
      simp [edgePlanesOf]

  have hOctPlane_mem : ∀ d ∈ domTris, ∀ (k j : Fin 3) (σ τ : ℝ),
      (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → octPlane d k j σ τ ∈ planes_dom := by
    intro d hd k j σ τ hσ hτ
    rw [List.mem_flatMap]
    refine ⟨d, hd, List.mem_append_right _ ?_⟩
    dsimp only [octPlanesOf]
    rw [List.mem_flatMap]
    refine ⟨k, List.mem_finRange k, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨σ, by rcases hσ with rfl | rfl <;> simp, ?_⟩
    rw [List.mem_map]
    exact ⟨τ, by rcases hτ with rfl | rfl <;> simp, rfl⟩

  have hOctPlane_iff : ∀ (d : AnnTri3) (k j : Fin 3) (σ τ : ℝ) (x : R3),
      inner ℝ (octPlane d k j σ τ).1 x ≤ (octPlane d k j σ τ).2 ↔
        τ * (A_of d x j - y₀ j) ≤ σ * (A_of d x k - y₀ k) := by
    intro d k j σ τ x
    let w : R3 := τ • EuclideanSpace.single j (1 : ℝ) - σ • EuclideanSpace.single k (1 : ℝ)
    change inner ℝ (LinearMap.adjoint (A_of d).linear w) x ≤ inner ℝ w (y₀ - A_of d 0) ↔ _
    rw [LinearMap.adjoint_inner_left]
    have hLin : (A_of d).linear x = A_of d x - A_of d 0 := by
      rw [hAff_decomp (A_of d) x, add_sub_cancel_right]
    rw [hLin, inner_sub_right, inner_sub_right]
    have hw_eval : ∀ z : R3, inner ℝ w z = τ * z j - σ * z k := by
      intro z
      dsimp only [w]
      rw [inner_sub_left, inner_smul_left, inner_smul_left]
      simp [EuclideanSpace.inner_single_left]
    rw [hw_eval (A_of d x), hw_eval (A_of d 0), hw_eval y₀]
    constructor <;> intro h <;> linarith

  have hHalfConv : ∀ (n : R3) (c₀ : ℝ), Convex ℝ {x : R3 | inner ℝ n x ≤ c₀} := by
    intro n c₀ x hx y hy α β hα hβ hαβ
    change inner ℝ n (α • x + β • y) ≤ c₀
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ n x ≤ c₀ := hx
    have hy' : inner ℝ n y ≤ c₀ := hy
    calc α * inner ℝ n x + β * inner ℝ n y
        ≤ α * c₀ + β * c₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hβ)
      _ = (α + β) * c₀ := by ring
      _ = c₀ := by rw [hαβ, one_mul]

  have hTriVertZero1 : ∀ d ∈ domTris, d.1 1 = 0 ∧ d.2.1 1 = 0 ∧ d.2.2 1 = 0 := by
    intro d hd
    have hSub : ({d.1, d.2.1, d.2.2} : Set R3) ⊆ annModelMid := by
      intro v hv
      rw [← hPA_f.2.1]
      exact ⟨d, hd, subset_convexHull ℝ _ hv⟩
    exact ⟨(hSub (by simp)).2.2.2, (hSub (by simp)).2.2.2, (hSub (by simp)).2.2.2⟩

  have hTriDetNe : ∀ d ∈ domTris, annTriDet02 d ≠ 0 := by
    intro d hd hDet0
    obtain ⟨ha1, hb1, hc1⟩ := hTriVertZero1 d hd
    apply hPA_f.1.2.2.1 d hd
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hba : d.2.1 = d.1
    · refine ⟨d.1, d.2.2 - d.1, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hba]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨d.1, d.2.1 - d.1, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · by_cases h0 : d.2.1 0 - d.1 0 ≠ 0
        · refine ⟨(d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0), ?_⟩
          ext i; fin_cases i
          · change d.2.2 0 = ((d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0)) * (d.2.1 0 - d.1 0) + d.1 0
            rw [div_mul_cancel₀ _ h0, sub_add_cancel]
          · change d.2.2 1 = ((d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0)) * (d.2.1 1 - d.1 1) + d.1 1
            rw [ha1, hb1, hc1]; ring
          · change d.2.2 2 = ((d.2.2 0 - d.1 0) / (d.2.1 0 - d.1 0)) * (d.2.1 2 - d.1 2) + d.1 2
            field_simp [h0]
            unfold annTriDet02 at hDet0
            linear_combination hDet0
        · have h0_eq : d.2.1 0 - d.1 0 = 0 := not_ne_iff.mp h0
          have h2 : d.2.1 2 - d.1 2 ≠ 0 := by
            intro h2_eq
            apply hba
            ext i; fin_cases i
            · change d.2.1 0 = d.1 0; linarith
            · change d.2.1 1 = d.1 1; rw [ha1, hb1]
            · change d.2.1 2 = d.1 2; linarith
          refine ⟨(d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2), ?_⟩
          ext i; fin_cases i
          · change d.2.2 0 = ((d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2)) * (d.2.1 0 - d.1 0) + d.1 0
            field_simp [h2]
            unfold annTriDet02 at hDet0
            linear_combination -hDet0
          · change d.2.2 1 = ((d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2)) * (d.2.1 1 - d.1 1) + d.1 1
            rw [ha1, hb1, hc1]; ring
          · change d.2.2 2 = ((d.2.2 2 - d.1 2) / (d.2.1 2 - d.1 2)) * (d.2.1 2 - d.1 2) + d.1 2
            rw [div_mul_cancel₀ _ h2, sub_add_cancel]

  have hCramerChar : ∀ d ∈ domTris, ∀ u : R3, u 1 = 0 →
      (u ∈ annTriSet d ↔
        inner ℝ (n_a d) u ≤ inner ℝ (n_a d) d.2.1 ∧
        inner ℝ (n_b d) u ≤ inner ℝ (n_b d) d.2.2 ∧
        inner ℝ (n_c d) u ≤ inner ℝ (n_c d) d.1) := by
    intro d hd u hu1
    have hD : annTriDet02 d ≠ 0 := hTriDetNe d hd
    obtain ⟨ha1, hb1, hc1⟩ := hTriVertZero1 d hd
    have hEval_a : ∀ v : R3,
        inner ℝ (n_a d) v =
          (annTriDet02 d)⁻¹ * ((d.2.2 2 - d.2.1 2) * v 0 - (d.2.2 0 - d.2.1 0) * v 2) := by
      intro v
      dsimp only [n_a]
      rw [real_inner_comm, inner_smul_right, real_inner_comm, hInner_mk]
      ring
    have hEval_b : ∀ v : R3,
        inner ℝ (n_b d) v =
          (annTriDet02 d)⁻¹ * ((d.1 2 - d.2.2 2) * v 0 - (d.1 0 - d.2.2 0) * v 2) := by
      intro v
      dsimp only [n_b]
      rw [real_inner_comm, inner_smul_right, real_inner_comm, hInner_mk]
      ring
    have hEval_c : ∀ v : R3,
        inner ℝ (n_c d) v =
          (annTriDet02 d)⁻¹ * ((d.2.1 2 - d.1 2) * v 0 - (d.2.1 0 - d.1 0) * v 2) := by
      intro v
      dsimp only [n_c]
      rw [real_inner_comm, inner_smul_right, real_inner_comm, hInner_mk]
      ring
    constructor
    · intro hu_in
      refine ⟨?_, ?_, ?_⟩
      · refine convexHull_min ?_ (hHalfConv (n_a d) (inner ℝ (n_a d) d.2.1)) hu_in
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · change inner ℝ (n_a d) d.1 ≤ inner ℝ (n_a d) d.2.1
          have hdiff : inner ℝ (n_a d) d.1 - inner ℝ (n_a d) d.2.1 = -1 := by
            rw [hEval_a, hEval_a]; field_simp [hD]; unfold annTriDet02; ring
          linarith
        · exact show inner ℝ (n_a d) d.2.1 ≤ inner ℝ (n_a d) d.2.1 from le_rfl
        · change inner ℝ (n_a d) d.2.2 ≤ inner ℝ (n_a d) d.2.1
          have hdiff : inner ℝ (n_a d) d.2.2 - inner ℝ (n_a d) d.2.1 = 0 := by
            rw [hEval_a, hEval_a]; ring
          linarith
      · refine convexHull_min ?_ (hHalfConv (n_b d) (inner ℝ (n_b d) d.2.2)) hu_in
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · change inner ℝ (n_b d) d.1 ≤ inner ℝ (n_b d) d.2.2
          have hdiff : inner ℝ (n_b d) d.1 - inner ℝ (n_b d) d.2.2 = 0 := by
            rw [hEval_b, hEval_b]; ring
          linarith
        · change inner ℝ (n_b d) d.2.1 ≤ inner ℝ (n_b d) d.2.2
          have hdiff : inner ℝ (n_b d) d.2.1 - inner ℝ (n_b d) d.2.2 = -1 := by
            rw [hEval_b, hEval_b]; field_simp [hD]; unfold annTriDet02; ring
          linarith
        · exact show inner ℝ (n_b d) d.2.2 ≤ inner ℝ (n_b d) d.2.2 from le_rfl
      · refine convexHull_min ?_ (hHalfConv (n_c d) (inner ℝ (n_c d) d.1)) hu_in
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact show inner ℝ (n_c d) d.1 ≤ inner ℝ (n_c d) d.1 from le_rfl
        · change inner ℝ (n_c d) d.2.1 ≤ inner ℝ (n_c d) d.1
          have hdiff : inner ℝ (n_c d) d.2.1 - inner ℝ (n_c d) d.1 = 0 := by
            rw [hEval_c, hEval_c]; ring
          linarith
        · change inner ℝ (n_c d) d.2.2 ≤ inner ℝ (n_c d) d.1
          have hdiff : inner ℝ (n_c d) d.2.2 - inner ℝ (n_c d) d.1 = -1 := by
            rw [hEval_c, hEval_c]; field_simp [hD]; unfold annTriDet02; ring
          linarith
    · rintro ⟨ha_le, hb_le, hc_le⟩
      let wa : ℝ := inner ℝ (n_a d) d.2.1 - inner ℝ (n_a d) u
      let wb : ℝ := inner ℝ (n_b d) d.2.2 - inner ℝ (n_b d) u
      let wc : ℝ := inner ℝ (n_c d) d.1 - inner ℝ (n_c d) u
      have hwa0 : 0 ≤ wa := by dsimp only [wa]; linarith
      have hwb0 : 0 ≤ wb := by dsimp only [wb]; linarith
      have hwc0 : 0 ≤ wc := by dsimp only [wc]; linarith
      have hSum1 : wa + wb + wc = 1 := by
        dsimp only [wa, wb, wc]
        rw [hEval_a, hEval_a, hEval_b, hEval_b, hEval_c, hEval_c]
        field_simp [hD]
        unfold annTriDet02
        ring
      have hComb_u : wa • d.1 + wb • d.2.1 + wc • d.2.2 = u := by
        ext i; fin_cases i
        · change wa * d.1 0 + wb * d.2.1 0 + wc * d.2.2 0 = u 0
          dsimp only [wa, wb, wc]
          rw [hEval_a, hEval_a, hEval_b, hEval_b, hEval_c, hEval_c]
          field_simp [hD]
          unfold annTriDet02
          ring
        · change wa * d.1 1 + wb * d.2.1 1 + wc * d.2.2 1 = u 1
          rw [ha1, hb1, hc1, hu1]; ring
        · change wa * d.1 2 + wb * d.2.1 2 + wc * d.2.2 2 = u 2
          dsimp only [wa, wb, wc]
          rw [hEval_a, hEval_a, hEval_b, hEval_b, hEval_c, hEval_c]
          field_simp [hD]
          unfold annTriDet02
          ring
      have hd1_mem : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd2_mem : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd3_mem : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      rw [← hComb_u]
      rcases eq_or_lt_of_le (add_nonneg hwb0 hwc0) with hbc0 | hbc_pos
      · have hwb_eq : wb = 0 := by linarith
        have hwc_eq : wc = 0 := by linarith
        have hwa_eq : wa = 1 := by linarith
        rw [hwa_eq, hwb_eq, hwc_eq]
        simpa using hd1_mem
      · let s : ℝ := wb + wc
        have hs_pos : 0 < s := hbc_pos
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let w : R3 := (wb / s) • d.2.1 + (wc / s) • d.2.2
        have hw_mem : w ∈ annTriSet d :=
          (convex_convexHull ℝ _) hd2_mem hd3_mem
            (div_nonneg hwb0 (le_of_lt hs_pos))
            (div_nonneg hwc0 (le_of_lt hs_pos))
            (by dsimp only [s]; field_simp [hs_ne])
        have hEq_w : wa • d.1 + wb • d.2.1 + wc • d.2.2 = wa • d.1 + s • w := by
          dsimp only [w]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
            mul_div_cancel₀ _ hs_ne, add_assoc]
        rw [hEq_w]
        exact (convex_convexHull ℝ _) hd1_mem hw_mem hwa0 (le_of_lt hs_pos)
          (by dsimp only [s]; linarith)

  have hMidUnsplit : ∀ (p : R3 × ℝ) (Z₀ Z₁ : R3),
      ¬ strictSplitsSeg p Z₀ Z₁ →
      inner ℝ p.1 ((1 / 2 : ℝ) • Z₀ + (1 / 2 : ℝ) • Z₁) ≤ p.2 →
      ∀ x ∈ segment ℝ Z₀ Z₁, inner ℝ p.1 x ≤ p.2 := by
    intro p Z₀ Z₁ hNo hm
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hm
    have hZ0 : inner ℝ p.1 Z₀ ≤ p.2 := by
      by_contra hgt
      have hlt1 : inner ℝ p.1 Z₁ < p.2 := by linarith
      exact hNo (Or.inr ⟨hlt1, not_le.mp hgt⟩)
    have hZ1 : inner ℝ p.1 Z₁ ≤ p.2 := by
      by_contra hgt
      have hlt0 : inner ℝ p.1 Z₀ < p.2 := by linarith
      exact hNo (Or.inl ⟨hlt0, not_le.mp hgt⟩)
    exact (hHalfConv p.1 p.2).segment_subset hZ0 hZ1

  have hPlanesDom_unsplit : ∀ (Z₀ Z₁ : R3),
      segment ℝ Z₀ Z₁ ⊆ annModelMid →
      (∀ p ∈ planes_dom, ¬ strictSplitsSeg p Z₀ Z₁) →
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A (segment ℝ Z₀ Z₁)) ∧
      (∃ (k : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
        ∀ x ∈ segment ℝ Z₀ Z₁, ∀ j : Fin 3, |f_ann x j - y₀ j| ≤ σ * (f_ann x k - y₀ k)) := by
    intro Z₀ Z₁ hSegMid hNoSplit
    let mid : R3 := (1 / 2 : ℝ) • Z₀ + (1 / 2 : ℝ) • Z₁
    have hmid_seg : mid ∈ segment ℝ Z₀ Z₁ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmid_carrier : mid ∈ annSurfCarrier domTris := by
      rw [hPA_f.2.1]
      exact hSegMid hmid_seg
    obtain ⟨d_star, hd_star, hmid_d⟩ := hmid_carrier
    have hmid_1 : mid 1 = 0 := (hSegMid hmid_seg).2.2.2
    obtain ⟨hma, hmb, hmc⟩ := (hCramerChar d_star hd_star mid hmid_1).mp hmid_d
    obtain ⟨hpa_mem, hpb_mem, hpc_mem⟩ := hEdgePlanes_mem d_star hd_star
    have hSeg_a := hMidUnsplit _ Z₀ Z₁ (hNoSplit _ hpa_mem) hma
    have hSeg_b := hMidUnsplit _ Z₀ Z₁ (hNoSplit _ hpb_mem) hmb
    have hSeg_c := hMidUnsplit _ Z₀ Z₁ (hNoSplit _ hpc_mem) hmc
    have hSeg_in_d : segment ℝ Z₀ Z₁ ⊆ annTriSet d_star := by
      intro x hx
      have hx1 : x 1 = 0 := (hSegMid hx).2.2.2
      exact (hCramerChar d_star hd_star x hx1).mpr ⟨hSeg_a x hx, hSeg_b x hx, hSeg_c x hx⟩
    have hEq_seg : Set.EqOn f_ann (A_of d_star) (segment ℝ Z₀ Z₁) :=
      (hA_of d_star hd_star).mono hSeg_in_d
    refine ⟨⟨A_of d_star, hEq_seg⟩, ?_⟩
    let vm : R3 := A_of d_star mid - y₀
    let k : Fin 3 :=
      if |vm 1| ≤ |vm 0| ∧ |vm 2| ≤ |vm 0| then 0
      else if |vm 2| ≤ |vm 1| then 1
      else 2
    have hvm_max : ∀ j : Fin 3, |vm j| ≤ |vm k| := by
      intro j
      dsimp only [k]
      by_cases h0 : |vm 1| ≤ |vm 0| ∧ |vm 2| ≤ |vm 0|
      · simp only [h0, ↓reduceIte]
        fin_cases j
        · exact le_rfl
        · exact h0.1
        · exact h0.2
      · by_cases h1 : |vm 2| ≤ |vm 1|
        · simp only [h0, h1, ↓reduceIte]
          have h01 : |vm 0| ≤ |vm 1| := by
            by_contra hgt
            exact h0 ⟨by linarith, by linarith⟩
          fin_cases j
          · exact h01
          · exact le_rfl
          · exact h1
        · simp only [h0, h1, ↓reduceIte]
          have h20 : |vm 0| ≤ |vm 2| := by
            by_contra hgt
            exact h0 ⟨by linarith, by linarith⟩
          fin_cases j
          · exact h20
          · change |vm 1| ≤ |vm 2|; linarith
          · exact le_rfl
    let σ : ℝ := if 0 ≤ vm k then 1 else -1
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      dsimp only [σ]
      by_cases h : 0 ≤ vm k <;> simp [h]
    have hσ_mid : σ * (A_of d_star mid k - y₀ k) = |vm k| := by
      change σ * vm k = |vm k|
      dsimp only [σ]
      by_cases h : 0 ≤ vm k
      · simp [h, abs_of_nonneg h]
      · have hlt : vm k < 0 := not_le.mp h
        simp [h, abs_of_neg hlt]
    refine ⟨k, σ, hσ_cases, ?_⟩
    intro x hx j
    rw [hEq_seg hx]
    have hPos : 1 * (A_of d_star x j - y₀ j) ≤ σ * (A_of d_star x k - y₀ k) := by
      rw [← hOctPlane_iff d_star k j σ 1 x]
      refine hMidUnsplit (octPlane d_star k j σ 1) Z₀ Z₁
        (hNoSplit _ (hOctPlane_mem d_star hd_star k j σ 1 hσ_cases (Or.inl rfl))) ?_ x hx
      rw [hOctPlane_iff d_star k j σ 1 mid, one_mul, hσ_mid]
      exact le_trans (le_abs_self (vm j)) (hvm_max j)
    have hNeg : (-1) * (A_of d_star x j - y₀ j) ≤ σ * (A_of d_star x k - y₀ k) := by
      rw [← hOctPlane_iff d_star k j σ (-1) x]
      refine hMidUnsplit (octPlane d_star k j σ (-1)) Z₀ Z₁
        (hNoSplit _ (hOctPlane_mem d_star hd_star k j σ (-1) hσ_cases (Or.inr rfl))) ?_ x hx
      rw [hOctPlane_iff d_star k j σ (-1) mid, hσ_mid]
      have hvm_j : vm j = A_of d_star mid j - y₀ j := by simp [vm]
      have hneg_vm : (-1) * (A_of d_star mid j - y₀ j) = -vm j := by linarith
      rw [hneg_vm]
      exact le_trans (neg_le_abs (vm j)) (hvm_max j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  
  have hSubdivEdge : ∀ (planes : List (R3 × ℝ)) (X Y : R3), X ≠ Y →
      let E := subdivEdge planes X Y
      let P := E ++ [Y]
      1 ≤ E.length ∧
      P.getD 0 0 = X ∧
      P.getD E.length 0 = Y ∧
      (∀ r : Fin E.length, ∀ p ∈ planes,
        ¬ strictSplitsSeg p (P.getD r.val 0) (P.getD (r.val + 1) 0)) ∧
      (⋃ r : Fin E.length, segment ℝ (P.getD r.val 0) (P.getD (r.val + 1) 0)) =
        segment ℝ X Y ∧
      (∀ r : Fin E.length, P.getD r.val 0 ≠ P.getD (r.val + 1) 0) ∧
      (∀ r : Fin E.length,
        (X ∈ segment ℝ (P.getD r.val 0) (P.getD (r.val + 1) 0) → r.val = 0) ∧
        (Y ∈ segment ℝ (P.getD r.val 0) (P.getD (r.val + 1) 0) → r.val + 1 = E.length)) ∧
      (∀ r₁ r₂ : Fin E.length,
        ∀ z ∈ segment ℝ (P.getD r₁.val 0) (P.getD (r₁.val + 1) 0) ∩
              segment ℝ (P.getD r₂.val 0) (P.getD (r₂.val + 1) 0),
          r₁.val = r₂.val ∨
          (r₁.val + 1 = r₂.val ∧ z = P.getD r₂.val 0) ∨
          (r₂.val + 1 = r₁.val ∧ z = P.getD r₁.val 0)) := by
    intro planes X Y hXY
    dsimp only
    let S : Finset ℝ := cutParamFinset planes X Y
    let ts : List ℝ := S.sort (· ≤ ·)
    let d : ℕ := ts.length
    let ts_ext : List ℝ := ts ++ [1]
    let ℓ : ℝ → R3 := fun u => (1 - u) • X + u • Y
    have hℓ0 : ℓ 0 = X := by simp [ℓ]
    have hℓ1 : ℓ 1 = Y := by simp [ℓ]
    have hℓ_combo : ∀ (s t a b : ℝ), a + b = 1 → a • ℓ s + b • ℓ t = ℓ (a * s + b * t) := by
      intro s t a b hab
      dsimp only [ℓ]
      have ha : a * (1 - s) + b * (1 - t) = 1 - (a * s + b * t) := by linear_combination hab
      calc a • ((1 - s) • X + s • Y) + b • ((1 - t) • X + t • Y)
          = (a * (1 - s) + b * (1 - t)) • X + (a * s + b * t) • Y := by
              simp only [smul_add, smul_smul, add_smul]
              abel
        _ = (1 - (a * s + b * t)) • X + (a * s + b * t) • Y := by rw [ha]
    have hℓ_inj : Function.Injective ℓ := by
      intro u₁ u₂ h
      have hdiff : (u₁ - u₂) • (Y - X) = 0 := by
        calc (u₁ - u₂) • (Y - X)
            = ℓ u₁ - ℓ u₂ := by
                dsimp only [ℓ]
                simp [sub_smul, smul_sub]
                abel
          _ = 0 := sub_eq_zero.mpr h
      rcases smul_eq_zero.mp hdiff with hu | hYX
      · linarith
      · exact absurd (sub_eq_zero.mp hYX).symm hXY
    have h0_mem_S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have hS_bounds : ∀ u ∈ S, 0 ≤ u ∧ u < 1 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact ⟨le_rfl, zero_lt_one⟩
      · rw [List.mem_toFinset, List.mem_map] at hu'
        rcases hu' with ⟨p, hp_filt, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hp_filt
        rcases hp_filt.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hpos_den : 0 < inner ℝ p.1 Y - inner ℝ p.1 X := by linarith
          exact ⟨div_nonneg (by linarith) (le_of_lt hpos_den),
            (div_lt_one hpos_den).mpr (by linarith)⟩
        · have hpos_den : 0 < inner ℝ p.1 X - inner ℝ p.1 Y := by linarith
          have heq : (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X) =
              (inner ℝ p.1 X - p.2) / (inner ℝ p.1 X - inner ℝ p.1 Y) := by
            have hne1 : inner ℝ p.1 Y - inner ℝ p.1 X ≠ 0 := by linarith
            have hne2 : inner ℝ p.1 X - inner ℝ p.1 Y ≠ 0 := by linarith
            field_simp
            ring
          rw [heq]
          exact ⟨div_nonneg (by linarith) (le_of_lt hpos_den),
            (div_lt_one hpos_den).mpr (by linarith)⟩
    have hPairTs : List.Pairwise (· < ·) ts := by
      have hle : List.Pairwise (· ≤ ·) ts := Finset.pairwise_sort S (· ≤ ·)
      have hne : List.Pairwise (· ≠ ·) ts :=
        List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))
      exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hPairExt : List.Pairwise (· < ·) ts_ext := by
      rw [List.pairwise_append]
      refine ⟨hPairTs, List.pairwise_singleton _ _, ?_⟩
      intro u hu v hv
      rw [List.mem_singleton] at hv
      subst hv
      exact (hS_bounds u ((Finset.mem_sort (· ≤ ·)).mp hu)).2
    have hExtLen : ts_ext.length = d + 1 := by simp [ts_ext, d]
    have hExtLt : ∀ i j (hi : i < d + 1) (hj : j < d + 1), i < j →
        ts_ext[i]'(by rw [hExtLen]; exact hi) < ts_ext[j]'(by rw [hExtLen]; exact hj) := by
      intro i j hi hj hij
      exact List.pairwise_iff_getElem.mp hPairExt i j
        (by rw [hExtLen]; exact hi) (by rw [hExtLen]; exact hj) hij
    have hExtLe : ∀ i j (hi : i < d + 1) (hj : j < d + 1), i ≤ j →
        ts_ext[i]'(by rw [hExtLen]; exact hi) ≤ ts_ext[j]'(by rw [hExtLen]; exact hj) := by
      intro i j hi hj hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hExtLt i j hi hj hlt)
      · exact le_rfl
    have h0_mem_ts : (0 : ℝ) ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr h0_mem_S
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := List.mem_iff_getElem.mp h0_mem_ts
    have hd_pos : 1 ≤ d := by dsimp only [d]; omega
    have hts0 : ts_ext[0]'(by rw [hExtLen]; omega) = 0 := by
      have h0_lt : 0 < ts.length := by dsimp only [d] at hd_pos; omega
      have h0_ext : ts_ext[0]'(by rw [hExtLen]; omega) = ts[0]'h0_lt :=
        List.getElem_append_left h0_lt
      have hk0_ext : ts_ext[k0]'(by rw [hExtLen]; omega) = ts[k0]'hk0_lt :=
        List.getElem_append_left hk0_lt
      have hge0 : (0 : ℝ) ≤ ts[0]'h0_lt :=
        (hS_bounds (ts[0]'h0_lt) ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt))).1
      rcases Nat.eq_zero_or_pos k0 with rfl | hk0_pos
      · rw [h0_ext]; exact hk0_eq
      · exfalso
        have hlt := hExtLt 0 k0 (by omega) (by dsimp only [d]; omega) hk0_pos
        rw [h0_ext, hk0_ext, hk0_eq] at hlt
        linarith
    have htsd : ts_ext[d]'(by rw [hExtLen]; omega) = 1 := by
      rw [List.getElem_append_right (le_refl ts.length)]
      simp
    have hExtBounds : ∀ j (hj : j < d + 1),
        0 ≤ ts_ext[j]'(by rw [hExtLen]; exact hj) ∧ ts_ext[j]'(by rw [hExtLen]; exact hj) ≤ 1 := by
      intro j hj
      refine ⟨?_, ?_⟩
      · have hle := hExtLe 0 j (by omega) hj (Nat.zero_le j)
        rwa [hts0] at hle
      · have hle := hExtLe j d hj (by omega) (Nat.lt_succ_iff.mp hj)
        rwa [htsd] at hle
    have hE_eq : subdivEdge planes X Y = ts.map ℓ := rfl
    have hE_len : (subdivEdge planes X Y).length = d := by simp [hE_eq, d]
    have hP_eq : subdivEdge planes X Y ++ [Y] = ts_ext.map ℓ := by
      dsimp only [ts_ext]
      rw [List.map_append, List.map_singleton, hℓ1, hE_eq]
    have hP_getD : ∀ j (hj : j < d + 1),
        (subdivEdge planes X Y ++ [Y]).getD j 0 = ℓ (ts_ext[j]'(by rw [hExtLen]; exact hj)) := by
      intro j hj
      rw [hP_eq, hgetD_R3 (ts_ext.map ℓ) j (by rw [List.length_map, hExtLen]; exact hj),
        List.getElem_map]
    have hSegChar : ∀ {s t : ℝ}, s < t →
        ∀ z : R3, z ∈ segment ℝ (ℓ s) (ℓ t) ↔ ∃ u ∈ Set.Icc s t, z = ℓ u := by
      intro s t hst z
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a * s + b * t, ⟨?_, ?_⟩, hℓ_combo s t a b hab⟩
        · calc s = (a + b) * s := by rw [hab, one_mul]
            _ = a * s + b * s := add_mul a b s
            _ ≤ a * s + b * t := add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hst) hb)
        · calc a * s + b * t ≤ a * t + b * t :=
              add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hst) ha) le_rfl
            _ = (a + b) * t := (add_mul a b t).symm
            _ = t := by rw [hab, one_mul]
      · rintro ⟨u, ⟨hsu, hut⟩, rfl⟩
        let β : ℝ := (u - s) / (t - s)
        let α : ℝ := 1 - β
        have hpos : 0 < t - s := by linarith
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hpos)
        have hβ1 : β ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hα0 : 0 ≤ α := by dsimp only [α]; linarith
        have hαβ : α + β = 1 := by dsimp only [α]; ring
        have hcomb : α * s + β * t = u := by
          dsimp only [α, β]
          have hne : t - s ≠ 0 := ne_of_gt hpos
          field_simp
          ring
        refine ⟨α, β, hα0, hβ0, hαβ, ?_⟩
        rw [hℓ_combo s t α β hαβ, hcomb]
    have hSegXY : ∀ z : R3, z ∈ segment ℝ X Y ↔ ∃ u ∈ Set.Icc (0 : ℝ) 1, z = ℓ u := by
      intro z
      rw [← hℓ0, ← hℓ1]
      exact hSegChar zero_lt_one z

    refine ⟨by rw [hE_len]; exact hd_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hP_getD 0 (by omega), hts0, hℓ0]
    · rw [hE_len, hP_getD d (by omega), htsd, hℓ1]
    · intro r p hp hSplit
      have hr_lt_d : r.val < d := by rw [← hE_len]; exact r.isLt
      have hr0 : r.val < d + 1 := by omega
      have hr1 : r.val + 1 < d + 1 := by omega
      rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1] at hSplit
      let a : ℝ := ts_ext[r.val]'(by rw [hExtLen]; exact hr0)
      let b : ℝ := ts_ext[r.val + 1]'(by rw [hExtLen]; exact hr1)
      have hab_lt : a < b := hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _)
      obtain ⟨ha0, ha1⟩ := hExtBounds r.val hr0
      obtain ⟨hb0, hb1⟩ := hExtBounds (r.val + 1) hr1
      let g0 : ℝ := inner ℝ p.1 X - p.2
      let g1 : ℝ := inner ℝ p.1 Y - p.2
      have hg_eval : ∀ u : ℝ, inner ℝ p.1 (ℓ u) - p.2 = (1 - u) * g0 + u * g1 := by
        intro u
        dsimp only [ℓ, g0, g1]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have hga := hg_eval a
      have hgb := hg_eval b
      have hSplitXY : strictSplitsSeg p X Y := by
        dsimp only [strictSplitsSeg] at hSplit ⊢
        by_contra hNot
        simp only [not_or, not_and, not_lt] at hNot
        rcases le_total g0 0 with hg0_le | hg0_ge
        · have hg1_le : g1 ≤ 0 := by
            by_contra hg1_gt
            have hpX : inner ℝ p.1 X ≤ p.2 := by dsimp only [g0] at hg0_le; linarith
            have hpY : p.2 < inner ℝ p.1 Y := by dsimp only [g1] at hg1_gt; linarith
            rcases lt_or_eq_of_le hpX with hpX_lt | hpX_eq
            · exact absurd hpY (not_lt_of_ge (hNot.1 hpX_lt))
            · have ha_val : inner ℝ p.1 (ℓ a) - p.2 ≥ 0 := by
                rw [hga]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              have hb_val : inner ℝ p.1 (ℓ b) - p.2 ≥ 0 := by
                rw [hgb]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              rcases hSplit with ⟨hsa, _⟩ | ⟨hsb, _⟩ <;> linarith
          have ha_le : inner ℝ p.1 (ℓ a) - p.2 ≤ 0 := by rw [hga]; nlinarith
          have hb_le : inner ℝ p.1 (ℓ b) - p.2 ≤ 0 := by rw [hgb]; nlinarith
          rcases hSplit with ⟨_, hsb⟩ | ⟨_, hsa⟩ <;> linarith
        · have hg1_ge : 0 ≤ g1 := by
            by_contra hg1_lt
            have hpY : inner ℝ p.1 Y < p.2 := by dsimp only [g1] at hg1_lt; linarith
            have hpX : p.2 ≤ inner ℝ p.1 X := by dsimp only [g0] at hg0_ge; linarith
            rcases lt_or_eq_of_le hpX with hpX_lt | hpX_eq
            · exact absurd hpX_lt (not_lt_of_ge (hNot.2 hpY))
            · have ha_val : inner ℝ p.1 (ℓ a) - p.2 ≤ 0 := by
                rw [hga]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              have hb_val : inner ℝ p.1 (ℓ b) - p.2 ≤ 0 := by
                rw [hgb]
                have hg0_zero : g0 = 0 := by dsimp only [g0]; linarith
                rw [hg0_zero]; nlinarith
              rcases hSplit with ⟨_, hsb⟩ | ⟨_, hsa⟩ <;> linarith
          have ha_ge : 0 ≤ inner ℝ p.1 (ℓ a) - p.2 := by rw [hga]; nlinarith
          have hb_ge : 0 ≤ inner ℝ p.1 (ℓ b) - p.2 := by rw [hgb]; nlinarith
          rcases hSplit with ⟨hsa, _⟩ | ⟨hsb, _⟩ <;> linarith
      let t_star : ℝ := (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X)
      have ht_mem_S : t_star ∈ S := by
        apply Finset.mem_insert_of_mem
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨p, ?_, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨hp, hSplitXY⟩
      have ht_mem_ts : t_star ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr ht_mem_S
      obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp ht_mem_ts
      have hm_lt_d1 : m < d + 1 := by dsimp only [d]; omega
      have hm_ext : ts_ext[m]'(by rw [hExtLen]; exact hm_lt_d1) = t_star := by
        rw [List.getElem_append_left hm_lt]
        exact hm_eq
      have hdiff_ne : g1 - g0 ≠ 0 := by
        dsimp only [g0, g1]
        rcases hSplitXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have ht_prod : g0 + t_star * (g1 - g0) = 0 := by
        dsimp only [t_star, g0, g1]
        have hden : inner ℝ p.1 Y - inner ℝ p.1 X ≠ 0 := by
          intro h0
          apply hdiff_ne
          dsimp only [g0, g1]
          linarith
        field_simp
        ring
      have hfa : inner ℝ p.1 (ℓ a) - p.2 = (a - t_star) * (g1 - g0) := by
        rw [hga]; linear_combination ht_prod
      have hfb : inner ℝ p.1 (ℓ b) - p.2 = (b - t_star) * (g1 - g0) := by
        rw [hgb]; linear_combination ht_prod
      have hatb : a < t_star ∧ t_star < b := by
        rcases hSplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : (a - t_star) * (g1 - g0) < 0 := by linarith [hfa]
          have h2' : 0 < (b - t_star) * (g1 - g0) := by linarith [hfb]
          have hpos_diff : 0 < g1 - g0 := by nlinarith
          exact ⟨by nlinarith, by nlinarith⟩
        · have h1' : (b - t_star) * (g1 - g0) < 0 := by linarith [hfb]
          have h2' : 0 < (a - t_star) * (g1 - g0) := by linarith [hfa]
          have hneg_diff : g1 - g0 < 0 := by nlinarith
          exact ⟨by nlinarith, by nlinarith⟩
      rcases le_or_gt m r.val with hm_le | hm_gt
      · have hle := hExtLe m r.val hm_lt_d1 hr0 hm_le
        rw [hm_ext] at hle
        exact absurd hle (not_le_of_gt hatb.1)
      · have hle := hExtLe (r.val + 1) m hr1 hm_lt_d1 hm_gt
        rw [hm_ext] at hle
        exact absurd hle (not_le_of_gt hatb.2)
    · ext z
      rw [Set.mem_iUnion, hSegXY]
      constructor
      · rintro ⟨r, hz⟩
        have hr_lt_d : r.val < d := by rw [← hE_len]; exact r.isLt
        have hr0 : r.val < d + 1 := by omega
        have hr1 : r.val + 1 < d + 1 := by omega
        rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
          hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))] at hz
        rcases hz with ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨u, ⟨le_trans (hExtBounds r.val hr0).1 hu0,
          le_trans hu1 (hExtBounds (r.val + 1) hr1).2⟩, rfl⟩
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        rcases lt_or_eq_of_le hu1 with hu_lt1 | rfl
        · have hFind : ∀ (k : ℕ) (hk : k ≤ d),
              u < ts_ext[k]'(by rw [hExtLen]; omega) →
              ∃ (r : ℕ) (hr : r < k),
                u ∈ Set.Icc (ts_ext[r]'(by rw [hExtLen]; omega))
                            (ts_ext[r + 1]'(by rw [hExtLen]; omega)) := by
            intro k
            induction k with
            | zero =>
              intro _ hlt
              rw [hts0] at hlt
              linarith
            | succ k' ih =>
              intro hk hlt
              by_cases hlt' : u < ts_ext[k']'(by rw [hExtLen]; omega)
              · obtain ⟨r, hr, hmem⟩ := ih (by omega) hlt'
                exact ⟨r, by omega, hmem⟩
              · exact ⟨k', Nat.lt_succ_self k', ⟨not_lt.mp hlt', le_of_lt hlt⟩⟩
          obtain ⟨r_val, hr_lt, hmem⟩ := hFind d (le_refl d) (by rwa [htsd])
          let r : Fin (subdivEdge planes X Y).length := ⟨r_val, by rw [hE_len]; exact hr_lt⟩
          have hr0 : r.val < d + 1 := by dsimp only [r]; omega
          have hr1 : r.val + 1 < d + 1 := by dsimp only [r]; omega
          refine ⟨r, ?_⟩
          rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
            hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))]
          exact ⟨u, hmem, rfl⟩
        · let r : Fin (subdivEdge planes X Y).length := ⟨d - 1, by rw [hE_len]; omega⟩
          have hr0 : r.val < d + 1 := by dsimp only [r]; omega
          have hr1 : r.val + 1 < d + 1 := by dsimp only [r]; omega
          refine ⟨r, ?_⟩
          rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
            hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))]
          refine ⟨1, ⟨(hExtBounds r.val hr0).2, ?_⟩, rfl⟩
          have hr1_eq : r.val + 1 = d := by dsimp only [r]; omega
          rw [hget_eq ts_ext hr1_eq _ (by rw [hExtLen]; omega), htsd]
    · intro r hEq
      have hr_lt_d : r.val < d := by rw [← hE_len]; exact r.isLt
      have hr0 : r.val < d + 1 := by omega
      have hr1 : r.val + 1 < d + 1 := by omega
      rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1] at hEq
      have hlt := hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _)
      linarith [hℓ_inj hEq]
    · intro r
      have hr_lt : r.val < d := by rw [← hE_len]; exact r.isLt
      have hr0 : r.val < d + 1 := by omega
      have hr1 : r.val + 1 < d + 1 := by omega
      constructor
      · intro hX
        rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
          hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))] at hX
        rcases hX with ⟨u, ⟨hu0, _⟩, hEq⟩
        have hu_zero : u = 0 := hℓ_inj (by rw [← hEq, hℓ0])
        rw [hu_zero] at hu0
        rcases Nat.eq_zero_or_pos r.val with hr_zero | hr_pos
        · exact hr_zero
        · exfalso
          have hlt := hExtLt 0 r.val (by omega) hr0 hr_pos
          rw [hts0] at hlt
          linarith
      · intro hY
        rw [hP_getD r.val hr0, hP_getD (r.val + 1) hr1,
          hSegChar (hExtLt r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _))] at hY
        rcases hY with ⟨u, ⟨_, hu1⟩, hEq⟩
        have hu_one : u = 1 := hℓ_inj (by rw [← hEq, hℓ1])
        rw [hu_one] at hu1
        refine Eq.trans ?_ hE_len.symm
        rcases lt_or_eq_of_le (show r.val + 1 ≤ d by omega) with hlt_d | heq_d
        · exfalso
          have hlt := hExtLt (r.val + 1) d hr1 (by omega) hlt_d
          rw [htsd] at hlt
          linarith
        · exact heq_d
    · intro r₁ r₂ z ⟨hz1, hz2⟩
      have hr1_d : r₁.val < d := by rw [← hE_len]; exact r₁.isLt
      have hr2_d : r₂.val < d := by rw [← hE_len]; exact r₂.isLt
      have hr1_0 : r₁.val < d + 1 := by omega
      have hr1_1 : r₁.val + 1 < d + 1 := by omega
      have hr2_0 : r₂.val < d + 1 := by omega
      have hr2_1 : r₂.val + 1 < d + 1 := by omega
      rw [hP_getD r₁.val hr1_0, hP_getD (r₁.val + 1) hr1_1,
        hSegChar (hExtLt r₁.val (r₁.val + 1) hr1_0 hr1_1 (Nat.lt_succ_self _))] at hz1
      rw [hP_getD r₂.val hr2_0, hP_getD (r₂.val + 1) hr2_1,
        hSegChar (hExtLt r₂.val (r₂.val + 1) hr2_0 hr2_1 (Nat.lt_succ_self _))] at hz2
      rcases hz1 with ⟨u₁, ⟨hu1_lo, hu1_hi⟩, rfl⟩
      rcases hz2 with ⟨u₂, ⟨hu2_lo, hu2_hi⟩, hu_eq⟩
      have hu12 : u₁ = u₂ := hℓ_inj hu_eq
      subst hu12
      rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
      · right; left
        rcases lt_or_eq_of_le (show r₁.val + 1 ≤ r₂.val by omega) with hgap | hadj
        · exfalso
          have hlt_ext := hExtLt (r₁.val + 1) r₂.val hr1_1 hr2_0 hgap
          linarith
        · refine ⟨hadj, ?_⟩
          rw [hP_getD r₂.val hr2_0]
          have hsame : ts_ext[r₁.val + 1]'(by rw [hExtLen]; exact hr1_1) =
              ts_ext[r₂.val]'(by rw [hExtLen]; exact hr2_0) :=
            hget_eq ts_ext hadj _ _
          have hu_val : u₁ = ts_ext[r₂.val]'(by rw [hExtLen]; exact hr2_0) := by linarith
          rw [hu_val]
      · exact Or.inl heq
      · right; right
        rcases lt_or_eq_of_le (show r₂.val + 1 ≤ r₁.val by omega) with hgap | hadj
        · exfalso
          have hlt_ext := hExtLt (r₂.val + 1) r₁.val hr2_1 hr1_0 hgap
          linarith
        · refine ⟨hadj, ?_⟩
          rw [hP_getD r₁.val hr1_0]
          have hsame : ts_ext[r₂.val + 1]'(by rw [hExtLen]; exact hr2_1) =
              ts_ext[r₁.val]'(by rw [hExtLen]; exact hr1_0) :=
            hget_eq ts_ext hadj _ _
          have hu_val : u₁ = ts_ext[r₁.val]'(by rw [hExtLen]; exact hr1_0) := by linarith
          rw [hu_val]

  have hn3 : 3 ≤ V_sq.length := hSimp_Vsq.1
  have hn_pos : 0 < V_sq.length := by omega
  let B_blk : Fin V_sq.length → List R3 := fun i =>
    subdivEdge planes_dom (V_sq[i.val]'i.isLt)
      (V_sq[(i.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos))
  let P_blk : Fin V_sq.length → List R3 := fun i =>
    B_blk i ++ [V_sq[(i.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos)]
  have hBlkProps := fun (i : Fin V_sq.length) =>
    hSubdivEdge planes_dom (V_sq[i.val]'i.isLt)
      (V_sq[(i.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos))
      (hSimp_Vsq.2.1 i)

  let Ls : List (List R3) := (List.finRange V_sq.length).map B_blk
  let W : List R3 := Ls.flatten
  have hLs_len : Ls.length = V_sq.length := by simp [Ls]
  have hLs_get : ∀ (m : ℕ) (hm : m < V_sq.length) (hmL : m < Ls.length),
      Ls[m]'hmL = B_blk ⟨m, hm⟩ := by
    intro m _ _
    simp [Ls]
  have hFlatGet : ∀ (L : List (List R3)) (m : ℕ) (hm : m < L.length) (r : ℕ)
      (hr : r < (L[m]'hm).length),
      let off := ((L.take m).map List.length).sum
      ∃ hlt : off + r < L.flatten.length, L.flatten[off + r]'hlt = (L[m]'hm)[r]'hr := by
    intro L
    induction L with
    | nil =>
      intro m hm
      exact absurd hm (Nat.not_lt_zero m)
    | cons x xs ih =>
      intro m hm r hr
      cases m with
      | zero =>
        have hr' : r < x.length := hr
        have h0r : (((x :: xs).take 0).map List.length).sum + r = r := Nat.zero_add r
        have hlt_tot : (((x :: xs).take 0).map List.length).sum + r < (x :: xs).flatten.length := by
          rw [h0r, List.flatten_cons, List.length_append]
          omega
        refine ⟨hlt_tot, ?_⟩
        change (x ++ xs.flatten)[(((x :: xs).take 0).map List.length).sum + r]'hlt_tot = x[r]'hr'
        have hlt_rhs : r < (x ++ xs.flatten).length := by rw [List.length_append]; omega
        rw [hget_eq (x ++ xs.flatten) h0r hlt_tot hlt_rhs, List.getElem_append_left hr']
      | succ m' =>
        have hm' : m' < xs.length := Nat.lt_of_succ_lt_succ hm
        have hr' : r < (xs[m']'hm').length := hr
        obtain ⟨hlt', heq'⟩ := ih m' hm' r hr'
        have hsum : (((x :: xs).take (m' + 1)).map List.length).sum + r =
            x.length + (((xs.take m').map List.length).sum + r) := by
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        have hlt_tot : (((x :: xs).take (m' + 1)).map List.length).sum + r <
            (x :: xs).flatten.length := by
          rw [hsum, List.flatten_cons, List.length_append]
          omega
        refine ⟨hlt_tot, ?_⟩
        change (x ++ xs.flatten)[(((x :: xs).take (m' + 1)).map List.length).sum + r]'hlt_tot =
          (xs[m']'hm')[r]'hr'
        have hlt_rhs : x.length + (((xs.take m').map List.length).sum + r) <
            (x ++ xs.flatten).length := by
          rw [List.length_append]
          omega
        rw [hget_eq (x ++ xs.flatten) hsum hlt_tot hlt_rhs,
          List.getElem_append_right (Nat.le_add_right _ _)]
        have hsub : x.length + (((xs.take m').map List.length).sum + r) - x.length =
            ((xs.take m').map List.length).sum + r := Nat.add_sub_cancel_left _ _
        exact (hget_eq xs.flatten hsub _ hlt').trans heq'

  let off : ℕ → ℕ := fun m => ((Ls.take m).map List.length).sum
  have hoff0 : off 0 = 0 := rfl
  have hoff_n : off V_sq.length = W.length := by
    dsimp only [off, W]
    have htake : Ls.take V_sq.length = Ls := List.take_of_length_le (by rw [hLs_len])
    rw [htake, List.length_flatten]
  have hoff_succ : ∀ (m : ℕ) (hm : m < V_sq.length),
      off (m + 1) = off m + (B_blk ⟨m, hm⟩).length := by
    intro m hm
    dsimp only [off]
    have hmL : m < Ls.length := by rw [hLs_len]; exact hm
    rw [List.take_succ_eq_append_getElem hmL, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, hLs_get m hm hmL]
  have hoff_succ_fin : ∀ i : Fin V_sq.length, off (i.val + 1) = off i.val + (B_blk i).length :=
    fun i => hoff_succ i.val i.isLt
  have hoff_step_pos : ∀ (m : ℕ) (hm : m < V_sq.length), off m + 1 ≤ off (m + 1) := by
    intro m hm
    rw [hoff_succ m hm]
    have h1 : 1 ≤ (B_blk ⟨m, hm⟩).length := (hBlkProps ⟨m, hm⟩).1
    omega
  have hoff_mono : ∀ m₁ m₂, m₁ ≤ m₂ → m₂ ≤ V_sq.length → off m₁ ≤ off m₂ := by
    intro m₁ m₂ h12 h2n
    induction m₂ with
    | zero =>
      have hm1 : m₁ = 0 := by omega
      subst hm1; exact le_rfl
    | succ m₂' ih =>
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega))
          (le_trans (Nat.le_succ _) (hoff_step_pos m₂' (by omega)))
  have hoff_strict : ∀ m₁ m₂, m₁ < m₂ → m₂ ≤ V_sq.length → off m₁ < off m₂ := by
    intro m₁ m₂ h12 h2n
    calc off m₁ < off m₁ + 1 := Nat.lt_succ_self _
      _ ≤ off (m₁ + 1) := hoff_step_pos m₁ (by omega)
      _ ≤ off m₂ := hoff_mono (m₁ + 1) m₂ h12 h2n
  have hoff_ge_id : ∀ m, m ≤ V_sq.length → m ≤ off m := by
    intro m hmn
    induction m with
    | zero => omega
    | succ m' ih =>
      have h1 := ih (by omega)
      have h2 := hoff_step_pos m' (by omega)
      omega
  have hM3 : 3 ≤ W.length := by
    rw [← hoff_n]
    exact le_trans hn3 (hoff_ge_id V_sq.length (le_refl _))
  have hM_pos : 0 < W.length := by omega

  have hIdxLt : ∀ (i : Fin V_sq.length) (r : Fin (B_blk i).length),
      off i.val + r.val < W.length := by
    intro i r
    calc off i.val + r.val
        < off i.val + (B_blk i).length := Nat.add_lt_add_left r.isLt _
      _ = off (i.val + 1) := (hoff_succ_fin i).symm
      _ ≤ off V_sq.length := hoff_mono (i.val + 1) V_sq.length i.isLt (le_refl _)
      _ = W.length := hoff_n
  let idx : ∀ (i : Fin V_sq.length), Fin (B_blk i).length → Fin W.length :=
    fun i r => ⟨off i.val + r.val, hIdxLt i r⟩

  have hW_idx_val : ∀ (i : Fin V_sq.length) (r : Fin (B_blk i).length),
      W[(idx i r).val]'(idx i r).isLt = (P_blk i).getD r.val 0 := by
    intro i r
    have hiL : i.val < Ls.length := by rw [hLs_len]; exact i.isLt
    have hr_ls : r.val < (Ls[i.val]'hiL).length := by
      rw [hLs_get i.val i.isLt hiL]; exact r.isLt
    obtain ⟨hlt_f, heq_f⟩ := hFlatGet Ls i.val hiL r.val hr_ls
    have hW_eq : W[(idx i r).val]'(idx i r).isLt = (Ls[i.val]'hiL)[r.val]'hr_ls :=
      (hget_eq W rfl (idx i r).isLt hlt_f).trans heq_f
    rw [hW_eq]
    have hBi_eq : (Ls[i.val]'hiL)[r.val]'hr_ls = (B_blk i)[r.val]'r.isLt := by
      have hL : Ls[i.val]'hiL = B_blk i := hLs_get i.val i.isLt hiL
      exact (hgetD_R3 (Ls[i.val]'hiL) r.val hr_ls).symm.trans
        ((congrArg (fun l : List R3 => l.getD r.val 0) hL).trans (hgetD_R3 (B_blk i) r.val r.isLt))
    rw [hBi_eq]
    dsimp only [P_blk]
    rw [hgetD_R3 _ r.val (by rw [List.length_append]; exact Nat.lt_add_right 1 r.isLt),
      List.getElem_append_left r.isLt]

  have hIdx_surj : ∀ k : Fin W.length,
      ∃ (i : Fin V_sq.length) (r : Fin (B_blk i).length), idx i r = k := by
    intro k
    have hFindBlk : ∀ (m : ℕ) (hm : m ≤ V_sq.length), k.val < off m →
        ∃ (i_val : ℕ) (hi : i_val < m), off i_val ≤ k.val ∧ k.val < off (i_val + 1) := by
      intro m
      induction m with
      | zero =>
        intro _ hlt
        rw [hoff0] at hlt; omega
      | succ m' ih =>
        intro hm hlt
        by_cases hlt' : k.val < off m'
        · obtain ⟨i_val, hi, hmem⟩ := ih (by omega) hlt'
          exact ⟨i_val, by omega, hmem⟩
        · exact ⟨m', Nat.lt_succ_self m', ⟨Nat.le_of_not_lt hlt', hlt⟩⟩
    obtain ⟨i_val, hi_lt, hlo, hhi⟩ :=
      hFindBlk V_sq.length (le_refl _) (by rw [hoff_n]; exact k.isLt)
    let i : Fin V_sq.length := ⟨i_val, hi_lt⟩
    have hhi' : k.val < off i_val + (B_blk i).length := by rwa [← hoff_succ i_val hi_lt]
    let r : Fin (B_blk i).length := ⟨k.val - off i_val, Nat.sub_lt_left_of_lt_add hlo hhi'⟩
    refine ⟨i, r, ?_⟩
    ext
    dsimp only [idx, i, r]
    omega

  have hIdx_succ_in : ∀ (i : Fin V_sq.length) (r : Fin (B_blk i).length)
      (hr1 : r.val + 1 < (B_blk i).length),
      ((idx i r).val + 1) % W.length = (idx i ⟨r.val + 1, hr1⟩).val := by
    intro i r hr1
    have hltM : (idx i r).val + 1 < W.length := by
      dsimp only [idx]
      have h := hIdxLt i ⟨r.val + 1, hr1⟩
      omega
    rw [Nat.mod_eq_of_lt hltM]
    dsimp only [idx]
    omega

  have hIdx_succ_end : ∀ (i : Fin V_sq.length) (r : Fin (B_blk i).length),
      r.val + 1 = (B_blk i).length →
      let i_next : Fin V_sq.length := ⟨(i.val + 1) % V_sq.length, Nat.mod_lt _ hn_pos⟩
      ((idx i r).val + 1) % W.length = (idx i_next ⟨0, (hBlkProps i_next).1⟩).val := by
    intro i r hrend i_next
    have hk1 : (idx i r).val + 1 = off (i.val + 1) := by
      dsimp only [idx]
      rw [hoff_succ_fin i]
      omega
    rw [hk1]
    dsimp only [idx, i_next]
    rw [Nat.add_zero]
    rcases lt_or_eq_of_le (show i.val + 1 ≤ V_sq.length by omega) with hlt_n | heq_n
    · rw [Nat.mod_eq_of_lt hlt_n]
      have hoff_lt : off (i.val + 1) < W.length := by
        rw [← hoff_n]
        exact hoff_strict (i.val + 1) V_sq.length hlt_n (le_refl _)
      exact Nat.mod_eq_of_lt hoff_lt
    · rw [heq_n, hoff_n, Nat.mod_self, Nat.mod_self, hoff0]

  have hW_next_val : ∀ (i : Fin V_sq.length) (r : Fin (B_blk i).length),
      W[((idx i r).val + 1) % W.length]'(Nat.mod_lt _ hM_pos) = (P_blk i).getD (r.val + 1) 0 := by
    intro i r
    have hr_bound : r.val < (B_blk i).length := r.isLt
    rcases lt_or_eq_of_le (show r.val + 1 ≤ (B_blk i).length by omega) with hr1 | hrend
    · have hmod := hIdx_succ_in i r hr1
      rw [hget_eq W hmod _ (idx i ⟨r.val + 1, hr1⟩).isLt]
      exact hW_idx_val i ⟨r.val + 1, hr1⟩
    · let i_next : Fin V_sq.length := ⟨(i.val + 1) % V_sq.length, Nat.mod_lt _ hn_pos⟩
      have hmod := hIdx_succ_end i r hrend
      rw [hget_eq W hmod _ (idx i_next ⟨0, (hBlkProps i_next).1⟩).isLt,
        hW_idx_val i_next ⟨0, (hBlkProps i_next).1⟩,
        (hBlkProps i_next).2.1, hrend, (hBlkProps i).2.2.1]

  have hEdgeUnionW : plEdgeUnion W = B_sq := by
    rw [← hEdge_Vsq]
    ext z
    simp only [plEdgeUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hz⟩
      obtain ⟨i, r, rfl⟩ := hIdx_surj k
      rw [hW_idx_val i r, hW_next_val i r] at hz
      refine ⟨i, ?_⟩
      rw [← (hBlkProps i).2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨r, hz⟩
    · rintro ⟨i, hz⟩
      rw [← (hBlkProps i).2.2.2.2.1, Set.mem_iUnion] at hz
      rcases hz with ⟨r, hz⟩
      refine ⟨idx i r, ?_⟩
      rwa [hW_idx_val i r, hW_next_val i r]

  have hUnsplitW : ∀ (k : Fin W.length) (p : R3 × ℝ), p ∈ planes_dom →
      ¬ strictSplitsSeg p (W[k.val]'k.isLt) (W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) := by
    intro k p hp
    obtain ⟨i, r, rfl⟩ := hIdx_surj k
    rw [hW_idx_val i r, hW_next_val i r]
    exact (hBlkProps i).2.2.2.1 r p hp

  have hAdjBlockInter : ∀ (i₁ : Fin V_sq.length) (r₁ : Fin (B_blk i₁).length)
      (i₂ : Fin V_sq.length) (r₂ : Fin (B_blk i₂).length) (z : R3),
      (i₁.val + 1) % V_sq.length = i₂.val →
      z ∈ segment ℝ (W[(idx i₁ r₁).val]'(idx i₁ r₁).isLt)
            (W[((idx i₁ r₁).val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) →
      z ∈ segment ℝ (W[(idx i₂ r₂).val]'(idx i₂ r₂).isLt)
            (W[((idx i₂ r₂).val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) →
      ((idx i₁ r₁).val + 1) % W.length = (idx i₂ r₂).val ∧
        z = W[(idx i₂ r₂).val]'(idx i₂ r₂).isLt := by
    intro i₁ r₁ i₂ r₂ z h12 hz1 hz2
    rw [hW_idx_val i₁ r₁, hW_next_val i₁ r₁] at hz1
    rw [hW_idx_val i₂ r₂, hW_next_val i₂ r₂] at hz2
    have hzV1 : z ∈ segment ℝ (V_sq[i₁.val]'i₁.isLt)
        (V_sq[(i₁.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos)) := by
      rw [← (hBlkProps i₁).2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨r₁, hz1⟩
    have hzV2 : z ∈ segment ℝ (V_sq[i₂.val]'i₂.isLt)
        (V_sq[(i₂.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos)) := by
      rw [← (hBlkProps i₂).2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨r₂, hz2⟩
    have hmod2 : (i₂.val + 1) % V_sq.length = (i₁.val + 2) % V_sq.length := by
      calc (i₂.val + 1) % V_sq.length
          = ((i₁.val + 1) % V_sq.length + 1) % V_sq.length := by rw [← h12]
        _ = (i₁.val + 1 + 1) % V_sq.length := Nat.mod_add_mod _ _ _
    have hzV2' : z ∈ segment ℝ (V_sq[(i₁.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos))
        (V_sq[(i₁.val + 2) % V_sq.length]'(Nat.mod_lt _ hn_pos)) := by
      rwa [hget_eq V_sq h12.symm i₂.isLt (Nat.mod_lt _ hn_pos),
        hget_eq V_sq hmod2 (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos)] at hzV2
    have hz_eq : z = V_sq[(i₁.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos) :=
      Set.mem_singleton_iff.mp (hSimp_Vsq.2.2.1 i₁ ⟨hzV1, hzV2'⟩)
    have hY1_in := hz1
    rw [hz_eq] at hY1_in
    have hr1_end : r₁.val + 1 = (B_blk i₁).length :=
      ((hBlkProps i₁).2.2.2.2.2.2.1 r₁).2 hY1_in
    have hz_eq2 : z = V_sq[i₂.val]'i₂.isLt :=
      hz_eq.trans (hget_eq V_sq h12 (Nat.mod_lt _ hn_pos) i₂.isLt)
    have hX2_in := hz2
    rw [hz_eq2] at hX2_in
    have hr2_zero : r₂.val = 0 :=
      ((hBlkProps i₂).2.2.2.2.2.2.1 r₂).1 hX2_in
    have hsucc := hIdx_succ_end i₁ r₁ hr1_end
    have hidx_eq : (idx ⟨(i₁.val + 1) % V_sq.length, Nat.mod_lt _ hn_pos⟩
        ⟨0, (hBlkProps ⟨(i₁.val + 1) % V_sq.length, Nat.mod_lt _ hn_pos⟩).1⟩).val =
          (idx i₂ r₂).val := by
      dsimp only [idx]
      rw [h12, hr2_zero]
    refine ⟨hsucc.trans hidx_eq, ?_⟩
    rw [hW_idx_val i₂ r₂, hr2_zero, (hBlkProps i₂).2.1]
    exact hz_eq2

  have hEdgeInterW : ∀ (k₁ k₂ : Fin W.length) (z : R3),
      z ∈ segment ℝ (W[k₁.val]'k₁.isLt) (W[(k₁.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) ∩
          segment ℝ (W[k₂.val]'k₂.isLt) (W[(k₂.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) →
      k₁.val = k₂.val ∨
      ((k₁.val + 1) % W.length = k₂.val ∧ z = W[k₂.val]'k₂.isLt) ∨
      ((k₂.val + 1) % W.length = k₁.val ∧ z = W[k₁.val]'k₁.isLt) := by
    intro k₁ k₂ z ⟨hz1, hz2⟩
    obtain ⟨i₁, r₁, rfl⟩ := hIdx_surj k₁
    obtain ⟨i₂, r₂, rfl⟩ := hIdx_surj k₂
    by_cases hi_eq : i₁ = i₂
    · subst hi_eq
      have hz1' := hz1
      have hz2' := hz2
      rw [hW_idx_val i₁ r₁, hW_next_val i₁ r₁] at hz1'
      rw [hW_idx_val i₁ r₂, hW_next_val i₁ r₂] at hz2'
      rcases (hBlkProps i₁).2.2.2.2.2.2.2 r₁ r₂ z ⟨hz1', hz2'⟩ with
        hreq | ⟨hr12, hzeq⟩ | ⟨hr21, hzeq⟩
      · left
        have hr_fin : r₁ = r₂ := Fin.ext hreq
        rw [hr_fin]
      · right; left
        have hr2_bound : r₂.val < (B_blk i₁).length := r₂.isLt
        have hr1_lt : r₁.val + 1 < (B_blk i₁).length := by omega
        have hsucc := hIdx_succ_in i₁ r₁ hr1_lt
        have hr_fin : (⟨r₁.val + 1, hr1_lt⟩ : Fin (B_blk i₁).length) = r₂ := Fin.ext hr12
        rw [hr_fin] at hsucc
        refine ⟨hsucc, ?_⟩
        rw [hW_idx_val i₁ r₂]
        exact hzeq
      · right; right
        have hr1_bound : r₁.val < (B_blk i₁).length := r₁.isLt
        have hr2_lt : r₂.val + 1 < (B_blk i₁).length := by omega
        have hsucc := hIdx_succ_in i₁ r₂ hr2_lt
        have hr_fin : (⟨r₂.val + 1, hr2_lt⟩ : Fin (B_blk i₁).length) = r₁ := Fin.ext hr21
        rw [hr_fin] at hsucc
        refine ⟨hsucc, ?_⟩
        rw [hW_idx_val i₁ r₁]
        exact hzeq
    · by_cases h12 : (i₁.val + 1) % V_sq.length = i₂.val
      · exact Or.inr (Or.inl (hAdjBlockInter i₁ r₁ i₂ r₂ z h12 hz1 hz2))
      · by_cases h21 : (i₂.val + 1) % V_sq.length = i₁.val
        · exact Or.inr (Or.inr (hAdjBlockInter i₂ r₂ i₁ r₁ z h21 hz2 hz1))
        · exfalso
          have hi_val_ne : i₁.val ≠ i₂.val := fun h => hi_eq (Fin.ext h)
          rw [hW_idx_val i₁ r₁, hW_next_val i₁ r₁] at hz1
          rw [hW_idx_val i₂ r₂, hW_next_val i₂ r₂] at hz2
          have hzV1 : z ∈ segment ℝ (V_sq[i₁.val]'i₁.isLt)
              (V_sq[(i₁.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos)) := by
            rw [← (hBlkProps i₁).2.2.2.2.1]; exact Set.mem_iUnion.mpr ⟨r₁, hz1⟩
          have hzV2 : z ∈ segment ℝ (V_sq[i₂.val]'i₂.isLt)
              (V_sq[(i₂.val + 1) % V_sq.length]'(Nat.mod_lt _ hn_pos)) := by
            rw [← (hBlkProps i₂).2.2.2.2.1]; exact Set.mem_iUnion.mpr ⟨r₂, hz2⟩
          exact Set.disjoint_left.mp (hSimp_Vsq.2.2.2 i₁ i₂ hi_val_ne h12 h21) hzV1 hzV2

  have hModNe1 : ∀ k : ℕ, k < W.length → (k + 1) % W.length ≠ k := by
    intro k hk
    by_cases h1 : k + 1 < W.length
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have hk_eq : k + 1 = W.length := by omega
      rw [hk_eq, Nat.mod_self]; omega
  have hModNe2 : ∀ k : ℕ, k < W.length → (k + 2) % W.length ≠ k := by
    intro k hk
    by_cases h2 : k + 2 < W.length
    · rw [Nat.mod_eq_of_lt h2]; omega
    · have hsub : k + 2 - W.length < W.length := by omega
      rw [Nat.mod_eq_sub_mod (by omega : k + 2 ≥ W.length), Nat.mod_eq_of_lt hsub]
      omega

  have hSimpW : SegmentSimple W := by
    refine ⟨hM3, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨i, r, rfl⟩ := hIdx_surj k
      rw [hW_idx_val i r, hW_next_val i r]
      exact (hBlkProps i).2.2.2.2.2.1 r
    · intro k z ⟨hz1, hz2⟩
      let k₂ : Fin W.length := ⟨(k.val + 1) % W.length, Nat.mod_lt _ hM_pos⟩
      have hk2_next : (k₂.val + 1) % W.length = (k.val + 2) % W.length := by
        dsimp only [k₂]
        exact Nat.mod_add_mod _ _ _
      have hz2' : z ∈ segment ℝ (W[k₂.val]'k₂.isLt)
          (W[(k₂.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) := by
        rwa [hget_eq W hk2_next (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos)]
      rcases hEdgeInterW k k₂ z ⟨hz1, hz2'⟩ with heq | ⟨_, hzeq⟩ | ⟨hback, _⟩
      · exact absurd heq.symm (hModNe1 k.val k.isLt)
      · exact Set.mem_singleton_iff.mpr hzeq
      · rw [hk2_next] at hback
        exact absurd hback (hModNe2 k.val k.isLt)
    · intro k₁ k₂ hne h12 h21
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rcases hEdgeInterW k₁ k₂ z ⟨hz1, hz2⟩ with heq | ⟨ha12, _⟩ | ⟨ha21, _⟩
      · exact hne heq
      · exact h12 ha12
      · exact h21 ha21

  
  let g : R3 → R3 := fun x => f_ann x - y₀
  let lam : R3 → ℝ := fun x => cubeNorm (g x)
  let π_inf : R3 → R3 := fun x => (lam x)⁻¹ • g x

  have hLam_pos : ∀ w ∈ B_sq, 0 < lam w := by
    intro w hw
    have hc := hClear_B w hw
    dsimp only [lam, g]
    linarith

  have hPi_bdry : ∀ w ∈ B_sq, π_inf w ∈ plCubeBdry 1 := by
    intro w hw
    have hl_pos : 0 < lam w := hLam_pos w hw
    have hl_ne : lam w ≠ 0 := ne_of_gt hl_pos
    have hl_inv_pos : 0 < (lam w)⁻¹ := inv_pos.mpr hl_pos
    refine ⟨?_, ?_⟩
    · intro i
      have hcoord : (π_inf w) i = (lam w)⁻¹ * g w i := by simp [π_inf]
      rw [hcoord, abs_mul, abs_of_pos hl_inv_pos]
      calc (lam w)⁻¹ * |g w i| ≤ (lam w)⁻¹ * lam w :=
            mul_le_mul_of_nonneg_left (hCoord_le_cube (g w) i) (le_of_lt hl_inv_pos)
        _ = 1 := inv_mul_cancel₀ hl_ne
    · intro hOpen
      have hMaxIdx : ∃ i : Fin 3, |g w i| = lam w := by
        rcases max_choice (|g w 0|) (max (|g w 1|) (|g w 2|)) with h0 | h12
        · exact ⟨0, h0.symm⟩
        · rcases max_choice (|g w 1|) (|g w 2|) with h1 | h2
          · exact ⟨1, (h12.trans h1).symm⟩
          · exact ⟨2, (h12.trans h2).symm⟩
      obtain ⟨i, hi_eq⟩ := hMaxIdx
      have hlt1 : |(π_inf w) i| < 1 := hOpen i
      have hcoord : (π_inf w) i = (lam w)⁻¹ * g w i := by simp [π_inf]
      rw [hcoord, abs_mul, abs_of_pos hl_inv_pos, hi_eq, inv_mul_cancel₀ hl_ne] at hlt1
      linarith

  have hInj_ord : ∀ w₁ ∈ B_sq, ∀ w₂ ∈ B_sq,
      lam w₁ ≤ lam w₂ → π_inf w₁ = π_inf w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ hle hPiEq
    have hl1_pos : 0 < lam w₁ := hLam_pos w₁ hw₁
    have hl2_pos : 0 < lam w₂ := hLam_pos w₂ hw₂
    have hl1_ne : lam w₁ ≠ 0 := ne_of_gt hl1_pos
    have hl2_ne : lam w₂ ≠ 0 := ne_of_gt hl2_pos
    let t : ℝ := lam w₁ / lam w₂
    have ht_pos : 0 < t := div_pos hl1_pos hl2_pos
    have ht_le1 : t ≤ 1 := (div_le_one hl2_pos).mpr hle
    let u' : R3 := (1 - t) • u₀ + t • w₂
    have hw₂_S : w₂ ∈ S_sq := hBsq_sub_Ssq hw₂
    have hu'_S : u' ∈ S_sq := by
      have hu'1 : u' 1 = 0 := by simp [u', hu₀_1, hw₂_S.1]
      have hu'0 : u' 0 - u₀ 0 = t * (w₂ 0 - u₀ 0) := by
        have h : u' 0 = (1 - t) * u₀ 0 + t * w₂ 0 := by simp [u']
        rw [h]; ring
      have hu'2 : u' 2 - u₀ 2 = t * (w₂ 2 - u₀ 2) := by
        have h : u' 2 = (1 - t) * u₀ 2 + t * w₂ 2 := by simp [u']
        rw [h]; ring
      refine ⟨hu'1, ?_, ?_⟩
      · rw [hu'0, abs_mul, abs_of_pos ht_pos]
        calc t * |w₂ 0 - u₀ 0| ≤ 1 * δ₀ :=
              mul_le_mul ht_le1 hw₂_S.2.1 (abs_nonneg _) zero_le_one
          _ = δ₀ := one_mul δ₀
      · rw [hu'2, abs_mul, abs_of_pos ht_pos]
        calc t * |w₂ 2 - u₀ 2| ≤ 1 * δ₀ :=
              mul_le_mul ht_le1 hw₂_S.2.2 (abs_nonneg _) zero_le_one
          _ = δ₀ := one_mul δ₀
    have hfu' : f_ann u' = f_ann w₁ := by
      have hh := hHomog w₂ hw₂_S t ⟨le_of_lt ht_pos, ht_le1⟩
      change f_ann u' = y₀ + t • g w₂ at hh
      have htg : t • g w₂ = g w₁ := by
        calc t • g w₂ = (lam w₁ * (lam w₂)⁻¹) • g w₂ := by dsimp only [t]; rw [div_eq_mul_inv]
          _ = lam w₁ • π_inf w₂ := mul_smul _ _ _
          _ = lam w₁ • π_inf w₁ := by rw [← hPiEq]
          _ = (lam w₁ * (lam w₁)⁻¹) • g w₁ := (mul_smul _ _ _).symm
          _ = g w₁ := by rw [mul_inv_cancel₀ hl1_ne, one_smul]
      rw [hh, htg]
      dsimp only [y₀, g]
      abel
    have hu'_eq_w₁ : u' = w₁ :=
      hInj_f (hSsq_sub hu'_S).1 (hBsq_sub_mid hw₁) hfu'
    have hu'0 : u' 0 - u₀ 0 = t * (w₂ 0 - u₀ 0) := by
      have h : u' 0 = (1 - t) * u₀ 0 + t * w₂ 0 := by simp [u']
      rw [h]; ring
    have hu'2 : u' 2 - u₀ 2 = t * (w₂ 2 - u₀ 2) := by
      have h : u' 2 = (1 - t) * u₀ 2 + t * w₂ 2 := by simp [u']
      rw [h]; ring
    have ht_eq1 : t = 1 := by
      have hm1 : max (|u' 0 - u₀ 0|) (|u' 2 - u₀ 2|) = δ₀ := by rw [hu'_eq_w₁]; exact hw₁.2
      rw [hu'0, hu'2, abs_mul, abs_mul, abs_of_pos ht_pos,
        ← mul_max_of_nonneg _ _ (le_of_lt ht_pos), hw₂.2] at hm1
      have hδ_ne : δ₀ ≠ 0 := ne_of_gt hδ₀
      nlinarith
    rw [← hu'_eq_w₁]
    dsimp only [u']
    rw [ht_eq1]
    simp

  have hInj_π : Set.InjOn π_inf B_sq := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases le_total (lam w₁) (lam w₂) with h12 | h21
    · exact hInj_ord w₁ hw₁ w₂ hw₂ h12 hEq
    · exact (hInj_ord w₂ hw₂ w₁ hw₁ h21 hEq.symm).symm

  have hSubEdge_π : ∀ k : Fin W.length,
      let Z₀ := W[k.val]'k.isLt
      let Z₁ := W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)
      π_inf '' segment ℝ Z₀ Z₁ = segment ℝ (π_inf Z₀) (π_inf Z₁) := by
    intro k
    let Z₀ : R3 := W[k.val]'k.isLt
    let Z₁ : R3 := W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)
    change π_inf '' segment ℝ Z₀ Z₁ = segment ℝ (π_inf Z₀) (π_inf Z₁)
    have hSeg_Bsq : segment ℝ Z₀ Z₁ ⊆ B_sq := by
      rw [← hEdgeUnionW]
      intro x hx
      exact Set.mem_iUnion.mpr ⟨k, hx⟩
    have hSeg_mid : segment ℝ Z₀ Z₁ ⊆ annModelMid := hSeg_Bsq.trans hBsq_sub_mid
    obtain ⟨⟨A_seg, hEq_A⟩, ⟨m, σ, hσ, hDom⟩⟩ :=
      hPlanesDom_unsplit Z₀ Z₁ hSeg_mid (fun p hp => hUnsplitW k p hp)
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hLam_aff_form : ∀ x ∈ segment ℝ Z₀ Z₁, lam x = σ * g x m := by
      intro x hx
      refine le_antisymm ?_ ?_
      · exact (hCubeNorm_le_iff (g x) (σ * g x m)).mpr (hDom x hx)
      · calc σ * g x m ≤ |σ * g x m| := le_abs_self _
          _ = |σ| * |g x m| := abs_mul σ (g x m)
          _ = |g x m| := by rw [hσ_abs, one_mul]
          _ ≤ lam x := hCoord_le_cube (g x) m
    have hZ0_seg : Z₀ ∈ segment ℝ Z₀ Z₁ := left_mem_segment ℝ Z₀ Z₁
    have hZ1_seg : Z₁ ∈ segment ℝ Z₀ Z₁ := right_mem_segment ℝ Z₀ Z₁
    let l0 : ℝ := lam Z₀
    let l1 : ℝ := lam Z₁
    have hl0_pos : 0 < l0 := hLam_pos Z₀ (hSeg_Bsq hZ0_seg)
    have hl1_pos : 0 < l1 := hLam_pos Z₁ (hSeg_Bsq hZ1_seg)
    have hl0_ne : l0 ≠ 0 := ne_of_gt hl0_pos
    have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
    have hg_combo : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        g (a • Z₀ + b • Z₁) = a • g Z₀ + b • g Z₁ ∧
        lam (a • Z₀ + b • Z₁) = a * l0 + b * l1 := by
      intro a b ha hb hab
      have hx_seg : a • Z₀ + b • Z₁ ∈ segment ℝ Z₀ Z₁ := ⟨a, b, ha, hb, hab, rfl⟩
      have hf_eq : f_ann (a • Z₀ + b • Z₁) = a • f_ann Z₀ + b • f_ann Z₁ := by
        rw [hEq_A hx_seg, Convex.combo_affine_apply hab, ← hEq_A hZ0_seg, ← hEq_A hZ1_seg]
      have hg_eq : g (a • Z₀ + b • Z₁) = a • g Z₀ + b • g Z₁ := by
        dsimp only [g]
        rw [hf_eq]
        have hy : y₀ = a • y₀ + b • y₀ := by rw [← add_smul, hab, one_smul]
        conv_lhs => rw [hy]
        simp only [smul_sub]
        abel
      refine ⟨hg_eq, ?_⟩
      rw [hLam_aff_form _ hx_seg]
      have hgm : g (a • Z₀ + b • Z₁) m = a * g Z₀ m + b * g Z₁ m := by
        rw [hg_eq]; simp
      have hl0_eq : l0 = σ * g Z₀ m := hLam_aff_form Z₀ hZ0_seg
      have hl1_eq : l1 = σ * g Z₁ m := hLam_aff_form Z₁ hZ1_seg
      rw [hgm, hl0_eq, hl1_eq]
      ring
    ext y
    constructor
    · rintro ⟨x, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      obtain ⟨hg_ab, hlam_ab⟩ := hg_combo ha hb hab
      let D : ℝ := a * l0 + b * l1
      have hD_pos : 0 < D := by
        dsimp only [D]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · have h1 : 0 < a * l0 := mul_pos ha_pos hl0_pos
          have h2 : 0 ≤ b * l1 := mul_nonneg hb (le_of_lt hl1_pos)
          linarith
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let θ₀ : ℝ := (a * l0) / D
      let θ₁ : ℝ := (b * l1) / D
      have hθ₀ : 0 ≤ θ₀ := div_nonneg (mul_nonneg ha (le_of_lt hl0_pos)) (le_of_lt hD_pos)
      have hθ₁ : 0 ≤ θ₁ := div_nonneg (mul_nonneg hb (le_of_lt hl1_pos)) (le_of_lt hD_pos)
      have hθ_sum : θ₀ + θ₁ = 1 := by
        dsimp only [θ₀, θ₁]
        rw [← add_div]
        exact div_self hD_ne
      refine ⟨θ₀, θ₁, hθ₀, hθ₁, hθ_sum, ?_⟩
      dsimp only [π_inf]
      rw [hlam_ab, hg_ab]
      change θ₀ • (l0⁻¹ • g Z₀) + θ₁ • (l1⁻¹ • g Z₁) = D⁻¹ • (a • g Z₀ + b • g Z₁)
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hc0 : θ₀ * l0⁻¹ = D⁻¹ * a := by
        dsimp only [θ₀]; field_simp [hD_ne, hl0_ne]
      have hc1 : θ₁ * l1⁻¹ = D⁻¹ * b := by
        dsimp only [θ₁]; field_simp [hD_ne, hl1_ne]
      rw [hc0, hc1]
    · rintro ⟨θ₀, θ₁, hθ₀, hθ₁, hθ_sum, rfl⟩
      let E : ℝ := θ₀ * l1 + θ₁ * l0
      have hE_pos : 0 < E := by
        dsimp only [E]
        rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
        · have hθ₁_1 : θ₁ = 1 := by linarith
          rw [hθ₁_1]; linarith
        · have h1 : 0 < θ₀ * l1 := mul_pos hθ₀_pos hl1_pos
          have h2 : 0 ≤ θ₁ * l0 := mul_nonneg hθ₁ (le_of_lt hl0_pos)
          linarith
      have hE_ne : E ≠ 0 := ne_of_gt hE_pos
      let a : ℝ := (θ₀ * l1) / E
      let b : ℝ := (θ₁ * l0) / E
      have ha : 0 ≤ a := div_nonneg (mul_nonneg hθ₀ (le_of_lt hl1_pos)) (le_of_lt hE_pos)
      have hb : 0 ≤ b := div_nonneg (mul_nonneg hθ₁ (le_of_lt hl0_pos)) (le_of_lt hE_pos)
      have hab : a + b = 1 := by
        dsimp only [a, b]
        rw [← add_div]
        exact div_self hE_ne
      refine ⟨a • Z₀ + b • Z₁, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
      obtain ⟨hg_ab, hlam_ab⟩ := hg_combo ha hb hab
      dsimp only [π_inf]
      rw [hlam_ab, hg_ab]
      change (a * l0 + b * l1)⁻¹ • (a • g Z₀ + b • g Z₁) =
        θ₀ • (l0⁻¹ • g Z₀) + θ₁ • (l1⁻¹ • g Z₁)
      have hden_eq : a * l0 + b * l1 = (l0 * l1) / E := by
        dsimp only [a, b]
        calc (θ₀ * l1 / E) * l0 + (θ₁ * l0 / E) * l1
            = ((θ₀ + θ₁) * (l0 * l1)) / E := by ring
          _ = (l0 * l1) / E := by rw [hθ_sum, one_mul]
      rw [hden_eq, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hc0 : ((l0 * l1) / E)⁻¹ * a = θ₀ * l0⁻¹ := by
        dsimp only [a]
        field_simp [hE_ne, hl0_ne, hl1_ne]
      have hc1 : ((l0 * l1) / E)⁻¹ * b = θ₁ * l1⁻¹ := by
        dsimp only [b]
        field_simp [hE_ne, hl0_ne, hl1_ne]
      rw [hc0, hc1]

  let V_γ : List R3 := W.map π_inf
  have hLen_γ : V_γ.length = W.length := List.length_map π_inf
  have hγ_pos : 0 < V_γ.length := by rw [hLen_γ]; exact hM_pos

  have hEdge_γ_k : ∀ k : Fin W.length,
      segment ℝ (V_γ[k.val]'(by rw [hLen_γ]; exact k.isLt))
        (V_γ[(k.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos)) =
      π_inf '' segment ℝ (W[k.val]'k.isLt) (W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) := by
    intro k
    have hmod : (k.val + 1) % V_γ.length = (k.val + 1) % W.length := by rw [hLen_γ]
    have hv0 : V_γ[k.val]'(by rw [hLen_γ]; exact k.isLt) = π_inf (W[k.val]'k.isLt) :=
      List.getElem_map π_inf
    have hv1 : V_γ[(k.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos) =
        π_inf (W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) := by
      rw [hget_eq V_γ hmod _ (by rw [hLen_γ]; exact Nat.mod_lt _ hM_pos)]
      exact List.getElem_map π_inf
    rw [hv0, hv1, ← hSubEdge_π k]

  have hEdgeUnion_γ : plEdgeUnion V_γ = π_inf '' B_sq := by
    rw [← hEdgeUnionW]
    ext y
    simp only [plEdgeUnion, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, hy⟩
      let k : Fin W.length := ⟨i.val, by rw [← hLen_γ]; exact i.isLt⟩
      have hi_eq : segment ℝ (V_γ[i.val]'i.isLt)
          (V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos)) =
        π_inf '' segment ℝ (W[k.val]'k.isLt)
          (W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) := hEdge_γ_k k
      rw [hi_eq] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨k, hx⟩, rfl⟩
    · rintro ⟨x, ⟨k, hx⟩, rfl⟩
      let i : Fin V_γ.length := ⟨k.val, by rw [hLen_γ]; exact k.isLt⟩
      refine ⟨i, ?_⟩
      change π_inf x ∈ segment ℝ (V_γ[k.val]'(by rw [hLen_γ]; exact k.isLt))
        (V_γ[(k.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos))
      rw [hEdge_γ_k k]
      exact Set.mem_image_of_mem π_inf hx

  have hBdry_γ : plEdgeUnion V_γ ⊆ plCubeBdry 1 := by
    rw [hEdgeUnion_γ]
    rintro _ ⟨w, hw, rfl⟩
    exact hPi_bdry w hw

  have hSimp_γ : SegmentSimple V_γ := by
    refine ⟨by rw [hLen_γ]; exact hM3, ?_, ?_, ?_⟩
    · intro i
      let k : Fin W.length := ⟨i.val, by rw [← hLen_γ]; exact i.isLt⟩
      have hmod : (i.val + 1) % V_γ.length = (k.val + 1) % W.length :=
        congrArg (fun n => (i.val + 1) % n) hLen_γ
      have hv0 : V_γ[i.val]'i.isLt = π_inf (W[k.val]'k.isLt) := List.getElem_map π_inf
      have hv1 : V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos) =
          π_inf (W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos)) := by
        rw [hget_eq V_γ hmod _ (by rw [hLen_γ]; exact Nat.mod_lt _ hM_pos)]
        exact List.getElem_map π_inf
      rw [hv0, hv1]
      intro hEq
      have hw0 : W[k.val]'k.isLt ∈ B_sq := by
        rw [← hEdgeUnionW]; exact Set.mem_iUnion.mpr ⟨k, left_mem_segment ℝ _ _⟩
      have hw1 : W[(k.val + 1) % W.length]'(Nat.mod_lt _ hM_pos) ∈ B_sq := by
        rw [← hEdgeUnionW]; exact Set.mem_iUnion.mpr ⟨k, right_mem_segment ℝ _ _⟩
      exact hSimpW.2.1 k (hInj_π hw0 hw1 hEq)
    · intro i y ⟨hy1, hy2⟩
      let k₁ : Fin W.length := ⟨i.val, by rw [← hLen_γ]; exact i.isLt⟩
      let k₂ : Fin W.length := ⟨(k₁.val + 1) % W.length, Nat.mod_lt _ hM_pos⟩
      have hmod1 : (i.val + 1) % V_γ.length = k₂.val :=
        congrArg (fun n => (i.val + 1) % n) hLen_γ
      have hmod2 : (i.val + 2) % V_γ.length = (k₂.val + 1) % V_γ.length := by
        calc (i.val + 2) % V_γ.length
            = ((i.val + 1) + 1) % V_γ.length := rfl
          _ = ((i.val + 1) % V_γ.length + 1) % V_γ.length :=
              (Nat.mod_add_mod (i.val + 1) V_γ.length 1).symm
          _ = (k₂.val + 1) % V_γ.length := by rw [hmod1]
      change y ∈ segment ℝ (V_γ[k₁.val]'(by rw [hLen_γ]; exact k₁.isLt))
        (V_γ[(k₁.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos)) at hy1
      rw [hEdge_γ_k k₁] at hy1
      have hy2' : y ∈ segment ℝ (V_γ[k₂.val]'(by rw [hLen_γ]; exact k₂.isLt))
          (V_γ[(k₂.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos)) := by
        rwa [hget_eq V_γ hmod1.symm _ _, hget_eq V_γ hmod2.symm _ _]
      rw [hEdge_γ_k k₂] at hy2'
      rcases hy1 with ⟨x₁, hx₁, rfl⟩
      rcases hy2' with ⟨x₂, hx₂, hEq⟩
      have hx₁_B : x₁ ∈ B_sq := by rw [← hEdgeUnionW]; exact Set.mem_iUnion.mpr ⟨k₁, hx₁⟩
      have hx₂_B : x₂ ∈ B_sq := by rw [← hEdgeUnionW]; exact Set.mem_iUnion.mpr ⟨k₂, hx₂⟩
      have hx_eq : x₁ = x₂ := hInj_π hx₁_B hx₂_B hEq.symm
      rw [← hx_eq] at hx₂
      have hx₂_mod : x₁ ∈ segment ℝ (W[(k₁.val + 1) % W.length]'(Nat.mod_lt _ hM_pos))
          (W[(k₁.val + 2) % W.length]'(Nat.mod_lt _ hM_pos)) := by
        have hm : (k₂.val + 1) % W.length = (k₁.val + 2) % W.length := Nat.mod_add_mod _ _ _
        rwa [hget_eq W hm _ _] at hx₂
      have hx₁_val : x₁ = W[(k₁.val + 1) % W.length]'(Nat.mod_lt _ hM_pos) :=
        Set.mem_singleton_iff.mp (hSimpW.2.2.1 k₁ ⟨hx₁, hx₂_mod⟩)
      rw [Set.mem_singleton_iff, hx₁_val,
        hget_eq V_γ hmod1 _ (by rw [hLen_γ]; exact k₂.isLt), List.getElem_map]
    · intro i j hij h12 h21
      rw [Set.disjoint_left]
      intro y hy1 hy2
      let k₁ : Fin W.length := ⟨i.val, by rw [← hLen_γ]; exact i.isLt⟩
      let k₂ : Fin W.length := ⟨j.val, by rw [← hLen_γ]; exact j.isLt⟩
      change y ∈ segment ℝ (V_γ[k₁.val]'(by rw [hLen_γ]; exact k₁.isLt))
        (V_γ[(k₁.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos)) at hy1
      change y ∈ segment ℝ (V_γ[k₂.val]'(by rw [hLen_γ]; exact k₂.isLt))
        (V_γ[(k₂.val + 1) % V_γ.length]'(Nat.mod_lt _ hγ_pos)) at hy2
      rw [hEdge_γ_k k₁] at hy1
      rw [hEdge_γ_k k₂] at hy2
      rcases hy1 with ⟨x₁, hx₁, rfl⟩
      rcases hy2 with ⟨x₂, hx₂, hEq⟩
      have hx₁_B : x₁ ∈ B_sq := by rw [← hEdgeUnionW]; exact Set.mem_iUnion.mpr ⟨k₁, hx₁⟩
      have hx₂_B : x₂ ∈ B_sq := by rw [← hEdgeUnionW]; exact Set.mem_iUnion.mpr ⟨k₂, hx₂⟩
      have hx_eq : x₁ = x₂ := hInj_π hx₁_B hx₂_B hEq.symm
      rw [← hx_eq] at hx₂
      have hk12 : (k₁.val + 1) % W.length ≠ k₂.val := by
        intro h
        exact h12 ((congrArg (fun n => (i.val + 1) % n) hLen_γ).trans h)
      have hk21 : (k₂.val + 1) % W.length ≠ k₁.val := by
        intro h
        exact h21 ((congrArg (fun n => (j.val + 1) % n) hLen_γ).trans h)
      exact Set.disjoint_left.mp (hSimpW.2.2.2 k₁ k₂ hij hk12 hk21) hx₁ hx₂

  have hCone : U ∩ (f_ann '' annModelMid) =
      {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = y₀ + (ρ * s) • q} := by
    ext y
    constructor
    · rintro ⟨hyU, u, hu_mid, rfl⟩
      obtain ⟨hu1, hu0_lt, hu2_lt⟩ := hPre_sq u hu_mid hyU
      let r_u : ℝ := max (|u 0 - u₀ 0|) (|u 2 - u₀ 2|)
      have hr_u_nonneg : 0 ≤ r_u := le_trans (abs_nonneg _) (le_max_left _ _)
      have hr_u_lt : r_u < δ₀ := max_lt hu0_lt hu2_lt
      rcases eq_or_lt_of_le hr_u_nonneg with hr_zero | hr_pos
      · have hu_eq : u = u₀ := by
          have ha0 : |u 0 - u₀ 0| ≤ 0 := hr_zero ▸ le_max_left _ _
          have ha2 : |u 2 - u₀ 2| ≤ 0 := hr_zero ▸ le_max_right _ _
          have he0 : u 0 - u₀ 0 = 0 := abs_eq_zero.mp (le_antisymm ha0 (abs_nonneg _))
          have he2 : u 2 - u₀ 2 = 0 := abs_eq_zero.mp (le_antisymm ha2 (abs_nonneg _))
          ext i; fin_cases i
          · change u 0 = u₀ 0; linarith
          · change u 1 = u₀ 1; rw [hu1, hu₀_1]
          · change u 2 = u₀ 2; linarith
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, π_inf q_east, ?_, ?_⟩
        · rw [hEdgeUnion_γ]
          exact Set.mem_image_of_mem π_inf hq_east_Bsq
        · rw [hu_eq, mul_zero, zero_smul, add_zero]
      · let τ : ℝ := r_u / δ₀
        have hτ_pos : 0 < τ := div_pos hr_pos hδ₀
        have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
        have hτ_lt1 : τ < 1 := (div_lt_one hδ₀).mpr hr_u_lt
        have hτ_inv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ_pos
        let w : R3 := u₀ + τ⁻¹ • (u - u₀)
        have hw_Bsq : w ∈ B_sq := by
          have hw1 : w 1 = 0 := by simp [w, hu1, hu₀_1]
          have hw0 : w 0 - u₀ 0 = τ⁻¹ * (u 0 - u₀ 0) := by
            have h : w 0 = u₀ 0 + τ⁻¹ * (u 0 - u₀ 0) := by simp [w]
            linarith
          have hw2 : w 2 - u₀ 2 = τ⁻¹ * (u 2 - u₀ 2) := by
            have h : w 2 = u₀ 2 + τ⁻¹ * (u 2 - u₀ 2) := by simp [w]
            linarith
          refine ⟨hw1, ?_⟩
          rw [hw0, hw2, abs_mul, abs_mul, abs_of_pos hτ_inv_pos,
            ← mul_max_of_nonneg _ _ (le_of_lt hτ_inv_pos)]
          change τ⁻¹ * r_u = δ₀
          dsimp only [τ]
          have hr_ne : r_u ≠ 0 := ne_of_gt hr_pos
          have hδ_ne : δ₀ ≠ 0 := ne_of_gt hδ₀
          field_simp [hr_ne, hδ_ne]
        have hcombo_w : (1 - τ) • u₀ + τ • w = u := by
          dsimp only [w]
          rw [smul_add, smul_smul, mul_inv_cancel₀ hτ_ne, one_smul, sub_smul, one_smul]
          abel
        have hfu_eq : f_ann u - y₀ = τ • g w := by
          have hh := hHomog w (hBsq_sub_Ssq hw_Bsq) τ ⟨le_of_lt hτ_pos, le_of_lt hτ_lt1⟩
          rw [hcombo_w] at hh
          dsimp only [g]
          rw [hh, add_sub_cancel_left]
        have hτlam_le : τ * lam w ≤ ρ := by
          have hcn : cubeNorm (f_ann u - y₀) ≤ ρ :=
            (hCubeNorm_le_iff (f_ann u - y₀) ρ).mpr (fun i => by simpa using hyU i)
          rw [hfu_eq, hCubeNorm_smul τ (g w) (le_of_lt hτ_pos)] at hcn
          exact hcn
        have hlam_pos : 0 < lam w := hLam_pos w hw_Bsq
        have hlam_ne : lam w ≠ 0 := ne_of_gt hlam_pos
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
        let s : ℝ := (τ * lam w) / ρ
        have hs0 : 0 ≤ s :=
          div_nonneg (mul_nonneg (le_of_lt hτ_pos) (le_of_lt hlam_pos)) (le_of_lt hρ)
        have hs1 : s ≤ 1 := (div_le_one hρ).mpr hτlam_le
        refine ⟨s, ⟨hs0, hs1⟩, π_inf w, ?_, ?_⟩
        · rw [hEdgeUnion_γ]
          exact Set.mem_image_of_mem π_inf hw_Bsq
        · dsimp only [s, π_inf]
          rw [mul_div_cancel₀ _ hρ_ne, smul_smul, mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one,
            ← hfu_eq]
          abel
    · rintro ⟨s, ⟨hs0, hs1⟩, q, hq_mem, rfl⟩
      have hq_cube : q ∈ closedCube3 1 := (hBdry_γ hq_mem).1
      rw [hEdgeUnion_γ] at hq_mem
      rcases hq_mem with ⟨w, hw_Bsq, rfl⟩
      have hρs_nonneg : 0 ≤ ρ * s := mul_nonneg (le_of_lt hρ) hs0
      have hρs_le : ρ * s ≤ ρ := by nlinarith
      refine ⟨?_, ?_⟩
      · intro i
        have hcoord : (y₀ + (ρ * s) • π_inf w) i - y₀ i = (ρ * s) * (π_inf w) i := by simp
        rw [hcoord, abs_mul, abs_of_nonneg hρs_nonneg]
        calc (ρ * s) * |(π_inf w) i| ≤ (ρ * s) * 1 :=
              mul_le_mul_of_nonneg_left (hq_cube i) hρs_nonneg
          _ ≤ ρ := by linarith
      · have hlam_ge : 2 * ρ ≤ lam w := hClear_B w hw_Bsq
        have hlam_pos : 0 < lam w := hLam_pos w hw_Bsq
        have hlam_ne : lam w ≠ 0 := ne_of_gt hlam_pos
        let τ : ℝ := (ρ * s) / lam w
        have hτ0 : 0 ≤ τ := div_nonneg hρs_nonneg (le_of_lt hlam_pos)
        have hτ1 : τ ≤ 1 := (div_le_one hlam_pos).mpr (by linarith)
        let u : R3 := (1 - τ) • u₀ + τ • w
        have hw_S : w ∈ S_sq := hBsq_sub_Ssq hw_Bsq
        have hu_S : u ∈ S_sq := by
          have hu1 : u 1 = 0 := by simp [u, hu₀_1, hw_S.1]
          have hu0 : u 0 - u₀ 0 = τ * (w 0 - u₀ 0) := by
            have h : u 0 = (1 - τ) * u₀ 0 + τ * w 0 := by simp [u]
            rw [h]; ring
          have hu2 : u 2 - u₀ 2 = τ * (w 2 - u₀ 2) := by
            have h : u 2 = (1 - τ) * u₀ 2 + τ * w 2 := by simp [u]
            rw [h]; ring
          refine ⟨hu1, ?_, ?_⟩
          · rw [hu0, abs_mul, abs_of_nonneg hτ0]
            calc τ * |w 0 - u₀ 0| ≤ 1 * δ₀ :=
                  mul_le_mul hτ1 hw_S.2.1 (abs_nonneg _) zero_le_one
              _ = δ₀ := one_mul δ₀
          · rw [hu2, abs_mul, abs_of_nonneg hτ0]
            calc τ * |w 2 - u₀ 2| ≤ 1 * δ₀ :=
                  mul_le_mul hτ1 hw_S.2.2 (abs_nonneg _) zero_le_one
              _ = δ₀ := one_mul δ₀
        refine ⟨u, (hSsq_sub hu_S).1, ?_⟩
        rw [hHomog w hw_S τ ⟨hτ0, hτ1⟩]
        change y₀ + τ • g w = y₀ + (ρ * s) • ((lam w)⁻¹ • g w)
        rw [smul_smul]
        have hτ_mul : τ = (ρ * s) * (lam w)⁻¹ := div_eq_mul_inv (ρ * s) (lam w)
        rw [hτ_mul]

  exact ⟨δ₀, ρ, V_γ, hδ₀, hρ, hU_sub, hSsq_sub, hSsq_disj, hSimp_γ, hBdry_γ, hCone, hPre_sq⟩


theorem planar_tri_surf_open_dichotomy_and_punctured_sq (domTris : List AnnTri3)
    (hSurf : IsOrientedTriSurf2 domTris)
    (hCarrier : annSurfCarrier domTris = annModelMid) :
    IsCompact annModelMid ∧
    (∀ d ∈ domTris,
      (surfTriOpen d).Nonempty ∧
      (∀ u ∈ surfTriOpen d, u ∉ annSurfVerts domTris) ∧
      (∀ u_base ∈ annTriSet d, ∀ u_star ∈ surfTriOpen d, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (1 - t) • u_base + t • u_star ∈ surfTriOpen d)) ∧
    (∀ d₁ ∈ domTris, ∀ d₂ ∈ domTris, d₁ ≠ d₂ → Disjoint (surfTriOpen d₁) (annTriSet d₂)) ∧
    ∀ (u₀ : R3) (δ₁ : ℝ),
      u₀ ∈ annModelMid →
      0 < δ₁ →
      {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| < δ₁ ∧ |u 2 - u₀ 2| < δ₁} ⊆ annModelMid →
      let Z : Set R3 :=
        {u : R3 | (u 1 = 0 ∧ |u 0 - u₀ 0| < δ₁ ∧ |u 2 - u₀ 2| < δ₁) ∧ u ∉ annSurfVerts domTris}
      IsPreconnected Z ∧
      (∃ u_seed ∈ Z, ∃ d₀ ∈ domTris, u_seed ∈ surfTriOpen d₀) ∧
      ∀ z ∈ Z,
        (∃ d ∈ domTris, ∃ η_z : ℝ,
          0 < η_z ∧ z ∈ surfTriOpen d ∧
          ∀ u : R3, u 1 = 0 → ‖u - z‖ < 2 * η_z → u ∈ Z ∧ u ∈ surfTriOpen d) ∨
        (∃ (d_pos d_neg : AnnTri3) (a b : R3) (η_z : ℝ),
          d_pos ∈ domTris ∧ d_neg ∈ domTris ∧ d_pos ≠ d_neg ∧
          0 < η_z ∧ a 1 = 0 ∧ b 1 = 0 ∧ a ≠ b ∧
          a ∈ annTriSet d_pos ∩ annTriSet d_neg ∧
          b ∈ annTriSet d_pos ∩ annTriSet d_neg ∧
          let n_dom := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
          inner ℝ n_dom (z - a) = 0 ∧
          (∀ u : R3, u 1 = 0 → ‖u - z‖ < 2 * η_z →
            u ∈ Z ∧
            (0 < inner ℝ n_dom (u - z) → u ∈ surfTriOpen d_pos) ∧
            (inner ℝ n_dom (u - z) < 0 → u ∈ surfTriOpen d_neg) ∧
            (inner ℝ n_dom (u - z) = 0 → u ∈ annTriSet d_pos ∩ annTriSet d_neg))) :=
by
  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hComp_mid : IsCompact annModelMid := by
    have hClosed_shell : IsClosed (plTorusShell (1 / 4) (1 / 2)) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    have hClosed_ann : IsClosed shellPieceAnn :=
      hClosed_shell.inter
        ((isClosed_le continuous_const (hCont_coord 0)).inter
          (isClosed_le (hCont_coord 1).abs continuous_const))
    have hClosed_mid : IsClosed annModelMid :=
      hClosed_ann.inter
        ((isClosed_le continuous_const hCont_dist).inter
          ((isClosed_le hCont_dist continuous_const).inter
            (isClosed_eq (hCont_coord 1) continuous_const)))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed_mid ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd_le : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 29 / 64 := hu.2.2.1
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hd_le
    have h2 : |u 2| ≤ 29 / 64 := le_trans (le_max_right _ _) hd_le
    have hm : max (|u 0|) (|u 1|) ≤ 3 := by linarith [(abs_le.mp h1).2]
    have hu0 : |u 0| ≤ 3 := le_trans (le_max_left _ _) hm
    have hu1 : |u 1| ≤ 3 := le_trans (le_max_right _ _) hm
    have hsq0 : |u 0| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (u 0)]
    have hsq1 : |u 1| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (u 1)]
    have hsq2 : |u 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (u 2)]
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have hc0 : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hc1 : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have hc2 : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg u]

  have hTriSubMid : ∀ d ∈ domTris, annTriSet d ⊆ annModelMid := by
    intro d hd u hu
    rw [← hCarrier]
    exact ⟨d, hd, hu⟩

  have hTriVert1 : ∀ d ∈ domTris, d.1 1 = 0 ∧ d.2.1 1 = 0 ∧ d.2.2 1 = 0 := by
    intro d hd
    have hv1 : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hv2 : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hv3 : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    exact ⟨(hTriSubMid d hd hv1).2.2.2, (hTriSubMid d hd hv2).2.2.2, (hTriSubMid d hd hv3).2.2.2⟩

  have hDist3 : ∀ p₀ p₁ p₂ : R3,
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) → p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₀ := by
    intro p₀ p₁ p₂ hNC
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hNC
      have hS : ({p₀, p₁, p₂} : Set R3) = {p₁, p₂} := by rw [hEq]; ext x; simp
      rw [hS]; exact collinear_pair ℝ p₁ p₂
    · intro hEq
      apply hNC
      have hS : ({p₀, p₁, p₂} : Set R3) = {p₀, p₂} := by rw [hEq]; ext x; simp
      rw [hS]; exact collinear_pair ℝ p₀ p₂
    · intro hEq
      apply hNC
      have hS : ({p₀, p₁, p₂} : Set R3) = {p₀, p₁} := by rw [hEq]; ext x; simp; tauto
      rw [hS]; exact collinear_pair ℝ p₀ p₁

  
  
  
  have hSet_rot : ∀ x y z : R3, ({y, z, x} : Set R3) = {x, y, z} := by
    intro x y z; ext w; simp; tauto
  have hSet_swap : ∀ x y z : R3, ({y, x, z} : Set R3) = {x, y, z} := by
    intro x y z; ext w; simp; tauto
  have hEdges_rot : ∀ x y z : R3, surfTriEdges (y, z, x) = surfTriEdges (x, y, z) := by
    intro x y z
    unfold surfTriEdges
    dsimp only
    ext w; simp only [Set.mem_union]; tauto
  have hEdges_swap : ∀ x y z : R3, surfTriEdges (y, x, z) = surfTriEdges (x, y, z) := by
    intro x y z
    unfold surfTriEdges
    dsimp only
    rw [segment_symm ℝ y x, segment_symm ℝ x z, segment_symm ℝ z y]
    ext w; simp only [Set.mem_union]; tauto
  have hOpen_rot : ∀ x y z : R3, surfTriOpen (y, z, x) = surfTriOpen (x, y, z) := by
    intro x y z
    change annTriSet (y, z, x) \ surfTriEdges (y, z, x) =
      annTriSet (x, y, z) \ surfTriEdges (x, y, z)
    unfold annTriSet
    dsimp only
    rw [hSet_rot, hEdges_rot]
  have hOpen_swap : ∀ x y z : R3, surfTriOpen (y, x, z) = surfTriOpen (x, y, z) := by
    intro x y z
    change annTriSet (y, x, z) \ surfTriEdges (y, x, z) =
      annTriSet (x, y, z) \ surfTriEdges (x, y, z)
    unfold annTriSet
    dsimp only
    rw [hSet_swap, hEdges_swap]

  have hOrderedBary : ∀ (a b c : R3),
      a 1 = 0 → b 1 = 0 → c 1 = 0 →
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      IsClosed (annTriSet (a, b, c)) ∧
      (surfTriOpen (a, b, c)).Nonempty ∧
      (∀ u_base ∈ annTriSet (a, b, c), ∀ u_star ∈ surfTriOpen (a, b, c),
        ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t) • u_base + t • u_star ∈ surfTriOpen (a, b, c)) ∧
      (∃ Ω : Set R3, IsOpen Ω ∧ surfTriOpen (a, b, c) = {u : R3 | u 1 = 0} ∩ Ω) ∧
      (∀ z ∈ openSegment ℝ a b,
        (∀ S : Set R3, S ⊆ ({a, b, c} : Set R3) → z ∈ convexHull ℝ S → a ∈ S ∧ b ∈ S) ∧
        let n_ab := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
        inner ℝ n_ab (z - a) = 0 ∧
        inner ℝ n_ab (c - z) ≠ 0 ∧
        (∀ u ∈ annTriSet (a, b, c), 0 ≤ inner ℝ n_ab (u - z) * inner ℝ n_ab (c - z)) ∧
        ∃ r_d : ℝ, 0 < r_d ∧ ∀ u : R3, u 1 = 0 → ‖u - z‖ < r_d →
          (0 < inner ℝ n_ab (u - z) * inner ℝ n_ab (c - z) → u ∈ surfTriOpen (a, b, c)) ∧
          (inner ℝ n_ab (u - z) = 0 → u ∈ segment ℝ a b)) := by
    intro a b c ha1 hb1 hc1 hNC
    let Δ : ℝ := (b 0 - a 0) * (c 2 - a 2) - (b 2 - a 2) * (c 0 - a 0)
    have hΔ : Δ ≠ 0 := by
      intro hΔ0
      apply hNC
      by_cases hb0 : b 0 = a 0
      · by_cases hb2 : b 2 = a 2
        · have hba : b = a := by
            ext i
            fin_cases i
            · change b 0 = a 0; exact hb0
            · change b 1 = a 1; rw [hb1, ha1]
            · change b 2 = a 2; exact hb2
          have hS : ({a, b, c} : Set R3) = {a, c} := by rw [hba]; ext x; simp
          rw [hS]
          exact collinear_pair ℝ a c
        · have hmul : (b 2 - a 2) * (c 0 - a 0) = 0 := by
            dsimp only [Δ] at hΔ0
            rw [hb0] at hΔ0
            linarith
          have hc0 : c 0 = a 0 := by
            rcases mul_eq_zero.mp hmul with h1 | h2
            · exact absurd (sub_eq_zero.mp h1) hb2
            · exact sub_eq_zero.mp h2
          let r : ℝ := (c 2 - a 2) / (b 2 - a 2)
          have hc_eq : c = r • (b - a) + a := by
            ext i
            fin_cases i
            · change c 0 = r * (b 0 - a 0) + a 0
              rw [hc0, hb0]; ring
            · change c 1 = r * (b 1 - a 1) + a 1
              rw [ha1, hb1, hc1]; ring
            · change c 2 = r * (b 2 - a 2) + a 2
              dsimp only [r]
              rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hb2)]; ring
          rw [collinear_iff_of_mem (Set.mem_insert a _)]
          refine ⟨b - a, ?_⟩
          intro p hp
          rcases hp with rfl | rfl | hp3
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · rw [Set.mem_singleton_iff.mp hp3]
            exact ⟨r, by simpa [vadd_eq_add] using hc_eq⟩
      · let r : ℝ := (c 0 - a 0) / (b 0 - a 0)
        have hb0_sub : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hb0
        have hc_eq : c = r • (b - a) + a := by
          ext i
          fin_cases i
          · change c 0 = r * (b 0 - a 0) + a 0
            dsimp only [r]
            rw [div_mul_cancel₀ _ hb0_sub]; ring
          · change c 1 = r * (b 1 - a 1) + a 1
            rw [ha1, hb1, hc1]; ring
          · change c 2 = r * (b 2 - a 2) + a 2
            dsimp only [r]
            field_simp [hb0_sub]
            dsimp only [Δ] at hΔ0
            linarith
        rw [collinear_iff_of_mem (Set.mem_insert a _)]
        refine ⟨b - a, ?_⟩
        intro p hp
        rcases hp with rfl | rfl | hp3
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · rw [Set.mem_singleton_iff.mp hp3]
          exact ⟨r, by simpa [vadd_eq_add] using hc_eq⟩

    let lam_b : R3 → ℝ := fun u => ((u 0 - a 0) * (c 2 - a 2) - (u 2 - a 2) * (c 0 - a 0)) / Δ
    let lam_c : R3 → ℝ := fun u => ((b 0 - a 0) * (u 2 - a 2) - (b 2 - a 2) * (u 0 - a 0)) / Δ
    let lam_a : R3 → ℝ := fun u => 1 - lam_b u - lam_c u

    have hCont_b : Continuous lam_b :=
      ((((hCont_coord 0).sub continuous_const).mul continuous_const).sub
        (((hCont_coord 2).sub continuous_const).mul continuous_const)).div_const Δ
    have hCont_c : Continuous lam_c :=
      ((continuous_const.mul ((hCont_coord 2).sub continuous_const)).sub
        (continuous_const.mul ((hCont_coord 0).sub continuous_const))).div_const Δ
    have hCont_a : Continuous lam_a :=
      (continuous_const.sub hCont_b).sub hCont_c

    have hAff_b : ∀ (x y : R3) (α β : ℝ), α + β = 1 →
        lam_b (α • x + β • y) = α * lam_b x + β * lam_b y := by
      intro x y α β hαβ
      have hc0 : (α • x + β • y) 0 = α * x 0 + β * y 0 := by simp
      have hc2 : (α • x + β • y) 2 = α * x 2 + β * y 2 := by simp
      dsimp only [lam_b]
      rw [hc0, hc2, show α = 1 - β by linarith]
      field_simp [hΔ]
      ring
    have hAff_c : ∀ (x y : R3) (α β : ℝ), α + β = 1 →
        lam_c (α • x + β • y) = α * lam_c x + β * lam_c y := by
      intro x y α β hαβ
      have hc0 : (α • x + β • y) 0 = α * x 0 + β * y 0 := by simp
      have hc2 : (α • x + β • y) 2 = α * x 2 + β * y 2 := by simp
      dsimp only [lam_c]
      rw [hc0, hc2, show α = 1 - β by linarith]
      field_simp [hΔ]
      ring
    have hAff_a : ∀ (x y : R3) (α β : ℝ), α + β = 1 →
        lam_a (α • x + β • y) = α * lam_a x + β * lam_a y := by
      intro x y α β hαβ
      calc lam_a (α • x + β • y)
          = (α + β) - (α * lam_b x + β * lam_b y) - (α * lam_c x + β * lam_c y) := by
            dsimp only [lam_a]
            rw [hAff_b x y α β hαβ, hAff_c x y α β hαβ, hαβ]
        _ = α * lam_a x + β * lam_a y := by
            dsimp only [lam_a]
            ring

    have hRecover : ∀ (w_a w_b w_c : ℝ), w_a + w_b + w_c = 1 →
        let u := w_a • a + w_b • b + w_c • c
        lam_a u = w_a ∧ lam_b u = w_b ∧ lam_c u = w_c := by
      intro w_a w_b w_c hw u
      have hu0 : u 0 = w_a * a 0 + w_b * b 0 + w_c * c 0 := by simp [u]
      have hu2 : u 2 = w_a * a 2 + w_b * b 2 + w_c * c 2 := by simp [u]
      have hlb : lam_b u = w_b := by
        dsimp only [lam_b]
        rw [div_eq_iff hΔ, hu0, hu2, show w_a = 1 - w_b - w_c by linarith]
        dsimp only [Δ]
        ring
      have hlc : lam_c u = w_c := by
        dsimp only [lam_c]
        rw [div_eq_iff hΔ, hu0, hu2, show w_a = 1 - w_b - w_c by linarith]
        dsimp only [Δ]
        ring
      exact ⟨by dsimp only [lam_a]; rw [hlb, hlc]; linarith, hlb, hlc⟩

    have hVal_a : lam_a a = 1 ∧ lam_b a = 0 ∧ lam_c a = 0 := by
      simpa using hRecover 1 0 0 (by norm_num)
    have hVal_b : lam_a b = 0 ∧ lam_b b = 1 ∧ lam_c b = 0 := by
      simpa using hRecover 0 1 0 (by norm_num)
    have hVal_c : lam_a c = 0 ∧ lam_b c = 0 ∧ lam_c c = 1 := by
      simpa using hRecover 0 0 1 (by norm_num)

    have hReconstruct : ∀ u : R3, u 1 = 0 →
        lam_a u • a + lam_b u • b + lam_c u • c = u := by
      intro u hu1
      have hlb_mul : lam_b u * Δ = (u 0 - a 0) * (c 2 - a 2) - (u 2 - a 2) * (c 0 - a 0) :=
        div_mul_cancel₀ _ hΔ
      have hlc_mul : lam_c u * Δ = (b 0 - a 0) * (u 2 - a 2) - (b 2 - a 2) * (u 0 - a 0) :=
        div_mul_cancel₀ _ hΔ
      ext i
      fin_cases i
      · change (lam_a u • a + lam_b u • b + lam_c u • c) 0 = u 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        refine mul_right_cancel₀ hΔ ?_
        calc (lam_a u * a 0 + lam_b u * b 0 + lam_c u * c 0) * Δ
            = a 0 * Δ + (lam_b u * Δ) * (b 0 - a 0) + (lam_c u * Δ) * (c 0 - a 0) := by
              dsimp only [lam_a]; ring
          _ = u 0 * Δ := by
              rw [hlb_mul, hlc_mul]; dsimp only [Δ]; ring
      · change (lam_a u • a + lam_b u • b + lam_c u • c) 1 = u 1
        simp [ha1, hb1, hc1, hu1]
      · change (lam_a u • a + lam_b u • b + lam_c u • c) 2 = u 2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        refine mul_right_cancel₀ hΔ ?_
        calc (lam_a u * a 2 + lam_b u * b 2 + lam_c u * c 2) * Δ
            = a 2 * Δ + (lam_b u * Δ) * (b 2 - a 2) + (lam_c u * Δ) * (c 2 - a 2) := by
              dsimp only [lam_a]; ring
          _ = u 2 * Δ := by
              rw [hlb_mul, hlc_mul]; dsimp only [Δ]; ring

    have hHullEq : annTriSet (a, b, c) =
        {u : R3 | u 1 = 0 ∧ 0 ≤ lam_a u ∧ 0 ≤ lam_b u ∧ 0 ≤ lam_c u} := by
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ ?_
        · intro u hu
          rcases hu with rfl | rfl | hu3
          · exact ⟨ha1, by linarith [hVal_a.1], by linarith [hVal_a.2.1], by linarith [hVal_a.2.2]⟩
          · exact ⟨hb1, by linarith [hVal_b.1], by linarith [hVal_b.2.1], by linarith [hVal_b.2.2]⟩
          · rw [Set.mem_singleton_iff.mp hu3]
            exact ⟨hc1, by linarith [hVal_c.1], by linarith [hVal_c.2.1], by linarith [hVal_c.2.2]⟩
        · intro x hx y hy α β hα hβ hαβ
          refine ⟨by simp [hx.1, hy.1], ?_, ?_, ?_⟩
          · rw [hAff_a x y α β hαβ]; exact add_nonneg (mul_nonneg hα hx.2.1) (mul_nonneg hβ hy.2.1)
          · rw [hAff_b x y α β hαβ]; exact add_nonneg (mul_nonneg hα hx.2.2.1) (mul_nonneg hβ hy.2.2.1)
          · rw [hAff_c x y α β hαβ]; exact add_nonneg (mul_nonneg hα hx.2.2.2) (mul_nonneg hβ hy.2.2.2)
      · rintro u ⟨hu1, h0a, h0b, h0c⟩
        have hrec := hReconstruct u hu1
        let s : ℝ := lam_a u + lam_b u
        have ha_mem : a ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hb_mem : b ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hc_mem : c ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hConvT : Convex ℝ (annTriSet (a, b, c)) := convex_convexHull ℝ _
        by_cases hs0 : s ≤ 0
        · have hla0 : lam_a u = 0 := by dsimp [s] at hs0; linarith
          have hlb0 : lam_b u = 0 := by dsimp [s] at hs0; linarith
          have hlc1 : lam_c u = 1 := by dsimp [lam_a] at hla0; linarith
          have hu_eq_c : u = c := by
            rw [← hrec, hla0, hlb0, hlc1]
            simp
          rwa [hu_eq_c]
        · have hs_pos : 0 < s := not_le.mp hs0
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let p : R3 := (lam_a u / s) • a + (lam_b u / s) • b
          have hp_mem : p ∈ annTriSet (a, b, c) :=
            hConvT ha_mem hb_mem (div_nonneg h0a (le_of_lt hs_pos))
              (div_nonneg h0b (le_of_lt hs_pos)) (by rw [← add_div]; exact div_self hs_ne)
          have hu_eq : s • p + lam_c u • c = u := by
            dsimp only [p]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
            exact hrec
          rw [← hu_eq]
          exact hConvT hp_mem hc_mem (le_of_lt hs_pos) h0c (by dsimp [s, lam_a]; ring)

    have hSeg_ab : ∀ u : R3, u ∈ segment ℝ a b ↔ (u ∈ annTriSet (a, b, c) ∧ lam_c u = 0) := by
      intro u
      rw [segment_eq_image, hHullEq]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hR := hRecover (1 - θ) θ 0 (by ring)
        simp only [zero_smul, add_zero] at hR
        exact ⟨⟨by simp [ha1, hb1], by linarith [hR.1], by linarith [hR.2.1], by linarith [hR.2.2]⟩,
          hR.2.2⟩
      · rintro ⟨⟨hu1, h0a, h0b, _⟩, hlc0⟩
        have hla_eq : lam_a u = 1 - lam_b u := by dsimp [lam_a]; linarith
        refine ⟨lam_b u, ⟨h0b, by linarith⟩, ?_⟩
        have hrec := hReconstruct u hu1
        rw [hlc0, zero_smul, add_zero, hla_eq] at hrec
        exact hrec

    have hSeg_bc : ∀ u : R3, u ∈ segment ℝ b c ↔ (u ∈ annTriSet (a, b, c) ∧ lam_a u = 0) := by
      intro u
      rw [segment_eq_image, hHullEq]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hR := hRecover 0 (1 - θ) θ (by ring)
        simp only [zero_smul, zero_add] at hR
        exact ⟨⟨by simp [hb1, hc1], by linarith [hR.1], by linarith [hR.2.1], by linarith [hR.2.2]⟩,
          hR.1⟩
      · rintro ⟨⟨hu1, _, h0b, h0c⟩, hla0⟩
        have hlb_eq : lam_b u = 1 - lam_c u := by dsimp [lam_a] at hla0; linarith
        refine ⟨lam_c u, ⟨h0c, by linarith⟩, ?_⟩
        have hrec := hReconstruct u hu1
        rw [hla0, zero_smul, zero_add, hlb_eq] at hrec
        exact hrec

    have hSeg_ca : ∀ u : R3, u ∈ segment ℝ c a ↔ (u ∈ annTriSet (a, b, c) ∧ lam_b u = 0) := by
      intro u
      rw [segment_eq_image, hHullEq]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hEq_u : (1 - θ) • c + θ • a = θ • a + (0 : ℝ) • b + (1 - θ) • c := by
          simp [add_comm]
        have hR := hRecover θ 0 (1 - θ) (by ring)
        dsimp only at hR
        rw [← hEq_u] at hR
        exact ⟨⟨by simp [hc1, ha1], by linarith [hR.1], by linarith [hR.2.1], by linarith [hR.2.2]⟩,
          hR.2.1⟩
      · rintro ⟨⟨hu1, h0a, _, h0c⟩, hlb0⟩
        have hlc_eq : lam_c u = 1 - lam_a u := by dsimp [lam_a]; linarith
        refine ⟨lam_a u, ⟨h0a, by linarith⟩, ?_⟩
        have hrec := hReconstruct u hu1
        rw [hlb0, zero_smul, add_zero, hlc_eq, add_comm] at hrec
        exact hrec

    have hOpenSeg_ab : ∀ u : R3,
        u ∈ openSegment ℝ a b ↔ (u 1 = 0 ∧ 0 < lam_a u ∧ 0 < lam_b u ∧ lam_c u = 0) := by
      intro u
      rw [openSegment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hR := hRecover (1 - θ) θ 0 (by ring)
        simp only [zero_smul, add_zero] at hR
        exact ⟨by simp [ha1, hb1], by linarith [hR.1], by linarith [hR.2.1], hR.2.2⟩
      · rintro ⟨hu1, hpa, hpb, hlc0⟩
        have hla_eq : lam_a u = 1 - lam_b u := by dsimp [lam_a]; linarith
        refine ⟨lam_b u, ⟨hpb, by linarith⟩, ?_⟩
        have hrec := hReconstruct u hu1
        rw [hlc0, zero_smul, add_zero, hla_eq] at hrec
        exact hrec

    have hOpenEq : surfTriOpen (a, b, c) =
        {u : R3 | u 1 = 0 ∧ 0 < lam_a u ∧ 0 < lam_b u ∧ 0 < lam_c u} := by
      ext u
      change (u ∈ annTriSet (a, b, c) ∧
        ¬ (u ∈ (segment ℝ a b ∪ segment ℝ b c) ∪ segment ℝ c a)) ↔ _
      rw [Set.mem_union, Set.mem_union, hSeg_ab, hSeg_bc, hSeg_ca, hHullEq]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hu1, h0a, h0b, h0c⟩, hnot⟩
        have hna : lam_a u ≠ 0 := fun h => hnot (Or.inl (Or.inr ⟨⟨hu1, h0a, h0b, h0c⟩, h⟩))
        have hnb : lam_b u ≠ 0 := fun h => hnot (Or.inr ⟨⟨hu1, h0a, h0b, h0c⟩, h⟩)
        have hnc : lam_c u ≠ 0 := fun h => hnot (Or.inl (Or.inl ⟨⟨hu1, h0a, h0b, h0c⟩, h⟩))
        exact ⟨hu1, lt_of_le_of_ne h0a hna.symm, lt_of_le_of_ne h0b hnb.symm,
          lt_of_le_of_ne h0c hnc.symm⟩
      · rintro ⟨hu1, hpa, hpb, hpc⟩
        refine ⟨⟨hu1, le_of_lt hpa, le_of_lt hpb, le_of_lt hpc⟩, ?_⟩
        rintro ((⟨_, h0⟩ | ⟨_, h0⟩) | ⟨_, h0⟩) <;> linarith

    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · 
      rw [hHullEq]
      exact (isClosed_eq (hCont_coord 1) continuous_const).inter
        ((isClosed_le continuous_const hCont_a).inter
          ((isClosed_le continuous_const hCont_b).inter
            (isClosed_le continuous_const hCont_c)))
    · 
      let m : R3 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
      have hR := hRecover (1 / 3) (1 / 3) (1 / 3) (by norm_num)
      refine ⟨m, ?_⟩
      rw [hOpenEq]
      exact ⟨by simp [m, ha1, hb1, hc1], by linarith [hR.1], by linarith [hR.2.1],
        by linarith [hR.2.2]⟩
    · 
      intro u_base hub u_star hus t ⟨ht0, ht1⟩
      rw [hHullEq] at hub
      rw [hOpenEq] at hus ⊢
      have ht_nonneg : 0 ≤ 1 - t := by linarith
      refine ⟨by simp [hub.1, hus.1], ?_, ?_, ?_⟩
      · rw [hAff_a u_base u_star (1 - t) t (by ring)]
        nlinarith [hub.2.1, hus.2.1]
      · rw [hAff_b u_base u_star (1 - t) t (by ring)]
        nlinarith [hub.2.2.1, hus.2.2.1]
      · rw [hAff_c u_base u_star (1 - t) t (by ring)]
        nlinarith [hub.2.2.2, hus.2.2.2]
    · 
      refine ⟨{u : R3 | 0 < lam_a u ∧ 0 < lam_b u ∧ 0 < lam_c u},
        (isOpen_lt continuous_const hCont_a).inter
          ((isOpen_lt continuous_const hCont_b).inter (isOpen_lt continuous_const hCont_c)),
        hOpenEq⟩
    · 
      intro z hz
      obtain ⟨hz1, hza_pos, hzb_pos, hzc0⟩ := (hOpenSeg_ab z).mp hz
      refine ⟨?_, ?_⟩
      · intro S hS_sub hz_hull
        constructor
        · by_contra ha_not
          have hSub_le0 : S ⊆ {u : R3 | lam_a u ≤ 0} := by
            intro x hx
            rcases hS_sub hx with rfl | rfl | hx3
            · exact absurd hx ha_not
            · exact le_of_eq hVal_b.1
            · rw [Set.mem_singleton_iff.mp hx3]; exact le_of_eq hVal_c.1
          have hConv_le0 : Convex ℝ {u : R3 | lam_a u ≤ 0} := by
            intro x hx y hy α β hα hβ hαβ
            have hx' : lam_a x ≤ 0 := hx
            have hy' : lam_a y ≤ 0 := hy
            change lam_a (α • x + β • y) ≤ 0
            rw [hAff_a x y α β hαβ]
            nlinarith
          have hza_le0 : lam_a z ≤ 0 := convexHull_min hSub_le0 hConv_le0 hz_hull
          linarith
        · by_contra hb_not
          have hSub_le0 : S ⊆ {u : R3 | lam_b u ≤ 0} := by
            intro x hx
            rcases hS_sub hx with rfl | rfl | hx3
            · exact le_of_eq hVal_a.2.1
            · exact absurd hx hb_not
            · rw [Set.mem_singleton_iff.mp hx3]; exact le_of_eq hVal_c.2.1
          have hConv_le0 : Convex ℝ {u : R3 | lam_b u ≤ 0} := by
            intro x hx y hy α β hα hβ hαβ
            have hx' : lam_b x ≤ 0 := hx
            have hy' : lam_b y ≤ 0 := hy
            change lam_b (α • x + β • y) ≤ 0
            rw [hAff_b x y α β hαβ]
            nlinarith
          have hzb_le0 : lam_b z ≤ 0 := convexHull_min hSub_le0 hConv_le0 hz_hull
          linarith
      · intro n_ab
        have hInner_a : ∀ u : R3, inner ℝ n_ab (u - a) = Δ * lam_c u := by
          intro u
          have h1 : inner ℝ n_ab (u - a) =
              (b 0 - a 0) * (u 2 - a 2) - (b 2 - a 2) * (u 0 - a 0) := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]
            simp [n_ab, BraidClosure.mkR3]
            ring
          rw [h1]
          dsimp only [lam_c]
          field_simp [hΔ]
        have hza_orth : inner ℝ n_ab (z - a) = 0 := by
          rw [hInner_a z, hzc0, mul_zero]
        have hInner_z : ∀ u : R3, inner ℝ n_ab (u - z) = Δ * lam_c u := by
          intro u
          have hsub : u - z = (u - a) - (z - a) := by abel
          rw [hsub, inner_sub_right, hInner_a u, hza_orth, sub_zero]
        have hcz_eq : inner ℝ n_ab (c - z) = Δ := by
          rw [hInner_z c, hVal_c.2.2, mul_one]
        have hΔ_sq_pos : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
        refine ⟨hza_orth, hcz_eq ▸ hΔ, ?_, ?_⟩
        · intro u hu_tri
          rw [hHullEq] at hu_tri
          rw [hInner_z u, hcz_eq]
          have hprod : Δ * lam_c u * Δ = Δ ^ 2 * lam_c u := by ring
          rw [hprod]
          exact mul_nonneg (le_of_lt hΔ_sq_pos) hu_tri.2.2.2
        · have hOpen_ab : IsOpen {u : R3 | 0 < lam_a u ∧ 0 < lam_b u} :=
            (isOpen_lt continuous_const hCont_a).inter (isOpen_lt continuous_const hCont_b)
          obtain ⟨r_d, hr_d, hBall_rd⟩ :=
            Metric.isOpen_iff.mp hOpen_ab z ⟨hza_pos, hzb_pos⟩
          refine ⟨r_d, hr_d, ?_⟩
          intro u hu1 hnorm_lt
          have hu_ball : u ∈ Metric.ball z r_d := by
            rwa [Metric.mem_ball, dist_eq_norm]
          obtain ⟨hua_pos, hub_pos⟩ := hBall_rd hu_ball
          refine ⟨?_, ?_⟩
          · intro hpos_prod
            rw [hInner_z u, hcz_eq] at hpos_prod
            have hprod : Δ * lam_c u * Δ = Δ ^ 2 * lam_c u := by ring
            rw [hprod] at hpos_prod
            have huc_pos : 0 < lam_c u := by nlinarith
            rw [hOpenEq]
            exact ⟨hu1, hua_pos, hub_pos, huc_pos⟩
          · intro hzero_in
            rw [hInner_z u] at hzero_in
            have huc0 : lam_c u = 0 := by
              rcases mul_eq_zero.mp hzero_in with h1 | h2
              · exact absurd h1 hΔ
              · exact h2
            exact openSegment_subset_segment ℝ a b
              ((hOpenSeg_ab u).mpr ⟨hu1, hua_pos, hub_pos, huc0⟩)

  
  have hEdgeNormalAny : ∀ (d : AnnTri3), d ∈ domTris →
      ∀ a ∈ ({d.1, d.2.1, d.2.2} : Set R3),
      ∀ b ∈ ({d.1, d.2.1, d.2.2} : Set R3),
      a ≠ b →
      ∀ z ∈ openSegment ℝ a b,
      let n_ab := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
      inner ℝ n_ab (z - a) = 0 ∧
      ∃ c : R3,
        inner ℝ n_ab (c - z) ≠ 0 ∧
        (∀ u ∈ annTriSet d, 0 ≤ inner ℝ n_ab (u - z) * inner ℝ n_ab (c - z)) ∧
        ∃ r_d : ℝ, 0 < r_d ∧ ∀ u : R3, u 1 = 0 → ‖u - z‖ < r_d →
          (0 < inner ℝ n_ab (u - z) * inner ℝ n_ab (c - z) → u ∈ surfTriOpen d) ∧
          (inner ℝ n_ab (u - z) = 0 → u ∈ segment ℝ a b) := by
    rintro ⟨q₀, q₁, q₂⟩ hd a ha b hb hab z hz
    obtain ⟨hq₀1, hq₁1, hq₂1⟩ := hTriVert1 (q₀, q₁, q₂) hd
    dsimp only at hq₀1 hq₁1 hq₂1 ha hb
    have hNC_d : ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) := hSurf.2.2.1 (q₀, q₁, q₂) hd
    have hAdapt : ∀ (x y c : R3), x 1 = 0 → y 1 = 0 → c 1 = 0 →
        z ∈ openSegment ℝ x y →
        ({x, y, c} : Set R3) = {q₀, q₁, q₂} →
        surfTriOpen (x, y, c) = surfTriOpen (q₀, q₁, q₂) →
        let n_xy := BraidClosure.mkR3 (-(y 2 - x 2)) 0 (y 0 - x 0)
        inner ℝ n_xy (z - x) = 0 ∧
        ∃ c' : R3,
          inner ℝ n_xy (c' - z) ≠ 0 ∧
          (∀ u ∈ annTriSet (q₀, q₁, q₂), 0 ≤ inner ℝ n_xy (u - z) * inner ℝ n_xy (c' - z)) ∧
          ∃ r_d : ℝ, 0 < r_d ∧ ∀ u : R3, u 1 = 0 → ‖u - z‖ < r_d →
            (0 < inner ℝ n_xy (u - z) * inner ℝ n_xy (c' - z) → u ∈ surfTriOpen (q₀, q₁, q₂)) ∧
            (inner ℝ n_xy (u - z) = 0 → u ∈ segment ℝ x y) := by
      intro x y c hx1 hy1 hc1 hz_xy hSetEq hOpenEqT
      have hNC_xyc : ¬ Collinear ℝ ({x, y, c} : Set R3) := by rwa [hSetEq]
      have hTriEq : annTriSet (x, y, c) = annTriSet (q₀, q₁, q₂) := by
        unfold annTriSet; dsimp only; rw [hSetEq]
      obtain ⟨_, hzx0, hcz_ne, hGlob, r_d, hr_d, hLoc⟩ :=
        (hOrderedBary x y c hx1 hy1 hc1 hNC_xyc).2.2.2.2 z hz_xy
      rw [hTriEq] at hGlob
      refine ⟨hzx0, c, hcz_ne, hGlob, r_d, hr_d, ?_⟩
      intro u hu1 hlt
      rw [← hOpenEqT]
      exact hLoc u hu1 hlt
    rcases ha with ha0 | ha1' | ha2 <;> rcases hb with hb0 | hb1' | hb2
    · exact absurd (ha0.trans hb0.symm) hab
    · rw [ha0, hb1'] at hz ⊢
      exact hAdapt q₀ q₁ q₂ hq₀1 hq₁1 hq₂1 hz rfl rfl
    · have hb2' : b = q₂ := Set.mem_singleton_iff.mp hb2
      rw [ha0, hb2'] at hz ⊢
      exact hAdapt q₀ q₂ q₁ hq₀1 hq₂1 hq₁1 hz
        ((hSet_swap q₂ q₀ q₁).trans ((hSet_rot q₁ q₂ q₀).trans (hSet_rot q₀ q₁ q₂)))
        ((hOpen_swap q₂ q₀ q₁).trans ((hOpen_rot q₁ q₂ q₀).trans (hOpen_rot q₀ q₁ q₂)))
    · rw [ha1', hb0] at hz ⊢
      exact hAdapt q₁ q₀ q₂ hq₁1 hq₀1 hq₂1 hz (hSet_swap q₀ q₁ q₂) (hOpen_swap q₀ q₁ q₂)
    · exact absurd (ha1'.trans hb1'.symm) hab
    · have hb2' : b = q₂ := Set.mem_singleton_iff.mp hb2
      rw [ha1', hb2'] at hz ⊢
      exact hAdapt q₁ q₂ q₀ hq₁1 hq₂1 hq₀1 hz (hSet_rot q₀ q₁ q₂) (hOpen_rot q₀ q₁ q₂)
    · have ha2' : a = q₂ := Set.mem_singleton_iff.mp ha2
      rw [ha2', hb0] at hz ⊢
      exact hAdapt q₂ q₀ q₁ hq₂1 hq₀1 hq₁1 hz
        ((hSet_rot q₁ q₂ q₀).trans (hSet_rot q₀ q₁ q₂))
        ((hOpen_rot q₁ q₂ q₀).trans (hOpen_rot q₀ q₁ q₂))
    · have ha2' : a = q₂ := Set.mem_singleton_iff.mp ha2
      rw [ha2', hb1'] at hz ⊢
      exact hAdapt q₂ q₁ q₀ hq₂1 hq₁1 hq₀1 hz
        ((hSet_swap q₁ q₂ q₀).trans (hSet_rot q₀ q₁ q₂))
        ((hOpen_swap q₁ q₂ q₀).trans (hOpen_rot q₀ q₁ q₂))
    · have ha2' : a = q₂ := Set.mem_singleton_iff.mp ha2
      have hb2' : b = q₂ := Set.mem_singleton_iff.mp hb2
      exact absurd (ha2'.trans hb2'.symm) hab

  
  
  
  let dirEdgesOf : AnnTri3 → List (R3 × R3) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hDirDisj : ∀ (L : List AnnTri3), L.Nodup → (L.flatMap dirEdgesOf).Nodup →
      ∀ d₁ ∈ L, ∀ d₂ ∈ L, d₁ ≠ d₂ → ∀ e ∈ dirEdgesOf d₁, e ∉ dirEdgesOf d₂ := by
    intro L
    induction L with
    | nil => intro _ _ d₁ hd₁; cases hd₁
    | cons t ts ih =>
      intro hNodupL hDirNodupL d₁ hd₁ d₂ hd₂ hne e he₁ he₂
      obtain ⟨ht_not_mem, hNodup_ts⟩ := List.nodup_cons.mp hNodupL
      change ((t.1, t.2.1) :: (t.2.1, t.2.2) :: (t.2.2, t.1) :: ts.flatMap dirEdgesOf).Nodup
        at hDirNodupL
      obtain ⟨hne1, hN1⟩ := List.nodup_cons.mp hDirNodupL
      obtain ⟨hne2, hN2⟩ := List.nodup_cons.mp hN1
      obtain ⟨hne3, hDir_ts⟩ := List.nodup_cons.mp hN2
      have hNotInTail : ∀ x ∈ dirEdgesOf t, x ∉ ts.flatMap dirEdgesOf := by
        intro x hx hx_tail
        simp only [dirEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hne1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx_tail))
        · exact hne2 (List.mem_cons_of_mem _ hx_tail)
        · exact hne3 hx_tail
      rcases List.mem_cons.mp hd₁ with rfl | hd₁_ts <;>
        rcases List.mem_cons.mp hd₂ with rfl | hd₂_ts
      · exact hne rfl
      · exact hNotInTail e he₁ (List.mem_flatMap.mpr ⟨d₂, hd₂_ts, he₂⟩)
      · exact hNotInTail e he₂ (List.mem_flatMap.mpr ⟨d₁, hd₁_ts, he₁⟩)
      · exact ih hNodup_ts hDir_ts d₁ hd₁_ts d₂ hd₂_ts hne e he₁ he₂

  have hNoOppArrows : ∀ (arrows : List (R3 × R3)) (v b c : R3),
      IsValidVertexFan arrows v →
      (b, c) ∈ arrows → (c, b) ∈ arrows → False := by
    rintro arrows v b c ⟨us, hUsNodup, _, ⟨hm3, hPerm⟩ | ⟨hm2, hPerm⟩⟩ hbc hcb
    · rw [hPerm.mem_iff, List.mem_map] at hbc hcb
      rcases hbc with ⟨i, _, hi_eq⟩
      rcases hcb with ⟨j, _, hj_eq⟩
      obtain ⟨hi_b, hi_c⟩ := Prod.mk.inj hi_eq
      obtain ⟨hj_c, hj_b⟩ := Prod.mk.inj hj_eq
      have hji : j.val = (i.val + 1) % us.length :=
        (hUsNodup.getElem_inj_iff).mp (hj_c.trans hi_c.symm)
      have hij : i.val = (j.val + 1) % us.length :=
        (hUsNodup.getElem_inj_iff).mp (hi_b.trans hj_b.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      by_cases hi1 : i.val + 1 < us.length <;> by_cases hj1 : j.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hi1] at hji
        rw [Nat.mod_eq_of_lt hj1] at hij
        omega
      · have hj_m : j.val + 1 = us.length := by omega
        rw [Nat.mod_eq_of_lt hi1] at hji
        rw [hj_m, Nat.mod_self] at hij
        omega
      · have hi_m : i.val + 1 = us.length := by omega
        rw [hi_m, Nat.mod_self] at hji
        rw [Nat.mod_eq_of_lt hj1] at hij
        omega
      · have hi_m : i.val + 1 = us.length := by omega
        have hj_m : j.val + 1 = us.length := by omega
        rw [hi_m, Nat.mod_self] at hji
        omega
    · rw [hPerm.mem_iff, List.mem_map] at hbc hcb
      rcases hbc with ⟨i, _, hi_eq⟩
      rcases hcb with ⟨j, _, hj_eq⟩
      obtain ⟨hi_b, hi_c⟩ := Prod.mk.inj hi_eq
      obtain ⟨hj_c, hj_b⟩ := Prod.mk.inj hj_eq
      have hji : j.val = i.val + 1 :=
        (hUsNodup.getElem_inj_iff).mp (hj_c.trans hi_c.symm)
      have hij : i.val = j.val + 1 :=
        (hUsNodup.getElem_inj_iff).mp (hi_b.trans hj_b.symm)
      omega

  have hArrow1 : ∀ a x y : R3, (a, x, y) ∈ domTris → (x, y) ∈ annLinkArrows domTris a := by
    intro a x y h
    refine List.mem_filterMap.mpr ⟨(a, x, y), h, ?_⟩
    simp
  have hArrow2 : ∀ a x y : R3, (y, a, x) ∈ domTris → a ≠ y → (x, y) ∈ annLinkArrows domTris a := by
    intro a x y h hay
    refine List.mem_filterMap.mpr ⟨(y, a, x), h, ?_⟩
    simp [hay]
  have hArrow3 : ∀ a x y : R3,
      (x, y, a) ∈ domTris → a ≠ x → a ≠ y → (x, y) ∈ annLinkArrows domTris a := by
    intro a x y h hax hay
    refine List.mem_filterMap.mpr ⟨(x, y, a), h, ?_⟩
    simp [hax, hay]

  have hMemVerts_iff : ∀ v : R3, v ∈ annSurfVerts domTris ↔
      ∃ d ∈ domTris, v ∈ ({d.1, d.2.1, d.2.2} : Set R3) := by
    intro v
    change v ∈ @List.dedup R3 (Classical.decEq R3)
      (domTris.flatMap fun t => [t.1, t.2.1, t.2.2]) ↔ _
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  have hNoPillows : ∀ d₁ ∈ domTris, ∀ d₂ ∈ domTris, d₁ ≠ d₂ →
      ¬ (({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ⊆ {d₂.1, d₂.2.1, d₂.2.2}) := by
    rintro ⟨a, b, c⟩ hd₁ ⟨p, q, r⟩ hd₂ hne hSub
    obtain ⟨hab, hbc, hca⟩ := hDist3 a b c (hSurf.2.2.1 (a, b, c) hd₁)
    have ha : a = p ∨ a = q ∨ a = r := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hSub (by simp)
    have hb : b = p ∨ b = q ∨ b = r := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hSub (by simp)
    have hc : c = p ∨ c = q ∨ c = r := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hSub (by simp)
    have ha_vert : a ∈ annSurfVerts domTris :=
      (hMemVerts_iff a).mpr ⟨(a, b, c), hd₁, by simp⟩
    have hFan_a : IsValidVertexFan (annLinkArrows domTris a) a := hSurf.2.2.2.2 a ha_vert
    have hbc_arr : (b, c) ∈ annLinkArrows domTris a := hArrow1 a b c hd₁
    have hDisjEdges := hDirDisj domTris hSurf.1 hSurf.2.1 (a, b, c) hd₁ (p, q, r) hd₂ hne
    rcases ha with hap | haq | har
    · 
      rcases hb with hbp | hbq | hbr
      · exact hab (hap.trans hbp.symm)
      · rcases hc with hcp | hcq | hcr
        · exact hca (hcp.trans hap.symm)
        · exact hbc (hbq.trans hcq.symm)
        · rw [← hap, ← hbq, ← hcr] at hne
          exact hne rfl
      · rcases hc with hcp | hcq | hcr
        · exact hca (hcp.trans hap.symm)
        · have hd₂' : (a, c, b) ∈ domTris := by rwa [← hap, ← hcq, ← hbr] at hd₂
          exact hNoOppArrows _ a b c hFan_a hbc_arr (hArrow1 a c b hd₂')
        · exact hbc (hbr.trans hcr.symm)
    · 
      rcases hb with hbp | hbq | hbr
      · rcases hc with hcp | hcq | hcr
        · exact hbc (hbp.trans hcp.symm)
        · exact hca (hcq.trans haq.symm)
        · have hd₂' : (b, a, c) ∈ domTris := by rwa [← hbp, ← haq, ← hcr] at hd₂
          exact hNoOppArrows _ a b c hFan_a hbc_arr (hArrow2 a c b hd₂' hab)
      · exact hab (haq.trans hbq.symm)
      · have hDisj' : ∀ e ∈ dirEdgesOf (a, b, c), e ∉ dirEdgesOf (p, a, b) := by
          rwa [← haq, ← hbr] at hDisjEdges
        exact hDisj' (a, b) (by simp [dirEdgesOf]) (by simp [dirEdgesOf])
    · 
      rcases hb with hbp | hbq | hbr
      · have hDisj' : ∀ e ∈ dirEdgesOf (a, b, c), e ∉ dirEdgesOf (b, q, a) := by
          rwa [← hbp, ← har] at hDisjEdges
        exact hDisj' (a, b) (by simp [dirEdgesOf]) (by simp [dirEdgesOf])
      · rcases hc with hcp | hcq | hcr
        · have hd₂' : (c, b, a) ∈ domTris := by rwa [← hcp, ← hbq, ← har] at hd₂
          exact hNoOppArrows _ a b c hFan_a hbc_arr (hArrow3 a c b hd₂' hca.symm hab)
        · exact hbc (hbq.trans hcq.symm)
        · exact hca (hcr.trans har.symm)
      · exact hab (har.trans hbr.symm)

  have hTriDisj : ∀ d₁ ∈ domTris, ∀ d₂ ∈ domTris, d₁ ≠ d₂ →
      Disjoint (surfTriOpen d₁) (annTriSet d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne
    have hHullPairSub : ∀ x y : R3, convexHull ℝ ({x, y} : Set R3) ⊆ segment ℝ x y := by
      intro x y
      refine convexHull_min ?_ (convex_segment x y)
      intro w hw
      rcases hw with hwx | hwy
      · rw [hwx]; exact left_mem_segment ℝ x y
      · rw [Set.mem_singleton_iff.mp hwy]; exact right_mem_segment ℝ x y
    rw [Set.disjoint_left]
    intro u hu_open hu_d₂
    have hu_inter : u ∈ annTriSet d₁ ∩ annTriSet d₂ := ⟨hu_open.1, hu_d₂⟩
    rw [hSurf.2.2.2.1 d₁ hd₁ d₂ hd₂] at hu_inter
    have hNotSub := hNoPillows d₁ hd₁ d₂ hd₂ hne
    by_cases hv1 : d₁.1 ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)
    · by_cases hv2 : d₁.2.1 ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)
      · have hv3 : d₁.2.2 ∉ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) := by
          intro hv3
          apply hNotSub
          intro x hx
          rcases hx with rfl | rfl | hx3
          · exact hv1
          · exact hv2
          · rwa [Set.mem_singleton_iff.mp hx3]
        have hSubPair : ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩ {d₂.1, d₂.2.1, d₂.2.2} ⊆
            {d₁.1, d₁.2.1} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | hx3
          · simp
          · simp
          · exfalso; rw [Set.mem_singleton_iff.mp hx3] at hx2; exact hv3 hx2
        have hu_seg : u ∈ segment ℝ d₁.1 d₁.2.1 :=
          hHullPairSub _ _ (convexHull_mono hSubPair hu_inter)
        exact hu_open.2 (Or.inl (Or.inl hu_seg))
      · have hSubPair : ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩ {d₂.1, d₂.2.1, d₂.2.2} ⊆
            {d₁.2.2, d₁.1} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | hx3
          · simp
          · exfalso; exact hv2 hx2
          · rw [Set.mem_singleton_iff.mp hx3]; simp
        have hu_seg : u ∈ segment ℝ d₁.2.2 d₁.1 :=
          hHullPairSub _ _ (convexHull_mono hSubPair hu_inter)
        exact hu_open.2 (Or.inr hu_seg)
    · have hSubPair : ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩ {d₂.1, d₂.2.1, d₂.2.2} ⊆
          {d₁.2.1, d₁.2.2} := by
        rintro x ⟨hx1, hx2⟩
        rcases hx1 with rfl | rfl | hx3
        · exfalso; exact hv1 hx2
        · simp
        · rw [Set.mem_singleton_iff.mp hx3]; simp
      have hu_seg : u ∈ segment ℝ d₁.2.1 d₁.2.2 :=
        hHullPairSub _ _ (convexHull_mono hSubPair hu_inter)
      exact hu_open.2 (Or.inl (Or.inr hu_seg))

  have hOpenNoVerts : ∀ d ∈ domTris, ∀ u ∈ surfTriOpen d, u ∉ annSurfVerts domTris := by
    intro d hd u hu hv
    obtain ⟨d₂, hd₂, hv_d₂⟩ := (hMemVerts_iff u).mp hv
    by_cases hdd : d₂ = d
    · subst hdd
      rcases hv_d₂ with rfl | rfl | hv3
      · exact hu.2 (Or.inl (Or.inl (left_mem_segment ℝ d₂.1 d₂.2.1)))
      · exact hu.2 (Or.inl (Or.inr (left_mem_segment ℝ d₂.2.1 d₂.2.2)))
      · rw [Set.mem_singleton_iff.mp hv3] at hu
        exact hu.2 (Or.inr (left_mem_segment ℝ d₂.2.2 d₂.1))
    · exact Set.disjoint_left.mp (hTriDisj d hd d₂ hd₂ (Ne.symm hdd))
        hu (subset_convexHull ℝ _ hv_d₂)

  
  have hListClearance : ∀ (vs : List R3) (z : R3), z ∉ vs →
      ∃ ρ_v : ℝ, 0 < ρ_v ∧ ∀ v ∈ vs, ρ_v ≤ ‖v - z‖ := by
    intro vs z
    induction vs with
    | nil =>
      intro _
      exact ⟨1, zero_lt_one, by rintro _ ⟨⟩⟩
    | cons v tl ih =>
      intro hz_not
      have hzv : z ≠ v := fun h => hz_not (h ▸ List.mem_cons_self)
      have hz_tl : z ∉ tl := fun h => hz_not (List.mem_cons_of_mem _ h)
      obtain ⟨ρ_tl, hρ_tl, hBound_tl⟩ := ih hz_tl
      have hvz_pos : 0 < ‖v - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzv.symm)
      refine ⟨min ‖v - z‖ ρ_tl, lt_min hvz_pos hρ_tl, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw_tl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hBound_tl w hw_tl)

  
  
  
  have hPunctPreconn : ∀ (u₀ : R3) (δ₁ : ℝ), 0 < δ₁ →
      IsPreconnected
        {u : R3 | (u 1 = 0 ∧ |u 0 - u₀ 0| < δ₁ ∧ |u 2 - u₀ 2| < δ₁) ∧
          u ∉ annSurfVerts domTris} := by
    intro u₀ δ₁ hδ₁
    let verts : List R3 := annSurfVerts domTris
    let U_sq : Set R3 := {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| < δ₁ ∧ |u 2 - u₀ 2| < δ₁}
    let Z : Set R3 := {u : R3 | u ∈ U_sq ∧ u ∉ verts}
    have hConv_Usq : Convex ℝ U_sq := by
      intro x hx y hy α β hα hβ hαβ
      have hBound : ∀ (xk yk c : ℝ), |xk - c| < δ₁ → |yk - c| < δ₁ →
          |(α * xk + β * yk) - c| < δ₁ := by
        intro xk yk c hxk hyk
        have hrew : (α * xk + β * yk) - c = α * (xk - c) + β * (yk - c) := by
          calc (α * xk + β * yk) - c = (α * xk + β * yk) - (α + β) * c := by rw [hαβ, one_mul]
            _ = α * (xk - c) + β * (yk - c) := by ring
        rw [hrew]
        have htri : |α * (xk - c) + β * (yk - c)| ≤ |α * (xk - c)| + |β * (yk - c)| :=
          abs_add_le _ _
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] at htri
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          subst hβ1; linarith
        · nlinarith
      exact ⟨by simp [hx.1, hy.1],
        by simpa using hBound (x 0) (y 0) (u₀ 0) hx.2.1 hy.2.1,
        by simpa using hBound (x 2) (y 2) (u₀ 2) hx.2.2 hy.2.2⟩

    intro O₁ O₂ hO₁ hO₂ hSub ⟨p, hpZ, hpO₁⟩ ⟨q, hqZ, hqO₂⟩
    by_cases hpq : p = q
    · subst hpq
      exact ⟨p, hpZ, hpO₁, hqO₂⟩
    · have hp1 : p 1 = 0 := hpZ.1.1
      have hq1 : q 1 = 0 := hqZ.1.1
      let n_perp : R3 := BraidClosure.mkR3 (-(q 2 - p 2)) 0 (q 0 - p 0)
      have hn_perp1 : n_perp 1 = 0 := by simp [n_perp, BraidClosure.mkR3]
      have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
      have hqp_sq : ‖q - p‖ ^ 2 = (q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2 := by
        have hns := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (q - p)
        rw [Fin.sum_univ_three] at hns
        have hc0 : ‖(q - p).ofLp 0‖ ^ 2 = (q 0 - p 0) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        have hc1 : ‖(q - p).ofLp 1‖ ^ 2 = 0 := by simp [hp1, hq1]
        have hc2 : ‖(q - p).ofLp 2‖ ^ 2 = (q 2 - p 2) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        linarith
      have hn_sq : ‖n_perp‖ ^ 2 = ‖q - p‖ ^ 2 := by
        have hns := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) n_perp
        rw [Fin.sum_univ_three] at hns
        have hc0 : ‖n_perp.ofLp 0‖ ^ 2 = (q 2 - p 2) ^ 2 := by
          simp [n_perp, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]; ring
        have hc1 : ‖n_perp.ofLp 1‖ ^ 2 = 0 := by simp [n_perp, BraidClosure.mkR3]
        have hc2 : ‖n_perp.ofLp 2‖ ^ 2 = (q 0 - p 0) ^ 2 := by
          simp [n_perp, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
        linarith
      have hn_pos : 0 < ‖n_perp‖ := by nlinarith [norm_nonneg n_perp, sq_pos_of_pos hqp_pos]
      have hn_ne : ‖n_perp‖ ≠ 0 := ne_of_gt hn_pos
      have hn_orth : inner ℝ n_perp (q - p) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [n_perp, BraidClosure.mkR3]
        ring

      let η_sq : ℝ := min (δ₁ - |q 0 - u₀ 0|) (δ₁ - |q 2 - u₀ 2|)
      have hη_sq : 0 < η_sq := lt_min (by linarith [hqZ.1.2.1]) (by linarith [hqZ.1.2.2])
      obtain ⟨ρ_q, hρ_q, hClear_q⟩ := hListClearance verts q hqZ.2
      let m_rad : ℝ := min η_sq ρ_q
      have hm_rad : 0 < m_rad := lt_min hη_sq hρ_q
      let r : ℝ := m_rad / (2 * ‖n_perp‖)
      have hr_pos : 0 < r := div_pos hm_rad (by linarith)
      let q_t : ℝ → R3 := fun t => q + (t * r) • n_perp

      have hqt_in_Z : ∀ t ∈ Set.Icc (0 : ℝ) 1, q_t t ∈ Z := by
        intro t ⟨ht0, ht1⟩
        have hdiff_norm : ‖q_t t - q‖ < m_rad := by
          have hsub : q_t t - q = (t * r) • n_perp := add_sub_cancel_left _ _
          rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 (le_of_lt hr_pos))]
          have hval : r * ‖n_perp‖ = m_rad / 2 := by
            dsimp only [r]; field_simp [hn_ne]
          nlinarith
        have hlt_η : ‖q_t t - q‖ < η_sq := lt_of_lt_of_le hdiff_norm (min_le_left _ _)
        have hlt_ρ : ‖q_t t - q‖ < ρ_q := lt_of_lt_of_le hdiff_norm (min_le_right _ _)
        have hc0_le : |(q_t t - q) 0| ≤ ‖q_t t - q‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (q_t t - q) 0
        have hc2_le : |(q_t t - q) 2| ≤ ‖q_t t - q‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (q_t t - q) 2
        refine ⟨⟨by simp [q_t, hq1, hn_perp1], ?_, ?_⟩, ?_⟩
        · have htri : |q_t t 0 - u₀ 0| ≤ |(q_t t - q) 0| + |q 0 - u₀ 0| := by
            simpa using abs_add_le (q_t t 0 - q 0) (q 0 - u₀ 0)
          have hη1 : η_sq ≤ δ₁ - |q 0 - u₀ 0| := min_le_left _ _
          linarith
        · have htri : |q_t t 2 - u₀ 2| ≤ |(q_t t - q) 2| + |q 2 - u₀ 2| := by
            simpa using abs_add_le (q_t t 2 - q 2) (q 2 - u₀ 2)
          have hη2 : η_sq ≤ δ₁ - |q 2 - u₀ 2| := min_le_right _ _
          linarith
        · intro hv_mem
          have hge : ρ_q ≤ ‖q_t t - q‖ := hClear_q (q_t t) hv_mem
          linarith

      have hSeg2_in_Z : ∀ t ∈ Set.Icc (0 : ℝ) 1, segment ℝ (q_t t) q ⊆ Z := by
        intro t ht w hw
        rw [segment_eq_image] at hw
        rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hEq_w : (1 - θ) • q_t t + θ • q = q_t ((1 - θ) * t) := by
          dsimp only [q_t]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        dsimp only
        rw [hEq_w]
        exact hqt_in_Z ((1 - θ) * t)
          ⟨mul_nonneg (by linarith) ht.1, by nlinarith [ht.1, ht.2]⟩

      let t_bad : R3 → ℝ := fun v =>
        inner ℝ n_perp (v - p) / (r * inner ℝ (q - p) (v - p))

      have hBadSlope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ verts,
          v ∈ segment ℝ p (q_t t) → t = t_bad v := by
        intro t ⟨ht0, ht1⟩ v hv hv_seg
        rw [segment_eq_image] at hv_seg
        rcases hv_seg with ⟨α, ⟨hα0, hα1⟩, hv_eq⟩
        have hα_ne0 : α ≠ 0 := by
          rintro rfl
          simp at hv_eq
          exact hpZ.2 (hv_eq ▸ hv)
        have hα_ne1 : α ≠ 1 := by
          rintro rfl
          simp at hv_eq
          exact (hqt_in_Z t ⟨le_of_lt ht0, le_of_lt ht1⟩).2 (hv_eq ▸ hv)
        have hα_pos : 0 < α := lt_of_le_of_ne hα0 hα_ne0.symm
        have hvp_eq : v - p = α • (q - p) + (α * t * r) • n_perp := by
          rw [← hv_eq]
          dsimp only [q_t]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hin1 : inner ℝ (q - p) (v - p) = α * ‖q - p‖ ^ 2 := by
          rw [hvp_eq, inner_add_right, inner_smul_right, inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_comm n_perp (q - p), hn_orth]
          ring
        have hin2 : inner ℝ n_perp (v - p) = α * t * r * ‖q - p‖ ^ 2 := by
          rw [hvp_eq, inner_add_right, inner_smul_right, inner_smul_right,
            hn_orth, real_inner_self_eq_norm_sq, hn_sq]
          ring
        have hden_pos : 0 < r * inner ℝ (q - p) (v - p) := by
          rw [hin1]
          exact mul_pos hr_pos (mul_pos hα_pos (sq_pos_of_pos hqp_pos))
        dsimp only [t_bad]
        rw [eq_div_iff (ne_of_gt hden_pos), hin1, hin2]
        ring

      have hExistsSlope : ∃ t_star : ℝ, 0 < t_star ∧ t_star < 1 ∧
          ∀ v ∈ verts, t_star ≠ t_bad v := by
        let _ : DecidableEq R3 := Classical.decEq R3
        let _ : DecidableEq ℝ := Classical.decEq ℝ
        let N := verts.length
        let S_bad : Finset ℝ := verts.toFinset.image t_bad
        have hS_card : S_bad.card ≤ N :=
          le_trans Finset.card_image_le (List.toFinset_card_le verts)
        let f_cand : Fin (N + 1) ↪ ℝ :=
          ⟨fun k => ((k.val : ℝ) + 1) / ((N : ℝ) + 2), by
            intro k₁ k₂ hEq
            have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
            have hne : ((N : ℝ) + 2) ≠ 0 := ne_of_gt hpos
            have h1 : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := by
              field_simp [hne] at hEq
              linarith
            have h2 : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
            exact Fin.ext (Nat.cast_injective h2)⟩
        let T_cand : Finset ℝ := Finset.univ.map f_cand
        have hT_card : T_cand.card = N + 1 := by
          rw [Finset.card_map, Finset.card_fin]
        obtain ⟨t_star, ht_mem, ht_not⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card (s := S_bad) (t := T_cand) (by omega)
        rcases Finset.mem_map.mp ht_mem with ⟨k, _, rfl⟩
        have hden_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hk_lt : (k.val : ℝ) + 1 < (N : ℝ) + 2 := by
          have hk : k.val < N + 1 := k.isLt
          have hk_cast : (k.val : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hk
          push_cast at hk_cast
          linarith
        refine ⟨((k.val : ℝ) + 1) / ((N : ℝ) + 2), div_pos (by positivity) hden_pos,
          (div_lt_one hden_pos).mpr hk_lt, ?_⟩
        intro v hv hEq
        apply ht_not
        change ((k.val : ℝ) + 1) / ((N : ℝ) + 2) ∈ S_bad
        rw [hEq]
        exact Finset.mem_image_of_mem t_bad (List.mem_toFinset.mpr hv)

      obtain ⟨t_star, ht0, ht1, hAvoidSlope⟩ := hExistsSlope
      have ht_Icc : t_star ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, le_of_lt ht1⟩
      have hSeg1_in_Z : segment ℝ p (q_t t_star) ⊆ Z := by
        intro w hw
        have hw_Usq : w ∈ U_sq := by
          have hSeg_sub := segment_eq_image ℝ p (q_t t_star) ▸ hw
          rcases hSeg_sub with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          exact hConv_Usq hpZ.1 (hqt_in_Z t_star ht_Icc).1 (by linarith) hθ0 (by ring)
        refine ⟨hw_Usq, ?_⟩
        intro hw_vert
        exact hAvoidSlope w hw_vert (hBadSlope t_star ⟨ht0, ht1⟩ w hw_vert hw)

      let C_bridge : Set R3 := segment ℝ p (q_t t_star) ∪ segment ℝ (q_t t_star) q
      have hPre_C : IsPreconnected C_bridge :=
        (convex_segment p (q_t t_star)).isPreconnected.union (q_t t_star)
          (right_mem_segment ℝ p (q_t t_star)) (left_mem_segment ℝ (q_t t_star) q)
          (convex_segment (q_t t_star) q).isPreconnected
      have hC_sub_Z : C_bridge ⊆ Z := Set.union_subset hSeg1_in_Z (hSeg2_in_Z t_star ht_Icc)
      have hp_C : p ∈ C_bridge := Or.inl (left_mem_segment ℝ p (q_t t_star))
      have hq_C : q ∈ C_bridge := Or.inr (right_mem_segment ℝ (q_t t_star) q)
      obtain ⟨w, hwC, hwO₁, hwO₂⟩ :=
        hPre_C O₁ O₂ hO₁ hO₂ (Set.Subset.trans hC_sub_Z hSub) ⟨p, hp_C, hpO₁⟩ ⟨q, hq_C, hqO₂⟩
      exact ⟨w, hC_sub_Z hwC, hwO₁, hwO₂⟩

  
  
  
  refine ⟨hComp_mid, ?_, hTriDisj, ?_⟩
  · 
    intro d hd
    obtain ⟨hd1_1, hd2_1, hd3_1⟩ := hTriVert1 d hd
    obtain ⟨_, hNe_d, hStar_d, _, _⟩ :=
      hOrderedBary d.1 d.2.1 d.2.2 hd1_1 hd2_1 hd3_1 (hSurf.2.2.1 d hd)
    exact ⟨hNe_d, hOpenNoVerts d hd, hStar_d⟩
  · 
    intro u₀ δ₁ hu₀ hδ₁ hSq_sub
    intro Z
    refine ⟨hPunctPreconn u₀ δ₁ hδ₁, ?_, ?_⟩
    · 
      have hu₀_carr : u₀ ∈ annSurfCarrier domTris := hCarrier.symm ▸ hu₀
      rcases hu₀_carr with ⟨d₀, hd₀, hu₀_d₀⟩
      obtain ⟨hd₀_1, hd₀_2, hd₀_3⟩ := hTriVert1 d₀ hd₀
      obtain ⟨_, ⟨m₀, hm₀_open⟩, hStar₀, _, _⟩ :=
        hOrderedBary d₀.1 d₀.2.1 d₀.2.2 hd₀_1 hd₀_2 hd₀_3 (hSurf.2.2.1 d₀ hd₀)
      let D_m : ℝ := ‖m₀ - u₀‖ + 1
      have hDm_pos : 0 < D_m := by dsimp [D_m]; linarith [norm_nonneg (m₀ - u₀)]
      let t_s : ℝ := min (1 / 2) (δ₁ / (2 * D_m))
      have hts_pos : 0 < t_s := lt_min (by norm_num) (div_pos hδ₁ (by linarith))
      have hts_le1 : t_s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hts_bound : t_s ≤ δ₁ / (2 * D_m) := min_le_right _ _
      let u_seed : R3 := (1 - t_s) • u₀ + t_s • m₀
      have hseed_open : u_seed ∈ surfTriOpen d₀ :=
        hStar₀ u₀ hu₀_d₀ m₀ hm₀_open t_s ⟨hts_pos, hts_le1⟩
      have hseed_1 : u_seed 1 = 0 := (hTriSubMid d₀ hd₀ hseed_open.1).2.2.2
      have hseed_norm : ‖u_seed - u₀‖ < δ₁ := by
        have hsub : u_seed - u₀ = t_s • (m₀ - u₀) := by dsimp only [u_seed]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hts_pos)]
        have hle1 : t_s * ‖m₀ - u₀‖ ≤ (δ₁ / (2 * D_m)) * D_m := by
          refine mul_le_mul hts_bound ?_ (norm_nonneg _) (le_of_lt (div_pos hδ₁ (by linarith)))
          dsimp [D_m]; linarith
        have hle2 : (δ₁ / (2 * D_m)) * D_m = δ₁ / 2 := by
          field_simp [ne_of_gt hDm_pos]
        linarith
      have hc0 : |u_seed 0 - u₀ 0| ≤ ‖u_seed - u₀‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u_seed - u₀) 0
      have hc2 : |u_seed 2 - u₀ 2| ≤ ‖u_seed - u₀‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u_seed - u₀) 2
      exact ⟨u_seed,
        ⟨⟨hseed_1, lt_of_le_of_lt hc0 hseed_norm, lt_of_le_of_lt hc2 hseed_norm⟩,
          hOpenNoVerts d₀ hd₀ u_seed hseed_open⟩,
        d₀, hd₀, hseed_open⟩

    · 
      intro z hz
      have hz1 : z 1 = 0 := hz.1.1
      
      have hClosed_tri : ∀ d ∈ domTris, IsClosed (annTriSet d) := by
        intro d hd
        obtain ⟨h1, h2, h3⟩ := hTriVert1 d hd
        exact (hOrderedBary d.1 d.2.1 d.2.2 h1 h2 h3 (hSurf.2.2.1 d hd)).1
      
      have hTriClearance : ∀ (L : List AnnTri3), (∀ d ∈ L, d ∈ domTris) →
          ∃ r_T : ℝ, 0 < r_T ∧ ∀ d ∈ L, ∀ u : R3,
            ‖u - z‖ < r_T → u ∈ annTriSet d → z ∈ annTriSet d := by
        intro L
        induction L with
        | nil =>
          intro _
          exact ⟨1, zero_lt_one, by rintro _ ⟨⟩⟩
        | cons d tl ih =>
          intro hSubL
          have hd_dom : d ∈ domTris := hSubL d List.mem_cons_self
          obtain ⟨r_tl, hr_tl, hTl⟩ := ih (fun x hx => hSubL x (List.mem_cons_of_mem _ hx))
          by_cases hzd : z ∈ annTriSet d
          · refine ⟨r_tl, hr_tl, ?_⟩
            intro d' hd' u hlt hu_d'
            rcases List.mem_cons.mp hd' with rfl | hd'_tl
            · exact hzd
            · exact hTl d' hd'_tl u hlt hu_d'
          · obtain ⟨ε_d, hε_d, hBall_d⟩ :=
              Metric.isOpen_iff.mp (hClosed_tri d hd_dom).isOpen_compl z hzd
            refine ⟨min ε_d r_tl, lt_min hε_d hr_tl, ?_⟩
            intro d' hd' u hlt hu_d'
            rcases List.mem_cons.mp hd' with rfl | hd'_tl
            · exfalso
              have hu_ball : u ∈ Metric.ball z ε_d := by
                rw [Metric.mem_ball, dist_eq_norm]
                exact lt_of_lt_of_le hlt (min_le_left _ _)
              exact hBall_d hu_ball hu_d'
            · exact hTl d' hd'_tl u (lt_of_lt_of_le hlt (min_le_right _ _)) hu_d'

      let r_sq : ℝ := min (δ₁ - |z 0 - u₀ 0|) (δ₁ - |z 2 - u₀ 2|)
      have hr_sq : 0 < r_sq := lt_min (by linarith [hz.1.2.1]) (by linarith [hz.1.2.2])
      obtain ⟨r_V, hr_V, hClear_V⟩ := hListClearance (annSurfVerts domTris) z hz.2
      obtain ⟨r_T, hr_T, hClear_T⟩ := hTriClearance domTris (fun _ h => h)
      let r₀ : ℝ := min r_sq (min r_V r_T)
      have hr₀ : 0 < r₀ := lt_min hr_sq (lt_min hr_V hr_T)

      have hBall_in_Z : ∀ u : R3, u 1 = 0 → ‖u - z‖ < r₀ →
          u ∈ Z ∧ (∀ d ∈ domTris, u ∈ annTriSet d → z ∈ annTriSet d) := by
        intro u hu1 hlt
        have hlt_sq : ‖u - z‖ < r_sq := lt_of_lt_of_le hlt (min_le_left _ _)
        have hlt_VT : ‖u - z‖ < min r_V r_T := lt_of_lt_of_le hlt (min_le_right _ _)
        have hlt_V : ‖u - z‖ < r_V := lt_of_lt_of_le hlt_VT (min_le_left _ _)
        have hlt_T : ‖u - z‖ < r_T := lt_of_lt_of_le hlt_VT (min_le_right _ _)
        have hc0_le : |(u - z) 0| ≤ ‖u - z‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u - z) 0
        have hc2_le : |(u - z) 2| ≤ ‖u - z‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u - z) 2
        refine ⟨⟨⟨hu1, ?_, ?_⟩, ?_⟩, fun d hd hu_d => hClear_T d hd u hlt_T hu_d⟩
        · have htri : |u 0 - u₀ 0| ≤ |(u - z) 0| + |z 0 - u₀ 0| := by
            simpa using abs_add_le (u 0 - z 0) (z 0 - u₀ 0)
          have hr1 : r_sq ≤ δ₁ - |z 0 - u₀ 0| := min_le_left _ _
          linarith
        · have htri : |u 2 - u₀ 2| ≤ |(u - z) 2| + |z 2 - u₀ 2| := by
            simpa using abs_add_le (u 2 - z 2) (z 2 - u₀ 2)
          have hr2 : r_sq ≤ δ₁ - |z 2 - u₀ 2| := min_le_right _ _
          linarith
        · intro hu_vert
          have hge : r_V ≤ ‖u - z‖ := hClear_V u hu_vert
          linarith

      have hz_carr : z ∈ annSurfCarrier domTris := hCarrier.symm ▸ hSq_sub hz.1
      rcases hz_carr with ⟨d₁, hd₁, hz_d₁⟩
      by_cases hz_open : z ∈ surfTriOpen d₁
      · 
        left
        obtain ⟨h1, h2, h3⟩ := hTriVert1 d₁ hd₁
        obtain ⟨_, _, _, ⟨Ω₁, hOpen_Ω₁, hEq_Ω₁⟩, _⟩ :=
          hOrderedBary d₁.1 d₁.2.1 d₁.2.2 h1 h2 h3 (hSurf.2.2.1 d₁ hd₁)
        have hz_Ω₁ : z ∈ Ω₁ := by
          rw [hEq_Ω₁] at hz_open
          exact hz_open.2
        obtain ⟨ε_Ω, hε_Ω, hBall_Ω⟩ := Metric.isOpen_iff.mp hOpen_Ω₁ z hz_Ω₁
        have hmin_pos : 0 < min r₀ ε_Ω := lt_min hr₀ hε_Ω
        let η_z : ℝ := min r₀ ε_Ω / 4
        have hη_z : 0 < η_z := div_pos hmin_pos (by norm_num)
        refine ⟨d₁, hd₁, η_z, hη_z, hz_open, ?_⟩
        intro u hu1 hlt
        have hlt_min : ‖u - z‖ < min r₀ ε_Ω := by dsimp [η_z] at hlt; linarith [hmin_pos]
        have hu_Z : u ∈ Z := (hBall_in_Z u hu1 (lt_of_lt_of_le hlt_min (min_le_left _ _))).1
        have hu_Ω₁ : u ∈ Ω₁ := by
          apply hBall_Ω
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le hlt_min (min_le_right _ _)
        refine ⟨hu_Z, ?_⟩
        rw [hEq_Ω₁]
        exact ⟨hu1, hu_Ω₁⟩

      · 
        right
        have hz_not_v1 : z ∉ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) :=
          fun h => hz.2 ((hMemVerts_iff z).mpr ⟨d₁, hd₁, h⟩)
        have hz_edges : z ∈ surfTriEdges d₁ := by
          by_contra hnot_e
          exact hz_open ⟨hz_d₁, hnot_e⟩
        have hSegToOpen : ∀ x y : R3,
            x ∈ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) →
            y ∈ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) →
            z ∈ segment ℝ x y → z ∈ openSegment ℝ x y := by
          intro x y hx hy hz_seg
          rw [segment_eq_image] at hz_seg
          rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, hEq_z⟩
          have hne0 : θ ≠ 0 := by
            rintro rfl; simp at hEq_z; exact hz_not_v1 (hEq_z ▸ hx)
          have hne1 : θ ≠ 1 := by
            rintro rfl; simp at hEq_z; exact hz_not_v1 (hEq_z ▸ hy)
          rw [openSegment_eq_image]
          exact ⟨θ, ⟨lt_of_le_of_ne hθ0 hne0.symm, lt_of_le_of_ne hθ1 hne1⟩, hEq_z⟩

        obtain ⟨hd₁_1, hd₁_2, hd₁_3⟩ := hTriVert1 d₁ hd₁
        have hNC₁ := hSurf.2.2.1 d₁ hd₁
        obtain ⟨hd₁_ne12, hd₁_ne23, hd₁_ne31⟩ := hDist3 d₁.1 d₁.2.1 d₁.2.2 hNC₁

        have hFindEdge : ∃ a ∈ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3),
            ∃ b ∈ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3),
              a ≠ b ∧ z ∈ openSegment ℝ a b ∧
              ∀ S : Set R3, S ⊆ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) →
                z ∈ convexHull ℝ S → a ∈ S ∧ b ∈ S := by
          rcases hz_edges with (hz12 | hz23) | hz31
          · have hz_op := hSegToOpen d₁.1 d₁.2.1 (by simp) (by simp) hz12
            exact ⟨d₁.1, by simp, d₁.2.1, by simp, hd₁_ne12, hz_op,
              ((hOrderedBary d₁.1 d₁.2.1 d₁.2.2 hd₁_1 hd₁_2 hd₁_3 hNC₁).2.2.2.2 z hz_op).1⟩
          · have hz_op := hSegToOpen d₁.2.1 d₁.2.2 (by simp) (by simp) hz23
            have hNC_rot : ¬ Collinear ℝ ({d₁.2.1, d₁.2.2, d₁.1} : Set R3) := by
              rwa [hSet_rot d₁.1 d₁.2.1 d₁.2.2]
            have hRet :=
              ((hOrderedBary d₁.2.1 d₁.2.2 d₁.1 hd₁_2 hd₁_3 hd₁_1 hNC_rot).2.2.2.2 z hz_op).1
            refine ⟨d₁.2.1, by simp, d₁.2.2, by simp, hd₁_ne23, hz_op, ?_⟩
            intro S hS hz_hull
            exact hRet S (by rwa [hSet_rot d₁.1 d₁.2.1 d₁.2.2]) hz_hull
          · have hz_op := hSegToOpen d₁.2.2 d₁.1 (by simp) (by simp) hz31
            have hSet_rot2 : ({d₁.2.2, d₁.1, d₁.2.1} : Set R3) = {d₁.1, d₁.2.1, d₁.2.2} :=
              (hSet_rot d₁.2.1 d₁.2.2 d₁.1).trans (hSet_rot d₁.1 d₁.2.1 d₁.2.2)
            have hNC_rot2 : ¬ Collinear ℝ ({d₁.2.2, d₁.1, d₁.2.1} : Set R3) := by
              rwa [hSet_rot2]
            have hRet :=
              ((hOrderedBary d₁.2.2 d₁.1 d₁.2.1 hd₁_3 hd₁_1 hd₁_2 hNC_rot2).2.2.2.2 z hz_op).1
            refine ⟨d₁.2.2, by simp, d₁.1, by simp, hd₁_ne31, hz_op, ?_⟩
            intro S hS hz_hull
            exact hRet S (by rwa [hSet_rot2]) hz_hull

        obtain ⟨a, ha_v1, b, hb_v1, hab, hz_openSeg, hRetain⟩ := hFindEdge
        have ha1 : a 1 = 0 := (hTriSubMid d₁ hd₁ (subset_convexHull ℝ _ ha_v1)).2.2.2
        have hb1 : b 1 = 0 := (hTriSubMid d₁ hd₁ (subset_convexHull ℝ _ hb_v1)).2.2.2

        let n_dom : R3 := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
        have hndom_1 : n_dom 1 = 0 := by simp [n_dom, BraidClosure.mkR3]
        have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
        have hndom_sq : ‖n_dom‖ ^ 2 = ‖b - a‖ ^ 2 := by
          have hn1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) n_dom
          have hn2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (b - a)
          rw [Fin.sum_univ_three] at hn1 hn2
          have hc0 : ‖n_dom.ofLp 0‖ ^ 2 = (b 2 - a 2) ^ 2 := by
            simp [n_dom, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]; ring
          have hc1 : ‖n_dom.ofLp 1‖ ^ 2 = 0 := by simp [n_dom, BraidClosure.mkR3]
          have hc2 : ‖n_dom.ofLp 2‖ ^ 2 = (b 0 - a 0) ^ 2 := by
            simp [n_dom, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
          have hd0 : ‖(b - a).ofLp 0‖ ^ 2 = (b 0 - a 0) ^ 2 := by
            simp [Real.norm_eq_abs, sq_abs]
          have hd1 : ‖(b - a).ofLp 1‖ ^ 2 = 0 := by simp [ha1, hb1]
          have hd2 : ‖(b - a).ofLp 2‖ ^ 2 = (b 2 - a 2) ^ 2 := by
            simp [Real.norm_eq_abs, sq_abs]
          linarith
        have hndom_pos : 0 < ‖n_dom‖ := by
          nlinarith [norm_nonneg n_dom, sq_pos_of_pos hba_pos]
        have hndom_ne : ‖n_dom‖ ≠ 0 := ne_of_gt hndom_pos

        
        let τ₀ : ℝ := r₀ / (2 * ‖n_dom‖)
        have hτ₀_pos : 0 < τ₀ := div_pos hr₀ (by linarith)
        let u₀_pos : R3 := z + τ₀ • n_dom
        let u₀_neg : R3 := z - τ₀ • n_dom
        have hu₀p_1 : u₀_pos 1 = 0 := by simp [u₀_pos, hz1, hndom_1]
        have hu₀n_1 : u₀_neg 1 = 0 := by simp [u₀_neg, hz1, hndom_1]
        have hu₀p_sub : u₀_pos - z = τ₀ • n_dom := add_sub_cancel_left _ _
        have hu₀n_sub : u₀_neg - z = (-τ₀) • n_dom := by dsimp [u₀_neg]; module
        have hτ_norm : τ₀ * ‖n_dom‖ = r₀ / 2 := by dsimp [τ₀]; field_simp [hndom_ne]
        have hu₀p_lt : ‖u₀_pos - z‖ < r₀ := by
          rw [hu₀p_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hτ₀_pos), hτ_norm]
          linarith
        have hu₀n_lt : ‖u₀_neg - z‖ < r₀ := by
          rw [hu₀n_sub, neg_smul, norm_neg, norm_smul,
            Real.norm_of_nonneg (le_of_lt hτ₀_pos), hτ_norm]
          linarith

        obtain ⟨hu₀p_Z, hu₀p_inc⟩ := hBall_in_Z u₀_pos hu₀p_1 hu₀p_lt
        obtain ⟨hu₀n_Z, hu₀n_inc⟩ := hBall_in_Z u₀_neg hu₀n_1 hu₀n_lt
        have hu₀p_carr : u₀_pos ∈ annSurfCarrier domTris := hCarrier.symm ▸ hSq_sub hu₀p_Z.1
        have hu₀n_carr : u₀_neg ∈ annSurfCarrier domTris := hCarrier.symm ▸ hSq_sub hu₀n_Z.1
        rcases hu₀p_carr with ⟨d_pos, hd_pos, hu₀p_dp⟩
        rcases hu₀n_carr with ⟨d_neg, hd_neg, hu₀n_dn⟩

        have hz_dp : z ∈ annTriSet d_pos := hu₀p_inc d_pos hd_pos hu₀p_dp
        have hz_dn : z ∈ annTriSet d_neg := hu₀n_inc d_neg hd_neg hu₀n_dn

        have hab_dp : a ∈ ({d_pos.1, d_pos.2.1, d_pos.2.2} : Set R3) ∧
            b ∈ ({d_pos.1, d_pos.2.1, d_pos.2.2} : Set R3) := by
          have hz_int : z ∈ annTriSet d₁ ∩ annTriSet d_pos := ⟨hz_d₁, hz_dp⟩
          rw [hSurf.2.2.2.1 d₁ hd₁ d_pos hd_pos] at hz_int
          have hboth := hRetain _ Set.inter_subset_left hz_int
          exact ⟨hboth.1.2, hboth.2.2⟩
        have hab_dn : a ∈ ({d_neg.1, d_neg.2.1, d_neg.2.2} : Set R3) ∧
            b ∈ ({d_neg.1, d_neg.2.1, d_neg.2.2} : Set R3) := by
          have hz_int : z ∈ annTriSet d₁ ∩ annTriSet d_neg := ⟨hz_d₁, hz_dn⟩
          rw [hSurf.2.2.2.1 d₁ hd₁ d_neg hd_neg] at hz_int
          have hboth := hRetain _ Set.inter_subset_left hz_int
          exact ⟨hboth.1.2, hboth.2.2⟩

        obtain ⟨hza_orth, c_pos, hc_pos_ne, hGlob_pos, r_pos, hr_pos, hLoc_pos⟩ :=
          hEdgeNormalAny d_pos hd_pos a hab_dp.1 b hab_dp.2 hab z hz_openSeg
        obtain ⟨_, c_neg, hc_neg_ne, hGlob_neg, r_neg, hr_neg, hLoc_neg⟩ :=
          hEdgeNormalAny d_neg hd_neg a hab_dn.1 b hab_dn.2 hab z hz_openSeg

        have hin_up : 0 < inner ℝ n_dom (u₀_pos - z) := by
          rw [hu₀p_sub, inner_smul_right, real_inner_self_eq_norm_sq]
          exact mul_pos hτ₀_pos (sq_pos_of_pos hndom_pos)
        have hin_un : inner ℝ n_dom (u₀_neg - z) < 0 := by
          rw [hu₀n_sub, inner_smul_right, real_inner_self_eq_norm_sq]
          nlinarith [mul_pos hτ₀_pos (sq_pos_of_pos hndom_pos)]

        have hcp_pos : 0 < inner ℝ n_dom (c_pos - z) := by
          have hge := hGlob_pos u₀_pos hu₀p_dp
          rcases lt_trichotomy (inner ℝ n_dom (c_pos - z)) 0 with hlt | hzero | hgt
          · exfalso; nlinarith
          · exact absurd hzero hc_pos_ne
          · exact hgt
        have hcn_neg : inner ℝ n_dom (c_neg - z) < 0 := by
          have hge := hGlob_neg u₀_neg hu₀n_dn
          rcases lt_trichotomy (inner ℝ n_dom (c_neg - z)) 0 with hlt | hzero | hgt
          · exact hlt
          · exact absurd hzero hc_neg_ne
          · exfalso; nlinarith

        have hne_dpn : d_pos ≠ d_neg := by
          intro hEq
          subst hEq
          have hge := hGlob_neg u₀_pos hu₀p_dp
          nlinarith

        have ha_inter : a ∈ annTriSet d_pos ∩ annTriSet d_neg :=
          ⟨subset_convexHull ℝ _ hab_dp.1, subset_convexHull ℝ _ hab_dn.1⟩
        have hb_inter : b ∈ annTriSet d_pos ∩ annTriSet d_neg :=
          ⟨subset_convexHull ℝ _ hab_dp.2, subset_convexHull ℝ _ hab_dn.2⟩
        have hSeg_sub_inter : segment ℝ a b ⊆ annTriSet d_pos ∩ annTriSet d_neg := by
          intro w hw
          rw [segment_eq_image] at hw
          rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          exact ⟨(convex_convexHull ℝ _) ha_inter.1 hb_inter.1 (by linarith) hθ0 (by ring),
            (convex_convexHull ℝ _) ha_inter.2 hb_inter.2 (by linarith) hθ0 (by ring)⟩

        have hmin_all_pos : 0 < min r₀ (min r_pos r_neg) :=
          lt_min hr₀ (lt_min hr_pos hr_neg)
        let η_z : ℝ := min r₀ (min r_pos r_neg) / 4
        have hη_z : 0 < η_z := div_pos hmin_all_pos (by norm_num)

        refine ⟨d_pos, d_neg, a, b, η_z, hd_pos, hd_neg, hne_dpn,
          hη_z, ha1, hb1, hab, ha_inter, hb_inter, hza_orth, ?_⟩
        intro u hu1 hlt
        have hlt_all : ‖u - z‖ < min r₀ (min r_pos r_neg) := by
          dsimp [η_z] at hlt; linarith [hmin_all_pos]
        have hlt_r₀ : ‖u - z‖ < r₀ := lt_of_lt_of_le hlt_all (min_le_left _ _)
        have hlt_rp : ‖u - z‖ < r_pos :=
          lt_of_lt_of_le (lt_of_lt_of_le hlt_all (min_le_right _ _)) (min_le_left _ _)
        have hlt_rn : ‖u - z‖ < r_neg :=
          lt_of_lt_of_le (lt_of_lt_of_le hlt_all (min_le_right _ _)) (min_le_right _ _)
        refine ⟨(hBall_in_Z u hu1 hlt_r₀).1, ?_, ?_, ?_⟩
        · intro hu_pos
          exact (hLoc_pos u hu1 hlt_rp).1 (mul_pos hu_pos hcp_pos)
        · intro hu_neg
          exact (hLoc_neg u hu1 hlt_rn).1 (mul_pos_of_neg_of_neg hu_neg hcn_neg)
        · intro hu_zero
          exact hSeg_sub_inter ((hLoc_pos u hu1 hlt_rp).2 hu_zero)


theorem single_tri_chart_normal_halfball_dichotomy (σ_ori : ℝ) (domTris : List AnnTri3)
    (f_ann : R3 → R3)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (y₀ : R3) (ρ : ℝ) (Ψ₀ Ψ₀_inv : R3 → R3)
    (hρ : 0 < ρ)
    (hHomeo₀ : IsPLHomeoOn (closedCube3 1) {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} Ψ₀ Ψ₀_inv)
    (hOpen₀ : Ψ₀ '' openCube3 1 = {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ})
    (hSurf₀ : {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} ∩ (f_ann '' annModelMid) =
      Ψ₀ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0})
    (d : AnnTri3) (hd : d ∈ domTris) (u_star : R3) (hu_star : u_star ∈ surfTriOpen d)
    (hfu_in : f_ann u_star ∈ Ψ₀ '' openCube3 1)
    (A_d : R3 →ᵃ[ℝ] R3) (hEq_Ad : Set.EqOn f_ann A_d (annTriSet d)) :
    let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
    let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
    let ν := σ_ori • crossR3 w₂ w₀
    ν ≠ 0 ∧
    ∃ (ε r_nbhd : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 < r_nbhd ∧
      ∀ u' ∈ surfTriOpen d, ‖u' - u_star‖ < r_nbhd →
        ∀ A'_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A'_d (annTriSet d) →
          let ν' := σ_ori • crossR3 (A'_d.linear (BraidClosure.mkR3 0 0 1))
            (A'_d.linear (BraidClosure.mkR3 1 0 0))
          ν' = ν ∧
          ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
            f_ann u' + s • ν' ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < ε * x 1} ∧
            f_ann u' - s • ν' ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ ε * x 1 < 0} :=
by
  let _ := hρ
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let w₀ : R3 := A_d.linear e₀
  let w₂ : R3 := A_d.linear e₂
  let q : R3 := crossR3 w₂ w₀
  let ν : R3 := σ_ori • q
  let a : R3 := d.1
  let b : R3 := d.2.1
  let c : R3 := d.2.2
  let p_star : R3 := f_ann u_star

  
  obtain ⟨hOri, hCarrier, hCont_f, _⟩ := hPA_f
  have hNonColl_d : ¬ Collinear ℝ ({a, b, c} : Set R3) := hOri.2.2.1 d hd
  have hTriSubMid : annTriSet d ⊆ annModelMid := by
    intro u hu
    rw [← hCarrier]
    exact ⟨d, hd, hu⟩
  have ha_tri : a ∈ annTriSet d := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
  have hb_tri : b ∈ annTriSet d := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
  have hc_tri : c ∈ annTriSet d := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
  have hu_star_tri : u_star ∈ annTriSet d := hu_star.1
  have hu_star_mid : u_star ∈ annModelMid := hTriSubMid hu_star_tri
  have ha1 : a 1 = 0 := (hTriSubMid ha_tri).2.2.2
  have hb1 : b 1 = 0 := (hTriSubMid hb_tri).2.2.2
  have hc1 : c 1 = 0 := (hTriSubMid hc_tri).2.2.2
  have hu_star_1 : u_star 1 = 0 := hu_star_mid.2.2.2

  have hPlane_decomp : ∀ v : R3, v 1 = 0 → v = (v 0) • e₀ + (v 2) • e₂ := by
    intro v hv1
    ext i
    fin_cases i
    · change v 0 = ((v 0) • e₀ + (v 2) • e₂) 0
      simp [e₀, e₂, BraidClosure.mkR3]
    · change v 1 = ((v 0) • e₀ + (v 2) • e₂) 1
      simp [e₀, e₂, BraidClosure.mkR3, hv1]
    · change v 2 = ((v 0) • e₀ + (v 2) • e₂) 2
      simp [e₀, e₂, BraidClosure.mkR3]

  have hAff_sub : ∀ (B : R3 →ᵃ[ℝ] R3) (x y : R3), B x - B y = B.linear (x - y) := by
    intro B x y
    have h := B.linear_apply_vsub x y
    simpa only [vsub_eq_sub] using h.symm

  have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hClosed_ann : IsClosed shellPieceAnn :=
    ((isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)).inter
      ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))
  have hClosed_mid : IsClosed annModelMid :=
    hClosed_ann.inter
      ((isClosed_le continuous_const hCont_dist).inter
        ((isClosed_le hCont_dist continuous_const).inter
          (isClosed_eq (hCont_coord 1) continuous_const)))
  have hComp_mid : IsCompact annModelMid := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed_mid ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdist_le : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 1 / 2 := hu.1.1.2
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hdist_le
    have h2 : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hdist_le
    have hm : max (|u 0|) (|u 1|) ≤ 5 / 2 := by linarith [(abs_le.mp h1).2]
    have hu0 : |u 0| ≤ 5 / 2 := le_trans (le_max_left _ _) hm
    have hu1 : |u 1| ≤ 5 / 2 := le_trans (le_max_right _ _) hm
    have hsq0 : |u 0| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 0)]
    have hsq1 : |u 1| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 1)]
    have hsq2 : |u 2| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 2)]
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have hc0 : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hc1 : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have hc2 : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg u]

  
  let Δ_d : ℝ := (b 0 - a 0) * (c 2 - a 2) - (b 2 - a 2) * (c 0 - a 0)
  have hΔ_ne : Δ_d ≠ 0 := by
    intro hΔ0
    by_cases hba : b = a
    · have hset : ({a, b, c} : Set R3) = {a, c} := by
        ext x; simp [hba]
      exact hNonColl_d (hset ▸ collinear_pair ℝ a c)
    · by_cases hb0 : b 0 - a 0 = 0
      · have hb2 : b 2 - a 2 ≠ 0 := by
          intro hb20
          apply hba
          ext i
          fin_cases i
          · change b 0 = a 0; linarith
          · change b 1 = a 1; rw [hb1, ha1]
          · change b 2 = a 2; linarith
        have hc0 : c 0 - a 0 = 0 := by
          have hmul : (b 2 - a 2) * (c 0 - a 0) = 0 := by
            dsimp only [Δ_d] at hΔ0
            rw [hb0, zero_mul, zero_sub, neg_eq_zero] at hΔ0
            exact hΔ0
          exact (mul_eq_zero.mp hmul).resolve_left hb2
        let t : ℝ := (c 2 - a 2) / (b 2 - a 2)
        have hc_eq : c = a + t • (b - a) := by
          ext i
          fin_cases i
          · change c 0 = (a + t • (b - a)) 0
            simp
            rw [hb0, mul_zero, add_zero]
            linarith
          · change c 1 = (a + t • (b - a)) 1
            simp [ha1, hb1, hc1]
          · change c 2 = (a + t • (b - a)) 2
            simp [t]
            rw [div_mul_cancel₀ _ hb2]
            ring
        apply hNonColl_d
        rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))]
        refine ⟨b - a, ?_⟩
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · refine ⟨t, ?_⟩
          rw [hc_eq, vadd_eq_add, add_comm]
      · let t : ℝ := (c 0 - a 0) / (b 0 - a 0)
        have hc_eq : c = a + t • (b - a) := by
          ext i
          fin_cases i
          · change c 0 = (a + t • (b - a)) 0
            simp [t]
            rw [div_mul_cancel₀ _ hb0]
            ring
          · change c 1 = (a + t • (b - a)) 1
            simp [ha1, hb1, hc1]
          · change c 2 = (a + t • (b - a)) 2
            simp [t]
            dsimp only [Δ_d] at hΔ0
            field_simp [hb0]
            linarith
        apply hNonColl_d
        rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))]
        refine ⟨b - a, ?_⟩
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · refine ⟨t, ?_⟩
          rw [hc_eq, vadd_eq_add, add_comm]

  let lam_b : R3 → ℝ := fun u =>
    ((u 0 - a 0) * (c 2 - a 2) - (u 2 - a 2) * (c 0 - a 0)) / Δ_d
  let lam_c : R3 → ℝ := fun u =>
    ((b 0 - a 0) * (u 2 - a 2) - (b 2 - a 2) * (u 0 - a 0)) / Δ_d
  let lam_a : R3 → ℝ := fun u => 1 - lam_b u - lam_c u
  let Ω_d : Set R3 := {u : R3 | 0 < lam_a u ∧ 0 < lam_b u ∧ 0 < lam_c u}

  have hCont_lamb : Continuous lam_b :=
    ((((hCont_coord 0).sub continuous_const).mul continuous_const).sub
      (((hCont_coord 2).sub continuous_const).mul continuous_const)).div_const Δ_d
  have hCont_lamc : Continuous lam_c :=
    ((continuous_const.mul ((hCont_coord 2).sub continuous_const)).sub
      (continuous_const.mul ((hCont_coord 0).sub continuous_const))).div_const Δ_d
  have hCont_lama : Continuous lam_a :=
    (continuous_const.sub hCont_lamb).sub hCont_lamc
  have hOpen_Ωd : IsOpen Ω_d :=
    (isOpen_lt continuous_const hCont_lama).inter
      ((isOpen_lt continuous_const hCont_lamb).inter
        (isOpen_lt continuous_const hCont_lamc))

  have hlb_mul : ∀ u : R3,
      lam_b u * Δ_d = (u 0 - a 0) * (c 2 - a 2) - (u 2 - a 2) * (c 0 - a 0) :=
    fun u => div_mul_cancel₀ _ hΔ_ne
  have hlc_mul : ∀ u : R3,
      lam_c u * Δ_d = (b 0 - a 0) * (u 2 - a 2) - (b 2 - a 2) * (u 0 - a 0) :=
    fun u => div_mul_cancel₀ _ hΔ_ne

  have hBary_recon : ∀ u : R3, u 1 = 0 → lam_a u • a + lam_b u • b + lam_c u • c = u := by
    intro u hu1
    ext i
    fin_cases i
    · change (lam_a u • a + lam_b u • b + lam_c u • c) 0 = u 0
      simp
      refine mul_right_cancel₀ hΔ_ne ?_
      calc (lam_a u * a.ofLp 0 + lam_b u * b.ofLp 0 + lam_c u * c.ofLp 0) * Δ_d
          = a.ofLp 0 * Δ_d + (lam_b u * Δ_d) * (b.ofLp 0 - a.ofLp 0) +
              (lam_c u * Δ_d) * (c.ofLp 0 - a.ofLp 0) := by
            dsimp only [lam_a]; ring
        _ = u.ofLp 0 * Δ_d := by
            rw [hlb_mul u, hlc_mul u]
            dsimp only [Δ_d]
            ring
    · change (lam_a u • a + lam_b u • b + lam_c u • c) 1 = u 1
      simp [ha1, hb1, hc1, hu1]
    · change (lam_a u • a + lam_b u • b + lam_c u • c) 2 = u 2
      simp
      refine mul_right_cancel₀ hΔ_ne ?_
      calc (lam_a u * a.ofLp 2 + lam_b u * b.ofLp 2 + lam_c u * c.ofLp 2) * Δ_d
          = a.ofLp 2 * Δ_d + (lam_b u * Δ_d) * (b.ofLp 2 - a.ofLp 2) +
              (lam_c u * Δ_d) * (c.ofLp 2 - a.ofLp 2) := by
            dsimp only [lam_a]; ring
        _ = u.ofLp 2 * Δ_d := by
            rw [hlb_mul u, hlc_mul u]
            dsimp only [Δ_d]
            ring

  have hBary_uniq : ∀ (u : R3) (wa wb wc : ℝ),
      wa + wb + wc = 1 → wa • a + wb • b + wc • c = u →
      lam_a u = wa ∧ lam_b u = wb ∧ lam_c u = wc := by
    intro u wa wb wc hsum hu_eq
    have hwa_eq : wa = 1 - wb - wc := by linarith
    have hu0 : u 0 = a 0 + wb * (b 0 - a 0) + wc * (c 0 - a 0) := by
      have h0 : (wa • a + wb • b + wc • c) 0 = u 0 := congrArg (fun x : R3 => x 0) hu_eq
      simp [hwa_eq] at h0
      linarith
    have hu2 : u 2 = a 2 + wb * (b 2 - a 2) + wc * (c 2 - a 2) := by
      have h2 : (wa • a + wb • b + wc • c) 2 = u 2 := congrArg (fun x : R3 => x 2) hu_eq
      simp [hwa_eq] at h2
      linarith
    have hlb : lam_b u = wb := by
      dsimp only [lam_b]
      rw [div_eq_iff hΔ_ne, hu0, hu2]
      dsimp only [Δ_d]
      ring
    have hlc : lam_c u = wc := by
      dsimp only [lam_c]
      rw [div_eq_iff hΔ_ne, hu0, hu2]
      dsimp only [Δ_d]
      ring
    have hla : lam_a u = wa := by
      dsimp only [lam_a]
      rw [hlb, hlc, hwa_eq]
    exact ⟨hla, hlb, hlc⟩

  let H3 : Set R3 :=
    {u : R3 | ∃ wa wb wc : ℝ, 0 ≤ wa ∧ 0 ≤ wb ∧ 0 ≤ wc ∧
      wa + wb + wc = 1 ∧ wa • a + wb • b + wc • c = u}
  have hHull3_eq : annTriSet d = H3 := by
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ ?_
      · intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp [a]⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp [b]⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp [c]⟩
      · rintro x ⟨wa1, wb1, wc1, hwa1, hwb1, hwc1, hsum1, rfl⟩
          y ⟨wa2, wb2, wc2, hwa2, hwb2, hwc2, hsum2, rfl⟩ α β hα hβ hαβ
        refine ⟨α * wa1 + β * wa2, α * wb1 + β * wb2, α * wc1 + β * wc2,
          by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
        · calc (α * wa1 + β * wa2) + (α * wb1 + β * wb2) + (α * wc1 + β * wc2)
              = α * (wa1 + wb1 + wc1) + β * (wa2 + wb2 + wc2) := by ring
            _ = α * 1 + β * 1 := by rw [hsum1, hsum2]
            _ = 1 := by linarith
        · module
    · rintro u ⟨wa, wb, wc, hwa, hwb, hwc, hsum, rfl⟩
      have hConv_tri : Convex ℝ (annTriSet d) := convex_convexHull ℝ ({a, b, c} : Set R3)
      rcases eq_or_lt_of_le (add_nonneg hwb hwc) with hs0 | hs_pos
      · have hwb0 : wb = 0 := by linarith
        have hwc0 : wc = 0 := by linarith
        have hwa1 : wa = 1 := by linarith
        rw [hwa1, hwb0, hwc0]
        simpa using ha_tri
      · let s : ℝ := wb + wc
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let q_bc : R3 := (wb / s) • b + (wc / s) • c
        have hq_bc : q_bc ∈ annTriSet d :=
          hConv_tri hb_tri hc_tri (div_nonneg hwb (le_of_lt hs_pos))
            (div_nonneg hwc (le_of_lt hs_pos))
            (by dsimp only [s]; rw [← add_div, div_self hs_ne])
        have hu_comb : wa • a + wb • b + wc • c = wa • a + s • q_bc := by
          dsimp only [q_bc]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
            mul_div_cancel₀ _ hs_ne, ← add_assoc]
        rw [hu_comb]
        exact hConv_tri ha_tri hq_bc hwa (le_of_lt hs_pos) (by dsimp only [s]; linarith)

  have hu_star_Ω : u_star ∈ Ω_d := by
    have hu_H3 : u_star ∈ H3 := hHull3_eq ▸ hu_star_tri
    rcases hu_H3 with ⟨wa, wb, wc, hwa, hwb, hwc, hsum, hu_eq⟩
    obtain ⟨hla, hlb, hlc⟩ := hBary_uniq u_star wa wb wc hsum hu_eq
    have hla_nonneg : 0 ≤ lam_a u_star := hla ▸ hwa
    have hlb_nonneg : 0 ≤ lam_b u_star := hlb ▸ hwb
    have hlc_nonneg : 0 ≤ lam_c u_star := hlc ▸ hwc
    have hsum_lam : lam_a u_star + lam_b u_star + lam_c u_star = 1 := by
      dsimp only [lam_a]; ring
    have hrec_star := hBary_recon u_star hu_star_1
    refine ⟨?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hla_nonneg with ha0 | ha_pos
      · exfalso
        apply hu_star.2
        refine Or.inl (Or.inr ?_)
        rw [segment_eq_image]
        refine ⟨lam_c u_star, ⟨hlc_nonneg, by linarith⟩, ?_⟩
        have hb_eq : lam_b u_star = 1 - lam_c u_star := by linarith
        calc (1 - lam_c u_star) • b + lam_c u_star • c
            = lam_a u_star • a + lam_b u_star • b + lam_c u_star • c := by
              rw [← ha0, ← hb_eq]; simp
          _ = u_star := hrec_star
      · exact ha_pos
    · rcases eq_or_lt_of_le hlb_nonneg with hb0 | hb_pos
      · exfalso
        apply hu_star.2
        refine Or.inr ?_
        rw [segment_eq_image]
        refine ⟨lam_a u_star, ⟨hla_nonneg, by linarith⟩, ?_⟩
        have hc_eq : lam_c u_star = 1 - lam_a u_star := by linarith
        calc (1 - lam_a u_star) • c + lam_a u_star • a
            = lam_a u_star • a + lam_b u_star • b + lam_c u_star • c := by
              rw [← hb0, ← hc_eq]; module
          _ = u_star := hrec_star
      · exact hb_pos
    · rcases eq_or_lt_of_le hlc_nonneg with hc0 | hc_pos
      · exfalso
        apply hu_star.2
        refine Or.inl (Or.inl ?_)
        rw [segment_eq_image]
        refine ⟨lam_b u_star, ⟨hlb_nonneg, by linarith⟩, ?_⟩
        have ha_eq : lam_a u_star = 1 - lam_b u_star := by linarith
        calc (1 - lam_b u_star) • a + lam_b u_star • b
            = lam_a u_star • a + lam_b u_star • b + lam_c u_star • c := by
              rw [← hc0, ← ha_eq]; simp
          _ = u_star := hrec_star
      · exact hc_pos

  have hΩ_to_open : ∀ u : R3, u 1 = 0 → u ∈ Ω_d → u ∈ surfTriOpen d := by
    intro u hu1 ⟨hla, hlb, hlc⟩
    have hu_tri : u ∈ annTriSet d := by
      rw [hHull3_eq]
      exact ⟨lam_a u, lam_b u, lam_c u, le_of_lt hla, le_of_lt hlb, le_of_lt hlc,
        by dsimp only [lam_a]; ring, hBary_recon u hu1⟩
    refine ⟨hu_tri, ?_⟩
    rintro ((hab | hbc) | hca)
    · rw [segment_eq_image] at hab
      rcases hab with ⟨θ, _, hθ_eq⟩
      have huniq := hBary_uniq u (1 - θ) θ 0 (by ring) (by simpa using hθ_eq)
      linarith [huniq.2.2]
    · rw [segment_eq_image] at hbc
      rcases hbc with ⟨θ, _, hθ_eq⟩
      have huniq := hBary_uniq u 0 (1 - θ) θ (by ring) (by simpa using hθ_eq)
      linarith [huniq.1]
    · rw [segment_eq_image] at hca
      rcases hca with ⟨θ, _, hθ_eq⟩
      have huniq := hBary_uniq u θ 0 (1 - θ) (by ring) (by
        calc θ • a + (0 : ℝ) • b + (1 - θ) • c = (1 - θ) • c + θ • a := by module
          _ = u := hθ_eq)
      linarith [huniq.2.1]

  
  have hCramer_lin : ∀ B : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann B (annTriSet d) →
      B.linear e₀ =
        Δ_d⁻¹ • ((c 2 - a 2) • (f_ann b - f_ann a) - (b 2 - a 2) • (f_ann c - f_ann a)) ∧
      B.linear e₂ =
        Δ_d⁻¹ • (-(c 0 - a 0) • (f_ann b - f_ann a) + (b 0 - a 0) • (f_ann c - f_ann a)) := by
    intro B hEqB
    have hBa : B a = f_ann a := (hEqB ha_tri).symm
    have hBb : B b = f_ann b := (hEqB hb_tri).symm
    have hBc : B c = f_ann c := (hEqB hc_tri).symm
    have hfb_fa : f_ann b - f_ann a = (b 0 - a 0) • B.linear e₀ + (b 2 - a 2) • B.linear e₂ := by
      calc f_ann b - f_ann a = B b - B a := by rw [hBb, hBa]
        _ = B.linear (b - a) := hAff_sub B b a
        _ = B.linear (((b - a) 0) • e₀ + ((b - a) 2) • e₂) := by
            rw [← hPlane_decomp (b - a) (by simp [hb1, ha1])]
        _ = (b 0 - a 0) • B.linear e₀ + (b 2 - a 2) • B.linear e₂ := by
            rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
            simp
    have hfc_fa : f_ann c - f_ann a = (c 0 - a 0) • B.linear e₀ + (c 2 - a 2) • B.linear e₂ := by
      calc f_ann c - f_ann a = B c - B a := by rw [hBc, hBa]
        _ = B.linear (c - a) := hAff_sub B c a
        _ = B.linear (((c - a) 0) • e₀ + ((c - a) 2) • e₂) := by
            rw [← hPlane_decomp (c - a) (by simp [hc1, ha1])]
        _ = (c 0 - a 0) • B.linear e₀ + (c 2 - a 2) • B.linear e₂ := by
            rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
            simp
    have hElim0 : Δ_d • B.linear e₀ =
        (c 2 - a 2) • (f_ann b - f_ann a) - (b 2 - a 2) • (f_ann c - f_ann a) := by
      rw [hfb_fa, hfc_fa]
      dsimp only [Δ_d]
      module
    have hElim2 : Δ_d • B.linear e₂ =
        -(c 0 - a 0) • (f_ann b - f_ann a) + (b 0 - a 0) • (f_ann c - f_ann a) := by
      rw [hfb_fa, hfc_fa]
      dsimp only [Δ_d]
      module
    refine ⟨?_, ?_⟩
    · calc B.linear e₀ = (Δ_d⁻¹ * Δ_d) • B.linear e₀ := by
            rw [inv_mul_cancel₀ hΔ_ne, one_smul]
        _ = Δ_d⁻¹ • (Δ_d • B.linear e₀) := (smul_smul _ _ _).symm
        _ = Δ_d⁻¹ • ((c 2 - a 2) • (f_ann b - f_ann a) - (b 2 - a 2) • (f_ann c - f_ann a)) := by
            rw [hElim0]
    · calc B.linear e₂ = (Δ_d⁻¹ * Δ_d) • B.linear e₂ := by
            rw [inv_mul_cancel₀ hΔ_ne, one_smul]
        _ = Δ_d⁻¹ • (Δ_d • B.linear e₂) := (smul_smul _ _ _).symm
        _ = Δ_d⁻¹ • (-(c 0 - a 0) • (f_ann b - f_ann a) + (b 0 - a 0) • (f_ann c - f_ann a)) := by
            rw [hElim2]

  
  obtain ⟨η₀, hη₀, hBall_Ωd⟩ := Metric.isOpen_iff.mp hOpen_Ωd u_star hu_star_Ω
  have hLin_inj_plane : ∀ v : R3, v 1 = 0 → v ≠ 0 → A_d.linear v ≠ 0 := by
    intro v hv1 hv_ne hAv0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let τ : ℝ := η₀ / (2 * (‖v‖ + 1))
    have hτ_pos : 0 < τ := div_pos hη₀ (by linarith)
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
    let u_p : R3 := u_star + τ • v
    have hup_1 : u_p 1 = 0 := by simp [u_p, hu_star_1, hv1]
    have hup_ball : u_p ∈ Metric.ball u_star η₀ := by
      rw [Metric.mem_ball, dist_eq_norm, show u_p - u_star = τ • v from add_sub_cancel_left _ _,
        norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
      have hle1 : τ * ‖v‖ ≤ τ * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hτ_pos)
      have hle2 : τ * (‖v‖ + 1) = η₀ / 2 := by
        dsimp only [τ]
        field_simp [show ‖v‖ + 1 ≠ 0 by linarith]
      linarith
    have hup_open : u_p ∈ surfTriOpen d := hΩ_to_open u_p hup_1 (hBall_Ωd hup_ball)
    have hup_tri : u_p ∈ annTriSet d := hup_open.1
    have hup_mid : u_p ∈ annModelMid := hTriSubMid hup_tri
    have hf_eq : f_ann u_p = f_ann u_star := by
      rw [hEq_Ad hup_tri, hEq_Ad hu_star_tri, ← sub_eq_zero, hAff_sub A_d u_p u_star,
        show u_p - u_star = τ • v from add_sub_cancel_left _ _, LinearMap.map_smul, hAv0,
        smul_zero]
    have hup_eq : u_p = u_star := hInj_f hup_mid hu_star_mid hf_eq
    have hτv_zero : τ • v = 0 := by
      calc τ • v = u_p - u_star := (add_sub_cancel_left _ _).symm
        _ = 0 := by rw [hup_eq, sub_self]
    exact smul_ne_zero hτ_ne hv_ne hτv_zero

  have he₀_1 : e₀ 1 = 0 := by simp [e₀, BraidClosure.mkR3]
  have he₂_1 : e₂ 1 = 0 := by simp [e₂, BraidClosure.mkR3]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hc0 : e₀ 0 = 0 := by rw [h0]; simp
    simp [e₀, BraidClosure.mkR3] at hc0
  have hw₀_ne : w₀ ≠ 0 := hLin_inj_plane e₀ he₀_1 he₀_ne
  have hw₀_sq_pos : 0 < inner ℝ w₀ w₀ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw₀_ne)

  have hBacCab : crossR3 w₀ q = (inner ℝ w₀ w₀) • w₂ - (inner ℝ w₂ w₀) • w₀ := by
    simp only [q, hInner3]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hq_ne : q ≠ 0 := by
    intro hq0
    let v : R3 := (inner ℝ w₀ w₀) • e₂ - (inner ℝ w₂ w₀) • e₀
    have hv1 : v 1 = 0 := by simp [v, he₀_1, he₂_1]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv2 : v 2 = 0 := by rw [hv0]; simp
      have hv2_eq : v 2 = inner ℝ w₀ w₀ := by simp [v, e₀, e₂, BraidClosure.mkR3]
      linarith
    have hAv0 : A_d.linear v = 0 := by
      calc A_d.linear v = (inner ℝ w₀ w₀) • w₂ - (inner ℝ w₂ w₀) • w₀ := by
            dsimp only [v, w₀, w₂]
            rw [map_sub, LinearMap.map_smul, LinearMap.map_smul]
        _ = crossR3 w₀ q := hBacCab.symm
        _ = crossR3 w₀ 0 := by rw [hq0]
        _ = 0 := by
            ext i
            fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
    exact hLin_inj_plane v hv1 hv_ne hAv0

  have hσ_ne : σ_ori ≠ 0 := by
    rcases hσ_ori with rfl | rfl <;> norm_num
  have hν_ne : ν ≠ 0 := smul_ne_zero hσ_ne hq_ne
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν_ne
  have hν_norm_ne : ‖ν‖ ≠ 0 := ne_of_gt hν_pos

  
  let D_norm : ℝ := inner ℝ q q
  have hD_pos : 0 < D_norm := by
    dsimp only [D_norm]
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hq_ne)
  have hD_ne : D_norm ≠ 0 := ne_of_gt hD_pos

  have hq_w0 : inner ℝ q w₀ = 0 := by
    rw [hInner3]
    simp [q, crossR3, BraidClosure.mkR3]
    ring
  have hq_w2 : inner ℝ q w₂ = 0 := by
    rw [hInner3]
    simp [q, crossR3, BraidClosure.mkR3]
    ring
  have hν_w0 : inner ℝ ν w₀ = 0 := by
    dsimp only [ν]
    rw [real_inner_comm, inner_smul_right, real_inner_comm, hq_w0, mul_zero]
  have hν_w2 : inner ℝ ν w₂ = 0 := by
    dsimp only [ν]
    rw [real_inner_comm, inner_smul_right, real_inner_comm, hq_w2, mul_zero]

  have hBC : ∀ z : R3,
      D_norm • z =
        (inner ℝ w₀ w₀ * inner ℝ w₂ z - inner ℝ w₂ w₀ * inner ℝ w₀ z) • w₂ +
        (inner ℝ w₂ w₂ * inner ℝ w₀ z - inner ℝ w₂ w₀ * inner ℝ w₂ z) • w₀ +
        (inner ℝ q z) • q := by
    intro z
    simp only [D_norm, q, hInner3]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  let α₀ : R3 → ℝ := fun z =>
    (inner ℝ w₂ w₂ * inner ℝ w₀ z - inner ℝ w₂ w₀ * inner ℝ w₂ z) / D_norm
  let α₂ : R3 → ℝ := fun z =>
    (inner ℝ w₀ w₀ * inner ℝ w₂ z - inner ℝ w₂ w₀ * inner ℝ w₀ z) / D_norm
  let u_d : R3 → R3 := fun y => u_star + α₀ (y - p_star) • e₀ + α₂ (y - p_star) • e₂

  have hCont_inner : ∀ w : R3, Continuous (fun z : R3 => inner ℝ w z) := by
    intro w
    have hEq : (fun z : R3 => inner ℝ w z) =
        fun z : R3 => w 0 * z 0 + w 1 * z 1 + w 2 * z 2 := by
      ext z; exact hInner3 w z
    rw [hEq]
    exact ((continuous_const.mul (hCont_coord 0)).add
      (continuous_const.mul (hCont_coord 1))).add
      (continuous_const.mul (hCont_coord 2))
  have hCont_α₀ : Continuous α₀ :=
    ((continuous_const.mul (hCont_inner w₀)).sub
      (continuous_const.mul (hCont_inner w₂))).div_const D_norm
  have hCont_α₂ : Continuous α₂ :=
    ((continuous_const.mul (hCont_inner w₂)).sub
      (continuous_const.mul (hCont_inner w₀))).div_const D_norm
  have hCont_ud : Continuous u_d :=
    (continuous_const.add
      ((hCont_α₀.comp (continuous_id.sub continuous_const)).smul continuous_const)).add
      ((hCont_α₂.comp (continuous_id.sub continuous_const)).smul continuous_const)

  have hud_1 : ∀ y : R3, (u_d y) 1 = 0 := by
    intro y
    simp [u_d, hu_star_1, he₀_1, he₂_1]
  have hud_pstar : u_d p_star = u_star := by
    dsimp only [u_d, α₀, α₂]
    simp
  have hAd_pstar : A_d u_star = p_star := (hEq_Ad hu_star_tri).symm

  have hud_sec : ∀ y : R3, inner ℝ ν (y - p_star) = 0 → A_d (u_d y) = y := by
    intro y h_orth
    have hq_orth : inner ℝ q (y - p_star) = 0 := by
      dsimp only [ν] at h_orth
      rw [real_inner_comm, inner_smul_right, real_inner_comm] at h_orth
      exact (mul_eq_zero.mp h_orth).resolve_left hσ_ne
    have h_bc := hBC (y - p_star)
    rw [hq_orth, zero_smul, add_zero] at h_bc
    have hy_sub : y - p_star = α₀ (y - p_star) • w₀ + α₂ (y - p_star) • w₂ := by
      calc y - p_star = (D_norm⁻¹ * D_norm) • (y - p_star) := by
            rw [inv_mul_cancel₀ hD_ne, one_smul]
        _ = D_norm⁻¹ • (D_norm • (y - p_star)) := (smul_smul _ _ _).symm
        _ = D_norm⁻¹ • ((inner ℝ w₀ w₀ * inner ℝ w₂ (y - p_star) -
              inner ℝ w₂ w₀ * inner ℝ w₀ (y - p_star)) • w₂ +
            (inner ℝ w₂ w₂ * inner ℝ w₀ (y - p_star) -
              inner ℝ w₂ w₀ * inner ℝ w₂ (y - p_star)) • w₀) := by rw [h_bc]
        _ = α₀ (y - p_star) • w₀ + α₂ (y - p_star) • w₂ := by
            dsimp only [α₀, α₂]
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul, add_comm]
    have h_diff : A_d (u_d y) - A_d u_star = y - p_star := by
      have hud_sub : u_d y - u_star = α₀ (y - p_star) • e₀ + α₂ (y - p_star) • e₂ := by
        dsimp only [u_d]; module
      calc A_d (u_d y) - A_d u_star
          = A_d.linear (u_d y - u_star) := hAff_sub A_d (u_d y) u_star
        _ = A_d.linear (α₀ (y - p_star) • e₀ + α₂ (y - p_star) • e₂) := by rw [hud_sub]
        _ = α₀ (y - p_star) • w₀ + α₂ (y - p_star) • w₂ := by
            dsimp only [w₀, w₂]
            rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
        _ = y - p_star := hy_sub.symm
    rw [hAd_pstar] at h_diff
    calc A_d (u_d y) = (A_d (u_d y) - p_star) + p_star := (sub_add_cancel _ _).symm
      _ = (y - p_star) + p_star := by rw [h_diff]
      _ = y := sub_add_cancel _ _

  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}
  let O_U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
  let S_surf : Set R3 := f_ann '' annModelMid
  have hOpen_OU : IsOpen O_U := by
    have hEq : O_U = ⋂ i : Fin 3, {y : R3 | |y i - y₀ i| < ρ} := by
      ext y; simp [O_U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
  have hp_star_OU : p_star ∈ O_U := by
    change f_ann u_star ∈ {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
    rwa [← hOpen₀]

  let K_comp : Set R3 := annModelMid \ Ω_d
  have hClosed_fK : IsClosed (f_ann '' K_comp) :=
    ((hComp_mid.diff hOpen_Ωd).image_of_continuousOn (hCont_f.mono Set.sdiff_subset)).isClosed
  have hp_star_not_fK : p_star ∉ f_ann '' K_comp := by
    rintro ⟨u, ⟨hu_mid, hu_not_Ω⟩, hfu_eq⟩
    have hu_eq : u = u_star := hInj_f hu_mid hu_star_mid hfu_eq
    exact hu_not_Ω (hu_eq ▸ hu_star_Ω)

  let W_good : Set R3 := (O_U ∩ (f_ann '' K_comp)ᶜ) ∩ (u_d ⁻¹' Ω_d)
  have hOpen_Wgood : IsOpen W_good :=
    (hOpen_OU.inter hClosed_fK.isOpen_compl).inter (hOpen_Ωd.preimage hCont_ud)
  have hp_star_Wgood : p_star ∈ W_good := by
    refine ⟨⟨hp_star_OU, hp_star_not_fK⟩, ?_⟩
    change u_d p_star ∈ Ω_d
    rwa [hud_pstar]
  obtain ⟨r_star, hr_star, hBall_Wgood⟩ :=
    Metric.isOpen_iff.mp hOpen_Wgood p_star hp_star_Wgood

  let B_star : Set R3 := Metric.ball p_star r_star
  have hSlice_Bstar : ∀ y ∈ B_star, y ∈ S_surf ↔ inner ℝ ν (y - p_star) = 0 := by
    intro y hyB
    have hyW := hBall_Wgood hyB
    constructor
    · rintro ⟨u, hu_mid, rfl⟩
      have hu_Ω : u ∈ Ω_d := by
        by_contra hu_not_Ω
        exact hyW.1.2 ⟨u, ⟨hu_mid, hu_not_Ω⟩, rfl⟩
      have hu_tri : u ∈ annTriSet d := (hΩ_to_open u hu_mid.2.2.2 hu_Ω).1
      have hy_diff : f_ann u - p_star = (u 0 - u_star 0) • w₀ + (u 2 - u_star 2) • w₂ := by
        calc f_ann u - p_star = A_d u - A_d u_star := by
              rw [hEq_Ad hu_tri, hAd_pstar]
          _ = A_d.linear (u - u_star) := hAff_sub A_d u u_star
          _ = A_d.linear (((u - u_star) 0) • e₀ + ((u - u_star) 2) • e₂) := by
              rw [← hPlane_decomp (u - u_star) (by simp [hu_mid.2.2.2, hu_star_1])]
          _ = (u 0 - u_star 0) • w₀ + (u 2 - u_star 2) • w₂ := by
              dsimp only [w₀, w₂]
              rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
              simp
      rw [hy_diff, inner_add_right, inner_smul_right, inner_smul_right, hν_w0, hν_w2]
      ring
    · intro h_orth
      have hud_open : u_d y ∈ surfTriOpen d := hΩ_to_open (u_d y) (hud_1 y) hyW.2
      have hud_tri : u_d y ∈ annTriSet d := hud_open.1
      exact ⟨u_d y, hTriSubMid hud_tri, (hEq_Ad hud_tri).trans (hud_sec y h_orth)⟩

  
  let φ : R3 → ℝ := fun y => (Ψ₀_inv y) 1
  have hOU_sub_U : O_U ⊆ U := fun _ hy i => le_of_lt (hy i)
  have hOpenSubClosedCube : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)
  have hInv_mem_open : ∀ y ∈ O_U, Ψ₀_inv y ∈ openCube3 1 := by
    intro y hy
    have hy_img : y ∈ Ψ₀ '' openCube3 1 := hOpen₀.symm ▸ hy
    rcases hy_img with ⟨x, hx, rfl⟩
    rw [hHomeo₀.2.2.2.2.1 x (hOpenSubClosedCube hx)]
    exact hx
  have hRight_OU : ∀ y ∈ O_U, Ψ₀ (Ψ₀_inv y) = y :=
    fun y hy => hHomeo₀.2.2.2.2.2 y (hOU_sub_U hy)
  have hPhi_zero_iff : ∀ y ∈ O_U, φ y = 0 ↔ y ∈ S_surf := by
    intro y hy
    constructor
    · intro hφ0
      have hx_open : Ψ₀_inv y ∈ openCube3 1 := hInv_mem_open y hy
      have hy_slice : y ∈ Ψ₀ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} :=
        ⟨Ψ₀_inv y, ⟨hOpenSubClosedCube hx_open, hφ0⟩, hRight_OU y hy⟩
      rw [← hSurf₀] at hy_slice
      exact hy_slice.2
    · intro hy_surf
      have hy_inter : y ∈ U ∩ S_surf := ⟨hOU_sub_U hy, hy_surf⟩
      rw [hSurf₀] at hy_inter
      rcases hy_inter with ⟨x, ⟨hx_cl, hx1⟩, rfl⟩
      dsimp only [φ]
      rw [hHomeo₀.2.2.2.2.1 x hx_cl, hx1]

  have hPos_iff : ∀ (ε : ℝ) (y : R3),
      y ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < ε * x 1} ↔ (y ∈ O_U ∧ 0 < ε * φ y) := by
    intro ε y
    constructor
    · rintro ⟨x, ⟨hx_open, hx_pos⟩, rfl⟩
      have hy_OU : Ψ₀ x ∈ O_U := by
        change Ψ₀ x ∈ {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
        rw [← hOpen₀]
        exact ⟨x, hx_open, rfl⟩
      refine ⟨hy_OU, ?_⟩
      dsimp only [φ]
      rw [hHomeo₀.2.2.2.2.1 x (hOpenSubClosedCube hx_open)]
      exact hx_pos
    · rintro ⟨hy_OU, hφ_pos⟩
      exact ⟨Ψ₀_inv y, ⟨hInv_mem_open y hy_OU, hφ_pos⟩, hRight_OU y hy_OU⟩

  have hNeg_iff : ∀ (ε : ℝ) (y : R3),
      y ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ ε * x 1 < 0} ↔ (y ∈ O_U ∧ ε * φ y < 0) := by
    intro ε y
    constructor
    · rintro ⟨x, ⟨hx_open, hx_neg⟩, rfl⟩
      have hy_OU : Ψ₀ x ∈ O_U := by
        change Ψ₀ x ∈ {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
        rw [← hOpen₀]
        exact ⟨x, hx_open, rfl⟩
      refine ⟨hy_OU, ?_⟩
      dsimp only [φ]
      rw [hHomeo₀.2.2.2.2.1 x (hOpenSubClosedCube hx_open)]
      exact hx_neg
    · rintro ⟨hy_OU, hφ_neg⟩
      exact ⟨Ψ₀_inv y, ⟨hInv_mem_open y hy_OU, hφ_neg⟩, hRight_OU y hy_OU⟩

  have hCont_φ : ContinuousOn φ O_U :=
    (hCont_coord 1).comp_continuousOn (hHomeo₀.2.1.1.mono hOU_sub_U)
  let V_pos : Set R3 := O_U ∩ φ ⁻¹' Set.Ioi 0
  let V_neg : Set R3 := O_U ∩ φ ⁻¹' Set.Iio 0
  have hOpen_Vp : IsOpen V_pos := hCont_φ.isOpen_inter_preimage hOpen_OU isOpen_Ioi
  have hOpen_Vn : IsOpen V_neg := hCont_φ.isOpen_inter_preimage hOpen_OU isOpen_Iio
  have hDisj_V : Disjoint V_pos V_neg := by
    rw [Set.disjoint_left]
    intro y hyp hyn
    have h1 : 0 < φ y := hyp.2
    have h2 : φ y < 0 := hyn.2
    linarith

  let B_plus : Set R3 := {y : R3 | y ∈ B_star ∧ 0 < inner ℝ ν (y - p_star)}
  let B_minus : Set R3 := {y : R3 | y ∈ B_star ∧ inner ℝ ν (y - p_star) < 0}

  have hConv_Bp : Convex ℝ B_plus := by
    intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
    refine ⟨convex_ball p_star r_star hy₁.1 hy₂.1 hα hβ hαβ, ?_⟩
    have hsub : (α • y₁ + β • y₂) - p_star = α • (y₁ - p_star) + β • (y₂ - p_star) := by
      have hmod : (α • y₁ + β • y₂) - (α + β) • p_star = α • (y₁ - p_star) + β • (y₂ - p_star) := by
        module
      rwa [hαβ, one_smul] at hmod
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; simp [hy₂.2]
    · nlinarith [hy₁.2, hy₂.2]

  have hConv_Bm : Convex ℝ B_minus := by
    intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
    refine ⟨convex_ball p_star r_star hy₁.1 hy₂.1 hα hβ hαβ, ?_⟩
    have hsub : (α • y₁ + β • y₂) - p_star = α • (y₁ - p_star) + β • (y₂ - p_star) := by
      have hmod : (α • y₁ + β • y₂) - (α + β) • p_star = α • (y₁ - p_star) + β • (y₂ - p_star) := by
        module
      rwa [hαβ, one_smul] at hmod
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; simp [hy₂.2]
    · nlinarith [hy₁.2, hy₂.2]

  let s_seed : ℝ := r_star / (2 * ‖ν‖)
  have hs_seed_pos : 0 < s_seed := div_pos hr_star (by linarith)
  let y_seed_p : R3 := p_star + s_seed • ν
  let y_seed_m : R3 := p_star - s_seed • ν
  have hy_seed_p : y_seed_p ∈ B_plus := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show y_seed_p - p_star = s_seed • ν from add_sub_cancel_left _ _,
        norm_smul, Real.norm_of_nonneg (le_of_lt hs_seed_pos)]
      have hval : s_seed * ‖ν‖ = r_star / 2 := by
        dsimp only [s_seed]; field_simp [hν_norm_ne]
      linarith
    · rw [show y_seed_p - p_star = s_seed • ν from add_sub_cancel_left _ _,
        inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_pos hs_seed_pos (sq_pos_of_pos hν_pos)

  have hy_seed_m : y_seed_m ∈ B_minus := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show y_seed_m - p_star = -(s_seed • ν) by dsimp only [y_seed_m]; module,
        norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_seed_pos)]
      have hval : s_seed * ‖ν‖ = r_star / 2 := by
        dsimp only [s_seed]; field_simp [hν_norm_ne]
      linarith
    · rw [show y_seed_m - p_star = -(s_seed • ν) by dsimp only [y_seed_m]; module,
        inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [mul_pos hs_seed_pos (sq_pos_of_pos hν_pos)]

  have hBp_union : B_plus ⊆ V_pos ∪ V_neg := by
    intro y hy
    have hy_OU : y ∈ O_U := (hBall_Wgood hy.1).1.1
    have hy_not_surf : y ∉ S_surf := fun hs =>
      ne_of_gt hy.2 ((hSlice_Bstar y hy.1).mp hs)
    have hφ_ne : φ y ≠ 0 := fun h0 => hy_not_surf ((hPhi_zero_iff y hy_OU).mp h0)
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · exact Or.inr ⟨hy_OU, hlt⟩
    · exact Or.inl ⟨hy_OU, hgt⟩

  have hBm_union : B_minus ⊆ V_pos ∪ V_neg := by
    intro y hy
    have hy_OU : y ∈ O_U := (hBall_Wgood hy.1).1.1
    have hy_not_surf : y ∉ S_surf := fun hs =>
      ne_of_lt hy.2 ((hSlice_Bstar y hy.1).mp hs)
    have hφ_ne : φ y ≠ 0 := fun h0 => hy_not_surf ((hPhi_zero_iff y hy_OU).mp h0)
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · exact Or.inr ⟨hy_OU, hlt⟩
    · exact Or.inl ⟨hy_OU, hgt⟩

  have hEx_Bp : ∃ ε_p : ℝ, (ε_p = 1 ∨ ε_p = -1) ∧ ∀ y ∈ B_plus, 0 < ε_p * φ y := by
    rcases hBp_union hy_seed_p with hvp | hvn
    · have hSub := hConv_Bp.isPreconnected.subset_left_of_subset_union
        hOpen_Vp hOpen_Vn hDisj_V hBp_union ⟨y_seed_p, hy_seed_p, hvp⟩
      refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
      have hpos : 0 < φ y := (hSub hy).2
      linarith
    · have hSub := hConv_Bp.isPreconnected.subset_right_of_subset_union
        hOpen_Vp hOpen_Vn hDisj_V hBp_union ⟨y_seed_p, hy_seed_p, hvn⟩
      refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
      have hneg : φ y < 0 := (hSub hy).2
      linarith

  have hEx_Bm : ∃ ε_m : ℝ, (ε_m = 1 ∨ ε_m = -1) ∧ ∀ y ∈ B_minus, 0 < ε_m * φ y := by
    rcases hBm_union hy_seed_m with hvp | hvn
    · have hSub := hConv_Bm.isPreconnected.subset_left_of_subset_union
        hOpen_Vp hOpen_Vn hDisj_V hBm_union ⟨y_seed_m, hy_seed_m, hvp⟩
      refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
      have hpos : 0 < φ y := (hSub hy).2
      linarith
    · have hSub := hConv_Bm.isPreconnected.subset_right_of_subset_union
        hOpen_Vp hOpen_Vn hDisj_V hBm_union ⟨y_seed_m, hy_seed_m, hvn⟩
      refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
      have hneg : φ y < 0 := (hSub hy).2
      linarith

  obtain ⟨ε_p, hε_p, hSign_Bp⟩ := hEx_Bp
  obtain ⟨ε_m, hε_m, hSign_Bm⟩ := hEx_Bm

  
  have hε_ne_same : ε_m ≠ ε_p := by
    intro hSame
    let x_star : R3 := Ψ₀_inv p_star
    have hx_star_open : x_star ∈ openCube3 1 := hInv_mem_open p_star hp_star_OU
    have hx_star_cl : x_star ∈ closedCube3 1 := hOpenSubClosedCube hx_star_open
    have hΨ_xstar : Ψ₀ x_star = p_star := hRight_OU p_star hp_star_OU
    have hp_star_surf : p_star ∈ S_surf := ⟨u_star, hu_star_mid, rfl⟩
    have hx_star_1 : x_star 1 = 0 := (hPhi_zero_iff p_star hp_star_OU).mpr hp_star_surf

    obtain ⟨δ_ψ, hδ_ψ, hCont_ψ⟩ :=
      Metric.continuousOn_iff.mp hHomeo₀.1.1 x_star hx_star_cl r_star hr_star
    let t : ℝ := min (1 / 2) (δ_ψ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_δ : t ≤ δ_ψ / 2 := min_le_right _ _
    have hεp_abs : |ε_p| = 1 := by rcases hε_p with rfl | rfl <;> norm_num
    have hεp_sq : ε_p * ε_p = 1 := by rcases hε_p with rfl | rfl <;> norm_num
    have hεp_ne : ε_p ≠ 0 := by rcases hε_p with rfl | rfl <;> norm_num

    let x_t : R3 := x_star - (t * ε_p) • e₁
    have hxt_open : x_t ∈ openCube3 1 := by
      intro i
      fin_cases i
      · change |x_t 0| < 1
        have hc : x_t 0 = x_star 0 := by simp [x_t, e₁, BraidClosure.mkR3]
        rw [hc]
        exact hx_star_open 0
      · change |x_t 1| < 1
        have hc : x_t 1 = -(t * ε_p) := by simp [x_t, hx_star_1, e₁, BraidClosure.mkR3]
        rw [hc, abs_neg, abs_mul, abs_of_pos ht_pos, hεp_abs, mul_one]
        linarith
      · change |x_t 2| < 1
        have hc : x_t 2 = x_star 2 := by simp [x_t, e₁, BraidClosure.mkR3]
        rw [hc]
        exact hx_star_open 2

    have he₁_norm_sq : ‖e₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₁, Fin.sum_univ_three]
      simp [e₁, BraidClosure.mkR3]
    have he₁_norm : ‖e₁‖ = 1 := by nlinarith [norm_nonneg e₁, he₁_norm_sq]
    have hdist_xt : dist x_t x_star < δ_ψ := by
      rw [dist_eq_norm, show x_t - x_star = -((t * ε_p) • e₁) by dsimp only [x_t]; module,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, hεp_abs,
        he₁_norm, mul_one, mul_one]
      linarith

    let y_t : R3 := Ψ₀ x_t
    have hyt_Bstar : y_t ∈ B_star := by
      dsimp only [B_star, y_t]
      rw [← hΨ_xstar]
      exact hCont_ψ x_t (hOpenSubClosedCube hxt_open) hdist_xt
    have hyt_OU : y_t ∈ O_U := by
      change Ψ₀ x_t ∈ {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
      rw [← hOpen₀]
      exact ⟨x_t, hxt_open, rfl⟩
    have hφ_yt : φ y_t = -(t * ε_p) := by
      dsimp only [φ, y_t]
      rw [hHomeo₀.2.2.2.2.1 x_t (hOpenSubClosedCube hxt_open)]
      simp [x_t, hx_star_1, e₁, BraidClosure.mkR3]
    have hφ_yt_ne : φ y_t ≠ 0 := by
      rw [hφ_yt, neg_ne_zero]
      exact mul_ne_zero (ne_of_gt ht_pos) hεp_ne
    have hyt_not_surf : y_t ∉ S_surf := fun hs =>
      hφ_yt_ne ((hPhi_zero_iff y_t hyt_OU).mpr hs)
    have horth_ne : inner ℝ ν (y_t - p_star) ≠ 0 := fun h0 =>
      hyt_not_surf ((hSlice_Bstar y_t hyt_Bstar).mpr h0)
    have hpos_prod : 0 < ε_p * φ y_t := by
      rcases lt_or_gt_of_ne horth_ne with hlt | hgt
      · have hm := hSign_Bm y_t ⟨hyt_Bstar, hlt⟩
        rwa [hSame] at hm
      · exact hSign_Bp y_t ⟨hyt_Bstar, hgt⟩
    have hneg_prod : ε_p * φ y_t = -t := by
      rw [hφ_yt]
      calc ε_p * -(t * ε_p) = -(t * (ε_p * ε_p)) := by ring
        _ = -t := by rw [hεp_sq, mul_one]
    linarith

  have hε_opp : ε_m = -ε_p := by
    rcases hε_p with rfl | rfl <;> rcases hε_m with rfl | rfl
    · exact absurd rfl hε_ne_same
    · norm_num
    · norm_num
    · exact absurd rfl hε_ne_same

  
  dsimp only
  refine ⟨hν_ne, ε_p, r_star / (2 * (‖w₀‖ + ‖w₂‖ + 1)), hε_p, ?_, ?_⟩
  · exact div_pos hr_star (by linarith [norm_nonneg w₀, norm_nonneg w₂])
  · intro u' hu'_open hu'_lt A'_d hEq'_d
    have hC_Ad := hCramer_lin A_d hEq_Ad
    have hC_A'd := hCramer_lin A'_d hEq'_d
    have hw₀_eq : A'_d.linear e₀ = w₀ := hC_A'd.1.trans hC_Ad.1.symm
    have hw₂_eq : A'_d.linear e₂ = w₂ := hC_A'd.2.trans hC_Ad.2.symm
    have hν'_eq : σ_ori • crossR3 (A'_d.linear e₂) (A'_d.linear e₀) = ν := by
      dsimp only [e₀, e₂, w₀, w₂, q, ν] at hw₀_eq hw₂_eq ⊢
      rw [hw₀_eq, hw₂_eq]
    refine ⟨hν'_eq, r_star / (4 * ‖ν‖), div_pos hr_star (by linarith), ?_⟩
    intro s hs
    rcases hs with ⟨hs_pos, hs_lt⟩

    have hu'_tri : u' ∈ annTriSet d := hu'_open.1
    have hu'_mid : u' ∈ annModelMid := hTriSubMid hu'_tri
    have hu'_1 : u' 1 = 0 := hu'_mid.2.2.2
    have hfu'_diff : f_ann u' - p_star =
        (u' 0 - u_star 0) • w₀ + (u' 2 - u_star 2) • w₂ := by
      calc f_ann u' - p_star = A_d u' - A_d u_star := by
            rw [hEq_Ad hu'_tri, hAd_pstar]
        _ = A_d.linear (u' - u_star) := hAff_sub A_d u' u_star
        _ = A_d.linear (((u' - u_star) 0) • e₀ + ((u' - u_star) 2) • e₂) := by
            rw [← hPlane_decomp (u' - u_star) (by simp [hu'_1, hu_star_1])]
        _ = (u' 0 - u_star 0) • w₀ + (u' 2 - u_star 2) • w₂ := by
            dsimp only [w₀, w₂]
            rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
            simp

    have hc0_le : |u' 0 - u_star 0| ≤ ‖u' - u_star‖ := by
      have h := PiLp.norm_apply_le (u' - u_star) 0
      have hsub : (u' - u_star).ofLp 0 = u' 0 - u_star 0 := by simp
      rwa [Real.norm_eq_abs, hsub] at h
    have hc2_le : |u' 2 - u_star 2| ≤ ‖u' - u_star‖ := by
      have h := PiLp.norm_apply_le (u' - u_star) 2
      have hsub : (u' - u_star).ofLp 2 = u' 2 - u_star 2 := by simp
      rwa [Real.norm_eq_abs, hsub] at h
    have hfu'_norm : ‖f_ann u' - p_star‖ ≤ r_star / 2 := by
      rw [hfu'_diff]
      have htri : ‖(u' 0 - u_star 0) • w₀ + (u' 2 - u_star 2) • w₂‖ ≤
          |u' 0 - u_star 0| * ‖w₀‖ + |u' 2 - u_star 2| * ‖w₂‖ := by
        calc ‖(u' 0 - u_star 0) • w₀ + (u' 2 - u_star 2) • w₂‖
            ≤ ‖(u' 0 - u_star 0) • w₀‖ + ‖(u' 2 - u_star 2) • w₂‖ := norm_add_le _ _
          _ = |u' 0 - u_star 0| * ‖w₀‖ + |u' 2 - u_star 2| * ‖w₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hle1 : |u' 0 - u_star 0| * ‖w₀‖ + |u' 2 - u_star 2| * ‖w₂‖ ≤
          ‖u' - u_star‖ * (‖w₀‖ + ‖w₂‖ + 1) := by
        have hm0 : |u' 0 - u_star 0| * ‖w₀‖ ≤ ‖u' - u_star‖ * ‖w₀‖ :=
          mul_le_mul_of_nonneg_right hc0_le (norm_nonneg w₀)
        have hm2 : |u' 2 - u_star 2| * ‖w₂‖ ≤ ‖u' - u_star‖ * ‖w₂‖ :=
          mul_le_mul_of_nonneg_right hc2_le (norm_nonneg w₂)
        nlinarith [norm_nonneg (u' - u_star)]
      have hW_pos : 0 < ‖w₀‖ + ‖w₂‖ + 1 := by linarith [norm_nonneg w₀, norm_nonneg w₂]
      have hle2 : ‖u' - u_star‖ * (‖w₀‖ + ‖w₂‖ + 1) ≤
          (r_star / (2 * (‖w₀‖ + ‖w₂‖ + 1))) * (‖w₀‖ + ‖w₂‖ + 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt hu'_lt) (le_of_lt hW_pos)
      have hval : (r_star / (2 * (‖w₀‖ + ‖w₂‖ + 1))) * (‖w₀‖ + ‖w₂‖ + 1) = r_star / 2 := by
        field_simp [ne_of_gt hW_pos]
      linarith

    have hfu'_orth : inner ℝ ν (f_ann u' - p_star) = 0 := by
      rw [hfu'_diff, inner_add_right, inner_smul_right, inner_smul_right, hν_w0, hν_w2]
      ring
    have hs_norm : s * ‖ν‖ < r_star / 4 := by
      have hlt := mul_lt_mul_of_pos_right hs_lt hν_pos
      have hval : (r_star / (4 * ‖ν‖)) * ‖ν‖ = r_star / 4 := by
        field_simp [hν_norm_ne]
      linarith

    rw [hν'_eq]
    refine ⟨?_, ?_⟩
    · have hyp_Bstar : f_ann u' + s • ν ∈ B_star := by
        rw [Metric.mem_ball, dist_eq_norm,
          show (f_ann u' + s • ν) - p_star = (f_ann u' - p_star) + s • ν by abel]
        have htri : ‖(f_ann u' - p_star) + s • ν‖ ≤ ‖f_ann u' - p_star‖ + s * ‖ν‖ := by
          calc ‖(f_ann u' - p_star) + s • ν‖
              ≤ ‖f_ann u' - p_star‖ + ‖s • ν‖ := norm_add_le _ _
            _ = ‖f_ann u' - p_star‖ + s * ‖ν‖ := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        linarith
      have hyp_in : 0 < inner ℝ ν ((f_ann u' + s • ν) - p_star) := by
        rw [show (f_ann u' + s • ν) - p_star = (f_ann u' - p_star) + s • ν by abel,
          inner_add_right, hfu'_orth, zero_add, inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_pos hs_pos (sq_pos_of_pos hν_pos)
      have hyp_OU : f_ann u' + s • ν ∈ O_U := (hBall_Wgood hyp_Bstar).1.1
      exact (hPos_iff ε_p (f_ann u' + s • ν)).mpr
        ⟨hyp_OU, hSign_Bp (f_ann u' + s • ν) ⟨hyp_Bstar, hyp_in⟩⟩
    · have hym_Bstar : f_ann u' - s • ν ∈ B_star := by
        rw [Metric.mem_ball, dist_eq_norm,
          show (f_ann u' - s • ν) - p_star = (f_ann u' - p_star) - s • ν by abel]
        have htri : ‖(f_ann u' - p_star) - s • ν‖ ≤ ‖f_ann u' - p_star‖ + s * ‖ν‖ := by
          calc ‖(f_ann u' - p_star) - s • ν‖
              ≤ ‖f_ann u' - p_star‖ + ‖s • ν‖ := norm_sub_le _ _
            _ = ‖f_ann u' - p_star‖ + s * ‖ν‖ := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        linarith
      have hym_in : inner ℝ ν ((f_ann u' - s • ν) - p_star) < 0 := by
        rw [show (f_ann u' - s • ν) - p_star = (f_ann u' - p_star) - s • ν by abel,
          inner_sub_right, hfu'_orth, zero_sub, inner_smul_right, real_inner_self_eq_norm_sq]
        linarith [mul_pos hs_pos (sq_pos_of_pos hν_pos)]
      have hym_OU : f_ann u' - s • ν ∈ O_U := (hBall_Wgood hym_Bstar).1.1
      have hsign_m := hSign_Bm (f_ann u' - s • ν) ⟨hym_Bstar, hym_in⟩
      rw [hε_opp, neg_mul] at hsign_m
      exact (hNeg_iff ε_p (f_ann u' - s • ν)).mpr ⟨hym_OU, by linarith⟩


theorem dihedral_crease_perpendicular_wedge_bridge (σ_ori : ℝ) (a b z : R3)
    (A_pos A_neg : R3 →ᵃ[ℝ] R3) (η₀ r_z : ℝ)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (ha1 : a 1 = 0) (hb1 : b 1 = 0) (hz1 : z 1 = 0) (hab : a ≠ b)
    (hza_orth : inner ℝ (BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)) (z - a) = 0)
    (hEq_a : A_pos a = A_neg a)
    (hEq_b : A_pos b = A_neg b)
    (hν_pos : σ_ori • crossR3 (A_pos.linear (BraidClosure.mkR3 0 0 1))
      (A_pos.linear (BraidClosure.mkR3 1 0 0)) ≠ 0)
    (hν_neg : σ_ori • crossR3 (A_neg.linear (BraidClosure.mkR3 0 0 1))
      (A_neg.linear (BraidClosure.mkR3 1 0 0)) ≠ 0)
    (hη₀ : 0 < η₀) (hr_z : 0 < r_z)
    (hDisj_half : ∀ u_p u_m : R3,
      let n_dom := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
      u_p 1 = 0 → ‖u_p - z‖ < η₀ → 0 < inner ℝ n_dom (u_p - z) →
      u_m 1 = 0 → ‖u_m - z‖ < η₀ → inner ℝ n_dom (u_m - z) < 0 →
      A_pos u_p ≠ A_neg u_m) :
    let n_dom := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
    let ν_pos := σ_ori • crossR3 (A_pos.linear (BraidClosure.mkR3 0 0 1))
      (A_pos.linear (BraidClosure.mkR3 1 0 0))
    let ν_neg := σ_ori • crossR3 (A_neg.linear (BraidClosure.mkR3 0 0 1))
      (A_neg.linear (BraidClosure.mkR3 1 0 0))
    ∃ u_p u_m : R3,
      u_p 1 = 0 ∧ ‖u_p - z‖ < η₀ ∧ 0 < inner ℝ n_dom (u_p - z) ∧
      u_m 1 = 0 ∧ ‖u_m - z‖ < η₀ ∧ inner ℝ n_dom (u_m - z) < 0 ∧
      ∀ (δ_pos δ_neg : ℝ), 0 < δ_pos → 0 < δ_neg →
        ∃ s_pos ∈ Set.Ioo (0 : ℝ) δ_pos,
        ∃ s_neg ∈ Set.Ioo (0 : ℝ) δ_neg,
        ∃ P_wedge : Set R3,
          IsPreconnected P_wedge ∧
          P_wedge ⊆ Metric.ball (A_pos z) r_z ∧
          A_pos u_p + s_pos • ν_pos ∈ P_wedge ∧
          A_neg u_m + s_neg • ν_neg ∈ P_wedge ∧
          Disjoint P_wedge (A_pos '' {u : R3 | u 1 = 0 ∧ 0 ≤ inner ℝ n_dom (u - z)}) ∧
          Disjoint P_wedge (A_neg '' {u : R3 | u 1 = 0 ∧ inner ℝ n_dom (u - z) ≤ 0}) :=
by
  dsimp only
  
  have hMk0 : ∀ x y w : ℝ, (BraidClosure.mkR3 x y w) 0 = x :=
    fun x y w => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y w : ℝ, (BraidClosure.mkR3 x y w) 1 = y :=
    fun x y w => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y w : ℝ, (BraidClosure.mkR3 x y w) 2 = w :=
    fun x y w => by simp [BraidClosure.mkR3]
  have hInner_eq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = _
    ring
  have hNormSq_eq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    rw [← real_inner_self_eq_norm_sq u, hInner_eq]
    ring
  have hAff_sub : ∀ (A : R3 →ᵃ[ℝ] R3) (x y : R3), A x - A y = A.linear (x - y) := by
    intro A x y
    simpa only [vsub_eq_sub] using (A.linear_apply_vsub x y).symm
  have hAff_add : ∀ (A : R3 →ᵃ[ℝ] R3) (p v : R3), A (p + v) = A p + A.linear v := by
    intro A p v
    have h := hAff_sub A (p + v) p
    rw [add_sub_cancel_left] at h
    exact sub_eq_iff_eq_add'.mp h
  have hCross_orth_left : ∀ x y : R3, inner ℝ (crossR3 x y) x = 0 := by
    intro x y
    rw [hInner_eq]
    simp only [crossR3, hMk0, hMk1, hMk2]
    ring
  have hCross_orth_right : ∀ x y : R3, inner ℝ (crossR3 x y) y = 0 := by
    intro x y
    rw [hInner_eq]
    simp only [crossR3, hMk0, hMk1, hMk2]
    ring
  have hCross_norm_sq : ∀ x y : R3, ‖crossR3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2 := by
    intro x y
    rw [hNormSq_eq, hNormSq_eq, hNormSq_eq, hInner_eq]
    simp only [crossR3, hMk0, hMk1, hMk2]
    ring
  have hCross_double_right : ∀ x y : R3,
      crossR3 (crossR3 x y) y = inner ℝ x y • y - (‖y‖ ^ 2) • x := by
    intro x y
    rw [hInner_eq, hNormSq_eq]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hBinetCauchy : ∀ x y v : R3,
      (‖crossR3 x y‖ ^ 2) • v =
        (‖y‖ ^ 2 * inner ℝ x v - inner ℝ x y * inner ℝ y v) • x +
        (‖x‖ ^ 2 * inner ℝ y v - inner ℝ x y * inner ℝ x v) • y +
        inner ℝ (crossR3 x y) v • crossR3 x y := by
    intro x y v
    rw [hNormSq_eq (crossR3 x y), hNormSq_eq x, hNormSq_eq y,
      hInner_eq x v, hInner_eq x y, hInner_eq y v, hInner_eq (crossR3 x y) v]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_smul : ∀ (c₁ c₂ : ℝ) (x y : R3),
      crossR3 (c₁ • x) (c₂ • y) = (c₁ * c₂) • crossR3 x y := by
    intro c₁ c₂ x y
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_add_left : ∀ x₁ x₂ y : R3,
      crossR3 (x₁ + x₂) y = crossR3 x₁ y + crossR3 x₂ y := by
    intro x₁ x₂ y
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_shear_pos : ∀ (x y : R3) (c : ℝ), crossR3 (x - c • y) y = crossR3 x y := by
    intro x y c
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_shear_neg : ∀ (x y : R3) (c : ℝ), crossR3 (-x - c • y) y = -crossR3 x y := by
    intro x y c
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_rot : ∀ (w₀ w₂ : R3) (t₀ t₂ : ℝ),
      crossR3 (-(t₂ • w₀) + t₀ • w₂) (t₀ • w₀ + t₂ • w₂) = (t₀ ^ 2 + t₂ ^ 2) • crossR3 w₂ w₀ := by
    intro w₀ w₂ t₀ t₂
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hσ_sq : σ_ori * σ_ori = 1 := by rcases hσ_ori with rfl | rfl <;> norm_num

  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let n_dom : R3 := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
  let t_dom : R3 := b - a
  let ν_pos : R3 := σ_ori • crossR3 (A_pos.linear e₂) (A_pos.linear e₀)
  let ν_neg : R3 := σ_ori • crossR3 (A_neg.linear e₂) (A_neg.linear e₀)
  obtain ⟨D_dom, hD_dom_def⟩ : ∃ d : ℝ, d = (b 0 - a 0) ^ 2 + (b 2 - a 2) ^ 2 := ⟨_, rfl⟩
  have ht1 : t_dom 1 = 0 := by simp [t_dom, ha1, hb1]
  have hn1 : n_dom 1 = 0 := by simp [n_dom, hMk1]
  have ht_norm_sq : ‖t_dom‖ ^ 2 = D_dom := by
    rw [hNormSq_eq, hD_dom_def]
    simp [t_dom, ha1, hb1]
  have hn_norm_sq : ‖n_dom‖ ^ 2 = D_dom := by
    rw [hNormSq_eq, hD_dom_def]
    simp only [n_dom, hMk0, hMk1, hMk2]
    ring
  have hnt_orth : inner ℝ n_dom t_dom = 0 := by
    rw [hInner_eq]
    simp [n_dom, t_dom, BraidClosure.mkR3]
    ring
  have ht_ne : t_dom ≠ 0 := sub_ne_zero.mpr hab.symm
  have ht_norm_pos : 0 < ‖t_dom‖ := norm_pos_iff.mpr ht_ne
  have hD_pos : 0 < D_dom := by rw [← ht_norm_sq]; positivity
  have hD_ne : D_dom ≠ 0 := ne_of_gt hD_pos
  have hPlanar_poly : ∀ w : R3, w 1 = 0 →
      D_dom • w = inner ℝ n_dom w • n_dom + inner ℝ t_dom w • t_dom := by
    intro w hw1
    rw [hD_dom_def, hInner_eq n_dom w, hInner_eq t_dom w]
    ext i
    fin_cases i <;> simp [n_dom, t_dom, BraidClosure.mkR3, hw1, ha1, hb1] <;> ring
  have hPlanar_decomp : ∀ w : R3, w 1 = 0 →
      w = (inner ℝ n_dom w / D_dom) • n_dom + (inner ℝ t_dom w / D_dom) • t_dom := by
    intro w hw1
    have h := congrArg (fun v : R3 => D_dom⁻¹ • v) (hPlanar_poly w hw1)
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hD_ne, one_smul] at h
    rw [inv_mul_eq_div, inv_mul_eq_div] at h
    exact h

  obtain ⟨w_edge, hw_edge_def⟩ : ∃ v : R3, v = A_pos.linear t_dom := ⟨_, rfl⟩
  have hw_edge_neg : A_neg.linear t_dom = w_edge := by
    rw [hw_edge_def]
    dsimp only [t_dom]
    rw [← hAff_sub A_neg b a, ← hAff_sub A_pos b a, hEq_a, hEq_b]
  have hza1 : (z - a) 1 = 0 := by simp [hz1, ha1]
  have hz_eq_a : z = a + (inner ℝ t_dom (z - a) / D_dom) • t_dom := by
    have h := hPlanar_decomp (z - a) hza1
    have hz0 : inner ℝ n_dom (z - a) = 0 := hza_orth
    rw [hz0, zero_div, zero_smul, zero_add] at h
    calc z = a + (z - a) := (add_sub_cancel a z).symm
      _ = a + (inner ℝ t_dom (z - a) / D_dom) • t_dom := by rw [← h]
  obtain ⟨p_z, hp_z_def⟩ : ∃ v : R3, v = A_pos z := ⟨_, rfl⟩
  have hp_z_neg : A_neg z = p_z := by
    rw [hp_z_def]
    conv_lhs => rw [hz_eq_a]
    conv_rhs => rw [hz_eq_a]
    rw [hAff_add, hAff_add, map_smul, map_smul, hEq_a, hw_edge_neg, ← hw_edge_def]

  have ht_span : t_dom = (b 0 - a 0) • e₀ + (b 2 - a 2) • e₂ := by
    ext i
    fin_cases i <;> simp [t_dom, e₀, e₂, BraidClosure.mkR3, ha1, hb1]
  have hn_span : n_dom = -((b 2 - a 2) • e₀) + (b 0 - a 0) • e₂ := by
    ext i
    fin_cases i <;> simp [n_dom, e₀, e₂, BraidClosure.mkR3]
  have hLin_cross : ∀ L : R3 →ₗ[ℝ] R3,
      crossR3 (L n_dom) (L t_dom) = D_dom • crossR3 (L e₂) (L e₀) := by
    intro L
    have hnL : L n_dom = -((b 2 - a 2) • L e₀) + (b 0 - a 0) • L e₂ := by
      rw [hn_span, map_add, map_neg, map_smul, map_smul]
    have htL : L t_dom = (b 0 - a 0) • L e₀ + (b 2 - a 2) • L e₂ := by
      rw [ht_span, map_add, map_smul, map_smul]
    rw [hnL, htL, hCross_rot (L e₀) (L e₂) (b 0 - a 0) (b 2 - a 2), ← hD_dom_def]
  have hCross_pos_dom : σ_ori • crossR3 (A_pos.linear n_dom) w_edge = D_dom • ν_pos := by
    rw [hw_edge_def]
    dsimp only [ν_pos]
    rw [hLin_cross A_pos.linear, smul_comm]
  have hCross_neg_dom : σ_ori • crossR3 (A_neg.linear n_dom) w_edge = D_dom • ν_neg := by
    dsimp only [ν_neg]
    rw [← hw_edge_neg, hLin_cross A_neg.linear, smul_comm]
  have hw_edge_ne : w_edge ≠ 0 := by
    intro hw0
    have h0 : crossR3 (A_pos.linear n_dom) w_edge = 0 := by
      rw [hw0]; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
    have h1 : D_dom • ν_pos = 0 := by rw [← hCross_pos_dom, h0, smul_zero]
    exact smul_ne_zero hD_ne hν_pos h1
  have hw_pos : 0 < ‖w_edge‖ := norm_pos_iff.mpr hw_edge_ne
  have hw_ne : ‖w_edge‖ ≠ 0 := ne_of_gt hw_pos
  have hw_sq_ne : ‖w_edge‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hw_pos)

  obtain ⟨c_pos, hc_pos_def⟩ : ∃ x : ℝ, x = inner ℝ (A_pos.linear n_dom) w_edge / ‖w_edge‖ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨v_pos, hv_pos_def⟩ : ∃ v : R3, v = n_dom - c_pos • t_dom := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁_def⟩ : ∃ v : R3, v = A_pos.linear v_pos := ⟨_, rfl⟩
  obtain ⟨c_neg, hc_neg_def⟩ :
      ∃ x : ℝ, x = inner ℝ (A_neg.linear (-n_dom)) w_edge / ‖w_edge‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨v_neg, hv_neg_def⟩ : ∃ v : R3, v = -n_dom - c_neg • t_dom := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂_def⟩ : ∃ v : R3, v = A_neg.linear v_neg := ⟨_, rfl⟩
  have hv_pos1 : v_pos 1 = 0 := by rw [hv_pos_def]; simp [hn1, ht1]
  have hv_neg1 : v_neg 1 = 0 := by rw [hv_neg_def]; simp [hn1, ht1]
  have hnv_pos : inner ℝ n_dom v_pos = D_dom := by
    rw [hv_pos_def, inner_sub_right, real_inner_self_eq_norm_sq, hn_norm_sq,
      real_inner_smul_right, hnt_orth, mul_zero, sub_zero]
  have hnv_neg : inner ℝ n_dom v_neg = -D_dom := by
    rw [hv_neg_def, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, hn_norm_sq,
      real_inner_smul_right, hnt_orth, mul_zero, sub_zero]
  have hv_pos_ne : v_pos ≠ 0 := by
    intro hv0; rw [hv0, inner_zero_right] at hnv_pos; exact hD_ne hnv_pos.symm
  have hv_neg_ne : v_neg ≠ 0 := by
    intro hv0; rw [hv0, inner_zero_right] at hnv_neg; linarith
  have hv_pos_norm : 0 < ‖v_pos‖ := norm_pos_iff.mpr hv_pos_ne
  have hv_neg_norm : 0 < ‖v_neg‖ := norm_pos_iff.mpr hv_neg_ne
  have hr₁_eq : r₁ = A_pos.linear n_dom - c_pos • w_edge := by
    rw [hr₁_def, hv_pos_def, map_sub, map_smul, ← hw_edge_def]
  have hr₂_eq : r₂ = -(A_neg.linear n_dom) - c_neg • w_edge := by
    rw [hr₂_def, hv_neg_def, map_sub, map_neg, map_smul, hw_edge_neg]
  have hr₁_orth : inner ℝ r₁ w_edge = 0 := by
    rw [hr₁_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hc_pos_def,
      div_mul_cancel₀ _ hw_sq_ne, sub_self]
  have hr₂_orth : inner ℝ r₂ w_edge = 0 := by
    rw [hr₂_eq, ← map_neg, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hc_neg_def, div_mul_cancel₀ _ hw_sq_ne, sub_self]
  have hr₁_cross : σ_ori • crossR3 r₁ w_edge = D_dom • ν_pos := by
    rw [hr₁_eq, hCross_shear_pos, hCross_pos_dom]
  have hr₂_cross : σ_ori • crossR3 r₂ w_edge = -(D_dom • ν_neg) := by
    rw [hr₂_eq, hCross_shear_neg, smul_neg, hCross_neg_dom]
  have hr₁_ne : r₁ ≠ 0 := by
    intro hr0
    have h0 : crossR3 r₁ w_edge = 0 := by
      rw [hr0]; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
    have h1 : D_dom • ν_pos = 0 := by rw [← hr₁_cross, h0, smul_zero]
    exact smul_ne_zero hD_ne hν_pos h1
  have hr₂_ne : r₂ ≠ 0 := by
    intro hr0
    have h0 : crossR3 r₂ w_edge = 0 := by
      rw [hr0]; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
    have h1 : -(D_dom • ν_neg) = 0 := by rw [← hr₂_cross, h0, smul_zero]
    exact neg_ne_zero.mpr (smul_ne_zero hD_ne hν_neg) h1
  have hr₁_pos : 0 < ‖r₁‖ := norm_pos_iff.mpr hr₁_ne
  have hr₂_pos : 0 < ‖r₂‖ := norm_pos_iff.mpr hr₂_ne
  have hr₁_norm_ne : ‖r₁‖ ≠ 0 := ne_of_gt hr₁_pos
  have hr₂_norm_ne : ‖r₂‖ ≠ 0 := ne_of_gt hr₂_pos

  
  obtain ⟨e_vec, he_vec_def⟩ : ∃ v : R3, v = ‖w_edge‖⁻¹ • w_edge := ⟨_, rfl⟩
  obtain ⟨u_hat₁, hu₁_def⟩ : ∃ v : R3, v = ‖r₁‖⁻¹ • r₁ := ⟨_, rfl⟩
  obtain ⟨u_hat₂, hu₂_def⟩ : ∃ v : R3, v = σ_ori • crossR3 u_hat₁ e_vec := ⟨_, rfl⟩
  obtain ⟨r_hat₂, hr₂_hat_def⟩ : ∃ v : R3, v = ‖r₂‖⁻¹ • r₂ := ⟨_, rfl⟩
  have hw_recover : w_edge = ‖w_edge‖ • e_vec := by
    rw [he_vec_def, smul_smul, mul_inv_cancel₀ hw_ne, one_smul]
  have hr₁_recover : r₁ = ‖r₁‖ • u_hat₁ := by
    rw [hu₁_def, smul_smul, mul_inv_cancel₀ hr₁_norm_ne, one_smul]
  have hr₂_recover : r₂ = ‖r₂‖ • r_hat₂ := by
    rw [hr₂_hat_def, smul_smul, mul_inv_cancel₀ hr₂_norm_ne, one_smul]
  have hUnit_norm : ∀ {v : R3}, ‖v‖ ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := by
    intro v hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hv]
  have he_norm : ‖e_vec‖ = 1 := by rw [he_vec_def]; exact hUnit_norm hw_ne
  have hu₁_norm : ‖u_hat₁‖ = 1 := by rw [hu₁_def]; exact hUnit_norm hr₁_norm_ne
  have hr₂_hat_norm : ‖r_hat₂‖ = 1 := by rw [hr₂_hat_def]; exact hUnit_norm hr₂_norm_ne
  have hu₁_self : inner ℝ u_hat₁ u_hat₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
  have hr₂_self : inner ℝ r_hat₂ r_hat₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, hr₂_hat_norm, one_pow]
  have hu₁_e_orth : inner ℝ u_hat₁ e_vec = 0 := by
    rw [hu₁_def, he_vec_def, real_inner_smul_left, real_inner_smul_right, hr₁_orth, mul_zero,
      mul_zero]
  have hr₂_e_orth : inner ℝ r_hat₂ e_vec = 0 := by
    rw [hr₂_hat_def, he_vec_def, real_inner_smul_left, real_inner_smul_right, hr₂_orth, mul_zero,
      mul_zero]
  have he_r₂_orth : inner ℝ e_vec r_hat₂ = 0 := by rw [real_inner_comm, hr₂_e_orth]
  have hu₂_u₁_orth : inner ℝ u_hat₂ u_hat₁ = 0 := by
    rw [hu₂_def, real_inner_smul_left, hCross_orth_left, mul_zero]
  have hu₁_u₂_orth : inner ℝ u_hat₁ u_hat₂ = 0 := by rw [real_inner_comm, hu₂_u₁_orth]
  have hu₂_e_orth : inner ℝ u_hat₂ e_vec = 0 := by
    rw [hu₂_def, real_inner_smul_left, hCross_orth_right, mul_zero]
  have hCross_u₁e_sq : ‖crossR3 u_hat₁ e_vec‖ ^ 2 = 1 := by
    rw [hCross_norm_sq, hu₁_norm, he_norm, hu₁_e_orth]; ring
  have hu₂_norm_sq : ‖u_hat₂‖ ^ 2 = 1 := by
    rw [hu₂_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show σ_ori ^ 2 = σ_ori * σ_ori by ring, hσ_sq, hCross_u₁e_sq, one_mul]
  have hu₂_self : inner ℝ u_hat₂ u_hat₂ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂_norm_sq]

  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = inner ℝ u_hat₁ r_hat₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ x : ℝ, x = inner ℝ u_hat₂ r_hat₂ := ⟨_, rfl⟩
  have hCross_u₁e_eq : crossR3 u_hat₁ e_vec = σ_ori • u_hat₂ := by
    rw [hu₂_def, smul_smul, hσ_sq, one_smul]
  have hr₂_hat_span : r_hat₂ = α • u_hat₁ + β • u_hat₂ := by
    have hBC := hBinetCauchy u_hat₁ e_vec r_hat₂
    rw [hCross_u₁e_sq, one_smul, he_norm, hu₁_norm, hu₁_e_orth, he_r₂_orth] at hBC
    have h_term3 : inner ℝ (crossR3 u_hat₁ e_vec) r_hat₂ • crossR3 u_hat₁ e_vec = β • u_hat₂ := by
      rw [hCross_u₁e_eq, real_inner_smul_left, smul_smul, ← hβ_def]
      have h_sc : σ_ori * β * σ_ori = σ_ori * σ_ori * β := by ring
      rw [h_sc, hσ_sq, one_mul]
    rw [h_term3, ← hα_def] at hBC
    rw [hBC]
    module
  have hr₂_expand : r₂ = (‖r₂‖ * α) • u_hat₁ + (‖r₂‖ * β) • u_hat₂ := by
    conv_lhs => rw [hr₂_recover]
    rw [hr₂_hat_span, smul_add, smul_smul, smul_smul]
  have hUnit_ab : α ^ 2 + β ^ 2 = 1 := by
    have h1 : inner ℝ r_hat₂ r_hat₂ = 1 := hr₂_self
    rw [hr₂_hat_span, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hu₁_self, hu₂_self, hu₁_u₂_orth, hu₂_u₁_orth] at h1
    calc α ^ 2 + β ^ 2
        = α * (α * 1) + α * (β * 0) + (β * (α * 0) + β * (β * 1)) := by ring
      _ = 1 := h1
  have hβ_sq_le_one : β ^ 2 ≤ 1 := by linarith [sq_nonneg α, hUnit_ab]
  have hα_le_one : α ≤ 1 := by
    have h0 : 0 ≤ (1 - α) ^ 2 + β ^ 2 := add_nonneg (sq_nonneg (1 - α)) (sq_nonneg β)
    have hid : (1 - α) ^ 2 + β ^ 2 = (α ^ 2 + β ^ 2) + 1 - 2 * α := by ring
    linarith

  have hNotOneZero : ¬ (α = 1 ∧ β = 0) := by
    rintro ⟨hα1, hβ0⟩
    have hr₂_eq_u₁ : r_hat₂ = u_hat₁ := by
      rw [hr₂_hat_span, hα1, hβ0, one_smul, zero_smul, add_zero]
    let lam : ℝ := ‖r₂‖ / ‖r₁‖
    have hlam_pos : 0 < lam := div_pos hr₂_pos hr₁_pos
    have hr₂_lam : r₂ = lam • r₁ := by
      conv_lhs => rw [hr₂_recover]
      rw [hr₂_eq_u₁, hu₁_def, smul_smul]
      dsimp only [lam]
      rw [div_eq_mul_inv]
    have h_lv_pos : 0 < lam * ‖v_pos‖ := mul_pos hlam_pos hv_pos_norm
    obtain ⟨τ, hτ_def⟩ : ∃ x : ℝ, x = (1 / 2) * min (η₀ / (lam * ‖v_pos‖)) (η₀ / ‖v_neg‖) :=
      ⟨_, rfl⟩
    have hτ_pos : 0 < τ := by
      rw [hτ_def]
      exact mul_pos (by norm_num) (lt_min (div_pos hη₀ h_lv_pos) (div_pos hη₀ hv_neg_norm))
    have hτ_le_p : τ ≤ (1 / 2) * (η₀ / (lam * ‖v_pos‖)) := by
      rw [hτ_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hτ_le_m : τ ≤ (1 / 2) * (η₀ / ‖v_neg‖) := by
      rw [hτ_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    let u'_p : R3 := z + (lam * τ) • v_pos
    let u'_m : R3 := z + τ • v_neg
    have hu'_p1 : u'_p 1 = 0 := by simp [u'_p, hz1, hv_pos1]
    have hu'_m1 : u'_m 1 = 0 := by simp [u'_m, hz1, hv_neg1]
    have hu'_p_sub : u'_p - z = (lam * τ) • v_pos := add_sub_cancel_left z _
    have hu'_m_sub : u'_m - z = τ • v_neg := add_sub_cancel_left z _
    have hlt_pos : 0 < lam * τ := mul_pos hlam_pos hτ_pos
    have hu'_p_norm : ‖u'_p - z‖ < η₀ := by
      rw [hu'_p_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hlt_pos)]
      have h1 : lam * τ * ‖v_pos‖ = τ * (lam * ‖v_pos‖) := by ring
      have h2 : τ * (lam * ‖v_pos‖) ≤ (1 / 2) * (η₀ / (lam * ‖v_pos‖)) * (lam * ‖v_pos‖) :=
        mul_le_mul_of_nonneg_right hτ_le_p (le_of_lt h_lv_pos)
      have h3 : (1 / 2) * (η₀ / (lam * ‖v_pos‖)) * (lam * ‖v_pos‖) = η₀ / 2 := by
        field_simp [ne_of_gt h_lv_pos]
      linarith
    have hu'_m_norm : ‖u'_m - z‖ < η₀ := by
      rw [hu'_m_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
      have h2 : τ * ‖v_neg‖ ≤ (1 / 2) * (η₀ / ‖v_neg‖) * ‖v_neg‖ :=
        mul_le_mul_of_nonneg_right hτ_le_m (le_of_lt hv_neg_norm)
      have h3 : (1 / 2) * (η₀ / ‖v_neg‖) * ‖v_neg‖ = η₀ / 2 := by
        field_simp [ne_of_gt hv_neg_norm]
      linarith
    have hu'_p_in : 0 < inner ℝ n_dom (u'_p - z) := by
      rw [hu'_p_sub, real_inner_smul_right, hnv_pos]
      exact mul_pos hlt_pos hD_pos
    have hu'_m_in : inner ℝ n_dom (u'_m - z) < 0 := by
      rw [hu'_m_sub, real_inner_smul_right, hnv_neg]
      exact mul_neg_of_pos_of_neg hτ_pos (neg_lt_zero.mpr hD_pos)
    have hEq_pm : A_pos u'_p = A_neg u'_m := by
      dsimp only [u'_p, u'_m]
      rw [hAff_add, hAff_add, map_smul, map_smul, ← hp_z_def, hp_z_neg, ← hr₁_def, ← hr₂_def,
        hr₂_lam, smul_smul, mul_comm τ lam]
    exact hDisj_half u'_p u'_m hu'_p1 hu'_p_norm hu'_p_in hu'_m1 hu'_m_norm hu'_m_in hEq_pm

  obtain ⟨κ_pos, hκ_pos_def⟩ : ∃ x : ℝ, x = (‖r₁‖ * ‖w_edge‖) / D_dom := ⟨_, rfl⟩
  obtain ⟨κ_neg, hκ_neg_def⟩ : ∃ x : ℝ, x = (‖r₂‖ * ‖w_edge‖) / D_dom := ⟨_, rfl⟩
  have hκ_pos : 0 < κ_pos := by rw [hκ_pos_def]; exact div_pos (mul_pos hr₁_pos hw_pos) hD_pos
  have hκ_neg : 0 < κ_neg := by rw [hκ_neg_def]; exact div_pos (mul_pos hr₂_pos hw_pos) hD_pos
  have hκ_pos_ne : κ_pos ≠ 0 := ne_of_gt hκ_pos
  have hκ_neg_ne : κ_neg ≠ 0 := ne_of_gt hκ_neg
  have hν_pos_eq : ν_pos = κ_pos • u_hat₂ := by
    have h1 : D_dom • ν_pos = (‖r₁‖ * ‖w_edge‖) • u_hat₂ := by
      conv_lhs => rw [← hr₁_cross, hr₁_recover, hw_recover, hCross_smul, smul_comm, ← hu₂_def]
    have h2 := congrArg (fun v : R3 => D_dom⁻¹ • v) h1
    simp only [smul_smul, inv_mul_cancel₀ hD_ne, one_smul] at h2
    rw [h2, hκ_pos_def]
    congr 1
    ring
  have hu₂_cross_e : σ_ori • crossR3 u_hat₂ e_vec = -u_hat₁ := by
    conv_lhs => rw [hu₂_def]
    have h1 : crossR3 (σ_ori • crossR3 u_hat₁ e_vec) e_vec =
        σ_ori • crossR3 (crossR3 u_hat₁ e_vec) e_vec := by
      simpa only [one_smul, mul_one] using hCross_smul σ_ori 1 (crossR3 u_hat₁ e_vec) e_vec
    rw [h1, smul_smul, hσ_sq, one_smul, hCross_double_right, hu₁_e_orth, he_norm]
    module
  have hν_neg_eq : ν_neg = κ_neg • (β • u_hat₁ - α • u_hat₂) := by
    have h1 : -(D_dom • ν_neg) = (‖r₂‖ * ‖w_edge‖) • (α • u_hat₂ - β • u_hat₁) := by
      have ha : σ_ori • ((‖r₂‖ * α * ‖w_edge‖) • crossR3 u_hat₁ e_vec) =
          (‖r₂‖ * ‖w_edge‖ * α) • u_hat₂ := by
        rw [hu₂_def, smul_smul, smul_smul]; congr 1; ring
      have hb : σ_ori • ((‖r₂‖ * β * ‖w_edge‖) • crossR3 u_hat₂ e_vec) =
          (‖r₂‖ * ‖w_edge‖ * β) • (-u_hat₁) := by
        rw [← hu₂_cross_e, smul_smul, smul_smul]; congr 1; ring
      conv_lhs =>
        rw [← hr₂_cross, hr₂_expand, hw_recover, hCross_add_left, hCross_smul, hCross_smul,
          smul_add, ha, hb]
      module
    have h2 := congrArg (fun v : R3 => (-D_dom⁻¹) • v) h1
    have h_lhs : (-D_dom⁻¹) • -(D_dom • ν_neg) = ν_neg := by
      rw [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
    rw [h_lhs, smul_smul] at h2
    have h_sc : -D_dom⁻¹ * (‖r₂‖ * ‖w_edge‖) = -κ_neg := by rw [hκ_neg_def]; ring
    rw [h_sc] at h2
    rw [h2]
    module

  
  let Φ : ℝ → ℝ → R3 := fun x y => p_z + x • u_hat₁ + y • u_hat₂
  have hPhi_sub : ∀ x y : ℝ, Φ x y - p_z = x • u_hat₁ + y • u_hat₂ := by
    intro x y; dsimp only [Φ]; module
  have hPhi_u₁ : ∀ x y : ℝ, inner ℝ u_hat₁ (Φ x y - p_z) = x := by
    intro x y
    rw [hPhi_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hu₁_self, hu₁_u₂_orth]
    ring
  have hPhi_u₂ : ∀ x y : ℝ, inner ℝ u_hat₂ (Φ x y - p_z) = y := by
    intro x y
    rw [hPhi_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hu₂_u₁_orth, hu₂_self]
    ring
  have hPhi_norm_sq : ∀ x y : ℝ, ‖Φ x y - p_z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    intro x y
    rw [← real_inner_self_eq_norm_sq, hPhi_sub, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hu₁_self, hu₂_self, hu₁_u₂_orth, hu₂_u₁_orth]
    ring
  have hPhi_ball : ∀ x y : ℝ, x ^ 2 + y ^ 2 < r_z ^ 2 → Φ x y ∈ Metric.ball (A_pos z) r_z := by
    intro x y hlt
    rw [← hp_z_def, Metric.mem_ball, dist_eq_norm]
    have hsq : ‖Φ x y - p_z‖ ^ 2 < r_z ^ 2 := by rw [hPhi_norm_sq]; exact hlt
    by_contra hge
    have hle : r_z ≤ ‖Φ x y - p_z‖ := le_of_not_gt hge
    have hsq_ge : r_z ^ 2 ≤ ‖Φ x y - p_z‖ ^ 2 := by
      simpa only [sq] using mul_le_mul hle hle (le_of_lt hr_z) (norm_nonneg _)
    linarith
  have hPhi_seg : ∀ (x₁ y₁ x₂ y₂ : ℝ) {q : R3},
      q ∈ segment ℝ (Φ x₁ y₁) (Φ x₂ y₂) →
      ∃ θ ∈ Set.Icc (0 : ℝ) 1, q = Φ ((1 - θ) * x₁ + θ * x₂) ((1 - θ) * y₁ + θ * y₂) := by
    intro x₁ y₁ x₂ y₂ q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨θ, hθ, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    dsimp only [Φ]
    module

  let H_pos : Set R3 := A_pos '' {u : R3 | u 1 = 0 ∧ 0 ≤ inner ℝ n_dom (u - z)}
  let H_neg : Set R3 := A_neg '' {u : R3 | u 1 = 0 ∧ inner ℝ n_dom (u - z) ≤ 0}
  have hHit_pos : ∀ x y : ℝ, Φ x y ∈ H_pos → 0 ≤ x ∧ y = 0 := by
    rintro x y ⟨u, ⟨hu1, hu_in⟩, hu_eq⟩
    have huz1 : (u - z) 1 = 0 := by simp [hu1, hz1]
    let ξ : ℝ := inner ℝ n_dom (u - z) / D_dom
    let γ : ℝ := inner ℝ t_dom (u - z) / D_dom
    have hξ_nonneg : 0 ≤ ξ := div_nonneg hu_in (le_of_lt hD_pos)
    have huz_eq : u - z = ξ • v_pos + (ξ * c_pos + γ) • t_dom := by
      have h := hPlanar_decomp (u - z) huz1
      change u - z = ξ • n_dom + γ • t_dom at h
      rw [h, hv_pos_def]
      module
    have hu_z : u = z + (ξ • v_pos + (ξ * c_pos + γ) • t_dom) := by
      rw [← huz_eq, add_sub_cancel]
    have hdiff : Φ x y - p_z =
        (ξ * ‖r₁‖) • u_hat₁ + ((ξ * c_pos + γ) * ‖w_edge‖) • e_vec := by
      conv_lhs =>
        rw [← hu_eq, hp_z_def, hu_z, hAff_add, add_sub_cancel_left, map_add, map_smul, map_smul,
          ← hr₁_def, ← hw_edge_def, hr₁_recover, hw_recover, smul_smul, smul_smul]
    have hx_eq : x = ξ * ‖r₁‖ := by
      rw [← hPhi_u₁ x y, hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hu₁_self, hu₁_e_orth]
      ring
    have hy_eq : y = 0 := by
      rw [← hPhi_u₂ x y, hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hu₂_u₁_orth, hu₂_e_orth]
      ring
    exact ⟨by rw [hx_eq]; exact mul_nonneg hξ_nonneg (le_of_lt hr₁_pos), hy_eq⟩

  have hHit_neg : ∀ x y : ℝ, Φ x y ∈ H_neg → ∃ t : ℝ, 0 ≤ t ∧ x = t * α ∧ y = t * β := by
    rintro x y ⟨u, ⟨hu1, hu_in⟩, hu_eq⟩
    have huz1 : (u - z) 1 = 0 := by simp [hu1, hz1]
    let ξ : ℝ := -inner ℝ n_dom (u - z) / D_dom
    let γ : ℝ := inner ℝ t_dom (u - z) / D_dom
    have hξ_nonneg : 0 ≤ ξ := div_nonneg (neg_nonneg.mpr hu_in) (le_of_lt hD_pos)
    have huz_eq : u - z = ξ • v_neg + (ξ * c_neg + γ) • t_dom := by
      have h := hPlanar_decomp (u - z) huz1
      have hξ_neg : inner ℝ n_dom (u - z) / D_dom = -ξ := by dsimp only [ξ]; ring
      rw [hξ_neg] at h
      change u - z = (-ξ) • n_dom + γ • t_dom at h
      rw [h, hv_neg_def]
      module
    have hu_z : u = z + (ξ • v_neg + (ξ * c_neg + γ) • t_dom) := by
      rw [← huz_eq, add_sub_cancel]
    let t : ℝ := ξ * ‖r₂‖
    have ht_nonneg : 0 ≤ t := mul_nonneg hξ_nonneg (le_of_lt hr₂_pos)
    have hdiff : Φ x y - p_z =
        (t * α) • u_hat₁ + (t * β) • u_hat₂ + ((ξ * c_neg + γ) * ‖w_edge‖) • e_vec := by
      conv_lhs =>
        rw [← hu_eq, ← hp_z_neg, hu_z, hAff_add, add_sub_cancel_left, map_add, map_smul, map_smul,
          hw_edge_neg, ← hr₂_def, hr₂_expand, hw_recover]
      dsimp only [t]
      module
    have hx_eq : x = t * α := by
      rw [← hPhi_u₁ x y, hdiff, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hu₁_self, hu₁_u₂_orth, hu₁_e_orth]
      ring
    have hy_eq : y = t * β := by
      rw [← hPhi_u₂ x y, hdiff, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hu₂_u₁_orth, hu₂_self, hu₂_e_orth]
      ring
    exact ⟨t, ht_nonneg, hx_eq, hy_eq⟩

  have hAvoid_y_pos_le : ∀ {x y : ℝ}, β ≤ 0 → 0 < y → Φ x y ∉ H_pos ∧ Φ x y ∉ H_neg := by
    intro x y hβ_le hy_pos
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · have ⟨_, hy0⟩ := hHit_pos x y hp
      linarith
    · rcases hHit_neg x y hn with ⟨t, ht0, _, hy_t⟩
      have hle : t * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hβ_le
      linarith
  have hAvoid_both : ∀ {x y : ℝ}, 0 < y → α * y - β * x < 0 →
      Φ x y ∉ H_pos ∧ Φ x y ∉ H_neg := by
    intro x y hy_pos hline
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · have ⟨_, hy0⟩ := hHit_pos x y hp
      linarith
    · rcases hHit_neg x y hn with ⟨t, _, hx_t, hy_t⟩
      rw [hx_t, hy_t] at hline
      linarith [show α * (t * β) - β * (t * α) = 0 by ring]
  have hAvoid_line_neg : ∀ {x y : ℝ}, β < 0 → α * y - β * x < 0 →
      Φ x y ∉ H_pos ∧ Φ x y ∉ H_neg := by
    intro x y hβ_lt hline
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · have ⟨hx0, hy0⟩ := hHit_pos x y hp
      have hge : 0 ≤ (-β) * x := mul_nonneg (by linarith) hx0
      rw [hy0] at hline
      linarith
    · rcases hHit_neg x y hn with ⟨t, _, hx_t, hy_t⟩
      rw [hx_t, hy_t] at hline
      linarith [show α * (t * β) - β * (t * α) = 0 by ring]
  have hConv_pos : ∀ {a₁ a₂ θ : ℝ}, 0 ≤ θ → θ ≤ 1 → 0 < a₁ → 0 < a₂ →
      0 < (1 - θ) * a₁ + θ * a₂ := by
    intro a₁ a₂ θ hθ0 hθ1 ha₁ ha₂
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · simpa using ha₁
    · have h1 : 0 ≤ (1 - θ) * a₁ := mul_nonneg (by linarith) (le_of_lt ha₁)
      have h2 : 0 < θ * a₂ := mul_pos hθ_pos ha₂
      linarith
  have hConv_neg : ∀ {a₁ a₂ θ : ℝ}, 0 ≤ θ → θ ≤ 1 → a₁ < 0 → a₂ < 0 →
      (1 - θ) * a₁ + θ * a₂ < 0 := by
    intro a₁ a₂ θ hθ0 hθ1 ha₁ ha₂
    have h := hConv_pos hθ0 hθ1 (neg_pos.mpr ha₁) (neg_pos.mpr ha₂)
    linarith

  
  obtain ⟨τ₁, hτ₁_def⟩ : ∃ x : ℝ, x = (1 / 2) * min (η₀ / ‖v_pos‖) (r_z / (4 * ‖r₁‖)) :=
    ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂_def⟩ : ∃ x : ℝ, x = (1 / 2) * min (η₀ / ‖v_neg‖) (r_z / (4 * ‖r₂‖)) :=
    ⟨_, rfl⟩
  have hτ₁_pos : 0 < τ₁ := by
    rw [hτ₁_def]
    exact mul_pos (by norm_num)
      (lt_min (div_pos hη₀ hv_pos_norm) (div_pos hr_z (by positivity)))
  have hτ₂_pos : 0 < τ₂ := by
    rw [hτ₂_def]
    exact mul_pos (by norm_num)
      (lt_min (div_pos hη₀ hv_neg_norm) (div_pos hr_z (by positivity)))
  obtain ⟨u_p, hu_p_def⟩ : ∃ v : R3, v = z + τ₁ • v_pos := ⟨_, rfl⟩
  obtain ⟨u_m, hu_m_def⟩ : ∃ v : R3, v = z + τ₂ • v_neg := ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁_def⟩ : ∃ x : ℝ, x = τ₁ * ‖r₁‖ := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂_def⟩ : ∃ x : ℝ, x = τ₂ * ‖r₂‖ := ⟨_, rfl⟩
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_def]; exact mul_pos hτ₁_pos hr₁_pos
  have hε₂_pos : 0 < ε₂ := by rw [hε₂_def]; exact mul_pos hτ₂_pos hr₂_pos
  have hε₁_lt : ε₁ < r_z / 4 := by
    rw [hε₁_def]
    have h1 : τ₁ ≤ (1 / 2) * (r_z / (4 * ‖r₁‖)) := by
      rw [hτ₁_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have h2 : τ₁ * ‖r₁‖ ≤ (1 / 2) * (r_z / (4 * ‖r₁‖)) * ‖r₁‖ :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hr₁_pos)
    have h3 : (1 / 2) * (r_z / (4 * ‖r₁‖)) * ‖r₁‖ = r_z / 8 := by
      field_simp [hr₁_norm_ne]; ring
    linarith
  have hε₂_lt : ε₂ < r_z / 4 := by
    rw [hε₂_def]
    have h1 : τ₂ ≤ (1 / 2) * (r_z / (4 * ‖r₂‖)) := by
      rw [hτ₂_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have h2 : τ₂ * ‖r₂‖ ≤ (1 / 2) * (r_z / (4 * ‖r₂‖)) * ‖r₂‖ :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hr₂_pos)
    have h3 : (1 / 2) * (r_z / (4 * ‖r₂‖)) * ‖r₂‖ = r_z / 8 := by
      field_simp [hr₂_norm_ne]; ring
    linarith
  have hu_p1 : u_p 1 = 0 := by rw [hu_p_def]; simp [hz1, hv_pos1]
  have hu_m1 : u_m 1 = 0 := by rw [hu_m_def]; simp [hz1, hv_neg1]
  have hu_p_sub : u_p - z = τ₁ • v_pos := by rw [hu_p_def, add_sub_cancel_left]
  have hu_m_sub : u_m - z = τ₂ • v_neg := by rw [hu_m_def, add_sub_cancel_left]
  have hu_p_norm : ‖u_p - z‖ < η₀ := by
    rw [hu_p_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hτ₁_pos)]
    have h1 : τ₁ ≤ (1 / 2) * (η₀ / ‖v_pos‖) := by
      rw [hτ₁_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have h2 : τ₁ * ‖v_pos‖ ≤ (1 / 2) * (η₀ / ‖v_pos‖) * ‖v_pos‖ :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hv_pos_norm)
    have h3 : (1 / 2) * (η₀ / ‖v_pos‖) * ‖v_pos‖ = η₀ / 2 := by
      field_simp [ne_of_gt hv_pos_norm]
    linarith
  have hu_m_norm : ‖u_m - z‖ < η₀ := by
    rw [hu_m_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hτ₂_pos)]
    have h1 : τ₂ ≤ (1 / 2) * (η₀ / ‖v_neg‖) := by
      rw [hτ₂_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have h2 : τ₂ * ‖v_neg‖ ≤ (1 / 2) * (η₀ / ‖v_neg‖) * ‖v_neg‖ :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hv_neg_norm)
    have h3 : (1 / 2) * (η₀ / ‖v_neg‖) * ‖v_neg‖ = η₀ / 2 := by
      field_simp [ne_of_gt hv_neg_norm]
    linarith
  have hu_p_in : 0 < inner ℝ n_dom (u_p - z) := by
    rw [hu_p_sub, real_inner_smul_right, hnv_pos]
    exact mul_pos hτ₁_pos hD_pos
  have hu_m_in : inner ℝ n_dom (u_m - z) < 0 := by
    rw [hu_m_sub, real_inner_smul_right, hnv_neg]
    exact mul_neg_of_pos_of_neg hτ₂_pos (neg_lt_zero.mpr hD_pos)

  refine ⟨u_p, u_m, hu_p1, hu_p_norm, hu_p_in, hu_m1, hu_m_norm, hu_m_in, ?_⟩
  intro δ_pos δ_neg hδ_pos hδ_neg
  have hEndpoint₁ : ∀ s_pos : ℝ, A_pos u_p + s_pos • ν_pos = Φ ε₁ (s_pos * κ_pos) := by
    intro s_pos
    rw [hu_p_def, hAff_add, map_smul, ← hp_z_def, ← hr₁_def, hr₁_recover, hν_pos_eq]
    dsimp only [Φ]
    rw [hε₁_def]
    module
  have hEndpoint₂ : ∀ s_neg : ℝ,
      A_neg u_m + s_neg • ν_neg =
        Φ (ε₂ * α + (s_neg * κ_neg) * β) (ε₂ * β - (s_neg * κ_neg) * α) := by
    intro s_neg
    rw [hu_m_def, hAff_add, map_smul, hp_z_neg, ← hr₂_def, hr₂_expand, hν_neg_eq]
    dsimp only [Φ]
    rw [hε₂_def]
    module
  have hSq_pair : ∀ {a₁ b₁ : ℝ}, 0 < a₁ → a₁ < r_z / 4 → 0 < b₁ → b₁ < r_z / 4 →
      a₁ ^ 2 + b₁ ^ 2 < r_z ^ 2 := by
    intro a₁ b₁ ha0 ha_lt hb0 hb_lt
    have hrz4 : 0 ≤ r_z / 4 := by linarith
    have ha_sq : a₁ ^ 2 ≤ (r_z / 4) ^ 2 := by
      simpa only [sq] using mul_le_mul (le_of_lt ha_lt) (le_of_lt ha_lt) (le_of_lt ha0) hrz4
    have hb_sq : b₁ ^ 2 ≤ (r_z / 4) ^ 2 := by
      simpa only [sq] using mul_le_mul (le_of_lt hb_lt) (le_of_lt hb_lt) (le_of_lt hb0) hrz4
    have hr_pos : 0 < r_z ^ 2 := sq_pos_of_pos hr_z
    have hid : (r_z / 4) ^ 2 + (r_z / 4) ^ 2 = (1 / 8) * r_z ^ 2 := by ring
    linarith
  have hBall₁ : ∀ s₁ : ℝ, 0 < s₁ → s₁ < r_z / 4 → Φ ε₁ s₁ ∈ Metric.ball (A_pos z) r_z :=
    fun s₁ hs₁0 hs₁_lt => hPhi_ball ε₁ s₁ (hSq_pair hε₁_pos hε₁_lt hs₁0 hs₁_lt)
  have hBall₂ : ∀ s₂ : ℝ, 0 < s₂ → s₂ < r_z / 4 →
      Φ (ε₂ * α + s₂ * β) (ε₂ * β - s₂ * α) ∈ Metric.ball (A_pos z) r_z := by
    intro s₂ hs₂0 hs₂_lt
    apply hPhi_ball
    have hrot : (ε₂ * α + s₂ * β) ^ 2 + (ε₂ * β - s₂ * α) ^ 2 =
        (α ^ 2 + β ^ 2) * (ε₂ ^ 2 + s₂ ^ 2) := by ring
    rw [hrot, hUnit_ab, one_mul]
    exact hSq_pair hε₂_pos hε₂_lt hs₂0 hs₂_lt

  
  rcases lt_trichotomy β 0 with hβ_neg | hβ_zero | hβ_pos
  · 
    obtain ⟨s_pos, hs_pos_def⟩ : ∃ x : ℝ, x = (1 / 2) * min δ_pos (r_z / (4 * κ_pos)) := ⟨_, rfl⟩
    obtain ⟨s_neg, hs_neg_def⟩ : ∃ x : ℝ, x = (1 / 2) * min δ_neg (r_z / (4 * κ_neg)) := ⟨_, rfl⟩
    have hs_pos_pos : 0 < s_pos := by
      rw [hs_pos_def]; exact mul_pos (by norm_num) (lt_min hδ_pos (div_pos hr_z (by positivity)))
    have hs_neg_pos : 0 < s_neg := by
      rw [hs_neg_def]; exact mul_pos (by norm_num) (lt_min hδ_neg (div_pos hr_z (by positivity)))
    have hs_pos_lt : s_pos < δ_pos := by
      have h1 : s_pos ≤ (1 / 2) * δ_pos := by
        rw [hs_pos_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith
    have hs_neg_lt : s_neg < δ_neg := by
      have h1 : s_neg ≤ (1 / 2) * δ_neg := by
        rw [hs_neg_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith
    obtain ⟨s₁, hs₁_def⟩ : ∃ x : ℝ, x = s_pos * κ_pos := ⟨_, rfl⟩
    obtain ⟨s₂, hs₂_def⟩ : ∃ x : ℝ, x = s_neg * κ_neg := ⟨_, rfl⟩
    have hs₁_pos : 0 < s₁ := by rw [hs₁_def]; exact mul_pos hs_pos_pos hκ_pos
    have hs₂_pos : 0 < s₂ := by rw [hs₂_def]; exact mul_pos hs_neg_pos hκ_neg
    have hs₁_lt : s₁ < r_z / 4 := by
      rw [hs₁_def]
      have h1 : s_pos ≤ (1 / 2) * (r_z / (4 * κ_pos)) := by
        rw [hs_pos_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have h2 : s_pos * κ_pos ≤ (1 / 2) * (r_z / (4 * κ_pos)) * κ_pos :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_pos)
      have h3 : (1 / 2) * (r_z / (4 * κ_pos)) * κ_pos = r_z / 8 := by
        field_simp [hκ_pos_ne]; ring
      linarith
    have hs₂_lt : s₂ < r_z / 4 := by
      rw [hs₂_def]
      have h1 : s_neg ≤ (1 / 2) * (r_z / (4 * κ_neg)) := by
        rw [hs_neg_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have h2 : s_neg * κ_neg ≤ (1 / 2) * (r_z / (4 * κ_neg)) * κ_neg :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_neg)
      have h3 : (1 / 2) * (r_z / (4 * κ_neg)) * κ_neg = r_z / 8 := by
        field_simp [hκ_neg_ne]; ring
      linarith
    let x₂ : ℝ := ε₂ * α + s₂ * β
    let y₂ : ℝ := ε₂ * β - s₂ * α
    let δ_br : ℝ := r_z / 4
    let x_br : ℝ := -δ_br
    let y_br : ℝ := (-β / 2) * δ_br
    have hδ_br_pos : 0 < δ_br := by dsimp only [δ_br]; linarith
    have hy_br_pos : 0 < y_br := by
      dsimp only [y_br]; exact mul_pos (by linarith) hδ_br_pos
    let q₁ : R3 := Φ ε₁ s₁
    let q_br : R3 := Φ x_br y_br
    let q₂ : R3 := Φ x₂ y₂
    have hq₁_ball : q₁ ∈ Metric.ball (A_pos z) r_z := hBall₁ s₁ hs₁_pos hs₁_lt
    have hq₂_ball : q₂ ∈ Metric.ball (A_pos z) r_z := hBall₂ s₂ hs₂_pos hs₂_lt
    have hq_br_ball : q_br ∈ Metric.ball (A_pos z) r_z := by
      apply hPhi_ball
      have hsq : x_br ^ 2 + y_br ^ 2 = (r_z ^ 2 / 16) * (1 + β ^ 2 / 4) := by
        dsimp only [x_br, y_br, δ_br]; ring
      have hr_sq_pos : 0 < r_z ^ 2 := sq_pos_of_pos hr_z
      have h1 : (r_z ^ 2 / 16) * (1 + β ^ 2 / 4) ≤ (r_z ^ 2 / 16) * (1 + 1 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hsq]
      linarith
    let P_wedge : Set R3 := segment ℝ q₁ q_br ∪ segment ℝ q_br q₂
    have hAvoid_all : ∀ q ∈ P_wedge, q ∉ H_pos ∧ q ∉ H_neg := by
      rintro q (hq_leg1 | hq_leg2)
      · rcases hPhi_seg ε₁ s₁ x_br y_br hq_leg1 with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        exact hAvoid_y_pos_le (le_of_lt hβ_neg) (hConv_pos hθ0 hθ1 hs₁_pos hy_br_pos)
      · rcases hPhi_seg x_br y_br x₂ y₂ hq_leg2 with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hl_br : α * y_br - β * x_br < 0 := by
          have hid : α * y_br - β * x_br = (β * δ_br) * (1 - α / 2) := by
            dsimp only [x_br, y_br]; ring
          rw [hid]
          exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβ_neg hδ_br_pos) (by linarith)
        have hl₂ : α * y₂ - β * x₂ < 0 := by
          have hid : α * y₂ - β * x₂ = -(α ^ 2 + β ^ 2) * s₂ := by
            dsimp only [x₂, y₂]; ring
          rw [hid, hUnit_ab]
          linarith
        have hl_θ : α * ((1 - θ) * y_br + θ * y₂) - β * ((1 - θ) * x_br + θ * x₂) < 0 := by
          rw [show α * ((1 - θ) * y_br + θ * y₂) - β * ((1 - θ) * x_br + θ * x₂) =
            (1 - θ) * (α * y_br - β * x_br) + θ * (α * y₂ - β * x₂) by ring]
          exact hConv_neg hθ0 hθ1 hl_br hl₂
        exact hAvoid_line_neg hβ_neg hl_θ
    refine ⟨s_pos, ⟨hs_pos_pos, hs_pos_lt⟩, s_neg, ⟨hs_neg_pos, hs_neg_lt⟩, P_wedge, ?_, ?_, ?_, ?_,
      Set.disjoint_left.mpr (fun q hq => (hAvoid_all q hq).1),
      Set.disjoint_left.mpr (fun q hq => (hAvoid_all q hq).2)⟩
    · exact (convex_segment q₁ q_br).isPreconnected.union q_br
        (right_mem_segment ℝ q₁ q_br) (left_mem_segment ℝ q_br q₂)
        (convex_segment q_br q₂).isPreconnected
    · exact Set.union_subset
        ((convex_ball (A_pos z) r_z).segment_subset hq₁_ball hq_br_ball)
        ((convex_ball (A_pos z) r_z).segment_subset hq_br_ball hq₂_ball)
    · rw [hEndpoint₁ s_pos, ← hs₁_def]
      exact Or.inl (left_mem_segment ℝ q₁ q_br)
    · rw [hEndpoint₂ s_neg, ← hs₂_def]
      exact Or.inr (right_mem_segment ℝ q_br q₂)
  · 
    have hα_neg_one : α = -1 := by
      have hfac : (α - 1) * (α + 1) = 0 := by
        calc (α - 1) * (α + 1) = α ^ 2 + β ^ 2 - 1 := by rw [hβ_zero]; ring
          _ = 0 := by rw [hUnit_ab, sub_self]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exfalso; exact hNotOneZero ⟨by linarith, hβ_zero⟩
      · linarith
    obtain ⟨s_pos, hs_pos_def⟩ : ∃ x : ℝ, x = (1 / 2) * min δ_pos (r_z / (4 * κ_pos)) := ⟨_, rfl⟩
    obtain ⟨s_neg, hs_neg_def⟩ : ∃ x : ℝ, x = (1 / 2) * min δ_neg (r_z / (4 * κ_neg)) := ⟨_, rfl⟩
    have hs_pos_pos : 0 < s_pos := by
      rw [hs_pos_def]; exact mul_pos (by norm_num) (lt_min hδ_pos (div_pos hr_z (by positivity)))
    have hs_neg_pos : 0 < s_neg := by
      rw [hs_neg_def]; exact mul_pos (by norm_num) (lt_min hδ_neg (div_pos hr_z (by positivity)))
    have hs_pos_lt : s_pos < δ_pos := by
      have h1 : s_pos ≤ (1 / 2) * δ_pos := by
        rw [hs_pos_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith
    have hs_neg_lt : s_neg < δ_neg := by
      have h1 : s_neg ≤ (1 / 2) * δ_neg := by
        rw [hs_neg_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith
    obtain ⟨s₁, hs₁_def⟩ : ∃ x : ℝ, x = s_pos * κ_pos := ⟨_, rfl⟩
    obtain ⟨s₂, hs₂_def⟩ : ∃ x : ℝ, x = s_neg * κ_neg := ⟨_, rfl⟩
    have hs₁_pos : 0 < s₁ := by rw [hs₁_def]; exact mul_pos hs_pos_pos hκ_pos
    have hs₂_pos : 0 < s₂ := by rw [hs₂_def]; exact mul_pos hs_neg_pos hκ_neg
    have hs₁_lt : s₁ < r_z / 4 := by
      rw [hs₁_def]
      have h1 : s_pos ≤ (1 / 2) * (r_z / (4 * κ_pos)) := by
        rw [hs_pos_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have h2 : s_pos * κ_pos ≤ (1 / 2) * (r_z / (4 * κ_pos)) * κ_pos :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_pos)
      have h3 : (1 / 2) * (r_z / (4 * κ_pos)) * κ_pos = r_z / 8 := by
        field_simp [hκ_pos_ne]; ring
      linarith
    have hs₂_lt : s₂ < r_z / 4 := by
      rw [hs₂_def]
      have h1 : s_neg ≤ (1 / 2) * (r_z / (4 * κ_neg)) := by
        rw [hs_neg_def]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have h2 : s_neg * κ_neg ≤ (1 / 2) * (r_z / (4 * κ_neg)) * κ_neg :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_neg)
      have h3 : (1 / 2) * (r_z / (4 * κ_neg)) * κ_neg = r_z / 8 := by
        field_simp [hκ_neg_ne]; ring
      linarith
    let x₂ : ℝ := ε₂ * α + s₂ * β
    let y₂ : ℝ := ε₂ * β - s₂ * α
    have hy₂_eq : y₂ = s₂ := by dsimp only [y₂]; rw [hβ_zero, hα_neg_one]; ring
    have hy₂_pos : 0 < y₂ := by rw [hy₂_eq]; exact hs₂_pos
    let q₁ : R3 := Φ ε₁ s₁
    let q₂ : R3 := Φ x₂ y₂
    let P_wedge : Set R3 := segment ℝ q₁ q₂
    have hAvoid_all : ∀ q ∈ P_wedge, q ∉ H_pos ∧ q ∉ H_neg := by
      intro q hq
      rcases hPhi_seg ε₁ s₁ x₂ y₂ hq with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      exact hAvoid_y_pos_le (le_of_eq hβ_zero) (hConv_pos hθ0 hθ1 hs₁_pos hy₂_pos)
    refine ⟨s_pos, ⟨hs_pos_pos, hs_pos_lt⟩, s_neg, ⟨hs_neg_pos, hs_neg_lt⟩, P_wedge,
      (convex_segment q₁ q₂).isPreconnected,
      (convex_ball (A_pos z) r_z).segment_subset (hBall₁ s₁ hs₁_pos hs₁_lt) (hBall₂ s₂ hs₂_pos hs₂_lt),
      ?_, ?_,
      Set.disjoint_left.mpr (fun q hq => (hAvoid_all q hq).1),
      Set.disjoint_left.mpr (fun q hq => (hAvoid_all q hq).2)⟩
    · rw [hEndpoint₁ s_pos, ← hs₁_def]; exact left_mem_segment ℝ q₁ q₂
    · rw [hEndpoint₂ s_neg, ← hs₂_def]; exact right_mem_segment ℝ q₁ q₂
  · 
    obtain ⟨s_pos, hs_pos_def⟩ :
        ∃ x : ℝ, x = (1 / 2) * min δ_pos (min (r_z / (4 * κ_pos)) ((β * ε₁) / (2 * κ_pos))) :=
      ⟨_, rfl⟩
    obtain ⟨s_neg, hs_neg_def⟩ :
        ∃ x : ℝ, x = (1 / 2) * min δ_neg (min (r_z / (4 * κ_neg)) ((β * ε₂) / (2 * κ_neg))) :=
      ⟨_, rfl⟩
    have hs_pos_pos : 0 < s_pos := by
      rw [hs_pos_def]
      exact mul_pos (by norm_num)
        (lt_min hδ_pos (lt_min (div_pos hr_z (by positivity))
          (div_pos (mul_pos hβ_pos hε₁_pos) (by positivity))))
    have hs_neg_pos : 0 < s_neg := by
      rw [hs_neg_def]
      exact mul_pos (by norm_num)
        (lt_min hδ_neg (lt_min (div_pos hr_z (by positivity))
          (div_pos (mul_pos hβ_pos hε₂_pos) (by positivity))))
    have hs_pos_lt : s_pos < δ_pos := by
      have h1 : s_pos ≤ (1 / 2) * δ_pos := by
        rw [hs_pos_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith
    have hs_neg_lt : s_neg < δ_neg := by
      have h1 : s_neg ≤ (1 / 2) * δ_neg := by
        rw [hs_neg_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith
    obtain ⟨s₁, hs₁_def⟩ : ∃ x : ℝ, x = s_pos * κ_pos := ⟨_, rfl⟩
    obtain ⟨s₂, hs₂_def⟩ : ∃ x : ℝ, x = s_neg * κ_neg := ⟨_, rfl⟩
    have hs₁_pos : 0 < s₁ := by rw [hs₁_def]; exact mul_pos hs_pos_pos hκ_pos
    have hs₂_pos : 0 < s₂ := by rw [hs₂_def]; exact mul_pos hs_neg_pos hκ_neg
    have hs₁_lt : s₁ < r_z / 4 := by
      rw [hs₁_def]
      have h1 : s_pos ≤ (1 / 2) * (r_z / (4 * κ_pos)) := by
        rw [hs_pos_def]
        exact mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
      have h2 : s_pos * κ_pos ≤ (1 / 2) * (r_z / (4 * κ_pos)) * κ_pos :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_pos)
      have h3 : (1 / 2) * (r_z / (4 * κ_pos)) * κ_pos = r_z / 8 := by
        field_simp [hκ_pos_ne]; ring
      linarith
    have hs₂_lt : s₂ < r_z / 4 := by
      rw [hs₂_def]
      have h1 : s_neg ≤ (1 / 2) * (r_z / (4 * κ_neg)) := by
        rw [hs_neg_def]
        exact mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
      have h2 : s_neg * κ_neg ≤ (1 / 2) * (r_z / (4 * κ_neg)) * κ_neg :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_neg)
      have h3 : (1 / 2) * (r_z / (4 * κ_neg)) * κ_neg = r_z / 8 := by
        field_simp [hκ_neg_ne]; ring
      linarith
    have hs₁_wedge : s₁ < (β * ε₁) / 2 := by
      rw [hs₁_def]
      have h1 : s_pos ≤ (1 / 2) * ((β * ε₁) / (2 * κ_pos)) := by
        rw [hs_pos_def]
        exact mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
      have h2 : s_pos * κ_pos ≤ (1 / 2) * ((β * ε₁) / (2 * κ_pos)) * κ_pos :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_pos)
      have h3 : (1 / 2) * ((β * ε₁) / (2 * κ_pos)) * κ_pos = (β * ε₁) / 4 := by
        field_simp [hκ_pos_ne]; ring
      have hbe : 0 < β * ε₁ := mul_pos hβ_pos hε₁_pos
      linarith
    have hs₂_wedge : s₂ < (β * ε₂) / 2 := by
      rw [hs₂_def]
      have h1 : s_neg ≤ (1 / 2) * ((β * ε₂) / (2 * κ_neg)) := by
        rw [hs_neg_def]
        exact mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
      have h2 : s_neg * κ_neg ≤ (1 / 2) * ((β * ε₂) / (2 * κ_neg)) * κ_neg :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hκ_neg)
      have h3 : (1 / 2) * ((β * ε₂) / (2 * κ_neg)) * κ_neg = (β * ε₂) / 4 := by
        field_simp [hκ_neg_ne]; ring
      have hbe : 0 < β * ε₂ := mul_pos hβ_pos hε₂_pos
      linarith
    let x₂ : ℝ := ε₂ * α + s₂ * β
    let y₂ : ℝ := ε₂ * β - s₂ * α
    have hy₂_pos : 0 < y₂ := by
      have h_as₂ : s₂ * α ≤ s₂ * 1 := mul_le_mul_of_nonneg_left hα_le_one (le_of_lt hs₂_pos)
      have hbe : 0 < β * ε₂ := mul_pos hβ_pos hε₂_pos
      dsimp only [y₂]
      linarith
    have hl₁ : α * s₁ - β * ε₁ < 0 := by
      have h_as₁ : α * s₁ ≤ 1 * s₁ := mul_le_mul_of_nonneg_right hα_le_one (le_of_lt hs₁_pos)
      have hbe : 0 < β * ε₁ := mul_pos hβ_pos hε₁_pos
      linarith
    have hl₂ : α * y₂ - β * x₂ < 0 := by
      have hid : α * y₂ - β * x₂ = -(α ^ 2 + β ^ 2) * s₂ := by
        dsimp only [x₂, y₂]; ring
      rw [hid, hUnit_ab]
      linarith
    let q₁ : R3 := Φ ε₁ s₁
    let q₂ : R3 := Φ x₂ y₂
    let P_wedge : Set R3 := segment ℝ q₁ q₂
    have hAvoid_all : ∀ q ∈ P_wedge, q ∉ H_pos ∧ q ∉ H_neg := by
      intro q hq
      rcases hPhi_seg ε₁ s₁ x₂ y₂ hq with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hy_θ : 0 < (1 - θ) * s₁ + θ * y₂ := hConv_pos hθ0 hθ1 hs₁_pos hy₂_pos
      have hl_θ : α * ((1 - θ) * s₁ + θ * y₂) - β * ((1 - θ) * ε₁ + θ * x₂) < 0 := by
        rw [show α * ((1 - θ) * s₁ + θ * y₂) - β * ((1 - θ) * ε₁ + θ * x₂) =
          (1 - θ) * (α * s₁ - β * ε₁) + θ * (α * y₂ - β * x₂) by ring]
        exact hConv_neg hθ0 hθ1 hl₁ hl₂
      exact hAvoid_both hy_θ hl_θ
    refine ⟨s_pos, ⟨hs_pos_pos, hs_pos_lt⟩, s_neg, ⟨hs_neg_pos, hs_neg_lt⟩, P_wedge,
      (convex_segment q₁ q₂).isPreconnected,
      (convex_ball (A_pos z) r_z).segment_subset (hBall₁ s₁ hs₁_pos hs₁_lt) (hBall₂ s₂ hs₂_pos hs₂_lt),
      ?_, ?_,
      Set.disjoint_left.mpr (fun q hq => (hAvoid_all q hq).1),
      Set.disjoint_left.mpr (fun q hq => (hAvoid_all q hq).2)⟩
    · rw [hEndpoint₁ s_pos, ← hs₁_def]; exact left_mem_segment ℝ q₁ q₂
    · rw [hEndpoint₂ s_neg, ← hs₂_def]; exact right_mem_segment ℝ q₁ q₂

