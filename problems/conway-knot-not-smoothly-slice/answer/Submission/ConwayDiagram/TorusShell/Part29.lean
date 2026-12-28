import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_inner_collar_subsurf_and_seam_cycle : (∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
      IsOrientedTriSurf2 S →
      (∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂)) →
      (let S_lo := S.filter (fun t => P t)
       let S_hi := S.filter (fun t => !P t)
       IsOrientedTriSurf2 S_lo ∧
       IsOrientedTriSurf2 S_hi ∧
       annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
       (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
         ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
         (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
         (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo)))) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3) (S : List AnnTri3) (E_in : List (R3 × R3)),
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      ContinuousOn Φ_col (V_out \ O_sub) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      (sgn = 1 ∨ sgn = -1) →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      csus_IsLevelSheetSpec V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
        cells_βin cells_βout K K₀ V_S₀ sideOfSimp S →
      (let c_s := c + sgn * η₀
       let r_a := csus_rA r₁' δ_col
       E_in.Nodup →
       (∀ e : R3 × R3, e ∈ E_in ↔ e ∈ annBdryEdges S ∧ Φ_col e.1 ∈ planarFrameBdry c_s r₁) →
       ∃ (S_in : List AnnTri3) (E_a : List (R3 × R3)),
         IsOrientedTriSurf2 S_in ∧
         E_a ≠ [] ∧
         E_a.Nodup ∧
         (annBdryEdges S_in).Perm (E_in ++ E_a) ∧
         (∀ y ∈ annSurfCarrier S_in,
           Φ_col y ∈ planarFrame c_s r₁ r_a ∧ β_in (Φ_col y) = y) ∧
         (∀ t ∈ S_in,
           0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
               ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0)) ∧
         (∀ e ∈ E_a, e.1 ≠ e.2 ∧ ∀ y ∈ segment ℝ e.1 e.2, Φ_col y ∈ planarFrameBdry c_s r_a) ∧
         planarFrameBdry c_s r_a = (⋃ e ∈ E_a, Φ_col '' segment ℝ e.1 e.2) ∧
         (∀ e₁ ∈ E_a, ∀ e₂ ∈ E_a, e₁ ≠ e₂ →
           Disjoint (Φ_col '' openSegment ℝ e₁.1 e₁.2) (Φ_col '' segment ℝ e₂.1 e₂.2))) :=
by
  classical
  intro hPart
    V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S E_in
    hCont_βin hMaps_βin hCont_Φcol hInv_βin
    hc_Ioo hδ_pos hδ_le
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hsgn hBase hBlend hSpec
  dsimp only
  intro hEin_nd hEin_iff

  let c_s : ℝ := c + sgn * η₀
  let r_a : ℝ := csus_rA r₁' δ_col
  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  let r_d : ℝ := csus_rD r₂' δ_col
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ : CombMan3 := sdCombMan K₀
  let V_S₁ : Finset (Fin K₁.n) := csus_VS1 K₀ V_S₀
  let Ψ_K : R3 → ℝ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic : R3 → ℝ := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let ρ_out : R3 → R3 := csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let M_K : Set R3 := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}

  
  obtain ⟨_, _, hη₀_pos, hη₀_le, hc_s_fn,
      _, _, _, _,
      _, _, _, _,
      _, _, _, _, _,
      _, _, hDet_K1, _, hImg_K1,
      _, _, _, _,
      _, _, _,
      hTetBlock_K1, hVertBase_VS1, hVertOff_VS1, hTetProps_K1,
      hColInv_Wcore, _, _⟩ := id hBase

  obtain ⟨_, _, _, _, _, hZero_Ψ, _, _, hFlat_blend,
      _, _, _, _, _,
      hCont_ρ, hMaps_ρ, hId_ρ, hRay_pos, hRay_neg, _⟩ := id hBlend

  obtain ⟨hOri_S, hCarr_S, _, _, hBdryR_S, _, _, hTriCuts_S, hBdryEdges_S⟩ := id hSpec

  
  have hc_s : c_s ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hc_s_fn sgn hsgn
  have hc_s_abs : |c_s| < 1 / 64 := abs_lt.mpr hc_s
  have hr₁_14 : 1 / 4 < r₁ := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁'_ra : r₁' < r_a := by dsimp [r_a, csus_rA]; linarith
  have hr₁_ra : r₁ < r_a := lt_trans hr₁_r₁' hr₁'_ra
  have hra_pos : 0 < r_a := lt_trans hr₁_pos hr₁_ra
  have hra_rb : r_a < r_b := by dsimp [r_a, r_b, csus_rA, csus_rB]; linarith
  have hrb_col : r_b < 39 / 128 + δ_col := by dsimp [r_b, csus_rB]; linarith
  have hrb_516 : r_b < 5 / 16 := by linarith
  have hra_516 : r_a < 5 / 16 := lt_trans hra_rb hrb_516
  have hcol_rc : 57 / 128 - δ_col < r_c := by dsimp [r_c, csus_rC]; linarith
  have h716_rc : 7 / 16 < r_c := by linarith
  have hrc_rd : r_c < r_d := by dsimp [r_c, r_d, csus_rC, csus_rD]; linarith
  have hrd_r₂' : r_d < r₂' := by dsimp [r_d, csus_rD]; linarith
  have hra_r₂ : r_a < r₂ := by linarith
  have hrb_r₂ : r_b < r₂ := by linarith

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  
  
  
  have hDist_of_max_le : ∀ u : R3, u 1 = c_s → max (|u 0 - 2|) (|u 2|) ≤ 5 / 16 →
      0 < u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu1 hmax
    have h0_abs : |u 0 - 2| ≤ 5 / 16 := le_trans (le_max_left _ _) hmax
    have hu0_lo : 27 / 16 ≤ u 0 := by linarith [(abs_le.mp h0_abs).1]
    have hu1_abs : |u 1| < 1 / 64 := by rw [hu1]; exact hc_s_abs
    have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
      rw [abs_of_pos (by linarith)]
      exact max_eq_left (by linarith)
    refine ⟨by linarith, ?_⟩
    unfold plTorusDist
    rw [hmax01]

  have hDist_of_torus_le : ∀ u : R3, 0 ≤ u 0 → u 1 = c_s → plTorusDist u ≤ 5 / 16 →
      plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu0 hu1 htd
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 5 / 16 := le_trans (le_max_left _ _) htd
    have hm_lo : 27 / 16 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
    have hu1_abs : |u 1| < 1 / 64 := by rw [hu1]; exact hc_s_abs
    have hm_eq : max (|u 0|) (|u 1|) = |u 0| := by
      rcases max_choice (|u 0|) (|u 1|) with h | h
      · exact h
      · linarith
    unfold plTorusDist
    rw [hm_eq, abs_of_nonneg hu0]

  have hFrame_sub_shell : ∀ u ∈ planarFrame c_s r₁ r_a,
      u ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    rintro u ⟨hlo, hhi, hu1⟩
    have hd := (hDist_of_max_le u hu1 (le_trans hhi (le_of_lt hra_516))).2
    exact ⟨⟨by rw [hd]; linarith, by rw [hd]; linarith⟩, hd⟩

  have hBdry_sub_shell : ∀ {r : ℝ}, 1 / 4 ≤ r → r ≤ 5 / 16 →
      ∀ u ∈ planarFrameBdry c_s r, u ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist u = r := by
    intro r hr_lo hr_hi u ⟨hmax, hu1⟩
    have hd := (hDist_of_max_le u hu1 (by linarith)).2
    exact ⟨⟨by rw [hd, hmax]; exact hr_lo, by rw [hd, hmax]; exact hr_hi⟩, hd.trans hmax⟩

  have hFlatS : ∀ y ∈ annSurfCarrier S, plTorusDist (Φ_col y) ≤ r_a →
      Φ_col y ∈ planarFrame c_s r₁ r_a ∧ β_in (Φ_col y) = y := by
    intro y hyS hr_le
    have hy_mem : y ∈ {z : R3 | z ∈ W_core ∧ Ψ_K z ≤ 3 / 4 ∧ Φ_bic z = sgn * (1 / 2)} := by
      rwa [← hCarr_S]
    rcases hy_mem with ⟨hy_core, hΨ_y, hΦ_y⟩
    obtain ⟨hu0, hu1⟩ := ((hFlat_blend y hy_core (Or.inl hr_le)).2 sgn hsgn).mp ⟨hΨ_y, hΦ_y⟩
    have hd := hDist_of_torus_le (Φ_col y) hu0 hu1 (le_trans hr_le (le_of_lt hra_516))
    have hβ := (hColInv_Wcore y hy_core).1 (le_trans hr_le (le_of_lt hra_rb))
    exact ⟨⟨by rw [← hd]; exact hy_core.2.1, by rw [← hd]; exact hr_le, hu1⟩, hβ⟩

  
  
  
  have hNoThreeArcs : ∀ (p₀ : R3) (γ₁ γ₂ γ₃ : ℝ → R3),
      p₀ ∈ planarFrameBdry c_s r_a →
      ContinuousOn γ₁ (Set.Icc (0 : ℝ) 1) →
      ContinuousOn γ₂ (Set.Icc (0 : ℝ) 1) →
      ContinuousOn γ₃ (Set.Icc (0 : ℝ) 1) →
      Set.MapsTo γ₁ (Set.Icc (0 : ℝ) 1) (planarFrameBdry c_s r_a) →
      Set.MapsTo γ₂ (Set.Icc (0 : ℝ) 1) (planarFrameBdry c_s r_a) →
      Set.MapsTo γ₃ (Set.Icc (0 : ℝ) 1) (planarFrameBdry c_s r_a) →
      γ₁ 0 = p₀ → γ₂ 0 = p₀ → γ₃ 0 = p₀ →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, γ₁ t ≠ p₀ ∧ γ₂ t ≠ p₀ ∧ γ₃ t ≠ p₀) →
      Disjoint (γ₁ '' Set.Ioc (0 : ℝ) 1) (γ₂ '' Set.Ioc (0 : ℝ) 1) →
      Disjoint (γ₁ '' Set.Ioc (0 : ℝ) 1) (γ₃ '' Set.Ioc (0 : ℝ) 1) →
      Disjoint (γ₂ '' Set.Ioc (0 : ℝ) 1) (γ₃ '' Set.Ioc (0 : ℝ) 1) →
      False := by
    intro p₀ γ₁ γ₂ γ₃ hp₀ hC1 hC2 hC3 hM1 hM2 hM3 h01 h02 h03 hNe hD12 hD13 hD23
    let x₀ : ℝ := p₀ 0 - 2
    let z₀ : ℝ := p₀ 2
    have hp₀_max : max (|x₀|) (|z₀|) = r_a := hp₀.1
    have hp₀_1 : p₀ 1 = c_s := hp₀.2
    have hx₀_le : |x₀| ≤ r_a := by rw [← hp₀_max]; exact le_max_left _ _
    have hz₀_le : |z₀| ≤ r_a := by rw [← hp₀_max]; exact le_max_right _ _
    have hex_L : ∃ (ρ : ℝ) (L : R3 → ℝ), 0 < ρ ∧ Continuous L ∧
        Set.InjOn L {q : R3 | q ∈ planarFrameBdry c_s r_a ∧
          |(q 0 - 2) - x₀| < ρ ∧ |q 2 - z₀| < ρ} := by
      by_cases hz_lt : |z₀| < r_a
      · have hx_eq : |x₀| = r_a := by
          rcases max_choice (|x₀|) (|z₀|) with h | h
          · exact h.symm.trans hp₀_max
          · linarith
        refine ⟨r_a - |z₀|, fun q => q 2, by linarith, hCont_coord 2, ?_⟩
        intro q₁ hq₁ q₂ hq₂ hLeq
        have hPin0 : ∀ q : R3, q ∈ planarFrameBdry c_s r_a ∧
            |(q 0 - 2) - x₀| < r_a - |z₀| ∧ |q 2 - z₀| < r_a - |z₀| → q 0 = p₀ 0 := by
          rintro q ⟨⟨hq_max, _⟩, hqx, hqz⟩
          have hq2_lt : |q 2| < r_a := by
            have htri : |q 2| ≤ |z₀| + |q 2 - z₀| := by
              simpa [ add_sub_cancel ] using abs_add_le z₀ (q 2 - z₀)
            linarith
          have hq0_abs : |q 0 - 2| = |x₀| := by
            have hq0_ra : |q 0 - 2| = r_a := by
              rcases max_choice (|q 0 - 2|) (|q 2|) with h | h
              · exact h.symm.trans hq_max
              · linarith
            exact hq0_ra.trans hx_eq.symm
          rcases abs_eq_abs.mp hq0_abs with hpos | hneg
          · dsimp [x₀] at hpos; linarith
          · exfalso
            have hdiff : |(q 0 - 2) - x₀| = 2 * r_a := by
              rw [hneg, show -x₀ - x₀ = -(2 * x₀) by ring, abs_neg, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), hx_eq]
            have hz_nn : 0 ≤ |z₀| := abs_nonneg z₀
            linarith
        ext i; fin_cases i
        · exact (hPin0 q₁ hq₁).trans (hPin0 q₂ hq₂).symm
        · exact hq₁.1.2.trans hq₂.1.2.symm
        · exact hLeq
      · by_cases hx_lt : |x₀| < r_a
        · have hz_eq : |z₀| = r_a := by
            rcases max_choice (|x₀|) (|z₀|) with h | h
            · linarith
            · exact h.symm.trans hp₀_max
          refine ⟨r_a - |x₀|, fun q => q 0, by linarith, hCont_coord 0, ?_⟩
          intro q₁ hq₁ q₂ hq₂ hLeq
          have hPin2 : ∀ q : R3, q ∈ planarFrameBdry c_s r_a ∧
              |(q 0 - 2) - x₀| < r_a - |x₀| ∧ |q 2 - z₀| < r_a - |x₀| → q 2 = p₀ 2 := by
            rintro q ⟨⟨hq_max, _⟩, hqx, hqz⟩
            have hq0_lt : |q 0 - 2| < r_a := by
              have htri : |q 0 - 2| ≤ |x₀| + |(q 0 - 2) - x₀| := by
                simpa [add_sub_cancel] using abs_add_le x₀ ((q 0 - 2) - x₀)
              linarith
            have hq2_abs : |q 2| = |z₀| := by
              have hq2_ra : |q 2| = r_a := by
                rcases max_choice (|q 0 - 2|) (|q 2|) with h | h
                · linarith
                · exact h.symm.trans hq_max
              exact hq2_ra.trans hz_eq.symm
            rcases abs_eq_abs.mp hq2_abs with hpos | hneg
            · exact hpos
            · exfalso
              have hdiff : |q 2 - z₀| = 2 * r_a := by
                rw [hneg, show -z₀ - z₀ = -(2 * z₀) by ring, abs_neg, abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 2), hz_eq]
              have hx_nn : 0 ≤ |x₀| := abs_nonneg x₀
              linarith
          ext i; fin_cases i
          · exact hLeq
          · exact hq₁.1.2.trans hq₂.1.2.symm
          · exact (hPin2 q₁ hq₁).trans (hPin2 q₂ hq₂).symm
        · have hx_eq : |x₀| = r_a := le_antisymm hx₀_le (not_lt.mp hx_lt)
          have hz_eq : |z₀| = r_a := le_antisymm hz₀_le (not_lt.mp hz_lt)
          let εx : ℝ := if 0 ≤ x₀ then 1 else -1
          let εz : ℝ := if 0 ≤ z₀ then 1 else -1
          have hεx_or : εx = 1 ∨ εx = -1 := by
            dsimp [εx]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hεz_or : εz = 1 ∨ εz = -1 := by
            dsimp [εz]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hεx_sq : εx * εx = 1 := by rcases hεx_or with h | h <;> rw [h] <;> norm_num
          have hεz_sq : εz * εz = 1 := by rcases hεz_or with h | h <;> rw [h] <;> norm_num
          have hεx_abs : |εx| = 1 := by rcases hεx_or with h | h <;> rw [h] <;> norm_num
          have hεz_abs : |εz| = 1 := by rcases hεz_or with h | h <;> rw [h] <;> norm_num
          have hx₀_rep : x₀ = εx * r_a := by
            dsimp [εx]
            split_ifs with h
            · rw [one_mul, ← hx_eq, abs_of_nonneg h]
            · rw [neg_one_mul, ← hx_eq, abs_of_neg (not_le.mp h)]; ring
          have hz₀_rep : z₀ = εz * r_a := by
            dsimp [εz]
            split_ifs with h
            · rw [one_mul, ← hz_eq, abs_of_nonneg h]
            · rw [neg_one_mul, ← hz_eq, abs_of_neg (not_le.mp h)]; ring
          let L : R3 → ℝ := fun q => εx * (q 0 - 2) - εz * (q 2)
          have hContL : Continuous L :=
            (continuous_const.mul ((hCont_coord 0).sub continuous_const)).sub
              (continuous_const.mul (hCont_coord 2))
          refine ⟨r_a, L, hra_pos, hContL, ?_⟩
          have hRecover : ∀ q : R3, q ∈ planarFrameBdry c_s r_a ∧
              |(q 0 - 2) - x₀| < r_a ∧ |q 2 - z₀| < r_a →
              (0 ≤ L q → q 0 = 2 + εx * r_a ∧ q 2 = εz * (r_a - L q)) ∧
              (L q < 0 → q 0 = 2 + εx * (r_a + L q) ∧ q 2 = εz * r_a) := by
            rintro q ⟨⟨hq_max, _⟩, hqx, hqz⟩
            have hqx' : |εx * (q 0 - 2) - r_a| < r_a := by
              have hEq : εx * (q 0 - 2) - r_a = εx * ((q 0 - 2) - x₀) := by
                rcases hεx_or with h | h <;> rw [hx₀_rep, h] <;> ring
              rw [hEq, abs_mul, hεx_abs, one_mul]
              exact hqx
            have hqz' : |εz * (q 2) - r_a| < r_a := by
              have hEq : εz * (q 2) - r_a = εz * (q 2 - z₀) := by
                rcases hεz_or with h | h <;> rw [hz₀_rep, h] <;> ring
              rw [hEq, abs_mul, hεz_abs, one_mul]
              exact hqz
            have hux_pos : 0 < εx * (q 0 - 2) := by linarith [(abs_lt.mp hqx').1]
            have huz_pos : 0 < εz * (q 2) := by linarith [(abs_lt.mp hqz').1]
            have hux_abs : |q 0 - 2| = εx * (q 0 - 2) := by
              calc |q 0 - 2| = 1 * |q 0 - 2| := (one_mul _).symm
                _ = |εx| * |q 0 - 2| := by rw [hεx_abs]
                _ = |εx * (q 0 - 2)| := (abs_mul _ _).symm
                _ = εx * (q 0 - 2) := abs_of_pos hux_pos
            have huz_abs : |q 2| = εz * (q 2) := by
              calc |q 2| = 1 * |q 2| := (one_mul _).symm
                _ = |εz| * |q 2| := by rw [hεz_abs]
                _ = |εz * (q 2)| := (abs_mul _ _).symm
                _ = εz * (q 2) := abs_of_pos huz_pos
            rw [hux_abs, huz_abs] at hq_max
            refine ⟨fun hL_nn => ?_, fun hL_neg => ?_⟩
            · have huz_le : εz * (q 2) ≤ εx * (q 0 - 2) := by dsimp [L] at hL_nn; linarith
              have hux_ra : εx * (q 0 - 2) = r_a := (max_eq_left huz_le).symm.trans hq_max
              have huz_val : εz * (q 2) = r_a - L q := by dsimp [L]; linarith
              refine ⟨?_, ?_⟩
              · linear_combination εx * hux_ra - (q 0 - 2) * hεx_sq
              · linear_combination εz * huz_val - (q 2) * hεz_sq
            · have hux_le : εx * (q 0 - 2) ≤ εz * (q 2) := by dsimp [L] at hL_neg; linarith
              have huz_ra : εz * (q 2) = r_a := (max_eq_right hux_le).symm.trans hq_max
              have hux_val : εx * (q 0 - 2) = r_a + L q := by dsimp [L]; linarith
              refine ⟨?_, ?_⟩
              · linear_combination εx * hux_val - (q 0 - 2) * hεx_sq
              · linear_combination εz * huz_ra - (q 2) * hεz_sq
          intro q₁ hq₁ q₂ hq₂ hLeq
          have hR1 := hRecover q₁ hq₁
          have hR2 := hRecover q₂ hq₂
          by_cases hL1 : 0 ≤ L q₁
          · have hL2 : 0 ≤ L q₂ := hLeq ▸ hL1
            obtain ⟨h10, h12⟩ := hR1.1 hL1
            obtain ⟨h20, h22⟩ := hR2.1 hL2
            ext i; fin_cases i
            · exact h10.trans h20.symm
            · exact hq₁.1.2.trans hq₂.1.2.symm
            · exact (h12.trans (by rw [hLeq])).trans h22.symm
          · have hL1' : L q₁ < 0 := not_le.mp hL1
            have hL2' : L q₂ < 0 := hLeq ▸ hL1'
            obtain ⟨h10, h12⟩ := hR1.2 hL1'
            obtain ⟨h20, h22⟩ := hR2.2 hL2'
            ext i; fin_cases i
            · exact (h10.trans (by rw [hLeq])).trans h20.symm
            · exact hq₁.1.2.trans hq₂.1.2.symm
            · exact h12.trans h22.symm
    obtain ⟨ρ, L, hρ_pos, hCont_L, hInj_L⟩ := hex_L
    let U : Set R3 := {q : R3 | q ∈ planarFrameBdry c_s r_a ∧
      |(q 0 - 2) - x₀| < ρ ∧ |q 2 - z₀| < ρ}
    have hp₀_U : p₀ ∈ U := ⟨hp₀, by simp [x₀, hρ_pos], by simp [z₀, hρ_pos]⟩
    have hCoord_le_dist : ∀ (q : R3) (i : Fin 3), |q i - p₀ i| ≤ dist q p₀ := by
      intro q i
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (q - p₀) i
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hC1 0 h0_Icc ρ hρ_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hC2 0 h0_Icc ρ hρ_pos
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousOn_iff.mp hC3 0 h0_Icc ρ hρ_pos
    let t₀ : ℝ := min 1 (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
    have ht₀_pos : 0 < t₀ :=
      lt_min zero_lt_one (lt_min (half_pos hδ₁_pos) (lt_min (half_pos hδ₂_pos) (half_pos hδ₃_pos)))
    have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
    have ht₀_Ioc : t₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht₀_pos, ht₀_le1⟩
    have ht₀_lt1 : t₀ < δ₁ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁_pos)
    have ht₀_lt2 : t₀ < δ₂ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        (half_lt_self hδ₂_pos)
    have ht₀_lt3 : t₀ < δ₃ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        (half_lt_self hδ₃_pos)
    have hArcInU : ∀ (γ : ℝ → R3) (δ : ℝ),
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (planarFrameBdry c_s r_a) →
        γ 0 = p₀ → t₀ < δ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, dist t 0 < δ → dist (γ t) (γ 0) < ρ) →
        ∀ t ∈ Set.Icc (0 : ℝ) t₀, γ t ∈ U := by
      intro γ δ hM h0 htδ hBall t ⟨ht0, htt0⟩
      have ht_Icc1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, le_trans htt0 ht₀_le1⟩
      have hdist_t : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        exact lt_of_le_of_lt htt0 htδ
      have hd_γ : dist (γ t) p₀ < ρ := by rw [← h0]; exact hBall t ht_Icc1 hdist_t
      refine ⟨hM ht_Icc1, ?_, ?_⟩
      · have h0' := hCoord_le_dist (γ t) 0
        have heq0 : (γ t 0 - 2) - x₀ = γ t 0 - p₀ 0 := by dsimp [x₀]; ring
        rw [heq0]; exact lt_of_le_of_lt h0' hd_γ
      · exact lt_of_le_of_lt (hCoord_le_dist (γ t) 2) hd_γ
    have hU1 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, γ₁ t ∈ U := hArcInU γ₁ δ₁ hM1 h01 ht₀_lt1 hδ₁
    have hU2 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, γ₂ t ∈ U := hArcInU γ₂ δ₂ hM2 h02 ht₀_lt2 hδ₂
    have hU3 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, γ₃ t ∈ U := hArcInU γ₃ δ₃ hM3 h03 ht₀_lt3 hδ₃
    have hSub_t0 : Set.Icc (0 : ℝ) t₀ ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ ht => ⟨ht.1, le_trans ht.2 ht₀_le1⟩
    have hTwoOrd : ∀ (M : R3 → ℝ), Continuous M → Set.InjOn M U →
        ∀ (α β : ℝ → R3),
          ContinuousOn α (Set.Icc (0 : ℝ) t₀) →
          ContinuousOn β (Set.Icc (0 : ℝ) t₀) →
          (∀ t ∈ Set.Icc (0 : ℝ) t₀, α t ∈ U) →
          (∀ t ∈ Set.Icc (0 : ℝ) t₀, β t ∈ U) →
          α 0 = p₀ → β 0 = p₀ →
          Disjoint (α '' Set.Ioc (0 : ℝ) 1) (β '' Set.Ioc (0 : ℝ) 1) →
          M p₀ < M (α t₀) → M (α t₀) ≤ M (β t₀) → False := by
      intro M hCM hInjM α β _ hCβ hUα hUβ _ hβ0 hDisj hlt hle
      have hContMβ : ContinuousOn (fun s => M (β s)) (Set.Icc (0 : ℝ) t₀) :=
        hCM.comp_continuousOn hCβ
      have hMemVal : M (α t₀) ∈ Set.Icc (M (β 0)) (M (β t₀)) := by
        rw [hβ0]; exact ⟨le_of_lt hlt, hle⟩
      obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (le_of_lt ht₀_pos) hContMβ hMemVal
      have hs_ne0 : s ≠ 0 := by
        intro hs0
        change M (β s) = M (α t₀) at hs_eq
        rw [hs0, hβ0] at hs_eq
        exact absurd hs_eq (ne_of_lt hlt)
      have hs_pos : 0 < s := lt_of_le_of_ne hs_Icc.1 hs_ne0.symm
      have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs_pos, le_trans hs_Icc.2 ht₀_le1⟩
      have hEqPt : β s = α t₀ :=
        hInjM (hUβ s hs_Icc) (hUα t₀ ⟨le_of_lt ht₀_pos, le_rfl⟩) hs_eq
      exact Set.disjoint_left.mp hDisj ⟨t₀, ht₀_Ioc, rfl⟩ ⟨s, hs_Ioc, hEqPt⟩
    have hTwoSame : ∀ (M : R3 → ℝ), Continuous M → Set.InjOn M U →
        ∀ (α β : ℝ → R3),
          ContinuousOn α (Set.Icc (0 : ℝ) t₀) →
          ContinuousOn β (Set.Icc (0 : ℝ) t₀) →
          (∀ t ∈ Set.Icc (0 : ℝ) t₀, α t ∈ U) →
          (∀ t ∈ Set.Icc (0 : ℝ) t₀, β t ∈ U) →
          α 0 = p₀ → β 0 = p₀ →
          Disjoint (α '' Set.Ioc (0 : ℝ) 1) (β '' Set.Ioc (0 : ℝ) 1) →
          M p₀ < M (α t₀) → M p₀ < M (β t₀) → False := by
      intro M hCM hInjM α β hCα hCβ hUα hUβ hα0 hβ0 hDisj h1 h2
      rcases le_total (M (α t₀)) (M (β t₀)) with hle | hle
      · exact hTwoOrd M hCM hInjM α β hCα hCβ hUα hUβ hα0 hβ0 hDisj h1 hle
      · exact hTwoOrd M hCM hInjM β α hCβ hCα hUβ hUα hβ0 hα0 hDisj.symm h2 hle
    have hInj_negL : Set.InjOn (fun q => -L q) U :=
      fun _ h1 _ h2 heq => hInj_L h1 h2 (neg_inj.mp heq)
    have hC1_t0 : ContinuousOn γ₁ (Set.Icc (0 : ℝ) t₀) := hC1.mono hSub_t0
    have hC2_t0 : ContinuousOn γ₂ (Set.Icc (0 : ℝ) t₀) := hC2.mono hSub_t0
    have hC3_t0 : ContinuousOn γ₃ (Set.Icc (0 : ℝ) t₀) := hC3.mono hSub_t0
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) t₀ := ⟨le_of_lt ht₀_pos, le_rfl⟩
    obtain ⟨hne1, hne2, hne3⟩ := hNe t₀ ht₀_Ioc
    have hLne1 : L (γ₁ t₀) ≠ L p₀ := fun h => hne1 (hInj_L (hU1 t₀ ht₀_Icc) hp₀_U h)
    have hLne2 : L (γ₂ t₀) ≠ L p₀ := fun h => hne2 (hInj_L (hU2 t₀ ht₀_Icc) hp₀_U h)
    have hLne3 : L (γ₃ t₀) ≠ L p₀ := fun h => hne3 (hInj_L (hU3 t₀ ht₀_Icc) hp₀_U h)
    rcases lt_or_gt_of_ne hLne1 with h1 | h1 <;>
      rcases lt_or_gt_of_ne hLne2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne hLne3 with h3 | h3
    · exact hTwoSame (fun q => -L q) hCont_L.neg hInj_negL γ₁ γ₂ hC1_t0 hC2_t0
        hU1 hU2 h01 h02 hD12 (neg_lt_neg h1) (neg_lt_neg h2)
    · exact hTwoSame (fun q => -L q) hCont_L.neg hInj_negL γ₁ γ₂ hC1_t0 hC2_t0
        hU1 hU2 h01 h02 hD12 (neg_lt_neg h1) (neg_lt_neg h2)
    · exact hTwoSame (fun q => -L q) hCont_L.neg hInj_negL γ₁ γ₃ hC1_t0 hC3_t0
        hU1 hU3 h01 h03 hD13 (neg_lt_neg h1) (neg_lt_neg h3)
    · exact hTwoSame L hCont_L hInj_L γ₂ γ₃ hC2_t0 hC3_t0 hU2 hU3 h02 h03 hD23 h2 h3
    · exact hTwoSame (fun q => -L q) hCont_L.neg hInj_negL γ₂ γ₃ hC2_t0 hC3_t0
        hU2 hU3 h02 h03 hD23 (neg_lt_neg h2) (neg_lt_neg h3)
    · exact hTwoSame L hCont_L hInj_L γ₁ γ₃ hC1_t0 hC3_t0 hU1 hU3 h01 h03 hD13 h1 h3
    · exact hTwoSame L hCont_L hInj_L γ₁ γ₂ hC1_t0 hC2_t0 hU1 hU2 h01 h02 hD12 h1 h2
    · exact hTwoSame L hCont_L hInj_L γ₁ γ₂ hC1_t0 hC2_t0 hU1 hU2 h01 h02 hD12 h1 h2

  
  
  
  have hDirEdge_verts : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges L →
      ∃ t ∈ L, e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
               e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
               segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro L e he
    unfold annDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    have hmem : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl <;> simp
    refine ⟨t, ht, hmem.1, hmem.2, ?_⟩
    rw [← convexHull_pair]
    exact convexHull_mono (by intro x hx; rcases hx with rfl | rfl; exact hmem.1; exact hmem.2)

  have hMem_bdryEdges : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges L ↔ e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
    intro L e
    unfold annBdryEdges
    simp [List.mem_filter]

  have hNonCollin_distinct : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) → p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₀ := by
    intro p₀ p₁ p₂ hnc
    refine ⟨fun h => hnc ?_, fun h => hnc ?_, fun h => hnc ?_⟩
    · exact (collinear_pair ℝ p₁ p₂).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
    · exact (collinear_pair ℝ p₀ p₂).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
    · exact (collinear_pair ℝ p₀ p₁).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)

  have hNonCollin_hull_inter : ∀ (p₀ p₁ p₂ : R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (X Y : Set R3), X ⊆ {p₀, p₁, p₂} → Y ⊆ {p₀, p₁, p₂} →
      convexHull ℝ X ∩ convexHull ℝ Y ⊆ convexHull ℝ (X ∩ Y) := by
    intro p₀ p₁ p₂ hnc X Y hX hY y ⟨hyX, hyY⟩
    let barySet : Set R3 → Set R3 := fun Z =>
      {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        (0 < w₀ → p₀ ∈ Z) ∧ (0 < w₁ → p₁ ∈ Z) ∧ (0 < w₂ → p₂ ∈ Z) ∧
        z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}
    have hSub_bary : ∀ Z : Set R3, Z ⊆ {p₀, p₁, p₂} → convexHull ℝ Z ⊆ barySet Z := by
      intro Z hZ
      refine convexHull_min ?_ ?_
      · intro z hz
        rcases hZ hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun _ => hz, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun _ => hz, fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => hz, by simp⟩
      · rintro z₁ ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum, ha_p0, ha_p1, ha_p2, rfl⟩
          z₂ ⟨b₀, b₁, b₂, hb0, hb1, hb2, hb_sum, hb_p0, hb_p1, hb_p2, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          by positivity, by positivity, by positivity,
          by linear_combination α * ha_sum + β * hb_sum + hαβ,
          fun hpos => ?_, fun hpos => ?_, fun hpos => ?_,
          by module⟩
        · by_contra hnp
          have h1 : a₀ = 0 := le_antisymm (le_of_not_gt (mt ha_p0 hnp)) ha0
          have h2 : b₀ = 0 := le_antisymm (le_of_not_gt (mt hb_p0 hnp)) hb0
          rw [h1, h2] at hpos; norm_num at hpos
        · by_contra hnp
          have h1 : a₁ = 0 := le_antisymm (le_of_not_gt (mt ha_p1 hnp)) ha1
          have h2 : b₁ = 0 := le_antisymm (le_of_not_gt (mt hb_p1 hnp)) hb1
          rw [h1, h2] at hpos; norm_num at hpos
        · by_contra hnp
          have h1 : a₂ = 0 := le_antisymm (le_of_not_gt (mt ha_p2 hnp)) ha2
          have h2 : b₂ = 0 := le_antisymm (le_of_not_gt (mt hb_p2 hnp)) hb2
          rw [h1, h2] at hpos; norm_num at hpos
    have hBary_sub : ∀ Z : Set R3, barySet Z ⊆ convexHull ℝ Z := by
      rintro Z _ ⟨w₀, w₁, w₂, hw0, hw1, hw2, hw_sum, hp0Z, hp1Z, hp2Z, rfl⟩
      have hTwo : ∀ {u₁ u₂ : R3} {c₁ c₂ : ℝ},
          0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ = 1 → (0 < c₁ → u₁ ∈ Z) → (0 < c₂ → u₂ ∈ Z) →
          c₁ • u₁ + c₂ • u₂ ∈ convexHull ℝ Z := by
        intro u₁ u₂ c₁ c₂ hc1 hc2 hc_sum hu1 hu2
        rcases eq_or_lt_of_le hc1 with rfl | hc1_pos
        · have hc2_eq : c₂ = 1 := by linarith
          subst hc2_eq; simp only [zero_smul, one_smul, zero_add]
          exact subset_convexHull ℝ Z (hu2 zero_lt_one)
        · rcases eq_or_lt_of_le hc2 with rfl | hc2_pos
          · have hc1_eq : c₁ = 1 := by linarith
            subst hc1_eq; simp only [zero_smul, one_smul, add_zero]
            exact subset_convexHull ℝ Z (hu1 zero_lt_one)
          · exact convex_convexHull ℝ Z (subset_convexHull ℝ Z (hu1 hc1_pos))
              (subset_convexHull ℝ Z (hu2 hc2_pos)) hc1 hc2 hc_sum
      rcases eq_or_lt_of_le hw0 with rfl | hw0_pos
      · simp only [zero_smul, zero_add]
        exact hTwo hw1 hw2 (by linarith) hp1Z hp2Z
      · rcases eq_or_lt_of_le (add_nonneg hw1 hw2) with h12_zero | h12_pos
        · have hw1_z : w₁ = 0 := by linarith
          have hw2_z : w₂ = 0 := by linarith
          have hw0_1 : w₀ = 1 := by linarith
          rw [hw1_z, hw2_z, hw0_1]; simp only [one_smul, zero_smul, add_zero]
          exact subset_convexHull ℝ Z (hp0Z hw0_pos)
        · let s : ℝ := w₁ + w₂
          have hs_ne : s ≠ 0 := ne_of_gt h12_pos
          have hq_mem : (w₁ / s) • p₁ + (w₂ / s) • p₂ ∈ convexHull ℝ Z :=
            hTwo (div_nonneg hw1 (le_of_lt h12_pos)) (div_nonneg hw2 (le_of_lt h12_pos))
              (by dsimp [s]; rw [← add_div, div_self hs_ne])
              (fun h => hp1Z ((div_pos_iff_of_pos_right h12_pos).mp h))
              (fun h => hp2Z ((div_pos_iff_of_pos_right h12_pos).mp h))
          have hcomb := convex_convexHull ℝ Z (subset_convexHull ℝ Z (hp0Z hw0_pos)) hq_mem
            hw0 (le_of_lt h12_pos) (by linarith)
          have hEqVec : w₀ • p₀ + s • ((w₁ / s) • p₁ + (w₂ / s) • p₂) =
              w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
                mul_div_cancel₀ _ hs_ne, add_assoc]
          rwa [← hEqVec]
    obtain ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum, ha_p0, ha_p1, ha_p2, hya⟩ :=
      hSub_bary X hX hyX
    obtain ⟨b₀, b₁, b₂, hb0, hb1, hb2, hb_sum, hb_p0, hb_p1, hb_p2, hyb⟩ :=
      hSub_bary Y hY hyY
    have hLin : (a₁ - b₁) • (p₁ - p₀) + (a₂ - b₂) • (p₂ - p₀) = 0 := by
      have ha0_eq : a₀ = 1 - a₁ - a₂ := by linarith
      have hb0_eq : b₀ = 1 - b₁ - b₂ := by linarith
      have heq : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = b₀ • p₀ + b₁ • p₁ + b₂ • p₂ :=
        hya.symm.trans hyb
      rw [ha0_eq, hb0_eq] at heq
      calc (a₁ - b₁) • (p₁ - p₀) + (a₂ - b₂) • (p₂ - p₀)
          = ((1 - a₁ - a₂) • p₀ + a₁ • p₁ + a₂ • p₂) -
            ((1 - b₁ - b₂) • p₀ + b₁ • p₁ + b₂ • p₂) := by module
        _ = 0 := sub_eq_zero.mpr heq
    have hc1_zero : a₁ - b₁ = 0 := by
      by_contra hc1
      apply hnc
      rw [collinear_iff_of_mem (Set.mem_insert p₀ _)]
      refine ⟨p₂ - p₀, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq]; exact ⟨0, by simp⟩
      · rw [hp_eq]
        refine ⟨-(a₂ - b₂) / (a₁ - b₁), ?_⟩
        have h1 : (a₁ - b₁) • (p₁ - p₀) = -(a₂ - b₂) • (p₂ - p₀) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hLin
        have h2 := congr_arg ((a₁ - b₁)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hc1, smul_smul, inv_mul_eq_div] at h2
        have h3 : p₁ = (-(a₂ - b₂) / (a₁ - b₁)) • (p₂ - p₀) + p₀ := eq_add_of_sub_eq h2
        simp [h3]
      · rw [hp_eq]; exact ⟨1, by simp⟩
    have hc2_zero : a₂ - b₂ = 0 := by
      by_contra hc2
      apply hnc
      rw [collinear_iff_of_mem (Set.mem_insert p₀ _)]
      refine ⟨p₁ - p₀, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq]; exact ⟨0, by simp⟩
      · rw [hp_eq]; exact ⟨1, by simp⟩
      · rw [hp_eq]
        refine ⟨-(a₁ - b₁) / (a₂ - b₂), ?_⟩
        have h1 : (a₂ - b₂) • (p₂ - p₀) = -(a₁ - b₁) • (p₁ - p₀) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hLin
        have h2 := congr_arg ((a₂ - b₂)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hc2, smul_smul, inv_mul_eq_div] at h2
        have h3 : p₂ = (-(a₁ - b₁) / (a₂ - b₂)) • (p₁ - p₀) + p₀ := eq_add_of_sub_eq h2
        simp [h3]
    have hb1_eq : b₁ = a₁ := by linarith
    have hb2_eq : b₂ = a₂ := by linarith
    have hb0_eq : b₀ = a₀ := by linarith
    exact hBary_sub (X ∩ Y) ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum,
      fun h => ⟨ha_p0 h, hb_p0 (hb0_eq ▸ h)⟩,
      fun h => ⟨ha_p1 h, hb_p1 (hb1_eq ▸ h)⟩,
      fun h => ⟨ha_p2 h, hb_p2 (hb2_eq ▸ h)⟩, hya⟩

  have hSpokeDisj : ∀ (v x₁ x₂ : R3),
      x₁ ≠ v → x₂ ≠ v → x₁ ≠ x₂ →
      (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
        x₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)) →
      (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
        x₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) →
      ∀ s₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioc (0 : ℝ) 1,
        (1 - s₁) • v + s₁ • x₁ ≠ (1 - s₂) • v + s₂ • x₂ := by
    rintro v x₁ x₂ hx₁v hx₂v hx₁x₂ ⟨t₁, ht₁, hvt₁, hx₁t₁⟩ ⟨t₂, ht₂, hvt₂, hx₂t₂⟩
      s₁ ⟨hs₁0, hs₁1⟩ s₂ ⟨hs₂0, hs₂1⟩ hEq
    let y : R3 := (1 - s₁) • v + s₁ • x₁
    have hy_ne_v : y ≠ v := by
      intro hyv
      have hsub : s₁ • (x₁ - v) = 0 := by
        calc s₁ • (x₁ - v) = ((1 - s₁) • v + s₁ • x₁) - v := by module
          _ = y - v := rfl
          _ = 0 := sub_eq_zero.mpr hyv
      rcases smul_eq_zero.mp hsub with hs0 | hxv
      · linarith
      · exact hx₁v (sub_eq_zero.mp hxv)
    have hy_seg1 : y ∈ convexHull ℝ ({v, x₁} : Set R3) :=
      convex_convexHull ℝ ({v, x₁} : Set R3)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (le_of_lt hs₁0) (by ring)
    have hy_seg2 : y ∈ convexHull ℝ ({v, x₂} : Set R3) := by
      change (1 - s₁) • v + s₁ • x₁ ∈ _
      rw [hEq]
      exact convex_convexHull ℝ ({v, x₂} : Set R3)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (le_of_lt hs₂0) (by ring)
    have hSub1 : ({v, x₁} : Set R3) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := by
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hSub2 : ({v, x₂} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hy_t12 : y ∈ convexHull ℝ
        (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hOri_S.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨convexHull_mono hSub1 hy_seg1, convexHull_mono hSub2 hy_seg2⟩
    have hy_in1 := hNonCollin_hull_inter t₁.1 t₁.2.1 t₁.2.2 (hOri_S.2.2.1 t₁ ht₁)
      ({v, x₁} : Set R3) (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})
      hSub1 Set.inter_subset_left ⟨hy_seg1, hy_t12⟩
    have hx₁_t2 : x₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      by_contra hnx₁
      have hSubV : ({v, x₁} : Set R3) ∩
          (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆ {v} := by
        rintro z ⟨hz1, _, hzt₂⟩
        rcases hz1 with hzv | hzx₁
        · exact Set.mem_singleton_iff.mpr hzv
        · exact absurd (hzx₁ ▸ hzt₂) hnx₁
      have hyv := convexHull_mono hSubV hy_in1
      rw [convexHull_singleton, Set.mem_singleton_iff] at hyv
      exact hy_ne_v hyv
    have hSub1_t2 : ({v, x₁} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
      intro z hz; rcases hz with rfl | rfl; exact hvt₂; exact hx₁_t2
    have hy_in2 := hNonCollin_hull_inter t₂.1 t₂.2.1 t₂.2.2 (hOri_S.2.2.1 t₂ ht₂)
      ({v, x₁} : Set R3) ({v, x₂} : Set R3) hSub1_t2 hSub2 ⟨hy_seg1, hy_seg2⟩
    have hInter_v : ({v, x₁} : Set R3) ∩ {v, x₂} ⊆ {v} := by
      rintro z ⟨hz1, hz2⟩
      rcases hz1 with hzv | hzx₁ <;> rcases hz2 with hzv2 | hzx₂
      · exact Set.mem_singleton_iff.mpr hzv
      · exact Set.mem_singleton_iff.mpr hzv
      · exact Set.mem_singleton_iff.mpr hzv2
      · exfalso; exact hx₁x₂ (hzx₁.symm.trans hzx₂)
    have hyv := convexHull_mono hInter_v hy_in2
    rw [convexHull_singleton, Set.mem_singleton_iff] at hyv
    exact hy_ne_v hyv

  have hBdrySegProps : ∀ (L : List AnnTri3), IsOrientedTriSurf2 L →
      (∀ e ∈ annBdryEdges L, e.1 ≠ e.2) ∧
      (∀ e₁ ∈ annBdryEdges L, ∀ e₂ ∈ annBdryEdges L, e₁ ≠ e₂ →
        Disjoint (openSegment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2)) := by
    intro L hOriL
    have hEdgeNe : ∀ e ∈ annBdryEdges L, e.1 ≠ e.2 := by
      intro e he
      have he_dir : e ∈ annDirEdges L := ((hMem_bdryEdges L e).mp he).1
      unfold annDirEdges at he_dir
      rw [List.mem_flatMap] at he_dir
      rcases he_dir with ⟨t, ht, he_t⟩
      obtain ⟨h12, h23, h31⟩ := hNonCollin_distinct (hOriL.2.2.1 t ht)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl
      · exact h12
      · exact h23
      · exact h31
    refine ⟨hEdgeNe, fun e₁ he₁ e₂ he₂ hne_e => ?_⟩
    rw [Set.disjoint_left]
    intro y hy_open hy_seg2
    have he₁_ne : e₁.1 ≠ e₁.2 := hEdgeNe e₁ he₁
    have hy_seg1 : y ∈ segment ℝ e₁.1 e₁.2 := openSegment_subset_segment ℝ e₁.1 e₁.2 hy_open
    have hy_ne_ends : y ≠ e₁.1 ∧ y ≠ e₁.2 := by
      rcases hy_open with ⟨c₁, c₂, hc₁, hc₂, hsum, rfl⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hsub : c₂ • (e₁.2 - e₁.1) = 0 := by
          calc c₂ • (e₁.2 - e₁.1) = (c₁ • e₁.1 + c₂ • e₁.2) - (c₁ + c₂) • e₁.1 := by module
            _ = e₁.1 - (1 : ℝ) • e₁.1 := by rw [h, hsum]
            _ = 0 := by simp
        rcases smul_eq_zero.mp hsub with hc₂0 | hba
        · linarith
        · exact he₁_ne (sub_eq_zero.mp hba).symm
      · have hsub : c₁ • (e₁.1 - e₁.2) = 0 := by
          calc c₁ • (e₁.1 - e₁.2) = (c₁ • e₁.1 + c₂ • e₁.2) - (c₁ + c₂) • e₁.2 := by module
            _ = e₁.2 - (1 : ℝ) • e₁.2 := by rw [h, hsum]
            _ = 0 := by simp
        rcases smul_eq_zero.mp hsub with hc₁0 | hab
        · linarith
        · exact he₁_ne (sub_eq_zero.mp hab)
    have he₁_bdry := (hMem_bdryEdges L e₁).mp he₁
    have he₂_bdry := (hMem_bdryEdges L e₂).mp he₂
    obtain ⟨t₁, ht₁, he11, he12, hseg1_t1⟩ := hDirEdge_verts L e₁ he₁_bdry.1
    obtain ⟨t₂, ht₂, he21, he22, hseg2_t2⟩ := hDirEdge_verts L e₂ he₂_bdry.1
    have hy_hull1 : y ∈ convexHull ℝ ({e₁.1, e₁.2} : Set R3) := by rwa [convexHull_pair]
    have hy_hull2 : y ∈ convexHull ℝ ({e₂.1, e₂.2} : Set R3) := by rwa [convexHull_pair]
    have hSub1 : ({e₁.1, e₁.2} : Set R3) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := by
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hSub2 : ({e₂.1, e₂.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hy_t12 : y ∈ convexHull ℝ
        (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hOriL.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨hseg1_t1 hy_seg1, hseg2_t2 hy_seg2⟩
    have hy_in1 := hNonCollin_hull_inter t₁.1 t₁.2.1 t₁.2.2 (hOriL.2.2.1 t₁ ht₁)
      ({e₁.1, e₁.2} : Set R3) (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})
      hSub1 Set.inter_subset_left ⟨hy_hull1, hy_t12⟩
    have he11_t2 : e₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      by_contra hn
      have hSubE : ({e₁.1, e₁.2} : Set R3) ∩
          (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆ {e₁.2} := by
        rintro z ⟨rfl | rfl, _, hzt₂⟩
        · exact absurd hzt₂ hn
        · exact Set.mem_singleton e₁.2
      have hye := convexHull_mono hSubE hy_in1
      rw [convexHull_singleton, Set.mem_singleton_iff] at hye
      exact hy_ne_ends.2 hye
    have he12_t2 : e₁.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      by_contra hn
      have hSubE : ({e₁.1, e₁.2} : Set R3) ∩
          (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆ {e₁.1} := by
        rintro z ⟨rfl | rfl, _, hzt₂⟩
        · exact Set.mem_singleton e₁.1
        · exact absurd hzt₂ hn
      have hye := convexHull_mono hSubE hy_in1
      rw [convexHull_singleton, Set.mem_singleton_iff] at hye
      exact hy_ne_ends.1 hye
    have hSub1_t2 : ({e₁.1, e₁.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
      intro z hz; rcases hz with rfl | rfl; exact he11_t2; exact he12_t2
    have hy_in2 := hNonCollin_hull_inter t₂.1 t₂.2.1 t₂.2.2 (hOriL.2.2.1 t₂ ht₂)
      ({e₁.1, e₁.2} : Set R3) ({e₂.1, e₂.2} : Set R3) hSub1_t2 hSub2 ⟨hy_hull1, hy_hull2⟩
    have he11_e2 : e₁.1 ∈ ({e₂.1, e₂.2} : Set R3) := by
      by_contra hn
      have hSubE : ({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2} ⊆ {e₁.2} := by
        rintro z ⟨rfl | rfl, hze₂⟩
        · exact absurd hze₂ hn
        · exact Set.mem_singleton e₁.2
      have hye := convexHull_mono hSubE hy_in2
      rw [convexHull_singleton, Set.mem_singleton_iff] at hye
      exact hy_ne_ends.2 hye
    have he12_e2 : e₁.2 ∈ ({e₂.1, e₂.2} : Set R3) := by
      by_contra hn
      have hSubE : ({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2} ⊆ {e₁.1} := by
        rintro z ⟨rfl | rfl, hze₂⟩
        · exact Set.mem_singleton e₁.1
        · exact absurd hze₂ hn
      have hye := convexHull_mono hSubE hy_in2
      rw [convexHull_singleton, Set.mem_singleton_iff] at hye
      exact hy_ne_ends.1 hye
    rcases he11_e2 with h1 | h1 <;> rcases he12_e2 with h2 | h2
    · exact he₁_ne (h1.trans h2.symm)
    · exact hne_e (Prod.ext h1 h2)
    · have he₂_eq : e₂ = (e₁.2, e₁.1) := Prod.ext h2.symm h1.symm
      exact he₁_bdry.2 (he₂_eq ▸ he₂_bdry.1)
    · exact he₁_ne (h1.trans h2.symm)

  
  
  
  have hInnerDotCross : ∀ a b d : R3, inner ℝ (crossR3 a b) d = det3Vec d a b := by
    intro a b d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hMulMaxNonneg : ∀ {s x y : ℝ}, 0 ≤ s → max (s * x) (s * y) = s * max x y := by
    intro s x y hs
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, max_eq_right (mul_le_mul_of_nonneg_left hxy hs)]
    · rw [max_eq_left hyx, max_eq_left (mul_le_mul_of_nonneg_left hyx hs)]

  have hSeamCollarLimits : ∀ u ∈ planarFrameBdry c_s r_a,
      (∃ x_seq : ℕ → R3,
        Filter.Tendsto x_seq Filter.atTop (nhds (β_in u)) ∧
        ∀ n : ℕ, x_seq n ∈ W_core ∧ Ψ_K (x_seq n) ≤ 3 / 4 ∧
          Φ_bic (x_seq n) = sgn * (1 / 2) ∧ plTorusDist (Φ_col (x_seq n)) < r_a) ∧
      (∃ y_seq : ℕ → R3,
        Filter.Tendsto y_seq Filter.atTop (nhds (β_in u)) ∧
        ∀ n : ℕ, y_seq n ∈ W_core ∧ Ψ_K (y_seq n) ≤ 3 / 4 ∧
          Φ_bic (y_seq n) = sgn * (1 / 2) ∧ r_a < plTorusDist (Φ_col (y_seq n))) := by
    rintro u ⟨hu_max, hu1⟩
    let d_u : R3 := BraidClosure.mkR3 (u 0 - 2) 0 (u 2)
    let v : ℝ → R3 := fun s => u + ((s - r_a) / r_a) • d_u
    have hra_ne : r_a ≠ 0 := ne_of_gt hra_pos
    have hCont_v : Continuous v :=
      continuous_const.add (((continuous_id.sub continuous_const).div_const r_a).smul continuous_const)
    have hv_ra : v r_a = u := by simp [v]
    have hv_coords : ∀ s : ℝ,
        (v s) 0 - 2 = (s / r_a) * (u 0 - 2) ∧
        (v s) 1 = c_s ∧
        (v s) 2 = (s / r_a) * (u 2) := by
      intro s
      have hdu0 : d_u 0 = u 0 - 2 := by simp [d_u, BraidClosure.mkR3]
      have hdu1 : d_u 1 = 0 := by simp [d_u, BraidClosure.mkR3]
      have hdu2 : d_u 2 = u 2 := by simp [d_u, BraidClosure.mkR3]
      refine ⟨?_, ?_, ?_⟩
      · change (u 0 + ((s - r_a) / r_a) * d_u 0) - 2 = (s / r_a) * (u 0 - 2)
        rw [hdu0]; field_simp [hra_ne]; ring
      · change u 1 + ((s - r_a) / r_a) * d_u 1 = c_s
        rw [hdu1, hu1]; ring
      · change u 2 + ((s - r_a) / r_a) * d_u 2 = (s / r_a) * (u 2)
        rw [hdu2]; field_simp [hra_ne]; ring
    have hv_props : ∀ s : ℝ, r₁ ≤ s → s ≤ r_b →
        1 < (v s) 0 ∧
        plTorusDist (v s) = s ∧
        v s ∈ plTorusShell (1 / 4) (5 / 16) ∧
        β_in (v s) ∈ W_core ∧
        Φ_col (β_in (v s)) = v s := by
      intro s hs_lo hs_hi
      have hs_pos : 0 < s := lt_of_lt_of_le hr₁_pos hs_lo
      have hs_ra_nn : 0 ≤ s / r_a := div_nonneg (le_of_lt hs_pos) (le_of_lt hra_pos)
      obtain ⟨hv0_eq, hv1_eq, hv2_eq⟩ := hv_coords s
      have hv_max : max (|(v s) 0 - 2|) (|(v s) 2|) = s := by
        rw [hv0_eq, hv2_eq, abs_mul, abs_mul, abs_of_nonneg hs_ra_nn,
            hMulMaxNonneg hs_ra_nn, hu_max, div_mul_cancel₀ s hra_ne]
      have hmax_516 : max (|(v s) 0 - 2|) (|(v s) 2|) ≤ 5 / 16 := by
        rw [hv_max]; linarith
      have hd := (hDist_of_max_le (v s) hv1_eq hmax_516).2
      have htd_eq : plTorusDist (v s) = s := hd.trans hv_max
      have hv0_abs : |(v s) 0 - 2| ≤ 5 / 16 := le_trans (le_max_left _ _) hmax_516
      have hv0_gt1 : 1 < (v s) 0 := by linarith [(abs_le.mp hv0_abs).1]
      have hv_sh : v s ∈ plTorusShell (1 / 4) (5 / 16) :=
        ⟨by rw [htd_eq]; linarith, by rw [htd_eq]; linarith⟩
      have hInv := hInv_βin (v s) hv_sh
      have hCore : β_in (v s) ∈ W_core :=
        ⟨hMaps_βin hv_sh,
         by rw [hInv, htd_eq]; exact hs_lo,
         by rw [hInv, htd_eq]; linarith⟩
      exact ⟨hv0_gt1, htd_eq, hv_sh, hCore, hInv⟩
    have hu_shell : u ∈ plTorusShell (1 / 4) (5 / 16) := by
      rw [← hv_ra]
      exact (hv_props r_a (le_of_lt hr₁_ra) (le_of_lt hra_rb)).2.2.1
    have hInv_atTop : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

    
    have hInward : ∃ x_seq : ℕ → R3,
        Filter.Tendsto x_seq Filter.atTop (nhds (β_in u)) ∧
        ∀ n : ℕ, x_seq n ∈ W_core ∧ Ψ_K (x_seq n) ≤ 3 / 4 ∧
          Φ_bic (x_seq n) = sgn * (1 / 2) ∧ plTorusDist (Φ_col (x_seq n)) < r_a := by
      let t_seq : ℕ → ℝ := fun n => r_a - (r_a - r₁) / ((n : ℝ) + 2)
      let x_seq : ℕ → R3 := fun n => β_in (v (t_seq n))
      have ht_bounds : ∀ n : ℕ, r₁ < t_seq n ∧ t_seq n < r_a := by
        intro n
        have hn_ge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv_pos : 0 < (r_a - r₁) / ((n : ℝ) + 2) := div_pos (by linarith) hn_pos
        have hdiv_lt : (r_a - r₁) / ((n : ℝ) + 2) < r_a - r₁ := by
          rw [div_lt_iff₀ hn_pos]; nlinarith
        exact ⟨by dsimp [t_seq]; linarith, by dsimp [t_seq]; linarith⟩
      have ht_tend : Filter.Tendsto t_seq Filter.atTop (nhds r_a) := by
        simpa only [sub_zero] using
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hInv_atTop)
      have hv_tend : Filter.Tendsto (fun n => v (t_seq n)) Filter.atTop (nhds u) := by
        rw [← hv_ra]
        exact hCont_v.continuousAt.tendsto.comp ht_tend
      have hv_nhdsW : Filter.Tendsto (fun n => v (t_seq n)) Filter.atTop
          (nhdsWithin u (plTorusShell (1 / 4) (5 / 16))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
          (Filter.Eventually.of_forall fun n =>
            (hv_props (t_seq n) (le_of_lt (ht_bounds n).1)
              (le_of_lt (lt_trans (ht_bounds n).2 hra_rb))).2.2.1)
      have hx_tend : Filter.Tendsto x_seq Filter.atTop (nhds (β_in u)) :=
        (hCont_βin u hu_shell).tendsto.comp hv_nhdsW
      refine ⟨x_seq, hx_tend, fun n => ?_⟩
      obtain ⟨hr₁_tn, htn_ra⟩ := ht_bounds n
      obtain ⟨hv0_gt1, htd_tn, _, hx_core, hΦ_x⟩ :=
        hv_props (t_seq n) (le_of_lt hr₁_tn) (le_of_lt (lt_trans htn_ra hra_rb))
      have hr_x : plTorusDist (Φ_col (x_seq n)) = t_seq n := by
        dsimp [x_seq]; rw [hΦ_x, htd_tn]
      obtain ⟨hΨ_x, hΦb_x⟩ :=
        ((hFlat_blend (x_seq n) hx_core (Or.inl (by rw [hr_x]; exact le_of_lt htn_ra))).2
          sgn hsgn).mpr
          ⟨by dsimp [x_seq]; rw [hΦ_x]; linarith,
           by dsimp [x_seq]; rw [hΦ_x, (hv_coords (t_seq n)).2.1]⟩
      exact ⟨hx_core, hΨ_x, hΦb_x, by rw [hr_x]; exact htn_ra⟩

    
    have hOutward : ∃ y_seq : ℕ → R3,
        Filter.Tendsto y_seq Filter.atTop (nhds (β_in u)) ∧
        ∀ n : ℕ, y_seq n ∈ W_core ∧ Ψ_K (y_seq n) ≤ 3 / 4 ∧
          Φ_bic (y_seq n) = sgn * (1 / 2) ∧ r_a < plTorusDist (Φ_col (y_seq n)) := by
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hsgn_eta_abs : |sgn * η₀| = η₀ := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hη₀_pos]
      
      let z₀ : R3 := β_in u
      have hz₀_props := hv_props r_a (le_of_lt hr₁_ra) (le_of_lt hra_rb)
      rw [hv_ra] at hz₀_props
      obtain ⟨_, hu_td, _, hz₀_core, hΦ_z₀⟩ := hz₀_props
      have hΨ_z₀_ge : 1 / 2 ≤ Ψ_K z₀ := by
        refine (hFlat_blend z₀ hz₀_core (Or.inl (by rw [hΦ_z₀, hu_td]))).1.mpr (Or.inr ?_)
        rw [hΦ_z₀, hu1, show c_s - c = sgn * η₀ by dsimp [c_s]; ring, hsgn_eta_abs]
      have hz₀_MK : z₀ ∈ M_K := ⟨hz₀_core, hΨ_z₀_ge⟩
      have hρ_z₀ : ρ_out z₀ = z₀ := hId_ρ z₀ hz₀_MK
      have hz₀_not_F : z₀ ∉ F_core := by
        intro hF
        have h0 := (hZero_Ψ z₀ hz₀_core).mpr hF
        linarith
      have hz₀_dom : z₀ ∈ W_core \ F_core := ⟨hz₀_core, hz₀_not_F⟩

      let s_seq : ℕ → ℝ := fun n => r_a + (r_b - r_a) / ((n : ℝ) + 2)
      let z_seq : ℕ → R3 := fun n => β_in (v (s_seq n))
      let y_seq : ℕ → R3 := fun n => ρ_out (z_seq n)
      have hs_bounds : ∀ n : ℕ, r_a < s_seq n ∧ s_seq n < r_b := by
        intro n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv_pos : 0 < (r_b - r_a) / ((n : ℝ) + 2) := div_pos (by linarith) hn_pos
        have hdiv_lt : (r_b - r_a) / ((n : ℝ) + 2) < r_b - r_a := by
          rw [div_lt_iff₀ hn_pos]; nlinarith
        exact ⟨by dsimp [s_seq]; linarith, by dsimp [s_seq]; linarith⟩
      have hs_tend : Filter.Tendsto s_seq Filter.atTop (nhds r_a) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hInv_atTop)
      have hvs_tend : Filter.Tendsto (fun n => v (s_seq n)) Filter.atTop (nhds u) := by
        rw [← hv_ra]
        exact hCont_v.continuousAt.tendsto.comp hs_tend
      have hvs_nhdsW : Filter.Tendsto (fun n => v (s_seq n)) Filter.atTop
          (nhdsWithin u (plTorusShell (1 / 4) (5 / 16))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hvs_tend
          (Filter.Eventually.of_forall fun n =>
            (hv_props (s_seq n) (le_of_lt (lt_trans hr₁_ra (hs_bounds n).1))
              (le_of_lt (hs_bounds n).2)).2.2.1)
      have hz_tend : Filter.Tendsto z_seq Filter.atTop (nhds z₀) :=
        (hCont_βin u hu_shell).tendsto.comp hvs_nhdsW

      
      have hStepN : ∀ n : ℕ,
          z_seq n ∈ W_core \ F_core ∧
          y_seq n ∈ W_core ∧
          Ψ_K (y_seq n) ≤ 3 / 4 ∧
          Φ_bic (y_seq n) = sgn * (1 / 2) ∧
          r_a < plTorusDist (Φ_col (y_seq n)) := by
        intro n
        let s := s_seq n
        let z := z_seq n
        obtain ⟨hra_s, hs_rb⟩ := hs_bounds n
        obtain ⟨hz0_gt1, hvs_td, _, hz_core, hΦ_z⟩ :=
          hv_props s (le_of_lt (lt_trans hr₁_ra hra_s)) (le_of_lt hs_rb)
        have hΦz_0 : 1 < (Φ_col z) 0 := by change 1 < (Φ_col (β_in (v s))) 0; rwa [hΦ_z]
        have hΦz_1 : (Φ_col z) 1 = c + sgn * η₀ := by
          change (Φ_col (β_in (v s))) 1 = c + sgn * η₀
          rw [hΦ_z, (hv_coords s).2.1]
        have hΦz_r : plTorusDist (Φ_col z) = s := by
          change plTorusDist (Φ_col (β_in (v s))) = s
          rw [hΦ_z, hvs_td]
        have hΦz_sub_c : (Φ_col z) 1 - c = sgn * η₀ := by linarith
        have hΦz_abs_c : |(Φ_col z) 1 - c| = η₀ := by rw [hΦz_sub_c, hsgn_eta_abs]

        
        have hex_w : ∃ w' ∈ K₁.carrier, K₁.geomMap w' = z := by
          have hz_img : z ∈ K₁.geomMap '' K₁.carrier := by rwa [hImg_K1]
          rcases hz_img with ⟨w', hw', hEq⟩
          exact ⟨w', hw', hEq⟩
        let w : Fin K₁.n → ℝ := csus_baryCoords K₀ z
        have hw_eq_choose : w = Classical.choose hex_w := by
          dsimp [w]; unfold csus_baryCoords; exact dif_pos hex_w
        have hw_spec : w ∈ K₁.carrier ∧ K₁.geomMap w = z := by
          rw [hw_eq_choose]; exact Classical.choose_spec hex_w
        obtain ⟨⟨t₁, ht₁_mem, hw_nonneg, hw_sum, hw_supp⟩, hw_geom⟩ := hw_spec

        
        let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        have hDetT_pos : 0 < tetDet T := hDet_K1 t₁ ht₁_mem
        have hTetVerts_in_cell : ∀ j ∈ tetFinset t₁, K₁.pos j ∈ polyCellSet (tetCell T) := by
          intro j hj
          let u₁ : R3 := T.2.1 - T.1
          let u₂ : R3 := T.2.2.1 - T.1
          let u₃ : R3 := T.2.2.2 - T.1
          let d : R3 := K₁.pos j - T.1
          have hd_cases : d = 0 ∨ d = u₁ ∨ d = u₂ ∨ d = u₃ := by
            dsimp [d]
            simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl | rfl
            · exact Or.inl (sub_self _)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hPos_eq : K₁.pos j = T.1 + d := (add_sub_cancel _ _).symm
          have hIn1 : 0 ≤ inner ℝ (tetNormal1 T) d ∧ inner ℝ (tetNormal1 T) d ≤ tetDet T ∧
              0 ≤ inner ℝ (tetNormal2 T) d ∧ inner ℝ (tetNormal2 T) d ≤ tetDet T ∧
              0 ≤ inner ℝ (tetNormal3 T) d ∧ inner ℝ (tetNormal3 T) d ≤ tetDet T ∧
              inner ℝ (tetNormal0 T) d ≤ tetDet T := by
            have hN0 : inner ℝ (tetNormal0 T) d =
                inner ℝ (tetNormal1 T) d + inner ℝ (tetNormal2 T) d + inner ℝ (tetNormal3 T) d := by
              unfold tetNormal0; rw [inner_add_left, inner_add_left]
            have hN1 : inner ℝ (tetNormal1 T) d = det3Vec d u₂ u₃ := hInnerDotCross u₂ u₃ d
            have hN2 : inner ℝ (tetNormal2 T) d = det3Vec d u₃ u₁ := hInnerDotCross u₃ u₁ d
            have hN3 : inner ℝ (tetNormal3 T) d = det3Vec d u₁ u₂ := hInnerDotCross u₁ u₂ d
            have hD : tetDet T = det3Vec u₁ u₂ u₃ := rfl
            rw [hN0, hN1, hN2, hN3]
            rcases hd_cases with hd0 | hd1 | hd2 | hd3
            · rw [hd0]
              have hz1 : det3Vec 0 u₂ u₃ = 0 := by unfold det3Vec; simp
              have hz2 : det3Vec 0 u₃ u₁ = 0 := by unfold det3Vec; simp
              have hz3 : det3Vec 0 u₁ u₂ = 0 := by unfold det3Vec; simp
              rw [hz1, hz2, hz3]
              exact ⟨le_rfl, le_of_lt hDetT_pos, le_rfl, le_of_lt hDetT_pos,
                le_rfl, le_of_lt hDetT_pos, by linarith⟩
            · rw [hd1]
              have hz2 : det3Vec u₁ u₃ u₁ = 0 := by unfold det3Vec; ring
              have hz3 : det3Vec u₁ u₁ u₂ = 0 := by unfold det3Vec; ring
              rw [← hD, hz2, hz3]
              exact ⟨le_of_lt hDetT_pos, le_rfl, le_rfl, le_of_lt hDetT_pos,
                le_rfl, le_of_lt hDetT_pos, by linarith⟩
            · rw [hd2]
              have hz1 : det3Vec u₂ u₂ u₃ = 0 := by unfold det3Vec; ring
              have he2 : det3Vec u₂ u₃ u₁ = tetDet T := by rw [hD]; unfold det3Vec; ring
              have hz3 : det3Vec u₂ u₁ u₂ = 0 := by unfold det3Vec; ring
              rw [hz1, he2, hz3]
              exact ⟨le_rfl, le_of_lt hDetT_pos, le_of_lt hDetT_pos, le_rfl,
                le_rfl, le_of_lt hDetT_pos, by linarith⟩
            · rw [hd3]
              have hz1 : det3Vec u₃ u₂ u₃ = 0 := by unfold det3Vec; ring
              have hz2 : det3Vec u₃ u₃ u₁ = 0 := by unfold det3Vec; ring
              have he3 : det3Vec u₃ u₁ u₂ = tetDet T := by rw [hD]; unfold det3Vec; ring
              rw [hz1, hz2, he3]
              exact ⟨le_rfl, le_of_lt hDetT_pos, le_rfl, le_of_lt hDetT_pos,
                le_of_lt hDetT_pos, le_rfl, by linarith⟩
          intro hp hmem
          rw [hPos_eq]
          unfold tetCell at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · simp only [inner_add_right, inner_neg_left]; linarith [hIn1.1]
          · simp only [inner_add_right, inner_neg_left]; linarith [hIn1.2.2.1]
          · simp only [inner_add_right, inner_neg_left]; linarith [hIn1.2.2.2.2.1]
          · simp only [inner_add_right]; linarith [hIn1.2.2.2.2.2.2]

        have hCellConv : ∀ {y₁ y₂ : R3} {a b : ℝ},
            y₁ ∈ polyCellSet (tetCell T) → y₂ ∈ polyCellSet (tetCell T) →
            0 ≤ a → 0 ≤ b → a + b = 1 →
            a • y₁ + b • y₂ ∈ polyCellSet (tetCell T) := by
          intro y₁ y₂ a b hy₁ hy₂ ha hb hab hp hmem
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc a * inner ℝ hp.1 y₁ + b * inner ℝ hp.1 y₂
              ≤ a * hp.2 + b * hp.2 :=
                add_le_add (mul_le_mul_of_nonneg_left (hy₁ hp hmem) ha)
                  (mul_le_mul_of_nonneg_left (hy₂ hp hmem) hb)
            _ = (a + b) * hp.2 := by ring
            _ = hp.2 := by rw [hab, one_mul]

        have hSimp_in_cell : ∀ w' ∈ simplexCarrier K₁.n (tetFinset t₁),
            K₁.geomMap w' ∈ polyCellSet (tetCell T) := by
          rintro w' ⟨hw'_nn, hw'_sum, hw'_supp⟩ hp hmem
          unfold CombMan3.geomMap
          rw [inner_sum]
          have hle_each : ∀ j ∈ (Finset.univ : Finset (Fin K₁.n)),
              inner ℝ hp.1 (w' j • K₁.pos j) ≤ w' j * hp.2 := by
            intro j _
            rw [inner_smul_right]
            by_cases hj : j ∈ tetFinset t₁
            · exact mul_le_mul_of_nonneg_left (hTetVerts_in_cell j hj hp hmem) (hw'_nn j)
            · rw [hw'_supp j hj, zero_mul, zero_mul]
          calc ∑ j : Fin K₁.n, inner ℝ hp.1 (w' j • K₁.pos j)
              ≤ ∑ j : Fin K₁.n, w' j * hp.2 := Finset.sum_le_sum hle_each
            _ = (∑ j : Fin K₁.n, w' j) * hp.2 := (Finset.sum_mul _ _ _).symm
            _ = hp.2 := by rw [hw'_sum, one_mul]

        have hz_in_cell : z ∈ polyCellSet (tetCell T) := by
          rw [← hw_geom]
          exact hSimp_in_cell w ⟨hw_nonneg, hw_sum, hw_supp⟩

        
        obtain ⟨⟨A_col, hEq_Acol⟩, _, ⟨g_th, hEq_gth, hLip_gth⟩,
            hSign0, hSign1, hSignR, _, _⟩ := hTetProps_K1 t₁ ht₁_mem

        have hSimp_Φcol_sum : ∀ w' ∈ simplexCarrier K₁.n (tetFinset t₁),
            Φ_col (K₁.geomMap w') = ∑ j : Fin K₁.n, w' j • Φ_col (K₁.pos j) := by
          intro w' hw'
          have hw'_cell : K₁.geomMap w' ∈ polyCellSet (tetCell T) := hSimp_in_cell w' hw'
          rcases hw' with ⟨_, hw'_sum, hw'_supp⟩
          have hAffDecomp : ∀ x : R3, A_col x = A_col.linear x + A_col 0 := by
            intro x
            simpa [vadd_eq_add] using A_col.map_vadd (0 : R3) x
          rw [hEq_Acol hw'_cell, hAffDecomp]
          unfold CombMan3.geomMap
          rw [map_sum]
          have h0_sum : A_col 0 = ∑ j : Fin K₁.n, w' j • A_col 0 := by
            rw [← Finset.sum_smul, hw'_sum, one_smul]
          conv_lhs => rw [h0_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [LinearMap.map_smul, ← smul_add, ← hAffDecomp (K₁.pos j)]
          by_cases hj : j ∈ tetFinset t₁
          · rw [hEq_Acol (hTetVerts_in_cell j hj)]
          · rw [hw'_supp j hj, zero_smul, zero_smul]

        have hSum_coord1 : ∀ (f : Fin K₁.n → R3) (c_w : Fin K₁.n → ℝ),
            (∑ j : Fin K₁.n, c_w j • f j) 1 = ∑ j : Fin K₁.n, c_w j * (f j) 1 := by
          intro f c_w
          let ev1 : R3 →ₗ[ℝ] ℝ :=
            { toFun := fun x => x 1
              map_add' := fun x y => rfl
              map_smul' := fun r x => rfl }
          simpa [ev1] using map_sum ev1 (fun j => c_w j • f j) Finset.univ

        have hCell_x0 : ∀ y ∈ polyCellSet (tetCell T), 1 ≤ (Φ_col y) 0 := by
          rcases hSign0 with hle0 | h01 | hge1
          · linarith [hle0 z hz_in_cell]
          · linarith [(h01 z hz_in_cell).2]
          · exact hge1
        have hCell_rb : ∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ r_b := by
          rcases hSignR r_b (by dsimp [r_b]; simp) with hle | hge
          · exact hle
          · linarith [hge z hz_in_cell]
        have hCell_sgn1 : ∀ y ∈ polyCellSet (tetCell T),
            sgn * ((Φ_col y) 1 - c) = |(Φ_col y) 1 - c| := by
          rcases hsgn with rfl | rfl
          · have hge_c : ∀ y ∈ polyCellSet (tetCell T), c ≤ (Φ_col y) 1 := by
              rcases hSign1 with hle | hge
              · linarith [hle z hz_in_cell]
              · exact hge
            intro y hy
            rw [one_mul, abs_of_nonneg (by linarith [hge_c y hy])]
          · have hle_c : ∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 1 ≤ c := by
              rcases hSign1 with hle | hge
              · exact hle
              · linarith [hge z hz_in_cell]
            intro y hy
            rw [neg_one_mul, abs_of_nonpos (by linarith [hle_c y hy])]

        
        let f₂ : ℝ := csus_f2 K₀ V_S₀ z
        have hf₂_def : f₂ = ∑ j ∈ Finset.univ \ V_S₁, w j := rfl
        have hSum_VS1_compl : ∑ j ∈ V_S₁, w j + f₂ = 1 := by
          rw [hf₂_def, ← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl, hw_sum]
        have hHeightSplit : η₀ =
            ∑ j ∈ Finset.univ \ V_S₁, w j * (sgn * ((Φ_col (K₁.pos j)) 1 - c)) := by
          have hΦz_sum := hSimp_Φcol_sum w ⟨hw_nonneg, hw_sum, hw_supp⟩
          rw [hw_geom] at hΦz_sum
          have h1_sum : (Φ_col z) 1 = ∑ j : Fin K₁.n, w j * (Φ_col (K₁.pos j)) 1 := by
            rw [hΦz_sum, hSum_coord1]
          have hSub_sum : sgn * ((Φ_col z) 1 - c) =
              ∑ j : Fin K₁.n, w j * (sgn * ((Φ_col (K₁.pos j)) 1 - c)) := by
            have hc_sum : c = ∑ j : Fin K₁.n, w j * c := by
              rw [← Finset.sum_mul, hw_sum, one_mul]
            calc sgn * ((Φ_col z) 1 - c)
                = sgn * ((∑ j : Fin K₁.n, w j * (Φ_col (K₁.pos j)) 1) -
                    ∑ j : Fin K₁.n, w j * c) := by rw [h1_sum, ← hc_sum]
              _ = sgn * ∑ j : Fin K₁.n, (w j * (Φ_col (K₁.pos j)) 1 - w j * c) := by
                    rw [Finset.sum_sub_distrib]
              _ = ∑ j : Fin K₁.n, sgn * (w j * (Φ_col (K₁.pos j)) 1 - w j * c) := by
                    rw [Finset.mul_sum]
              _ = ∑ j : Fin K₁.n, w j * (sgn * ((Φ_col (K₁.pos j)) 1 - c)) :=
                    Finset.sum_congr rfl fun j _ => by ring
          have hSgn_z : sgn * ((Φ_col z) 1 - c) = η₀ := by
            rw [hCell_sgn1 z hz_in_cell, hΦz_abs_c]
          rw [← hSgn_z, hSub_sum, ← Finset.sum_add_sum_compl V_S₁, Finset.compl_eq_univ_sdiff]
          have hZero_VS1 : ∑ j ∈ V_S₁, w j * (sgn * ((Φ_col (K₁.pos j)) 1 - c)) = 0 := by
            refine Finset.sum_eq_zero fun j hj_VS1 => ?_
            by_cases hj_tet : j ∈ tetFinset t₁
            · have hj_cell := hTetVerts_in_cell j hj_tet
              have hj_c := (hVertBase_VS1 j hj_VS1 (Or.inl (hCell_rb _ hj_cell))).2
              rw [hj_c, sub_self, mul_zero, mul_zero]
            · rw [hw_supp j hj_tet, zero_mul]
          rw [hZero_VS1, zero_add]

        have hf₂_le : f₂ ≤ 1 / 4 := by
          have hLower : f₂ * (4 * η₀) ≤ η₀ := by
            conv_lhs => rw [hf₂_def, Finset.sum_mul]
            conv_rhs => rw [hHeightSplit]
            refine Finset.sum_le_sum fun j hj_off => ?_
            rcases eq_or_lt_of_le (hw_nonneg j) with hw0 | hw_pos
            · rw [← hw0, zero_mul, zero_mul]
            · have hj_tet : j ∈ tetFinset t₁ := by
                by_contra hnt; linarith [hw_supp j hnt]
              have hj_cell := hTetVerts_in_cell j hj_tet
              have hj_x0 : 0 ≤ (Φ_col (K₁.pos j)) 0 := by linarith [hCell_x0 _ hj_cell]
              have h4eta : 4 * η₀ ≤ |(Φ_col (K₁.pos j)) 1 - c| :=
                (hVertOff_VS1 j hj_off hj_x0 (Or.inl (hCell_rb _ hj_cell))).1
              rw [hCell_sgn1 _ hj_cell]
              exact mul_le_mul_of_nonneg_left h4eta (le_of_lt hw_pos)
          nlinarith

        have hex_u_off : ∃ u ∈ Finset.univ \ V_S₁, 0 < w u := by
          by_contra hall
          have hZero : ∑ j ∈ Finset.univ \ V_S₁, w j * (sgn * ((Φ_col (K₁.pos j)) 1 - c)) = 0 := by
            refine Finset.sum_eq_zero fun j hj_off => ?_
            have hw0 : w j = 0 :=
              le_antisymm (not_lt.mp fun hpos => hall ⟨j, hj_off, hpos⟩) (hw_nonneg j)
            rw [hw0, zero_mul]
          linarith [hHeightSplit, hZero]

        have hf₂_pos : 0 < f₂ := by
          rcases hex_u_off with ⟨u₁, hu₁_off, hu₁_pos⟩
          rw [hf₂_def]
          exact lt_of_lt_of_le hu₁_pos
            (Finset.single_le_sum (fun j _ => hw_nonneg j) hu₁_off)

        have hNonempty_inter : (tetFinset t₁ ∩ V_S₁).Nonempty := by
          have hsum_pos : 0 < ∑ j ∈ V_S₁, w j := by linarith
          obtain ⟨u₀, hu₀_VS1, hu₀_ne⟩ :=
            Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
          have hu₀_tet : u₀ ∈ tetFinset t₁ := by
            by_contra hnt; exact hu₀_ne (hw_supp u₀ hnt)
          exact ⟨u₀, Finset.mem_inter.mpr ⟨hu₀_tet, hu₀_VS1⟩⟩

        have hNotSub_VS1 : ¬ (tetFinset t₁ ⊆ V_S₁) := by
          rcases hex_u_off with ⟨u₁, hu₁_off, hu₁_pos⟩
          intro hsub
          have hu₁_tet : u₁ ∈ tetFinset t₁ := by
            by_contra hnt; linarith [hw_supp u₁ hnt]
          exact (Finset.mem_sdiff.mp hu₁_off).2 (hsub hu₁_tet)

        
        have hZone_z : csus_inCollarZone Φ_col r₁' r₂' δ_col z :=
          ⟨by linarith [hΦz_0], Or.inl (by rw [hΦz_r]; exact le_of_lt hs_rb)⟩
        have hTheta_z : csus_theta Φ_col r₁' r₂' δ_col z = (s - r_a) / (r_b - r_a) := by
          unfold csus_theta
          dsimp only
          rw [hΦz_r]
          change min 1 (min (max 0 ((s - r_a) / (r_b - r_a)))
            (max 0 ((r_d - s) / (r_d - r_c)))) = (s - r_a) / (r_b - r_a)
          have h1_pos : 0 < (s - r_a) / (r_b - r_a) := div_pos (by linarith) (by linarith)
          have h1_lt1 : (s - r_a) / (r_b - r_a) < 1 :=
            (div_lt_one (by linarith : 0 < r_b - r_a)).mpr (by linarith)
          have h2_gt1 : 1 < (r_d - s) / (r_d - r_c) :=
            (one_lt_div (by linarith : 0 < r_d - r_c)).mpr (by linarith)
          have h12 : min ((s - r_a) / (r_b - r_a)) ((r_d - s) / (r_d - r_c)) =
              (s - r_a) / (r_b - r_a) :=
            min_eq_left (le_of_lt (lt_trans h1_lt1 h2_gt1))
          rw [max_eq_right (le_of_lt h1_pos), max_eq_right (by linarith),
              h12, min_eq_right (le_of_lt h1_lt1)]
        have hTheta_z_pos : 0 < csus_theta Φ_col r₁' r₂' δ_col z := by
          rw [hTheta_z]; exact div_pos (by linarith) (by linarith)

        have hg₁_z : |(Φ_col z) 1 - c| / (2 * η₀) = 1 / 2 := by
          rw [hΦz_abs_c]; field_simp [ne_of_gt hη₀_pos]

        have hΨ_z_bounds : 0 < Ψ_K z ∧ Ψ_K z < 1 / 2 := by
          change 0 < csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z ∧
            csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z < 1 / 2
          unfold csus_psiFn
          rw [if_pos hZone_z]
          change 0 < min 1 (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂)
              (|(Φ_col z) 1 - c| / (2 * η₀)) - csus_theta Φ_col r₁' r₂' δ_col z) f₂) ∧
            min 1 (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂)
              (|(Φ_col z) 1 - c| / (2 * η₀)) - csus_theta Φ_col r₁' r₂' δ_col z) f₂) < 1 / 2
          rw [hg₁_z, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ 3 / 4 + (1 / 2) * f₂)]
          have hmax_lt : max (1 / 2 - csus_theta Φ_col r₁' r₂' δ_col z) f₂ < 1 / 2 :=
            max_lt (by linarith) (by linarith)
          have hmax_pos : 0 < max (1 / 2 - csus_theta Φ_col r₁' r₂' δ_col z) f₂ :=
            lt_of_lt_of_le hf₂_pos (le_max_right _ _)
          rw [min_eq_right (by linarith)]
          exact ⟨hmax_pos, hmax_lt⟩

        have hz_not_F : z ∉ F_core := by
          intro hF
          linarith [(hZero_Ψ z hz_core).mpr hF, hΨ_z_bounds.1]
        have hz_dom : z ∈ W_core \ F_core := ⟨hz_core, hz_not_F⟩

        have hBic_z : Φ_bic z = sgn * Ψ_K z := by
          have hex_u_off' : ∃ u ∈ @sdiff (Finset (Fin (sdCombMan K₀).n))
              (@Finset.instSDiff (Fin (sdCombMan K₀).n)
                (fun a b => Classical.propDecidable (a = b)))
              Finset.univ (csus_VS1 K₀ V_S₀),
              0 < csus_baryCoords K₀ z u := by
            rcases hex_u_off with ⟨u₁, hu₁_off, hu₁_pos⟩
            have hu₁_not : u₁ ∉ csus_VS1 K₀ V_S₀ := (Finset.mem_sdiff.mp hu₁_off).2
            exact ⟨u₁, (@Finset.mem_sdiff (Fin (sdCombMan K₀).n)
              (fun a b => Classical.propDecidable (a = b))
              Finset.univ (csus_VS1 K₀ V_S₀) u₁).mpr ⟨Finset.mem_univ u₁, hu₁_not⟩, hu₁_pos⟩
          let u_ch := Classical.choose hex_u_off'
          have hBic_unfold : Φ_bic z = sideOfSimp (sdSimplexDef K₀ u_ch) * Ψ_K z := by
            dsimp [Φ_bic, Ψ_K, u_ch]
            unfold csus_bicFn
            dsimp only
            exact dif_pos hex_u_off'
          obtain ⟨hu_ch_off_cl, hu_ch_pos⟩ := Classical.choose_spec hex_u_off'
          have hu_ch_not : u_ch ∉ csus_VS1 K₀ V_S₀ :=
            ((@Finset.mem_sdiff (Fin (sdCombMan K₀).n)
              (fun a b => Classical.propDecidable (a = b))
              Finset.univ (csus_VS1 K₀ V_S₀) u_ch).mp hu_ch_off_cl).2
          have hu_ch_off : u_ch ∈ Finset.univ \ csus_VS1 K₀ V_S₀ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ u_ch, hu_ch_not⟩
          have hu_ch_tet : u_ch ∈ tetFinset t₁ := by
            by_contra hnt
            have hw0 : csus_baryCoords K₀ z u_ch = 0 := hw_supp u_ch hnt
            linarith
          have hu_ch_diff : u_ch ∈ tetFinset t₁ \ V_S₁ :=
            Finset.mem_sdiff.mpr ⟨hu_ch_tet, hu_ch_not⟩
          obtain ⟨sgn_T, hsgn_T, hBlk_T⟩ := hTetBlock_K1 t₁ ht₁_mem hNonempty_inter hNotSub_VS1
          have hu_blk := hBlk_T u_ch hu_ch_diff
          unfold csus_blockVerts at hu_blk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_blk
          obtain ⟨_, hu_inter_S0, _, hSide_eq⟩ := hu_blk
          have hu_inter_S0' : (sdSimplexDef K₀ u_ch ∩ V_S₀).Nonempty := by
            rcases hu_inter_S0 with ⟨v₀, hv₀⟩
            have hv₀_and : v₀ ∈ sdSimplexDef K₀ u_ch ∧ v₀ ∈ V_S₀ :=
              (@Finset.mem_inter (Fin K₀.n)
                (fun a b => Classical.propDecidable (a = b))
                v₀ (sdSimplexDef K₀ u_ch) V_S₀).mp hv₀
            exact ⟨v₀, Finset.mem_inter.mpr hv₀_and⟩
          have hu_cell := hTetVerts_in_cell u_ch hu_ch_tet
          have hu_x0 : 0 ≤ (Φ_col (K₁.pos u_ch)) 0 := by linarith [hCell_x0 _ hu_cell]
          obtain ⟨h4eta_u, hPos_side⟩ :=
            hVertOff_VS1 u_ch hu_ch_off hu_x0 (Or.inl (hCell_rb _ hu_cell))
          have hPos_T : 0 < sgn_T * ((Φ_col (K₁.pos u_ch)) 1 - c) := by
            rw [← hSide_eq]; exact hPos_side hu_inter_S0'
          have hPos_sgn : 0 < sgn * ((Φ_col (K₁.pos u_ch)) 1 - c) := by
            rw [hCell_sgn1 _ hu_cell]; linarith
          have hsgn_eq : sgn_T = sgn := by
            rcases hsgn_T with rfl | rfl <;> rcases hsgn with rfl | rfl <;> nlinarith
          rw [hBic_unfold, hSide_eq, hsgn_eq]

        
        have hy_core : ρ_out z ∈ W_core := (hMaps_ρ hz_dom).1
        have hy_sheet : Ψ_K (ρ_out z) = 1 / 2 ∧ Φ_bic (ρ_out z) = sgn * (1 / 2) := by
          rcases hsgn with rfl | rfl
          · have hpos : 0 < Φ_bic z := by rw [hBic_z, one_mul]; exact hΨ_z_bounds.1
            obtain ⟨h1, h2, _⟩ := hRay_pos z hz_core (le_of_lt hΨ_z_bounds.2) hpos
            exact ⟨h1, by rw [one_mul]; exact h2⟩
          · have hneg : Φ_bic z < 0 := by rw [hBic_z]; linarith [hΨ_z_bounds.1]
            obtain ⟨h1, h2, _⟩ := hRay_neg z hz_core (le_of_lt hΨ_z_bounds.2) hneg
            exact ⟨h1, by rw [neg_one_mul]; exact h2⟩

        
        let p : R3 := csus_pi0Fn K₀ V_S₀ z
        let w_p : Fin K₁.n → ℝ := fun j => if j ∈ V_S₁ then w j / (1 - f₂) else 0
        let w_q : Fin K₁.n → ℝ := fun j => if j ∈ V_S₁ then 0 else w j / f₂
        let q : R3 := K₁.geomMap w_q
        have h1_sub_f2_pos : 0 < 1 - f₂ := by linarith
        have h1_sub_f2_ne : 1 - f₂ ≠ 0 := ne_of_gt h1_sub_f2_pos
        have hf₂_ne : f₂ ≠ 0 := ne_of_gt hf₂_pos
        have hp_eq : p = K₁.geomMap w_p := rfl
        have hwp_simp : w_p ∈ simplexCarrier K₁.n (tetFinset t₁) := by
          refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
          · dsimp [w_p]; split_ifs; exact div_nonneg (hw_nonneg j) (le_of_lt h1_sub_f2_pos); exact le_rfl
          · have hEqSum : ∑ j : Fin K₁.n, w_p j = (∑ j ∈ V_S₁, w j) / (1 - f₂) := by
              rw [← Finset.sum_add_sum_compl V_S₁, Finset.sum_div]
              have hCompl0 : ∑ j ∈ V_S₁ᶜ, w_p j = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  dsimp [w_p]; rw [if_neg (Finset.mem_compl.mp hj)]
              have hIn : ∑ j ∈ V_S₁, w_p j = ∑ j ∈ V_S₁, w j / (1 - f₂) :=
                Finset.sum_congr rfl fun j hj => by dsimp [w_p]; rw [if_pos hj]
              rw [hCompl0, add_zero, hIn]
            rw [hEqSum, show ∑ j ∈ V_S₁, w j = 1 - f₂ by linarith, div_self h1_sub_f2_ne]
          · dsimp [w_p]; split_ifs <;> simp [hw_supp j hj]
        have hwq_simp : w_q ∈ simplexCarrier K₁.n (tetFinset t₁) := by
          refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
          · dsimp [w_q]; split_ifs; exact le_rfl; exact div_nonneg (hw_nonneg j) (le_of_lt hf₂_pos)
          · have hEqSum : ∑ j : Fin K₁.n, w_q j = f₂ / f₂ := by
              rw [← Finset.sum_add_sum_compl V_S₁, Finset.compl_eq_univ_sdiff]
              have hIn0 : ∑ j ∈ V_S₁, w_q j = 0 :=
                Finset.sum_eq_zero fun j hj => by dsimp [w_q]; rw [if_pos hj]
              have hOut : ∑ j ∈ Finset.univ \ V_S₁, w_q j = ∑ j ∈ Finset.univ \ V_S₁, w j / f₂ :=
                Finset.sum_congr rfl fun j hj => by
                  dsimp [w_q]; rw [if_neg (Finset.mem_sdiff.mp hj).2]
              rw [hIn0, zero_add, hOut, ← Finset.sum_div, ← hf₂_def]
            rw [hEqSum, div_self hf₂_ne]
          · dsimp [w_q]; split_ifs <;> simp [hw_supp j hj]
        have hp_in_cell : p ∈ polyCellSet (tetCell T) := hSimp_in_cell w_p hwp_simp
        have hq_in_cell : q ∈ polyCellSet (tetCell T) := hSimp_in_cell w_q hwq_simp
        have hΦp_1 : (Φ_col p) 1 = c := by
          rw [hp_eq, hSimp_Φcol_sum w_p hwp_simp, hSum_coord1]
          have hEach : ∀ j ∈ (Finset.univ : Finset (Fin K₁.n)),
              w_p j * (Φ_col (K₁.pos j)) 1 = w_p j * c := by
            intro j _
            by_cases hj_VS1 : j ∈ V_S₁
            · by_cases hj_tet : j ∈ tetFinset t₁
              · have hj_cell := hTetVerts_in_cell j hj_tet
                rw [(hVertBase_VS1 j hj_VS1 (Or.inl (hCell_rb _ hj_cell))).2]
              · have hw0 : w_p j = 0 := hwp_simp.2.2 j hj_tet
                rw [hw0, zero_mul, zero_mul]
            · have hw0 : w_p j = 0 := by dsimp [w_p]; rw [if_neg hj_VS1]
              rw [hw0, zero_mul, zero_mul]
          rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul, hwp_simp.2.1, one_mul]

        have hpq_join : (1 - f₂) • p + f₂ • q = z := by
          rw [← hw_geom]
          change (1 - f₂) • (∑ j : Fin K₁.n, w_p j • K₁.pos j) +
              f₂ • (∑ j : Fin K₁.n, w_q j • K₁.pos j) =
            ∑ j : Fin K₁.n, w j • K₁.pos j
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          dsimp [w_p, w_q]
          split_ifs with hj
          · rw [mul_div_cancel₀ _ h1_sub_f2_ne, mul_zero, add_zero]
          · rw [mul_zero, zero_add, mul_div_cancel₀ _ hf₂_ne]

        
        let th_p : ℝ := csus_theta Φ_col r₁' r₂' δ_col p
        let dth : ℝ := csus_theta Φ_col r₁' r₂' δ_col z - th_p
        let g₁ : ℝ := |(Φ_col z) 1 - c| / (2 * η₀)
        let sc : ℝ := min (1 / (2 * f₂))
          (max ((th_p - 1 / 4) / ((1 / 2) * f₂ - dth)) ((1 / 2 + th_p) / (g₁ - dth)))
        have hρ_formula : ρ_out z = p + sc • (z - p) := by
          change csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z = p + sc • (z - p)
          unfold csus_rhoOutFn
          dsimp only
          have hNotLe : ¬ (1 / 2 ≤ csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z) :=
            not_le.mpr hΨ_z_bounds.2
          rw [if_neg hNotLe, if_pos hZone_z]
        have hth_p_nonneg : 0 ≤ th_p := by
          dsimp [th_p]; unfold csus_theta
          exact le_min zero_le_one (le_min (le_max_left _ _) (le_max_left _ _))
        have hdth_abs : |dth| ≤ 1 / 5 := by
          have heq : dth = g_th z - g_th p := by
            dsimp [dth, th_p]; rw [hEq_gth hz_in_cell, hEq_gth hp_in_cell]
          rw [heq]
          exact hLip_gth z hz_in_cell p hp_in_cell
        have hdth_hi : dth ≤ 1 / 5 := (abs_le.mp hdth_abs).2
        have hg₁_eq : g₁ = 1 / 2 := hg₁_z
        have hdenom_pos : 0 < g₁ - dth := by linarith
        have hdenom_lt : g₁ - dth < 1 / 2 + th_p := by
          dsimp [dth]; linarith [hTheta_z_pos]
        have hfrac2_gt1 : 1 < (1 / 2 + th_p) / (g₁ - dth) :=
          (one_lt_div hdenom_pos).mpr hdenom_lt
        have hfrac1_gt1 : 1 < 1 / (2 * f₂) :=
          (one_lt_div (by linarith)).mpr (by linarith)
        have hsc_gt1 : 1 < sc :=
          lt_min hfrac1_gt1 (lt_of_lt_of_le hfrac2_gt1 (le_max_right _ _))
        have hsc_le : sc ≤ 1 / (2 * f₂) := min_le_left _ _
        have hscf₂_nn : 0 ≤ sc * f₂ := mul_nonneg (by linarith) (le_of_lt hf₂_pos)
        have hscf₂_le : sc * f₂ ≤ 1 / 2 := by
          calc sc * f₂ ≤ (1 / (2 * f₂)) * f₂ := mul_le_mul_of_nonneg_right hsc_le (le_of_lt hf₂_pos)
            _ = 1 / 2 := by field_simp [hf₂_ne]

        have hρ_in_cell : ρ_out z ∈ polyCellSet (tetCell T) := by
          have hEqComb : ρ_out z = (1 - sc * f₂) • p + (sc * f₂) • q := by
            rw [hρ_formula, ← hpq_join]
            module
          rw [hEqComb]
          exact hCellConv hp_in_cell hq_in_cell (by linarith) hscf₂_nn (by ring)

        have hΦρ_1 : (Φ_col (ρ_out z)) 1 = c + sc * (sgn * η₀) := by
          have hLine : ρ_out z = AffineMap.lineMap p z sc := by
            rw [hρ_formula, AffineMap.lineMap_apply_module]
            module
          have hAff_ρ : Φ_col (ρ_out z) = (1 - sc) • Φ_col p + sc • Φ_col z := by
            rw [hEq_Acol hρ_in_cell, hLine, AffineMap.apply_lineMap,
                ← hEq_Acol hp_in_cell, ← hEq_Acol hz_in_cell, AffineMap.lineMap_apply_module]
          have h1 : (Φ_col (ρ_out z)) 1 = (1 - sc) * (Φ_col p) 1 + sc * (Φ_col z) 1 := by
            rw [hAff_ρ]; rfl
          rw [h1, hΦp_1, hΦz_1]
          ring

        have hr_gt_ra : r_a < plTorusDist (Φ_col (ρ_out z)) := by
          by_contra hnot_gt
          have hr_le : plTorusDist (Φ_col (ρ_out z)) ≤ r_a := not_lt.mp hnot_gt
          have h1_cs : (Φ_col (ρ_out z)) 1 = c + sgn * η₀ :=
            (((hFlat_blend (ρ_out z) hy_core (Or.inl hr_le)).2 sgn hsgn).mp
              ⟨by linarith [hy_sheet.1], hy_sheet.2⟩).2
          rw [hΦρ_1] at h1_cs
          have hmul_zero : (sc - 1) * (sgn * η₀) = 0 := by linarith
          rcases mul_eq_zero.mp hmul_zero with hsc1 | hsgn0
          · linarith
          · rcases hsgn with rfl | rfl <;> linarith

        exact ⟨hz_dom, hy_core, by linarith [hy_sheet.1], hy_sheet.2, hr_gt_ra⟩

      have hz_nhdsW : Filter.Tendsto z_seq Filter.atTop (nhdsWithin z₀ (W_core \ F_core)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
          (Filter.Eventually.of_forall fun n => (hStepN n).1)
      have hy_tend : Filter.Tendsto y_seq Filter.atTop (nhds (β_in u)) := by
        have ht : Filter.Tendsto y_seq Filter.atTop (nhds (ρ_out z₀)) :=
          (hCont_ρ z₀ hz₀_dom).tendsto.comp hz_nhdsW
        rwa [hρ_z₀] at ht
      exact ⟨y_seq, hy_tend, fun n => (hStepN n).2⟩

    exact ⟨hInward, hOutward⟩

  
  
  
  let P : AnnTri3 → Bool := fun t => decide (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_a)
  let S_in : List AnnTri3 := S.filter (fun t => P t)
  let S_rest : List AnnTri3 := S.filter (fun t => !P t)

  have hP_true_iff : ∀ t : AnnTri3, P t = true ↔ ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_a :=
    fun t => decide_eq_true_iff

  have hP_false_ge : ∀ t ∈ S, P t = false → ∀ y ∈ annTriSet t, r_a ≤ plTorusDist (Φ_col y) := by
    intro t ht hPf
    have hnot : ¬ ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_a :=
      decide_eq_false_iff_not.mp hPf
    rcases (hTriCuts_S t ht).1 with hle | hge
    · exact absurd hle hnot
    · exact hge

  
  have hMixedHyp : ∀ v ∈ annSurfVerts S,
      (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
      (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
      (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
      (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
          x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
          x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        x = u₁ ∨ x = u₂) := by
    rintro v _ ⟨t₁, ht₁, hvt₁, hPt₁⟩ ⟨t₂, ht₂, hvt₂, hPt₂⟩
    have hv_t1 : v ∈ annTriSet t₁ := subset_convexHull ℝ _ hvt₁
    have hv_t2 : v ∈ annTriSet t₂ := subset_convexHull ℝ _ hvt₂
    have hv_r : plTorusDist (Φ_col v) = r_a :=
      le_antisymm ((hP_true_iff t₁).mp hPt₁ v hv_t1) (hP_false_ge t₂ ht₂ hPt₂ v hv_t2)
    have hv_flat := hFlatS v ⟨t₁, ht₁, hv_t1⟩ (le_of_eq hv_r)
    have hv_bdry : Φ_col v ∈ planarFrameBdry c_s r_a :=
      ⟨(hFrame_sub_shell (Φ_col v) hv_flat.1).2.symm.trans hv_r, hv_flat.1.2.2⟩
    refine ⟨fun w hvw => ?_, ?_⟩
    · have hv_bc : v ∈ annBdryCarrier S := ⟨(v, w), hvw, left_mem_segment ℝ v w⟩
      rcases hBdryR_S v hv_bc with hr1 | hr2 <;> linarith [hv_r]
    · by_contra hNotTwo
      let MixNbr : R3 → Prop := fun x =>
        x ≠ v ∧
        (∃ t_a ∈ S, v ∈ ({t_a.1, t_a.2.1, t_a.2.2} : Set R3) ∧
          x ∈ ({t_a.1, t_a.2.1, t_a.2.2} : Set R3) ∧ P t_a = true) ∧
        (∃ t_b ∈ S, v ∈ ({t_b.1, t_b.2.1, t_b.2.2} : Set R3) ∧
          x ∈ ({t_b.1, t_b.2.1, t_b.2.2} : Set R3) ∧ P t_b = false)
      have hex1 : ∃ x₁ : R3, MixNbr x₁ := by
        by_contra hnone
        apply hNotTwo
        refine ⟨v, v, fun x hxv h1 h2 => absurd ⟨x, hxv, h1, h2⟩ hnone⟩
      rcases hex1 with ⟨x₁, hx₁⟩
      have hex2 : ∃ x₂ : R3, MixNbr x₂ ∧ x₂ ≠ x₁ := by
        by_contra hnone
        apply hNotTwo
        refine ⟨x₁, x₁, fun x hxv h1 h2 => ?_⟩
        by_cases hx_eq : x = x₁
        · exact Or.inl hx_eq
        · exact absurd ⟨x, ⟨hxv, h1, h2⟩, hx_eq⟩ hnone
      rcases hex2 with ⟨x₂, hx₂, hx₂_ne1⟩
      have hex3 : ∃ x₃ : R3, MixNbr x₃ ∧ x₃ ≠ x₁ ∧ x₃ ≠ x₂ := by
        by_contra hnone
        apply hNotTwo
        refine ⟨x₁, x₂, fun x hxv h1 h2 => ?_⟩
        by_cases hx_eq1 : x = x₁
        · exact Or.inl hx_eq1
        · by_cases hx_eq2 : x = x₂
          · exact Or.inr hx_eq2
          · exact absurd ⟨x, ⟨hxv, h1, h2⟩, hx_eq1, hx_eq2⟩ hnone
      rcases hex3 with ⟨x₃, hx₃, hx₃_ne1, hx₃_ne2⟩
      let spokeArc : R3 → ℝ → R3 := fun x s => Φ_col ((1 - s) • v + s • x)
      have hArcProps : ∀ x : R3, MixNbr x →
          ContinuousOn (spokeArc x) (Set.Icc (0 : ℝ) 1) ∧
          Set.MapsTo (spokeArc x) (Set.Icc (0 : ℝ) 1) (planarFrameBdry c_s r_a) ∧
          spokeArc x 0 = Φ_col v ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, β_in (spokeArc x s) = (1 - s) • v + s • x) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 1, spokeArc x s ≠ Φ_col v) := by
        rintro x ⟨hxv, ⟨t_a, ht_a, hv_ta, hx_ta, hPta⟩, ⟨t_b, ht_b, hv_tb, hx_tb, hPtb⟩⟩
        have hPtSeg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            let y := (1 - s) • v + s • x
            y ∈ V_out \ O_sub ∧ Φ_col y ∈ planarFrameBdry c_s r_a ∧ β_in (Φ_col y) = y := by
          rintro s ⟨hs0, hs1⟩
          dsimp only
          let y := (1 - s) • v + s • x
          have hy_ta : y ∈ annTriSet t_a :=
            convex_convexHull ℝ _ (subset_convexHull ℝ _ hv_ta) (subset_convexHull ℝ _ hx_ta)
              (by linarith) hs0 (by ring)
          have hy_tb : y ∈ annTriSet t_b :=
            convex_convexHull ℝ _ (subset_convexHull ℝ _ hv_tb) (subset_convexHull ℝ _ hx_tb)
              (by linarith) hs0 (by ring)
          have hy_S : y ∈ annSurfCarrier S := ⟨t_a, ht_a, hy_ta⟩
          have hy_r : plTorusDist (Φ_col y) = r_a :=
            le_antisymm ((hP_true_iff t_a).mp hPta y hy_ta) (hP_false_ge t_b ht_b hPtb y hy_tb)
          obtain ⟨hfr_y, hβ_y⟩ := hFlatS y hy_S (le_of_eq hy_r)
          have hy_W : y ∈ V_out \ O_sub := by
            have hmem : y ∈ {z : R3 | z ∈ W_core ∧ Ψ_K z ≤ 3 / 4 ∧ Φ_bic z = sgn * (1 / 2)} := by
              rwa [← hCarr_S]
            exact hmem.1.1
          exact ⟨hy_W, ⟨(hFrame_sub_shell (Φ_col y) hfr_y).2.symm.trans hy_r, hfr_y.2.2⟩, hβ_y⟩
        have hContLin : Continuous (fun s : ℝ => (1 - s) • v + s • x) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        refine ⟨hCont_Φcol.comp hContLin.continuousOn (fun s hs => (hPtSeg s hs).1),
          fun s hs => (hPtSeg s hs).2.1,
          by simp [spokeArc],
          fun s hs => (hPtSeg s hs).2.2,
          fun s ⟨hs0, hs1⟩ hEq => ?_⟩
        have hβ_eq : (1 - s) • v + s • x = v := by
          calc (1 - s) • v + s • x = β_in (spokeArc x s) := ((hPtSeg s ⟨le_of_lt hs0, hs1⟩).2.2).symm
            _ = β_in (Φ_col v) := by rw [hEq]
            _ = v := hv_flat.2
        have hsub : s • (x - v) = 0 := by
          calc s • (x - v) = ((1 - s) • v + s • x) - v := by module
            _ = 0 := sub_eq_zero.mpr hβ_eq
        rcases smul_eq_zero.mp hsub with hs_z | hxv0
        · linarith
        · exact hxv (sub_eq_zero.mp hxv0)
      have hArcDisj : ∀ {x_a x_b : R3}, MixNbr x_a → MixNbr x_b → x_a ≠ x_b →
          Disjoint (spokeArc x_a '' Set.Ioc (0 : ℝ) 1) (spokeArc x_b '' Set.Ioc (0 : ℝ) 1) := by
        intro x_a x_b hMa hMb hab
        rw [Set.disjoint_left]
        rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
        have hPa := hArcProps x_a hMa
        have hPb := hArcProps x_b hMb
        have hPtEq : (1 - s₁) • v + s₁ • x_a = (1 - s₂) • v + s₂ • x_b := by
          calc (1 - s₁) • v + s₁ • x_a
              = β_in (spokeArc x_a s₁) := (hPa.2.2.2.1 s₁ ⟨le_of_lt hs₁.1, hs₁.2⟩).symm
            _ = β_in (spokeArc x_b s₂) := by rw [hEq]
            _ = (1 - s₂) • v + s₂ • x_b := hPb.2.2.2.1 s₂ ⟨le_of_lt hs₂.1, hs₂.2⟩
        rcases hMa with ⟨hxav, ⟨ta1, hta1, hv_ta1, hx_ta1, _⟩, _⟩
        rcases hMb with ⟨hxbv, ⟨tb1, htb1, hv_tb1, hx_tb1, _⟩, _⟩
        exact hSpokeDisj v x_a x_b hxav hxbv hab
          ⟨ta1, hta1, hv_ta1, hx_ta1⟩ ⟨tb1, htb1, hv_tb1, hx_tb1⟩ s₁ hs₁ s₂ hs₂ hPtEq
      obtain ⟨hC1, hM1, h01, _, hNe1⟩ := hArcProps x₁ hx₁
      obtain ⟨hC2, hM2, h02, _, hNe2⟩ := hArcProps x₂ hx₂
      obtain ⟨hC3, hM3, h03, _, hNe3⟩ := hArcProps x₃ hx₃
      exact hNoThreeArcs (Φ_col v) (spokeArc x₁) (spokeArc x₂) (spokeArc x₃)
        hv_bdry hC1 hC2 hC3 hM1 hM2 hM3 h01 h02 h03
        (fun t ht => ⟨hNe1 t ht, hNe2 t ht, hNe3 t ht⟩)
        (hArcDisj hx₁ hx₂ hx₂_ne1.symm)
        (hArcDisj hx₁ hx₃ hx₃_ne1.symm)
        (hArcDisj hx₂ hx₃ hx₃_ne2.symm)

  obtain ⟨hOri_Sin, _, _, hSpoke_seam, hBdry_Sin_iff, _⟩ := hPart S P hOri_S hMixedHyp

  let E_a : List (R3 × R3) := (annBdryEdges S_in).filter (fun e => !decide (e ∈ E_in))

  
  have hBdrySin_nd : (annBdryEdges S_in).Nodup := hOri_Sin.2.1.filter _
  have hEa_nd : E_a.Nodup := hBdrySin_nd.filter _

  
  have hEin_sub_Sin : ∀ e ∈ E_in, e ∈ annBdryEdges S_in := by
    intro e he_in
    obtain ⟨he_bdryS, he1_bdry1⟩ := (hEin_iff e).mp he_in
    have he_dirS : e ∈ annDirEdges S := ((hMem_bdryEdges S e).mp he_bdryS).1
    unfold annDirEdges at he_dirS
    rw [List.mem_flatMap] at he_dirS
    rcases he_dirS with ⟨t, ht_S, he_t⟩
    have he1_vert : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl <;> simp
    have he1_t : e.1 ∈ annTriSet t := subset_convexHull ℝ _ he1_vert
    have he1_r : plTorusDist (Φ_col e.1) = r₁ :=
      (hBdry_sub_shell (by linarith) (by linarith) (Φ_col e.1) he1_bdry1).2
    have hPt : P t = true := by
      cases hPb : P t
      · exfalso
        have hge := hP_false_ge t ht_S hPb e.1 he1_t
        linarith
      · rfl
    have ht_Sin : t ∈ S_in := List.mem_filter.mpr ⟨ht_S, hPt⟩
    have he_dirSin : e ∈ annDirEdges S_in := List.mem_flatMap.mpr ⟨t, ht_Sin, he_t⟩
    exact (hBdry_Sin_iff e).mpr (Or.inl ⟨he_bdryS, he_dirSin⟩)

  have hPerm_Sin : (annBdryEdges S_in).Perm (E_in ++ E_a) := by
    let E_in_filt := (annBdryEdges S_in).filter (fun e => decide (e ∈ E_in))
    have hSplit : (E_in_filt ++ E_a).Perm (annBdryEdges S_in) :=
      List.filter_append_perm (fun e => decide (e ∈ E_in)) (annBdryEdges S_in)
    have hPerm_Ein : E_in_filt.Perm E_in := by
      rw [List.perm_ext_iff_of_nodup (hBdrySin_nd.filter _) hEin_nd]
      intro e
      simp only [List.mem_filter, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨hEin_sub_Sin e h, h⟩⟩
    exact hSplit.symm.trans (hPerm_Ein.append_right E_a)

  
  have hCarr_Sin : ∀ y ∈ annSurfCarrier S_in,
      Φ_col y ∈ planarFrame c_s r₁ r_a ∧ β_in (Φ_col y) = y := by
    rintro y ⟨t, ht_Sin, hy_t⟩
    obtain ⟨ht_S, hPt⟩ := List.mem_filter.mp ht_Sin
    exact hFlatS y ⟨t, ht_S, hy_t⟩ ((hP_true_iff t).mp hPt y hy_t)

  have hInj_Φ_Sin : Set.InjOn Φ_col (annSurfCarrier S_in) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    calc y₁ = β_in (Φ_col y₁) := (hCarr_Sin y₁ hy₁).2.symm
      _ = β_in (Φ_col y₂) := by rw [hEq]
      _ = y₂ := (hCarr_Sin y₂ hy₂).2

  have hDet_Sin : ∀ t ∈ S_in,
      0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
          ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) := by
    intro t ht_Sin
    obtain ⟨ht_S, hPt⟩ := List.mem_filter.mp ht_Sin
    exact (hTriCuts_S t ht_S).2.2 (Or.inl ((hP_true_iff t).mp hPt))

  
  have hEa_iff : ∀ e : R3 × R3,
      e ∈ E_a ↔ e ∈ annDirEdges S_in ∧ (e.2, e.1) ∈ annDirEdges S_rest := by
    intro e
    have hb_iff : e ∈ annBdryEdges S_in ↔
        (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_in) ∨
        (e ∈ annDirEdges S_in ∧ (e.2, e.1) ∈ annDirEdges S_rest) := hBdry_Sin_iff e
    simp only [E_a, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [hb_iff]
    constructor
    · rintro ⟨⟨he_bdryS, he_dirSin⟩ | hSeam, hnot_Ein⟩
      · exfalso
        obtain ⟨t, ht_Sin, he1_t, _, _⟩ := hDirEdge_verts S_in e he_dirSin
        have he1_Sin : e.1 ∈ annSurfCarrier S_in := ⟨t, ht_Sin, subset_convexHull ℝ _ he1_t⟩
        have hmax_le : max (|(Φ_col e.1) 0 - 2|) (|(Φ_col e.1) 2|) ≤ r_a :=
          (hCarr_Sin e.1 he1_Sin).1.2.1
        rcases hBdryEdges_S e he_bdryS with ⟨he1_r1, _⟩ | ⟨he1_r2, _⟩
        · exact hnot_Ein ((hEin_iff e).mpr ⟨he_bdryS, he1_r1⟩)
        · rw [he1_r2.1] at hmax_le
          linarith
      · exact hSeam
    · rintro ⟨he_dirSin, hsw_rest⟩
      refine ⟨Or.inr ⟨he_dirSin, hsw_rest⟩, fun he_Ein => ?_⟩
      have he_bdryS : e ∈ annBdryEdges S := ((hEin_iff e).mp he_Ein).1
      have hsw_dirS : (e.2, e.1) ∈ annDirEdges S := by
        unfold annDirEdges at hsw_rest ⊢
        rw [List.mem_flatMap] at hsw_rest ⊢
        rcases hsw_rest with ⟨t, ht_rest, h_t⟩
        exact ⟨t, (List.mem_filter.mp ht_rest).1, h_t⟩
      exact ((hMem_bdryEdges S e).mp he_bdryS).2 hsw_dirS

  
  obtain ⟨hBdrySin_ne, hBdrySin_disj⟩ := hBdrySegProps S_in hOri_Sin

  have hProps_Ea : ∀ e ∈ E_a,
      e.1 ≠ e.2 ∧ ∀ y ∈ segment ℝ e.1 e.2, Φ_col y ∈ planarFrameBdry c_s r_a := by
    intro e he_a
    have he_bdrySin : e ∈ annBdryEdges S_in := (List.mem_filter.mp he_a).1
    obtain ⟨he_dirSin, hsw_rest⟩ := (hEa_iff e).mp he_a
    obtain ⟨t₁, ht₁_Sin, _, _, hseg1⟩ := hDirEdge_verts S_in e he_dirSin
    obtain ⟨t₂, ht₂_rest, _, _, hseg2⟩ := hDirEdge_verts S_rest (e.2, e.1) hsw_rest
    obtain ⟨ht₂_S, hPt₂_not⟩ := List.mem_filter.mp ht₂_rest
    have hPt₂ : P t₂ = false := by simpa using hPt₂_not
    refine ⟨hBdrySin_ne e he_bdrySin, fun y hy => ?_⟩
    have hy_Sin : y ∈ annSurfCarrier S_in := ⟨t₁, ht₁_Sin, hseg1 hy⟩
    have hfr := (hCarr_Sin y hy_Sin).1
    have hd_eq := (hFrame_sub_shell (Φ_col y) hfr).2
    have hy_t2 : y ∈ annTriSet t₂ := by
      apply hseg2
      rwa [segment_symm]
    have hr_ge : r_a ≤ plTorusDist (Φ_col y) := hP_false_ge t₂ ht₂_S hPt₂ y hy_t2
    exact ⟨le_antisymm hfr.2.1 (hd_eq ▸ hr_ge), hfr.2.2⟩

  have hDisjSeg_Ea : ∀ e₁ ∈ E_a, ∀ e₂ ∈ E_a, e₁ ≠ e₂ →
      Disjoint (Φ_col '' openSegment ℝ e₁.1 e₁.2) (Φ_col '' segment ℝ e₂.1 e₂.2) := by
    intro e₁ he₁ e₂ he₂ hne
    have hb1 : e₁ ∈ annBdryEdges S_in := (List.mem_filter.mp he₁).1
    have hb2 : e₂ ∈ annBdryEdges S_in := (List.mem_filter.mp he₂).1
    obtain ⟨t₁, ht₁, _, _, hseg1⟩ := hDirEdge_verts S_in e₁ ((hEa_iff e₁).mp he₁).1
    obtain ⟨t₂, ht₂, _, _, hseg2⟩ := hDirEdge_verts S_in e₂ ((hEa_iff e₂).mp he₂).1
    refine Disjoint.image (hBdrySin_disj e₁ hb1 e₂ hb2 hne) hInj_Φ_Sin ?_ ?_
    · intro y hy
      exact ⟨t₁, ht₁, hseg1 (openSegment_subset_segment ℝ e₁.1 e₁.2 hy)⟩
    · intro y hy
      exact ⟨t₂, ht₂, hseg2 hy⟩

  
  have hClosed_AnnSurf : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEq]; exact isClosed_empty
    | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
          ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
        exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin).isClosed.union ih

  have hDisj_DirEdges_split : ∀ e ∈ annDirEdges S_in, e ∉ annDirEdges S_rest := by
    have hPermTris : (S_in ++ S_rest).Perm S := List.filter_append_perm P S
    have hPermDir : (annDirEdges S_in ++ annDirEdges S_rest).Perm (annDirEdges S) := by
      unfold annDirEdges
      rw [← List.flatMap_append]
      exact hPermTris.flatMap (fun _ _ => List.Perm.refl _)
    have hNdSplit : (annDirEdges S_in ++ annDirEdges S_rest).Nodup :=
      hPermDir.nodup_iff.mpr hOri_S.2.1
    intro e he_in he_rest
    exact (List.nodup_append.mp hNdSplit).2.2 e he_in e he_rest rfl

  have hTriPairDirEdge : ∀ (L : List AnnTri3) (t : AnnTri3) (p q : R3),
      t ∈ L → p ≠ q →
      p ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      (p, q) ∈ annDirEdges L ∨ (q, p) ∈ annDirEdges L := by
    intro L t p q ht hpq hp hq
    have hmem : ∀ e ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)),
        e ∈ annDirEdges L := fun e he => List.mem_flatMap.mpr ⟨t, ht, he⟩
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact Or.inl (hmem _ (by simp))
    · exact Or.inr (hmem _ (by simp))
    · exact Or.inr (hmem _ (by simp))
    · exact absurd rfl hpq
    · exact Or.inl (hmem _ (by simp))
    · exact Or.inl (hmem _ (by simp))
    · exact Or.inr (hmem _ (by simp))
    · exact absurd rfl hpq

  have hSeamInter : ∀ y₀ ∈ annSurfCarrier S_in ∩ annSurfCarrier S_rest,
      ∃ e ∈ E_a, y₀ ∈ segment ℝ e.1 e.2 := by
    rintro y₀ ⟨⟨t₁, ht₁_in, hy₀_t1⟩, ⟨t₂, ht₂_rest, hy₀_t2⟩⟩
    obtain ⟨ht₁_S, hPt₁⟩ := List.mem_filter.mp ht₁_in
    obtain ⟨ht₂_S, hPt₂_not⟩ := List.mem_filter.mp ht₂_rest
    have hPt₂ : P t₂ = false := by simpa using hPt₂_not
    have hTriSet_ne : annTriSet t₁ ≠ annTriSet t₂ := by
      intro hEqSet
      have hle2 : ∀ y ∈ annTriSet t₂, plTorusDist (Φ_col y) ≤ r_a := by
        rw [← hEqSet]; exact (hP_true_iff t₁).mp hPt₁
      have hPt2_true : P t₂ = true := (hP_true_iff t₂).mpr hle2
      rw [hPt₂] at hPt2_true; cases hPt2_true
    let a := t₁.1; let b := t₁.2.1; let d := t₁.2.2
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    obtain ⟨hab, hbd, hda⟩ := hNonCollin_distinct (hOri_S.2.2.1 t₁ ht₁_S)
    have hy₀_hull : y₀ ∈ convexHull ℝ (({a, b, d} : Set R3) ∩ V₂) := by
      rw [← hOri_S.2.2.2.1 t₁ ht₁_S t₂ ht₂_S]
      exact ⟨hy₀_t1, hy₀_t2⟩
    have hVertMem : ∀ (L : List AnnTri3) (t : AnnTri3) (v : R3),
        t ∈ L → v ∈ ({t.1, t.2.1, t.2.2} : Set R3) → v ∈ annSurfVerts L := by
      intro L t v ht hv
      unfold annSurfVerts
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
      exact ⟨t, ht, by rcases hv with rfl | rfl | rfl <;> simp⟩
    have hSingleCase : ∀ v : R3,
        v ∈ ({a, b, d} : Set R3) → v ∈ V₂ →
        (({a, b, d} : Set R3) ∩ V₂ ⊆ {v}) →
        ∃ e ∈ E_a, y₀ ∈ segment ℝ e.1 e.2 := by
      intro v hv1 hv2 hSubV
      have hy₀_eq : y₀ = v := by
        have hm := convexHull_mono hSubV hy₀_hull
        rwa [convexHull_singleton, Set.mem_singleton_iff] at hm
      have hv_in : v ∈ annSurfVerts S_in := hVertMem S_in t₁ v ht₁_in hv1
      have hv_rest : v ∈ annSurfVerts S_rest := hVertMem S_rest t₂ v ht₂_rest hv2
      obtain ⟨x, hx_in, hx_rest⟩ := hSpoke_seam v hv_in hv_rest
      exact ⟨(v, x), (hEa_iff (v, x)).mpr ⟨hx_in, hx_rest⟩, hy₀_eq ▸ left_mem_segment ℝ v x⟩
    have hPairCase : ∀ p q : R3,
        p ≠ q → (p, q) ∈ ([(a, b), (b, d), (d, a)] : List (R3 × R3)) →
        p ∈ V₂ → q ∈ V₂ →
        (({a, b, d} : Set R3) ∩ V₂ ⊆ {p, q}) →
        ∃ e ∈ E_a, y₀ ∈ segment ℝ e.1 e.2 := by
      intro p q hpq hpq_in hp2 hq2 hSubPQ
      have hy₀_seg : y₀ ∈ segment ℝ p q := by
        rw [← convexHull_pair]
        exact convexHull_mono hSubPQ hy₀_hull
      have hpq_dir_in : (p, q) ∈ annDirEdges S_in :=
        List.mem_flatMap.mpr ⟨t₁, ht₁_in, hpq_in⟩
      have hqp_dir_rest : (q, p) ∈ annDirEdges S_rest := by
        rcases hTriPairDirEdge S_rest t₂ p q ht₂_rest hpq hp2 hq2 with hsame | hopp
        · exact absurd hsame (hDisj_DirEdges_split (p, q) hpq_dir_in)
        · exact hopp
      exact ⟨(p, q), (hEa_iff (p, q)).mpr ⟨hpq_dir_in, hqp_dir_rest⟩, hy₀_seg⟩
    by_cases ha : a ∈ V₂ <;> by_cases hb : b ∈ V₂ <;> by_cases hd : d ∈ V₂
    · exfalso
      have hThreeSub : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : R3),
          x₁ ≠ x₂ → x₂ ≠ x₃ → x₃ ≠ x₁ →
          x₁ ∈ ({y₁, y₂, y₃} : Set R3) →
          x₂ ∈ ({y₁, y₂, y₃} : Set R3) →
          x₃ ∈ ({y₁, y₂, y₃} : Set R3) →
          ({x₁, x₂, x₃} : Set R3) = {y₁, y₂, y₃} := by
        intro x₁ x₂ x₃ y₁ y₂ y₃ h12 h23 h31 hx1 hx2 hx3
        refine Set.Subset.antisymm
          (by rintro z (rfl | rfl | rfl); exact hx1; exact hx2; exact hx3) ?_
        have hMemFirst : ∀ (u v w : R3),
            x₁ ∈ ({u, v, w} : Set R3) →
            x₂ ∈ ({u, v, w} : Set R3) →
            x₃ ∈ ({u, v, w} : Set R3) →
            u ∈ ({x₁, x₂, x₃} : Set R3) := by
          intro u v w h1 h2 h3
          by_contra hnu
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnu
          obtain ⟨hu1, hu2, hu3⟩ := hnu
          have h1' : x₁ = v ∨ x₁ = w := by
            rcases h1 with h | h | h; exact absurd h.symm hu1; exact Or.inl h; exact Or.inr h
          have h2' : x₂ = v ∨ x₂ = w := by
            rcases h2 with h | h | h; exact absurd h.symm hu2; exact Or.inl h; exact Or.inr h
          have h3' : x₃ = v ∨ x₃ = w := by
            rcases h3 with h | h | h; exact absurd h.symm hu3; exact Or.inl h; exact Or.inr h
          rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2 <;> rcases h3' with e3 | e3
          · exact h12 (e1.trans e2.symm)
          · exact h12 (e1.trans e2.symm)
          · exact h31 (e3.trans e1.symm)
          · exact h23 (e2.trans e3.symm)
          · exact h23 (e2.trans e3.symm)
          · exact h31 (e3.trans e1.symm)
          · exact h12 (e1.trans e2.symm)
          · exact h12 (e1.trans e2.symm)
        have hSwap12 : ∀ {q : R3}, q ∈ ({y₁, y₂, y₃} : Set R3) → q ∈ ({y₂, y₁, y₃} : Set R3) := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
          rcases hq with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hSwap13 : ∀ {q : R3}, q ∈ ({y₁, y₂, y₃} : Set R3) → q ∈ ({y₃, y₁, y₂} : Set R3) := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
          rcases hq with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hzy | hzy | hzy <;> rw [hzy]
        · exact hMemFirst y₁ y₂ y₃ hx1 hx2 hx3
        · exact hMemFirst y₂ y₁ y₃ (hSwap12 hx1) (hSwap12 hx2) (hSwap12 hx3)
        · exact hMemFirst y₃ y₁ y₂ (hSwap13 hx1) (hSwap13 hx2) (hSwap13 hx3)
      have hEqVertSet : ({a, b, d} : Set R3) = V₂ :=
        hThreeSub a b d t₂.1 t₂.2.1 t₂.2.2 hab hbd hda ha hb hd
      exact hTriSet_ne (congr_arg (convexHull ℝ) hEqVertSet)
    · exact hPairCase a b hab (by simp) ha hb (by
        rintro x ⟨rfl | rfl | rfl, hx2⟩
        · exact Set.mem_insert a _
        · exact Set.mem_insert_of_mem a (Set.mem_singleton b)
        · exact absurd hx2 hd)
    · exact hPairCase d a hda (by simp) hd ha (by
        rintro x ⟨rfl | rfl | rfl, hx2⟩
        · exact Set.mem_insert_of_mem d (Set.mem_singleton a)
        · exact absurd hx2 hb
        · exact Set.mem_insert d _)
    · exact hSingleCase a (by simp) ha (by
        rintro x ⟨rfl | rfl | rfl, hx2⟩
        · exact Set.mem_singleton a
        · exact absurd hx2 hb
        · exact absurd hx2 hd)
    · exact hPairCase b d hbd (by simp) hb hd (by
        rintro x ⟨rfl | rfl | rfl, hx2⟩
        · exact absurd hx2 ha
        · exact Set.mem_insert b _
        · exact Set.mem_insert_of_mem b (Set.mem_singleton d))
    · exact hSingleCase b (by simp) hb (by
        rintro x ⟨rfl | rfl | rfl, hx2⟩
        · exact absurd hx2 ha
        · exact Set.mem_singleton b
        · exact absurd hx2 hd)
    · exact hSingleCase d (by simp) hd (by
        rintro x ⟨rfl | rfl | rfl, hx2⟩
        · exact absurd hx2 ha
        · exact absurd hx2 hb
        · exact Set.mem_singleton d)
    · exfalso
      have hEmpty : ({a, b, d} : Set R3) ∩ V₂ = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl | rfl, hx2⟩
        · exact ha hx2
        · exact hb hx2
        · exact hd hx2
      rw [hEmpty, convexHull_empty] at hy₀_hull
      exact hy₀_hull

  have hCov_Ea : planarFrameBdry c_s r_a = (⋃ e ∈ E_a, Φ_col '' segment ℝ e.1 e.2) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu_bdry
      obtain ⟨⟨x_seq, hx_tend, hx_props⟩, ⟨y_seq, hy_tend, hy_props⟩⟩ :=
        hSeamCollarLimits u hu_bdry
      have hx_in_Sin : ∀ n : ℕ, x_seq n ∈ annSurfCarrier S_in := by
        intro n
        obtain ⟨hx_core, hΨ_x, hΦb_x, hr_lt⟩ := hx_props n
        have hx_S : x_seq n ∈ annSurfCarrier S := by
          rw [hCarr_S]; exact ⟨hx_core, hΨ_x, hΦb_x⟩
        rcases hx_S with ⟨t, ht_S, hx_t⟩
        have hPt : P t = true := by
          cases hPb : P t
          · exfalso; linarith [hP_false_ge t ht_S hPb (x_seq n) hx_t]
          · rfl
        exact ⟨t, List.mem_filter.mpr ⟨ht_S, hPt⟩, hx_t⟩
      have hy_in_Srest : ∀ n : ℕ, y_seq n ∈ annSurfCarrier S_rest := by
        intro n
        obtain ⟨hy_core, hΨ_y, hΦb_y, hr_gt⟩ := hy_props n
        have hy_S : y_seq n ∈ annSurfCarrier S := by
          rw [hCarr_S]; exact ⟨hy_core, hΨ_y, hΦb_y⟩
        rcases hy_S with ⟨t, ht_S, hy_t⟩
        have hPt : P t = false := by
          cases hPb : P t
          · rfl
          · exfalso; linarith [(hP_true_iff t).mp hPb (y_seq n) hy_t]
        exact ⟨t, List.mem_filter.mpr ⟨ht_S, by simp [hPt]⟩, hy_t⟩
      have hβu_Sin : β_in u ∈ annSurfCarrier S_in :=
        (hClosed_AnnSurf S_in).mem_of_tendsto hx_tend (Filter.Eventually.of_forall hx_in_Sin)
      have hβu_Srest : β_in u ∈ annSurfCarrier S_rest :=
        (hClosed_AnnSurf S_rest).mem_of_tendsto hy_tend (Filter.Eventually.of_forall hy_in_Srest)
      obtain ⟨e, he_a, hβu_seg⟩ := hSeamInter (β_in u) ⟨hβu_Sin, hβu_Srest⟩
      have hu_sh : u ∈ plTorusShell (1 / 4) (5 / 16) :=
        (hBdry_sub_shell (by linarith) (by linarith) u hu_bdry).1
      exact Set.mem_biUnion he_a ⟨β_in u, hβu_seg, hInv_βin u hu_sh⟩
    · rintro u hu_union
      rw [Set.mem_iUnion₂] at hu_union
      rcases hu_union with ⟨e, he_a, y, hy_seg, rfl⟩
      exact (hProps_Ea e he_a).2 y hy_seg

  have hEa_ne : E_a ≠ [] := by
    intro hnil
    let u_east : R3 := BraidClosure.mkR3 (2 + r_a) c_s 0
    have hu_east : u_east ∈ planarFrameBdry c_s r_a := by
      have h0 : u_east 0 = 2 + r_a := by simp [u_east, BraidClosure.mkR3]
      have h1 : u_east 1 = c_s := by simp [u_east, BraidClosure.mkR3]
      have h2 : u_east 2 = 0 := by simp [u_east, BraidClosure.mkR3]
      refine ⟨?_, h1⟩
      rw [h0, h2, show 2 + r_a - 2 = r_a by ring, abs_of_pos hra_pos, abs_zero]
      exact max_eq_left (le_of_lt hra_pos)
    rw [hCov_Ea, hnil] at hu_east
    simp at hu_east

  exact ⟨S_in, E_a, hOri_Sin, hEa_ne, hEa_nd, hPerm_Sin,
    hCarr_Sin, hDet_Sin, hProps_Ea, hCov_Ea, hDisjSeg_Ea⟩


theorem ann_tri_surf_midpoint_ray_winding_sum : ∀ (r₁ r_a : ℝ) (L : List AnnTri3) (ϕ : R3 → ℝ × ℝ) (E_in E_a : List (R3 × R3)),
      0 < r₁ →
      r₁ < r_a →
      IsOrientedTriSurf2 L →
      ContinuousOn ϕ (annSurfCarrier L) →
      Set.InjOn ϕ (annSurfCarrier L) →
      (∀ y ∈ annSurfCarrier L, r₁ ≤ max (|(ϕ y).1|) (|(ϕ y).2|)) →
      E_in ≠ [] →
      E_in.Nodup →
      E_a.Nodup →
      (annBdryEdges L).Perm (E_in ++ E_a) →
      (∀ e ∈ E_in,
        max (|(ϕ e.1).1|) (|(ϕ e.1).2|) = r₁ ∧
        max (|(ϕ e.2).1|) (|(ϕ e.2).2|) = r₁ ∧
        ϕ '' segment ℝ e.1 e.2 = segment ℝ (ϕ e.1) (ϕ e.2) ∧
        (((ϕ e.1).1 ≤ (ϕ e.1).2 ∧ (ϕ e.2).1 ≤ (ϕ e.2).2) ∨
         ((ϕ e.1).2 ≤ (ϕ e.1).1 ∧ (ϕ e.2).2 ≤ (ϕ e.2).1)) ∧
        (((ϕ e.1).1 ≤ -((ϕ e.1).2) ∧ (ϕ e.2).1 ≤ -((ϕ e.2).2)) ∨
         (-((ϕ e.1).2) ≤ (ϕ e.1).1 ∧ -((ϕ e.2).2) ≤ (ϕ e.2).1))) →
      {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r₁} = (⋃ e ∈ E_in, segment ℝ (ϕ e.1) (ϕ e.2)) →
      (∀ e₁ ∈ E_in, ∀ e₂ ∈ E_in, e₁ ≠ e₂ →
        Disjoint (openSegment ℝ (ϕ e₁.1) (ϕ e₁.2)) (segment ℝ (ϕ e₂.1) (ϕ e₂.2))) →
      (∀ e ∈ E_a, ∀ y ∈ segment ℝ e.1 e.2, max (|(ϕ y).1|) (|(ϕ y).2|) = r_a) →
      ∃ (N : ℕ) (σ_in : ℤ),
        (σ_in = 1 ∨ σ_in = -1) ∧
        (∀ e ∈ E_a, ∀ k : Fin (2 ^ N),
          let q₀ := (1 - (k.val : ℝ) / (2 ^ N : ℝ)) • e.1 + ((k.val : ℝ) / (2 ^ N : ℝ)) • e.2
          let q₁ := (1 - ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.1 +
            (((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.2
          ∀ y ∈ segment ℝ q₀ q₁,
            max (|(ϕ y).1 - (ϕ q₀).1|) (|(ϕ y).2 - (ϕ q₀).2|) < r₁ / 2) ∧
        (∀ e ∈ E_in, 0 < (σ_in : ℝ) * ((ϕ e.1).1 * (ϕ e.2).2 - (ϕ e.1).2 * (ϕ e.2).1)) ∧
        σ_in +
          (E_a.map (fun e =>
            ∑ k : Fin (2 ^ N),
              edgeCrossInt
                (ϕ ((1 - (k.val : ℝ) / (2 ^ N : ℝ)) • e.1 + ((k.val : ℝ) / (2 ^ N : ℝ)) • e.2))
                (ϕ ((1 - ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.1 +
                  (((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.2))
                (0, 0))).sum = 0 :=
by
  classical
  intro r₁ r_a L ϕ E_in E_a
    hr₁ hr₁_ra hOri hCont_ϕ hInj_ϕ hOut
    hEin_ne hEin_nd _hEa_nd hPerm
    hEin_props hCov_Ein hDisj_Ein hEa_props
  obtain ⟨_hL_nd, hDir_nd, hNonColl, _hConform, hFans⟩ := hOri

  
  
  
  have hDistVerts : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hnc := hNonColl t ht
    refine ⟨fun h => hnc ?_, fun h => hnc ?_, fun h => hnc ?_⟩
    · exact (collinear_pair ℝ t.2.1 t.2.2).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
    · exact (collinear_pair ℝ t.1 t.2.2).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
    · exact (collinear_pair ℝ t.1 t.2.1).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)

  have hDirProps : ∀ e ∈ annDirEdges L,
      e.1 ≠ e.2 ∧ segment ℝ e.1 e.2 ⊆ annSurfCarrier L ∧
      e.1 ∈ annSurfVerts L ∧ e.2 ∈ annSurfVerts L := by
    intro e he
    unfold annDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    obtain ⟨hne12, hne23, hne31⟩ := hDistVerts t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    have hSub : ∀ u v : R3, u ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        v ∈ ({t.1, t.2.1, t.2.2} : Set R3) → segment ℝ u v ⊆ annSurfCarrier L := by
      intro u v hu hv y hy
      refine ⟨t, ht, ?_⟩
      rw [← convexHull_pair] at hy
      exact convexHull_mono
        (fun z hz => by rcases hz with rfl | rfl; exact hu; exact hv) hy
    have hVert : ∀ u : R3, u ∈ ([t.1, t.2.1, t.2.2] : List R3) → u ∈ annSurfVerts L := by
      intro u hu
      unfold annSurfVerts
      simp only [List.mem_dedup, List.mem_flatMap]
      exact ⟨t, ht, hu⟩
    rcases he_t with rfl | rfl | rfl
    · exact ⟨hne12, hSub t.1 t.2.1 (by simp) (by simp), hVert t.1 (by simp), hVert t.2.1 (by simp)⟩
    · exact ⟨hne23, hSub t.2.1 t.2.2 (by simp) (by simp), hVert t.2.1 (by simp), hVert t.2.2 (by simp)⟩
    · exact ⟨hne31, hSub t.2.2 t.1 (by simp) (by simp), hVert t.2.2 (by simp), hVert t.1 (by simp)⟩

  have hMem_bdry : ∀ e : R3 × R3,
      e ∈ annBdryEdges L ↔ e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
    intro e
    unfold annBdryEdges
    simp [List.mem_filter]

  have hOut_iff : ∀ v x : R3,
      (v, x) ∈ annDirEdges L ↔ ∃ y : R3, (x, y) ∈ annLinkArrows L v := by
    intro v x
    unfold annDirEdges annLinkArrows
    simp only [List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨hne12, hne23, hne31⟩ := hDistVerts t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t.2.2, t, ht, by simp⟩
      · exact ⟨t.1, t, ht, by simp [Ne.symm hne12]⟩
      · exact ⟨t.2.1, t, ht, by simp [hne31, Ne.symm hne23]⟩
    · rintro ⟨y, ⟨v₁, v₂, v₃⟩, ht, hopt⟩
      refine ⟨(v₁, v₂, v₃), ht, ?_⟩
      dsimp only at hopt ⊢
      by_cases h1 : v = v₁
      · simp [h1] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h1]
      · simp [h1] at hopt
        by_cases h2 : v = v₂
        · simp [h2] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h2]
        · simp [h2] at hopt
          by_cases h3 : v = v₃
          · simp [h3] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h3]
          · simp [h3] at hopt

  have hIn_iff : ∀ v x : R3,
      (x, v) ∈ annDirEdges L ↔ ∃ y : R3, (y, x) ∈ annLinkArrows L v := by
    intro v x
    unfold annDirEdges annLinkArrows
    simp only [List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨hne12, hne23, hne31⟩ := hDistVerts t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t.2.2, t, ht, by simp [Ne.symm hne12]⟩
      · exact ⟨t.1, t, ht, by simp [hne31, Ne.symm hne23]⟩
      · exact ⟨t.2.1, t, ht, by simp⟩
    · rintro ⟨y, ⟨v₁, v₂, v₃⟩, ht, hopt⟩
      refine ⟨(v₁, v₂, v₃), ht, ?_⟩
      dsimp only at hopt ⊢
      by_cases h1 : v = v₁
      · simp [h1] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h1]
      · simp [h1] at hopt
        by_cases h2 : v = v₂
        · simp [h2] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h2]
        · simp [h2] at hopt
          by_cases h3 : v = v₃
          · simp [h3] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h3]
          · simp [h3] at hopt

  have hBdryDeg : ∀ v ∈ annSurfVerts L,
      (∃ e₀ ∈ annBdryEdges L, e₀.1 = v ∨ e₀.2 = v) →
      ∃ u_in u_out : R3, u_in ≠ u_out ∧
        (∀ x : R3, (x, v) ∈ annBdryEdges L ↔ x = u_in) ∧
        (∀ x : R3, (v, x) ∈ annBdryEdges L ↔ x = u_out) := by
    intro v hv hex_e₀
    obtain ⟨us, hus_nd, _, hFan⟩ := hFans v hv
    rcases hFan with ⟨hus3, hPermCyc⟩ | ⟨hus2, hPermOpen⟩
    · exfalso
      rcases hex_e₀ with ⟨⟨a, b⟩, he₀_bdry, he₀_v⟩
      rw [hMem_bdry] at he₀_bdry
      have hPos : 0 < us.length := by omega
      have hSymm : ∀ x : R3, (v, x) ∈ annDirEdges L ↔ (x, v) ∈ annDirEdges L := by
        intro x
        rw [hOut_iff, hIn_iff]
        constructor
        · rintro ⟨y, hxy⟩
          rw [hPermCyc.mem_iff, List.mem_map] at hxy
          rcases hxy with ⟨i, _, hi_eq⟩
          have hx_eq : us[i.val]'i.isLt = x := (Prod.mk.inj hi_eq).1
          let j_val : ℕ := (i.val + us.length - 1) % us.length
          have hj_lt : j_val < us.length := Nat.mod_lt _ hPos
          have hj_next : (j_val + 1) % us.length = i.val := by
            dsimp [j_val]
            have hi_lt := i.isLt
            by_cases hi0 : i.val = 0
            · simp [hi0, Nat.mod_eq_of_lt (by omega : us.length - 1 < us.length),
                Nat.sub_add_cancel (by omega : 1 ≤ us.length)]
            · have hle : i.val + us.length - 1 = us.length + (i.val - 1) := by omega
              have hi1_lt : i.val - 1 < us.length := by omega
              have hi1_add : i.val - 1 + 1 = i.val := by omega
              rw [hle, Nat.add_mod_left, Nat.mod_eq_of_lt hi1_lt, hi1_add, Nat.mod_eq_of_lt hi_lt]
          refine ⟨us[j_val]'hj_lt, hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          refine ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
          dsimp only
          simp only [hj_next, hx_eq]
        · rintro ⟨y, hyx⟩
          rw [hPermCyc.mem_iff, List.mem_map] at hyx
          rcases hyx with ⟨i, _, hi_eq⟩
          have hx_eq : us[(i.val + 1) % us.length]'(Nat.mod_lt _ hPos) = x := (Prod.mk.inj hi_eq).2
          let j_val : ℕ := (i.val + 1) % us.length
          have hj_lt : j_val < us.length := Nat.mod_lt _ hPos
          refine ⟨us[(j_val + 1) % us.length]'(Nat.mod_lt _ hPos), hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, Prod.ext hx_eq rfl⟩
      dsimp only at he₀_v
      rcases he₀_v with rfl | rfl
      · exact he₀_bdry.2 ((hSymm b).mp he₀_bdry.1)
      · exact he₀_bdry.2 ((hSymm a).mpr he₀_bdry.1)
    · have h0_lt : 0 < us.length := by omega
      have hlast_lt : us.length - 1 < us.length := by omega
      let u_out : R3 := us[0]'h0_lt
      let u_in : R3 := us[us.length - 1]'hlast_lt
      have hne_u : u_in ≠ u_out := by
        intro hEq
        have hidx : us.length - 1 = 0 := (hus_nd.getElem_inj_iff).mp hEq
        omega
      refine ⟨u_in, u_out, hne_u, fun x => ?_, fun x => ?_⟩
      · rw [hMem_bdry, hIn_iff, hOut_iff]
        constructor
        · rintro ⟨⟨y, hyx⟩, hnot_out⟩
          rw [hPermOpen.mem_iff, List.mem_map] at hyx
          rcases hyx with ⟨i, _, hi_eq⟩
          have hx_eq : us[i.val + 1]'(by omega) = x := (Prod.mk.inj hi_eq).2
          have hi_lt := i.isLt
          by_cases hlast : i.val + 1 = us.length - 1
          · rw [← hx_eq]; dsimp only [u_in]; congr 1
          · exfalso
            apply hnot_out
            refine ⟨us[i.val + 2]'(by omega), hPermOpen.symm.subset ?_⟩
            rw [List.mem_map]
            exact ⟨⟨i.val + 1, by omega⟩, List.mem_finRange _, Prod.ext hx_eq rfl⟩
        · rintro rfl
          refine ⟨?_, ?_⟩
          · refine ⟨us[us.length - 2]'(by omega), hPermOpen.symm.subset ?_⟩
            rw [List.mem_map]
            refine ⟨⟨us.length - 2, by omega⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
            have hidx : us.length - 2 + 1 = us.length - 1 := by omega
            simp only [u_in, hidx]
          · rintro ⟨y, hy⟩
            rw [hPermOpen.mem_iff, List.mem_map] at hy
            rcases hy with ⟨i, _, hi_eq⟩
            have heq : us[i.val]'(by omega) = us[us.length - 1]'hlast_lt := (Prod.mk.inj hi_eq).1
            have hi_idx : i.val = us.length - 1 := (hus_nd.getElem_inj_iff).mp heq
            have hi_lt := i.isLt
            omega
      · rw [hMem_bdry, hOut_iff, hIn_iff]
        constructor
        · rintro ⟨⟨y, hxy⟩, hnot_in⟩
          rw [hPermOpen.mem_iff, List.mem_map] at hxy
          rcases hxy with ⟨i, _, hi_eq⟩
          have hx_eq : us[i.val]'(by omega) = x := (Prod.mk.inj hi_eq).1
          have hi_lt := i.isLt
          by_cases hzero : i.val = 0
          · rw [← hx_eq]; dsimp only [u_out]; congr 1
          · exfalso
            apply hnot_in
            refine ⟨us[i.val - 1]'(by omega), hPermOpen.symm.subset ?_⟩
            rw [List.mem_map]
            refine ⟨⟨i.val - 1, by omega⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
            dsimp only
            have hidx : i.val - 1 + 1 = i.val := by omega
            simp only [hidx, hx_eq]
        · rintro rfl
          refine ⟨?_, ?_⟩
          · refine ⟨us[1]'(by omega), hPermOpen.symm.subset ?_⟩
            rw [List.mem_map]
            exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
          · rintro ⟨y, hy⟩
            rw [hPermOpen.mem_iff, List.mem_map] at hy
            rcases hy with ⟨i, _, hi_eq⟩
            have heq : us[i.val + 1]'(by omega) = us[0]'h0_lt := (Prod.mk.inj hi_eq).2
            have hi_idx : i.val + 1 = 0 := (hus_nd.getElem_inj_iff).mp heq
            omega

  have hDeg_Ein : ∀ v : R3, (∃ e₀ ∈ E_in, v = e₀.1 ∨ v = e₀.2) →
      ∃ u_in u_out : R3, u_in ≠ u_out ∧
        (∀ x : R3, (x, v) ∈ E_in ↔ x = u_in) ∧
        (∀ x : R3, (v, x) ∈ E_in ↔ x = u_out) := by
    rintro v ⟨e₀, he₀, hv_e₀⟩
    have he₀_bdry : e₀ ∈ annBdryEdges L := hPerm.symm.subset (List.mem_append_left _ he₀)
    have he₀_dir : e₀ ∈ annDirEdges L := (hMem_bdry e₀).mp he₀_bdry |>.1
    have hv_r1 : max (|(ϕ v).1|) (|(ϕ v).2|) = r₁ := by
      rcases hv_e₀ with rfl | rfl
      · exact (hEin_props e₀ he₀).1
      · exact (hEin_props e₀ he₀).2.1
    have hv_vert : v ∈ annSurfVerts L := by
      rcases hv_e₀ with rfl | rfl
      · exact (hDirProps e₀ he₀_dir).2.2.1
      · exact (hDirProps e₀ he₀_dir).2.2.2
    have hNotEa : ∀ e ∈ E_a, v ≠ e.1 ∧ v ≠ e.2 := by
      intro e he
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hra : max (|(ϕ v).1|) (|(ϕ v).2|) = r_a :=
          hEa_props e he v (h ▸ left_mem_segment ℝ e.1 e.2)
        linarith
      · have hra : max (|(ϕ v).1|) (|(ϕ v).2|) = r_a :=
          hEa_props e he v (h ▸ right_mem_segment ℝ e.1 e.2)
        linarith
    obtain ⟨u_in, u_out, hne_u, hin_iff, hout_iff⟩ :=
      hBdryDeg v hv_vert ⟨e₀, he₀_bdry, hv_e₀.imp Eq.symm Eq.symm⟩
    refine ⟨u_in, u_out, hne_u, fun x => ?_, fun x => ?_⟩
    · rw [← hin_iff x, hPerm.mem_iff, List.mem_append]
      exact ⟨fun h => Or.inl h, fun h => h.resolve_right fun hea => (hNotEa (x, v) hea).2 rfl⟩
    · rw [← hout_iff x, hPerm.mem_iff, List.mem_append]
      exact ⟨fun h => Or.inl h, fun h => h.resolve_right fun hea => (hNotEa (v, x) hea).1 rfl⟩

  
  
  
  have hComp_tri : ∀ a b c : R3, IsCompact (convexHull ℝ ({a, b, c} : Set R3)) := by
    intro a b c
    let Δ : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}
    let g : ℝ × ℝ → R3 := fun w => (1 - w.1 - w.2) • a + w.1 • b + w.2 • c
    have hCl_Δ : IsClosed Δ :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hIcc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    have hComp_Δ : IsCompact Δ :=
      IsCompact.of_isClosed_subset (hIcc.prod hIcc) hCl_Δ
        (fun w ⟨h1, h2, h12⟩ => ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩)
    have hCont_g : Continuous g := by
      have hc1 : Continuous (fun w : ℝ × ℝ => (1 : ℝ) - w.1 - w.2) :=
        ((continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)).sub continuous_fst).sub
          continuous_snd
      have hca : Continuous (fun w : ℝ × ℝ => (1 - w.1 - w.2) • a) :=
        hc1.smul (continuous_const : Continuous fun _ : ℝ × ℝ => a)
      have hcb : Continuous (fun w : ℝ × ℝ => w.1 • b) :=
        continuous_fst.smul (continuous_const : Continuous fun _ : ℝ × ℝ => b)
      have hcc : Continuous (fun w : ℝ × ℝ => w.2 • c) :=
        continuous_snd.smul (continuous_const : Continuous fun _ : ℝ × ℝ => c)
      exact (hca.add hcb).add hcc
    have hEq_hull : convexHull ℝ ({a, b, c} : Set R3) = g '' Δ := by
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ ?_
        · intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨(0, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by simp [g]⟩
          · exact ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by simp [g]⟩
          · exact ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, by simp [g]⟩
        · rintro _ ⟨w, ⟨hw1, hw2, hw12⟩, rfl⟩ _ ⟨w', ⟨hw1', hw2', hw12'⟩, rfl⟩ α β hα hβ hαβ
          refine ⟨(α * w.1 + β * w'.1, α * w.2 + β * w'.2),
            ⟨by positivity, by positivity, ?_⟩, ?_⟩
          · calc (α * w.1 + β * w'.1) + (α * w.2 + β * w'.2)
                = α * (w.1 + w.2) + β * (w'.1 + w'.2) := by ring
              _ ≤ α * 1 + β * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hw12 hα)
                  (mul_le_mul_of_nonneg_left hw12' hβ)
              _ = 1 := by linarith
          · have h1 : 1 - (α * w.1 + β * w'.1) - (α * w.2 + β * w'.2) =
                α * (1 - w.1 - w.2) + β * (1 - w'.1 - w'.2) := by
              linear_combination -hαβ
            dsimp only [g]
            rw [h1]
            module
      · rintro _ ⟨w, ⟨hw1, hw2, hw12⟩, rfl⟩
        have ha : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hb : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hc : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        rcases eq_or_lt_of_le (add_nonneg hw1 hw2) with hzero | hpos
        · have hw1_z : w.1 = 0 := by linarith
          have hw2_z : w.2 = 0 := by linarith
          dsimp only [g]
          rw [hw1_z, hw2_z]
          simpa using ha
        · let s : ℝ := w.1 + w.2
          have hs_ne : s ≠ 0 := ne_of_gt hpos
          have hq : (w.1 / s) • b + (w.2 / s) • c ∈ convexHull ℝ ({a, b, c} : Set R3) :=
            convex_convexHull ℝ _ hb hc
              (div_nonneg hw1 (le_of_lt hpos)) (div_nonneg hw2 (le_of_lt hpos))
              (by dsimp [s]; rw [← add_div, div_self hs_ne])
          have hcomb := convex_convexHull ℝ _ ha hq
            (by linarith : 0 ≤ 1 - w.1 - w.2) (le_of_lt hpos) (by ring)
          have hEqVec : (1 - w.1 - w.2) • a + s • ((w.1 / s) • b + (w.2 / s) • c) = g w := by
            dsimp only [g]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
                mul_div_cancel₀ _ hs_ne, add_assoc]
          rwa [← hEqVec]
    rw [hEq_hull]
    exact hComp_Δ.image hCont_g

  have hComp_all : ∀ K : List AnnTri3, IsCompact (annSurfCarrier K) := by
    intro K
    induction K with
    | nil =>
        have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEq]; exact isCompact_empty
    | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        exact (hComp_tri t.1 t.2.1 t.2.2).union ih
  have hComp_L : IsCompact (annSurfCarrier L) := hComp_all L

  obtain ⟨δ, hδ_pos, hδ_raw⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_L.uniformContinuousOn_of_continuous hCont_ϕ) (r₁ / 2) (by linarith)

  have hδ_var : ∀ x ∈ annSurfCarrier L, ∀ y ∈ annSurfCarrier L, dist x y < δ →
      max (|(ϕ x).1 - (ϕ y).1|) (|(ϕ x).2 - (ϕ y).2|) < r₁ / 2 := by
    intro x hx y hy hd
    have h1 := hδ_raw x hx y hy hd
    rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1

  let D_max : ℝ :=
    (L.map (fun t => ‖t.2.1 - t.1‖ + ‖t.2.2 - t.2.1‖ + ‖t.1 - t.2.2‖)).sum + 1
  obtain ⟨N, hN_pow⟩ := pow_unbounded_of_one_lt (D_max / δ) (by norm_num : (1 : ℝ) < 2)
  have hN_bound : D_max < (2 ^ N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_pow

  have hTriMax : ∀ t ∈ L,
      max ‖t.2.1 - t.1‖ (max ‖t.2.2 - t.2.1‖ ‖t.1 - t.2.2‖) < (2 ^ N : ℝ) * δ := by
    intro t ht
    have hNonneg : ∀ r ∈ L.map (fun s : AnnTri3 =>
        ‖s.2.1 - s.1‖ + ‖s.2.2 - s.2.1‖ + ‖s.1 - s.2.2‖), (0 : ℝ) ≤ r := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨s, _, rfl⟩
      positivity
    have hle := List.single_le_sum hNonneg
      (‖t.2.1 - t.1‖ + ‖t.2.2 - t.2.1‖ + ‖t.1 - t.2.2‖)
      (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hsum_lt : ‖t.2.1 - t.1‖ + ‖t.2.2 - t.2.1‖ + ‖t.1 - t.2.2‖ < (2 ^ N : ℝ) * δ := by
      dsimp only [D_max] at hN_bound
      linarith
    have h01 : 0 ≤ ‖t.2.1 - t.1‖ := norm_nonneg _
    have h12 : 0 ≤ ‖t.2.2 - t.2.1‖ := norm_nonneg _
    have h20 : 0 ≤ ‖t.1 - t.2.2‖ := norm_nonneg _
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))

  have hMesh_Ea : ∀ e ∈ E_a, ∀ k : Fin (2 ^ N),
      let q₀ := (1 - (k.val : ℝ) / (2 ^ N : ℝ)) • e.1 + ((k.val : ℝ) / (2 ^ N : ℝ)) • e.2
      let q₁ := (1 - ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.1 +
        (((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.2
      ∀ y ∈ segment ℝ q₀ q₁,
        max (|(ϕ y).1 - (ϕ q₀).1|) (|(ϕ y).2 - (ϕ q₀).2|) < r₁ / 2 := by
    intro e he k q₀ q₁ y hy
    have he_bdry : e ∈ annBdryEdges L := hPerm.symm.subset (List.mem_append_right _ he)
    have he_dir : e ∈ annDirEdges L := (hMem_bdry e).mp he_bdry |>.1
    have hseg_carr : segment ℝ e.1 e.2 ⊆ annSurfCarrier L := (hDirProps e he_dir).2.1
    have he_norm : ‖e.2 - e.1‖ < (2 ^ N : ℝ) * δ := by
      unfold annDirEdges at he_dir
      rw [List.mem_flatMap] at he_dir
      rcases he_dir with ⟨t, ht, he_t⟩
      have htm := hTriMax t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl
      · exact lt_of_le_of_lt (le_max_left _ _) htm
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) htm
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) htm
    have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
    have hk_le : (k.val : ℝ) + 1 ≤ (2 ^ N : ℝ) := by
      have hk1 : k.val + 1 ≤ 2 ^ N := k.isLt
      have hcast : ((k.val + 1 : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := Nat.cast_le.mpr hk1
      push_cast at hcast
      exact hcast
    have hq₀_seg : q₀ ∈ segment ℝ e.1 e.2 := by
      refine ⟨1 - (k.val : ℝ) / (2 ^ N : ℝ), (k.val : ℝ) / (2 ^ N : ℝ), ?_, by positivity, by ring, rfl⟩
      rw [sub_nonneg, div_le_one h2N_pos]
      linarith
    have hq₁_seg : q₁ ∈ segment ℝ e.1 e.2 := by
      refine ⟨1 - ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ), ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ),
        ?_, by positivity, by ring, rfl⟩
      rw [sub_nonneg, div_le_one h2N_pos]
      push_cast
      exact hk_le
    have hy_carr : y ∈ annSurfCarrier L :=
      hseg_carr ((convex_segment e.1 e.2).segment_subset hq₀_seg hq₁_seg hy)
    have hq₀_carr : q₀ ∈ annSurfCarrier L := hseg_carr hq₀_seg
    rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
    have hb_le1 : b ≤ 1 := by linarith
    have hq_diff : q₁ - q₀ = (1 / (2 ^ N : ℝ)) • (e.2 - e.1) := by
      dsimp only [q₀, q₁]
      push_cast
      module
    have hy_diff : (a • q₀ + b • q₁) - q₀ = (b / (2 ^ N : ℝ)) • (e.2 - e.1) := by
      have h1 : (a • q₀ + b • q₁) - q₀ = (a + b - 1) • q₀ + b • (q₁ - q₀) := by module
      rw [h1, hab, sub_self, zero_smul, zero_add, hq_diff, smul_smul, mul_one_div]
    have hdist_lt : dist (a • q₀ + b • q₁) q₀ < δ := by
      rw [dist_eq_norm, hy_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hle1 : (b / (2 ^ N : ℝ)) * ‖e.2 - e.1‖ ≤ (1 / (2 ^ N : ℝ)) * ‖e.2 - e.1‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact div_le_div_of_nonneg_right hb_le1 (le_of_lt h2N_pos)
      have hlt2 : (1 / (2 ^ N : ℝ)) * ‖e.2 - e.1‖ < δ := by
        rw [one_div_mul_eq_div, div_lt_iff₀ h2N_pos, mul_comm]
        exact he_norm
      exact lt_of_le_of_lt hle1 hlt2
    exact hδ_var _ hy_carr _ hq₀_carr hdist_lt

  
  
  
  let cross0 : ℝ × ℝ → ℝ × ℝ → ℝ := fun a b => a.1 * b.2 - a.2 * b.1
  let IsSideEdge : ℝ × ℝ → ℝ × ℝ → Prop := fun a b =>
    a ≠ b ∧
    max (|a.1|) (|a.2|) = r₁ ∧
    max (|b.1|) (|b.2|) = r₁ ∧
    ((a.1 ≤ a.2 ∧ b.1 ≤ b.2) ∨ (a.2 ≤ a.1 ∧ b.2 ≤ b.1)) ∧
    ((a.1 ≤ -a.2 ∧ b.1 ≤ -b.2) ∨ (-a.2 ≤ a.1 ∧ -b.2 ≤ b.1))

  have hSideClass : ∀ a b : ℝ × ℝ, IsSideEdge a b →
      (a.1 = r₁ ∧ b.1 = r₁ ∧ |a.2| ≤ r₁ ∧ |b.2| ≤ r₁) ∨
      (a.2 = r₁ ∧ b.2 = r₁ ∧ |a.1| ≤ r₁ ∧ |b.1| ≤ r₁) ∨
      (a.1 = -r₁ ∧ b.1 = -r₁ ∧ |a.2| ≤ r₁ ∧ |b.2| ≤ r₁) ∨
      (a.2 = -r₁ ∧ b.2 = -r₁ ∧ |a.1| ≤ r₁ ∧ |b.1| ≤ r₁) := by
    rintro a b ⟨_, hma, hmb, hd1, hd2⟩
    have ha1_le : |a.1| ≤ r₁ := le_trans (le_max_left _ _) (le_of_eq hma)
    have ha2_le : |a.2| ≤ r₁ := le_trans (le_max_right _ _) (le_of_eq hma)
    have hb1_le : |b.1| ≤ r₁ := le_trans (le_max_left _ _) (le_of_eq hmb)
    have hb2_le : |b.2| ≤ r₁ := le_trans (le_max_right _ _) (le_of_eq hmb)
    rcases hd1 with ⟨ha12, hb12⟩ | ⟨ha21, hb21⟩ <;>
      rcases hd2 with ⟨ha1n2, hb1n2⟩ | ⟨han21, hbn21⟩
    · 
      right; right; left
      have ha_abs2 : |a.2| ≤ -a.1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb_abs2 : |b.2| ≤ -b.1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ha1_abs : |a.1| = -a.1 := abs_of_nonpos (by linarith [abs_nonneg a.2])
      have hb1_abs : |b.1| = -b.1 := abs_of_nonpos (by linarith [abs_nonneg b.2])
      rw [ha1_abs, max_eq_left ha_abs2] at hma
      rw [hb1_abs, max_eq_left hb_abs2] at hmb
      exact ⟨by linarith, by linarith, ha2_le, hb2_le⟩
    · 
      right; left
      have ha_abs1 : |a.1| ≤ a.2 := abs_le.mpr ⟨by linarith, ha12⟩
      have hb_abs1 : |b.1| ≤ b.2 := abs_le.mpr ⟨by linarith, hb12⟩
      have ha2_abs : |a.2| = a.2 := abs_of_nonneg (by linarith [abs_nonneg a.1])
      have hb2_abs : |b.2| = b.2 := abs_of_nonneg (by linarith [abs_nonneg b.1])
      rw [ha2_abs, max_eq_right ha_abs1] at hma
      rw [hb2_abs, max_eq_right hb_abs1] at hmb
      exact ⟨hma, hmb, ha1_le, hb1_le⟩
    · 
      right; right; right
      have ha_abs1 : |a.1| ≤ -a.2 := abs_le.mpr ⟨by linarith, ha1n2⟩
      have hb_abs1 : |b.1| ≤ -b.2 := abs_le.mpr ⟨by linarith, hb1n2⟩
      have ha2_abs : |a.2| = -a.2 := abs_of_nonpos (by linarith [abs_nonneg a.1])
      have hb2_abs : |b.2| = -b.2 := abs_of_nonpos (by linarith [abs_nonneg b.1])
      rw [ha2_abs, max_eq_right ha_abs1] at hma
      rw [hb2_abs, max_eq_right hb_abs1] at hmb
      exact ⟨by linarith, by linarith, ha1_le, hb1_le⟩
    · 
      left
      have ha_abs2 : |a.2| ≤ a.1 := abs_le.mpr ⟨by linarith, ha21⟩
      have hb_abs2 : |b.2| ≤ b.1 := abs_le.mpr ⟨by linarith, hb21⟩
      have ha1_abs : |a.1| = a.1 := abs_of_nonneg (by linarith [abs_nonneg a.2])
      have hb1_abs : |b.1| = b.1 := abs_of_nonneg (by linarith [abs_nonneg b.2])
      rw [ha1_abs, max_eq_left ha_abs2] at hma
      rw [hb1_abs, max_eq_left hb_abs2] at hmb
      exact ⟨hma, hmb, ha2_le, hb2_le⟩

  have hCross_ne : ∀ a b : ℝ × ℝ, IsSideEdge a b → cross0 a b ≠ 0 := by
    intro a b hs
    have hne : a ≠ b := hs.1
    rcases hSideClass a b hs with ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ |
        ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩
    · have h2 : a.2 ≠ b.2 := fun h => hne (Prod.ext (ha.trans hb.symm) h)
      have hfac : cross0 a b = r₁ * (b.2 - a.2) := by dsimp [cross0]; rw [ha, hb]; ring
      rw [hfac]; exact mul_ne_zero (ne_of_gt hr₁) (sub_ne_zero.mpr h2.symm)
    · have h1 : a.1 ≠ b.1 := fun h => hne (Prod.ext h (ha.trans hb.symm))
      have hfac : cross0 a b = r₁ * (a.1 - b.1) := by dsimp [cross0]; rw [ha, hb]; ring
      rw [hfac]; exact mul_ne_zero (ne_of_gt hr₁) (sub_ne_zero.mpr h1)
    · have h2 : a.2 ≠ b.2 := fun h => hne (Prod.ext (ha.trans hb.symm) h)
      have hfac : cross0 a b = r₁ * (a.2 - b.2) := by dsimp [cross0]; rw [ha, hb]; ring
      rw [hfac]; exact mul_ne_zero (ne_of_gt hr₁) (sub_ne_zero.mpr h2)
    · have h1 : a.1 ≠ b.1 := fun h => hne (Prod.ext h (ha.trans hb.symm))
      have hfac : cross0 a b = r₁ * (b.1 - a.1) := by dsimp [cross0]; rw [ha, hb]; ring
      rw [hfac]; exact mul_ne_zero (ne_of_gt hr₁) (sub_ne_zero.mpr h1.symm)

  have hSegInter : ∀ (a₁ b₁ a₂ b₂ x : ℝ × ℝ),
      Disjoint (openSegment ℝ a₁ b₁) (segment ℝ a₂ b₂) →
      Disjoint (openSegment ℝ a₂ b₂) (segment ℝ a₁ b₁) →
      x ∈ segment ℝ a₁ b₁ →
      x ∈ segment ℝ a₂ b₂ →
      (x = a₁ ∨ x = b₁) ∧ (x = a₂ ∨ x = b₂) := by
    intro a₁ b₁ a₂ b₂ x hd12 hd21 hx1 hx2
    have hx1' := hx1
    have hx2' := hx2
    rw [← insert_endpoints_openSegment ℝ a₁ b₁] at hx1'
    rw [← insert_endpoints_openSegment ℝ a₂ b₂] at hx2'
    simp only [Set.mem_insert_iff] at hx1' hx2'
    refine ⟨?_, ?_⟩
    · rcases hx1' with rfl | rfl | hopen1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx2 (Set.disjoint_left.mp hd12 hopen1)
    · rcases hx2' with rfl | rfl | hopen2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx1 (Set.disjoint_left.mp hd21 hopen2)

  have hRayOverlap : ∀ (p₀ d : ℝ × ℝ) (α β : ℝ), 0 < α → 0 < β →
      ¬ Disjoint (openSegment ℝ (p₀ + α • d) p₀) (segment ℝ p₀ (p₀ + β • d)) := by
    intro p₀ d α β hα hβ hDisj
    let t := min α β / 2
    have ht : 0 < t := by positivity
    have htα : t < α := by dsimp [t]; linarith [min_le_left α β]
    have htβ : t < β := by dsimp [t]; linarith [min_le_right α β]
    let w := p₀ + t • d
    have hw1 : w ∈ openSegment ℝ (p₀ + α • d) p₀ := by
      refine ⟨t / α, 1 - t / α, div_pos ht hα, sub_pos.mpr ((div_lt_one hα).mpr htα), by ring, ?_⟩
      calc (t / α) • (p₀ + α • d) + (1 - t / α) • p₀
          = (t / α + (1 - t / α)) • p₀ + ((t / α) * α) • d := by module
        _ = (1 : ℝ) • p₀ + t • d := by rw [add_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hα)]
        _ = w := by simp [w]
    have hw2 : w ∈ segment ℝ p₀ (p₀ + β • d) := by
      refine ⟨1 - t / β, t / β, sub_nonneg.mpr ((div_le_one hβ).mpr (le_of_lt htβ)),
        le_of_lt (div_pos ht hβ), by ring, ?_⟩
      calc (1 - t / β) • p₀ + (t / β) • (p₀ + β • d)
          = (1 - t / β + t / β) • p₀ + ((t / β) * β) • d := by module
        _ = (1 : ℝ) • p₀ + t • d := by rw [sub_add_cancel, div_mul_cancel₀ _ (ne_of_gt hβ)]
        _ = w := by simp [w]
    exact Set.disjoint_left.mp hDisj hw1 hw2

  let rotFn : Bool × Bool → ℝ × ℝ → ℝ × ℝ := fun m p =>
    match m with
    | (false, false) => (p.1, p.2)
    | (false, true)  => (-p.2, p.1)
    | (true, false)  => (-p.1, -p.2)
    | (true, true)   => (p.2, -p.1)

  let rotInvIdx : Bool × Bool → Bool × Bool := fun m =>
    match m with
    | (false, false) => (false, false)
    | (false, true)  => (true, true)
    | (true, false)  => (true, false)
    | (true, true)   => (false, true)

  have hRot_left : ∀ (m : Bool × Bool) (p : ℝ × ℝ), rotFn (rotInvIdx m) (rotFn m p) = p := by
    rintro ⟨b₁, b₂⟩ p
    cases b₁ <;> cases b₂ <;> simp [rotInvIdx, rotFn]

  have hRot_inj : ∀ m : Bool × Bool, Function.Injective (rotFn m) :=
    fun m => Function.LeftInverse.injective (hRot_left m)

  have hRot_norm : ∀ (m : Bool × Bool) (p : ℝ × ℝ),
      max (|(rotFn m p).1|) (|(rotFn m p).2|) = max (|p.1|) (|p.2|) := by
    rintro ⟨b₁, b₂⟩ p
    cases b₁ <;> cases b₂ <;> simp [rotFn, abs_neg, max_comm]

  have hRot_cross : ∀ (m : Bool × Bool) (a b : ℝ × ℝ),
      cross0 (rotFn m a) (rotFn m b) = cross0 a b := by
    rintro ⟨b₁, b₂⟩ a b
    cases b₁ <;> cases b₂ <;> dsimp only [rotFn, cross0] <;> ring

  have hRot_side : ∀ (m : Bool × Bool) (a b : ℝ × ℝ),
      IsSideEdge a b → IsSideEdge (rotFn m a) (rotFn m b) := by
    rintro ⟨b₁, b₂⟩ a b ⟨hne, hma, hmb, hd1, hd2⟩
    refine ⟨fun h => hne (hRot_inj (b₁, b₂) h),
      (hRot_norm (b₁, b₂) a).trans hma,
      (hRot_norm (b₁, b₂) b).trans hmb, ?_⟩
    cases b₁ <;> cases b₂ <;> dsimp only [rotFn]
    · exact ⟨hd1, hd2⟩
    · refine ⟨hd2.symm, ?_⟩
      rcases hd1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · refine ⟨?_, ?_⟩
      · rcases hd1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases hd2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · refine ⟨?_, ?_⟩
      · rcases hd2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rcases hd1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩

  let rotLin : Bool × Bool → (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := fun m =>
    { toFun := rotFn m
      map_add' := fun p q => by
        rcases m with ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [rotFn, add_comm]
      map_smul' := fun r p => by
        rcases m with ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [rotFn, mul_neg] }

  have hRot_disj : ∀ (m : Bool × Bool) (a p b : ℝ × ℝ),
      Disjoint (openSegment ℝ a p) (segment ℝ p b) →
      Disjoint (openSegment ℝ (rotFn m a) (rotFn m p)) (segment ℝ (rotFn m p) (rotFn m b)) := by
    intro m a p b hDisj
    change Disjoint (openSegment ℝ ((rotLin m).toAffineMap a) ((rotLin m).toAffineMap p))
      (segment ℝ ((rotLin m).toAffineMap p) ((rotLin m).toAffineMap b))
    rw [← image_openSegment ℝ (rotLin m).toAffineMap a p,
        ← image_segment ℝ (rotLin m).toAffineMap p b]
    exact Disjoint.image hDisj (fun x _ y _ h => hRot_inj m h) (Set.subset_univ _) (Set.subset_univ _)

  have hRot_normForm : ∀ p : ℝ × ℝ, max (|p.1|) (|p.2|) = r₁ →
      ∃ m : Bool × Bool, (rotFn m p).1 = r₁ ∧ -r₁ ≤ (rotFn m p).2 ∧ (rotFn m p).2 < r₁ := by
    intro p hp
    have hp1 : -r₁ ≤ p.1 ∧ p.1 ≤ r₁ := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hp))
    have hp2 : -r₁ ≤ p.2 ∧ p.2 ≤ r₁ := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hp))
    rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
    · have ha1 : |p.1| = r₁ := hm1.symm.trans hp
      rcases abs_choice p.1 with hp1_pos | hp1_neg
      · have hx : p.1 = r₁ := hp1_pos.symm.trans ha1
        rcases lt_or_eq_of_le hp2.2 with hlt | heq
        · exact ⟨(false, false), hx, hp2.1, hlt⟩
        · exact ⟨(true, true), heq, by linarith, by linarith⟩
      · have hx : p.1 = -r₁ := by linarith [hp1_neg.symm.trans ha1]
        rcases lt_or_eq_of_le hp2.1 with hlt | heq
        · exact ⟨(true, false), by dsimp [rotFn]; linarith, by dsimp [rotFn]; linarith,
            by dsimp [rotFn]; linarith⟩
        · exact ⟨(false, true), by dsimp [rotFn]; linarith, by dsimp [rotFn]; linarith,
            by dsimp [rotFn]; linarith⟩
    · have ha2 : |p.2| = r₁ := hm2.symm.trans hp
      rcases abs_choice p.2 with hp2_pos | hp2_neg
      · have hz : p.2 = r₁ := hp2_pos.symm.trans ha2
        rcases lt_or_eq_of_le hp1.1 with hlt | heq
        · exact ⟨(true, true), hz, by dsimp [rotFn]; linarith, by dsimp [rotFn]; linarith⟩
        · exact ⟨(true, false), by dsimp [rotFn]; linarith, by dsimp [rotFn]; linarith,
            by dsimp [rotFn]; linarith⟩
      · have hz : p.2 = -r₁ := by linarith [hp2_neg.symm.trans ha2]
        rcases lt_or_eq_of_le hp1.2 with hlt | heq
        · exact ⟨(false, true), by dsimp [rotFn]; linarith, by dsimp [rotFn]; linarith,
            by dsimp [rotFn]; linarith⟩
        · exact ⟨(false, false), heq, by dsimp [rotFn]; linarith, by dsimp [rotFn]; linarith⟩

  have hVertSign : ∀ a p b : ℝ × ℝ,
      IsSideEdge a p → IsSideEdge p b →
      Disjoint (openSegment ℝ a p) (segment ℝ p b) →
      (0 < cross0 a p ∧ 0 < cross0 p b) ∨ (cross0 a p < 0 ∧ cross0 p b < 0) := by
    intro a p b hap hpb hDisj
    obtain ⟨m, hm1, hm2_lo, hm2_hi⟩ := hRot_normForm p hap.2.2.1
    let a' := rotFn m a
    let p' := rotFn m p
    let b' := rotFn m b
    have hp'1 : p'.1 = r₁ := hm1
    have hap' : IsSideEdge a' p' := hRot_side m a p hap
    have hpb' : IsSideEdge p' b' := hRot_side m p b hpb
    have hDisj' : Disjoint (openSegment ℝ a' p') (segment ℝ p' b') := hRot_disj m a p b hDisj
    have hca_ne : cross0 a' p' ≠ 0 := hCross_ne a' p' hap'
    have hcb_ne : cross0 p' b' ≠ 0 := hCross_ne p' b' hpb'
    have hPosFactor : ∀ {x : ℝ}, 0 < r₁ * x → 0 < x := by
      intro x hx
      by_contra hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₁) (not_lt.mp hle)]
    have hNegFactor : ∀ {x : ℝ}, r₁ * x < 0 → x < 0 := by
      intro x hx
      by_contra hge
      linarith [mul_nonneg (le_of_lt hr₁) (not_lt.mp hge)]
    have hSame' : (0 < cross0 a' p' ∧ 0 < cross0 p' b') ∨ (cross0 a' p' < 0 ∧ cross0 p' b' < 0) := by
      have hap_ES : (a'.1 = r₁ ∧ |a'.2| ≤ r₁ ∧ a'.2 ≠ p'.2) ∨
          (a'.2 = -r₁ ∧ p'.2 = -r₁ ∧ |a'.1| ≤ r₁ ∧ a'.1 < r₁) := by
        rcases hSideClass a' p' hap' with ⟨ha1, hp1, ha2, _⟩ | ⟨_, hp2, _, _⟩ |
            ⟨_, hp1, _, _⟩ | ⟨ha2, hp2, ha1, _⟩
        · exact Or.inl ⟨ha1, ha2, fun h2 => hap'.1 (Prod.ext (ha1.trans hp1.symm) h2)⟩
        · linarith
        · linarith
        · have hne1 : a'.1 ≠ r₁ := fun h1 => hap'.1 (Prod.ext (h1.trans hp'1.symm) (ha2.trans hp2.symm))
          exact Or.inr ⟨ha2, hp2, ha1, lt_of_le_of_ne (abs_le.mp ha1).2 hne1⟩
      have hpb_ES : (b'.1 = r₁ ∧ |b'.2| ≤ r₁ ∧ b'.2 ≠ p'.2) ∨
          (b'.2 = -r₁ ∧ p'.2 = -r₁ ∧ |b'.1| ≤ r₁ ∧ b'.1 < r₁) := by
        rcases hSideClass p' b' hpb' with ⟨hp1, hb1, _, hb2⟩ | ⟨hp2, _, _, _⟩ |
            ⟨hp1, _, _, _⟩ | ⟨hp2, hb2, _, hb1⟩
        · exact Or.inl ⟨hb1, hb2, fun h2 => hpb'.1 (Prod.ext (hp1.trans hb1.symm) h2.symm)⟩
        · linarith
        · linarith
        · have hne1 : b'.1 ≠ r₁ := fun h1 => hpb'.1 (Prod.ext (hp'1.trans h1.symm) (hp2.trans hb2.symm))
          exact Or.inr ⟨hb2, hp2, hb1, lt_of_le_of_ne (abs_le.mp hb1).2 hne1⟩
      rcases lt_or_gt_of_ne hca_ne with hca_neg | hca_pos
      · rcases lt_or_gt_of_ne hcb_ne with hcb_neg | hcb_pos
        · exact Or.inr ⟨hca_neg, hcb_neg⟩
        · exfalso
          have ha_E : a'.1 = r₁ ∧ p'.2 < a'.2 := by
            rcases hap_ES with ⟨ha1, _, _⟩ | ⟨ha2, hp2, _, ha1_lt⟩
            · have hfac : cross0 a' p' = r₁ * (p'.2 - a'.2) := by
                dsimp [cross0]; rw [ha1, hp'1]; ring
              rw [hfac] at hca_neg
              exact ⟨ha1, by linarith [hNegFactor hca_neg]⟩
            · have hfac : cross0 a' p' = r₁ * (r₁ - a'.1) := by
                dsimp [cross0]; rw [ha2, hp2, hp'1]; ring
              linarith [mul_pos hr₁ (sub_pos.mpr ha1_lt)]
          have hb_E : b'.1 = r₁ ∧ p'.2 < b'.2 := by
            rcases hpb_ES with ⟨hb1, _, _⟩ | ⟨hb2, hp2, _, hb1_lt⟩
            · have hfac : cross0 p' b' = r₁ * (b'.2 - p'.2) := by
                dsimp [cross0]; rw [hb1, hp'1]; ring
              rw [hfac] at hcb_pos
              exact ⟨hb1, by linarith [hPosFactor hcb_pos]⟩
            · have hfac : cross0 p' b' = r₁ * (b'.1 - r₁) := by
                dsimp [cross0]; rw [hb2, hp2, hp'1]; ring
              linarith [mul_neg_of_pos_of_neg hr₁ (sub_neg.mpr hb1_lt)]
          have ha_eq : a' = p' + (a'.2 - p'.2) • ((0 : ℝ), (1 : ℝ)) :=
            Prod.ext (by simp [ha_E.1, hp'1]) (by simp)
          have hb_eq : b' = p' + (b'.2 - p'.2) • ((0 : ℝ), (1 : ℝ)) :=
            Prod.ext (by simp [hb_E.1, hp'1]) (by simp)
          rw [ha_eq, hb_eq] at hDisj'
          exact hRayOverlap p' (0, 1) (a'.2 - p'.2) (b'.2 - p'.2)
            (sub_pos.mpr ha_E.2) (sub_pos.mpr hb_E.2) hDisj'
      · rcases lt_or_gt_of_ne hcb_ne with hcb_neg | hcb_pos
        · exfalso
          rcases hap_ES with ⟨ha1, ha2_abs, _⟩ | ⟨ha2, hp2, _, ha1_lt⟩
          · have hfac_a : cross0 a' p' = r₁ * (p'.2 - a'.2) := by
              dsimp [cross0]; rw [ha1, hp'1]; ring
            rw [hfac_a] at hca_pos
            have ha2_lt : a'.2 < p'.2 := by linarith [hPosFactor hca_pos]
            have hp2_gt : -r₁ < p'.2 := lt_of_le_of_lt (abs_le.mp ha2_abs).1 ha2_lt
            rcases hpb_ES with ⟨hb1, _, _⟩ | ⟨_, hp2, _, _⟩
            · have hfac_b : cross0 p' b' = r₁ * (b'.2 - p'.2) := by
                dsimp [cross0]; rw [hb1, hp'1]; ring
              rw [hfac_b] at hcb_neg
              have hb2_lt : b'.2 < p'.2 := by linarith [hNegFactor hcb_neg]
              have ha_eq : a' = p' + (p'.2 - a'.2) • ((0 : ℝ), (-1 : ℝ)) :=
                Prod.ext (by simp [ha1, hp'1]) (by simp)
              have hb_eq : b' = p' + (p'.2 - b'.2) • ((0 : ℝ), (-1 : ℝ)) :=
                Prod.ext (by simp [hb1, hp'1]) (by simp)
              rw [ha_eq, hb_eq] at hDisj'
              exact hRayOverlap p' (0, -1) (p'.2 - a'.2) (p'.2 - b'.2)
                (sub_pos.mpr ha2_lt) (sub_pos.mpr hb2_lt) hDisj'
            · linarith
          · rcases hpb_ES with ⟨hb1, hb2_abs, hb2_ne⟩ | ⟨hb2, _, _, hb1_lt⟩
            · have hb2_gt : -r₁ < b'.2 :=
                lt_of_le_of_ne (abs_le.mp hb2_abs).1 (fun h => hb2_ne (h.symm.trans hp2.symm))
              have hfac_b : cross0 p' b' = r₁ * (b'.2 - p'.2) := by
                dsimp [cross0]; rw [hb1, hp'1]; ring
              linarith [mul_pos hr₁ (by linarith : 0 < b'.2 - p'.2)]
            · have ha_eq : a' = p' + (r₁ - a'.1) • ((-1 : ℝ), (0 : ℝ)) :=
                Prod.ext (by dsimp; linarith [hp'1]) (by simp [ha2, hp2])
              have hb_eq : b' = p' + (r₁ - b'.1) • ((-1 : ℝ), (0 : ℝ)) :=
                Prod.ext (by dsimp; linarith [hp'1]) (by simp [hb2, hp2])
              rw [ha_eq, hb_eq] at hDisj'
              exact hRayOverlap p' (-1, 0) (r₁ - a'.1) (r₁ - b'.1)
                (sub_pos.mpr ha1_lt) (sub_pos.mpr hb1_lt) hDisj'
        · exact Or.inl ⟨hca_pos, hcb_pos⟩
    rw [hRot_cross m a p, hRot_cross m p b] at hSame'
    exact hSame'

  
  let E₂ : List ((ℝ × ℝ) × (ℝ × ℝ)) := E_in.map (fun e => (ϕ e.1, ϕ e.2))
  have hEin_carr : ∀ e ∈ E_in, e.1 ≠ e.2 ∧ e.1 ∈ annSurfCarrier L ∧ e.2 ∈ annSurfCarrier L := by
    intro e he
    have he_dir : e ∈ annDirEdges L :=
      (hMem_bdry e).mp (hPerm.symm.subset (List.mem_append_left _ he)) |>.1
    obtain ⟨hne, hseg, _, _⟩ := hDirProps e he_dir
    exact ⟨hne, hseg (left_mem_segment ℝ e.1 e.2), hseg (right_mem_segment ℝ e.1 e.2)⟩

  have hE₂_ne : E₂ ≠ [] := fun h => hEin_ne (List.map_eq_nil_iff.mp h)
  have hE₂_nd : E₂.Nodup := by
    refine hEin_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ hEq
    exact Prod.ext
      (hInj_ϕ (hEin_carr e₁ he₁).2.1 (hEin_carr e₂ he₂).2.1 (Prod.mk.inj hEq).1)
      (hInj_ϕ (hEin_carr e₁ he₁).2.2 (hEin_carr e₂ he₂).2.2 (Prod.mk.inj hEq).2)

  have hE₂_side : ∀ s ∈ E₂, IsSideEdge s.1 s.2 := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
    obtain ⟨hne, hc1, hc2⟩ := hEin_carr e he
    obtain ⟨hm1, hm2, _, hd1, hd2⟩ := hEin_props e he
    exact ⟨fun h => hne (hInj_ϕ hc1 hc2 h), hm1, hm2, hd1, hd2⟩

  let C₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r₁}
  have hE₂_cov : C₁ = ⋃ s ∈ E₂, segment ℝ s.1 s.2 := by
    dsimp only [C₁]
    rw [hCov_Ein]
    ext p
    simp only [E₂, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨e, he, hp⟩
      exact ⟨(ϕ e.1, ϕ e.2), ⟨e, he, rfl⟩, hp⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hp⟩
      exact ⟨e, he, hp⟩

  have hE₂_disj : ∀ s₁ ∈ E₂, ∀ s₂ ∈ E₂, s₁ ≠ s₂ →
      Disjoint (openSegment ℝ s₁.1 s₁.2) (segment ℝ s₂.1 s₂.2) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases List.mem_map.mp hs₁ with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨e₂, he₂, rfl⟩
    exact hDisj_Ein e₁ he₁ e₂ he₂ (fun h => hne (by rw [h]))

  have hE₂_deg : ∀ p : ℝ × ℝ, (∃ s₀ ∈ E₂, p = s₀.1 ∨ p = s₀.2) →
      ∃ q_in q_out : ℝ × ℝ, q_in ≠ q_out ∧
        (∀ q : ℝ × ℝ, (q, p) ∈ E₂ ↔ q = q_in) ∧
        (∀ q : ℝ × ℝ, (p, q) ∈ E₂ ↔ q = q_out) := by
    rintro p ⟨s₀, hs₀, hp_s₀⟩
    rcases List.mem_map.mp hs₀ with ⟨e₀, he₀, rfl⟩
    obtain ⟨v, hv_carr, hv_e₀, rfl⟩ :
        ∃ v ∈ annSurfCarrier L, (v = e₀.1 ∨ v = e₀.2) ∧ p = ϕ v := by
      rcases hp_s₀ with rfl | rfl
      · exact ⟨e₀.1, (hEin_carr e₀ he₀).2.1, Or.inl rfl, rfl⟩
      · exact ⟨e₀.2, (hEin_carr e₀ he₀).2.2, Or.inr rfl, rfl⟩
    obtain ⟨u_in, u_out, hne_u, hin_iff, hout_iff⟩ := hDeg_Ein v ⟨e₀, he₀, hv_e₀⟩
    have hu_in_carr : u_in ∈ annSurfCarrier L :=
      (hEin_carr (u_in, v) ((hin_iff u_in).mpr rfl)).2.1
    have hu_out_carr : u_out ∈ annSurfCarrier L :=
      (hEin_carr (v, u_out) ((hout_iff u_out).mpr rfl)).2.2
    refine ⟨ϕ u_in, ϕ u_out, fun h => hne_u (hInj_ϕ hu_in_carr hu_out_carr h),
      fun q => ?_, fun q => ?_⟩
    · simp only [E₂, List.mem_map]
      constructor
      · rintro ⟨e, he, heq⟩
        have he2 : e.2 = v := hInj_ϕ (hEin_carr e he).2.2 hv_carr (Prod.mk.inj heq).2
        have he1 : e.1 = u_in := (hin_iff e.1).mp (he2 ▸ he)
        rw [← (Prod.mk.inj heq).1, he1]
      · rintro rfl
        exact ⟨(u_in, v), (hin_iff u_in).mpr rfl, rfl⟩
    · simp only [E₂, List.mem_map]
      constructor
      · rintro ⟨e, he, heq⟩
        have he1 : e.1 = v := hInj_ϕ (hEin_carr e he).2.1 hv_carr (Prod.mk.inj heq).1
        have he2 : e.2 = u_out := (hout_iff e.2).mp (he1 ▸ he)
        rw [← (Prod.mk.inj heq).2, he2]
      · rintro rfl
        exact ⟨(v, u_out), (hout_iff u_out).mpr rfl, rfl⟩

  
  have hPreconn_C₁ : IsPreconnected C₁ := by
    let L_E : Set (ℝ × ℝ) := {p | p.1 = r₁ ∧ -r₁ ≤ p.2 ∧ p.2 ≤ r₁}
    let L_N : Set (ℝ × ℝ) := {p | -r₁ ≤ p.1 ∧ p.1 ≤ r₁ ∧ p.2 = r₁}
    let L_W : Set (ℝ × ℝ) := {p | p.1 = -r₁ ∧ -r₁ ≤ p.2 ∧ p.2 ≤ r₁}
    let L_S : Set (ℝ × ℝ) := {p | -r₁ ≤ p.1 ∧ p.1 ≤ r₁ ∧ p.2 = -r₁}
    have hConvLo : ∀ {α β c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → -r₁ ≤ c → -r₁ ≤ d →
        -r₁ ≤ α * c + β * d := by
      intro α β c d hα hβ hαβ hc hd
      calc -r₁ = (α + β) * (-r₁) := by rw [hαβ, one_mul]
        _ = α * (-r₁) + β * (-r₁) := by ring
        _ ≤ α * c + β * d :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
    have hConvHi : ∀ {α β c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ r₁ → d ≤ r₁ →
        α * c + β * d ≤ r₁ := by
      intro α β c d hα hβ hαβ hc hd
      calc α * c + β * d
          ≤ α * r₁ + β * r₁ :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        _ = (α + β) * r₁ := by ring
        _ = r₁ := by rw [hαβ, one_mul]
    have hPE : IsPreconnected L_E := by
      refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
      exact ⟨by dsimp; rw [hx.1, hy.1]; linear_combination r₁ * hαβ,
        hConvLo hα hβ hαβ hx.2.1 hy.2.1, hConvHi hα hβ hαβ hx.2.2 hy.2.2⟩
    have hPN : IsPreconnected L_N := by
      refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
      exact ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
        by dsimp; rw [hx.2.2, hy.2.2]; linear_combination r₁ * hαβ⟩
    have hPW : IsPreconnected L_W := by
      refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
      exact ⟨by dsimp; rw [hx.1, hy.1]; linear_combination (-r₁) * hαβ,
        hConvLo hα hβ hαβ hx.2.1 hy.2.1, hConvHi hα hβ hαβ hx.2.2 hy.2.2⟩
    have hPS : IsPreconnected L_S := by
      refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
      exact ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
        by dsimp; rw [hx.2.2, hy.2.2]; linear_combination (-r₁) * hαβ⟩
    have hEN : IsPreconnected (L_E ∪ L_N) :=
      hPE.union (r₁, r₁) ⟨rfl, by linarith, le_rfl⟩ ⟨by linarith, le_rfl, rfl⟩ hPN
    have hENW : IsPreconnected ((L_E ∪ L_N) ∪ L_W) :=
      hEN.union (-r₁, r₁) (Or.inr ⟨le_rfl, by linarith, rfl⟩) ⟨rfl, by linarith, le_rfl⟩ hPW
    have hENWS : IsPreconnected (((L_E ∪ L_N) ∪ L_W) ∪ L_S) :=
      hENW.union (-r₁, -r₁) (Or.inr ⟨rfl, le_rfl, by linarith⟩) ⟨le_rfl, by linarith, rfl⟩ hPS
    have hEqC₁ : C₁ = (((L_E ∪ L_N) ∪ L_W) ∪ L_S) := by
      ext p
      simp only [C₁, L_E, L_N, L_W, L_S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hp
        have h1 : -r₁ ≤ p.1 ∧ p.1 ≤ r₁ := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hp))
        have h2 : -r₁ ≤ p.2 ∧ p.2 ≤ r₁ := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hp))
        rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
        · rcases abs_choice p.1 with hp1 | hn1
          · exact Or.inl (Or.inl (Or.inl ⟨hp1.symm.trans (hm1.symm.trans hp), h2.1, h2.2⟩))
          · exact Or.inl (Or.inr ⟨by linarith [hn1.symm.trans (hm1.symm.trans hp)], h2.1, h2.2⟩)
        · rcases abs_choice p.2 with hp2 | hn2
          · exact Or.inl (Or.inl (Or.inr ⟨h1.1, h1.2, hp2.symm.trans (hm2.symm.trans hp)⟩))
          · exact Or.inr ⟨h1.1, h1.2, by linarith [hn2.symm.trans (hm2.symm.trans hp)]⟩
      · rintro (((⟨h1, h2a, h2b⟩ | ⟨h1a, h1b, h2⟩) | ⟨h1, h2a, h2b⟩) | ⟨h1a, h1b, h2⟩)
        · rw [h1, abs_of_pos hr₁, max_eq_left (abs_le.mpr ⟨h2a, h2b⟩)]
        · rw [h2, abs_of_pos hr₁, max_eq_right (abs_le.mpr ⟨h1a, h1b⟩)]
        · rw [h1, abs_neg, abs_of_pos hr₁, max_eq_left (abs_le.mpr ⟨h2a, h2b⟩)]
        · rw [h2, abs_neg, abs_of_pos hr₁, max_eq_right (abs_le.mpr ⟨h1a, h1b⟩)]
    rwa [hEqC₁]

  have hClosed_segList : ∀ K : List ((ℝ × ℝ) × (ℝ × ℝ)),
      IsClosed (⋃ s ∈ K, segment ℝ s.1 s.2) := by
    intro K
    induction K with
    | nil => simp
    | cons s ss ih =>
        have hEq : (⋃ x ∈ s :: ss, segment ℝ x.1 x.2) =
            segment ℝ s.1 s.2 ∪ (⋃ x ∈ ss, segment ℝ x.1 x.2) := by
          ext p; simp
        rw [hEq]
        have hCl_seg : IsClosed (segment ℝ s.1 s.2) := by
          rw [segment_eq_image ℝ s.1 s.2]
          have hCont : Continuous (fun θ : ℝ => (1 - θ) • s.1 + θ • s.2) :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          exact (isCompact_Icc.image hCont).isClosed
        exact hCl_seg.union ih

  have hGlobalSign : ∃ σ_in : ℤ,
      (σ_in = 1 ∨ σ_in = -1) ∧ ∀ s ∈ E₂, 0 < (σ_in : ℝ) * cross0 s.1 s.2 := by
    let E_pos := E₂.filter (fun s => decide (0 < cross0 s.1 s.2))
    let E_neg := E₂.filter (fun s => !decide (0 < cross0 s.1 s.2))
    let U_pos : Set (ℝ × ℝ) := ⋃ s ∈ E_pos, segment ℝ s.1 s.2
    let U_neg : Set (ℝ × ℝ) := ⋃ s ∈ E_neg, segment ℝ s.1 s.2
    have hCl_pos : IsClosed U_pos := hClosed_segList E_pos
    have hCl_neg : IsClosed U_neg := hClosed_segList E_neg
    have hDisj_UN : Disjoint U_pos U_neg := by
      rw [Set.disjoint_left]
      intro x hx_pos hx_neg
      rw [Set.mem_iUnion₂] at hx_pos hx_neg
      rcases hx_pos with ⟨s₁, hs₁_f, hx1⟩
      rcases hx_neg with ⟨s₂, hs₂_f, hx2⟩
      simp only [E_pos, E_neg, List.mem_filter, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hs₁_f hs₂_f
      have hs₂_lt : cross0 s₂.1 s₂.2 < 0 :=
        lt_of_le_of_ne (not_lt.mp hs₂_f.2) (hCross_ne s₂.1 s₂.2 (hE₂_side s₂ hs₂_f.1))
      have hs_ne : s₁ ≠ s₂ := fun h => by rw [h] at hs₁_f; linarith [hs₁_f.2]
      obtain ⟨hx_end1, hx_end2⟩ :=
        hSegInter s₁.1 s₁.2 s₂.1 s₂.2 x
          (hE₂_disj s₁ hs₁_f.1 s₂ hs₂_f.1 hs_ne)
          (hE₂_disj s₂ hs₂_f.1 s₁ hs₁_f.1 hs_ne.symm) hx1 hx2
      obtain ⟨q_in, q_out, _, hin_x, hout_x⟩ := hE₂_deg x ⟨s₁, hs₁_f.1, hx_end1⟩
      have hs1_cases : s₁ = (q_in, x) ∨ s₁ = (x, q_out) := by
        rcases hx_end1 with rfl | rfl
        · exact Or.inr (Prod.ext rfl ((hout_x s₁.2).mp hs₁_f.1))
        · exact Or.inl (Prod.ext ((hin_x s₁.1).mp hs₁_f.1) rfl)
      have hs2_cases : s₂ = (q_in, x) ∨ s₂ = (x, q_out) := by
        rcases hx_end2 with rfl | rfl
        · exact Or.inr (Prod.ext rfl ((hout_x s₂.2).mp hs₂_f.1))
        · exact Or.inl (Prod.ext ((hin_x s₂.1).mp hs₂_f.1) rfl)
      have hqin_mem : (q_in, x) ∈ E₂ := (hin_x q_in).mpr rfl
      have hqout_mem : (x, q_out) ∈ E₂ := (hout_x q_out).mpr rfl
      have hne_pair : (q_in, x) ≠ (x, q_out) := fun h =>
        (hE₂_side (x, q_out) hqout_mem).1 (Prod.mk.inj h).2
      have hSame := hVertSign q_in x q_out
        (hE₂_side (q_in, x) hqin_mem) (hE₂_side (x, q_out) hqout_mem)
        (hE₂_disj (q_in, x) hqin_mem (x, q_out) hqout_mem hne_pair)
      rcases hs1_cases with rfl | rfl <;> rcases hs2_cases with rfl | rfl
      · exact hs_ne rfl
      · rcases hSame with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [hs₁_f.2]
      · rcases hSame with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hs₁_f.2]
      · exact hs_ne rfl
    have hC₁_sub : C₁ ⊆ U_pos ∪ U_neg := by
      intro p hp
      rw [hE₂_cov, Set.mem_iUnion₂] at hp
      rcases hp with ⟨s, hs, hp_seg⟩
      by_cases hc : 0 < cross0 s.1 s.2
      · left; exact Set.mem_biUnion (List.mem_filter.mpr ⟨hs, decide_eq_true hc⟩) hp_seg
      · right; exact Set.mem_biUnion
          (List.mem_filter.mpr ⟨hs, by simp [hc]⟩) hp_seg
    obtain ⟨V_pos, V_neg, hOV_pos, hOV_neg, hUV_pos, hUV_neg, hDisj_V⟩ :=
      normal_separation hCl_pos hCl_neg hDisj_UN
    have hSub_V : C₁ ⊆ V_pos ∪ V_neg := hC₁_sub.trans (Set.union_subset_union hUV_pos hUV_neg)
    obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil E₂ hE₂_ne
    have hs₀_C₁ : s₀.1 ∈ C₁ := by
      rw [hE₂_cov]; exact Set.mem_biUnion hs₀ (left_mem_segment ℝ s₀.1 s₀.2)
    by_cases hc₀ : 0 < cross0 s₀.1 s₀.2
    · have hs₀_U : s₀.1 ∈ U_pos :=
        Set.mem_biUnion (List.mem_filter.mpr ⟨hs₀, decide_eq_true hc₀⟩)
          (left_mem_segment ℝ s₀.1 s₀.2)
      have hC₁_Vpos : C₁ ⊆ V_pos :=
        hPreconn_C₁.subset_left_of_subset_union hOV_pos hOV_neg hDisj_V hSub_V
          ⟨s₀.1, hs₀_C₁, hUV_pos hs₀_U⟩
      refine ⟨1, Or.inl rfl, fun s hs => ?_⟩
      push_cast; rw [one_mul]
      by_contra hnc
      have hs_Uneg : s.1 ∈ U_neg :=
        Set.mem_biUnion (List.mem_filter.mpr ⟨hs, by simp [hnc]⟩)
          (left_mem_segment ℝ s.1 s.2)
      have hs_C₁ : s.1 ∈ C₁ := by
        rw [hE₂_cov]; exact Set.mem_biUnion hs (left_mem_segment ℝ s.1 s.2)
      exact Set.disjoint_left.mp hDisj_V (hC₁_Vpos hs_C₁) (hUV_neg hs_Uneg)
    · have hs₀_U : s₀.1 ∈ U_neg :=
        Set.mem_biUnion (List.mem_filter.mpr ⟨hs₀, by simp [hc₀]⟩)
          (left_mem_segment ℝ s₀.1 s₀.2)
      have hC₁_Vneg : C₁ ⊆ V_neg :=
        hPreconn_C₁.subset_right_of_subset_union hOV_pos hOV_neg hDisj_V hSub_V
          ⟨s₀.1, hs₀_C₁, hUV_neg hs₀_U⟩
      refine ⟨-1, Or.inr rfl, fun s hs => ?_⟩
      push_cast
      have hnc : ¬ (0 < cross0 s.1 s.2) := by
        intro hpos
        have hs_Upos : s.1 ∈ U_pos :=
          Set.mem_biUnion (List.mem_filter.mpr ⟨hs, decide_eq_true hpos⟩)
            (left_mem_segment ℝ s.1 s.2)
        have hs_C₁ : s.1 ∈ C₁ := by
          rw [hE₂_cov]; exact Set.mem_biUnion hs (left_mem_segment ℝ s.1 s.2)
        exact Set.disjoint_left.mp hDisj_V (hUV_pos hs_Upos) (hC₁_Vneg hs_C₁)
      have hlt : cross0 s.1 s.2 < 0 :=
        lt_of_le_of_ne (not_lt.mp hnc) (hCross_ne s.1 s.2 (hE₂_side s hs))
      linarith

  obtain ⟨σ_in, hσ_cases, hSign_E₂⟩ := hGlobalSign

  have hSign_Ein : ∀ e ∈ E_in,
      0 < (σ_in : ℝ) * ((ϕ e.1).1 * (ϕ e.2).2 - (ϕ e.1).2 * (ϕ e.2).1) := by
    intro e he
    exact hSign_E₂ (ϕ e.1, ϕ e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)

  
  have hEC_antisymm : ∀ a b : ℝ × ℝ, edgeCrossInt b a (0, 0) = -edgeCrossInt a b (0, 0) := by
    intro a b
    unfold edgeCrossInt
    dsimp only
    by_cases h1 : a.2 ≤ 0 ∧ 0 < b.2
    · have hn2 : ¬ (b.2 ≤ 0 ∧ 0 < a.2) := by intro h2; linarith
      simp only [hn2, h1, ↓reduceIte]
      split_ifs <;> rfl
    · by_cases h2 : b.2 ≤ 0 ∧ 0 < a.2
      · simp only [h2, h1, ↓reduceIte]
        split_ifs <;> rfl
      · simp only [h2, h1, ↓reduceIte, neg_zero]

  
  have hCCW_sum : ∀ E : List ((ℝ × ℝ) × (ℝ × ℝ)),
      E.Nodup →
      (∀ s ∈ E, IsSideEdge s.1 s.2) →
      C₁ = (⋃ s ∈ E, segment ℝ s.1 s.2) →
      (∀ s₁ ∈ E, ∀ s₂ ∈ E, s₁ ≠ s₂ → Disjoint (openSegment ℝ s₁.1 s₁.2) (segment ℝ s₂.1 s₂.2)) →
      (∀ p : ℝ × ℝ, (∃ s₀ ∈ E, p = s₀.1 ∨ p = s₀.2) →
        ∃ q_in q_out : ℝ × ℝ, q_in ≠ q_out ∧
          (∀ q : ℝ × ℝ, (q, p) ∈ E ↔ q = q_in) ∧
          (∀ q : ℝ × ℝ, (p, q) ∈ E ↔ q = q_out)) →
      (∀ s ∈ E, 0 < cross0 s.1 s.2) →
      (E.map (fun s => edgeCrossInt s.1 s.2 (0, 0))).sum = 1 := by
    intro E hE_nd hE_side hE_cov hE_disj hE_deg hE_pos
    let p_e : ℝ × ℝ := (r₁, 0)
    have hp_e_C₁ : p_e ∈ C₁ := by
      dsimp only [C₁, p_e]
      simp [abs_of_pos hr₁, le_of_lt hr₁]
    rw [hE_cov, Set.mem_iUnion₂] at hp_e_C₁
    rcases hp_e_C₁ with ⟨s₀, hs₀, hp_s₀⟩
    obtain ⟨s_star, hs_star, hp_star, hstar_ne⟩ :
        ∃ s_star ∈ E, p_e ∈ segment ℝ s_star.1 s_star.2 ∧ s_star.2 ≠ p_e := by
      have hp_cases := hp_s₀
      rw [← insert_endpoints_openSegment ℝ s₀.1 s₀.2] at hp_cases
      simp only [Set.mem_insert_iff] at hp_cases
      rcases hp_cases with hp1 | hp2 | hopen
      · obtain ⟨_, q_out, _, _, hout⟩ := hE_deg p_e ⟨s₀, hs₀, Or.inl hp1⟩
        have hmem : (p_e, q_out) ∈ E := (hout q_out).mpr rfl
        exact ⟨(p_e, q_out), hmem, left_mem_segment ℝ p_e q_out, (hE_side _ hmem).1.symm⟩
      · obtain ⟨_, q_out, _, _, hout⟩ := hE_deg p_e ⟨s₀, hs₀, Or.inr hp2⟩
        have hmem : (p_e, q_out) ∈ E := (hout q_out).mpr rfl
        exact ⟨(p_e, q_out), hmem, left_mem_segment ℝ p_e q_out, (hE_side _ hmem).1.symm⟩
      · refine ⟨s₀, hs₀, hp_s₀, fun hEq => ?_⟩
        rw [← hEq, right_mem_openSegment_iff] at hopen
        exact (hE_side s₀ hs₀).1 hopen
    have hUnique_star : ∀ s ∈ E, p_e ∈ segment ℝ s.1 s.2 → s.2 ≠ p_e → s = s_star := by
      intro s hs hp_s hs2_ne
      by_contra hne
      obtain ⟨hend_s, hend_star⟩ :=
        hSegInter s.1 s.2 s_star.1 s_star.2 p_e
          (hE_disj s hs s_star hs_star hne)
          (hE_disj s_star hs_star s hs (Ne.symm hne)) hp_s hp_star
      have hs1_eq : s.1 = p_e := (hend_s.resolve_right hs2_ne.symm).symm
      have hst1_eq : s_star.1 = p_e := (hend_star.resolve_right hstar_ne.symm).symm
      obtain ⟨_, q_out, _, _, hout⟩ := hE_deg p_e ⟨s, hs, Or.inl hs1_eq.symm⟩
      have hs2_eq : s.2 = q_out := (hout s.2).mp (hs1_eq ▸ hs)
      have hst2_eq : s_star.2 = q_out := (hout s_star.2).mp (hst1_eq ▸ hs_star)
      exact hne (Prod.ext (hs1_eq.trans hst1_eq.symm) (hs2_eq.trans hst2_eq.symm))
    have hVal_star : edgeCrossInt s_star.1 s_star.2 (0, 0) = 1 := by
      rcases hp_star with ⟨u, v, hu, hv, huv, hcomb⟩
      have hc1 : u * s_star.1.1 + v * s_star.2.1 = r₁ := (Prod.mk.inj hcomb).1
      have hc2 : u * s_star.1.2 + v * s_star.2.2 = 0 := (Prod.mk.inj hcomb).2
      have hEast : s_star.1.1 = r₁ ∧ s_star.2.1 = r₁ := by
        rcases hSideClass s_star.1 s_star.2 (hE_side s_star hs_star) with
            ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩
        · exact ⟨ha, hb⟩
        · exfalso
          rw [ha, hb] at hc2
          have hsum : u * r₁ + v * r₁ = r₁ := by linear_combination r₁ * huv
          linarith
        · exfalso; rw [ha, hb] at hc1
          have hsum : u * (-r₁) + v * (-r₁) = -r₁ := by linear_combination (-r₁) * huv
          linarith
        · exfalso; rw [ha, hb] at hc2
          have hsum : u * (-r₁) + v * (-r₁) = -r₁ := by linear_combination (-r₁) * huv
          linarith
      have hpos_cr : 0 < cross0 s_star.1 s_star.2 := hE_pos s_star hs_star
      have hfac : cross0 s_star.1 s_star.2 = r₁ * (s_star.2.2 - s_star.1.2) := by
        dsimp [cross0]; rw [hEast.1, hEast.2]; ring
      rw [hfac] at hpos_cr
      have hlt12 : s_star.1.2 < s_star.2.2 := by
        by_contra hge
        linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₁) (by linarith : s_star.2.2 - s_star.1.2 ≤ 0)]
      have hle0 : s_star.1.2 ≤ 0 := by
        by_contra hgt
        have hgt' : 0 < s_star.1.2 := not_le.mp hgt
        have h1 : u * s_star.1.2 + v * s_star.1.2 ≤ u * s_star.1.2 + v * s_star.2.2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hlt12) hv)
        have h2 : u * s_star.1.2 + v * s_star.1.2 = s_star.1.2 := by
          linear_combination s_star.1.2 * huv
        linarith
      have hge0 : 0 ≤ s_star.2.2 := by
        by_contra hlt0
        have hlt0' : s_star.2.2 < 0 := not_le.mp hlt0
        have h1 : u * s_star.1.2 + v * s_star.2.2 ≤ u * s_star.2.2 + v * s_star.2.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hlt12) hu) le_rfl
        have h2 : u * s_star.2.2 + v * s_star.2.2 = s_star.2.2 := by
          linear_combination s_star.2.2 * huv
        linarith
      have hne0 : s_star.2.2 ≠ 0 := fun h0 => hstar_ne (Prod.ext hEast.2 h0)
      have hgt0 : 0 < s_star.2.2 := lt_of_le_of_ne hge0 hne0.symm
      unfold edgeCrossInt
      have hcond1 : s_star.1.2 ≤ (0 : ℝ) ∧ (0 : ℝ) < s_star.2.2 := ⟨hle0, hgt0⟩
      have hcond2 : ((0 : ℝ) - s_star.1.1) * (s_star.2.2 - s_star.1.2) <
          (s_star.2.1 - s_star.1.1) * ((0 : ℝ) - s_star.1.2) := by
        rw [hEast.1, hEast.2]
        have hmul : 0 < r₁ * (s_star.2.2 - s_star.1.2) := mul_pos hr₁ (sub_pos.mpr hlt12)
        linarith
      dsimp only
      simp only [hcond1, hcond2, and_self, ↓reduceIte]
    have hVal_other : ∀ s ∈ E.toFinset, s ≠ s_star → edgeCrossInt s.1 s.2 (0, 0) = 0 := by
      intro s hs_fin hne
      have hs : s ∈ E := List.mem_toFinset.mp hs_fin
      rcases hSideClass s.1 s.2 (hE_side s hs) with
          ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩
      · 
        have hpos_cr : 0 < cross0 s.1 s.2 := hE_pos s hs
        have hfac : cross0 s.1 s.2 = r₁ * (s.2.2 - s.1.2) := by
          dsimp [cross0]; rw [ha, hb]; ring
        rw [hfac] at hpos_cr
        have hlt12 : s.1.2 < s.2.2 := by
          by_contra hge
          linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₁) (by linarith : s.2.2 - s.1.2 ≤ 0)]
        have hn2 : ¬ (s.2.2 ≤ 0 ∧ 0 < s.1.2) := by intro h; linarith
        have hn1 : ¬ (s.1.2 ≤ 0 ∧ 0 < s.2.2) := by
          rintro ⟨hle0, hgt0⟩
          have hd_pos : 0 < s.2.2 - s.1.2 := sub_pos.mpr hlt12
          let t : ℝ := -s.1.2 / (s.2.2 - s.1.2)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hd_pos)
          have ht1 : 0 ≤ 1 - t := by
            dsimp [t]
            rw [sub_nonneg, div_le_one hd_pos]
            linarith
          have hp_mem : p_e ∈ segment ℝ s.1 s.2 := by
            refine ⟨1 - t, t, ht1, ht0, by ring, Prod.ext ?_ ?_⟩
            · dsimp [p_e]; rw [ha, hb]; ring
            · dsimp [p_e, t]
              field_simp [ne_of_gt hd_pos]
              ring
          have hs2_ne : s.2 ≠ p_e := fun hEq => by
            have h0 : s.2.2 = 0 := (Prod.mk.inj hEq).2
            linarith
          exact hne (hUnique_star s hs hp_mem hs2_ne)
        unfold edgeCrossInt
        dsimp only
        simp [hn1, hn2]
      · 
        unfold edgeCrossInt
        have hn1 : ¬ (s.1.2 ≤ 0 ∧ 0 < s.2.2) := by rw [ha]; intro h; linarith
        have hn2 : ¬ (s.2.2 ≤ 0 ∧ 0 < s.1.2) := by rw [hb]; intro h; linarith
        dsimp only; simp [hn1, hn2]
      · 
        unfold edgeCrossInt
        dsimp only
        by_cases h1 : s.1.2 ≤ 0 ∧ 0 < s.2.2
        · have hnlt : ¬ ((0 - s.1.1) * (s.2.2 - s.1.2) < (s.2.1 - s.1.1) * (0 - s.1.2)) := by
            rw [ha, hb]
            have hpos : 0 < r₁ * (s.2.2 - s.1.2) := mul_pos hr₁ (by linarith)
            linarith
          simp only [h1, hnlt, and_self, ↓reduceIte]
        · by_cases h2 : s.2.2 ≤ 0 ∧ 0 < s.1.2
          · have hnlt : ¬ ((0 - s.2.1) * (s.1.2 - s.2.2) < (s.1.1 - s.2.1) * (0 - s.2.2)) := by
              rw [ha, hb]
              have hpos : 0 < r₁ * (s.1.2 - s.2.2) := mul_pos hr₁ (by linarith)
              linarith
            simp only [h1, h2, hnlt, and_self, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte]
      · 
        unfold edgeCrossInt
        have hn1 : ¬ (s.1.2 ≤ 0 ∧ 0 < s.2.2) := by rw [hb]; intro h; linarith
        have hn2 : ¬ (s.2.2 ≤ 0 ∧ 0 < s.1.2) := by rw [ha]; intro h; linarith
        dsimp only; simp [hn1, hn2]
    rw [← List.sum_toFinset _ hE_nd]
    rw [Finset.sum_eq_single s_star hVal_other
      (fun hnot => absurd (List.mem_toFinset.mpr hs_star) hnot)]
    exact hVal_star

  have hSum_Ein : (E_in.map (fun e => edgeCrossInt (ϕ e.1) (ϕ e.2) (0, 0))).sum = σ_in := by
    have hMapEq : (E_in.map (fun e => edgeCrossInt (ϕ e.1) (ϕ e.2) (0, 0))).sum =
        (E₂.map (fun s => edgeCrossInt s.1 s.2 (0, 0))).sum := by
      dsimp only [E₂]
      rw [List.map_map]
      rfl
    rw [hMapEq]
    rcases hσ_cases with rfl | rfl
    · refine hCCW_sum E₂ hE₂_nd hE₂_side hE₂_cov hE₂_disj hE₂_deg (fun s hs => ?_)
      have h1 := hSign_E₂ s hs
      simpa using h1
    · let E₂_rev := E₂.map Prod.swap
      have hRev_nd : E₂_rev.Nodup := hE₂_nd.map Prod.swap_injective
      have hRev_side : ∀ s ∈ E₂_rev, IsSideEdge s.1 s.2 := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        obtain ⟨hne, hm1, hm2, hd1, hd2⟩ := hE₂_side t ht
        exact ⟨hne.symm, hm2, hm1, hd1.imp And.symm And.symm, hd2.imp And.symm And.symm⟩
      have hRev_cov : C₁ = ⋃ s ∈ E₂_rev, segment ℝ s.1 s.2 := by
        rw [hE₂_cov]
        ext p
        simp only [E₂_rev, Set.mem_iUnion, List.mem_map]
        constructor
        · rintro ⟨t, ht, hp⟩
          exact ⟨t.swap, ⟨t, ht, rfl⟩, by dsimp only [Prod.swap]; rw [segment_symm ℝ t.2 t.1]; exact hp⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, hp⟩
          dsimp only [Prod.swap] at hp
          exact ⟨t, ht, by rw [segment_symm ℝ t.2 t.1] at hp; exact hp⟩
      have hRev_disj : ∀ s₁ ∈ E₂_rev, ∀ s₂ ∈ E₂_rev, s₁ ≠ s₂ →
          Disjoint (openSegment ℝ s₁.1 s₁.2) (segment ℝ s₂.1 s₂.2) := by
        intro s₁ hs₁ s₂ hs₂ hne
        rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
        dsimp only [Prod.swap]
        rw [openSegment_symm ℝ t₁.2 t₁.1, segment_symm ℝ t₂.2 t₂.1]
        exact hE₂_disj t₁ ht₁ t₂ ht₂ (fun h => hne (by rw [h]))
      have hRev_deg : ∀ p : ℝ × ℝ, (∃ s₀ ∈ E₂_rev, p = s₀.1 ∨ p = s₀.2) →
          ∃ q_in q_out : ℝ × ℝ, q_in ≠ q_out ∧
            (∀ q : ℝ × ℝ, (q, p) ∈ E₂_rev ↔ q = q_in) ∧
            (∀ q : ℝ × ℝ, (p, q) ∈ E₂_rev ↔ q = q_out) := by
        rintro p ⟨s₀, hs₀, hp_s₀⟩
        rcases List.mem_map.mp hs₀ with ⟨t₀, ht₀, rfl⟩
        obtain ⟨q_in, q_out, hne_q, hin, hout⟩ :=
          hE₂_deg p ⟨t₀, ht₀, hp_s₀.symm⟩
        refine ⟨q_out, q_in, hne_q.symm, fun q => ?_, fun q => ?_⟩
        · rw [← hout q]
          simp only [E₂_rev, List.mem_map]
          exact ⟨fun ⟨t, ht, heq⟩ => by
            have ht_eq : t = (p, q) := Prod.swap_injective heq
            exact ht_eq ▸ ht,
            fun h => ⟨(p, q), h, rfl⟩⟩
        · rw [← hin q]
          simp only [E₂_rev, List.mem_map]
          exact ⟨fun ⟨t, ht, heq⟩ => by
            have ht_eq : t = (q, p) := Prod.swap_injective heq
            exact ht_eq ▸ ht,
            fun h => ⟨(q, p), h, rfl⟩⟩
      have hRev_pos : ∀ s ∈ E₂_rev, 0 < cross0 s.1 s.2 := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        have h1 := hSign_E₂ t ht
        push_cast at h1
        dsimp only [Prod.swap, cross0] at h1 ⊢
        linarith
      have h1 := hCCW_sum E₂_rev hRev_nd hRev_side hRev_cov hRev_disj hRev_deg hRev_pos
      have hNegSum : (E₂_rev.map (fun s => edgeCrossInt s.1 s.2 (0, 0))).sum =
          -(E₂.map (fun s => edgeCrossInt s.1 s.2 (0, 0))).sum := by
        dsimp only [E₂_rev]
        rw [List.map_map]
        have hcongr : ((fun s : (ℝ × ℝ) × (ℝ × ℝ) => edgeCrossInt s.1 s.2 (0, 0)) ∘ Prod.swap) =
            Neg.neg ∘ (fun s : (ℝ × ℝ) × (ℝ × ℝ) => edgeCrossInt s.1 s.2 (0, 0)) := by
          funext x
          exact hEC_antisymm x.1 x.2
        rw [hcongr, ← List.map_map, List.sum_neg]
      omega

  
  
  
  let pos2 : ℝ × ℝ → ℤ := fun p => if 0 < p.2 then 1 else 0

  have hEC_east : ∀ a b : ℝ × ℝ, 0 < a.1 → 0 < b.1 →
      edgeCrossInt a b (0, 0) = pos2 b - pos2 a := by
    intro a b ha1 hb1
    unfold edgeCrossInt
    dsimp only [pos2]
    by_cases ha2 : 0 < a.2 <;> by_cases hb2 : 0 < b.2
    · have hna_le : ¬ (a.2 ≤ 0) := by linarith
      have hnb_le : ¬ (b.2 ≤ 0) := by linarith
      simp only [hna_le, hnb_le, ha2, hb2, false_and, ↓reduceIte]; rfl
    · have hb_le : b.2 ≤ 0 := not_lt.mp hb2
      have hlt : (0 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (0 - b.2) := by
        have hp1 : 0 < b.1 * a.2 := mul_pos hb1 ha2
        have hp2 : a.1 * b.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha1) hb_le
        linarith
      simp only [hb2, hb_le, ha2, hlt, and_false, and_self, ↓reduceIte]; rfl
    · have ha_le : a.2 ≤ 0 := not_lt.mp ha2
      have hlt : (0 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (0 - a.2) := by
        have hp1 : 0 < a.1 * b.2 := mul_pos ha1 hb2
        have hp2 : b.1 * a.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb1) ha_le
        linarith
      simp only [ha_le, hb2, hlt, ha2, and_self, ↓reduceIte]; rfl
    · simp only [hb2, ha2, and_false, ↓reduceIte]; rfl

  have hEC_west : ∀ a b : ℝ × ℝ, a.1 < 0 → b.1 < 0 → edgeCrossInt a b (0, 0) = 0 := by
    intro a b ha1 hb1
    unfold edgeCrossInt
    dsimp only
    by_cases h1 : a.2 ≤ 0 ∧ 0 < b.2
    · have hnlt : ¬ ((0 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (0 - a.2)) := by
        have hp1 : 0 < (-a.1) * b.2 := mul_pos (by linarith) h1.2
        have hp2 : 0 ≤ b.1 * a.2 := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hb1) h1.1
        linarith
      simp only [h1, hnlt, and_self, ↓reduceIte]
    · by_cases h2 : b.2 ≤ 0 ∧ 0 < a.2
      · have hnlt : ¬ ((0 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (0 - b.2)) := by
          have hp1 : 0 < (-b.1) * a.2 := mul_pos (by linarith) h2.2
          have hp2 : 0 ≤ a.1 * b.2 := mul_nonneg_of_nonpos_of_nonpos (le_of_lt ha1) h2.1
          linarith
        simp only [h1, h2, hnlt, and_self, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]

  have hEC_north : ∀ a b : ℝ × ℝ, 0 < a.2 → 0 < b.2 → edgeCrossInt a b (0, 0) = 0 := by
    intro a b ha2 hb2
    unfold edgeCrossInt
    have hn1 : ¬ (a.2 ≤ 0 ∧ 0 < b.2) := by intro h; linarith
    have hn2 : ¬ (b.2 ≤ 0 ∧ 0 < a.2) := by intro h; linarith
    dsimp only; simp [hn1, hn2]

  have hEC_south : ∀ a b : ℝ × ℝ, a.2 ≤ 0 → b.2 ≤ 0 → edgeCrossInt a b (0, 0) = 0 := by
    intro a b ha2 hb2
    unfold edgeCrossInt
    have hn1 : ¬ (a.2 ≤ 0 ∧ 0 < b.2) := by intro h; linarith
    have hn2 : ¬ (b.2 ≤ 0 ∧ 0 < a.2) := by intro h; linarith
    dsimp only; simp [hn1, hn2]

  let segPt : R3 → R3 → ℕ → ℕ → R3 := fun p q n j =>
    (1 - (j : ℝ) / (2 ^ n : ℝ)) • p + ((j : ℝ) / (2 ^ n : ℝ)) • q

  let edgeWind : ℕ → R3 → R3 → ℤ := fun n p q =>
    ∑ k : Fin (2 ^ n),
      edgeCrossInt (ϕ (segPt p q n k.val)) (ϕ (segPt p q n (k.val + 1))) (0, 0)

  have hSegPt_zero : ∀ p q n, segPt p q n 0 = p := by
    intro p q n; dsimp only [segPt]; simp

  have hSegPt_end : ∀ p q n, segPt p q n (2 ^ n) = q := by
    intro p q n
    dsimp only [segPt]
    push_cast
    rw [div_self (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)), sub_self,
      zero_smul, one_smul, zero_add]

  have hSegPt_mem : ∀ p q n j, j ≤ 2 ^ n → segPt p q n j ∈ segment ℝ p q := by
    intro p q n j hj
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hj_le : (j : ℝ) ≤ (2 ^ n : ℝ) := by
      have hc : (j : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hj
      push_cast at hc
      exact hc
    refine ⟨1 - (j : ℝ) / (2 ^ n : ℝ), (j : ℝ) / (2 ^ n : ℝ),
      by rw [sub_nonneg, div_le_one h2n_pos]; exact hj_le,
      by positivity, by ring, rfl⟩

  have hSegPt_symm : ∀ p q n j, j ≤ 2 ^ n → segPt q p n j = segPt p q n (2 ^ n - j) := by
    intro p q n j hj
    dsimp only [segPt]
    rw [Nat.cast_sub hj]
    push_cast
    have hdiv : ((2 : ℝ) ^ n - (j : ℝ)) / (2 : ℝ) ^ n = 1 - (j : ℝ) / (2 : ℝ) ^ n := by
      field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hdiv]
    module

  have hEdgeWind_range : ∀ n p q,
      edgeWind n p q = ∑ j ∈ Finset.range (2 ^ n),
        edgeCrossInt (ϕ (segPt p q n j)) (ϕ (segPt p q n (j + 1))) (0, 0) := by
    intro n p q
    exact Fin.sum_univ_eq_sum_range
      (fun j => edgeCrossInt (ϕ (segPt p q n j)) (ϕ (segPt p q n (j + 1))) (0, 0)) (2 ^ n)

  have hEdgeWind_zero : ∀ p q, edgeWind 0 p q = edgeCrossInt (ϕ p) (ϕ q) (0, 0) := by
    intro p q
    rw [hEdgeWind_range, show 2 ^ 0 = 1 from rfl, Finset.sum_range_one,
      hSegPt_zero, show 0 + 1 = 2 ^ 0 from rfl, hSegPt_end]

  have hEdgeWind_rev : ∀ n p q, edgeWind n q p = -edgeWind n p q := by
    intro n p q
    rw [hEdgeWind_range, hEdgeWind_range]
    have hCongr : (∑ j ∈ Finset.range (2 ^ n),
          edgeCrossInt (ϕ (segPt q p n j)) (ϕ (segPt q p n (j + 1))) (0, 0)) =
        ∑ j ∈ Finset.range (2 ^ n),
          (-edgeCrossInt (ϕ (segPt p q n (2 ^ n - 1 - j)))
            (ϕ (segPt p q n (2 ^ n - 1 - j + 1))) (0, 0)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < 2 ^ n := Finset.mem_range.mp hj
      rw [hSegPt_symm p q n j (by omega), hSegPt_symm p q n (j + 1) (by omega),
        show 2 ^ n - (j + 1) = 2 ^ n - 1 - j by omega,
        show 2 ^ n - j = 2 ^ n - 1 - j + 1 by omega,
        hEC_antisymm]
    rw [hCongr, Finset.sum_neg_distrib,
      Finset.sum_range_reflect
        (fun i => edgeCrossInt (ϕ (segPt p q n i)) (ϕ (segPt p q n (i + 1))) (0, 0)) (2 ^ n)]

  have hEdgeWind_split : ∀ n p q,
      let m := (1 / 2 : ℝ) • (p + q)
      edgeWind (n + 1) p q = edgeWind n p m + edgeWind n m q := by
    intro n p q m
    have hLeft : ∀ j, segPt p m n j = segPt p q (n + 1) j := by
      intro j
      dsimp only [segPt, m]
      have hd : (j : ℝ) / (2 ^ (n + 1) : ℝ) = (1 / 2 : ℝ) * ((j : ℝ) / (2 ^ n : ℝ)) := by
        rw [pow_succ]; ring
      rw [hd]; module
    have hRight : ∀ j, segPt m q n j = segPt p q (n + 1) (2 ^ n + j) := by
      intro j
      dsimp only [segPt, m]
      push_cast
      have hd : ((2 : ℝ) ^ n + (j : ℝ)) / (2 ^ (n + 1) : ℝ) =
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((j : ℝ) / (2 ^ n : ℝ)) := by
        rw [pow_succ]
        field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hd]; module
    rw [hEdgeWind_range, hEdgeWind_range, hEdgeWind_range,
      show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hLeft j, hLeft (j + 1)]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hRight j, hRight (j + 1), Nat.add_assoc]

  have hTriWind_zero : ∀ (n : ℕ) (a b d : R3),
      convexHull ℝ ({a, b, d} : Set R3) ⊆ annSurfCarrier L →
      max ‖b - a‖ (max ‖d - b‖ ‖a - d‖) < (2 ^ n : ℝ) * δ →
      edgeWind n a b + edgeWind n b d + edgeWind n d a = 0 := by
    intro n
    induction n with
    | zero =>
        intro a b d hSub hMax
        rw [hEdgeWind_zero, hEdgeWind_zero, hEdgeWind_zero]
        have ha_carr : a ∈ annSurfCarrier L := hSub (subset_convexHull ℝ _ (by simp))
        have hb_carr : b ∈ annSurfCarrier L := hSub (subset_convexHull ℝ _ (by simp))
        have hd_carr : d ∈ annSurfCarrier L := hSub (subset_convexHull ℝ _ (by simp))
        have hba_lt : dist b a < δ := by
          rw [dist_eq_norm]
          have h1 := lt_of_le_of_lt (le_max_left _ _) hMax
          simpa using h1
        have hda_lt : dist d a < δ := by
          rw [dist_eq_norm, norm_sub_rev]
          have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMax
          simpa using h1
        have hvb := hδ_var b hb_carr a ha_carr hba_lt
        have hvd := hδ_var d hd_carr a ha_carr hda_lt
        obtain ⟨hb1, hb2⟩ := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hvb)
        obtain ⟨hb3, hb4⟩ := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hvb)
        obtain ⟨hd1, hd2⟩ := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hvd)
        obtain ⟨hd3, hd4⟩ := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hvd)
        rcases le_max_iff.mp (hOut a ha_carr) with ha_x | ha_z
        · rcases le_abs.mp ha_x with hx_pos | hx_neg
          · rw [hEC_east (ϕ a) (ϕ b) (by linarith) (by linarith),
                hEC_east (ϕ b) (ϕ d) (by linarith) (by linarith),
                hEC_east (ϕ d) (ϕ a) (by linarith) (by linarith)]
            omega
          · rw [hEC_west (ϕ a) (ϕ b) (by linarith) (by linarith),
                hEC_west (ϕ b) (ϕ d) (by linarith) (by linarith),
                hEC_west (ϕ d) (ϕ a) (by linarith) (by linarith)]
            rfl
        · rcases le_abs.mp ha_z with hz_pos | hz_neg
          · rw [hEC_north (ϕ a) (ϕ b) (by linarith) (by linarith),
                hEC_north (ϕ b) (ϕ d) (by linarith) (by linarith),
                hEC_north (ϕ d) (ϕ a) (by linarith) (by linarith)]
            rfl
          · rw [hEC_south (ϕ a) (ϕ b) (by linarith) (by linarith),
                hEC_south (ϕ b) (ϕ d) (by linarith) (by linarith),
                hEC_south (ϕ d) (ϕ a) (by linarith) (by linarith)]
            rfl
    | succ n ih =>
        intro a b d hSub hMax
        let m_ab : R3 := (1 / 2 : ℝ) • (a + b)
        let m_bd : R3 := (1 / 2 : ℝ) • (b + d)
        let m_da : R3 := (1 / 2 : ℝ) • (d + a)
        have ha_h : a ∈ convexHull ℝ ({a, b, d} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hb_h : b ∈ convexHull ℝ ({a, b, d} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hd_h : d ∈ convexHull ℝ ({a, b, d} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hMid_mem : ∀ {u v : R3}, u ∈ convexHull ℝ ({a, b, d} : Set R3) →
            v ∈ convexHull ℝ ({a, b, d} : Set R3) →
            (1 / 2 : ℝ) • (u + v) ∈ convexHull ℝ ({a, b, d} : Set R3) := by
          intro u v hu hv
          rw [smul_add]
          exact convex_convexHull ℝ _ hu hv (by norm_num) (by norm_num) (by norm_num)
        have hm_ab : m_ab ∈ convexHull ℝ ({a, b, d} : Set R3) := hMid_mem ha_h hb_h
        have hm_bd : m_bd ∈ convexHull ℝ ({a, b, d} : Set R3) := hMid_mem hb_h hd_h
        have hm_da : m_da ∈ convexHull ℝ ({a, b, d} : Set R3) := hMid_mem hd_h ha_h
        have hSub3 : ∀ {u v w : R3},
            u ∈ convexHull ℝ ({a, b, d} : Set R3) →
            v ∈ convexHull ℝ ({a, b, d} : Set R3) →
            w ∈ convexHull ℝ ({a, b, d} : Set R3) →
            convexHull ℝ ({u, v, w} : Set R3) ⊆ annSurfCarrier L := by
          intro u v w hu hv hw
          refine (convexHull_min ?_ (convex_convexHull ℝ _)).trans hSub
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hu
          · exact hv
          · exact hw
        have hba_lt : (1 / 2 : ℝ) * ‖b - a‖ < (2 ^ n : ℝ) * δ := by
          have h1 := lt_of_le_of_lt (le_max_left _ _) hMax
          rw [pow_succ] at h1; linarith
        have hdb_lt : (1 / 2 : ℝ) * ‖d - b‖ < (2 ^ n : ℝ) * δ := by
          have h1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMax
          rw [pow_succ] at h1; linarith
        have had_lt : (1 / 2 : ℝ) * ‖a - d‖ < (2 ^ n : ℝ) * δ := by
          have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMax
          rw [pow_succ] at h1; linarith
        have hHalfNorm : ∀ (x y w : R3), x - y = (1 / 2 : ℝ) • w →
            ‖x - y‖ = (1 / 2 : ℝ) * ‖w‖ := by
          intro x y w h
          rw [h, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have ih1 := ih a m_ab m_da (hSub3 ha_h hm_ab hm_da)
          (max_lt
            (by rw [hHalfNorm m_ab a (b - a) (by dsimp [m_ab]; module)]; exact hba_lt)
            (max_lt
              (by rw [hHalfNorm m_da m_ab (d - b) (by dsimp [m_ab, m_da]; module)]; exact hdb_lt)
              (by rw [hHalfNorm a m_da (a - d) (by dsimp [m_da]; module)]; exact had_lt)))
        have ih2 := ih m_ab b m_bd (hSub3 hm_ab hb_h hm_bd)
          (max_lt
            (by rw [hHalfNorm b m_ab (b - a) (by dsimp [m_ab]; module)]; exact hba_lt)
            (max_lt
              (by rw [hHalfNorm m_bd b (d - b) (by dsimp [m_bd]; module)]; exact hdb_lt)
              (by rw [hHalfNorm m_ab m_bd (a - d) (by dsimp [m_ab, m_bd]; module)]; exact had_lt)))
        have ih3 := ih m_da m_bd d (hSub3 hm_da hm_bd hd_h)
          (max_lt
            (by rw [hHalfNorm m_bd m_da (b - a) (by dsimp [m_bd, m_da]; module)]; exact hba_lt)
            (max_lt
              (by rw [hHalfNorm d m_bd (d - b) (by dsimp [m_bd]; module)]; exact hdb_lt)
              (by rw [hHalfNorm m_da d (a - d) (by dsimp [m_da]; module)]; exact had_lt)))
        have ih4 := ih m_ab m_bd m_da (hSub3 hm_ab hm_bd hm_da)
          (max_lt
            (by rw [hHalfNorm m_bd m_ab (d - a) (by dsimp [m_ab, m_bd]; module),
                  norm_sub_rev]; exact had_lt)
            (max_lt
              (by rw [hHalfNorm m_da m_bd (a - b) (by dsimp [m_bd, m_da]; module),
                    norm_sub_rev]; exact hba_lt)
              (by rw [hHalfNorm m_ab m_da (b - d) (by dsimp [m_ab, m_da]; module),
                    norm_sub_rev]; exact hdb_lt)))
        have hs_ab : edgeWind (n + 1) a b = edgeWind n a m_ab + edgeWind n m_ab b :=
          hEdgeWind_split n a b
        have hs_bd : edgeWind (n + 1) b d = edgeWind n b m_bd + edgeWind n m_bd d :=
          hEdgeWind_split n b d
        have hs_da : edgeWind (n + 1) d a = edgeWind n d m_da + edgeWind n m_da a :=
          hEdgeWind_split n d a
        have hr1 := hEdgeWind_rev n m_ab m_da
        have hr2 := hEdgeWind_rev n m_bd m_ab
        have hr3 := hEdgeWind_rev n m_da m_bd
        omega

  
  let wEdge : R3 × R3 → ℤ := fun e => edgeWind N e.1 e.2

  have hDirSum_eq : ∀ K : List AnnTri3,
      ((annDirEdges K).map wEdge).sum =
        (K.map (fun t => edgeWind N t.1 t.2.1 + edgeWind N t.2.1 t.2.2 + edgeWind N t.2.2 t.1)).sum := by
    intro K
    induction K with
    | nil => rfl
    | cons t ts ih =>
        have hcons : annDirEdges (t :: ts) =
            [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ++ annDirEdges ts := by
          unfold annDirEdges
          exact List.flatMap_cons
        rw [hcons, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        dsimp only [wEdge]
        omega

  have hDirSum_zero : ((annDirEdges L).map wEdge).sum = 0 := by
    rw [hDirSum_eq L]
    have hMapZero : L.map (fun t =>
        edgeWind N t.1 t.2.1 + edgeWind N t.2.1 t.2.2 + edgeWind N t.2.2 t.1) =
        L.map (fun _ => (0 : ℤ)) := by
      refine List.map_congr_left (fun t ht => ?_)
      exact hTriWind_zero N t.1 t.2.1 t.2.2
        (fun y hy => ⟨t, ht, hy⟩) (hTriMax t ht)
    rw [hMapZero]
    simp

  let pBdry : R3 × R3 → Bool := fun e =>
    @decide ((e.2, e.1) ∉ annDirEdges L) (Classical.propDecidable _)
  let I_int : List (R3 × R3) := (annDirEdges L).filter (fun e => !pBdry e)

  have hIntSum_zero : (I_int.map wEdge).sum = 0 := by
    have hI_nd : I_int.Nodup := hDir_nd.filter _
    have hSwap_mem : ∀ e ∈ I_int.toFinset, e.swap ∈ I_int.toFinset := by
      intro e he
      rw [List.mem_toFinset] at he ⊢
      simp only [I_int, pBdry, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not, not_not] at he ⊢
      exact ⟨he.2, he.1⟩
    have hEqNeg : (∑ e ∈ I_int.toFinset, wEdge e) = -(∑ e ∈ I_int.toFinset, wEdge e) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' Prod.swap Prod.swap hSwap_mem hSwap_mem
        (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _) (fun e _ => ?_)
      dsimp only [wEdge, Prod.swap]
      rw [hEdgeWind_rev N e.1 e.2]
      omega
    have hFinZero : (∑ e ∈ I_int.toFinset, wEdge e) = 0 := by omega
    exact (List.sum_toFinset wEdge hI_nd).symm.trans hFinZero

  have hBdrySum_zero : (E_in.map wEdge).sum + (E_a.map wEdge).sum = 0 := by
    have hPermFilter : List.Perm (annBdryEdges L ++ I_int) (annDirEdges L) :=
      List.filter_append_perm pBdry (annDirEdges L)
    have hSumSplit : ((annBdryEdges L).map wEdge).sum + (I_int.map wEdge).sum =
        ((annDirEdges L).map wEdge).sum := by
      rw [← List.sum_append, ← List.map_append]
      exact (hPermFilter.map wEdge).sum_eq
    rw [hDirSum_zero, hIntSum_zero, add_zero] at hSumSplit
    have hPermSum : ((annBdryEdges L).map wEdge).sum =
        (E_in.map wEdge).sum + (E_a.map wEdge).sum := by
      rw [← List.sum_append, ← List.map_append]
      exact (hPerm.map wEdge).sum_eq
    linarith

  
  have hEin_collapse : ∀ e ∈ E_in, wEdge e = edgeCrossInt (ϕ e.1) (ϕ e.2) (0, 0) := by
    intro e he
    have hs : IsSideEdge (ϕ e.1) (ϕ e.2) :=
      hE₂_side (ϕ e.1, ϕ e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hImg_seg : ϕ '' segment ℝ e.1 e.2 = segment ℝ (ϕ e.1) (ϕ e.2) :=
      (hEin_props e he).2.2.1
    let g : ℕ → ℝ × ℝ := fun j => ϕ (segPt e.1 e.2 N j)
    have hg0 : g 0 = ϕ e.1 := by dsimp only [g]; rw [hSegPt_zero]
    have hgN : g (2 ^ N) = ϕ e.2 := by dsimp only [g]; rw [hSegPt_end]
    have hg_seg : ∀ j ≤ 2 ^ N, g j ∈ segment ℝ (ϕ e.1) (ϕ e.2) := by
      intro j hj
      rw [← hImg_seg]
      exact ⟨segPt e.1 e.2 N j, hSegPt_mem e.1 e.2 N j hj, rfl⟩
    dsimp only [wEdge]
    rw [hEdgeWind_range]
    rcases hSideClass (ϕ e.1) (ϕ e.2) hs with
        ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩
    · 
      have hg_east : ∀ j ≤ 2 ^ N, 0 < (g j).1 := by
        intro j hj
        rcases hg_seg j hj with ⟨u, v, _, _, huv, hcomb⟩
        have h1 : u * (ϕ e.1).1 + v * (ϕ e.2).1 = (g j).1 := (Prod.mk.inj hcomb).1
        rw [ha, hb] at h1
        have h2 : u * r₁ + v * r₁ = r₁ := by linear_combination r₁ * huv
        linarith
      have hTel : (∑ j ∈ Finset.range (2 ^ N),
            edgeCrossInt (ϕ (segPt e.1 e.2 N j)) (ϕ (segPt e.1 e.2 N (j + 1))) (0, 0)) =
          ∑ j ∈ Finset.range (2 ^ N), (pos2 (g (j + 1)) - pos2 (g j)) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj_lt : j < 2 ^ N := Finset.mem_range.mp hj
        exact hEC_east (g j) (g (j + 1)) (hg_east j (by omega)) (hg_east (j + 1) (by omega))
      rw [hTel, Finset.sum_range_sub (fun j => pos2 (g j)) (2 ^ N), hgN, hg0,
        ← hEC_east (ϕ e.1) (ϕ e.2) (by linarith) (by linarith)]
    · 
      have hg_north : ∀ j ≤ 2 ^ N, 0 < (g j).2 := by
        intro j hj
        rcases hg_seg j hj with ⟨u, v, _, _, huv, hcomb⟩
        have h1 : u * (ϕ e.1).2 + v * (ϕ e.2).2 = (g j).2 := (Prod.mk.inj hcomb).2
        rw [ha, hb] at h1
        have h2 : u * r₁ + v * r₁ = r₁ := by linear_combination r₁ * huv
        linarith
      have hZero : (∑ j ∈ Finset.range (2 ^ N),
            edgeCrossInt (ϕ (segPt e.1 e.2 N j)) (ϕ (segPt e.1 e.2 N (j + 1))) (0, 0)) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hj_lt : j < 2 ^ N := Finset.mem_range.mp hj
        exact hEC_north (g j) (g (j + 1)) (hg_north j (by omega)) (hg_north (j + 1) (by omega))
      rw [hZero, hEC_north (ϕ e.1) (ϕ e.2) (by linarith) (by linarith)]
    · 
      have hg_west : ∀ j ≤ 2 ^ N, (g j).1 < 0 := by
        intro j hj
        rcases hg_seg j hj with ⟨u, v, _, _, huv, hcomb⟩
        have h1 : u * (ϕ e.1).1 + v * (ϕ e.2).1 = (g j).1 := (Prod.mk.inj hcomb).1
        rw [ha, hb] at h1
        have h2 : u * (-r₁) + v * (-r₁) = -r₁ := by linear_combination (-r₁) * huv
        linarith
      have hZero : (∑ j ∈ Finset.range (2 ^ N),
            edgeCrossInt (ϕ (segPt e.1 e.2 N j)) (ϕ (segPt e.1 e.2 N (j + 1))) (0, 0)) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hj_lt : j < 2 ^ N := Finset.mem_range.mp hj
        exact hEC_west (g j) (g (j + 1)) (hg_west j (by omega)) (hg_west (j + 1) (by omega))
      rw [hZero, hEC_west (ϕ e.1) (ϕ e.2) (by linarith) (by linarith)]
    · 
      have hg_south : ∀ j ≤ 2 ^ N, (g j).2 ≤ 0 := by
        intro j hj
        rcases hg_seg j hj with ⟨u, v, _, _, huv, hcomb⟩
        have h1 : u * (ϕ e.1).2 + v * (ϕ e.2).2 = (g j).2 := (Prod.mk.inj hcomb).2
        rw [ha, hb] at h1
        have h2 : u * (-r₁) + v * (-r₁) = -r₁ := by linear_combination (-r₁) * huv
        linarith
      have hZero : (∑ j ∈ Finset.range (2 ^ N),
            edgeCrossInt (ϕ (segPt e.1 e.2 N j)) (ϕ (segPt e.1 e.2 N (j + 1))) (0, 0)) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hj_lt : j < 2 ^ N := Finset.mem_range.mp hj
        exact hEC_south (g j) (g (j + 1)) (hg_south j (by omega)) (hg_south (j + 1) (by omega))
      rw [hZero, hEC_south (ϕ e.1) (ϕ e.2) (by linarith) (by linarith)]

  have hEin_sum_eq : (E_in.map wEdge).sum = σ_in := by
    rw [List.map_congr_left hEin_collapse, hSum_Ein]

  refine ⟨N, σ_in, hσ_cases, hMesh_Ea, hSign_Ein, ?_⟩
  rw [← hEin_sum_eq]
  exact hBdrySum_zero


theorem outer_seam_east_min_slope_and_ccw_winding : ∀ (r₁ r_a : ℝ) (L : List AnnTri3) (ϕ : R3 → ℝ × ℝ) (E_in E_a : List (R3 × R3)) (N : ℕ),
      0 < r₁ →
      r₁ < r_a →
      IsOrientedTriSurf2 L →
      ContinuousOn ϕ (annSurfCarrier L) →
      Set.InjOn ϕ (annSurfCarrier L) →
      (∀ y ∈ annSurfCarrier L,
        r₁ ≤ max (|(ϕ y).1|) (|(ϕ y).2|) ∧ max (|(ϕ y).1|) (|(ϕ y).2|) ≤ r_a) →
      (∀ t ∈ L,
        0 < ((ϕ t.2.1).1 - (ϕ t.1).1) * ((ϕ t.2.2).2 - (ϕ t.1).2) -
            ((ϕ t.2.1).2 - (ϕ t.1).2) * ((ϕ t.2.2).1 - (ϕ t.1).1)) →
      E_a ≠ [] →
      E_a.Nodup →
      (annBdryEdges L).Perm (E_in ++ E_a) →
      (∀ e ∈ E_in, max (|(ϕ e.1).1|) (|(ϕ e.1).2|) = r₁ ∧ max (|(ϕ e.2).1|) (|(ϕ e.2).2|) = r₁) →
      (∀ e ∈ E_a, e.1 ≠ e.2 ∧ ∀ y ∈ segment ℝ e.1 e.2, max (|(ϕ y).1|) (|(ϕ y).2|) = r_a) →
      {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r_a} = (⋃ e ∈ E_a, ϕ '' segment ℝ e.1 e.2) →
      (∀ e₁ ∈ E_a, ∀ e₂ ∈ E_a, e₁ ≠ e₂ →
        Disjoint (ϕ '' openSegment ℝ e₁.1 e₁.2) (ϕ '' segment ℝ e₂.1 e₂.2)) →
      (∃ v₀ ∈ annSurfVerts L, (ϕ v₀).1 = r_a) →
      (∀ e ∈ E_a, ∀ k : Fin (2 ^ N),
        let q₀ := (1 - (k.val : ℝ) / (2 ^ N : ℝ)) • e.1 + ((k.val : ℝ) / (2 ^ N : ℝ)) • e.2
        let q₁ := (1 - ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.1 +
          (((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.2
        ∀ y ∈ segment ℝ q₀ q₁,
          max (|(ϕ y).1 - (ϕ q₀).1|) (|(ϕ y).2 - (ϕ q₀).2|) < r₁ / 2) →
      (E_a.map (fun e =>
        ∑ k : Fin (2 ^ N),
          edgeCrossInt
            (ϕ ((1 - (k.val : ℝ) / (2 ^ N : ℝ)) • e.1 + ((k.val : ℝ) / (2 ^ N : ℝ)) • e.2))
            (ϕ ((1 - ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.1 +
              (((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.2))
            (0, 0))).sum = 1 :=
by
  classical
  intro r₁ r_a L ϕ E_in E_a N hr₁ hra hOri hCont hInj hBounds hDet _hEa_ne hEa_nd
    hPerm hEin hEa hCov hDisj hEast hMesh
  have hra_pos : 0 < r_a := lt_trans hr₁ hra
  let C_a : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r_a}
  let τ : ℝ × ℝ → ℝ := fun w =>
    if w.1 = r_a ∧ w.2 < r_a then r_a + w.2
    else if w.2 = r_a ∧ -r_a < w.1 then 3 * r_a - w.1
    else if w.1 = -r_a ∧ -r_a < w.2 then 5 * r_a - w.2
    else 7 * r_a + w.1
  let τ_shift : ℝ × ℝ → ℝ × ℝ → ℝ := fun p₀ q =>
    τ q - τ p₀ + (if τ q < τ p₀ then 8 * r_a else 0)

  
  have hPerim :
      IsPreconnected C_a ∧
      Set.InjOn τ C_a ∧
      (∀ p₀ ∈ C_a,
        (∀ q ∈ C_a, q ≠ p₀ → 0 < τ_shift p₀ q ∧ τ_shift p₀ q < 8 * r_a) ∧
        Set.InjOn (τ_shift p₀) (C_a \ {p₀})) ∧
      (∀ p₀ ∈ C_a, ∀ p₁ ∈ C_a, p₀ ≠ p₁ → ∀ q ∈ C_a, q ≠ p₀ → q ≠ p₁ →
        τ_shift p₀ p₁ = 8 * r_a - τ_shift p₁ p₀ ∧
        (τ_shift p₁ q < τ_shift p₁ p₀ → τ_shift p₀ q = τ_shift p₁ q + τ_shift p₀ p₁) ∧
        (τ_shift p₁ p₀ < τ_shift p₁ q → τ_shift p₀ q = τ_shift p₁ q - τ_shift p₁ p₀)) ∧
      (∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        Set.InjOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C_a) →
        (let f_ccw : ℝ → ℝ := fun t => if t = 0 then 0 else τ_shift (γ 0) (γ t)
         let f_cw : ℝ → ℝ := fun t => if t = 0 then 8 * r_a else τ_shift (γ 0) (γ t)
         (ContinuousOn f_ccw (Set.Icc (0 : ℝ) 1) ∧
          StrictMonoOn f_ccw (Set.Icc (0 : ℝ) 1) ∧
          ∀ s ∈ Set.Ioo (0 : ℝ) (τ_shift (γ 0) (γ 1)),
            ∃ t ∈ Set.Ioo (0 : ℝ) 1, τ_shift (γ 0) (γ t) = s) ∨
         (ContinuousOn f_cw (Set.Icc (0 : ℝ) 1) ∧
          StrictAntiOn f_cw (Set.Icc (0 : ℝ) 1) ∧
          ∀ s ∈ Set.Ioo (τ_shift (γ 0) (γ 1)) (8 * r_a),
            ∃ t ∈ Set.Ioo (0 : ℝ) 1, τ_shift (γ 0) (γ t) = s))) ∧
      (∀ z_star : ℝ, -r_a ≤ z_star → z_star ≤ r_a →
        ∀ q_out ∈ C_a, ∀ q_in ∈ C_a,
          q_out ≠ (r_a, z_star) →
          q_in.1 < r_a →
          ((q_out.1 = r_a ∧ z_star < q_out.2) ∨
           (q_out.1 < r_a ∧
            (q_in.2 - z_star) * (r_a - q_out.1) < (q_out.2 - z_star) * (r_a - q_in.1))) →
          τ_shift (r_a, z_star) q_out < τ_shift (r_a, z_star) q_in) := by
    clear hr₁ hra hOri hCont hInj hBounds hDet _hEa_ne hEa_nd hPerm hEin hEa hCov hDisj hEast hMesh
      r₁ L ϕ E_in E_a N
    have hCa_info : ∀ w ∈ C_a,
        (-r_a ≤ w.1 ∧ w.1 ≤ r_a) ∧ (-r_a ≤ w.2 ∧ w.2 ≤ r_a) ∧
        (w.1 = r_a ∨ w.1 = -r_a ∨ w.2 = r_a ∨ w.2 = -r_a) := by
      intro w hw
      have hw_eq : max (|w.1|) (|w.2|) = r_a := hw
      have hb1 : -r_a ≤ w.1 ∧ w.1 ≤ r_a := abs_le.mp (hw_eq ▸ le_max_left _ _)
      have hb2 : -r_a ≤ w.2 ∧ w.2 ≤ r_a := abs_le.mp (hw_eq ▸ le_max_right _ _)
      refine ⟨hb1, hb2, ?_⟩
      rcases max_choice (|w.1|) (|w.2|) with hm | hm
      · have ha : |w.1| = r_a := hm.symm.trans hw_eq
        rcases abs_choice w.1 with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
      · have ha : |w.2| = r_a := hm.symm.trans hw_eq
        rcases abs_choice w.2 with h | h
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
    have hPreconn_Ca : IsPreconnected C_a := by
      let S_E : Set (ℝ × ℝ) := segment ℝ (r_a, -r_a) (r_a, r_a)
      let S_N : Set (ℝ × ℝ) := segment ℝ (r_a, r_a) (-r_a, r_a)
      let S_W : Set (ℝ × ℝ) := segment ℝ (-r_a, r_a) (-r_a, -r_a)
      let S_S : Set (ℝ × ℝ) := segment ℝ (-r_a, -r_a) (r_a, -r_a)
      have hPE : IsPreconnected S_E := (convex_segment _ _).isPreconnected
      have hPN : IsPreconnected S_N := (convex_segment _ _).isPreconnected
      have hPW : IsPreconnected S_W := (convex_segment _ _).isPreconnected
      have hPS : IsPreconnected S_S := (convex_segment _ _).isPreconnected
      have hEN : IsPreconnected (S_E ∪ S_N) :=
        hPE.union (r_a, r_a) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) hPN
      have hENW : IsPreconnected ((S_E ∪ S_N) ∪ S_W) :=
        hEN.union (-r_a, r_a) (Or.inr (right_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _) hPW
      have hENWS : IsPreconnected (((S_E ∪ S_N) ∪ S_W) ∪ S_S) :=
        hENW.union (-r_a, -r_a) (Or.inr (right_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _) hPS
      have hEq : C_a = (((S_E ∪ S_N) ∪ S_W) ∪ S_S) := by
        ext p
        constructor
        · intro hp
          obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hside⟩ := hCa_info p hp
          have h2ra_ne : 2 * r_a ≠ 0 := by linarith
          rcases hside with hE | hW | hN | hS
          · left; left; left
            dsimp only [S_E]; rw [segment_eq_image ℝ]
            refine ⟨(p.2 + r_a) / (2 * r_a), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]; linarith
            · ext <;> dsimp <;> [linarith; (field_simp; ring)]
          · left; right
            dsimp only [S_W]; rw [segment_eq_image ℝ]
            refine ⟨(r_a - p.2) / (2 * r_a), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]; linarith
            · ext <;> dsimp <;> [linarith; (field_simp; ring)]
          · left; left; right
            dsimp only [S_N]; rw [segment_eq_image ℝ]
            refine ⟨(r_a - p.1) / (2 * r_a), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]; linarith
            · ext <;> dsimp <;> [(field_simp; ring); linarith]
          · right
            dsimp only [S_S]; rw [segment_eq_image ℝ]
            refine ⟨(p.1 + r_a) / (2 * r_a), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]; linarith
            · ext <;> dsimp <;> [(field_simp; ring); linarith]
        · intro hp
          change max (|p.1|) (|p.2|) = r_a
          rcases hp with ((hE | hN) | hW) | hS
          · dsimp only [S_E] at hE; rw [segment_eq_image ℝ] at hE
            rcases hE with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
            dsimp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
            have h1 : |(1 - θ) * r_a + θ * r_a| = r_a := by
              rw [show (1 - θ) * r_a + θ * r_a = r_a by ring, abs_of_pos hra_pos]
            have h2 : |(1 - θ) * -r_a + θ * r_a| ≤ r_a :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            rw [h1]; exact max_eq_left h2
          · dsimp only [S_N] at hN; rw [segment_eq_image ℝ] at hN
            rcases hN with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
            dsimp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
            have h1 : |(1 - θ) * r_a + θ * -r_a| ≤ r_a :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            have h2 : |(1 - θ) * r_a + θ * r_a| = r_a := by
              rw [show (1 - θ) * r_a + θ * r_a = r_a by ring, abs_of_pos hra_pos]
            rw [h2]; exact max_eq_right h1
          · dsimp only [S_W] at hW; rw [segment_eq_image ℝ] at hW
            rcases hW with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
            dsimp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
            have h1 : |(1 - θ) * -r_a + θ * -r_a| = r_a := by
              rw [show (1 - θ) * -r_a + θ * -r_a = -r_a by ring, abs_neg, abs_of_pos hra_pos]
            have h2 : |(1 - θ) * r_a + θ * -r_a| ≤ r_a :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            rw [h1]; exact max_eq_left h2
          · dsimp only [S_S] at hS; rw [segment_eq_image ℝ] at hS
            rcases hS with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
            dsimp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
            have h1 : |(1 - θ) * -r_a + θ * r_a| ≤ r_a :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            have h2 : |(1 - θ) * -r_a + θ * -r_a| = r_a := by
              rw [show (1 - θ) * -r_a + θ * -r_a = -r_a by ring, abs_neg, abs_of_pos hra_pos]
            rw [h2]; exact max_eq_right h1
      rwa [hEq]
    have hTau_cases : ∀ w ∈ C_a,
        (w.1 = r_a ∧ -r_a ≤ w.2 ∧ w.2 < r_a ∧ τ w = r_a + w.2) ∨
        (w.2 = r_a ∧ -r_a < w.1 ∧ w.1 ≤ r_a ∧ τ w = 3 * r_a - w.1) ∨
        (w.1 = -r_a ∧ -r_a < w.2 ∧ w.2 ≤ r_a ∧ τ w = 5 * r_a - w.2) ∨
        (w.2 = -r_a ∧ -r_a ≤ w.1 ∧ w.1 < r_a ∧ τ w = 7 * r_a + w.1) := by
      intro w hw
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hside⟩ := hCa_info w hw
      dsimp only [τ]
      by_cases hc1 : w.1 = r_a ∧ w.2 < r_a
      · rw [if_pos hc1]
        exact Or.inl ⟨hc1.1, h2a, hc1.2, rfl⟩
      · rw [if_neg hc1]
        by_cases hc2 : w.2 = r_a ∧ -r_a < w.1
        · rw [if_pos hc2]
          exact Or.inr (Or.inl ⟨hc2.1, hc2.2, h1b, rfl⟩)
        · rw [if_neg hc2]
          by_cases hc3 : w.1 = -r_a ∧ -r_a < w.2
          · rw [if_pos hc3]
            exact Or.inr (Or.inr (Or.inl ⟨hc3.1, hc3.2, h2b, rfl⟩))
          · rw [if_neg hc3]
            refine Or.inr (Or.inr (Or.inr ⟨?_, h1a, ?_, rfl⟩))
            · rcases hside with hE | hW | hN | hS
              · exfalso
                have hw2 : w.2 = r_a := by
                  by_contra hne; exact hc1 ⟨hE, lt_of_le_of_ne h2b hne⟩
                exact hc2 ⟨hw2, by linarith⟩
              · by_contra hne
                exact hc3 ⟨hW, lt_of_le_of_ne h2a (Ne.symm hne)⟩
              · exfalso
                have hw1 : w.1 = -r_a := by
                  by_contra hne; exact hc2 ⟨hN, lt_of_le_of_ne h1a (Ne.symm hne)⟩
                exact hc3 ⟨hw1, by linarith⟩
              · exact hS
            · by_contra hge
              have hw1 : w.1 = r_a := by linarith
              rcases lt_or_eq_of_le h2b with hlt | heq
              · exact hc1 ⟨hw1, hlt⟩
              · exact hc2 ⟨heq, by linarith⟩
    have hTau_range : ∀ w ∈ C_a, 0 ≤ τ w ∧ τ w < 8 * r_a := by
      intro w hw
      rcases hTau_cases w hw with ⟨_, _, _, hτ⟩ | ⟨_, _, _, hτ⟩ | ⟨_, _, _, hτ⟩ | ⟨_, _, _, hτ⟩ <;>
        exact ⟨by linarith, by linarith⟩
    have hTau_inj : Set.InjOn τ C_a := by
      intro u hu v hv heq
      rcases hTau_cases u hu with ⟨hu1, _, _, hτu⟩ | ⟨hu2, _, _, hτu⟩ | ⟨hu1, _, _, hτu⟩ | ⟨hu2, _, _, hτu⟩ <;>
      rcases hTau_cases v hv with ⟨hv1, _, _, hτv⟩ | ⟨hv2, _, _, hτv⟩ | ⟨hv1, _, _, hτv⟩ | ⟨hv2, _, _, hτv⟩ <;>
        (try linarith) <;> (ext <;> linarith)
    have hShift_basic : ∀ p₀ ∈ C_a,
        (∀ q ∈ C_a, q ≠ p₀ → 0 < τ_shift p₀ q ∧ τ_shift p₀ q < 8 * r_a) ∧
        Set.InjOn (τ_shift p₀) (C_a \ {p₀}) := by
      intro p₀ hp₀
      obtain ⟨hp₀_lo, hp₀_hi⟩ := hTau_range p₀ hp₀
      refine ⟨?_, ?_⟩
      · intro q hq hne
        obtain ⟨hq_lo, hq_hi⟩ := hTau_range q hq
        have hτ_ne : τ q ≠ τ p₀ := fun h => hne (hTau_inj hq hp₀ h)
        dsimp only [τ_shift]
        split_ifs with hlt
        · exact ⟨by linarith, by linarith⟩
        · have hgt : τ p₀ < τ q := lt_of_le_of_ne (not_lt.mp hlt) hτ_ne.symm
          exact ⟨by linarith, by linarith⟩
      · rintro q₁ ⟨hq₁, hne₁⟩ q₂ ⟨hq₂, hne₂⟩ heq
        obtain ⟨hq₁_lo, hq₁_hi⟩ := hTau_range q₁ hq₁
        obtain ⟨hq₂_lo, hq₂_hi⟩ := hTau_range q₂ hq₂
        dsimp only [τ_shift] at heq
        have hτ_eq : τ q₁ = τ q₂ := by
          split_ifs at heq <;> linarith
        exact hTau_inj hq₁ hq₂ hτ_eq
    have hShift_flip : ∀ p₀ ∈ C_a, ∀ p₁ ∈ C_a, p₀ ≠ p₁ → ∀ q ∈ C_a, q ≠ p₀ → q ≠ p₁ →
        τ_shift p₀ p₁ = 8 * r_a - τ_shift p₁ p₀ ∧
        (τ_shift p₁ q < τ_shift p₁ p₀ → τ_shift p₀ q = τ_shift p₁ q + τ_shift p₀ p₁) ∧
        (τ_shift p₁ p₀ < τ_shift p₁ q → τ_shift p₀ q = τ_shift p₁ q - τ_shift p₁ p₀) := by
      intro p₀ hp₀ p₁ hp₁ h01 q hq hq0 hq1
      obtain ⟨t0a, t0b⟩ := hTau_range p₀ hp₀
      obtain ⟨t1a, t1b⟩ := hTau_range p₁ hp₁
      obtain ⟨tqa, tqb⟩ := hTau_range q hq
      have hne01 : τ p₀ ≠ τ p₁ := fun h => h01 (hTau_inj hp₀ hp₁ h)
      have hneq0 : τ q ≠ τ p₀ := fun h => hq0 (hTau_inj hq hp₀ h)
      have hneq1 : τ q ≠ τ p₁ := fun h => hq1 (hTau_inj hq hp₁ h)
      dsimp only [τ_shift]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with h1 h2 h2
        · exfalso; linarith
        · ring
        · ring
        · exfalso; exact hne01 (by linarith)
      · intro hlt
        split_ifs at hlt ⊢ <;> linarith
      · intro hlt
        split_ifs at hlt ⊢ <;> linarith
    have hQuad_NE : ∀ q ∈ C_a, -r_a < q.1 → -r_a < q.2 → τ q = 2 * r_a - q.1 + q.2 := by
      intro q hq h1 h2
      rcases hTau_cases q hq with ⟨hq1, _, _, hτ⟩ | ⟨hq2, _, _, hτ⟩ | ⟨hq1, _, _, _⟩ | ⟨hq2, _, _, _⟩ <;> linarith
    have hQuad_NW : ∀ q ∈ C_a, q.1 < r_a → -r_a < q.2 → τ q = 4 * r_a - q.1 - q.2 := by
      intro q hq h1 h2
      rcases hTau_cases q hq with ⟨hq1, _, _, _⟩ | ⟨hq2, _, _, hτ⟩ | ⟨hq1, _, _, hτ⟩ | ⟨hq2, _, _, _⟩ <;> linarith
    have hQuad_SW : ∀ q ∈ C_a, q.1 < r_a → q.2 < r_a → τ q = 6 * r_a + q.1 - q.2 := by
      intro q hq h1 h2
      rcases hTau_cases q hq with ⟨hq1, _, _, _⟩ | ⟨hq2, _, _, _⟩ | ⟨hq1, _, _, hτ⟩ | ⟨hq2, _, _, hτ⟩ <;> linarith
    have hQuad_SE : ∀ q ∈ C_a, -r_a < q.1 → q.2 < r_a →
        (q.1 = r_a ∧ τ q = q.1 + q.2) ∨ (q.2 = -r_a ∧ q.1 < r_a ∧ τ q = q.1 + q.2 + 8 * r_a) := by
      intro q hq h1 h2
      rcases hTau_cases q hq with ⟨hq1, _, _, hτ⟩ | ⟨hq2, _, _, _⟩ | ⟨hq1, _, _, _⟩ | ⟨hq2, _, hq1lt, hτ⟩
      · exact Or.inl ⟨hq1, by linarith⟩
      · linarith
      · linarith
      · exact Or.inr ⟨hq2, hq1lt, by linarith⟩
    have hOpenCover3 : ∀ q ∈ C_a, q ≠ (r_a, -r_a) →
        ∃ (O : Set (ℝ × ℝ)) (ℓ : ℝ × ℝ → ℝ),
          IsOpen O ∧ q ∈ O ∧ Continuous ℓ ∧ ∀ x ∈ C_a ∩ O, τ x = ℓ x := by
      intro q hq hne
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, _⟩ := hCa_info q hq
      rcases lt_or_eq_of_le h1b with h1lt | h1eq
      · rcases lt_or_eq_of_le h2b with h2lt | h2eq
        · refine ⟨{x | x.1 < r_a ∧ x.2 < r_a}, fun x => 6 * r_a + x.1 - x.2,
            (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const),
            ⟨h1lt, h2lt⟩, ((continuous_const.add continuous_fst).sub continuous_snd), ?_⟩
          rintro x ⟨hxC, hx1, hx2⟩
          exact hQuad_SW x hxC hx1 hx2
        · refine ⟨{x | x.1 < r_a ∧ -r_a < x.2}, fun x => 4 * r_a - x.1 - x.2,
            (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd),
            ⟨h1lt, by linarith⟩, ((continuous_const.sub continuous_fst).sub continuous_snd), ?_⟩
          rintro x ⟨hxC, hx1, hx2⟩
          exact hQuad_NW x hxC hx1 hx2
      · have h2gt : -r_a < q.2 := by
          rcases lt_or_eq_of_le h2a with hgt | heq
          · exact hgt
          · exfalso; apply hne; ext <;> [exact h1eq; exact heq.symm]
        refine ⟨{x | -r_a < x.1 ∧ -r_a < x.2}, fun x => 2 * r_a - x.1 + x.2,
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd),
          ⟨by linarith, h2gt⟩, ((continuous_const.sub continuous_fst).add continuous_snd), ?_⟩
        rintro x ⟨hxC, hx1, hx2⟩
        exact hQuad_NE x hxC hx1 hx2
    have hContWithin_open : ∀ {S O : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ},
        q ∈ S → IsOpen O → q ∈ O → Continuous g → (∀ x ∈ S ∩ O, f x = g x) →
        ContinuousWithinAt f S q := by
      intro S O f g q hqS hOpen hqO hContG hEq
      rw [← continuousWithinAt_inter (hOpen.mem_nhds hqO)]
      exact hContG.continuousWithinAt.congr (fun x hx => hEq x hx) (hEq q ⟨hqS, hqO⟩)
    have hCont_shift : ∀ p₀ ∈ C_a, ContinuousOn (τ_shift p₀) (C_a \ {p₀}) := by
      intro p₀ hp₀ q hqS
      rcases hqS with ⟨hqC, hq_ne_p₀⟩
      have hSE_mem : (r_a, -r_a) ∈ C_a := by
        change max (|r_a|) (|-r_a|) = r_a
        rw [abs_neg, max_self, abs_of_pos hra_pos]
      have hτ_SE : τ (r_a, -r_a) = 0 := by
        dsimp only [τ]
        rw [if_pos ⟨rfl, by linarith⟩]; ring
      by_cases hp₀_SE : p₀ = (r_a, -r_a)
      · have hq_ne_SE : q ≠ (r_a, -r_a) := hp₀_SE ▸ hq_ne_p₀
        obtain ⟨O, ℓ, hOpenO, hqO, hContℓ, hEqℓ⟩ := hOpenCover3 q hqC hq_ne_SE
        refine hContWithin_open ⟨hqC, hq_ne_p₀⟩ hOpenO hqO hContℓ ?_
        rintro x ⟨⟨hxC, _⟩, hxO⟩
        have hx_lo : 0 ≤ τ x := (hTau_range x hxC).1
        dsimp only [τ_shift]
        rw [hp₀_SE, hτ_SE, if_neg (by linarith), hEqℓ x ⟨hxC, hxO⟩]
        ring
      · obtain ⟨t0_lo, t0_hi⟩ := hTau_range p₀ hp₀
        have ht0_pos : 0 < τ p₀ := by
          rcases lt_or_eq_of_le t0_lo with hpos | hzero
          · exact hpos
          · exfalso; exact hp₀_SE (hTau_inj hp₀ hSE_mem (hzero.symm.trans hτ_SE.symm))
        by_cases hq_SE : q = (r_a, -r_a)
        · let δ : ℝ := min r_a (min (τ p₀) (8 * r_a - τ p₀))
          have hδ_pos : 0 < δ := lt_min hra_pos (lt_min ht0_pos (by linarith))
          have hδ_ra : δ ≤ r_a := min_le_left _ _
          have hδ_t0 : δ ≤ τ p₀ := le_trans (min_le_right _ _) (min_le_left _ _)
          have hδ_8 : δ ≤ 8 * r_a - τ p₀ := le_trans (min_le_right _ _) (min_le_right _ _)
          let O : Set (ℝ × ℝ) := {x | r_a - δ < x.1 ∧ x.2 < -r_a + δ}
          have hOpenO : IsOpen O :=
            (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
          have hqO : q ∈ O := by rw [hq_SE]; exact ⟨by linarith, by linarith⟩
          let g_SE : ℝ × ℝ → ℝ := fun x => x.1 + x.2 + 8 * r_a - τ p₀
          have hCont_gSE : Continuous g_SE :=
            (((continuous_fst.add continuous_snd).add continuous_const).sub continuous_const)
          refine hContWithin_open ⟨hqC, hq_ne_p₀⟩ hOpenO hqO hCont_gSE ?_
          rintro x ⟨⟨hxC, _⟩, hx1, hx2⟩
          dsimp only [g_SE]
          rcases hQuad_SE x hxC (by linarith) (by linarith) with ⟨hxE, hτx⟩ | ⟨hxS, _, hτx⟩
          · dsimp only [τ_shift]
            rw [hτx, if_pos (by linarith)]
            ring
          · dsimp only [τ_shift]
            rw [hτx, if_neg (by linarith)]
            ring
        · obtain ⟨O, ℓ, hOpenO, hqO, hContℓ, hEqℓ⟩ := hOpenCover3 q hqC hq_SE
          have hne_τ : τ q ≠ τ p₀ := fun h => hq_ne_p₀ (hTau_inj hqC hp₀ h)
          have hℓq : ℓ q = τ q := (hEqℓ q ⟨hqC, hqO⟩).symm
          rcases lt_or_gt_of_ne hne_τ with hlt | hgt
          · let O' : Set (ℝ × ℝ) := O ∩ {x | ℓ x < τ p₀}
            have hOpenO' : IsOpen O' := hOpenO.inter (isOpen_lt hContℓ continuous_const)
            let g_lt : ℝ × ℝ → ℝ := fun x => ℓ x - τ p₀ + 8 * r_a
            have hCont_glt : Continuous g_lt := (hContℓ.sub continuous_const).add continuous_const
            refine hContWithin_open ⟨hqC, hq_ne_p₀⟩ hOpenO'
              (show q ∈ O ∧ ℓ q < τ p₀ from ⟨hqO, by linarith⟩) hCont_glt ?_
            rintro x ⟨⟨hxC, _⟩, hxO, hxlt⟩
            change ℓ x < τ p₀ at hxlt
            have hτx : τ x = ℓ x := hEqℓ x ⟨hxC, hxO⟩
            dsimp only [τ_shift, g_lt]
            rw [hτx, if_pos hxlt]
          · let O' : Set (ℝ × ℝ) := O ∩ {x | τ p₀ < ℓ x}
            have hOpenO' : IsOpen O' := hOpenO.inter (isOpen_lt continuous_const hContℓ)
            let g_gt : ℝ × ℝ → ℝ := fun x => ℓ x - τ p₀
            have hCont_ggt : Continuous g_gt := hContℓ.sub continuous_const
            refine hContWithin_open ⟨hqC, hq_ne_p₀⟩ hOpenO'
              (show q ∈ O ∧ τ p₀ < ℓ q from ⟨hqO, by linarith⟩) hCont_ggt ?_
            rintro x ⟨⟨hxC, _⟩, hxO, hxgt⟩
            change τ p₀ < ℓ x at hxgt
            have hτx : τ x = ℓ x := hEqℓ x ⟨hxC, hxO⟩
            dsimp only [τ_shift, g_gt]
            rw [hτx, if_neg (by linarith)]
            ring
    have hSmallDisp : ∀ p₀ ∈ C_a, ∀ q ∈ C_a, q ≠ p₀ →
        |q.1 - p₀.1| < r_a → |q.2 - p₀.2| < r_a →
        τ_shift p₀ q ≤ |q.1 - p₀.1| + |q.2 - p₀.2| ∨
        8 * r_a - τ_shift p₀ q ≤ |q.1 - p₀.1| + |q.2 - p₀.2| := by
      intro p₀ hp₀ q hq hne hd1 hd2
      obtain ⟨⟨p1a, p1b⟩, ⟨p2a, p2b⟩, _⟩ := hCa_info p₀ hp₀
      obtain ⟨⟨q1a, q1b⟩, ⟨q2a, q2b⟩, _⟩ := hCa_info q hq
      obtain ⟨hs_lo, hs_hi⟩ := (hShift_basic p₀ hp₀).1 q hq hne
      have h1_quad : (-r_a < p₀.1 ∧ -r_a < q.1) ∨ (p₀.1 < r_a ∧ q.1 < r_a) := by
        rcases lt_or_eq_of_le p1a with hp | hp
        · rcases lt_or_eq_of_le q1a with hq1 | hq1
          · exact Or.inl ⟨hp, hq1⟩
          · exact Or.inr ⟨by linarith [(abs_lt.mp hd1).1], by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith [(abs_lt.mp hd1).2]⟩
      have h2_quad : (-r_a < p₀.2 ∧ -r_a < q.2) ∨ (p₀.2 < r_a ∧ q.2 < r_a) := by
        rcases lt_or_eq_of_le p2a with hp | hp
        · rcases lt_or_eq_of_le q2a with hq2 | hq2
          · exact Or.inl ⟨hp, hq2⟩
          · exact Or.inr ⟨by linarith [(abs_lt.mp hd2).1], by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith [(abs_lt.mp hd2).2]⟩
      have habs1 := le_abs_self (q.1 - p₀.1)
      have habs1' := neg_le_abs (q.1 - p₀.1)
      have habs2 := le_abs_self (q.2 - p₀.2)
      have habs2' := neg_le_abs (q.2 - p₀.2)
      rcases h1_quad with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
      rcases h2_quad with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩
      · have hτp := hQuad_NE p₀ hp₀ hp1 hp2
        have hτq := hQuad_NE q hq hq1 hq2
        dsimp only [τ_shift]; split_ifs with hlt
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rcases hQuad_SE p₀ hp₀ hp1 hp2 with ⟨_, hτp⟩ | ⟨_, _, hτp⟩ <;>
        rcases hQuad_SE q hq hq1 hq2 with ⟨_, hτq⟩ | ⟨_, _, hτq⟩ <;>
        (dsimp only [τ_shift] at hs_lo hs_hi ⊢; split_ifs at hs_lo hs_hi ⊢ with hlt <;>
          first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
      · have hτp := hQuad_NW p₀ hp₀ hp1 hp2
        have hτq := hQuad_NW q hq hq1 hq2
        dsimp only [τ_shift]; split_ifs with hlt
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · have hτp := hQuad_SW p₀ hp₀ hp1 hp2
        have hτq := hQuad_SW q hq hq1 hq2
        dsimp only [τ_shift]; split_ifs with hlt
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    have hDichot : ∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        Set.InjOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C_a) →
        (let f_ccw : ℝ → ℝ := fun t => if t = 0 then 0 else τ_shift (γ 0) (γ t)
         let f_cw : ℝ → ℝ := fun t => if t = 0 then 8 * r_a else τ_shift (γ 0) (γ t)
         (ContinuousOn f_ccw (Set.Icc (0 : ℝ) 1) ∧
          StrictMonoOn f_ccw (Set.Icc (0 : ℝ) 1) ∧
          ∀ s ∈ Set.Ioo (0 : ℝ) (τ_shift (γ 0) (γ 1)),
            ∃ t ∈ Set.Ioo (0 : ℝ) 1, τ_shift (γ 0) (γ t) = s) ∨
         (ContinuousOn f_cw (Set.Icc (0 : ℝ) 1) ∧
          StrictAntiOn f_cw (Set.Icc (0 : ℝ) 1) ∧
          ∀ s ∈ Set.Ioo (τ_shift (γ 0) (γ 1)) (8 * r_a),
            ∃ t ∈ Set.Ioo (0 : ℝ) 1, τ_shift (γ 0) (γ t) = s)) := by
      intro γ hContγ hInjγ hMemγ
      dsimp only
      let f_ccw : ℝ → ℝ := fun t => if t = 0 then 0 else τ_shift (γ 0) (γ t)
      let f_cw : ℝ → ℝ := fun t => if t = 0 then 8 * r_a else τ_shift (γ 0) (γ t)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hp₀ : γ 0 ∈ C_a := hMemγ 0 h0_mem
      obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ :=
        Metric.continuousWithinAt_iff.mp (hContγ 0 h0_mem) r_a hra_pos
      let δ₀ : ℝ := min (1 / 2) (δ₁ / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
      have hδ₀_le1 : δ₀ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hδ₀_lt_δ₁ : δ₀ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hClose : ∀ t ∈ Set.Icc (0 : ℝ) δ₀,
          |(γ t).1 - (γ 0).1| < r_a ∧ |(γ t).2 - (γ 0).2| < r_a := by
        intro t ⟨ht0, htδ⟩
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, le_trans htδ hδ₀_le1⟩
        have hdist_t : dist t 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
          exact lt_of_le_of_lt htδ hδ₀_lt_δ₁
        have hd := hδ₁_ball ht_Icc hdist_t
        rw [Prod.dist_eq] at hd
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hd, lt_of_le_of_lt (le_max_right _ _) hd⟩
      let g : ℝ → ℝ := fun t => τ_shift (γ 0) (γ t)
      have hCont_g : ContinuousOn g (Set.Ioc (0 : ℝ) 1) := by
        refine (hCont_shift (γ 0) hp₀).comp (hContγ.mono Set.Ioc_subset_Icc_self) ?_
        intro t ⟨ht0, ht1⟩
        refine ⟨hMemγ t ⟨le_of_lt ht0, ht1⟩, ?_⟩
        intro heq
        have ht_eq : t = 0 := hInjγ ⟨le_of_lt ht0, ht1⟩ h0_mem heq
        linarith
      have hSub_Ioc : Set.Ioc (0 : ℝ) δ₀ ⊆ Set.Ioc (0 : ℝ) 1 :=
        fun t ⟨ht0, htδ⟩ => ⟨ht0, le_trans htδ hδ₀_le1⟩
      have hPre_img : IsPreconnected (g '' Set.Ioc (0 : ℝ) δ₀) :=
        isPreconnected_Ioc.image g (hCont_g.mono hSub_Ioc)
      let U₁ : Set ℝ := {y : ℝ | y < 2 * r_a}
      let U₂ : Set ℝ := {y : ℝ | 6 * r_a < y}
      have hOpenU₁ : IsOpen U₁ := isOpen_lt continuous_id continuous_const
      have hOpenU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_id
      have hDisjU : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]; intro y hy1 hy2; dsimp [U₁, U₂] at hy1 hy2; linarith
      have hImgSub : g '' Set.Ioc (0 : ℝ) δ₀ ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
        obtain ⟨hc1, hc2⟩ := hClose t ⟨le_of_lt ht0, htδ⟩
        have hne : γ t ≠ γ 0 := fun h => by
          have := hInjγ ⟨le_of_lt ht0, le_trans htδ hδ₀_le1⟩ h0_mem h; linarith
        rcases hSmallDisp (γ 0) hp₀ (γ t) (hMemγ t ⟨le_of_lt ht0, le_trans htδ hδ₀_le1⟩) hne hc1 hc2 with hle | hle
        · exact Or.inl (show g t < 2 * r_a by dsimp [g]; linarith)
        · exact Or.inr (show 6 * r_a < g t by dsimp [g]; linarith)
      let B : ℝ → ℝ := fun t => |(γ t).1 - (γ 0).1| + |(γ t).2 - (γ 0).2|
      have hContB : ContinuousOn B (Set.Icc (0 : ℝ) 1) :=
        (((continuous_fst.comp_continuousOn hContγ).sub continuousOn_const).abs).add
          (((continuous_snd.comp_continuousOn hContγ).sub continuousOn_const).abs)
      have hB0 : B 0 = 0 := by simp [B]
      have hδ₀_mem : g δ₀ ∈ g '' Set.Ioc (0 : ℝ) δ₀ :=
        ⟨δ₀, ⟨hδ₀_pos, le_rfl⟩, rfl⟩
      rcases hImgSub hδ₀_mem with hCase1 | hCase2
      · left
        have hAllU₁ : g '' Set.Ioc (0 : ℝ) δ₀ ⊆ U₁ :=
          hPre_img.subset_left_of_subset_union hOpenU₁ hOpenU₂ hDisjU hImgSub ⟨g δ₀, hδ₀_mem, hCase1⟩
        have hCont_fccw : ContinuousOn f_ccw (Set.Icc (0 : ℝ) 1) := by
          intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · have hOpen0 : IsOpen {u : ℝ | u < δ₀} := isOpen_lt continuous_id continuous_const
            rw [← continuousWithinAt_inter (hOpen0.mem_nhds hδ₀_pos)]
            change Filter.Tendsto f_ccw (nhdsWithin 0 (Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | u < δ₀})) (nhds (f_ccw 0))
            have hf0 : f_ccw 0 = 0 := if_pos rfl
            rw [hf0]
            have hTendB : Filter.Tendsto B (nhdsWithin 0 (Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | u < δ₀})) (nhds 0) := by
              have ht : ContinuousWithinAt B (Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | u < δ₀}) 0 :=
                (hContB 0 h0_mem).mono Set.inter_subset_left
              have ht' := ht.tendsto
              rwa [hB0] at ht'
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendB ?_ ?_
            · refine eventually_nhdsWithin_of_forall fun u ⟨hu_Icc, hu_lt⟩ => ?_
              dsimp only [f_ccw]
              split_ifs with hu0
              · exact le_rfl
              · have hpos_g := (hShift_basic (γ 0) hp₀).1 (γ u) (hMemγ u hu_Icc)
                  (fun h => hu0 (hInjγ hu_Icc h0_mem h))
                exact le_of_lt hpos_g.1
            · refine eventually_nhdsWithin_of_forall fun u ⟨hu_Icc, hu_lt⟩ => ?_
              dsimp only [f_ccw]
              split_ifs with hu0
              · subst hu0; rw [hB0]
              · have hu_pos : 0 < u := lt_of_le_of_ne hu_Icc.1 (Ne.symm hu0)
                obtain ⟨hc1, hc2⟩ := hClose u ⟨hu_Icc.1, le_of_lt hu_lt⟩
                have hne : γ u ≠ γ 0 := fun h => hu0 (hInjγ hu_Icc h0_mem h)
                have hu_U₁ : g u < 2 * r_a := hAllU₁ ⟨u, ⟨hu_pos, le_of_lt hu_lt⟩, rfl⟩
                rcases hSmallDisp (γ 0) hp₀ (γ u) (hMemγ u hu_Icc) hne hc1 hc2 with hle | hle
                · exact hle
                · exfalso; dsimp [g] at hu_U₁; linarith
          · have hOpenPos : IsOpen {u : ℝ | 0 < u} := isOpen_lt continuous_const continuous_id
            rw [← continuousWithinAt_inter (hOpenPos.mem_nhds ht_pos)]
            have hSub_Ioc1 : Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | 0 < u} ⊆ Set.Ioc (0 : ℝ) 1 :=
              fun u ⟨hu1, hu2⟩ => ⟨hu2, hu1.2⟩
            exact ((hCont_g.mono hSub_Ioc1) t ⟨ht, ht_pos⟩).congr
              (fun u ⟨_, hu_pos⟩ => if_neg (ne_of_gt hu_pos)) (if_neg (ne_of_gt ht_pos))
        have hInj_fccw : Set.InjOn f_ccw (Set.Icc (0 : ℝ) 1) := by
          intro t₁ ht₁ t₂ ht₂ heq
          dsimp only [f_ccw] at heq
          split_ifs at heq with h1 h2 h2
          · exact h1.trans h2.symm
          · exfalso
            have hpos := (hShift_basic (γ 0) hp₀).1 (γ t₂) (hMemγ t₂ ht₂)
              (fun h => h2 (hInjγ ht₂ h0_mem h))
            linarith
          · exfalso
            have hpos := (hShift_basic (γ 0) hp₀).1 (γ t₁) (hMemγ t₁ ht₁)
              (fun h => h1 (hInjγ ht₁ h0_mem h))
            linarith
          · have hγ_eq : γ t₁ = γ t₂ :=
              (hShift_basic (γ 0) hp₀).2
                ⟨hMemγ t₁ ht₁, fun h => h1 (hInjγ ht₁ h0_mem h)⟩
                ⟨hMemγ t₂ ht₂, fun h => h2 (hInjγ ht₂ h0_mem h)⟩ heq
            exact hInjγ ht₁ ht₂ hγ_eq
        have hf1_pos : 0 < τ_shift (γ 0) (γ 1) :=
          ((hShift_basic (γ 0) hp₀).1 (γ 1) (hMemγ 1 h1_mem)
            (fun h => zero_ne_one (hInjγ h1_mem h0_mem h).symm)).1
        have hMono_fccw : StrictMonoOn f_ccw (Set.Icc (0 : ℝ) 1) := by
          refine hCont_fccw.strictMonoOn_of_injOn_Icc zero_le_one ?_ hInj_fccw
          dsimp only [f_ccw]
          rw [if_pos rfl, if_neg one_ne_zero]
          exact le_of_lt hf1_pos
        refine ⟨hCont_fccw, hMono_fccw, ?_⟩
        intro s ⟨hs0, hs1⟩
        have hs_mem : s ∈ Set.Icc (f_ccw 0) (f_ccw 1) := by
          dsimp only [f_ccw]
          rw [if_pos rfl, if_neg one_ne_zero]
          exact ⟨le_of_lt hs0, le_of_lt hs1⟩
        obtain ⟨t, ht_Icc, hft⟩ := intermediate_value_Icc zero_le_one hCont_fccw hs_mem
        have ht0_ne : t ≠ 0 := by
          intro h; rw [h] at hft; simp [f_ccw] at hft; linarith
        have ht1_ne : t ≠ 1 := by
          intro h; rw [h] at hft; simp [f_ccw] at hft; linarith
        refine ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 ht0_ne.symm, lt_of_le_of_ne ht_Icc.2 ht1_ne⟩, ?_⟩
        dsimp [f_ccw] at hft
        rwa [if_neg ht0_ne] at hft
      · right
        have hAllU₂ : g '' Set.Ioc (0 : ℝ) δ₀ ⊆ U₂ :=
          (hPre_img.subset_right_of_subset_union hOpenU₁ hOpenU₂ hDisjU hImgSub ⟨g δ₀, hδ₀_mem, hCase2⟩)
        let h_cw : ℝ → ℝ := fun t => 8 * r_a - f_cw t
        have hCont_hcw : ContinuousOn h_cw (Set.Icc (0 : ℝ) 1) := by
          intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · have hOpen0 : IsOpen {u : ℝ | u < δ₀} := isOpen_lt continuous_id continuous_const
            rw [← continuousWithinAt_inter (hOpen0.mem_nhds hδ₀_pos)]
            change Filter.Tendsto h_cw (nhdsWithin 0 (Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | u < δ₀})) (nhds (h_cw 0))
            have hh0 : h_cw 0 = 0 := by simp [h_cw, f_cw]
            rw [hh0]
            have hTendB : Filter.Tendsto B (nhdsWithin 0 (Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | u < δ₀})) (nhds 0) := by
              have ht : ContinuousWithinAt B (Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | u < δ₀}) 0 :=
                (hContB 0 h0_mem).mono Set.inter_subset_left
              have ht' := ht.tendsto
              rwa [hB0] at ht'
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendB ?_ ?_
            · refine eventually_nhdsWithin_of_forall fun u ⟨hu_Icc, _⟩ => ?_
              dsimp only [h_cw, f_cw]
              split_ifs with hu0
              · linarith
              · have hhi := ((hShift_basic (γ 0) hp₀).1 (γ u) (hMemγ u hu_Icc)
                  (fun h => hu0 (hInjγ hu_Icc h0_mem h))).2
                linarith
            · refine eventually_nhdsWithin_of_forall fun u ⟨hu_Icc, hu_lt⟩ => ?_
              dsimp only [h_cw, f_cw]
              split_ifs with hu0
              · subst hu0; rw [hB0]; linarith
              · have hu_pos : 0 < u := lt_of_le_of_ne hu_Icc.1 (Ne.symm hu0)
                obtain ⟨hc1, hc2⟩ := hClose u ⟨hu_Icc.1, le_of_lt hu_lt⟩
                have hne : γ u ≠ γ 0 := fun h => hu0 (hInjγ hu_Icc h0_mem h)
                have hu_U₂ : 6 * r_a < g u := hAllU₂ ⟨u, ⟨hu_pos, le_of_lt hu_lt⟩, rfl⟩
                rcases hSmallDisp (γ 0) hp₀ (γ u) (hMemγ u hu_Icc) hne hc1 hc2 with hle | hle
                · exfalso; dsimp [g] at hu_U₂; linarith
                · exact hle
          · have hOpenPos : IsOpen {u : ℝ | 0 < u} := isOpen_lt continuous_const continuous_id
            rw [← continuousWithinAt_inter (hOpenPos.mem_nhds ht_pos)]
            have hSub_Ioc1 : Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | 0 < u} ⊆ Set.Ioc (0 : ℝ) 1 :=
              fun u ⟨hu1, hu2⟩ => ⟨hu2, hu1.2⟩
            have hCont_sub : ContinuousOn (fun u => 8 * r_a - g u) (Set.Icc (0 : ℝ) 1 ∩ {u : ℝ | 0 < u}) :=
              continuousOn_const.sub (hCont_g.mono hSub_Ioc1)
            exact (hCont_sub t ⟨ht, ht_pos⟩).congr
              (fun u ⟨_, hu_pos⟩ => by dsimp [h_cw, f_cw, g]; rw [if_neg (ne_of_gt hu_pos)])
              (by dsimp [h_cw, f_cw, g]; rw [if_neg (ne_of_gt ht_pos)])
        have hCont_fcw : ContinuousOn f_cw (Set.Icc (0 : ℝ) 1) := by
          have hEq : f_cw = fun t => 8 * r_a - h_cw t := by
            funext t; dsimp [h_cw]; ring
          rw [hEq]
          exact continuousOn_const.sub hCont_hcw
        have hInj_hcw : Set.InjOn h_cw (Set.Icc (0 : ℝ) 1) := by
          intro t₁ ht₁ t₂ ht₂ heq
          dsimp only [h_cw, f_cw] at heq
          split_ifs at heq with h1 h2 h2
          · exact h1.trans h2.symm
          · exfalso
            have hhi := ((hShift_basic (γ 0) hp₀).1 (γ t₂) (hMemγ t₂ ht₂)
              (fun h => h2 (hInjγ ht₂ h0_mem h))).2
            linarith
          · exfalso
            have hhi := ((hShift_basic (γ 0) hp₀).1 (γ t₁) (hMemγ t₁ ht₁)
              (fun h => h1 (hInjγ ht₁ h0_mem h))).2
            linarith
          · have h_eq : τ_shift (γ 0) (γ t₁) = τ_shift (γ 0) (γ t₂) := by linarith
            have hγ_eq : γ t₁ = γ t₂ :=
              (hShift_basic (γ 0) hp₀).2
                ⟨hMemγ t₁ ht₁, fun h => h1 (hInjγ ht₁ h0_mem h)⟩
                ⟨hMemγ t₂ ht₂, fun h => h2 (hInjγ ht₂ h0_mem h)⟩ h_eq
            exact hInjγ ht₁ ht₂ hγ_eq
        have hf1_hi : τ_shift (γ 0) (γ 1) < 8 * r_a :=
          ((hShift_basic (γ 0) hp₀).1 (γ 1) (hMemγ 1 h1_mem)
            (fun h => zero_ne_one (hInjγ h1_mem h0_mem h).symm)).2
        have hMono_hcw : StrictMonoOn h_cw (Set.Icc (0 : ℝ) 1) := by
          refine hCont_hcw.strictMonoOn_of_injOn_Icc zero_le_one ?_ hInj_hcw
          dsimp only [h_cw, f_cw]
          rw [if_pos rfl, if_neg one_ne_zero]
          linarith
        have hAnti_fcw : StrictAntiOn f_cw (Set.Icc (0 : ℝ) 1) := by
          intro a ha b hb hab
          have := hMono_hcw ha hb hab
          dsimp only [h_cw] at this
          linarith
        refine ⟨hCont_fcw, hAnti_fcw, ?_⟩
        intro s ⟨hs0, hs1⟩
        have hs_mem : 8 * r_a - s ∈ Set.Icc (h_cw 0) (h_cw 1) := by
          dsimp only [h_cw, f_cw]
          rw [if_pos rfl, if_neg one_ne_zero]
          exact ⟨by linarith, by linarith⟩
        obtain ⟨t, ht_Icc, hht⟩ := intermediate_value_Icc zero_le_one hCont_hcw hs_mem
        have ht0_ne : t ≠ 0 := by
          intro h; rw [h] at hht; simp [h_cw, f_cw] at hht; linarith
        have ht1_ne : t ≠ 1 := by
          intro h; rw [h] at hht; simp [h_cw, f_cw] at hht; linarith
        refine ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 ht0_ne.symm, lt_of_le_of_ne ht_Icc.2 ht1_ne⟩, ?_⟩
        dsimp only [h_cw, f_cw] at hht
        rw [if_neg ht0_ne] at hht
        linarith
    have hEastSlope : ∀ z_star : ℝ, -r_a ≤ z_star → z_star ≤ r_a →
        ∀ q_out ∈ C_a, ∀ q_in ∈ C_a,
          q_out ≠ (r_a, z_star) →
          q_in.1 < r_a →
          ((q_out.1 = r_a ∧ z_star < q_out.2) ∨
           (q_out.1 < r_a ∧
            (q_in.2 - z_star) * (r_a - q_out.1) < (q_out.2 - z_star) * (r_a - q_in.1))) →
          τ_shift (r_a, z_star) q_out < τ_shift (r_a, z_star) q_in := by
      intro z_star hz_lo hz_hi q_out hq_out q_in hq_in hne_out hqin_lt hCond
      have hτ_base : τ (r_a, z_star) = r_a + z_star := by
        dsimp only [τ]
        rcases lt_or_eq_of_le hz_hi with hlt | hz_eq
        · rw [if_pos ⟨rfl, hlt⟩]
        · rw [hz_eq, if_neg (by intro h; exact lt_irrefl r_a h.2), if_pos ⟨rfl, by linarith⟩]
          ring
      have hNonEast : ∀ q ∈ C_a, q.1 < r_a →
          2 * r_a < τ q ∧ τ_shift (r_a, z_star) q = τ q - (r_a + z_star) := by
        intro q hq hlt
        have hgt : 2 * r_a < τ q := by
          rcases hTau_cases q hq with ⟨hq1, _, _, _⟩ | ⟨_, _, _, hτ⟩ | ⟨_, _, _, hτ⟩ | ⟨_, _, _, hτ⟩ <;> linarith
        refine ⟨hgt, ?_⟩
        dsimp only [τ_shift]
        rw [hτ_base, if_neg (by linarith)]
        ring
      obtain ⟨hτ_qin_gt, hsh_qin⟩ := hNonEast q_in hq_in hqin_lt
      rcases hCond with ⟨hqout_x, hz_lt⟩ | ⟨hqout_lt, hCross⟩
      · have hqout_hi : q_out.2 ≤ r_a := (hCa_info q_out hq_out).2.1.2
        have hτ_qout : τ q_out = r_a + q_out.2 := by
          dsimp only [τ]
          rcases lt_or_eq_of_le hqout_hi with hlt | heq
          · rw [if_pos ⟨hqout_x, hlt⟩]
          · rw [if_neg (by intro h; linarith), if_pos ⟨heq, by linarith⟩, hqout_x, heq]
            ring
        have hsh_qout : τ_shift (r_a, z_star) q_out = q_out.2 - z_star := by
          dsimp only [τ_shift]
          rw [hτ_qout, hτ_base, if_neg (by linarith)]
          ring
        linarith
      · obtain ⟨_, hsh_qout⟩ := hNonEast q_out hq_out hqout_lt
        rw [hsh_qout, hsh_qin]
        have hτ_lt : τ q_out < τ q_in := by
          rcases hTau_cases q_out hq_out with ⟨hq1, _, _, _⟩ | ⟨ho2, ho1a, _, hτo⟩ | ⟨ho1, ho2a, ho2b, hτo⟩ | ⟨ho2, ho1a, _, hτo⟩
          · linarith
          · rcases hTau_cases q_in hq_in with ⟨hq1, _, _, _⟩ | ⟨hi2, hi1a, _, hτi⟩ | ⟨hi1, hi2a, hi2b, hτi⟩ | ⟨hi2, hi1a, _, hτi⟩
            · linarith
            · nlinarith
            · linarith
            · linarith
          · rcases hTau_cases q_in hq_in with ⟨hq1, _, _, _⟩ | ⟨hi2, hi1a, _, hτi⟩ | ⟨hi1, hi2a, hi2b, hτi⟩ | ⟨hi2, hi1a, _, hτi⟩
            · linarith
            · exfalso; nlinarith
            · nlinarith
            · linarith
          · rcases hTau_cases q_in hq_in with ⟨hq1, _, _, _⟩ | ⟨hi2, hi1a, _, hτi⟩ | ⟨hi1, hi2a, hi2b, hτi⟩ | ⟨hi2, hi1a, _, hτi⟩
            · linarith
            · exfalso; nlinarith
            · exfalso; nlinarith
            · nlinarith
        linarith
    exact ⟨hPreconn_Ca, hTau_inj, hShift_basic, hShift_flip, hDichot, hEastSlope⟩

  
  have hComb :
      (∀ e ∈ E_a, segment ℝ e.1 e.2 ⊆ annSurfCarrier L) ∧
      (∀ v : R3, (∃ e ∈ E_a, v = e.1 ∨ v = e.2) →
        ∃ w_out w_in : R3,
          w_out ≠ v ∧ w_in ≠ v ∧ w_out ≠ w_in ∧
          (∀ x : R3, (v, x) ∈ E_a ↔ x = w_out) ∧
          (∀ x : R3, (x, v) ∈ E_a ↔ x = w_in)) ∧
      (∃ v_star w_out w_in : R3,
        (v_star, w_out) ∈ E_a ∧
        (w_in, v_star) ∈ E_a ∧
        (ϕ v_star).1 = r_a ∧
        -r_a ≤ (ϕ v_star).2 ∧ (ϕ v_star).2 ≤ r_a ∧
        (ϕ w_in).1 < r_a ∧
        (((ϕ w_out).1 = r_a ∧ (ϕ v_star).2 < (ϕ w_out).2) ∨
         ((ϕ w_out).1 < r_a ∧
          ((ϕ w_in).2 - (ϕ v_star).2) * (r_a - (ϕ w_out).1) <
            ((ϕ w_out).2 - (ϕ v_star).2) * (r_a - (ϕ w_in).1)))) := by
    clear hPerim τ_shift τ C_a hCont _hEa_ne hEa_nd hDisj hMesh N
    rcases hOri with ⟨_, hDir_nd, hNonCol, hConf, hFans⟩
    have hVert_iff : ∀ v : R3, v ∈ annSurfVerts L ↔
        ∃ t ∈ L, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro v
      unfold annSurfVerts
      simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hVert_carr : ∀ v ∈ annSurfVerts L, v ∈ annSurfCarrier L := by
      intro v hv
      obtain ⟨t, ht, hvt⟩ := (hVert_iff v).mp hv
      exact ⟨t, ht, subset_convexHull ℝ _ hvt⟩
    have hBdry_iff : ∀ e : R3 × R3, e ∈ annBdryEdges L ↔
        e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
      intro e
      unfold annBdryEdges
      rw [List.mem_filter]
      simp only [decide_eq_true_eq]
    have hDir_info : ∀ e ∈ annDirEdges L,
        ∃ t ∈ L, e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          segment ℝ e.1 e.2 ⊆ annTriSet t := by
      intro e he
      unfold annDirEdges at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨t, ht, he_t⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl
      · exact ⟨t, ht, by simp, by simp, segment_subset_convexHull (by simp) (by simp)⟩
      · exact ⟨t, ht, by simp, by simp, segment_subset_convexHull (by simp) (by simp)⟩
      · exact ⟨t, ht, by simp, by simp, segment_subset_convexHull (by simp) (by simp)⟩
    have hSegSub : ∀ e ∈ E_a, segment ℝ e.1 e.2 ⊆ annSurfCarrier L := by
      intro e he y hy
      have he_bdry : e ∈ annBdryEdges L := hPerm.symm.subset (List.mem_append_right _ he)
      obtain ⟨t, ht, _, _, hsub⟩ := hDir_info e ((hBdry_iff e).mp he_bdry).1
      exact ⟨t, ht, hsub hy⟩
    have hTriDist : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hNonCol t ht
      refine ⟨?_, ?_, ?_⟩
      · intro h; apply hnc; rw [h]
        exact (collinear_pair ℝ t.2.1 t.2.2).subset (by intro x hx; simp at hx ⊢; tauto)
      · intro h; apply hnc; rw [h]
        exact (collinear_pair ℝ t.1 t.2.2).subset (by intro x hx; simp at hx ⊢; tauto)
      · intro h; apply hnc; rw [h]
        exact (collinear_pair ℝ t.1 t.2.1).subset (by intro x hx; simp at hx ⊢; tauto)
    have hNonColCore : ∀ a b c : R3, ¬ Collinear ℝ ({a, b, c} : Set R3) →
        a ∈ convexHull ℝ ({b, c} : Set R3) → False := by
      intro a b c hnc habc
      rw [convexHull_pair, segment_eq_image] at habc
      rcases habc with ⟨θ, _, hθ⟩
      apply hnc
      rw [collinear_iff_of_mem (show b ∈ ({a, b, c} : Set R3) by simp)]
      refine ⟨c - b, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · refine ⟨θ, ?_⟩
        rw [vadd_eq_add, ← hθ]
        module
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hVertInX : ∀ t ∈ L, ∀ X : Set R3, X ⊆ {t.1, t.2.1, t.2.2} →
        ∀ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), v ∈ convexHull ℝ X → v ∈ X := by
      intro t ht X hX v hv hv_conv
      by_contra hvX
      have hnc := hNonCol t ht
      rcases hv with rfl | rfl | rfl
      · have hsub : X ⊆ {t.2.1, t.2.2} := fun x hx => by
          rcases hX hx with rfl | h2 | h3
          · exact (hvX hx).elim
          · exact Or.inl h2
          · exact Or.inr h3
        exact hNonColCore t.1 t.2.1 t.2.2 hnc (convexHull_mono hsub hv_conv)
      · have hsub : X ⊆ {t.2.2, t.1} := fun x hx => by
          rcases hX hx with h1 | rfl | h3
          · exact Or.inr h1
          · exact (hvX hx).elim
          · exact Or.inl h3
        have hnc' : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) :=
          fun hc => hnc (hc.subset (by intro x hx; simp at hx ⊢; tauto))
        exact hNonColCore t.2.1 t.2.2 t.1 hnc' (convexHull_mono hsub hv_conv)
      · have hsub : X ⊆ {t.1, t.2.1} := fun x hx => by
          rcases hX hx with h1 | h2 | rfl
          · exact Or.inl h1
          · exact Or.inr h2
          · exact (hvX hx).elim
        have hnc' : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) :=
          fun hc => hnc (hc.subset (by intro x hx; simp at hx ⊢; tauto))
        exact hNonColCore t.2.2 t.1 t.2.1 hnc' (convexHull_mono hsub hv_conv)
    have hLink_iff : ∀ v x y : R3, (x, y) ∈ annLinkArrows L v ↔
        (v, x, y) ∈ L ∨ (y, v, x) ∈ L ∨ (x, y, v) ∈ L := by
      intro v x y
      unfold annLinkArrows
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨⟨a, b, c⟩, ht, hopt⟩
        dsimp only at hopt
        simp only [decide_eq_true_eq] at hopt
        by_cases h1 : v = a
        · rw [if_pos h1] at hopt
          injection hopt with hp; injection hp with hx hy
          subst h1 hx hy; exact Or.inl ht
        · rw [if_neg h1] at hopt
          by_cases h2 : v = b
          · rw [if_pos h2] at hopt
            injection hopt with hp; injection hp with hx hy
            subst h2 hx hy; exact Or.inr (Or.inl ht)
          · rw [if_neg h2] at hopt
            by_cases h3 : v = c
            · rw [if_pos h3] at hopt
              injection hopt with hp; injection hp with hx hy
              subst h3 hx hy; exact Or.inr (Or.inr ht)
            · rw [if_neg h3] at hopt
              cases hopt
      · intro hmem
        rcases hmem with ht | ht | ht
        · refine ⟨(v, x, y), ht, ?_⟩
          dsimp only; simp only [decide_eq_true_eq, ↓reduceIte]
        · obtain ⟨hd1, _, _⟩ := hTriDist (y, v, x) ht
          refine ⟨(y, v, x), ht, ?_⟩
          dsimp only; simp only [decide_eq_true_eq]
          rw [if_neg (Ne.symm hd1), if_pos trivial]
        · obtain ⟨_, hd2, hd3⟩ := hTriDist (x, y, v) ht
          refine ⟨(x, y, v), ht, ?_⟩
          dsimp only; simp only [decide_eq_true_eq]
          rw [if_neg hd3, if_neg (Ne.symm hd2), if_pos trivial]
    have hDirOut_iff : ∀ v x : R3, (v, x) ∈ annDirEdges L ↔
        ∃ y : R3, (x, y) ∈ annLinkArrows L v := by
      intro v x
      unfold annDirEdges
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨⟨a, b, c⟩, ht, he⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c, (hLink_iff v x c).mpr (Or.inl ht)⟩
        · exact ⟨a, (hLink_iff v x a).mpr (Or.inr (Or.inl ht))⟩
        · exact ⟨b, (hLink_iff v x b).mpr (Or.inr (Or.inr ht))⟩
      · rintro ⟨y, hlk⟩
        rcases (hLink_iff v x y).mp hlk with ht | ht | ht
        · exact ⟨(v, x, y), ht, by simp⟩
        · exact ⟨(y, v, x), ht, by simp⟩
        · exact ⟨(x, y, v), ht, by simp⟩
    have hDirIn_iff : ∀ v x : R3, (x, v) ∈ annDirEdges L ↔
        ∃ z : R3, (z, x) ∈ annLinkArrows L v := by
      intro v x
      unfold annDirEdges
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨⟨a, b, c⟩, ht, he⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c, (hLink_iff v c x).mpr (Or.inr (Or.inl ht))⟩
        · exact ⟨a, (hLink_iff v a x).mpr (Or.inr (Or.inr ht))⟩
        · exact ⟨b, (hLink_iff v b x).mpr (Or.inl ht)⟩
      · rintro ⟨z, hlk⟩
        rcases (hLink_iff v z x).mp hlk with ht | ht | ht
        · exact ⟨(v, z, x), ht, by simp⟩
        · exact ⟨(x, v, z), ht, by simp⟩
        · exact ⟨(z, x, v), ht, by simp⟩
    have hLink_props : ∀ v x y : R3, (x, y) ∈ annLinkArrows L v →
        x ∈ annSurfVerts L ∧ y ∈ annSurfVerts L ∧
        0 < ((ϕ x).1 - (ϕ v).1) * ((ϕ y).2 - (ϕ v).2) -
            ((ϕ x).2 - (ϕ v).2) * ((ϕ y).1 - (ϕ v).1) := by
      intro v x y hlk
      rcases (hLink_iff v x y).mp hlk with ht | ht | ht
      · refine ⟨(hVert_iff x).mpr ⟨(v, x, y), ht, by simp⟩,
                (hVert_iff y).mpr ⟨(v, x, y), ht, by simp⟩, hDet (v, x, y) ht⟩
      · refine ⟨(hVert_iff x).mpr ⟨(y, v, x), ht, by simp⟩,
                (hVert_iff y).mpr ⟨(y, v, x), ht, by simp⟩, ?_⟩
        have hd := hDet (y, v, x) ht
        dsimp only at hd
        linarith
      · refine ⟨(hVert_iff x).mpr ⟨(x, y, v), ht, by simp⟩,
                (hVert_iff y).mpr ⟨(x, y, v), ht, by simp⟩, ?_⟩
        have hd := hDet (x, y, v) ht
        dsimp only at hd
        linarith
    have hOpenFanAtEa : ∀ v : R3, (∃ e ∈ E_a, v = e.1 ∨ v = e.2) →
        ∃ us : List R3,
          2 ≤ us.length ∧ us.Nodup ∧ v ∉ us ∧
          (annLinkArrows L v).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by omega), us[i.val + 1]'(by omega))) ∧
          (∀ h0 : 0 < us.length, ∀ x : R3, (v, x) ∈ E_a ↔ x = us[0]'h0) ∧
          (∀ hlast : us.length - 1 < us.length,
            ∀ x : R3, (x, v) ∈ E_a ↔ x = us[us.length - 1]'hlast) := by
      rintro v ⟨e₀, he₀, hv_e₀⟩
      have he₀_bdry : e₀ ∈ annBdryEdges L := hPerm.symm.subset (List.mem_append_right _ he₀)
      obtain ⟨he₀_dir, he₀_rev_not⟩ := (hBdry_iff e₀).mp he₀_bdry
      obtain ⟨t₀, ht₀, he1_t₀, he2_t₀, _⟩ := hDir_info e₀ he₀_dir
      have hv_vert : v ∈ annSurfVerts L := by
        rw [hVert_iff]
        rcases hv_e₀ with rfl | rfl
        · exact ⟨t₀, ht₀, he1_t₀⟩
        · exact ⟨t₀, ht₀, he2_t₀⟩
      have hv_ra : max (|(ϕ v).1|) (|(ϕ v).2|) = r_a := by
        rcases hv_e₀ with rfl | rfl
        · exact (hEa e₀ he₀).2 e₀.1 (left_mem_segment ℝ _ _)
        · exact (hEa e₀ he₀).2 e₀.2 (right_mem_segment ℝ _ _)
      obtain ⟨us, hus_nd, hv_not_us, hCyc | ⟨hk2, hPerm_lk⟩⟩ := hFans v hv_vert
      · exfalso
        rcases hCyc with ⟨hk3, hPerm_cyc⟩
        have hk_pos : 0 < us.length := by omega
        rcases hv_e₀ with hve1 | hve2
        · have hdir : (v, e₀.2) ∈ annDirEdges L := by rwa [hve1]
          obtain ⟨y, hlk⟩ := (hDirOut_iff v e₀.2).mp hdir
          rw [hPerm_cyc.mem_iff, List.mem_map] at hlk
          rcases hlk with ⟨i, _, hi_eq⟩
          have hx_eq : us[i.val]'i.isLt = e₀.2 := (Prod.mk.inj hi_eq).1
          let j_nat : ℕ := if i.val = 0 then us.length - 1 else i.val - 1
          have hj_lt : j_nat < us.length := by dsimp only [j_nat]; split_ifs <;> omega
          have hj_succ : (j_nat + 1) % us.length = i.val := by
            dsimp only [j_nat]
            split_ifs with hi0
            · have h1 : us.length - 1 + 1 = us.length := by omega
              rw [h1, Nat.mod_self, hi0]
            · have h1 : i.val - 1 + 1 = i.val := by omega
              rw [h1, Nat.mod_eq_of_lt i.isLt]
          have hlk_in : (us[j_nat]'hj_lt, e₀.2) ∈ annLinkArrows L v := by
            rw [hPerm_cyc.mem_iff, List.mem_map]
            refine ⟨⟨j_nat, hj_lt⟩, List.mem_finRange _, ?_⟩
            ext1
            · rfl
            · dsimp only
              trans us[i.val]'i.isLt
              · congr 1
              · exact hx_eq
          have hrev : (e₀.2, v) ∈ annDirEdges L :=
            (hDirIn_iff v e₀.2).mpr ⟨us[j_nat]'hj_lt, hlk_in⟩
          rw [hve1] at hrev
          exact he₀_rev_not hrev
        · have hdir : (e₀.1, v) ∈ annDirEdges L := by rwa [hve2]
          obtain ⟨z, hlk⟩ := (hDirIn_iff v e₀.1).mp hdir
          rw [hPerm_cyc.mem_iff, List.mem_map] at hlk
          rcases hlk with ⟨j, _, hj_eq⟩
          let i_nat : ℕ := (j.val + 1) % us.length
          have hi_lt : i_nat < us.length := Nat.mod_lt _ hk_pos
          have hx_eq : us[i_nat]'hi_lt = e₀.1 := (Prod.mk.inj hj_eq).2
          have hlk_out : (e₀.1, us[(i_nat + 1) % us.length]'(Nat.mod_lt _ hk_pos)) ∈
              annLinkArrows L v := by
            rw [hPerm_cyc.mem_iff, List.mem_map]
            refine ⟨⟨i_nat, hi_lt⟩, List.mem_finRange _, ?_⟩
            ext1
            · exact hx_eq
            · rfl
          have hrev : (v, e₀.1) ∈ annDirEdges L :=
            (hDirOut_iff v e₀.1).mpr ⟨_, hlk_out⟩
          rw [hve2] at hrev
          exact he₀_rev_not hrev
      · have hOut_idx : ∀ x : R3, (v, x) ∈ annDirEdges L ↔
            ∃ (i : ℕ) (hi : i < us.length - 1),
              x = us[i]'(Nat.lt_of_lt_of_le hi (Nat.sub_le _ _)) := by
          intro x
          rw [hDirOut_iff]
          constructor
          · rintro ⟨y, hlk⟩
            rw [hPerm_lk.mem_iff, List.mem_map] at hlk
            rcases hlk with ⟨i, _, hi_eq⟩
            exact ⟨i.val, i.isLt, (Prod.mk.inj hi_eq).1.symm⟩
          · rintro ⟨i, hi, rfl⟩
            refine ⟨us[i + 1]'(by omega), ?_⟩
            rw [hPerm_lk.mem_iff, List.mem_map]
            exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
        have hIn_idx : ∀ x : R3, (x, v) ∈ annDirEdges L ↔
            ∃ (j : ℕ) (hj : j < us.length - 1),
              x = us[j + 1]'(by omega) := by
          intro x
          rw [hDirIn_iff]
          constructor
          · rintro ⟨z, hlk⟩
            rw [hPerm_lk.mem_iff, List.mem_map] at hlk
            rcases hlk with ⟨j, _, hj_eq⟩
            exact ⟨j.val, j.isLt, (Prod.mk.inj hj_eq).2.symm⟩
          · rintro ⟨j, hj, rfl⟩
            refine ⟨us[j]'(by omega), ?_⟩
            rw [hPerm_lk.mem_iff, List.mem_map]
            exact ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
        have hNotEin : ∀ e ∈ E_in, e.1 ≠ v ∧ e.2 ≠ v := by
          intro e he
          obtain ⟨h1, h2⟩ := hEin e he
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [h, hv_ra] at h1; linarith
          · rw [h, hv_ra] at h2; linarith
        have hBdryEa_iff : ∀ e : R3 × R3, (e.1 = v ∨ e.2 = v) →
            (e ∈ E_a ↔ e ∈ annBdryEdges L) := by
          intro e hev
          constructor
          · intro he; exact hPerm.symm.subset (List.mem_append_right _ he)
          · intro hb
            rcases List.mem_append.mp (hPerm.subset hb) with hin | ha
            · exfalso
              rcases hev with hv1 | hv2
              · exact (hNotEin e hin).1 hv1
              · exact (hNotEin e hin).2 hv2
            · exact ha
        refine ⟨us, hk2, hus_nd, hv_not_us, hPerm_lk, ?_, ?_⟩
        · intro h0 x
          rw [hBdryEa_iff (v, x) (Or.inl rfl), hBdry_iff, hOut_idx, hIn_idx]
          constructor
          · rintro ⟨⟨i, hi, rfl⟩, hnot⟩
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · rfl
            · exfalso
              refine hnot ⟨i - 1, by omega, ?_⟩
              have hidx : i - 1 + 1 = i := by omega
              simp only [hidx]
          · rintro rfl
            refine ⟨⟨0, by omega, rfl⟩, ?_⟩
            rintro ⟨j, hj, heq⟩
            have hidx := (hus_nd.getElem_inj_iff (i := 0) (hi := h0)
              (j := j + 1) (hj := by omega)).mp heq
            omega
        · intro hlast x
          rw [hBdryEa_iff (x, v) (Or.inr rfl), hBdry_iff, hIn_idx, hOut_idx]
          constructor
          · rintro ⟨⟨j, hj, rfl⟩, hnot⟩
            by_cases hjeq : j + 1 = us.length - 1
            · congr 1
            · exfalso
              exact hnot ⟨j + 1, by omega, rfl⟩
          · rintro rfl
            refine ⟨⟨us.length - 2, by omega, by congr 1; omega⟩, ?_⟩
            rintro ⟨i, hi, heq⟩
            have hidx := (hus_nd.getElem_inj_iff (i := us.length - 1) (hi := hlast)
              (j := i) (hj := by omega)).mp heq
            omega
    have hDeg11 : ∀ v : R3, (∃ e ∈ E_a, v = e.1 ∨ v = e.2) →
        ∃ w_out w_in : R3,
          w_out ≠ v ∧ w_in ≠ v ∧ w_out ≠ w_in ∧
          (∀ x : R3, (v, x) ∈ E_a ↔ x = w_out) ∧
          (∀ x : R3, (x, v) ∈ E_a ↔ x = w_in) := by
      intro v hv
      obtain ⟨us, hk2, hus_nd, hv_not, _, hout, hin⟩ := hOpenFanAtEa v hv
      have h0 : 0 < us.length := by omega
      have hlast : us.length - 1 < us.length := by omega
      refine ⟨us[0]'h0, us[us.length - 1]'hlast, ?_, ?_, ?_, hout h0, hin hlast⟩
      · intro h; exact hv_not (h ▸ List.getElem_mem h0)
      · intro h; exact hv_not (h ▸ List.getElem_mem hlast)
      · intro h
        have hidx := (hus_nd.getElem_inj_iff (i := 0) (hi := h0)
          (j := us.length - 1) (hj := hlast)).mp h
        omega
    obtain ⟨v₀, hv₀_vert, hv₀_east⟩ := hEast
    let V_E : Finset R3 := (annSurfVerts L).toFinset.filter (fun v => (ϕ v).1 = r_a)
    have hVE_ne : V_E.Nonempty :=
      ⟨v₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv₀_vert, hv₀_east⟩⟩
    obtain ⟨v_star, hv_star_mem, hv_star_min⟩ := Finset.exists_min_image V_E (fun v => (ϕ v).2) hVE_ne
    obtain ⟨hv_star_toFin, hv_star_x⟩ := Finset.mem_filter.mp hv_star_mem
    have hv_star_vert : v_star ∈ annSurfVerts L := List.mem_toFinset.mp hv_star_toFin
    have hv_star_carr : v_star ∈ annSurfCarrier L := hVert_carr v_star hv_star_vert
    have hv_star_max : max (|(ϕ v_star).1|) (|(ϕ v_star).2|) = r_a := by
      have hhi := (hBounds v_star hv_star_carr).2
      have h1 : |(ϕ v_star).1| = r_a := by rw [hv_star_x, abs_of_pos hra_pos]
      exact le_antisymm hhi (h1 ▸ le_max_left _ _)
    obtain ⟨hz_star_lo, hz_star_hi⟩ :=
      abs_le.mp (hv_star_max ▸ le_max_right (|(ϕ v_star).1|) (|(ϕ v_star).2|))
    have hv_star_on_Ea : ∃ e₀ ∈ E_a, v_star = e₀.1 ∨ v_star = e₀.2 := by
      have hp_mem : ϕ v_star ∈ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r_a} := hv_star_max
      rw [hCov, Set.mem_iUnion₂] at hp_mem
      rcases hp_mem with ⟨e₀, he₀, y, hy_seg, hy_eq⟩
      have hy_eq_v : y = v_star := hInj (hSegSub e₀ he₀ hy_seg) hv_star_carr hy_eq
      rw [hy_eq_v] at hy_seg
      obtain ⟨t_star, ht_star, hv_tstar⟩ := (hVert_iff v_star).mp hv_star_vert
      have he₀_bdry : e₀ ∈ annBdryEdges L := hPerm.symm.subset (List.mem_append_right _ he₀)
      obtain ⟨t₀, ht₀, he1_t₀, he2_t₀, hseg_t₀⟩ := hDir_info e₀ ((hBdry_iff e₀).mp he₀_bdry).1
      have hv_inter : v_star ∈ annTriSet t_star ∩ annTriSet t₀ :=
        ⟨subset_convexHull ℝ _ hv_tstar, hseg_t₀ hy_seg⟩
      rw [hConf t_star ht_star t₀ ht₀] at hv_inter
      have hv_in_cap := hVertInX t_star ht_star _ Set.inter_subset_left v_star hv_tstar hv_inter
      have hv_t₀ : v_star ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := hv_in_cap.2
      have hX'_sub : ({e₀.1, e₀.2} : Set R3) ⊆ {t₀.1, t₀.2.1, t₀.2.2} := by
        intro x hx
        rcases hx with rfl | rfl
        · exact he1_t₀
        · exact he2_t₀
      rw [← convexHull_pair] at hy_seg
      have hv_in_e₀ := hVertInX t₀ ht₀ _ hX'_sub v_star hv_t₀ hy_seg
      exact ⟨e₀, he₀, hv_in_e₀⟩
    obtain ⟨us, hk2, hus_nd, hv_not_us, hPerm_lk, hout_iff, hin_iff⟩ :=
      hOpenFanAtEa v_star hv_star_on_Ea
    have h0 : 0 < us.length := by omega
    have hlast : us.length - 1 < us.length := by omega
    let w_out : R3 := us[0]'h0
    let w_in : R3 := us[us.length - 1]'hlast
    have hw_out_Ea : (v_star, w_out) ∈ E_a := (hout_iff h0 w_out).mpr rfl
    have hw_in_Ea : (w_in, v_star) ∈ E_a := (hin_iff hlast w_in).mpr rfl
    have hLk_mem : ∀ (j : ℕ) (hj : j < us.length - 1),
        (us[j]'(by omega), us[j + 1]'(by omega)) ∈ annLinkArrows L v_star := by
      intro j hj
      rw [hPerm_lk.mem_iff, List.mem_map]
      exact ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
    have hus_vert : ∀ (m : ℕ) (hm : m < us.length), us[m]'hm ∈ annSurfVerts L := by
      intro m hm
      by_cases hlt : m < us.length - 1
      · exact (hLink_props v_star _ _ (hLk_mem m hlt)).1
      · have hm_eq : m = us.length - 1 := by omega
        have hlk := hLk_mem (us.length - 2) (by omega)
        have hy_vert := (hLink_props v_star _ _ hlk).2.1
        convert hy_vert using 2
        omega
    have hus_east_strict : ∀ (m : ℕ) (hm : m < us.length),
        (ϕ (us[m]'hm)).1 ≤ r_a ∧
        ((ϕ (us[m]'hm)).1 = r_a → (ϕ v_star).2 < (ϕ (us[m]'hm)).2) := by
      intro m hm
      let x := us[m]'hm
      have hx_vert : x ∈ annSurfVerts L := hus_vert m hm
      have hx_carr : x ∈ annSurfCarrier L := hVert_carr x hx_vert
      have hx_ne : x ≠ v_star := fun h => hv_not_us (h ▸ List.getElem_mem hm)
      have hϕ_ne : ϕ x ≠ ϕ v_star := fun h => hx_ne (hInj hx_carr hv_star_carr h)
      have h1_le : (ϕ x).1 ≤ r_a :=
        le_trans (le_abs_self _) (le_trans (le_max_left _ _) (hBounds x hx_carr).2)
      refine ⟨h1_le, fun hx_eq => ?_⟩
      have hx_VE : x ∈ V_E :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx_vert, hx_eq⟩
      have h2_le : (ϕ v_star).2 ≤ (ϕ x).2 := hv_star_min x hx_VE
      refine lt_of_le_of_ne h2_le (fun h2_eq => hϕ_ne ?_)
      ext <;> [exact hx_eq.trans hv_star_x.symm; exact h2_eq.symm]
    have hus_succ_lt : ∀ (j : ℕ) (hj : j < us.length - 1),
        (ϕ (us[j + 1]'(by omega))).1 < r_a := by
      intro j hj
      obtain ⟨h1_le_succ, hstrict_succ⟩ := hus_east_strict (j + 1) (by omega)
      obtain ⟨h1_le_j, _⟩ := hus_east_strict j (by omega)
      rcases lt_or_eq_of_le h1_le_succ with hlt | heq
      · exact hlt
      · exfalso
        have hz_gt := hstrict_succ heq
        have hdet := (hLink_props v_star _ _ (hLk_mem j hj)).2.2
        rw [hv_star_x, heq] at hdet
        nlinarith
    have hw_in_lt : (ϕ w_in).1 < r_a := by
      have hidx : us.length - 2 + 1 = us.length - 1 := by omega
      have hlt := hus_succ_lt (us.length - 2) (by omega)
      dsimp only [w_in]
      simpa only [hidx] using hlt
    refine ⟨hSegSub, hDeg11, v_star, w_out, w_in, hw_out_Ea, hw_in_Ea, hv_star_x,
      hz_star_lo, hz_star_hi, hw_in_lt, ?_⟩
    obtain ⟨hw_out_le, hw_out_strict⟩ := hus_east_strict 0 h0
    rcases eq_or_lt_of_le hw_out_le with hw_out_eq | hw_out_lt
    · exact Or.inl ⟨hw_out_eq, hw_out_strict hw_out_eq⟩
    · right
      refine ⟨hw_out_lt, ?_⟩
      have hus_all_lt : ∀ (m : ℕ) (hm : m < us.length), (ϕ (us[m]'hm)).1 < r_a := by
        intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact hw_out_lt
        · have hidx : m - 1 + 1 = m := by omega
          have hlt := hus_succ_lt (m - 1) (by omega)
          simpa only [hidx] using hlt
      have hChain : ∀ (n : ℕ), 1 ≤ n → ∀ (hn : n < us.length),
          ((ϕ (us[n]'hn)).2 - (ϕ v_star).2) * (r_a - (ϕ (us[0]'h0)).1) <
            ((ϕ (us[0]'h0)).2 - (ϕ v_star).2) * (r_a - (ϕ (us[n]'hn)).1) := by
        intro n hn1
        induction n with
        | zero => omega
        | succ m ih =>
          intro hm1
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · have hdet := (hLink_props v_star _ _ (hLk_mem 0 (by omega))).2.2
            rw [hv_star_x] at hdet
            linarith
          · have hprev := ih hm_pos (by omega)
            have hstep := (hLink_props v_star _ _ (hLk_mem m (by omega))).2.2
            rw [hv_star_x] at hstep
            have hu0 : (0 : ℝ) < r_a - (ϕ (us[0]'h0)).1 := sub_pos.mpr hw_out_lt
            have hum : (0 : ℝ) < r_a - (ϕ (us[m]'(by omega))).1 :=
              sub_pos.mpr (hus_all_lt m (by omega))
            have hum1 : (0 : ℝ) < r_a - (ϕ (us[m + 1]'hm1)).1 :=
              sub_pos.mpr (hus_all_lt (m + 1) hm1)
            have hmul1 :
                ((ϕ (us[m]'(by omega))).2 - (ϕ v_star).2) * (r_a - (ϕ (us[0]'h0)).1) *
                  (r_a - (ϕ (us[m + 1]'hm1)).1) <
                ((ϕ (us[0]'h0)).2 - (ϕ v_star).2) * (r_a - (ϕ (us[m]'(by omega))).1) *
                  (r_a - (ϕ (us[m + 1]'hm1)).1) :=
              mul_lt_mul_of_pos_right hprev hum1
            have hstep' :
                ((ϕ (us[m + 1]'hm1)).2 - (ϕ v_star).2) * (r_a - (ϕ (us[m]'(by omega))).1) <
                ((ϕ (us[m]'(by omega))).2 - (ϕ v_star).2) * (r_a - (ϕ (us[m + 1]'hm1)).1) := by
              linarith
            have hmul2 :
                ((ϕ (us[m + 1]'hm1)).2 - (ϕ v_star).2) * (r_a - (ϕ (us[m]'(by omega))).1) *
                  (r_a - (ϕ (us[0]'h0)).1) <
                ((ϕ (us[m]'(by omega))).2 - (ϕ v_star).2) * (r_a - (ϕ (us[m + 1]'hm1)).1) *
                  (r_a - (ϕ (us[0]'h0)).1) :=
              mul_lt_mul_of_pos_right hstep' hu0
            have hcomb :
                (((ϕ (us[m + 1]'hm1)).2 - (ϕ v_star).2) * (r_a - (ϕ (us[0]'h0)).1)) *
                  (r_a - (ϕ (us[m]'(by omega))).1) <
                (((ϕ (us[0]'h0)).2 - (ϕ v_star).2) * (r_a - (ϕ (us[m + 1]'hm1)).1)) *
                  (r_a - (ϕ (us[m]'(by omega))).1) := by
              linarith
            exact lt_of_mul_lt_mul_right hcomb (le_of_lt hum)
      exact hChain (us.length - 1) (by omega) hlast

  clear hOri hBounds hDet _hEa_ne hPerm hEin hEast E_in
  obtain ⟨hPreconn_Ca, hTau_inj, hShift_basic, hShift_flip, hDichot, hEastSlope⟩ := hPerim
  obtain ⟨hSegSub, hDeg11, v_star, w_out, w_in, hw_out_Ea, hw_in_Ea, hv_star_x,
    hz_star_lo, hz_star_hi, hw_in_lt, hEastCond⟩ := hComb

  let segPt : R3 × R3 → ℝ → R3 := fun e t => (1 - t) • e.1 + t • e.2
  let γ_e : R3 × R3 → ℝ → ℝ × ℝ := fun e t => ϕ (segPt e t)
  let f_ccw_e : R3 × R3 → ℝ → ℝ := fun e t => if t = 0 then 0 else τ_shift (γ_e e 0) (γ_e e t)
  let f_cw_e : R3 × R3 → ℝ → ℝ := fun e t => if t = 0 then 8 * r_a else τ_shift (γ_e e 0) (γ_e e t)
  let IsCCW : R3 × R3 → Prop := fun e =>
    ContinuousOn (f_ccw_e e) (Set.Icc (0 : ℝ) 1) ∧
    StrictMonoOn (f_ccw_e e) (Set.Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) (τ_shift (γ_e e 0) (γ_e e 1)),
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, τ_shift (γ_e e 0) (γ_e e t) = s
  let IsCW : R3 × R3 → Prop := fun e =>
    ContinuousOn (f_cw_e e) (Set.Icc (0 : ℝ) 1) ∧
    StrictAntiOn (f_cw_e e) (Set.Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Set.Ioo (τ_shift (γ_e e 0) (γ_e e 1)) (8 * r_a),
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, τ_shift (γ_e e 0) (γ_e e t) = s

  have hSegPt_mem : ∀ (e : R3 × R3) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      segPt e t ∈ segment ℝ e.1 e.2 := by
    intro e t ht
    rw [segment_eq_image ℝ]
    exact ⟨t, ht, rfl⟩
  have hOpenSegPt_mem : ∀ (e : R3 × R3) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      segPt e t ∈ openSegment ℝ e.1 e.2 := by
    intro e t ht
    rw [openSegment_eq_image ℝ]
    exact ⟨t, ht, rfl⟩
  have hSegPt_0 : ∀ e : R3 × R3, segPt e 0 = e.1 := fun e => by simp [segPt]
  have hSegPt_1 : ∀ e : R3 × R3, segPt e 1 = e.2 := fun e => by simp [segPt]
  have hγ_0 : ∀ e : R3 × R3, γ_e e 0 = ϕ e.1 := fun e => by simp [γ_e, segPt]
  have hγ_1 : ∀ e : R3 × R3, γ_e e 1 = ϕ e.2 := fun e => by simp [γ_e, segPt]
  have hCont_segPt : ∀ e : R3 × R3, Continuous (segPt e) :=
    fun _ => ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hCont_γ : ∀ e ∈ E_a, ContinuousOn (γ_e e) (Set.Icc (0 : ℝ) 1) :=
    fun e he => hCont.comp (hCont_segPt e).continuousOn
      (fun _ ht => hSegSub e he (hSegPt_mem e ht))
  have hInj_segPt : ∀ e ∈ E_a, Function.Injective (segPt e) := by
    intro e he t₁ t₂ heq
    have hsub : (t₁ - t₂) • (e.2 - e.1) = 0 := by
      calc (t₁ - t₂) • (e.2 - e.1) = segPt e t₁ - segPt e t₂ := by dsimp [segPt]; module
        _ = 0 := sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exfalso; exact (hEa e he).1.symm (sub_eq_zero.mp h0)
  have hInj_γ : ∀ e ∈ E_a, Set.InjOn (γ_e e) (Set.Icc (0 : ℝ) 1) := by
    intro e he t₁ ht₁ t₂ ht₂ heq
    have hs_eq : segPt e t₁ = segPt e t₂ :=
      hInj (hSegSub e he (hSegPt_mem e ht₁)) (hSegSub e he (hSegPt_mem e ht₂)) heq
    exact hInj_segPt e he hs_eq
  have hMem_γ : ∀ e ∈ E_a, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_e e t ∈ C_a :=
    fun e he _ ht => (hEa e he).2 _ (hSegPt_mem e ht)
  have hEdgeDichot : ∀ e ∈ E_a, IsCCW e ∨ IsCW e :=
    fun e he => hDichot (γ_e e) (hCont_γ e he) (hInj_γ e he) (hMem_γ e he)
  have hNotBoth : ∀ e ∈ E_a, IsCCW e → IsCW e → False := by
    intro e _ ⟨_, hMono, _⟩ ⟨_, hAnti, _⟩
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hlt1 := hMono hhalf hone (by norm_num)
    have hlt2 := hAnti hhalf hone (by norm_num)
    dsimp only [f_ccw_e, f_cw_e] at hlt1 hlt2
    rw [if_neg (by norm_num : (1 / 2 : ℝ) ≠ 0), if_neg one_ne_zero] at hlt1 hlt2
    linarith

  
  have hAllCCW : ∀ e ∈ E_a, IsCCW e := by
    have hv_star_pair : ϕ v_star = (r_a, (ϕ v_star).2) := Prod.ext hv_star_x rfl
    have hv_star_Ca : ϕ v_star ∈ C_a :=
      (hEa (v_star, w_out) hw_out_Ea).2 v_star (left_mem_segment ℝ v_star w_out)
    have hw_out_Ca : ϕ w_out ∈ C_a :=
      (hEa (v_star, w_out) hw_out_Ea).2 w_out (right_mem_segment ℝ v_star w_out)
    have hw_in_Ca : ϕ w_in ∈ C_a :=
      (hEa (w_in, v_star) hw_in_Ea).2 w_in (left_mem_segment ℝ w_in v_star)
    have hv_out_ne : v_star ≠ w_out := (hEa (v_star, w_out) hw_out_Ea).1
    have hw_in_ne : w_in ≠ v_star := (hEa (w_in, v_star) hw_in_Ea).1
    have hϕ_out_ne : ϕ w_out ≠ (r_a, (ϕ v_star).2) := by
      rw [← hv_star_pair]
      intro heq
      exact hv_out_ne.symm (hInj
        (hSegSub (v_star, w_out) hw_out_Ea (right_mem_segment ℝ v_star w_out))
        (hSegSub (v_star, w_out) hw_out_Ea (left_mem_segment ℝ v_star w_out)) heq)
    have hϕ_in_ne : ϕ w_in ≠ ϕ v_star := by
      intro heq
      exact hw_in_ne (hInj
        (hSegSub (w_in, v_star) hw_in_Ea (left_mem_segment ℝ w_in v_star))
        (hSegSub (w_in, v_star) hw_in_Ea (right_mem_segment ℝ w_in v_star)) heq)
    have hTau_lt_anchor : τ_shift (ϕ v_star) (ϕ w_out) < τ_shift (ϕ v_star) (ϕ w_in) := by
      rw [hv_star_pair]
      exact hEastSlope (ϕ v_star).2 hz_star_lo hz_star_hi
        (ϕ w_out) hw_out_Ca (ϕ w_in) hw_in_Ca hϕ_out_ne hw_in_lt hEastCond
    have hAnchorCCW : IsCCW (v_star, w_out) := by
      rcases hEdgeDichot (v_star, w_out) hw_out_Ea with hccw | hcw
      · exact hccw
      · exfalso
        rcases hcw with ⟨_, _, hSurj⟩
        rw [hγ_0, hγ_1] at hSurj
        have hs_hi : τ_shift (ϕ v_star) (ϕ w_in) < 8 * r_a :=
          ((hShift_basic (ϕ v_star) hv_star_Ca).1 (ϕ w_in) hw_in_Ca hϕ_in_ne).2
        obtain ⟨t, ht_Ioo, hτ_eq⟩ :=
          hSurj (τ_shift (ϕ v_star) (ϕ w_in)) ⟨hTau_lt_anchor, hs_hi⟩
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht_Ioo.1, le_of_lt ht_Ioo.2⟩
        have hγt_ne : γ_e (v_star, w_out) t ≠ ϕ v_star := by
          rw [← hγ_0 (v_star, w_out)]
          intro heq
          have := hInj_γ (v_star, w_out) hw_out_Ea ht_Icc ⟨le_rfl, zero_le_one⟩ heq
          linarith [ht_Ioo.1]
        have hγt_eq : γ_e (v_star, w_out) t = ϕ w_in :=
          (hShift_basic (ϕ v_star) hv_star_Ca).2
            ⟨hMem_γ (v_star, w_out) hw_out_Ea t ht_Icc, hγt_ne⟩
            ⟨hw_in_Ca, hϕ_in_ne⟩ hτ_eq
        have he_ne : (v_star, w_out) ≠ (w_in, v_star) :=
          fun h => hw_in_ne.symm (Prod.mk.inj h).1
        have hmem1 : ϕ w_in ∈ ϕ '' openSegment ℝ v_star w_out :=
          ⟨segPt (v_star, w_out) t, hOpenSegPt_mem (v_star, w_out) ht_Ioo, hγt_eq⟩
        have hmem2 : ϕ w_in ∈ ϕ '' segment ℝ w_in v_star :=
          ⟨w_in, left_mem_segment ℝ w_in v_star, rfl⟩
        exact Set.disjoint_left.mp
          (hDisj (v_star, w_out) hw_out_Ea (w_in, v_star) hw_in_Ea he_ne) hmem1 hmem2
    have hAdjDisj : ∀ e₁ ∈ E_a, ∀ e₂ ∈ E_a, IsCCW e₁ → IsCW e₂ →
        ∀ p : ℝ × ℝ, p ∈ ϕ '' segment ℝ e₁.1 e₁.2 → p ∈ ϕ '' segment ℝ e₂.1 e₂.2 → False := by
      intro e₁ he₁ e₂ he₂ hccw₁ hcw₂ p ⟨y₁, hy₁, hp₁⟩ ⟨y₂, hy₂, hp₂⟩
      have hne12 : e₁ ≠ e₂ := fun h => hNotBoth e₁ he₁ hccw₁ (h ▸ hcw₂)
      have hy₁_not_open : y₁ ∉ openSegment ℝ e₁.1 e₁.2 := by
        intro ho
        exact Set.disjoint_left.mp (hDisj e₁ he₁ e₂ he₂ hne12)
          ⟨y₁, ho, hp₁⟩ ⟨y₂, hy₂, hp₂.trans hp₁.symm ▸ hp₁⟩
      have hy₂_not_open : y₂ ∉ openSegment ℝ e₂.1 e₂.2 := by
        intro ho
        exact Set.disjoint_left.mp (hDisj e₂ he₂ e₁ he₁ hne12.symm)
          ⟨y₂, ho, hp₂⟩ ⟨y₁, hy₁, hp₁⟩
      have hy₁_end : y₁ = e₁.1 ∨ y₁ = e₁.2 := by
        rw [← insert_endpoints_openSegment ℝ e₁.1 e₁.2] at hy₁
        rcases hy₁ with rfl | rfl | ho
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hy₁_not_open ho).elim
      have hy₂_end : y₂ = e₂.1 ∨ y₂ = e₂.2 := by
        rw [← insert_endpoints_openSegment ℝ e₂.1 e₂.2] at hy₂
        rcases hy₂ with rfl | rfl | ho
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hy₂_not_open ho).elim
      have hy_eq : y₂ = y₁ :=
        hInj (hSegSub e₂ he₂ hy₂) (hSegSub e₁ he₁ hy₁) (hp₂.trans hp₁.symm)
      subst y₂
      obtain ⟨u_out, u_in, _, _, hne_oi, hout_v, hin_v⟩ :=
        hDeg11 y₁ ⟨e₁, he₁, hy₁_end⟩
      rcases hy₁_end with h1L | h1R <;> rcases hy₂_end with h2L | h2R
      · have he1_pair : (y₁, e₁.2) ∈ E_a := h1L.symm ▸ he₁
        have he2_pair : (y₁, e₂.2) ∈ E_a := h2L.symm ▸ he₂
        have he12_eq : e₁.2 = e₂.2 :=
          ((hout_v e₁.2).mp he1_pair).trans ((hout_v e₂.2).mp he2_pair).symm
        exact hne12 (Prod.ext (h1L.symm.trans h2L) he12_eq)
      · have hv_Ca : ϕ y₁ ∈ C_a :=
          h1L.symm ▸ (hEa e₁ he₁).2 e₁.1 (left_mem_segment ℝ _ _)
        have hu1_Ca : ϕ e₁.2 ∈ C_a :=
          (hEa e₁ he₁).2 e₁.2 (right_mem_segment ℝ _ _)
        have hu2_Ca : ϕ e₂.1 ∈ C_a :=
          (hEa e₂ he₂).2 e₂.1 (left_mem_segment ℝ _ _)
        have hϕ1_ne : ϕ e₁.2 ≠ ϕ y₁ := fun h => by
          have := hInj (hSegSub e₁ he₁ (right_mem_segment ℝ _ _))
            (hSegSub e₁ he₁ (left_mem_segment ℝ _ _)) (h.trans (congrArg ϕ h1L))
          exact (hEa e₁ he₁).1 this.symm
        have hϕ2_ne : ϕ e₂.1 ≠ ϕ y₁ := fun h => by
          have := hInj (hSegSub e₂ he₂ (left_mem_segment ℝ _ _))
            (hSegSub e₂ he₂ (right_mem_segment ℝ _ _)) (h.trans (congrArg ϕ h2R))
          exact (hEa e₂ he₂).1 this
        have hϕ12_ne : ϕ e₁.2 ≠ ϕ e₂.1 := fun h => by
          have heq := hInj (hSegSub e₁ he₁ (right_mem_segment ℝ _ _))
            (hSegSub e₂ he₂ (left_mem_segment ℝ _ _)) h
          have he1_p : (y₁, e₁.2) ∈ E_a := h1L.symm ▸ he₁
          have he2_p : (e₂.1, y₁) ∈ E_a := h2R.symm ▸ he₂
          have ho := (hout_v e₁.2).mp he1_p
          have hi := (hin_v e₂.1).mp he2_p
          exact hne_oi (ho.symm.trans (heq.trans hi))
        let a : ℝ := τ_shift (ϕ y₁) (ϕ e₁.2)
        let c : ℝ := τ_shift (ϕ e₂.1) (ϕ y₁)
        let b : ℝ := τ_shift (ϕ y₁) (ϕ e₂.1)
        obtain ⟨ha_lo, _⟩ := (hShift_basic (ϕ y₁) hv_Ca).1 (ϕ e₁.2) hu1_Ca hϕ1_ne
        obtain ⟨hb_lo, _⟩ := (hShift_basic (ϕ y₁) hv_Ca).1 (ϕ e₂.1) hu2_Ca hϕ2_ne
        have hbc_eq : b = 8 * r_a - c :=
          (hShift_flip (ϕ y₁) hv_Ca (ϕ e₂.1) hu2_Ca hϕ2_ne.symm (ϕ e₁.2) hu1_Ca
            hϕ1_ne hϕ12_ne).1
        let s₀ : ℝ := min a b / 2
        have hs₀_pos : 0 < s₀ := by dsimp [s₀]; exact half_pos (lt_min ha_lo hb_lo)
        have hs₀_lt_a : s₀ < a := lt_of_lt_of_le (half_lt_self (lt_min ha_lo hb_lo)) (min_le_left _ _)
        have hs₀_lt_b : s₀ < b := lt_of_lt_of_le (half_lt_self (lt_min ha_lo hb_lo)) (min_le_right _ _)
        obtain ⟨_, _, hSurj₁⟩ := hccw₁
        obtain ⟨_, _, hSurj₂⟩ := hcw₂
        rw [hγ_0, hγ_1, ← h1L] at hSurj₁
        rw [hγ_0, hγ_1, ← h2R] at hSurj₂
        obtain ⟨t₁, ht₁_Ioo, ht₁_eq⟩ := hSurj₁ s₀ (show 0 < s₀ ∧ s₀ < a from ⟨hs₀_pos, hs₀_lt_a⟩)
        obtain ⟨t₂, ht₂_Ioo, ht₂_eq⟩ := hSurj₂ (c + s₀)
          (show c < c + s₀ ∧ c + s₀ < 8 * r_a from ⟨by linarith, by linarith⟩)
        have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₁_Ioo.1, le_of_lt ht₁_Ioo.2⟩
        have ht₂_Icc : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₂_Ioo.1, le_of_lt ht₂_Ioo.2⟩
        have hq₁_ne_v : γ_e e₁ t₁ ≠ ϕ y₁ := by
          rw [h1L, ← hγ_0 e₁]; intro h
          have := hInj_γ e₁ he₁ ht₁_Icc ⟨le_rfl, zero_le_one⟩ h; linarith [ht₁_Ioo.1]
        have hq₂_ne_v : γ_e e₂ t₂ ≠ ϕ y₁ := by
          rw [h2R, ← hγ_1 e₂]; intro h
          have := hInj_γ e₂ he₂ ht₂_Icc ⟨zero_le_one, le_rfl⟩ h; linarith [ht₂_Ioo.2]
        have hq₂_ne_u2 : γ_e e₂ t₂ ≠ ϕ e₂.1 := by
          rw [← hγ_0 e₂]; intro h
          have := hInj_γ e₂ he₂ ht₂_Icc ⟨le_rfl, zero_le_one⟩ h; linarith [ht₂_Ioo.1]
        have hflip₂ := (hShift_flip (ϕ y₁) hv_Ca (ϕ e₂.1) hu2_Ca hϕ2_ne.symm
          (γ_e e₂ t₂) (hMem_γ e₂ he₂ t₂ ht₂_Icc) hq₂_ne_v hq₂_ne_u2).2.2
          (show c < τ_shift (ϕ e₂.1) (γ_e e₂ t₂) by linarith)
        have hτ₂_v : τ_shift (ϕ y₁) (γ_e e₂ t₂) = s₀ := by
          dsimp [c] at hflip₂ ht₂_eq; linarith
        have hγ_eq : γ_e e₁ t₁ = γ_e e₂ t₂ :=
          (hShift_basic (ϕ y₁) hv_Ca).2
            ⟨hMem_γ e₁ he₁ t₁ ht₁_Icc, hq₁_ne_v⟩
            ⟨hMem_γ e₂ he₂ t₂ ht₂_Icc, hq₂_ne_v⟩
            (ht₁_eq.trans hτ₂_v.symm)
        exact Set.disjoint_left.mp (hDisj e₁ he₁ e₂ he₂ hne12)
          ⟨segPt e₁ t₁, hOpenSegPt_mem e₁ ht₁_Ioo, rfl⟩
          ⟨segPt e₂ t₂, hSegPt_mem e₂ ht₂_Icc, hγ_eq.symm⟩
      · have hv_Ca : ϕ y₁ ∈ C_a :=
          h1R.symm ▸ (hEa e₁ he₁).2 e₁.2 (right_mem_segment ℝ _ _)
        have hu1_Ca : ϕ e₁.1 ∈ C_a :=
          (hEa e₁ he₁).2 e₁.1 (left_mem_segment ℝ _ _)
        have hu2_Ca : ϕ e₂.2 ∈ C_a :=
          (hEa e₂ he₂).2 e₂.2 (right_mem_segment ℝ _ _)
        have hϕ1_ne : ϕ e₁.1 ≠ ϕ y₁ := fun h => by
          have := hInj (hSegSub e₁ he₁ (left_mem_segment ℝ _ _))
            (hSegSub e₁ he₁ (right_mem_segment ℝ _ _)) (h.trans (congrArg ϕ h1R))
          exact (hEa e₁ he₁).1 this
        have hϕ2_ne : ϕ e₂.2 ≠ ϕ y₁ := fun h => by
          have := hInj (hSegSub e₂ he₂ (right_mem_segment ℝ _ _))
            (hSegSub e₂ he₂ (left_mem_segment ℝ _ _)) (h.trans (congrArg ϕ h2L))
          exact (hEa e₂ he₂).1 this.symm
        have hϕ12_ne : ϕ e₁.1 ≠ ϕ e₂.2 := fun h => by
          have heq := hInj (hSegSub e₁ he₁ (left_mem_segment ℝ _ _))
            (hSegSub e₂ he₂ (right_mem_segment ℝ _ _)) h
          have he1_p : (e₁.1, y₁) ∈ E_a := h1R.symm ▸ he₁
          have he2_p : (y₁, e₂.2) ∈ E_a := h2L.symm ▸ he₂
          have hi := (hin_v e₁.1).mp he1_p
          have ho := (hout_v e₂.2).mp he2_p
          exact hne_oi (ho.symm.trans (heq.symm.trans hi))
        let c : ℝ := τ_shift (ϕ e₁.1) (ϕ y₁)
        let a : ℝ := τ_shift (ϕ y₁) (ϕ e₁.1)
        let b : ℝ := τ_shift (ϕ y₁) (ϕ e₂.2)
        obtain ⟨_, ha_hi⟩ := (hShift_basic (ϕ y₁) hv_Ca).1 (ϕ e₁.1) hu1_Ca hϕ1_ne
        obtain ⟨_, hb_hi⟩ := (hShift_basic (ϕ y₁) hv_Ca).1 (ϕ e₂.2) hu2_Ca hϕ2_ne
        have hac_eq : a = 8 * r_a - c :=
          (hShift_flip (ϕ y₁) hv_Ca (ϕ e₁.1) hu1_Ca hϕ1_ne.symm (ϕ e₂.2) hu2_Ca
            hϕ2_ne hϕ12_ne.symm).1
        let s₀ : ℝ := (max a b + 8 * r_a) / 2
        have hmax_lt : max a b < 8 * r_a := max_lt ha_hi hb_hi
        have ha_lt_s₀ : a < s₀ := by dsimp [s₀]; linarith [le_max_left a b]
        have hb_lt_s₀ : b < s₀ := by dsimp [s₀]; linarith [le_max_right a b]
        have hs₀_lt_8 : s₀ < 8 * r_a := by dsimp [s₀]; linarith
        obtain ⟨_, _, hSurj₁⟩ := hccw₁
        obtain ⟨_, _, hSurj₂⟩ := hcw₂
        rw [hγ_0, hγ_1, ← h1R] at hSurj₁
        rw [hγ_0, hγ_1, ← h2L] at hSurj₂
        obtain ⟨t₁, ht₁_Ioo, ht₁_eq⟩ := hSurj₁ (s₀ - a)
          (show 0 < s₀ - a ∧ s₀ - a < c from ⟨by linarith, by linarith⟩)
        obtain ⟨t₂, ht₂_Ioo, ht₂_eq⟩ := hSurj₂ s₀
          (show b < s₀ ∧ s₀ < 8 * r_a from ⟨hb_lt_s₀, hs₀_lt_8⟩)
        have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₁_Ioo.1, le_of_lt ht₁_Ioo.2⟩
        have ht₂_Icc : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₂_Ioo.1, le_of_lt ht₂_Ioo.2⟩
        have hq₁_ne_v : γ_e e₁ t₁ ≠ ϕ y₁ := by
          rw [h1R, ← hγ_1 e₁]; intro h
          have := hInj_γ e₁ he₁ ht₁_Icc ⟨zero_le_one, le_rfl⟩ h; linarith [ht₁_Ioo.2]
        have hq₁_ne_u1 : γ_e e₁ t₁ ≠ ϕ e₁.1 := by
          rw [← hγ_0 e₁]; intro h
          have := hInj_γ e₁ he₁ ht₁_Icc ⟨le_rfl, zero_le_one⟩ h; linarith [ht₁_Ioo.1]
        have hq₂_ne_v : γ_e e₂ t₂ ≠ ϕ y₁ := by
          rw [h2L, ← hγ_0 e₂]; intro h
          have := hInj_γ e₂ he₂ ht₂_Icc ⟨le_rfl, zero_le_one⟩ h; linarith [ht₂_Ioo.1]
        have hflip₁ := (hShift_flip (ϕ y₁) hv_Ca (ϕ e₁.1) hu1_Ca hϕ1_ne.symm
          (γ_e e₁ t₁) (hMem_γ e₁ he₁ t₁ ht₁_Icc) hq₁_ne_v hq₁_ne_u1).2.1
          (show τ_shift (ϕ e₁.1) (γ_e e₁ t₁) < c by linarith)
        have hτ₁_v : τ_shift (ϕ y₁) (γ_e e₁ t₁) = s₀ := by
          dsimp [a] at hflip₁ ht₁_eq; linarith
        have hγ_eq : γ_e e₁ t₁ = γ_e e₂ t₂ :=
          (hShift_basic (ϕ y₁) hv_Ca).2
            ⟨hMem_γ e₁ he₁ t₁ ht₁_Icc, hq₁_ne_v⟩
            ⟨hMem_γ e₂ he₂ t₂ ht₂_Icc, hq₂_ne_v⟩
            (hτ₁_v.trans ht₂_eq.symm)
        exact Set.disjoint_left.mp (hDisj e₁ he₁ e₂ he₂ hne12)
          ⟨segPt e₁ t₁, hOpenSegPt_mem e₁ ht₁_Ioo, rfl⟩
          ⟨segPt e₂ t₂, hSegPt_mem e₂ ht₂_Icc, hγ_eq.symm⟩
      · have he1_pair : (e₁.1, y₁) ∈ E_a := h1R.symm ▸ he₁
        have he2_pair : (e₂.1, y₁) ∈ E_a := h2R.symm ▸ he₂
        have he12_eq : e₁.1 = e₂.1 :=
          ((hin_v e₁.1).mp he1_pair).trans ((hin_v e₂.1).mp he2_pair).symm
        exact hne12 (Prod.ext he12_eq (h1R.symm.trans h2R))
    intro e he
    rcases hEdgeDichot e he with hccw | hcw
    · exact hccw
    · exfalso
      let F_ccw : Finset (R3 × R3) := E_a.toFinset.filter (fun x => IsCCW x)
      let F_cw : Finset (R3 × R3) := E_a.toFinset.filter (fun x => IsCW x)
      let U_ccw : Set (ℝ × ℝ) := ⋃ x ∈ F_ccw, ϕ '' segment ℝ x.1 x.2
      let U_cw : Set (ℝ × ℝ) := ⋃ x ∈ F_cw, ϕ '' segment ℝ x.1 x.2
      have hCl_seg : ∀ x ∈ E_a, IsClosed (ϕ '' segment ℝ x.1 x.2) := by
        intro x hx
        have hEqImg : ϕ '' segment ℝ x.1 x.2 = γ_e x '' Set.Icc (0 : ℝ) 1 := by
          rw [segment_eq_image ℝ, ← Set.image_comp]; rfl
        rw [hEqImg]
        exact (isCompact_Icc.image_of_continuousOn (hCont_γ x hx)).isClosed
      have hCl_ccw : IsClosed U_ccw :=
        F_ccw.finite_toSet.isClosed_biUnion fun x hx =>
          hCl_seg x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      have hCl_cw : IsClosed U_cw :=
        F_cw.finite_toSet.isClosed_biUnion fun x hx =>
          hCl_seg x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      have hSub_Ca : C_a ⊆ U_ccw ∪ U_cw := by
        intro p hp
        change max (|p.1|) (|p.2|) = r_a at hp
        have hp' : p ∈ {q : ℝ × ℝ | max (|q.1|) (|q.2|) = r_a} := hp
        rw [hCov, Set.mem_iUnion₂] at hp'
        rcases hp' with ⟨x, hx, hp_seg⟩
        rcases hEdgeDichot x hx with hx_ccw | hx_cw
        · left
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hx_ccw⟩) hp_seg
        · right
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hx_cw⟩) hp_seg
      have hNe_ccw : (C_a ∩ U_ccw).Nonempty :=
        ⟨ϕ v_star, hv_star_Ca, Set.mem_biUnion
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw_out_Ea, hAnchorCCW⟩)
          ⟨v_star, left_mem_segment ℝ v_star w_out, rfl⟩⟩
      have hNe_cw : (C_a ∩ U_cw).Nonempty :=
        ⟨ϕ e.1, (hEa e he).2 e.1 (left_mem_segment ℝ e.1 e.2), Set.mem_biUnion
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hcw⟩)
          ⟨e.1, left_mem_segment ℝ e.1 e.2, rfl⟩⟩
      obtain ⟨p, _, hp_ccw, hp_cw⟩ :=
        isPreconnected_closed_iff.mp hPreconn_Ca U_ccw U_cw hCl_ccw hCl_cw hSub_Ca hNe_ccw hNe_cw
      rw [Set.mem_iUnion₂] at hp_ccw hp_cw
      rcases hp_ccw with ⟨e₁, he₁_F, hp₁⟩
      rcases hp_cw with ⟨e₂, he₂_F, hp₂⟩
      obtain ⟨he₁_Fin, hccw₁⟩ := Finset.mem_filter.mp he₁_F
      obtain ⟨he₂_Fin, hcw₂⟩ := Finset.mem_filter.mp he₂_F
      exact hAdjDisj e₁ (List.mem_toFinset.mp he₁_Fin) e₂ (List.mem_toFinset.mp he₂_Fin)
        hccw₁ hcw₂ p hp₁ hp₂

  
  have h2N_pos_nat : 0 < 2 ^ N := pow_pos (by decide) N
  have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have hSubArcCross : ∀ e ∈ E_a, ∀ k : Fin (2 ^ N),
      let s₀ : ℝ := (k.val : ℝ) / (2 ^ N : ℝ)
      let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)
      let q₀ : R3 := segPt e s₀
      let q₁ : R3 := segPt e s₁
      ((∃ s ∈ Set.Ico s₀ s₁, γ_e e s = (r_a, 0)) →
        edgeCrossInt (ϕ q₀) (ϕ q₁) (0, 0) = 1) ∧
      ((¬ ∃ s ∈ Set.Ico s₀ s₁, γ_e e s = (r_a, 0)) →
        edgeCrossInt (ϕ q₀) (ϕ q₁) (0, 0) = 0) := by
    clear hPreconn_Ca hShift_basic hShift_flip hDichot hEastSlope hDeg11
      v_star w_out w_in hw_out_Ea hw_in_Ea hv_star_x hz_star_lo hz_star_hi hw_in_lt hEastCond
      hEdgeDichot hNotBoth f_cw_e IsCW hEa_nd hCov hDisj
    intro e he k
    dsimp only
    let s₀ : ℝ := (k.val : ℝ) / (2 ^ N : ℝ)
    let s₁ : ℝ := ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)
    let q₀ : R3 := segPt e s₀
    let q₁ : R3 := segPt e s₁
    have hs₀_nonneg : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt h2N_pos)
    have hs₀₁ : s₀ < s₁ := by
      dsimp [s₀, s₁]
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.val) h2N_pos
    have hs₁_le1 : s₁ ≤ 1 := by
      dsimp [s₁]
      rw [div_le_one h2N_pos]
      have hk1 : k.val + 1 ≤ 2 ^ N := k.isLt
      exact_mod_cast hk1
    have hSub_Icc : Set.Icc s₀ s₁ ⊆ Set.Icc (0 : ℝ) 1 :=
      fun s ⟨ha, hb⟩ => ⟨le_trans hs₀_nonneg ha, le_trans hb hs₁_le1⟩
    have hSubSeg : ∀ s ∈ Set.Icc s₀ s₁, segPt e s ∈ segment ℝ q₀ q₁ := by
      intro s ⟨hsa, hsb⟩
      rw [segment_eq_image ℝ]
      let α : ℝ := (s - s₀) / (s₁ - s₀)
      have hds : s₁ - s₀ ≠ 0 := by linarith
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hc1 : (1 - α) * (1 - s₀) + α * (1 - s₁) = 1 - s := by
        dsimp [α]; field_simp [hds]; ring
      have hc2 : (1 - α) * s₀ + α * s₁ = s := by
        dsimp [α]; field_simp [hds]; ring
      refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
      calc (1 - α) • q₀ + α • q₁
          = ((1 - α) * (1 - s₀) + α * (1 - s₁)) • e.1 + ((1 - α) * s₀ + α * s₁) • e.2 := by
              dsimp [q₀, q₁, segPt]; module
        _ = segPt e s := by rw [hc1, hc2]
    have hMesh_s : ∀ s ∈ Set.Icc s₀ s₁,
        |(γ_e e s).1 - (ϕ q₀).1| < r₁ / 2 ∧ |(γ_e e s).2 - (ϕ q₀).2| < r₁ / 2 := by
      intro s hs
      have hm := hMesh e he k (segPt e s) (hSubSeg s hs)
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hm, lt_of_le_of_lt (le_max_right _ _) hm⟩
    obtain ⟨hCont_fccw, hMono_fccw, _⟩ := hAllCCW e he
    have hEastAndMono :
        (edgeCrossInt (ϕ q₀) (ϕ q₁) (0, 0) ≠ 0 ∨
          (∃ s ∈ Set.Ico s₀ s₁, γ_e e s = (r_a, 0))) →
        (∀ s ∈ Set.Icc s₀ s₁, (γ_e e s).1 = r_a ∧ |(γ_e e s).2| < r_a) ∧
        StrictMonoOn (fun s => (γ_e e s).2) (Set.Icc s₀ s₁) := by
      intro hHyp
      have hConfine : ∀ s ∈ Set.Icc s₀ s₁, (γ_e e s).1 = r_a ∧ |(γ_e e s).2| < r_a := by
        rcases hHyp with hCrossNe | ⟨s_star, hs_star_Ico, hs_star_eq⟩
        · have hq₀_y_lt : |(ϕ q₀).2| < r₁ / 2 := by
            have hd1 := (hMesh_s s₁ ⟨le_of_lt hs₀₁, le_rfl⟩).2
            change |(ϕ q₁).2 - (ϕ q₀).2| < r₁ / 2 at hd1
            obtain ⟨hl, hr⟩ := abs_lt.mp hd1
            by_cases hb1 : (ϕ q₀).2 ≤ 0 ∧ 0 < (ϕ q₁).2
            · exact abs_lt.mpr ⟨by linarith [hb1.1, hb1.2], by linarith [hb1.1]⟩
            · by_cases hb2 : (ϕ q₁).2 ≤ 0 ∧ 0 < (ϕ q₀).2
              · exact abs_lt.mpr ⟨by linarith [hb2.1], by linarith [hb2.1, hb2.2]⟩
              · exfalso
                unfold edgeCrossInt at hCrossNe
                dsimp only at hCrossNe
                rw [if_neg hb1, if_neg hb2] at hCrossNe
                exact hCrossNe rfl
          have hy_lt : ∀ s ∈ Set.Icc s₀ s₁, |(γ_e e s).2| < r_a := by
            intro s hs
            have hd := (hMesh_s s hs).2
            have htri : |(γ_e e s).2| ≤ |(γ_e e s).2 - (ϕ q₀).2| + |(ϕ q₀).2| := by
              simpa using abs_add_le ((γ_e e s).2 - (ϕ q₀).2) (ϕ q₀).2
            linarith
          have hx_abs : ∀ s ∈ Set.Icc s₀ s₁, |(γ_e e s).1| = r_a := by
            intro s hs
            have hmax : max (|(γ_e e s).1|) (|(γ_e e s).2|) = r_a := hMem_γ e he s (hSub_Icc hs)
            have hylt := hy_lt s hs
            rcases max_choice (|(γ_e e s).1|) (|(γ_e e s).2|) with hm | hm <;> linarith
          have hx_eq_q₀ : ∀ s ∈ Set.Icc s₀ s₁, (γ_e e s).1 = (ϕ q₀).1 := by
            intro s hs
            have h1 := hx_abs s hs
            have h0 : |(ϕ q₀).1| = r_a := hx_abs s₀ ⟨le_rfl, le_of_lt hs₀₁⟩
            have hd := (hMesh_s s hs).1
            rcases abs_choice (γ_e e s).1 with ha | ha <;>
            rcases abs_choice (ϕ q₀).1 with hb | hb
            · linarith
            · exfalso; linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]
            · exfalso; linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]
            · linarith
          have hq₀_x : (ϕ q₀).1 = r_a := by
            have h0 : |(ϕ q₀).1| = r_a := hx_abs s₀ ⟨le_rfl, le_of_lt hs₀₁⟩
            rcases abs_choice (ϕ q₀).1 with hb | hb
            · linarith
            · exfalso
              have h0_neg : (ϕ q₀).1 = -r_a := by linarith
              have h1_neg : (ϕ q₁).1 = -r_a :=
                (hx_eq_q₀ s₁ ⟨le_of_lt hs₀₁, le_rfl⟩).trans h0_neg
              unfold edgeCrossInt at hCrossNe
              dsimp only at hCrossNe
              rw [h0_neg, h1_neg] at hCrossNe
              by_cases hc1 : (ϕ q₀).2 ≤ 0 ∧ 0 < (ϕ q₁).2
              · rw [if_pos hc1, if_neg (by nlinarith [hc1.1, hc1.2])] at hCrossNe
                exact hCrossNe rfl
              · rw [if_neg hc1] at hCrossNe
                by_cases hc3 : (ϕ q₁).2 ≤ 0 ∧ 0 < (ϕ q₀).2
                · rw [if_pos hc3, if_neg (by nlinarith [hc3.1, hc3.2])] at hCrossNe
                  exact hCrossNe rfl
                · rw [if_neg hc3] at hCrossNe
                  exact hCrossNe rfl
          exact fun s hs => ⟨(hx_eq_q₀ s hs).trans hq₀_x, hy_lt s hs⟩
        · have hs_star_Icc : s_star ∈ Set.Icc s₀ s₁ := ⟨hs_star_Ico.1, le_of_lt hs_star_Ico.2⟩
          obtain ⟨hdx_star, hdy_star⟩ := hMesh_s s_star hs_star_Icc
          rw [hs_star_eq] at hdx_star hdy_star
          dsimp only at hdx_star hdy_star
          intro s hs
          obtain ⟨hdx, hdy⟩ := hMesh_s s hs
          have hy_lt : |(γ_e e s).2| < r_a := by
            have htri : |(γ_e e s).2| ≤ |(γ_e e s).2 - (ϕ q₀).2| + |(ϕ q₀).2 - 0| := by
              simpa using abs_add_le ((γ_e e s).2 - (ϕ q₀).2) ((ϕ q₀).2 - 0)
            rw [abs_sub_comm] at hdy_star
            linarith
          have hx_abs : |(γ_e e s).1| = r_a := by
            have hmax : max (|(γ_e e s).1|) (|(γ_e e s).2|) = r_a := hMem_γ e he s (hSub_Icc hs)
            rcases max_choice (|(γ_e e s).1|) (|(γ_e e s).2|) with hm | hm <;> linarith
          have hx_close : |(γ_e e s).1 - r_a| < r₁ := by
            have htri : |(γ_e e s).1 - r_a| ≤ |(γ_e e s).1 - (ϕ q₀).1| + |(ϕ q₀).1 - r_a| :=
              abs_sub_le (γ_e e s).1 (ϕ q₀).1 r_a
            rw [abs_sub_comm] at hdx_star
            linarith
          refine ⟨?_, hy_lt⟩
          rcases abs_choice (γ_e e s).1 with ha | ha
          · linarith
          · exfalso; linarith [(abs_lt.mp hx_close).1]
      have hτ_on_sub : ∀ s ∈ Set.Icc s₀ s₁, τ (γ_e e s) = r_a + (γ_e e s).2 := by
        intro s hs
        obtain ⟨hx, hy⟩ := hConfine s hs
        dsimp only [τ]
        rw [if_pos ⟨hx, (abs_lt.mp hy).2⟩]
      refine ⟨hConfine, ?_⟩
      have hConstDiff : ∃ C : ℝ, ∀ s ∈ Set.Icc s₀ s₁, f_ccw_e e s = (γ_e e s).2 + C := by
        rcases eq_or_lt_of_le hs₀_nonneg with hs₀_zero | hs₀_pos
        · refine ⟨-(γ_e e 0).2, fun s hs => ?_⟩
          have hs_01 : s ∈ Set.Icc (0 : ℝ) s₁ := ⟨le_trans (le_of_eq hs₀_zero) hs.1, hs.2⟩
          rcases eq_or_lt_of_le hs_01.1 with rfl | hs_pos
          · simp [f_ccw_e]
          · have h0_in : (0 : ℝ) ∈ Set.Icc s₀ s₁ :=
              ⟨le_of_eq hs₀_zero.symm, le_trans (le_of_eq hs₀_zero) (le_of_lt hs₀₁)⟩
            have hτ0 : τ (γ_e e 0) = r_a + (γ_e e 0).2 := hτ_on_sub 0 h0_in
            have hτs : τ (γ_e e s) = r_a + (γ_e e s).2 := hτ_on_sub s hs
            have hValAlt : ∀ u ∈ Set.Ioc (0 : ℝ) s₁,
                (f_ccw_e e u = (γ_e e u).2 - (γ_e e 0).2 ∧ f_ccw_e e u < r_a) ∨
                (r_a < f_ccw_e e u) := by
              intro u ⟨hu_pos, hu_le⟩
              have hu_in : u ∈ Set.Icc s₀ s₁ :=
                ⟨le_trans (le_of_eq hs₀_zero.symm) (le_of_lt hu_pos), hu_le⟩
              have hτu : τ (γ_e e u) = r_a + (γ_e e u).2 := hτ_on_sub u hu_in
              have hdy : |(γ_e e u).2 - (γ_e e 0).2| < r₁ / 2 := by
                have hd := (hMesh_s u hu_in).2
                have hq0_eq : q₀ = e.1 := by
                  dsimp only [q₀]; rw [← hs₀_zero]; exact hSegPt_0 e
                rw [hq0_eq, ← hγ_0 e] at hd
                exact hd
              obtain ⟨hd_lo, hd_hi⟩ := abs_lt.mp hdy
              dsimp only [f_ccw_e, τ_shift]
              rw [if_neg (ne_of_gt hu_pos), hτu, hτ0]
              split_ifs with hlt
              · exact Or.inr (by linarith)
              · exact Or.inl ⟨by ring, by linarith⟩
            rcases hValAlt s ⟨hs_pos, hs_01.2⟩ with ⟨heq, _⟩ | hgt_ra
            · linarith
            · exfalso
              have hf0 : f_ccw_e e 0 = 0 := if_pos rfl
              have hra_mem : r_a ∈ Set.Icc (f_ccw_e e 0) (f_ccw_e e s) :=
                ⟨by linarith, le_of_lt hgt_ra⟩
              obtain ⟨u, hu_Icc, hfu⟩ := intermediate_value_Icc (le_of_lt hs_pos)
                (hCont_fccw.mono (fun x hx => ⟨hx.1, le_trans hx.2 (le_trans hs_01.2 hs₁_le1)⟩))
                hra_mem
              have hu_pos : 0 < u := lt_of_le_of_ne hu_Icc.1 (fun h => by
                rw [← h, hf0] at hfu; linarith)
              rcases hValAlt u ⟨hu_pos, le_trans hu_Icc.2 hs_01.2⟩ with ⟨_, hlt⟩ | hgt <;> linarith
        · let t₀ : ℝ := τ (γ_e e 0)
          have hCont_τsub : ContinuousOn (fun s => r_a + (γ_e e s).2) (Set.Icc s₀ s₁) :=
            continuousOn_const.add (continuous_snd.comp_continuousOn (hCont_γ e he |>.mono hSub_Icc))
          have hNe_t₀ : ∀ s ∈ Set.Icc s₀ s₁, r_a + (γ_e e s).2 ≠ t₀ := by
            intro s hs heq
            have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
            have hτ_eq : τ (γ_e e s) = τ (γ_e e 0) := (hτ_on_sub s hs).trans heq
            have hγ_eq : γ_e e s = γ_e e 0 :=
              hTau_inj (hMem_γ e he s (hSub_Icc hs)) (hMem_γ e he 0 ⟨le_rfl, zero_le_one⟩) hτ_eq
            have := hInj_γ e he (hSub_Icc hs) ⟨le_rfl, zero_le_one⟩ hγ_eq
            linarith
          rcases lt_or_gt_of_ne (hNe_t₀ s₀ ⟨le_rfl, le_of_lt hs₀₁⟩) with hlt0 | hgt0
          · refine ⟨9 * r_a - t₀, fun s hs => ?_⟩
            have hlt_s : r_a + (γ_e e s).2 < t₀ := by
              rcases lt_or_gt_of_ne (hNe_t₀ s hs) with hlt | hgt
              · exact hlt
              · exfalso
                obtain ⟨u, hu_sub, hu_eq⟩ := intermediate_value_Icc hs.1
                  (hCont_τsub.mono (fun x hx => ⟨hx.1, le_trans hx.2 hs.2⟩))
                  ⟨le_of_lt hlt0, le_of_lt hgt⟩
                exact hNe_t₀ u ⟨hu_sub.1, le_trans hu_sub.2 hs.2⟩ hu_eq
            have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
            dsimp only [f_ccw_e, τ_shift]
            rw [if_neg (ne_of_gt hs_pos), hτ_on_sub s hs, if_pos hlt_s]
            dsimp [t₀]; ring
          · refine ⟨r_a - t₀, fun s hs => ?_⟩
            have hgt_s : t₀ < r_a + (γ_e e s).2 := by
              rcases lt_or_gt_of_ne (hNe_t₀ s hs) with hlt | hgt
              · exfalso
                obtain ⟨u, hu_sub, hu_eq⟩ := intermediate_value_Icc' hs.1
                  (hCont_τsub.mono (fun x hx => ⟨hx.1, le_trans hx.2 hs.2⟩))
                  ⟨le_of_lt hlt, le_of_lt hgt0⟩
                exact hNe_t₀ u ⟨hu_sub.1, le_trans hu_sub.2 hs.2⟩ hu_eq
              · exact hgt
            have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
            dsimp only [f_ccw_e, τ_shift]
            rw [if_neg (ne_of_gt hs_pos), hτ_on_sub s hs, if_neg (by linarith)]
            dsimp [t₀]; ring
      obtain ⟨C, hC⟩ := hConstDiff
      intro a ha b hb hab
      have hlt := hMono_fccw (hSub_Icc ha) (hSub_Icc hb) hab
      rw [hC a ha, hC b hb] at hlt
      linarith
    refine ⟨?_, ?_⟩
    · intro hHit
      obtain ⟨hConfine, hMonoZ⟩ := hEastAndMono (Or.inr hHit)
      rcases hHit with ⟨s_star, ⟨hs_lo, hs_lt⟩, hs_eq⟩
      have hs_Icc : s_star ∈ Set.Icc s₀ s₁ := ⟨hs_lo, le_of_lt hs_lt⟩
      have hx0 : (ϕ q₀).1 = r_a := (hConfine s₀ ⟨le_rfl, le_of_lt hs₀₁⟩).1
      have hx1 : (ϕ q₁).1 = r_a := (hConfine s₁ ⟨le_of_lt hs₀₁, le_rfl⟩).1
      have hy_star : (γ_e e s_star).2 = 0 := congrArg Prod.snd hs_eq
      have hy0_le : (ϕ q₀).2 ≤ 0 := by
        rw [← hy_star]
        exact hMonoZ.monotoneOn ⟨le_rfl, le_of_lt hs₀₁⟩ hs_Icc hs_lo
      have hy1_gt : 0 < (ϕ q₁).2 := by
        rw [← hy_star]
        exact hMonoZ hs_Icc ⟨le_of_lt hs₀₁, le_rfl⟩ hs_lt
      unfold edgeCrossInt
      rw [if_pos ⟨hy0_le, hy1_gt⟩, hx0, hx1, if_pos (by nlinarith)]
    · intro hNoHit
      by_contra hNeZero
      obtain ⟨hConfine, hMonoZ⟩ := hEastAndMono (Or.inl hNeZero)
      have hy0_lt_1 : (ϕ q₀).2 < (ϕ q₁).2 :=
        hMonoZ ⟨le_rfl, le_of_lt hs₀₁⟩ ⟨le_of_lt hs₀₁, le_rfl⟩ hs₀₁
      have hBr1 : (ϕ q₀).2 ≤ 0 ∧ 0 < (ϕ q₁).2 := by
        by_cases hc1 : (ϕ q₀).2 ≤ 0 ∧ 0 < (ϕ q₁).2
        · exact hc1
        · exfalso
          have hc2 : ¬ ((ϕ q₁).2 ≤ 0 ∧ 0 < (ϕ q₀).2) := fun h => by linarith [h.1, h.2]
          unfold edgeCrossInt at hNeZero
          dsimp only at hNeZero
          rw [if_neg hc1, if_neg hc2] at hNeZero
          exact hNeZero rfl
      have hContZ : ContinuousOn (fun s => (γ_e e s).2) (Set.Icc s₀ s₁) :=
        continuous_snd.comp_continuousOn ((hCont_γ e he).mono hSub_Icc)
      obtain ⟨s_star, hs_Icc, hy_zero⟩ := intermediate_value_Icc (le_of_lt hs₀₁) hContZ
        ⟨hBr1.1, le_of_lt hBr1.2⟩
      have hs_ne1 : s_star ≠ s₁ := fun h => by
        rw [h] at hy_zero; change (ϕ q₁).2 = 0 at hy_zero; linarith [hBr1.2]
      have hs_Ico : s_star ∈ Set.Ico s₀ s₁ := ⟨hs_Icc.1, lt_of_le_of_ne hs_Icc.2 hs_ne1⟩
      have hγ_eq : γ_e e s_star = (r_a, 0) :=
        Prod.ext (hConfine s_star hs_Icc).1 hy_zero
      exact hNoHit ⟨s_star, hs_Ico, hγ_eq⟩

  
  let HasHit : R3 × R3 → Fin (2 ^ N) → Prop := fun e k =>
    ∃ s ∈ Set.Ico ((k.val : ℝ) / (2 ^ N : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)),
      γ_e e s = (r_a, 0)
  have hExHit : ∃ e_star ∈ E_a, ∃ k_star : Fin (2 ^ N), HasHit e_star k_star := by
    have hEastPt_mem : (r_a, (0 : ℝ)) ∈ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r_a} := by
      change max (|r_a|) (|(0 : ℝ)|) = r_a
      rw [abs_zero, abs_of_pos hra_pos, max_eq_left (le_of_lt hra_pos)]
    rw [hCov, Set.mem_iUnion₂] at hEastPt_mem
    rcases hEastPt_mem with ⟨e₀, he₀, y₀, hy₀_seg, hy₀_eq⟩
    rw [segment_eq_image ℝ] at hy₀_seg
    rcases hy₀_seg with ⟨t₀, ⟨ht₀_0, ht₀_1⟩, rfl⟩
    rcases lt_or_eq_of_le ht₀_1 with ht₀_lt1 | rfl
    · let u : ℝ := t₀ * (2 ^ N : ℝ)
      have hu_nonneg : 0 ≤ u := mul_nonneg ht₀_0 (le_of_lt h2N_pos)
      have hu_lt : u < ((2 ^ N : ℕ) : ℝ) := by
        dsimp [u]; push_cast; nlinarith
      let m : ℤ := Int.floor u
      have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr hu_nonneg
      have hm_lt : m < ((2 ^ N : ℕ) : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
      let k_nat : ℕ := m.toNat
      have hk_int : (k_nat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
      have hk_lt_z : (k_nat : ℤ) < ((2 ^ N : ℕ) : ℤ) := by linarith
      have hk_lt : k_nat < 2 ^ N := by exact_mod_cast hk_lt_z
      have hk_real : (k_nat : ℝ) = (m : ℝ) := by exact_mod_cast hk_int
      have hlo : (k_nat : ℝ) / (2 ^ N : ℝ) ≤ t₀ := by
        rw [div_le_iff₀ h2N_pos, hk_real]
        exact Int.floor_le u
      have hhi : t₀ < ((k_nat + 1 : ℕ) : ℝ) / (2 ^ N : ℝ) := by
        rw [lt_div_iff₀ h2N_pos]
        push_cast
        rw [hk_real]
        exact Int.lt_floor_add_one u
      exact ⟨e₀, he₀, ⟨k_nat, hk_lt⟩, t₀, ⟨hlo, hhi⟩, hy₀_eq⟩
    · dsimp only at hy₀_eq
      have hy₀_e2 : (1 - (1 : ℝ)) • e₀.1 + (1 : ℝ) • e₀.2 = e₀.2 := by simp
      rw [hy₀_e2] at hy₀_eq
      obtain ⟨w_next, _, _, _, _, hout_e2, _⟩ := hDeg11 e₀.2 ⟨e₀, he₀, Or.inr rfl⟩
      have he_star_mem : (e₀.2, w_next) ∈ E_a := (hout_e2 w_next).mpr rfl
      let k_zero : Fin (2 ^ N) := ⟨0, h2N_pos_nat⟩
      refine ⟨(e₀.2, w_next), he_star_mem, k_zero, 0, ⟨?_, ?_⟩, ?_⟩
      · simp [k_zero]
      · dsimp [k_zero]; positivity
      · rw [hγ_0]; exact hy₀_eq

  have hUniqueHit : ∀ e₁ ∈ E_a, ∀ k₁ : Fin (2 ^ N), ∀ e₂ ∈ E_a, ∀ k₂ : Fin (2 ^ N),
      HasHit e₁ k₁ → HasHit e₂ k₂ → e₁ = e₂ ∧ k₁ = k₂ := by
    intro e₁ he₁ k₁ e₂ he₂ k₂ ⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, hγ₁⟩ ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hγ₂⟩
    have hs₁_0 : 0 ≤ s₁ := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt h2N_pos)) hs₁_lo
    have hs₁_lt1 : s₁ < 1 := by
      refine lt_of_lt_of_le hs₁_hi ?_
      rw [div_le_one h2N_pos]
      have hk1 : k₁.val + 1 ≤ 2 ^ N := k₁.isLt
      exact_mod_cast hk1
    have hs₂_0 : 0 ≤ s₂ := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt h2N_pos)) hs₂_lo
    have hs₂_lt1 : s₂ < 1 := by
      refine lt_of_lt_of_le hs₂_hi ?_
      rw [div_le_one h2N_pos]
      have hk2 : k₂.val + 1 ≤ 2 ^ N := k₂.isLt
      exact_mod_cast hk2
    have hpt_eq : segPt e₁ s₁ = segPt e₂ s₂ :=
      hInj (hSegSub e₁ he₁ (hSegPt_mem e₁ ⟨hs₁_0, le_of_lt hs₁_lt1⟩))
        (hSegSub e₂ he₂ (hSegPt_mem e₂ ⟨hs₂_0, le_of_lt hs₂_lt1⟩))
        (hγ₁.trans hγ₂.symm)
    have he_eq : e₁ = e₂ := by
      by_contra hne
      rcases eq_or_lt_of_le hs₁_0 with rfl | hs₁_pos
      · rcases eq_or_lt_of_le hs₂_0 with rfl | hs₂_pos
        · rw [hSegPt_0, hSegPt_0] at hpt_eq
          obtain ⟨w_next, _, _, _, _, hout, _⟩ := hDeg11 e₁.1 ⟨e₁, he₁, Or.inl rfl⟩
          have he₁_p : (e₁.1, e₁.2) ∈ E_a := he₁
          have he₂_p : (e₁.1, e₂.2) ∈ E_a := hpt_eq ▸ he₂
          have h2_eq : e₁.2 = e₂.2 := ((hout e₁.2).mp he₁_p).trans ((hout e₂.2).mp he₂_p).symm
          exact hne (Prod.ext hpt_eq h2_eq)
        · exact Set.disjoint_left.mp (hDisj e₂ he₂ e₁ he₁ (Ne.symm hne))
            ⟨segPt e₂ s₂, hOpenSegPt_mem e₂ ⟨hs₂_pos, hs₂_lt1⟩, rfl⟩
            ⟨segPt e₁ 0, hSegPt_mem e₁ ⟨le_rfl, zero_le_one⟩, hγ₁.trans hγ₂.symm⟩
      · exact Set.disjoint_left.mp (hDisj e₁ he₁ e₂ he₂ hne)
          ⟨segPt e₁ s₁, hOpenSegPt_mem e₁ ⟨hs₁_pos, hs₁_lt1⟩, rfl⟩
          ⟨segPt e₂ s₂, hSegPt_mem e₂ ⟨hs₂_0, le_of_lt hs₂_lt1⟩, hγ₂.trans hγ₁.symm⟩
    subst he_eq
    have hs_eq : s₁ = s₂ := hInj_segPt e₁ he₁ hpt_eq
    subst hs_eq
    refine ⟨rfl, Fin.ext ?_⟩
    have h1a : (k₁.val : ℝ) ≤ s₁ * (2 ^ N : ℝ) := (div_le_iff₀ h2N_pos).mp hs₁_lo
    have h1b : s₁ * (2 ^ N : ℝ) < ((k₁.val + 1 : ℕ) : ℝ) := (lt_div_iff₀ h2N_pos).mp hs₁_hi
    have h2a : (k₂.val : ℝ) ≤ s₁ * (2 ^ N : ℝ) := (div_le_iff₀ h2N_pos).mp hs₂_lo
    have h2b : s₁ * (2 ^ N : ℝ) < ((k₂.val + 1 : ℕ) : ℝ) := (lt_div_iff₀ h2N_pos).mp hs₂_hi
    have hlt12 : (k₁.val : ℝ) < ((k₂.val + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1a h2b
    have hlt21 : (k₂.val : ℝ) < ((k₁.val + 1 : ℕ) : ℝ) := lt_of_le_of_lt h2a h1b
    have hn12 : k₁.val < k₂.val + 1 := by exact_mod_cast hlt12
    have hn21 : k₂.val < k₁.val + 1 := by exact_mod_cast hlt21
    omega

  obtain ⟨e_star, he_star, k_star, hHit_star⟩ := hExHit
  let rowSum : R3 × R3 → ℤ := fun e =>
    ∑ k : Fin (2 ^ N),
      edgeCrossInt
        (ϕ ((1 - (k.val : ℝ) / (2 ^ N : ℝ)) • e.1 + ((k.val : ℝ) / (2 ^ N : ℝ)) • e.2))
        (ϕ ((1 - ((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.1 +
          (((k.val + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)) • e.2))
        (0, 0)
  have hRow_star : rowSum e_star = 1 := by
    dsimp only [rowSum]
    rw [Finset.sum_eq_single k_star]
    · exact (hSubArcCross e_star he_star k_star).1 hHit_star
    · intro k _ hk_ne
      refine (hSubArcCross e_star he_star k).2 ?_
      intro hHit_k
      exact hk_ne (hUniqueHit e_star he_star k e_star he_star k_star hHit_k hHit_star).2
    · intro hnot; exact (hnot (Finset.mem_univ k_star)).elim
  have hRow_other : ∀ e ∈ E_a, e ≠ e_star → rowSum e = 0 := by
    intro e he hne
    dsimp only [rowSum]
    apply Finset.sum_eq_zero
    intro k _
    refine (hSubArcCross e he k).2 ?_
    intro hHit_k
    exact hne (hUniqueHit e he k e_star he_star k_star hHit_k hHit_star).1

  have hListSingle : ∀ (xs : List (R3 × R3)), xs.Nodup → e_star ∈ xs →
      (∀ x ∈ xs, x ≠ e_star → rowSum x = 0) → (xs.map rowSum).sum = 1 := by
    intro xs hnd hx_mem hzero
    induction xs with
    | nil => cases hx_mem
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx_mem with ha_eq | hmem
      · subst ha_eq
        have hrest : (as.map rowSum).sum = 0 := by
          apply List.sum_eq_zero
          intro z hz
          rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
          exact hzero b (List.mem_cons_of_mem _ hb) (fun h => hnd.1 (h ▸ hb))
        rw [hRow_star, hrest]; ring
      · have ha0 : rowSum a = 0 :=
          hzero a List.mem_cons_self (fun h => hnd.1 (h ▸ hmem))
        have hrest : (as.map rowSum).sum = 1 :=
          ih hnd.2 hmem (fun b hb hne => hzero b (List.mem_cons_of_mem _ hb) hne)
        rw [ha0, hrest]; ring
  exact hListSingle E_a hEa_nd he_star hRow_other

