import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part05
import Submission.ConwayDiagram.OneHandle.Part06
import Submission.ConwayDiagram.OneHandle.Part10

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem join_ray_piecewise_root_and_outward_retraction (Φ_step : R3 → R3) (Y_m W_core F_core : Set R3)
    (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ₁' c_slit : ℝ)
    (f₂_fn Ψ_K Φ_bic : R3 → ℝ) (π₀ : R3 → R3)
    (K₁ : CombMan3) (V_S₁ : Finset (Fin K₁.n))
    (cellsOfTet₁ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3) :
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    let U_win : Set R3 :=
      {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₁' ∧ |ρ_step z - r₀| < δ_r - (11 / 8 : ℝ) * μ_r}
    let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}
    c_slit ∈ Set.Ioo (15 / 32 : ℝ) (17 / 32) →
    0 < μ_r →
    IsCompact W_core →
    W_core ⊆ interior Y_m →
    U_win ⊆ W_core →
    Set.InjOn K₁.geomMap K₁.carrier →
    K₁.geomMap '' K₁.carrier = W_core →
    ContinuousOn f₂_fn W_core →
    (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) = ∑ u ∈ Finset.univ \ V_S₁, w u) →
    ContinuousOn Ψ_K W_core →
    (∀ y ∈ W_core, 0 ≤ f₂_fn y ∧ f₂_fn y ≤ Ψ_K y ∧ Ψ_K y ≤ 1) →
    (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) →
    (∀ z ∈ W_core, δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀| → Ψ_K z = 1) →
    (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) →
    (∀ t₁ ∈ K₁.tets, ∃ σ_t : ℝ, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      let y := K₁.geomMap w
      Ψ_K y ≤ 3 / 4 → 0 < f₂_fn y → Φ_bic y = σ_t * Ψ_K y) →
    ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ f₂_fn y < 1} →
    Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ f₂_fn y < 1} F_core →
    (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
      π₀ (K₁.geomMap w) =
        K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0)) →
    (∀ t₁ ∈ K₁.tets,
      let S_tet := K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁)
      IsPolyCellPartition S_tet (cellsOfTet₁ t₁) ∧
      ((∀ y ∈ S_tet, 0 ≤ Φ_step y 0) ∨ (∀ y ∈ S_tet, Φ_step y 0 ≤ 0)) ∧
      ((∀ y ∈ S_tet, |Φ_step y 0| ≤ ℓ₁') ∨ (∀ y ∈ S_tet, ℓ₁' ≤ |Φ_step y 0|)) ∧
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B S_tet) ∧
      (∀ H ∈ cellsOfTet₁ t₁, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
      (∀ H ∈ cellsOfTet₁ t₁,
        (∃ y₀ ∈ polyCellSet H, Ψ_K y₀ < 1) →
        ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) →
        ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
        ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
          (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀))) →
    (∀ y ∈ W_core, Ψ_K y = c_slit → y ∉ interior M_K) ∧
    ∃ ρ_out : R3 → R3,
      ContinuousOn ρ_out (W_core \ F_core) ∧
      Set.MapsTo ρ_out (W_core \ F_core) M_K ∧
      (∀ y ∈ M_K, ρ_out y = y) ∧
      (∀ y ∈ U_win, Ψ_K y ≤ c_slit → 0 < Φ_bic y →
        ρ_out y ∈ U_win ∧ Ψ_K (ρ_out y) = c_slit ∧ Φ_bic (ρ_out y) = c_slit ∧ π₀ (ρ_out y) = π₀ y) ∧
      (∀ y ∈ U_win, Ψ_K y ≤ c_slit → Φ_bic y < 0 →
        ρ_out y ∈ U_win ∧ Ψ_K (ρ_out y) = c_slit ∧ Φ_bic (ρ_out y) = -c_slit ∧ π₀ (ρ_out y) = π₀ y) :=
by
  classical
  intro ρ_step U_win M_K hc_slit hμ_pos _hComp_W hW_sub_intY hUwin_sub
    hInj_K1 hImg_K1 hCont_f2 hf2_bary hCont_Ψ hBounds_Ψ hZero_Ψ hGuard_Ψ
    hAbs_bic hBic_tet hCont_π hMaps_π hπ_bary hTet

  have hc01 : c_slit ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc_slit.1], by linarith [hc_slit.2]⟩
  have hc_le_34 : c_slit ≤ 3 / 4 := by linarith [hc_slit.2]

  
  
  
  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ (q : R3 × ℝ) (_ : q ∈ H), {x : R3 | inner ℝ q.1 x ≤ q.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hRaySlopeAndRoot :
      ∀ (S : Set R3) (cells : List PolyCell3) (Ψ : R3 → ℝ) (q₀ q₁ : R3),
        IsPolyCellPartition S cells →
        ContinuousOn Ψ S →
        (∀ H ∈ cells, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ y = inner ℝ w y + d) →
        (∀ H ∈ cells,
          (∃ y₀ ∈ polyCellSet H, Ψ y₀ < 1) →
          ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ y = inner ℝ w y + d) →
            (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀)) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • q₀ + s • q₁ ∈ S) →
        (∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, s₁ ≤ s₂ →
          min 1 (Ψ ((1 - s₁) • q₀ + s₁ • q₁) + (3 / 10 : ℝ) * (s₂ - s₁)) ≤
            Ψ ((1 - s₂) • q₀ + s₂ • q₁)) ∧
        (∀ c ∈ Set.Ioo (0 : ℝ) 1, Ψ q₀ = 0 → Ψ q₁ = 1 →
          ∃ s_star ∈ Set.Icc (0 : ℝ) 1,
            Ψ ((1 - s_star) • q₀ + s_star • q₁) = c ∧
            ∀ s ∈ Set.Icc (0 : ℝ) 1,
              min (1 - c) ((3 / 10 : ℝ) * |s - s_star|) ≤
                |Ψ ((1 - s) • q₀ + s • q₁) - c|) := by
    intro S cells Ψ q₀ q₁ hPart hCont hAff hSlope hSeg
    let γ : ℝ → R3 := fun s => (1 - s) • q₀ + s • q₁
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = q₀ := by simp [γ]
    have hγ1 : γ 1 = q₁ := by simp [γ]
    have hγ_diff : ∀ t s : ℝ, γ t - γ s = (t - s) • (q₁ - q₀) := by
      intro t s
      dsimp only [γ]
      simp only [sub_smul, smul_sub, one_smul]
      abel
    have hCont_Ψγ : ContinuousOn (fun s => Ψ (γ s)) (Set.Icc (0 : ℝ) 1) :=
      hCont.comp hCont_γ.continuousOn hSeg
    have hSlopeGlobal :
        ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, s₁ ≤ s₂ →
          min 1 (Ψ (γ s₁) + (3 / 10 : ℝ) * (s₂ - s₁)) ≤ Ψ (γ s₂) := by
      intro s₁ hs₁
      let θ : ℝ → ℝ := fun t => min 1 (Ψ (γ s₁) + (3 / 10 : ℝ) * (t - s₁))
      have hCont_θ : Continuous θ :=
        continuous_const.min
          (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      let E : Set ℝ := {s : ℝ | s ∈ Set.Icc s₁ 1 ∧ ∀ t ∈ Set.Icc s₁ s, θ t ≤ Ψ (γ t)}
      have hs₁_E : s₁ ∈ E := by
        refine ⟨⟨le_rfl, hs₁.2⟩, fun t ht => ?_⟩
        have hts : t = s₁ := le_antisymm ht.2 ht.1
        subst hts
        dsimp only [θ]
        rw [sub_self, mul_zero, add_zero]
        exact min_le_right 1 (Ψ (γ t))
      have hBdd_E : BddAbove E := bddAbove_Icc.mono (fun _ hs => hs.1)
      have hClosed_E : IsClosed E := by
        let I01 : Set ℝ := Set.Icc (0 : ℝ) 1
        let G_sub : Set ↥I01 := {u : ↥I01 | θ u.1 ≤ Ψ (γ u.1)}
        have hClosed_Gsub : IsClosed G_sub :=
          isClosed_le (hCont_θ.comp continuous_subtype_val)
            (hCont_Ψγ.comp_continuous continuous_subtype_val (fun u => u.2))
        let G : Set ℝ := {t : ℝ | t ∈ I01 ∧ θ t ≤ Ψ (γ t)}
        have hG_img : Subtype.val '' G_sub = G := by
          ext t
          simp [G_sub, G, and_comm]
        have hClosed_G : IsClosed G := by
          rw [← hG_img]
          exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hClosed_Gsub
        have hSub_EG : E ⊆ Set.Icc s₁ 1 ∩ G := by
          intro u hu
          exact ⟨hu.1, ⟨le_trans hs₁.1 hu.1.1, hu.1.2⟩, hu.2 u ⟨hu.1.1, le_rfl⟩⟩
        refine closure_subset_iff_isClosed.mp ?_
        intro s hs_cl
        have hs_IG : s ∈ Set.Icc s₁ 1 ∩ G :=
          closure_minimal hSub_EG (isClosed_Icc.inter hClosed_G) hs_cl
        refine ⟨hs_IG.1, fun t ht => ?_⟩
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hs_IG.2.2
        · let O_t : Set ℝ := {u : ℝ | t < u}
          have hOpen_Ot : IsOpen O_t := isOpen_lt continuous_const continuous_id
          obtain ⟨s', hs'_O, hs'_E⟩ := mem_closure_iff.mp hs_cl O_t hOpen_Ot hlt
          exact hs'_E.2 t ⟨ht.1, le_of_lt hs'_O⟩
      let s_max : ℝ := sSup E
      have hs_max_E : s_max ∈ E := hClosed_E.csSup_mem ⟨s₁, hs₁_E⟩ hBdd_E
      have hs_max_eq1 : s_max = 1 := by
        by_contra hne1
        have hlt1 : s_max < 1 := lt_of_le_of_ne hs_max_E.1.2 hne1
        let badCells : Finset PolyCell3 :=
          cells.toFinset.filter (fun H => γ s_max ∉ polyCellSet H)
        let B : Set ℝ := ⋃ H ∈ badCells, γ ⁻¹' polyCellSet H
        have hClosed_B : IsClosed B :=
          isClosed_biUnion_finset fun H _ => (hClosed_cell H).preimage hCont_γ
        have hs_not_B : s_max ∉ B := by
          intro hmem
          simp only [B, badCells, Set.mem_iUnion, Set.mem_preimage, Finset.mem_filter] at hmem
          rcases hmem with ⟨H, ⟨_, hnot⟩, hin⟩
          exact hnot hin
        obtain ⟨r, hr_pos, hBall⟩ :=
          Metric.isOpen_iff.mp hClosed_B.isOpen_compl s_max hs_not_B
        let δ : ℝ := min (1 - s_max) (r / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        let s_next : ℝ := s_max + δ
        have hs_next_E : s_next ∈ E := by
          have hs_next_le1 : s_next ≤ 1 := by
            dsimp only [s_next, δ]
            linarith [min_le_left (1 - s_max) (r / 2)]
          refine ⟨⟨by linarith [hs_max_E.1.1], hs_next_le1⟩, fun t ht => ?_⟩
          rcases le_or_gt t s_max with hle | hgt
          · exact hs_max_E.2 t ⟨ht.1, hle⟩
          · have ht_ball : t ∈ Metric.ball s_max r := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
              have hle_δ : t - s_max ≤ δ := by dsimp only [s_next] at ht; linarith [ht.2]
              have hδ_le_r2 : δ ≤ r / 2 := min_le_right _ _
              linarith
            have ht_not_B : t ∉ B := hBall ht_ball
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨le_trans hs₁.1 ht.1, le_trans ht.2 hs_next_le1⟩
            have hγt_S : γ t ∈ S := hSeg t ht_Icc
            rw [hPart.2.2] at hγt_S
            rcases hγt_S with ⟨H, hH_mem, hγt_H⟩
            have hγs_H : γ s_max ∈ polyCellSet H := by
              by_contra hnot_s
              have hH_bad : H ∈ badCells :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hH_mem, hnot_s⟩
              exact ht_not_B (Set.mem_biUnion hH_bad hγt_H)
            obtain ⟨w_H, d_H, hw_H⟩ := hAff H hH_mem
            by_cases hex : ∃ y₀ ∈ polyCellSet H, Ψ y₀ < 1
            · have hSl : (3 / 10 : ℝ) ≤ inner ℝ w_H (q₁ - q₀) :=
                hSlope H hH_mem hex w_H d_H hw_H
              have hDiffΨ : Ψ (γ t) - Ψ (γ s_max) = (t - s_max) * inner ℝ w_H (q₁ - q₀) := by
                rw [hw_H (γ t) hγt_H, hw_H (γ s_max) hγs_H]
                calc (inner ℝ w_H (γ t) + d_H) - (inner ℝ w_H (γ s_max) + d_H)
                    = inner ℝ w_H (γ t) - inner ℝ w_H (γ s_max) := by ring
                  _ = inner ℝ w_H (γ t - γ s_max) := (inner_sub_right _ _ _).symm
                  _ = inner ℝ w_H ((t - s_max) • (q₁ - q₀)) := by rw [hγ_diff]
                  _ = (t - s_max) * inner ℝ w_H (q₁ - q₀) := inner_smul_right _ _ _
              have hStep : (3 / 10 : ℝ) * (t - s_max) ≤ Ψ (γ t) - Ψ (γ s_max) := by
                rw [hDiffΨ]
                nlinarith
              have hBase : θ s_max ≤ Ψ (γ s_max) :=
                hs_max_E.2 s_max ⟨hs_max_E.1.1, le_rfl⟩
              dsimp only [θ] at hBase ⊢
              rcases le_total 1 (Ψ (γ s₁) + (3 / 10 : ℝ) * (s_max - s₁)) with h1 | h2
              · rw [min_eq_left h1] at hBase
                exact le_trans (min_le_left _ _) (by linarith)
              · rw [min_eq_right h2] at hBase
                exact le_trans (min_le_right _ _) (by linarith)
            · exact le_trans (min_le_left _ _) (not_lt.mp fun hlt => hex ⟨γ t, hγt_H, hlt⟩)
        have hle_sup : s_next ≤ s_max := le_csSup hBdd_E hs_next_E
        linarith
      intro s₂ hs₂ hs₁₂
      have h1_E : (1 : ℝ) ∈ E := hs_max_eq1 ▸ hs_max_E
      exact h1_E.2 s₂ ⟨hs₁₂, hs₂.2⟩
    refine ⟨hSlopeGlobal, ?_⟩
    intro c hc hΨ0 hΨ1
    have hc_in : c ∈ Set.Icc (Ψ (γ 0)) (Ψ (γ 1)) := by
      rw [hγ0, hγ1, hΨ0, hΨ1]
      exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    obtain ⟨s_star, hs_star, hΨ_star⟩ :=
      intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hCont_Ψγ hc_in
    dsimp only at hΨ_star
    refine ⟨s_star, hs_star, hΨ_star, fun s hs => ?_⟩
    rcases le_total s s_star with hle | hge
    · have hSl := hSlopeGlobal s hs s_star hs_star hle
      rw [hΨ_star] at hSl
      have hlin : Ψ (γ s) + (3 / 10 : ℝ) * (s_star - s) ≤ c := by
        rcases le_total 1 (Ψ (γ s) + (3 / 10 : ℝ) * (s_star - s)) with h1 | h2
        · rw [min_eq_left h1] at hSl
          linarith [hc.2]
        · rwa [min_eq_right h2] at hSl
      have habs1 : |s - s_star| = s_star - s := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have habs2 : c - Ψ (γ s) ≤ |Ψ (γ s) - c| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      refine le_trans (min_le_right _ _) ?_
      rw [habs1]
      dsimp only [γ] at hlin habs2
      linarith
    · have hSl := hSlopeGlobal s_star hs_star s hs hge
      rw [hΨ_star] at hSl
      have habs1 : |s - s_star| = s - s_star := abs_of_nonneg (by linarith)
      have habs2 : Ψ (γ s) - c ≤ |Ψ (γ s) - c| := le_abs_self _
      rcases le_total 1 (c + (3 / 10 : ℝ) * (s - s_star)) with h1 | h2
      · rw [min_eq_left h1] at hSl
        dsimp only [γ] at hSl habs2
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right h2] at hSl
        refine le_trans (min_le_right _ _) ?_
        rw [habs1]
        dsimp only [γ] at hSl habs2
        linarith

  
  
  
  have hZero_f2 : ∀ y ∈ W_core, y ∈ F_core ↔ f₂_fn y = 0 := by
    intro y hyW
    constructor
    · intro hyF
      have hΨ0 : Ψ_K y = 0 := (hZero_Ψ y hyW).mpr hyF
      have hb := hBounds_Ψ y hyW
      linarith
    · intro hf2
      have hy_img : y ∈ K₁.geomMap '' K₁.carrier := hImg_K1.symm ▸ hyW
      rcases hy_img with ⟨w, hw_car, rfl⟩
      have hsum0 : ∑ u ∈ Finset.univ \ V_S₁, w u = 0 := by
        rw [← hf2_bary w hw_car, hf2]
      rcases hw_car with ⟨t₁, ht₁, hw_tet⟩
      have hw_car' : w ∈ K₁.carrier := ⟨t₁, ht₁, hw_tet⟩
      have hw_zero_out : ∀ u ∈ Finset.univ \ V_S₁, w u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw_tet.1 u)).mp hsum0
      have hπ_eq : π₀ (K₁.geomMap w) = K₁.geomMap w := by
        rw [hπ_bary w hw_car' (by linarith)]
        congr 1
        ext u
        rw [hf2, sub_zero, div_one]
        by_cases hu : u ∈ V_S₁
        · simp [hu]
        · have hu_diff : u ∈ Finset.univ \ V_S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
          simp [hu, hw_zero_out u hu_diff]
      rw [← hπ_eq]
      exact hMaps_π ⟨hyW, by linarith⟩

  have hSubSimp : ∀ {s₁ s₂ : Finset (Fin K₁.n)}, s₁ ⊆ s₂ →
      simplexCarrier K₁.n s₁ ⊆ simplexCarrier K₁.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hsub h))⟩

  have hLin_gm : ∀ (a b : ℝ) (x y : Fin K₁.n → ℝ),
      K₁.geomMap (a • x + b • y) = a • K₁.geomMap x + b • K₁.geomMap y := by
    intro a b x y
    unfold CombMan3.geomMap
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]

  have hCont_gm : Continuous K₁.geomMap := by
    unfold CombMan3.geomMap
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

  have hComp_simp : ∀ s : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n s) := by
    intro s
    let B_pi : Set (Fin K₁.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_B : IsCompact B_pi := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hEq : simplexCarrier K₁.n s =
        ({w : Fin K₁.n → ℝ | ∀ i, 0 ≤ w i} ∩ {w : Fin K₁.n → ℝ | ∑ i, w i = 1}) ∩
          {w : Fin K₁.n → ℝ | ∀ i, i ∉ s → w i = 0} := by
      ext w
      simp only [simplexCarrier, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    have hClosed_1 : IsClosed {w : Fin K₁.n → ℝ | ∀ i, 0 ≤ w i} := by
      have h1 : {w : Fin K₁.n → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin K₁.n, {w | 0 ≤ w i} := by
        ext w; simp
      rw [h1]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hClosed_2 : IsClosed {w : Fin K₁.n → ℝ | ∑ i, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hClosed_3 : IsClosed {w : Fin K₁.n → ℝ | ∀ i, i ∉ s → w i = 0} := by
      have h3 : {w : Fin K₁.n → ℝ | ∀ i, i ∉ s → w i = 0} =
          ⋂ (i : Fin K₁.n) (_ : i ∉ s), {w | w i = 0} := by
        ext w; simp
      rw [h3]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hClosed_simp : IsClosed (simplexCarrier K₁.n s) := by
      rw [hEq]
      exact (hClosed_1.inter hClosed_2).inter hClosed_3
    refine IsCompact.of_isClosed_subset hComp_B hClosed_simp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin K₁.n, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hComp_car : IsCompact K₁.carrier := by
    have hEq : K₁.carrier = ⋃ t ∈ K₁.tets.toFinset, simplexCarrier K₁.n (tetFinset t) := by
      ext w
      simp [CombMan3.carrier]
    rw [hEq]
    exact K₁.tets.toFinset.isCompact_biUnion fun t _ => hComp_simp (tetFinset t)

  have : CompactSpace ↥K₁.carrier := isCompact_iff_compactSpace.mp hComp_car

  have hBij_gm : Set.BijOn K₁.geomMap K₁.carrier W_core :=
    ⟨fun w hw => hImg_K1 ▸ ⟨w, hw, rfl⟩, hInj_K1, fun y hy => by rwa [← hImg_K1] at hy⟩

  let e_gm : ↥K₁.carrier ≃ ↥W_core := Set.BijOn.equiv K₁.geomMap hBij_gm
  have hCont_egm : Continuous e_gm :=
    continuous_induced_rng.mpr (hCont_gm.comp continuous_subtype_val)
  let hHomeo : ↥K₁.carrier ≃ₜ ↥W_core := Continuous.homeoOfEquivCompactToT2 hCont_egm

  let w_of : R3 → (Fin K₁.n → ℝ) :=
    fun y => if hy : y ∈ W_core then (hHomeo.symm ⟨y, hy⟩).1 else 0

  have hCont_wof : ContinuousOn w_of W_core := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hEq : W_core.domRestrict w_of = fun x : ↥W_core => (hHomeo.symm x).1 := by
      ext x i
      dsimp only [Set.domRestrict, w_of]
      simp only [x.2, ↓reduceDIte]
    rw [hEq]
    exact continuous_subtype_val.comp hHomeo.symm.continuous

  have hwof_mem : ∀ y ∈ W_core, w_of y ∈ K₁.carrier := by
    intro y hy
    dsimp only [w_of]
    simp only [hy, ↓reduceDIte]
    exact (hHomeo.symm ⟨y, hy⟩).2

  have hwof_gm : ∀ y ∈ W_core, K₁.geomMap (w_of y) = y := by
    intro y hy
    dsimp only [w_of]
    simp only [hy, ↓reduceDIte]
    have happ : hHomeo (hHomeo.symm ⟨y, hy⟩) = ⟨y, hy⟩ := hHomeo.apply_symm_apply ⟨y, hy⟩
    exact congrArg Subtype.val happ

  let q₁_of : R3 → R3 :=
    fun y => K₁.geomMap (fun u => if u ∈ V_S₁ then 0 else w_of y u / f₂_fn y)

  have hCont_q1 : ContinuousOn q₁_of {y : R3 | y ∈ W_core ∧ 0 < f₂_fn y} := by
    let D_pos : Set R3 := {y : R3 | y ∈ W_core ∧ 0 < f₂_fn y}
    change ContinuousOn (fun y => ∑ u : Fin K₁.n,
      (if u ∈ V_S₁ then (0 : ℝ) else w_of y u / f₂_fn y) • K₁.pos u) D_pos
    refine continuousOn_finsetSum Finset.univ fun u _ => ?_
    by_cases hu : u ∈ V_S₁
    · simp only [hu, ↓reduceIte, zero_smul]
      exact continuousOn_const
    · simp only [hu, ↓reduceIte]
      have h1 : ContinuousOn (fun y => w_of y u) D_pos :=
        (continuous_apply u).comp_continuousOn (hCont_wof.mono fun _ hy => hy.1)
      have h2 : ContinuousOn f₂_fn D_pos := hCont_f2.mono fun _ hy => hy.1
      exact (h1.div h2 fun _ hy => ne_of_gt hy.2).smul continuousOn_const

  have hJoin :
      ∀ y ∈ W_core, 0 < f₂_fn y → f₂_fn y < 1 →
        ∃ t₁ ∈ K₁.tets,
          let S_tet := K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁)
          y ∈ S_tet ∧
          π₀ y ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) ∧
          q₁_of y ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) ∧
          y = (1 - f₂_fn y) • π₀ y + f₂_fn y • q₁_of y ∧
          Ψ_K (π₀ y) = 0 ∧
          Ψ_K (q₁_of y) = 1 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            let z := (1 - s) • π₀ y + s • q₁_of y
            z ∈ S_tet ∧
            z ∈ W_core ∧
            f₂_fn z = s ∧
            (s < 1 → π₀ z = π₀ y) ∧
            (0 < s → Ψ_K y ≤ 3 / 4 → Ψ_K z ≤ 3 / 4 →
              (0 < Φ_bic y → Φ_bic z = Ψ_K z) ∧
              (Φ_bic y < 0 → Φ_bic z = -Ψ_K z)) := by
    intro y hyW hf2_pos hf2_lt1
    let w := w_of y
    have hw_car : w ∈ K₁.carrier := hwof_mem y hyW
    have hw_gm : K₁.geomMap w = y := hwof_gm y hyW
    obtain ⟨t₁, ht₁, hw_tet⟩ := hw_car
    have hw_car' : w ∈ K₁.carrier := ⟨t₁, ht₁, hw_tet⟩
    let f₂ := f₂_fn y
    have hf2_ne0 : f₂ ≠ 0 := ne_of_gt hf2_pos
    have h1mf2_pos : 0 < 1 - f₂ := by dsimp only [f₂]; linarith
    have h1mf2_ne0 : 1 - f₂ ≠ 0 := ne_of_gt h1mf2_pos
    have hw_sum_out : ∑ u ∈ Finset.univ \ V_S₁, w u = f₂ := by
      have hb := hf2_bary w hw_car'
      rw [hw_gm] at hb
      exact hb.symm
    have hw_sum_in : ∑ u ∈ V_S₁, w u = 1 - f₂ := by
      have hsplit := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := w)
      rw [hw_sum_out, hw_tet.2.1] at hsplit
      linarith
    let w₀ : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then w u / (1 - f₂) else 0
    let w₁ : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w u / f₂
    have hw₀_simp : w₀ ∈ simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) := by
      refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
      · dsimp only [w₀]
        by_cases h : u ∈ V_S₁
        · simp only [h, ↓reduceIte]; exact div_nonneg (hw_tet.1 u) (le_of_lt h1mf2_pos)
        · simp [h]
      · dsimp only [w₀]
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, hw_sum_in,
          div_self h1mf2_ne0]
      · dsimp only [w₀]
        by_cases h : u ∈ V_S₁
        · have hnot_tet : u ∉ tetFinset t₁ := fun ht => hu (Finset.mem_inter.mpr ⟨ht, h⟩)
          simp [h, hw_tet.2.2 u hnot_tet]
        · simp [h]
    have hw₁_simp : w₁ ∈ simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) := by
      refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
      · dsimp only [w₁]
        by_cases h : u ∈ V_S₁
        · simp [h]
        · simp only [h, ↓reduceIte]; exact div_nonneg (hw_tet.1 u) (le_of_lt hf2_pos)
      · have hEqSum : ∑ u : Fin K₁.n, w₁ u = ∑ u ∈ Finset.univ \ V_S₁, w u / f₂ := by
          have hIte : (fun u : Fin K₁.n => w₁ u) =
              fun u => if u ∈ Finset.univ \ V_S₁ then w u / f₂ else 0 := by
            ext u
            dsimp only [w₁]
            simp [Finset.mem_sdiff]
          rw [hIte, Finset.sum_ite_mem, Finset.univ_inter]
        rw [hEqSum, ← Finset.sum_div, hw_sum_out, div_self hf2_ne0]
      · dsimp only [w₁]
        by_cases h : u ∈ V_S₁
        · simp [h]
        · have hnot_tet : u ∉ tetFinset t₁ := fun ht => hu (Finset.mem_sdiff.mpr ⟨ht, h⟩)
          simp [h, hw_tet.2.2 u hnot_tet]
    have hw₀_tet : w₀ ∈ simplexCarrier K₁.n (tetFinset t₁) :=
      hSubSimp Finset.inter_subset_left hw₀_simp
    have hw₁_tet : w₁ ∈ simplexCarrier K₁.n (tetFinset t₁) :=
      hSubSimp Finset.sdiff_subset hw₁_simp
    have hw₀_car : w₀ ∈ K₁.carrier := ⟨t₁, ht₁, hw₀_tet⟩
    have hw₁_car : w₁ ∈ K₁.carrier := ⟨t₁, ht₁, hw₁_tet⟩
    have hπ_eq_gm : π₀ y = K₁.geomMap w₀ := by
      rw [← hw_gm, hπ_bary w hw_car' (by rw [hw_gm]; exact hf2_lt1)]
      congr 1
      ext u
      rw [hw_gm]
    have hq1_eq_gm : q₁_of y = K₁.geomMap w₁ := rfl
    have hw_comb : (1 - f₂) • w₀ + f₂ • w₁ = w := by
      ext u
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₀, w₁]
      by_cases h : u ∈ V_S₁
      · simp [h, mul_div_cancel₀ _ h1mf2_ne0]
      · simp [h, mul_div_cancel₀ _ hf2_ne0]
    have hy_comb : y = (1 - f₂) • π₀ y + f₂ • q₁_of y := by
      rw [hπ_eq_gm, hq1_eq_gm, ← hLin_gm, hw_comb, hw_gm]
    have hπ_W : π₀ y ∈ W_core := by
      rw [← hImg_K1, hπ_eq_gm]
      exact ⟨w₀, hw₀_car, rfl⟩
    have hq1_W : q₁_of y ∈ W_core := by
      rw [← hImg_K1, hq1_eq_gm]
      exact ⟨w₁, hw₁_car, rfl⟩
    have hΨ_π0 : Ψ_K (π₀ y) = 0 :=
      (hZero_Ψ (π₀ y) hπ_W).mpr (hMaps_π ⟨hyW, hf2_lt1⟩)
    have hf2_q1 : f₂_fn (q₁_of y) = 1 := by
      rw [hq1_eq_gm, hf2_bary w₁ hw₁_car]
      calc ∑ u ∈ Finset.univ \ V_S₁, w₁ u
          = ∑ u : Fin K₁.n, w₁ u :=
            Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not => by
              have huV : u ∈ V_S₁ := by
                by_contra h
                exact hu_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
              dsimp only [w₁]
              simp [huV]
        _ = 1 := hw₁_tet.2.1
    have hΨ_q1 : Ψ_K (q₁_of y) = 1 := by
      have hb := hBounds_Ψ (q₁_of y) hq1_W
      linarith
    refine ⟨t₁, ht₁, ?_⟩
    dsimp only
    refine ⟨⟨w, hw_tet, hw_gm⟩, ⟨w₀, hw₀_simp, hπ_eq_gm.symm⟩,
      ⟨w₁, hw₁_simp, hq1_eq_gm.symm⟩, hy_comb, hΨ_π0, hΨ_q1, ?_⟩
    intro s hs
    let ws : Fin K₁.n → ℝ := (1 - s) • w₀ + s • w₁
    have hws_tet : ws ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
      · dsimp only [ws, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (by linarith [hs.2]) (hw₀_tet.1 u))
          (mul_nonneg hs.1 (hw₁_tet.1 u))
      · dsimp only [ws, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hw₀_tet.2.1, hw₁_tet.2.1]
        ring
      · dsimp only [ws, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hw₀_tet.2.2 u hu, hw₁_tet.2.2 u hu]
        ring
    have hws_car : ws ∈ K₁.carrier := ⟨t₁, ht₁, hws_tet⟩
    let z : R3 := (1 - s) • π₀ y + s • q₁_of y
    have hws_gm : K₁.geomMap ws = z := by
      dsimp only [ws, z]
      rw [hLin_gm, hπ_eq_gm, hq1_eq_gm]
    have hz_Stet : z ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) :=
      ⟨ws, hws_tet, hws_gm⟩
    have hz_W : z ∈ W_core := by
      rw [← hImg_K1]
      exact ⟨ws, hws_car, hws_gm⟩
    have hf2_z : f₂_fn z = s := by
      rw [← hws_gm, hf2_bary ws hws_car]
      have hEq : ∑ u ∈ Finset.univ \ V_S₁, ws u = ∑ u ∈ Finset.univ \ V_S₁, s * w₁ u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_not : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
        dsimp only [ws, w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [hu_not]
      rw [hEq, ← Finset.mul_sum]
      have h1_sum : ∑ u ∈ Finset.univ \ V_S₁, w₁ u = 1 := by
        rw [← hf2_bary w₁ hw₁_car, ← hq1_eq_gm, hf2_q1]
      rw [h1_sum, mul_one]
    refine ⟨hz_Stet, hz_W, hf2_z, ?_, ?_⟩
    · intro hs_lt1
      have h1ms_ne0 : 1 - s ≠ 0 := by linarith
      change π₀ z = π₀ y
      rw [← hws_gm, hπ_bary ws hws_car (by rw [hws_gm, hf2_z]; exact hs_lt1), hπ_eq_gm]
      congr 1
      ext u
      rw [hws_gm, hf2_z]
      by_cases hu : u ∈ V_S₁
      · dsimp only [ws, w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [hu, mul_div_cancel_left₀ _ h1ms_ne0]
      · dsimp only [w₀]
        simp [hu]
    · intro hs_pos hΨy_34 hΨz_34
      obtain ⟨σ_t, hσ_t⟩ := hBic_tet t₁ ht₁
      have hBic_y : Φ_bic y = σ_t * Ψ_K y := by
        have h := hσ_t w hw_tet
        dsimp only at h
        rw [hw_gm] at h
        exact h hΨy_34 hf2_pos
      have hBic_z : Φ_bic z = σ_t * Ψ_K z := by
        have h := hσ_t ws hws_tet
        dsimp only at h
        rw [hws_gm] at h
        exact h hΨz_34 (by rw [hf2_z]; exact hs_pos)
      have habs_y : |Φ_bic y| = Ψ_K y := hAbs_bic y hyW hΨy_34
      constructor
      · intro hpos_bic
        have hΨy_eq : Ψ_K y = Φ_bic y := by
          rw [← habs_y, abs_of_pos hpos_bic]
        have hσ_eq1 : σ_t = 1 := by
          have hmul : (σ_t - 1) * Φ_bic y = 0 := by
            rw [sub_mul, one_mul]
            rw [hΨy_eq] at hBic_y
            linarith
          rcases mul_eq_zero.mp hmul with h0 | h0
          · linarith
          · linarith
        change Φ_bic z = Ψ_K z
        rw [hBic_z, hσ_eq1, one_mul]
      · intro hneg_bic
        have hΨy_eq : Ψ_K y = -Φ_bic y := by
          rw [← habs_y, abs_of_neg hneg_bic]
        have hσ_eqm1 : σ_t = -1 := by
          have hmul : (σ_t + 1) * Φ_bic y = 0 := by
            rw [add_mul, one_mul]
            have h1 : σ_t * Φ_bic y = -Φ_bic y := by
              calc σ_t * Φ_bic y = -(σ_t * (-Φ_bic y)) := by ring
                _ = -(σ_t * Ψ_K y) := by rw [← hΨy_eq]
                _ = -Φ_bic y := by rw [← hBic_y]
            linarith
          rcases mul_eq_zero.mp hmul with h0 | h0
          · linarith
          · linarith
        change Φ_bic z = -Ψ_K z
        rw [hBic_z, hσ_eqm1, neg_one_mul]

  
  have hStet_sub_W : ∀ t₁ ∈ K₁.tets,
      K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ⊆ W_core := by
    rintro t₁ ht₁ _ ⟨w, hw, rfl⟩
    rw [← hImg_K1]
    exact ⟨w, ⟨t₁, ht₁, hw⟩, rfl⟩

  let D_low : Set R3 := {y : R3 | y ∈ W_core \ F_core ∧ Ψ_K y ≤ c_slit}

  have hDlow_f2 : ∀ y ∈ D_low, 0 < f₂_fn y ∧ f₂_fn y < 1 := by
    intro y ⟨⟨hyW, hy_notF⟩, hΨ_le⟩
    have hf2_ne0 : f₂_fn y ≠ 0 := fun h0 => hy_notF ((hZero_f2 y hyW).mpr h0)
    have hb := hBounds_Ψ y hyW
    refine ⟨lt_of_le_of_ne hb.1 hf2_ne0.symm, ?_⟩
    linarith [hc01.2]

  have hDlow_exists_root :
      ∀ y ∈ D_low,
        ∃ s_star ∈ Set.Icc (0 : ℝ) 1,
          Ψ_K ((1 - s_star) • π₀ y + s_star • q₁_of y) = c_slit ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            min (1 - c_slit) ((3 / 10 : ℝ) * |s - s_star|) ≤
              |Ψ_K ((1 - s) • π₀ y + s • q₁_of y) - c_slit| := by
    intro y hyD
    obtain ⟨hf2_pos, hf2_lt1⟩ := hDlow_f2 y hyD
    obtain ⟨t₁, ht₁, _, hπ_in, hq1_in, _, hΨ0, hΨ1, hRayProps⟩ :=
      hJoin y hyD.1.1 hf2_pos hf2_lt1
    obtain ⟨hPart_t, _, _, _, hAff_t, hSlope_t⟩ := hTet t₁ ht₁
    let S_tet := K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁)
    have hSR := hRaySlopeAndRoot S_tet (cellsOfTet₁ t₁) Ψ_K (π₀ y) (q₁_of y)
      hPart_t (hCont_Ψ.mono (hStet_sub_W t₁ ht₁)) hAff_t
      (fun H hH hex w d hwd => hSlope_t H hH hex w d hwd (π₀ y) hπ_in (q₁_of y) hq1_in)
      (fun s hs => (hRayProps s hs).1)
    exact hSR.2 c_slit hc01 hΨ0 hΨ1

  
  
  
  let s_star : R3 → ℝ :=
    fun y => if hy : y ∈ D_low then Classical.choose (hDlow_exists_root y hy) else 0

  have hs_star_spec :
      ∀ y ∈ D_low,
        s_star y ∈ Set.Icc (0 : ℝ) 1 ∧
        Ψ_K ((1 - s_star y) • π₀ y + s_star y • q₁_of y) = c_slit ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          min (1 - c_slit) ((3 / 10 : ℝ) * |s - s_star y|) ≤
            |Ψ_K ((1 - s) • π₀ y + s • q₁_of y) - c_slit| := by
    intro y hy
    dsimp only [s_star]
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hDlow_exists_root y hy)

  let ρ_low : R3 → R3 := fun y => (1 - s_star y) • π₀ y + s_star y • q₁_of y
  let ρ_out : R3 → R3 := fun y => if y ∈ D_low then ρ_low y else y

  have hCont_π_Dlow : ContinuousOn π₀ D_low :=
    hCont_π.mono fun y hy => ⟨hy.1.1, (hDlow_f2 y hy).2⟩
  have hCont_q1_Dlow : ContinuousOn q₁_of D_low :=
    hCont_q1.mono fun y hy => ⟨hy.1.1, (hDlow_f2 y hy).1⟩

  have hRay_in_W : ∀ y ∈ D_low, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • π₀ y + s • q₁_of y ∈ W_core := by
    intro y hy s hs
    obtain ⟨hf2_pos, hf2_lt1⟩ := hDlow_f2 y hy
    obtain ⟨_, _, _, _, _, _, _, _, hRayProps⟩ := hJoin y hy.1.1 hf2_pos hf2_lt1
    exact (hRayProps s hs).2.1

  have hCont_sstar : ContinuousOn s_star D_low := by
    intro y₀ hy₀
    let s₀ : ℝ := s_star y₀
    have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := (hs_star_spec y₀ hy₀).1
    let γ_s0 : R3 → R3 := fun y => (1 - s₀) • π₀ y + s₀ • q₁_of y
    let g : R3 → ℝ := fun y => Ψ_K (γ_s0 y)
    have hCont_γs0 : ContinuousOn γ_s0 D_low :=
      ((continuousOn_const : ContinuousOn (fun _ => 1 - s₀) D_low).smul hCont_π_Dlow).add
        ((continuousOn_const : ContinuousOn (fun _ => s₀) D_low).smul hCont_q1_Dlow)
    have hMaps_γs0 : Set.MapsTo γ_s0 D_low W_core := fun y hy => hRay_in_W y hy s₀ hs₀_Icc
    have hg_at : ContinuousWithinAt g D_low y₀ := (hCont_Ψ.comp hCont_γs0 hMaps_γs0) y₀ hy₀
    have hg_y0 : g y₀ = c_slit := (hs_star_spec y₀ hy₀).2.1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let η : ℝ := min ((1 - c_slit) / 2) ((3 / 10 : ℝ) * ε)
    have hη_pos : 0 < η := lt_min (by linarith [hc01.2]) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hg_at η hη_pos
    refine ⟨δ, hδ_pos, fun y hyD hdist => ?_⟩
    have hg_lt : |g y - c_slit| < η := by
      have hd := hδ hyD hdist
      rwa [Real.dist_eq, hg_y0] at hd
    have hcoerc := (hs_star_spec y hyD).2.2 s₀ hs₀_Icc
    have hmin_lt : min (1 - c_slit) ((3 / 10 : ℝ) * |s₀ - s_star y|) < η :=
      lt_of_le_of_lt hcoerc hg_lt
    have hη_le1 : η ≤ (1 - c_slit) / 2 := min_le_left _ _
    have hη_le2 : η ≤ (3 / 10 : ℝ) * ε := min_le_right _ _
    have hbranch : (3 / 10 : ℝ) * |s₀ - s_star y| < η := by
      rcases le_total (1 - c_slit) ((3 / 10 : ℝ) * |s₀ - s_star y|) with h1 | h2
      · rw [min_eq_left h1] at hmin_lt
        linarith [hc01.2]
      · rwa [min_eq_right h2] at hmin_lt
    rw [Real.dist_eq, abs_sub_comm]
    change |s₀ - s_star y| < ε
    linarith

  have hCont_ρlow : ContinuousOn ρ_low D_low :=
    ((continuousOn_const.sub hCont_sstar).smul hCont_π_Dlow).add
      (hCont_sstar.smul hCont_q1_Dlow)

  have hSeam : ∀ y ∈ D_low, Ψ_K y = c_slit → ρ_low y = y := by
    intro y hyD hΨ_eq
    obtain ⟨hf2_pos, hf2_lt1⟩ := hDlow_f2 y hyD
    obtain ⟨_, _, _, _, _, hy_comb, _, _, _⟩ := hJoin y hyD.1.1 hf2_pos hf2_lt1
    have hf2_Icc : f₂_fn y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hf2_pos, le_of_lt hf2_lt1⟩
    have hcoerc := (hs_star_spec y hyD).2.2 (f₂_fn y) hf2_Icc
    rw [← hy_comb, hΨ_eq, sub_self, abs_zero] at hcoerc
    have h310_le0 : (3 / 10 : ℝ) * |f₂_fn y - s_star y| ≤ 0 := by
      rcases le_total (1 - c_slit) ((3 / 10 : ℝ) * |f₂_fn y - s_star y|) with h1 | h2
      · rw [min_eq_left h1] at hcoerc
        linarith [hc01.2]
      · rwa [min_eq_right h2] at hcoerc
    have habs_eq0 : |f₂_fn y - s_star y| = 0 :=
      le_antisymm (by linarith) (abs_nonneg _)
    have hs_eq : s_star y = f₂_fn y := by
      linarith [abs_eq_zero.mp habs_eq0]
    dsimp only [ρ_low]
    rw [hs_eq, ← hy_comb]

  have hCont_ρout : ContinuousOn ρ_out (W_core \ F_core) := by
    let A : Set R3 := W_core \ F_core
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    let f_X : ↥A → R3 := A.domRestrict ρ_out
    have hCont_ΨX : Continuous (fun x : ↥A => Ψ_K x.1) :=
      hCont_Ψ.comp_continuous continuous_subtype_val (fun x => x.2.1)
    let C₁ : Set ↥A := {x : ↥A | Ψ_K x.1 ≤ c_slit}
    let C₂ : Set ↥A := {x : ↥A | c_slit ≤ Ψ_K x.1}
    have hClosed_C1 : IsClosed C₁ := isClosed_le hCont_ΨX continuous_const
    have hClosed_C2 : IsClosed C₂ := isClosed_le continuous_const hCont_ΨX
    have hUnion : C₁ ∪ C₂ = Set.univ := by
      ext x
      simp [C₁, C₂, le_total]
    have hCont_C1 : ContinuousOn f_X C₁ := by
      have hBase : ContinuousOn (fun x : ↥A => ρ_low x.1) C₁ :=
        hCont_ρlow.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.2, hx⟩)
      refine hBase.congr fun x hx => ?_
      have hd : x.1 ∈ D_low := ⟨x.2, hx⟩
      dsimp only [f_X, Set.domRestrict, ρ_out]
      simp only [hd, ↓reduceIte]
    have hCont_C2 : ContinuousOn f_X C₂ := by
      refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
      dsimp only [f_X, Set.domRestrict, ρ_out]
      by_cases hd : x.1 ∈ D_low
      · simp only [hd, ↓reduceIte]
        exact hSeam x.1 hd (le_antisymm hd.2 hx)
      · simp only [hd, ↓reduceIte]
    have hCont_univ : ContinuousOn f_X Set.univ := by
      rw [← hUnion]
      exact hCont_C1.union_of_isClosed hCont_C2 hClosed_C1 hClosed_C2
    exact continuousOn_univ.mp hCont_univ

  have hMaps_ρout : Set.MapsTo ρ_out (W_core \ F_core) M_K := by
    intro y hyA
    dsimp only [ρ_out]
    by_cases hd : y ∈ D_low
    · simp only [hd, ↓reduceIte]
      have hsp := hs_star_spec y hd
      exact ⟨hRay_in_W y hd (s_star y) hsp.1, le_of_eq hsp.2.1.symm⟩
    · simp only [hd, ↓reduceIte]
      have hgt : c_slit < Ψ_K y := by
        by_contra hnot
        exact hd ⟨hyA, not_lt.mp hnot⟩
      exact ⟨hyA.1, le_of_lt hgt⟩

  have hId_ρout : ∀ y ∈ M_K, ρ_out y = y := by
    intro y hyM
    dsimp only [ρ_out]
    by_cases hd : y ∈ D_low
    · simp only [hd, ↓reduceIte]
      exact hSeam y hd (le_antisymm hd.2 hyM.2)
    · simp only [hd, ↓reduceIte]

  
  
  
  have hNotInt_MK : ∀ y ∈ W_core, Ψ_K y = c_slit → y ∉ interior M_K := by
    intro y hyW hΨ_eq hy_int
    have hy_notF : y ∉ F_core := by
      intro hyF
      have h0 := (hZero_Ψ y hyW).mpr hyF
      linarith [hc01.1]
    have hyD : y ∈ D_low := ⟨⟨hyW, hy_notF⟩, le_of_eq hΨ_eq⟩
    obtain ⟨hf2_pos, hf2_lt1⟩ := hDlow_f2 y hyD
    obtain ⟨t₁, ht₁, _, hπ_in, hq1_in, hy_comb, _, _, hRayProps⟩ :=
      hJoin y hyW hf2_pos hf2_lt1
    obtain ⟨hPart_t, _, _, _, hAff_t, hSlope_t⟩ := hTet t₁ ht₁
    let S_tet := K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁)
    have hSl_fn := (hRaySlopeAndRoot S_tet (cellsOfTet₁ t₁) Ψ_K (π₀ y) (q₁_of y)
      hPart_t (hCont_Ψ.mono (hStet_sub_W t₁ ht₁)) hAff_t
      (fun H hH hex w d hwd => hSlope_t H hH hex w d hwd (π₀ y) hπ_in (q₁_of y) hq1_in)
      (fun s hs => (hRayProps s hs).1)).1
    obtain ⟨r, hr_pos, hBall⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
    let L_seg : ℝ := ‖q₁_of y - π₀ y‖ + 1
    have hL_pos : 0 < L_seg := by dsimp only [L_seg]; linarith [norm_nonneg (q₁_of y - π₀ y)]
    let δ_s : ℝ := min (f₂_fn y) (r / (2 * L_seg))
    have hδs_pos : 0 < δ_s := lt_min hf2_pos (div_pos hr_pos (by linarith))
    let s₁ : ℝ := f₂_fn y - δ_s
    have hs₁_Icc : s₁ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [s₁, δ_s]; linarith [min_le_left (f₂_fn y) (r / (2 * L_seg))]
      · dsimp only [s₁]; linarith
    have hf2_Icc : f₂_fn y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hf2_pos, le_of_lt hf2_lt1⟩
    let z₁ : R3 := (1 - s₁) • π₀ y + s₁ • q₁_of y
    have hz₁_diff : z₁ - y = (-δ_s) • (q₁_of y - π₀ y) := by
      conv_lhs => rhs; rw [hy_comb]
      dsimp only [z₁, s₁]
      simp only [sub_smul, smul_sub, neg_smul, one_smul]
      abel
    have hz₁_ball : z₁ ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, hz₁_diff, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos hδs_pos]
      have hlt_L : δ_s * ‖q₁_of y - π₀ y‖ < δ_s * L_seg :=
        mul_lt_mul_of_pos_left (by dsimp only [L_seg]; linarith) hδs_pos
      have hle_r2 : δ_s * L_seg ≤ r / 2 := by
        have hδ_le : δ_s ≤ r / (2 * L_seg) := min_le_right _ _
        calc δ_s * L_seg ≤ (r / (2 * L_seg)) * L_seg :=
              mul_le_mul_of_nonneg_right hδ_le (le_of_lt hL_pos)
          _ = r / 2 := by
              have hne : L_seg ≠ 0 := ne_of_gt hL_pos
              field_simp [hne]
      linarith
    have hz₁_MK : z₁ ∈ M_K := hBall hz₁_ball
    have hSl_step := hSl_fn s₁ hs₁_Icc (f₂_fn y) hf2_Icc (by dsimp only [s₁]; linarith)
    rw [← hy_comb, hΨ_eq] at hSl_step
    have hf2_sub_s1 : f₂_fn y - s₁ = δ_s := by dsimp only [s₁]; ring
    rw [hf2_sub_s1] at hSl_step
    rcases le_total 1 (Ψ_K z₁ + (3 / 10 : ℝ) * δ_s) with h1 | h2
    · rw [min_eq_left h1] at hSl_step
      linarith [hc01.2]
    · rw [min_eq_right h2] at hSl_step
      linarith [hz₁_MK.2]

  have hUwin_both :
      ∀ y ∈ U_win, Ψ_K y ≤ c_slit → Φ_bic y ≠ 0 →
        ρ_out y ∈ U_win ∧
        Ψ_K (ρ_out y) = c_slit ∧
        π₀ (ρ_out y) = π₀ y ∧
        (0 < Φ_bic y → Φ_bic (ρ_out y) = c_slit) ∧
        (Φ_bic y < 0 → Φ_bic (ρ_out y) = -c_slit) := by
    intro y hyU hΨ_le hbic_ne0
    have hyW : y ∈ W_core := hUwin_sub hyU
    have hΨy_34 : Ψ_K y ≤ 3 / 4 := le_trans hΨ_le hc_le_34
    have hΨ_pos : 0 < Ψ_K y := by
      rw [← hAbs_bic y hyW hΨy_34]
      exact abs_pos.mpr hbic_ne0
    have hy_notF : y ∉ F_core := by
      intro hyF
      have h0 := (hZero_Ψ y hyW).mpr hyF
      linarith
    have hyD : y ∈ D_low := ⟨⟨hyW, hy_notF⟩, hΨ_le⟩
    obtain ⟨hf2_pos, hf2_lt1⟩ := hDlow_f2 y hyD
    have hρ_eq : ρ_out y = ρ_low y := by
      dsimp only [ρ_out]
      simp only [hyD, ↓reduceIte]
    obtain ⟨hs_Icc, hΨ_ρlow, _⟩ := hs_star_spec y hyD
    have hΨ_ρout : Ψ_K (ρ_out y) = c_slit := by rwa [hρ_eq]
    obtain ⟨t₁, ht₁, hy_Stet, hπ_in, hq1_in, hy_comb, _, _, hRayProps⟩ :=
      hJoin y hyW hf2_pos hf2_lt1
    let S_tet := K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁)
    obtain ⟨hPart_t, hSign0, hDich1, ⟨B, hEqB⟩, hAff_t, hSlope_t⟩ := hTet t₁ ht₁
    have hSl_fn := (hRaySlopeAndRoot S_tet (cellsOfTet₁ t₁) Ψ_K (π₀ y) (q₁_of y)
      hPart_t (hCont_Ψ.mono (hStet_sub_W t₁ ht₁)) hAff_t
      (fun H hH hex w d hwd => hSlope_t H hH hex w d hwd (π₀ y) hπ_in (q₁_of y) hq1_in)
      (fun s hs => (hRayProps s hs).1)).1
    let s_st := s_star y
    obtain ⟨hρ_Stet, hρ_W, hf2_ρ, hπ_ρ, hbic_ρ⟩ := hRayProps s_st hs_Icc
    have hρ_eq_z : (1 - s_st) • π₀ y + s_st • q₁_of y = ρ_out y := hρ_eq.symm
    rw [hρ_eq_z] at hρ_Stet hρ_W hf2_ρ hπ_ρ hbic_ρ
    have hs_lt1 : s_st < 1 := by
      have hb := (hBounds_Ψ (ρ_out y) hρ_W).2.1
      rw [hf2_ρ, hΨ_ρout] at hb
      linarith [hc01.2]
    have hf2_le_s : f₂_fn y ≤ s_st := by
      by_contra hnot
      have hlt : s_st < f₂_fn y := not_le.mp hnot
      have hf2_Icc : f₂_fn y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hf2_pos, le_of_lt hf2_lt1⟩
      have hstep := hSl_fn s_st hs_Icc (f₂_fn y) hf2_Icc (le_of_lt hlt)
      rw [hρ_eq_z, hΨ_ρout, ← hy_comb] at hstep
      rcases le_total 1 (c_slit + (3 / 10 : ℝ) * (f₂_fn y - s_st)) with h1 | h2
      · rw [min_eq_left h1] at hstep
        linarith [hc01.2]
      · rw [min_eq_right h2] at hstep
        linarith
    have hs_pos : 0 < s_st := lt_of_lt_of_le hf2_pos hf2_le_s
    have hπ_out : π₀ (ρ_out y) = π₀ y := hπ_ρ hs_lt1
    have hΨρ_34 : Ψ_K (ρ_out y) ≤ 3 / 4 := by rw [hΨ_ρout]; exact hc_le_34
    obtain ⟨hbic_pos_out, hbic_neg_out⟩ := hbic_ρ hs_pos hΨy_34 hΨρ_34
    rw [hΨ_ρout] at hbic_pos_out hbic_neg_out
    
    have hρ_intY : ρ_out y ∈ interior Y_m := hW_sub_intY hρ_W
    have hρ_step_lt : |ρ_step (ρ_out y) - r₀| < δ_r - (11 / 8 : ℝ) * μ_r := by
      have hlt13 : |ρ_step (ρ_out y) - r₀| < δ_r - (13 / 8 : ℝ) * μ_r := by
        by_contra hge
        have h1 := hGuard_Ψ (ρ_out y) hρ_W (not_lt.mp hge)
        linarith [hΨ_ρout, hc01.2]
      linarith
    have hLe_ℓ1 : ∀ z ∈ S_tet, |Φ_step z 0| ≤ ℓ₁' := by
      rcases hDich1 with hle | hge
      · exact hle
      · exfalso
        have hy_lt : |Φ_step y 0| < ℓ₁' := hyU.2.1
        have hy_ge : ℓ₁' ≤ |Φ_step y 0| := hge y hy_Stet
        linarith
    have hπ_Stet : π₀ y ∈ S_tet :=
      Set.image_mono (hSubSimp Finset.inter_subset_left) hπ_in
    have hq1_Stet : q₁_of y ∈ S_tet :=
      Set.image_mono (hSubSimp Finset.sdiff_subset) hq1_in
    have hB_decomp : ∀ x : R3, B x = B.linear x + B 0 := fun x => by
      simpa [vadd_eq_add] using B.map_vadd (0 : R3) x
    have hB_conv : ∀ α : ℝ, B ((1 - α) • π₀ y + α • q₁_of y) =
        (1 - α) • B (π₀ y) + α • B (q₁_of y) := by
      intro α
      rw [hB_decomp, map_add, map_smul, map_smul]
      have h0_split : B 0 = (1 - α) • B 0 + α • B 0 := by
        rw [← add_smul, sub_add_cancel, one_smul]
      conv_lhs => rhs; rw [h0_split]
      rw [hB_decomp (π₀ y), hB_decomp (q₁_of y), smul_add, smul_add]
      abel
    have hΦ_conv0 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ_step ((1 - α) • π₀ y + α • q₁_of y) 0 =
          (1 - α) * (Φ_step (π₀ y) 0) + α * (Φ_step (q₁_of y) 0) := by
      intro α hα
      have hz_in : (1 - α) • π₀ y + α • q₁_of y ∈ S_tet := (hRayProps α hα).1
      rw [hEqB hz_in, hB_conv α, ← hEqB hπ_Stet, ← hEqB hq1_Stet]
      rfl
    have hΦ_y0 : Φ_step y 0 =
        (1 - f₂_fn y) * (Φ_step (π₀ y) 0) + f₂_fn y * (Φ_step (q₁_of y) 0) := by
      have h := hΦ_conv0 (f₂_fn y) ⟨le_of_lt hf2_pos, le_of_lt hf2_lt1⟩
      rwa [← hy_comb] at h
    have hΦ_ρ0 : Φ_step (ρ_out y) 0 =
        (1 - s_st) * (Φ_step (π₀ y) 0) + s_st * (Φ_step (q₁_of y) 0) := by
      have h := hΦ_conv0 s_st hs_Icc
      rwa [hρ_eq_z] at h
    have hΦ0_lt : |Φ_step (ρ_out y) 0| < ℓ₁' := by
      have hy_lt : |Φ_step y 0| < ℓ₁' := hyU.2.1
      have ha_le : |Φ_step (π₀ y) 0| ≤ ℓ₁' := hLe_ℓ1 (π₀ y) hπ_Stet
      have hb_le : |Φ_step (q₁_of y) 0| ≤ ℓ₁' := hLe_ℓ1 (q₁_of y) hq1_Stet
      rcases hSign0 with hnn | hnp
      · have hy_abs : |Φ_step y 0| = Φ_step y 0 := abs_of_nonneg (hnn y hy_Stet)
        have hρ_abs : |Φ_step (ρ_out y) 0| = Φ_step (ρ_out y) 0 :=
          abs_of_nonneg (hnn (ρ_out y) hρ_Stet)
        have ha_abs : |Φ_step (π₀ y) 0| = Φ_step (π₀ y) 0 :=
          abs_of_nonneg (hnn (π₀ y) hπ_Stet)
        have hb_abs : |Φ_step (q₁_of y) 0| = Φ_step (q₁_of y) 0 :=
          abs_of_nonneg (hnn (q₁_of y) hq1_Stet)
        rw [ha_abs] at ha_le
        rw [hb_abs] at hb_le
        rw [hy_abs, hΦ_y0] at hy_lt
        rw [hρ_abs, hΦ_ρ0]
        nlinarith
      · have hy_abs : |Φ_step y 0| = -Φ_step y 0 := abs_of_nonpos (hnp y hy_Stet)
        have hρ_abs : |Φ_step (ρ_out y) 0| = -Φ_step (ρ_out y) 0 :=
          abs_of_nonpos (hnp (ρ_out y) hρ_Stet)
        have ha_abs : |Φ_step (π₀ y) 0| = -Φ_step (π₀ y) 0 :=
          abs_of_nonpos (hnp (π₀ y) hπ_Stet)
        have hb_abs : |Φ_step (q₁_of y) 0| = -Φ_step (q₁_of y) 0 :=
          abs_of_nonpos (hnp (q₁_of y) hq1_Stet)
        rw [ha_abs] at ha_le
        rw [hb_abs] at hb_le
        rw [hy_abs, hΦ_y0] at hy_lt
        rw [hρ_abs, hΦ_ρ0]
        nlinarith
    exact ⟨⟨hρ_intY, hΦ0_lt, hρ_step_lt⟩, hΨ_ρout, hπ_out, hbic_pos_out, hbic_neg_out⟩

  refine ⟨hNotInt_MK, ρ_out, hCont_ρout, hMaps_ρout, hId_ρout, ?_, ?_⟩
  · intro y hyU hΨ_le hpos
    obtain ⟨hU, hΨ, hπ, hbpos, _⟩ := hUwin_both y hyU hΨ_le (ne_of_gt hpos)
    exact ⟨hU, hΨ, hbpos hpos, hπ⟩
  · intro y hyU hΨ_le hneg
    obtain ⟨hU, hΨ, hπ, _, hbneg⟩ := hUwin_both y hyU hΨ_le (ne_of_lt hneg)
    exact ⟨hU, hΨ, hbneg hneg, hπ⟩


theorem sd2_tilted_distance_subcells_and_join_retractions (hArr : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid)
    (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
    (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ c_shell η₀ R_box : ℝ)
    (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i))
    (hRbox_pos : 0 < R_box)
    (hδ_pos : 0 < δ_r) (hμ_pos : 0 < μ_r) (hμ_le : 2 * μ_r ≤ δ_r)
    (hℓa_pos : 0 < ℓ_a) (hℓa_lt_b : ℓ_a < ℓ_b) (hℓb_lt_1 : ℓ_b < ℓ₁') (hℓ1_lt_2 : ℓ₁' < ℓ₂)
    (hc_shell : c_shell ∈ Set.Ioo (δ_r - (11 / 8 : ℝ) * μ_r) (δ_r - (10 / 8 : ℝ) * μ_r))
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ (1 / 16 : ℝ) * μ_r) :
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    let U_win : Set R3 :=
      {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₁' ∧ |ρ_step z - r₀| < δ_r - (11 / 8 : ℝ) * μ_r}
    let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
    let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
    let K₁ : CombMan3 := combSd K₀
    let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
    let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
    IsCompact W_core →
    W_core.Nonempty →
    W_core ⊆ interior Y_m →
    W_core ⊆ openCube3 R_box →
    F_core ⊆ W_core →
    IsLocalCombMan3 W_core K₁ →
    Set.InjOn K₁.geomMap K₁.carrier →
    K₁.geomMap '' K₁.carrier = W_core →
    (∀ s ∈ combManSimps K₀, s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core) →
    (∀ y ∈ F_core, ∃ s ∈ combManSimps K₀, s ⊆ V_S₀ ∧ y ∈ K₀.geomMap '' simplexCarrier K₀.n s) →
    (∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
      (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) →
    (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
      s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
    (∀ u ∈ Finset.univ \ V_S₁, ℓ_a ≤ |Φ_step (K₁.pos u) 0| → 4 * η₀ ≤ |ρ_step (K₁.pos u) - r₀|) →
    (∀ z ∈ F_core, ℓ_a ≤ |Φ_step z 0| → ρ_step z = r₀) →
    (∀ z ∈ W_core, ℓ_b ≤ |Φ_step z 0| → h_tilde (Φ_step z) = z) →
    (∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ → |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
      h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x) →
    (∀ z ∈ W_core, |Φ_step z 0| = ℓ₂ → z ∉ interior W_core) →
    (∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      0 < tetDet T ∧
      ((∀ y ∈ polyCellSet (tetCell T), δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀|) →
        tetFinset t₁ ∩ V_S₁ = ∅) ∧
      (∀ y ∈ polyCellSet (tetCell T), δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀| →
        ∀ z ∈ polyCellSet (tetCell T), δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀|) ∧
      ((∀ y ∈ polyCellSet (tetCell T), 0 ≤ ρ_step y - r₀) ∨
       (∀ y ∈ polyCellSet (tetCell T), ρ_step y - r₀ ≤ 0)) ∧
      ((∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a) ∨
       (∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_a) ∨
       (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0)) ∧
      ((∀ y ∈ polyCellSet (tetCell T), 0 ≤ Φ_step y 0) ∨
       (∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ 0)) ∧
      ((∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ₁') ∨
       (∀ y ∈ polyCellSet (tetCell T), ℓ₁' ≤ |Φ_step y 0|)) ∧
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet (tetCell T))) ∧
      ((∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_b) ∨
       ((∀ y ∈ polyCellSet (tetCell T), ℓ_b ≤ |Φ_step y 0|) ∧
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' polyCellSet (tetCell T)))) ∧
      (∃ a_θ a_r : R3 × ℝ,
        (∀ y ∈ polyCellSet (tetCell T),
          sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ a_θ.1 y + a_θ.2 ∧
          |ρ_step y - r₀| / (2 * η₀) = inner ℝ a_r.1 y + a_r.2) ∧
        ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
          |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5)) →
    ∃ (c_slit : ℝ) (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (cellsOfTet₁ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3)
      (planes_1 : List (R3 × ℝ)) (G₁ : R3 → ℝ),
      let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}
      c_slit ∈ Set.Ioo (15 / 32 : ℝ) (17 / 32) ∧
      2 * c_slit * η₀ < δ_r - (15 / 8 : ℝ) * μ_r ∧
      ContinuousOn f₂_fn W_core ∧
      (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) = ∑ u ∈ Finset.univ \ V_S₁, w u) ∧
      (∀ y ∈ W_core, Ψ_K y = sdTiltPsi Φ_step p r₀ ℓ_a ℓ_b η₀ (f₂_fn y) y) ∧
      ContinuousOn Ψ_K W_core ∧
      (∀ y ∈ W_core, 0 ≤ f₂_fn y ∧ f₂_fn y ≤ Ψ_K y ∧ Ψ_K y ≤ 1) ∧
      (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) ∧
      (∀ z ∈ W_core, δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀| → Ψ_K z = 1) ∧
      (∀ y ∈ W_core, Ψ_K y = c_slit →
        y ∉ interior M_K ∧ (y ∈ W_core \ interior W_core ↔ |Φ_step y 0| = ℓ₂)) ∧
      (∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ → |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
        h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x ∧
        (Ψ_K (h_tilde x) = min 1
          (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x))
               (|max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| / (2 * η₀))))) ∧
      ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} ∧
      (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) ∧
      (∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
        let y := K₁.geomMap w
        Ψ_K y ≤ 3 / 4 →
          ∀ u ∈ tetFinset t₁ \ V_S₁, 0 < w u → Φ_bic y = sideOfSimp (eV₁.symm u).1 * Ψ_K y) ∧
      cells_core = K₁.tets.flatMap cellsOfTet₁ ∧
      IsPolyCellPartition W_core cells_core ∧
      (∀ t₁ ∈ K₁.tets,
        let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        0 < tetDet T ∧
        IsPolyCellPartition (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) ∧
        (∃ a₀ a_θ a_r : R3 × ℝ,
          cellsOfTet₁ t₁ = sdSubCellsOfTet T a₀ a_θ a_r ∧
          (∀ y ∈ polyCellSet (tetCell T),
            f₂_fn y = inner ℝ a₀.1 y + a₀.2 ∧
            sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ a_θ.1 y + a_θ.2 ∧
            |ρ_step y - r₀| / (2 * η₀) = inner ℝ a_r.1 y + a_r.2) ∧
          ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
            |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5) ∧
        (∀ H ∈ cellsOfTet₁ t₁,
          (∃ y₀ ∈ polyCellSet H, Ψ_K y₀ < 1) →
          ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) →
          ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
          ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
            (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀))) ∧
      (∀ H ∈ cells_core,
        polyCellSet H ⊆ closedCube3 R_box ∧
        (∀ q ∈ H, q.1 ≠ 0) ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet H)) ∧
        ((∀ y ∈ polyCellSet H, |Φ_step y 0| ≤ ℓ_b) ∨
         ((∀ y ∈ polyCellSet H, ℓ_b ≤ |Φ_step y 0|) ∧
          ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' polyCellSet H))) ∧
        (∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
        (∀ q₁ ∈ H, ∀ q₂ ∈ H, ∀ q₃ ∈ H,
          det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 →
          pullbackSolve3 q₁ q₂ q₃ ∈ polyCellSet H →
          Ψ_K (pullbackSolve3 q₁ q₂ q₃) ≠ c_slit)) ∧
      IsCompact M_K ∧
      IsPolyCellPartition M_K cells_MK ∧
      IsGlobalPA G₁ ∧
      (∀ y ∈ W_core, G₁ y = -Ψ_K y) ∧
      HasCubeGridPlanes planes_1 R_box 1 ∧
      (∃ cells_G₁ : List PolyCell3, IsPolyCellPartition Set.univ cells_G₁ ∧
        (∀ H ∈ cells_G₁, (∃ w c, ∀ x ∈ polyCellSet H, G₁ x = inner ℝ w x + c) ∧
          ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_1)) ∧
      (∀ ν ∈ arrRealizable planes_1 R_box, arrRank planes_1 ν = 0 →
        G₁ (arrBary planes_1 R_box ν) ≠ -c_slit) ∧
      ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} ∧
      Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} F_core ∧
      (∀ q ∈ F_core, π₀ q = q) ∧
      (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
        π₀ (K₁.geomMap w) =
          K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0)) ∧
      ContinuousOn ρ_out (W_core \ F_core) ∧
      Set.MapsTo ρ_out (W_core \ F_core) M_K ∧
      (∀ y ∈ M_K, ρ_out y = y) ∧
      (∀ y ∈ U_win, Ψ_K y ≤ c_slit → 0 < Φ_bic y →
        ρ_out y ∈ U_win ∧ Ψ_K (ρ_out y) = c_slit ∧ Φ_bic (ρ_out y) = c_slit ∧ π₀ (ρ_out y) = π₀ y) ∧
      (∀ y ∈ U_win, Ψ_K y ≤ c_slit → Φ_bic y < 0 →
        ρ_out y ∈ U_win ∧ Ψ_K (ρ_out y) = c_slit ∧ Φ_bic (ρ_out y) = -c_slit ∧ π₀ (ρ_out y) = π₀ y) :=
by
  intro ρ_step U_win W_core F_core K₁ eV₁ V_S₁
    hComp_W hW_ne hW_sub_intY hW_in_box hSub_FW
    hLoc_K1 hInj_K1 hImg_K1
    hVS0_full hF_simps hSide_val hSide_mono
    hCol_u hCol_F hCol_W hCol_fwd hCap_bdry hTet1
  have hCont_Φ : ∀ i : Fin 3, Continuous (fun z => Φ_step z i) := fun i => (hGPA_Φ i).1
  have hCont_ρ : Continuous ρ_step :=
    (((hCont_Φ 1).sub continuous_const).abs).max (((hCont_Φ 2).sub continuous_const).abs)

  obtain ⟨f₂_fn, Ψ_K, Φ_bic, π₀,
      hCont_f2, hf2_bary, hf2_zero_iff,
      hΨ_eq_tilt, hCont_Ψ, hBounds_Ψ, hZero_Ψ, hGuard_Ψ, hCol_Ψ,
      hCont_bic, hAbs_bic, hBic_vert, hBic_tet_sigma,
      hTet_cell_a0,
      hCont_π_lt1, hMaps_π_lt1, hId_π, hπ_bary⟩ :=
    comb_sd_carrier_f2_and_bicollared_sign
      h_tilde Φ_step W_core F_core p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₂ c_shell η₀
      K₀ V_S₀ sideOfSimp
      hCont_Φ hℓa_pos hℓa_lt_b hη₀_pos hComp_W hW_ne hSub_FW
      hLoc_K1.2.2.1 hInj_K1 hImg_K1
      hVS0_full hF_simps hSide_val hSide_mono
      hCol_u hCol_F hCol_fwd
      (fun t₁ ht₁ => by
        obtain ⟨hDet, hG14, hG13, _, hSa, _, _, _, _, ⟨a_θ, a_r, hAff_θr, _⟩⟩ := hTet1 t₁ ht₁
        exact ⟨hDet, hG14, hG13, hSa, ⟨a_r, fun y hy => (hAff_θr y hy).2⟩⟩)

  let a₀_of : ∀ t₁ ∈ K₁.tets, R3 × ℝ :=
    fun t₁ ht₁ => Classical.choose (hTet_cell_a0 t₁ ht₁).2
  have ha₀_of : ∀ t₁ (ht₁ : t₁ ∈ K₁.tets),
      ∀ y ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)),
        f₂_fn y = inner ℝ (a₀_of t₁ ht₁).1 y + (a₀_of t₁ ht₁).2 :=
    fun t₁ ht₁ => Classical.choose_spec (hTet_cell_a0 t₁ ht₁).2

  let a_θ_of : ∀ t₁ ∈ K₁.tets, R3 × ℝ :=
    fun t₁ ht₁ => Classical.choose (hTet1 t₁ ht₁).2.2.2.2.2.2.2.2.2
  let a_r_of : ∀ t₁ ∈ K₁.tets, R3 × ℝ :=
    fun t₁ ht₁ => Classical.choose (Classical.choose_spec (hTet1 t₁ ht₁).2.2.2.2.2.2.2.2.2)
  have ha_θr_of : ∀ t₁ (ht₁ : t₁ ∈ K₁.tets),
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      (∀ y ∈ polyCellSet (tetCell T),
        sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ (a_θ_of t₁ ht₁).1 y + (a_θ_of t₁ ht₁).2 ∧
        |ρ_step y - r₀| / (2 * η₀) = inner ℝ (a_r_of t₁ ht₁).1 y + (a_r_of t₁ ht₁).2) ∧
      ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
        |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5 :=
    fun t₁ ht₁ => Classical.choose_spec (Classical.choose_spec (hTet1 t₁ ht₁).2.2.2.2.2.2.2.2.2)

  let cellsOfTet₁ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3 :=
    fun t₁ =>
      if ht₁ : t₁ ∈ K₁.tets then
        sdSubCellsOfTet (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
          (a₀_of t₁ ht₁) (a_θ_of t₁ ht₁) (a_r_of t₁ ht₁)
      else []
  let cells_core : List PolyCell3 := K₁.tets.flatMap cellsOfTet₁

  have hTetSubW : ∀ t₁ ∈ K₁.tets,
      polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) ⊆ W_core := by
    intro t₁ ht₁ y hy
    rw [(hTet_cell_a0 t₁ ht₁).1] at hy
    rcases hy with ⟨w, hw, rfl⟩
    rw [← hImg_K1]
    exact ⟨w, ⟨t₁, ht₁, hw⟩, rfl⟩

  have hPosInTet : ∀ t₁ ∈ K₁.tets, ∀ u ∈ tetFinset t₁,
      K₁.pos u ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
    intro t₁ ht₁ u hu
    rw [(hTet_cell_a0 t₁ ht₁).1]
    refine ⟨Pi.single u (1 : ℝ), ⟨fun i => ?_, by simp, fun i hi => ?_⟩, ?_⟩
    · by_cases h : i = u <;> simp [h]
    · have hne : i ≠ u := fun h => hi (h ▸ hu)
      simp [hne]
    · simp [CombMan3.geomMap, Pi.single_apply]; rfl

  have hSubSimp : ∀ {s₁ s₂ : Finset (Fin K₁.n)}, s₁ ⊆ s₂ →
      simplexCarrier K₁.n s₁ ⊆ simplexCarrier K₁.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hsub h))⟩

  have hInnerSum : ∀ (v : R3) (s : Finset (Fin K₁.n)) (f : Fin K₁.n → R3),
      inner ℝ v (∑ u ∈ s, f u) = ∑ u ∈ s, inner ℝ v (f u) := by
    intro v s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, inner_add_right, ih, Finset.sum_insert ha]

  have hCoord0Sum : ∀ (s : Finset (Fin K₁.n)) (f : Fin K₁.n → R3),
      (∑ u ∈ s, f u) 0 = ∑ u ∈ s, f u 0 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        rfl

  have hBaryGeomSum : ∀ (s : Finset (Fin K₁.n)) (w : Fin K₁.n → ℝ),
      w ∈ simplexCarrier K₁.n s →
      (∑ u ∈ s, w u = 1) ∧ K₁.geomMap w = ∑ u ∈ s, w u • K₁.pos u := by
    intro s w hw
    constructor
    · calc ∑ u ∈ s, w u = ∑ u : Fin K₁.n, w u :=
            Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => hw.2.2 u hu)
        _ = 1 := hw.2.1
    · dsimp only [CombMan3.geomMap]
      exact (Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => by rw [hw.2.2 u hu, zero_smul])).symm

  have hTetSubcellProps : ∀ t₁ (ht₁ : t₁ ∈ K₁.tets),
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      IsPolyCellPartition (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) ∧
      (∀ H ∈ cellsOfTet₁ t₁,
        polyCellSet H ⊆ polyCellSet (tetCell T) ∧
        (∀ q ∈ H, q.1 ≠ 0) ∧
        ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
      (∀ H ∈ cellsOfTet₁ t₁,
        (∃ y₀ ∈ polyCellSet H, Ψ_K y₀ < 1) →
        ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) →
        ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
        ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
          (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀)) := by
    intro t₁ ht₁ T
    have hc_eq : cellsOfTet₁ t₁ = sdSubCellsOfTet T (a₀_of t₁ ht₁) (a_θ_of t₁ ht₁) (a_r_of t₁ ht₁) := by
      simp only [cellsOfTet₁, ht₁, ↓reduceDIte]; rfl
    obtain ⟨hDet, _, _, _, hSlab_a, hSign0, _, ⟨B_t, hEqB_t⟩, _, _⟩ := hTet1 t₁ ht₁
    have hf2_bnds_T : ∀ y ∈ polyCellSet (tetCell T), 0 ≤ f₂_fn y ∧ f₂_fn y ≤ 1 := by
      intro y hy
      have hb := hBounds_Ψ y (hTetSubW t₁ ht₁ hy)
      exact ⟨hb.1, le_trans hb.2.1 hb.2.2⟩
    have hAff_T : ∀ y ∈ polyCellSet (tetCell T),
        f₂_fn y = inner ℝ (a₀_of t₁ ht₁).1 y + (a₀_of t₁ ht₁).2 ∧
        sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ (a_θ_of t₁ ht₁).1 y + (a_θ_of t₁ ht₁).2 ∧
        |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀) =
          inner ℝ (a_r_of t₁ ht₁).1 y + (a_r_of t₁ ht₁).2 := by
      intro y hy
      exact ⟨ha₀_of t₁ ht₁ y hy, (ha_θr_of t₁ ht₁).1 y hy⟩
    obtain ⟨hPart_T, hSubAff_T, hSlope_T⟩ :=
      sd_subcells_of_tet_partition_and_join_slope
        T Φ_step p r₀ ℓ_a ℓ_b η₀ f₂_fn (a₀_of t₁ ht₁) (a_θ_of t₁ ht₁) (a_r_of t₁ ht₁)
        hDet hℓa_pos hℓa_lt_b hη₀_pos hf2_bnds_T hAff_T (ha_θr_of t₁ ht₁).2 hSlab_a
    rw [hc_eq]
    refine ⟨hPart_T, ?_, ?_⟩
    · intro H hH
      obtain ⟨hSubH, hNe0H, w_H, d_H, hw_H⟩ := hSubAff_T H hH
      refine ⟨hSubH, hNe0H, w_H, d_H, fun y hy => ?_⟩
      rw [hΨ_eq_tilt y (hTetSubW t₁ ht₁ (hSubH hy))]
      exact hw_H y hy
    · intro H hH ⟨y₀, hy₀_H, hy₀_lt⟩ w d hwd q₀ hq₀ q₁ hq₁
      obtain ⟨hSubH, _, _⟩ := hSubAff_T H hH
      have hy₀_lt' : sdTiltPsi Φ_step p r₀ ℓ_a ℓ_b η₀ (f₂_fn y₀) y₀ < 1 := by
        rwa [← hΨ_eq_tilt y₀ (hTetSubW t₁ ht₁ (hSubH hy₀_H))]
      have hwd' : ∀ y ∈ polyCellSet H,
          sdTiltPsi Φ_step p r₀ ℓ_a ℓ_b η₀ (f₂_fn y) y = inner ℝ w y + d := by
        intro y hy
        rw [← hΨ_eq_tilt y (hTetSubW t₁ ht₁ (hSubH hy))]
        exact hwd y hy
      rcases hq₀ with ⟨w₀, hw₀, rfl⟩
      rcases hq₁ with ⟨w₁, hw₁, rfl⟩
      have hw₀_tet : w₀ ∈ simplexCarrier K₁.n (tetFinset t₁) :=
        hSubSimp Finset.inter_subset_left hw₀
      have hw₁_tet : w₁ ∈ simplexCarrier K₁.n (tetFinset t₁) :=
        hSubSimp Finset.sdiff_subset hw₁
      have hq₀_T : K₁.geomMap w₀ ∈ polyCellSet (tetCell T) := by
        rw [(hTet_cell_a0 t₁ ht₁).1]; exact ⟨w₀, hw₀_tet, rfl⟩
      have hq₁_T : K₁.geomMap w₁ ∈ polyCellSet (tetCell T) := by
        rw [(hTet_cell_a0 t₁ ht₁).1]; exact ⟨w₁, hw₁_tet, rfl⟩
      have hw₀_car : w₀ ∈ K₁.carrier := ⟨t₁, ht₁, hw₀_tet⟩
      have hw₁_car : w₁ ∈ K₁.carrier := ⟨t₁, ht₁, hw₁_tet⟩
      have hf2_q0 : f₂_fn (K₁.geomMap w₀) = 0 := by
        rw [hf2_bary w₀ hw₀_car]
        refine Finset.sum_eq_zero fun u hu => hw₀.2.2 u ?_
        intro hu_in
        exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp hu_in).2
      have hq₀_F : K₁.geomMap w₀ ∈ F_core :=
        (hf2_zero_iff (K₁.geomMap w₀) (hTetSubW t₁ ht₁ hq₀_T)).mp hf2_q0
      have hf2_q1 : f₂_fn (K₁.geomMap w₁) = 1 := by
        rw [hf2_bary w₁ hw₁_car]
        calc ∑ u ∈ Finset.univ \ V_S₁, w₁ u
            = ∑ u : Fin K₁.n, w₁ u :=
              Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not =>
                hw₁.2.2 u fun hu_in => hu_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
                  (Finset.mem_sdiff.mp hu_in).2⟩)
          _ = 1 := hw₁.2.1
      refine hSlope_T H hH ⟨y₀, hy₀_H, hy₀_lt'⟩ w d hwd'
        (K₁.geomMap w₀) hq₀_T (K₁.geomMap w₁) hq₁_T hf2_q0 hf2_q1
        (fun hlo => hCol_F (K₁.geomMap w₀) hq₀_F hlo) ?_
      intro hlo_q1
      let S₁_out : Finset (Fin K₁.n) := tetFinset t₁ \ V_S₁
      obtain ⟨hw₁_sum, hw₁_geom⟩ := hBaryGeomSum S₁_out w₁ hw₁
      have hVertLo : ∀ u ∈ S₁_out, 0 < w₁ u → ℓ_a ≤ |Φ_step (K₁.pos u) 0| := by
        intro u hu hw₁_pos
        have hu_tet : u ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hu).1
        have hpos_T : K₁.pos u ∈ polyCellSet (tetCell T) := hPosInTet t₁ ht₁ u hu_tet
        rcases hSlab_a with hle_ma | habs_a | hge_a
        · exact le_trans (by linarith [hle_ma (K₁.pos u) hpos_T]) (neg_le_abs _)
        · have hB_decomp : ∀ x : R3, B_t x = B_t.linear x + B_t 0 := fun x => by
            simpa [vadd_eq_add] using B_t.map_vadd (0 : R3) x
          have hBq1 : B_t (K₁.geomMap w₁) = ∑ v ∈ S₁_out, w₁ v • B_t (K₁.pos v) := by
            rw [hB_decomp, hw₁_geom, map_sum]
            have h0_smul : B_t 0 = (∑ v ∈ S₁_out, w₁ v) • B_t 0 := by rw [hw₁_sum, one_smul]
            rw [h0_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [map_smul, ← smul_add, ← hB_decomp]
          have hBq1_0 : Φ_step (K₁.geomMap w₁) 0 = ∑ v ∈ S₁_out, w₁ v * (Φ_step (K₁.pos v) 0) := by
            rw [hEqB_t hq₁_T, hBq1, hCoord0Sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hv_T : K₁.pos v ∈ polyCellSet (tetCell T) :=
              hPosInTet t₁ ht₁ v (Finset.mem_sdiff.mp hv).1
            rw [← hEqB_t hv_T]
            rfl
          rcases hSign0 with hnn0 | hnp0
          · have hg_q1 : ℓ_a ≤ ∑ v ∈ S₁_out, w₁ v * (Φ_step (K₁.pos v) 0) := by
              have hq1_nn : 0 ≤ Φ_step (K₁.geomMap w₁) 0 := hnn0 _ hq₁_T
              rwa [abs_of_nonneg hq1_nn, hBq1_0] at hlo_q1
            have hdiff_le : ∑ v ∈ S₁_out, w₁ v * (ℓ_a - Φ_step (K₁.pos v) 0) ≤ 0 := by
              have hcalc : ∑ v ∈ S₁_out, w₁ v * (ℓ_a - Φ_step (K₁.pos v) 0) =
                  (∑ v ∈ S₁_out, w₁ v) * ℓ_a - ∑ v ∈ S₁_out, w₁ v * (Φ_step (K₁.pos v) 0) := by
                simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
              rw [hcalc, hw₁_sum, one_mul]
              linarith
            have hterm_nn : ∀ v ∈ S₁_out, 0 ≤ w₁ v * (ℓ_a - Φ_step (K₁.pos v) 0) := by
              intro v hv
              have hv_T := hPosInTet t₁ ht₁ v (Finset.mem_sdiff.mp hv).1
              exact mul_nonneg (hw₁.1 v) (by linarith [(abs_le.mp (habs_a _ hv_T)).2])
            have hsum_nn : 0 ≤ ∑ v ∈ S₁_out, w₁ v * (ℓ_a - Φ_step (K₁.pos v) 0) :=
              Finset.sum_nonneg hterm_nn
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (le_antisymm hdiff_le hsum_nn) u hu
            have heq_a : Φ_step (K₁.pos u) 0 = ℓ_a := by
              linarith [(mul_eq_zero.mp hzero).resolve_left (ne_of_gt hw₁_pos)]
            exact le_trans (by linarith) (le_abs_self _)
          · have hg_q1 : ℓ_a ≤ ∑ v ∈ S₁_out, w₁ v * (-Φ_step (K₁.pos v) 0) := by
              have hq1_np : Φ_step (K₁.geomMap w₁) 0 ≤ 0 := hnp0 _ hq₁_T
              rw [abs_of_nonpos hq1_np, hBq1_0, ← Finset.sum_neg_distrib] at hlo_q1
              simpa [mul_neg] using hlo_q1
            have hdiff_le : ∑ v ∈ S₁_out, w₁ v * (ℓ_a - (-Φ_step (K₁.pos v) 0)) ≤ 0 := by
              have hcalc : ∑ v ∈ S₁_out, w₁ v * (ℓ_a - (-Φ_step (K₁.pos v) 0)) =
                  (∑ v ∈ S₁_out, w₁ v) * ℓ_a - ∑ v ∈ S₁_out, w₁ v * (-Φ_step (K₁.pos v) 0) := by
                simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
              rw [hcalc, hw₁_sum, one_mul]
              linarith
            have hterm_nn : ∀ v ∈ S₁_out, 0 ≤ w₁ v * (ℓ_a - (-Φ_step (K₁.pos v) 0)) := by
              intro v hv
              have hv_T := hPosInTet t₁ ht₁ v (Finset.mem_sdiff.mp hv).1
              exact mul_nonneg (hw₁.1 v) (by linarith [(abs_le.mp (habs_a _ hv_T)).1])
            have hsum_nn : 0 ≤ ∑ v ∈ S₁_out, w₁ v * (ℓ_a - (-Φ_step (K₁.pos v) 0)) :=
              Finset.sum_nonneg hterm_nn
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (le_antisymm hdiff_le hsum_nn) u hu
            have heq_a : -Φ_step (K₁.pos u) 0 = ℓ_a := by
              linarith [(mul_eq_zero.mp hzero).resolve_left (ne_of_gt hw₁_pos)]
            exact le_trans (by linarith) (neg_le_abs _)
        · exact le_trans (hge_a (K₁.pos u) hpos_T) (le_abs_self _)
      have hLr_sum : inner ℝ (a_r_of t₁ ht₁).1 (K₁.geomMap w₁) + (a_r_of t₁ ht₁).2 =
          ∑ u ∈ S₁_out, w₁ u * (inner ℝ (a_r_of t₁ ht₁).1 (K₁.pos u) + (a_r_of t₁ ht₁).2) := by
        rw [hw₁_geom, hInnerSum]
        have hconst : (a_r_of t₁ ht₁).2 = (∑ u ∈ S₁_out, w₁ u) * (a_r_of t₁ ht₁).2 := by
          rw [hw₁_sum, one_mul]
        nth_rw 1 [hconst]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [inner_smul_right, mul_add]
      rw [hLr_sum]
      calc (2 : ℝ) = (∑ u ∈ S₁_out, w₁ u) * 2 := by rw [hw₁_sum, one_mul]
        _ = ∑ u ∈ S₁_out, w₁ u * 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ u ∈ S₁_out, w₁ u * (inner ℝ (a_r_of t₁ ht₁).1 (K₁.pos u) + (a_r_of t₁ ht₁).2) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rcases eq_or_lt_of_le (hw₁.1 u) with hzero | hpos
            · rw [← hzero, zero_mul, zero_mul]
            · have hu_out : u ∈ Finset.univ \ V_S₁ :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
              have h4 := hCol_u u hu_out (hVertLo u hu hpos)
              have hu_T := hPosInTet t₁ ht₁ u (Finset.mem_sdiff.mp hu).1
              have hLr_u := ((ha_θr_of t₁ ht₁).1 (K₁.pos u) hu_T).2
              have h2_le : 2 ≤ inner ℝ (a_r_of t₁ ht₁).1 (K₁.pos u) + (a_r_of t₁ ht₁).2 := by
                rw [← hLr_u]
                exact (le_div_iff₀ (by linarith)).mpr (by linarith)
              exact mul_le_mul_of_nonneg_left h2_le (le_of_lt hpos)

  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hCrossDot : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec a b c := by
    intro a b c
    rw [hInnerR3]
    simp only [crossR3, BraidClosure.mkR3, det3Vec, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
    norm_num
    ring
  have hNoEqOnInt : ∀ (H : PolyCell3) (q : R3 × ℝ) (y : R3),
      y ∈ interior (polyCellSet H) → q ∈ H → q.1 ≠ 0 → inner ℝ q.1 y < q.2 := by
    intro H q y hy hq hq_ne
    obtain ⟨r, hr_pos, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    have hnorm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_ne
    let ε : ℝ := (r / 2) / ‖q.1‖
    have hε_pos : 0 < ε := div_pos (by linarith) hnorm_pos
    have hy' : y + ε • q.1 ∈ polyCellSet H := by
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hε_pos), div_mul_cancel₀ _ (ne_of_gt hnorm_pos)]
      linarith
    have hle : inner ℝ q.1 (y + ε • q.1) ≤ q.2 := hy' q hq
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos_term : 0 < ε * ‖q.1‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos hnorm_pos)
    linarith

  have hIntSuppEq : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      ∀ y ∈ interior (polyCellSet (tetCell T)),
      ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      K₁.geomMap w = y →
      ∀ u : Fin K₁.n, u ∈ tetFinset t₁ ↔ 0 < w u := by
    intro t₁ ht₁ T y hy_int w hw hy_eq
    have hDet : 0 < tetDet T := (hTet1 t₁ ht₁).1
    have hne01 : t₁.1 ≠ t₁.2.1 := by
      intro h; have h0 : tetDet T = 0 := by dsimp [tetDet, T]; rw [h]; dsimp [det3Vec]; ring
      linarith
    have hne02 : t₁.1 ≠ t₁.2.2.1 := by
      intro h; have h0 : tetDet T = 0 := by dsimp [tetDet, T]; rw [h]; dsimp [det3Vec]; ring
      linarith
    have hne03 : t₁.1 ≠ t₁.2.2.2 := by
      intro h; have h0 : tetDet T = 0 := by dsimp [tetDet, T]; rw [h]; dsimp [det3Vec]; ring
      linarith
    have hne12 : t₁.2.1 ≠ t₁.2.2.1 := by
      intro h; have h0 : tetDet T = 0 := by dsimp [tetDet, T]; rw [h]; dsimp [det3Vec]; ring
      linarith
    have hne13 : t₁.2.1 ≠ t₁.2.2.2 := by
      intro h; have h0 : tetDet T = 0 := by dsimp [tetDet, T]; rw [h]; dsimp [det3Vec]; ring
      linarith
    have hne23 : t₁.2.2.1 ≠ t₁.2.2.2 := by
      intro h; have h0 : tetDet T = 0 := by dsimp [tetDet, T]; rw [h]; dsimp [det3Vec]; ring
      linarith
    obtain ⟨hw_sum, hw_geom⟩ := hBaryGeomSum (tetFinset t₁) w hw
    have hCardExpand : ∀ {M : Type} [AddCommMonoid M] (f : Fin K₁.n → M),
        ∑ v ∈ tetFinset t₁, f v = f t₁.1 + f t₁.2.1 + f t₁.2.2.1 + f t₁.2.2.2 := by
      intro M _ f
      dsimp [tetFinset]
      rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
          Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_insert (by simp [hne23]),
          Finset.sum_singleton]
      abel
    have hw_sum4 : w t₁.1 + w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2 = 1 := by
      rw [← hCardExpand w]; exact hw_sum
    have hy_diff : y - T.1 =
        w t₁.2.1 • (T.2.1 - T.1) + w t₁.2.2.1 • (T.2.2.1 - T.1) + w t₁.2.2.2 • (T.2.2.2 - T.1) := by
      rw [← hy_eq, hw_geom, hCardExpand (fun u => w u • K₁.pos u)]
      have h1_smul : T.1 = (w t₁.1 + w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2) • T.1 := by
        rw [hw_sum4, one_smul]
      conv_lhs => rhs; rw [h1_smul]
      dsimp only [T]
      simp only [add_smul, smul_sub]
      abel
    have hn1_v1 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
      dsimp [tetNormal1, tetDet]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn1_v2 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by
      dsimp [tetNormal1]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn1_v3 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
      dsimp [tetNormal1]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn2_v1 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by
      dsimp [tetNormal2]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn2_v2 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
      dsimp [tetNormal2, tetDet]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn2_v3 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
      dsimp [tetNormal2]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn3_v1 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by
      dsimp [tetNormal3]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn3_v2 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by
      dsimp [tetNormal3]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn3_v3 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T :=
      hCrossDot _ _ _
    have hn1_ne : -tetNormal1 T ≠ 0 := by
      intro h; have hz : tetNormal1 T = 0 := neg_eq_zero.mp h
      rw [hz, inner_zero_left] at hn1_v1; linarith
    have hn2_ne : -tetNormal2 T ≠ 0 := by
      intro h; have hz : tetNormal2 T = 0 := neg_eq_zero.mp h
      rw [hz, inner_zero_left] at hn2_v2; linarith
    have hn3_ne : -tetNormal3 T ≠ 0 := by
      intro h; have hz : tetNormal3 T = 0 := neg_eq_zero.mp h
      rw [hz, inner_zero_left] at hn3_v3; linarith
    have hn0_v1 : inner ℝ (tetNormal0 T) (T.2.1 - T.1) = tetDet T := by
      dsimp [tetNormal0]; rw [inner_add_left, inner_add_left, hn1_v1, hn2_v1, hn3_v1]; ring
    have hn0_ne : tetNormal0 T ≠ 0 := by
      intro hz; rw [hz, inner_zero_left] at hn0_v1; linarith
    have hlt1 := hNoEqOnInt (tetCell T) (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) y
      hy_int (by simp [tetCell]) hn1_ne
    have hlt2 := hNoEqOnInt (tetCell T) (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) y
      hy_int (by simp [tetCell]) hn2_ne
    have hlt3 := hNoEqOnInt (tetCell T) (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) y
      hy_int (by simp [tetCell]) hn3_ne
    have hlt0 := hNoEqOnInt (tetCell T) (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) y
      hy_int (by simp [tetCell]) hn0_ne
    have hid1 : inner ℝ (tetNormal1 T) (y - T.1) = w t₁.2.1 * tetDet T := by
      rw [hy_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn1_v1, hn1_v2, hn1_v3]; ring
    have hid2 : inner ℝ (tetNormal2 T) (y - T.1) = w t₁.2.2.1 * tetDet T := by
      rw [hy_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn2_v1, hn2_v2, hn2_v3]; ring
    have hid3 : inner ℝ (tetNormal3 T) (y - T.1) = w t₁.2.2.2 * tetDet T := by
      rw [hy_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn3_v1, hn3_v2, hn3_v3]; ring
    have hw1_pos : 0 < w t₁.2.1 := by
      have hpos_prod : 0 < w t₁.2.1 * tetDet T := by
        rw [← hid1, inner_sub_right]
        simp only [inner_neg_left] at hlt1; linarith
      exact (mul_pos_iff_of_pos_right hDet).mp hpos_prod
    have hw2_pos : 0 < w t₁.2.2.1 := by
      have hpos_prod : 0 < w t₁.2.2.1 * tetDet T := by
        rw [← hid2, inner_sub_right]
        simp only [inner_neg_left] at hlt2; linarith
      exact (mul_pos_iff_of_pos_right hDet).mp hpos_prod
    have hw3_pos : 0 < w t₁.2.2.2 := by
      have hpos_prod : 0 < w t₁.2.2.2 * tetDet T := by
        rw [← hid3, inner_sub_right]
        simp only [inner_neg_left] at hlt3; linarith
      exact (mul_pos_iff_of_pos_right hDet).mp hpos_prod
    have hw0_pos : 0 < w t₁.1 := by
      have hid0 : inner ℝ (tetNormal0 T) (y - T.1) =
          (w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2) * tetDet T := by
        dsimp [tetNormal0]
        rw [inner_add_left, inner_add_left, hid1, hid2, hid3]; ring
      have hsum_lt : (w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2) * tetDet T < 1 * tetDet T := by
        rw [← hid0, inner_sub_right, one_mul]; linarith
      have hlt_one : w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2 < 1 :=
        lt_of_mul_lt_mul_right hsum_lt (le_of_lt hDet)
      linarith
    intro u
    constructor
    · intro hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hw0_pos
      · exact hw1_pos
      · exact hw2_pos
      · exact hw3_pos
    · intro hpos
      by_contra hnot
      have hz := hw.2.2 u hnot
      linarith

  have hDisjTets : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, tetFinset t₁ ≠ tetFinset t₂ →
      Disjoint
        (interior (polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2))))
        (interior (polyCellSet (tetCell (K₁.pos t₂.1, K₁.pos t₂.2.1, K₁.pos t₂.2.2.1, K₁.pos t₂.2.2.2)))) := by
    intro t₁ ht₁ t₂ ht₂ hne_set
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hy₁_P : y ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) :=
      interior_subset hy₁
    have hy₂_P : y ∈ polyCellSet (tetCell (K₁.pos t₂.1, K₁.pos t₂.2.1, K₁.pos t₂.2.2.1, K₁.pos t₂.2.2.2)) :=
      interior_subset hy₂
    rw [(hTet_cell_a0 t₁ ht₁).1] at hy₁_P
    rw [(hTet_cell_a0 t₂ ht₂).1] at hy₂_P
    rcases hy₁_P with ⟨w₁, hw₁, hgm₁⟩
    rcases hy₂_P with ⟨w₂, hw₂, hgm₂⟩
    have hw_eq : w₁ = w₂ := hInj_K1 ⟨t₁, ht₁, hw₁⟩ ⟨t₂, ht₂, hw₂⟩ (hgm₁.trans hgm₂.symm)
    apply hne_set
    ext u
    rw [hIntSuppEq t₁ ht₁ y hy₁ w₁ hw₁ hgm₁ u, hw_eq, hIntSuppEq t₂ ht₂ y hy₂ w₂ hw₂ hgm₂ u]

  have hFlatDisj : ∀ (L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
      (L.map tetFinset).Nodup →
      (∀ t ∈ L, t ∈ K₁.tets) →
      ∀ i j : Fin (L.flatMap cellsOfTet₁).length, i ≠ j →
        Disjoint (interior (polyCellSet (L.flatMap cellsOfTet₁)[i]))
                 (interior (polyCellSet (L.flatMap cellsOfTet₁)[j])) := by
    intro L
    induction L with
    | nil =>
        intro _ _ i
        exact Fin.elim0 i
    | cons t rest ih =>
        intro hNodup hSub i j hij
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hNodup
        obtain ⟨hNotInRest, hNodupRest⟩ := hNodup
        have ht_mem : t ∈ K₁.tets := hSub t List.mem_cons_self
        have hSubRest : ∀ t' ∈ rest, t' ∈ K₁.tets :=
          fun t' ht' => hSub t' (List.mem_cons_of_mem _ ht')
        let A := cellsOfTet₁ t
        let B := rest.flatMap cellsOfTet₁
        have hEqAB : (t :: rest).flatMap cellsOfTet₁ = A ++ B := rfl
        have hCross : ∀ {H₁ H₂ : PolyCell3}, H₁ ∈ A → H₂ ∈ B →
            Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)) := by
          intro H₁ H₂ hH₁ hH₂
          obtain ⟨t', ht'_rest, hH₂_t'⟩ := List.mem_flatMap.mp hH₂
          have ht'_mem : t' ∈ K₁.tets := hSubRest t' ht'_rest
          have hne_set : tetFinset t ≠ tetFinset t' :=
            fun heq => hNotInRest ⟨t', ht'_rest, heq.symm⟩
          have hSub₁ := ((hTetSubcellProps t ht_mem).2.1 H₁ hH₁).1
          have hSub₂ := ((hTetSubcellProps t' ht'_mem).2.1 H₂ hH₂_t').1
          exact (hDisjTets t ht_mem t' ht'_mem hne_set).mono (interior_mono hSub₁) (interior_mono hSub₂)
        by_cases hi : i.val < A.length
        · by_cases hj : j.val < A.length
          · have hij' : (⟨i.val, hi⟩ : Fin A.length) ≠ ⟨j.val, hj⟩ := by
              intro heq
              injection heq with hv
              exact hij (Fin.ext hv)
            have hgi : ((t :: rest).flatMap cellsOfTet₁)[i] = A[i.val]'hi :=
              List.getElem_append_left hi
            have hgj : ((t :: rest).flatMap cellsOfTet₁)[j] = A[j.val]'hj :=
              List.getElem_append_left hj
            rw [hgi, hgj]
            exact (hTetSubcellProps t ht_mem).1.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij'
          · have hj_ge : A.length ≤ j.val := Nat.le_of_not_lt hj
            have hj_lt : j.val - A.length < B.length := by
              have hlen : (A ++ B).length = A.length + B.length := List.length_append
              have hj_ab : j.val < (A ++ B).length := j.isLt
              omega
            have hgi : ((t :: rest).flatMap cellsOfTet₁)[i] = A[i.val]'hi :=
              List.getElem_append_left hi
            have hgj : ((t :: rest).flatMap cellsOfTet₁)[j] = B[j.val - A.length]'hj_lt :=
              List.getElem_append_right hj_ge
            rw [hgi, hgj]
            exact hCross (List.getElem_mem hi) (List.getElem_mem hj_lt)
        · have hi_ge : A.length ≤ i.val := Nat.le_of_not_lt hi
          have hi_lt : i.val - A.length < B.length := by
            have hlen : (A ++ B).length = A.length + B.length := List.length_append
            have hi_ab : i.val < (A ++ B).length := i.isLt
            omega
          by_cases hj : j.val < A.length
          · have hgi : ((t :: rest).flatMap cellsOfTet₁)[i] = B[i.val - A.length]'hi_lt :=
              List.getElem_append_right hi_ge
            have hgj : ((t :: rest).flatMap cellsOfTet₁)[j] = A[j.val]'hj :=
              List.getElem_append_left hj
            rw [hgi, hgj]
            exact (hCross (List.getElem_mem hj) (List.getElem_mem hi_lt)).symm
          · have hj_ge : A.length ≤ j.val := Nat.le_of_not_lt hj
            have hj_lt : j.val - A.length < B.length := by
              have hlen : (A ++ B).length = A.length + B.length := List.length_append
              have hj_ab : j.val < (A ++ B).length := j.isLt
              omega
            have hij' : (⟨i.val - A.length, hi_lt⟩ : Fin B.length) ≠ ⟨j.val - A.length, hj_lt⟩ := by
              intro heq
              have hval : i.val - A.length = j.val - A.length := congrArg Fin.val heq
              exact hij (Fin.ext (by omega))
            have hgi : ((t :: rest).flatMap cellsOfTet₁)[i] = B[i.val - A.length]'hi_lt :=
              List.getElem_append_right hi_ge
            have hgj : ((t :: rest).flatMap cellsOfTet₁)[j] = B[j.val - A.length]'hj_lt :=
              List.getElem_append_right hj_ge
            rw [hgi, hgj]
            exact ih hNodupRest hSubRest ⟨i.val - A.length, hi_lt⟩ ⟨j.val - A.length, hj_lt⟩ hij'

  have hPart_W : IsPolyCellPartition W_core cells_core := by
    refine ⟨?_, hFlatDisj K₁.tets hLoc_K1.2.1 (fun _ h => h), ?_⟩
    · intro H hH
      obtain ⟨t₁, ht₁, hH_t₁⟩ := List.mem_flatMap.mp hH
      exact (hTetSubcellProps t₁ ht₁).1.1 H hH_t₁
    · ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hy
        rw [← hImg_K1] at hy
        rcases hy with ⟨w, ⟨t₁, ht₁, hw⟩, rfl⟩
        have hy_T : K₁.geomMap w ∈
            polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
          rw [(hTet_cell_a0 t₁ ht₁).1]
          exact ⟨w, hw, rfl⟩
        rw [(hTetSubcellProps t₁ ht₁).1.2.2] at hy_T
        rcases hy_T with ⟨H, hH_t₁, hy_H⟩
        exact ⟨H, List.mem_flatMap.mpr ⟨t₁, ht₁, hH_t₁⟩, hy_H⟩
      · rintro ⟨H, hH, hy_H⟩
        obtain ⟨t₁, ht₁, hH_t₁⟩ := List.mem_flatMap.mp hH
        exact hTetSubW t₁ ht₁ (((hTetSubcellProps t₁ ht₁).2.1 H hH_t₁).1 hy_H)

  obtain ⟨c_slit, cells_MK, planes_1, G₁,
      hc_slit, hη₀_slit_lt, hCells_avoid,
      hComp_MK, hPart_MK, hGPA_G1, hG1_eq, hGrid_p1, hCells_G1, hAvoid_p1⟩ :=
    bounded_poly_partition_generic_cslit_and_sublevel
      R_box δ_r μ_r η₀ W_core cells_core Ψ_K
      hRbox_pos hμ_pos hμ_le hη₀_pos hη₀_le
      hComp_W hW_ne hW_in_box hPart_W hCont_Ψ
      (fun H hH => by
        obtain ⟨t₁, ht₁, hH_t₁⟩ := List.mem_flatMap.mp hH
        obtain ⟨_, hNe0, hAffΨ⟩ := (hTetSubcellProps t₁ ht₁).2.1 H hH_t₁
        exact ⟨hNe0, hAffΨ⟩)

  have hUwin_sub_W : U_win ⊆ W_core := by
    intro z hz
    exact ⟨interior_subset hz.1, le_of_lt (lt_trans hz.2.1 hℓ1_lt_2),
      le_of_lt (lt_trans hz.2.2 hc_shell.1)⟩

  obtain ⟨hNotInt_MK, ρ_out, hCont_ρout, hMaps_ρout, hId_ρout, hPos_ρout, hNeg_ρout⟩ :=
    join_ray_piecewise_root_and_outward_retraction
      Φ_step Y_m W_core F_core p r₀ δ_r μ_r ℓ₁' c_slit
      f₂_fn Ψ_K Φ_bic π₀ K₁ V_S₁ cellsOfTet₁
      hc_slit hμ_pos hComp_W hW_sub_intY hUwin_sub_W
      hInj_K1 hImg_K1 hCont_f2 hf2_bary hCont_Ψ hBounds_Ψ hZero_Ψ hGuard_Ψ
      hAbs_bic hBic_tet_sigma hCont_π_lt1 hMaps_π_lt1 hπ_bary
      (fun t₁ ht₁ => by
        obtain ⟨_, _, _, _, _, hSign0, hDich1, hAffΦ_T, _, _⟩ := hTet1 t₁ ht₁
        obtain ⟨hPart_T, hSubAff_T, hSlope_T⟩ := hTetSubcellProps t₁ ht₁
        rw [← (hTet_cell_a0 t₁ ht₁).1]
        exact ⟨hPart_T, hSign0, hDich1, hAffΦ_T,
          fun H hH => (hSubAff_T H hH).2.2, hSlope_T⟩)

  have hDom_slit_sub_lt1 : {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} ⊆
      {y : R3 | y ∈ W_core ∧ f₂_fn y < 1} := by
    rintro y ⟨hyW, hle⟩
    refine ⟨hyW, ?_⟩
    have hf2_le : f₂_fn y ≤ Ψ_K y := (hBounds_Ψ y hyW).2.1
    linarith [hc_slit.2]

  refine ⟨c_slit, Ψ_K, Φ_bic, f₂_fn, π₀, ρ_out,
    cells_core, cells_MK, cellsOfTet₁, planes_1, G₁,
    hc_slit, hη₀_slit_lt, hCont_f2, hf2_bary, hΨ_eq_tilt, hCont_Ψ, hBounds_Ψ,
    hZero_Ψ, hGuard_Ψ, ?_, hCol_Ψ, hCont_bic, hAbs_bic, hBic_vert,
    rfl, hPart_W, ?_, ?_,
    hComp_MK, hPart_MK, hGPA_G1, hG1_eq, hGrid_p1, hCells_G1, hAvoid_p1,
    hCont_π_lt1.mono hDom_slit_sub_lt1, hMaps_π_lt1.mono_left hDom_slit_sub_lt1,
    hId_π, hπ_bary,
    hCont_ρout, hMaps_ρout, hId_ρout, hPos_ρout, hNeg_ρout⟩
  · intro y hyW hΨ_c
    refine ⟨hNotInt_MK y hyW hΨ_c, ?_⟩
    constructor
    · intro hy_bdry
      by_contra hne_2
      have hlt_2 : |Φ_step y 0| < ℓ₂ := lt_of_le_of_ne hyW.2.1 hne_2
      have hρ_lt : |ρ_step y - r₀| < δ_r - (13 / 8 : ℝ) * μ_r := by
        by_contra hge
        have h1 := hGuard_Ψ y hyW (not_lt.mp hge)
        linarith [hc_slit.2]
      have hρ_lt_shell : |ρ_step y - r₀| < c_shell :=
        lt_trans hρ_lt (lt_trans (by linarith) hc_shell.1)
      let O : Set R3 :=
        interior Y_m ∩ {z : R3 | |Φ_step z 0| < ℓ₂} ∩ {z : R3 | |ρ_step z - r₀| < c_shell}
      have hOpen_O : IsOpen O :=
        (isOpen_interior.inter (isOpen_lt (hCont_Φ 0).abs continuous_const)).inter
          (isOpen_lt (hCont_ρ.sub continuous_const).abs continuous_const)
      have hSub_O : O ⊆ W_core := by
        rintro z ⟨⟨hz_Y, hz_0⟩, hz_ρ⟩
        exact ⟨interior_subset hz_Y, le_of_lt hz_0, le_of_lt hz_ρ⟩
      have hy_O : y ∈ O := ⟨⟨hW_sub_intY hyW, hlt_2⟩, hρ_lt_shell⟩
      exact hy_bdry.2 (interior_maximal hSub_O hOpen_O hy_O)
    · intro heq_2
      exact ⟨hyW, hCap_bdry y hyW heq_2⟩
  · intro t₁ ht₁
    obtain ⟨hPart_T, _, hSlope_T⟩ := hTetSubcellProps t₁ ht₁
    refine ⟨(hTet1 t₁ ht₁).1, hPart_T,
      ⟨a₀_of t₁ ht₁, a_θ_of t₁ ht₁, a_r_of t₁ ht₁,
        by simp only [cellsOfTet₁, ht₁, ↓reduceDIte],
        fun y hy => ⟨ha₀_of t₁ ht₁ y hy, (ha_θr_of t₁ ht₁).1 y hy⟩,
        (ha_θr_of t₁ ht₁).2⟩,
      hSlope_T⟩
  · intro H hH
    obtain ⟨t₁, ht₁, hH_t₁⟩ := List.mem_flatMap.mp hH
    obtain ⟨hSubH, hNe0H, hAffΨH⟩ := (hTetSubcellProps t₁ ht₁).2.1 H hH_t₁
    obtain ⟨_, _, _, _, _, _, _, ⟨B_t, hEqB_t⟩, hDich_b, _⟩ := hTet1 t₁ ht₁
    obtain ⟨hBoxH, hAvoidH⟩ := hCells_avoid H hH
    refine ⟨hBoxH, hNe0H, ⟨B_t, hEqB_t.mono hSubH⟩, ?_, hAffΨH, hAvoidH⟩
    rcases hDich_b with hle_b | ⟨hge_b, A_t, hEqA_t⟩
    · exact Or.inl fun y hy => hle_b y (hSubH hy)
    · exact Or.inr ⟨fun y hy => hge_b y (hSubH hy), A_t, hEqA_t.mono (Set.image_mono hSubH)⟩


theorem square_tube_sd2_unsigned_distance_and_retractions (_hTK : PAOrientedToolkitProp)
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
    (hWind : WindingEngineSpec)
    (hPunc : PuncturedCubeChartSpec)
    (hFrameZero : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0)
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
    let ℓ_a : ℝ := c_a - (12 / 16 : ℝ) * δ_col
    let ℓ_b : ℝ := c_a - (10 / 16 : ℝ) * δ_col
    let ℓ₁' : ℝ := c_a - (8 / 16 : ℝ) * δ_col
    let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
    ∃ (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ),
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ :=
by
  classical
  intro c₁ c_a ℓ_a ℓ_b ℓ₁' ℓ₂
  let δ_x : ℝ := η / 16
  let ℓ_buf0 : ℝ := c_a - (15 / 16 : ℝ) * δ_col
  let ℓ_buf : ℝ := c_a - (14 / 16 : ℝ) * δ_col
  let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}

  obtain ⟨hColSurf, hδ_col_pos, hδ_col_le, hK_col, hK_rad_margin⟩ := hK
  obtain ⟨_hK_ne, hK_ori, _hK_conn, hK_rad, hK_bdry, _⟩ := hColSurf
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hℓbuf0_pos : 0 < ℓ_buf0 := by dsimp [ℓ_buf0, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
  have hℓbuf0_lt_buf : ℓ_buf0 < ℓ_buf := by dsimp [ℓ_buf0, ℓ_buf]; linarith
  have hℓbuf_lt_a : ℓ_buf < ℓ_a := by dsimp [ℓ_buf, ℓ_a]; linarith
  have hℓa_lt_b : ℓ_a < ℓ_b := by dsimp [ℓ_a, ℓ_b]; linarith
  have hℓb_lt_1 : ℓ_b < ℓ₁' := by dsimp [ℓ_b, ℓ₁']; linarith
  have hℓ1_lt_2 : ℓ₁' < ℓ₂ := by dsimp [ℓ₁', ℓ₂]; linarith
  have hℓ2_lt_3 : ℓ₂ < ℓ₃ := by dsimp [ℓ₂, ℓ₃]; linarith
  have hℓ3_lt_c1 : ℓ₃ < c₁ := by dsimp [ℓ₃, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
  have hℓ2_lt_c1 : ℓ₂ < c₁ := lt_trans hℓ2_lt_3 hℓ3_lt_c1
  have hℓbuf0_lt_2 : ℓ_buf0 < ℓ₂ :=
    lt_trans hℓbuf0_lt_buf (lt_trans hℓbuf_lt_a (lt_trans hℓa_lt_b (lt_trans hℓb_lt_1 hℓ1_lt_2)))
  have hℓbuf_pos : 0 < ℓ_buf := lt_trans hℓbuf0_pos hℓbuf0_lt_buf
  have hℓa_pos : 0 < ℓ_a := lt_trans hℓbuf_pos hℓbuf_lt_a
  have hℓb_pos : 0 < ℓ_b := lt_trans hℓa_pos hℓa_lt_b
  have hℓ2_pos : 0 < ℓ₂ := lt_trans hℓbuf0_pos hℓbuf0_lt_2
  have hc₁_pos : 0 < c₁ := lt_trans hℓ2_pos hℓ2_lt_c1

  obtain ⟨hGPA_aff, hGPA_smul, hGPA_lat, _, _⟩ := global_pa_lattice_and_mcshane_approx
  obtain ⟨hRestrPA, _⟩ := poly_cell_partition_restriction_and_pullback
  obtain ⟨hTetCramer, _, _⟩ := tet3_cramer_and_lex_kf_prism_props

  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ z ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv z) = z := by
    rintro z ⟨x, _, rfl⟩; rw [hLeft_ht]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hInner_r3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v; rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2; ring
  have hInner_mkR3 : ∀ (a₀ a₁ a₂ : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) v = a₀ * v 0 + a₁ * v 1 + a₂ * v 2 := by
    intro a₀ a₁ a₂ v; rw [hInner_r3]; dsimp [BraidClosure.mkR3]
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

  have hK_in_intY : annSurfCarrier K ⊆ interior Y_m := by
    intro z hz
    rcases hK_rad hz with ⟨x, ⟨hx0, hlo, hhi⟩, rfl⟩
    exact hRing_in_Y ⟨x, ⟨by dsimp [c₁, δ_x] at hx0 ⊢; linarith, by linarith, by linarith⟩, rfl⟩
  have hK_in_Y : annSurfCarrier K ⊆ Y_m := fun z hz => interior_subset (hK_in_intY hz)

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
      ℓ_buf0 ≤ |Φ_step z 0| → |Φ_step z 0| ≤ c₁ + δ_x → |ρ_step z - r₀| ≤ δ_r →
      Φ_step z = h_tilde_inv z ∧ h_tilde (Φ_step z) = z := by
    intro z hzY h0_lo h0_hi hρ_le
    let x : R3 := h_tilde_inv z
    have hzx : h_tilde x = z := hRight_ht z (hSub_Y hzY)
    have hd0 : |Φ_step z 0 - x 0| < δ_col / 16 :=
      lt_of_lt_of_le (hΦ_err z hzY 0) (min_le_left _ _)
    have hdρ : |ρ_step z - max (|x 1 - p.1|) (|x 2 - p.2|)| < μ_r / 8 := hRho_diff z hzY
    have hx0_lo : c₁ - 3 * δ_x ≤ |x 0| := by
      have htri : |Φ_step z 0| ≤ |x 0| + |Φ_step z 0 - x 0| := by
        calc |Φ_step z 0| = |x 0 + (Φ_step z 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [ℓ_buf0, c_a, c₁, δ_x] at hδ_col_le h0_lo ⊢; linarith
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
      rw [← hzx]; exact hΦ_col x hx0_lo hx0_hi (by linarith) (by linarith)
    exact ⟨hΦx, by rw [hΦx, hzx]⟩

  have hCol_fwd : ∀ x : R3, c_a - δ_col ≤ |x 0| → |x 0| ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      h_tilde x ∈ annSurfCarrier K ∧ Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    have hmem : h_tilde x ∈ h_tilde '' {u : R3 | c_a - δ_col ≤ |u 0| ∧ |u 0| ≤ c₁ ∧
        max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
    rw [← hK_col] at hmem
    refine ⟨hmem.1, hΦ_col x ?_ ?_ ?_ ?_⟩
    · dsimp [c_a, c₁, δ_x] at hδ_col_le hx_lo ⊢; linarith
    · dsimp [c₁, δ_x] at hx_hi ⊢; linarith
    · rw [hxm]; linarith
    · rw [hxm]; linarith

  have hDeep_colK : ∀ z ∈ annSurfCarrier K, ℓ_buf0 ≤ |Φ_step z 0| →
      ∃ x : R3, ℓ_buf0 ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ ∧ z = h_tilde x ∧ Φ_step z = x := by
    intro z hzK hz_ge
    have hd0 : |Φ_step z 0 - h_tilde_inv z 0| < δ_col / 16 :=
      lt_of_lt_of_le (hΦ_err z (hK_in_Y hzK) 0) (min_le_left _ _)
    have hinv_ge : c_a - δ_col ≤ |h_tilde_inv z 0| := by
      have htri : |Φ_step z 0| ≤ |h_tilde_inv z 0| + |Φ_step z 0 - h_tilde_inv z 0| := by
        calc |Φ_step z 0| = |h_tilde_inv z 0 + (Φ_step z 0 - h_tilde_inv z 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [ℓ_buf0] at hz_ge; linarith
    have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier K ∧ c_a - δ_col ≤ |h_tilde_inv w 0|} :=
      ⟨hzK, hinv_ge⟩
    rw [hK_col] at hmem
    rcases hmem with ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
    have hΦx : Φ_step (h_tilde x) = x := (hCol_fwd x hx_lo hx_hi hxm).2
    exact ⟨x, hΦx ▸ hz_ge, hx_hi, hxm, rfl, hΦx⟩

  have hIn_colK : ∀ x : R3, ℓ_buf0 ≤ |x 0| → |x 0| ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      h_tilde x ∈ annSurfCarrier K ∧ Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    exact hCol_fwd x (le_trans (by dsimp [ℓ_buf0]; linarith) hx_lo) hx_hi hxm

  
  obtain ⟨hCont_Φ0, cells₀, hPart₀, hAff₀⟩ := hGPA_Φ 0
  obtain ⟨hCont_Φ1, cells₁, hPart₁, hAff₁⟩ := hGPA_Φ 1
  obtain ⟨hCont_Φ2, cells₂, hPart₂, hAff₂⟩ := hGPA_Φ 2
  let w₀ : PolyCell3 → R3 := fun H => if h : H ∈ cells₀ then (hAff₀ H h).choose else 0
  let d₀ : PolyCell3 → ℝ := fun H => if h : H ∈ cells₀ then (hAff₀ H h).choose_spec.choose else 0
  have hw₀ : ∀ H (hH : H ∈ cells₀), ∀ z ∈ polyCellSet H,
      Φ_step z 0 = inner ℝ (w₀ H) z + d₀ H := by
    intro H hH z hz; dsimp only [w₀, d₀]; simp only [hH, ↓reduceDIte]
    exact (hAff₀ H hH).choose_spec.choose_spec z hz
  let w₁ : PolyCell3 → R3 := fun H => if h : H ∈ cells₁ then (hAff₁ H h).choose else 0
  let d₁ : PolyCell3 → ℝ := fun H => if h : H ∈ cells₁ then (hAff₁ H h).choose_spec.choose else 0
  have hw₁ : ∀ H (hH : H ∈ cells₁), ∀ z ∈ polyCellSet H,
      Φ_step z 1 = inner ℝ (w₁ H) z + d₁ H := by
    intro H hH z hz; dsimp only [w₁, d₁]; simp only [hH, ↓reduceDIte]
    exact (hAff₁ H hH).choose_spec.choose_spec z hz
  let w₂ : PolyCell3 → R3 := fun H => if h : H ∈ cells₂ then (hAff₂ H h).choose else 0
  let d₂ : PolyCell3 → ℝ := fun H => if h : H ∈ cells₂ then (hAff₂ H h).choose_spec.choose else 0
  have hw₂ : ∀ H (hH : H ∈ cells₂), ∀ z ∈ polyCellSet H,
      Φ_step z 2 = inner ℝ (w₂ H) z + d₂ H := by
    intro H hH z hz; dsimp only [w₂, d₂]; simp only [hH, ↓reduceDIte]
    exact (hAff₂ H hH).choose_spec.choose_spec z hz

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    have h := hGPA_aff 0 c
    simpa only [inner_zero_left, zero_add] using h
  have hGPA_abs : ∀ f : R3 → ℝ, IsGlobalPA f → IsGlobalPA (fun z => |f z|) := by
    intro f hf
    have hneg : IsGlobalPA (fun z => -f z) := by
      simpa only [neg_one_mul] using hGPA_smul (-1) f hf
    have hmax := (hGPA_lat f (fun z => -f z) hf hneg).2.2.1
    have hEq : (fun z => |f z|) = (fun z => max (f z) (-f z)) := by
      ext z; exact abs_eq_max_neg
    rwa [hEq]
  have hGPA_ρd : IsGlobalPA (fun z => ρ_step z - r₀) := by
    have hf1 := hGPA_abs _ ((hGPA_lat _ _ (hGPA_Φ 1) (hGPA_const p.1)).2.1)
    have hf2 := hGPA_abs _ ((hGPA_lat _ _ (hGPA_Φ 2) (hGPA_const p.2)).2.1)
    have hρ : IsGlobalPA ρ_step := (hGPA_lat _ _ hf1 hf2).2.2.1
    exact (hGPA_lat _ _ hρ (hGPA_const r₀)).2.1
  obtain ⟨_, cells_ρd, hPart_ρd, hAff_ρd⟩ := hGPA_ρd
  let w_ρd : PolyCell3 → R3 := fun H => if h : H ∈ cells_ρd then (hAff_ρd H h).choose else 0
  let d_ρd : PolyCell3 → ℝ := fun H => if h : H ∈ cells_ρd then (hAff_ρd H h).choose_spec.choose else 0
  have hw_ρd : ∀ H (hH : H ∈ cells_ρd), ∀ z ∈ polyCellSet H,
      ρ_step z - r₀ = inner ℝ (w_ρd H) z + d_ρd H := by
    intro H hH z hz; dsimp only [w_ρd, d_ρd]; simp only [hH, ↓reduceDIte]
    exact (hAff_ρd H hH).choose_spec.choose_spec z hz

  
  let ι₀ : R3 →ᵃ[ℝ] R3 :=
    ({ toFun := fun x => BraidClosure.mkR3 (-x 0) (x 1) (x 2)
       map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, add_comm]
       map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] } :
      R3 →ₗ[ℝ] R3).toAffineMap
  have hι₀_apply : ∀ x : R3, ι₀ x = BraidClosure.mkR3 (-x 0) (x 1) (x 2) := fun _ => rfl
  have hι₀_0 : ∀ x : R3, (ι₀ x) 0 = -x 0 := fun _ => rfl
  have hι₀_1 : ∀ x : R3, (ι₀ x) 1 = x 1 := fun _ => rfl
  have hι₀_2 : ∀ x : R3, (ι₀ x) 2 = x 2 := fun _ => rfl
  have hι₀_inv : ∀ x : R3, ι₀ (ι₀ x) = x := by
    intro x; ext i; fin_cases i <;> simp [hι₀_apply, BraidClosure.mkR3]
  have hCont_ι₀ : Continuous ι₀ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [hι₀_apply, BraidClosure.mkR3]
    · exact (hCont_coord 0).neg
    · exact hCont_coord 1
    · exact hCont_coord 2
  have hInner_ι₀ : ∀ u v : R3, inner ℝ (ι₀ u) v = inner ℝ u (ι₀ v) := by
    intro u v
    rw [hι₀_apply, hInner_mkR3, hInner_r3, hι₀_0, hι₀_1, hι₀_2]; ring

  let q_buf_p : R3 × ℝ := (BraidClosure.mkR3 1 0 0, ℓ_buf0)
  let q_buf_m : R3 × ℝ := (BraidClosure.mkR3 1 0 0, -ℓ_buf0)
  let q_trim_p : R3 × ℝ := (BraidClosure.mkR3 1 0 0, ℓ₂)
  let q_trim_m : R3 × ℝ := (BraidClosure.mkR3 1 0 0, -ℓ₂)
  let q_mit_1 : R3 × ℝ := (BraidClosure.mkR3 0 1 (-1), p.1 - p.2)
  let q_mit_2 : R3 × ℝ := (BraidClosure.mkR3 0 1 1, p.1 + p.2)
  let topCrease : List (R3 × ℝ) := sqFlareCreasePlanes ℓ₂ c₁ p r₀
  let botCrease : List (R3 × ℝ) := topCrease.map (fun q => (ι₀ q.1, q.2))
  let modelPlanes : List (R3 × ℝ) :=
    [q_buf_p, q_buf_m, q_trim_p, q_trim_m, q_mit_1, q_mit_2] ++ topCrease ++ botCrease

  let mkAff3 : R3 → ℝ → R3 → ℝ → R3 → ℝ → (R3 →ᵃ[ℝ] R3) := fun u₀ c₀ u₁ c₁ u₂ c₂ =>
    ({ toFun := fun z => BraidClosure.mkR3 (inner ℝ u₀ z) (inner ℝ u₁ z) (inner ℝ u₂ z)
       map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
       map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] } :
      R3 →ₗ[ℝ] R3).toAffineMap +
      AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀ c₁ c₂)
  let pbPlane : R3 → ℝ → R3 → ℝ → R3 → ℝ → (R3 × ℝ) → (R3 × ℝ) :=
    fun u₀ c₀ u₁ c₁ u₂ c₂ q =>
      (q.1 0 • u₀ + q.1 1 • u₁ + q.1 2 • u₂,
       q.2 - (q.1 0 * c₀ + q.1 1 * c₁ + q.1 2 * c₂))
  let cellPlanes_cut : List (R3 × ℝ) := (cells₀ ++ cells₁ ++ cells₂).flatMap id
  let pbPlanes_cut : List (R3 × ℝ) :=
    cells₀.flatMap fun H₀ =>
      cells₁.flatMap fun H₁ =>
        cells₂.flatMap fun H₂ =>
          modelPlanes.map (pbPlane (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂))
  let planes_cut : List (R3 × ℝ) := cellPlanes_cut ++ pbPlanes_cut
  let K_cut : List AnnTri3 := cutSurfByPlanes planes_cut K
  obtain ⟨_, hOri_Kcut, hCar_Kcut, hBdry_Kcut, hChi_Kcut, _, hCut_Kcut⟩ :=
    hCutPlanes planes_cut K hK_ori

  have hPA_Kcut : ∀ t ∈ K_cut,
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step A (annTriSet t)) ∧
      (∀ q ∈ modelPlanes,
        (∀ y ∈ annTriSet t, inner ℝ q.1 (Φ_step y) ≤ q.2) ∨
        (∀ y ∈ annTriSet t, q.2 ≤ inner ℝ q.1 (Φ_step y))) := by
    intro t ht
    have hCentroid_le : ∀ (w : R3) (b : ℝ),
        ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
        inner ℝ w (triCentroid t) ≤ b →
        ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
      intro w b hDisj hc_le
      rcases hDisj with hle | hge
      · exact hle
      · have hv1 : b ≤ inner ℝ w t.1 := hge t.1 (subset_convexHull ℝ _ (by simp))
        have hv2 : b ≤ inner ℝ w t.2.1 := hge t.2.1 (subset_convexHull ℝ _ (by simp))
        have hv3 : b ≤ inner ℝ w t.2.2 := hge t.2.2 (subset_convexHull ℝ _ (by simp))
        have hc_eq : inner ℝ w (triCentroid t) =
            (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) := by
          simp only [triCentroid, inner_smul_right, inner_add_right]
        have hHalfConv : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
          intro x hx y hy a c ha hc hac
          change inner ℝ w (a • x + c • y) ≤ b
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          have hx' : inner ℝ w x ≤ b := hx
          have hy' : inner ℝ w y ≤ b := hy
          calc a * inner ℝ w x + c * inner ℝ w y
              ≤ a * b + c * b := add_le_add (mul_le_mul_of_nonneg_left hx' ha)
                  (mul_le_mul_of_nonneg_left hy' hc)
            _ = (a + c) * b := by ring
            _ = b := by rw [hac, one_mul]
        have hSubVerts : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | inner ℝ w y ≤ b} := by
          rintro z (rfl | rfl | rfl) <;> change inner ℝ w _ ≤ b <;> linarith
        exact convexHull_min hSubVerts hHalfConv
    have hz0 : triCentroid t ∈ {x : R3 | ∃ H ∈ cells₀, x ∈ polyCellSet H} := by
      rw [← hPart₀.2.2]; trivial
    rcases hz0 with ⟨H₀, hH₀, hzH₀⟩
    have hSub₀ : ∀ y ∈ annTriSet t, y ∈ polyCellSet H₀ := by
      intro y hy q hq
      have hq_mem : q ∈ planes_cut :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨H₀,
          List.mem_append_left _ (List.mem_append_left _ hH₀), hq⟩)
      exact hCentroid_le q.1 q.2 (hCut_Kcut t ht q hq_mem) (hzH₀ q hq) y hy
    have hz1 : triCentroid t ∈ {x : R3 | ∃ H ∈ cells₁, x ∈ polyCellSet H} := by
      rw [← hPart₁.2.2]; trivial
    rcases hz1 with ⟨H₁, hH₁, hzH₁⟩
    have hSub₁ : ∀ y ∈ annTriSet t, y ∈ polyCellSet H₁ := by
      intro y hy q hq
      have hq_mem : q ∈ planes_cut :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨H₁,
          List.mem_append_left _ (List.mem_append_right _ hH₁), hq⟩)
      exact hCentroid_le q.1 q.2 (hCut_Kcut t ht q hq_mem) (hzH₁ q hq) y hy
    have hz2 : triCentroid t ∈ {x : R3 | ∃ H ∈ cells₂, x ∈ polyCellSet H} := by
      rw [← hPart₂.2.2]; trivial
    rcases hz2 with ⟨H₂, hH₂, hzH₂⟩
    have hSub₂ : ∀ y ∈ annTriSet t, y ∈ polyCellSet H₂ := by
      intro y hy q hq
      have hq_mem : q ∈ planes_cut :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨H₂,
          List.mem_append_right _ hH₂, hq⟩)
      exact hCentroid_le q.1 q.2 (hCut_Kcut t ht q hq_mem) (hzH₂ q hq) y hy
    let A_t := mkAff3 (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂)
    have hEqOn : Set.EqOn Φ_step A_t (annTriSet t) := by
      intro y hy; ext i; fin_cases i
      · exact hw₀ H₀ hH₀ y (hSub₀ y hy)
      · exact hw₁ H₁ hH₁ y (hSub₁ y hy)
      · exact hw₂ H₂ hH₂ y (hSub₂ y hy)
    refine ⟨⟨A_t, hEqOn⟩, ?_⟩
    intro q hq
    let pb := pbPlane (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂) q
    have hpb_mem : pb ∈ planes_cut :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨H₀, hH₀,
        List.mem_flatMap.mpr ⟨H₁, hH₁,
          List.mem_flatMap.mpr ⟨H₂, hH₂, List.mem_map.mpr ⟨q, hq, rfl⟩⟩⟩⟩)
    have hpb_id : ∀ y ∈ annTriSet t,
        inner ℝ pb.1 y + (q.1 0 * d₀ H₀ + q.1 1 * d₁ H₁ + q.1 2 * d₂ H₂) =
          inner ℝ q.1 (Φ_step y) := by
      intro y hy
      have hL : inner ℝ pb.1 y =
          q.1 0 * inner ℝ (w₀ H₀) y + q.1 1 * inner ℝ (w₁ H₁) y + q.1 2 * inner ℝ (w₂ H₂) y := by
        dsimp only [pb, pbPlane]
        rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
        simp
      have hR : inner ℝ q.1 (Φ_step y) =
          (inner ℝ (w₀ H₀) y + d₀ H₀) * q.1 0 + (inner ℝ (w₁ H₁) y + d₁ H₁) * q.1 1 +
            (inner ℝ (w₂ H₂) y + d₂ H₂) * q.1 2 := by
        rw [hInner_r3, hw₀ H₀ hH₀ y (hSub₀ y hy), hw₁ H₁ hH₁ y (hSub₁ y hy), hw₂ H₂ hH₂ y (hSub₂ y hy)]
        ring
      rw [hL, hR]; ring
    have hpb2 : pb.2 = q.2 - (q.1 0 * d₀ H₀ + q.1 1 * d₁ H₁ + q.1 2 * d₂ H₂) := rfl
    rcases hCut_Kcut t ht pb hpb_mem with hle | hge
    · left; intro y hy; have h1 := hle y hy; have h2 := hpb_id y hy; rw [hpb2] at h1; linarith
    · right; intro y hy; have h1 := hge y hy; have h2 := hpb_id y hy; rw [hpb2] at h1; linarith

  have hMiter_Kcut : ∀ t ∈ K_cut,
      ((∀ y ∈ annTriSet t, Φ_step y 1 - p.1 ≤ Φ_step y 2 - p.2) ∨
        (∀ y ∈ annTriSet t, Φ_step y 2 - p.2 ≤ Φ_step y 1 - p.1)) ∧
      ((∀ y ∈ annTriSet t, Φ_step y 1 - p.1 ≤ -(Φ_step y 2 - p.2)) ∨
        (∀ y ∈ annTriSet t, -(Φ_step y 2 - p.2) ≤ Φ_step y 1 - p.1)) := by
    intro t ht; refine ⟨?_, ?_⟩
    · rcases (hPA_Kcut t ht).2 q_mit_1 (by simp [modelPlanes]) with hle | hge
      · left; intro y hy; have h := hle y hy; dsimp only [q_mit_1] at h; rw [hInner_mkR3] at h; linarith
      · right; intro y hy; have h := hge y hy; dsimp only [q_mit_1] at h; rw [hInner_mkR3] at h; linarith
    · rcases (hPA_Kcut t ht).2 q_mit_2 (by simp [modelPlanes]) with hle | hge
      · left; intro y hy; have h := hle y hy; dsimp only [q_mit_2] at h; rw [hInner_mkR3] at h; linarith
      · right; intro y hy; have h := hge y hy; dsimp only [q_mit_2] at h; rw [hInner_mkR3] at h; linarith

  have hLeft_p1 : ∀ x : R3, ℓ_buf0 ≤ x 0 → x 0 ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    have hx_abs : |x 0| = x 0 := abs_of_pos (lt_of_lt_of_le hℓbuf0_pos hx_lo)
    exact (hIn_colK x (hx_abs.symm ▸ hx_lo) (hx_abs.symm ▸ hx_hi) hxm).2

  have hCol_p1 : {z : R3 | z ∈ annSurfCarrier K_cut ∧ ℓ_buf0 ≤ Φ_step z 0} =
      h_tilde '' {x : R3 | ℓ_buf0 ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hCar_Kcut]
    ext z; constructor
    · rintro ⟨hzK, hz_lo⟩
      obtain ⟨x, _, hx_hi, hxm, rfl, hΦx⟩ := hDeep_colK z hzK (le_trans hz_lo (le_abs_self _))
      exact ⟨x, ⟨hΦx ▸ hz_lo, (abs_le.mp hx_hi).2, hxm⟩, rfl⟩
    · rintro ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
      have hx_abs : |x 0| = x 0 := abs_of_pos (lt_of_lt_of_le hℓbuf0_pos hx_lo)
      obtain ⟨hxK, hΦx⟩ := hIn_colK x (hx_abs.symm ▸ hx_lo) (hx_abs.symm ▸ hx_hi) hxm
      exact ⟨hxK, hΦx.symm ▸ hx_lo⟩

  have hBdry_p1 : {z : R3 | z ∈ annBdryCarrier K_cut ∧ ℓ_buf0 ≤ Φ_step z 0} =
      h_tilde '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hBdry_Kcut, hK_bdry]
    ext z; constructor
    · rintro ⟨⟨x, ⟨hx0_abs, hxm⟩, rfl⟩, hz_lo⟩
      have hΦx : Φ_step (h_tilde x) = x :=
        (hCol_fwd x (by rw [hx0_abs]; dsimp [c_a, c₁, δ_x]; linarith) (le_of_eq hx0_abs) hxm).2
      have hx_lo : ℓ_buf0 ≤ x 0 := hΦx ▸ hz_lo
      rw [abs_of_pos (lt_of_lt_of_le hℓbuf0_pos hx_lo)] at hx0_abs
      exact ⟨x, ⟨hx0_abs, hxm⟩, rfl⟩
    · rintro ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩
      have hx0_abs : |x 0| = c₁ := by rw [hx0_eq, abs_of_pos hc₁_pos]
      have hΦx : Φ_step (h_tilde x) = x :=
        hLeft_p1 x (by rw [hx0_eq]; linarith) (le_of_eq hx0_eq) hxm
      exact ⟨⟨x, ⟨hx0_abs, hxm⟩, rfl⟩, by rw [hΦx, hx0_eq]; linarith⟩

  have hCut_buf_p1 : ∀ t ∈ K_cut,
      (∀ y ∈ annTriSet t, Φ_step y 0 ≤ ℓ_buf0) ∨ (∀ y ∈ annTriSet t, ℓ_buf0 ≤ Φ_step y 0) := by
    intro t ht
    rcases (hPA_Kcut t ht).2 q_buf_p (by simp [modelPlanes]) with hle | hge
    · left; intro y hy; have h := hle y hy; dsimp only [q_buf_p] at h; rw [hInner_mkR3] at h; linarith
    · right; intro y hy; have h := hge y hy; dsimp only [q_buf_p] at h; rw [hInner_mkR3] at h; linarith

  have hCut_trim_p1 : ∀ t ∈ K_cut,
      (∀ y ∈ annTriSet t, Φ_step y 0 ≤ ℓ₂) ∨ (∀ y ∈ annTriSet t, ℓ₂ ≤ Φ_step y 0) := by
    intro t ht
    rcases (hPA_Kcut t ht).2 q_trim_p (by simp [modelPlanes]) with hle | hge
    · left; intro y hy; have h := hle y hy; dsimp only [q_trim_p] at h; rw [hInner_mkR3] at h; linarith
    · right; intro y hy; have h := hge y hy; dsimp only [q_trim_p] at h; rw [hInner_mkR3] at h; linarith

  obtain ⟨K_le, K_top, hOri_Kle, hOri_Ktop, hSub_Kle, hSub_Ktop,
      hCar_Kle, hCar_Ktop, hBdry_Kle, hBdry_Ktop, hChi_p1⟩ :=
    one_sided_collar_plane_slice_split ℓ_buf0 ℓ₂ c₁ p r₀ h_tilde Φ_step K_cut
      hℓbuf0_lt_2 hℓ2_lt_c1 hr₀_pos hOri_Kcut hCont_ht
      hCol_p1 hLeft_p1 hBdry_p1 (fun t ht => (hPA_Kcut t ht).1)
      hCut_buf_p1 hCut_trim_p1 hMiter_Kcut

  have hLeft_p2 : ∀ x : R3, ℓ_buf0 ≤ x 0 → x 0 ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → (ι₀ ∘ Φ_step) ((h_tilde ∘ ι₀) x) = x := by
    intro x hx_lo hx_hi hxm
    have hy_abs : |(ι₀ x) 0| = x 0 := by
      rw [hι₀_0, abs_neg, abs_of_pos (lt_of_lt_of_le hℓbuf0_pos hx_lo)]
    have hym : max (|(ι₀ x) 1 - p.1|) (|(ι₀ x) 2 - p.2|) = r₀ := by
      rw [hι₀_1, hι₀_2]; exact hxm
    have hΦy : Φ_step (h_tilde (ι₀ x)) = ι₀ x :=
      (hIn_colK (ι₀ x) (hy_abs.symm ▸ hx_lo) (hy_abs.symm ▸ hx_hi) hym).2
    dsimp only [Function.comp_apply]; rw [hΦy, hι₀_inv]

  have hCol_p2 : {z : R3 | z ∈ annSurfCarrier K_le ∧ ℓ_buf0 ≤ (ι₀ ∘ Φ_step) z 0} =
      (h_tilde ∘ ι₀) '' {x : R3 | ℓ_buf0 ≤ x 0 ∧ x 0 ≤ c₁ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hCar_Kle, hCar_Kcut]
    ext z; constructor
    · rintro ⟨⟨hzK, _⟩, hz_lo⟩
      have hz_lo' : ℓ_buf0 ≤ -Φ_step z 0 := hz_lo
      obtain ⟨y, _, hy_hi, hym, rfl, hΦy⟩ := hDeep_colK z hzK (le_trans hz_lo' (neg_le_abs _))
      refine ⟨ι₀ y, ⟨by rw [hι₀_0]; linarith [hΦy ▸ hz_lo'],
        by rw [hι₀_0]; exact le_trans (neg_le_abs _) hy_hi,
        by rw [hι₀_1, hι₀_2]; exact hym⟩, ?_⟩
      dsimp only [Function.comp_apply]; rw [hι₀_inv]
    · rintro ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
      have hy_abs : |(ι₀ x) 0| = x 0 := by
        rw [hι₀_0, abs_neg, abs_of_pos (lt_of_lt_of_le hℓbuf0_pos hx_lo)]
      have hym : max (|(ι₀ x) 1 - p.1|) (|(ι₀ x) 2 - p.2|) = r₀ := by
        rw [hι₀_1, hι₀_2]; exact hxm
      obtain ⟨hyK, hΦy⟩ := hIn_colK (ι₀ x) (hy_abs.symm ▸ hx_lo) (hy_abs.symm ▸ hx_hi) hym
      dsimp only [Function.comp_apply]
      exact ⟨⟨hyK, by rw [hΦy, hι₀_0]; linarith⟩, by rw [hΦy, hι₀_inv]; exact hx_lo⟩

  have hBdry_p2 : {z : R3 | z ∈ annBdryCarrier K_le ∧ ℓ_buf0 ≤ (ι₀ ∘ Φ_step) z 0} =
      (h_tilde ∘ ι₀) '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hBdry_Kle, hBdry_Kcut, hK_bdry]
    ext z; constructor
    · rintro ⟨h_or, hz_lo⟩
      have hz_lo' : ℓ_buf0 ≤ -Φ_step z 0 := hz_lo
      rcases h_or with ⟨⟨y, ⟨hy0_abs, hym⟩, rfl⟩, _⟩ | ⟨y, ⟨hy0_eq, hym⟩, rfl⟩
      · have hΦy : Φ_step (h_tilde y) = y :=
          (hCol_fwd y (by rw [hy0_abs]; dsimp [c_a, c₁, δ_x]; linarith) (le_of_eq hy0_abs) hym).2
        have hy_neg : y 0 < 0 := by rw [hΦy] at hz_lo'; linarith
        rw [abs_of_neg hy_neg] at hy0_abs
        refine ⟨ι₀ y, ⟨by rw [hι₀_0]; exact hy0_abs, by rw [hι₀_1, hι₀_2]; exact hym⟩, ?_⟩
        dsimp only [Function.comp_apply]; rw [hι₀_inv]
      · exfalso
        have hy0_abs : |y 0| = ℓ₂ := by rw [hy0_eq, abs_of_pos hℓ2_pos]
        have hΦy : Φ_step (h_tilde y) = y :=
          (hIn_colK y (by rw [hy0_abs]; linarith) (by rw [hy0_abs]; linarith) hym).2
        rw [hΦy, hy0_eq] at hz_lo'; linarith
    · rintro ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩
      have hy0_abs : |(ι₀ x) 0| = c₁ := by rw [hι₀_0, hx0_eq, abs_neg, abs_of_pos hc₁_pos]
      have hym : max (|(ι₀ x) 1 - p.1|) (|(ι₀ x) 2 - p.2|) = r₀ := by
        rw [hι₀_1, hι₀_2]; exact hxm
      have hΦy : Φ_step (h_tilde (ι₀ x)) = ι₀ x :=
        (hCol_fwd (ι₀ x) (by rw [hy0_abs]; dsimp [c_a, c₁, δ_x]; linarith) (le_of_eq hy0_abs) hym).2
      dsimp only [Function.comp_apply]
      exact ⟨Or.inl ⟨⟨ι₀ x, ⟨hy0_abs, hym⟩, rfl⟩, by rw [hΦy, hι₀_0, hx0_eq]; linarith⟩,
        by rw [hΦy, hι₀_inv, hx0_eq]; linarith⟩

  have hAff_p2 : ∀ t ∈ K_le, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (ι₀ ∘ Φ_step) A (annTriSet t) := by
    intro t ht
    obtain ⟨A_t, hA_t⟩ := (hPA_Kcut t (hSub_Kle t ht)).1
    exact ⟨ι₀.comp A_t, fun y hy => by dsimp [Function.comp_apply]; rw [hA_t hy]⟩

  have hCut_buf_p2 : ∀ t ∈ K_le,
      (∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 0 ≤ ℓ_buf0) ∨
      (∀ y ∈ annTriSet t, ℓ_buf0 ≤ (ι₀ ∘ Φ_step) y 0) := by
    intro t ht
    rcases (hPA_Kcut t (hSub_Kle t ht)).2 q_buf_m (by simp [modelPlanes]) with hle | hge
    · right; intro y hy; have h := hle y hy; dsimp only [q_buf_m] at h; rw [hInner_mkR3] at h
      change ℓ_buf0 ≤ -Φ_step y 0; linarith
    · left; intro y hy; have h := hge y hy; dsimp only [q_buf_m] at h; rw [hInner_mkR3] at h
      change -Φ_step y 0 ≤ ℓ_buf0; linarith

  have hCut_trim_p2 : ∀ t ∈ K_le,
      (∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 0 ≤ ℓ₂) ∨
      (∀ y ∈ annTriSet t, ℓ₂ ≤ (ι₀ ∘ Φ_step) y 0) := by
    intro t ht
    rcases (hPA_Kcut t (hSub_Kle t ht)).2 q_trim_m (by simp [modelPlanes]) with hle | hge
    · right; intro y hy; have h := hle y hy; dsimp only [q_trim_m] at h; rw [hInner_mkR3] at h
      change ℓ₂ ≤ -Φ_step y 0; linarith
    · left; intro y hy; have h := hge y hy; dsimp only [q_trim_m] at h; rw [hInner_mkR3] at h
      change -Φ_step y 0 ≤ ℓ₂; linarith

  have hMiter_p2 : ∀ t ∈ K_le,
      ((∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 1 - p.1 ≤ (ι₀ ∘ Φ_step) y 2 - p.2) ∨
        (∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 2 - p.2 ≤ (ι₀ ∘ Φ_step) y 1 - p.1)) ∧
      ((∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 1 - p.1 ≤ -((ι₀ ∘ Φ_step) y 2 - p.2)) ∨
        (∀ y ∈ annTriSet t, -((ι₀ ∘ Φ_step) y 2 - p.2) ≤ (ι₀ ∘ Φ_step) y 1 - p.1)) :=
    fun t ht => hMiter_Kcut t (hSub_Kle t ht)

  obtain ⟨K_core, K_bot, hOri_Kc, hOri_Kbot, _, hSub_Kbot,
      hCar_Kc_raw, hCar_Kbot, hBdry_Kc_raw, hBdry_Kbot, hChi_p2⟩ :=
    one_sided_collar_plane_slice_split ℓ_buf0 ℓ₂ c₁ p r₀ (h_tilde ∘ ι₀) (ι₀ ∘ Φ_step) K_le
      hℓbuf0_lt_2 hℓ2_lt_c1 hr₀_pos hOri_Kle (hCont_ht.comp hCont_ι₀)
      hCol_p2 hLeft_p2 hBdry_p2 hAff_p2 hCut_buf_p2 hCut_trim_p2 hMiter_p2

  obtain ⟨hInj_fr, hImg_cyl, hImg_bdry, hAff_fr⟩ :=
    collar_cylinder_to_planar_frame_bijection ℓ₂ c₁ p r₀ hℓ2_lt_c1 hr₀_pos

  have hCapZero : ∀ (h_emb Ψ : R3 → R3) (K_cap : List AnnTri3),
      IsOrientedTriSurf2 K_cap →
      (∀ x : R3, ℓ₂ ≤ x 0 → x 0 ≤ c₁ → max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
        Ψ (h_emb x) = x) →
      annSurfCarrier K_cap =
        h_emb '' {x : R3 | ℓ₂ ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} →
      annBdryCarrier K_cap =
        h_emb '' {x : R3 | (x 0 = ℓ₂ ∨ x 0 = c₁) ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} →
      (∀ t ∈ K_cap, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (annTriSet t)) →
      (∀ t ∈ K_cap, ∀ q ∈ sqFlareCreasePlanes ℓ₂ c₁ p r₀,
        (∀ y ∈ annTriSet t, inner ℝ q.1 (Ψ y) ≤ q.2) ∨
        (∀ y ∈ annTriSet t, q.2 ≤ inner ℝ q.1 (Ψ y))) →
      annNegTwoChi K_cap = 0 := by
    intro h_emb Ψ K_cap hOri_cap hLeft_cyl hCar_cap hBdry_cap hAff_cap hCrease_cap
    let C_cyl : Set R3 :=
      {x : R3 | ℓ₂ ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    let C_bdry : Set R3 :=
      {x : R3 | (x 0 = ℓ₂ ∨ x 0 = c₁) ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    let Ψ_fr : R3 → R3 := sqCylToPlanarFrame ℓ₂ c₁ p r₀
    let f_cap : R3 → R3 := Ψ_fr ∘ Ψ
    have hMaps_Ψ : Set.MapsTo Ψ (annSurfCarrier K_cap) C_cyl := by
      intro z hz; rw [hCar_cap] at hz; rcases hz with ⟨x, hx, rfl⟩
      rwa [hLeft_cyl x hx.1 hx.2.1 hx.2.2]
    have hInj_Ψ : Set.InjOn Ψ (annSurfCarrier K_cap) := by
      intro z₁ hz₁ z₂ hz₂ hEq; rw [hCar_cap] at hz₁ hz₂
      rcases hz₁ with ⟨x₁, hx₁, rfl⟩; rcases hz₂ with ⟨x₂, hx₂, rfl⟩
      have h1 := hLeft_cyl x₁ hx₁.1 hx₁.2.1 hx₁.2.2
      have h2 := hLeft_cyl x₂ hx₂.1 hx₂.2.1 hx₂.2.2
      rw [h1, h2] at hEq; rw [hEq]
    have hInj_f : Set.InjOn f_cap (annSurfCarrier K_cap) := hInj_fr.comp hInj_Ψ hMaps_Ψ
    have hAff_f : ∀ t ∈ K_cap, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn f_cap B (annTriSet t) := by
      intro t ht
      obtain ⟨A_t, hA_t⟩ := hAff_cap t ht
      have hT_lo : ∀ x ∈ Ψ '' annTriSet t, ℓ₂ ≤ x 0 := by
        rintro _ ⟨y, hy, rfl⟩; exact (hMaps_Ψ ⟨t, ht, hy⟩).1
      have hT_cr : ∀ q ∈ sqFlareCreasePlanes ℓ₂ c₁ p r₀,
          (∀ x ∈ Ψ '' annTriSet t, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ Ψ '' annTriSet t, q.2 ≤ inner ℝ q.1 x) := by
        intro q hq
        rcases hCrease_cap t ht q hq with hle | hge
        · left; rintro _ ⟨y, hy, rfl⟩; exact hle y hy
        · right; rintro _ ⟨y, hy, rfl⟩; exact hge y hy
      obtain ⟨B_t, hB_t⟩ := hAff_fr (Ψ '' annTriSet t) hT_lo hT_cr
      refine ⟨B_t.comp A_t, fun y hy => ?_⟩
      dsimp only [f_cap, Ψ_fr, Function.comp_apply, AffineMap.comp_apply]
      rw [hB_t (Set.mem_image_of_mem Ψ hy), hA_t hy]
    have hΨ_img_cyl : Ψ '' annSurfCarrier K_cap = C_cyl := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hMaps_Ψ hz
      · intro x hx
        refine ⟨h_emb x, ?_, hLeft_cyl x hx.1 hx.2.1 hx.2.2⟩
        rw [hCar_cap]; exact ⟨x, hx, rfl⟩
    have hΨ_img_bdry : Ψ '' annBdryCarrier K_cap = C_bdry := by
      rw [hBdry_cap]; apply Set.Subset.antisymm
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hx_cyl : x ∈ C_cyl := by
          rcases hx.1 with h0 | h0
          · exact ⟨le_of_eq h0.symm, by linarith, hx.2⟩
          · exact ⟨by linarith, le_of_eq h0, hx.2⟩
        rw [hLeft_cyl x hx_cyl.1 hx_cyl.2.1 hx_cyl.2.2]; exact hx
      · intro x hx
        have hx_cyl : x ∈ C_cyl := by
          rcases hx.1 with h0 | h0
          · exact ⟨le_of_eq h0.symm, by linarith, hx.2⟩
          · exact ⟨by linarith, le_of_eq h0, hx.2⟩
        exact ⟨h_emb x, ⟨x, hx, rfl⟩, hLeft_cyl x hx_cyl.1 hx_cyl.2.1 hx_cyl.2.2⟩
    obtain ⟨hOri_map, hCar_map, hBdry_map, hChi_map⟩ :=
      tri_surf_inj_piecewise_affine_pushforward K_cap (annSurfCarrier K_cap) f_cap
        hOri_cap Set.Subset.rfl hInj_f hAff_f
    have hCar_eq : annSurfCarrier (K_cap.map (fun t => (f_cap t.1, f_cap t.2.1, f_cap t.2.2))) =
        planarFrame 0 1 2 := by rw [hCar_map, Set.image_comp, hΨ_img_cyl, hImg_cyl]
    have hBdry_eq : annBdryCarrier (K_cap.map (fun t => (f_cap t.1, f_cap t.2.1, f_cap t.2.2))) =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      rw [hBdry_map, Set.image_comp, hΨ_img_bdry, hImg_bdry]
    have hChi0 := hFrameZero 0 1 2 _ zero_lt_one one_lt_two hOri_map hCar_eq hBdry_eq
    linarith [hChi_map, hChi0]

  have hChi_top : annNegTwoChi K_top = 0 := by
    refine hCapZero h_tilde Φ_step K_top hOri_Ktop
      (fun x hx_lo hx_hi hxm => hLeft_p1 x (le_trans (le_of_lt hℓbuf0_lt_2) hx_lo) hx_hi hxm)
      hCar_Ktop hBdry_Ktop (fun t ht => (hPA_Kcut t (hSub_Ktop t ht)).1) ?_
    intro t ht q hq
    exact (hPA_Kcut t (hSub_Ktop t ht)).2 q (List.mem_append_left _ (List.mem_append_right _ hq))

  have hChi_bot : annNegTwoChi K_bot = 0 := by
    refine hCapZero (h_tilde ∘ ι₀) (ι₀ ∘ Φ_step) K_bot hOri_Kbot
      (fun x hx_lo hx_hi hxm => hLeft_p2 x (le_trans (le_of_lt hℓbuf0_lt_2) hx_lo) hx_hi hxm)
      hCar_Kbot hBdry_Kbot (fun t ht => hAff_p2 t (hSub_Kbot t ht)) ?_
    intro t ht q hq
    have hq_mem : (ι₀ q.1, q.2) ∈ modelPlanes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rcases (hPA_Kcut t (hSub_Kle t (hSub_Kbot t ht))).2 (ι₀ q.1, q.2) hq_mem with hle | hge
    · left; intro y hy; have h := hle y hy; dsimp only [Function.comp_apply]; rwa [← hInner_ι₀]
    · right; intro y hy; have h := hge y hy; dsimp only [Function.comp_apply]; rwa [← hInner_ι₀]

  have hChi_Kc : annNegTwoChi K_core = annNegTwoChi K := by
    linarith [hChi_Kcut, hChi_p1, hChi_p2, hChi_top, hChi_bot]

  have hCar_Kc : annSurfCarrier K_core = F_core := by
    rw [hCar_Kc_raw, hCar_Kle, hCar_Kcut]
    ext z; simp only [F_core, Function.comp_apply, hι₀_0, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hzK, hhi⟩, hlo⟩; exact ⟨hzK, abs_le.mpr ⟨by linarith, hhi⟩⟩
    · rintro ⟨hzK, habs⟩
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      exact ⟨⟨hzK, hhi⟩, by linarith⟩

  have hNe_Kc : K_core ≠ [] := by
    intro hEmpty
    let x_w : R3 := BraidClosure.mkR3 ℓ₂ (p.1 + r₀) p.2
    have hx_w_m : max (|x_w 1 - p.1|) (|x_w 2 - p.2|) = r₀ := by
      dsimp [x_w, BraidClosure.mkR3]
      rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr₀_pos, max_eq_left (le_of_lt hr₀_pos)]
    have hx_w_0 : |x_w 0| = ℓ₂ := by dsimp [x_w, BraidClosure.mkR3]; exact abs_of_pos hℓ2_pos
    obtain ⟨hzK, hΦz⟩ := hIn_colK x_w (by rw [hx_w_0]; linarith) (by rw [hx_w_0]; linarith) hx_w_m
    have hzF : h_tilde x_w ∈ F_core := ⟨hzK, by rw [hΦz, hx_w_0]⟩
    rw [← hCar_Kc, hEmpty] at hzF
    rcases hzF with ⟨_, ⟨⟩, _⟩

  have hKc_bdry_iff : ∀ z : R3, z ∈ annBdryCarrier K_core ↔ z ∈ F_core ∧ |Φ_step z 0| = ℓ₂ := by
    intro z
    rw [hBdry_Kc_raw, hBdry_Kle, hBdry_Kcut, hK_bdry]
    constructor
    · rintro (⟨h_or, hneg_lt⟩ | ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩)
      · have hneg_lt' : -Φ_step z 0 < ℓ_buf0 := hneg_lt
        rcases h_or with ⟨⟨x, ⟨hx0_abs, hxm⟩, rfl⟩, hpos_lt⟩ | ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩
        · exfalso
          have hΦx : Φ_step (h_tilde x) = x :=
            (hCol_fwd x (by rw [hx0_abs]; dsimp [c_a, c₁, δ_x]; linarith) (le_of_eq hx0_abs) hxm).2
          rw [hΦx] at hpos_lt hneg_lt'
          have hx_lt : |x 0| < ℓ_buf0 := abs_lt.mpr ⟨by linarith, hpos_lt⟩
          have hx_c1 : |x 0| = c₁ := hx0_abs
          linarith [hℓbuf0_lt_2, hℓ2_lt_c1]
        · have hx0_abs : |x 0| = ℓ₂ := by rw [hx0_eq, abs_of_pos hℓ2_pos]
          obtain ⟨hxK, hΦx⟩ := hIn_colK x (by rw [hx0_abs]; linarith) (by rw [hx0_abs]; linarith) hxm
          exact ⟨⟨hxK, by rw [hΦx, hx0_abs]⟩, by rw [hΦx, hx0_abs]⟩
      · have hy_abs : |(ι₀ x) 0| = ℓ₂ := by rw [hι₀_0, hx0_eq, abs_neg, abs_of_pos hℓ2_pos]
        have hym : max (|(ι₀ x) 1 - p.1|) (|(ι₀ x) 2 - p.2|) = r₀ := by rw [hι₀_1, hι₀_2]; exact hxm
        obtain ⟨hyK, hΦy⟩ := hIn_colK (ι₀ x) (by rw [hy_abs]; linarith) (by rw [hy_abs]; linarith) hym
        dsimp only [Function.comp_apply]
        exact ⟨⟨hyK, by rw [hΦy, hy_abs]⟩, by rw [hΦy, hy_abs]⟩
    · rintro ⟨⟨hzK, _⟩, habs_eq⟩
      obtain ⟨x, _, _, hxm, rfl, hΦx⟩ := hDeep_colK z hzK (by rw [habs_eq]; linarith)
      have hx0_abs : |x 0| = ℓ₂ := hΦx ▸ habs_eq
      rcases le_or_gt 0 (x 0) with hnn | hneg
      · have hx0_eq : x 0 = ℓ₂ := by rwa [abs_of_nonneg hnn] at hx0_abs
        exact Or.inl ⟨Or.inr ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩, by
          change -Φ_step (h_tilde x) 0 < ℓ_buf0; rw [hΦx, hx0_eq]; linarith⟩
      · have hx0_eq : x 0 = -ℓ₂ := by have := abs_of_neg hneg; linarith
        refine Or.inr ⟨ι₀ x, ⟨by rw [hι₀_0, hx0_eq]; ring, by rw [hι₀_1, hι₀_2]; exact hxm⟩, ?_⟩
        dsimp only [Function.comp_apply]; rw [hι₀_inv]

  
  obtain ⟨c_shell, R_box, planes_2, cells_W₀,
      hc_shell, hRbox_pos, hY_in_box, hGrid_p2, hCells_G2_ex, hAvoid_p2,
      hW_sub_intY, hW_in_box, hW_ne, hComp_W, hInt_W_eq, hPart_W0,
      hLocalBdry_W, hAvoidLines_W⟩ :=
    generic_wcore_partition_and_local_bdry_conn _hTK hArr η hη
      h_tilde h_tilde_inv Φ_step Y_m cells_Ym p r₀ δ_r δ_col μ_r
      hCont_ht hOpen_ht hCont_inv hLeft_ht hComp_Y hPart_Y hSub_Y
      hδ_pos hr₀_ge hμ_pos hμ_le hδ_col_pos hδ_col_le hRing_in_Y
      hGPA_Φ hΦ_col hΦ_err
  let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
  have hc_shell_pos : 0 < c_shell := by linarith [hc_shell.1]
  have hc_shell_lt_δ : c_shell < δ_r := by linarith [hc_shell.2]
  have hc_shell_lt_r0 : c_shell < r₀ := by linarith [hc_shell.2]

  obtain ⟨cells_G₂, hPart_G₂, hAff_G₂⟩ := hCells_G2_ex
  let w_g2 : PolyCell3 → R3 := fun H => if h : H ∈ cells_G₂ then (hAff_G₂ H h).1.choose else 0
  let d_g2 : PolyCell3 → ℝ := fun H => if h : H ∈ cells_G₂ then (hAff_G₂ H h).1.choose_spec.choose else 0
  have hw_g2 : ∀ H (hH : H ∈ cells_G₂), ∀ z ∈ polyCellSet H,
      |ρ_step z - r₀| = inner ℝ (w_g2 H) z + d_g2 H := by
    intro H hH z hz; dsimp only [w_g2, d_g2]; simp only [hH, ↓reduceDIte]
    exact (hAff_G₂ H hH).1.choose_spec.choose_spec z hz

  have hF_rad_lt : ∀ z ∈ F_core, |ρ_step z - r₀| < δ_r - (15 / 8 : ℝ) * μ_r := by
    rintro z ⟨hzK, _⟩
    have hzY : z ∈ Y_m := hK_in_Y hzK
    have hdρ := hRho_diff z hzY
    have hm := hK_rad_margin z hzK
    have htri : |ρ_step z - r₀| ≤
        |ρ_step z - max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)| +
        |max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) - r₀| := by
      calc |ρ_step z - r₀|
          = |(ρ_step z - max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)) +
             (max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) - r₀)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith

  have hSub_FW : F_core ⊆ W_core := by
    intro z hz
    exact ⟨hK_in_Y hz.1, hz.2, le_of_lt (lt_trans (hF_rad_lt z hz) (by linarith [hc_shell.1]))⟩

  have hF_bdry : ∀ z ∈ F_core, z ∈ W_core \ interior W_core ↔ |Φ_step z 0| = ℓ₂ := by
    intro z hzF
    have hzW : z ∈ W_core := hSub_FW hzF
    have hz_intY : z ∈ interior Y_m := hK_in_intY hzF.1
    have hz_rad : |ρ_step z - r₀| < c_shell :=
      lt_trans (hF_rad_lt z hzF) (by linarith [hc_shell.1])
    rw [hInt_W_eq]
    constructor
    · rintro ⟨_, hnint⟩
      rcases lt_or_eq_of_le hzF.2 with hlt | heq
      · exfalso; exact hnint ⟨hz_intY, hlt, hz_rad⟩
      · exact heq
    · intro heq
      refine ⟨hzW, fun h => ?_⟩
      have hlt2 : |Φ_step z 0| < ℓ₂ := h.2.1
      linarith

  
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
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b; ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq, hInner_mkR3]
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
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_⟩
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
  have hFrameSlab : ∀ (a₀ b₀ r₁ r₂ : ℝ),
      a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
      ∃ cells : List PolyCell3, IsPolyCellPartition
        {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
          r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂} cells := by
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
    have hPartF := hBoxListPart (List.finRange 4) loF hiF (List.nodup_finRange 4)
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
    rw [hSetEq]; exact ⟨_, hPartF⟩

  let X_end : Set R3 :=
    {x : R3 | ℓ_b ≤ |x 0| ∧ |x 0| ≤ ℓ₃ ∧
      r₀ - δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + δ_r}
  obtain ⟨cells_Xend, hPart_Xend⟩ : ∃ cells : List PolyCell3, IsPolyCellPartition X_end cells := by
    let S_neg := {x : R3 | -ℓ₃ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
      r₀ - δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + δ_r}
    let S_pos := {x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₃ ∧
      r₀ - δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + δ_r}
    obtain ⟨cells_neg, hPart_neg⟩ :=
      hFrameSlab (-ℓ₃) (-ℓ_b) (r₀ - δ_r) (r₀ + δ_r) (by linarith) (by linarith) (by linarith)
    obtain ⟨cells_pos, hPart_pos⟩ :=
      hFrameSlab ℓ_b ℓ₃ (r₀ - δ_r) (r₀ + δ_r) (by linarith) (by linarith) (by linarith)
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
    exact ⟨cells_neg ++ cells_pos,
      hAppendPart hPart_neg hPart_pos (hDisj_np.mono interior_subset interior_subset)⟩

  let B_col : ℝ := |p.1| + |p.2| + r₀ + 2 * δ_r
  have hBcol_nonneg : 0 ≤ B_col := by dsimp [B_col]; linarith [abs_nonneg p.1, abs_nonneg p.2]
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
      by dsimp [ℓ₃, c_a, c₁, δ_x] at hδ_col_le h0hi ⊢; linarith,
      le_trans hx1 hBcol_le_Ncol, le_trans hx2 hBcol_le_Ncol⟩
  obtain ⟨_, cells_ht_end, hPart_ht_end, hAff_ht_end⟩ := hPA_Xend

  
  let longThresholds : List ℝ :=
    [0, ℓ_buf, -ℓ_buf, ℓ_a, -ℓ_a, ℓ_b, -ℓ_b, ℓ₁', -ℓ₁'] ++
      (List.range 6).flatMap (fun m : ℕ =>
        [ℓ_a + (m : ℝ) / 5 * (ℓ_b - ℓ_a), -(ℓ_a + (m : ℝ) / 5 * (ℓ_b - ℓ_a))])
  let raw_W0 : List (R3 × ℝ) := cells_W₀.flatMap id
  let raw_PA : List (R3 × ℝ) := (cells₀ ++ cells₁ ++ cells₂ ++ cells_ρd).flatMap id
  let raw_ρ0 : List (R3 × ℝ) := cells_ρd.map (fun H => (w_ρd H, -d_ρd H))
  let raw_guard : List (R3 × ℝ) :=
    cells_G₂.map (fun H => (w_g2 H, (δ_r - (14 / 8 : ℝ) * μ_r) - d_g2 H))
  let raw_long : List (R3 × ℝ) :=
    cells₀.flatMap (fun H₀ => longThresholds.map (fun c => (w₀ H₀, c - d₀ H₀)))
  let raw_ht_pb : List (R3 × ℝ) :=
    cells₀.flatMap fun H₀ =>
      cells₁.flatMap fun H₁ =>
        cells₂.flatMap fun H₂ =>
          (cells_ht_end.flatMap id).map
            (pbPlane (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂))
  let raw_Kcore : List (R3 × ℝ) :=
    K_core.flatMap fun Δ =>
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      let e₁ := -crossR3 n (Δ.2.1 - Δ.1)
      let e₂ := -crossR3 n (Δ.2.2 - Δ.2.1)
      let e₃ := -crossR3 n (Δ.1 - Δ.2.2)
      [(n, inner ℝ n Δ.1), (e₁, inner ℝ e₁ Δ.1), (e₂, inner ℝ e₂ Δ.2.1), (e₃, inner ℝ e₃ Δ.2.2)]
  let raw_extra : List (R3 × ℝ) :=
    raw_W0 ++ raw_PA ++ raw_ρ0 ++ raw_guard ++ raw_long ++ raw_ht_pb ++ raw_Kcore
  let planes_core : List (R3 × ℝ) :=
    planes_2 ++ raw_extra.filter (fun q => @decide (q.1 ≠ 0) (Classical.propDecidable _))

  have hMem_extra : ∀ q ∈ raw_extra, q.1 ≠ 0 → q ∈ planes_core := by
    intro q hq hne
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨hq, ?_⟩)
    exact @decide_eq_true _ (Classical.propDecidable _) hne
  have hSub_p2_core : ∀ q ∈ planes_2, q ∈ planes_core := fun q hq => List.mem_append_left _ hq

  have hGrid_core : HasCubeGridPlanes planes_core R_box 1 := by
    refine ⟨hGrid_p2.1, hGrid_p2.2.1, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hp2 | hex
      · exact hGrid_p2.2.2.1 q hp2
      · exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hex).2
    · intro q hq; exact hSub_p2_core q (hGrid_p2.2.2.2 q hq)

  have hPoset := hArr planes_core R_box 1 hGrid_core
  have hEuler := polytope_and_central_arrangement_euler_eq_two planes_core R_box 1 hGrid_core hPoset
  have hW0_planes : ∀ H ∈ cells_W₀, ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_core := by
    intro H hH q hq hne
    apply hMem_extra _ _ hne
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨H, hH, hq⟩))))))

  obtain ⟨chambers_W, chambers_out, hSplit⟩ :=
    pl_manifold_chamber_partition_and_local_chamber_conn W_core cells_W₀ R_box 1 planes_core
      hGrid_core hPoset hW_in_box hW_ne hComp_W hPart_W0 hW0_planes hLocalBdry_W hAvoidLines_W

  obtain ⟨hDeg3_K0, hBdry_K0, hEdgeLk_K0, hVertLk_K0⟩ :=
    graded_poset_combman3_links_and_bdry simplicial_2complex_f2_euler_le_one
      W_core planes_core R_box 1 chambers_W chambers_out hGrid_core hPoset hEuler hSplit

  let K₀ : CombMan3 := arrBuildCombMan3 planes_core R_box chambers_W
  have hChW_props : ∀ τ ∈ chambers_W, τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3 := by
    intro τ hτ
    have hmem : τ ∈ chambers_W ∪ chambers_out := Finset.mem_union_left _ hτ
    rw [hSplit.2.2.1] at hmem
    have hf := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem
    exact ⟨hf.1, hf.2⟩

  obtain ⟨hAct_iff, hInj_vertOf, _hImg_vertOf, hPos_vertOf,
      hTets_ne_K0, hNodup_K0, hEveryVert_K0, hDet_K0, hInj_K0,
      hImg_K0_union, _hNewBdry_K0, hOldBdry_K0, hSimp4_K0, _⟩ :=
    hPoset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 chambers_W hSplit.1 hChW_props

  have hImg_K0 : K₀.geomMap '' K₀.carrier = W_core := by
    change (arrBuildCombMan3 planes_core R_box chambers_W).geomMap ''
        (arrBuildCombMan3 planes_core R_box chambers_W).carrier = W_core
    rw [hImg_K0_union, ← hSplit.2.2.2.1]

  have hLoc_K0 : IsLocalCombMan3 W_core K₀ := by
    refine ⟨hTets_ne_K0, hNodup_K0, hEveryVert_K0, hDet_K0,
      fun v => hInj_K0.mono (by rintro w ⟨t, ht, _, hw⟩; exact ⟨t, ht, hw⟩),
      hDeg3_K0, hEdgeLk_K0, hVertLk_K0,
      fun w hw => hImg_K0 ▸ Set.mem_image_of_mem _ hw, ?_⟩
    intro f hf
    have hbf : K₀.isBdryFace f := (hOldBdry_K0 f).mp hf
    refine ⟨hbf, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← hBdry_K0]
    exact ⟨w, ⟨f, hbf, hw⟩, rfl⟩

  obtain ⟨hLoc_K1, hInj_K1, hImg_K1, hBdry_K1, hTet1_parent⟩ :=
    comb_sd_preserves_local_comb_man3 W_core K₀ hLoc_K0 hInj_K0 hImg_K0 hBdry_K0
  let K₁ : CombMan3 := combSd K₀

  
  have hFaceSubCell : ∀ (τ : ArrSign planes_core.length) (z : R3) (H : PolyCell3),
      z ∈ arrRelInt planes_core R_box τ → z ∈ polyCellSet H →
      (∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_core) →
      arrClosedFace planes_core R_box τ ⊆ polyCellSet H := by
    intro τ z H hz_rel hz_H hH_in y hy q hq
    by_cases hq0 : q.1 = 0
    · have hz_q := hz_H q hq; rw [hq0, inner_zero_left] at hz_q ⊢; exact hz_q
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hH_in q hq hq0)
      let i : Fin planes_core.length := ⟨idx, hidx⟩
      have hz_le : inner ℝ (planes_core[i.val]'i.isLt).1 z ≤ (planes_core[i.val]'i.isLt).2 := hz_H _ hq
      have hτ_ne2 : τ i ≠ 2 := by
        rw [← hz_rel.2]; dsimp [arrPtSign]
        split_ifs with hlt heq
        · decide
        · decide
        · exfalso
          rcases lt_or_eq_of_le hz_le with h1 | h2
          · exact hlt h1
          · exact heq h2
      exact (hy.2 i).1 hτ_ne2

  have hFaceAffΦ : ∀ (τ : ArrSign planes_core.length), τ ∈ arrRealizable planes_core R_box →
      ∃ (H₀ H₁ H₂ : PolyCell3), H₀ ∈ cells₀ ∧ H₁ ∈ cells₁ ∧ H₂ ∈ cells₂ ∧
        arrClosedFace planes_core R_box τ ⊆ polyCellSet H₀ ∧
        arrClosedFace planes_core R_box τ ⊆ polyCellSet H₁ ∧
        arrClosedFace planes_core R_box τ ⊆ polyCellSet H₂ ∧
        Set.EqOn Φ_step (mkAff3 (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂))
          (arrClosedFace planes_core R_box τ) := by
    intro τ hτ
    let z := arrBary planes_core R_box τ
    have hz_rel : z ∈ arrRelInt planes_core R_box τ :=
      (hPoset.2.2.2.2.2.2.2.2.2.1 τ hτ).2.2.1
    have hz0 : z ∈ {x : R3 | ∃ H ∈ cells₀, x ∈ polyCellSet H} := by rw [← hPart₀.2.2]; trivial
    rcases hz0 with ⟨H₀, hH₀, hzH₀⟩
    have hz1 : z ∈ {x : R3 | ∃ H ∈ cells₁, x ∈ polyCellSet H} := by rw [← hPart₁.2.2]; trivial
    rcases hz1 with ⟨H₁, hH₁, hzH₁⟩
    have hz2 : z ∈ {x : R3 | ∃ H ∈ cells₂, x ∈ polyCellSet H} := by rw [← hPart₂.2.2]; trivial
    rcases hz2 with ⟨H₂, hH₂, hzH₂⟩
    have hPA_mem : ∀ H ∈ cells₀ ++ cells₁ ++ cells₂ ++ cells_ρd, ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_core := by
      intro H hH q hq hne
      apply hMem_extra _ _ hne
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨H, hH, hq⟩))))))
    have hSub0 := hFaceSubCell τ z H₀ hz_rel hzH₀ (hPA_mem H₀
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hH₀))))
    have hSub1 := hFaceSubCell τ z H₁ hz_rel hzH₁ (hPA_mem H₁
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hH₁))))
    have hSub2 := hFaceSubCell τ z H₂ hz_rel hzH₂ (hPA_mem H₂
      (List.mem_append_left _ (List.mem_append_right _ hH₂)))
    refine ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, hSub0, hSub1, hSub2, ?_⟩
    intro y hy; ext i; fin_cases i
    · exact hw₀ H₀ hH₀ y (hSub0 hy)
    · exact hw₁ H₁ hH₁ y (hSub1 hy)
    · exact hw₂ H₂ hH₂ y (hSub2 hy)

  have hCol_W_buf : ∀ z ∈ W_core, ℓ_buf ≤ |Φ_step z 0| →
      h_tilde (Φ_step z) = z ∧ (z ∈ F_core ↔ ρ_step z = r₀) := by
    intro z hzW hlo
    obtain ⟨hΦ_eq_inv, hht_eq⟩ := hDeepCol z hzW.1
      (le_trans (le_of_lt hℓbuf0_lt_buf) hlo)
      (le_trans hzW.2.1 (by linarith))
      (le_trans hzW.2.2 (le_of_lt hc_shell_lt_δ))
    refine ⟨hht_eq, ?_⟩
    constructor
    · rintro ⟨hzK, _⟩
      obtain ⟨x, _, _, hxm, rfl, hΦx⟩ := hDeep_colK z hzK (le_trans (le_of_lt hℓbuf0_lt_buf) hlo)
      dsimp [ρ_step]; rwa [hΦx]
    · intro hρ_eq
      let x := Φ_step z
      have hzx : h_tilde x = z := hht_eq
      have hx0_lo : c_a - δ_col ≤ |x 0| := le_trans (by dsimp [ℓ_buf]; linarith) hlo
      have hx0_hi : |x 0| ≤ c₁ := le_trans hzW.2.1 (le_of_lt hℓ2_lt_c1)
      have hzK : z ∈ annSurfCarrier K := by
        rw [← hzx]; exact (hCol_fwd x hx0_lo hx0_hi hρ_eq).1
      exact ⟨hzK, hzW.2.1⟩

  have hCol_fwd_W : ∀ x : R3, ℓ_buf ≤ |x 0| → |x 0| ≤ ℓ₂ →
      |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
      h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hM_le
    have hM_2δ : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ 2 * δ_r := by linarith
    rcases abs_le.mp hM_2δ with ⟨hm1, hm2⟩
    have hΦx : Φ_step (h_tilde x) = x := hΦ_col x
      (by dsimp [ℓ_buf, c_a, c₁, δ_x] at hδ_col_le hx_lo ⊢; linarith)
      (by dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le hx_hi ⊢; linarith)
      (by linarith) (by linarith)
    have hzY : h_tilde x ∈ Y_m := interior_subset (hRing_in_Y ⟨x,
      ⟨by dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_le hx_hi ⊢; linarith, by linarith, by linarith⟩, rfl⟩)
    refine ⟨⟨hzY, by rw [hΦx]; exact hx_hi, ?_⟩, hΦx⟩
    dsimp [ρ_step]; rwa [hΦx]

  have hCol_fwd_F : ∀ x : R3, ℓ_buf ≤ |x 0| → |x 0| ≤ ℓ₂ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      h_tilde x ∈ F_core ∧ Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    obtain ⟨hxK, hΦx⟩ := hIn_colK x (le_trans (le_of_lt hℓbuf0_lt_buf) hx_lo)
      (le_trans hx_hi (le_of_lt hℓ2_lt_c1)) hxm
    exact ⟨⟨hxK, hΦx.symm ▸ hx_hi⟩, hΦx⟩

  
  have hCrossLagrange : ∀ u v : R3,
      inner ℝ (crossR3 u v) (crossR3 u v) + (inner ℝ u v) ^ 2 =
        inner ℝ u u * inner ℝ v v := by
    intro u v
    have h0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have h1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have h2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    simp only [hInner_r3, crossR3, h0, h1, h2]; ring

  have hTriPlanes : ∀ Δ ∈ K_core,
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      let e₁ := -crossR3 n (Δ.2.1 - Δ.1)
      let e₂ := -crossR3 n (Δ.2.2 - Δ.2.1)
      let e₃ := -crossR3 n (Δ.1 - Δ.2.2)
      (n, inner ℝ n Δ.1) ∈ planes_core ∧
      (e₁, inner ℝ e₁ Δ.1) ∈ planes_core ∧
      (e₂, inner ℝ e₂ Δ.2.1) ∈ planes_core ∧
      (e₃, inner ℝ e₃ Δ.2.2) ∈ planes_core := by
    intro Δ hΔ n e₁ e₂ e₃
    have hNonCol : ¬ Collinear ℝ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) := hOri_Kc.2.2.1 Δ hΔ
    have hba : Δ.2.1 - Δ.1 ≠ 0 := by
      intro h0; have hEq : Δ.2.1 = Δ.1 := sub_eq_zero.mp h0
      apply hNonCol
      have hSet : ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) = {Δ.1, Δ.2.2} := by ext x; simp [hEq]
      rw [hSet]; exact collinear_pair ℝ Δ.1 Δ.2.2
    have hcb : Δ.2.2 - Δ.2.1 ≠ 0 := by
      intro h0; have hEq : Δ.2.2 = Δ.2.1 := sub_eq_zero.mp h0
      apply hNonCol
      have hSet : ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) = {Δ.1, Δ.2.1} := by ext x; simp [hEq]
      rw [hSet]; exact collinear_pair ℝ Δ.1 Δ.2.1
    have hac : Δ.1 - Δ.2.2 ≠ 0 := by
      intro h0; have hEq : Δ.2.2 = Δ.1 := (sub_eq_zero.mp h0).symm
      apply hNonCol
      have hSet : ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) = {Δ.1, Δ.2.1} := by ext x; simp [hEq]; tauto
      rw [hSet]; exact collinear_pair ℝ Δ.1 Δ.2.1
    have hn_ne : n ≠ 0 := by
      intro hn0; apply hNonCol
      let u := Δ.2.1 - Δ.1; let v := Δ.2.2 - Δ.1
      have hlag : inner ℝ n n + (inner ℝ u v) ^ 2 = inner ℝ u u * inner ℝ v v := hCrossLagrange u v
      rw [hn0, inner_zero_left, zero_add] at hlag
      have huu_pos : 0 < inner ℝ u u := real_inner_self_pos.mpr hba
      let r : ℝ := inner ℝ u v / inner ℝ u u
      have hdiff_zero : inner ℝ (v - r • u) (v - r • u) = 0 := by
        have hexp : ∀ a b : R3, inner ℝ (a - r • b) (a - r • b) =
            inner ℝ a a - 2 * r * inner ℝ b a + r ^ 2 * inner ℝ b b := by
          intro a b
          rw [inner_sub_left, inner_sub_right, inner_sub_right,
              real_inner_smul_left, real_inner_smul_right,
              real_inner_smul_left, real_inner_smul_right, real_inner_comm a b]; ring
        rw [hexp v u]; have huu_ne : inner ℝ u u ≠ 0 := ne_of_gt huu_pos
        dsimp [r]; field_simp [huu_ne]; linarith
      have hv_eq : v = r • u := sub_eq_zero.mp (inner_self_eq_zero.mp hdiff_zero)
      rw [collinear_iff_of_mem (Set.mem_insert Δ.1 _)]
      refine ⟨u, ?_⟩
      rintro x (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [u]⟩
      · exact ⟨r, by dsimp [u, v] at hv_eq ⊢; rw [← hv_eq]; abel⟩
    have hCrossOrth : ∀ w : R3, w ≠ 0 → inner ℝ n w = 0 → -crossR3 n w ≠ 0 := by
      intro w hw hnw h0
      have hc0 : crossR3 n w = 0 := neg_eq_zero.mp h0
      have hlag := hCrossLagrange n w
      rw [hc0, inner_zero_left, hnw] at hlag
      nlinarith [real_inner_self_pos.mpr hn_ne, real_inner_self_pos.mpr hw]
    have hCrossOrthPair : ∀ u v : R3, inner ℝ (crossR3 u v) u = 0 ∧ inner ℝ (crossR3 u v) v = 0 := by
      intro u v; constructor <;> { dsimp [crossR3]; rw [hInner_mkR3]; ring }
    have hOrth1 : inner ℝ n (Δ.2.1 - Δ.1) = 0 := (hCrossOrthPair (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)).1
    have hOrth3 : inner ℝ n (Δ.1 - Δ.2.2) = 0 := by
      have heq : Δ.1 - Δ.2.2 = -(Δ.2.2 - Δ.1) := by abel
      rw [heq, inner_neg_right, (hCrossOrthPair (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)).2, neg_zero]
    have hOrth2 : inner ℝ n (Δ.2.2 - Δ.2.1) = 0 := by
      have heq : Δ.2.2 - Δ.2.1 = -(Δ.2.1 - Δ.1) - (Δ.1 - Δ.2.2) := by abel
      rw [heq, inner_sub_right, inner_neg_right, hOrth1, hOrth3]; ring
    have hInRaw : ∀ q ∈ [(n, inner ℝ n Δ.1), (e₁, inner ℝ e₁ Δ.1),
        (e₂, inner ℝ e₂ Δ.2.1), (e₃, inner ℝ e₃ Δ.2.2)], q ∈ raw_extra := by
      intro q hq
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨Δ, hΔ, hq⟩)
    exact ⟨hMem_extra _ (hInRaw _ (by simp)) hn_ne,
      hMem_extra _ (hInRaw _ (by simp)) (hCrossOrth _ hba hOrth1),
      hMem_extra _ (hInRaw _ (by simp)) (hCrossOrth _ hcb hOrth2),
      hMem_extra _ (hInRaw _ (by simp)) (hCrossOrth _ hac hOrth3)⟩

  have hRk2_int : ∀ τ₂ ∈ arrRealizable planes_core R_box,
      arrRank planes_core τ₂ = 2 → arrClosedFace planes_core R_box τ₂ ⊆ F_core →
      |Φ_step (arrBary planes_core R_box τ₂) 0| < ℓ₂ := by
    intro τ₂ hτ₂ hRk2 hSubF
    let z := arrBary planes_core R_box τ₂
    have hz_rel : z ∈ arrRelInt planes_core R_box τ₂ :=
      (hPoset.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂).2.2.1
    have hRelSubFace : arrRelInt planes_core R_box τ₂ ⊆ arrClosedFace planes_core R_box τ₂ := by
      rw [(hPoset.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂).2.2.2]; exact subset_closure
    have hz_face : z ∈ arrClosedFace planes_core R_box τ₂ := hRelSubFace hz_rel
    obtain ⟨ε, hε, _, hDir_rel⟩ := hPoset.2.2.2.2.2.2.2.2.1 τ₂ hτ₂ z hz_rel
    obtain ⟨H₀, H₁, H₂, _, _, _, _, _, _, hEqB⟩ := hFaceAffΦ τ₂ hτ₂
    let B := mkAff3 (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂)
    have hLe2 : ∀ y ∈ arrClosedFace planes_core R_box τ₂, |Φ_step y 0| ≤ ℓ₂ :=
      fun y hy => (hSubF hy).2
    have hCol : ∀ y ∈ arrClosedFace planes_core R_box τ₂, ℓ_b ≤ |Φ_step y 0| →
        h_tilde (Φ_step y) = y ∧ max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r₀ := by
      intro y hy hlo
      have hyF : y ∈ F_core := hSubF hy
      obtain ⟨hht, hiff⟩ := hCol_W_buf y (hSub_FW hyF)
        (le_trans (le_of_lt (lt_trans hℓbuf_lt_a hℓa_lt_b)) hlo)
      exact ⟨hht, hiff.mp hyF⟩
    rcases lt_or_eq_of_le (hLe2 z hz_face) with hlt | heq
    · exact hlt
    · exfalso
      have hℓb_lt_2 : ℓ_b < ℓ₂ := lt_trans hℓb_lt_1 hℓ1_lt_2
      obtain ⟨δ₀, hδ₀, hBall⟩ := Metric.continuousAt_iff.mp hCont_Φ0.continuousAt
        ((ℓ₂ - ℓ_b) / 2) (by linarith)
      let δ : ℝ := min ε δ₀
      have hδ_pos : 0 < δ := lt_min hε hδ₀
      have hz_col := hCol z hz_face (by linarith)
      have hBz : Φ_step z = B z := hEqB hz_face
      have hStep : ∀ w ∈ arrDirSubmod planes_core τ₂, ‖w‖ < δ →
          z + w ∈ arrClosedFace planes_core R_box τ₂ ∧
          Φ_step (z + w) = B z + B.linear w ∧
          ℓ_b ≤ |Φ_step (z + w) 0| := by
        intro w hw hwn
        have hface : z + w ∈ arrClosedFace planes_core R_box τ₂ :=
          hRelSubFace (hDir_rel w hw (lt_of_lt_of_le hwn (min_le_left _ _)))
        have hdist : dist (z + w) z < δ₀ := by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le hwn (min_le_right _ _)
        have hφ_diff : |Φ_step (z + w) 0 - Φ_step z 0| < (ℓ₂ - ℓ_b) / 2 := hBall hdist
        have hlo : ℓ_b ≤ |Φ_step (z + w) 0| := by
          have htri : |Φ_step z 0| ≤ |Φ_step (z + w) 0| + |Φ_step (z + w) 0 - Φ_step z 0| := by
            calc |Φ_step z 0| = |Φ_step (z + w) 0 - (Φ_step (z + w) 0 - Φ_step z 0)| := by ring_nf
              _ ≤ |Φ_step (z + w) 0| + |-(Φ_step (z + w) 0 - Φ_step z 0)| := abs_add_le _ _
              _ = |Φ_step (z + w) 0| + |Φ_step (z + w) 0 - Φ_step z 0| := by rw [abs_neg]
          linarith
        have hBzw : Φ_step (z + w) = B z + B.linear w := by
          rw [hEqB hface, show z + w = w +ᵥ z from add_comm z w, AffineMap.map_vadd, vadd_eq_add, add_comm]
        exact ⟨hface, hBzw, hlo⟩
      let L_res : arrDirSubmod planes_core τ₂ →ₗ[ℝ] R3 := B.linear.domRestrict (arrDirSubmod planes_core τ₂)
      have hInj_L : Function.Injective L_res := by
        intro ⟨v, hv⟩ ⟨u, hu⟩ hEq
        have hLin0 : B.linear (v - u) = 0 := by
          have h1 : B.linear v = B.linear u := hEq
          rw [map_sub, h1, sub_self]
        by_contra hne
        have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
        have hn_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr hvu_ne
        let t : ℝ := (δ / 2) / ‖v - u‖
        have ht_pos : 0 < t := div_pos (by linarith) hn_pos
        let w : R3 := t • (v - u)
        have hw_mem : w ∈ arrDirSubmod planes_core τ₂ :=
          (arrDirSubmod planes_core τ₂).smul_mem t ((arrDirSubmod planes_core τ₂).sub_mem hv hu)
        have hw_norm : ‖w‖ < δ := by
          dsimp [w, t]
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), div_mul_cancel₀ _ (ne_of_gt hn_pos)]
          linarith
        obtain ⟨hw_face, hw_B, hw_lo⟩ := hStep w hw_mem hw_norm
        have hΦ_eq : Φ_step (z + w) = Φ_step z := by
          rw [hw_B, hBz]; dsimp [w]; rw [map_smul, hLin0, smul_zero, add_zero]
        have hht := (hCol (z + w) hw_face hw_lo).1
        rw [hΦ_eq, hz_col.1] at hht
        have hw0 : w = 0 := by
          have hsub := congrArg (fun x => x - z) hht
          simpa using hsub.symm
        exact hvu_ne ((smul_eq_zero.mp hw0).resolve_left (ne_of_gt ht_pos))
      have hCoordVanish : ∀ (j : Fin 3) (c bnd : ℝ), |B z j - c| = bnd →
          (∀ y ∈ arrClosedFace planes_core R_box τ₂, ℓ_b ≤ |Φ_step y 0| →
            |Φ_step y j - c| ≤ bnd) →
          ∀ v ∈ arrDirSubmod planes_core τ₂, (B.linear v) j = 0 := by
        intro j c bnd hz_eq hBound v hv
        by_cases hv0 : v = 0
        · rw [hv0, map_zero]; rfl
        · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let t : ℝ := (δ / 2) / ‖v‖
          have ht_pos : 0 < t := div_pos (by linarith) hn_pos
          have htp_norm : ‖t • v‖ < δ := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), div_mul_cancel₀ _ (ne_of_gt hn_pos)]
            linarith
          have htm_norm : ‖-(t • v)‖ < δ := by rwa [norm_neg]
          obtain ⟨hfp, hBp, hlop⟩ := hStep (t • v) ((arrDirSubmod planes_core τ₂).smul_mem t hv) htp_norm
          obtain ⟨hfm, hBm, hlom⟩ := hStep (-(t • v))
            ((arrDirSubmod planes_core τ₂).neg_mem ((arrDirSubmod planes_core τ₂).smul_mem t hv)) htm_norm
          have hp_le := hBound (z + t • v) hfp hlop
          have hm_le := hBound (z + -(t • v)) hfm hlom
          rw [hBp] at hp_le; rw [hBm, map_neg] at hm_le
          have hp_add : (B z + B.linear (t • v)) j = B z j + (B.linear (t • v)) j := rfl
          have hm_add : (B z + -B.linear (t • v)) j = B z j - (B.linear (t • v)) j := by
            change B z j + -(B.linear (t • v)) j = B z j - (B.linear (t • v)) j; ring
          rw [hp_add] at hp_le; rw [hm_add] at hm_le
          have htv0 : (B.linear (t • v)) j = 0 := by
            rcases le_or_gt 0 (B z j - c) with hnn | hneg
            · rw [abs_of_nonneg hnn] at hz_eq; linarith [(abs_le.mp hp_le).2, (abs_le.mp hm_le).2]
            · rw [abs_of_neg hneg] at hz_eq; linarith [(abs_le.mp hp_le).1, (abs_le.mp hm_le).1]
          rw [map_smul] at htv0
          change t * (B.linear v) j = 0 at htv0
          exact (mul_eq_zero.mp htv0).resolve_left (ne_of_gt ht_pos)
      have hLin0_coord : ∀ v ∈ arrDirSubmod planes_core τ₂, (B.linear v) 0 = 0 := by
        refine hCoordVanish 0 0 ℓ₂ (by simp [← hBz, heq]) (fun y hy _ => by simpa using hLe2 y hy)
      rcases max_choice (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) with hm1 | hm2
      · have hLin1_coord : ∀ v ∈ arrDirSubmod planes_core τ₂, (B.linear v) 1 = 0 := by
          refine hCoordVanish 1 p.1 r₀ (by rw [← hBz, ← hm1, hz_col.2])
            (fun y hy hlo => by rw [← (hCol y hy hlo).2]; exact le_max_left _ _)
        have hSubSpan : LinearMap.range L_res ≤ Submodule.span ℝ {BraidClosure.mkR3 0 0 1} := by
          rintro _ ⟨⟨v, hv⟩, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨(B.linear v) 2, ?_⟩
          ext i; fin_cases i
          · change (B.linear v) 2 * (BraidClosure.mkR3 0 0 1) 0 = (B.linear v) 0
            rw [hLin0_coord v hv]; dsimp [BraidClosure.mkR3]; ring
          · change (B.linear v) 2 * (BraidClosure.mkR3 0 0 1) 1 = (B.linear v) 1
            rw [hLin1_coord v hv]; dsimp [BraidClosure.mkR3]; ring
          · change (B.linear v) 2 * (BraidClosure.mkR3 0 0 1) 2 = (B.linear v) 2
            dsimp [BraidClosure.mkR3]; ring
        have hfr1 : Module.finrank ℝ (LinearMap.range L_res) = 2 := by
          rw [LinearMap.finrank_range_of_inj hInj_L]; exact hRk2
        have hfr2 : Module.finrank ℝ (LinearMap.range L_res) ≤ 1 :=
          le_trans (Submodule.finrank_mono hSubSpan) (finrank_span_le_card _)
        omega
      · have hLin2_coord : ∀ v ∈ arrDirSubmod planes_core τ₂, (B.linear v) 2 = 0 := by
          refine hCoordVanish 2 p.2 r₀ (by rw [← hBz, ← hm2, hz_col.2])
            (fun y hy hlo => by rw [← (hCol y hy hlo).2]; exact le_max_right _ _)
        have hSubSpan : LinearMap.range L_res ≤ Submodule.span ℝ {BraidClosure.mkR3 0 1 0} := by
          rintro _ ⟨⟨v, hv⟩, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨(B.linear v) 1, ?_⟩
          ext i; fin_cases i
          · change (B.linear v) 1 * (BraidClosure.mkR3 0 1 0) 0 = (B.linear v) 0
            rw [hLin0_coord v hv]; dsimp [BraidClosure.mkR3]; ring
          · change (B.linear v) 1 * (BraidClosure.mkR3 0 1 0) 1 = (B.linear v) 1
            dsimp [BraidClosure.mkR3]; ring
          · change (B.linear v) 1 * (BraidClosure.mkR3 0 1 0) 2 = (B.linear v) 2
            rw [hLin2_coord v hv]; dsimp [BraidClosure.mkR3]; ring
        have hfr1 : Module.finrank ℝ (LinearMap.range L_res) = 2 := by
          rw [LinearMap.finrank_range_of_inj hInj_L]; exact hRk2
        have hfr2 : Module.finrank ℝ (LinearMap.range L_res) ≤ 1 :=
          le_trans (Submodule.finrank_mono hSubSpan) (finrank_span_le_card _)
        omega

  
  let V_S₀ : Finset (Fin K₀.n) :=
    Finset.univ.filter (fun v => @decide (K₀.pos v ∈ F_core) (Classical.propDecidable _))
  obtain ⟨S₀, hBdryFull_K0, hVS0_mem, hVS0_bdry, _hVS0_down, hVS0_full,
      hOri_S0, hCar_S0, _hBdry_S0, hChi_S0_Kc, hS0_simps, hSimp3_S0⟩ :=
    arr_first_derived_core_surf_full_and_chi planes_core R_box W_core F_core Φ_step ℓ₂ K_core
      chambers_W chambers_out hGrid_core hPoset hEuler hSplit
      hOri_Kc hNe_Kc hCar_Kc.symm hSub_FW hF_bdry
      (fun z hz => ((hKc_bdry_iff z).mp hz).2)
      (fun z hzF heq => (hKc_bdry_iff z).mpr ⟨hzF, heq⟩)
      hRk2_int hTriPlanes
  have hChi_S0 : annNegTwoChi (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) =
      annNegTwoChi K := hChi_S0_Kc.trans hChi_Kc

  
  have hChamberSign : ∀ (τ₃ : ArrSign planes_core.length), τ₃ ∈ chambers_W →
      ∀ q : R3 × ℝ, (q.1 ≠ 0 → q ∈ planes_core) →
      (∀ y ∈ arrClosedFace planes_core R_box τ₃, inner ℝ q.1 y ≤ q.2) ∨
      (∀ y ∈ arrClosedFace planes_core R_box τ₃, q.2 ≤ inner ℝ q.1 y) := by
    intro τ₃ hτ₃ q hq
    obtain ⟨hτ₃_real, hτ₃_rk3⟩ := hChW_props τ₃ hτ₃
    let z₃ := arrBary planes_core R_box τ₃
    have hz₃ : z₃ ∈ arrRelInt planes_core R_box τ₃ :=
      (hPoset.2.2.2.2.2.2.2.2.2.1 τ₃ hτ₃_real).2.2.1
    have hNo1 : ∀ i : Fin planes_core.length, τ₃ i ≠ 1 :=
      (hPoset.2.2.2.2.2.2.2.2.2.2.2.1 τ₃ hτ₃_real hτ₃_rk3).1
    by_cases hq0 : q.1 = 0
    · rcases le_total 0 q.2 with hle | hge
      · left; intro y _; rw [hq0, inner_zero_left]; exact hle
      · right; intro y _; rw [hq0, inner_zero_left]; exact hge
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hq hq0)
      let i : Fin planes_core.length := ⟨idx, hidx⟩
      have hne1 : τ₃ i ≠ 1 := hNo1 i
      have hpt : arrPtSign planes_core z₃ i = τ₃ i := congrFun hz₃.2 i
      dsimp [arrPtSign] at hpt
      split_ifs at hpt with hlt heq
      · left; intro y hy
        exact (hy.2 i).1 (by rw [← hpt]; decide)
      · exfalso; exact hne1 hpt.symm
      · right; intro y hy
        exact (hy.2 i).2 (by rw [← hpt]; decide)

  have hTet0_in_ch : ∀ t₀ ∈ K₀.tets,
      let T₀ : Tet3 := (K₀.pos t₀.1, K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2)
      polyCellSet (tetCell T₀) = convexHull ℝ ({T₀.1, T₀.2.1, T₀.2.2.1, T₀.2.2.2} : Set R3) ∧
      ∃ τ₃ ∈ chambers_W, polyCellSet (tetCell T₀) ⊆ arrClosedFace planes_core R_box τ₃ := by
    intro t₀ ht₀ T₀
    have hDet : 0 < tetDet T₀ := hDet_K0 t₀ ht₀
    have hConvEq : polyCellSet (tetCell T₀) =
        convexHull ℝ ({T₀.1, T₀.2.1, T₀.2.2.1, T₀.2.2.2} : Set R3) :=
      (hTetCramer T₀ T₀ hDet hDet).1
    have hMemMap : tetFinset t₀ ∈ K₀.tets.map tetFinset := List.mem_map_of_mem ht₀
    obtain ⟨_, F, hF_mem, hImgF⟩ := (hSimp4_K0 (tetFinset t₀)).mp hMemMap
    have hIsFlag : IsArrFlag4 planes_core R_box chambers_W F :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
    let τ₃ := F.2.2.2
    have hτ₃_in : τ₃ ∈ chambers_W := hIsFlag.2.2.2.1
    have hτ₃_real : τ₃ ∈ arrRealizable planes_core R_box := (hChW_props τ₃ hτ₃_in).1
    have hConvFace : Convex ℝ (arrClosedFace planes_core R_box τ₃) :=
      (hPoset.2.2.2.2.2.2.1 τ₃ hτ₃_real).2.2.1
    refine ⟨hConvEq, τ₃, hτ₃_in, ?_⟩
    rw [hConvEq]
    refine convexHull_min ?_ hConvFace
    have hVertIn : ∀ v ∈ tetFinset t₀, K₀.pos v ∈ arrClosedFace planes_core R_box τ₃ := by
      intro v hv
      have hpos_eq : K₀.pos v = arrBary planes_core R_box (arrVertOf planes_core R_box chambers_W v) :=
        (hPos_vertOf v).2
      have hv_act : arrVertOf planes_core R_box chambers_W v ∈ arrRealizable planes_core R_box :=
        (hAct_iff _).mp (hPos_vertOf v).1 |>.1
      have hv_in_F : arrVertOf planes_core R_box chambers_W v ∈
          ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_core.length)) := by
        rw [← hImgF]; exact Finset.mem_image_of_mem _ hv
      have hle_τ3 : arrSignLe (arrVertOf planes_core R_box chambers_W v) τ₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_F
        rcases hv_in_F with h1 | h2 | h3 | h4
        · rw [h1]
          exact hPoset.2.1 _ _ _ hIsFlag.2.2.2.2.2.2.2.2.1
            (hPoset.2.1 _ _ _ hIsFlag.2.2.2.2.2.2.2.2.2.1 hIsFlag.2.2.2.2.2.2.2.2.2.2)
        · rw [h2]
          exact hPoset.2.1 _ _ _ hIsFlag.2.2.2.2.2.2.2.2.2.1 hIsFlag.2.2.2.2.2.2.2.2.2.2
        · rw [h3]; exact hIsFlag.2.2.2.2.2.2.2.2.2.2
        · rw [h4]; exact hPoset.1 _
      have hSubFace : arrClosedFace planes_core R_box (arrVertOf planes_core R_box chambers_W v) ⊆
          arrClosedFace planes_core R_box τ₃ :=
        (hPoset.2.2.2.2.2.1 _ hv_act τ₃ hτ₃_real).mpr hle_τ3
      have hbary_rel := (hPoset.2.2.2.2.2.2.2.2.2.1 _ hv_act).2.2.1
      have hbary_face : arrBary planes_core R_box (arrVertOf planes_core R_box chambers_W v) ∈
          arrClosedFace planes_core R_box (arrVertOf planes_core R_box chambers_W v) := by
        rw [(hPoset.2.2.2.2.2.2.2.2.2.1 _ hv_act).2.2.2]; exact subset_closure hbary_rel
      rw [hpos_eq]; exact hSubFace hbary_face
    rintro _ (rfl | rfl | rfl | rfl)
    · exact hVertIn t₀.1 (by simp [tetFinset])
    · exact hVertIn t₀.2.1 (by simp [tetFinset])
    · exact hVertIn t₀.2.2.1 (by simp [tetFinset])
    · exact hVertIn t₀.2.2.2 (by simp [tetFinset])

  have hChamberProps : ∀ τ₃ ∈ chambers_W,
      let C := arrClosedFace planes_core R_box τ₃
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B C) ∧
      ((∀ y ∈ C, 0 ≤ ρ_step y - r₀) ∨ (∀ y ∈ C, ρ_step y - r₀ ≤ 0)) ∧
      ((∀ y ∈ C, |ρ_step y - r₀| ≤ δ_r - (14 / 8 : ℝ) * μ_r) ∨
       (∀ y ∈ C, δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀|)) ∧
      (∃ w_r : R3, ∃ c_r : ℝ, ∀ y ∈ C, |ρ_step y - r₀| = inner ℝ w_r y + c_r) ∧
      ((∀ y ∈ C, 0 ≤ Φ_step y 0) ∨ (∀ y ∈ C, Φ_step y 0 ≤ 0)) ∧
      ((∀ y ∈ C, |Φ_step y 0| ≤ ℓ_buf) ∨
       (∀ y ∈ C, ℓ_buf ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ ℓ_a) ∨
       (∀ y ∈ C, ℓ_a ≤ Φ_step y 0) ∨
       (∀ y ∈ C, -ℓ_a ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ -ℓ_buf) ∨
       (∀ y ∈ C, Φ_step y 0 ≤ -ℓ_a)) ∧
      ((∀ y ∈ C, Φ_step y 0 ≤ -ℓ_a) ∨ (∀ y ∈ C, |Φ_step y 0| ≤ ℓ_a) ∨ (∀ y ∈ C, ℓ_a ≤ Φ_step y 0)) ∧
      ((∀ y ∈ C, |Φ_step y 0| ≤ ℓ₁') ∨ (∀ y ∈ C, ℓ₁' ≤ |Φ_step y 0|)) ∧
      ((∀ y ∈ C, |Φ_step y 0| ≤ ℓ_b) ∨
       ((∀ y ∈ C, ℓ_b ≤ |Φ_step y 0|) ∧ ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' C))) ∧
      (∃ a_θ : R3 × ℝ,
        (∀ y ∈ C, sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ a_θ.1 y + a_θ.2) ∧
        ∀ y₁ ∈ C, ∀ y₂ ∈ C,
          |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5) := by
    intro τ₃ hτ₃ C
    obtain ⟨hτ₃_real, _⟩ := hChW_props τ₃ hτ₃
    let z₃ := arrBary planes_core R_box τ₃
    have hz₃_rel : z₃ ∈ arrRelInt planes_core R_box τ₃ :=
      (hPoset.2.2.2.2.2.2.2.2.2.1 τ₃ hτ₃_real).2.2.1
    have hz₃_C : z₃ ∈ C := by
      dsimp [C]; rw [(hPoset.2.2.2.2.2.2.2.2.2.1 τ₃ hτ₃_real).2.2.2]; exact subset_closure hz₃_rel
    have hC_in_W : C ⊆ W_core := by
      intro y hy; rw [hSplit.2.2.2.1]; exact Set.mem_biUnion hτ₃ hy
    obtain ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, hSub0, hSub1, hSub2, hEqB⟩ := hFaceAffΦ τ₃ hτ₃_real
    let B := mkAff3 (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂)
    
    have hz₃_ρd : z₃ ∈ {x : R3 | ∃ H ∈ cells_ρd, x ∈ polyCellSet H} := by
      rw [← hPart_ρd.2.2]; trivial
    rcases hz₃_ρd with ⟨H_ρ, hH_ρ, hzH_ρ⟩
    have hSub_ρ : C ⊆ polyCellSet H_ρ := hFaceSubCell τ₃ z₃ H_ρ hz₃_rel hzH_ρ (fun q hq hne =>
      hMem_extra _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨H_ρ, List.mem_append_right _ hH_ρ, hq⟩))))))) hne)
    have hSign_ρd : (∀ y ∈ C, 0 ≤ ρ_step y - r₀) ∨ (∀ y ∈ C, ρ_step y - r₀ ≤ 0) := by
      rcases hChamberSign τ₃ hτ₃ (w_ρd H_ρ, -d_ρd H_ρ) (fun hne =>
        hMem_extra _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨H_ρ, hH_ρ, rfl⟩)))))) hne) with hle | hge
      · right; intro y hy; have h1 := hle y hy; have h2 := hw_ρd H_ρ hH_ρ y (hSub_ρ hy); linarith
      · left; intro y hy; have h1 := hge y hy; have h2 := hw_ρd H_ρ hH_ρ y (hSub_ρ hy); linarith
    
    have hz₃_g2 : z₃ ∈ {x : R3 | ∃ H ∈ cells_G₂, x ∈ polyCellSet H} := by
      rw [← hPart_G₂.2.2]; trivial
    rcases hz₃_g2 with ⟨H_g, hH_g, hzH_g⟩
    have hSub_g : C ⊆ polyCellSet H_g := hFaceSubCell τ₃ z₃ H_g hz₃_rel hzH_g
      (fun q hq hne => hSub_p2_core q ((hAff_G₂ H_g hH_g).2 q hq hne))
    have hSign_guard : (∀ y ∈ C, |ρ_step y - r₀| ≤ δ_r - (14 / 8 : ℝ) * μ_r) ∨
        (∀ y ∈ C, δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀|) := by
      rcases hChamberSign τ₃ hτ₃ (w_g2 H_g, (δ_r - (14 / 8 : ℝ) * μ_r) - d_g2 H_g) (fun hne =>
        hMem_extra _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨H_g, hH_g, rfl⟩))))) hne) with hle | hge
      · left; intro y hy; have h1 := hle y hy; have h2 := hw_g2 H_g hH_g y (hSub_g hy); linarith
      · right; intro y hy; have h1 := hge y hy; have h2 := hw_g2 H_g hH_g y (hSub_g hy); linarith
    
    have hCut_long : ∀ c ∈ longThresholds,
        (∀ y ∈ C, Φ_step y 0 ≤ c) ∨ (∀ y ∈ C, c ≤ Φ_step y 0) := by
      intro c hc
      rcases hChamberSign τ₃ hτ₃ (w₀ H₀, c - d₀ H₀) (fun hne =>
        hMem_extra _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨H₀, hH₀, List.mem_map.mpr ⟨c, hc, rfl⟩⟩)))) hne) with hle | hge
      · left; intro y hy; have h1 := hle y hy; have h2 := hw₀ H₀ hH₀ y (hSub0 hy); linarith
      · right; intro y hy; have h1 := hge y hy; have h2 := hw₀ H₀ hH₀ y (hSub0 hy); linarith
    have hMem9 : ∀ c ∈ [0, ℓ_buf, -ℓ_buf, ℓ_a, -ℓ_a, ℓ_b, -ℓ_b, ℓ₁', -ℓ₁'],
        (∀ y ∈ C, Φ_step y 0 ≤ c) ∨ (∀ y ∈ C, c ≤ Φ_step y 0) :=
      fun c hc => hCut_long c (List.mem_append_left _ hc)
    have h0_sign : (∀ y ∈ C, 0 ≤ Φ_step y 0) ∨ (∀ y ∈ C, Φ_step y 0 ≤ 0) := by
      rcases hMem9 0 (by simp) with h | h; exacts [Or.inr h, Or.inl h]
    have hAbsSplit : ∀ b : ℝ,
        b ∈ [0, ℓ_buf, -ℓ_buf, ℓ_a, -ℓ_a, ℓ_b, -ℓ_b, ℓ₁', -ℓ₁'] →
        (-b) ∈ [0, ℓ_buf, -ℓ_buf, ℓ_a, -ℓ_a, ℓ_b, -ℓ_b, ℓ₁', -ℓ₁'] →
        (∀ y ∈ C, Φ_step y 0 ≤ -b) ∨ (∀ y ∈ C, |Φ_step y 0| ≤ b) ∨ (∀ y ∈ C, b ≤ Φ_step y 0) := by
      intro b hbp hbm
      rcases hMem9 (-b) hbm with hle_mb | hge_mb
      · exact Or.inl hle_mb
      · rcases hMem9 b hbp with hle_b | hge_b
        · exact Or.inr (Or.inl fun y hy => abs_le.mpr ⟨hge_mb y hy, hle_b y hy⟩)
        · exact Or.inr (Or.inr hge_b)
    have hSlab_a := hAbsSplit ℓ_a (by simp) (by simp)
    have hSlab5 : (∀ y ∈ C, |Φ_step y 0| ≤ ℓ_buf) ∨
        (∀ y ∈ C, ℓ_buf ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ ℓ_a) ∨
        (∀ y ∈ C, ℓ_a ≤ Φ_step y 0) ∨
        (∀ y ∈ C, -ℓ_a ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ -ℓ_buf) ∨
        (∀ y ∈ C, Φ_step y 0 ≤ -ℓ_a) := by
      rcases hSlab_a with hle_ma | habs_a | hge_a
      · exact Or.inr (Or.inr (Or.inr (Or.inr hle_ma)))
      · rcases hMem9 (-ℓ_buf) (by simp) with hle_mbuf | hge_mbuf
        · exact Or.inr (Or.inr (Or.inr (Or.inl fun y hy => ⟨(abs_le.mp (habs_a y hy)).1, hle_mbuf y hy⟩)))
        · rcases hMem9 ℓ_buf (by simp) with hle_buf | hge_buf
          · exact Or.inl fun y hy => abs_le.mpr ⟨hge_mbuf y hy, hle_buf y hy⟩
          · exact Or.inr (Or.inl fun y hy => ⟨hge_buf y hy, (abs_le.mp (habs_a y hy)).2⟩)
      · exact Or.inr (Or.inr (Or.inl hge_a))
    have hDich_1 : (∀ y ∈ C, |Φ_step y 0| ≤ ℓ₁') ∨ (∀ y ∈ C, ℓ₁' ≤ |Φ_step y 0|) := by
      rcases hAbsSplit ℓ₁' (by simp) (by simp) with h1 | h2 | h3
      · exact Or.inr fun y hy => le_trans (by linarith [h1 y hy]) (neg_le_abs _)
      · exact Or.inl h2
      · exact Or.inr fun y hy => le_trans (h3 y hy) (le_abs_self _)
    have hDich_b_raw : (∀ y ∈ C, |Φ_step y 0| ≤ ℓ_b) ∨ (∀ y ∈ C, ℓ_b ≤ |Φ_step y 0|) := by
      rcases hAbsSplit ℓ_b (by simp) (by simp) with h1 | h2 | h3
      · exact Or.inr fun y hy => le_trans (by linarith [h1 y hy]) (neg_le_abs _)
      · exact Or.inl h2
      · exact Or.inr fun y hy => le_trans (h3 y hy) (le_abs_self _)
    have hDich_b_ht : (∀ y ∈ C, |Φ_step y 0| ≤ ℓ_b) ∨
        ((∀ y ∈ C, ℓ_b ≤ |Φ_step y 0|) ∧ ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' C)) := by
      rcases hDich_b_raw with hle | hge
      · exact Or.inl hle
      · right; refine ⟨hge, ?_⟩
        have hz₃_W : z₃ ∈ W_core := hC_in_W hz₃_C
        have hM_lt : |ρ_step z₃ - r₀| ≤ δ_r := le_trans hz₃_W.2.2 (le_of_lt hc_shell_lt_δ)
        rcases abs_le.mp hM_lt with ⟨hm_lo, hm_hi⟩
        have hΦz3_Xend : Φ_step z₃ ∈ X_end :=
          ⟨hge z₃ hz₃_C, le_trans hz₃_W.2.1 (le_of_lt hℓ2_lt_3), by linarith, by linarith⟩
        rw [hPart_ht_end.2.2] at hΦz3_Xend
        rcases hΦz3_Xend with ⟨Q, hQ, hz₃_Q⟩
        obtain ⟨A_Q, hAQ⟩ := hAff_ht_end Q hQ
        refine ⟨A_Q, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        apply hAQ
        intro q hq
        let pb := pbPlane (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂) q
        have hpb_id : ∀ u ∈ C,
            inner ℝ pb.1 u + (q.1 0 * d₀ H₀ + q.1 1 * d₁ H₁ + q.1 2 * d₂ H₂) =
              inner ℝ q.1 (Φ_step u) := by
          intro u hu
          have hL : inner ℝ pb.1 u =
              q.1 0 * inner ℝ (w₀ H₀) u + q.1 1 * inner ℝ (w₁ H₁) u + q.1 2 * inner ℝ (w₂ H₂) u := by
            dsimp only [pb, pbPlane]
            rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]; simp
          have hR : inner ℝ q.1 (Φ_step u) =
              (inner ℝ (w₀ H₀) u + d₀ H₀) * q.1 0 + (inner ℝ (w₁ H₁) u + d₁ H₁) * q.1 1 +
                (inner ℝ (w₂ H₂) u + d₂ H₂) * q.1 2 := by
            rw [hInner_r3, hw₀ H₀ hH₀ u (hSub0 hu), hw₁ H₁ hH₁ u (hSub1 hu), hw₂ H₂ hH₂ u (hSub2 hu)]
            ring
          rw [hL, hR]; ring
        have hpb_z3 : inner ℝ pb.1 z₃ ≤ pb.2 := by
          have h1 := hz₃_Q q hq; have h2 := hpb_id z₃ hz₃_C
          dsimp [pb, pbPlane]; linarith
        have hSub_pb : C ⊆ polyCellSet [pb] := by
          refine hFaceSubCell τ₃ z₃ [pb] hz₃_rel (by simp [polyCellSet, hpb_z3]) ?_
          intro q' hq' hne
          simp only [List.mem_singleton] at hq'; subst hq'
          apply hMem_extra _ _ hne
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨H₀, hH₀, List.mem_flatMap.mpr ⟨H₁, hH₁,
              List.mem_flatMap.mpr ⟨H₂, hH₂, List.mem_map.mpr ⟨q,
                List.mem_flatMap.mpr ⟨Q, hQ, hq⟩, rfl⟩⟩⟩⟩))
        have h1 : inner ℝ pb.1 y ≤ pb.2 := hSub_pb hy pb (by simp)
        have h2 := hpb_id y hy
        dsimp [pb, pbPlane] at h1; linarith
    
    have hTheta : ∃ a_θ : R3 × ℝ,
        (∀ y ∈ C, sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ a_θ.1 y + a_θ.2) ∧
        ∀ y₁ ∈ C, ∀ y₂ ∈ C,
          |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5 := by
      have hDiff_pos : 0 < ℓ_b - ℓ_a := by linarith
      have hDiff_ne : ℓ_b - ℓ_a ≠ 0 := ne_of_gt hDiff_pos
      rcases hSlab_a with hle_ma | habs_a | hge_a
      · rcases hMem9 (-ℓ_b) (by simp) with hle_mb | hge_mb
        · refine ⟨(0, 0), fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ => ?_⟩
          · have hneg : Φ_step y 0 < 0 := lt_of_le_of_lt (hle_mb y hy) (by linarith)
            have hq : (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by rw [abs_of_neg hneg]; linarith [hle_mb y hy])
                (le_of_lt hDiff_pos)
            dsimp [sdTiltTheta]; rw [min_eq_right (by linarith), max_eq_left hq, inner_zero_left, add_zero]
          · have hneg1 : Φ_step y₁ 0 < 0 := lt_of_le_of_lt (hle_mb y₁ hy₁) (by linarith)
            have hneg2 : Φ_step y₂ 0 < 0 := lt_of_le_of_lt (hle_mb y₂ hy₂) (by linarith)
            have hq1 : (ℓ_b - |Φ_step y₁ 0|) / (ℓ_b - ℓ_a) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by rw [abs_of_neg hneg1]; linarith [hle_mb y₁ hy₁])
                (le_of_lt hDiff_pos)
            have hq2 : (ℓ_b - |Φ_step y₂ 0|) / (ℓ_b - ℓ_a) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by rw [abs_of_neg hneg2]; linarith [hle_mb y₂ hy₂])
                (le_of_lt hDiff_pos)
            dsimp [sdTiltTheta]
            rw [min_eq_right (by linarith), max_eq_left hq1, min_eq_right (by linarith), max_eq_left hq2]
            norm_num
        · let g : ℕ → ℝ := fun m => -(ℓ_a + (m : ℝ) / 5 * (ℓ_b - ℓ_a))
          have hg_cut : ∀ m < 6, (∀ y ∈ C, Φ_step y 0 ≤ g m) ∨ (∀ y ∈ C, g m ≤ Φ_step y 0) := by
            intro m hm; apply hCut_long (g m)
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, by simp [g]⟩)
          have hg0 : ∀ y ∈ C, Φ_step y 0 ≤ g 0 := by simpa [g] using hle_ma
          have hg5 : ∀ y ∈ C, g 5 ≤ Φ_step y 0 := by
            intro y hy; have := hge_mb y hy; dsimp [g]; ring_nf; linarith
          have hSubSlab : ∃ m : Fin 5, ∀ y ∈ C, g (m.val + 1) ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ g m.val := by
            rcases hg_cut 1 (by omega) with h1 | h1
            · rcases hg_cut 2 (by omega) with h2 | h2
              · rcases hg_cut 3 (by omega) with h3 | h3
                · rcases hg_cut 4 (by omega) with h4 | h4
                  · exact ⟨⟨4, by omega⟩, fun y hy => ⟨hg5 y hy, h4 y hy⟩⟩
                  · exact ⟨⟨3, by omega⟩, fun y hy => ⟨h4 y hy, h3 y hy⟩⟩
                · exact ⟨⟨2, by omega⟩, fun y hy => ⟨h3 y hy, h2 y hy⟩⟩
              · exact ⟨⟨1, by omega⟩, fun y hy => ⟨h2 y hy, h1 y hy⟩⟩
            · exact ⟨⟨0, by omega⟩, fun y hy => ⟨h1 y hy, hg0 y hy⟩⟩
          obtain ⟨m, hm⟩ := hSubSlab
          have hθ_eq : ∀ y ∈ C, sdTiltTheta Φ_step ℓ_a ℓ_b y = (ℓ_b + Φ_step y 0) / (ℓ_b - ℓ_a) := by
            intro y hy
            have hneg : Φ_step y 0 < 0 := lt_of_le_of_lt (hle_ma y hy) (by linarith)
            have habs : |Φ_step y 0| = -Φ_step y 0 := abs_of_neg hneg
            have hq0 : 0 ≤ (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) :=
              div_nonneg (by rw [habs]; linarith [hge_mb y hy]) (le_of_lt hDiff_pos)
            have hq1 : (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) ≤ 1 :=
              (div_le_one hDiff_pos).mpr (by rw [habs]; linarith [hle_ma y hy])
            dsimp [sdTiltTheta]; rw [min_eq_right hq1, max_eq_right hq0, habs, sub_neg_eq_add]
          refine ⟨((1 / (ℓ_b - ℓ_a)) • w₀ H₀, (ℓ_b + d₀ H₀) / (ℓ_b - ℓ_a)), fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ => ?_⟩
          · rw [hθ_eq y hy, hw₀ H₀ hH₀ y (hSub0 hy), inner_smul_left]
            simp only [conj_trivial]; field_simp [hDiff_ne]; ring
          · rw [hθ_eq y₁ hy₁, hθ_eq y₂ hy₂]
            have hb1 := hm y₁ hy₁; have hb2 := hm y₂ hy₂
            have hdiff_abs : |Φ_step y₁ 0 - Φ_step y₂ 0| ≤ (1 / 5 : ℝ) * (ℓ_b - ℓ_a) := by
              dsimp [g] at hb1 hb2; push_cast at hb1 hb2; exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hquot : (ℓ_b + Φ_step y₁ 0) / (ℓ_b - ℓ_a) - (ℓ_b + Φ_step y₂ 0) / (ℓ_b - ℓ_a) =
                (Φ_step y₁ 0 - Φ_step y₂ 0) / (ℓ_b - ℓ_a) := by ring
            rw [hquot, abs_div, abs_of_pos hDiff_pos]; exact (div_le_iff₀ hDiff_pos).mpr (by linarith)
      · refine ⟨(0, 1), fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ => ?_⟩
        · have hq1 : 1 ≤ (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) :=
            (one_le_div hDiff_pos).mpr (by linarith [habs_a y hy])
          dsimp [sdTiltTheta]; rw [min_eq_left hq1, max_eq_right zero_le_one, inner_zero_left, zero_add]
        · have hq1 : 1 ≤ (ℓ_b - |Φ_step y₁ 0|) / (ℓ_b - ℓ_a) :=
            (one_le_div hDiff_pos).mpr (by linarith [habs_a y₁ hy₁])
          have hq2 : 1 ≤ (ℓ_b - |Φ_step y₂ 0|) / (ℓ_b - ℓ_a) :=
            (one_le_div hDiff_pos).mpr (by linarith [habs_a y₂ hy₂])
          dsimp [sdTiltTheta]
          rw [min_eq_left hq1, max_eq_right zero_le_one, min_eq_left hq2, max_eq_right zero_le_one]; norm_num
      · rcases hMem9 ℓ_b (by simp) with hle_b | hge_b
        · let g : ℕ → ℝ := fun m => ℓ_a + (m : ℝ) / 5 * (ℓ_b - ℓ_a)
          have hg_cut : ∀ m < 6, (∀ y ∈ C, Φ_step y 0 ≤ g m) ∨ (∀ y ∈ C, g m ≤ Φ_step y 0) := by
            intro m hm; apply hCut_long (g m)
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, by simp [g]⟩)
          have hg0 : ∀ y ∈ C, g 0 ≤ Φ_step y 0 := by simpa [g] using hge_a
          have hg5 : ∀ y ∈ C, Φ_step y 0 ≤ g 5 := by
            intro y hy; have := hle_b y hy; dsimp [g]; ring_nf; linarith
          have hSubSlab : ∃ m : Fin 5, ∀ y ∈ C, g m.val ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ g (m.val + 1) := by
            rcases hg_cut 1 (by omega) with h1 | h1
            · exact ⟨⟨0, by omega⟩, fun y hy => ⟨hg0 y hy, h1 y hy⟩⟩
            · rcases hg_cut 2 (by omega) with h2 | h2
              · exact ⟨⟨1, by omega⟩, fun y hy => ⟨h1 y hy, h2 y hy⟩⟩
              · rcases hg_cut 3 (by omega) with h3 | h3
                · exact ⟨⟨2, by omega⟩, fun y hy => ⟨h2 y hy, h3 y hy⟩⟩
                · rcases hg_cut 4 (by omega) with h4 | h4
                  · exact ⟨⟨3, by omega⟩, fun y hy => ⟨h3 y hy, h4 y hy⟩⟩
                  · exact ⟨⟨4, by omega⟩, fun y hy => ⟨h4 y hy, hg5 y hy⟩⟩
          obtain ⟨m, hm⟩ := hSubSlab
          have hθ_eq : ∀ y ∈ C, sdTiltTheta Φ_step ℓ_a ℓ_b y = (ℓ_b - Φ_step y 0) / (ℓ_b - ℓ_a) := by
            intro y hy
            have hpos : 0 < Φ_step y 0 := lt_of_lt_of_le hℓa_pos (hge_a y hy)
            have habs : |Φ_step y 0| = Φ_step y 0 := abs_of_pos hpos
            have hq0 : 0 ≤ (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) :=
              div_nonneg (by rw [habs]; linarith [hle_b y hy]) (le_of_lt hDiff_pos)
            have hq1 : (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) ≤ 1 :=
              (div_le_one hDiff_pos).mpr (by rw [habs]; linarith [hge_a y hy])
            dsimp [sdTiltTheta]; rw [min_eq_right hq1, max_eq_right hq0, habs]
          refine ⟨((-1 / (ℓ_b - ℓ_a)) • w₀ H₀, (ℓ_b - d₀ H₀) / (ℓ_b - ℓ_a)), fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ => ?_⟩
          · rw [hθ_eq y hy, hw₀ H₀ hH₀ y (hSub0 hy), inner_smul_left]
            simp only [conj_trivial]; field_simp [hDiff_ne]; ring
          · rw [hθ_eq y₁ hy₁, hθ_eq y₂ hy₂]
            have hb1 := hm y₁ hy₁; have hb2 := hm y₂ hy₂
            have hdiff_abs : |Φ_step y₂ 0 - Φ_step y₁ 0| ≤ (1 / 5 : ℝ) * (ℓ_b - ℓ_a) := by
              dsimp [g] at hb1 hb2; push_cast at hb1 hb2; exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hquot : (ℓ_b - Φ_step y₁ 0) / (ℓ_b - ℓ_a) - (ℓ_b - Φ_step y₂ 0) / (ℓ_b - ℓ_a) =
                (Φ_step y₂ 0 - Φ_step y₁ 0) / (ℓ_b - ℓ_a) := by ring
            rw [hquot, abs_div, abs_of_pos hDiff_pos]; exact (div_le_iff₀ hDiff_pos).mpr (by linarith)
        · refine ⟨(0, 0), fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ => ?_⟩
          · have hpos : 0 < Φ_step y 0 := lt_of_lt_of_le hℓb_pos (hge_b y hy)
            have hq : (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by rw [abs_of_pos hpos]; linarith [hge_b y hy])
                (le_of_lt hDiff_pos)
            dsimp [sdTiltTheta]; rw [min_eq_right (by linarith), max_eq_left hq, inner_zero_left, add_zero]
          · have hpos1 : 0 < Φ_step y₁ 0 := lt_of_lt_of_le hℓb_pos (hge_b y₁ hy₁)
            have hpos2 : 0 < Φ_step y₂ 0 := lt_of_lt_of_le hℓb_pos (hge_b y₂ hy₂)
            have hq1 : (ℓ_b - |Φ_step y₁ 0|) / (ℓ_b - ℓ_a) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by rw [abs_of_pos hpos1]; linarith [hge_b y₁ hy₁])
                (le_of_lt hDiff_pos)
            have hq2 : (ℓ_b - |Φ_step y₂ 0|) / (ℓ_b - ℓ_a) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by rw [abs_of_pos hpos2]; linarith [hge_b y₂ hy₂])
                (le_of_lt hDiff_pos)
            dsimp [sdTiltTheta]
            rw [min_eq_right (by linarith), max_eq_left hq1, min_eq_right (by linarith), max_eq_left hq2]
            norm_num
    exact ⟨⟨B, hEqB⟩, hSign_ρd, hSign_guard,
      ⟨w_g2 H_g, d_g2 H_g, fun y hy => hw_g2 H_g hH_g y (hSub_g hy)⟩,
      h0_sign, hSlab5, hSlab_a, hDich_1, hDich_b_ht, hTheta⟩

  
  obtain ⟨sideOfSimp, ε_top, ε_bot, η₀,
      hε_top, hε_bot, hη₀_pos, hη₀_le,
      hCoOri_S0, hSide_val, hSide_mono, hLkConn_S0, hCollar_u⟩ :=
    proper_two_sided_surf_link_hemispheres_and_collar_signs hWind hPunc W_core F_core h_tilde Φ_step
      p r₀ δ_r μ_r ℓ_buf ℓ_a ℓ₂ c_shell K₀ V_S₀ S₀
      hCont_ht hInj_ht hGPA_Φ hr₀_pos hμ_pos hμ_le hc_shell_pos hc_shell_lt_r0
      hℓbuf_pos hℓbuf_lt_a (lt_trans hℓa_lt_b (lt_trans hℓb_lt_1 hℓ1_lt_2))
      hLoc_K0 hInj_K0 hImg_K0 hBdry_K0
      hVS0_mem hVS0_bdry hVS0_full hOri_S0 hCar_S0 hS0_simps hSimp3_S0
      (fun _ hz => hz.2.1) (fun z hz => ((hKc_bdry_iff z).mp (_hBdry_S0 ▸ hz)).2)
      ⟨hCol_W_buf, hCol_fwd_W, hCol_fwd_F, fun t ht => by
        obtain ⟨hConvT, τ₃, hτ₃, hSubC⟩ := hTet0_in_ch t ht
        obtain ⟨⟨B, hEqB⟩, hSign_ρ, _, _, _, hSlab5, _, _, _, _⟩ := hChamberProps τ₃ hτ₃
        refine ⟨hConvT, ⟨B, hEqB.mono hSubC⟩, ?_, ?_⟩
        · rcases hSign_ρ with h | h
          · exact Or.inl fun y hy => h y (hSubC hy)
          · exact Or.inr fun y hy => h y (hSubC hy)
        · rcases hSlab5 with h1 | h2 | h3 | h4 | h5
          · exact Or.inl fun y hy => h1 y (hSubC hy)
          · exact Or.inr (Or.inl fun y hy => h2 y (hSubC hy))
          · exact Or.inr (Or.inr (Or.inl fun y hy => h3 y (hSubC hy)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl fun y hy => h4 y (hSubC hy))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr fun y hy => h5 y (hSubC hy))))⟩

  
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)

  have hF_simps : ∀ y ∈ F_core, ∃ s ∈ combManSimps K₀,
      s ⊆ V_S₀ ∧ y ∈ K₀.geomMap '' simplexCarrier K₀.n s := by
    intro y hy
    rw [← hCar_S0] at hy
    rcases hy with ⟨t, ht_map, hy_t⟩
    rcases List.mem_map.mp ht_map with ⟨τ, hτ, rfl⟩
    obtain ⟨_, ⟨hne, t₀, ht₀, hsub_t₀⟩, hsub_VS⟩ := hS0_simps τ hτ
    have hs_mem : dTriFinset τ ∈ combManSimps K₀ :=
      Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀,
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hne, Finset.mem_powerset.mpr hsub_t₀⟩⟩
    refine ⟨dTriFinset τ, hs_mem, hsub_VS, ?_⟩
    let L_gm : (Fin K₀.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := K₀.geomMap
        map_add' := fun x y => by simp [CombMan3.geomMap, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by simp [CombMan3.geomMap, mul_smul, Finset.smul_sum] }
    have hConvSimp : Convex ℝ (simplexCarrier K₀.n (dTriFinset τ)) := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, fun i hi => ?_⟩
      · change ∑ i : Fin K₀.n, (a * x i + b * y i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, mul_one, hab]
      · change a * x i + b * y i = 0
        rw [hx.2.2 i hi, hy.2.2 i hi, mul_zero, mul_zero, add_zero]
    have hPosIn : ∀ v ∈ dTriFinset τ, K₀.pos v ∈ K₀.geomMap '' simplexCarrier K₀.n (dTriFinset τ) := by
      intro v hv
      refine ⟨Pi.single v (1 : ℝ), ⟨fun i => ?_, by simp, fun i hi => ?_⟩, ?_⟩
      · by_cases h : i = v <;> simp [h]
      · have hne_i : i ≠ v := fun h => hi (h ▸ hv); simp [hne_i]
      · simp [CombMan3.geomMap, Pi.single_apply]
    have hSubVerts : ({K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2} : Set R3) ⊆
        K₀.geomMap '' simplexCarrier K₀.n (dTriFinset τ) := by
      rintro z (rfl | rfl | rfl)
      · exact hPosIn τ.1 (by simp [dTriFinset])
      · exact hPosIn τ.2.1 (by simp [dTriFinset])
      · exact hPosIn τ.2.2 (by simp [dTriFinset])
    exact convexHull_min hSubVerts (hConvSimp.linear_image L_gm) hy_t

  have hSimpBaryMem : ∀ s : Finset (Fin K₀.n), s.Nonempty →
      simpBarycenter K₀.n s ∈ simplexCarrier K₀.n s := by
    intro s hs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    refine ⟨fun i => ?_, ?_, fun i hi => by simp [simpBarycenter, hi]⟩
    · dsimp [simpBarycenter]; split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
      · exact le_rfl
    · dsimp [simpBarycenter]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]

  have hTet1_ch_props : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      0 < tetDet T ∧
      ((∀ y ∈ polyCellSet (tetCell T), δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀|) →
        tetFinset t₁ ∩ V_S₁ = ∅) ∧
      (∀ y ∈ polyCellSet (tetCell T), δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀| →
        ∀ z ∈ polyCellSet (tetCell T), δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀|) ∧
      ((∀ y ∈ polyCellSet (tetCell T), 0 ≤ ρ_step y - r₀) ∨
       (∀ y ∈ polyCellSet (tetCell T), ρ_step y - r₀ ≤ 0)) ∧
      ((∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a) ∨
       (∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_a) ∨
       (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0)) ∧
      ((∀ y ∈ polyCellSet (tetCell T), 0 ≤ Φ_step y 0) ∨
       (∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ 0)) ∧
      ((∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ₁') ∨
       (∀ y ∈ polyCellSet (tetCell T), ℓ₁' ≤ |Φ_step y 0|)) ∧
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet (tetCell T))) ∧
      ((∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_b) ∨
       ((∀ y ∈ polyCellSet (tetCell T), ℓ_b ≤ |Φ_step y 0|) ∧
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' polyCellSet (tetCell T)))) ∧
      (∃ a_θ a_r : R3 × ℝ,
        (∀ y ∈ polyCellSet (tetCell T),
          sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ a_θ.1 y + a_θ.2 ∧
          |ρ_step y - r₀| / (2 * η₀) = inner ℝ a_r.1 y + a_r.2) ∧
        ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
          |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5) := by
    intro t₁ ht₁ T
    obtain ⟨hDetT₁, t₀, ht₀, hVertSub⟩ := hTet1_parent t₁ ht₁
    obtain ⟨hConvT₀, τ₃, hτ₃, hSubT₀_C⟩ := hTet0_in_ch t₀ ht₀
    have hConvT₁ : polyCellSet (tetCell T) =
        convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) :=
      (hTetCramer T T hDetT₁ hDetT₁).1
    have hSubT₁_C : polyCellSet (tetCell T) ⊆ arrClosedFace planes_core R_box τ₃ := by
      rw [hConvT₁]
      refine convexHull_min ?_ ((hPoset.2.2.2.2.2.2.1 τ₃ (hChW_props τ₃ hτ₃).1).2.2.1)
      rintro _ (rfl | rfl | rfl | rfl)
      · exact hSubT₀_C (hConvT₀ ▸ hVertSub t₁.1 (by simp [tetFinset]))
      · exact hSubT₀_C (hConvT₀ ▸ hVertSub t₁.2.1 (by simp [tetFinset]))
      · exact hSubT₀_C (hConvT₀ ▸ hVertSub t₁.2.2.1 (by simp [tetFinset]))
      · exact hSubT₀_C (hConvT₀ ▸ hVertSub t₁.2.2.2 (by simp [tetFinset]))
    obtain ⟨⟨B, hEqB⟩, hSign_ρ, hSign_guard, ⟨w_r, c_r, hw_r⟩,
        h0_sign, _, hSlab_a, hDich_1, hDich_b_ht, ⟨a_θ, ha_θ, hOsc⟩⟩ := hChamberProps τ₃ hτ₃
    refine ⟨hDetT₁, ?_, ?_, ?_, ?_, ?_, ?_, ⟨B, hEqB.mono hSubT₁_C⟩, ?_, ?_⟩
    · intro hGuardAll
      ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hu_t hu_VS1
      have hs_sub : (eV₁.symm u).1 ⊆ V_S₀ := (Finset.mem_filter.mp hu_VS1).2
      have hs_mem : (eV₁.symm u).1 ∈ combManSimps K₀ := (eV₁.symm u).2
      rcases Finset.mem_biUnion.mp hs_mem with ⟨_, _, hs_pow⟩
      have hs_ne : (eV₁.symm u).1.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs_pow).1
      have hpos_in_F : K₁.pos u ∈ F_core := by
        have hSubF := (hVS0_full (eV₁.symm u).1 hs_mem).mp hs_sub
        exact hSubF ⟨simpBarycenter K₀.n (eV₁.symm u).1, hSimpBaryMem _ hs_ne, rfl⟩
      have hpos_in_T : K₁.pos u ∈ polyCellSet (tetCell T) := by
        rw [hConvT₁]; apply subset_convexHull
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_t
        rcases hu_t with rfl | rfl | rfl | rfl <;> simp [T]
      linarith [hGuardAll (K₁.pos u) hpos_in_T, hF_rad_lt (K₁.pos u) hpos_in_F]
    · intro y hy_T hy_13 z hz_T
      rcases hSign_guard with hle | hge
      · exfalso; linarith [hle y (hSubT₁_C hy_T)]
      · exact hge z (hSubT₁_C hz_T)
    · rcases hSign_ρ with h | h
      · exact Or.inl fun y hy => h y (hSubT₁_C hy)
      · exact Or.inr fun y hy => h y (hSubT₁_C hy)
    · rcases hSlab_a with h1 | h2 | h3
      · exact Or.inl fun y hy => h1 y (hSubT₁_C hy)
      · exact Or.inr (Or.inl fun y hy => h2 y (hSubT₁_C hy))
      · exact Or.inr (Or.inr fun y hy => h3 y (hSubT₁_C hy))
    · rcases h0_sign with h | h
      · exact Or.inl fun y hy => h y (hSubT₁_C hy)
      · exact Or.inr fun y hy => h y (hSubT₁_C hy)
    · rcases hDich_1 with h | h
      · exact Or.inl fun y hy => h y (hSubT₁_C hy)
      · exact Or.inr fun y hy => h y (hSubT₁_C hy)
    · rcases hDich_b_ht with hle | ⟨hge, A, hA⟩
      · exact Or.inl fun y hy => hle y (hSubT₁_C hy)
      · exact Or.inr ⟨fun y hy => hge y (hSubT₁_C hy), A, hA.mono (Set.image_mono hSubT₁_C)⟩
    · have h2η_ne : 2 * η₀ ≠ 0 := ne_of_gt (mul_pos zero_lt_two hη₀_pos)
      refine ⟨a_θ, ((1 / (2 * η₀)) • w_r, c_r / (2 * η₀)), fun y hy => ⟨ha_θ y (hSubT₁_C hy), ?_⟩,
        fun y₁ hy₁ y₂ hy₂ => hOsc y₁ (hSubT₁_C hy₁) y₂ (hSubT₁_C hy₂)⟩
      rw [hw_r y (hSubT₁_C hy), inner_smul_left]
      simp only [conj_trivial]; field_simp [h2η_ne]

  
  obtain ⟨c_slit, Ψ_K, Φ_bic, f₂_fn, π₀, ρ_out, cells_core, cells_MK,
      cellsOfTet₁, planes_1, G₁,
      hc_slit, hη₀_slit_lt, hCont_f2, hf2_bary, hΨ_eq_tilt, hCont_Ψ, hBounds_Ψ,
      hZero_Ψ, hGuard_Ψ, hSlit_bdry, hCol_Ψ, hCont_bic, hAbs_bic, hBic_tet,
      hCells_eq, hPart_W, hTet1_subcells, hCell_props, hComp_MK, hPart_MK,
      hGPA_G1, hG1_eq, hGrid_p1, hCells_G1, hAvoid_p1,
      hCont_π, hMaps_π, hId_π, hπ_bary, hCont_ρ, hMaps_ρ, hId_ρ, hPos_ρ, hNeg_ρ⟩ :=
    sd2_tilted_distance_subcells_and_join_retractions hArr h_tilde Φ_step Y_m
      p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ c_shell η₀ R_box K K₀ V_S₀ sideOfSimp
      hGPA_Φ hRbox_pos hδ_pos hμ_pos hμ_le hℓa_pos hℓa_lt_b hℓb_lt_1 hℓ1_lt_2
      hc_shell hη₀_pos hη₀_le
      hComp_W hW_ne hW_sub_intY hW_in_box hSub_FW hLoc_K1 hInj_K1 hImg_K1
      hVS0_full hF_simps hSide_val hSide_mono
      (fun u hu hlo => (hCollar_u u hu hlo).1)
      (fun z hzF hlo => (hCol_W_buf z (hSub_FW hzF) (le_trans (le_of_lt hℓbuf_lt_a) hlo)).2.mp hzF)
      (fun z hzW hlo => (hCol_W_buf z hzW (le_trans (le_of_lt (lt_trans hℓbuf_lt_a hℓa_lt_b)) hlo)).1)
      (fun x hlo hhi hm => hCol_fwd_W x (le_trans (le_of_lt (lt_trans hℓbuf_lt_a hℓa_lt_b)) hlo) hhi hm)
      (fun z _ heq h_int => by
        rw [hInt_W_eq] at h_int
        have hlt2 : |Φ_step z 0| < ℓ₂ := h_int.2.1
        linarith)
      hTet1_ch_props

  refine ⟨c_shell, c_slit, η₀, R_box, ε_top, ε_bot,
    Ψ_K, Φ_bic, f₂_fn, π₀, ρ_out, cells_core, cells_MK,
    K₀, V_S₀, S₀, sideOfSimp, cellsOfTet₁, planes_1, planes_2, G₁,
    hc_shell, hc_slit, hη₀_pos, hη₀_slit_lt, hRbox_pos, hY_in_box,
    hε_top, hε_bot,
    hLoc_K0, hInj_K0, hImg_K0, hBdry_K0, hOldBdry_K0, hBdryFull_K0,
    hLoc_K1, hInj_K1, hImg_K1, hBdry_K1,
    hVS0_mem, hVS0_bdry, hVS0_full,
    hOri_S0, hCar_S0, hChi_S0, hSimp3_S0, hCoOri_S0,
    hSide_val, hSide_mono, hLkConn_S0, hCollar_u,
    hCont_f2, hf2_bary, hΨ_eq_tilt, hCont_Ψ, hBounds_Ψ, hZero_Ψ, hGuard_Ψ,
    fun y hyW hlo => (hCol_W_buf y hyW (le_trans (le_of_lt (lt_trans hℓbuf_lt_a hℓa_lt_b)) hlo)).1,
    hSlit_bdry, hCol_Ψ,
    hCont_bic, hAbs_bic, hBic_tet,
    hCells_eq, hPart_W,
    fun t₁ ht₁ => by
      obtain ⟨hDet, _, _, hSρ, hSa, _, _, _, _, _⟩ := hTet1_ch_props t₁ ht₁
      obtain ⟨_, hPartT, hAffT, hGradT⟩ := hTet1_subcells t₁ ht₁
      exact ⟨hDet, hSρ, hSa, hPartT, hAffT, hGradT⟩,
    hCell_props,
    hComp_MK, hPart_MK,
    hGPA_G1, hG1_eq, hGrid_p1, hCells_G1, hAvoid_p1,
    hGrid_p2, ⟨cells_G₂, hPart_G₂, hAff_G₂⟩, hAvoid_p2,
    hCont_π, hMaps_π, hId_π, hπ_bary,
    hCont_ρ, hMaps_ρ, hId_ρ, hPos_ρ, hNeg_ρ⟩

