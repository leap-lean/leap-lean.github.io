import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part86
import Submission.ConwayDiagram.OneHandle.Part09

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem collar_opposite_seeds_and_radial_link_inj (W_core F_core : Set R3)
    (h_tilde Φ_step : R3 → R3)
    (p : ℝ × ℝ) (r₀ ℓ_buf ℓ_a ℓ₂ c_shell : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (hCont_ht : Continuous h_tilde)
    (hr₀_pos : 0 < r₀)
    (hc_shell_pos : 0 < c_shell) (hc_shell_lt : c_shell < r₀)
    (hℓbuf_pos : 0 < ℓ_buf) (hℓbuf_lt_a : ℓ_buf < ℓ_a) (hℓa_lt_2 : ℓ_a < ℓ₂)
    (hLoc : IsLocalCombMan3 W_core K₀)
    (hInj : Set.InjOn K₀.geomMap K₀.carrier)
    (hImg : K₀.geomMap '' K₀.carrier = W_core)
    (hVS0_mem : ∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core)
    (hOri_S0 : IsOrientedTriSurf2 (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))))
    (hCar_S0 : annSurfCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = F_core)
    (hS0_simps : ∀ τ ∈ S₀,
      (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀)
    (hW_le2 : ∀ z ∈ W_core, |Φ_step z 0| ≤ ℓ₂)
    (hCollar :
      let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
      (∀ z ∈ W_core, ℓ_buf ≤ |Φ_step z 0| →
        h_tilde (Φ_step z) = z ∧ (z ∈ F_core ↔ ρ_step z = r₀)) ∧
      (∀ x : R3, ℓ_buf ≤ |x 0| → |x 0| ≤ ℓ₂ → |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
        h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x) ∧
      (∀ x : R3, ℓ_buf ≤ |x 0| → |x 0| ≤ ℓ₂ → max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
        h_tilde x ∈ F_core ∧ Φ_step (h_tilde x) = x) ∧
      (∀ t ∈ K₀.tets,
        let T : Tet3 := (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)
        polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet (tetCell T))) ∧
        ((∀ y ∈ polyCellSet (tetCell T), 0 ≤ ρ_step y - r₀) ∨
         (∀ y ∈ polyCellSet (tetCell T), ρ_step y - r₀ ≤ 0)) ∧
        ((∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_buf) ∨
         (∀ y ∈ polyCellSet (tetCell T), ℓ_buf ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ ℓ_a) ∨
         (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0) ∨
         (∀ y ∈ polyCellSet (tetCell T), -ℓ_a ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ -ℓ_buf) ∨
         (∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a)))) :
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    let K_zh : ZHLoopMan3 0 :=
      { n := K₀.n, starPos := fun _ i => K₀.pos i, baseVert := fun _ => 0,
        tets := K₀.tets, oldBdry := K₀.oldBdry }
    (∀ u : Fin K₀.n,
      ∃ ρ : ℝ, 0 < ρ ∧
        (∀ w ∈ zhvlp_linkCarrier K_zh u, ρ < cubeNorm3 (K_zh.starGeom u w - K_zh.starPos u u)) ∧
        ContinuousOn (zhvlp_theta K_zh u ρ) (zhvlp_linkCarrier K_zh u) ∧
        Set.InjOn (zhvlp_theta K_zh u ρ) (zhvlp_linkCarrier K_zh u)) ∧
    (∀ t ∈ K₀.tets,
      let T : Tet3 := (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)
      (∃ y₀ ∈ polyCellSet (tetCell T), ℓ_buf < |Φ_step y₀ 0|) →
      (∀ y ∈ polyCellSet (tetCell T), ℓ_buf ≤ |Φ_step y 0|) ∧
      (∀ w ∈ tetFinset t \ V_S₀, ∀ y ∈ polyCellSet (tetCell T),
        ρ_step y ≠ r₀ → 0 < (ρ_step (K₀.pos w) - r₀) * (ρ_step y - r₀))) ∧
    (∀ v ∈ V_S₀, ℓ_buf < |Φ_step (K₀.pos v) 0| →
      ∀ t₁ ∈ K₀.tets, v ∈ tetFinset t₁ → ∀ t₂,
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t₁ t₂ →
        ∀ w₁ ∈ tetFinset t₁ \ V_S₀, ∀ w₂ ∈ tetFinset t₂ \ V_S₀,
          0 < (ρ_step (K₀.pos w₁) - r₀) * (ρ_step (K₀.pos w₂) - r₀)) ∧
    (∀ τ ∈ S₀, ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets,
      (∀ t ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t ↔ t = t₁ ∨ t = t₂) →
      let z_cen := (1 / 3 : ℝ) • K₀.pos τ.1 + (1 / 3 : ℝ) • K₀.pos τ.2.1 + (1 / 3 : ℝ) • K₀.pos τ.2.2
      ℓ_buf < |Φ_step z_cen 0| → |Φ_step z_cen 0| < ℓ₂ →
      ∀ w₁ ∈ tetFinset t₁ \ V_S₀, ∀ w₂ ∈ tetFinset t₂ \ V_S₀,
        (ρ_step (K₀.pos w₁) - r₀) * (ρ_step (K₀.pos w₂) - r₀) < 0) ∧
    (∀ σ_end : ℝ, (σ_end = 1 ∨ σ_end = -1) →
      ∀ χ : Fin K₀.n × Fin K₀.n × Fin K₀.n → ℝ,
      (∀ τ ∈ S₀, (∀ v ∈ dTriFinset τ, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        χ τ = 1 ∨ χ τ = -1) →
      (∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀,
        (∀ v ∈ dTriFinset τ₁, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        (∀ v ∈ dTriFinset τ₂, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        (∃ v ∈ dTriFinset τ₁ ∩ dTriFinset τ₂, ℓ_buf < σ_end * Φ_step (K₀.pos v) 0) →
        χ τ₁ = χ τ₂) →
      ∃ ε_end : ℝ, (ε_end = 1 ∨ ε_end = -1) ∧
        ∀ τ ∈ S₀, (∀ v ∈ dTriFinset τ, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) → χ τ = ε_end) :=
by
  intro ρ_step K_zh
  let T_of : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n → Tet3 :=
    fun t => (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)
  let L_gm : (Fin K₀.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := K₀.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_coord : ∀ k : Fin 3, Continuous (fun v : R3 => v k) :=
    fun k => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  have hSimpConv : ∀ s : Finset (Fin K₀.n), Convex ℝ (simplexCarrier K₀.n s) := by
    intro s x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
    · intro i hi
      simp [hx.2.2 i hi, hy.2.2 i hi]
  have hUnitVal : ∀ (x i : Fin K₀.n),
      simpBarycenter K₀.n {x} i = if i = x then 1 else 0 := by
    intro x i
    dsimp only [simpBarycenter]
    simp [Finset.mem_singleton]
  have hUnitInSimp : ∀ (s : Finset (Fin K₀.n)) (x : Fin K₀.n), x ∈ s →
      simpBarycenter K₀.n {x} ∈ simplexCarrier K₀.n s ∧
      K₀.geomMap (simpBarycenter K₀.n {x}) = K₀.pos x := by
    intro s x hx
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i; rw [hUnitVal]; split_ifs <;> norm_num
    · rw [Fintype.sum_eq_single x (fun i hi => by rw [hUnitVal, if_neg hi])]
      rw [hUnitVal, if_pos rfl]
    · intro i hi
      have hne : i ≠ x := fun h => hi (h ▸ hx)
      rw [hUnitVal, if_neg hne]
    · dsimp only [CombMan3.geomMap]
      rw [Fintype.sum_eq_single x (fun i hi => by rw [hUnitVal, if_neg hi, zero_smul])]
      rw [hUnitVal, if_pos rfl, one_smul]
  have hTetCellEqImg : ∀ t ∈ K₀.tets,
      polyCellSet (tetCell (T_of t)) = K₀.geomMap '' simplexCarrier K₀.n (tetFinset t) := by
    intro t ht
    rw [(hCollar.2.2.2 t ht).1]
    apply Set.Subset.antisymm
    · have hImgConv : Convex ℝ (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)) :=
        (hSimpConv (tetFinset t)).linear_image L_gm
      refine convexHull_min ?_ hImgConv
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · obtain ⟨h1, h2⟩ := hUnitInSimp (tetFinset t) t.1 (by simp [tetFinset])
        exact ⟨simpBarycenter K₀.n {t.1}, h1, h2⟩
      · obtain ⟨h1, h2⟩ := hUnitInSimp (tetFinset t) t.2.1 (by simp [tetFinset])
        exact ⟨simpBarycenter K₀.n {t.2.1}, h1, h2⟩
      · obtain ⟨h1, h2⟩ := hUnitInSimp (tetFinset t) t.2.2.1 (by simp [tetFinset])
        exact ⟨simpBarycenter K₀.n {t.2.2.1}, h1, h2⟩
      · obtain ⟨h1, h2⟩ := hUnitInSimp (tetFinset t) t.2.2.2 (by simp [tetFinset])
        exact ⟨simpBarycenter K₀.n {t.2.2.2}, h1, h2⟩
    · rintro y ⟨w, hw, rfl⟩
      have hsub : tetFinset t ⊆ Finset.univ := Finset.subset_univ _
      have hsum_tet : ∑ i ∈ tetFinset t, w i = 1 := by
        rw [Finset.sum_subset hsub (fun i _ hi => hw.2.2 i hi)]
        exact hw.2.1
      have hgm_tet : K₀.geomMap w = ∑ i ∈ tetFinset t, w i • K₀.pos i := by
        dsimp only [CombMan3.geomMap]
        exact (Finset.sum_subset hsub (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])).symm
      rw [hgm_tet]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hsum_tet (fun i hi => ?_)
      apply subset_convexHull
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp
  have hPosInTetAndW : ∀ t ∈ K₀.tets, ∀ x ∈ tetFinset t,
      K₀.pos x ∈ polyCellSet (tetCell (T_of t)) ∧ K₀.pos x ∈ W_core := by
    intro t ht x hx
    obtain ⟨hmem_s, hgm_eq⟩ := hUnitInSimp (tetFinset t) x hx
    refine ⟨?_, ?_⟩
    · rw [hTetCellEqImg t ht]
      exact ⟨simpBarycenter K₀.n {x}, hmem_s, hgm_eq⟩
    · rw [← hImg]
      exact ⟨simpBarycenter K₀.n {x}, ⟨t, ht, hmem_s⟩, hgm_eq⟩
  have hCenInTri : ∀ Δ : AnnTri3,
      (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2 ∈ annTriSet Δ := by
    intro Δ
    have hConv := convex_convexHull ℝ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3)
    have h1 : Δ.1 ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp)
    have h2 : Δ.2.1 ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp)
    have h3 : Δ.2.2 ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp)
    have h23 : (1 / 2 : ℝ) • Δ.2.1 + (1 / 2 : ℝ) • Δ.2.2 ∈ annTriSet Δ :=
      hConv h2 h3 (by norm_num) (by norm_num) (by norm_num)
    have hEq : (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2 =
        (1 / 3 : ℝ) • Δ.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • Δ.2.1 + (1 / 2 : ℝ) • Δ.2.2) := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
      abel
    rw [hEq]
    exact hConv h1 h23 (by norm_num) (by norm_num) (by norm_num)

  
  have hConj1 : ∀ u : Fin K₀.n,
      ∃ ρ : ℝ, 0 < ρ ∧
        (∀ w ∈ zhvlp_linkCarrier K_zh u, ρ < cubeNorm3 (K_zh.starGeom u w - K_zh.starPos u u)) ∧
        ContinuousOn (zhvlp_theta K_zh u ρ) (zhvlp_linkCarrier K_zh u) ∧
        Set.InjOn (zhvlp_theta K_zh u ρ) (zhvlp_linkCarrier K_zh u) := by
    intro u
    by_cases hNe : (zhvlp_linkCarrier K_zh u).Nonempty
    · have hCompSimp : ∀ s : Finset (Fin K₀.n), IsCompact (simplexCarrier K₀.n s) := by
        intro s
        let S_box : Set (Fin K₀.n → ℝ) := Set.univ.pi (fun _ : Fin K₀.n => Set.Icc (0 : ℝ) 1)
        have hCompBox : IsCompact S_box := isCompact_univ_pi (fun _ => isCompact_Icc)
        have hClosed : IsClosed (simplexCarrier K₀.n s) := by
          have hEq : simplexCarrier K₀.n s =
              (⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | 0 ≤ w i}) ∩
              {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1} ∩
              (⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | i ∉ s → w i = 0}) := by
            ext w; simp [simplexCarrier]; tauto
          rw [hEq]
          refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
              continuous_const)).inter (isClosed_iInter fun i => ?_)
          by_cases hi : i ∈ s
          · have hUniv : {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
              ext w; simp [hi]
            rw [hUniv]; exact isClosed_univ
          · have hZero : {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} = {w : Fin K₀.n → ℝ | w i = 0} := by
              ext w; simp [hi]
            rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
        refine IsCompact.of_isClosed_subset hCompBox hClosed ?_
        intro w hw i _
        exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
      let T_u : Set (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) :=
        {t | t ∈ K₀.tets ∧ u ∈ tetFinset t}
      have hFin_Tu : T_u.Finite := (List.finite_toSet K₀.tets).subset (fun _ h => h.1)
      have hLkEq : zhvlp_linkCarrier K_zh u =
          ⋃ t₁ ∈ T_u, simplexCarrier K₀.n (tetFinset t₁ \ {u}) := by
        ext w; simp [zhvlp_linkCarrier, K_zh, T_u, and_assoc]
      have hCompLk : IsCompact (zhvlp_linkCarrier K_zh u) := by
        rw [hLkEq]
        exact hFin_Tu.isCompact_biUnion (fun t₁ _ => hCompSimp _)
      have hCont_gm : Continuous (K_zh.starGeom u) :=
        continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
      have hCont_cn : Continuous cubeNorm3 := by
        unfold cubeNorm3
        exact (((hCont_coord 0).abs.max (hCont_coord 1).abs).max (hCont_coord 2).abs)
      let r_fn : (Fin K₀.n → ℝ) → ℝ := fun w => cubeNorm3 (K_zh.starGeom u w - K_zh.starPos u u)
      have hCont_r : Continuous r_fn := hCont_cn.comp (hCont_gm.sub continuous_const)
      let e_u := simpBarycenter K₀.n {u}
      have hPos_r : ∀ w ∈ zhvlp_linkCarrier K_zh u, 0 < r_fn w := by
        rintro w ⟨t₁, ht₁, hu_t₁, hw_s⟩
        have hw_tet : w ∈ simplexCarrier K₀.n (tetFinset t₁) :=
          ⟨hw_s.1, hw_s.2.1, fun i hi => hw_s.2.2 i (fun h => hi (Finset.mem_sdiff.mp h).1)⟩
        have hw_car : w ∈ K₀.carrier := ⟨t₁, ht₁, hw_tet⟩
        obtain ⟨heu_tet, heu_gm⟩ := hUnitInSimp (tetFinset t₁) u hu_t₁
        have heu_car : e_u ∈ K₀.carrier := ⟨t₁, ht₁, heu_tet⟩
        have hw_u : w u = 0 := hw_s.2.2 u (by simp)
        have heu_u : e_u u = 1 := by dsimp [e_u]; rw [hUnitVal, if_pos rfl]
        have hw_ne_eu : w ≠ e_u := fun h => by have := congrFun h u; linarith
        have hgm_ne : K₀.geomMap w ≠ K₀.pos u := by
          rw [← heu_gm]
          exact fun hEq => hw_ne_eu (hInj hw_car heu_car hEq)
        have hv_ne : K_zh.starGeom u w - K_zh.starPos u u ≠ 0 :=
          sub_ne_zero.mpr hgm_ne
        by_contra hnot_pos
        push_neg at hnot_pos
        apply hv_ne
        ext k
        have hle_cn : |(K_zh.starGeom u w - K_zh.starPos u u) k| ≤
            r_fn w := by
          dsimp only [r_fn, cubeNorm3]
          fin_cases k
          · exact le_trans (le_max_left _ _) (le_max_left _ _)
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
          · exact le_max_right _ _
        exact abs_nonpos_iff.mp (le_trans hle_cn hnot_pos)
      obtain ⟨w_min, hw_min_mem, hMin⟩ := hCompLk.exists_isMinOn hNe hCont_r.continuousOn
      have hMin' : ∀ w ∈ zhvlp_linkCarrier K_zh u, r_fn w_min ≤ r_fn w := isMinOn_iff.mp hMin
      have hm_pos : 0 < r_fn w_min := hPos_r w_min hw_min_mem
      let ρ : ℝ := r_fn w_min / 2
      have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
      have hρ_lt : ∀ w ∈ zhvlp_linkCarrier K_zh u, ρ < r_fn w := by
        intro w hw
        have := hMin' w hw
        dsimp [ρ]
        linarith
      refine ⟨ρ, hρ_pos, hρ_lt, ?_, ?_⟩
      · change ContinuousOn (fun w => (ρ / r_fn w) • (K_zh.starGeom u w - K_zh.starPos u u))
          (zhvlp_linkCarrier K_zh u)
        exact (continuousOn_const.div hCont_r.continuousOn
          (fun w hw => ne_of_gt (lt_trans hρ_pos (hρ_lt w hw)))).smul
          (hCont_gm.sub continuous_const).continuousOn
      · intro w₁ hw₁ w₂ hw₂ hThetaEq
        let θ₁ : ℝ := ρ / r_fn w₁
        let θ₂ : ℝ := ρ / r_fn w₂
        have hr₁_pos : 0 < r_fn w₁ := lt_trans hρ_pos (hρ_lt w₁ hw₁)
        have hr₂_pos : 0 < r_fn w₂ := lt_trans hρ_pos (hρ_lt w₂ hw₂)
        have hθ₁_pos : 0 < θ₁ := div_pos hρ_pos hr₁_pos
        have hθ₁_lt1 : θ₁ < 1 := (div_lt_one hr₁_pos).mpr (hρ_lt w₁ hw₁)
        have hθ₂_pos : 0 < θ₂ := div_pos hρ_pos hr₂_pos
        have hθ₂_lt1 : θ₂ < 1 := (div_lt_one hr₂_pos).mpr (hρ_lt w₂ hw₂)
        have hLift : ∀ {w : Fin K₀.n → ℝ}, w ∈ zhvlp_linkCarrier K_zh u →
            let θ := ρ / r_fn w
            0 ≤ θ → θ ≤ 1 →
            let z := (1 - θ) • e_u + θ • w
            z ∈ K₀.carrier ∧ K₀.geomMap z = K₀.pos u + zhvlp_theta K_zh u ρ w ∧ w u = 0 := by
          intro w ⟨t₁, ht₁, hu_t₁, hw_s⟩ θ hθ0 hθ1 z
          have hw_tet : w ∈ simplexCarrier K₀.n (tetFinset t₁) :=
            ⟨hw_s.1, hw_s.2.1, fun i hi => hw_s.2.2 i (fun h => hi (Finset.mem_sdiff.mp h).1)⟩
          obtain ⟨heu_tet, heu_gm⟩ := hUnitInSimp (tetFinset t₁) u hu_t₁
          have hz_tet : z ∈ simplexCarrier K₀.n (tetFinset t₁) :=
            hSimpConv (tetFinset t₁) heu_tet hw_tet (by linarith) hθ0 (by ring)
          have hz_gm : K₀.geomMap z = K₀.pos u + zhvlp_theta K_zh u ρ w := by
            change L_gm ((1 - θ) • e_u + θ • w) = K₀.pos u + θ • (K₀.geomMap w - K₀.pos u)
            rw [map_add, map_smul, map_smul]
            change (1 - θ) • K₀.geomMap e_u + θ • K₀.geomMap w = _
            rw [heu_gm, sub_smul, one_smul, smul_sub]
            abel
          exact ⟨⟨t₁, ht₁, hz_tet⟩, hz_gm, hw_s.2.2 u (by simp)⟩
        obtain ⟨hz₁_car, hz₁_gm, hw₁_u⟩ :=
          hLift hw₁ (le_of_lt hθ₁_pos) (le_of_lt hθ₁_lt1)
        obtain ⟨hz₂_car, hz₂_gm, hw₂_u⟩ :=
          hLift hw₂ (le_of_lt hθ₂_pos) (le_of_lt hθ₂_lt1)
        have hz_eq : (1 - θ₁) • e_u + θ₁ • w₁ = (1 - θ₂) • e_u + θ₂ • w₂ := by
          refine hInj hz₁_car hz₂_car ?_
          rw [hz₁_gm, hz₂_gm, hThetaEq]
        have hθ_eq : θ₁ = θ₂ := by
          have hu_eval := congrFun hz_eq u
          simp [e_u, hUnitVal, hw₁_u, hw₂_u] at hu_eval
          linarith
        funext i
        by_cases hiu : i = u
        · subst hiu; exact hw₁_u.trans hw₂_u.symm
        · have hi_eval := congrFun hz_eq i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_u, hUnitVal,
            if_neg hiu, mul_zero, zero_add, ← hθ_eq] at hi_eval
          exact mul_left_cancel₀ (ne_of_gt hθ₁_pos) hi_eval
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe]
      exact ⟨1, zero_lt_one, fun _ h => False.elim h, continuousOn_empty _, Set.injOn_empty _⟩

  
  have hConj2 : ∀ t ∈ K₀.tets,
      let T : Tet3 := (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)
      (∃ y₀ ∈ polyCellSet (tetCell T), ℓ_buf < |Φ_step y₀ 0|) →
      (∀ y ∈ polyCellSet (tetCell T), ℓ_buf ≤ |Φ_step y 0|) ∧
      (∀ w ∈ tetFinset t \ V_S₀, ∀ y ∈ polyCellSet (tetCell T),
        ρ_step y ≠ r₀ → 0 < (ρ_step (K₀.pos w) - r₀) * (ρ_step y - r₀)) := by
    intro t ht T ⟨y₀, hy₀_T, hy₀_gt⟩
    obtain ⟨_, _, hSign_T, hSlab5⟩ := hCollar.2.2.2 t ht
    have hClear : ∀ y ∈ polyCellSet (tetCell T), ℓ_buf ≤ |Φ_step y 0| := by
      intro y hy_T
      rcases hSlab5 with hS1 | hS2 | hS3 | hS4 | hS5
      · linarith [hS1 y₀ hy₀_T]
      · linarith [(hS2 y hy_T).1, le_abs_self (Φ_step y 0)]
      · linarith [hS3 y hy_T, le_abs_self (Φ_step y 0)]
      · linarith [(hS4 y hy_T).2, neg_le_abs (Φ_step y 0)]
      · linarith [hS5 y hy_T, neg_le_abs (Φ_step y 0)]
    refine ⟨hClear, ?_⟩
    intro w hw_sd y hy_T hy_ne
    have hw_t : w ∈ tetFinset t := (Finset.mem_sdiff.mp hw_sd).1
    have hw_notVS : w ∉ V_S₀ := (Finset.mem_sdiff.mp hw_sd).2
    obtain ⟨hw_T, hw_W⟩ := hPosInTetAndW t ht w hw_t
    have hw_buf : ℓ_buf ≤ |Φ_step (K₀.pos w) 0| := hClear (K₀.pos w) hw_T
    have hw_ne : ρ_step (K₀.pos w) ≠ r₀ := by
      intro hEq
      have hw_F : K₀.pos w ∈ F_core := (hCollar.1 (K₀.pos w) hw_W hw_buf).2.mpr hEq
      exact hw_notVS ((hVS0_mem w).mpr hw_F)
    have hw_sub_ne : ρ_step (K₀.pos w) - r₀ ≠ 0 := sub_ne_zero.mpr hw_ne
    have hy_sub_ne : ρ_step y - r₀ ≠ 0 := sub_ne_zero.mpr hy_ne
    rcases hSign_T with hGe | hLe
    · exact mul_pos
        (lt_of_le_of_ne (hGe (K₀.pos w) hw_T) hw_sub_ne.symm)
        (lt_of_le_of_ne (hGe y hy_T) hy_sub_ne.symm)
    · exact mul_pos_of_neg_of_neg
        (lt_of_le_of_ne (hLe (K₀.pos w) hw_T) hw_sub_ne)
        (lt_of_le_of_ne (hLe y hy_T) hy_sub_ne)

  
  have hConj3 : ∀ v ∈ V_S₀, ℓ_buf < |Φ_step (K₀.pos v) 0| →
      ∀ t₁ ∈ K₀.tets, v ∈ tetFinset t₁ → ∀ t₂,
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t₁ t₂ →
        ∀ w₁ ∈ tetFinset t₁ \ V_S₀, ∀ w₂ ∈ tetFinset t₂ \ V_S₀,
          0 < (ρ_step (K₀.pos w₁) - r₀) * (ρ_step (K₀.pos w₂) - r₀) := by
    intro v _hv hv_gt t₁ ht₁ hv_t₁ t₂ hp
    have hSameTet : ∀ t ∈ K₀.tets, v ∈ tetFinset t →
        ∀ w_a ∈ tetFinset t \ V_S₀, ∀ w_b ∈ tetFinset t \ V_S₀,
          0 < (ρ_step (K₀.pos w_a) - r₀) * (ρ_step (K₀.pos w_b) - r₀) := by
      intro t ht hv_t w_a hwa w_b hwb
      have hv_T : K₀.pos v ∈ polyCellSet (tetCell (T_of t)) := (hPosInTetAndW t ht v hv_t).1
      obtain ⟨hClear, hDef⟩ := hConj2 t ht ⟨K₀.pos v, hv_T, hv_gt⟩
      obtain ⟨hwb_T, hwb_W⟩ := hPosInTetAndW t ht w_b (Finset.mem_sdiff.mp hwb).1
      have hwb_ne : ρ_step (K₀.pos w_b) ≠ r₀ := by
        intro hEq
        have hwb_F : K₀.pos w_b ∈ F_core :=
          (hCollar.1 (K₀.pos w_b) hwb_W (hClear (K₀.pos w_b) hwb_T)).2.mpr hEq
        exact (Finset.mem_sdiff.mp hwb).2 ((hVS0_mem w_b).mpr hwb_F)
      exact hDef w_a hwa (K₀.pos w_b) hwb_T hwb_ne
    suffices hInv : t₂ ∈ K₀.tets ∧ v ∈ tetFinset t₂ ∧
        ∀ w₁ ∈ tetFinset t₁ \ V_S₀, ∀ w₂ ∈ tetFinset t₂ \ V_S₀,
          0 < (ρ_step (K₀.pos w₁) - r₀) * (ρ_step (K₀.pos w₂) - r₀) from hInv.2.2
    induction hp with
    | refl =>
      exact ⟨ht₁, hv_t₁, fun w₁ hw₁ w₂ hw₂ => hSameTet t₁ ht₁ hv_t₁ w₁ hw₁ w₂ hw₂⟩
    | tail _hp_prev hstep ih =>
      rename_i t_m t_cur
      have ht_cur : t_cur ∈ K₀.tets := hstep.2.1
      have hv_cur : v ∈ tetFinset t_cur := hstep.2.2.2.1
      have hnot_sub : ¬ (tetFinset t_m ∩ tetFinset t_cur ⊆ V_S₀) := hstep.2.2.2.2.2
      have hne_mid : ((tetFinset t_m ∩ tetFinset t_cur) \ V_S₀).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr
          (fun hem => hnot_sub (Finset.sdiff_eq_empty_iff_subset.mp hem))
      obtain ⟨u_mid, hu_mid⟩ := hne_mid
      have hu_inter : u_mid ∈ tetFinset t_m ∩ tetFinset t_cur := (Finset.mem_sdiff.mp hu_mid).1
      have hu_notVS : u_mid ∉ V_S₀ := (Finset.mem_sdiff.mp hu_mid).2
      have hu_m : u_mid ∈ tetFinset t_m \ V_S₀ :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu_inter).1, hu_notVS⟩
      have hu_c : u_mid ∈ tetFinset t_cur \ V_S₀ :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu_inter).2, hu_notVS⟩
      refine ⟨ht_cur, hv_cur, fun w₁ hw₁ w₂ hw₂ => ?_⟩
      have h1 := ih.2.2 w₁ hw₁ u_mid hu_m
      have h2 := hSameTet t_cur ht_cur hv_cur u_mid hu_c w₂ hw₂
      by_cases hmid : 0 < ρ_step (K₀.pos u_mid) - r₀
      · have hw1_pos : 0 < ρ_step (K₀.pos w₁) - r₀ := by nlinarith
        have hw2_pos : 0 < ρ_step (K₀.pos w₂) - r₀ := by nlinarith
        exact mul_pos hw1_pos hw2_pos
      · have hmid_ne : ρ_step (K₀.pos u_mid) - r₀ ≠ 0 := by
          intro hz; rw [hz] at h1; linarith
        have hmid_neg : ρ_step (K₀.pos u_mid) - r₀ < 0 :=
          lt_of_le_of_ne (not_lt.mp hmid) hmid_ne
        have hw1_neg : ρ_step (K₀.pos w₁) - r₀ < 0 := by nlinarith
        have hw2_neg : ρ_step (K₀.pos w₂) - r₀ < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg hw1_neg hw2_neg

  
  have hConj4 : ∀ τ ∈ S₀, ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets,
      (∀ t ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t ↔ t = t₁ ∨ t = t₂) →
      let z_cen := (1 / 3 : ℝ) • K₀.pos τ.1 + (1 / 3 : ℝ) • K₀.pos τ.2.1 + (1 / 3 : ℝ) • K₀.pos τ.2.2
      ℓ_buf < |Φ_step z_cen 0| → |Φ_step z_cen 0| < ℓ₂ →
      ∀ w₁ ∈ tetFinset t₁ \ V_S₀, ∀ w₂ ∈ tetFinset t₂ \ V_S₀,
        (ρ_step (K₀.pos w₁) - r₀) * (ρ_step (K₀.pos w₂) - r₀) < 0 := by
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hUniv : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hUniv]; exact isClosed_univ
      | cons q tl ih =>
        have hEq : polyCellSet (q :: tl) = {x : R3 | inner ℝ q.1 x ≤ q.2} ∩ polyCellSet tl := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    intro τ hτ t₁ ht₁ t₂ ht₂ hTwoTets z_cen hz_gt hz_lt w₁ hw₁ w₂ hw₂
    have hcard3 : (dTriFinset τ).card = 3 := (hS0_simps τ hτ).1
    have h12 : τ.1 ≠ τ.2.1 := by
      intro h; dsimp [dTriFinset] at hcard3; rw [h] at hcard3
      have hle := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin K₀.n))
      simp only [Finset.insert_idem, Finset.card_singleton] at hcard3 hle
      omega
    have h13 : τ.1 ≠ τ.2.2 := by
      intro h; dsimp [dTriFinset] at hcard3; rw [h] at hcard3
      have hEqSet : ({τ.2.2, τ.2.1, τ.2.2} : Finset (Fin K₀.n)) = {τ.2.1, τ.2.2} := by
        ext x; simp
      rw [hEqSet] at hcard3
      have hle := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin K₀.n))
      rw [Finset.card_singleton] at hle
      omega
    have h23 : τ.2.1 ≠ τ.2.2 := by
      intro h; dsimp [dTriFinset] at hcard3; rw [h] at hcard3
      have hEqSet : ({τ.1, τ.2.2, τ.2.2} : Finset (Fin K₀.n)) = {τ.1, τ.2.2} := by
        ext x; simp
      rw [hEqSet] at hcard3
      have hle := Finset.card_insert_le τ.1 ({τ.2.2} : Finset (Fin K₀.n))
      rw [Finset.card_singleton] at hle
      omega
    let b_τ := simpBarycenter K₀.n (dTriFinset τ)
    have hb_val : ∀ i : Fin K₀.n, b_τ i = if i ∈ dTriFinset τ then (1 / 3 : ℝ) else 0 := by
      intro i
      dsimp only [b_τ, simpBarycenter]
      rw [hcard3]; norm_num
    have hb_in_simp : ∀ s : Finset (Fin K₀.n), dTriFinset τ ⊆ s →
        b_τ ∈ simplexCarrier K₀.n s := by
      intro s hsub
      refine ⟨fun i => by rw [hb_val]; split_ifs <;> norm_num, ?_, ?_⟩
      · have hsub_u : dTriFinset τ ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub_u (fun i _ hi => by rw [hb_val, if_neg hi])]
        rw [Finset.sum_congr rfl (fun i hi => by rw [hb_val, if_pos hi])]
        rw [Finset.sum_const, hcard3, nsmul_eq_mul]
        norm_num
      · intro i hi
        have hni : i ∉ dTriFinset τ := fun h => hi (hsub h)
        rw [hb_val, if_neg hni]
    have hb_gm : K₀.geomMap b_τ = z_cen := by
      dsimp only [CombMan3.geomMap, z_cen]
      have hsub_u : dTriFinset τ ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub_u (fun i _ hi => by rw [hb_val, if_neg hi, zero_smul])]
      have hmem1 : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin K₀.n)) := by simp [h12, h13]
      have hmem2 : τ.2.1 ∉ ({τ.2.2} : Finset (Fin K₀.n)) := by simp [h23]
      change ∑ i ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K₀.n)), b_τ i • K₀.pos i = _
      rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton]
      rw [hb_val τ.1, if_pos (by simp [dTriFinset]),
          hb_val τ.2.1, if_pos (by simp [dTriFinset]),
          hb_val τ.2.2, if_pos (by simp [dTriFinset]), add_assoc]
    have hsub1 : dTriFinset τ ⊆ tetFinset t₁ := (hTwoTets t₁ ht₁).mpr (Or.inl rfl)
    have hsub2 : dTriFinset τ ⊆ tetFinset t₂ := (hTwoTets t₂ ht₂).mpr (Or.inr rfl)
    have hzc_T1 : z_cen ∈ polyCellSet (tetCell (T_of t₁)) := by
      rw [hTetCellEqImg t₁ ht₁]
      exact ⟨b_τ, hb_in_simp _ hsub1, hb_gm⟩
    have hzc_T2 : z_cen ∈ polyCellSet (tetCell (T_of t₂)) := by
      rw [hTetCellEqImg t₂ ht₂]
      exact ⟨b_τ, hb_in_simp _ hsub2, hb_gm⟩
    have hb_car : b_τ ∈ K₀.carrier := ⟨t₁, ht₁, hb_in_simp _ hsub1⟩
    have hzc_W : z_cen ∈ W_core := by
      rw [← hImg]; exact ⟨b_τ, hb_car, hb_gm⟩
    have hzc_F : z_cen ∈ F_core := by
      rw [← hCar_S0]
      exact ⟨(K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2),
        List.mem_map_of_mem hτ, hCenInTri _⟩
    let S_other : Set (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) :=
      {t | t ∈ K₀.tets ∧ t ≠ t₁ ∧ t ≠ t₂}
    let K_other : Set R3 := ⋃ t ∈ S_other, polyCellSet (tetCell (T_of t))
    have hClosed_other : IsClosed K_other :=
      ((List.finite_toSet K₀.tets).subset (fun _ h => h.1)).isClosed_biUnion
        (fun t _ => hClosedCell _)
    have hzc_not_other : z_cen ∉ K_other := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨t, ⟨ht, hne1, hne2⟩, hzc_t⟩
      rw [hTetCellEqImg t ht] at hzc_t
      rcases hzc_t with ⟨w, hw_t, hw_gm⟩
      have hw_car : w ∈ K₀.carrier := ⟨t, ht, hw_t⟩
      have hw_eq : w = b_τ := hInj hw_car hb_car (hw_gm.trans hb_gm.symm)
      have hsub_t : dTriFinset τ ⊆ tetFinset t := by
        intro v hv
        by_contra hnv
        have hw0 : w v = 0 := hw_t.2.2 v hnv
        rw [hw_eq, hb_val, if_pos hv] at hw0
        norm_num at hw0
      rcases (hTwoTets t ht).mp hsub_t with rfl | rfl
      · exact hne1 rfl
      · exact hne2 rfl
    let x_cen : R3 := Φ_step z_cen
    obtain ⟨hx_ht, hx_Fiff⟩ := hCollar.1 z_cen hzc_W (le_of_lt hz_gt)
    have hx_r0 : max (|x_cen 1 - p.1|) (|x_cen 2 - p.2|) = r₀ := hx_Fiff.mp hzc_F
    have hHit : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        ∃ y ∈ polyCellSet (tetCell (T_of t₁)) ∪ polyCellSet (tetCell (T_of t₂)),
          0 < σ * (ρ_step y - r₀) := by
      intro σ hσ
      let v_perp : R3 := BraidClosure.mkR3 0 (x_cen 1 - p.1) (x_cen 2 - p.2)
      let x_ray : ℝ → R3 := fun s => x_cen + (σ * s / r₀) • v_perp
      have hCont_xray : Continuous x_ray :=
        continuous_const.add (((continuous_const.mul continuous_id).div_const r₀).smul continuous_const)
      let γ : ℝ → R3 := fun s => h_tilde (x_ray s)
      have hCont_γ : Continuous γ := hCont_ht.comp hCont_xray
      have hγ0 : γ 0 ∈ K_otherᶜ := by
        change h_tilde (x_cen + (σ * 0 / r₀) • v_perp) ∉ K_other
        simp only [mul_zero, zero_div, zero_smul, add_zero]
        rw [hx_ht]
        exact hzc_not_other
      have hOpen_pre : IsOpen (γ ⁻¹' K_otherᶜ) := hClosed_other.isOpen_compl.preimage hCont_γ
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre 0 hγ0
      let s₀ : ℝ := min (min c_shell (r₀ / 2)) (δ / 2)
      have hs₀_pos : 0 < s₀ :=
        lt_min (lt_min hc_shell_pos (by linarith)) (by linarith)
      have hs₀_le_shell : s₀ ≤ c_shell := le_trans (min_le_left _ _) (min_le_left _ _)
      have hs₀_le_r02 : s₀ ≤ r₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hs₀_lt_δ : s₀ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hs₀_in_ball : s₀ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
        exact hs₀_lt_δ
      have hγ_not_other : γ s₀ ∉ K_other := hBall hs₀_in_ball
      let x_s : R3 := x_ray s₀
      have hxs0 : x_s 0 = x_cen 0 := by
        dsimp only [x_s, x_ray, v_perp, BraidClosure.mkR3]
        simp
      have hxs1 : x_s 1 - p.1 = (1 + σ * s₀ / r₀) * (x_cen 1 - p.1) := by
        dsimp only [x_s, x_ray, v_perp, BraidClosure.mkR3]
        simp
        ring
      have hxs2 : x_s 2 - p.2 = (1 + σ * s₀ / r₀) * (x_cen 2 - p.2) := by
        dsimp only [x_s, x_ray, v_perp, BraidClosure.mkR3]
        simp
        ring
      have hcs_nonneg : 0 ≤ 1 + σ * s₀ / r₀ := by
        have hnum : -(r₀ / 2) ≤ σ * s₀ := by
          rcases hσ with rfl | rfl <;> linarith
        have hdiv : -(1 / 2 : ℝ) ≤ σ * s₀ / r₀ := by
          rw [le_div_iff₀ hr₀_pos]
          linarith
        linarith
      have hmax_xs : max (|x_s 1 - p.1|) (|x_s 2 - p.2|) = r₀ + σ * s₀ := by
        rw [hxs1, hxs2, abs_mul, abs_mul, abs_of_nonneg hcs_nonneg,
            ← mul_max_of_nonneg _ _ hcs_nonneg, hx_r0]
        have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
        calc (1 + σ * s₀ / r₀) * r₀ = r₀ + (σ * s₀ / r₀) * r₀ := by ring
          _ = r₀ + σ * s₀ := by rw [div_mul_cancel₀ _ hr₀_ne]
      have hshell_xs : |max (|x_s 1 - p.1|) (|x_s 2 - p.2|) - r₀| ≤ c_shell := by
        rw [hmax_xs, add_sub_cancel_left, abs_mul]
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [hσ_abs, one_mul, abs_of_pos hs₀_pos]
        exact hs₀_le_shell
      have hlo_xs : ℓ_buf ≤ |x_s 0| := by rw [hxs0]; exact le_of_lt hz_gt
      have hhi_xs : |x_s 0| ≤ ℓ₂ := by rw [hxs0]; exact le_of_lt hz_lt
      obtain ⟨hy_W, hy_Φ⟩ := hCollar.2.1 x_s hlo_xs hhi_xs hshell_xs
      have hy_T12 : γ s₀ ∈ polyCellSet (tetCell (T_of t₁)) ∪ polyCellSet (tetCell (T_of t₂)) := by
        rw [← hImg] at hy_W
        rcases hy_W with ⟨w, ⟨t, ht, hw_t⟩, hw_gm⟩
        have hy_t : γ s₀ ∈ polyCellSet (tetCell (T_of t)) := by
          rw [hTetCellEqImg t ht]
          exact ⟨w, hw_t, hw_gm⟩
        by_cases h1 : t = t₁
        · subst h1; exact Or.inl hy_t
        · by_cases h2 : t = t₂
          · subst h2; exact Or.inr hy_t
          · exact False.elim (hγ_not_other (Set.mem_iUnion₂.mpr ⟨t, ⟨ht, h1, h2⟩, hy_t⟩))
      refine ⟨γ s₀, hy_T12, ?_⟩
      have hρ_γ : ρ_step (γ s₀) - r₀ = σ * s₀ := by
        dsimp only [ρ_step, γ]
        rw [hy_Φ, hmax_xs]
        ring
      rw [hρ_γ]
      rcases hσ with rfl | rfl <;> linarith
    obtain ⟨y_pos, hy_pos_mem, hy_pos_gt⟩ := hHit 1 (Or.inl rfl)
    obtain ⟨y_neg, hy_neg_mem, hy_neg_lt⟩ := hHit (-1) (Or.inr rfl)
    have hy_pos_gt' : 0 < ρ_step y_pos - r₀ := by linarith
    have hy_neg_lt' : ρ_step y_neg - r₀ < 0 := by linarith
    rcases hy_pos_mem with hp1 | hp2 <;> rcases hy_neg_mem with hn1 | hn2
    · rcases (hCollar.2.2.2 t₁ ht₁).2.2.1 with hGe | hLe
      · linarith [hGe y_neg hn1]
      · linarith [hLe y_pos hp1]
    · have h1 := (hConj2 t₁ ht₁ ⟨z_cen, hzc_T1, hz_gt⟩).2 w₁ hw₁ y_pos hp1 (by linarith)
      have h2 := (hConj2 t₂ ht₂ ⟨z_cen, hzc_T2, hz_gt⟩).2 w₂ hw₂ y_neg hn2 (by linarith)
      have hw1_pos : 0 < ρ_step (K₀.pos w₁) - r₀ := by nlinarith
      have hw2_neg : ρ_step (K₀.pos w₂) - r₀ < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hw1_pos hw2_neg
    · have h1 := (hConj2 t₁ ht₁ ⟨z_cen, hzc_T1, hz_gt⟩).2 w₁ hw₁ y_neg hn1 (by linarith)
      have h2 := (hConj2 t₂ ht₂ ⟨z_cen, hzc_T2, hz_gt⟩).2 w₂ hw₂ y_pos hp2 (by linarith)
      have hw1_neg : ρ_step (K₀.pos w₁) - r₀ < 0 := by nlinarith
      have hw2_pos : 0 < ρ_step (K₀.pos w₂) - r₀ := by nlinarith
      exact mul_neg_of_neg_of_pos hw1_neg hw2_pos
    · rcases (hCollar.2.2.2 t₂ ht₂).2.2.1 with hGe | hLe
      · linarith [hGe y_neg hn2]
      · linarith [hLe y_pos hp2]

  
  have hConj5 : ∀ σ_end : ℝ, (σ_end = 1 ∨ σ_end = -1) →
      ∀ χ : Fin K₀.n × Fin K₀.n × Fin K₀.n → ℝ,
      (∀ τ ∈ S₀, (∀ v ∈ dTriFinset τ, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        χ τ = 1 ∨ χ τ = -1) →
      (∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀,
        (∀ v ∈ dTriFinset τ₁, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        (∀ v ∈ dTriFinset τ₂, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        (∃ v ∈ dTriFinset τ₁ ∩ dTriFinset τ₂, ℓ_buf < σ_end * Φ_step (K₀.pos v) 0) →
        χ τ₁ = χ τ₂) →
      ∃ ε_end : ℝ, (ε_end = 1 ∨ ε_end = -1) ∧
        ∀ τ ∈ S₀, (∀ v ∈ dTriFinset τ, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) → χ τ = ε_end := by
    let triOf : Fin K₀.n × Fin K₀.n × Fin K₀.n → AnnTri3 :=
      fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2)
    have hAffDecomp : ∀ (B : R3 →ᵃ[ℝ] R3) (y : R3), B y = B.linear y + B 0 := by
      intro B y
      have hv := B.linear_apply_vsub y 0
      change B.linear (y - 0) = B y - B 0 at hv
      rw [sub_zero] at hv
      exact eq_add_of_sub_eq hv.symm
    have hAffComb2 : ∀ (B : R3 →ᵃ[ℝ] R3) (a b : ℝ) (x y : R3),
        a + b = 1 → B (a • x + b • y) = a • B x + b • B y := by
      intro B a b x y hab
      rw [hAffDecomp B (a • x + b • y), map_add, map_smul, map_smul]
      have hB0 : B 0 = a • B 0 + b • B 0 := by rw [← add_smul, hab, one_smul]
      conv_lhs => rhs; rw [hB0]
      rw [hAffDecomp B x, hAffDecomp B y, smul_add, smul_add]
      abel
    have hAffComb3 : ∀ (B : R3 →ᵃ[ℝ] R3) (x y z : R3),
        B ((1 / 3 : ℝ) • x + (1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z) =
          (1 / 3 : ℝ) • B x + (1 / 3 : ℝ) • B y + (1 / 3 : ℝ) • B z := by
      intro B x y z
      have hEq : (1 / 3 : ℝ) • x + (1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z =
          (1 / 3 : ℝ) • x + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) := by
        rw [smul_add, smul_smul, smul_smul]; norm_num; abel
      rw [hEq, hAffComb2 B (1 / 3) (2 / 3) _ _ (by norm_num),
          hAffComb2 B (1 / 2) (1 / 2) _ _ (by norm_num),
          smul_add, smul_smul, smul_smul]
      norm_num; abel
    have hTriSub : ∀ τ ∈ S₀, ∀ t ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t →
        annTriSet (triOf τ) ⊆ polyCellSet (tetCell (T_of t)) ∧
        annTriSet (triOf τ) ⊆ W_core ∧
        annTriSet (triOf τ) ⊆ F_core := by
      intro τ hτ t ht hsub
      have hSubTet : annTriSet (triOf τ) ⊆ polyCellSet (tetCell (T_of t)) := by
        rw [(hCollar.2.2.2 t ht).1]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro q hq
        simp only [triOf, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rw [← (hCollar.2.2.2 t ht).1]
        rcases hq with rfl | rfl | rfl
        · exact (hPosInTetAndW t ht τ.1 (hsub (by simp [dTriFinset]))).1
        · exact (hPosInTetAndW t ht τ.2.1 (hsub (by simp [dTriFinset]))).1
        · exact (hPosInTetAndW t ht τ.2.2 (hsub (by simp [dTriFinset]))).1
      refine ⟨hSubTet, ?_, ?_⟩
      · intro y hy
        have hy_T := hSubTet hy
        rw [hTetCellEqImg t ht] at hy_T
        rcases hy_T with ⟨w, hw_t, rfl⟩
        rw [← hImg]
        exact ⟨w, ⟨t, ht, hw_t⟩, rfl⟩
      · intro y hy
        rw [← hCar_S0]
        exact ⟨triOf τ, List.mem_map_of_mem hτ, hy⟩
    have hNoFlatSlice : ∀ τ ∈ S₀, ∀ c : ℝ, ℓ_buf ≤ |c| →
        ¬ (∀ v ∈ dTriFinset τ, Φ_step (K₀.pos v) 0 = c) := by
      intro τ hτ c hc_ge hFlat
      obtain ⟨_, ⟨_, t, ht, hsub_t⟩, _⟩ := hS0_simps τ hτ
      obtain ⟨hSubTet, hSubW, hSubF⟩ := hTriSub τ hτ t ht hsub_t
      obtain ⟨B, hEqB⟩ := (hCollar.2.2.2 t ht).2.1
      let P₁ := K₀.pos τ.1
      let P₂ := K₀.pos τ.2.1
      let P₃ := K₀.pos τ.2.2
      have hP1_mem : P₁ ∈ annTriSet (triOf τ) := subset_convexHull ℝ _ (by dsimp [P₁, triOf]; simp)
      have hP2_mem : P₂ ∈ annTriSet (triOf τ) := subset_convexHull ℝ _ (by dsimp [P₂, triOf]; simp)
      have hP3_mem : P₃ ∈ annTriSet (triOf τ) := subset_convexHull ℝ _ (by dsimp [P₃, triOf]; simp)
      have hPlaneConv : Convex ℝ {y : R3 | B y 0 = c} := by
        intro x hx y hy a b _ _ hab
        have hx' : B x 0 = c := hx
        have hy' : B y 0 = c := hy
        change (B (a • x + b • y)) 0 = c
        rw [hAffComb2 B a b x y hab]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx', hy']
        calc a * c + b * c = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
      have hAllC : ∀ y ∈ annTriSet (triOf τ), B y 0 = c := by
        refine convexHull_min ?_ hPlaneConv
        intro q hq
        simp only [triOf, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · change B P₁ 0 = c
          rw [← hEqB (hSubTet hP1_mem)]
          exact hFlat τ.1 (by simp [dTriFinset])
        · change B P₂ 0 = c
          rw [← hEqB (hSubTet hP2_mem)]
          exact hFlat τ.2.1 (by simp [dTriFinset])
        · change B P₃ 0 = c
          rw [← hEqB (hSubTet hP3_mem)]
          exact hFlat τ.2.2 (by simp [dTriFinset])
      have hColTri : ∀ y ∈ annTriSet (triOf τ),
          h_tilde (B y) = y ∧ max (|B y 1 - p.1|) (|B y 2 - p.2|) = r₀ := by
        intro y hy
        have hΦy : Φ_step y = B y := hEqB (hSubTet hy)
        have hy_buf : ℓ_buf ≤ |Φ_step y 0| := by rw [hΦy, hAllC y hy]; exact hc_ge
        obtain ⟨hht, hFiff⟩ := hCollar.1 y (hSubW hy) hy_buf
        rw [hΦy] at hht
        have hr0 : ρ_step y = r₀ := hFiff.mp (hSubF hy)
        dsimp only [ρ_step] at hr0
        rw [hΦy] at hr0
        exact ⟨hht, hr0⟩
      let y_cen := (1 / 3 : ℝ) • P₁ + (1 / 3 : ℝ) • P₂ + (1 / 3 : ℝ) • P₃
      have hy_cen_mem : y_cen ∈ annTriSet (triOf τ) := hCenInTri (triOf τ)
      have hB_cen : B y_cen = (1 / 3 : ℝ) • B P₁ + (1 / 3 : ℝ) • B P₂ + (1 / 3 : ℝ) • B P₃ :=
        hAffComb3 B P₁ P₂ P₃
      have hPinch : (B P₁ 1 = B P₂ 1 ∧ B P₂ 1 = B P₃ 1) ∨
          (B P₁ 2 = B P₂ 2 ∧ B P₂ 2 = B P₃ 2) := by
        have hcen_r0 := (hColTri y_cen hy_cen_mem).2
        rcases max_choice (|B y_cen 1 - p.1|) (|B y_cen 2 - p.2|) with hm1 | hm2
        · left
          rw [hm1] at hcen_r0
          have h1 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq (hColTri P₁ hP1_mem).2))
          have h2 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq (hColTri P₂ hP2_mem).2))
          have h3 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq (hColTri P₃ hP3_mem).2))
          have havg : B y_cen 1 = (1 / 3 : ℝ) * (B P₁ 1 + B P₂ 1 + B P₃ 1) := by
            rw [hB_cen]; simp [PiLp.add_apply, PiLp.smul_apply]; ring
          rw [havg] at hcen_r0
          rcases (abs_eq (le_of_lt hr₀_pos)).mp hcen_r0 with hpos | hneg
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
        · right
          rw [hm2] at hcen_r0
          have h1 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq (hColTri P₁ hP1_mem).2))
          have h2 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq (hColTri P₂ hP2_mem).2))
          have h3 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq (hColTri P₃ hP3_mem).2))
          have havg : B y_cen 2 = (1 / 3 : ℝ) * (B P₁ 2 + B P₂ 2 + B P₃ 2) := by
            rw [hB_cen]; simp [PiLp.add_apply, PiLp.smul_apply]; ring
          rw [havg] at hcen_r0
          rcases (abs_eq (le_of_lt hr₀_pos)).mp hcen_r0 with hpos | hneg
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
      have hSortCol : ∀ (k j : Fin 3), (∀ idx : Fin 3, idx = 0 ∨ idx = k ∨ idx = j) →
          ∀ (Q₁ Q₂ Q₃ : R3),
            Q₁ ∈ annTriSet (triOf τ) → Q₂ ∈ annTriSet (triOf τ) → Q₃ ∈ annTriSet (triOf τ) →
            B Q₁ k = B Q₂ k → B Q₂ k = B Q₃ k →
            B Q₁ j ≤ B Q₂ j → B Q₂ j ≤ B Q₃ j →
            Collinear ℝ ({Q₁, Q₂, Q₃} : Set R3) := by
        intro k j hCover Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ hk12 hk23 hj12 hj23
        let α : ℝ := if B Q₁ j = B Q₃ j then 0 else (B Q₂ j - B Q₁ j) / (B Q₃ j - B Q₁ j)
        have hα0 : 0 ≤ α := by
          dsimp only [α]
          split_ifs with hEq
          · exact le_rfl
          · exact div_nonneg (by linarith) (by linarith)
        have hα1 : α ≤ 1 := by
          dsimp only [α]
          split_ifs with hEq
          · exact zero_le_one
          · exact div_le_one_of_le₀ (by linarith) (by linarith)
        let y_b : R3 := (1 - α) • Q₁ + α • Q₃
        have hy_b_mem : y_b ∈ annTriSet (triOf τ) :=
          (convex_convexHull ℝ _) hQ₁ hQ₃ (by linarith) hα0 (by ring)
        have hBy_eq : B y_b = B Q₂ := by
          ext idx
          have hComb : (B y_b) idx = (1 - α) * (B Q₁) idx + α * (B Q₃) idx := by
            rw [hAffComb2 B (1 - α) α Q₁ Q₃ (by ring)]
            simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hComb]
          rcases hCover idx with h0 | hk | hj
          · rw [h0, hAllC Q₁ hQ₁, hAllC Q₂ hQ₂, hAllC Q₃ hQ₃]; ring
          · rw [hk, hk12, ← hk23]; ring
          · rw [hj]
            dsimp only [α]
            split_ifs with hEq
            · have hEq2 : B Q₂ j = B Q₁ j := by linarith
              rw [hEq2]; ring
            · have hne : B Q₃ j - B Q₁ j ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
              calc (1 - (B Q₂ j - B Q₁ j) / (B Q₃ j - B Q₁ j)) * B Q₁ j +
                    ((B Q₂ j - B Q₁ j) / (B Q₃ j - B Q₁ j)) * B Q₃ j
                  = B Q₁ j + ((B Q₂ j - B Q₁ j) / (B Q₃ j - B Q₁ j)) * (B Q₃ j - B Q₁ j) := by ring
                _ = B Q₂ j := by rw [div_mul_cancel₀ _ hne]; ring
        have hy_eq_Q2 : y_b = Q₂ := by
          calc y_b = h_tilde (B y_b) := (hColTri y_b hy_b_mem).1.symm
            _ = h_tilde (B Q₂) := by rw [hBy_eq]
            _ = Q₂ := (hColTri Q₂ hQ₂).1
        rw [collinear_iff_of_mem (Set.mem_insert Q₁ _)]
        refine ⟨Q₃ - Q₁, fun z hz => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz1 | hz2 | hz3
        · exact ⟨0, by rw [hz1]; simp⟩
        · refine ⟨α, ?_⟩
          rw [hz2]
          change Q₂ = α • (Q₃ - Q₁) + Q₁
          rw [← hy_eq_Q2]
          dsimp only [y_b]
          rw [sub_smul, one_smul, smul_sub]
          abel
        · exact ⟨1, by rw [hz3]; simp⟩
      have hPermCol : ∀ (k j : Fin 3), (∀ idx : Fin 3, idx = 0 ∨ idx = k ∨ idx = j) →
          B P₁ k = B P₂ k → B P₂ k = B P₃ k →
          Collinear ℝ ({P₁, P₂, P₃} : Set R3) := by
        intro k j hCov hk12 hk23
        rcases le_total (B P₁ j) (B P₂ j) with h12 | h21
        · rcases le_total (B P₂ j) (B P₃ j) with h23 | h32
          · exact hSortCol k j hCov P₁ P₂ P₃ hP1_mem hP2_mem hP3_mem hk12 hk23 h12 h23
          · rcases le_total (B P₁ j) (B P₃ j) with h13 | h31
            · have hSet : ({P₁, P₂, P₃} : Set R3) = {P₁, P₃, P₂} := by ext x; simp; tauto
              rw [hSet]
              exact hSortCol k j hCov P₁ P₃ P₂ hP1_mem hP3_mem hP2_mem
                (hk12.trans hk23) hk23.symm h13 h32
            · have hSet : ({P₁, P₂, P₃} : Set R3) = {P₃, P₁, P₂} := by ext x; simp; tauto
              rw [hSet]
              exact hSortCol k j hCov P₃ P₁ P₂ hP3_mem hP1_mem hP2_mem
                (hk12.trans hk23).symm hk12 h31 h12
        · rcases le_total (B P₁ j) (B P₃ j) with h13 | h31
          · have hSet : ({P₁, P₂, P₃} : Set R3) = {P₂, P₁, P₃} := by ext x; simp; tauto
            rw [hSet]
            exact hSortCol k j hCov P₂ P₁ P₃ hP2_mem hP1_mem hP3_mem
              hk12.symm (hk12.trans hk23) h21 h13
          · rcases le_total (B P₂ j) (B P₃ j) with h23 | h32
            · have hSet : ({P₁, P₂, P₃} : Set R3) = {P₂, P₃, P₁} := by ext x; simp; tauto
              rw [hSet]
              exact hSortCol k j hCov P₂ P₃ P₁ hP2_mem hP3_mem hP1_mem
                hk23 (hk12.trans hk23).symm h23 h31
            · have hSet : ({P₁, P₂, P₃} : Set R3) = {P₃, P₂, P₁} := by ext x; simp; tauto
              rw [hSet]
              exact hSortCol k j hCov P₃ P₂ P₁ hP3_mem hP2_mem hP1_mem
                hk23.symm hk12.symm h32 h21
      have hColP : Collinear ℝ ({P₁, P₂, P₃} : Set R3) := by
        rcases hPinch with ⟨hk12, hk23⟩ | ⟨hk12, hk23⟩
        · exact hPermCol 1 2 (fun idx => by fin_cases idx <;> simp) hk12 hk23
        · exact hPermCol 2 1 (fun idx => by fin_cases idx <;> simp) hk12 hk23
      exact hOri_S0.2.2.1 (triOf τ) (List.mem_map_of_mem hτ) hColP

    intro σ_end hσ_end χ hChi_val hChi_coh
    let D_σ : Set R3 :=
      {x : R3 | ℓ_buf < σ_end * x 0 ∧ σ_end * x 0 ≤ ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    let C_σ : Set R3 := h_tilde '' D_σ
    have hPre_D : IsPreconnected D_σ := by
      let Panel : ℝ → ℝ → ℝ → ℝ → Set R3 := fun a₁ b₁ a₂ b₂ =>
        {x : R3 | ℓ_buf < σ_end * x 0 ∧ σ_end * x 0 ≤ ℓ₂ ∧
          a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}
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
        calc α * c + β * d ≤ α * b + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
      have hPanelConv : ∀ a₁ b₁ a₂ b₂ : ℝ, Convex ℝ (Panel a₁ b₁ a₂ b₂) := by
        intro a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
        rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
        have hStrict0 : ℓ_buf < σ_end * (α * x 0 + β * y 0) := by
          have hpos : 0 < α ∨ 0 < β := by
            by_contra h; push_neg at h; linarith
          rcases hpos with hα_pos | hβ_pos
          · have h1 : α * ℓ_buf < α * (σ_end * x 0) := mul_lt_mul_of_pos_left hx0a hα_pos
            have h2 : β * ℓ_buf ≤ β * (σ_end * y 0) := mul_le_mul_of_nonneg_left (le_of_lt hy0a) hβ
            calc ℓ_buf = (α + β) * ℓ_buf := by rw [hαβ, one_mul]
              _ < α * (σ_end * x 0) + β * (σ_end * y 0) := by linarith
              _ = σ_end * (α * x 0 + β * y 0) := by ring
          · have h1 : α * ℓ_buf ≤ α * (σ_end * x 0) := mul_le_mul_of_nonneg_left (le_of_lt hx0a) hα
            have h2 : β * ℓ_buf < β * (σ_end * y 0) := mul_lt_mul_of_pos_left hy0a hβ_pos
            calc ℓ_buf = (α + β) * ℓ_buf := by rw [hαβ, one_mul]
              _ < α * (σ_end * x 0) + β * (σ_end * y 0) := by linarith
              _ = σ_end * (α * x 0 + β * y 0) := by ring
        have hHi0 : σ_end * (α * x 0 + β * y 0) ≤ ℓ₂ := by
          calc σ_end * (α * x 0 + β * y 0) = α * (σ_end * x 0) + β * (σ_end * y 0) := by ring
            _ ≤ ℓ₂ := hConvHi hα hβ hαβ hx0b hy0b
        exact ⟨hStrict0, hHi0,
          hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
          hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩
      let F_E := Panel (p.1 + r₀) (p.1 + r₀) (p.2 - r₀) (p.2 + r₀)
      let F_N := Panel (p.1 - r₀) (p.1 + r₀) (p.2 + r₀) (p.2 + r₀)
      let F_W := Panel (p.1 - r₀) (p.1 - r₀) (p.2 - r₀) (p.2 + r₀)
      let F_S := Panel (p.1 - r₀) (p.1 + r₀) (p.2 - r₀) (p.2 - r₀)
      have hσ_sq : σ_end * (σ_end * ℓ_a) = ℓ_a := by
        rcases hσ_end with rfl | rfl <;> ring
      have hEN : IsPreconnected (F_E ∪ F_N) := by
        refine (hPanelConv _ _ _ _).isPreconnected.union
          (BraidClosure.mkR3 (σ_end * ℓ_a) (p.1 + r₀) (p.2 + r₀)) ?_ ?_
          (hPanelConv _ _ _ _).isPreconnected
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3] <;> linarith
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3] <;> linarith
      have hENW : IsPreconnected ((F_E ∪ F_N) ∪ F_W) := by
        refine hEN.union (BraidClosure.mkR3 (σ_end * ℓ_a) (p.1 - r₀) (p.2 + r₀)) ?_ ?_
          (hPanelConv _ _ _ _).isPreconnected
        · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3] <;> linarith
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3] <;> linarith
      have hENWS : IsPreconnected (((F_E ∪ F_N) ∪ F_W) ∪ F_S) := by
        refine hENW.union (BraidClosure.mkR3 (σ_end * ℓ_a) (p.1 - r₀) (p.2 - r₀)) ?_ ?_
          (hPanelConv _ _ _ _).isPreconnected
        · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3] <;> linarith
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3] <;> linarith
      have hEqPanels : D_σ = (((F_E ∪ F_N) ∪ F_W) ∪ F_S) := by
        ext x
        simp only [D_σ, F_E, F_N, F_W, F_S, Panel, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨hx0a, hx0b, hmax⟩
          have h1 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hmax))
          have h2 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hmax))
          rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
          · rw [hm1] at hmax
            rcases (abs_eq (le_of_lt hr₀_pos)).mp hmax with hp1 | hn1
            · left; left; left; exact ⟨hx0a, hx0b, by linarith, by linarith, by linarith, by linarith⟩
            · left; right; exact ⟨hx0a, hx0b, by linarith, by linarith, by linarith, by linarith⟩
          · rw [hm2] at hmax
            rcases (abs_eq (le_of_lt hr₀_pos)).mp hmax with hp2 | hn2
            · left; left; right; exact ⟨hx0a, hx0b, by linarith, by linarith, by linarith, by linarith⟩
            · right; exact ⟨hx0a, hx0b, by linarith, by linarith, by linarith, by linarith⟩
        · intro hx
          rcases hx with ((hE | hN) | hW) | hS
          · rcases hE with ⟨hx0a, hx0b, h1a, h1b, h2a, h2b⟩
            have heq1 : |x 1 - p.1| = r₀ := by
              rw [show x 1 - p.1 = r₀ by linarith, abs_of_pos hr₀_pos]
            refine ⟨hx0a, hx0b, le_antisymm (max_le (le_of_eq heq1)
              (abs_le.mpr ⟨by linarith, by linarith⟩)) (heq1 ▸ le_max_left _ _)⟩
          · rcases hN with ⟨hx0a, hx0b, h1a, h1b, h2a, h2b⟩
            have heq2 : |x 2 - p.2| = r₀ := by
              rw [show x 2 - p.2 = r₀ by linarith, abs_of_pos hr₀_pos]
            refine ⟨hx0a, hx0b, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
              (le_of_eq heq2)) (heq2 ▸ le_max_right _ _)⟩
          · rcases hW with ⟨hx0a, hx0b, h1a, h1b, h2a, h2b⟩
            have heq1 : |x 1 - p.1| = r₀ := by
              rw [show x 1 - p.1 = -r₀ by linarith, abs_neg, abs_of_pos hr₀_pos]
            refine ⟨hx0a, hx0b, le_antisymm (max_le (le_of_eq heq1)
              (abs_le.mpr ⟨by linarith, by linarith⟩)) (heq1 ▸ le_max_left _ _)⟩
          · rcases hS with ⟨hx0a, hx0b, h1a, h1b, h2a, h2b⟩
            have heq2 : |x 2 - p.2| = r₀ := by
              rw [show x 2 - p.2 = -r₀ by linarith, abs_neg, abs_of_pos hr₀_pos]
            refine ⟨hx0a, hx0b, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
              (le_of_eq heq2)) (heq2 ▸ le_max_right _ _)⟩
      rw [hEqPanels]
      exact hENWS
    have hPre_C : IsPreconnected C_σ := hPre_D.image h_tilde hCont_ht.continuousOn
    let P_col : Fin K₀.n × Fin K₀.n × Fin K₀.n → Prop :=
      fun τ => ∀ v ∈ dTriFinset τ, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0
    have hFwdCover : ∀ z ∈ C_σ,
        ∃ τ ∈ S₀, P_col τ ∧ z ∈ annTriSet (triOf τ) ∧ ℓ_buf < σ_end * Φ_step z 0 := by
      rintro z ⟨x, ⟨hx0a, hx0b, hxmax⟩, rfl⟩
      have hx_abs : |x 0| = σ_end * x 0 := by
        rcases hσ_end with rfl | rfl
        · rw [one_mul] at hx0a ⊢; exact abs_of_pos (lt_trans hℓbuf_pos hx0a)
        · have hx_neg : x 0 < 0 := by linarith
          rw [abs_of_neg hx_neg]; ring
      obtain ⟨hz_F, hz_Φ⟩ := hCollar.2.2.1 x (by linarith) (by linarith) hxmax
      have hz_gt : ℓ_buf < σ_end * Φ_step (h_tilde x) 0 := by rw [hz_Φ]; exact hx0a
      rw [← hCar_S0] at hz_F
      rcases hz_F with ⟨Δ, hΔ_map, hz_tri⟩
      rcases List.mem_map.mp hΔ_map with ⟨τ, hτ, rfl⟩
      obtain ⟨_, ⟨_, t, ht, hsub_t⟩, _⟩ := hS0_simps τ hτ
      obtain ⟨hSubTet, _, _⟩ := hTriSub τ hτ t ht hsub_t
      have hz_T : h_tilde x ∈ polyCellSet (tetCell (T_of t)) := hSubTet hz_tri
      have hPτ : P_col τ := by
        intro v hv
        have hv_T : K₀.pos v ∈ polyCellSet (tetCell (T_of t)) := (hPosInTetAndW t ht v (hsub_t hv)).1
        rcases (hCollar.2.2.2 t ht).2.2.2 with hS1 | hS2 | hS3 | hS4 | hS5
        · have hle : σ_end * Φ_step (h_tilde x) 0 ≤ |Φ_step (h_tilde x) 0| := by
            rcases hσ_end with rfl | rfl
            · linarith [le_abs_self (Φ_step (h_tilde x) 0)]
            · linarith [neg_le_abs (Φ_step (h_tilde x) 0)]
          linarith [hS1 (h_tilde x) hz_T]
        · rcases hσ_end with rfl | rfl
          · linarith [(hS2 (K₀.pos v) hv_T).1]
          · linarith [(hS2 (h_tilde x) hz_T).1]
        · rcases hσ_end with rfl | rfl
          · linarith [hS3 (K₀.pos v) hv_T]
          · linarith [hS3 (h_tilde x) hz_T]
        · rcases hσ_end with rfl | rfl
          · linarith [(hS4 (h_tilde x) hz_T).2]
          · linarith [(hS4 (K₀.pos v) hv_T).2]
        · rcases hσ_end with rfl | rfl
          · linarith [hS5 (h_tilde x) hz_T]
          · linarith [hS5 (K₀.pos v) hv_T]
      exact ⟨τ, hτ, hPτ, hz_tri, hz_gt⟩
    have hBwdCen : ∀ τ ∈ S₀, P_col τ →
        let z_c := (1 / 3 : ℝ) • K₀.pos τ.1 + (1 / 3 : ℝ) • K₀.pos τ.2.1 + (1 / 3 : ℝ) • K₀.pos τ.2.2
        z_c ∈ C_σ ∧ z_c ∈ annTriSet (triOf τ) := by
      intro τ hτ hPτ z_c
      have hzc_tri : z_c ∈ annTriSet (triOf τ) := hCenInTri (triOf τ)
      obtain ⟨_, ⟨_, t, ht, hsub_t⟩, _⟩ := hS0_simps τ hτ
      obtain ⟨hSubTet, hSubW, hSubF⟩ := hTriSub τ hτ t ht hsub_t
      obtain ⟨B, hEqB⟩ := (hCollar.2.2.2 t ht).2.1
      have hΦ_zc : Φ_step z_c 0 =
          (1 / 3 : ℝ) * (Φ_step (K₀.pos τ.1) 0 + Φ_step (K₀.pos τ.2.1) 0 + Φ_step (K₀.pos τ.2.2) 0) := by
        rw [hEqB (hSubTet hzc_tri), hAffComb3 B]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [← hEqB (hPosInTetAndW t ht τ.1 (hsub_t (by simp [dTriFinset]))).1,
            ← hEqB (hPosInTetAndW t ht τ.2.1 (hsub_t (by simp [dTriFinset]))).1,
            ← hEqB (hPosInTetAndW t ht τ.2.2 (hsub_t (by simp [dTriFinset]))).1]
        ring
      have h1 : ℓ_buf ≤ σ_end * Φ_step (K₀.pos τ.1) 0 := hPτ τ.1 (by simp [dTriFinset])
      have h2 : ℓ_buf ≤ σ_end * Φ_step (K₀.pos τ.2.1) 0 := hPτ τ.2.1 (by simp [dTriFinset])
      have h3 : ℓ_buf ≤ σ_end * Φ_step (K₀.pos τ.2.2) 0 := hPτ τ.2.2 (by simp [dTriFinset])
      have hzc_gt : ℓ_buf < σ_end * Φ_step z_c 0 := by
        by_contra hnot_gt
        push_neg at hnot_gt
        rw [hΦ_zc] at hnot_gt
        have heq1 : σ_end * Φ_step (K₀.pos τ.1) 0 = ℓ_buf := by linarith
        have heq2 : σ_end * Φ_step (K₀.pos τ.2.1) 0 = ℓ_buf := by linarith
        have heq3 : σ_end * Φ_step (K₀.pos τ.2.2) 0 = ℓ_buf := by linarith
        have hσ_abs : ℓ_buf ≤ |σ_end * ℓ_buf| := by
          rcases hσ_end with rfl | rfl <;> simp [abs_of_pos hℓbuf_pos]
        refine hNoFlatSlice τ hτ (σ_end * ℓ_buf) hσ_abs (fun v hv => ?_)
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> (rcases hσ_end with rfl | rfl <;> linarith)
      have hzc_W : z_c ∈ W_core := hSubW hzc_tri
      have hzc_le2 : σ_end * Φ_step z_c 0 ≤ ℓ₂ := by
        have habs := hW_le2 z_c hzc_W
        rcases hσ_end with rfl | rfl
        · linarith [le_abs_self (Φ_step z_c 0)]
        · linarith [neg_le_abs (Φ_step z_c 0)]
      have hzc_abs_ge : ℓ_buf ≤ |Φ_step z_c 0| := by
        rcases hσ_end with rfl | rfl
        · linarith [le_abs_self (Φ_step z_c 0)]
        · linarith [neg_le_abs (Φ_step z_c 0)]
      obtain ⟨hht_zc, hFiff_zc⟩ := hCollar.1 z_c hzc_W hzc_abs_ge
      have hr0_zc : ρ_step z_c = r₀ := hFiff_zc.mp (hSubF hzc_tri)
      exact ⟨⟨Φ_step z_c, ⟨hzc_gt, hzc_le2, hr0_zc⟩, hht_zc⟩, hzc_tri⟩
    let Idx_pos : Set (Fin K₀.n × Fin K₀.n × Fin K₀.n) := {τ | τ ∈ S₀ ∧ P_col τ ∧ χ τ = 1}
    let Idx_neg : Set (Fin K₀.n × Fin K₀.n × Fin K₀.n) := {τ | τ ∈ S₀ ∧ P_col τ ∧ χ τ = -1}
    let A_pos : Set R3 := ⋃ τ ∈ Idx_pos, annTriSet (triOf τ)
    let A_neg : Set R3 := ⋃ τ ∈ Idx_neg, annTriSet (triOf τ)
    have hClosedTri : ∀ Δ : AnnTri3, IsClosed (annTriSet Δ) :=
      fun Δ => (Set.Finite.isCompact_convexHull ℝ (by simp)).isClosed
    have hClosed_pos : IsClosed A_pos :=
      ((List.finite_toSet S₀).subset (fun _ h => h.1)).isClosed_biUnion
        (fun τ _ => hClosedTri (triOf τ))
    have hClosed_neg : IsClosed A_neg :=
      ((List.finite_toSet S₀).subset (fun _ h => h.1)).isClosed_biUnion
        (fun τ _ => hClosedTri (triOf τ))
    have hCov_C : C_σ ⊆ A_pos ∪ A_neg := by
      intro z hz
      obtain ⟨τ, hτ, hPτ, hz_tri, _⟩ := hFwdCover z hz
      rcases hChi_val τ hτ hPτ with h1 | h_1
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨τ, ⟨hτ, hPτ, h1⟩, hz_tri⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨τ, ⟨hτ, hPτ, h_1⟩, hz_tri⟩)
    have hDisj_C : ¬ (C_σ ∩ (A_pos ∩ A_neg)).Nonempty := by
      rintro ⟨z, hz_C, hz_pos, hz_neg⟩
      obtain ⟨_, _, _, _, hz_gt⟩ := hFwdCover z hz_C
      rcases Set.mem_iUnion₂.mp hz_pos with ⟨τ₁, ⟨hτ₁, hP₁, hχ₁⟩, hz_tri₁⟩
      rcases Set.mem_iUnion₂.mp hz_neg with ⟨τ₂, ⟨hτ₂, hP₂, hχ₂⟩, hz_tri₂⟩
      have hInterEq := hOri_S0.2.2.2.1 (triOf τ₁) (List.mem_map_of_mem hτ₁)
        (triOf τ₂) (List.mem_map_of_mem hτ₂)
      have hz_conv : z ∈ convexHull ℝ
          (({K₀.pos τ₁.1, K₀.pos τ₁.2.1, K₀.pos τ₁.2.2} : Set R3) ∩
           ({K₀.pos τ₂.1, K₀.pos τ₂.2.1, K₀.pos τ₂.2.2} : Set R3)) := by
        rw [← hInterEq]; exact ⟨hz_tri₁, hz_tri₂⟩
      obtain ⟨_, ⟨_, t₁, ht₁, hsub₁⟩, _⟩ := hS0_simps τ₁ hτ₁
      obtain ⟨_, ⟨_, t₂, ht₂, hsub₂⟩, _⟩ := hS0_simps τ₂ hτ₂
      obtain ⟨hSubTet₁, _, _⟩ := hTriSub τ₁ hτ₁ t₁ ht₁ hsub₁
      obtain ⟨B₁, hEqB₁⟩ := (hCollar.2.2.2 t₁ ht₁).2.1
      have hExShared : ∃ v ∈ dTriFinset τ₁ ∩ dTriFinset τ₂,
          ℓ_buf < σ_end * Φ_step (K₀.pos v) 0 := by
        by_contra hNotEx
        push_neg at hNotEx
        have hHalfConv : Convex ℝ {y : R3 | σ_end * B₁ y 0 ≤ ℓ_buf} := by
          intro x hx y hy a b ha hb hab
          change σ_end * (B₁ (a • x + b • y)) 0 ≤ ℓ_buf
          rw [hAffComb2 B₁ a b x y hab]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc σ_end * (a * B₁ x 0 + b * B₁ y 0)
              = a * (σ_end * B₁ x 0) + b * (σ_end * B₁ y 0) := by ring
            _ ≤ a * ℓ_buf + b * ℓ_buf :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
            _ = (a + b) * ℓ_buf := by ring
            _ = ℓ_buf := by rw [hab, one_mul]
        have hz_le : σ_end * B₁ z 0 ≤ ℓ_buf := by
          refine convexHull_min ?_ hHalfConv hz_conv
          rintro q ⟨hq₁, hq₂⟩
          have hv₁_ex : ∃ v₁ ∈ dTriFinset τ₁, q = K₀.pos v₁ := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁
            rcases hq₁ with rfl | rfl | rfl
            · exact ⟨τ₁.1, by simp [dTriFinset], rfl⟩
            · exact ⟨τ₁.2.1, by simp [dTriFinset], rfl⟩
            · exact ⟨τ₁.2.2, by simp [dTriFinset], rfl⟩
          have hv₂_ex : ∃ v₂ ∈ dTriFinset τ₂, q = K₀.pos v₂ := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₂
            rcases hq₂ with rfl | rfl | rfl
            · exact ⟨τ₂.1, by simp [dTriFinset], rfl⟩
            · exact ⟨τ₂.2.1, by simp [dTriFinset], rfl⟩
            · exact ⟨τ₂.2.2, by simp [dTriFinset], rfl⟩
          obtain ⟨v₁, hv₁, rfl⟩ := hv₁_ex
          obtain ⟨v₂, hv₂, hpos_eq⟩ := hv₂_ex
          obtain ⟨hs₁, hgm₁⟩ := hUnitInSimp (tetFinset t₁) v₁ (hsub₁ hv₁)
          obtain ⟨hs₂, hgm₂⟩ := hUnitInSimp (tetFinset t₂) v₂ (hsub₂ hv₂)
          have hb_eq : simpBarycenter K₀.n {v₁} = simpBarycenter K₀.n {v₂} :=
            hInj ⟨t₁, ht₁, hs₁⟩ ⟨t₂, ht₂, hs₂⟩ (hgm₁.trans (hpos_eq.trans hgm₂.symm))
          have hv_eq : v₁ = v₂ := by
            by_contra hne
            have hev := congrFun hb_eq v₁
            rw [hUnitVal, if_pos rfl, hUnitVal, if_neg hne] at hev
            norm_num at hev
          subst hv_eq
          have hv_inter : v₁ ∈ dTriFinset τ₁ ∩ dTriFinset τ₂ := Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
          change σ_end * B₁ (K₀.pos v₁) 0 ≤ ℓ_buf
          rw [← hEqB₁ (hPosInTetAndW t₁ ht₁ v₁ (hsub₁ hv₁)).1]
          exact hNotEx v₁ hv_inter
        rw [← hEqB₁ (hSubTet₁ hz_tri₁)] at hz_le
        linarith
      have hEqChi := hChi_coh τ₁ hτ₁ τ₂ hτ₂ hP₁ hP₂ hExShared
      linarith
    have hNotBoth : ¬ ((C_σ ∩ A_pos).Nonempty ∧ (C_σ ∩ A_neg).Nonempty) := by
      rintro ⟨hPosNe, hNegNe⟩
      exact hDisj_C (isPreconnected_closed_iff.mp hPre_C A_pos A_neg
        hClosed_pos hClosed_neg hCov_C hPosNe hNegNe)
    by_cases hNegNe : (C_σ ∩ A_neg).Nonempty
    · have hPosEmpty : ¬ (C_σ ∩ A_pos).Nonempty := fun hPosNe => hNotBoth ⟨hPosNe, hNegNe⟩
      refine ⟨-1, Or.inr rfl, fun τ hτ hPτ => ?_⟩
      rcases hChi_val τ hτ hPτ with h1 | h_1
      · obtain ⟨hzc_C, hzc_tri⟩ := hBwdCen τ hτ hPτ
        exact False.elim (hPosEmpty ⟨_, hzc_C, Set.mem_iUnion₂.mpr ⟨τ, ⟨hτ, hPτ, h1⟩, hzc_tri⟩⟩)
      · exact h_1
    · refine ⟨1, Or.inl rfl, fun τ hτ hPτ => ?_⟩
      rcases hChi_val τ hτ hPτ with h1 | h_1
      · exact h1
      · obtain ⟨hzc_C, hzc_tri⟩ := hBwdCen τ hτ hPτ
        exact False.elim (hNegNe ⟨_, hzc_C, Set.mem_iUnion₂.mpr ⟨τ, ⟨hτ, hPτ, h_1⟩, hzc_tri⟩⟩)

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5⟩


theorem proper_two_sided_surf_link_hemispheres_and_collar_signs (hWind : WindingEngineSpec)
    (hPunc : PuncturedCubeChartSpec)
    (W_core F_core : Set R3)
    (h_tilde Φ_step : R3 → R3)
    (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_buf ℓ_a ℓ₂ c_shell : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (hCont_ht : Continuous h_tilde)
    (hInj_ht : Function.Injective h_tilde)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i))
    (hr₀_pos : 0 < r₀) (hμ_pos : 0 < μ_r) (hμ_le : 2 * μ_r ≤ δ_r)
    (hc_shell_pos : 0 < c_shell) (hc_shell_lt : c_shell < r₀)
    (hℓbuf_pos : 0 < ℓ_buf) (hℓbuf_lt_a : ℓ_buf < ℓ_a) (hℓa_lt_2 : ℓ_a < ℓ₂)
    (hLoc : IsLocalCombMan3 W_core K₀)
    (hInj : Set.InjOn K₀.geomMap K₀.carrier)
    (hImg : K₀.geomMap '' K₀.carrier = W_core)
    (hBdry : K₀.geomMap '' K₀.bdryCarrier = W_core \ interior W_core)
    (hVS0_mem : ∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core)
    (hVS0_bdry : ∀ v ∈ V_S₀, K₀.pos v ∈ W_core \ interior W_core ↔ |Φ_step (K₀.pos v) 0| = ℓ₂)
    (hVS0_full : ∀ s ∈ combManSimps K₀,
      s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core)
    (hOri_S0 : IsOrientedTriSurf2 (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))))
    (hCar_S0 : annSurfCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = F_core)
    (hS0_simps : ∀ τ ∈ S₀,
      (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀)
    (hSimp3 : ∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
      (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f))
    (hW_le2 : ∀ z ∈ W_core, |Φ_step z 0| ≤ ℓ₂)
    (hS0_bdry : ∀ z ∈ annBdryCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))), |Φ_step z 0| = ℓ₂)
    (hCollar :
      let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
      (∀ z ∈ W_core, ℓ_buf ≤ |Φ_step z 0| →
        h_tilde (Φ_step z) = z ∧ (z ∈ F_core ↔ ρ_step z = r₀)) ∧
      (∀ x : R3, ℓ_buf ≤ |x 0| → |x 0| ≤ ℓ₂ → |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
        h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x) ∧
      (∀ x : R3, ℓ_buf ≤ |x 0| → |x 0| ≤ ℓ₂ → max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
        h_tilde x ∈ F_core ∧ Φ_step (h_tilde x) = x) ∧
      (∀ t ∈ K₀.tets,
        let T : Tet3 := (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)
        polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet (tetCell T))) ∧
        ((∀ y ∈ polyCellSet (tetCell T), 0 ≤ ρ_step y - r₀) ∨
         (∀ y ∈ polyCellSet (tetCell T), ρ_step y - r₀ ≤ 0)) ∧
        ((∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_buf) ∨
         (∀ y ∈ polyCellSet (tetCell T), ℓ_buf ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ ℓ_a) ∨
         (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0) ∨
         (∀ y ∈ polyCellSet (tetCell T), -ℓ_a ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ -ℓ_buf) ∨
         (∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a)))) :
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    let K₁ : CombMan3 := combSd K₀
    let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
    let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
    ∃ (sideOfSimp : Finset (Fin K₀.n) → ℝ) (ε_top ε_bot η₀ : ℝ),
      (ε_top = 1 ∨ ε_top = -1) ∧
      (ε_bot = 1 ∨ ε_bot = -1) ∧
      0 < η₀ ∧
      η₀ ≤ (1 / 16 : ℝ) * μ_r ∧
      (∀ τ ∈ S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
          t₀ ∈ K₀.tets ∧ dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn ∧
          ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
            0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                              (K₀.pos τ.2.2 - K₀.pos τ.1)) ∧
      (∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
        (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) ∧
      (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) ∧
      (∀ v ∈ V_S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        let lkTris_sgn := (K₀.tets.filter (fun t =>
          @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ {v})
        IsSimpleGraphConn (surf2Verts K₀.n lkTris_sgn) lkTris_sgn) ∧
      (∀ u ∈ Finset.univ \ V_S₁,
        let z := K₁.pos u
        ℓ_a ≤ |Φ_step z 0| → 4 * η₀ ≤ |ρ_step z - r₀| ∧
          ((u ∈ Finset.univ.filter (fun w => ((eV₁.symm w).1 ∩ V_S₀).Nonempty) ∧ ℓ_a ≤ Φ_step z 0) →
            0 < sideOfSimp (eV₁.symm u).1 * ε_top * (ρ_step z - r₀)) ∧
          ((u ∈ Finset.univ.filter (fun w => ((eV₁.symm w).1 ∩ V_S₀).Nonempty) ∧ Φ_step z 0 ≤ -ℓ_a) →
            0 < sideOfSimp (eV₁.symm u).1 * ε_bot * (ρ_step z - r₀))) :=
by
  intro ρ_step K₁ eV₁ V_S₁

  
  obtain ⟨_hPosInj, hBaryFull, hFull0, hFull1, hFull3, hTriUniq, hNotBdryTri,
    hCenBounds, hSharedEdge, hFans⟩ :=
    proper_surf_fullness_and_collar_centroid_fans W_core F_core h_tilde Φ_step p r₀ ℓ_buf ℓ_a ℓ₂
      K₀ V_S₀ S₀ hr₀_pos hℓbuf_pos hℓbuf_lt_a hℓa_lt_2 hLoc hInj hImg hBdry
      hVS0_mem hVS0_bdry hVS0_full hOri_S0 hCar_S0 hS0_simps hW_le2 hS0_bdry
      ⟨hCollar.1, fun t ht => ⟨(hCollar.2.2.2 t ht).1, (hCollar.2.2.2 t ht).2.1,
        (hCollar.2.2.2 t ht).2.2.2⟩⟩

  let IsSeed : (Fin K₀.n × Fin K₀.n × Fin K₀.n) → ℝ →
      (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Prop :=
    fun τ sgn t₀ =>
      t₀ ∈ K₀.tets ∧ dTriFinset τ ⊆ tetFinset t₀ ∧
      ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
        0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                          (K₀.pos τ.2.2 - K₀.pos τ.1)

  obtain ⟨hTetCard4, hSeedExUniq, hSeedDichot, hCyclicDet, hSpokeCoh,
    hSharedSync, hLinkReach, hMixedTetConn⟩ :=
    comb_surf_seed_tets_and_sector_coherence W_core K₀ V_S₀ S₀ hLoc hS0_simps
      hFull0 hFull1 hSimp3 hFull3 hTriUniq hNotBdryTri hSharedEdge

  let K_zh : ZHLoopMan3 0 :=
    { n := K₀.n, starPos := fun _ i => K₀.pos i, baseVert := fun _ => 0,
      tets := K₀.tets, oldBdry := K₀.oldBdry }

  obtain ⟨hRadInj, hColTetSign, hColStepInv, hColOppSeeds, hColUnif⟩ :=
    collar_opposite_seeds_and_radial_link_inj W_core F_core h_tilde Φ_step p
      r₀ ℓ_buf ℓ_a ℓ₂ c_shell K₀ V_S₀ S₀ hCont_ht hr₀_pos hc_shell_pos hc_shell_lt
      hℓbuf_pos hℓbuf_lt_a hℓa_lt_2 hLoc hInj hImg hVS0_mem hOri_S0 hCar_S0
      hS0_simps hW_le2 hCollar

  
  have hTetSetInj : ∀ t_a ∈ K₀.tets, ∀ t_b ∈ K₀.tets,
      tetFinset t_a = tetFinset t_b → t_a = t_b := by
    intro t_a hta t_b htb heq_set
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hta
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htb
    have hi_map : i < (K₀.tets.map tetFinset).length := by simpa using hi
    have hj_map : j < (K₀.tets.map tetFinset).length := by simpa using hj
    have hget_eq : (K₀.tets.map tetFinset)[i]'hi_map = (K₀.tets.map tetFinset)[j]'hj_map := by
      simpa using heq_set
    have hij : i = j := (List.Nodup.getElem_inj_iff hLoc.2.1).mp hget_eq
    subst hij
    rfl

  have hPosInW : ∀ v : Fin K₀.n, K₀.pos v ∈ W_core := by
    intro v
    obtain ⟨t, ht, hv_t⟩ := hLoc.2.2.1 v
    have hw_car : Pi.single v (1 : ℝ) ∈ K₀.carrier := by
      refine ⟨t, ht, fun i => ?_, by simp, fun i hi => ?_⟩
      · by_cases h : i = v <;> simp [h]
      · have hne : i ≠ v := fun h => hi (h ▸ hv_t)
        simp [hne]
    have hgm : K₀.geomMap (Pi.single v (1 : ℝ)) = K₀.pos v := by
      simp [CombMan3.geomMap, Pi.single_apply]
    rw [← hgm, ← hImg]
    exact ⟨Pi.single v (1 : ℝ), hw_car, rfl⟩

  have hPosInTet : ∀ t ∈ K₀.tets, ∀ x ∈ tetFinset t,
      K₀.pos x ∈ polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) := by
    intro t ht x hx
    rw [(hCollar.2.2.2 t ht).1]
    apply subset_convexHull
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp

  have hStepSymm : ∀ {v x y},
      NonDiskDualStep K₀ V_S₀ v x y → NonDiskDualStep K₀ V_S₀ v y x := by
    rintro v x y ⟨hx, hy, hvx, hvy, hc, hnot⟩
    rw [Finset.inter_comm] at hc hnot
    exact ⟨hy, hx, hvy, hvx, hc, hnot⟩

  have hPathSymm : ∀ {v a b},
      Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) a b →
      Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) b a := by
    intro v a b hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hStepSymm hstep)).trans ih

  have hEvenCycleSet : ∀ {x y z : Fin K₀.n} {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n},
      zhEvenCycle3 x y z τ.1 τ.2.1 τ.2.2 = true → dTriFinset τ = {x, y, z} := by
    intro x y z τ hcyc
    rcases decide_eq_true_eq.mp hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [dTriFinset, h1, h2, h3]
    · ext w; simp only [dTriFinset, h1, h2, h3, Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext w; simp only [dTriFinset, h1, h2, h3, Finset.mem_insert, Finset.mem_singleton]; tauto

  have hSeedFourth : ∀ {τ sgn t_s}, τ ∈ S₀ → IsSeed τ sgn t_s →
      ∃ w : Fin K₀.n,
        tetFinset t_s \ dTriFinset τ = {w} ∧
        w ∈ tetFinset t_s \ V_S₀ ∧
        0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                          (K₀.pos τ.2.2 - K₀.pos τ.1) := by
    intro τ sgn t_s hτ ht_s
    have hc3 : (dTriFinset τ).card = 3 := (hS0_simps τ hτ).1
    have hc4 : (tetFinset t_s).card = 4 := hTetCard4 t_s ht_s.1
    have hc_sd : (tetFinset t_s \ dTriFinset τ).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card ht_s.2.1
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_sd
    have hw_mem : w ∈ tetFinset t_s \ dTriFinset τ := by rw [hw_eq]; simp
    obtain ⟨hw_notVS, hdet⟩ := ht_s.2.2 w hw_mem
    exact ⟨w, hw_eq, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw_mem).1, hw_notVS⟩, hdet⟩

  
  have hAllSeedsConn : ∀ v ∈ V_S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, v ∈ dTriFinset τ₁ → v ∈ dTriFinset τ₂ →
      ∀ t₁ t₂, IsSeed τ₁ sgn t₁ → IsSeed τ₂ sgn t₂ →
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t₁ t₂ := by
    intro v hv sgn hsgn
    obtain ⟨zs, _hzs_nodup, hv_not_zs, hzs_VS0, hzs_len2, hzs_consec, hzs_cover, _⟩ :=
      hFans v hv
    let τ_at : ∀ (k : ℕ), k + 1 < zs.length → Fin K₀.n × Fin K₀.n × Fin K₀.n :=
      fun k hk => (hzs_consec k hk).choose
    have hτ_at_mem : ∀ (k : ℕ) (hk : k + 1 < zs.length), τ_at k hk ∈ S₀ :=
      fun k hk => (hzs_consec k hk).choose_spec.1
    have hτ_at_set : ∀ (k : ℕ) (hk : k + 1 < zs.length),
        dTriFinset (τ_at k hk) = {v, zs[k]'(by omega), zs[k + 1]'hk} :=
      fun k hk => hEvenCycleSet (hzs_consec k hk).choose_spec.2
    let seedAt : ∀ (k : ℕ), k + 1 < zs.length →
        Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n :=
      fun k hk => (hSeedExUniq (τ_at k hk) (hτ_at_mem k hk) sgn hsgn).choose
    have hSeedAt : ∀ (k : ℕ) (hk : k + 1 < zs.length), IsSeed (τ_at k hk) sgn (seedAt k hk) :=
      fun k hk => (hSeedExUniq (τ_at k hk) (hτ_at_mem k hk) sgn hsgn).choose_spec.1
    have hBase0 : 0 + 1 < zs.length := by omega
    have hConnAt : ∀ (k : ℕ) (hk : k + 1 < zs.length),
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) (seedAt 0 hBase0) (seedAt k hk) := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk1
        have hk0 : k + 1 < zs.length := by omega
        have hprev := ih hk0
        let z_m : Fin K₀.n := zs[k + 1]'hk0
        have hzm_VS0 : z_m ∈ V_S₀ := hzs_VS0 z_m (List.getElem_mem hk0)
        have hv_ne_zm : v ≠ z_m := fun h => hv_not_zs (h ▸ List.getElem_mem hk0)
        have hsub0 : ({v, z_m} : Finset (Fin K₀.n)) ⊆ dTriFinset (τ_at k hk0) := by
          rw [hτ_at_set k hk0]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        have hsub1 : ({v, z_m} : Finset (Fin K₀.n)) ⊆ dTriFinset (τ_at (k + 1) hk1) := by
          rw [hτ_at_set (k + 1) hk1]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        have hstep := hSpokeCoh (τ_at k hk0) (hτ_at_mem k hk0)
          (τ_at (k + 1) hk1) (hτ_at_mem (k + 1) hk1)
          v hv z_m hzm_VS0 hv_ne_zm hsub0 hsub1 sgn hsgn
          (seedAt k hk0) (seedAt (k + 1) hk1) (hSeedAt k hk0) (hSeedAt (k + 1) hk1)
        exact hprev.trans hstep
    have hConnFromBase : ∀ τ ∈ S₀, v ∈ dTriFinset τ → ∀ t, IsSeed τ sgn t →
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) (seedAt 0 hBase0) t := by
      intro τ hτ hv_τ t ht
      rcases hzs_cover τ hτ hv_τ with ⟨k, hk, hcyc⟩ | ⟨h3, hcyc_wrap⟩
      · have hd_eq : dTriFinset τ = dTriFinset (τ_at k hk) :=
          (hEvenCycleSet hcyc).trans (hτ_at_set k hk).symm
        have hτ_eq : τ = τ_at k hk := hTriUniq τ hτ (τ_at k hk) (hτ_at_mem k hk) hd_eq
        subst hτ_eq
        have ht_eq : t = seedAt k hk :=
          (hSeedExUniq (τ_at k hk) (hτ_at_mem k hk) sgn hsgn).unique ht (hSeedAt k hk)
        rw [ht_eq]
        exact hConnAt k hk
      · let z₀ : Fin K₀.n := zs[0]'(by omega)
        have hz₀_VS0 : z₀ ∈ V_S₀ := hzs_VS0 z₀ (List.getElem_mem (by omega))
        have hv_ne_z₀ : v ≠ z₀ := fun h => hv_not_zs (h ▸ List.getElem_mem (by omega))
        have hsub_base : ({v, z₀} : Finset (Fin K₀.n)) ⊆ dTriFinset (τ_at 0 hBase0) := by
          rw [hτ_at_set 0 hBase0]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        have hsub_wrap : ({v, z₀} : Finset (Fin K₀.n)) ⊆ dTriFinset τ := by
          rw [hEvenCycleSet hcyc_wrap]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        exact hSpokeCoh (τ_at 0 hBase0) (hτ_at_mem 0 hBase0) τ hτ v hv z₀ hz₀_VS0 hv_ne_z₀
          hsub_base hsub_wrap sgn hsgn (seedAt 0 hBase0) t (hSeedAt 0 hBase0) ht
    intro τ₁ hτ₁ τ₂ hτ₂ hv₁ hv₂ t₁ t₂ ht₁ ht₂
    exact (hPathSymm (hConnFromBase τ₁ hτ₁ hv₁ t₁ ht₁)).trans (hConnFromBase τ₂ hτ₂ hv₂ t₂ ht₂)

  
  have hSep : ∀ v ∈ V_S₀, ∀ τ₀ ∈ S₀, v ∈ dTriFinset τ₀ →
      ∀ t_p t_n, IsSeed τ₀ 1 t_p → IsSeed τ₀ (-1) t_n →
        ¬ Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_p t_n := by
    intro v hv τ₀ hτ₀ hv_τ₀ t_p t_n ht_p ht_n hPath
    rcases lt_or_eq_of_le (hW_le2 (K₀.pos v) (hPosInW v)) with hv_lt2 | hv_eq2
    · 
      let u : Fin K₀.n := v
      have hu : u ∈ V_S₀ := hv
      obtain ⟨L_loop, hLoopNodup, hu_not_loop, hLoopVS0, _, _, _, hIntFan⟩ := hFans u hu
      obtain ⟨hLen3, hLoopCyc⟩ := hIntFan hv_lt2
      set z₀ : Fin K₀.n := L_loop[0]'(by omega)
      set z₁ : Fin K₀.n := L_loop[1]'(by omega)
      set P_u : R3 := K_zh.starPos u u
      have hz₀_D : z₀ ∈ V_S₀ := hLoopVS0 z₀ (List.getElem_mem (by omega))
      have hz₁_D : z₁ ∈ V_S₀ := hLoopVS0 z₁ (List.getElem_mem (by omega))
      have hz₀₁_ne : z₀ ≠ z₁ := by
        intro heq
        have hidx : (0 : ℕ) = 1 := (List.Nodup.getElem_inj_iff hLoopNodup).mp heq
        omega
      have hu_ne_z₀ : u ≠ z₀ := fun h => hu_not_loop (h ▸ List.getElem_mem (by omega))
      have hu_ne_z₁ : u ≠ z₁ := fun h => hu_not_loop (h ▸ List.getElem_mem (by omega))

      obtain ⟨τ_a, hτ_a, hcyc_a_raw⟩ := hLoopCyc ⟨0, by omega⟩
      have hmod01 : (0 + 1) % L_loop.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hcyc_a : zhEvenCycle3 u z₀ z₁ τ_a.1 τ_a.2.1 τ_a.2.2 = true := by
        simpa only [hmod01] using hcyc_a_raw
      have hdTri_a : dTriFinset τ_a = {u, z₀, z₁} := hEvenCycleSet hcyc_a
      have hu_τ_a : u ∈ dTriFinset τ_a := by rw [hdTri_a]; simp

      
      obtain ⟨t_pos_W, ht_pos_W, _⟩ := hSeedExUniq τ_a hτ_a (-1) (Or.inr rfl)
      obtain ⟨t_neg_W, ht_neg_W, h_neg_W_uniq⟩ := hSeedExUniq τ_a hτ_a 1 (Or.inl rfl)
      obtain ⟨b_pos, hb_pos_eq, hb_pos_sd, hdet_bpos_raw⟩ := hSeedFourth hτ_a ht_pos_W
      obtain ⟨b_neg, hb_neg_eq, hb_neg_sd, hdet_bneg_raw⟩ := hSeedFourth hτ_a ht_neg_W
      have hb_pos_notD : b_pos ∉ V_S₀ := (Finset.mem_sdiff.mp hb_pos_sd).2
      have hb_neg_notD : b_neg ∉ V_S₀ := (Finset.mem_sdiff.mp hb_neg_sd).2

      have hdet_pos :
          0 < det3Vec (K_zh.starPos u z₀ - P_u) (K_zh.starPos u z₁ - P_u)
                (K_zh.starPos u b_pos - P_u) := by
        have hsh := hCyclicDet τ_a u z₀ z₁ b_pos hcyc_a
        change 0 < det3Vec (K₀.pos z₀ - K₀.pos u) (K₀.pos z₁ - K₀.pos u)
          (K₀.pos b_pos - K₀.pos u)
        linarith
      have hdet_neg :
          det3Vec (K_zh.starPos u z₀ - P_u) (K_zh.starPos u z₁ - P_u)
            (K_zh.starPos u b_neg - P_u) < 0 := by
        have hsh := hCyclicDet τ_a u z₀ z₁ b_neg hcyc_a
        change det3Vec (K₀.pos z₀ - K₀.pos u) (K₀.pos z₁ - K₀.pos u)
          (K₀.pos b_neg - K₀.pos u) < 0
        linarith

      have htet_pos : tetFinset t_pos_W = {u, z₀, z₁, b_pos} := by
        have hunion : (tetFinset t_pos_W \ dTriFinset τ_a) ∪ dTriFinset τ_a = tetFinset t_pos_W :=
          Finset.sdiff_union_of_subset ht_pos_W.2.1
        rw [← hunion, hb_pos_eq, hdTri_a]
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
      have htet_neg : tetFinset t_neg_W = {u, z₀, z₁, b_neg} := by
        have hunion : (tetFinset t_neg_W \ dTriFinset τ_a) ∪ dTriFinset τ_a = tetFinset t_neg_W :=
          Finset.sdiff_union_of_subset ht_neg_W.2.1
        rw [← hunion, hb_neg_eq, hdTri_a]
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
      have hu_ne_bp : u ≠ b_pos := fun h => hb_pos_notD (h ▸ hu)
      have hu_ne_bn : u ≠ b_neg := fun h => hb_neg_notD (h ▸ hu)
      have hsdiff_pos : tetFinset t_pos_W \ {u} = {z₀, z₁, b_pos} := by
        rw [htet_pos]; ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hxu⟩
          · exact absurd rfl hxu
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hu_ne_z₀.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu_ne_z₁.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu_ne_bp.symm⟩
      have hsdiff_neg : tetFinset t_neg_W \ {u} = {z₀, z₁, b_neg} := by
        rw [htet_neg]; ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hxu⟩
          · exact absurd rfl hxu
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hu_ne_z₀.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu_ne_z₁.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu_ne_bn.symm⟩
      have hb_pos_ne_neg : b_pos ≠ b_neg := by
        intro heq; subst heq; linarith
      have ht_pos_ne_neg : t_pos_W ≠ t_neg_W := by
        intro heq
        have hmem : b_pos ∈ tetFinset t_neg_W := by rw [← heq, htet_pos]; simp
        rw [htet_neg] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | hbn
        · exact hb_pos_notD hu
        · exact hb_pos_notD hz₀_D
        · exact hb_pos_notD hz₁_D
        · exact hb_pos_ne_neg hbn

      have hPath_W : Relation.ReflTransGen (ZHNonDiskDualStep K_zh V_S₀ u) t_pos_W t_neg_W := by
        have hp1 := hAllSeedsConn u hu (-1) (Or.inr rfl) τ_a hτ_a τ₀ hτ₀ hu_τ_a hv_τ₀
          t_pos_W t_n ht_pos_W ht_n
        have hp2 := hPathSymm hPath
        have hp3 := hAllSeedsConn u hu 1 (Or.inl rfl) τ₀ hτ₀ τ_a hτ_a hv_τ₀ hu_τ_a
          t_p t_neg_W ht_p ht_neg_W
        exact (hp1.trans hp2).trans hp3

      obtain ⟨ρ, hρ_pos, hρ_lt, hContTheta, hInjTheta⟩ := hRadInj u
      have hLinkPosNorm : ∀ w ∈ zhvlp_linkCarrier K_zh u,
          0 < cubeNorm3 (K_zh.starGeom u w - P_u) :=
        fun w hw => lt_trans hρ_pos (hρ_lt w hw)
      have hProjBdry : ∀ z : R3, 0 < cubeNorm3 z → cubeSphereProj ρ z ∈ plCubeBdry ρ := by
        intro z hz
        have hSmul_coord : ∀ (c : ℝ) (x : R3) (k : Fin 3), (c • x) k = c * x k :=
          fun _ _ _ => rfl
        have hClosed_iff : ∀ (r : ℝ) (x : R3), x ∈ closedCube3 r ↔ cubeNorm3 x ≤ r := by
          intro r x
          change (∀ i : Fin 3, |x i| ≤ r) ↔ max (max (|x 0|) (|x 1|)) (|x 2|) ≤ r
          refine ⟨fun hx => max_le (max_le (hx 0) (hx 1)) (hx 2), fun hle i => ?_⟩
          fin_cases i
          · exact le_trans (le_max_left (|x 0|) (|x 1|)) (le_trans (le_max_left _ (|x 2|)) hle)
          · exact le_trans (le_max_right (|x 0|) (|x 1|)) (le_trans (le_max_left _ (|x 2|)) hle)
          · exact le_trans (le_max_right (max (|x 0|) (|x 1|)) (|x 2|)) hle
        have hOpen_iff : ∀ (r : ℝ) (x : R3), x ∈ openCube3 r ↔ cubeNorm3 x < r := by
          intro r x
          change (∀ i : Fin 3, |x i| < r) ↔ max (max (|x 0|) (|x 1|)) (|x 2|) < r
          refine ⟨fun hx => max_lt (max_lt (hx 0) (hx 1)) (hx 2), fun hlt i => ?_⟩
          fin_cases i
          · exact lt_of_le_of_lt (le_max_left (|x 0|) (|x 1|)) (lt_of_le_of_lt (le_max_left _ (|x 2|)) hlt)
          · exact lt_of_le_of_lt (le_max_right (|x 0|) (|x 1|)) (lt_of_le_of_lt (le_max_left _ (|x 2|)) hlt)
          · exact lt_of_le_of_lt (le_max_right (max (|x 0|) (|x 1|)) (|x 2|)) hlt
        change cubeSphereProj ρ z ∈ closedCube3 ρ ∧ cubeSphereProj ρ z ∉ openCube3 ρ
        rw [hClosed_iff, hOpen_iff, not_lt]
        have hc : 0 ≤ ρ / cubeNorm3 z := div_nonneg (le_of_lt hρ_pos) (le_of_lt hz)
        have hnorm_eq : cubeNorm3 (cubeSphereProj ρ z) = ρ := by
          dsimp only [cubeSphereProj]
          change max (max (|((ρ / cubeNorm3 z) • z) 0|) (|((ρ / cubeNorm3 z) • z) 1|))
            (|((ρ / cubeNorm3 z) • z) 2|) = ρ
          simp only [hSmul_coord, abs_mul, abs_of_nonneg hc]
          rw [← mul_max_of_nonneg (|z 0|) (|z 1|) hc, ← mul_max_of_nonneg _ (|z 2|) hc]
          change (ρ / cubeNorm3 z) * cubeNorm3 z = ρ
          exact div_mul_cancel₀ ρ (ne_of_gt hz)
        rw [hnorm_eq]
        exact ⟨le_rfl, le_rfl⟩

      have hLoopEdges : ∀ k : Fin L_loop.length, ∃ t₁ ∈ K_zh.tets, u ∈ tetFinset t₁ ∧
          ({L_loop[k.val]'k.isLt,
            L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K_zh.n)) ⊆ tetFinset t₁ \ {u} := by
        intro k
        obtain ⟨τ_k, hτ_k, hcyc_k⟩ := hLoopCyc k
        obtain ⟨t₁, ht₁, _⟩ := hSeedExUniq τ_k hτ_k 1 (Or.inl rfl)
        have hd_k : dTriFinset τ_k =
            {u, L_loop[k.val]'k.isLt,
              L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :=
          hEvenCycleSet hcyc_k
        refine ⟨t₁, ht₁.1, ht₁.2.1 (by rw [hd_k]; simp), ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_sdiff.mpr ⟨ht₁.2.1 ?_, ?_⟩
        · rw [hd_k]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · simp only [Finset.mem_singleton]
          intro hxu
          rw [hxu] at hx
          rcases hx with h0 | h1
          · rw [h0] at hu_not_loop; exact hu_not_loop (List.getElem_mem _)
          · rw [h1] at hu_not_loop; exact hu_not_loop (List.getElem_mem _)

      have hLoopSubLink : zhvlp_loopCarrier K_zh.n L_loop ⊆ zhvlp_linkCarrier K_zh u := by
        rintro w ⟨k, hw_ek⟩
        obtain ⟨t₁, ht₁, hu_t₁, hek_sub⟩ := hLoopEdges k
        exact ⟨t₁, ht₁, hu_t₁, hw_ek.1, hw_ek.2.1,
          fun i hi => hw_ek.2.2 i (fun he => hi (hek_sub he))⟩

      have hDualStepNotLoop : ∀ t₁ t₂, ZHNonDiskDualStep K_zh V_S₀ u t₁ t₂ →
          ∀ k : Fin L_loop.length,
            (tetFinset t₁ ∩ tetFinset t₂) \ {u} ≠
              ({L_loop[k.val]'k.isLt,
                L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin K_zh.n)) := by
        intro t₁ t₂ hstep k heq
        apply hstep.2.2.2.2.2
        intro x hx
        by_cases hxu : x = u
        · exact hxu ▸ hu
        · have hxsd : x ∈ (tetFinset t₁ ∩ tetFinset t₂) \ {u} :=
            Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxu⟩
          rw [heq] at hxsd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxsd
          rcases hxsd with rfl | rfl <;> exact hLoopVS0 _ (List.getElem_mem _)

      obtain ⟨hLoopSphEq, hVLoopNe, hSegPull, hSegInj, hSegAdj, hSegDisj, hFace3⟩ :=
        zh_link_loop_r3_projection_props K_zh u ρ L_loop hLen3 hρ_pos
          (hLoc.2.2.2.2.1 u) hLinkPosNorm hInjTheta hLoopNodup hu_not_loop hLoopEdges

      have hz₀_pos : z₀ ∈ tetFinset t_pos_W \ {u} := by rw [hsdiff_pos]; simp
      have hz₁_pos : z₁ ∈ tetFinset t_pos_W \ {u} := by rw [hsdiff_pos]; simp
      have hb_pos_in : b_pos ∈ tetFinset t_pos_W \ {u} := by rw [hsdiff_pos]; simp
      have hz₀_neg : z₀ ∈ tetFinset t_neg_W \ {u} := by rw [hsdiff_neg]; simp
      have hz₁_neg : z₁ ∈ tetFinset t_neg_W \ {u} := by rw [hsdiff_neg]; simp
      have hb_neg_in : b_neg ∈ tetFinset t_neg_W \ {u} := by rw [hsdiff_neg]; simp
      have hz₀_ne_bp : z₀ ≠ b_pos := fun h => hb_pos_notD (h ▸ hz₀_D)
      have hz₁_ne_bp : z₁ ≠ b_pos := fun h => hb_pos_notD (h ▸ hz₁_D)
      have hz₀_ne_bn : z₀ ≠ b_neg := fun h => hb_neg_notD (h ▸ hz₀_D)
      have hz₁_ne_bn : z₁ ≠ b_neg := fun h => hb_neg_notD (h ▸ hz₁_D)

      let V_loop : List R3 := L_loop.map (fun z => K_zh.starPos u z - P_u)
      have hVLen3 : 3 ≤ V_loop.length := by simpa [V_loop] using hLen3
      let segAt := fun k : Fin V_loop.length =>
        segment ℝ (V_loop[k.val]'k.isLt)
          (V_loop[(k.val + 1) % V_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      let A₀ : R3 := V_loop[0]'(by omega)
      let B₀ : R3 := V_loop[1]'(by omega)
      let V_pos : R3 := K_zh.starPos u b_pos - P_u
      let V_neg : R3 := K_zh.starPos u b_neg - P_u
      have hV0_eq : V_loop[0]'(by omega) = K_zh.starPos u z₀ - P_u := by simp [V_loop, z₀]
      have hV1_eq : V_loop[1]'(by omega) = K_zh.starPos u z₁ - P_u := by simp [V_loop, z₁]
      have hA₀_eq : A₀ = K_zh.starPos u z₀ - P_u := hV0_eq
      have hB₀_eq : B₀ = K_zh.starPos u z₁ - P_u := hV1_eq

      have hNormGtNeg : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          ρ < cubeNorm3 (α₀ • (K_zh.starPos u z₀ - P_u) + α₁ • (K_zh.starPos u z₁ - P_u) +
            α₂ • V_neg) := by
        intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        have hf := hFace3 t_neg_W z₀ z₁ b_neg ht_neg_W.1 (ht_neg_W.2.1 hu_τ_a)
          hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        have hw_lk : α₀ • simpBarycenter K_zh.n {z₀} + α₁ • simpBarycenter K_zh.n {z₁} +
            α₂ • simpBarycenter K_zh.n {b_neg} ∈ zhvlp_linkCarrier K_zh u :=
          ⟨t_neg_W, ht_neg_W.1, ht_neg_W.2.1 hu_τ_a, hf.1⟩
        have hgt := hρ_lt _ hw_lk
        rwa [hf.2.1] at hgt

      obtain ⟨q_c, i₀, σ₀, η, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hPatchSurj, hCollarAvoid⟩ :=
        zh_tie_broken_seed_puncture_and_collar_3d ρ
          (K_zh.starPos u z₀ - P_u) (K_zh.starPos u z₁ - P_u) V_neg
          hρ_pos (ne_of_lt hdet_neg) hNormGtNeg

      let S_dom : Set R3 := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η

      have hOtherTetsInSdom : ∀ t₁ ∈ K_zh.tets, u ∈ tetFinset t₁ →
          (true = false ∨ t₁ ≠ t_neg_W) →
          ∀ w ∈ simplexCarrier K_zh.n (tetFinset t₁ \ {u}), zhvlp_theta K_zh u ρ w ∈ S_dom := by
        intro t₁ ht₁ hu_t₁ hcond w hw
        have hne : t₁ ≠ t_neg_W := by
          rcases hcond with hF | hne
          · cases hF
          · exact hne
        have hw_lk : w ∈ zhvlp_linkCarrier K_zh u := ⟨t₁, ht₁, hu_t₁, hw⟩
        refine ⟨hProjBdry _ (hLinkPosNorm w hw_lk), ?_⟩
        intro hInPatch
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hProjEq⟩ := hPatchSurj _ hInPatch
        have hf_μ := hFace3 t_neg_W z₀ z₁ b_neg ht_neg_W.1 (ht_neg_W.2.1 hu_τ_a)
          hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn
          μ₀ μ₁ μ₂ (by linarith) (by linarith) (by linarith) hμ_sum
        let w_μ : Fin K_zh.n → ℝ := μ₀ • simpBarycenter K_zh.n {z₀} +
          μ₁ • simpBarycenter K_zh.n {z₁} + μ₂ • simpBarycenter K_zh.n {b_neg}
        have hw_μ_lk : w_μ ∈ zhvlp_linkCarrier K_zh u :=
          ⟨t_neg_W, ht_neg_W.1, ht_neg_W.2.1 hu_τ_a, hf_μ.1⟩
        have hθ_eq : zhvlp_theta K_zh u ρ w_μ = zhvlp_theta K_zh u ρ w :=
          hf_μ.2.2.2.1.symm.trans hProjEq
        have hw_eq_μ : w_μ = w := hInjTheta hw_μ_lk hw_lk hθ_eq
        have hw_z₀ : 0 < w z₀ := by
          rw [← hw_eq_μ]
          simp only [w_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
            Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
            ↓reduceIte, hz₀₁_ne, hz₀_ne_bn]
          linarith
        have hw_z₁ : 0 < w z₁ := by
          rw [← hw_eq_μ]
          simp only [w_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
            Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
            ↓reduceIte, hz₀₁_ne.symm, hz₁_ne_bn]
          linarith
        have hw_b : 0 < w b_neg := by
          rw [← hw_eq_μ]
          simp only [w_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
            Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
            ↓reduceIte, hz₀_ne_bn.symm, hz₁_ne_bn.symm]
          linarith
        have hz₀_t1 : z₀ ∈ tetFinset t₁ := by
          have hz₀_sd : z₀ ∈ tetFinset t₁ \ {u} := by
            by_contra hni; linarith [hw.2.2 z₀ hni]
          exact (Finset.mem_sdiff.mp hz₀_sd).1
        have hz₁_t1 : z₁ ∈ tetFinset t₁ := by
          have hz₁_sd : z₁ ∈ tetFinset t₁ \ {u} := by
            by_contra hni; linarith [hw.2.2 z₁ hni]
          exact (Finset.mem_sdiff.mp hz₁_sd).1
        have hb_t1 : b_neg ∈ tetFinset t₁ := by
          have hb_sd : b_neg ∈ tetFinset t₁ \ {u} := by
            by_contra hni; linarith [hw.2.2 b_neg hni]
          exact (Finset.mem_sdiff.mp hb_sd).1
        have hsub_neg_t1 : tetFinset t_neg_W ⊆ tetFinset t₁ := by
          rw [htet_neg]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hset_eq : tetFinset t_neg_W = tetFinset t₁ :=
          Finset.eq_of_subset_of_card_le hsub_neg_t1
            (by rw [hTetCard4 t₁ ht₁, hTetCard4 t_neg_W ht_neg_W.1])
        exact hne (hTetSetInj t₁ ht₁ t_neg_W ht_neg_W.1 hset_eq.symm)

      have hNegCollarInSdom : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
          zhvlp_theta K_zh u ρ
            (α₀ • simpBarycenter K_zh.n {z₀} + α₁ • simpBarycenter K_zh.n {z₁} +
              α₂ • simpBarycenter K_zh.n {b_neg}) ∈ S_dom := by
        intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle
        have hf := hFace3 t_neg_W z₀ z₁ b_neg ht_neg_W.1 (ht_neg_W.2.1 hu_τ_a)
          hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        have hw_lk : α₀ • simpBarycenter K_zh.n {z₀} + α₁ • simpBarycenter K_zh.n {z₁} +
            α₂ • simpBarycenter K_zh.n {b_neg} ∈ zhvlp_linkCarrier K_zh u :=
          ⟨t_neg_W, ht_neg_W.1, ht_neg_W.2.1 hu_τ_a, hf.1⟩
        refine ⟨hProjBdry _ (hLinkPosNorm _ hw_lk), ?_⟩
        rw [← hf.2.2.2.1]
        exact hCollarAvoid α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle

      have hLoopInSdom : ∀ w ∈ zhvlp_loopCarrier K_zh.n L_loop, zhvlp_theta K_zh u ρ w ∈ S_dom := by
        rintro w ⟨k, hw_ek⟩
        set e_k : Finset (Fin K_zh.n) :=
          {L_loop[k.val]'k.isLt,
            L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}
        obtain ⟨t₁, ht₁, hu_t₁, hek_sub⟩ := hLoopEdges k
        by_cases hne : t₁ ≠ t_neg_W
        · have hw_t1 : w ∈ simplexCarrier K_zh.n (tetFinset t₁ \ {u}) :=
            ⟨hw_ek.1, hw_ek.2.1, fun i hi => hw_ek.2.2 i (fun he => hi (hek_sub he))⟩
          exact hOtherTetsInSdom t₁ ht₁ hu_t₁ (Or.inr hne) w hw_t1
        · push_neg at hne
          rw [hne] at hek_sub
          have hek_D : ∀ x ∈ e_k, x ∈ V_S₀ := by
            intro x hx
            simp only [e_k, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hLoopVS0 _ (List.getElem_mem _)
          have hek_z01 : e_k ⊆ ({z₀, z₁} : Finset (Fin K_zh.n)) := by
            intro x hx
            have hx_sd : x ∈ tetFinset t_neg_W \ {u} := hek_sub hx
            rw [hsdiff_neg] at hx_sd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_sd ⊢
            rcases hx_sd with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd (hek_D x hx) hb_neg_notD
          have hw_zero_out : ∀ i : Fin K_zh.n, i ≠ z₀ → i ≠ z₁ → w i = 0 := by
            intro i hi0 hi1
            apply hw_ek.2.2 i
            intro hie
            rcases Finset.mem_insert.mp (hek_z01 hie) with rfl | h1
            · exact hi0 rfl
            · exact hi1 (Finset.mem_singleton.mp h1)
          have hw_sum : w z₀ + w z₁ + 0 = 1 := by
            have hsum_all := hw_ek.2.1
            have hsub_z : ({z₀, z₁} : Finset (Fin K_zh.n)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_eq : ∑ i : Fin K_zh.n, w i = ∑ i ∈ ({z₀, z₁} : Finset (Fin K_zh.n)), w i := by
              symm
              refine Finset.sum_subset hsub_z (fun x _ hx_not => ?_)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
              exact hw_zero_out x hx_not.1 hx_not.2
            rw [hsum_eq, Finset.sum_pair hz₀₁_ne] at hsum_all
            linarith
          have hw_decomp : w = w z₀ • simpBarycenter K_zh.n {z₀} +
              w z₁ • simpBarycenter K_zh.n {z₁} + (0 : ℝ) • simpBarycenter K_zh.n {b_neg} := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero,
              simpBarycenter, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
            by_cases hi0 : i = z₀
            · subst hi0; simp [hz₀₁_ne]
            · by_cases hi1 : i = z₁
              · subst hi1; simp [hi0]
              · simp [hi0, hi1, hw_zero_out i hi0 hi1]
          rw [hw_decomp]
          exact hNegCollarInSdom (w z₀) (w z₁) 0 (hw_ek.1 z₀) (hw_ek.1 z₁) le_rfl hw_sum
            (Or.inr (Or.inr (by norm_num)))

      have hSegSdom : ∀ k : Fin V_loop.length, ∀ v_s ∈ segAt k,
          0 < cubeNorm3 v_s ∧ cubeSphereProj ρ v_s ∈ S_dom := by
        intro k v_s hv_s
        obtain ⟨w, hw_loop, hw_geom, hw_proj⟩ := hSegPull k v_s hv_s
        refine ⟨?_, ?_⟩
        · rw [← hw_geom]
          exact hLinkPosNorm w (hLoopSubLink hw_loop)
        · rw [hw_proj]
          exact hLoopInSdom w hw_loop

      have hWedgeSdom : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 → α₂ ≤ 1 / 4 →
          (0 < cubeNorm3 (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∧
            cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∈ S_dom) ∧
          (0 < cubeNorm3 (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∧
            cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∈ S_dom) := by
        intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hα₂_le
        rw [hA₀_eq, hB₀_eq]
        have hfp := hFace3 t_pos_W z₀ z₁ b_pos ht_pos_W.1 (ht_pos_W.2.1 hu_τ_a)
          hz₀_pos hz₁_pos hb_pos_in hz₀₁_ne hz₀_ne_bp hz₁_ne_bp α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        have hfn := hFace3 t_neg_W z₀ z₁ b_neg ht_neg_W.1 (ht_neg_W.2.1 hu_τ_a)
          hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        refine ⟨⟨hfp.2.2.1, ?_⟩, ⟨hfn.2.2.1, ?_⟩⟩
        · rw [hfp.2.2.2.1]
          exact hOtherTetsInSdom t_pos_W ht_pos_W.1 (ht_pos_W.2.1 hu_τ_a)
            (Or.inr ht_pos_ne_neg) _ hfp.1
        · rw [hfn.2.2.2.1]
          exact hNegCollarInSdom α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum (Or.inr (Or.inr hα₂_le))

      have hWedgeNotLoop : ∀ α₀ α₁ α₂ : ℝ, 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 → α₂ ≤ 1 / 4 →
          cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∉
            (⋃ k : Fin V_loop.length, cubeSphereProj ρ '' segAt k) ∧
          cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∉
            (⋃ k : Fin V_loop.length, cubeSphereProj ρ '' segAt k) := by
        intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum _
        rw [hA₀_eq, hB₀_eq]
        have hfp := hFace3 t_pos_W z₀ z₁ b_pos ht_pos_W.1 (ht_pos_W.2.1 hu_τ_a)
          hz₀_pos hz₁_pos hb_pos_in hz₀₁_ne hz₀_ne_bp hz₁_ne_bp
          α₀ α₁ α₂ (le_of_lt hα₀) (le_of_lt hα₁) (le_of_lt hα₂) hsum
        have hfn := hFace3 t_neg_W z₀ z₁ b_neg ht_neg_W.1 (ht_neg_W.2.1 hu_τ_a)
          hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn
          α₀ α₁ α₂ (le_of_lt hα₀) (le_of_lt hα₁) (le_of_lt hα₂) hsum
        exact ⟨hfp.2.2.2.2 hα₀ hα₁ hα₂, hfn.2.2.2.2 hα₀ hα₁ hα₂⟩

      obtain ⟨Φ_chart, Q, s_mid, ε, hContChart, hInjChart, hQLen3, _, hQEdges,
        hs0, hs1, hε0, hε_le, hJump⟩ :=
        zh_punctured_cube_loop_subdiv_and_wray_jump hWind hPunc ρ i₀ σ₀ q_c η V_loop V_pos V_neg
          hVLen3 hρ_pos hσ₀ hqc_bdry hqc_i0 hη_pos hqc_eta hVLoopNe hSegSdom hSegInj hSegAdj hSegDisj
          (by simpa only [hV0_eq, hV1_eq] using hdet_pos)
          (by simpa only [hV0_eq, hV1_eq] using hdet_neg)
          hWedgeSdom hWedgeNotLoop

      have hQEdgesLoop : polyEdgeSet2D Q =
          Φ_chart '' (zhvlp_theta K_zh u ρ '' zhvlp_loopCarrier K_zh.n L_loop) := by
        rw [hQEdges, hLoopSphEq]

      have hIntProps : (true : Bool) = true →
          (∀ v_l ∈ L_loop, v_l ∈ V_S₀) ∧
          (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
            (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
            zhvlp_theta K_zh u ρ (α₀ • simpBarycenter K_zh.n {z₀} + α₁ • simpBarycenter K_zh.n {z₁} +
              α₂ • simpBarycenter K_zh.n {b_neg}) ∈ S_dom) :=
        fun _ => ⟨hLoopVS0, hNegCollarInSdom⟩

      have hConst := zh_link_collar_detour_and_dual_step_constancy hWind K_zh V_S₀ u ρ L_loop hLen3
        S_dom Φ_chart Q t_pos_W t_neg_W b_pos b_neg true s_mid ε
        hLoc.2.1 hTetCard4 hu hz₀_D hz₁_D hb_pos_notD hb_neg_notD hz₀₁_ne hb_pos_ne_neg
        ht_pos_W.1 htet_pos ht_neg_W.1 htet_neg hρ_pos hContTheta hInjTheta hLoopSubLink hLoopInSdom
        hContChart hInjChart hQLen3 hQEdgesLoop hDualStepNotLoop hOtherTetsInSdom hIntProps
        hs0 hs1 hε0 hε_le hPath_W

      dsimp only at hJump
      rw [hV0_eq, hV1_eq] at hJump
      change wRay Q (Φ_chart (cubeSphereProj ρ
          ((1 - ε) • ((1 - s_mid) • (K_zh.starPos u z₀ - P_u) + s_mid • (K_zh.starPos u z₁ - P_u)) +
            ε • V_pos))) =
        wRay Q (Φ_chart (cubeSphereProj ρ
          ((1 - ε) • ((1 - s_mid) • (K_zh.starPos u z₀ - P_u) + s_mid • (K_zh.starPos u z₁ - P_u)) +
            ε • V_neg))) at hConst
      omega

    · 
      have hv_gt_buf : ℓ_buf < |Φ_step (K₀.pos v) 0| := by linarith
      obtain ⟨hcen_gt, hcen_lt⟩ := hCenBounds τ₀ hτ₀ ⟨v, hv_τ₀, hv_gt_buf⟩
      have hTwoTets : ∀ t ∈ K₀.tets, dTriFinset τ₀ ⊆ tetFinset t ↔ t = t_p ∨ t = t_n := by
        intro t ht
        constructor
        · intro hsub
          rcases hSeedDichot τ₀ hτ₀ t ht hsub with hp | hn
          · exact Or.inl ((hSeedExUniq τ₀ hτ₀ 1 (Or.inl rfl)).unique hp ht_p)
          · exact Or.inr ((hSeedExUniq τ₀ hτ₀ (-1) (Or.inr rfl)).unique hn ht_n)
        · rintro (rfl | rfl)
          · exact ht_p.2.1
          · exact ht_n.2.1
      obtain ⟨w_p, _, hwp_sd, _⟩ := hSeedFourth hτ₀ ht_p
      obtain ⟨w_n, _, hwn_sd, _⟩ := hSeedFourth hτ₀ ht_n
      have hOpp := hColOppSeeds τ₀ hτ₀ t_p ht_p.1 t_n ht_n.1 hTwoTets hcen_gt hcen_lt
        w_p hwp_sd w_n hwn_sd
      have hSame := hColStepInv v hv hv_gt_buf t_p ht_p.1 (ht_p.2.1 hv_τ₀) t_n hPath
        w_p hwp_sd w_n hwn_sd
      linarith

  
  let ReachSeed : ℝ → Fin K₀.n → (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Prop :=
    fun sgn v t =>
      ∃ τ ∈ S₀, v ∈ dTriFinset τ ∧ ∃ t_s, IsSeed τ sgn t_s ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_s t

  have hReachDisj : ∀ v ∈ V_S₀, ∀ t, ReachSeed 1 v t → ReachSeed (-1) v t → False := by
    rintro v hv t ⟨τ₁, hτ₁, hv₁, t_s1, hs1, hp1⟩ ⟨τ₂, hτ₂, hv₂, t_s2, hs2, hp2⟩
    obtain ⟨t_n1, hs_n1, _⟩ := hSeedExUniq τ₁ hτ₁ (-1) (Or.inr rfl)
    have hp_conn := hAllSeedsConn v hv (-1) (Or.inr rfl) τ₂ hτ₂ τ₁ hτ₁ hv₂ hv₁ t_s2 t_n1 hs2 hs_n1
    exact hSep v hv τ₁ hτ₁ hv₁ t_s1 t_n1 hs1 hs_n1 ((hp1.trans (hPathSymm hp2)).trans hp_conn)

  have hReachDichot : ∀ v ∈ V_S₀, ∀ t ∈ K₀.tets, v ∈ tetFinset t →
      ReachSeed 1 v t ∨ ReachSeed (-1) v t := by
    intro v hv t ht hv_t
    obtain ⟨τ, hτ, hv_τ, sgn, hsgn, t_s, hs, hp⟩ := hLinkReach v hv t ht hv_t
    rcases hsgn with rfl | rfl
    · exact Or.inl ⟨τ, hτ, hv_τ, t_s, hs, hp⟩
    · exact Or.inr ⟨τ, hτ, hv_τ, t_s, hs, hp⟩

  have hReachVertIndep : ∀ t ∈ K₀.tets, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀,
      u ∈ tetFinset t → v ∈ tetFinset t →
      ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ReachSeed sgn u t → ReachSeed sgn v t := by
    intro t ht u hu v hv hu_t hv_t sgn hsgn hRu
    by_cases huv : u = v
    · subst huv; exact hRu
    · obtain ⟨τ_s, hτ_s, sgn_s, hsgn_s, t_seed, hsub_uv, hseed_s, hpu, hpv⟩ :=
        hSharedSync t ht u hu v hv huv hu_t hv_t
      have hu_τs : u ∈ dTriFinset τ_s := hsub_uv (by simp)
      have hv_τs : v ∈ dTriFinset τ_s := hsub_uv (by simp)
      have hRu_s : ReachSeed sgn_s u t := ⟨τ_s, hτ_s, hu_τs, t_seed, hseed_s, hpu⟩
      have hRv_s : ReachSeed sgn_s v t := ⟨τ_s, hτ_s, hv_τs, t_seed, hseed_s, hpv⟩
      rcases hsgn with rfl | rfl <;> rcases hsgn_s with rfl | rfl
      · exact hRv_s
      · exact False.elim (hReachDisj u hu t hRu hRu_s)
      · exact False.elim (hReachDisj u hu t hRu_s hRu)
      · exact hRv_s

  have hReachSimpIndep : ∀ s : Finset (Fin K₀.n), ¬ (s ⊆ V_S₀) →
      ∀ u₁ ∈ s ∩ V_S₀, ∀ u₂ ∈ s ∩ V_S₀,
      ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, s ⊆ tetFinset t₁ → s ⊆ tetFinset t₂ →
      ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ReachSeed sgn u₁ t₁ → ReachSeed sgn u₂ t₂ := by
    intro s hnot u₁ hu₁ u₂ hu₂ t₁ ht₁ t₂ ht₂ hs_t₁ hs_t₂ sgn hsgn ⟨τ, hτ, hu₁_τ, t_s, hs_seed, hp₁⟩
    have hp_t₁₂ := hMixedTetConn s u₁ hu₁ hnot t₁ ht₁ t₂ ht₂ hs_t₁ hs_t₂
    have hRu₁_t₂ : ReachSeed sgn u₁ t₂ := ⟨τ, hτ, hu₁_τ, t_s, hs_seed, hp₁.trans hp_t₁₂⟩
    exact hReachVertIndep t₂ ht₂
      u₁ (Finset.mem_inter.mp hu₁).2 u₂ (Finset.mem_inter.mp hu₂).2
      (hs_t₂ (Finset.mem_inter.mp hu₁).1) (hs_t₂ (Finset.mem_inter.mp hu₂).1) sgn hsgn hRu₁_t₂

  let IsMixed : Finset (Fin K₀.n) → Prop :=
    fun s => s ∈ combManSimps K₀ ∧ (s ∩ V_S₀).Nonempty ∧ ¬ (s ⊆ V_S₀)

  let sideOfSimp : Finset (Fin K₀.n) → ℝ := fun s =>
    @ite ℝ (IsMixed s) (Classical.propDecidable _)
      (@ite ℝ (∃ v ∈ s ∩ V_S₀, ∃ t ∈ K₀.tets, s ⊆ tetFinset t ∧ ReachSeed 1 v t)
        (Classical.propDecidable _) 1 (-1))
      0

  have hSideIff : ∀ s ∈ combManSimps K₀, ∀ v ∈ s ∩ V_S₀, ¬ (s ⊆ V_S₀) →
      ∀ t ∈ K₀.tets, s ⊆ tetFinset t →
      ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        (sideOfSimp s = sgn ↔ ReachSeed sgn v t) := by
    intro s hs_mem v hv_in hnot t ht hs_t sgn hsgn
    have hMix : IsMixed s := ⟨hs_mem, ⟨v, hv_in⟩, hnot⟩
    have hExIff :
        (∃ v' ∈ s ∩ V_S₀, ∃ t' ∈ K₀.tets, s ⊆ tetFinset t' ∧ ReachSeed 1 v' t') ↔
          ReachSeed 1 v t := by
      constructor
      · rintro ⟨v', hv', t', ht', hs_t', hR'⟩
        exact hReachSimpIndep s hnot v' hv' v hv_in t' ht' t ht hs_t' hs_t 1 (Or.inl rfl) hR'
      · intro hR
        exact ⟨v, hv_in, t, ht, hs_t, hR⟩
    have hv_VS0 : v ∈ V_S₀ := (Finset.mem_inter.mp hv_in).2
    have hv_t : v ∈ tetFinset t := hs_t (Finset.mem_inter.mp hv_in).1
    dsimp only [sideOfSimp]
    rw [if_pos hMix]
    rcases hsgn with rfl | rfl
    · split_ifs with hEx
      · exact ⟨fun _ => hExIff.mp hEx, fun _ => rfl⟩
      · exact ⟨fun h => by norm_num at h, fun hR => False.elim (hEx (hExIff.mpr hR))⟩
    · split_ifs with hEx
      · exact ⟨fun h => by norm_num at h,
          fun hRn => False.elim (hReachDisj v hv_VS0 t (hExIff.mp hEx) hRn)⟩
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases hReachDichot v hv_VS0 t ht hv_t with hRp | hRn
        · exact False.elim (hEx (hExIff.mpr hRp))
        · exact hRn

  have hTetInSimps : ∀ t ∈ K₀.tets, tetFinset t ∈ combManSimps K₀ := by
    intro t ht
    have hne : (tetFinset t).Nonempty := by
      rw [← Finset.card_pos, hTetCard4 t ht]; omega
    exact Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
      Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hne,
        Finset.mem_powerset.mpr Finset.Subset.rfl⟩⟩

  have hC5 : ∀ τ ∈ S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        t₀ ∈ K₀.tets ∧ dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn ∧
        ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
          0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                            (K₀.pos τ.2.2 - K₀.pos τ.1) := by
    intro τ hτ sgn hsgn
    have hEquiv : ∀ t₀,
        (t₀ ∈ K₀.tets ∧ dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn ∧
          ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
            0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                              (K₀.pos τ.2.2 - K₀.pos τ.1)) ↔ IsSeed τ sgn t₀ := by
      intro t₀
      constructor
      · rintro ⟨ht₀, hsub, _, hw⟩
        exact ⟨ht₀, hsub, hw⟩
      · intro hseed
        have hτ1_d : τ.1 ∈ dTriFinset τ := by simp [dTriFinset]
        have hτ1_VS0 : τ.1 ∈ V_S₀ := (hS0_simps τ hτ).2.2 hτ1_d
        have hτ1_inter : τ.1 ∈ tetFinset t₀ ∩ V_S₀ :=
          Finset.mem_inter.mpr ⟨hseed.2.1 hτ1_d, hτ1_VS0⟩
        have hside : sideOfSimp (tetFinset t₀) = sgn :=
          (hSideIff (tetFinset t₀) (hTetInSimps t₀ hseed.1) τ.1 hτ1_inter
            (hFull3 t₀ hseed.1) t₀ hseed.1 Finset.Subset.rfl sgn hsgn).mpr
            ⟨τ, hτ, hτ1_d, t₀, hseed, Relation.ReflTransGen.refl⟩
        exact ⟨hseed.1, hseed.2.1, hside, hseed.2.2⟩
    simp_rw [hEquiv]
    exact hSeedExUniq τ hτ sgn hsgn

  have hC6 : ∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
      (sideOfSimp s = 1 ∨ sideOfSimp s = -1) := by
    intro s hs hne hnot
    dsimp only [sideOfSimp]
    rw [if_pos ⟨hs, hne, hnot⟩]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

  have hC7 : ∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
      s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂ := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂ ⟨v, hv₁⟩ hnot₁
    have hv₂ : v ∈ s₂ ∩ V_S₀ :=
      Finset.mem_inter.mpr ⟨hs₁₂ (Finset.mem_inter.mp hv₁).1, (Finset.mem_inter.mp hv₁).2⟩
    have hnot₂ : ¬ (s₂ ⊆ V_S₀) := fun h => hnot₁ (hs₁₂.trans h)
    rcases Finset.mem_biUnion.mp hs₂ with ⟨t₂, ht₂_toF, hs₂_pow⟩
    have ht₂ : t₂ ∈ K₀.tets := List.mem_toFinset.mp ht₂_toF
    have hs₂_t₂ : s₂ ⊆ tetFinset t₂ := Finset.mem_powerset.mp (Finset.mem_erase.mp hs₂_pow).2
    have hsgn₂ : sideOfSimp s₂ = 1 ∨ sideOfSimp s₂ = -1 := hC6 s₂ hs₂ ⟨v, hv₂⟩ hnot₂
    have hR₂ : ReachSeed (sideOfSimp s₂) v t₂ :=
      (hSideIff s₂ hs₂ v hv₂ hnot₂ t₂ ht₂ hs₂_t₂ (sideOfSimp s₂) hsgn₂).mp rfl
    exact (hSideIff s₁ hs₁ v hv₁ hnot₁ t₂ ht₂ (hs₁₂.trans hs₂_t₂) (sideOfSimp s₂) hsgn₂).mpr hR₂

  have hC8 : ∀ v ∈ V_S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      let lkTris_sgn := (K₀.tets.filter (fun t =>
        @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
          (Classical.propDecidable _))).map (fun t => tetFinset t \ {v})
      IsSimpleGraphConn (surf2Verts K₀.n lkTris_sgn) lkTris_sgn := by
    intro v hv sgn hsgn lkTris_sgn
    have hTetInLk : ∀ t ∈ K₀.tets, v ∈ tetFinset t → ReachSeed sgn v t →
        tetFinset t \ {v} ∈ lkTris_sgn := by
      intro t ht hv_t hRt
      have hside : sideOfSimp (tetFinset t) = sgn :=
        (hSideIff (tetFinset t) (hTetInSimps t ht) v (Finset.mem_inter.mpr ⟨hv_t, hv⟩)
          (hFull3 t ht) t ht Finset.Subset.rfl sgn hsgn).mpr hRt
      refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, rfl⟩
      exact @decide_eq_true_eq _ (Classical.propDecidable _) |>.mpr ⟨hv_t, hside⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨τ₀, hτ₀, hv_τ₀⟩ := hFull0 v hv
      obtain ⟨t₀, ht₀, _⟩ := hSeedExUniq τ₀ hτ₀ sgn hsgn
      obtain ⟨w₀, _, hw₀_sd, _⟩ := hSeedFourth hτ₀ ht₀
      have hw₀_ne_v : w₀ ≠ v := fun h => (Finset.mem_sdiff.mp hw₀_sd).2 (h ▸ hv)
      have hw₀_f : w₀ ∈ tetFinset t₀ \ {v} :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw₀_sd).1, Finset.notMem_singleton.mpr hw₀_ne_v⟩
      have hf_mem : tetFinset t₀ \ {v} ∈ lkTris_sgn :=
        hTetInLk t₀ ht₀.1 (ht₀.2.1 hv_τ₀) ⟨τ₀, hτ₀, hv_τ₀, t₀, ht₀, Relation.ReflTransGen.refl⟩
      exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, tetFinset t₀ \ {v}, hf_mem, hw₀_f⟩⟩
    · intro x hx y hy
      rcases (Finset.mem_filter.mp hx).2 with ⟨f_x, hfx_mem, hx_fx⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨f_y, hfy_mem, hy_fy⟩
      rcases List.mem_map.mp hfx_mem with ⟨t_x, htx_filt, rfl⟩
      rcases List.mem_map.mp hfy_mem with ⟨t_y, hty_filt, rfl⟩
      have htx : t_x ∈ K₀.tets := (List.mem_filter.mp htx_filt).1
      have hty : t_y ∈ K₀.tets := (List.mem_filter.mp hty_filt).1
      obtain ⟨hvx, hsidex⟩ :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (List.mem_filter.mp htx_filt).2
      obtain ⟨hvy, hsidey⟩ :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (List.mem_filter.mp hty_filt).2
      have hRx : ReachSeed sgn v t_x :=
        (hSideIff (tetFinset t_x) (hTetInSimps t_x htx) v (Finset.mem_inter.mpr ⟨hvx, hv⟩)
          (hFull3 t_x htx) t_x htx Finset.Subset.rfl sgn hsgn).mp hsidex
      have hRy : ReachSeed sgn v t_y :=
        (hSideIff (tetFinset t_y) (hTetInSimps t_y hty) v (Finset.mem_inter.mpr ⟨hvy, hv⟩)
          (hFull3 t_y hty) t_y hty Finset.Subset.rfl sgn hsgn).mp hsidey
      rcases hRx with ⟨τ₁, hτ₁, hv₁, t_s1, hs1, hpx⟩
      rcases hRy with ⟨τ₂, hτ₂, hv₂, t_s2, hs2, hpy⟩
      have hPath_xy : Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_x t_y :=
        (hPathSymm hpx).trans
          ((hAllSeedsConn v hv sgn hsgn τ₁ hτ₁ τ₂ hτ₂ hv₁ hv₂ t_s1 t_s2 hs1 hs2).trans hpy)
      have hWalk : ∀ {t₂}, Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_x t₂ →
          t₂ ∈ K₀.tets → v ∈ tetFinset t₂ →
          ∀ b ∈ tetFinset t₂ \ {v},
            Relation.ReflTransGen (fun p q => ∃ c ∈ lkTris_sgn, p ∈ c ∧ q ∈ c) x b := by
        intro t₂ hp
        induction hp with
        | refl =>
          intro _ _ b hb
          exact Relation.ReflTransGen.single
            ⟨tetFinset t_x \ {v},
             hTetInLk t_x htx hvx ⟨τ₁, hτ₁, hv₁, t_s1, hs1, hpx⟩, hx_fx, hb⟩
        | tail hp_prev hstep ih =>
          rename_i t_m t_cur
          intro ht_cur hv_cur b hb
          have ht_m : t_m ∈ K₀.tets := hstep.1
          have hv_m : v ∈ tetFinset t_m := hstep.2.2.1
          have hsub_v : ({v} : Finset (Fin K₀.n)) ⊆ tetFinset t_m ∩ tetFinset t_cur := by
            intro z hz
            rw [Finset.mem_singleton.mp hz]
            exact Finset.mem_inter.mpr ⟨hv_m, hv_cur⟩
          have hc_sd : ((tetFinset t_m ∩ tetFinset t_cur) \ {v}).card = 2 := by
            have hadd := Finset.card_sdiff_add_card_eq_card hsub_v
            have hc3 := hstep.2.2.2.2.1
            rw [Finset.card_singleton] at hadd
            omega
          have hne_m : ((tetFinset t_m ∩ tetFinset t_cur) \ {v}).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨m, hm⟩ := hne_m
          have hm_inter : m ∈ tetFinset t_m ∩ tetFinset t_cur := (Finset.mem_sdiff.mp hm).1
          have hm_nv : m ∉ ({v} : Finset (Fin K₀.n)) := (Finset.mem_sdiff.mp hm).2
          have hm_tm : m ∈ tetFinset t_m \ {v} :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hm_inter).1, hm_nv⟩
          have hm_tc : m ∈ tetFinset t_cur \ {v} :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hm_inter).2, hm_nv⟩
          have hR_cur : ReachSeed sgn v t_cur :=
            ⟨τ₁, hτ₁, hv₁, t_s1, hs1, hpx.trans (hp_prev.tail hstep)⟩
          exact (ih ht_m hv_m m hm_tm).trans
            (Relation.ReflTransGen.single
              ⟨tetFinset t_cur \ {v}, hTetInLk t_cur ht_cur hv_cur hR_cur, hm_tc, hb⟩)
      exact hWalk hPath_xy hty hvy y hy_fy

  
  let χ : Fin K₀.n × Fin K₀.n × Fin K₀.n → ℝ := fun τ =>
    @dite ℝ (τ ∈ S₀) (Classical.propDecidable _)
      (fun hτ =>
        let t_p := (hSeedExUniq τ hτ 1 (Or.inl rfl)).choose
        @ite ℝ (∃ w ∈ tetFinset t_p \ dTriFinset τ, 0 < ρ_step (K₀.pos w) - r₀)
          (Classical.propDecidable _) 1 (-1))
      (fun _ => 1)

  have hChi_val : ∀ τ ∈ S₀, χ τ = 1 ∨ χ τ = -1 := by
    intro τ hτ
    dsimp only [χ]
    rw [dif_pos hτ]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

  have hChi_seed_pos : ∀ τ ∈ S₀,
      (∃ v₀ ∈ dTriFinset τ, ℓ_buf < |Φ_step (K₀.pos v₀) 0|) →
      ∀ {t_p}, IsSeed τ 1 t_p →
      ∀ w ∈ tetFinset t_p \ dTriFinset τ,
        0 < χ τ * (ρ_step (K₀.pos w) - r₀) := by
    intro τ hτ ⟨v₀, hv₀_τ, hv₀_gt⟩ t_p ht_p w hw_sd
    let t_ch := (hSeedExUniq τ hτ 1 (Or.inl rfl)).choose
    have ht_uniq := (hSeedExUniq τ hτ 1 (Or.inl rfl)).choose_spec.2
    have ht_eq : t_p = t_ch := ht_uniq t_p ht_p
    obtain ⟨w₀, hw₀_eq, hw₀_notVS, _⟩ := hSeedFourth hτ ht_p
    have hw_eq_w₀ : w = w₀ := by
      rw [hw₀_eq] at hw_sd
      exact Finset.mem_singleton.mp hw_sd
    subst hw_eq_w₀
    have hw_notVS : w ∉ V_S₀ := (Finset.mem_sdiff.mp hw₀_notVS).2
    have hw_in_tet : w ∈ tetFinset t_p := (Finset.mem_sdiff.mp hw₀_notVS).1
    have hw_buf : ℓ_buf ≤ |Φ_step (K₀.pos w) 0| :=
      (hColTetSign t_p ht_p.1 ⟨K₀.pos v₀, hPosInTet t_p ht_p.1 v₀ (ht_p.2.1 hv₀_τ), hv₀_gt⟩).1
        (K₀.pos w) (hPosInTet t_p ht_p.1 w hw_in_tet)
    have hw_ne_r0 : ρ_step (K₀.pos w) ≠ r₀ := by
      intro heq
      have hw_F : K₀.pos w ∈ F_core :=
        (hCollar.1 (K₀.pos w) (hPosInW w) hw_buf).2.mpr heq
      exact hw_notVS ((hVS0_mem w).mpr hw_F)
    dsimp only [χ]
    rw [dif_pos hτ]
    change 0 < (@ite ℝ (∃ w' ∈ tetFinset t_ch \ dTriFinset τ, 0 < ρ_step (K₀.pos w') - r₀)
      (Classical.propDecidable _) 1 (-1)) * (ρ_step (K₀.pos w) - r₀)
    rw [← ht_eq]
    split_ifs with hEx
    · rcases hEx with ⟨w', hw'_sd, hw'_pos⟩
      rw [hw₀_eq] at hw'_sd
      rw [Finset.mem_singleton.mp hw'_sd] at hw'_pos
      linarith
    · have hnot_pos : ¬ (0 < ρ_step (K₀.pos w) - r₀) :=
        fun hp => hEx ⟨w, hw_sd, hp⟩
      have hlt : ρ_step (K₀.pos w) - r₀ < 0 :=
        lt_of_le_of_ne (not_lt.mp hnot_pos) (sub_ne_zero.mpr hw_ne_r0)
      linarith

  have hChi_coh : ∀ σ_end : ℝ, (σ_end = 1 ∨ σ_end = -1) →
      ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀,
        (∀ v ∈ dTriFinset τ₁, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        (∀ v ∈ dTriFinset τ₂, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) →
        (∃ v ∈ dTriFinset τ₁ ∩ dTriFinset τ₂, ℓ_buf < σ_end * Φ_step (K₀.pos v) 0) →
        χ τ₁ = χ τ₂ := by
    intro σ_end hσ_end τ₁ hτ₁ τ₂ hτ₂ _ _ ⟨v, hv_inter, hv_gt⟩
    have hv_τ₁ : v ∈ dTriFinset τ₁ := (Finset.mem_inter.mp hv_inter).1
    have hv_τ₂ : v ∈ dTriFinset τ₂ := (Finset.mem_inter.mp hv_inter).2
    have hv_VS0 : v ∈ V_S₀ := (hS0_simps τ₁ hτ₁).2.2 hv_τ₁
    have hv_abs_gt : ℓ_buf < |Φ_step (K₀.pos v) 0| := by
      rcases hσ_end with rfl | rfl
      · linarith [le_abs_self (Φ_step (K₀.pos v) 0)]
      · linarith [neg_le_abs (Φ_step (K₀.pos v) 0)]
    obtain ⟨t₁, ht₁, _⟩ := hSeedExUniq τ₁ hτ₁ 1 (Or.inl rfl)
    obtain ⟨t₂, ht₂, _⟩ := hSeedExUniq τ₂ hτ₂ 1 (Or.inl rfl)
    obtain ⟨w₁, hw₁_eq, hw₁_sd, _⟩ := hSeedFourth hτ₁ ht₁
    obtain ⟨w₂, hw₂_eq, hw₂_sd, _⟩ := hSeedFourth hτ₂ ht₂
    have hp1 := hChi_seed_pos τ₁ hτ₁ ⟨v, hv_τ₁, hv_abs_gt⟩ ht₁ w₁ (by rw [hw₁_eq]; simp)
    have hp2 := hChi_seed_pos τ₂ hτ₂ ⟨v, hv_τ₂, hv_abs_gt⟩ ht₂ w₂ (by rw [hw₂_eq]; simp)
    have hPath₁₂ := hAllSeedsConn v hv_VS0 1 (Or.inl rfl) τ₁ hτ₁ τ₂ hτ₂ hv_τ₁ hv_τ₂ t₁ t₂ ht₁ ht₂
    have hSame := hColStepInv v hv_VS0 hv_abs_gt t₁ ht₁.1 (ht₁.2.1 hv_τ₁) t₂ hPath₁₂
      w₁ hw₁_sd w₂ hw₂_sd
    change 0 < (ρ_step (K₀.pos w₁) - r₀) * (ρ_step (K₀.pos w₂) - r₀) at hSame
    rcases hChi_val τ₁ hτ₁ with h1 | h1 <;> rcases hChi_val τ₂ hτ₂ with h2 | h2
    · exact h1.trans h2.symm
    · rw [h1] at hp1; rw [h2] at hp2; exfalso; nlinarith
    · rw [h1] at hp1; rw [h2] at hp2; exfalso; nlinarith
    · exact h1.trans h2.symm

  obtain ⟨ε_top, hε_top, hChi_top⟩ :=
    hColUnif 1 (Or.inl rfl) χ (fun τ hτ _ => hChi_val τ hτ) (hChi_coh 1 (Or.inl rfl))
  obtain ⟨ε_bot, hε_bot, hChi_bot⟩ :=
    hColUnif (-1) (Or.inr rfl) χ (fun τ hτ _ => hChi_val τ hτ) (hChi_coh (-1) (Or.inr rfl))

  
  have hBaryInTet : ∀ (s : Finset (Fin K₀.n)) (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      s.Nonempty → t ∈ K₀.tets → s ⊆ tetFinset t →
      K₀.geomMap (simpBarycenter K₀.n s) ∈
        polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) ∧
      K₀.geomMap (simpBarycenter K₀.n s) ∈ W_core := by
    intro s t hs_ne ht hs_t
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    have hsum_s : ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
    have hgm_eq : K₀.geomMap (simpBarycenter K₀.n s) =
        ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos x := by
      dsimp only [CombMan3.geomMap, simpBarycenter]
      have hsub : s ⊆ Finset.univ := Finset.subset_univ s
      rw [← Finset.sum_subset hsub (fun x _ hx => by simp [hx])]
      refine Finset.sum_congr rfl (fun x hx => by simp [hx])
    have hin_T : K₀.geomMap (simpBarycenter K₀.n s) ∈
        polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) := by
      rw [hgm_eq, (hCollar.2.2.2 t ht).1]
      refine (convex_convexHull ℝ _).sum_mem
        (fun _ _ => div_nonneg zero_le_one (le_of_lt hcard_pos)) hsum_s (fun x hx => ?_)
      have hxt : x ∈ tetFinset t := hs_t hx
      apply subset_convexHull
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hxt
      rcases hxt with rfl | rfl | rfl | rfl <;> simp
    have hin_W : K₀.geomMap (simpBarycenter K₀.n s) ∈ W_core := by
      have hw_car : simpBarycenter K₀.n s ∈ K₀.carrier := by
        refine ⟨t, ht, fun i => ?_, ?_, fun i hi => ?_⟩
        · dsimp only [simpBarycenter]
          split_ifs
          · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
          · exact le_rfl
        · dsimp only [simpBarycenter]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact hsum_s
        · have hni : i ∉ s := fun his => hi (hs_t his)
          simp [simpBarycenter, hni]
      rw [← hImg]
      exact ⟨simpBarycenter K₀.n s, hw_car, rfl⟩
    exact ⟨hin_T, hin_W⟩

  have hCollarNonzero : ∀ u ∈ Finset.univ \ V_S₁,
      ℓ_a ≤ |Φ_step (K₁.pos u) 0| → ρ_step (K₁.pos u) ≠ r₀ := by
    intro u hu hge_a
    let s : Finset (Fin K₀.n) := (eV₁.symm u).1
    have hs_mem : s ∈ combManSimps K₀ := (eV₁.symm u).2
    have hnot_sub : ¬ (s ⊆ V_S₀) := by
      intro hsub
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub⟩)
    rcases Finset.mem_biUnion.mp hs_mem with ⟨t, ht_toF, hs_pow⟩
    have ht : t ∈ K₀.tets := List.mem_toFinset.mp ht_toF
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs_pow).1
    have hs_t : s ⊆ tetFinset t := Finset.mem_powerset.mp (Finset.mem_erase.mp hs_pow).2
    have hzu_W : K₁.pos u ∈ W_core := (hBaryInTet s t hs_ne ht hs_t).2
    intro heq
    have hzu_F : K₁.pos u ∈ F_core :=
      (hCollar.1 (K₁.pos u) hzu_W (le_trans (le_of_lt hℓbuf_lt_a) hge_a)).2.mpr heq
    exact hnot_sub ((hBaryFull s hs_mem).1.mpr hzu_F)

  let U_col : Finset (Fin K₁.n) :=
    (Finset.univ \ V_S₁).filter (fun u =>
      @decide (ℓ_a ≤ |Φ_step (K₁.pos u) 0|) (Classical.propDecidable _))

  let η₀ : ℝ :=
    @dite ℝ U_col.Nonempty (Classical.propDecidable _)
      (fun hNe =>
        let u_min := (Finset.exists_min_image U_col (fun u => |ρ_step (K₁.pos u) - r₀|) hNe).choose
        min ((1 / 16 : ℝ) * μ_r) ((1 / 4 : ℝ) * |ρ_step (K₁.pos u_min) - r₀|))
      (fun _ => (1 / 16 : ℝ) * μ_r)

  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    split_ifs with hNe
    · set u_min := (Finset.exists_min_image U_col (fun u => |ρ_step (K₁.pos u) - r₀|) hNe).choose
      have hu_mem : u_min ∈ U_col :=
        (Finset.exists_min_image U_col (fun u => |ρ_step (K₁.pos u) - r₀|) hNe).choose_spec.1
      have hu_sdiff : u_min ∈ Finset.univ \ V_S₁ := (Finset.mem_filter.mp hu_mem).1
      have hu_ge : ℓ_a ≤ |Φ_step (K₁.pos u_min) 0| :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (Finset.mem_filter.mp hu_mem).2
      have hpos_abs : 0 < |ρ_step (K₁.pos u_min) - r₀| :=
        abs_pos.mpr (sub_ne_zero.mpr (hCollarNonzero u_min hu_sdiff hu_ge))
      exact lt_min (by linarith) (by linarith)
    · linarith

  have hη₀_le : η₀ ≤ (1 / 16 : ℝ) * μ_r := by
    dsimp only [η₀]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

  have hη₀_bound : ∀ u ∈ Finset.univ \ V_S₁,
      ℓ_a ≤ |Φ_step (K₁.pos u) 0| → 4 * η₀ ≤ |ρ_step (K₁.pos u) - r₀| := by
    intro u hu hge_a
    have hu_col : u ∈ U_col :=
      Finset.mem_filter.mpr ⟨hu,
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hge_a⟩
    have hNe : U_col.Nonempty := ⟨u, hu_col⟩
    have hη_le_min : η₀ ≤ (1 / 4 : ℝ) * |ρ_step (K₁.pos u) - r₀| := by
      dsimp only [η₀]
      rw [dif_pos hNe]
      have hmin_spec :=
        (Finset.exists_min_image U_col (fun w => |ρ_step (K₁.pos w) - r₀|) hNe).choose_spec.2
          u hu_col
      exact le_trans (min_le_right _ _) (by linarith)
    linarith

  
  have hCollarSignAlign : ∀ (σ_end ε_end : ℝ),
      (σ_end = 1 ∨ σ_end = -1) → (ε_end = 1 ∨ ε_end = -1) →
      (∀ τ ∈ S₀, (∀ v ∈ dTriFinset τ, ℓ_buf ≤ σ_end * Φ_step (K₀.pos v) 0) → χ τ = ε_end) →
      ∀ u ∈ Finset.univ \ V_S₁,
        ((eV₁.symm u).1 ∩ V_S₀).Nonempty →
        ℓ_a ≤ σ_end * Φ_step (K₁.pos u) 0 →
        0 < sideOfSimp (eV₁.symm u).1 * ε_end * (ρ_step (K₁.pos u) - r₀) := by
    intro σ_end ε_end hσ_end hε_end hChi_end u hu ⟨v, hv_inter⟩ hzu_ge
    let s : Finset (Fin K₀.n) := (eV₁.symm u).1
    have hs_mem : s ∈ combManSimps K₀ := (eV₁.symm u).2
    have hnot_sub : ¬ (s ⊆ V_S₀) := by
      intro hsub
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub⟩)
    rcases Finset.mem_biUnion.mp hs_mem with ⟨t, ht_toF, hs_pow⟩
    have ht : t ∈ K₀.tets := List.mem_toFinset.mp ht_toF
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs_pow).1
    have hs_t : s ⊆ tetFinset t := Finset.mem_powerset.mp (Finset.mem_erase.mp hs_pow).2
    have hv_s : v ∈ s := (Finset.mem_inter.mp hv_inter).1
    have hv : v ∈ V_S₀ := (Finset.mem_inter.mp hv_inter).2
    have hv_t : v ∈ tetFinset t := hs_t hv_s

    let T : Tet3 := (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)
    have hzu_in_T : K₁.pos u ∈ polyCellSet (tetCell T) := (hBaryInTet s t hs_ne ht hs_t).1
    obtain ⟨_, ⟨B, hEqB⟩, _, hSlab5⟩ := hCollar.2.2.2 t ht

    
    have hAffAvgLe : (∀ x ∈ s, σ_end * Φ_step (K₀.pos x) 0 ≤ ℓ_a) →
        ℓ_a ≤ σ_end * Φ_step (K₀.pos v) 0 := by
      intro hle_all
      by_contra hnot_ge
      push_neg at hnot_ge
      have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
      have hsum_c : ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
      have hgm_eq : K₁.pos u = ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos x := by
        change K₀.geomMap (simpBarycenter K₀.n s) = _
        dsimp only [CombMan3.geomMap, simpBarycenter]
        have hsub : s ⊆ Finset.univ := Finset.subset_univ s
        rw [← Finset.sum_subset hsub (fun x _ hx => by simp [hx])]
        exact Finset.sum_congr rfl (fun x hx => by simp [hx])
      have hB_decomp : ∀ y : R3, B y = B.linear y + B 0 := by
        intro y
        have hvsub := B.linearMap_vsub y 0
        change B.linear (y - 0) = B y - B 0 at hvsub
        rw [sub_zero] at hvsub
        exact eq_add_of_sub_eq hvsub.symm
      have hB0_sum : B 0 = ∑ _x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • B 0 := by
        rw [← Finset.sum_smul, hsum_c, one_smul]
      have hBu_eq : B (K₁.pos u) = ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) • B (K₀.pos x) := by
        rw [hB_decomp (K₁.pos u), hgm_eq, map_sum, hB0_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [map_smul, ← smul_add, ← hB_decomp (K₀.pos x)]
      have hBu0 : Φ_step (K₁.pos u) 0 = ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * Φ_step (K₀.pos x) 0 := by
        rw [hEqB hzu_in_T, hBu_eq]
        have hcoord_sum : ∀ (f : Fin K₀.n → R3), (∑ x ∈ s, f x) 0 = ∑ x ∈ s, f x 0 := by
          intro f
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s' ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congrArg (f a 0 + ·) ih
        rw [hcoord_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← hEqB (hPosInTet t ht x (hs_t hx))]
        rfl
      have hℓa_sum : ℓ_a = ∑ _x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * ℓ_a := by
        rw [← Finset.sum_mul, hsum_c, one_mul]
      have hDiff : σ_end * Φ_step (K₁.pos u) 0 - ℓ_a =
          ∑ x ∈ s, ((1 : ℝ) / (s.card : ℝ)) * (σ_end * Φ_step (K₀.pos x) 0 - ℓ_a) := by
        rw [hBu0, Finset.mul_sum]
        conv_lhs => rhs; rw [hℓa_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      have hv_term_neg : ((1 : ℝ) / (s.card : ℝ)) * (σ_end * Φ_step (K₀.pos v) 0 - ℓ_a) < 0 :=
        mul_neg_of_pos_of_neg (div_pos zero_lt_one hcard_pos) (by linarith)
      have hrest_nonpos :
          ∑ x ∈ s.erase v, ((1 : ℝ) / (s.card : ℝ)) * (σ_end * Φ_step (K₀.pos x) 0 - ℓ_a) ≤ 0 := by
        refine Finset.sum_nonpos (fun x hx => ?_)
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg zero_le_one (le_of_lt hcard_pos))
          (by linarith [hle_all x (Finset.mem_of_mem_erase hx)])
      rw [← Finset.add_sum_erase s _ hv_s] at hDiff
      linarith

    have hv_ge_a : ℓ_a ≤ σ_end * Φ_step (K₀.pos v) 0 := by
      have hzu_abs_ge : ℓ_a ≤ |Φ_step (K₁.pos u) 0| := by
        rcases hσ_end with rfl | rfl
        · linarith [le_abs_self (Φ_step (K₁.pos u) 0)]
        · linarith [neg_le_abs (Φ_step (K₁.pos u) 0)]
      rcases hSlab5 with hS1 | hS2 | hS3 | hS4 | hS5
      · linarith [hS1 (K₁.pos u) hzu_in_T]
      · rcases hσ_end with rfl | rfl
        · exact hAffAvgLe (fun x hx => by linarith [(hS2 (K₀.pos x) (hPosInTet t ht x (hs_t hx))).2])
        · linarith [(hS2 (K₁.pos u) hzu_in_T).1]
      · rcases hσ_end with rfl | rfl
        · linarith [hS3 (K₀.pos v) (hPosInTet t ht v hv_t)]
        · linarith [hS3 (K₁.pos u) hzu_in_T]
      · rcases hσ_end with rfl | rfl
        · linarith [(hS4 (K₁.pos u) hzu_in_T).2]
        · exact hAffAvgLe (fun x hx => by linarith [(hS4 (K₀.pos x) (hPosInTet t ht x (hs_t hx))).1])
      · rcases hσ_end with rfl | rfl
        · linarith [hS5 (K₁.pos u) hzu_in_T]
        · linarith [hS5 (K₀.pos v) (hPosInTet t ht v hv_t)]

    have hv_abs_gt : ℓ_buf < |Φ_step (K₀.pos v) 0| := by
      rcases hσ_end with rfl | rfl
      · linarith [le_abs_self (Φ_step (K₀.pos v) 0)]
      · linarith [neg_le_abs (Φ_step (K₀.pos v) 0)]

    set sgn₀ : ℝ := sideOfSimp s
    have hsgn₀ : sgn₀ = 1 ∨ sgn₀ = -1 := hC6 s hs_mem ⟨v, hv_inter⟩ hnot_sub
    have hRsgn₀ : ReachSeed sgn₀ v t :=
      (hSideIff s hs_mem v hv_inter hnot_sub t ht hs_t sgn₀ hsgn₀).mp rfl
    obtain ⟨τ, hτ, hv_τ, t_seed, ht_seed, hPath_seed_t⟩ := hRsgn₀

    have hτ_col : ∀ y_v ∈ dTriFinset τ, ℓ_buf ≤ σ_end * Φ_step (K₀.pos y_v) 0 := by
      intro y_v hyv
      have hv_in_ts : K₀.pos v ∈
          polyCellSet (tetCell (K₀.pos t_seed.1, K₀.pos t_seed.2.1, K₀.pos t_seed.2.2.1, K₀.pos t_seed.2.2.2)) :=
        hPosInTet t_seed ht_seed.1 v (ht_seed.2.1 hv_τ)
      have hyv_in_ts : K₀.pos y_v ∈
          polyCellSet (tetCell (K₀.pos t_seed.1, K₀.pos t_seed.2.1, K₀.pos t_seed.2.2.1, K₀.pos t_seed.2.2.2)) :=
        hPosInTet t_seed ht_seed.1 y_v (ht_seed.2.1 hyv)
      rcases (hCollar.2.2.2 t_seed ht_seed.1).2.2.2 with hS1 | hS2 | hS3 | hS4 | hS5
      · linarith [hS1 (K₀.pos v) hv_in_ts]
      · rcases hσ_end with rfl | rfl
        · linarith [(hS2 (K₀.pos y_v) hyv_in_ts).1]
        · linarith [(hS2 (K₀.pos v) hv_in_ts).1]
      · rcases hσ_end with rfl | rfl
        · linarith [hS3 (K₀.pos y_v) hyv_in_ts]
        · linarith [hS3 (K₀.pos v) hv_in_ts]
      · rcases hσ_end with rfl | rfl
        · linarith [(hS4 (K₀.pos v) hv_in_ts).2]
        · linarith [(hS4 (K₀.pos y_v) hyv_in_ts).2]
      · rcases hσ_end with rfl | rfl
        · linarith [hS5 (K₀.pos v) hv_in_ts]
        · linarith [hS5 (K₀.pos y_v) hyv_in_ts]

    have hChi_τ : χ τ = ε_end := hChi_end τ hτ hτ_col
    obtain ⟨w_seed, hw_seed_eq, hw_seed_sd, _⟩ := hSeedFourth hτ ht_seed

    have hSeedSign : 0 < sgn₀ * ε_end * (ρ_step (K₀.pos w_seed) - r₀) := by
      rcases hsgn₀ with h_pos | h_neg
      · rw [h_pos] at ht_seed ⊢
        have hp := hChi_seed_pos τ hτ ⟨v, hv_τ, hv_abs_gt⟩ ht_seed w_seed (by rw [hw_seed_eq]; simp)
        rw [hChi_τ] at hp
        linarith
      · rw [h_neg] at ht_seed ⊢
        obtain ⟨t_p, ht_p, _⟩ := hSeedExUniq τ hτ 1 (Or.inl rfl)
        obtain ⟨w_p, hw_p_eq, hw_p_sd, _⟩ := hSeedFourth hτ ht_p
        have hp := hChi_seed_pos τ hτ ⟨v, hv_τ, hv_abs_gt⟩ ht_p w_p (by rw [hw_p_eq]; simp)
        rw [hChi_τ] at hp
        obtain ⟨hcen_gt, hcen_lt⟩ := hCenBounds τ hτ ⟨v, hv_τ, hv_abs_gt⟩
        have hTwoTets : ∀ t' ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t' ↔ t' = t_p ∨ t' = t_seed := by
          intro t' ht'
          constructor
          · intro hsub
            rcases hSeedDichot τ hτ t' ht' hsub with hp_s | hn_s
            · exact Or.inl ((hSeedExUniq τ hτ 1 (Or.inl rfl)).unique hp_s ht_p)
            · exact Or.inr ((hSeedExUniq τ hτ (-1) (Or.inr rfl)).unique hn_s ht_seed)
          · rintro (rfl | rfl)
            · exact ht_p.2.1
            · exact ht_seed.2.1
        have hOpp := hColOppSeeds τ hτ t_p ht_p.1 t_seed ht_seed.1 hTwoTets hcen_gt hcen_lt
          w_p hw_p_sd w_seed hw_seed_sd
        rcases hε_end with rfl | rfl <;> nlinarith

    have hs_notVS_ne : (s \ V_S₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun hem => hnot_sub (Finset.sdiff_eq_empty_iff_subset.mp hem))
    obtain ⟨w_t, hw_t_s⟩ := hs_notVS_ne
    have hw_t_sd : w_t ∈ tetFinset t \ V_S₀ :=
      Finset.mem_sdiff.mpr ⟨hs_t (Finset.mem_sdiff.mp hw_t_s).1, (Finset.mem_sdiff.mp hw_t_s).2⟩

    have hStepSign := hColStepInv v hv hv_abs_gt t_seed ht_seed.1 (ht_seed.2.1 hv_τ) t hPath_seed_t
      w_seed hw_seed_sd w_t hw_t_sd

    have hzu_abs_ge : ℓ_a ≤ |Φ_step (K₁.pos u) 0| := by
      rcases hσ_end with rfl | rfl
      · linarith [le_abs_self (Φ_step (K₁.pos u) 0)]
      · linarith [neg_le_abs (Φ_step (K₁.pos u) 0)]
    have hTetSign :=
      (hColTetSign t ht ⟨K₀.pos v, hPosInTet t ht v hv_t, hv_abs_gt⟩).2
        w_t hw_t_sd (K₁.pos u) hzu_in_T (hCollarNonzero u hu hzu_abs_ge)

    by_cases hws_pos : 0 < ρ_step (K₀.pos w_seed) - r₀
    · have hwt_pos : 0 < ρ_step (K₀.pos w_t) - r₀ := by nlinarith
      have hzu_pos : 0 < ρ_step (K₁.pos u) - r₀ := by nlinarith
      nlinarith
    · have hws_neg : ρ_step (K₀.pos w_seed) - r₀ < 0 := by
        have hne : ρ_step (K₀.pos w_seed) - r₀ ≠ 0 := by intro hz; rw [hz] at hSeedSign; linarith
        exact lt_of_le_of_ne (not_lt.mp hws_pos) hne
      have hwt_neg : ρ_step (K₀.pos w_t) - r₀ < 0 := by nlinarith
      have hzu_neg : ρ_step (K₁.pos u) - r₀ < 0 := by nlinarith
      nlinarith

  refine ⟨sideOfSimp, ε_top, ε_bot, η₀, hε_top, hε_bot, hη₀_pos, hη₀_le, hC5, hC6, hC7, hC8, ?_⟩
  intro u hu z hge_a
  refine ⟨hη₀_bound u hu hge_a, ?_, ?_⟩
  · rintro ⟨hu_filt, hge_top⟩
    exact hCollarSignAlign 1 ε_top (Or.inl rfl) hε_top hChi_top u hu
      (Finset.mem_filter.mp hu_filt).2 (by linarith)
  · rintro ⟨hu_filt, hle_bot⟩
    exact hCollarSignAlign (-1) ε_bot (Or.inr rfl) hε_bot hChi_bot u hu
      (Finset.mem_filter.mp hu_filt).2 (by linarith)


theorem comb_sd_carrier_f2_and_bicollared_sign (h_tilde Φ_step : R3 → R3) (W_core F_core : Set R3)
    (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₂ c_shell η₀ : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (hCont_Φ : ∀ i : Fin 3, Continuous (fun z => Φ_step z i))
    (hℓa_pos : 0 < ℓ_a) (hℓa_lt_b : ℓ_a < ℓ_b) (hη₀_pos : 0 < η₀)
    (hComp_W : IsCompact W_core) (hW_ne : W_core.Nonempty) (hSub_FW : F_core ⊆ W_core) :
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    let K₁ : CombMan3 := combSd K₀
    let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
    let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
    (∀ v : Fin K₁.n, ∃ t₁ ∈ K₁.tets, v ∈ tetFinset t₁) →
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
    (∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ → |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
      h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x) →
    (∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      0 < tetDet T ∧
      ((∀ y ∈ polyCellSet (tetCell T), δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀|) →
        tetFinset t₁ ∩ V_S₁ = ∅) ∧
      (∀ y ∈ polyCellSet (tetCell T), δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step y - r₀| →
        ∀ z ∈ polyCellSet (tetCell T), δ_r - (14 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀|) ∧
      ((∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a) ∨
       (∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_a) ∨
       (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0)) ∧
      (∃ a_r : R3 × ℝ, ∀ y ∈ polyCellSet (tetCell T),
        |ρ_step y - r₀| / (2 * η₀) = inner ℝ a_r.1 y + a_r.2)) →
    ∃ (f₂_fn Ψ_K Φ_bic : R3 → ℝ) (π₀ : R3 → R3),
      ContinuousOn f₂_fn W_core ∧
      (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) = ∑ u ∈ Finset.univ \ V_S₁, w u) ∧
      (∀ y ∈ W_core, f₂_fn y = 0 ↔ y ∈ F_core) ∧
      (∀ y ∈ W_core, Ψ_K y = sdTiltPsi Φ_step p r₀ ℓ_a ℓ_b η₀ (f₂_fn y) y) ∧
      ContinuousOn Ψ_K W_core ∧
      (∀ y ∈ W_core, 0 ≤ f₂_fn y ∧ f₂_fn y ≤ Ψ_K y ∧ Ψ_K y ≤ 1) ∧
      (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) ∧
      (∀ z ∈ W_core, δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀| → Ψ_K z = 1) ∧
      (∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ → |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
        h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x ∧
        Ψ_K (h_tilde x) = min 1
          (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x))
               (|max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| / (2 * η₀)))) ∧
      ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} ∧
      (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) ∧
      (∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
        let y := K₁.geomMap w
        Ψ_K y ≤ 3 / 4 →
          ∀ u ∈ tetFinset t₁ \ V_S₁, 0 < w u → Φ_bic y = sideOfSimp (eV₁.symm u).1 * Ψ_K y) ∧
      (∀ t₁ ∈ K₁.tets, ∃ σ_t : ℝ, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
        let y := K₁.geomMap w
        Ψ_K y ≤ 3 / 4 → 0 < f₂_fn y → Φ_bic y = σ_t * Ψ_K y) ∧
      (∀ t₁ ∈ K₁.tets,
        let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
        ∃ a₀ : R3 × ℝ, ∀ y ∈ polyCellSet (tetCell T), f₂_fn y = inner ℝ a₀.1 y + a₀.2) ∧
      ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ f₂_fn y < 1} ∧
      Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ f₂_fn y < 1} F_core ∧
      (∀ q ∈ F_core, π₀ q = q) ∧
      (∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
        π₀ (K₁.geomMap w) =
          K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0)) :=
by
  have _ : 0 < ℓ_a ∧ IsCompact W_core ∧ W_core.Nonempty := ⟨hℓa_pos, hComp_W, hW_ne⟩
  intro ρ_step K₁ eV₁ V_S₁
    hVertCov hInj_K1 hImg_K1
    hVS0_full hF_simps hSide_val hSide_mono
    hCol_u hCol_F hCol_fwd hTet1

  
  
  
  
  have hSD1 : ∀ u : Fin K₁.n, K₁.pos u = K₀.geomMap (simpBarycenter K₀.n (eV₁.symm u).1) :=
    fun _ => rfl

  have hSD2 : ∀ t₁ ∈ K₁.tets,
      ∃ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
        (F : Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n)),
        t₀ ∈ K₀.tets ∧
        F.2.2.2 = tetFinset t₀ ∧
        IsCombFlag4 F ∧
        ∀ u : Fin K₁.n,
          u ∈ tetFinset t₁ ↔
            (eV₁.symm u).1 = F.1 ∨ (eV₁.symm u).1 = F.2.1 ∨
            (eV₁.symm u).1 = F.2.2.1 ∨ (eV₁.symm u).1 = F.2.2.2 := by
    intro t₁ ht₁
    have ht₁_map : t₁ ∈ (combSd K₀).tets := ht₁
    dsimp only [combSd] at ht₁_map
    rcases List.mem_map.mp ht₁_map with ⟨⟨F, hF⟩, _, ht₁_eq⟩
    rcases Finset.mem_biUnion.mp hF with ⟨t₀, ht₀_fin, hF_tet⟩
    have ht₀ : t₀ ∈ K₀.tets := List.mem_toFinset.mp ht₀_fin
    have hF_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_tet
    have hF4 : F.2.2.2 = tetFinset t₀ := by
      simp only [Finset.mem_product, Finset.mem_singleton] at hF_filt
      exact hF_filt.1.2.2.2
    have hFlag : IsCombFlag4 F := hF_filt.2
    have hInSimpsF : ∀ c : Finset (Fin K₀.n), c.Nonempty → c ⊆ F.2.2.2 → c ∈ combManSimps K₀ := by
      intro c hc_ne hc_sub
      rw [hF4] at hc_sub
      exact Finset.mem_biUnion.mpr ⟨t₀, ht₀_fin,
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hc_ne, Finset.mem_powerset.mpr hc_sub⟩⟩
    have h0 : F.1 ∈ combManSimps K₀ := hInSimpsF F.1 (Finset.card_pos.mp (by rw [hFlag.1]; omega))
      (Finset.Subset.trans hFlag.2.2.2.2.1 (Finset.Subset.trans hFlag.2.2.2.2.2.1 hFlag.2.2.2.2.2.2))
    have h1 : F.2.1 ∈ combManSimps K₀ := hInSimpsF F.2.1 (Finset.card_pos.mp (by rw [hFlag.2.1]; omega))
      (Finset.Subset.trans hFlag.2.2.2.2.2.1 hFlag.2.2.2.2.2.2)
    have h2 : F.2.2.1 ∈ combManSimps K₀ := hInSimpsF F.2.2.1 (Finset.card_pos.mp (by rw [hFlag.2.2.1]; omega))
      hFlag.2.2.2.2.2.2
    have h3 : F.2.2.2 ∈ combManSimps K₀ := hInSimpsF F.2.2.2 (Finset.card_pos.mp (by rw [hFlag.2.2.2.1]; omega))
      Finset.Subset.rfl
    have ht₁_pair : t₁ =
        if @decide (0 < det3Vec
            (K₁.pos (eV₁ ⟨F.2.1, h1⟩) - K₁.pos (eV₁ ⟨F.1, h0⟩))
            (K₁.pos (eV₁ ⟨F.2.2.1, h2⟩) - K₁.pos (eV₁ ⟨F.1, h0⟩))
            (K₁.pos (eV₁ ⟨F.2.2.2, h3⟩) - K₁.pos (eV₁ ⟨F.1, h0⟩))) (Classical.propDecidable _)
          then (eV₁ ⟨F.1, h0⟩, eV₁ ⟨F.2.1, h1⟩, eV₁ ⟨F.2.2.1, h2⟩, eV₁ ⟨F.2.2.2, h3⟩)
          else (eV₁ ⟨F.1, h0⟩, eV₁ ⟨F.2.2.1, h2⟩, eV₁ ⟨F.2.1, h1⟩, eV₁ ⟨F.2.2.2, h3⟩) :=
      ht₁_eq.symm
    refine ⟨t₀, F, ht₀, hF4, hFlag, fun u => ?_⟩
    rw [ht₁_pair]
    split_ifs
    · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · left; simp only [Equiv.symm_apply_apply]
        · right; left; simp only [Equiv.symm_apply_apply]
        · right; right; left; simp only [Equiv.symm_apply_apply]
        · right; right; right; simp only [Equiv.symm_apply_apply]
      · rintro (h | h | h | h)
        · left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))
        · right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))
        · right; right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))
        · right; right; right; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))
    · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · left; simp only [Equiv.symm_apply_apply]
        · right; right; left; simp only [Equiv.symm_apply_apply]
        · right; left; simp only [Equiv.symm_apply_apply]
        · right; right; right; simp only [Equiv.symm_apply_apply]
      · rintro (h | h | h | h)
        · left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))
        · right; right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))
        · right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))
        · right; right; right; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext h))

  have hSD3 : ∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (F : Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n)),
      t₀ ∈ K₀.tets →
      F.2.2.2 = tetFinset t₀ →
      IsCombFlag4 F →
      ∀ (h0 : F.1 ∈ combManSimps K₀) (h1 : F.2.1 ∈ combManSimps K₀)
        (h2 : F.2.2.1 ∈ combManSimps K₀) (h3 : F.2.2.2 ∈ combManSimps K₀),
      ∃ t₁ ∈ K₁.tets,
        tetFinset t₁ = {eV₁ ⟨F.1, h0⟩, eV₁ ⟨F.2.1, h1⟩, eV₁ ⟨F.2.2.1, h2⟩, eV₁ ⟨F.2.2.2, h3⟩} := by
    intro t₀ F ht₀ hF4 hFlag h0 h1 h2 h3
    have hsub14 : F.1 ⊆ tetFinset t₀ :=
      hF4 ▸ Finset.Subset.trans hFlag.2.2.2.2.1
        (Finset.Subset.trans hFlag.2.2.2.2.2.1 hFlag.2.2.2.2.2.2)
    have hsub24 : F.2.1 ⊆ tetFinset t₀ :=
      hF4 ▸ Finset.Subset.trans hFlag.2.2.2.2.2.1 hFlag.2.2.2.2.2.2
    have hsub34 : F.2.2.1 ⊆ tetFinset t₀ := hF4 ▸ hFlag.2.2.2.2.2.2
    have hF_prod : F ∈ (tetFinset t₀).powerset ×ˢ
        ((tetFinset t₀).powerset ×ˢ ((tetFinset t₀).powerset ×ˢ {tetFinset t₀})) := by
      simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨hsub14, hsub24, hsub34, hF4⟩
    let flagsOfTet (s₄ : Finset (Fin K₀.n)) :=
      @Finset.filter _ IsCombFlag4 (Classical.decPred _)
        (s₄.powerset ×ˢ (s₄.powerset ×ˢ (s₄.powerset ×ˢ {s₄})))
    let allFlags := K₀.tets.toFinset.biUnion (fun t => flagsOfTet (tetFinset t))
    have hF_tet : F ∈ flagsOfTet (tetFinset t₀) :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hF_prod, hFlag⟩
    have hF : F ∈ allFlags :=
      Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀, hF_tet⟩
    let t_cand : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n :=
      if @decide (0 < det3Vec
          (K₁.pos (eV₁ ⟨F.2.1, h1⟩) - K₁.pos (eV₁ ⟨F.1, h0⟩))
          (K₁.pos (eV₁ ⟨F.2.2.1, h2⟩) - K₁.pos (eV₁ ⟨F.1, h0⟩))
          (K₁.pos (eV₁ ⟨F.2.2.2, h3⟩) - K₁.pos (eV₁ ⟨F.1, h0⟩))) (Classical.propDecidable _)
        then (eV₁ ⟨F.1, h0⟩, eV₁ ⟨F.2.1, h1⟩, eV₁ ⟨F.2.2.1, h2⟩, eV₁ ⟨F.2.2.2, h3⟩)
        else (eV₁ ⟨F.1, h0⟩, eV₁ ⟨F.2.2.1, h2⟩, eV₁ ⟨F.2.1, h1⟩, eV₁ ⟨F.2.2.2, h3⟩)
    have ht_cand_mem : t_cand ∈ K₁.tets := by
      change t_cand ∈ (combSd K₀).tets
      dsimp only [combSd]
      exact List.mem_map.mpr ⟨⟨F, hF⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    have ht_cand_set :
        tetFinset t_cand = {eV₁ ⟨F.1, h0⟩, eV₁ ⟨F.2.1, h1⟩, eV₁ ⟨F.2.2.1, h2⟩, eV₁ ⟨F.2.2.2, h3⟩} := by
      dsimp only [t_cand]
      split_ifs
      · rfl
      · ext x
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
        tauto
    exact ⟨t_cand, ht_cand_mem, ht_cand_set⟩

  
  
  
  have hClosedSimp : ∀ s : Finset (Fin K₁.n), IsClosed (simplexCarrier K₁.n s) := by
    intro s
    have hEq : simplexCarrier K₁.n s =
        (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
        {w : Fin K₁.n → ℝ | ∑ i : Fin K₁.n, w i = 1} ∩
        (⋂ i : Fin K₁.n, ⋂ (_ : i ∉ s), {w : Fin K₁.n → ℝ | w i = 0}) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun hw => ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const)
    exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const

  have hCompSimp : ∀ s : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n s) := by
    intro s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin K₁.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (hClosedSimp s) ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin K₁.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCompCarrier : IsCompact K₁.carrier := by
    have hEq : K₁.carrier = ⋃ t₁ ∈ K₁.tets.toFinset, simplexCarrier K₁.n (tetFinset t₁) := by
      ext w
      simp only [Set.mem_iUnion, List.mem_toFinset]
      exact ⟨fun ⟨t, ht, hw⟩ => ⟨t, ht, hw⟩, fun ⟨t, ht, hw⟩ => ⟨t, ht, hw⟩⟩
    rw [hEq]
    exact K₁.tets.toFinset.isCompact_biUnion fun t₁ _ => hCompSimp (tetFinset t₁)

  have : CompactSpace ↥K₁.carrier := isCompact_iff_compactSpace.mp hCompCarrier
  have hCont_gm : Continuous K₁.geomMap :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hBij_gm : Set.BijOn K₁.geomMap K₁.carrier W_core :=
    ⟨fun w hw => hImg_K1 ▸ Set.mem_image_of_mem K₁.geomMap hw,
     hInj_K1,
     fun y hy => by rwa [hImg_K1]⟩
  let e_gm : ↥K₁.carrier ≃ ↥W_core := Set.BijOn.equiv K₁.geomMap hBij_gm
  have hCont_egm : Continuous e_gm :=
    Continuous.subtype_mk (hCont_gm.comp continuous_subtype_val) (fun x => hBij_gm.mapsTo x.2)
  let h_gm : ↥K₁.carrier ≃ₜ ↥W_core := Continuous.homeoOfEquivCompactToT2 hCont_egm

  let w_of : R3 → (Fin K₁.n → ℝ) := fun y =>
    @dite _ (y ∈ W_core) (Classical.propDecidable _)
      (fun hy => (h_gm.symm ⟨y, hy⟩).1) (fun _ => 0)

  have hw_mem : ∀ y ∈ W_core, w_of y ∈ K₁.carrier ∧ K₁.geomMap (w_of y) = y := by
    intro y hy
    have hw_eq : w_of y = (h_gm.symm ⟨y, hy⟩).1 := by
      dsimp only [w_of]; simp only [hy, ↓reduceDIte]
    rw [hw_eq]
    refine ⟨(h_gm.symm ⟨y, hy⟩).2, ?_⟩
    have happ : h_gm (h_gm.symm ⟨y, hy⟩) = ⟨y, hy⟩ := h_gm.apply_symm_apply ⟨y, hy⟩
    exact congrArg Subtype.val happ

  have hCont_w : ContinuousOn w_of W_core := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom_eq : W_core.domRestrict w_of = fun x : ↥W_core => (h_gm.symm x).1 := by
      ext x i
      have hx : x.1 ∈ W_core := x.2
      change w_of x.1 i = (h_gm.symm x).1 i
      dsimp only [w_of]
      simp only [hx, ↓reduceDIte]
    rw [hdom_eq]
    exact continuous_subtype_val.comp h_gm.continuous_invFun

  have hw_left : ∀ w ∈ K₁.carrier, w_of (K₁.geomMap w) = w := by
    intro w hw
    have hy : K₁.geomMap w ∈ W_core := hBij_gm.mapsTo hw
    exact hInj_K1 (hw_mem _ hy).1 hw (hw_mem _ hy).2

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

  have hTetCramerHull : ∀ T : Tet3, 0 < tetDet T →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
    intro T hDet
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hn1_1 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
      dsimp [tetNormal1, tetDet]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn1_2 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by
      dsimp [tetNormal1]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn1_3 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
      dsimp [tetNormal1]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn2_1 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by
      dsimp [tetNormal2]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn2_2 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
      dsimp [tetNormal2, tetDet]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn2_3 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
      dsimp [tetNormal2]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn3_1 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by
      dsimp [tetNormal3]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn3_2 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by
      dsimp [tetNormal3]; rw [hCrossDot]; dsimp [det3Vec]; ring
    have hn3_3 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T :=
      hCrossDot _ _ _
    apply Set.Subset.antisymm
    · intro y hy
      have hy1 : inner ℝ (-tetNormal1 T) y ≤ inner ℝ (-tetNormal1 T) T.1 :=
        hy (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (List.Mem.head _)
      have hy2 : inner ℝ (-tetNormal2 T) y ≤ inner ℝ (-tetNormal2 T) T.1 :=
        hy (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (List.Mem.tail _ (List.Mem.head _))
      have hy3 : inner ℝ (-tetNormal3 T) y ≤ inner ℝ (-tetNormal3 T) T.1 :=
        hy (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have hy0 : inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
        hy (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      have hd1 : 0 ≤ inner ℝ (tetNormal1 T) (y - T.1) := by
        rw [inner_neg_left, inner_neg_left] at hy1
        rw [inner_sub_right]; linarith
      have hd2 : 0 ≤ inner ℝ (tetNormal2 T) (y - T.1) := by
        rw [inner_neg_left, inner_neg_left] at hy2
        rw [inner_sub_right]; linarith
      have hd3 : 0 ≤ inner ℝ (tetNormal3 T) (y - T.1) := by
        rw [inner_neg_left, inner_neg_left] at hy3
        rw [inner_sub_right]; linarith
      have hd0 : inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1) ≤ tetDet T := by
        have h0_sub : inner ℝ (tetNormal0 T) (y - T.1) ≤ tetDet T := by
          rw [inner_sub_right]; linarith
        dsimp [tetNormal0] at h0_sub
        rw [inner_add_left, inner_add_left] at h0_sub
        exact h0_sub
      let α₁ : ℝ := inner ℝ (tetNormal1 T) (y - T.1) / tetDet T
      let α₂ : ℝ := inner ℝ (tetNormal2 T) (y - T.1) / tetDet T
      let α₃ : ℝ := inner ℝ (tetNormal3 T) (y - T.1) / tetDet T
      let α₀ : ℝ := 1 - (α₁ + α₂ + α₃)
      have hα₁ : 0 ≤ α₁ := div_nonneg hd1 (le_of_lt hDet)
      have hα₂ : 0 ≤ α₂ := div_nonneg hd2 (le_of_lt hDet)
      have hα₃ : 0 ≤ α₃ := div_nonneg hd3 (le_of_lt hDet)
      have hα₀ : 0 ≤ α₀ := by
        have hsum_le : α₁ + α₂ + α₃ ≤ 1 := by
          dsimp [α₁, α₂, α₃]
          rw [← add_div, ← add_div]
          exact (div_le_one hDet).mpr hd0
        dsimp [α₀]; linarith
      have hy_cramer : tetDet T • (y - T.1) =
          inner ℝ (tetNormal1 T) (y - T.1) • (T.2.1 - T.1) +
          inner ℝ (tetNormal2 T) (y - T.1) • (T.2.2.1 - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1) • (T.2.2.2 - T.1) := by
        rw [hInnerR3 (tetNormal1 T), hInnerR3 (tetNormal2 T), hInnerR3 (tetNormal3 T)]
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
          rcases i with ⟨k, hk⟩
          have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk3 with rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        rcases hi with rfl | rfl | rfl <;>
        · change tetDet T * (y _ - T.1 _) =
            (_ * (y 0 - T.1 0) + _ * (y 1 - T.1 1) + _ * (y 2 - T.1 2)) * (T.2.1 _ - T.1 _) +
            (_ * (y 0 - T.1 0) + _ * (y 1 - T.1 1) + _ * (y 2 - T.1 2)) * (T.2.2.1 _ - T.1 _) +
            (_ * (y 0 - T.1 0) + _ * (y 1 - T.1 1) + _ * (y 2 - T.1 2)) * (T.2.2.2 _ - T.1 _)
          simp only [tetDet, det3Vec, tetNormal1, tetNormal2, tetNormal3,
            crossR3, BraidClosure.mkR3, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
          norm_num
          ring
      have hy_comb : y = α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2 := by
        have h1 : y - T.1 = α₁ • (T.2.1 - T.1) + α₂ • (T.2.2.1 - T.1) + α₃ • (T.2.2.2 - T.1) := by
          calc y - T.1
              = (tetDet T)⁻¹ • (tetDet T • (y - T.1)) := by
                  rw [inv_smul_smul₀ hDet_ne]
            _ = α₁ • (T.2.1 - T.1) + α₂ • (T.2.2.1 - T.1) + α₃ • (T.2.2.2 - T.1) := by
                  rw [hy_cramer, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
                  dsimp [α₁, α₂, α₃]
                  simp only [div_eq_inv_mul]
        have hT1 : T.1 = (α₀ + α₁ + α₂ + α₃) • T.1 := by
          have hsum1 : α₀ + α₁ + α₂ + α₃ = 1 := by dsimp [α₀]; ring
          rw [hsum1, one_smul]
        calc y = (y - T.1) + T.1 := (sub_add_cancel y T.1).symm
          _ = (α₁ • (T.2.1 - T.1) + α₂ • (T.2.2.1 - T.1) + α₃ • (T.2.2.2 - T.1)) +
              (α₀ + α₁ + α₂ + α₃) • T.1 := by rw [h1, ← hT1]
          _ = α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2 := by
              simp only [add_smul, smul_sub]
              abel
      let S : Set R3 := {T.1, T.2.1, T.2.2.1, T.2.2.2}
      have hCS : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      have hp0 : T.1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hp1 : T.2.1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hp2 : T.2.2.1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hp3 : T.2.2.2 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hα_sum : α₀ + α₁ + α₂ + α₃ = 1 := by dsimp [α₀]; ring
      rw [hy_comb]
      by_cases h01 : α₀ + α₁ = 0
      · have hα0z : α₀ = 0 := by linarith
        have hα1z : α₁ = 0 := by linarith
        have h23_1 : α₂ + α₃ = 1 := by linarith
        rw [hα0z, hα1z, zero_smul, zero_smul, add_zero, zero_add]
        exact hCS hp2 hp3 hα₂ hα₃ h23_1
      · by_cases h23 : α₂ + α₃ = 0
        · have hα2z : α₂ = 0 := by linarith
          have hα3z : α₃ = 0 := by linarith
          have h01_1 : α₀ + α₁ = 1 := by linarith
          rw [hα2z, hα3z, zero_smul, zero_smul, add_zero, add_zero]
          exact hCS hp0 hp1 hα₀ hα₁ h01_1
        · have h01_pos : 0 < α₀ + α₁ := lt_of_le_of_ne (by linarith) (Ne.symm h01)
          have h23_pos : 0 < α₂ + α₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
          have hq01 : (α₀ / (α₀ + α₁)) • T.1 + (α₁ / (α₀ + α₁)) • T.2.1 ∈ convexHull ℝ S :=
            hCS hp0 hp1 (div_nonneg hα₀ (le_of_lt h01_pos)) (div_nonneg hα₁ (le_of_lt h01_pos))
              (by rw [← add_div, div_self h01])
          have hq23 : (α₂ / (α₂ + α₃)) • T.2.2.1 + (α₃ / (α₂ + α₃)) • T.2.2.2 ∈ convexHull ℝ S :=
            hCS hp2 hp3 (div_nonneg hα₂ (le_of_lt h23_pos)) (div_nonneg hα₃ (le_of_lt h23_pos))
              (by rw [← add_div, div_self h23])
          have hq := hCS hq01 hq23 (le_of_lt h01_pos) (le_of_lt h23_pos) (by linarith)
          simpa only [smul_add, smul_smul, mul_div_cancel₀ _ h01, mul_div_cancel₀ _ h23,
            ← add_assoc] using hq
    · have hConvCell : Convex ℝ (polyCellSet (tetCell T)) := by
        intro x hx y hy a b ha hb hab p hp
        have hxp : inner ℝ p.1 x ≤ p.2 := hx p hp
        have hyp : inner ℝ p.1 y ≤ p.2 := hy p hp
        have hlin : inner ℝ p.1 (a • x + b • y) = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
          rw [hInnerR3, hInnerR3, hInnerR3]
          change p.1 0 * (a * x 0 + b * y 0) + p.1 1 * (a * x 1 + b * y 1) +
            p.1 2 * (a * x 2 + b * y 2) = _
          ring
        rw [hlin]
        calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
            ≤ a * p.2 + b * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hxp ha) (mul_le_mul_of_nonneg_left hyp hb)
          _ = (a + b) * p.2 := (add_mul a b p.2).symm
          _ = p.2 := by rw [hab, one_mul]
      have hMemOfBounds : ∀ y : R3,
          0 ≤ inner ℝ (tetNormal1 T) (y - T.1) →
          0 ≤ inner ℝ (tetNormal2 T) (y - T.1) →
          0 ≤ inner ℝ (tetNormal3 T) (y - T.1) →
          inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
            inner ℝ (tetNormal3 T) (y - T.1) ≤ tetDet T →
          y ∈ polyCellSet (tetCell T) := by
        intro y h1 h2 h3 h0 p hp
        simp only [tetCell, List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | hnil
        · rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h1; linarith
        · rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h2; linarith
        · rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h3; linarith
        · dsimp only [tetNormal0]
          rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left]
          rw [inner_sub_right, inner_sub_right, inner_sub_right] at h0
          linarith
        · cases hnil
      have hVertsIn : ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ⊆ polyCellSet (tetCell T) := by
        rintro _ (rfl | rfl | rfl | rfl)
        · exact hMemOfBounds T.1
            (by simp) (by simp) (by simp) (by simp [le_of_lt hDet])
        · exact hMemOfBounds T.2.1
            (by rw [hn1_1]; exact le_of_lt hDet)
            (by rw [hn2_1])
            (by rw [hn3_1])
            (by rw [hn1_1, hn2_1, hn3_1]; linarith)
        · exact hMemOfBounds T.2.2.1
            (by rw [hn1_2])
            (by rw [hn2_2]; exact le_of_lt hDet)
            (by rw [hn3_2])
            (by rw [hn1_2, hn2_2, hn3_2]; linarith)
        · exact hMemOfBounds T.2.2.2
            (by rw [hn1_3])
            (by rw [hn2_3])
            (by rw [hn3_3]; exact le_of_lt hDet)
            (by rw [hn1_3, hn2_3, hn3_3]; linarith)
      exact convexHull_min hVertsIn hConvCell

  have hBaryGeomSum : ∀ (s : Finset (Fin K₁.n)) (w : Fin K₁.n → ℝ),
      w ∈ simplexCarrier K₁.n s →
      (∑ u ∈ s, w u = 1) ∧ K₁.geomMap w = ∑ u ∈ s, w u • K₁.pos u := by
    intro s w hw
    constructor
    · calc ∑ u ∈ s, w u = ∑ u : Fin K₁.n, w u :=
            Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => hw.2.2 u hu)
        _ = 1 := hw.2.1
    · dsimp only [CombMan3.geomMap]
      exact (Finset.sum_subset (Finset.subset_univ s)
        (fun u _ hu => by rw [hw.2.2 u hu, zero_smul])).symm

  have hTetCellAndCramer : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
      ∀ c : Fin K₁.n → ℝ,
        ∃ a : R3 × ℝ, ∀ y ∈ polyCellSet (tetCell T),
          (∑ u : Fin K₁.n, c u * w_of y u) = inner ℝ a.1 y + a.2 := by
    intro t₁ ht₁ T
    have hDet : 0 < tetDet T := (hTet1 t₁ ht₁).1
    have hConvEq : polyCellSet (tetCell T) =
        convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) :=
      hTetCramerHull T hDet
    have hCellEq : polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
      rw [hConvEq]
      apply Set.Subset.antisymm
      · let L_gm : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 :=
          { toFun := K₁.geomMap
            map_add' := fun x y => by simp [CombMan3.geomMap, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r x => by simp [CombMan3.geomMap, mul_smul, Finset.smul_sum] }
        have hConvSimp : Convex ℝ (simplexCarrier K₁.n (tetFinset t₁)) := by
          intro x hx y hy a b ha hb hab
          refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_,
            fun i hi => ?_⟩
          · change ∑ i : Fin K₁.n, (a * x i + b * y i) = 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                hx.2.1, hy.2.1, mul_one, mul_one, hab]
          · change a * x i + b * y i = 0
            rw [hx.2.2 i hi, hy.2.2 i hi, mul_zero, mul_zero, add_zero]
        have hPosIn : ∀ u ∈ tetFinset t₁,
            K₁.pos u ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
          intro u hu
          refine ⟨Pi.single u (1 : ℝ), ⟨fun i => ?_, by simp, fun i hi => ?_⟩, ?_⟩
          · by_cases h : i = u <;> simp [h]
          · have hne : i ≠ u := fun h => hi (h ▸ hu); simp [hne]
          · simp [CombMan3.geomMap, Pi.single_apply]
        have hSubVerts : ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ⊆
            K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
          rintro _ (rfl | rfl | rfl | rfl)
          · exact hPosIn t₁.1 (by simp [tetFinset])
          · exact hPosIn t₁.2.1 (by simp [tetFinset])
          · exact hPosIn t₁.2.2.1 (by simp [tetFinset])
          · exact hPosIn t₁.2.2.2 (by simp [tetFinset])
        exact convexHull_min hSubVerts (hConvSimp.linear_image L_gm)
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨hw_sum, hw_geom⟩ := hBaryGeomSum (tetFinset t₁) w hw
        rw [hw_geom]
        refine (convex_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)).sum_mem
          (fun u _ => hw.1 u) hw_sum (fun u hu => subset_convexHull ℝ _ ?_)
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp [T]
    refine ⟨hCellEq, fun c => ?_⟩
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
    have hCardExpand : ∀ {M : Type} [AddCommMonoid M] (f : Fin K₁.n → M),
        ∑ v ∈ tetFinset t₁, f v = f t₁.1 + f t₁.2.1 + f t₁.2.2.1 + f t₁.2.2.2 := by
      intro M _ f
      dsimp [tetFinset]
      rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
          Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_insert (by simp [hne23]),
          Finset.sum_singleton]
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
    let a_vec : R3 :=
      (1 / tetDet T) •
        (-(c t₁.1) • tetNormal0 T + c t₁.2.1 • tetNormal1 T +
          c t₁.2.2.1 • tetNormal2 T + c t₁.2.2.2 • tetNormal3 T)
    let a_const : ℝ := c t₁.1 - inner ℝ a_vec T.1
    refine ⟨(a_vec, a_const), fun y hy => ?_⟩
    rw [hCellEq] at hy
    rcases hy with ⟨w, hw, rfl⟩
    have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw⟩
    rw [hw_left w hw_car]
    obtain ⟨hw_sum, hw_geom⟩ := hBaryGeomSum (tetFinset t₁) w hw
    have hw_sum4 : w t₁.1 + w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2 = 1 := by
      rw [← hCardExpand w]; exact hw_sum
    have hy_diff : K₁.geomMap w - T.1 =
        w t₁.2.1 • (T.2.1 - T.1) + w t₁.2.2.1 • (T.2.2.1 - T.1) +
          w t₁.2.2.2 • (T.2.2.2 - T.1) := by
      rw [hw_geom, hCardExpand (fun u => w u • K₁.pos u)]
      have h1_smul : T.1 = (w t₁.1 + w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2) • T.1 := by
        rw [hw_sum4, one_smul]
      conv_lhs => rhs; rw [h1_smul]
      dsimp only [T]
      simp only [add_smul, smul_sub]
      abel
    have hid1 : inner ℝ (tetNormal1 T) (K₁.geomMap w - T.1) = w t₁.2.1 * tetDet T := by
      rw [hy_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn1_v1, hn1_v2, hn1_v3]; ring
    have hid2 : inner ℝ (tetNormal2 T) (K₁.geomMap w - T.1) = w t₁.2.2.1 * tetDet T := by
      rw [hy_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn2_v1, hn2_v2, hn2_v3]; ring
    have hid3 : inner ℝ (tetNormal3 T) (K₁.geomMap w - T.1) = w t₁.2.2.2 * tetDet T := by
      rw [hy_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn3_v1, hn3_v2, hn3_v3]; ring
    have hid0 : inner ℝ (tetNormal0 T) (K₁.geomMap w - T.1) =
        (w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2) * tetDet T := by
      dsimp [tetNormal0]
      rw [inner_add_left, inner_add_left, hid1, hid2, hid3]; ring
    have hLHS : ∑ u : Fin K₁.n, c u * w u =
        c t₁.1 * w t₁.1 + c t₁.2.1 * w t₁.2.1 + c t₁.2.2.1 * w t₁.2.2.1 +
          c t₁.2.2.2 * w t₁.2.2.2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t₁))
            (fun u _ hu => by rw [hw.2.2 u hu, mul_zero]),
          hCardExpand (fun u => c u * w u)]
    have hRHS_sub : inner ℝ a_vec (K₁.geomMap w) + a_const =
        c t₁.1 + inner ℝ a_vec (K₁.geomMap w - T.1) := by
      dsimp only [a_const]
      rw [inner_sub_right]
      ring
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hInner_avec : inner ℝ a_vec (K₁.geomMap w - T.1) =
        -(c t₁.1) * (w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2) +
          c t₁.2.1 * w t₁.2.1 + c t₁.2.2.1 * w t₁.2.2.1 + c t₁.2.2.2 * w t₁.2.2.2 := by
      dsimp only [a_vec]
      rw [real_inner_smul_left, inner_add_left, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, hid0, hid1, hid2, hid3]
      field_simp [hDet_ne]
    have hw1 : w t₁.1 = 1 - (w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2) := by linarith [hw_sum4]
    rw [hLHS, hRHS_sub, hInner_avec, hw1]
    ring

  
  
  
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

  have hSimpMemNe : ∀ s ∈ combManSimps K₀, s.Nonempty := by
    intro s hs
    rcases Finset.mem_biUnion.mp hs with ⟨_, _, hs_er⟩
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs_er).1

  let ι_sd : (Fin K₁.n → ℝ) → (Fin K₀.n → ℝ) :=
    fun w j => ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (eV₁.symm u).1 j

  have hGeomIota : ∀ w : Fin K₁.n → ℝ, K₀.geomMap (ι_sd w) = K₁.geomMap w := by
    intro w
    calc K₀.geomMap (ι_sd w)
        = ∑ j : Fin K₀.n,
            (∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (eV₁.symm u).1 j) • K₀.pos j := rfl
      _ = ∑ j : Fin K₀.n,
            ∑ u : Fin K₁.n, w u • (simpBarycenter K₀.n (eV₁.symm u).1 j • K₀.pos j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun u _ => mul_smul _ _ _
      _ = ∑ u : Fin K₁.n,
            ∑ j : Fin K₀.n, w u • (simpBarycenter K₀.n (eV₁.symm u).1 j • K₀.pos j) :=
          Finset.sum_comm
      _ = ∑ u : Fin K₁.n, w u • K₁.pos u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.smul_sum, hSD1 u]
          rfl
      _ = K₁.geomMap w := rfl

  have hIotaCarrier : ∀ (w : Fin K₁.n → ℝ) (s_top : Finset (Fin K₀.n)),
      (∀ u : Fin K₁.n, 0 ≤ w u) →
      (∑ u : Fin K₁.n, w u = 1) →
      (∀ u : Fin K₁.n, 0 < w u → (eV₁.symm u).1 ⊆ s_top) →
      ι_sd w ∈ simplexCarrier K₀.n s_top := by
    intro w s_top hw_nn hw_sum hw_supp
    have hBaryU : ∀ u : Fin K₁.n,
        simpBarycenter K₀.n (eV₁.symm u).1 ∈ simplexCarrier K₀.n (eV₁.symm u).1 :=
      fun u => hSimpBaryMem _ (hSimpMemNe _ (eV₁.symm u).2)
    refine ⟨fun j => Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) ((hBaryU u).1 j),
      ?_, fun j hj => ?_⟩
    · dsimp only [ι_sd]
      rw [Finset.sum_comm]
      calc ∑ u : Fin K₁.n, ∑ j : Fin K₀.n, w u * simpBarycenter K₀.n (eV₁.symm u).1 j
          = ∑ u : Fin K₁.n, w u * (∑ j : Fin K₀.n, simpBarycenter K₀.n (eV₁.symm u).1 j) := by
              refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ u : Fin K₁.n, w u := by
              refine Finset.sum_congr rfl fun u _ => by rw [(hBaryU u).2.1, mul_one]
        _ = 1 := hw_sum
    · dsimp only [ι_sd]
      refine Finset.sum_eq_zero fun u _ => ?_
      rcases eq_or_lt_of_le (hw_nn u) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hj_not : j ∉ (eV₁.symm u).1 := fun hju => hj (hw_supp u hpos hju)
        rw [(hBaryU u).2.2 j hj_not, mul_zero]

  have hChainSubOfCard : ∀ (F : Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
      Finset (Fin K₀.n) × Finset (Fin K₀.n)),
      IsCombFlag4 F →
      ∀ a b : Finset (Fin K₀.n),
        (a = F.1 ∨ a = F.2.1 ∨ a = F.2.2.1 ∨ a = F.2.2.2) →
        (b = F.1 ∨ b = F.2.1 ∨ b = F.2.2.1 ∨ b = F.2.2.2) →
        a.card ≤ b.card → a ⊆ b := by
    intro F hFlag a b ha hb hcard
    obtain ⟨hc1, hc2, hc3, hc4, h12, h23, h34⟩ := hFlag
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · exact Finset.Subset.rfl
    · exact h12
    · exact Finset.Subset.trans h12 h23
    · exact Finset.Subset.trans h12 (Finset.Subset.trans h23 h34)
    · omega
    · exact Finset.Subset.rfl
    · exact h23
    · exact Finset.Subset.trans h23 h34
    · omega
    · omega
    · exact Finset.Subset.rfl
    · exact h34
    · omega
    · omega
    · omega
    · exact Finset.Subset.rfl

  
  have hP2a : ∀ w ∈ K₁.carrier, (∑ u ∈ Finset.univ \ V_S₁, w u) < 1 →
      K₁.geomMap
        (fun u => if u ∈ V_S₁ then w u / (1 - ∑ v ∈ Finset.univ \ V_S₁, w v) else 0) ∈ F_core := by
    rintro w ⟨t₁, ht₁, hw⟩ h_lt
    let α : ℝ := ∑ v ∈ Finset.univ \ V_S₁, w v
    have h1α_pos : 0 < 1 - α := by dsimp [α]; linarith
    have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
    have hsum_VS1 : ∑ u ∈ V_S₁, w u = 1 - α := by
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := w)
      dsimp [α]; linarith [hw.2.1]
    have hInter_ne : (tetFinset t₁ ∩ V_S₁).Nonempty := by
      by_contra hnot
      have hEmpty : tetFinset t₁ ∩ V_S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      have hz : ∑ u ∈ V_S₁, w u = 0 := by
        refine Finset.sum_eq_zero fun u hu => hw.2.2 u fun hut => ?_
        have hmem : u ∈ tetFinset t₁ ∩ V_S₁ := Finset.mem_inter.mpr ⟨hut, hu⟩
        rw [hEmpty] at hmem
        exact Finset.notMem_empty u hmem
      linarith
    obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
      Finset.exists_max_image (tetFinset t₁ ∩ V_S₁) (fun u => ((eV₁.symm u).1).card) hInter_ne
    obtain ⟨_, F, _, _, hFlag, hMemF⟩ := hSD2 t₁ ht₁
    let s_max : Finset (Fin K₀.n) := (eV₁.symm u_max).1
    have hs_max_mem : s_max ∈ combManSimps K₀ := (eV₁.symm u_max).2
    have hu_max_tet : u_max ∈ tetFinset t₁ := (Finset.mem_inter.mp hu_max_mem).1
    have hu_max_VS1 : u_max ∈ V_S₁ := (Finset.mem_inter.mp hu_max_mem).2
    have hs_max_sub : s_max ⊆ V_S₀ := (Finset.mem_filter.mp hu_max_VS1).2
    let w' : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then w u / (1 - α) else 0
    have hw'_nn : ∀ u : Fin K₁.n, 0 ≤ w' u := by
      intro u; dsimp [w']; split_ifs
      · exact div_nonneg (hw.1 u) (le_of_lt h1α_pos)
      · exact le_rfl
    have hw'_sum : ∑ u : Fin K₁.n, w' u = 1 := by
      dsimp [w']
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.sum_div, hsum_VS1, div_self h1α_ne]
    have hw'_supp : ∀ u : Fin K₁.n, 0 < w' u → (eV₁.symm u).1 ⊆ s_max := by
      intro u hpos
      dsimp [w'] at hpos
      split_ifs at hpos with hu_VS1
      · have hwu_pos : 0 < w u := by
          by_contra hle
          have hwu_le : w u ≤ 0 := not_lt.mp hle
          have hdiv_le : w u / (1 - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hwu_le (le_of_lt h1α_pos)
          linarith
        have hu_tet : u ∈ tetFinset t₁ := by
          by_contra hnot
          have hz := hw.2.2 u hnot
          linarith
        have hcard_le : ((eV₁.symm u).1).card ≤ s_max.card :=
          hu_max u (Finset.mem_inter.mpr ⟨hu_tet, hu_VS1⟩)
        exact hChainSubOfCard F hFlag (eV₁.symm u).1 s_max
          ((hMemF u).mp hu_tet) ((hMemF u_max).mp hu_max_tet) hcard_le
      · linarith
    have hIotaMem : ι_sd w' ∈ simplexCarrier K₀.n s_max :=
      hIotaCarrier w' s_max hw'_nn hw'_sum hw'_supp
    have hSubF : K₀.geomMap '' simplexCarrier K₀.n s_max ⊆ F_core :=
      (hVS0_full s_max hs_max_mem).mp hs_max_sub
    change K₁.geomMap w' ∈ F_core
    rw [← hGeomIota w']
    exact hSubF ⟨ι_sd w', hIotaMem, rfl⟩

  
  have hP2b : ∀ y ∈ F_core, ∃ w ∈ K₁.carrier,
      K₁.geomMap w = y ∧ ∑ u ∈ Finset.univ \ V_S₁, w u = 0 := by
    intro y hyF
    obtain ⟨s, hs_mem, hs_sub_VS0, z, hz, rfl⟩ := hF_simps y hyF
    let u_s : Fin K₁.n := eV₁ ⟨s, hs_mem⟩
    obtain ⟨t_cov, ht_cov, hu_s_mem⟩ := hVertCov u_s
    obtain ⟨t₀, F₀, ht₀, hF₀_4, hFlag₀, hMemF₀⟩ := hSD2 t_cov ht_cov
    let s₄ : Finset (Fin K₀.n) := tetFinset t₀
    have hs₄_card : s₄.card = 4 := by
      dsimp only [s₄]
      rw [← hF₀_4]
      exact hFlag₀.2.2.2.1
    have hs_sub_s4 : s ⊆ s₄ := by
      have hus_F₀ := (hMemF₀ u_s).mp hu_s_mem
      have hus_eq : (eV₁.symm u_s).1 = s := by simp [u_s]
      rw [hus_eq] at hus_F₀
      dsimp only [s₄]
      rw [← hF₀_4]
      rcases hus_F₀ with h | h | h | h
      · rw [h]
        exact Finset.Subset.trans hFlag₀.2.2.2.2.1
          (Finset.Subset.trans hFlag₀.2.2.2.2.2.1 hFlag₀.2.2.2.2.2.2)
      · rw [h]
        exact Finset.Subset.trans hFlag₀.2.2.2.2.2.1 hFlag₀.2.2.2.2.2.2
      · rw [h]
        exact hFlag₀.2.2.2.2.2.2
      · intro x hx; rwa [h] at hx
    have hs₄_ne : s₄.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀_s4, ha₀_max⟩ := Finset.exists_max_image s₄ z hs₄_ne
    let r₃ : Finset (Fin K₀.n) := s₄.erase a₀
    have hr₃_card : r₃.card = 3 := by
      rw [Finset.card_erase_of_mem ha₀_s4, hs₄_card]
    obtain ⟨a₁, ha₁_r3, ha₁_max⟩ :=
      Finset.exists_max_image r₃ z (Finset.card_pos.mp (by omega))
    have ha₁_ne0 : a₁ ≠ a₀ := (Finset.mem_erase.mp ha₁_r3).1
    have ha₁_s4 : a₁ ∈ s₄ := (Finset.mem_erase.mp ha₁_r3).2
    let r₂ : Finset (Fin K₀.n) := r₃.erase a₁
    have hr₂_card : r₂.card = 2 := by
      rw [Finset.card_erase_of_mem ha₁_r3, hr₃_card]
    obtain ⟨a₂, ha₂_r2, ha₂_max⟩ :=
      Finset.exists_max_image r₂ z (Finset.card_pos.mp (by omega))
    have ha₂_ne1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_r2).1
    have ha₂_r3 : a₂ ∈ r₃ := (Finset.mem_erase.mp ha₂_r2).2
    have ha₂_ne0 : a₂ ≠ a₀ := (Finset.mem_erase.mp ha₂_r3).1
    have ha₂_s4 : a₂ ∈ s₄ := (Finset.mem_erase.mp ha₂_r3).2
    let r₁ : Finset (Fin K₀.n) := r₂.erase a₂
    have hr₁_card : r₁.card = 1 := by
      rw [Finset.card_erase_of_mem ha₂_r2, hr₂_card]
    obtain ⟨a₃, hr₁_eq⟩ := Finset.card_eq_one.mp hr₁_card
    have ha₃_r1 : a₃ ∈ r₁ := by rw [hr₁_eq]; exact Finset.mem_singleton_self a₃
    have ha₃_ne2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃_r1).1
    have ha₃_r2 : a₃ ∈ r₂ := (Finset.mem_erase.mp ha₃_r1).2
    have ha₃_ne1 : a₃ ≠ a₁ := (Finset.mem_erase.mp ha₃_r2).1
    have ha₃_r3 : a₃ ∈ r₃ := (Finset.mem_erase.mp ha₃_r2).2
    have ha₃_ne0 : a₃ ≠ a₀ := (Finset.mem_erase.mp ha₃_r3).1
    have ha₃_s4 : a₃ ∈ s₄ := (Finset.mem_erase.mp ha₃_r3).2
    have hz01 : z a₁ ≤ z a₀ := ha₀_max a₁ ha₁_s4
    have hz12 : z a₂ ≤ z a₁ := ha₁_max a₂ ha₂_r3
    have hz23 : z a₃ ≤ z a₂ := ha₂_max a₃ ha₃_r2
    have hz3_nn : 0 ≤ z a₃ := hz.1 a₃
    let c₁ : Finset (Fin K₀.n) := {a₀}
    let c₂ : Finset (Fin K₀.n) := {a₀, a₁}
    let c₃ : Finset (Fin K₀.n) := {a₀, a₁, a₂}
    let c₄ : Finset (Fin K₀.n) := {a₀, a₁, a₂, a₃}
    have hc₁_card : c₁.card = 1 := Finset.card_singleton a₀
    have hc₂_card : c₂.card = 2 := by
      dsimp [c₂]
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha₁_ne0]), Finset.card_singleton]
    have hc₃_card : c₃.card = 3 := by
      dsimp [c₃]
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha₁_ne0, Ne.symm ha₂_ne0]),
          Finset.card_insert_of_notMem (by simp [Ne.symm ha₂_ne1]),
          Finset.card_singleton]
    have hc₄_card : c₄.card = 4 := by
      dsimp [c₄]
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha₁_ne0, Ne.symm ha₂_ne0, Ne.symm ha₃_ne0]),
          Finset.card_insert_of_notMem (by simp [Ne.symm ha₂_ne1, Ne.symm ha₃_ne1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm ha₃_ne2]),
          Finset.card_singleton]
    have hc₄_sub_s4 : c₄ ⊆ s₄ := by
      intro x hx
      simp only [c₄, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha₀_s4
      · exact ha₁_s4
      · exact ha₂_s4
      · exact ha₃_s4
    have hc₄_eq_s4 : c₄ = s₄ :=
      Finset.eq_of_subset_of_card_le hc₄_sub_s4 (by omega)
    have hc₁_sub_c₂ : c₁ ⊆ c₂ := by
      intro x hx; simp only [c₁, c₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; left; exact hx
    have hc₂_sub_c₃ : c₂ ⊆ c₃ := by
      intro x hx; simp only [c₂, c₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hc₃_sub_c₄ : c₃ ⊆ c₄ := by
      intro x hx; simp only [c₃, c₄, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hFlagC : IsCombFlag4 (c₁, c₂, c₃, c₄) :=
      ⟨hc₁_card, hc₂_card, hc₃_card, hc₄_card, hc₁_sub_c₂, hc₂_sub_c₃, hc₃_sub_c₄⟩
    have hInSimps : ∀ c : Finset (Fin K₀.n), c.Nonempty → c ⊆ s₄ → c ∈ combManSimps K₀ := by
      intro c hc_ne hc_sub
      exact Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀,
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hc_ne,
          Finset.mem_powerset.mpr hc_sub⟩⟩
    have hc₁_mem : c₁ ∈ combManSimps K₀ :=
      hInSimps c₁ (Finset.card_pos.mp (by omega))
        (Finset.Subset.trans hc₁_sub_c₂ (Finset.Subset.trans hc₂_sub_c₃ (hc₄_eq_s4 ▸ hc₃_sub_c₄)))
    have hc₂_mem : c₂ ∈ combManSimps K₀ :=
      hInSimps c₂ (Finset.card_pos.mp (by omega))
        (Finset.Subset.trans hc₂_sub_c₃ (hc₄_eq_s4 ▸ hc₃_sub_c₄))
    have hc₃_mem : c₃ ∈ combManSimps K₀ :=
      hInSimps c₃ (Finset.card_pos.mp (by omega)) (hc₄_eq_s4 ▸ hc₃_sub_c₄)
    have hc₄_mem : c₄ ∈ combManSimps K₀ :=
      hInSimps c₄ (Finset.card_pos.mp (by omega)) (le_of_eq hc₄_eq_s4)
    obtain ⟨t₁, ht₁, htet₁_eq⟩ :=
      hSD3 t₀ (c₁, c₂, c₃, c₄) ht₀ hc₄_eq_s4 hFlagC hc₁_mem hc₂_mem hc₃_mem hc₄_mem
    let u₁ : Fin K₁.n := eV₁ ⟨c₁, hc₁_mem⟩
    let u₂ : Fin K₁.n := eV₁ ⟨c₂, hc₂_mem⟩
    let u₃ : Fin K₁.n := eV₁ ⟨c₃, hc₃_mem⟩
    let u₄ : Fin K₁.n := eV₁ ⟨c₄, hc₄_mem⟩
    let lam₁ : ℝ := z a₀ - z a₁
    let lam₂ : ℝ := 2 * (z a₁ - z a₂)
    let lam₃ : ℝ := 3 * (z a₂ - z a₃)
    let lam₄ : ℝ := 4 * z a₃
    have hlam1_nn : 0 ≤ lam₁ := by dsimp [lam₁]; linarith
    have hlam2_nn : 0 ≤ lam₂ := by dsimp [lam₂]; linarith
    have hlam3_nn : 0 ≤ lam₃ := by dsimp [lam₃]; linarith
    have hlam4_nn : 0 ≤ lam₄ := by dsimp [lam₄]; linarith
    have hz_sum4 : z a₀ + z a₁ + z a₂ + z a₃ = 1 := by
      have h1 : ∑ j ∈ c₄, z j = z a₀ + z a₁ + z a₂ + z a₃ := by
        dsimp [c₄]
        rw [Finset.sum_insert (by simp [Ne.symm ha₁_ne0, Ne.symm ha₂_ne0, Ne.symm ha₃_ne0]),
            Finset.sum_insert (by simp [Ne.symm ha₂_ne1, Ne.symm ha₃_ne1]),
            Finset.sum_insert (by simp [Ne.symm ha₃_ne2]),
            Finset.sum_singleton]
        ring
      have h2 : ∑ j ∈ c₄, z j = ∑ j : Fin K₀.n, z j := by
        refine Finset.sum_subset (Finset.subset_univ c₄) fun j _ hj_not => ?_
        exact hz.2.2 j (fun hjs => hj_not (hc₄_eq_s4.symm ▸ hs_sub_s4 hjs))
      linarith [h1, h2, hz.2.1]
    have hlam_sum : lam₁ + lam₂ + lam₃ + lam₄ = 1 := by
      dsimp [lam₁, lam₂, lam₃, lam₄]; linarith [hz_sum4]
    let w : Fin K₁.n → ℝ :=
      lam₁ • Pi.single u₁ 1 + lam₂ • Pi.single u₂ 1 +
        lam₃ • Pi.single u₃ 1 + lam₄ • Pi.single u₄ 1
    have hw_tet : w ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨fun u => ?_, ?_, fun u hu_not => ?_⟩
      · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs1 : 0 ≤ (Pi.single u₁ (1 : ℝ) : Fin K₁.n → ℝ) u := by
          by_cases h : u = u₁ <;> simp [h]
        have hs2 : 0 ≤ (Pi.single u₂ (1 : ℝ) : Fin K₁.n → ℝ) u := by
          by_cases h : u = u₂ <;> simp [h]
        have hs3 : 0 ≤ (Pi.single u₃ (1 : ℝ) : Fin K₁.n → ℝ) u := by
          by_cases h : u = u₃ <;> simp [h]
        have hs4 : 0 ≤ (Pi.single u₄ (1 : ℝ) : Fin K₁.n → ℝ) u := by
          by_cases h : u = u₄ <;> simp [h]
        linarith [mul_nonneg hlam1_nn hs1, mul_nonneg hlam2_nn hs2,
                  mul_nonneg hlam3_nn hs3, mul_nonneg hlam4_nn hs4]
      · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          Fintype.sum_pi_single', mul_one]
        exact hlam_sum
      · rw [htet₁_eq] at hu_not
        change u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) at hu_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        obtain ⟨hne1, hne2, hne3, hne4⟩ := hu_not
        dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
            Pi.single_eq_of_ne hne3, Pi.single_eq_of_ne hne4]
        ring
    have he1 : (eV₁.symm u₁).1 = c₁ := by simp [u₁]
    have he2 : (eV₁.symm u₂).1 = c₂ := by simp [u₂]
    have he3 : (eV₁.symm u₃).1 = c₃ := by simp [u₃]
    have he4 : (eV₁.symm u₄).1 = c₄ := by simp [u₄]
    have hIota_eq_z : ι_sd w = z := by
      ext j
      dsimp only [ι_sd, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hsingle_sum : ∀ (u₀ : Fin K₁.n) (g : Fin K₁.n → ℝ),
          ∑ u : Fin K₁.n, (Pi.single u₀ (1 : ℝ) : Fin K₁.n → ℝ) u * g u = g u₀ := by
        intro u₀ g
        rw [Finset.sum_eq_single u₀]
        · simp
        · intro u _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact False.elim (h (Finset.mem_univ u₀))
      rw [hsingle_sum u₁, hsingle_sum u₂, hsingle_sum u₃, hsingle_sum u₄]
      rw [he1, he2, he3, he4]
      dsimp only [simpBarycenter]
      rw [hc₁_card, hc₂_card, hc₃_card, hc₄_card]
      norm_num
      by_cases hj0 : j = a₀
      · rw [hj0]
        have m1 : a₀ ∈ c₁ := by simp [c₁]
        have m2 : a₀ ∈ c₂ := by simp [c₂]
        have m3 : a₀ ∈ c₃ := by simp [c₃]
        have m4 : a₀ ∈ c₄ := by simp [c₄]
        simp only [m1, m2, m3, m4, ↓reduceIte]
        dsimp [lam₁, lam₂, lam₃, lam₄]; ring
      · by_cases hj1 : j = a₁
        · rw [hj1]
          have m1 : a₁ ∉ c₁ := Finset.notMem_singleton.mpr ha₁_ne0
          have m2 : a₁ ∈ c₂ := by simp [c₂]
          have m3 : a₁ ∈ c₃ := by simp [c₃]
          have m4 : a₁ ∈ c₄ := by simp [c₄]
          simp only [m1, m2, m3, m4, ↓reduceIte]
          dsimp [lam₁, lam₂, lam₃, lam₄]; ring
        · by_cases hj2 : j = a₂
          · rw [hj2]
            have m1 : a₂ ∉ c₁ := Finset.notMem_singleton.mpr ha₂_ne0
            have m2 : a₂ ∉ c₂ := by
              simp only [c₂, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ha₂_ne0, ha₂_ne1⟩
            have m3 : a₂ ∈ c₃ := by simp [c₃]
            have m4 : a₂ ∈ c₄ := by simp [c₄]
            simp only [m1, m2, m3, m4, ↓reduceIte]
            dsimp [lam₁, lam₂, lam₃, lam₄]; ring
          · by_cases hj3 : j = a₃
            · rw [hj3]
              have m1 : a₃ ∉ c₁ := Finset.notMem_singleton.mpr ha₃_ne0
              have m2 : a₃ ∉ c₂ := by
                simp only [c₂, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨ha₃_ne0, ha₃_ne1⟩
              have m3 : a₃ ∉ c₃ := by
                simp only [c₃, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨ha₃_ne0, ha₃_ne1, ha₃_ne2⟩
              have m4 : a₃ ∈ c₄ := by simp [c₄]
              simp only [m1, m2, m3, m4, ↓reduceIte]
              dsimp [lam₁, lam₂, lam₃, lam₄]; ring
            · have m1 : j ∉ c₁ := Finset.notMem_singleton.mpr hj0
              have m2 : j ∉ c₂ := by
                simp only [c₂, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hj0, hj1⟩
              have m3 : j ∉ c₃ := by
                simp only [c₃, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hj0, hj1, hj2⟩
              have m4 : j ∉ c₄ := by
                simp only [c₄, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hj0, hj1, hj2, hj3⟩
              have hj_not_s : j ∉ s := fun hjs => m4 (hc₄_eq_s4.symm ▸ hs_sub_s4 hjs)
              simp only [m1, m2, m3, m4, ↓reduceIte]
              rw [hz.2.2 j hj_not_s]
              ring
    have hOutVS0_zero : ∀ x : Fin K₀.n, x ∉ V_S₀ → z x = 0 :=
      fun x hxV => hz.2.2 x (fun hxs => hxV (hs_sub_VS0 hxs))
    have hw_out_zero : ∑ u ∈ Finset.univ \ V_S₁, w u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu_not : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
      have hnsub : ¬ ((eV₁.symm u).1 ⊆ V_S₀) := by
        intro hsub
        exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub⟩)
      dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht1 : lam₁ * (Pi.single u₁ (1 : ℝ) : Fin K₁.n → ℝ) u = 0 := by
        by_cases h : u = u₁
        · have hc_nsub : ¬ (c₁ ⊆ V_S₀) := fun hsub => hnsub (by rw [h, he1]; exact hsub)
          have ha0_not : a₀ ∉ V_S₀ := fun ha0 => hc_nsub (Finset.singleton_subset_iff.mpr ha0)
          have hz0 : z a₀ = 0 := hOutVS0_zero a₀ ha0_not
          have hlam0 : lam₁ = 0 := by dsimp [lam₁]; linarith [hz.1 a₁, hz01, hz0]
          rw [hlam0, zero_mul]
        · simp [Pi.single_eq_of_ne h]
      have ht2 : lam₂ * (Pi.single u₂ (1 : ℝ) : Fin K₁.n → ℝ) u = 0 := by
        by_cases h : u = u₂
        · have hc_nsub : ¬ (c₂ ⊆ V_S₀) := fun hsub => hnsub (by rw [h, he2]; exact hsub)
          obtain ⟨x, hx_c, hx_not⟩ := Finset.not_subset.mp hc_nsub
          have hz_x : z x = 0 := hOutVS0_zero x hx_not
          simp only [c₂, Finset.mem_insert, Finset.mem_singleton] at hx_c
          have hza1_0 : z a₁ = 0 := by
            rcases hx_c with hx | hx <;> rw [hx] at hz_x
            · linarith [hz.1 a₁, hz01, hz_x]
            · exact hz_x
          have hlam0 : lam₂ = 0 := by dsimp [lam₂]; linarith [hz.1 a₂, hz12, hza1_0]
          rw [hlam0, zero_mul]
        · simp [Pi.single_eq_of_ne h]
      have ht3 : lam₃ * (Pi.single u₃ (1 : ℝ) : Fin K₁.n → ℝ) u = 0 := by
        by_cases h : u = u₃
        · have hc_nsub : ¬ (c₃ ⊆ V_S₀) := fun hsub => hnsub (by rw [h, he3]; exact hsub)
          obtain ⟨x, hx_c, hx_not⟩ := Finset.not_subset.mp hc_nsub
          have hz_x : z x = 0 := hOutVS0_zero x hx_not
          simp only [c₃, Finset.mem_insert, Finset.mem_singleton] at hx_c
          have hza2_0 : z a₂ = 0 := by
            rcases hx_c with hx | hx | hx <;> rw [hx] at hz_x
            · linarith [hz.1 a₂, hz01, hz12, hz_x]
            · linarith [hz.1 a₂, hz12, hz_x]
            · exact hz_x
          have hlam0 : lam₃ = 0 := by dsimp [lam₃]; linarith [hz.1 a₃, hz23, hza2_0]
          rw [hlam0, zero_mul]
        · simp [Pi.single_eq_of_ne h]
      have ht4 : lam₄ * (Pi.single u₄ (1 : ℝ) : Fin K₁.n → ℝ) u = 0 := by
        by_cases h : u = u₄
        · have hc_nsub : ¬ (c₄ ⊆ V_S₀) := fun hsub => hnsub (by rw [h, he4]; exact hsub)
          obtain ⟨x, hx_c, hx_not⟩ := Finset.not_subset.mp hc_nsub
          have hz_x : z x = 0 := hOutVS0_zero x hx_not
          simp only [c₄, Finset.mem_insert, Finset.mem_singleton] at hx_c
          have hza3_0 : z a₃ = 0 := by
            rcases hx_c with hx | hx | hx | hx <;> rw [hx] at hz_x <;>
              linarith [hz01, hz12, hz23, hz3_nn, hz_x]
          have hlam0 : lam₄ = 0 := by dsimp [lam₄]; linarith [hza3_0]
          rw [hlam0, zero_mul]
        · simp [Pi.single_eq_of_ne h]
      rw [ht1, ht2, ht3, ht4]; ring
    exact ⟨w, ⟨t₁, ht₁, hw_tet⟩, by rw [← hGeomIota w, hIota_eq_z], hw_out_zero⟩

  
  have hP2c : ∀ t₁ ∈ K₁.tets, (tetFinset t₁ ∩ V_S₁).Nonempty →
      ∃ σ_t : ℝ, (σ_t = 1 ∨ σ_t = -1) ∧
        ∀ u ∈ tetFinset t₁ \ V_S₁, sideOfSimp (eV₁.symm u).1 = σ_t := by
    intro t₁ ht₁ hne
    by_cases hsub : tetFinset t₁ ⊆ V_S₁
    · refine ⟨1, Or.inl rfl, fun u hu => ?_⟩
      exact False.elim ((Finset.mem_sdiff.mp hu).2 (hsub (Finset.mem_sdiff.mp hu).1))
    · obtain ⟨u_in, hu_in_mem⟩ := hne
      obtain ⟨u_out, hu_out_tet, hu_out_not⟩ := Finset.not_subset.mp hsub
      obtain ⟨t₀, F, ht₀, hF4, hFlag, hMemF⟩ := hSD2 t₁ ht₁
      have hChainBounds : ∀ u ∈ tetFinset t₁,
          F.1 ⊆ (eV₁.symm u).1 ∧ (eV₁.symm u).1 ⊆ F.2.2.2 := by
        intro u hu
        rcases (hMemF u).mp hu with h | h | h | h <;> rw [h]
        · exact ⟨Finset.Subset.rfl, Finset.Subset.trans hFlag.2.2.2.2.1
            (Finset.Subset.trans hFlag.2.2.2.2.2.1 hFlag.2.2.2.2.2.2)⟩
        · exact ⟨hFlag.2.2.2.2.1, Finset.Subset.trans hFlag.2.2.2.2.2.1 hFlag.2.2.2.2.2.2⟩
        · exact ⟨Finset.Subset.trans hFlag.2.2.2.2.1 hFlag.2.2.2.2.2.1, hFlag.2.2.2.2.2.2⟩
        · exact ⟨Finset.Subset.trans hFlag.2.2.2.2.1
            (Finset.Subset.trans hFlag.2.2.2.2.2.1 hFlag.2.2.2.2.2.2), Finset.Subset.rfl⟩
      have hu_in_tet : u_in ∈ tetFinset t₁ := (Finset.mem_inter.mp hu_in_mem).1
      have hu_in_VS1 : u_in ∈ V_S₁ := (Finset.mem_inter.mp hu_in_mem).2
      have hF1_sub_VS0 : F.1 ⊆ V_S₀ :=
        Finset.Subset.trans (hChainBounds u_in hu_in_tet).1
          (Finset.mem_filter.mp hu_in_VS1).2
      have hF1_ne : F.1.Nonempty := Finset.card_pos.mp (by rw [hFlag.1]; omega)
      obtain ⟨v₀, hv₀_F1⟩ := hF1_ne
      have hv₀_VS0 : v₀ ∈ V_S₀ := hF1_sub_VS0 hv₀_F1
      have hF4_nsub : ¬ (F.2.2.2 ⊆ V_S₀) := by
        intro hsub4
        exact hu_out_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u_out,
          Finset.Subset.trans (hChainBounds u_out hu_out_tet).2 hsub4⟩)
      have hF4_mem : F.2.2.2 ∈ combManSimps K₀ := by
        have hF4_ne : F.2.2.2.Nonempty := Finset.card_pos.mp (by rw [hFlag.2.2.2.1]; omega)
        exact Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀,
          Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hF4_ne,
            Finset.mem_powerset.mpr (le_of_eq hF4)⟩⟩
      have hF4_inter : (F.2.2.2 ∩ V_S₀).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr
          ⟨(hChainBounds u_in hu_in_tet).2 ((hChainBounds u_in hu_in_tet).1 hv₀_F1), hv₀_VS0⟩⟩
      refine ⟨sideOfSimp F.2.2.2, hSide_val F.2.2.2 hF4_mem hF4_inter hF4_nsub, fun u hu => ?_⟩
      have hu_tet : u ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hu).1
      have hu_not_VS1 : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
      have hsu_nsub : ¬ ((eV₁.symm u).1 ⊆ V_S₀) :=
        fun h => hu_not_VS1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      have hsu_inter : ((eV₁.symm u).1 ∩ V_S₀).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨(hChainBounds u hu_tet).1 hv₀_F1, hv₀_VS0⟩⟩
      exact hSide_mono (eV₁.symm u).1 (eV₁.symm u).2 F.2.2.2 hF4_mem
        (hChainBounds u hu_tet).2 hsu_inter hsu_nsub

  
  
  
  let f₂_fn : R3 → ℝ := fun y => ∑ u ∈ Finset.univ \ V_S₁, w_of y u
  let Ψ_K : R3 → ℝ := fun y => sdTiltPsi Φ_step p r₀ ℓ_a ℓ_b η₀ (f₂_fn y) y
  let g_sign : R3 → ℝ := fun y => ∑ u ∈ Finset.univ \ V_S₁, sideOfSimp (eV₁.symm u).1 * w_of y u
  let Φ_bic : R3 → ℝ := fun y => (g_sign y / f₂_fn y) * Ψ_K y
  let π₀ : R3 → R3 := fun y =>
    K₁.geomMap (fun u => if u ∈ V_S₁ then w_of y u / (1 - f₂_fn y) else 0)

  
  have hCont_f2 : ContinuousOn f₂_fn W_core :=
    continuousOn_finsetSum _ fun u _ => (continuous_apply u).comp_continuousOn hCont_w

  have hCont_g : ContinuousOn g_sign W_core :=
    continuousOn_finsetSum _ fun u _ =>
      continuousOn_const.mul ((continuous_apply u).comp_continuousOn hCont_w)

  have hf2_bary : ∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) = ∑ u ∈ Finset.univ \ V_S₁, w u := by
    intro w hw
    dsimp only [f₂_fn]
    rw [hw_left w hw]

  have hπ_bary : ∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
      π₀ (K₁.geomMap w) =
        K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0) := by
    intro w hw _
    dsimp only [π₀]
    rw [hw_left w hw]

  have hMaps_π : Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ f₂_fn y < 1} F_core := by
    rintro y ⟨hyW, hlt⟩
    exact hP2a (w_of y) (hw_mem y hyW).1 hlt

  have hπ_eq_of_f2_zero : ∀ y ∈ W_core, f₂_fn y = 0 → π₀ y = y := by
    intro y hyW hf2_0
    rcases (hw_mem y hyW).1 with ⟨t₁, _, hw_tet⟩
    have hw_zero_out : ∀ u ∈ Finset.univ \ V_S₁, w_of y u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw_tet.1 u)).mp hf2_0
    have hfun_eq : (fun u => if u ∈ V_S₁ then w_of y u / (1 - f₂_fn y) else 0) = w_of y := by
      ext u
      split_ifs with hu
      · rw [hf2_0, sub_zero, div_one]
      · exact (hw_zero_out u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)).symm
    dsimp only [π₀]
    rw [hfun_eq, (hw_mem y hyW).2]

  have hf2_zero_iff : ∀ y ∈ W_core, f₂_fn y = 0 ↔ y ∈ F_core := by
    intro y hyW
    constructor
    · intro hf2_0
      have hπ_mem : π₀ y ∈ F_core := hMaps_π ⟨hyW, by linarith⟩
      rwa [hπ_eq_of_f2_zero y hyW hf2_0] at hπ_mem
    · intro hyF
      obtain ⟨w, hw_car, rfl, hw_sum0⟩ := hP2b y hyF
      rw [hf2_bary w hw_car, hw_sum0]

  have hId_π : ∀ q ∈ F_core, π₀ q = q := by
    intro q hqF
    have hqW : q ∈ W_core := hSub_FW hqF
    exact hπ_eq_of_f2_zero q hqW ((hf2_zero_iff q hqW).mpr hqF)

  have hCont_π : ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ f₂_fn y < 1} := by
    let D_π : Set R3 := {y : R3 | y ∈ W_core ∧ f₂_fn y < 1}
    have hSub_Dπ : D_π ⊆ W_core := fun _ hy => hy.1
    change ContinuousOn
      (fun y => ∑ u : Fin K₁.n, (if u ∈ V_S₁ then w_of y u / (1 - f₂_fn y) else 0) • K₁.pos u) D_π
    refine continuousOn_finsetSum Finset.univ fun u _ => ?_
    by_cases hu : u ∈ V_S₁
    · simp only [hu, ↓reduceIte]
      have hnum : ContinuousOn (fun y => w_of y u) D_π :=
        ((continuous_apply u).comp_continuousOn hCont_w).mono hSub_Dπ
      have hden : ContinuousOn (fun y => 1 - f₂_fn y) D_π :=
        continuousOn_const.sub (hCont_f2.mono hSub_Dπ)
      exact (hnum.div hden fun y hy => by linarith [hy.2]).smul continuousOn_const
    · simp only [hu, ↓reduceIte, zero_smul]
      exact continuousOn_const

  have hTet_cell_a0 : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
      ∃ a₀ : R3 × ℝ, ∀ y ∈ polyCellSet (tetCell T), f₂_fn y = inner ℝ a₀.1 y + a₀.2 := by
    intro t₁ ht₁ T
    obtain ⟨hCellEq, hCramer⟩ := hTetCellAndCramer t₁ ht₁
    obtain ⟨a₀, ha₀⟩ := hCramer (fun u => if u ∈ V_S₁ then 0 else 1)
    refine ⟨hCellEq, a₀, fun y hy => ?_⟩
    rw [← ha₀ y hy]
    dsimp only [f₂_fn]
    have hsum_eq : ∑ u : Fin K₁.n, (if u ∈ V_S₁ then (0 : ℝ) else 1) * w_of y u =
        ∑ u ∈ Finset.univ \ V_S₁, w_of y u := by
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ V_S₁)
        (f := fun u => (if u ∈ V_S₁ then (0 : ℝ) else 1) * w_of y u)
      have hz : ∑ u ∈ V_S₁, (if u ∈ V_S₁ then (0 : ℝ) else 1) * w_of y u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        simp [hu]
      have hone : ∑ u ∈ Finset.univ \ V_S₁, (if u ∈ V_S₁ then (0 : ℝ) else 1) * w_of y u =
          ∑ u ∈ Finset.univ \ V_S₁, w_of y u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
        simp [hnot]
      linarith
    exact hsum_eq.symm

  
  
  
  have hCont_ρ : Continuous ρ_step :=
    (((hCont_Φ 1).sub continuous_const).abs).max (((hCont_Φ 2).sub continuous_const).abs)

  have hCont_θ : Continuous (sdTiltTheta Φ_step ℓ_a ℓ_b) := by
    unfold sdTiltTheta
    exact continuous_const.max
      (continuous_const.min ((continuous_const.sub (hCont_Φ 0).abs).div_const _))

  have hCont_Ψ : ContinuousOn Ψ_K W_core := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hf2_r : Continuous (W_core.domRestrict f₂_fn) :=
      continuousOn_iff_continuous_domRestrict.mp hCont_f2
    have hρ_r : Continuous (fun x : ↥W_core => |ρ_step x.1 - r₀| / (2 * η₀)) :=
      ((hCont_ρ.comp continuous_subtype_val).sub continuous_const).abs.div_const _
    have hθ_r : Continuous (fun x : ↥W_core => sdTiltTheta Φ_step ℓ_a ℓ_b x.1) :=
      hCont_θ.comp continuous_subtype_val
    have hf1_r : Continuous (fun x : ↥W_core =>
        min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * W_core.domRestrict f₂_fn x)
            (|ρ_step x.1 - r₀| / (2 * η₀))) :=
      (continuous_const.add (continuous_const.mul hf2_r)).min hρ_r
    exact continuous_const.min ((hf1_r.sub hθ_r).max hf2_r)

  have hBounds_Ψ : ∀ y ∈ W_core, 0 ≤ f₂_fn y ∧ f₂_fn y ≤ Ψ_K y ∧ Ψ_K y ≤ 1 := by
    intro y hyW
    rcases (hw_mem y hyW).1 with ⟨t₁, _, hw⟩
    have hf2_nn : 0 ≤ f₂_fn y := Finset.sum_nonneg fun u _ => hw.1 u
    have hf2_le1 : f₂_fn y ≤ 1 := by
      calc f₂_fn y = ∑ u ∈ Finset.univ \ V_S₁, w_of y u := rfl
        _ ≤ ∑ u : Fin K₁.n, w_of y u := Finset.sum_le_univ_sum_of_nonneg hw.1
        _ = 1 := hw.2.1
    refine ⟨hf2_nn, ?_, min_le_left 1 _⟩
    exact le_min hf2_le1 (le_max_right _ _)

  have hZero_Ψ : ∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core := by
    intro y hyW
    constructor
    · intro hΨ0
      have hb := hBounds_Ψ y hyW
      have hf2_0 : f₂_fn y = 0 := le_antisymm (by linarith [hb.2.1]) hb.1
      exact (hf2_zero_iff y hyW).mp hf2_0
    · intro hyF
      have hf2_0 : f₂_fn y = 0 := (hf2_zero_iff y hyW).mpr hyF
      dsimp only [Ψ_K, sdTiltPsi]
      rw [hf2_0, mul_zero, add_zero]
      have hle_zero :
          min (3 / 4 : ℝ) (|ρ_step y - r₀| / (2 * η₀)) - sdTiltTheta Φ_step ℓ_a ℓ_b y ≤ 0 := by
        rcases le_total (|Φ_step y 0|) ℓ_a with hle_a | hge_a
        · have hdiff_pos : 0 < ℓ_b - ℓ_a := by linarith
          have h1_le : 1 ≤ (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) :=
            (one_le_div hdiff_pos).mpr (by linarith)
          have hθ1 : sdTiltTheta Φ_step ℓ_a ℓ_b y = 1 := by
            dsimp [sdTiltTheta]
            rw [min_eq_left h1_le, max_eq_right zero_le_one]
          rw [hθ1]
          linarith [min_le_left (3 / 4 : ℝ) (|ρ_step y - r₀| / (2 * η₀))]
        · have hρ0 : ρ_step y = r₀ := hCol_F y hyF hge_a
          have hθ_nn : 0 ≤ sdTiltTheta Φ_step ℓ_a ℓ_b y := le_max_left 0 _
          have hmin0 : min (3 / 4 : ℝ) (|ρ_step y - r₀| / (2 * η₀)) = 0 := by
            rw [hρ0, sub_self, abs_zero, zero_div, min_eq_right (by norm_num)]
          linarith
      change min (1 : ℝ)
        (max (min (3 / 4 : ℝ) (|ρ_step y - r₀| / (2 * η₀)) - sdTiltTheta Φ_step ℓ_a ℓ_b y) 0) = 0
      rw [max_eq_right hle_zero, min_eq_right zero_le_one]

  have hGuard_Ψ : ∀ z ∈ W_core, δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀| → Ψ_K z = 1 := by
    intro z hzW h13
    rcases (hw_mem z hzW).1 with ⟨t₁, ht₁, hw⟩
    have hz_gm : K₁.geomMap (w_of z) = z := (hw_mem z hzW).2
    have hz_T : z ∈ polyCellSet
        (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
      rw [(hTet_cell_a0 t₁ ht₁).1]
      exact ⟨w_of z, hw, hz_gm⟩
    have hAll14 := (hTet1 t₁ ht₁).2.2.1 z hz_T h13
    have hEmpty : tetFinset t₁ ∩ V_S₁ = ∅ := (hTet1 t₁ ht₁).2.1 hAll14
    have hsum_VS1_zero : ∑ u ∈ V_S₁, w_of z u = 0 := by
      refine Finset.sum_eq_zero fun u hu => hw.2.2 u fun hut => ?_
      have hmem : u ∈ tetFinset t₁ ∩ V_S₁ := Finset.mem_inter.mpr ⟨hut, hu⟩
      rw [hEmpty] at hmem
      exact Finset.notMem_empty u hmem
    have hf2_1 : f₂_fn z = 1 := by
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := w_of z)
      dsimp only [f₂_fn]
      linarith [hw.2.1, hsum_VS1_zero]
    have hb := hBounds_Ψ z hzW
    linarith

  have hInnerSum : ∀ (v : R3) (s : Finset (Fin K₁.n)) (f : Fin K₁.n → R3),
      inner ℝ v (∑ u ∈ s, f u) = ∑ u ∈ s, inner ℝ v (f u) := by
    intro v s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, inner_add_right, ih, Finset.sum_insert ha]

  have hCol_Ψ : ∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ →
      |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
      h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x ∧
      Ψ_K (h_tilde x) = min 1
        (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x))
             (|max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| / (2 * η₀))) := by
    intro x hx_lo hx_hi hM
    obtain ⟨hyW, hΦy⟩ := hCol_fwd x hx_lo hx_hi hM
    refine ⟨hyW, hΦy, ?_⟩
    let y : R3 := h_tilde x
    have hθ0 : sdTiltTheta Φ_step ℓ_a ℓ_b y = 0 := by
      have hdiff_pos : 0 < ℓ_b - ℓ_a := by linarith
      have hq_np : (ℓ_b - |Φ_step y 0|) / (ℓ_b - ℓ_a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by dsimp [y]; rw [hΦy]; linarith) (le_of_lt hdiff_pos)
      dsimp [sdTiltTheta]
      rw [min_eq_right (by linarith), max_eq_left hq_np]
    rcases (hw_mem y hyW).1 with ⟨t₁, ht₁, hw⟩
    have hy_gm : K₁.geomMap (w_of y) = y := (hw_mem y hyW).2
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    have hy_T : y ∈ polyCellSet (tetCell T) := by
      rw [(hTet_cell_a0 t₁ ht₁).1]
      exact ⟨w_of y, hw, hy_gm⟩
    have hPosInT : ∀ u ∈ tetFinset t₁, K₁.pos u ∈ polyCellSet (tetCell T) := by
      intro u hu
      rw [(hTet_cell_a0 t₁ ht₁).1]
      refine ⟨Pi.single u (1 : ℝ), ⟨fun i => ?_, by simp, fun i hi => ?_⟩, ?_⟩
      · by_cases h : i = u <;> simp [h]
      · have hne : i ≠ u := fun h => hi (h ▸ hu); simp [hne]
      · simp [CombMan3.geomMap, Pi.single_apply]
    have hVertLo : ∀ u ∈ tetFinset t₁, ℓ_a ≤ |Φ_step (K₁.pos u) 0| := by
      rcases (hTet1 t₁ ht₁).2.2.2.1 with hle_ma | habs_a | hge_a
      · intro u hu
        exact le_trans (by linarith [hle_ma (K₁.pos u) (hPosInT u hu)]) (neg_le_abs _)
      · exfalso
        have hy_le_a : |Φ_step y 0| ≤ ℓ_a := habs_a y hy_T
        dsimp [y] at hy_le_a
        rw [hΦy] at hy_le_a
        linarith
      · intro u hu
        exact le_trans (hge_a (K₁.pos u) (hPosInT u hu)) (le_abs_self _)
    obtain ⟨a_r, ha_r⟩ := (hTet1 t₁ ht₁).2.2.2.2
    obtain ⟨hw_sum, hw_geom⟩ := hBaryGeomSum (tetFinset t₁) (w_of y) hw
    have hLr_sum : |ρ_step y - r₀| / (2 * η₀) =
        ∑ u ∈ tetFinset t₁, w_of y u * (|ρ_step (K₁.pos u) - r₀| / (2 * η₀)) := by
      have hy_inner : inner ℝ a_r.1 y =
          ∑ u ∈ tetFinset t₁, w_of y u * inner ℝ a_r.1 (K₁.pos u) := by
        calc inner ℝ a_r.1 y
            = inner ℝ a_r.1 (K₁.geomMap (w_of y)) := by rw [hy_gm]
          _ = inner ℝ a_r.1 (∑ u ∈ tetFinset t₁, w_of y u • K₁.pos u) := by rw [hw_geom]
          _ = ∑ u ∈ tetFinset t₁, inner ℝ a_r.1 (w_of y u • K₁.pos u) := hInnerSum _ _ _
          _ = ∑ u ∈ tetFinset t₁, w_of y u * inner ℝ a_r.1 (K₁.pos u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [inner_smul_right]
      have hconst : a_r.2 = ∑ u ∈ tetFinset t₁, w_of y u * a_r.2 := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      rw [ha_r y hy_T, hy_inner]
      nth_rw 1 [hconst]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← mul_add, ← ha_r (K₁.pos u) (hPosInT u hu)]
    have hf2_tet_sum : f₂_fn y =
        ∑ u ∈ tetFinset t₁, w_of y u * (if u ∈ V_S₁ then (0 : ℝ) else 1) := by
      have hsub_univ :
          ∑ u ∈ tetFinset t₁, w_of y u * (if u ∈ V_S₁ then (0 : ℝ) else 1) =
            ∑ u : Fin K₁.n, w_of y u * (if u ∈ V_S₁ then (0 : ℝ) else 1) :=
        Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by rw [hw.2.2 u hu, zero_mul]
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ V_S₁)
        (f := fun u => w_of y u * (if u ∈ V_S₁ then (0 : ℝ) else 1))
      have hz : ∑ u ∈ V_S₁, w_of y u * (if u ∈ V_S₁ then (0 : ℝ) else 1) = 0 :=
        Finset.sum_eq_zero fun u hu => by simp [hu]
      have hone : ∑ u ∈ Finset.univ \ V_S₁, w_of y u * (if u ∈ V_S₁ then (0 : ℝ) else 1) =
          f₂_fn y := by
        dsimp only [f₂_fn]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
        simp [hnot]
      linarith
    have hf2_le_Lr : f₂_fn y ≤ |ρ_step y - r₀| / (2 * η₀) := by
      rw [hf2_tet_sum, hLr_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      split_ifs with hu_in
      · rw [mul_zero]
        exact mul_nonneg (hw.1 u) (div_nonneg (abs_nonneg _) (by linarith))
      · rw [mul_one]
        have hu_out : u ∈ Finset.univ \ V_S₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_in⟩
        have h4 := hCol_u u hu_out (hVertLo u hu)
        have h1_le : 1 ≤ |ρ_step (K₁.pos u) - r₀| / (2 * η₀) :=
          (le_div_iff₀ (by linarith)).mpr (by linarith)
        exact le_mul_of_one_le_right (hw.1 u) h1_le
    have hf2_le1 : f₂_fn y ≤ 1 := le_trans (hBounds_Ψ y hyW).2.1 (hBounds_Ψ y hyW).2.2
    have hf2_le_f1 : f₂_fn y ≤
        min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn y) (|ρ_step y - r₀| / (2 * η₀)) :=
      le_min (by linarith) hf2_le_Lr
    have hρ_eq : ρ_step y = max (|x 1 - p.1|) (|x 2 - p.2|) := by
      dsimp [ρ_step, y]; rw [hΦy]
    change min 1
      (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn y) (|ρ_step y - r₀| / (2 * η₀)) -
        sdTiltTheta Φ_step ℓ_a ℓ_b y) (f₂_fn y)) =
      min 1 (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn y)
        (|max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| / (2 * η₀)))
    rw [hθ0, sub_zero, max_eq_left hf2_le_f1, hρ_eq]

  
  
  
  have hg_eq_sigma : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      ∀ σ : ℝ, (∀ u ∈ tetFinset t₁ \ V_S₁, sideOfSimp (eV₁.symm u).1 = σ) →
      g_sign (K₁.geomMap w) = σ * f₂_fn (K₁.geomMap w) := by
    intro t₁ ht₁ w hw σ hσ
    have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw⟩
    calc g_sign (K₁.geomMap w)
        = ∑ u ∈ Finset.univ \ V_S₁, sideOfSimp (eV₁.symm u).1 * w u := by
            dsimp only [g_sign]; rw [hw_left w hw_car]
      _ = ∑ u ∈ Finset.univ \ V_S₁, σ * w u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            by_cases hut : u ∈ tetFinset t₁
            · rw [hσ u (Finset.mem_sdiff.mpr ⟨hut, (Finset.mem_sdiff.mp hu).2⟩)]
            · rw [hw.2.2 u hut, mul_zero, mul_zero]
      _ = σ * f₂_fn (K₁.geomMap w) := by
            rw [← Finset.mul_sum, hf2_bary w hw_car]

  have hInter_ne_of_le34 : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      Ψ_K (K₁.geomMap w) ≤ 3 / 4 → (tetFinset t₁ ∩ V_S₁).Nonempty := by
    intro t₁ ht₁ w hw hΨ_le
    by_contra hnot
    have hEmpty : tetFinset t₁ ∩ V_S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw⟩
    have hyW : K₁.geomMap w ∈ W_core := hBij_gm.mapsTo hw_car
    have hsum_VS1 : ∑ u ∈ V_S₁, w u = 0 := by
      refine Finset.sum_eq_zero fun u hu => hw.2.2 u fun hut => ?_
      have hmem : u ∈ tetFinset t₁ ∩ V_S₁ := Finset.mem_inter.mpr ⟨hut, hu⟩
      rw [hEmpty] at hmem
      exact Finset.notMem_empty u hmem
    have hf2_1 : f₂_fn (K₁.geomMap w) = 1 := by
      rw [hf2_bary w hw_car]
      have hsdiff := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := w)
      linarith [hw.2.1, hsum_VS1]
    have hb := (hBounds_Ψ (K₁.geomMap w) hyW).2.1
    linarith

  have hBic_tet_sigma : ∀ t₁ ∈ K₁.tets, ∃ σ_t : ℝ, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      let y := K₁.geomMap w
      Ψ_K y ≤ 3 / 4 → 0 < f₂_fn y → Φ_bic y = σ_t * Ψ_K y := by
    intro t₁ ht₁
    by_cases hne : (tetFinset t₁ ∩ V_S₁).Nonempty
    · obtain ⟨σ_t, _, hσ⟩ := hP2c t₁ ht₁ hne
      refine ⟨σ_t, fun w hw _ hf2_pos => ?_⟩
      dsimp only [Φ_bic]
      rw [hg_eq_sigma t₁ ht₁ w hw σ_t hσ, mul_div_cancel_right₀ σ_t (ne_of_gt hf2_pos)]
    · exact ⟨1, fun w hw hΨ_le _ => False.elim (hne (hInter_ne_of_le34 t₁ ht₁ w hw hΨ_le))⟩

  have hBic_vert : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      let y := K₁.geomMap w
      Ψ_K y ≤ 3 / 4 →
        ∀ u ∈ tetFinset t₁ \ V_S₁, 0 < w u → Φ_bic y = sideOfSimp (eV₁.symm u).1 * Ψ_K y := by
    intro t₁ ht₁ w hw y hΨ_le u hu hwu_pos
    have hne := hInter_ne_of_le34 t₁ ht₁ w hw hΨ_le
    obtain ⟨σ_t, _, hσ⟩ := hP2c t₁ ht₁ hne
    have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw⟩
    have hu_out : u ∈ Finset.univ \ V_S₁ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
    have hf2_pos : 0 < f₂_fn y := by
      dsimp only [y]
      rw [hf2_bary w hw_car]
      exact lt_of_lt_of_le hwu_pos (Finset.single_le_sum (fun v _ => hw.1 v) hu_out)
    dsimp only [Φ_bic, y]
    rw [hg_eq_sigma t₁ ht₁ w hw σ_t hσ, mul_div_cancel_right₀ σ_t (ne_of_gt hf2_pos), hσ u hu]

  have hAbs_bic : ∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y := by
    intro y hyW hΨ_le
    rcases (hw_mem y hyW).1 with ⟨t₁, ht₁, hw⟩
    have hy_gm : K₁.geomMap (w_of y) = y := (hw_mem y hyW).2
    have hΨ_nn : 0 ≤ Ψ_K y := le_trans (hBounds_Ψ y hyW).1 (hBounds_Ψ y hyW).2.1
    by_cases hf2_0 : f₂_fn y = 0
    · have hΨ0 : Ψ_K y = 0 := (hZero_Ψ y hyW).mpr ((hf2_zero_iff y hyW).mp hf2_0)
      dsimp only [Φ_bic]
      rw [hf2_0, div_zero, zero_mul, abs_zero, hΨ0]
    · have hne := hInter_ne_of_le34 t₁ ht₁ (w_of y) hw (by rwa [hy_gm])
      obtain ⟨σ_t, hσ_pm, hσ⟩ := hP2c t₁ ht₁ hne
      have hg_y : g_sign y = σ_t * f₂_fn y := by
        simpa only [hy_gm] using hg_eq_sigma t₁ ht₁ (w_of y) hw σ_t hσ
      have habs_σ : |σ_t| = 1 := by
        rcases hσ_pm with rfl | rfl <;> norm_num
      dsimp only [Φ_bic]
      rw [hg_y, mul_div_cancel_right₀ σ_t hf2_0, abs_mul, habs_σ, one_mul, abs_of_nonneg hΨ_nn]

  have hCont_bic : ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} := by
    let D_bic : Set R3 := {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4}
    have hSub_Dbic : D_bic ⊆ W_core := fun _ hy => hy.1
    intro y₀ hy₀
    by_cases hf2_0 : f₂_fn y₀ = 0
    · have hΦ_y0 : Φ_bic y₀ = 0 := by
        dsimp only [Φ_bic]; rw [hf2_0, div_zero, zero_mul]
      have hΨ_y0 : Ψ_K y₀ = 0 :=
        (hZero_Ψ y₀ hy₀.1).mpr ((hf2_zero_iff y₀ hy₀.1).mp hf2_0)
      have hContΨ_at : ContinuousWithinAt Ψ_K D_bic y₀ :=
        (hCont_Ψ.mono hSub_Dbic) y₀ hy₀
      rw [Metric.continuousWithinAt_iff] at hContΨ_at ⊢
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hContΨ_at ε hε
      refine ⟨δ, hδ_pos, fun y hy_D hy_dist => ?_⟩
      have hΨ_nn : 0 ≤ Ψ_K y := le_trans (hBounds_Ψ y hy_D.1).1 (hBounds_Ψ y hy_D.1).2.1
      have hdist_eq : dist (Φ_bic y) (Φ_bic y₀) = dist (Ψ_K y) (Ψ_K y₀) := by
        rw [Real.dist_eq, Real.dist_eq, hΦ_y0, hΨ_y0, sub_zero, sub_zero,
            hAbs_bic y hy_D.1 hy_D.2, abs_of_nonneg hΨ_nn]
      rw [hdist_eq]
      exact hδ hy_D hy_dist
    · have hg_at : ContinuousWithinAt g_sign D_bic y₀ := (hCont_g.mono hSub_Dbic) y₀ hy₀
      have hf_at : ContinuousWithinAt f₂_fn D_bic y₀ := (hCont_f2.mono hSub_Dbic) y₀ hy₀
      have hΨ_at : ContinuousWithinAt Ψ_K D_bic y₀ := (hCont_Ψ.mono hSub_Dbic) y₀ hy₀
      exact (hg_at.div hf_at hf2_0).mul hΨ_at

  exact ⟨f₂_fn, Ψ_K, Φ_bic, π₀,
    hCont_f2, hf2_bary, hf2_zero_iff,
    fun _ _ => rfl, hCont_Ψ, hBounds_Ψ, hZero_Ψ, hGuard_Ψ, hCol_Ψ,
    hCont_bic, hAbs_bic, hBic_vert, hBic_tet_sigma,
    hTet_cell_a0,
    hCont_π, hMaps_π, hId_π, hπ_bary⟩


theorem sd_subcells_of_tet_partition_and_join_slope (T : Tet3) (Φ_step : R3 → R3) (p : ℝ × ℝ) (r₀ ℓ_a ℓ_b η₀ : ℝ)
    (f₂_fn : R3 → ℝ) (a₀ a_θ a_r : R3 × ℝ)
    (hDet : 0 < tetDet T)
    (hℓa_pos : 0 < ℓ_a) (hℓa_lt_b : ℓ_a < ℓ_b) (hη₀_pos : 0 < η₀)
    (hf₂_bounds : ∀ y ∈ polyCellSet (tetCell T), 0 ≤ f₂_fn y ∧ f₂_fn y ≤ 1)
    (hAff : ∀ y ∈ polyCellSet (tetCell T),
      f₂_fn y = inner ℝ a₀.1 y + a₀.2 ∧
      sdTiltTheta Φ_step ℓ_a ℓ_b y = inner ℝ a_θ.1 y + a_θ.2 ∧
      |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀) = inner ℝ a_r.1 y + a_r.2)
    (hOsc : ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
      |sdTiltTheta Φ_step ℓ_a ℓ_b y₁ - sdTiltTheta Φ_step ℓ_a ℓ_b y₂| ≤ 1 / 5)
    (hSlab_a : (∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a) ∨
      (∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_a) ∨
      (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0)) :
    let cells_T := sdSubCellsOfTet T a₀ a_θ a_r
    let Ψ_fn : R3 → ℝ := fun y => sdTiltPsi Φ_step p r₀ ℓ_a ℓ_b η₀ (f₂_fn y) y
    IsPolyCellPartition (polyCellSet (tetCell T)) cells_T ∧
    (∀ H ∈ cells_T,
      polyCellSet H ⊆ polyCellSet (tetCell T) ∧
      (∀ q ∈ H, q.1 ≠ 0) ∧
      ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_fn y = inner ℝ w y + d) ∧
    (∀ H ∈ cells_T,
      (∃ y₀ ∈ polyCellSet H, Ψ_fn y₀ < 1) →
      ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ_fn y = inner ℝ w y + d) →
      ∀ q₀ ∈ polyCellSet (tetCell T), ∀ q₁ ∈ polyCellSet (tetCell T),
        f₂_fn q₀ = 0 → f₂_fn q₁ = 1 →
        (ℓ_a ≤ |Φ_step q₀ 0| → max (|Φ_step q₀ 1 - p.1|) (|Φ_step q₀ 2 - p.2|) = r₀) →
        (ℓ_a ≤ |Φ_step q₁ 0| → 2 ≤ inner ℝ a_r.1 q₁ + a_r.2) →
        (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀)) :=
by
  intro cells_T Ψ_fn
  let H₀ : PolyCell3 := tetCell T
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
  have hn0_v2 : inner ℝ (tetNormal0 T) (T.2.2.1 - T.1) = tetDet T := by
    dsimp [tetNormal0]; rw [inner_add_left, inner_add_left, hn1_v2, hn2_v2, hn3_v2]; ring
  have hn0_v3 : inner ℝ (tetNormal0 T) (T.2.2.2 - T.1) = tetDet T := by
    dsimp [tetNormal0]; rw [inner_add_left, inner_add_left, hn1_v3, hn2_v3, hn3_v3]; ring
  have hn0_ne : tetNormal0 T ≠ 0 := by
    intro hz; rw [hz, inner_zero_left] at hn0_v1; linarith
  have hNe0_T : ∀ q ∈ H₀, q.1 ≠ 0 := by
    intro q hq
    dsimp only [H₀, tetCell] at hq
    rcases hq with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩
    · dsimp only; assumption
    · dsimp only; assumption
    · dsimp only; assumption
    · dsimp only; assumption
    · cases hnil
  have hGradUniq : ∀ {U : Set R3} {w₁ w₂ : R3} {d₁ d₂ : ℝ},
      (interior U).Nonempty →
      (∀ y ∈ U, inner ℝ w₁ y + d₁ = inner ℝ w₂ y + d₂) →
      w₁ = w₂ := by
    intro U w₁ w₂ d₁ d₂ ⟨x₀, hx₀⟩ hEq
    by_contra hne
    obtain ⟨r, hr_pos, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have hu_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
    have hu_pos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr hu_ne
    let t : ℝ := (r / 2) / ‖w₁ - w₂‖
    have ht_pos : 0 < t := div_pos (by linarith) hu_pos
    have hx₀_U : x₀ ∈ U := interior_subset hx₀
    have hx₁_U : x₀ + t • (w₁ - w₂) ∈ U := by
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos), div_mul_cancel₀ _ (ne_of_gt hu_pos)]
      linarith
    have h0 := hEq x₀ hx₀_U
    have h1 := hEq (x₀ + t • (w₁ - w₂)) hx₁_U
    have hdiff : inner ℝ (w₁ - w₂) (t • (w₁ - w₂)) = 0 := by
      rw [inner_sub_left]
      rw [inner_add_right, inner_add_right] at h1
      linarith
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hdiff
    have hpos_sq : 0 < t * ‖w₁ - w₂‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hu_pos)
    linarith
  have hAllBoolLen : ∀ (k : ℕ) (σ : List Bool), σ ∈ allBoolLists k ↔ σ.length = k := by
    intro k
    induction k with
    | zero =>
        intro σ
        simp [allBoolLists]
    | succ k ih =>
        intro σ
        simp only [allBoolLists, List.mem_append, List.mem_map]
        constructor
        · rintro (⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩)
          · simp [(ih bs).mp hbs]
          · simp [(ih bs).mp hbs]
        · intro hlen
          cases σ with
          | nil => simp at hlen
          | cons b bs =>
              have hbs : bs ∈ allBoolLists k := (ih bs).mpr (by simpa using hlen)
              cases b
              · exact Or.inl ⟨bs, hbs, rfl⟩
              · exact Or.inr ⟨bs, hbs, rfl⟩
  have hAllBoolNodup : ∀ k : ℕ, (allBoolLists k).Nodup := by
    intro k
    induction k with
    | zero =>
        simp [allBoolLists]
    | succ k ih =>
        simp only [allBoolLists]
        refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · exact ih.map (fun _ _ h => by simpa using h)
        · exact ih.map (fun _ _ h => by simpa using h)
        · intro a ha b hb
          rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
          simp
  have hContInner : ∀ v : R3, Continuous (fun x : R3 => inner ℝ v x) :=
    fun _ => continuous_const.inner continuous_id
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]
        exact isClosed_univ
    | cons q rest ih =>
        have hEq : polyCellSet (q :: rest) = {x : R3 | inner ℝ q.1 x ≤ q.2} ∩ polyCellSet rest := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (hContInner q.1) continuous_const).inter ih
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab q hq
    calc inner ℝ q.1 (a • x + b • y)
        = a * inner ℝ q.1 x + b * inner ℝ q.1 y := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
            (mul_le_mul_of_nonneg_left (hy q hq) hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]
  let openCell : PolyCell3 → Set R3 := fun H => {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2}
  have hOpenCell : ∀ H : PolyCell3, IsOpen (openCell H) := by
    intro H
    induction H with
    | nil =>
        have hEq : openCell [] = Set.univ := by ext x; dsimp only [openCell]; simp
        rw [hEq]
        exact isOpen_univ
    | cons q rest ih =>
        have hEq : openCell (q :: rest) = {x : R3 | inner ℝ q.1 x < q.2} ∩ openCell rest := by
          ext x
          dsimp only [openCell]
          simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_inter_iff, forall_eq_or_imp]
        rw [hEq]
        exact (isOpen_lt (hContInner q.1) continuous_const).inter ih
  have hOpenSubInt : ∀ H : PolyCell3, openCell H ⊆ interior (polyCellSet H) :=
    fun H => interior_maximal (fun _ hx q hq => le_of_lt (hx q hq)) (hOpenCell H)
  let b_tet : R3 :=
    T.1 + (1 / 4 : ℝ) • (T.2.1 - T.1) + (1 / 4 : ℝ) • (T.2.2.1 - T.1) +
      (1 / 4 : ℝ) • (T.2.2.2 - T.1)
  have hb1 : inner ℝ (tetNormal1 T) b_tet = inner ℝ (tetNormal1 T) T.1 + (1 / 4 : ℝ) * tetDet T := by
    dsimp only [b_tet]
    rw [inner_add_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hn1_v1, hn1_v2, hn1_v3]
    ring
  have hb2 : inner ℝ (tetNormal2 T) b_tet = inner ℝ (tetNormal2 T) T.1 + (1 / 4 : ℝ) * tetDet T := by
    dsimp only [b_tet]
    rw [inner_add_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hn2_v1, hn2_v2, hn2_v3]
    ring
  have hb3 : inner ℝ (tetNormal3 T) b_tet = inner ℝ (tetNormal3 T) T.1 + (1 / 4 : ℝ) * tetDet T := by
    dsimp only [b_tet]
    rw [inner_add_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hn3_v1, hn3_v2, hn3_v3]
    ring
  have hb0 : inner ℝ (tetNormal0 T) b_tet = inner ℝ (tetNormal0 T) T.1 + (3 / 4 : ℝ) * tetDet T := by
    dsimp only [b_tet]
    rw [inner_add_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hn0_v1, hn0_v2, hn0_v3]
    ring
  have hb_open : b_tet ∈ openCell H₀ := by
    intro q hq
    dsimp only [H₀, tetCell] at hq
    rcases hq with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩
    · dsimp only; simp only [inner_neg_left]; linarith [hb1]
    · dsimp only; simp only [inner_neg_left]; linarith [hb2]
    · dsimp only; simp only [inner_neg_left]; linarith [hb3]
    · dsimp only; linarith [hb0]
    · cases hnil
  have hInt_T : (interior (polyCellSet H₀)).Nonempty := ⟨b_tet, hOpenSubInt H₀ hb_open⟩
  have hIntSubOpen : ∀ (H : PolyCell3) (y : R3),
      y ∈ interior (polyCellSet H) → ∀ q ∈ H, q.1 ≠ 0 → inner ℝ q.1 y < q.2 := by
    intro H y hy q hq hq_ne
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
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos_term : 0 < ε * ‖q.1‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos hnorm_pos)
    linarith
  let planes : List (R3 × ℝ) := sdComparisonPlanes a₀ a_θ a_r
  let cPlanes : List (R3 × ℝ) :=
    planes.filter (fun q => @decide (q.1 ≠ 0) (Classical.propDecidable _))
  let flipPlane : (R3 × ℝ) → Bool → (R3 × ℝ) :=
    fun q b => if b then q else (-q.1, -q.2)
  let mkCell : List Bool → PolyCell3 :=
    fun σ => H₀ ++ List.zipWith flipPlane cPlanes σ
  have hCells_eq : cells_T = ((allBoolLists cPlanes.length).map mkCell).filter
      (fun H => @decide (interior (polyCellSet H)).Nonempty (Classical.propDecidable _)) := rfl
  have hcPlanes_ne0 : ∀ q ∈ cPlanes, q.1 ≠ 0 := by
    intro q hq
    have hd := (List.mem_filter.mp hq).2
    rwa [@decide_eq_true_eq _ (Classical.propDecidable _)] at hd
  have hMemCells : ∀ H ∈ cells_T,
      (interior (polyCellSet H)).Nonempty ∧
      ∃ σ : List Bool, σ.length = cPlanes.length ∧ H = mkCell σ := by
    intro H hH
    rw [hCells_eq] at hH
    obtain ⟨hMap, hd⟩ := List.mem_filter.mp hH
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hd
    obtain ⟨σ, hσ_mem, hH_eq⟩ := List.mem_map.mp hMap
    exact ⟨hd, σ, (hAllBoolLen _ _).mp hσ_mem, hH_eq.symm⟩
  have hMkSub : ∀ σ : List Bool, polyCellSet (mkCell σ) ⊆ polyCellSet H₀ :=
    fun _ _ hy q hq => hy q (List.mem_append_left _ hq)
  have hMkNe0 : ∀ σ : List Bool, σ.length = cPlanes.length → ∀ q ∈ mkCell σ, q.1 ≠ 0 := by
    intro σ hσ q hq
    rcases List.mem_append.mp hq with hq0 | hqz
    · exact hNe0_T q hq0
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hqz
      have hm_c : m < cPlanes.length := by
        simp only [List.length_zipWith, hσ, min_self] at hm
        exact hm
      have hm_σ : m < σ.length := by omega
      have hget : (List.zipWith flipPlane cPlanes σ)[m]'hm =
          flipPlane (cPlanes[m]'hm_c) (σ[m]'hm_σ) := List.getElem_zipWith
      rw [hget]
      have hp_ne : (cPlanes[m]'hm_c).1 ≠ 0 := hcPlanes_ne0 _ (List.getElem_mem hm_c)
      dsimp only [flipPlane]
      cases σ[m]'hm_σ
      · exact neg_ne_zero.mpr hp_ne
      · exact hp_ne
  have hMkSigns : ∀ σ : List Bool, σ.length = cPlanes.length → ∀ q ∈ planes,
      (∀ y ∈ polyCellSet (mkCell σ), inner ℝ q.1 y ≤ q.2) ∨
      (∀ y ∈ polyCellSet (mkCell σ), q.2 ≤ inner ℝ q.1 y) := by
    intro σ hσ q hq
    by_cases hq0 : q.1 = 0
    · rcases le_total (0 : ℝ) q.2 with hle | hge
      · exact Or.inl fun y _ => by rw [hq0, inner_zero_left]; exact hle
      · exact Or.inr fun y _ => by rw [hq0, inner_zero_left]; exact hge
    · have hq_c : q ∈ cPlanes := by
        refine List.mem_filter.mpr ⟨hq, ?_⟩
        rwa [@decide_eq_true_eq _ (Classical.propDecidable _)]
      obtain ⟨m, hm_c, hm_eq⟩ := List.mem_iff_getElem.mp hq_c
      have hm_σ : m < σ.length := by omega
      have hm_z : m < (List.zipWith flipPlane cPlanes σ).length := by
        simp [List.length_zipWith, hσ, hm_c]
      have hmem_z : flipPlane (cPlanes[m]'hm_c) (σ[m]'hm_σ) ∈ mkCell σ := by
        have h1 : (List.zipWith flipPlane cPlanes σ)[m]'hm_z ∈ mkCell σ :=
          List.mem_append_right _ (List.getElem_mem hm_z)
        rwa [List.getElem_zipWith] at h1
      rw [hm_eq] at hmem_z
      cases hb : σ[m]'hm_σ
      · rw [hb] at hmem_z
        dsimp only [flipPlane] at hmem_z
        refine Or.inr fun y hy => ?_
        have hle := hy (-q.1, -q.2) hmem_z
        simp only [inner_neg_left] at hle
        linarith
      · rw [hb] at hmem_z
        dsimp only [flipPlane] at hmem_z
        exact Or.inl fun y hy => hy q hmem_z
  have hMkDisj : ∀ σ₁ σ₂ : List Bool,
      σ₁.length = cPlanes.length → σ₂.length = cPlanes.length → σ₁ ≠ σ₂ →
      Disjoint (interior (polyCellSet (mkCell σ₁))) (interior (polyCellSet (mkCell σ₂))) := by
    intro σ₁ σ₂ hlen₁ hlen₂ hne
    have hDiffIdx : ∃ (m : ℕ) (hm₁ : m < σ₁.length) (hm₂ : m < σ₂.length),
        σ₁[m]'hm₁ ≠ σ₂[m]'hm₂ := by
      by_contra hAllEq
      simp only [not_exists, not_ne_iff] at hAllEq
      exact hne (List.ext_getElem (hlen₁.trans hlen₂.symm) hAllEq)
    obtain ⟨m, hm₁, hm₂, hbit_ne⟩ := hDiffIdx
    have hm_c : m < cPlanes.length := by omega
    let q := cPlanes[m]'hm_c
    have hq_ne : q.1 ≠ 0 := hcPlanes_ne0 q (List.getElem_mem hm_c)
    have hm_z₁ : m < (List.zipWith flipPlane cPlanes σ₁).length := by
      simp [List.length_zipWith, hlen₁, hm_c]
    have hm_z₂ : m < (List.zipWith flipPlane cPlanes σ₂).length := by
      simp [List.length_zipWith, hlen₂, hm_c]
    have hmem₁ : flipPlane q (σ₁[m]'hm₁) ∈ mkCell σ₁ := by
      have h1 : (List.zipWith flipPlane cPlanes σ₁)[m]'hm_z₁ ∈ mkCell σ₁ :=
        List.mem_append_right _ (List.getElem_mem hm_z₁)
      rwa [List.getElem_zipWith] at h1
    have hmem₂ : flipPlane q (σ₂[m]'hm₂) ∈ mkCell σ₂ := by
      have h1 : (List.zipWith flipPlane cPlanes σ₂)[m]'hm_z₂ ∈ mkCell σ₂ :=
        List.mem_append_right _ (List.getElem_mem hm_z₂)
      rwa [List.getElem_zipWith] at h1
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    cases hb₁ : σ₁[m]'hm₁ <;> cases hb₂ : σ₂[m]'hm₂
    · exact hbit_ne (hb₁.trans hb₂.symm)
    · rw [hb₁] at hmem₁; rw [hb₂] at hmem₂
      dsimp only [flipPlane] at hmem₁ hmem₂
      have hlt₁ := hIntSubOpen (mkCell σ₁) y hy₁ (-q.1, -q.2) hmem₁ (neg_ne_zero.mpr hq_ne)
      have hlt₂ := hIntSubOpen (mkCell σ₂) y hy₂ q hmem₂ hq_ne
      simp only [inner_neg_left] at hlt₁
      linarith
    · rw [hb₁] at hmem₁; rw [hb₂] at hmem₂
      dsimp only [flipPlane] at hmem₁ hmem₂
      have hlt₁ := hIntSubOpen (mkCell σ₁) y hy₁ q hmem₁ hq_ne
      have hlt₂ := hIntSubOpen (mkCell σ₂) y hy₂ (-q.1, -q.2) hmem₂ (neg_ne_zero.mpr hq_ne)
      simp only [inner_neg_left] at hlt₂
      linarith
    · exact hbit_ne (hb₁.trans hb₂.symm)
  let R_disj : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
  have hPairRaw : List.Pairwise R_disj ((allBoolLists cPlanes.length).map mkCell) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have hne_σ : (allBoolLists cPlanes.length)[i]'hi ≠ (allBoolLists cPlanes.length)[j]'hj :=
      (List.pairwise_iff_getElem.mp (hAllBoolNodup cPlanes.length)) i j hi hj hij
    have hlen_i : ((allBoolLists cPlanes.length)[i]'hi).length = cPlanes.length :=
      (hAllBoolLen _ _).mp (List.getElem_mem hi)
    have hlen_j : ((allBoolLists cPlanes.length)[j]'hj).length = cPlanes.length :=
      (hAllBoolLen _ _).mp (List.getElem_mem hj)
    exact hMkDisj _ _ hlen_i hlen_j hne_σ
  have hPairCells : List.Pairwise R_disj cells_T := by
    rw [hCells_eq]
    exact hPairRaw.filter _
  have hAvoidPlanes : ∀ (L : List (R3 × ℝ)), (∀ q ∈ L, q.1 ≠ 0) →
      ∀ (V : Set R3), IsOpen V → V.Nonempty → ∃ z ∈ V, ∀ q ∈ L, inner ℝ q.1 z ≠ q.2 := by
    intro L
    induction L with
    | nil =>
        intro _ V _ ⟨z, hz⟩
        exact ⟨z, hz, by simp⟩
    | cons q rest ih =>
        intro hL_ne V hV_open ⟨x₀, hx₀⟩
        have hq_ne : q.1 ≠ 0 := hL_ne q List.mem_cons_self
        have hrest_ne : ∀ q' ∈ rest, q'.1 ≠ 0 :=
          fun q' hq' => hL_ne q' (List.mem_cons_of_mem _ hq')
        let V' : Set R3 := V \ {x : R3 | inner ℝ q.1 x = q.2}
        have hV'_open : IsOpen V' :=
          hV_open.sdiff (isClosed_eq (hContInner q.1) continuous_const)
        have hV'_ne : V'.Nonempty := by
          by_cases hEq : inner ℝ q.1 x₀ = q.2
          · obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀
            have hnorm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_ne
            let ε : ℝ := (r / 2) / ‖q.1‖
            have hε_pos : 0 < ε := div_pos (by linarith) hnorm_pos
            refine ⟨x₀ + ε • q.1, ⟨?_, ?_⟩⟩
            · apply hBall
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (le_of_lt hε_pos), div_mul_cancel₀ _ (ne_of_gt hnorm_pos)]
              linarith
            · change inner ℝ q.1 (x₀ + ε • q.1) ≠ q.2
              rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hEq]
              have hpos_term : 0 < ε * ‖q.1‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos hnorm_pos)
              linarith
          · exact ⟨x₀, hx₀, hEq⟩
        obtain ⟨z, ⟨hzV, hz_q⟩, hz_rest⟩ := ih hrest_ne V' hV'_open hV'_ne
        refine ⟨z, hzV, ?_⟩
        intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'_rest
        · exact hz_q
        · exact hz_rest q' hq'_rest
  have hClosedUnionList : ∀ (L : List PolyCell3),
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
        have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
          ext x; simp
        rw [hEq]
        exact isClosed_empty
    | cons H rest ih =>
        have hEq : {x : R3 | ∃ H' ∈ H :: rest, x ∈ polyCellSet H'} =
            polyCellSet H ∪ {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'} := by
          ext x; simp
        rw [hEq]
        exact (hClosedCell H).union ih
  let C_union : Set R3 := {x : R3 | ∃ H ∈ cells_T, x ∈ polyCellSet H}
  have hClosedUnion : IsClosed C_union := hClosedUnionList cells_T
  have hIntSubClosure : interior (polyCellSet H₀) ⊆ closure C_union := by
    intro y hy_int
    rw [mem_closure_iff]
    intro W hW_open hyW
    obtain ⟨z, ⟨hzW, hz_int⟩, hz_avoid⟩ :=
      hAvoidPlanes cPlanes hcPlanes_ne0 (W ∩ interior (polyCellSet H₀))
        (hW_open.inter isOpen_interior) ⟨y, hyW, hy_int⟩
    let σ_z : List Bool :=
      cPlanes.map (fun q => @decide (inner ℝ q.1 z < q.2) (Classical.propDecidable _))
    have hσ_z_len : σ_z.length = cPlanes.length := List.length_map _
    have hσ_z_mem : σ_z ∈ allBoolLists cPlanes.length := (hAllBoolLen _ _).mpr hσ_z_len
    have hz_open : z ∈ openCell (mkCell σ_z) := by
      intro q hq
      rcases List.mem_append.mp hq with hq0 | hqz
      · exact hIntSubOpen H₀ z hz_int q hq0 (hNe0_T q hq0)
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hqz
        have hm_c : m < cPlanes.length := by
          simp only [List.length_zipWith, hσ_z_len, min_self] at hm
          exact hm
        have hm_σ : m < σ_z.length := by omega
        have hget : (List.zipWith flipPlane cPlanes σ_z)[m]'hm =
            flipPlane (cPlanes[m]'hm_c) (σ_z[m]'hm_σ) := List.getElem_zipWith
        rw [hget]
        let p_m := cPlanes[m]'hm_c
        have hbit : σ_z[m]'hm_σ = @decide (inner ℝ p_m.1 z < p_m.2) (Classical.propDecidable _) :=
          List.getElem_map _
        rw [hbit]
        rcases lt_or_gt_of_ne (hz_avoid p_m (List.getElem_mem hm_c)) with hlt | hgt
        · have hd_true : @decide (inner ℝ p_m.1 z < p_m.2) (Classical.propDecidable _) = true := by
            rwa [@decide_eq_true_eq _ (Classical.propDecidable _)]
          rw [hd_true]
          exact hlt
        · have hd_false : @decide (inner ℝ p_m.1 z < p_m.2) (Classical.propDecidable _) = false :=
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (not_lt_of_gt hgt)
          rw [hd_false]
          change inner ℝ (-p_m.1) z < -p_m.2
          rw [inner_neg_left]
          linarith
    have hz_int_mk : z ∈ interior (polyCellSet (mkCell σ_z)) := hOpenSubInt (mkCell σ_z) hz_open
    have hmk_mem : mkCell σ_z ∈ cells_T := by
      rw [hCells_eq]
      refine List.mem_filter.mpr ⟨List.mem_map_of_mem hσ_z_mem, ?_⟩
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      exact ⟨z, hz_int_mk⟩
    exact ⟨z, hzW, ⟨mkCell σ_z, hmk_mem, interior_subset hz_int_mk⟩⟩
  have hPart_T : IsPolyCellPartition (polyCellSet H₀) cells_T := by
    refine ⟨fun H hH => (hMemCells H hH).1, ?_, ?_⟩
    · intro i j hij
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hPairCells) i.val j.val i.isLt j.isLt hlt
      · exact ((List.pairwise_iff_getElem.mp hPairCells) j.val i.val j.isLt i.isLt hgt).symm
    · apply Set.Subset.antisymm
      · have hClosEq : closure (interior (polyCellSet H₀)) = closure (polyCellSet H₀) :=
          (hConvCell H₀).closure_interior_eq_closure_of_nonempty_interior hInt_T
        calc polyCellSet H₀
            = closure (polyCellSet H₀) := (hClosedCell H₀).closure_eq.symm
          _ = closure (interior (polyCellSet H₀)) := hClosEq.symm
          _ ⊆ closure (closure C_union) := closure_mono hIntSubClosure
          _ = C_union := by rw [closure_closure, hClosedUnion.closure_eq]
      · rintro x ⟨H, hH, hxH⟩
        obtain ⟨_, σ, _, rfl⟩ := hMemCells H hH
        exact hMkSub σ hxH
  let L₀ : R3 → ℝ := fun y => inner ℝ a₀.1 y + a₀.2
  let L_θ : R3 → ℝ := fun y => inner ℝ a_θ.1 y + a_θ.2
  let L_r : R3 → ℝ := fun y => inner ℝ a_r.1 y + a_r.2
  have hBranchAndSlope : ∀ H ∈ cells_T,
      polyCellSet H ⊆ polyCellSet H₀ ∧
      (∀ q ∈ H, q.1 ≠ 0) ∧
      ∃ (w_H : R3) (d_H : ℝ),
        (∀ y ∈ polyCellSet H, Ψ_fn y = inner ℝ w_H y + d_H) ∧
        ((∃ y₀ ∈ polyCellSet H, Ψ_fn y₀ < 1) →
          ∀ q₀ ∈ polyCellSet H₀, ∀ q₁ ∈ polyCellSet H₀,
            f₂_fn q₀ = 0 → f₂_fn q₁ = 1 →
            (ℓ_a ≤ |Φ_step q₀ 0| → max (|Φ_step q₀ 1 - p.1|) (|Φ_step q₀ 2 - p.2|) = r₀) →
            (ℓ_a ≤ |Φ_step q₁ 0| → 2 ≤ inner ℝ a_r.1 q₁ + a_r.2) →
            (3 / 10 : ℝ) ≤ inner ℝ w_H (q₁ - q₀)) := by
    intro H hH
    obtain ⟨_, σ, hσ_len, rfl⟩ := hMemCells H hH
    let S : Set R3 := polyCellSet (mkCell σ)
    have hSubS : S ⊆ polyCellSet H₀ := hMkSub σ
    have hNe0S : ∀ q ∈ mkCell σ, q.1 ≠ 0 := hMkNe0 σ hσ_len
    have hSignsS := hMkSigns σ hσ_len
    have hΨ_eq : ∀ y ∈ S,
        Ψ_fn y = min 1 (max (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * L₀ y) (L_r y) - L_θ y) (L₀ y)) := by
      intro y hy
      obtain ⟨hf2_y, hth_y, hr_y⟩ := hAff y (hSubS hy)
      dsimp only [Ψ_fn, sdTiltPsi]
      rw [hf2_y, hth_y, hr_y]
    have hL₀_hi : ∀ y ∈ S, L₀ y ≤ 1 := by
      intro y hy
      have hb := (hf₂_bounds y (hSubS hy)).2
      rwa [(hAff y (hSubS hy)).1] at hb
    have hEndpoints : ∀ {q₀ q₁ : R3}, q₀ ∈ polyCellSet H₀ → q₁ ∈ polyCellSet H₀ →
        f₂_fn q₀ = 0 → f₂_fn q₁ = 1 →
        inner ℝ a₀.1 (q₁ - q₀) = 1 ∧ inner ℝ a_θ.1 (q₁ - q₀) ≤ 1 / 5 := by
      intro q₀ q₁ hq₀ hq₁ hf₀ hf₁
      have h0 : inner ℝ a₀.1 (q₁ - q₀) = 1 := by
        have ha₀_0 := (hAff q₀ hq₀).1
        have ha₀_1 := (hAff q₁ hq₁).1
        rw [inner_sub_right]
        linarith
      have hth : inner ℝ a_θ.1 (q₁ - q₀) ≤ 1 / 5 := by
        have hosc := hOsc q₁ hq₁ q₀ hq₀
        rw [(hAff q₁ hq₁).2.1, (hAff q₀ hq₀).2.1] at hosc
        have hdiff : (inner ℝ a_θ.1 q₁ + a_θ.2) - (inner ℝ a_θ.1 q₀ + a_θ.2) =
            inner ℝ a_θ.1 (q₁ - q₀) := by rw [inner_sub_right]; ring
        rw [hdiff] at hosc
        exact (abs_le.mp hosc).2
      exact ⟨h0, hth⟩
    have hp₀ : (∀ y ∈ S, (3 / 4 : ℝ) + (1 / 2 : ℝ) * L₀ y ≤ L_r y) ∨
        (∀ y ∈ S, L_r y ≤ (3 / 4 : ℝ) + (1 / 2 : ℝ) * L₀ y) := by
      rcases hSignsS ((1 / 2 : ℝ) • a₀.1 - a_r.1, a_r.2 - ((3 / 4 : ℝ) + (1 / 2 : ℝ) * a₀.2))
        (by simp [planes, sdComparisonPlanes]) with h | h
      · refine Or.inl fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left, real_inner_smul_left] at hy'
        dsimp only [L₀, L_r]; linarith
      · refine Or.inr fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left, real_inner_smul_left] at hy'
        dsimp only [L₀, L_r]; linarith
    have hp₁ : (∀ y ∈ S, (3 / 4 : ℝ) + (1 / 2 : ℝ) * L₀ y - L_θ y ≤ L₀ y) ∨
        (∀ y ∈ S, L₀ y ≤ (3 / 4 : ℝ) + (1 / 2 : ℝ) * L₀ y - L_θ y) := by
      rcases hSignsS ((-1 / 2 : ℝ) • a₀.1 - a_θ.1, -(3 / 4 : ℝ) + (1 / 2 : ℝ) * a₀.2 + a_θ.2)
        (by simp [planes, sdComparisonPlanes]) with h | h
      · refine Or.inl fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left, real_inner_smul_left] at hy'
        dsimp only [L₀, L_θ]; linarith
      · refine Or.inr fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left, real_inner_smul_left] at hy'
        dsimp only [L₀, L_θ]; linarith
    have hp₂ : (∀ y ∈ S, L_r y - L_θ y ≤ L₀ y) ∨
        (∀ y ∈ S, L₀ y ≤ L_r y - L_θ y) := by
      rcases hSignsS (a_r.1 - a_θ.1 - a₀.1, a₀.2 + a_θ.2 - a_r.2)
        (by simp [planes, sdComparisonPlanes]) with h | h
      · refine Or.inl fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left] at hy'
        dsimp only [L₀, L_θ, L_r]; linarith
      · refine Or.inr fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left] at hy'
        dsimp only [L₀, L_θ, L_r]; linarith
    have hp₃ : (∀ y ∈ S, (3 / 4 : ℝ) + (1 / 2 : ℝ) * L₀ y - L_θ y ≤ 1) ∨
        (∀ y ∈ S, 1 ≤ (3 / 4 : ℝ) + (1 / 2 : ℝ) * L₀ y - L_θ y) := by
      rcases hSignsS ((1 / 2 : ℝ) • a₀.1 - a_θ.1, (1 / 4 : ℝ) - (1 / 2 : ℝ) * a₀.2 + a_θ.2)
        (by simp [planes, sdComparisonPlanes]) with h | h
      · refine Or.inl fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left, real_inner_smul_left] at hy'
        dsimp only [L₀, L_θ]; linarith
      · refine Or.inr fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left, real_inner_smul_left] at hy'
        dsimp only [L₀, L_θ]; linarith
    have hp₄ : (∀ y ∈ S, L_r y - L_θ y ≤ 1) ∨
        (∀ y ∈ S, 1 ≤ L_r y - L_θ y) := by
      rcases hSignsS (a_r.1 - a_θ.1, 1 - a_r.2 + a_θ.2)
        (by simp [planes, sdComparisonPlanes]) with h | h
      · refine Or.inl fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left] at hy'
        dsimp only [L_θ, L_r]; linarith
      · refine Or.inr fun y hy => ?_
        have hy' := h y hy
        simp only [inner_sub_left] at hy'
        dsimp only [L_θ, L_r]; linarith
    refine ⟨hSubS, hNe0S, ?_⟩
    rcases hp₀ with h0_le | h0_ge
    · rcases hp₁ with h1_le | h1_ge
      · refine ⟨a₀.1, a₀.2, ?_, ?_⟩
        · intro y hy
          rw [hΨ_eq y hy, min_eq_left (h0_le y hy), max_eq_right (h1_le y hy),
            min_eq_right (hL₀_hi y hy)]
        · intro _ q₀ hq₀ q₁ hq₁ hf₀ hf₁ _ _
          linarith [(hEndpoints hq₀ hq₁ hf₀ hf₁).1]
      · rcases hp₃ with h3_le | h3_ge
        · refine ⟨(1 / 2 : ℝ) • a₀.1 - a_θ.1, (3 / 4 : ℝ) + (1 / 2 : ℝ) * a₀.2 - a_θ.2, ?_, ?_⟩
          · intro y hy
            rw [hΨ_eq y hy, min_eq_left (h0_le y hy), max_eq_left (h1_ge y hy),
              min_eq_right (h3_le y hy), inner_sub_left, real_inner_smul_left]
            dsimp only [L₀, L_θ]; ring
          · intro _ q₀ hq₀ q₁ hq₁ hf₀ hf₁ _ _
            obtain ⟨hs0, hsth⟩ := hEndpoints hq₀ hq₁ hf₀ hf₁
            rw [inner_sub_left, real_inner_smul_left, hs0]
            linarith
        · refine ⟨0, 1, ?_, ?_⟩
          · intro y hy
            rw [hΨ_eq y hy, min_eq_left (h0_le y hy), max_eq_left (h1_ge y hy),
              min_eq_left (h3_ge y hy), inner_zero_left, zero_add]
          · rintro ⟨y₀, hy₀, hlt1⟩
            exfalso
            have heq1 : Ψ_fn y₀ = 1 := by
              rw [hΨ_eq y₀ hy₀, min_eq_left (h0_le y₀ hy₀), max_eq_left (h1_ge y₀ hy₀),
                min_eq_left (h3_ge y₀ hy₀)]
            linarith
    · rcases hp₂ with h2_le | h2_ge
      · refine ⟨a₀.1, a₀.2, ?_, ?_⟩
        · intro y hy
          rw [hΨ_eq y hy, min_eq_right (h0_ge y hy), max_eq_right (h2_le y hy),
            min_eq_right (hL₀_hi y hy)]
        · intro _ q₀ hq₀ q₁ hq₁ hf₀ hf₁ _ _
          linarith [(hEndpoints hq₀ hq₁ hf₀ hf₁).1]
      · rcases hp₄ with h4_le | h4_ge
        · refine ⟨a_r.1 - a_θ.1, a_r.2 - a_θ.2, ?_, ?_⟩
          · intro y hy
            rw [hΨ_eq y hy, min_eq_right (h0_ge y hy), max_eq_left (h2_ge y hy),
              min_eq_right (h4_le y hy), inner_sub_left]
            dsimp only [L_r, L_θ]; ring
          · rintro ⟨y₀, hy₀, _⟩ q₀ hq₀ q₁ hq₁ hf₀ hf₁ hCol₀ hCol₁
            have hy₀_T : y₀ ∈ polyCellSet H₀ := hSubS hy₀
            have hOut : ∀ y ∈ polyCellSet H₀, ℓ_a ≤ |Φ_step y 0| := by
              rcases hSlab_a with hNeg | hMid | hPos
              · exact fun y hy => le_trans (by linarith [hNeg y hy]) (neg_le_abs _)
              · exfalso
                have habs_y₀ : |Φ_step y₀ 0| ≤ ℓ_a := hMid y₀ hy₀_T
                have hdiv_ge1 : 1 ≤ (ℓ_b - |Φ_step y₀ 0|) / (ℓ_b - ℓ_a) :=
                  (one_le_div (by linarith)).mpr (by linarith)
                have hth_eq1 : sdTiltTheta Φ_step ℓ_a ℓ_b y₀ = 1 := by
                  dsimp only [sdTiltTheta]
                  rw [min_eq_left hdiv_ge1, max_eq_right zero_le_one]
                have hLθ_1 : L_θ y₀ = 1 := by
                  dsimp only [L_θ]
                  rw [← (hAff y₀ hy₀_T).2.1, hth_eq1]
                have hL₀_nn : 0 ≤ L₀ y₀ := by
                  have hb := (hf₂_bounds y₀ hy₀_T).1
                  rwa [(hAff y₀ hy₀_T).1] at hb
                have hLr_hi := h0_ge y₀ hy₀
                have hL₀_lo := h2_ge y₀ hy₀
                linarith
              · exact fun y hy => le_trans (hPos y hy) (le_abs_self _)
            obtain ⟨_, hsth⟩ := hEndpoints hq₀ hq₁ hf₀ hf₁
            have hLr_q₀ : L_r q₀ = 0 := by
              dsimp only [L_r]
              rw [← (hAff q₀ hq₀).2.2, hCol₀ (hOut q₀ hq₀), sub_self, abs_zero, zero_div]
            have hLr_q₁ : 2 ≤ L_r q₁ := hCol₁ (hOut q₁ hq₁)
            have hDiff_r : inner ℝ a_r.1 (q₁ - q₀) = L_r q₁ - L_r q₀ := by
              dsimp only [L_r]; rw [inner_sub_right]; ring
            rw [inner_sub_left, hDiff_r]
            linarith
        · refine ⟨0, 1, ?_, ?_⟩
          · intro y hy
            rw [hΨ_eq y hy, min_eq_right (h0_ge y hy), max_eq_left (h2_ge y hy),
              min_eq_left (h4_ge y hy), inner_zero_left, zero_add]
          · rintro ⟨y₀, hy₀, hlt1⟩
            exfalso
            have heq1 : Ψ_fn y₀ = 1 := by
              rw [hΨ_eq y₀ hy₀, min_eq_right (h0_ge y₀ hy₀), max_eq_left (h2_ge y₀ hy₀),
                min_eq_left (h4_ge y₀ hy₀)]
            linarith
  refine ⟨hPart_T, ?_, ?_⟩
  · intro H hH
    obtain ⟨hSubH, hNe0H, w_H, d_H, hw_H, _⟩ := hBranchAndSlope H hH
    exact ⟨hSubH, hNe0H, w_H, d_H, hw_H⟩
  · intro H hH hy₀ w d hwd q₀ hq₀ q₁ hq₁ hf₀ hf₁ hCol₀ hCol₁
    obtain ⟨_, _, w_H, d_H, hw_H, hSlope_H⟩ := hBranchAndSlope H hH
    have hw_eq : w = w_H :=
      hGradUniq (hPart_T.1 H hH) (fun y hy => (hwd y hy).symm.trans (hw_H y hy))
    rw [hw_eq]
    exact hSlope_H hy₀ q₀ hq₀ q₁ hq₁ hf₀ hf₁ hCol₀ hCol₁


theorem bounded_poly_partition_generic_cslit_and_sublevel (R_box δ_r μ_r η₀ : ℝ) (W_core : Set R3) (cells_core : List PolyCell3) (Ψ_K : R3 → ℝ)
    (hRbox_pos : 0 < R_box)
    (hμ_pos : 0 < μ_r) (hμ_le : 2 * μ_r ≤ δ_r)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ (1 / 16 : ℝ) * μ_r)
    (hComp_W : IsCompact W_core) (hW_ne : W_core.Nonempty)
    (hW_in_box : W_core ⊆ openCube3 R_box)
    (hPart_W : IsPolyCellPartition W_core cells_core)
    (hCont_Ψ : ContinuousOn Ψ_K W_core)
    (hCell_aff : ∀ H ∈ cells_core,
      (∀ q ∈ H, q.1 ≠ 0) ∧ ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) :
    ∃ (c_slit : ℝ) (cells_MK : List PolyCell3) (planes_1 : List (R3 × ℝ)) (G₁ : R3 → ℝ),
      let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}
      c_slit ∈ Set.Ioo (15 / 32 : ℝ) (17 / 32) ∧
      2 * c_slit * η₀ < δ_r - (15 / 8 : ℝ) * μ_r ∧
      (∀ H ∈ cells_core,
        polyCellSet H ⊆ closedCube3 R_box ∧
        ∀ q₁ ∈ H, ∀ q₂ ∈ H, ∀ q₃ ∈ H,
          det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 →
          pullbackSolve3 q₁ q₂ q₃ ∈ polyCellSet H →
          Ψ_K (pullbackSolve3 q₁ q₂ q₃) ≠ c_slit) ∧
      IsCompact M_K ∧
      IsPolyCellPartition M_K cells_MK ∧
      IsGlobalPA G₁ ∧
      (∀ y ∈ W_core, G₁ y = -Ψ_K y) ∧
      HasCubeGridPlanes planes_1 R_box 1 ∧
      (∃ cells_G₁ : List PolyCell3, IsPolyCellPartition Set.univ cells_G₁ ∧
        (∀ H ∈ cells_G₁, (∃ w c, ∀ x ∈ polyCellSet H, G₁ x = inner ℝ w x + c) ∧
          ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_1)) ∧
      (∀ ν ∈ arrRealizable planes_1 R_box, arrRank planes_1 ν = 0 →
        G₁ (arrBary planes_1 R_box ν) ≠ -c_slit) :=
by
  classical

  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]

  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_inner : ∀ v : R3, Continuous (fun x : R3 => inner ℝ v x) := by
    intro v
    have hEq : (fun x : R3 => inner ℝ v x) =
        (fun x : R3 => (v 0 * x 0 + v 1 * x 1) + v 2 * x 2) := by
      funext x
      rw [hInnerR3]
    rw [hEq]
    exact ((continuous_const.mul (hCont_coord 0)).add
      (continuous_const.mul (hCont_coord 1))).add
      (continuous_const.mul (hCont_coord 2))

  have hCrossDot : ∀ a b c : R3, inner ℝ c (crossR3 a b) = det3Vec a b c := by
    intro a b c
    rw [hInnerR3]
    dsimp only [crossR3, det3Vec]
    rw [hMk0, hMk1, hMk2]
    ring

  have hCrossOrth1 : ∀ a b : R3, inner ℝ a (crossR3 a b) = 0 := by
    intro a b
    rw [hInnerR3]
    dsimp only [crossR3]
    rw [hMk0, hMk1, hMk2]
    ring

  have hCrossOrth2 : ∀ a b : R3, inner ℝ b (crossR3 a b) = 0 := by
    intro a b
    rw [hInnerR3]
    dsimp only [crossR3]
    rw [hMk0, hMk1, hMk2]
    ring

  have hTripleCross : ∀ u a b : R3,
      crossR3 u (crossR3 a b) = (inner ℝ u b) • a - (inner ℝ u a) • b := by
    intro u a b
    refine PiLp.ext fun i => ?_
    rw [hInnerR3 u b, hInnerR3 u a]
    fin_cases i <;>
    · simp [crossR3, BraidClosure.mkR3]
      ring

  have hCramerPoly : ∀ (a b c x : R3) (i : Fin 3),
      det3Vec a b c * x i =
        inner ℝ a x * (crossR3 b c) i +
        inner ℝ b x * (crossR3 c a) i +
        inner ℝ c x * (crossR3 a b) i := by
    intro a b c x i
    rw [hInnerR3 a x, hInnerR3 b x, hInnerR3 c x]
    fin_cases i <;>
    · simp [det3Vec, crossR3, BraidClosure.mkR3]
      ring

  have hCramerEq : ∀ (q₁ q₂ q₃ : R3 × ℝ) (x : R3),
      det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 →
      inner ℝ q₁.1 x = q₁.2 →
      inner ℝ q₂.1 x = q₂.2 →
      inner ℝ q₃.1 x = q₃.2 →
      x = pullbackSolve3 q₁ q₂ q₃ := by
    intro q₁ q₂ q₃ x hD h1 h2 h3
    refine PiLp.ext fun i => ?_
    dsimp only [pullbackSolve3]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← h1, ← h2, ← h3]
    have hpoly := hCramerPoly q₁.1 q₂.1 q₃.1 x i
    calc x i = (det3Vec q₁.1 q₂.1 q₃.1 * x i) / det3Vec q₁.1 q₂.1 q₃.1 :=
          (mul_div_cancel_left₀ (x i) hD).symm
      _ = (inner ℝ q₁.1 x * (crossR3 q₂.1 q₃.1) i +
           inner ℝ q₂.1 x * (crossR3 q₃.1 q₁.1) i +
           inner ℝ q₃.1 x * (crossR3 q₁.1 q₂.1) i) / det3Vec q₁.1 q₂.1 q₃.1 := by
          rw [hpoly]
      _ = inner ℝ q₁.1 x / det3Vec q₁.1 q₂.1 q₃.1 * (crossR3 q₂.1 q₃.1) i +
          inner ℝ q₂.1 x / det3Vec q₁.1 q₂.1 q₃.1 * (crossR3 q₃.1 q₁.1) i +
          inner ℝ q₃.1 x / det3Vec q₁.1 q₂.1 q₃.1 * (crossR3 q₁.1 q₂.1) i := by
          ring

  
  have hClosedPoly : ∀ L : PolyCell3, IsClosed (polyCellSet L) := by
    intro L
    induction L with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (hCont_inner p.1) continuous_const).inter ih

  have hCompactCube : IsCompact (closedCube3 R_box) := by
    have hClosedCube : IsClosed (closedCube3 R_box) := by
      have hEq : closedCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R_box} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R_box)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ R_box ^ 2 := by
      intro i
      have hi : |x i| ≤ R_box := hx i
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

  
  have hListMin : ∀ {α : Type} (L : List α) (f : α → ℝ), L ≠ [] →
      ∃ a₀ ∈ L, ∀ a ∈ L, f a₀ ≤ f a := by
    intro α L f
    induction L with
    | nil =>
      intro h
      contradiction
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        refine ⟨x, List.mem_singleton_self x, fun a ha => ?_⟩
        rcases List.mem_singleton.mp ha with rfl
        exact le_rfl
      | cons y ys =>
        obtain ⟨m, hm_mem, hm_le⟩ := ih (List.cons_ne_nil y ys)
        by_cases hxm : f x ≤ f m
        · refine ⟨x, List.mem_cons_self, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact le_rfl
          · exact le_trans hxm (hm_le a ha')
        · refine ⟨m, List.mem_cons_of_mem x hm_mem, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · linarith
          · exact hm_le a ha'

  
  have hMaxPullback : ∀ (H : PolyCell3) (w : R3),
      (polyCellSet H).Nonempty →
      polyCellSet H ⊆ closedCube3 R_box →
      (∀ q ∈ H, q.1 ≠ 0) →
      ∃ q₁ ∈ H, ∃ q₂ ∈ H, ∃ q₃ ∈ H,
        det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 ∧
        pullbackSolve3 q₁ q₂ q₃ ∈ polyCellSet H ∧
        ∀ y ∈ polyCellSet H, inner ℝ w y ≤ inner ℝ w (pullbackSolve3 q₁ q₂ q₃) := by
    intro H w hNe hBox hNe0
    have hCompH : IsCompact (polyCellSet H) :=
      IsCompact.of_isClosed_subset hCompactCube (hClosedPoly H) hBox
    obtain ⟨y₀, hy₀_H, hy₀_max_on⟩ :=
      hCompH.exists_isMaxOn hNe (hCont_inner w).continuousOn
    have hy₀_max : ∀ y ∈ polyCellSet H, inner ℝ w y ≤ inner ℝ w y₀ :=
      isMaxOn_iff.mp hy₀_max_on
    let M_star : ℝ := inner ℝ w y₀
    let F_star : Set R3 := {x : R3 | x ∈ polyCellSet H ∧ inner ℝ w x = M_star}
    have hy₀_F : y₀ ∈ F_star := ⟨hy₀_H, rfl⟩

    have hRayStep : ∀ (x : R3), x ∈ F_star → ∀ (u : R3), u ≠ 0 →
        ∃ q_star ∈ H, ∃ x' ∈ F_star,
          inner ℝ q_star.1 u ≠ 0 ∧
          inner ℝ q_star.1 x' = q_star.2 ∧
          ∀ q : R3 × ℝ, inner ℝ q.1 x = q.2 → inner ℝ q.1 u = 0 → inner ℝ q.1 x' = q.2 := by
      intro x hx_F u hu_ne
      let d : R3 := if 0 ≤ inner ℝ w u then u else -u
      have hd_ne : d ≠ 0 := by
        dsimp only [d]
        split_ifs
        · exact hu_ne
        · exact neg_ne_zero.mpr hu_ne
      have hwd_nonneg : 0 ≤ inner ℝ w d := by
        dsimp only [d]
        split_ifs with hw
        · exact hw
        · rw [inner_neg_right]
          linarith
      have hd_zero_of_u : ∀ a : R3, inner ℝ a u = 0 → inner ℝ a d = 0 := by
        intro a hau
        dsimp only [d]
        split_ifs
        · exact hau
        · rw [inner_neg_right, hau, neg_zero]
      have hu_ne_of_d : ∀ a : R3, inner ℝ a d ≠ 0 → inner ℝ a u ≠ 0 :=
        fun a had hau => had (hd_zero_of_u a hau)
      let H_pos : List (R3 × ℝ) := H.filter (fun q => decide (0 < inner ℝ q.1 d))
      have hHpos_ne : H_pos ≠ [] := by
        intro hEmpty
        have hAllLe : ∀ q ∈ H, inner ℝ q.1 d ≤ 0 := by
          intro q hq
          by_contra hnot
          have hpos : 0 < inner ℝ q.1 d := not_le.mp hnot
          have hmem : q ∈ H_pos := List.mem_filter.mpr ⟨hq, decide_eq_true hpos⟩
          rw [hEmpty] at hmem
          cases hmem
        have hExistsCoord : ∃ i : Fin 3, d i ≠ 0 := by
          by_contra hNoCoord
          apply hd_ne
          refine PiLp.ext fun i => ?_
          by_contra hdi
          exact hNoCoord ⟨i, hdi⟩
        obtain ⟨i, hdi_ne⟩ := hExistsCoord
        have hdi_pos : 0 < |d i| := abs_pos.mpr hdi_ne
        let t_big : ℝ := (|x i| + R_box + 1) / |d i|
        have ht_pos : 0 < t_big := by
          dsimp only [t_big]
          exact div_pos (by linarith [abs_nonneg (x i)]) hdi_pos
        let z : R3 := x + t_big • d
        have hz_H : z ∈ polyCellSet H := by
          intro q hq
          dsimp only [z]
          rw [inner_add_right, inner_smul_right]
          have hqx : inner ℝ q.1 x ≤ q.2 := hx_F.1 q hq
          have hqd : inner ℝ q.1 d ≤ 0 := hAllLe q hq
          have hprod : t_big * inner ℝ q.1 d ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hqd
          linarith
        have hz_box : |z i| ≤ R_box := hBox hz_H i
        have hz_coord : z i = x i + t_big * d i := by
          simp [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have htd_abs : |t_big * d i| = |x i| + R_box + 1 := by
          rw [abs_mul, abs_of_pos ht_pos]
          dsimp only [t_big]
          exact div_mul_cancel₀ (|x i| + R_box + 1) (ne_of_gt hdi_pos)
        have htri : |t_big * d i| ≤ |z i| + |x i| := by
          have hsub : t_big * d i = z i + (-x i) := by rw [hz_coord]; ring
          calc |t_big * d i| = |z i + (-x i)| := by rw [hsub]
            _ ≤ |z i| + |-x i| := abs_add_le (z i) (-x i)
            _ = |z i| + |x i| := by rw [abs_neg]
        linarith
      obtain ⟨q_star, hq_mem_pos, hq_min⟩ :=
        hListMin H_pos (fun q : R3 × ℝ => (q.2 - inner ℝ q.1 x) / inner ℝ q.1 d) hHpos_ne
      have hq_filt := List.mem_filter.mp hq_mem_pos
      have hq_in_H : q_star ∈ H := hq_filt.1
      have hq_pos : 0 < inner ℝ q_star.1 d := of_decide_eq_true hq_filt.2
      let t_star : ℝ := (q_star.2 - inner ℝ q_star.1 x) / inner ℝ q_star.1 d
      have ht_nonneg : 0 ≤ t_star := by
        dsimp only [t_star]
        exact div_nonneg (by linarith [hx_F.1 q_star hq_in_H]) (le_of_lt hq_pos)
      let x' : R3 := x + t_star • d
      have hx'_H : x' ∈ polyCellSet H := by
        intro q hq
        dsimp only [x']
        rw [inner_add_right, inner_smul_right]
        by_cases hqd_pos : 0 < inner ℝ q.1 d
        · have hq_pos_mem : q ∈ H_pos :=
            List.mem_filter.mpr ⟨hq, decide_eq_true hqd_pos⟩
          have hle_ratio : t_star ≤ (q.2 - inner ℝ q.1 x) / inner ℝ q.1 d :=
            hq_min q hq_pos_mem
          have hmul : t_star * inner ℝ q.1 d ≤ q.2 - inner ℝ q.1 x := by
            calc t_star * inner ℝ q.1 d
                ≤ ((q.2 - inner ℝ q.1 x) / inner ℝ q.1 d) * inner ℝ q.1 d :=
                  mul_le_mul_of_nonneg_right hle_ratio (le_of_lt hqd_pos)
              _ = q.2 - inner ℝ q.1 x :=
                  div_mul_cancel₀ (q.2 - inner ℝ q.1 x) (ne_of_gt hqd_pos)
          linarith
        · have hqd_le : inner ℝ q.1 d ≤ 0 := not_lt.mp hqd_pos
          have hmul : t_star * inner ℝ q.1 d ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht_nonneg hqd_le
          linarith [hx_F.1 q hq]
      have hx'_F : x' ∈ F_star := by
        refine ⟨hx'_H, ?_⟩
        have hle : inner ℝ w x' ≤ M_star := hy₀_max x' hx'_H
        have hge : M_star ≤ inner ℝ w x' := by
          dsimp only [x']
          rw [inner_add_right, inner_smul_right, hx_F.2]
          linarith [mul_nonneg ht_nonneg hwd_nonneg]
        exact le_antisymm hle hge
      have hq_act : inner ℝ q_star.1 x' = q_star.2 := by
        dsimp only [x', t_star]
        rw [inner_add_right, inner_smul_right,
            div_mul_cancel₀ (q_star.2 - inner ℝ q_star.1 x) (ne_of_gt hq_pos)]
        ring
      refine ⟨q_star, hq_in_H, x', hx'_F,
        hu_ne_of_d q_star.1 (ne_of_gt hq_pos), hq_act, ?_⟩
      intro q hqx hqu
      dsimp only [x']
      rw [inner_add_right, inner_smul_right, hd_zero_of_u q.1 hqu, mul_zero, add_zero]
      exact hqx

    
    let u₁ : R3 := BraidClosure.mkR3 1 0 0
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0
      have hc : u₁ 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
      rw [hMk0] at hc
      norm_num at hc
    obtain ⟨q₁, hq₁_H, x₁, hx₁_F, _, hq₁_x₁, _⟩ := hRayStep y₀ hy₀_F u₁ hu₁_ne
    have hq₁_ne : q₁.1 ≠ 0 := hNe0 q₁ hq₁_H

    
    let perpVec : R3 → R3 := fun a =>
      if a 0 = 0 ∧ a 1 = 0 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 (-a 1) (a 0) 0
    have hPerpNe : ∀ a : R3, perpVec a ≠ 0 := by
      intro a h0
      dsimp only [perpVec] at h0
      split_ifs at h0 with hzz
      · have hc : (BraidClosure.mkR3 1 0 0) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
        rw [hMk0] at hc
        norm_num at hc
      · have hc0 : (BraidClosure.mkR3 (-a 1) (a 0) 0) 0 = (0 : R3) 0 :=
          congrArg (fun v : R3 => v 0) h0
        have hc1 : (BraidClosure.mkR3 (-a 1) (a 0) 0) 1 = (0 : R3) 1 :=
          congrArg (fun v : R3 => v 1) h0
        rw [hMk0] at hc0
        rw [hMk1] at hc1
        simp only [PiLp.zero_apply] at hc0 hc1
        exact hzz ⟨hc1, by linarith⟩
    have hPerpOrth : ∀ a : R3, inner ℝ a (perpVec a) = 0 := by
      intro a
      dsimp only [perpVec]
      split_ifs with hzz
      · rw [hInnerR3, hMk0, hMk1, hMk2, hzz.1]
        ring
      · rw [hInnerR3, hMk0, hMk1, hMk2]
        ring
    let u₂ : R3 := perpVec q₁.1
    obtain ⟨q₂, hq₂_H, x₂, hx₂_F, hq₂_u₂, hq₂_x₂, hPres₂⟩ :=
      hRayStep x₁ hx₁_F u₂ (hPerpNe q₁.1)
    have hq₁_x₂ : inner ℝ q₁.1 x₂ = q₁.2 := hPres₂ q₁ hq₁_x₁ (hPerpOrth q₁.1)

    
    let u₃ : R3 := crossR3 q₁.1 q₂.1
    have hu₃_ne : u₃ ≠ 0 := by
      intro hu₃_0
      have hCrossZero : crossR3 u₂ (0 : R3) = 0 := by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
      have hTrip := hTripleCross u₂ q₁.1 q₂.1
      change crossR3 u₂ u₃ = (inner ℝ u₂ q₂.1) • q₁.1 - (inner ℝ u₂ q₁.1) • q₂.1 at hTrip
      rw [hu₃_0, hCrossZero, real_inner_comm q₂.1 u₂, real_inner_comm q₁.1 u₂,
          hPerpOrth q₁.1, zero_smul, sub_zero] at hTrip
      exact smul_ne_zero hq₂_u₂ hq₁_ne hTrip.symm
    obtain ⟨q₃, hq₃_H, x₃, hx₃_F, hq₃_u₃, hq₃_x₃, hPres₃⟩ :=
      hRayStep x₂ hx₂_F u₃ hu₃_ne
    have hq₁_x₃ : inner ℝ q₁.1 x₃ = q₁.2 := hPres₃ q₁ hq₁_x₂ (hCrossOrth1 q₁.1 q₂.1)
    have hq₂_x₃ : inner ℝ q₂.1 x₃ = q₂.2 := hPres₃ q₂ hq₂_x₂ (hCrossOrth2 q₁.1 q₂.1)
    have hDet_ne : det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 := by
      rw [← hCrossDot q₁.1 q₂.1 q₃.1]
      exact hq₃_u₃
    have hx₃_eq : x₃ = pullbackSolve3 q₁ q₂ q₃ :=
      hCramerEq q₁ q₂ q₃ x₃ hDet_ne hq₁_x₃ hq₂_x₃ hq₃_x₃
    refine ⟨q₁, hq₁_H, q₂, hq₂_H, q₃, hq₃_H, hDet_ne, ?_, ?_⟩
    · rw [← hx₃_eq]
      exact hx₃_F.1
    · intro y hy
      rw [← hx₃_eq, hx₃_F.2]
      exact hy₀_max y hy

  
  have hSuperlevelSlice : ∀ (c_slit : ℝ),
      (∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ),
        (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
        (∀ z ∈ polyCellSet H, c_slit ≤ Ψ_K z → ∃ v ∈ polyCellSet H, c_slit < Ψ_K v)) →
      ∃ cells_MK : List PolyCell3,
        IsPolyCellPartition {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z} cells_MK := by
    intro c_slit hCells
    let cellAt : Fin cells_core.length → PolyCell3 := fun i => cells_core[i.val]'i.isLt
    have hCellAtMem : ∀ i : Fin cells_core.length, cellAt i ∈ cells_core :=
      fun i => List.getElem_mem i.isLt
    let w_of : Fin cells_core.length → R3 :=
      fun i => Classical.choose (hCells (cellAt i) (hCellAtMem i))
    let d_of : Fin cells_core.length → ℝ :=
      fun i => Classical.choose (Classical.choose_spec (hCells (cellAt i) (hCellAtMem i)))
    have hSpec_of : ∀ i : Fin cells_core.length,
        (∀ y ∈ polyCellSet (cellAt i), Ψ_K y = inner ℝ (w_of i) y + d_of i) ∧
        (∀ z ∈ polyCellSet (cellAt i), c_slit ≤ Ψ_K z →
          ∃ v ∈ polyCellSet (cellAt i), c_slit < Ψ_K v) :=
      fun i => Classical.choose_spec (Classical.choose_spec (hCells (cellAt i) (hCellAtMem i)))
    let sliceOf : Fin cells_core.length → PolyCell3 :=
      fun i => cellAt i ++ [(-w_of i, d_of i - c_slit)]

    have hSliceSet : ∀ (i : Fin cells_core.length) (y : R3),
        y ∈ polyCellSet (sliceOf i) ↔ y ∈ polyCellSet (cellAt i) ∧ c_slit ≤ Ψ_K y := by
      intro i y
      constructor
      · intro hy
        have hy_Hi : y ∈ polyCellSet (cellAt i) :=
          fun q hq => hy q (List.mem_append_left _ hq)
        have hy_cut : inner ℝ (-w_of i) y ≤ d_of i - c_slit :=
          hy (-w_of i, d_of i - c_slit)
            (List.mem_append_right _ (List.mem_singleton_self (-w_of i, d_of i - c_slit)))
        rw [inner_neg_left] at hy_cut
        have hΨ_eq : Ψ_K y = inner ℝ (w_of i) y + d_of i := (hSpec_of i).1 y hy_Hi
        exact ⟨hy_Hi, by linarith⟩
      · rintro ⟨hy_Hi, hc⟩
        intro q hq
        rcases List.mem_append.mp hq with hq_Hi | hq_cut
        · exact hy_Hi q hq_Hi
        · rcases List.mem_singleton.mp hq_cut with rfl
          have hΨ_eq : Ψ_K y = inner ℝ (w_of i) y + d_of i := (hSpec_of i).1 y hy_Hi
          rw [inner_neg_left]
          linarith

    have hSliceSub : ∀ i : Fin cells_core.length,
        polyCellSet (sliceOf i) ⊆ polyCellSet (cellAt i) :=
      fun i y hy => ((hSliceSet i y).mp hy).1

    have hSliceIntNonempty : ∀ (i : Fin cells_core.length) (z : R3),
        z ∈ polyCellSet (cellAt i) → c_slit ≤ Ψ_K z →
        (interior (polyCellSet (sliceOf i))).Nonempty := by
      intro i z hz_Hi hzc
      obtain ⟨v, hv_Hi, hv_gt⟩ := (hSpec_of i).2 z hz_Hi hzc
      have hv_Ψ : Ψ_K v = inner ℝ (w_of i) v + d_of i := (hSpec_of i).1 v hv_Hi
      let Δ : ℝ := inner ℝ (w_of i) v + d_of i - c_slit
      have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
      obtain ⟨x_int, hx_int⟩ := hPart_W.1 (cellAt i) (hCellAtMem i)
      obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x_int hx_int
      let K_lip : ℝ := |inner ℝ (w_of i) (v - x_int)| + 1
      have hK_pos : 0 < K_lip := by dsimp only [K_lip]; linarith [abs_nonneg (inner ℝ (w_of i) (v - x_int))]
      let t : ℝ := min (1 / 2) (Δ / (2 * K_lip))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hΔ_pos (by linarith))
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_lip : t ≤ Δ / (2 * K_lip) := min_le_right _ _
      have h1t_nonneg : 0 ≤ 1 - t := by linarith
      let x_t : R3 := (1 - t) • v + t • x_int
      have hx_t_int_Hi : x_t ∈ interior (polyCellSet (cellAt i)) := by
        have hSubBall : Metric.ball x_t (t * r) ⊆ polyCellSet (cellAt i) := by
          intro u hu_ball
          rw [Metric.mem_ball, dist_eq_norm] at hu_ball
          let u' : R3 := x_int + t⁻¹ • (u - x_t)
          have hu'_ball : u' ∈ Metric.ball x_int r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : u' - x_int = t⁻¹ • (u - x_t) := by
              dsimp only [u']
              exact add_sub_cancel_left x_int (t⁻¹ • (u - x_t))
            rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
            calc t⁻¹ * ‖u - x_t‖ < t⁻¹ * (t * r) :=
                  mul_lt_mul_of_pos_left hu_ball (inv_pos.mpr ht_pos)
              _ = (t⁻¹ * t) * r := by ring
              _ = r := by rw [inv_mul_cancel₀ (ne_of_gt ht_pos), one_mul]
          have hu'_Hi : u' ∈ polyCellSet (cellAt i) := interior_subset (hBall hu'_ball)
          have hu_comb : (1 - t) • v + t • u' = u := by
            dsimp only [u', x_t]
            rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
            abel
          intro q hq
          rw [← hu_comb, inner_add_right, inner_smul_right, inner_smul_right]
          have hqv : inner ℝ q.1 v ≤ q.2 := hv_Hi q hq
          have hqu' : inner ℝ q.1 u' ≤ q.2 := hu'_Hi q hq
          calc (1 - t) * inner ℝ q.1 v + t * inner ℝ q.1 u'
              ≤ (1 - t) * q.2 + t * q.2 :=
                add_le_add (mul_le_mul_of_nonneg_left hqv h1t_nonneg)
                  (mul_le_mul_of_nonneg_left hqu' (le_of_lt ht_pos))
            _ = q.2 := by ring
        exact interior_maximal hSubBall Metric.isOpen_ball
          (Metric.mem_ball_self (mul_pos ht_pos hr_pos))
      have hx_t_strict : inner ℝ (-w_of i) x_t < d_of i - c_slit := by
        have hexp : inner ℝ (w_of i) x_t =
            inner ℝ (w_of i) v - t * inner ℝ (w_of i) (v - x_int) := by
          dsimp only [x_t]
          rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right]
          ring
        have hdiff_lt : inner ℝ (w_of i) (v - x_int) < K_lip := by
          dsimp only [K_lip]
          linarith [le_abs_self (inner ℝ (w_of i) (v - x_int))]
        have hmul_lt : t * inner ℝ (w_of i) (v - x_int) < Δ / 2 := by
          calc t * inner ℝ (w_of i) (v - x_int)
              < t * K_lip := mul_lt_mul_of_pos_left hdiff_lt ht_pos
            _ ≤ (Δ / (2 * K_lip)) * K_lip :=
                mul_le_mul_of_nonneg_right ht_le_lip (le_of_lt hK_pos)
            _ = Δ / 2 := by
                have hK_ne : K_lip ≠ 0 := ne_of_gt hK_pos
                field_simp [hK_ne]
        rw [inner_neg_left, hexp]
        dsimp only [Δ] at hmul_lt hΔ_pos
        linarith
      let O : Set R3 :=
        interior (polyCellSet (cellAt i)) ∩ {y : R3 | inner ℝ (-w_of i) y < d_of i - c_slit}
      have hOpen_O : IsOpen O :=
        isOpen_interior.inter (isOpen_lt (hCont_inner (-w_of i)) continuous_const)
      have hSub_O : O ⊆ polyCellSet (sliceOf i) := by
        rintro y ⟨hy_int, hy_lt⟩
        have hy_Hi : y ∈ polyCellSet (cellAt i) := interior_subset hy_int
        have hΨ_y : Ψ_K y = inner ℝ (w_of i) y + d_of i := (hSpec_of i).1 y hy_Hi
        have hy_lt' : inner ℝ (-w_of i) y < d_of i - c_slit := hy_lt
        rw [inner_neg_left] at hy_lt'
        exact (hSliceSet i y).mpr ⟨hy_Hi, by linarith⟩
      exact ⟨x_t, interior_maximal hSub_O hOpen_O ⟨hx_t_int_Hi, hx_t_strict⟩⟩

    let idx_MK : List (Fin cells_core.length) :=
      (List.finRange cells_core.length).filter
        (fun i => decide (interior (polyCellSet (sliceOf i))).Nonempty)
    let cells_MK : List PolyCell3 := idx_MK.map sliceOf
    refine ⟨cells_MK, ?_, ?_, ?_⟩
    · intro H' hH'
      obtain ⟨i, hi_idx, rfl⟩ := List.mem_map.mp hH'
      exact of_decide_eq_true (List.mem_filter.mp hi_idx).2
    · intro a b hab
      have ha : a.val < idx_MK.length := by simpa [cells_MK] using a.isLt
      have hb : b.val < idx_MK.length := by simpa [cells_MK] using b.isLt
      have hNodup_idx : idx_MK.Nodup :=
        (List.nodup_finRange cells_core.length).filter _
      have hne_idx : idx_MK[a.val]'ha ≠ idx_MK[b.val]'hb := by
        intro heq
        have hab_val : a.val = b.val :=
          (List.Nodup.getElem_inj_iff hNodup_idx).mp heq
        exact hab (Fin.ext hab_val)
      have hDisjCore := hPart_W.2.1 (idx_MK[a.val]'ha) (idx_MK[b.val]'hb) hne_idx
      have hga : cells_MK[a] = sliceOf (idx_MK[a.val]'ha) := by
        simp [cells_MK]
      have hgb : cells_MK[b] = sliceOf (idx_MK[b.val]'hb) := by
        simp [cells_MK]
      rw [hga, hgb]
      exact hDisjCore.mono
        (interior_mono (hSliceSub (idx_MK[a.val]'ha)))
        (interior_mono (hSliceSub (idx_MK[b.val]'hb)))
    · ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hzW, hzc⟩
        have hz_union : ∃ H ∈ cells_core, z ∈ polyCellSet H := by
          have hEq := hPart_W.2.2
          rw [hEq] at hzW
          exact hzW
        obtain ⟨H, hH_mem, hz_H⟩ := hz_union
        obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hH_mem
        let i : Fin cells_core.length := ⟨n, hn⟩
        have hz_Hi : z ∈ polyCellSet (cellAt i) := hz_H
        have hz_slice : z ∈ polyCellSet (sliceOf i) :=
          (hSliceSet i z).mpr ⟨hz_Hi, hzc⟩
        have hInt_ne : (interior (polyCellSet (sliceOf i))).Nonempty :=
          hSliceIntNonempty i z hz_Hi hzc
        have hi_idx : i ∈ idx_MK :=
          List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hInt_ne⟩
        exact ⟨sliceOf i, List.mem_map.mpr ⟨i, hi_idx, rfl⟩, hz_slice⟩
      · rintro ⟨H', hH'_MK, hz_H'⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hH'_MK
        obtain ⟨hz_Hi, hzc⟩ := (hSliceSet i z).mp hz_H'
        have hzW : z ∈ W_core := by
          rw [hPart_W.2.2]
          exact ⟨cellAt i, hCellAtMem i, hz_Hi⟩
        exact ⟨hzW, hzc⟩

  
  let F_vec : R3 → R3 := fun y => BraidClosure.mkR3 (-Ψ_K y) 0 0
  have hPA_Fvec : IsPiecewiseAffineMapOn W_core F_vec := by
    refine ⟨?_, cells_core, hPart_W, ?_⟩
    · have hEq : F_vec =
          (WithLp.toLp 2) ∘
            (fun (y : R3) (i : Fin 3) =>
              if i.val = 0 then -Ψ_K y else if i.val = 1 then 0 else 0) := rfl
      rw [hEq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · dsimp; exact hCont_Ψ.neg
      · dsimp; exact continuousOn_const
      · dsimp; exact continuousOn_const
    · intro H hH
      obtain ⟨_, w, d, hwd⟩ := hCell_aff H hH
      let A_w : R3 →ᵃ[ℝ] R3 := {
        toFun := fun y => BraidClosure.mkR3 (-(inner ℝ w y + d)) 0 0
        linear := {
          toFun := fun y => BraidClosure.mkR3 (inner ℝ (-w) y) 0 0
          map_add' := fun x y => by
            refine PiLp.ext fun i => ?_
            fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
          map_smul' := fun r x => by
            refine PiLp.ext fun i => ?_
            fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right]
        }
        map_vadd' := fun p v => by
          refine PiLp.ext fun i => ?_
          fin_cases i
          · simp [BraidClosure.mkR3, vadd_eq_add, inner_add_right, inner_neg_left]; ring
          · simp [BraidClosure.mkR3, vadd_eq_add]
          · simp [BraidClosure.mkR3, vadd_eq_add]
      }
      refine ⟨A_w, fun y hy => ?_⟩
      change BraidClosure.mkR3 (-Ψ_K y) 0 0 = BraidClosure.mkR3 (-(inner ℝ w y + d)) 0 0
      rw [hwd y hy]

  have hId_GPA : IsGlobalPAVec (fun x : R3 => x) := by
    intro i
    have hAff := global_pa_lattice_and_mcshane_approx.1 (arrAxisVec i) 0
    have hEq : (fun x : R3 => inner ℝ (arrAxisVec i) x + 0) = (fun x : R3 => x i) := by
      funext x
      rw [hInnerR3]
      fin_cases i <;> simp [arrAxisVec, hMk0, hMk1, hMk2]
    rwa [hEq] at hAff

  obtain ⟨F_ext, hEq_ext, hPull_ext⟩ :=
    global_pa_extension_comp_and_cutoff.1 W_core F_vec hComp_W hW_ne hPA_Fvec
  let G₁ : R3 → ℝ := fun x => F_ext x 0
  have hGPA_G₁ : IsGlobalPA G₁ := hPull_ext (fun x : R3 => x) hId_GPA 0
  have hG₁_on_W : ∀ y ∈ W_core, G₁ y = -Ψ_K y := by
    intro y hy
    change F_ext y 0 = -Ψ_K y
    rw [hEq_ext hy]
    exact hMk0 (-Ψ_K y) 0 0

  obtain ⟨hCont_G₁, cells_G₁, hPart_G₁, hAff_G₁⟩ := id hGPA_G₁
  let planes_1 : List (R3 × ℝ) :=
    arrGridPlanes R_box 1 ++ (cells_G₁.flatMap id).filter (fun q => decide (q.1 ≠ 0))

  have hAxisNe0 : ∀ j : Fin 3, arrAxisVec j ≠ 0 := by
    intro j h0
    have hc : (arrAxisVec j) j = (0 : R3) j := congrArg (fun v : R3 => v j) h0
    fin_cases j <;> simp [arrAxisVec, hMk0, hMk1, hMk2] at hc

  have hGrid_p1 : HasCubeGridPlanes planes_1 R_box 1 := by
    refine ⟨hRbox_pos, le_rfl, ?_, fun p hp => List.mem_append_left _ hp⟩
    intro p hp
    rcases List.mem_append.mp hp with hp_grid | hp_filt
    · obtain ⟨j, _, hp_j⟩ := List.mem_flatMap.mp hp_grid
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp_j
      exact hAxisNe0 j
    · exact of_decide_eq_true (List.mem_filter.mp hp_filt).2

  have hCells_G₁_spec : IsPolyCellPartition Set.univ cells_G₁ ∧
      (∀ H ∈ cells_G₁, (∃ w c, ∀ x ∈ polyCellSet H, G₁ x = inner ℝ w x + c) ∧
        ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_1) := by
    refine ⟨hPart_G₁, fun H hH => ⟨hAff_G₁ H hH, ?_⟩⟩
    intro q hq hq_ne
    have hq_flat : q ∈ cells_G₁.flatMap id := List.mem_flatMap.mpr ⟨H, hH, hq⟩
    have hq_filt : q ∈ (cells_G₁.flatMap id).filter (fun q => decide (q.1 ≠ 0)) :=
      List.mem_filter.mpr ⟨hq_flat, decide_eq_true hq_ne⟩
    exact List.mem_append_right _ hq_filt

  
  let badPullback : List ℝ :=
    cells_core.flatMap (fun H =>
      H.flatMap (fun q₁ =>
        H.flatMap (fun q₂ =>
          H.map (fun q₃ => Ψ_K (pullbackSolve3 q₁ q₂ q₃)))))
  let badArr : List ℝ :=
    (arrRealizable planes_1 R_box).toList.map (fun ν => -G₁ (arrBary planes_1 R_box ν))
  let Bad : Finset ℝ := (badPullback ++ badArr).toFinset
  have hIoo_inf : (Set.Ioo (15 / 32 : ℝ) (17 / 32)).Infinite :=
    Set.Ioo_infinite (by norm_num)
  obtain ⟨c_slit, hc_slit, hc_notBad⟩ := hIoo_inf.exists_notMem_finset Bad

  have hMargin : 2 * c_slit * η₀ < δ_r - (15 / 8 : ℝ) * μ_r := by
    have hc_hi : c_slit < 17 / 32 := hc_slit.2
    nlinarith [hμ_pos]

  have hBoxCells : ∀ H ∈ cells_core, polyCellSet H ⊆ closedCube3 R_box := by
    intro H hH x hx i
    have hx_W : x ∈ W_core := by
      rw [hPart_W.2.2]
      exact ⟨H, hH, hx⟩
    exact le_of_lt (hW_in_box hx_W i)

  have hAvoidPullback : ∀ H ∈ cells_core,
      ∀ q₁ ∈ H, ∀ q₂ ∈ H, ∀ q₃ ∈ H,
        det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 →
        pullbackSolve3 q₁ q₂ q₃ ∈ polyCellSet H →
        Ψ_K (pullbackSolve3 q₁ q₂ q₃) ≠ c_slit := by
    intro H hH q₁ hq₁ q₂ hq₂ q₃ hq₃ _ _ hEq
    apply hc_notBad
    rw [List.mem_toFinset]
    refine List.mem_append_left _ ?_
    refine List.mem_flatMap.mpr ⟨H, hH, ?_⟩
    refine List.mem_flatMap.mpr ⟨q₁, hq₁, ?_⟩
    refine List.mem_flatMap.mpr ⟨q₂, hq₂, ?_⟩
    exact List.mem_map.mpr ⟨q₃, hq₃, hEq⟩

  have hAvoidArr : ∀ ν ∈ arrRealizable planes_1 R_box, arrRank planes_1 ν = 0 →
      G₁ (arrBary planes_1 R_box ν) ≠ -c_slit := by
    intro ν hν _ hEq
    apply hc_notBad
    rw [List.mem_toFinset]
    refine List.mem_append_right _ ?_
    refine List.mem_map.mpr ⟨ν, Finset.mem_toList.mpr hν, ?_⟩
    linarith

  let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}
  have hComp_MK : IsCompact M_K := by
    have hEqMK : M_K = W_core ∩ {z : R3 | G₁ z ≤ -c_slit} := by
      ext z
      simp only [M_K, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hzW, hzc⟩
        refine ⟨hzW, ?_⟩
        rw [hG₁_on_W z hzW]
        linarith
      · rintro ⟨hzW, hzG⟩
        refine ⟨hzW, ?_⟩
        rw [hG₁_on_W z hzW] at hzG
        linarith
    rw [hEqMK]
    exact hComp_W.inter_right (isClosed_le hCont_G₁ continuous_const)

  have hCellsStrictMax : ∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ),
      (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
      (∀ z ∈ polyCellSet H, c_slit ≤ Ψ_K z → ∃ v ∈ polyCellSet H, c_slit < Ψ_K v) := by
    intro H hH
    obtain ⟨hNe0, w, d, hwd⟩ := hCell_aff H hH
    have hNe_H : (polyCellSet H).Nonempty := (hPart_W.1 H hH).mono interior_subset
    obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, hDet, hv_H, hv_max⟩ :=
      hMaxPullback H w hNe_H (hBoxCells H hH) hNe0
    let v_star : R3 := pullbackSolve3 q₁ q₂ q₃
    have hv_ne_c : Ψ_K v_star ≠ c_slit :=
      hAvoidPullback H hH q₁ hq₁ q₂ hq₂ q₃ hq₃ hDet hv_H
    refine ⟨w, d, hwd, ?_⟩
    intro z hz hzc
    have hle_v : c_slit ≤ Ψ_K v_star := by
      have hz_eq : Ψ_K z = inner ℝ w z + d := hwd z hz
      have hv_eq : Ψ_K v_star = inner ℝ w v_star + d := hwd v_star hv_H
      have hw_le : inner ℝ w z ≤ inner ℝ w v_star := hv_max z hz
      linarith
    exact ⟨v_star, hv_H, lt_of_le_of_ne hle_v (Ne.symm hv_ne_c)⟩

  obtain ⟨cells_MK, hPart_MK⟩ := hSuperlevelSlice c_slit hCellsStrictMax

  exact ⟨c_slit, cells_MK, planes_1, G₁,
    hc_slit, hMargin,
    fun H hH => ⟨hBoxCells H hH, hAvoidPullback H hH⟩,
    hComp_MK, hPart_MK, hGPA_G₁, hG₁_on_W,
    hGrid_p1, ⟨cells_G₁, hCells_G₁_spec⟩, hAvoidArr⟩

