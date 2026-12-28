import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1sa_cell_inv_and_surg_scale : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      ∃ δ_surg : ℝ,
        0 < δ_surg ∧
        FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
          E_safe cells_E t_of_cell δ_surg :=
by
  classical
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell hState hSafe
  rcases hState with ⟨hFC1, _hPre, _hInj_ι1, _hImg_K1, hBdryImg,
    _hf_bdry, _hf_sub, _hf_img, _hAm, _hClosedSurf,
    hVerts, hNo4, hChord, hSurfDisj, _restState⟩
  have hCard4 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
  rcases hSafe with ⟨_hCstar, _hε, hα1_lo, _hα1_hi, hη_col, hδ_sep,
    hContE, hInjE, _hSubE, hDisjE, hPartE, hCellsE, hRimE,
    _hRimCstar, _hNonNull, _hIntSign, hNeckSep⟩

  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open : Set (Fin K₁.n → ℝ) :=
    E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let slicePlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, -1), (BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
     (BraidClosure.mkR3 0 1 0, -1), (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 1),
     (BraidClosure.mkR3 0 0 1, -1), (BraidClosure.mkR3 0 0 1, -(3 / 4)),
     (BraidClosure.mkR3 0 0 1, -(1 / 2)), (BraidClosure.mkR3 0 0 1, 0),
     (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 1, 3 / 4),
     (BraidClosure.mkR3 0 0 1, 1)]

  
  have hConj1 : ∀ H ∈ cells_E,
      let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
      (∀ q ∈ polyCellSet H, B_H (E_safe q) = q) ∧
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell H)),
        B_H w ∈ polyCellSet H → E_safe (B_H w) = w) ∧
      (∀ p ∈ H ++ slicePlanes,
        ∃ α ∈ fc1saHandleFuncs E_safe cells_E t_of_cell,
          ∀ w : Fin K₁.n → ℝ, (∑ j : Fin K₁.n, w j = 1) →
            zhRefEvalLin α w = inner ℝ p.1 (B_H w) - p.2) := by
    intro H hH
    let t_H := t_of_cell H
    obtain ⟨ht_H, _hNoBdry_H, hMapsH, A_H, hEqA⟩ := hCellsE H hH
    have hCard_tH : (zhTetFinset t_H).card = 4 := hCard4 t_H ht_H
    have hc0 : ({t_H.2.2.2} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton _
    have hc1 : (insert t_H.2.2.1 ({t_H.2.2.2} : Finset (Fin K₁.n))).card ≤
        ({t_H.2.2.2} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have hc2 : (insert t_H.2.1 ({t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n))).card ≤
        ({t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have hc3 : (insert t_H.1 ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n))).card ≤
        ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have hCard_ins :
        (insert t_H.1 ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n))).card = 4 :=
      hCard_tH
    have ha_not : t_H.1 ∉ ({t_H.2.1, t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)) := by
      intro hmem
      have hEq := Finset.card_insert_of_mem hmem
      omega
    have hb_not : t_H.2.1 ∉ ({t_H.2.2.1, t_H.2.2.2} : Finset (Fin K₁.n)) := by
      intro hmem
      have hEq := Finset.card_insert_of_mem hmem
      omega
    have hc_not : t_H.2.2.1 ∉ ({t_H.2.2.2} : Finset (Fin K₁.n)) := by
      intro hmem
      have hEq := Finset.card_insert_of_mem hmem
      omega
    have hSum_tet : ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H),
        w t_H.1 + w t_H.2.1 + w t_H.2.2.1 + w t_H.2.2.2 = 1 := by
      intro w hw
      have hsub : ∑ j ∈ zhTetFinset t_H, w j = ∑ j : Fin K₁.n, w j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw.2.2 j hj)
      rw [hw.2.1] at hsub
      unfold zhTetFinset at hsub
      rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
        Finset.sum_singleton] at hsub
      linarith
    let π_t : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => BraidClosure.mkR3 (w t_H.2.1) (w t_H.2.2.1) (w t_H.2.2.2)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }
    have hInj_π : Set.InjOn π_t (zhSimplexCarrier K₁.n (zhTetFinset t_H)) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have h1 : w₁ t_H.2.1 = w₂ t_H.2.1 := congrArg (fun x : R3 => x 0) hEq
      have h2 : w₁ t_H.2.2.1 = w₂ t_H.2.2.1 := congrArg (fun x : R3 => x 1) hEq
      have h3 : w₁ t_H.2.2.2 = w₂ t_H.2.2.2 := congrArg (fun x : R3 => x 2) hEq
      have h0 : w₁ t_H.1 = w₂ t_H.1 := by
        linarith [hSum_tet w₁ hw₁, hSum_tet w₂ hw₂]
      funext j
      by_cases hj : j ∈ zhTetFinset t_H
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> assumption
      · rw [hw₁.2.2 j hj, hw₂.2.2 j hj]
    have hSubCube : polyCellSet H ⊆ closedCube3 1 := by
      intro q hq
      rw [hPartE.2.2]
      exact ⟨H, hH, hq⟩
    obtain ⟨q₀, hq₀_int⟩ := hPartE.1 H hH
    obtain ⟨r₀, hr₀_pos, hBall_q₀⟩ := Metric.isOpen_iff.mp isOpen_interior q₀ hq₀_int
    have hq₀_cell : q₀ ∈ polyCellSet H := interior_subset hq₀_int
    have hInj_comp : Function.Injective (π_t.comp A_H.linear) := by
      intro u₁ u₂ hu_eq
      let v : R3 := u₁ - u₂
      have hv0 : π_t (A_H.linear v) = 0 := by
        dsimp only [v]
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr hu_eq
      let s : ℝ := r₀ / (2 * (‖v‖ + 1))
      have hden_pos : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
      have hs_pos : 0 < s := div_pos hr₀_pos hden_pos
      let q₁ : R3 := s • v + q₀
      have hq₁_ball : q₁ ∈ Metric.ball q₀ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub_q : q₁ - q₀ = s • v := by dsimp only [q₁]; abel
        rw [hsub_q, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith [norm_nonneg v]
      have hq₁_cell : q₁ ∈ polyCellSet H := interior_subset (hBall_q₀ hq₁_ball)
      have hAq₁ : A_H q₁ = s • A_H.linear v + A_H q₀ := by
        have hvadd := AffineMap.map_vadd A_H q₀ (s • v)
        simpa only [q₁, vadd_eq_add, map_smul] using hvadd
      have hπ_eq : π_t (E_safe q₁) = π_t (E_safe q₀) := by
        rw [hEqA hq₁_cell, hEqA hq₀_cell, hAq₁, map_add, map_smul, hv0, smul_zero, zero_add]
      have hE_q₁_mem : E_safe q₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
        hMapsH ⟨q₁, hq₁_cell, rfl⟩
      have hE_q₀_mem : E_safe q₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
        hMapsH ⟨q₀, hq₀_cell, rfl⟩
      have hE_eq : E_safe q₁ = E_safe q₀ := hInj_π hE_q₁_mem hE_q₀_mem hπ_eq
      have hq_eq : q₁ = q₀ := hInjE (hSubCube hq₁_cell) (hSubCube hq₀_cell) hE_eq
      have hsv0 : s • v = 0 := by
        have h1 : s • v + q₀ = 0 + q₀ := by simpa only [q₁, zero_add] using hq_eq
        exact add_right_cancel h1
      have hv_zero : v = 0 := (smul_eq_zero.mp hsv0).resolve_left (ne_of_gt hs_pos)
      exact sub_eq_zero.mp hv_zero
    have hEx : ∃ A_cand : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ),
        Set.EqOn E_safe A_cand (polyCellSet H) ∧ Function.Injective (π_t.comp A_cand.linear) :=
      ⟨A_H, hEqA, hInj_comp⟩
    let A_star : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) := Classical.choose hEx
    have hSpec : Set.EqOn E_safe A_star (polyCellSet H) ∧
        Function.Injective (π_t.comp A_star.linear) := Classical.choose_spec hEx
    let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo (π_t.comp A_star.linear) hSpec.2
    let B_H := fc1saCellInvAff E_safe t_H H
    have hBH_eval : ∀ w : Fin K₁.n → ℝ, B_H w = eL.symm (π_t w - π_t (A_star 0)) := by
      intro w
      have hBH_def : B_H =
          (eL.symm.toLinearMap.toAffineMap +
            AffineMap.const ℝ R3 (- eL.symm (π_t (A_star 0)))).comp π_t.toAffineMap := by
        dsimp only [B_H, fc1saCellInvAff]
        rw [dite_eq_left_of_eq_true (eq_true hEx)]
      rw [hBH_def]
      simp [AffineMap.comp_apply, sub_eq_add_neg]
    have hπ_Astar : ∀ q : R3, π_t (A_star q) = eL q + π_t (A_star 0) := by
      intro q
      have hv : A_star q = A_star.linear q + A_star 0 := by
        simpa using AffineMap.map_vadd A_star 0 q
      rw [hv, map_add]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      change B_H (E_safe q) = q
      rw [hSpec.1 hq, hBH_eval, hπ_Astar q, add_sub_cancel_right, eL.symm_apply_apply]
    · intro w hw hBw
      change E_safe (B_H w) = w
      have hEB_mem : E_safe (B_H w) ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
        hMapsH ⟨B_H w, hBw, rfl⟩
      apply hInj_π hEB_mem hw
      rw [hSpec.1 hBw, hπ_Astar (B_H w), hBH_eval w, eL.apply_symm_apply, sub_add_cancel]
    · intro p hp
      let α : Fin K₁.n → ℝ := fun j => inner ℝ p.1 (B_H (Pi.single j 1)) - p.2
      refine ⟨α, ?_, ?_⟩
      · unfold fc1saHandleFuncs
        exact List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
      · intro w hw1
        have hw_sum : w = ∑ j : Fin K₁.n, w j • Pi.single j (1 : ℝ) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        have hBH_aff : ∀ x : Fin K₁.n → ℝ, B_H x = B_H.linear x + B_H 0 := by
          intro x
          simpa using AffineMap.map_vadd B_H 0 x
        have hBH_w : B_H w = ∑ j : Fin K₁.n, w j • B_H (Pi.single j 1) := by
          calc B_H w
              = B_H.linear w + (1 : ℝ) • B_H 0 := by rw [hBH_aff w, one_smul]
            _ = B_H.linear (∑ j : Fin K₁.n, w j • Pi.single j (1 : ℝ)) +
                  (∑ j : Fin K₁.n, w j) • B_H 0 := by
                nth_rw 1 [hw_sum]
                rw [← hw1]
            _ = (∑ j : Fin K₁.n, w j • B_H.linear (Pi.single j 1)) +
                  (∑ j : Fin K₁.n, w j • B_H 0) := by
                rw [map_sum, Finset.sum_smul]
                congr 1
                exact Finset.sum_congr rfl (fun j _ => map_smul B_H.linear (w j) _)
            _ = ∑ j : Fin K₁.n, w j • (B_H.linear (Pi.single j 1) + B_H 0) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun j _ => (smul_add (w j) _ _).symm)
            _ = ∑ j : Fin K₁.n, w j • B_H (Pi.single j 1) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [← hBH_aff (Pi.single j 1)]
        have hp2 : p.2 = ∑ j : Fin K₁.n, p.2 * w j := by
          calc p.2 = p.2 * 1 := (mul_one p.2).symm
            _ = p.2 * (∑ j : Fin K₁.n, w j) := by rw [← hw1]
            _ = ∑ j : Fin K₁.n, p.2 * w j := Finset.mul_sum _ _ _
        unfold zhRefEvalLin
        rw [hBH_w, inner_sum]
        conv_rhs => rw [hp2]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [real_inner_smul_right]
        dsimp only [α]
        ring

  
  have hTri_iff : ∀ f : Finset (Fin K₁.n),
      f ∈ fc1SurfTris K₁ X₀₁ ↔
        (f ⊆ X₀₁ ∧ f.card = 3) ∧ ∃ t ∈ K₁.tets, f ⊆ zhTetFinset t := by
    intro f
    simp [fc1SurfTris, List.mem_filter, Finset.mem_powersetCard]

  have hSall_sub : S_all ⊆ K₁.carrier := by
    rintro w ⟨f, hf_mem, hw_f⟩
    obtain ⟨_, t, ht, hf_t⟩ := (hTri_iff f).mp hf_mem
    exact ⟨t, ht, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_t hf))⟩

  have hConj2 : ∀ w ∈ K₁.carrier, w ∈ S_all ↔ ∀ j : Fin K₁.n, j ∉ X₀₁ → w j = 0 := by
    intro w hw_carr
    constructor
    · rintro ⟨f, hf_mem, hw_f⟩ j hj_not
      obtain ⟨⟨hf_X, _⟩, _⟩ := (hTri_iff f).mp hf_mem
      exact hw_f.2.2 j (fun hj_f => hj_not (hf_X hj_f))
    · intro hVan
      rcases hw_carr with ⟨t, ht, hw_t⟩
      let s : Finset (Fin K₁.n) := zhTetFinset t ∩ X₀₁
      have hw_s : w ∈ simplexCarrier K₁.n s := by
        refine ⟨hw_t.1, hw_t.2.1, fun i hi_not => ?_⟩
        by_cases hi_t : i ∈ zhTetFinset t
        · have hi_notX : i ∉ X₀₁ := fun hi_X => hi_not (Finset.mem_inter.mpr ⟨hi_t, hi_X⟩)
          exact hVan i hi_notX
        · exact hw_t.2.2 i hi_t
      have hs_pos : 1 ≤ s.card := by
        by_contra hs0
        have hcard0 : s.card = 0 := by omega
        have hs_emp : s = ∅ := Finset.card_eq_zero.mp hcard0
        have hsum0 : ∑ i : Fin K₁.n, w i = 0 := by
          refine Finset.sum_eq_zero (fun i _ => hw_s.2.2 i ?_)
          simp [hs_emp]
        linarith [hw_s.2.1]
      have hs_lt4 : s.card < 4 := by
        have hs_sub : s ⊆ zhTetFinset t := Finset.inter_subset_left
        have hs_ne : s ≠ zhTetFinset t := by
          intro hEq
          apply hNo4 t ht
          intro v hv
          have hv_s : v ∈ s := hEq ▸ hv
          exact (Finset.mem_inter.mp hv_s).2
        have hs_ssub : s ⊂ zhTetFinset t := Finset.ssubset_iff_subset_ne.mpr ⟨hs_sub, hs_ne⟩
        calc s.card < (zhTetFinset t).card := Finset.card_lt_card hs_ssub
          _ = 4 := hCard4 t ht
      have h_find_tri : ∃ f ∈ fc1SurfTris K₁ X₀₁, s ⊆ f := by
        have hs_cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
        rcases hs_cases with hs1 | hs2 | hs3
        · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hs1
          have hx_s : x ∈ s := by rw [hx_eq]; exact Finset.mem_singleton_self x
          have hx_X : x ∈ X₀₁ := (Finset.mem_inter.mp hx_s).2
          rw [← hVerts] at hx_X
          obtain ⟨_, f, hf_mem, hx_f⟩ := Finset.mem_filter.mp hx_X
          exact ⟨f, hf_mem, hx_eq ▸ Finset.singleton_subset_iff.mpr hx_f⟩
        · have hs_edge : s ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
            hChord s hs2 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
          obtain ⟨_, _, f, hf_mem, hs_sub_f⟩ := Finset.mem_filter.mp hs_edge
          exact ⟨f, hf_mem, hs_sub_f⟩
        · refine ⟨s, (hTri_iff s).mpr ⟨⟨Finset.inter_subset_right, hs3⟩,
            ⟨t, ht, Finset.inter_subset_left⟩⟩, Finset.Subset.rfl⟩
      obtain ⟨f, hf_mem, hs_sub_f⟩ := h_find_tri
      exact ⟨f, hf_mem, hw_s.1, hw_s.2.1, fun i hi => hw_s.2.2 i (fun hs => hi (hs_sub_f hs))⟩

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
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
      intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  let Y_E : Set (Fin K₁.n → ℝ) := E_safe '' closedCube3 1
  have hComp_YE : IsCompact Y_E := hComp_cube1.image_of_continuousOn hContE
  have : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp hComp_cube1
  have : CompactSpace ↥Y_E := isCompact_iff_compactSpace.mp hComp_YE

  let e_E : ↥(closedCube3 1) ≃ ↥Y_E :=
    Equiv.ofBijective
      (fun q => ⟨E_safe q.1, ⟨q.1, q.2, rfl⟩⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hInjE q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, q, hq, hEq⟩ => ⟨⟨q, hq⟩, Subtype.ext hEq⟩⟩
  have hCont_eE : Continuous ⇑e_E :=
    (hContE.comp_continuous continuous_subtype_val (fun q => q.2)).subtype_mk _
  have hCont_eE_symm : Continuous ⇑e_E.symm :=
    hCont_eE.continuous_symm_of_equiv_compact_to_t2
  have hCont_ginv : Continuous (fun y : ↥Y_E => (e_E.symm y).1) :=
    continuous_subtype_val.comp hCont_eE_symm
  have heE_left : ∀ (q : R3) (hq : q ∈ closedCube3 1),
      (e_E.symm ⟨E_safe q, ⟨q, hq, rfl⟩⟩).1 = q :=
    fun q hq => congrArg Subtype.val (e_E.symm_apply_apply ⟨q, hq⟩)

  have hConj3 : ∀ w₀ ∈ A_open, ∃ r : ℝ, 0 < r ∧ ∀ w ∈ S_all, dist w w₀ < r → w ∈ A_open := by
    rintro w₀ ⟨q₀, ⟨hq₀_cube, hq₀_rim, hq₀_z⟩, rfl⟩
    let ε_z : ℝ := 1 / 2 - |q₀ 2|
    have hε_z_pos : 0 < ε_z := by dsimp only [ε_z]; linarith
    let y₀ : ↥Y_E := ⟨E_safe q₀, ⟨q₀, hq₀_cube, rfl⟩⟩
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
      Metric.continuousAt_iff.mp hCont_ginv.continuousAt ε_z hε_z_pos
    let r : ℝ := min r₀ δ_sep
    refine ⟨r, lt_min hr₀_pos hδ_sep, ?_⟩
    intro w hw_Sall hw_dist
    have hw_carr : w ∈ K₁.carrier := hSall_sub hw_Sall
    have hw₀_neck : E_safe q₀ ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2} :=
      ⟨q₀, ⟨hq₀_cube, le_of_lt hq₀_z⟩, rfl⟩
    have hw_lt_sep : dist w (E_safe q₀) < δ_sep :=
      lt_of_lt_of_le hw_dist (min_le_right r₀ δ_sep)
    have hDich := hNeckSep (E_safe q₀) hw₀_neck w hw_carr hw_lt_sep
    have hw_U34 : w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4} := by
      rcases hDich with h_in | h_out
      · exact h_in
      · exact absurd hw_Sall h_out.1
    rcases hw_U34 with ⟨q, ⟨hq_cube, _hq_z34⟩, hEq_wq⟩
    have hq_rim : max (|q 0|) (|q 1|) = 1 :=
      (hRimE q hq_cube).mp (hEq_wq.symm ▸ hw_Sall)
    let y : ↥Y_E := ⟨E_safe q, ⟨q, hq_cube, rfl⟩⟩
    have hy_dist : dist y y₀ < r₀ := by
      rw [Subtype.dist_eq]
      dsimp only [y, y₀]
      rw [hEq_wq]
      exact lt_of_lt_of_le hw_dist (min_le_left r₀ δ_sep)
    have hq_dist : dist q q₀ < ε_z := by
      have h1 := hr₀_ball hy_dist
      simpa only [y, y₀, heE_left q hq_cube, heE_left q₀ hq₀_cube] using h1
    have hq_z_diff : |q 2 - q₀ 2| ≤ ‖q - q₀‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (q - q₀) 2
    have hq_z : |q 2| < 1 / 2 := by
      rw [dist_eq_norm] at hq_dist
      have htri : |q 2| - |q₀ 2| ≤ |q 2 - q₀ 2| := abs_sub_abs_le_abs_sub (q 2) (q₀ 2)
      dsimp only [ε_z] at hq_dist
      linarith
    exact ⟨q, ⟨hq_cube, hq_rim, hq_z⟩, hEq_wq⟩

  
  have hHom_mono : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → 0 < β →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    rintro α β hα hαβ hβ u ⟨v, hv, rfl⟩
    let c₁ : ℝ := (β - α) / β
    let c₂ : ℝ := α / β
    have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) (le_of_lt hβ)
    have hc₂ : 0 ≤ c₂ := div_nonneg hα (le_of_lt hβ)
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hc_sum : c₁ + c₂ = 1 := by
      dsimp only [c₁, c₂]
      field_simp [hβ_ne]
      ring
    let v' : R3 := c₁ • wtBary3 + c₂ • v
    have hb0 : wtBary3 0 = 1 / 4 := rfl
    have hb1 : wtBary3 1 = 1 / 4 := rfl
    have hb2 : wtBary3 2 = 1 / 4 := rfl
    rcases hv with ⟨hv0, hv1, hv2, hv_sum⟩
    have hv' : v' ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0]; nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1]; nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb2]; nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hb1, hb2]
        nlinarith
    refine ⟨v', hv', ?_⟩
    dsimp only [v']
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have hbc1 : β * c₁ = β - α := mul_div_cancel₀ (β - α) hβ_ne
    have hbc2 : β * c₂ = α := mul_div_cancel₀ α hβ_ne
    rw [hbc1, hbc2]
    have h1 : 1 - β + (β - α) = 1 - α := by ring
    rw [h1]

  have hSub_bdry14_38 : wtBdryHomTet (1 / 4) ⊆ wtClosedHomTet (3 / 8) :=
    fun _ hu => hHom_mono (by norm_num) (by norm_num) (by norm_num) hu.1
  have hSub_38_α1 : wtClosedHomTet (3 / 8) ⊆ wtClosedHomTet α₁ :=
    hHom_mono (by norm_num) (le_of_lt hα1_lo) (by linarith)

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hCl : IsClosed stdTetSet3 := by
      have hEq : stdTetSet3 =
          {u : R3 | 0 ≤ u 0} ∩ ({u : R3 | 0 ≤ u 1} ∩
            ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1})) := by
        ext u; simp [stdTetSet3]
      rw [hEq]
      exact (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine IsCompact.of_isClosed_subset hComp_cube1 hCl ?_
    rintro u ⟨hu0, hu1, hu2, hus⟩ i
    fin_cases i <;> dsimp <;> rw [abs_le] <;> exact ⟨by linarith, by linarith⟩

  let H_38 : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)
  have hComp_H38 : IsCompact H_38 := by
    have hHom_eq : wtClosedHomTet (3 / 8) =
        (fun v : R3 => (1 - (3 / 8 : ℝ)) • wtBary3 + (3 / 8 : ℝ) • v) '' stdTetSet3 := by
      ext u; simp [wtClosedHomTet, eq_comm]
    have hComp_hom : IsCompact (wtClosedHomTet (3 / 8)) := by
      rw [hHom_eq]
      exact hComp_stdTet.image (continuous_const.add (continuous_const_smul (3 / 8 : ℝ)))
    have hCont_embed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
      change Continuous (fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ))
      exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
        (hCont_coord 2)).smul continuous_const).add
        ((hCont_coord 0).smul continuous_const)).add
        ((hCont_coord 1).smul continuous_const)).add
        ((hCont_coord 2).smul continuous_const)
    exact hComp_hom.image hCont_embed

  have hComp_simp : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (zhSimplexCarrier N s) := by
    intro N s
    let BoxN : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)
    have hComp_Box : IsCompact BoxN := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_simp : IsClosed (zhSimplexCarrier N s) := by
      have hEq : zhSimplexCarrier N s =
          (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          ({w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
           ⋂ i : Fin N, {w : Fin N → ℝ | (if i ∈ s then (0 : ℝ) else w i) = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun i => ?_⟩
          by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, h3 i hi]
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun i hi => ?_⟩
          have h3i := h3 i
          simpa [hi] using h3i
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
      refine (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const).inter ?_
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ s
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_Box hClosed_simp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hComp_list : ∀ (N : ℕ) (L : List (Finset (Fin N))),
      IsCompact {w : Fin N → ℝ | ∃ s ∈ L, w ∈ zhSimplexCarrier N s} := by
    intro N L
    induction L with
    | nil =>
      have hEq : {w : Fin N → ℝ | ∃ s ∈ ([] : List (Finset (Fin N))),
          w ∈ zhSimplexCarrier N s} = ∅ := by
        ext w; simp
      rw [hEq]
      exact isCompact_empty
    | cons hd tl ih =>
      have hEq : {w : Fin N → ℝ | ∃ s ∈ hd :: tl, w ∈ zhSimplexCarrier N s} =
          zhSimplexCarrier N hd ∪ {w : Fin N → ℝ | ∃ s ∈ tl, w ∈ zhSimplexCarrier N s} := by
        ext w; simp [List.mem_cons, exists_eq_or_imp]
      rw [hEq]
      exact (hComp_simp N hd).union ih

  have hComp_K1 : IsCompact K₁.carrier := by
    have hEq : K₁.carrier =
        {w : Fin K₁.n → ℝ | ∃ s ∈ K₁.tets.map zhTetFinset, w ∈ zhSimplexCarrier K₁.n s} := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact hComp_list K₁.n (K₁.tets.map zhTetFinset)

  have hComp_Sall : IsCompact S_all :=
    hComp_list K₁.n (fc1SurfTris K₁ X₀₁)

  let K_act : Set (Fin K₁.n → ℝ) := S_all ∪ Y_E
  let K_forb : Set (Fin K₁.n → ℝ) := K₁.carrier ∩ (ι₁ ⁻¹' H_38)
  have hComp_Kact : IsCompact K_act := hComp_Sall.union hComp_YE
  have h0_cube1 : (0 : R3) ∈ closedCube3 1 := by
    intro i; simp
  have hNe_Kact : K_act.Nonempty := ⟨E_safe 0, Or.inr ⟨0, h0_cube1, rfl⟩⟩
  have hCont_ι1 : Continuous ι₁ := ι₁.continuous_of_finiteDimensional
  have hComp_Kforb : IsCompact K_forb :=
    IsCompact.of_isClosed_subset hComp_K1
      (hComp_K1.isClosed.inter (hComp_H38.isClosed.preimage hCont_ι1))
      Set.inter_subset_left

  have hDisj_act_forb : Disjoint K_act K_forb := by
    rw [Set.disjoint_left]
    rintro w (hw_S | hw_E) ⟨_hw_K1, hw_H38⟩
    · rcases hw_S with ⟨f, hf_mem, hw_f⟩
      obtain ⟨⟨hf_X, hf_card⟩, t, ht, hf_t⟩ := (hTri_iff f).mp hf_mem
      obtain ⟨x₀, hx₀_f⟩ := Finset.card_pos.mp (show 0 < f.card by omega)
      have hNonemp_inter : (zhTetFinset t ∩ X₀₁).Nonempty :=
        ⟨x₀, Finset.mem_inter.mpr ⟨hf_t hx₀_f, hf_X hx₀_f⟩⟩
      have hw_t : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        ⟨hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_t hf))⟩
      exact Set.disjoint_left.mp (hSurfDisj t ht hNonemp_inter).1
        (Set.mem_image_of_mem ι₁ hw_t) hw_H38
    · exact Set.disjoint_left.mp hDisjE
        (Set.mem_image_of_mem ι₁ hw_E) (Set.image_mono hSub_38_α1 hw_H38)

  have hEx_hom : ∃ δ_hom : ℝ, 0 < δ_hom ∧
      ∀ w_act ∈ K_act, ∀ w ∈ K_forb, δ_hom ≤ dist w w_act := by
    by_cases hForb : K_forb.Nonempty
    · obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hMin⟩ :=
        (hComp_Kact.prod hComp_Kforb).exists_isMinOn (hNe_Kact.prod hForb)
          continuous_dist.continuousOn
      have hab_ne : a₀ ≠ b₀ := by
        rintro rfl
        exact Set.disjoint_left.mp hDisj_act_forb ha₀ hb₀
      refine ⟨dist a₀ b₀, dist_pos.mpr hab_ne, ?_⟩
      intro w_act hw_act w hw_forb
      have hle : dist a₀ b₀ ≤ dist w_act w := isMinOn_iff.mp hMin (w_act, w) ⟨hw_act, hw_forb⟩
      rwa [dist_comm w_act w] at hle
    · refine ⟨1, by norm_num, ?_⟩
      intro _ _ w hw_forb
      exact absurd ⟨w, hw_forb⟩ hForb
  obtain ⟨δ_hom, hδ_hom_pos, hδ_hom_sep⟩ := hEx_hom

  have hUC_ginv : UniformContinuous (fun y : ↥Y_E => (e_E.symm y).1) :=
    CompactSpace.uniformContinuous_of_continuous hCont_ginv
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc_mod⟩ :=
    Metric.uniformContinuous_iff.mp hUC_ginv (1 / 4) (by norm_num)

  have hη_pos : 0 < η_col := hη_col.1
  have hn1_pos : (0 : ℝ) < (K₁.n : ℝ) + 1 := by positivity
  let M_min : ℝ := min δ_sep (min δ_hom (min δ_uc (η_col / ((K₁.n : ℝ) + 1))))
  have hM_pos : 0 < M_min :=
    lt_min hδ_sep (lt_min hδ_hom_pos (lt_min hδ_uc_pos (div_pos hη_pos hn1_pos)))
  let δ_surg : ℝ := (1 / 2 : ℝ) * M_min
  have hδ_surg_pos : 0 < δ_surg := by dsimp only [δ_surg]; linarith
  have hδ_lt_M : δ_surg < M_min := by dsimp only [δ_surg]; linarith
  have hM_le_sep : M_min ≤ δ_sep := min_le_left _ _
  have hM_le_hom : M_min ≤ δ_hom := le_trans (min_le_right _ _) (min_le_left _ _)
  have hM_le_uc : M_min ≤ δ_uc :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hM_le_eta : M_min ≤ η_col / ((K₁.n : ℝ) + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

  have hConj5 : δ_surg < δ_sep := lt_of_lt_of_le hδ_lt_M hM_le_sep
  have hConj6 : (K₁.n : ℝ) * δ_surg < η_col := by
    have h1 : (K₁.n : ℝ) * δ_surg ≤ ((K₁.n : ℝ) + 1) * δ_surg := by
      nlinarith [Nat.cast_nonneg (α := ℝ) K₁.n]
    have h2 : δ_surg < η_col / ((K₁.n : ℝ) + 1) := lt_of_lt_of_le hδ_lt_M hM_le_eta
    have h3 : ((K₁.n : ℝ) + 1) * δ_surg < ((K₁.n : ℝ) + 1) * (η_col / ((K₁.n : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left h2 hn1_pos
    rw [mul_div_cancel₀ η_col (ne_of_gt hn1_pos)] at h3
    linarith

  have hConj7 : ∀ w_act ∈ S_all ∪ (E_safe '' closedCube3 1), ∀ w ∈ K₁.carrier,
      dist w w_act < δ_surg →
      ι₁ w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8) ∧
      w ∉ K₁.bdryCarrier := by
    intro w_act hw_act w hw_carr hw_dist
    have hw_lt_hom : dist w w_act < δ_hom := lt_of_lt_of_le hw_dist (le_trans (le_of_lt hδ_lt_M) hM_le_hom)
    have h_not_H38 : ι₁ w ∉ H_38 := by
      intro hw_in
      have hle := hδ_hom_sep w_act hw_act w ⟨hw_carr, hw_in⟩
      linarith
    refine ⟨h_not_H38, ?_⟩
    intro hw_bdry
    have h_in_bdry : ι₁ w ∈ ι₁ '' K₁.bdryCarrier := Set.mem_image_of_mem ι₁ hw_bdry
    rw [hBdryImg] at h_in_bdry
    exact h_not_H38 (Set.image_mono hSub_bdry14_38 h_in_bdry)

  have hConj8 : ∀ q₁ ∈ closedCube3 1, ∀ q₂ ∈ closedCube3 1,
      dist (E_safe q₁) (E_safe q₂) < δ_surg →
      ∀ i : Fin 3, |q₁ i - q₂ i| < 1 / 4 := by
    intro q₁ hq₁ q₂ hq₂ hdist i
    let y₁ : ↥Y_E := ⟨E_safe q₁, ⟨q₁, hq₁, rfl⟩⟩
    let y₂ : ↥Y_E := ⟨E_safe q₂, ⟨q₂, hq₂, rfl⟩⟩
    have hy_lt : dist y₁ y₂ < δ_uc := by
      rw [Subtype.dist_eq]
      exact lt_of_lt_of_le hdist (le_trans (le_of_lt hδ_lt_M) hM_le_uc)
    have hq_lt : dist q₁ q₂ < 1 / 4 := by
      have h1 := hδ_uc_mod hy_lt
      simpa only [y₁, y₂, heE_left q₁ hq₁, heE_left q₂ hq₂] using h1
    rw [dist_eq_norm] at hq_lt
    have hcoord : |q₁ i - q₂ i| ≤ ‖q₁ - q₂‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (q₁ - q₂) i
    exact lt_of_le_of_lt hcoord hq_lt

  exact ⟨δ_surg, hδ_surg_pos, hConj1, hConj2, hConj3, hδ_surg_pos,
    hConj5, hConj6, hConj7, hConj8⟩


theorem fc1sacf_closed_face_poset_and_trichotomy : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
        E_safe cells_E t_of_cell δ_surg →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SACFClosedFaceSimplexSpec W₁₁ t₀ K₁ X₀₁ E_safe cells_E t_of_cell
        δ_surg K' ι_K' ι_ref :=
by
  classical
  intro hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
    hState₁ hSafe hScale hArrRef

  rcases hState₁ with ⟨hFC1_K₁, _, _, _, _, _, _, _, _, _, _, hNotSubX01, _⟩
  have hCard4_K₁ : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_K₁.2.2.1
  rcases hSafe with ⟨_, _, _, _, _, _, _, hInjE, _, _, hPartE, hCellH, hRimSall, _⟩
  rcases hScale with ⟨hScaleCell, hScaleSall, hScaleAopen, hδ_surg_pos, _, _, hScaleAvoid, _⟩
  rcases hArrRef with
    ⟨_, hM1, hCoordL, hHandleL, hIotaComp, _, hImgCarr, hImgBdry,
     _, _, _, hIntGrid, hNotHomInt, _⟩

  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open : Set (Fin K₁.n → ℝ) :=
    E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let D_neg : Set (Fin K₁.n → ℝ) :=
    E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  let D_pos : Set (Fin K₁.n → ℝ) :=
    E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let X₀_ref : Finset (Fin K'.n) := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let X₀' : Finset (Fin K'.n) := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let slicePlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, -1), (BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
     (BraidClosure.mkR3 0 1 0, -1), (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 1),
     (BraidClosure.mkR3 0 0 1, -1), (BraidClosure.mkR3 0 0 1, -(3 / 4)),
     (BraidClosure.mkR3 0 0 1, -(1 / 2)), (BraidClosure.mkR3 0 0 1, 0),
     (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 1, 3 / 4),
     (BraidClosure.mkR3 0 0 1, 1)]

  
  have hR3SumApply : ∀ {α : Type} (s : Finset α) (c : α → ℝ) (f : α → R3) (i : Fin 3),
      (∑ u ∈ s, c u • f u) i = ∑ u ∈ s, c u * (f u i) := by
    intro α s c f i
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ih]

  have hInnerMkR3 : ∀ (c₀ c₁ c₂ : ℝ) (u : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) u = c₀ * u 0 + c₁ * u 1 + c₂ * u 2 := by
    intro c₀ c₁ c₂ u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change u 0 * c₀ + u 1 * c₁ + u 2 * c₂ = c₀ * u 0 + c₁ * u 1 + c₂ * u 2
    ring

  have hMkR3Coord : ∀ a b c : ℝ,
      BraidClosure.mkR3 a b c 0 = a ∧
      BraidClosure.mkR3 a b c 1 = b ∧
      BraidClosure.mkR3 a b c 2 = c := fun _ _ _ => ⟨rfl, rfl, rfl⟩

  have hBaryCoord : wtBary3 0 = 1 / 4 ∧ wtBary3 1 = 1 / 4 ∧ wtBary3 2 = 1 / 4 :=
    ⟨rfl, rfl, rfl⟩

  have hEmbedExpand : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
      zhStdTetEmbed n t u =
        (1 - u 0 - u 1 - u 2) • (Pi.single t.1 (1 : ℝ) : Fin n → ℝ) +
        u 0 • (Pi.single t.2.1 (1 : ℝ) : Fin n → ℝ) +
        u 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin n → ℝ) +
        u 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin n → ℝ) := fun _ _ => rfl

  have hSingleMemSimp : ∀ {N : ℕ} {s : Finset (Fin N)} {v : Fin N},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N s := by
    intro N s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hv_univ; exact absurd (Finset.mem_univ v) hv_univ
    · intro i hi
      have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hSimpMono : ∀ {N : ℕ} {s₁ s₂ : Finset (Fin N)},
      s₁ ⊆ s₂ → zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ hsub z hz
    exact ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun hs₁ => hi (hsub hs₁))⟩

  have hSimpSumEq : ∀ {N : ℕ} {s : Finset (Fin N)} {z : Fin N → ℝ},
      z ∈ zhSimplexCarrier N s →
      (∑ v ∈ s, z v = 1) ∧ z = ∑ v ∈ s, z v • Pi.single v (1 : ℝ) := by
    intro N s z ⟨_, hsum_univ, hzero⟩
    have hsum_s : ∑ v ∈ s, z v = 1 := by
      rw [← hsum_univ]
      exact Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hzero i hi)
    refine ⟨hsum_s, ?_⟩
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hvi
        have hne : i ≠ v := Ne.symm hvi
        simp [Pi.single_eq_of_ne hne]
      · intro hni; exact absurd hi hni
    · rw [hzero i hi]
      symm
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  
  have hHomSub : wtClosedHomTet (11 / 32) ⊆ wtClosedHomTet (3 / 8) := by
    rintro u ⟨v, hv, rfl⟩
    rcases hv with ⟨hv0, hv1, hv2, hvsum⟩
    let v' : R3 := (1 / 12 : ℝ) • wtBary3 + (11 / 12 : ℝ) • v
    have hv'0 : v' 0 = 1 / 48 + (11 / 12 : ℝ) * v 0 := by
      simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBaryCoord.1]
      ring
    have hv'1 : v' 1 = 1 / 48 + (11 / 12 : ℝ) * v 1 := by
      simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBaryCoord.2.1]
      ring
    have hv'2 : v' 2 = 1 / 48 + (11 / 12 : ℝ) * v 2 := by
      simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBaryCoord.2.2]
      ring
    have hv'_mem : v' ∈ stdTetSet3 := by
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨v', hv'_mem, ?_⟩
    ext i
    fin_cases i
    · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBaryCoord.1]
      ring
    · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBaryCoord.2.1]
      ring
    · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hBaryCoord.2.2]
      ring

  have hIso1 : ∀ t' ∈ K'.tets,
      (∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1)) →
      (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
      ∃ t ∈ K₁.tets,
        HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) ∧
        ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc := by
    intro t' ht' ⟨z₀, hz₀_simp, hw_act_mem⟩
    have hz₀_carr : z₀ ∈ K'.carrier := ⟨t', ht', hz₀_simp⟩
    have hw_carr : ι_ref z₀ ∈ K₁.carrier := by
      rw [← hImgCarr]
      exact ⟨z₀, hz₀_carr, rfl⟩
    have hw_avoid : ι₁ (ι_ref z₀) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8) := by
      refine (hScaleAvoid (ι_ref z₀) hw_act_mem (ι_ref z₀) hw_carr ?_).1
      rw [dist_self]
      exact hδ_surg_pos
    have hNotSub1132 :
        ¬ (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)) := by
      intro hSub
      have hmem1132 : ι_K' z₀ ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32) :=
        hSub ⟨z₀, hz₀_simp, rfl⟩
      rw [hIotaComp z₀] at hmem1132
      exact hw_avoid (Set.image_mono hHomSub hmem1132)
    obtain ⟨hDist, t, ht_int, emb_t, hInjEmb, hPosEmb, s_loc, hs_loc, ht'_eq⟩ :=
      hNotHomInt t' ht' hNotSub1132
    have ht_mem : t ∈ K₁.tets := (List.mem_filter.mp ht_int).1
    have hGrid : HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) :=
      (hIntGrid t ht_int).1
    exact ⟨hDist, t, ht_mem, hGrid, emb_t, hInjEmb, hPosEmb, s_loc, hs_loc, ht'_eq⟩

  have hIso2 : ∀ t' ∈ K'.tets,
      (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty →
      (∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1)) ∧
      Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
      (∀ v ∈ zhTetFinset t', ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) := by
    intro t' ht' ⟨x', hx'_inter⟩
    obtain ⟨hx'_tet, hx'_union⟩ := Finset.mem_inter.mp hx'_inter
    let z₀ : Fin K'.n → ℝ := Pi.single x' (1 : ℝ)
    have hz₀_simp : z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
      hSingleMemSimp hx'_tet
    have hw_act_mem : ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1) := by
      rcases Finset.mem_union.mp hx'_union with hRef | hPrime
      · left
        exact (Finset.mem_filter.mp hRef).2
      · rcases (Finset.mem_filter.mp hPrime).2 with ⟨hS, _⟩ | ⟨q, ⟨hq_cube, _⟩, hq_eq⟩
        · exact Or.inl hS
        · exact Or.inr ⟨q, hq_cube, hq_eq⟩
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1) := ⟨z₀, hz₀_simp, hw_act_mem⟩
    have hVertDist : ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg :=
      (hIso1 t' ht' hex).1
    have hSimpAvoid : ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι₁ (ι_ref z) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8) ∧
        ι_ref z ∉ K₁.bdryCarrier := by
      intro z hz
      obtain ⟨hsum1, hz_decomp⟩ := hSimpSumEq hz
      have hExistsPos : ∃ u₀ ∈ zhTetFinset t', 0 < z u₀ := by
        by_contra hall
        push_neg at hall
        have hzero : ∀ u ∈ zhTetFinset t', z u = 0 :=
          fun u hu => le_antisymm (hall u hu) (hz.1 u)
        have h0 : ∑ u ∈ zhTetFinset t', z u = 0 := Finset.sum_eq_zero hzero
        linarith
      obtain ⟨u₀, hu₀_tet, hu₀_pos⟩ := hExistsPos
      have hDiff : ι_ref z - ι_ref z₀ =
          ∑ u ∈ zhTetFinset t', z u • (ι_ref (Pi.single u 1) - ι_ref z₀) := by
        have h1 : ι_ref z = ∑ u ∈ zhTetFinset t', z u • ι_ref (Pi.single u 1) := by
          conv_lhs => rw [hz_decomp]
          rw [map_sum]
          refine Finset.sum_congr rfl (fun u _ => map_smul ι_ref (z u) _)
        have h2 : ι_ref z₀ = ∑ u ∈ zhTetFinset t', z u • ι_ref z₀ := by
          rw [← Finset.sum_smul, hsum1, one_smul]
        conv_lhs => rw [h1, h2]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => (smul_sub _ _ _).symm)
      have hNormLt : dist (ι_ref z) (ι_ref z₀) < δ_surg := by
        rw [dist_eq_norm, hDiff]
        have hle1 : ‖∑ u ∈ zhTetFinset t', z u • (ι_ref (Pi.single u 1) - ι_ref z₀)‖ ≤
            ∑ u ∈ zhTetFinset t', z u * ‖ι_ref (Pi.single u 1) - ι_ref z₀‖ := by
          calc ‖∑ u ∈ zhTetFinset t', z u • (ι_ref (Pi.single u 1) - ι_ref z₀)‖
              ≤ ∑ u ∈ zhTetFinset t', ‖z u • (ι_ref (Pi.single u 1) - ι_ref z₀)‖ :=
                norm_sum_le _ _
            _ = ∑ u ∈ zhTetFinset t', z u * ‖ι_ref (Pi.single u 1) - ι_ref z₀‖ := by
                refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [norm_smul, Real.norm_of_nonneg (hz.1 u)]
        have hlt2 : ∑ u ∈ zhTetFinset t', z u * ‖ι_ref (Pi.single u 1) - ι_ref z₀‖ <
            ∑ u ∈ zhTetFinset t', z u * δ_surg := by
          refine Finset.sum_lt_sum (fun u hu => ?_) ⟨u₀, hu₀_tet, ?_⟩
          · have hd : ‖ι_ref (Pi.single u 1) - ι_ref z₀‖ ≤ δ_surg := by
              rw [← dist_eq_norm]
              exact le_of_lt (hVertDist u hu x' hx'_tet)
            exact mul_le_mul_of_nonneg_left hd (hz.1 u)
          · have hd : ‖ι_ref (Pi.single u₀ 1) - ι_ref z₀‖ < δ_surg := by
              rw [← dist_eq_norm]
              exact hVertDist u₀ hu₀_tet x' hx'_tet
            exact mul_lt_mul_of_pos_left hd hu₀_pos
        have hsum_δ : ∑ u ∈ zhTetFinset t', z u * δ_surg = δ_surg := by
          rw [← Finset.sum_mul, hsum1, one_mul]
        linarith
      have hz_carr : ι_ref z ∈ K₁.carrier := by
        rw [← hImgCarr]
        exact ⟨z, ⟨t', ht', hz⟩, rfl⟩
      exact hScaleAvoid (ι_ref z₀) hw_act_mem (ι_ref z) hz_carr hNormLt
    refine ⟨hex, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hmem
      rw [hIotaComp z] at hmem
      exact (hSimpAvoid z hz).1 hmem
    · intro v hv_tet f hf_bdry hv_f
      have hv_simp : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
        hSingleMemSimp hv_tet
      have hnot_bdry1 : ι_ref (Pi.single v (1 : ℝ)) ∉ K₁.bdryCarrier :=
        (hSimpAvoid (Pi.single v 1) hv_simp).2
      have hv_bdry' : Pi.single v (1 : ℝ) ∈ K'.bdryCarrier :=
        ⟨f, hf_bdry, hSingleMemSimp hv_f⟩
      apply hnot_bdry1
      rw [← hImgBdry]
      exact ⟨Pi.single v (1 : ℝ), hv_bdry', rfl⟩

  
  have hEvalSingle : ∀ {n : ℕ} (α : Fin n → ℝ) (k : Fin n),
      zhRefEvalLin α (Pi.single k (1 : ℝ)) = α k := by
    intro n α k
    unfold zhRefEvalLin
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk

  have hEvalAdd : ∀ {n : ℕ} (α w₁ w₂ : Fin n → ℝ),
      zhRefEvalLin α (w₁ + w₂) = zhRefEvalLin α w₁ + zhRefEvalLin α w₂ := by
    intro n α w₁ w₂
    unfold zhRefEvalLin
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

  have hEvalSmul : ∀ {n : ℕ} (α : Fin n → ℝ) (c : ℝ) (w : Fin n → ℝ),
      zhRefEvalLin α (c • w) = c * zhRefEvalLin α w := by
    intro n α c w
    unfold zhRefEvalLin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

  have hEvalPull : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (α : Fin n → ℝ) (u : R3),
      zhRefEvalLin α (zhStdTetEmbed n t u) =
        inner ℝ (zhRefPullPlane t α).1 u - (zhRefPullPlane t α).2 := by
    intro n t α u
    rw [hEmbedExpand, hEvalAdd, hEvalAdd, hEvalAdd, hEvalSmul, hEvalSmul, hEvalSmul, hEvalSmul,
      hEvalSingle, hEvalSingle, hEvalSingle, hEvalSingle]
    dsimp only [zhRefPullPlane]
    rw [hInnerMkR3]
    ring

  have hSignTransfer : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (α : Fin K₁.n → ℝ) (hα : α ∈ ℒ)
      (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length),
      let planes_t := zhRefTetPlanes M_grid ℒ t
      (∀ u₀ ∈ arrRelInt planes_t 2 τ, ∀ u₁ ∈ arrRelInt planes_t 2 τ,
        (zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) < 0 ↔
          zhRefEvalLin α (zhStdTetEmbed K₁.n t u₁) < 0) ∧
        (0 < zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) ↔
          0 < zhRefEvalLin α (zhStdTetEmbed K₁.n t u₁))) ∧
      (∀ u₀ ∈ arrRelInt planes_t 2 τ, ∀ u ∈ arrClosedFace planes_t 2 τ,
        (zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) ≤ 0 →
          zhRefEvalLin α (zhStdTetEmbed K₁.n t u) ≤ 0) ∧
        (0 ≤ zhRefEvalLin α (zhStdTetEmbed K₁.n t u₀) →
          0 ≤ zhRefEvalLin α (zhStdTetEmbed K₁.n t u))) := by
    intro t α hα τ planes_t
    let p : R3 × ℝ := zhRefPullPlane t α
    by_cases hp0 : p.1 = 0
    · have hConst : ∀ u : R3, zhRefEvalLin α (zhStdTetEmbed K₁.n t u) = -p.2 := by
        intro u
        rw [hEvalPull t α u]
        change inner ℝ p.1 u - p.2 = -p.2
        rw [hp0, inner_zero_left, zero_sub]
      refine ⟨?_, ?_⟩
      · intro u₀ _ u₁ _
        rw [hConst u₀, hConst u₁]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · intro u₀ _ u _
        rw [hConst u₀, hConst u]
        exact ⟨id, id⟩
    · have hp_mem : p ∈ planes_t := by
        dsimp only [planes_t, zhRefTetPlanes]
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hα, ?_⟩)
        exact @decide_eq_true _ (Classical.propDecidable _) hp0
      obtain ⟨idx, hidx, hp_idx⟩ := List.mem_iff_getElem.mp hp_mem
      let i : Fin planes_t.length := ⟨idx, hidx⟩
      have hSignAt : ∀ x : R3,
          (arrPtSign planes_t x i = 0 ↔ inner ℝ p.1 x < p.2) ∧
          (arrPtSign planes_t x i = 2 ↔ p.2 < inner ℝ p.1 x) := by
        intro x
        dsimp only [arrPtSign]
        have hi_eq : planes_t[i.val]'i.isLt = p := hp_idx
        rw [hi_eq]
        constructor
        · split_ifs with hlt heq
          · exact ⟨fun _ => hlt, fun _ => rfl⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
        · split_ifs with hlt heq
          · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
          · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
          · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), fun _ => rfl⟩
      refine ⟨?_, ?_⟩
      · intro u₀ hu₀ u₁ hu₁
        have hτ0 : arrPtSign planes_t u₀ i = τ i := congrFun hu₀.2 i
        have hτ1 : arrPtSign planes_t u₁ i = τ i := congrFun hu₁.2 i
        have hEqSign : arrPtSign planes_t u₀ i = arrPtSign planes_t u₁ i := hτ0.trans hτ1.symm
        rw [hEvalPull t α u₀, hEvalPull t α u₁]
        change (inner ℝ p.1 u₀ - p.2 < 0 ↔ inner ℝ p.1 u₁ - p.2 < 0) ∧
          (0 < inner ℝ p.1 u₀ - p.2 ↔ 0 < inner ℝ p.1 u₁ - p.2)
        have h0_iff0 := (hSignAt u₀).1
        have h1_iff0 := (hSignAt u₁).1
        have h0_iff2 := (hSignAt u₀).2
        have h1_iff2 := (hSignAt u₁).2
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
        · have : inner ℝ p.1 u₁ < p.2 := h1_iff0.mp (hEqSign ▸ h0_iff0.mpr (by linarith))
          linarith
        · have : inner ℝ p.1 u₀ < p.2 := h0_iff0.mp (hEqSign.symm ▸ h1_iff0.mpr (by linarith))
          linarith
        · have : p.2 < inner ℝ p.1 u₁ := h1_iff2.mp (hEqSign ▸ h0_iff2.mpr (by linarith))
          linarith
        · have : p.2 < inner ℝ p.1 u₀ := h0_iff2.mp (hEqSign.symm ▸ h1_iff2.mpr (by linarith))
          linarith
      · intro u₀ hu₀ u hu
        have hτ0 : arrPtSign planes_t u₀ i = τ i := congrFun hu₀.2 i
        have hu_i := hu.2 i
        have hi_eq : planes_t[i.val]'i.isLt = p := hp_idx
        dsimp only at hu_i
        rw [hi_eq] at hu_i
        rw [hEvalPull t α u₀, hEvalPull t α u]
        change (inner ℝ p.1 u₀ - p.2 ≤ 0 → inner ℝ p.1 u - p.2 ≤ 0) ∧
          (0 ≤ inner ℝ p.1 u₀ - p.2 → 0 ≤ inner ℝ p.1 u - p.2)
        refine ⟨fun hle => ?_, fun hge => ?_⟩
        · have hnot2 : τ i ≠ 2 := by
            intro h2
            have hp_gt : p.2 < inner ℝ p.1 u₀ := (hSignAt u₀).2.mp (hτ0.trans h2)
            linarith
          have := hu_i.1 hnot2
          linarith
        · have hnot0 : τ i ≠ 0 := by
            intro h0
            have hp_lt : inner ℝ p.1 u₀ < p.2 := (hSignAt u₀).1.mp (hτ0.trans h0)
            linarith
          have := hu_i.2 hnot0
          linarith

  have hCoordTransfer : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length)
      (u₀ : R3) (_ : u₀ ∈ arrRelInt (zhRefTetPlanes M_grid ℒ t) 2 τ)
      (u : R3) (_ : u ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ)
      (j : Fin K₁.n),
      (0 ≤ zhStdTetEmbed K₁.n t u₀ j → 0 ≤ zhStdTetEmbed K₁.n t u j) ∧
      (zhStdTetEmbed K₁.n t u₀ j ≤ 0 → zhStdTetEmbed K₁.n t u j ≤ 0) ∧
      (zhStdTetEmbed K₁.n t u₀ j = 0 → zhStdTetEmbed K₁.n t u j = 0) := by
    intro t τ u₀ hu₀ u hu j
    let α_j : Fin K₁.n → ℝ :=
      fun m => (if m = j then (M_grid : ℝ) else 0) - ((0 : ℕ) : ℝ)
    have hα_mem : α_j ∈ ℒ := by
      apply hCoordL
      dsimp only [zhRefCoordFuncs]
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ M_grid), rfl⟩
    have hEval_j : ∀ w : Fin K₁.n → ℝ, zhRefEvalLin α_j w = (M_grid : ℝ) * w j := by
      intro w
      unfold zhRefEvalLin
      rw [Finset.sum_eq_single j]
      · simp [α_j]
      · intro m _ hmj; simp [α_j, hmj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hM_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr (by omega)
    have hTrans := (hSignTransfer t α_j hα_mem τ).2 u₀ hu₀ u hu
    rw [hEval_j, hEval_j] at hTrans
    have hge : 0 ≤ zhStdTetEmbed K₁.n t u₀ j → 0 ≤ zhStdTetEmbed K₁.n t u j := by
      intro h0
      have hprod : 0 ≤ (M_grid : ℝ) * zhStdTetEmbed K₁.n t u j :=
        hTrans.2 (mul_nonneg (le_of_lt hM_pos) h0)
      nlinarith
    have hle : zhStdTetEmbed K₁.n t u₀ j ≤ 0 → zhStdTetEmbed K₁.n t u j ≤ 0 := by
      intro h0
      have hprod : (M_grid : ℝ) * zhStdTetEmbed K₁.n t u j ≤ 0 :=
        hTrans.1 (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hM_pos) h0)
      nlinarith
    exact ⟨hge, hle, fun h0 => le_antisymm (hle (le_of_eq h0)) (hge (ge_of_eq h0))⟩

  have hHalfSeg : ∀ (planes_t : List (R3 × ℝ)) (τ : ArrSign planes_t.length)
      {x₁ x₂ : R3} {lam : ℝ},
      x₁ ∈ arrClosedFace planes_t 2 τ →
      x₂ ∈ arrRelInt planes_t 2 τ →
      0 < lam → lam ≤ 1 →
      (1 - lam) • x₁ + lam • x₂ ∈ arrRelInt planes_t 2 τ := by
    intro planes_t τ x₁ x₂ lam hx₁ hx₂ hlam_pos hlam_le
    have h1lam : 0 ≤ 1 - lam := by linarith
    have hlam0 : 0 ≤ lam := le_of_lt hlam_pos
    refine ⟨?_, ?_⟩
    · intro j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases abs_le.mp (hx₁.1 j) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hx₂.1 j) with ⟨h2a, h2b⟩
      exact abs_le.mpr
        ⟨by nlinarith, by nlinarith⟩
    · funext i
      let p := planes_t[i.val]'i.isLt
      have hx₂_i : arrPtSign planes_t x₂ i = τ i := congrFun hx₂.2 i
      have hx₁_i := hx₁.2 i
      dsimp only [arrPtSign] at hx₂_i ⊢
      dsimp only at hx₁_i
      have hInnerY :
          inner ℝ (planes_t[i.val]'i.isLt).1 ((1 - lam) • x₁ + lam • x₂) =
            (1 - lam) * inner ℝ (planes_t[i.val]'i.isLt).1 x₁ +
              lam * inner ℝ (planes_t[i.val]'i.isLt).1 x₂ := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hCases : τ i = 0 ∨ τ i = 1 ∨ τ i = 2 := by
        generalize τ i = s
        fin_cases s <;> simp
      rcases hCases with h0 | h1 | h2
      · rw [h0] at hx₂_i hx₁_i ⊢
        have hlt2 : inner ℝ (planes_t[i.val]'i.isLt).1 x₂ < (planes_t[i.val]'i.isLt).2 := by
          split_ifs at hx₂_i with h_lt h_eq
          · exact h_lt
          · exfalso; exact absurd hx₂_i (by decide)
          · exfalso; exact absurd hx₂_i (by decide)
        have hle1 : inner ℝ (planes_t[i.val]'i.isLt).1 x₁ ≤ (planes_t[i.val]'i.isLt).2 :=
          hx₁_i.1 (by decide)
        have hltY : inner ℝ (planes_t[i.val]'i.isLt).1 ((1 - lam) • x₁ + lam • x₂) <
            (planes_t[i.val]'i.isLt).2 := by
          rw [hInnerY]; nlinarith
        rw [if_pos hltY]
      · rw [h1] at hx₂_i hx₁_i ⊢
        have heq2 : inner ℝ (planes_t[i.val]'i.isLt).1 x₂ = (planes_t[i.val]'i.isLt).2 := by
          split_ifs at hx₂_i with h_lt h_eq
          · exfalso; exact absurd hx₂_i (by decide)
          · exact h_eq
          · exfalso; exact absurd hx₂_i (by decide)
        have heq1 : inner ℝ (planes_t[i.val]'i.isLt).1 x₁ = (planes_t[i.val]'i.isLt).2 :=
          le_antisymm (hx₁_i.1 (by decide)) (hx₁_i.2 (by decide))
        have heqY : inner ℝ (planes_t[i.val]'i.isLt).1 ((1 - lam) • x₁ + lam • x₂) =
            (planes_t[i.val]'i.isLt).2 := by
          rw [hInnerY, heq1, heq2]; ring
        have hnltY : ¬ (inner ℝ (planes_t[i.val]'i.isLt).1 ((1 - lam) • x₁ + lam • x₂) <
            (planes_t[i.val]'i.isLt).2) := by linarith
        rw [if_neg hnltY, if_pos heqY]
      · rw [h2] at hx₂_i hx₁_i ⊢
        have hgt2 : (planes_t[i.val]'i.isLt).2 < inner ℝ (planes_t[i.val]'i.isLt).1 x₂ := by
          split_ifs at hx₂_i with h_lt h_eq
          · exfalso; exact absurd hx₂_i (by decide)
          · exfalso; exact absurd hx₂_i (by decide)
          · exact lt_of_le_of_ne (not_lt.mp h_lt) (Ne.symm h_eq)
        have hge1 : (planes_t[i.val]'i.isLt).2 ≤ inner ℝ (planes_t[i.val]'i.isLt).1 x₁ :=
          hx₁_i.2 (by decide)
        have hgtY : (planes_t[i.val]'i.isLt).2 <
            inner ℝ (planes_t[i.val]'i.isLt).1 ((1 - lam) • x₁ + lam • x₂) := by
          rw [hInnerY]; nlinarith
        have hnltY : ¬ (inner ℝ (planes_t[i.val]'i.isLt).1 ((1 - lam) • x₁ + lam • x₂) <
            (planes_t[i.val]'i.isLt).2) := by linarith
        have hneqY : inner ℝ (planes_t[i.val]'i.isLt).1 ((1 - lam) • x₁ + lam • x₂) ≠
            (planes_t[i.val]'i.isLt).2 := by linarith
        rw [if_neg hnltY, if_neg hneqY]

  have hTetDistinct : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t hcard
    dsimp only [zhTetFinset] at hcard
    have hc3 : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
      intro a b c
      calc ({a, b, c} : Finset (Fin K₁.n)).card
          ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
        _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 := by
            linarith [Finset.card_insert_le b {c}]
        _ = 3 := by rw [Finset.card_singleton]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h, Finset.insert_eq_of_mem (by simp)] at hcard
      have := hc3 t.2.1 t.2.2.1 t.2.2.2; omega
    · intro h; rw [h, Finset.insert_eq_of_mem (by simp)] at hcard
      have := hc3 t.2.1 t.2.2.1 t.2.2.2; omega
    · intro h; rw [h, Finset.insert_eq_of_mem (by simp)] at hcard
      have := hc3 t.2.1 t.2.2.1 t.2.2.2; omega
    · intro h
      have hset : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)) =
          {t.1, t.2.2.1, t.2.2.2} := by rw [h]; ext x; simp
      rw [hset] at hcard; have := hc3 t.1 t.2.2.1 t.2.2.2; omega
    · intro h
      have hset : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)) =
          {t.1, t.2.2.1, t.2.2.2} := by rw [h]; ext x; simp
      rw [hset] at hcard; have := hc3 t.1 t.2.2.1 t.2.2.2; omega
    · intro h
      have hset : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)) =
          {t.1, t.2.1, t.2.2.2} := by rw [h]; ext x; simp
      rw [hset] at hcard; have := hc3 t.1 t.2.1 t.2.2.2; omega

  have hEmbedCoords : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (zhTetFinset t).card = 4 → ∀ u : R3,
      zhStdTetEmbed K₁.n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed K₁.n t u t.2.1 = u 0 ∧
      zhStdTetEmbed K₁.n t u t.2.2.1 = u 1 ∧
      zhStdTetEmbed K₁.n t u t.2.2.2 = u 2 := by
    intro t hcard u
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDistinct t hcard
    unfold zhStdTetEmbed zhTetBaryComb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
        Pi.single_eq_of_ne h03]
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h01), Pi.single_eq_of_ne h12,
        Pi.single_eq_of_ne h13]
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h02),
        Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_of_ne h23]
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h03),
        Pi.single_eq_of_ne (Ne.symm h13), Pi.single_eq_of_ne (Ne.symm h23)]

  have hEmbedInSimp : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      u ∈ stdTetSet3 →
      zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t u ⟨hu0, hu1, hu2, husum⟩
    have h0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    have hsingle_sum : ∀ k : Fin K₁.n,
        ∑ i : Fin K₁.n, (Pi.single k (1 : ℝ) : Fin K₁.n → ℝ) i = 1 := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Pi.single_eq_of_ne hbk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hsingle_nn : ∀ (k i : Fin K₁.n),
        0 ≤ (Pi.single k (1 : ℝ) : Fin K₁.n → ℝ) i := by
      intro k i
      by_cases h : i = k
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hEmbedExpand]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hsingle_nn t.1 i, hsingle_nn t.2.1 i, hsingle_nn t.2.2.1 i,
        hsingle_nn t.2.2.2 i]
    · rw [hEmbedExpand]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsingle_sum]
      ring
    · intro i hi
      dsimp only [zhTetFinset] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi0, hi1, hi2, hi3⟩
      rw [hEmbedExpand]
      simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2,
        Pi.single_eq_of_ne hi3]

  have hEmbedComb : ∀ {α : Type} (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (S : Finset α) (c : α → ℝ) (f : α → R3),
      ∑ x ∈ S, c x = 1 →
      (∑ x ∈ S, c x • zhStdTetEmbed K₁.n t (f x)) =
        zhStdTetEmbed K₁.n t (∑ x ∈ S, c x • f x) := by
    intro α t S c f hsum
    ext j
    rw [Finset.sum_apply, hEmbedExpand]
    simp only [hEmbedExpand, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR3SumApply]
    set e₀ : ℝ := (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j
    set e₁ : ℝ := (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j
    set e₂ : ℝ := (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j
    set e₃ : ℝ := (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) j
    have hcalc : ∀ x : α,
        c x * ((1 - f x 0 - f x 1 - f x 2) * e₀ +
          f x 0 * e₁ + f x 1 * e₂ + f x 2 * e₃) =
        c x * e₀ -
        (c x * f x 0) * e₀ -
        (c x * f x 1) * e₀ -
        (c x * f x 2) * e₀ +
        (c x * f x 0) * e₁ +
        (c x * f x 1) * e₂ +
        (c x * f x 2) * e₃ := fun _ => by ring
    simp only [hcalc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    ring

  have hContEmbed : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      Continuous (zhStdTetEmbed K₁.n t) := by
    intro t
    have hContCoord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hEq : zhStdTetEmbed K₁.n t = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
        (u 0) • Pi.single t.2.1 (1 : ℝ) +
        (u 1) • Pi.single t.2.2.1 (1 : ℝ) +
        (u 2) • Pi.single t.2.2.2 (1 : ℝ) := rfl
    rw [hEq]
    exact (((((continuous_const.sub (hContCoord 0)).sub (hContCoord 1)).sub
      (hContCoord 2)).smul continuous_const).add
      ((hContCoord 0).smul continuous_const)).add
      ((hContCoord 1).smul continuous_const) |>.add
      ((hContCoord 2).smul continuous_const)

  
  have hFaceCrux : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht : t ∈ K₁.tets)
      (hGrid : HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid))
      (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length)
      (hτ_real : τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2)
      (hFaceSub : arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ ⊆ stdTetSet3),
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let F_τ := zhStdTetEmbed K₁.n t '' arrClosedFace planes_t 2 τ
      let b_τ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)
      (∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ E_safe '' closedCube3 1 →
        ∃ H ∈ cells_E, ∀ w ∈ F_τ,
          fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
          E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w) ∧
      (∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ S_all → F_τ ⊆ S_all) ∧
      (∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ D_neg →
        F_τ ⊆ D_neg ∧
        ∃ H ∈ cells_E, ∀ w ∈ F_τ,
          fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
          E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w) ∧
      (∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ D_pos →
        F_τ ⊆ D_pos ∧
        ∃ H ∈ cells_E, ∀ w ∈ F_τ,
          fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
          E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w) ∧
      ((b_τ ∈ S_all \ A_open → F_τ ⊆ S_all \ A_open) ∧
       (b_τ ∈ A_open →
        F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧
          |q 2| ≤ 1 / 2 ∧ q 0 ≤ 0} ∨
        F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧
          |q 2| ≤ 1 / 2 ∧ 0 ≤ q 0})) ∧
      (arrRank planes_t τ = 3 → ¬ (F_τ ⊆ S_all) ∧ ¬ (F_τ ⊆ D_neg) ∧ ¬ (F_τ ⊆ D_pos)) := by
    intro t ht hGrid τ hτ_real hFaceSub planes_t F_τ b_τ
    have hArrSpec := hArr planes_t 2 (2 * M_grid) hGrid
    rcases hArrSpec with
      ⟨_, _, _, _, _, _, _, _, _, hArrBaryCl, _, hArrRank3Open, _, _, _, _, _, _, _, _, _⟩
    have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ :=
      (hArrBaryCl τ hτ_real).2.2.1
    have hFaceEqCl : arrClosedFace planes_t 2 τ = closure (arrRelInt planes_t 2 τ) :=
      (hArrBaryCl τ hτ_real).2.2.2
    have hRelSubFace : arrRelInt planes_t 2 τ ⊆ arrClosedFace planes_t 2 τ := by
      rw [hFaceEqCl]; exact subset_closure
    have hCard4 : (zhTetFinset t).card = 4 := hCard4_K₁ t ht
    have hF_simp : F_τ ⊆ zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rintro _ ⟨u, hu, rfl⟩
      exact hEmbedInSimp t u (hFaceSub hu)
    have hF_carr : F_τ ⊆ K₁.carrier := fun w hw => ⟨t, ht, hF_simp hw⟩
    have hb_memF : b_τ ∈ F_τ := ⟨arrBary planes_t 2 τ, hRelSubFace hb_rel, rfl⟩
    have hCellSubCube : ∀ H ∈ cells_E, polyCellSet H ⊆ closedCube3 1 := by
      intro H hH q hq
      rw [hPartE.2.2]
      exact ⟨H, hH, hq⟩

    
    have hP1 : ∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ E_safe '' closedCube3 1 →
        ∃ H ∈ cells_E, ∀ w ∈ F_τ,
          fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
          E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w := by
      intro u₀ hu₀ ⟨q₀, hq₀_cube, hEq₀⟩
      have hq₀_part : q₀ ∈ {x : R3 | ∃ H ∈ cells_E, x ∈ polyCellSet H} := by
        rw [← hPartE.2.2]; exact hq₀_cube
      obtain ⟨H, hH_mem, hq₀_H⟩ := hq₀_part
      let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
      obtain ⟨hBH_left, hBH_right, hBH_funcs⟩ := hScaleCell H hH_mem
      have hw₀_F : zhStdTetEmbed K₁.n t u₀ ∈ F_τ := ⟨u₀, hRelSubFace hu₀, rfl⟩
      have hw₀_sum1 : ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u₀ j = 1 :=
        (hF_simp hw₀_F).2.1
      have hw₀_cellSimp :
          zhStdTetEmbed K₁.n t u₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell H)) := by
        rw [← hEq₀]
        exact (hCellH H hH_mem).2.2.1 ⟨q₀, hq₀_H, rfl⟩
      have hBH_w₀ : B_H (zhStdTetEmbed K₁.n t u₀) = q₀ := by
        rw [← hEq₀]; exact hBH_left q₀ hq₀_H
      refine ⟨H, hH_mem, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hw_F : zhStdTetEmbed K₁.n t u ∈ F_τ := ⟨u, hu, rfl⟩
      have hw_simp_t : zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hF_simp hw_F
      have hw_cellSimp :
          zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell H)) := by
        refine ⟨hw_simp_t.1, hw_simp_t.2.1, fun j hj => ?_⟩
        exact (hCoordTransfer t τ u₀ hu₀ u hu j).2.2 (hw₀_cellSimp.2.2 j hj)
      have hBH_inH : B_H (zhStdTetEmbed K₁.n t u) ∈ polyCellSet H := by
        intro p hp
        have hp_app : p ∈ H ++ slicePlanes := List.mem_append_left _ hp
        obtain ⟨α_p, hα_handle, hα_eval⟩ := hBH_funcs p hp_app
        have hα_L : α_p ∈ ℒ := hHandleL α_p hα_handle
        have hle₀ : zhRefEvalLin α_p (zhStdTetEmbed K₁.n t u₀) ≤ 0 := by
          rw [hα_eval _ hw₀_sum1, hBH_w₀]
          linarith [hq₀_H p hp]
        have hle_u : zhRefEvalLin α_p (zhStdTetEmbed K₁.n t u) ≤ 0 :=
          (hSignTransfer t α_p hα_L τ).2 u₀ hu₀ u hu |>.1 hle₀
        rw [hα_eval _ hw_simp_t.2.1] at hle_u
        linarith
      exact ⟨hBH_inH, hBH_right _ hw_cellSimp hBH_inH⟩

    
    have hP2 : ∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ S_all → F_τ ⊆ S_all := by
      intro u₀ hu₀ hw₀_S
      have hw₀_carr : zhStdTetEmbed K₁.n t u₀ ∈ K₁.carrier :=
        hF_carr ⟨u₀, hRelSubFace hu₀, rfl⟩
      have hw₀_zero : ∀ j : Fin K₁.n, j ∉ X₀₁ → zhStdTetEmbed K₁.n t u₀ j = 0 :=
        (hScaleSall _ hw₀_carr).mp hw₀_S
      rintro _ ⟨u, hu, rfl⟩
      have hw_carr : zhStdTetEmbed K₁.n t u ∈ K₁.carrier := hF_carr ⟨u, hu, rfl⟩
      refine (hScaleSall _ hw_carr).mpr (fun j hj => ?_)
      exact (hCoordTransfer t τ u₀ hu₀ u hu j).2.2 (hw₀_zero j hj)

    
    have hLidTrap : ∀ (c : ℝ),
        (BraidClosure.mkR3 0 0 1, c) ∈ slicePlanes →
        ∀ u₀ ∈ arrRelInt planes_t 2 τ,
        zhStdTetEmbed K₁.n t u₀ ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = c} →
        F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = c} ∧
        ∃ H ∈ cells_E, ∀ w ∈ F_τ,
          fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
          E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w := by
      intro c hc_slice u₀ hu₀ ⟨q₀, ⟨hq₀_cube, hq₀_z⟩, hEq₀⟩
      obtain ⟨H, hH_mem, hH_all⟩ := hP1 u₀ hu₀ ⟨q₀, hq₀_cube, hEq₀⟩
      let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
      have hw₀_F : zhStdTetEmbed K₁.n t u₀ ∈ F_τ := ⟨u₀, hRelSubFace hu₀, rfl⟩
      obtain ⟨hBH_w₀_H, hE_BH_w₀⟩ := hH_all _ hw₀_F
      have hBH_w₀_eq : B_H (zhStdTetEmbed K₁.n t u₀) = q₀ :=
        hInjE (hCellSubCube H hH_mem hBH_w₀_H) hq₀_cube (hE_BH_w₀.trans hEq₀.symm)
      obtain ⟨_, _, hBH_funcs⟩ := hScaleCell H hH_mem
      obtain ⟨α_c, hα_handle, hα_eval⟩ :=
        hBH_funcs (BraidClosure.mkR3 0 0 1, c) (List.mem_append_right _ hc_slice)
      have hα_L : α_c ∈ ℒ := hHandleL α_c hα_handle
      have hw₀_sum1 : ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u₀ j = 1 :=
        (hF_simp hw₀_F).2.1
      have hEval₀ : zhRefEvalLin α_c (zhStdTetEmbed K₁.n t u₀) = 0 := by
        rw [hα_eval _ hw₀_sum1, hBH_w₀_eq, hInnerMkR3]
        linarith
      refine ⟨?_, H, hH_mem, hH_all⟩
      rintro _ ⟨u, hu, rfl⟩
      have hw_F : zhStdTetEmbed K₁.n t u ∈ F_τ := ⟨u, hu, rfl⟩
      obtain ⟨hBH_H, hE_BH⟩ := hH_all _ hw_F
      have hw_sum1 : ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 :=
        (hF_simp hw_F).2.1
      have hTrans := (hSignTransfer t α_c hα_L τ).2 u₀ hu₀ u hu
      have hEval_u : zhRefEvalLin α_c (zhStdTetEmbed K₁.n t u) = 0 :=
        le_antisymm (hTrans.1 (le_of_eq hEval₀)) (hTrans.2 (ge_of_eq hEval₀))
      rw [hα_eval _ hw_sum1, hInnerMkR3] at hEval_u
      refine ⟨B_H (zhStdTetEmbed K₁.n t u), ⟨hCellSubCube H hH_mem hBH_H, ?_⟩, hE_BH⟩
      linarith

    have hP3 := hLidTrap (-(1 / 2 : ℝ)) (by simp [slicePlanes])
    have hP4 := hLidTrap (1 / 2 : ℝ) (by simp [slicePlanes])

    
    have hP5a : b_τ ∈ S_all \ A_open → F_τ ⊆ S_all \ A_open := by
      rintro ⟨hb_S, hb_notA⟩
      have hSubS : F_τ ⊆ S_all := hP2 (arrBary planes_t 2 τ) hb_rel hb_S
      rintro w_st ⟨u_st, hu_st, rfl⟩
      refine ⟨hSubS ⟨u_st, hu_st, rfl⟩, ?_⟩
      intro hw_st_A
      obtain ⟨r, hr_pos, hr_ball⟩ := hScaleAopen _ hw_st_A
      obtain ⟨δ_u, hδ_u_pos, hδ_u_cont⟩ :=
        Metric.continuousAt_iff.mp ((hContEmbed t).continuousAt (x := u_st)) r hr_pos
      have hu_st_cl : u_st ∈ closure (arrRelInt planes_t 2 τ) := by
        rwa [← hFaceEqCl]
      obtain ⟨u₁, hu₁_rel, hdist_u₁⟩ :=
        Metric.mem_closure_iff.mp hu_st_cl δ_u hδ_u_pos
      rw [dist_comm] at hdist_u₁
      have hdist_w₁ : dist (zhStdTetEmbed K₁.n t u₁) (zhStdTetEmbed K₁.n t u_st) < r :=
        hδ_u_cont hdist_u₁
      have hw₁_S : zhStdTetEmbed K₁.n t u₁ ∈ S_all :=
        hSubS ⟨u₁, hRelSubFace hu₁_rel, rfl⟩
      have hw₁_A : zhStdTetEmbed K₁.n t u₁ ∈ A_open :=
        hr_ball _ hw₁_S hdist_w₁
      rcases hw₁_A with ⟨q₁, ⟨hq₁_cube, _, hq₁_z⟩, hEq₁⟩
      obtain ⟨H, hH_mem, hH_all⟩ := hP1 u₁ hu₁_rel ⟨q₁, hq₁_cube, hEq₁⟩
      let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
      have hw₁_F : zhStdTetEmbed K₁.n t u₁ ∈ F_τ := ⟨u₁, hRelSubFace hu₁_rel, rfl⟩
      obtain ⟨hBH_w₁_H, hE_BH_w₁⟩ := hH_all _ hw₁_F
      have hBH_w₁_eq : B_H (zhStdTetEmbed K₁.n t u₁) = q₁ :=
        hInjE (hCellSubCube H hH_mem hBH_w₁_H) hq₁_cube (hE_BH_w₁.trans hEq₁.symm)
      obtain ⟨hBH_b_H, hE_BH_b⟩ := hH_all b_τ hb_memF
      have hqb_cube : B_H b_τ ∈ closedCube3 1 := hCellSubCube H hH_mem hBH_b_H
      have hqb_rim : max (|(B_H b_τ) 0|) (|(B_H b_τ) 1|) = 1 := by
        refine (hRimSall (B_H b_τ) hqb_cube).mp ?_
        rw [hE_BH_b]; exact hb_S
      obtain ⟨_, _, hBH_funcs⟩ := hScaleCell H hH_mem
      obtain ⟨α_hi, hα_hi_h, hα_hi_ev⟩ :=
        hBH_funcs (BraidClosure.mkR3 0 0 1, (1 / 2 : ℝ))
          (List.mem_append_right _ (by simp [slicePlanes]))
      obtain ⟨α_lo, hα_lo_h, hα_lo_ev⟩ :=
        hBH_funcs (BraidClosure.mkR3 0 0 1, -(1 / 2 : ℝ))
          (List.mem_append_right _ (by simp [slicePlanes]))
      have hw₁_sum1 : ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u₁ j = 1 :=
        (hF_simp hw₁_F).2.1
      have hb_sum1 : ∑ j : Fin K₁.n, b_τ j = 1 := (hF_simp hb_memF).2.1
      rcases abs_lt.mp hq₁_z with ⟨hq₁_lo, hq₁_hi⟩
      have hlt_hi₁ : zhRefEvalLin α_hi (zhStdTetEmbed K₁.n t u₁) < 0 := by
        rw [hα_hi_ev _ hw₁_sum1, hBH_w₁_eq, hInnerMkR3]; linarith
      have hgt_lo₁ : 0 < zhRefEvalLin α_lo (zhStdTetEmbed K₁.n t u₁) := by
        rw [hα_lo_ev _ hw₁_sum1, hBH_w₁_eq, hInnerMkR3]; linarith
      have hlt_hib : zhRefEvalLin α_hi b_τ < 0 :=
        ((hSignTransfer t α_hi (hHandleL α_hi hα_hi_h) τ).1
          u₁ hu₁_rel (arrBary planes_t 2 τ) hb_rel).1.mp hlt_hi₁
      have hgt_lob : 0 < zhRefEvalLin α_lo b_τ :=
        ((hSignTransfer t α_lo (hHandleL α_lo hα_lo_h) τ).1
          u₁ hu₁_rel (arrBary planes_t 2 τ) hb_rel).2.mp hgt_lo₁
      rw [hα_hi_ev _ hb_sum1, hInnerMkR3] at hlt_hib
      rw [hα_lo_ev _ hb_sum1, hInnerMkR3] at hgt_lob
      have hqb_z : |(B_H b_τ) 2| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact hb_notA ⟨B_H b_τ, ⟨hqb_cube, hqb_rim, hqb_z⟩, hE_BH_b⟩

    
    have hP5b : b_τ ∈ A_open →
        F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧
          |q 2| ≤ 1 / 2 ∧ q 0 ≤ 0} ∨
        F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧
          |q 2| ≤ 1 / 2 ∧ 0 ≤ q 0} := by
      rintro ⟨q₀, ⟨hq₀_cube, hq₀_rim, hq₀_z⟩, hEq₀⟩
      have hb_S : b_τ ∈ S_all := by
        rw [← hEq₀]; exact (hRimSall q₀ hq₀_cube).mpr hq₀_rim
      have hSubS : F_τ ⊆ S_all := hP2 (arrBary planes_t 2 τ) hb_rel hb_S
      obtain ⟨H, hH_mem, hH_all⟩ := hP1 (arrBary planes_t 2 τ) hb_rel ⟨q₀, hq₀_cube, hEq₀⟩
      let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
      obtain ⟨hBH_b_H, hE_BH_b⟩ := hH_all b_τ hb_memF
      have hBH_b_eq : B_H b_τ = q₀ :=
        hInjE (hCellSubCube H hH_mem hBH_b_H) hq₀_cube (hE_BH_b.trans hEq₀.symm)
      obtain ⟨_, _, hBH_funcs⟩ := hScaleCell H hH_mem
      obtain ⟨α_hi, hα_hi_h, hα_hi_ev⟩ :=
        hBH_funcs (BraidClosure.mkR3 0 0 1, (1 / 2 : ℝ))
          (List.mem_append_right _ (by simp [slicePlanes]))
      obtain ⟨α_lo, hα_lo_h, hα_lo_ev⟩ :=
        hBH_funcs (BraidClosure.mkR3 0 0 1, -(1 / 2 : ℝ))
          (List.mem_append_right _ (by simp [slicePlanes]))
      obtain ⟨α_x0, hα_x0_h, hα_x0_ev⟩ :=
        hBH_funcs (BraidClosure.mkR3 1 0 0, (0 : ℝ))
          (List.mem_append_right _ (by simp [slicePlanes]))
      have hb_sum1 : ∑ j : Fin K₁.n, b_τ j = 1 := (hF_simp hb_memF).2.1
      rcases abs_lt.mp hq₀_z with ⟨hq₀_lo, hq₀_hi⟩
      have hle_hib : zhRefEvalLin α_hi b_τ ≤ 0 := by
        rw [hα_hi_ev _ hb_sum1, hBH_b_eq, hInnerMkR3]; linarith
      have hge_lob : 0 ≤ zhRefEvalLin α_lo b_τ := by
        rw [hα_lo_ev _ hb_sum1, hBH_b_eq, hInnerMkR3]; linarith
      have hBaseBounds : ∀ u ∈ arrClosedFace planes_t 2 τ,
          let w := zhStdTetEmbed K₁.n t u
          B_H w ∈ closedCube3 1 ∧
          max (|(B_H w) 0|) (|(B_H w) 1|) = 1 ∧
          |(B_H w) 2| ≤ 1 / 2 ∧
          E_safe (B_H w) = w := by
        intro u hu
        have hw_F : zhStdTetEmbed K₁.n t u ∈ F_τ := ⟨u, hu, rfl⟩
        obtain ⟨hBH_H, hE_BH⟩ := hH_all _ hw_F
        have hq_cube : B_H (zhStdTetEmbed K₁.n t u) ∈ closedCube3 1 :=
          hCellSubCube H hH_mem hBH_H
        have hq_rim :
            max (|(B_H (zhStdTetEmbed K₁.n t u)) 0|)
                (|(B_H (zhStdTetEmbed K₁.n t u)) 1|) = 1 := by
          refine (hRimSall _ hq_cube).mp ?_
          rw [hE_BH]; exact hSubS hw_F
        have hw_sum1 : ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 :=
          (hF_simp hw_F).2.1
        have hhi_u : zhRefEvalLin α_hi (zhStdTetEmbed K₁.n t u) ≤ 0 :=
          ((hSignTransfer t α_hi (hHandleL α_hi hα_hi_h) τ).2
            (arrBary planes_t 2 τ) hb_rel u hu).1 hle_hib
        have hlo_u : 0 ≤ zhRefEvalLin α_lo (zhStdTetEmbed K₁.n t u) :=
          ((hSignTransfer t α_lo (hHandleL α_lo hα_lo_h) τ).2
            (arrBary planes_t 2 τ) hb_rel u hu).2 hge_lob
        rw [hα_hi_ev _ hw_sum1, hInnerMkR3] at hhi_u
        rw [hα_lo_ev _ hw_sum1, hInnerMkR3] at hlo_u
        exact ⟨hq_cube, hq_rim, abs_le.mpr ⟨by linarith, by linarith⟩, hE_BH⟩
      rcases le_total (q₀ 0) 0 with hq₀_le | hq₀_ge
      · left
        have hx0_b : zhRefEvalLin α_x0 b_τ ≤ 0 := by
          rw [hα_x0_ev _ hb_sum1, hBH_b_eq, hInnerMkR3]; linarith
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨hq_cube, hq_rim, hq_z, hE_BH⟩ := hBaseBounds u hu
        have hw_sum1 : ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 :=
          (hF_simp ⟨u, hu, rfl⟩).2.1
        have hx0_u : zhRefEvalLin α_x0 (zhStdTetEmbed K₁.n t u) ≤ 0 :=
          ((hSignTransfer t α_x0 (hHandleL α_x0 hα_x0_h) τ).2
            (arrBary planes_t 2 τ) hb_rel u hu).1 hx0_b
        rw [hα_x0_ev _ hw_sum1, hInnerMkR3] at hx0_u
        exact ⟨B_H (zhStdTetEmbed K₁.n t u), ⟨hq_cube, hq_rim, hq_z, by linarith⟩, hE_BH⟩
      · right
        have hx0_b : 0 ≤ zhRefEvalLin α_x0 b_τ := by
          rw [hα_x0_ev _ hb_sum1, hBH_b_eq, hInnerMkR3]; linarith
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨hq_cube, hq_rim, hq_z, hE_BH⟩ := hBaseBounds u hu
        have hw_sum1 : ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 :=
          (hF_simp ⟨u, hu, rfl⟩).2.1
        have hx0_u : 0 ≤ zhRefEvalLin α_x0 (zhStdTetEmbed K₁.n t u) :=
          ((hSignTransfer t α_x0 (hHandleL α_x0 hα_x0_h) τ).2
            (arrBary planes_t 2 τ) hb_rel u hu).2 hx0_b
        rw [hα_x0_ev _ hw_sum1, hInnerMkR3] at hx0_u
        exact ⟨B_H (zhStdTetEmbed K₁.n t u), ⟨hq_cube, hq_rim, hq_z, by linarith⟩, hE_BH⟩

    
    have hP6 : arrRank planes_t τ = 3 →
        ¬ (F_τ ⊆ S_all) ∧ ¬ (F_τ ⊆ D_neg) ∧ ¬ (F_τ ⊆ D_pos) := by
      intro hRank3
      let u_b := arrBary planes_t 2 τ
      have hOpenRel : IsOpen (arrRelInt planes_t 2 τ) :=
        (hArrRank3Open τ hτ_real hRank3).2.1
      obtain ⟨ρ, hρ_pos, hBallRel⟩ := Metric.isOpen_iff.mp hOpenRel u_b hb_rel
      have hBallFace : Metric.ball u_b ρ ⊆ arrClosedFace planes_t 2 τ :=
        Set.Subset.trans hBallRel hRelSubFace
      have hub_ball : u_b ∈ Metric.ball u_b ρ := Metric.mem_ball_self hρ_pos
      have hNotSall : ¬ (F_τ ⊆ S_all) := by
        intro hSubS
        obtain ⟨j₀, hj₀_tet, hj₀_notX⟩ := Finset.not_subset.mp (hNotSubX01 t ht)
        let δ : ℝ := ρ / 2
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        have hδ_lt : δ < ρ := by dsimp [δ]; linarith
        have hZeroOnBall : ∀ u ∈ Metric.ball u_b ρ, zhStdTetEmbed K₁.n t u j₀ = 0 := by
          intro u hu
          have hw_F : zhStdTetEmbed K₁.n t u ∈ F_τ := ⟨u, hBallFace hu, rfl⟩
          exact (hScaleSall _ (hF_carr hw_F)).mp (hSubS hw_F) j₀ hj₀_notX
        have hMkBall : ∀ d : R3, (d 0) ^ 2 + (d 1) ^ 2 + (d 2) ^ 2 = δ ^ 2 →
            u_b + d ∈ Metric.ball u_b ρ := by
          intro d hd_sq
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          have hnorm_sq : ‖d‖ ^ 2 = ∑ i : Fin 3, ‖d.ofLp i‖ ^ 2 :=
            PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) d
          rw [Fin.sum_univ_three] at hnorm_sq
          have h0 : ‖d.ofLp 0‖ ^ 2 = (d 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
          have h1 : ‖d.ofLp 1‖ ^ 2 = (d 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
          have h2 : ‖d.ofLp 2‖ ^ 2 = (d 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
          have hnn : 0 ≤ ‖d‖ := norm_nonneg d
          nlinarith
        have hb0 := hZeroOnBall u_b hub_ball
        have hc_ub := hEmbedCoords t hCard4 u_b
        dsimp only [zhTetFinset] at hj₀_tet
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj₀_tet
        rcases hj₀_tet with rfl | rfl | rfl | rfl
        · have h1 := hZeroOnBall (u_b + BraidClosure.mkR3 δ 0 0)
            (hMkBall _ (by
              simp only [(hMkR3Coord δ 0 0).1, (hMkR3Coord δ 0 0).2.1, (hMkR3Coord δ 0 0).2.2]
              ring))
          have hc1 := (hEmbedCoords t hCard4 (u_b + BraidClosure.mkR3 δ 0 0)).1
          simp only [PiLp.add_apply, (hMkR3Coord δ 0 0).1, (hMkR3Coord δ 0 0).2.1,
            (hMkR3Coord δ 0 0).2.2] at hc1
          linarith [hc_ub.1]
        · have h1 := hZeroOnBall (u_b + BraidClosure.mkR3 δ 0 0)
            (hMkBall _ (by
              simp only [(hMkR3Coord δ 0 0).1, (hMkR3Coord δ 0 0).2.1, (hMkR3Coord δ 0 0).2.2]
              ring))
          have hc1 := (hEmbedCoords t hCard4 (u_b + BraidClosure.mkR3 δ 0 0)).2.1
          simp only [PiLp.add_apply, (hMkR3Coord δ 0 0).1] at hc1
          linarith [hc_ub.2.1]
        · have h1 := hZeroOnBall (u_b + BraidClosure.mkR3 0 δ 0)
            (hMkBall _ (by
              simp only [(hMkR3Coord 0 δ 0).1, (hMkR3Coord 0 δ 0).2.1, (hMkR3Coord 0 δ 0).2.2]
              ring))
          have hc1 := (hEmbedCoords t hCard4 (u_b + BraidClosure.mkR3 0 δ 0)).2.2.1
          simp only [PiLp.add_apply, (hMkR3Coord 0 δ 0).2.1] at hc1
          linarith [hc_ub.2.2.1]
        · have h1 := hZeroOnBall (u_b + BraidClosure.mkR3 0 0 δ)
            (hMkBall _ (by
              simp only [(hMkR3Coord 0 0 δ).1, (hMkR3Coord 0 0 δ).2.1, (hMkR3Coord 0 0 δ).2.2]
              ring))
          have hc1 := (hEmbedCoords t hCard4 (u_b + BraidClosure.mkR3 0 0 δ)).2.2.2
          simp only [PiLp.add_apply, (hMkR3Coord 0 0 δ).2.2] at hc1
          linarith [hc_ub.2.2.2]
      have hNotLid : ∀ c : ℝ,
          ¬ (F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = c}) := by
        intro c hSubD
        rcases hSubD hb_memF with ⟨q_b, ⟨hqb_cube, _⟩, hEq_b⟩
        obtain ⟨H, hH_mem, hH_all⟩ := hP1 u_b hb_rel ⟨q_b, hqb_cube, hEq_b⟩
        let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
        have hZConst : ∀ u ∈ Metric.ball u_b ρ,
            (B_H (zhStdTetEmbed K₁.n t u)) 2 = c := by
          intro u hu
          have hw_F : zhStdTetEmbed K₁.n t u ∈ F_τ := ⟨u, hBallFace hu, rfl⟩
          obtain ⟨hBH_H, hE_BH⟩ := hH_all _ hw_F
          rcases hSubD hw_F with ⟨q_u, ⟨hqu_cube, hqu_z⟩, hEq_u⟩
          have hBH_eq : B_H (zhStdTetEmbed K₁.n t u) = q_u :=
            hInjE (hCellSubCube H hH_mem hBH_H) hqu_cube (hE_BH.trans hEq_u.symm)
          rw [hBH_eq]; exact hqu_z
        let E_t_lin : R3 →ₗ[ℝ] (Fin K₁.n → ℝ) :=
          { toFun := fun v =>
              (-v 0 - v 1 - v 2) • (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) +
              v 0 • (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
              v 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
              v 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ)
            map_add' := fun x y => by
              ext j
              simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            map_smul' := fun r x => by
              ext j
              simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply]
              ring }
        let E_t : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) :=
          { toFun := zhStdTetEmbed K₁.n t
            linear := E_t_lin
            map_vadd' := fun p v => by
              ext j
              simp only [vadd_eq_add, hEmbedExpand, E_t_lin,
                LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              ring }
        let G : R3 →ᵃ[ℝ] R3 := B_H.comp E_t
        have hStepInBall : ∀ v : R3,
            let s := ρ / (2 * (‖v‖ + 1))
            0 < s ∧ s • v + u_b ∈ Metric.ball u_b ρ := by
          intro v
          let s := ρ / (2 * (‖v‖ + 1))
          have hden : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
          have hs_pos : 0 < s := div_pos hρ_pos hden
          refine ⟨hs_pos, ?_⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_pos)]
          dsimp only [s]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith [norm_nonneg v]
        have hInjGL : Function.Injective G.linear := by
          intro v₁ v₂ hv_eq
          suffices hv0 : v₁ - v₂ = 0 by exact sub_eq_zero.mp hv0
          let v := v₁ - v₂
          have hGL0 : G.linear v = 0 := by
            dsimp only [v]; rw [map_sub, hv_eq, sub_self]
          obtain ⟨hs_pos, hv_ball⟩ := hStepInBall v
          let s := ρ / (2 * (‖v‖ + 1))
          have hGv : G (s • v + u_b) = G u_b := by
            have hvadd : G (s • v + u_b) = G.linear (s • v) + G u_b := by
              simpa only [vadd_eq_add] using G.map_vadd u_b (s • v)
            rw [hvadd, map_smul, hGL0, smul_zero, zero_add]
          have hw₁_F : zhStdTetEmbed K₁.n t (s • v + u_b) ∈ F_τ :=
            ⟨s • v + u_b, hBallFace hv_ball, rfl⟩
          have hE_eq :
              zhStdTetEmbed K₁.n t (s • v + u_b) = zhStdTetEmbed K₁.n t u_b :=
            (((hH_all _ hw₁_F).2).symm.trans (congrArg E_safe hGv)).trans
              (hH_all b_τ hb_memF).2
          have hc1 := hEmbedCoords t hCard4 (s • v + u_b)
          have hc0 := hEmbedCoords t hCard4 u_b
          have heq0 : (s • v + u_b) 0 = u_b 0 := by
            rw [← hc1.2.1, ← hc0.2.1, hE_eq]
          have heq1 : (s • v + u_b) 1 = u_b 1 := by
            rw [← hc1.2.2.1, ← hc0.2.2.1, hE_eq]
          have heq2 : (s • v + u_b) 2 = u_b 2 := by
            rw [← hc1.2.2.2, ← hc0.2.2.2, hE_eq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0 heq1 heq2
          have hv_0 : v 0 = 0 := by nlinarith
          have hv_1 : v 1 = 0 := by nlinarith
          have hv_2 : v 2 = 0 := by nlinarith
          ext i
          fin_cases i
          · exact hv_0
          · exact hv_1
          · exact hv_2
        let eG : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo G.linear hInjGL
        let v₁ : R3 := eG.symm (BraidClosure.mkR3 0 0 1)
        have hGL_v₁ : G.linear v₁ = BraidClosure.mkR3 0 0 1 :=
          eG.apply_symm_apply (BraidClosure.mkR3 0 0 1)
        obtain ⟨hs₁_pos, hv₁_ball⟩ := hStepInBall v₁
        let s₁ := ρ / (2 * (‖v₁‖ + 1))
        have hGv₁ : G (s₁ • v₁ + u_b) = s₁ • BraidClosure.mkR3 0 0 1 + G u_b := by
          have hvadd : G (s₁ • v₁ + u_b) = G.linear (s₁ • v₁) + G u_b := by
            simpa only [vadd_eq_add] using G.map_vadd u_b (s₁ • v₁)
          rw [hvadd, map_smul, hGL_v₁]
        have hz_ub : (G u_b) 2 = c := hZConst u_b hub_ball
        have hz_v₁ : (G (s₁ • v₁ + u_b)) 2 = c := hZConst (s₁ • v₁ + u_b) hv₁_ball
        have hz_step : (G (s₁ • v₁ + u_b)) 2 = s₁ + (G u_b) 2 := by
          rw [hGv₁]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMkR3Coord 0 0 1).2.2]
          ring
        linarith
      exact ⟨hNotSall, hNotLid (-(1 / 2 : ℝ)), hNotLid (1 / 2 : ℝ)⟩

    exact ⟨hP1, hP2, hP3, hP4, ⟨hP5a, hP5b⟩, hP6⟩

  
  have hMaster : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t' ∈ K'.tets →
      (∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1)) →
      ∀ s' : Finset (Fin K'.n), s' ⊆ zhTetFinset t' → s'.Nonempty →
      ∃ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (_ : t ∈ K₁.tets)
        (v_max : Fin K'.n) (_ : v_max ∈ s')
        (τ_max : ArrSign (zhRefTetPlanes M_grid ℒ t).length),
        let planes_t := zhRefTetPlanes M_grid ℒ t
        let F_τ := zhStdTetEmbed K₁.n t '' arrClosedFace planes_t 2 τ_max
        let b_τ := zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_max)
        τ_max ∈ arrRealizable planes_t 2 ∧
        arrBary planes_t 2 τ_max ∈ arrRelInt planes_t 2 τ_max ∧
        arrClosedFace planes_t 2 τ_max ⊆ stdTetSet3 ∧
        ι_ref (Pi.single v_max 1) = b_τ ∧
        ι_ref '' zhSimplexCarrier K'.n s' ⊆ F_τ ∧
        (∀ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) →
          ∃ u_z ∈ arrRelInt planes_t 2 τ_max, ι_ref z = zhStdTetEmbed K₁.n t u_z) ∧
        (s' = zhTetFinset t' → arrRank planes_t τ_max = 3) ∧
        ((∀ u₀ ∈ arrRelInt planes_t 2 τ_max,
            zhStdTetEmbed K₁.n t u₀ ∈ E_safe '' closedCube3 1 →
            ∃ H ∈ cells_E, ∀ w ∈ F_τ,
              fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
              E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w) ∧
         (∀ u₀ ∈ arrRelInt planes_t 2 τ_max,
            zhStdTetEmbed K₁.n t u₀ ∈ S_all → F_τ ⊆ S_all) ∧
         (∀ u₀ ∈ arrRelInt planes_t 2 τ_max,
            zhStdTetEmbed K₁.n t u₀ ∈ D_neg →
            F_τ ⊆ D_neg ∧
            ∃ H ∈ cells_E, ∀ w ∈ F_τ,
              fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
              E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w) ∧
         (∀ u₀ ∈ arrRelInt planes_t 2 τ_max,
            zhStdTetEmbed K₁.n t u₀ ∈ D_pos →
            F_τ ⊆ D_pos ∧
            ∃ H ∈ cells_E, ∀ w ∈ F_τ,
              fc1saCellInvAff E_safe (t_of_cell H) H w ∈ polyCellSet H ∧
              E_safe (fc1saCellInvAff E_safe (t_of_cell H) H w) = w) ∧
         ((b_τ ∈ S_all \ A_open → F_τ ⊆ S_all \ A_open) ∧
          (b_τ ∈ A_open →
            F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧
              |q 2| ≤ 1 / 2 ∧ q 0 ≤ 0} ∨
            F_τ ⊆ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧
              |q 2| ≤ 1 / 2 ∧ 0 ≤ q 0})) ∧
         (arrRank planes_t τ_max = 3 →
            ¬ (F_τ ⊆ S_all) ∧ ¬ (F_τ ⊆ D_neg) ∧ ¬ (F_τ ⊆ D_pos))) := by
    intro t' ht' hex s' hs'_sub hs'_ne
    obtain ⟨_, t, ht_mem, hGrid_t, emb_t, hInjEmb, hPosEmb, s_loc, hs_loc, ht'_eq⟩ :=
      hIso1 t' ht' hex
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    let K_t := zhRefTetComb M_grid ℒ t
    have hArrSpec := hArr planes_t 2 (2 * M_grid) hGrid_t
    rcases id hArrSpec with
      ⟨hArrRefl, hArrTrans, _, _, _, hArrSubIff, hArrConv, _, _, hArrBaryCl,
       _, _, _, _, _, _, _, _, _, _, hArrComb⟩
    have hCh_ne : ch_t.Nonempty := by
      dsimp only [K_t, zhRefTetComb, arrBuildCombMan3] at hs_loc
      rcases List.mem_map.mp hs_loc with ⟨⟨F₀, hF₀⟩, _, _⟩
      dsimp only [arrFlags] at hF₀
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hF₀
      exact ⟨F₀.2.2.2, hF₀.2.2.2.2.1⟩
    have hCh_valid : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 := by
      intro τ hτ
      dsimp only [ch_t, zhRefTetChambers] at hτ
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hτ
      exact ⟨hτ.1, hτ.2.1⟩
    rcases hArrComb ch_t hCh_ne hCh_valid with
      ⟨_, _, _, hPosVO, _, _, _, _, _, _, _, _, hTetsFlag, _⟩
    have hs_loc_map : tetFinset s_loc ∈ K_t.tets.map tetFinset :=
      List.mem_map_of_mem hs_loc
    obtain ⟨_, F, hF_mem, hImgVO⟩ := (hTetsFlag (tetFinset s_loc)).mp hs_loc_map
    dsimp only [arrFlags] at hF_mem
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hF_mem
    obtain ⟨_, hF1_real, hF2_real, hF3_real, hF4_ch, hR0, hR1, hR2, hR3,
      hLe01, hLe12, hLe23⟩ := hF_mem
    have hF4_filt : F.2.2.2 ∈ arrRealizable planes_t 2 ∧
        (arrRank planes_t F.2.2.2 = 3 ∧ arrBary planes_t 2 F.2.2.2 ∈ stdTetSet3) := by
      dsimp only [ch_t, zhRefTetChambers] at hF4_ch
      rwa [@Finset.mem_filter _ _ (Classical.decPred _)] at hF4_ch
    have hF4_real : F.2.2.2 ∈ arrRealizable planes_t 2 := hF4_filt.1
    have hF4_bary_std : arrBary planes_t 2 F.2.2.2 ∈ stdTetSet3 := hF4_filt.2.2
    have hF4_FaceStd : arrClosedFace planes_t 2 F.2.2.2 ⊆ stdTetSet3 := by
      intro u hu
      have hCard4 := hCard4_K₁ t ht_mem
      have hb_rel4 : arrBary planes_t 2 F.2.2.2 ∈ arrRelInt planes_t 2 F.2.2.2 :=
        (hArrBaryCl F.2.2.2 hF4_real).2.2.1
      have hc_b := hEmbedCoords t hCard4 (arrBary planes_t 2 F.2.2.2)
      have hc_u := hEmbedCoords t hCard4 u
      rcases hF4_bary_std with ⟨hb0, hb1, hb2, hbsum⟩
      have h0_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.1 :=
        (hCoordTransfer t F.2.2.2 _ hb_rel4 u hu t.1).1 (by rw [hc_b.1]; linarith)
      have h1_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.2.1 :=
        (hCoordTransfer t F.2.2.2 _ hb_rel4 u hu t.2.1).1 (by rw [hc_b.2.1]; linarith)
      have h2_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.2.2.1 :=
        (hCoordTransfer t F.2.2.2 _ hb_rel4 u hu t.2.2.1).1 (by rw [hc_b.2.2.1]; linarith)
      have h3_nn : 0 ≤ zhStdTetEmbed K₁.n t u t.2.2.2 :=
        (hCoordTransfer t F.2.2.2 _ hb_rel4 u hu t.2.2.2).1 (by rw [hc_b.2.2.2]; linarith)
      rw [hc_u.1] at h0_nn
      rw [hc_u.2.1] at h1_nn
      rw [hc_u.2.2.1] at h2_nn
      rw [hc_u.2.2.2] at h3_nn
      exact ⟨h1_nn, h2_nn, h3_nn, by linarith⟩
    have hFlagChain : ∀ σ₁ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)),
        σ₁ ∈ arrRealizable planes_t 2 ∧
        arrSignLe σ₁ F.2.2.2 ∧
        ∀ σ₂ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)),
          arrRank planes_t σ₁ ≤ arrRank planes_t σ₂ → arrSignLe σ₁ σ₂ := by
      intro σ₁ hσ₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ₁
      have hLe02 : arrSignLe F.1 F.2.2.1 := hArrTrans F.1 F.2.1 F.2.2.1 hLe01 hLe12
      have hLe03 : arrSignLe F.1 F.2.2.2 := hArrTrans F.1 F.2.2.1 F.2.2.2 hLe02 hLe23
      have hLe13 : arrSignLe F.2.1 F.2.2.2 := hArrTrans F.2.1 F.2.2.1 F.2.2.2 hLe12 hLe23
      rcases hσ₁ with rfl | rfl | rfl | rfl
      · refine ⟨hF1_real, hLe03, ?_⟩
        intro σ₂ hσ₂ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ₂
        rcases hσ₂ with rfl | rfl | rfl | rfl
        · exact hArrRefl _
        · exact hLe01
        · exact hLe02
        · exact hLe03
      · refine ⟨hF2_real, hLe13, ?_⟩
        intro σ₂ hσ₂ hrk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ₂
        rcases hσ₂ with rfl | rfl | rfl | rfl
        · omega
        · exact hArrRefl _
        · exact hLe12
        · exact hLe13
      · refine ⟨hF3_real, hLe23, ?_⟩
        intro σ₂ hσ₂ hrk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ₂
        rcases hσ₂ with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact hArrRefl _
        · exact hLe23
      · refine ⟨hF4_real, hArrRefl _, ?_⟩
        intro σ₂ hσ₂ hrk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ₂
        rcases hσ₂ with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · exact hArrRefl _
    have ht'_finset : zhTetFinset t' = (tetFinset s_loc).image emb_t := by
      rw [ht'_eq]
      ext x
      simp [zhTetFinset, tetFinset, zhRefMapTet4]
    let s_loc_set : Finset (Fin K_t.n) := (tetFinset s_loc).filter (fun u => emb_t u ∈ s')
    have hs_loc_img : s_loc_set.image emb_t = s' := by
      ext v
      simp only [s_loc_set, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hv
        have hv_tet : v ∈ (tetFinset s_loc).image emb_t := by
          rw [← ht'_finset]; exact hs'_sub hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv_tet
        exact ⟨u, ⟨hu, hv⟩, rfl⟩
    have hs_loc_ne : s_loc_set.Nonempty := by
      rcases hs'_ne with ⟨v₀, hv₀⟩
      rw [← hs_loc_img] at hv₀
      obtain ⟨u₀, hu₀, _⟩ := Finset.mem_image.mp hv₀
      exact ⟨u₀, hu₀⟩
    obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
      s_loc_set.exists_max_image (fun u => arrRank planes_t (arrVertOf planes_t 2 ch_t u)) hs_loc_ne
    let v_max : Fin K'.n := emb_t u_max
    let τ_max : ArrSign planes_t.length := arrVertOf planes_t 2 ch_t u_max
    have hv_max_s' : v_max ∈ s' := (Finset.mem_filter.mp hu_max_mem).2
    have hσ_mem_F : ∀ u ∈ s_loc_set,
        arrVertOf planes_t 2 ch_t u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
      intro u hu
      rw [← hImgVO]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hu).1
    have hτ_max_F := hσ_mem_F u_max hu_max_mem
    obtain ⟨hτ_max_real, hτ_max_le3, _⟩ := hFlagChain τ_max hτ_max_F
    have hσ_le_max : ∀ u ∈ s_loc_set,
        arrSignLe (arrVertOf planes_t 2 ch_t u) τ_max := by
      intro u hu
      exact (hFlagChain _ (hσ_mem_F u hu)).2.2 τ_max hτ_max_F (hu_max_ge u hu)
    have hσ_bary_in_max : ∀ u ∈ s_loc_set,
        arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈
          arrClosedFace planes_t 2 τ_max := by
      intro u hu
      let σ_u := arrVertOf planes_t 2 ch_t u
      have hσ_real : σ_u ∈ arrRealizable planes_t 2 := (hFlagChain σ_u (hσ_mem_F u hu)).1
      have hb_rel_u : arrBary planes_t 2 σ_u ∈ arrRelInt planes_t 2 σ_u :=
        (hArrBaryCl σ_u hσ_real).2.2.1
      have hb_cl_u : arrBary planes_t 2 σ_u ∈ arrClosedFace planes_t 2 σ_u := by
        rw [(hArrBaryCl σ_u hσ_real).2.2.2]; exact subset_closure hb_rel_u
      exact (hArrSubIff σ_u hσ_real τ_max hτ_max_real).mpr (hσ_le_max u hu) hb_cl_u
    have hb_max_rel : arrBary planes_t 2 τ_max ∈ arrRelInt planes_t 2 τ_max :=
      (hArrBaryCl τ_max hτ_max_real).2.2.1
    have hFaceMaxStd : arrClosedFace planes_t 2 τ_max ⊆ stdTetSet3 :=
      Set.Subset.trans
        ((hArrSubIff τ_max hτ_max_real F.2.2.2 hF4_real).mpr hτ_max_le3) hF4_FaceStd
    have hv_max_pos :
        ι_ref (Pi.single v_max 1) = zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_max) :=
      (hPosEmb u_max).trans (congrArg (zhStdTetEmbed K₁.n t) (hPosVO u_max).2)
    have hConvMax : Convex ℝ (arrClosedFace planes_t 2 τ_max) :=
      (hArrConv τ_max hτ_max_real).2.2.1
    have hDecompZ : ∀ z ∈ zhSimplexCarrier K'.n s',
        (∑ u ∈ s_loc_set, z (emb_t u) = 1) ∧
        ι_ref z = zhStdTetEmbed K₁.n t
          (∑ u ∈ s_loc_set, z (emb_t u) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)) := by
      intro z hz
      obtain ⟨hsum_s', hz_eq⟩ := hSimpSumEq hz
      have hsum_loc : ∑ u ∈ s_loc_set, z (emb_t u) = 1 := by
        rw [← hsum_s', ← hs_loc_img]
        exact (Finset.sum_image (fun a _ b _ hab => hInjEmb hab)).symm
      refine ⟨hsum_loc, ?_⟩
      have h1 : ι_ref z = ∑ v ∈ s', z v • ι_ref (Pi.single v 1) := by
        conv_lhs => rw [hz_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun v _ => map_smul ι_ref (z v) _)
      rw [h1, ← hs_loc_img, Finset.sum_image (fun a _ b _ hab => hInjEmb hab)]
      have h2 : (∑ u ∈ s_loc_set, z (emb_t u) • ι_ref (Pi.single (emb_t u) 1)) =
          ∑ u ∈ s_loc_set,
            z (emb_t u) • zhStdTetEmbed K₁.n t (arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)) :=
        Finset.sum_congr rfl (fun u _ => congrArg (z (emb_t u) • ·)
          ((hPosEmb u).trans (congrArg (zhStdTetEmbed K₁.n t) (hPosVO u).2)))
      rw [h2, hEmbedComb t s_loc_set (fun u => z (emb_t u)) _ hsum_loc]
    have hSimplexImg :
        ι_ref '' zhSimplexCarrier K'.n s' ⊆
          zhStdTetEmbed K₁.n t '' arrClosedFace planes_t 2 τ_max := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hsum_loc, hiz_eq⟩ := hDecompZ z hz
      refine ⟨∑ u ∈ s_loc_set,
        z (emb_t u) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u), ?_, hiz_eq.symm⟩
      exact hConvMax.sum_mem (fun u _ => hz.1 (emb_t u)) hsum_loc hσ_bary_in_max
    have hPosRelInt : ∀ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) →
        ∃ u_z ∈ arrRelInt planes_t 2 τ_max, ι_ref z = zhStdTetEmbed K₁.n t u_z := by
      intro z hz hz_pos
      obtain ⟨hsum_loc, hiz_eq⟩ := hDecompZ z hz
      let u_z := ∑ u ∈ s_loc_set,
        z (emb_t u) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)
      refine ⟨u_z, ?_, hiz_eq⟩
      let lam : ℝ := z (emb_t u_max)
      have hlam_pos : 0 < lam := hz_pos v_max hv_max_s'
      have hsplit_sum :
          lam + ∑ u ∈ s_loc_set.erase u_max, z (emb_t u) = 1 := by
        simpa only [lam] using
          (Finset.add_sum_erase s_loc_set (fun u => z (emb_t u)) hu_max_mem).trans hsum_loc
      have hsplit_vec :
          u_z = lam • arrBary planes_t 2 τ_max +
            ∑ u ∈ s_loc_set.erase u_max,
              z (emb_t u) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) := by
        dsimp only [u_z, lam, τ_max]
        exact (Finset.add_sum_erase s_loc_set
          (fun u => z (emb_t u) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u))
          hu_max_mem).symm
      by_cases hrem : (s_loc_set.erase u_max).Nonempty
      · have hrem_pos : 0 < ∑ u ∈ s_loc_set.erase u_max, z (emb_t u) :=
          Finset.sum_pos
            (fun u hu => hz_pos (emb_t u) (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2)
            hrem
        have h1lam_eq : ∑ u ∈ s_loc_set.erase u_max, z (emb_t u) = 1 - lam := by linarith
        have h1lam_pos : 0 < 1 - lam := by linarith
        have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
        have hlam_le : lam ≤ 1 := by linarith
        let x₁ : R3 := ∑ u ∈ s_loc_set.erase u_max,
          (z (emb_t u) / (1 - lam)) • arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u)
        have hx₁_mem : x₁ ∈ arrClosedFace planes_t 2 τ_max := by
          refine hConvMax.sum_mem ?_ ?_ ?_
          · intro u _
            exact div_nonneg (hz.1 (emb_t u)) (le_of_lt h1lam_pos)
          · rw [← Finset.sum_div, h1lam_eq, div_self h1lam_ne]
          · intro u hu
            exact hσ_bary_in_max u (Finset.mem_erase.mp hu).2
        have huz_seg : u_z = (1 - lam) • x₁ + lam • arrBary planes_t 2 τ_max := by
          rw [hsplit_vec, add_comm]
          congr 1
          dsimp only [x₁]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [smul_smul, mul_div_cancel₀ _ h1lam_ne]
        rw [huz_seg]
        exact hHalfSeg planes_t τ_max hx₁_mem hb_max_rel hlam_pos hlam_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hrem
        rw [hrem, Finset.sum_empty, add_zero] at hsplit_sum hsplit_vec
        rw [hsplit_vec, hsplit_sum, one_smul]
        exact hb_max_rel
    have hFullRank : s' = zhTetFinset t' → arrRank planes_t τ_max = 3 := by
      intro hs'_eq
      have hF4_mem4 : F.2.2.2 ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by simp
      obtain ⟨u₃, hu₃_tet, hu₃_eq⟩ := Finset.mem_image.mp (hImgVO.symm ▸ hF4_mem4)
      let u₃' : Fin K_t.n := u₃
      have hu₃'_tet : u₃' ∈ tetFinset s_loc := hu₃_tet
      have hemb_mem : emb_t u₃' ∈ s_loc_set.image emb_t := by
        rw [hs_loc_img, hs'_eq, ht'_finset]
        exact Finset.mem_image_of_mem emb_t hu₃'_tet
      obtain ⟨u₄, hu₄_s, hu₄_eq⟩ := Finset.mem_image.mp hemb_mem
      have hu₄_u₃ : u₄ = u₃' := hInjEmb hu₄_eq
      have hge3 : 3 ≤ arrRank planes_t τ_max := by
        have hle := hu_max_ge u₄ hu₄_s
        have hvo_eq : arrVertOf planes_t 2 ch_t u₄ = F.2.2.2 :=
          (congrArg (arrVertOf planes_t 2 ch_t) hu₄_u₃).trans hu₃_eq
        rw [hvo_eq, hR3] at hle
        exact hle
      have hle3 : arrRank planes_t τ_max ≤ 3 := (hArrConv τ_max hτ_max_real).1
      omega
    exact ⟨t, ht_mem, v_max, hv_max_s', τ_max, hτ_max_real, hb_max_rel, hFaceMaxStd,
      hv_max_pos, hSimplexImg, hPosRelInt, hFullRank,
      hFaceCrux t ht_mem hGrid_t τ_max hτ_max_real hFaceMaxStd⟩

  
  have hSurfTriIff : ∀ (X : Finset (Fin K'.n)) (f' : Finset (Fin K'.n)),
      f' ∈ fc1SurfTris K' X ↔
        f' ⊆ X ∧ f'.card = 3 ∧ ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' := by
    intro X f'
    unfold fc1SurfTris
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_iff]
    tauto

  
  have hCF9 : ∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty → s' ⊆ X₀_ref →
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all := by
    intro t' ht' s' hs'_sub hs'_ne hs'_X
    rcases hs'_ne with ⟨x', hx'_s⟩
    have hne_inter : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
      ⟨x', Finset.mem_inter.mpr ⟨hs'_sub hx'_s, Finset.mem_union_left _ (hs'_X hx'_s)⟩⟩
    obtain ⟨t, _, v_max, hv_max_s, τ_max, _, hb_rel, _, hv_pos, hSimpImg, _, _, hP⟩ :=
      hMaster t' ht' (hIso2 t' ht' hne_inter).1 s' hs'_sub ⟨x', hx'_s⟩
    have hb_S : zhStdTetEmbed K₁.n t (arrBary _ 2 τ_max) ∈ S_all := by
      rw [← hv_pos]
      exact (Finset.mem_filter.mp (hs'_X hv_max_s)).2
    exact Set.Subset.trans hSimpImg (hP.2.1 _ hb_rel hb_S)

  have hCF10 : ∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty → s' ⊆ X₀' →
      (ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all \ A_open ∨
       ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg ∨
       ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos) := by
    intro t' ht' s' hs'_sub hs'_ne hs'_X
    rcases hs'_ne with ⟨x', hx'_s⟩
    have hne_inter : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
      ⟨x', Finset.mem_inter.mpr ⟨hs'_sub hx'_s, Finset.mem_union_right _ (hs'_X hx'_s)⟩⟩
    obtain ⟨t, _, v_max, hv_max_s, τ_max, _, hb_rel, _, hv_pos, hSimpImg, _, _, hP⟩ :=
      hMaster t' ht' (hIso2 t' ht' hne_inter).1 s' hs'_sub ⟨x', hx'_s⟩
    have hv_prime := (Finset.mem_filter.mp (hs'_X hv_max_s)).2
    dsimp only at hv_prime
    rw [hv_pos] at hv_prime
    rcases hv_prime with hSA | ⟨q, ⟨hq_cube, hq_neg | hq_pos⟩, hq_eq⟩
    · exact Or.inl (Set.Subset.trans hSimpImg (hP.2.2.2.2.1.1 hSA))
    · exact Or.inr (Or.inl (Set.Subset.trans hSimpImg
        (hP.2.2.1 _ hb_rel ⟨q, ⟨hq_cube, hq_neg⟩, hq_eq⟩).1))
    · exact Or.inr (Or.inr (Set.Subset.trans hSimpImg
        (hP.2.2.2.1 _ hb_rel ⟨q, ⟨hq_cube, hq_pos⟩, hq_eq⟩).1))

  have hCF6 : ∀ f' : Finset (Fin K'.n),
      f' ∈ fc1SurfTris K' X₀' ↔
        (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
         (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
          ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
          ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos)) := by
    intro f'
    rw [hSurfTriIff]
    constructor
    · rintro ⟨hf'_X, hf'_card, ⟨t', ht', hf'_sub⟩⟩
      have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨hf'_card, ⟨t', ht', hf'_sub⟩, hCF10 t' ht' f' hf'_sub hf'_ne hf'_X⟩
    · rintro ⟨hf'_card, hex_t, hTri⟩
      refine ⟨?_, hf'_card, hex_t⟩
      intro v hv
      have hv_img : ι_ref (Pi.single v 1) ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
        ⟨Pi.single v 1, hSingleMemSimp hv, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rcases hTri with hSA | hDn | hDp
      · exact Or.inl (hSA hv_img)
      · rcases hDn hv_img with ⟨q, ⟨hq_cube, hq_z⟩, hq_eq⟩
        exact Or.inr ⟨q, ⟨hq_cube, Or.inl hq_z⟩, hq_eq⟩
      · rcases hDp hv_img with ⟨q, ⟨hq_cube, hq_z⟩, hq_eq⟩
        exact Or.inr ⟨q, ⟨hq_cube, Or.inr hq_z⟩, hq_eq⟩

  refine ⟨?_, ?_, ?_, ?_, ?_, hCF6, ?_, ?_, hCF9, hCF10, ?_, ?_, ?_, ?_⟩
  
  · intro t' ht' hSub
    have ht1_mem : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
    have hne : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
      ⟨t'.1, Finset.mem_inter.mpr ⟨ht1_mem, Finset.mem_union_right _ (hSub ht1_mem)⟩⟩
    obtain ⟨t, _, v_max, hv_max, τ_max, _, hb_rel, _, hv_pos, _, _, hFull, hP⟩ :=
      hMaster t' ht' (hIso2 t' ht' hne).1 (zhTetFinset t') Finset.Subset.rfl ⟨t'.1, ht1_mem⟩
    obtain ⟨hNotS, hNotDn, hNotDp⟩ := hP.2.2.2.2.2 (hFull rfl)
    have hv_prime := (Finset.mem_filter.mp (hSub hv_max)).2
    dsimp only at hv_prime
    rw [hv_pos] at hv_prime
    rcases hv_prime with ⟨hb_S, _⟩ | ⟨q, ⟨hq_cube, hq_neg | hq_pos⟩, hq_eq⟩
    · exact hNotS (hP.2.1 _ hb_rel hb_S)
    · exact hNotDn (hP.2.2.1 _ hb_rel ⟨q, ⟨hq_cube, hq_neg⟩, hq_eq⟩).1
    · exact hNotDp (hP.2.2.2.1 _ hb_rel ⟨q, ⟨hq_cube, hq_pos⟩, hq_eq⟩).1
  
  · intro t' ht' hSub
    have ht1_mem : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
    have hne : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
      ⟨t'.1, Finset.mem_inter.mpr ⟨ht1_mem, Finset.mem_union_left _ (hSub ht1_mem)⟩⟩
    obtain ⟨t, _, v_max, hv_max, τ_max, _, hb_rel, _, hv_pos, _, _, hFull, hP⟩ :=
      hMaster t' ht' (hIso2 t' ht' hne).1 (zhTetFinset t') Finset.Subset.rfl ⟨t'.1, ht1_mem⟩
    obtain ⟨hNotS, _, _⟩ := hP.2.2.2.2.2 (hFull rfl)
    have hb_S : zhStdTetEmbed K₁.n t (arrBary _ 2 τ_max) ∈ S_all := by
      rw [← hv_pos]
      exact (Finset.mem_filter.mp (hSub hv_max)).2
    exact hNotS (hP.2.1 _ hb_rel hb_S)
  
  · intro t' ht' ⟨x', hx'⟩
    obtain ⟨hx'_tet, hx'_X⟩ := Finset.mem_inter.mp hx'
    have hne : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
      ⟨x', Finset.mem_inter.mpr ⟨hx'_tet, Finset.mem_union_right _ hx'_X⟩⟩
    exact (hIso2 t' ht' hne).2
  
  · intro t' ht' hne
    exact (hIso1 t' ht' (hIso2 t' ht' hne).1).1
  
  · intro f'
    rw [hSurfTriIff]
    constructor
    · rintro ⟨hf'_X, hf'_card, ⟨t', ht', hf'_sub⟩⟩
      have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨hf'_card, ⟨t', ht', hf'_sub⟩, hCF9 t' ht' f' hf'_sub hf'_ne hf'_X⟩
    · rintro ⟨hf'_card, hex_t, hSubS⟩
      refine ⟨?_, hf'_card, hex_t⟩
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      exact hSubS ⟨Pi.single v 1, hSingleMemSimp hv, rfl⟩
  
  · intro e' he'
    obtain ⟨_, _, f', hf'_mem, he'_sub⟩ := Finset.mem_filter.mp he'
    have hSubImg : ι_ref '' zhSimplexCarrier K'.n e' ⊆ ι_ref '' zhSimplexCarrier K'.n f' :=
      Set.image_mono (hSimpMono he'_sub)
    rcases ((hCF6 f').mp hf'_mem).2.2 with hSA | hDn | hDp
    · exact Or.inl (Set.Subset.trans hSubImg hSA)
    · exact Or.inr (Or.inl (Set.Subset.trans hSubImg hDn))
    · exact Or.inr (Or.inr (Set.Subset.trans hSubImg hDp))
  
  · intro f' hf'
    obtain ⟨hf'_X, hf'_card, t', ht', hf'_sub⟩ := (hSurfTriIff X₀_ref f').mp hf'
    have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
    rcases hf'_ne with ⟨x', hx'_f⟩
    have hne : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
      ⟨x', Finset.mem_inter.mpr ⟨hf'_sub hx'_f, Finset.mem_union_left _ (hf'_X hx'_f)⟩⟩
    obtain ⟨t, _, v_max, hv_max_f, τ_max, _, _, _, hv_pos, hSimpImg, _, _, hP⟩ :=
      hMaster t' ht' (hIso2 t' ht' hne).1 f' hf'_sub ⟨x', hx'_f⟩
    have hb_S : zhStdTetEmbed K₁.n t (arrBary _ 2 τ_max) ∈ S_all := by
      rw [← hv_pos]
      exact (Finset.mem_filter.mp (hf'_X hv_max_f)).2
    by_cases hb_A : zhStdTetEmbed K₁.n t (arrBary _ 2 τ_max) ∈ A_open
    · rcases hP.2.2.2.2.1.2 hb_A with hLeft | hRight
      · exact Or.inr (Or.inl (Set.Subset.trans hSimpImg hLeft))
      · exact Or.inr (Or.inr (Set.Subset.trans hSimpImg hRight))
    · exact Or.inl (Set.Subset.trans hSimpImg (hP.2.2.2.2.1.1 ⟨hb_S, hb_A⟩))
  
  · intro t' ht' s' hs'_sub hs'_ne ⟨z, hz_s, hz_pos, hiz_S⟩
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1) :=
      ⟨z, hSimpMono hs'_sub hz_s, Or.inl hiz_S⟩
    obtain ⟨t, _, _, _, τ_max, _, _, _, _, hSimpImg, hPosRel, _, hP⟩ :=
      hMaster t' ht' hex s' hs'_sub hs'_ne
    obtain ⟨u_z, huz_rel, huz_eq⟩ := hPosRel z hz_s hz_pos
    have hF_S : zhStdTetEmbed K₁.n t '' arrClosedFace _ 2 τ_max ⊆ S_all :=
      hP.2.1 u_z huz_rel (huz_eq ▸ hiz_S)
    have hImgS : ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all :=
      Set.Subset.trans hSimpImg hF_S
    refine ⟨?_, hImgS⟩
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hImgS ⟨Pi.single v 1, hSingleMemSimp hv, rfl⟩⟩
  
  · intro t' ht' s' hs'_sub hs'_ne ⟨z, hz_s, hz_pos, hiz_Dn⟩
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1) := by
      rcases hiz_Dn with ⟨q, ⟨hq_cube, hq_z⟩, hq_eq⟩
      exact ⟨z, hSimpMono hs'_sub hz_s, Or.inr ⟨q, hq_cube, hq_eq⟩⟩
    obtain ⟨t, _, _, _, τ_max, _, _, _, _, hSimpImg, hPosRel, _, hP⟩ :=
      hMaster t' ht' hex s' hs'_sub hs'_ne
    obtain ⟨u_z, huz_rel, huz_eq⟩ := hPosRel z hz_s hz_pos
    obtain ⟨hF_Dn, H, hH_mem, hH_all⟩ := hP.2.2.1 u_z huz_rel (huz_eq ▸ hiz_Dn)
    have hImgDn : ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg :=
      Set.Subset.trans hSimpImg hF_Dn
    refine ⟨?_, hImgDn, H, hH_mem, fun z' hz' => hH_all (ι_ref z') (hSimpImg ⟨z', hz', rfl⟩)⟩
    intro v hv
    rcases hImgDn ⟨Pi.single v 1, hSingleMemSimp hv, rfl⟩ with ⟨q, ⟨hq_cube, hq_z⟩, hq_eq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨q, ⟨hq_cube, Or.inl hq_z⟩, hq_eq⟩⟩
  
  · intro t' ht' s' hs'_sub hs'_ne ⟨z, hz_s, hz_pos, hiz_Dp⟩
    have hex : ∃ z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z₀ ∈ S_all ∪ (E_safe '' closedCube3 1) := by
      rcases hiz_Dp with ⟨q, ⟨hq_cube, hq_z⟩, hq_eq⟩
      exact ⟨z, hSimpMono hs'_sub hz_s, Or.inr ⟨q, hq_cube, hq_eq⟩⟩
    obtain ⟨t, _, _, _, τ_max, _, _, _, _, hSimpImg, hPosRel, _, hP⟩ :=
      hMaster t' ht' hex s' hs'_sub hs'_ne
    obtain ⟨u_z, huz_rel, huz_eq⟩ := hPosRel z hz_s hz_pos
    obtain ⟨hF_Dp, H, hH_mem, hH_all⟩ := hP.2.2.2.1 u_z huz_rel (huz_eq ▸ hiz_Dp)
    have hImgDp : ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos :=
      Set.Subset.trans hSimpImg hF_Dp
    refine ⟨?_, hImgDp, H, hH_mem, fun z' hz' => hH_all (ι_ref z') (hSimpImg ⟨z', hz', rfl⟩)⟩
    intro v hv
    rcases hImgDp ⟨Pi.single v 1, hSingleMemSimp hv, rfl⟩ with ⟨q, ⟨hq_cube, hq_z⟩, hq_eq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨q, ⟨hq_cube, Or.inr hq_z⟩, hq_eq⟩⟩
  
  · intro t' ht' s' hs'_sub hs'_ne hne hSubCube
    obtain ⟨t, _, v_max, hv_max_s, τ_max, _, hb_rel, _, hv_pos, hSimpImg, _, _, hP⟩ :=
      hMaster t' ht' (hIso2 t' ht' hne).1 s' hs'_sub hs'_ne
    have hb_inCube : zhStdTetEmbed K₁.n t (arrBary _ 2 τ_max) ∈ E_safe '' closedCube3 1 := by
      rw [← hv_pos]
      exact hSubCube ⟨Pi.single v_max 1, hSingleMemSimp hv_max_s, rfl⟩
    obtain ⟨H, hH_mem, hH_all⟩ := hP.1 _ hb_rel hb_inCube
    exact ⟨H, hH_mem, fun z hz => hH_all (ι_ref z) (hSimpImg ⟨z, hz, rfl⟩)⟩


theorem fc1sacf_carrier_surj_and_fullness : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
        E_safe cells_E t_of_cell δ_surg →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SACFClosedFaceSimplexSpec W₁₁ t₀ K₁ X₀₁ E_safe cells_E t_of_cell
        δ_surg K' ι_K' ι_ref →
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
      let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
      let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
      let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
      let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
      ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀_ref) = S_all ∧
      ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀') = (S_all \ A_open) ∪ D_neg ∪ D_pos ∧
      surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
        (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X₀')) ∧
      surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
        (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref)) :=
by
  classical
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
    _hState hSafe _hScale hArrRef hCF
    S_all A_open D_neg D_pos X₀_ref X₀'
  have hManK' : IsFC1CombMan3 K' := hArrRef.1.1
  have hCard4' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := hManK'.2.2.1
  have hVertInTet' : ∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ zhTetFinset t' := hManK'.2.2.2.1
  have hInj_ref : Set.InjOn ι_ref K'.carrier := hArrRef.2.2.2.2.2.1
  have hSurj_carr : ι_ref '' K'.carrier = K₁.carrier := hArrRef.2.2.2.2.2.2.1
  rcases hSafe with ⟨_, _, _, _, _, _, hContE, hInjE, hSubE_bdry, _, hPartE, _⟩
  have hSubE : E_safe '' closedCube3 1 ⊆ K₁.carrier := hSubE_bdry.trans Set.diff_subset
  rcases hCF with ⟨hNo4_post, hNo4_ref, _, _, hTri_ref, hTri_post, _, hRef_split,
    hSimp_ref, hSimp_post, hRel_Sall, hRel_Dneg, hRel_Dpos, _⟩

  have hAvoid2D : ∀ (lines : List ((ℝ × ℝ) × (ℝ × ℝ))) (p₁ : ℝ × ℝ) (r : ℝ),
      0 < r →
      ∃ p' : ℝ × ℝ,
        |p'.1 - p₁.1| < r ∧
        |p'.2 - p₁.2| < r ∧
        ∀ ab ∈ lines, ∀ t : ℝ, p' ≠ (1 - t) • ab.1 + t • ab.2 := by
    intro lines p₁ r hr
    let slopeFn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ab => |(ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1)|
    let M_sl : ℝ := 1 + (lines.map slopeFn).sum
    let d : ℝ × ℝ := (1, M_sl)
    have hSlope_nn : ∀ x ∈ lines.map slopeFn, (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨ab, _, rfl⟩
      exact abs_nonneg _
    have hSum_nn : 0 ≤ (lines.map slopeFn).sum := List.sum_nonneg hSlope_nn
    have hM_ge1 : 1 ≤ M_sl := by
      dsimp only [M_sl]
      linarith only [hSum_nn]
    have hDet_ne : ∀ ab ∈ lines, ab.2 ≠ ab.1 → det2D d (ab.2 - ab.1) ≠ 0 := by
      intro ab hab hne hdet
      have hdet' : (ab.2.2 - ab.1.2) - M_sl * (ab.2.1 - ab.1.1) = 0 := by
        dsimp only [det2D, d] at hdet
        simp only [Prod.fst_sub, Prod.snd_sub] at hdet
        linarith only [hdet]
      by_cases hx : ab.2.1 = ab.1.1
      · rw [hx, sub_self, mul_zero, sub_zero] at hdet'
        exact hne (Prod.ext hx (sub_eq_zero.mp hdet'))
      · have hdx : ab.2.1 - ab.1.1 ≠ 0 := sub_ne_zero.mpr hx
        have hM_eq : M_sl = (ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1) := by
          field_simp [hdx]
          linarith only [hdet']
        have hle_abs : (ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1) ≤ slopeFn ab := le_abs_self _
        have hle_sum : slopeFn ab ≤ (lines.map slopeFn).sum :=
          List.single_le_sum hSlope_nn (slopeFn ab) (List.mem_map.mpr ⟨ab, hab, rfl⟩)
        have hM_def : M_sl = 1 + (lines.map slopeFn).sum := rfl
        linarith only [hM_eq, hle_abs, hle_sum, hM_def]
    let s_root : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ab =>
      if ab.2 = ab.1 then ab.1.1 - p₁.1
      else -det2D (p₁ - ab.1) (ab.2 - ab.1) / det2D d (ab.2 - ab.1)
    have hs_hit : ∀ ab ∈ lines, ∀ s t : ℝ,
        (p₁.1 + s, p₁.2 + s * M_sl) = (1 - t) • ab.1 + t • ab.2 → s = s_root ab := by
      intro ab hab s t hEq
      have h1 : p₁.1 + s = (1 - t) * ab.1.1 + t * ab.2.1 := congrArg Prod.fst hEq
      have h2 : p₁.2 + s * M_sl = (1 - t) * ab.1.2 + t * ab.2.2 := congrArg Prod.snd hEq
      by_cases hba : ab.2 = ab.1
      · dsimp only [s_root]
        rw [if_pos hba]
        have hx : ab.2.1 = ab.1.1 := congrArg Prod.fst hba
        rw [hx] at h1
        linarith only [h1]
      · dsimp only [s_root]
        rw [if_neg hba]
        have hne : det2D d (ab.2 - ab.1) ≠ 0 := hDet_ne ab hab hba
        have hp1 : p₁.1 = (1 - t) * ab.1.1 + t * ab.2.1 - s := by linarith only [h1]
        have hp2 : p₁.2 = (1 - t) * ab.1.2 + t * ab.2.2 - s * M_sl := by linarith only [h2]
        have hlin : s * det2D d (ab.2 - ab.1) = -det2D (p₁ - ab.1) (ab.2 - ab.1) := by
          dsimp only [det2D, d]
          simp only [Prod.fst_sub, Prod.snd_sub]
          rw [hp1, hp2]
          ring
        field_simp [hne]
        linarith only [hlin]
    let δ₁ : ℝ := r / (2 * (1 + M_sl))
    have h2M_pos : 0 < 2 * (1 + M_sl) := by linarith only [hM_ge1]
    have hδ₁_pos : 0 < δ₁ := div_pos hr h2M_pos
    let S_bad : Finset ℝ := (lines.map s_root).toFinset
    let g : ℕ → ℝ := fun k => δ₁ / ((k : ℝ) + 2)
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hgk
      have hd1 : (0 : ℝ) < (k₁ : ℝ) + 2 := by positivity
      have hd2 : (0 : ℝ) < (k₂ : ℝ) + 2 := by positivity
      have hne1 : (k₁ : ℝ) + 2 ≠ 0 := ne_of_gt hd1
      have hne2 : (k₂ : ℝ) + 2 ≠ 0 := ne_of_gt hd2
      have h1 : g k₁ * ((k₁ : ℝ) + 2) = δ₁ := by
        dsimp only [g]
        field_simp [hne1]
      have h2 : g k₂ * ((k₂ : ℝ) + 2) = δ₁ := by
        dsimp only [g]
        field_simp [hne2]
      have hpos : 0 < g k₂ := div_pos hδ₁_pos hd2
      rw [hgk] at h1
      have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by nlinarith only [h1, h2, hpos]
      exact Nat.cast_inj.mp hcast
    have hex_k : ∃ k ∈ Finset.range (S_bad.card + 1), g k ∉ S_bad := by
      by_contra hall
      push_neg at hall
      have hlt_card : S_bad.card < (Finset.range (S_bad.card + 1)).card := by
        rw [Finset.card_range]
        omega
      have hmaps : Set.MapsTo g ↑(Finset.range (S_bad.card + 1)) ↑S_bad := by
        intro k hk
        exact Finset.mem_coe.mpr (hall k (Finset.mem_coe.mp hk))
      obtain ⟨k₁, _, k₂, _, hne_k, heq_g⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
      exact hne_k (hg_inj heq_g)
    obtain ⟨k_star, _, hk_not_bad⟩ := hex_k
    let s_star : ℝ := g k_star
    have hk2_ge2 : (2 : ℝ) ≤ (k_star : ℝ) + 2 := by
      have hk0 : (0 : ℝ) ≤ (k_star : ℝ) := Nat.cast_nonneg k_star
      linarith only [hk0]
    have hk2_pos : (0 : ℝ) < (k_star : ℝ) + 2 := by linarith only [hk2_ge2]
    have hs_pos : 0 < s_star := div_pos hδ₁_pos hk2_pos
    have hs_lt_δ1 : s_star < δ₁ := by
      have hmul : s_star * ((k_star : ℝ) + 2) = δ₁ := by
        dsimp only [s_star, g]
        field_simp [ne_of_gt hk2_pos]
      nlinarith only [hmul, hs_pos, hk2_ge2]
    have hmul_r : δ₁ * (2 * (1 + M_sl)) = r := by
      dsimp only [δ₁]
      field_simp [ne_of_gt h2M_pos]
    have hδ1_lt_r : δ₁ < r := by nlinarith only [hmul_r, hδ₁_pos, hM_ge1]
    have hδ1M_lt_r : δ₁ * M_sl < r := by nlinarith only [hmul_r, hδ₁_pos, hM_ge1]
    refine ⟨(p₁.1 + s_star, p₁.2 + s_star * M_sl), ?_, ?_, ?_⟩
    · have hdiff : (p₁.1 + s_star) - p₁.1 = s_star := by ring
      rw [hdiff, abs_of_pos hs_pos]
      linarith only [hs_lt_δ1, hδ1_lt_r]
    · have hdiff : (p₁.2 + s_star * M_sl) - p₁.2 = s_star * M_sl := by ring
      have hsM_pos : 0 < s_star * M_sl := mul_pos hs_pos (by linarith only [hM_ge1])
      rw [hdiff, abs_of_pos hsM_pos]
      nlinarith only [hs_lt_δ1, hM_ge1, hδ1M_lt_r]
    · intro ab hab t hEq
      have hs_eq : s_star = s_root ab := hs_hit ab hab s_star t hEq
      have hmem : s_star ∈ S_bad := by
        rw [hs_eq]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨ab, hab, rfl⟩)
      exact hk_not_bad hmem

  have hClosedSurfImg : ∀ (tris : List (Finset (Fin K'.n))),
      IsClosed (ι_ref '' surf2Carrier K'.n tris) := by
    have hCompBox : IsCompact (Set.univ.pi (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCompSimp : ∀ f : Finset (Fin K'.n), IsCompact (simplexCarrier K'.n f) := by
      intro f
      have hEq : simplexCarrier K'.n f =
          ((⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
           {w : Fin K'.n → ℝ | (∑ i : Fin K'.n, w i) = 1}) ∩
          (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | i ∉ f → w i = 0}) := by
        ext w
        simp [simplexCarrier, and_assoc]
      have hCl1 : IsClosed (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) :=
        isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
      have hCl2 : IsClosed {w : Fin K'.n → ℝ | (∑ i : Fin K'.n, w i) = 1} :=
        isClosed_eq (continuous_finset_sum Finset.univ (fun i _ => continuous_apply i)) continuous_const
      have hCl3 : IsClosed (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | i ∉ f → w i = 0}) := by
        refine isClosed_iInter (fun i => ?_)
        by_cases hi : i ∈ f
        · have hset : {w : Fin K'.n → ℝ | i ∉ f → w i = 0} = Set.univ := by
            ext w
            simp [hi]
          rw [hset]
          exact isClosed_univ
        · have hset : {w : Fin K'.n → ℝ | i ∉ f → w i = 0} = {w : Fin K'.n → ℝ | w i = 0} := by
            ext w
            simp [hi]
          rw [hset]
          exact isClosed_eq (continuous_apply i) continuous_const
      have hCl : IsClosed (simplexCarrier K'.n f) := by
        rw [hEq]
        exact (hCl1.inter hCl2).inter hCl3
      refine IsCompact.of_isClosed_subset hCompBox hCl ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin K'.n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith only [hle, hw.2.1]
    intro tris
    have hCompSurf : IsCompact (surf2Carrier K'.n tris) := by
      induction tris with
      | nil =>
        have hEmpty : surf2Carrier K'.n [] = ∅ := by
          ext w
          simp [surf2Carrier]
        rw [hEmpty]
        exact isCompact_empty
      | cons f tl ih =>
        have hUnion : surf2Carrier K'.n (f :: tl) =
            simplexCarrier K'.n f ∪ surf2Carrier K'.n tl := by
          ext w
          constructor
          · rintro ⟨g, hg, hw⟩
            rcases List.mem_cons.mp hg with rfl | htl
            · exact Or.inl hw
            · exact Or.inr ⟨g, htl, hw⟩
          · rintro (hw | ⟨g, htl, hw⟩)
            · exact ⟨f, List.mem_cons.mpr (Or.inl rfl), hw⟩
            · exact ⟨g, List.mem_cons.mpr (Or.inr htl), hw⟩
        rw [hUnion]
        exact (hCompSimp f).union ih
    exact (hCompSurf.image ι_ref.continuous_of_finiteDimensional).isClosed

  have hPosSupp : ∀ (f₀ : Finset (Fin K'.n)) (z' : Fin K'.n → ℝ),
      z' ∈ zhSimplexCarrier K'.n f₀ →
      let s' := f₀.filter (fun v => 0 < z' v)
      s' ⊆ f₀ ∧ s'.Nonempty ∧ z' ∈ zhSimplexCarrier K'.n s' ∧ ∀ v ∈ s', 0 < z' v := by
    intro f₀ z' hz'
    dsimp only
    let s' := f₀.filter (fun v => 0 < z' v)
    have hs'_sub : s' ⊆ f₀ := Finset.filter_subset _ _
    have hs'_pos : ∀ v ∈ s', 0 < z' v := fun v hv => (Finset.mem_filter.mp hv).2
    have hz'_mem : z' ∈ zhSimplexCarrier K'.n s' := by
      refine ⟨hz'.1, hz'.2.1, ?_⟩
      intro i hi
      by_cases hif : i ∈ f₀
      · have hnot : ¬ (0 < z' i) := fun hpos => hi (Finset.mem_filter.mpr ⟨hif, hpos⟩)
        linarith only [hz'.1 i, not_lt.mp hnot]
      · exact hz'.2.2 i hif
    have hs'_ne : s'.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hall0 : ∀ i : Fin K'.n, z' i = 0 := by
        intro i
        apply hz'_mem.2.2 i
        simp [hEmpty]
      have hsum0 : (∑ i : Fin K'.n, z' i) = 0 :=
        Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith only [hz'.2.1, hsum0]
    exact ⟨hs'_sub, hs'_ne, hz'_mem, hs'_pos⟩

  have hSuppCardLe2Line : ∀ (f₀ s' : Finset (Fin K'.n)) (z' : Fin K'.n → ℝ)
      (Φ : (Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ)),
      s' ⊆ f₀ →
      s'.Nonempty →
      z' ∈ zhSimplexCarrier K'.n s' →
      s'.card ≤ 2 →
      ∃ a ∈ f₀, ∃ b ∈ f₀, ∃ θ : ℝ,
        Φ z' = (1 - θ) • Φ (Pi.single a 1) + θ • Φ (Pi.single b 1) := by
    intro f₀ s' z' Φ hs'_sub hs'_ne hz' hcard_le
    have hcard_pos : 0 < s'.card := hs'_ne.card_pos
    have h12 : s'.card = 1 ∨ s'.card = 2 := by omega
    have hex_comb : ∃ a ∈ f₀, ∃ b ∈ f₀, ∃ θ : ℝ,
        z' = (1 - θ) • Pi.single a (1 : ℝ) + θ • Pi.single b (1 : ℝ) := by
      rcases h12 with h1 | h2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have ha_mem : a ∈ f₀ := hs'_sub (by simp)
        have hza : z' a = 1 := by
          have hsum : (∑ i : Fin K'.n, z' i) = 1 := hz'.2.1
          have hsingle : (∑ i : Fin K'.n, z' i) = z' a :=
            Finset.sum_eq_single a
              (fun i _ hia => hz'.2.2 i (by simp [hia]))
              (fun hna => absurd (Finset.mem_univ a) hna)
          linarith only [hsum, hsingle]
        refine ⟨a, ha_mem, a, ha_mem, 0, ?_⟩
        ext i
        by_cases hia : i = a
        · rw [hia]
          simp [Pi.single_apply, hza]
        · have hz0 : z' i = 0 := hz'.2.2 i (by simp [hia])
          simp [Pi.single_apply, hia, hz0]
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        have ha_mem : a ∈ f₀ := hs'_sub (by simp)
        have hb_mem : b ∈ f₀ := hs'_sub (by simp)
        have hsum_ab : z' a + z' b = 1 := by
          have hsum : (∑ i : Fin K'.n, z' i) = 1 := hz'.2.1
          have hsub : (∑ i ∈ ({a, b} : Finset (Fin K'.n)), z' i) = ∑ i : Fin K'.n, z' i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz'.2.2 i hi)
          rw [Finset.sum_pair hab] at hsub
          linarith only [hsum, hsub]
        refine ⟨a, ha_mem, b, hb_mem, z' b, ?_⟩
        ext i
        by_cases hia : i = a
        · rw [hia]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            ↓reduceIte, hab, mul_one, mul_zero, add_zero]
          linarith only [hsum_ab]
        · by_cases hib : i = b
          · rw [hib]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              ↓reduceIte, hab.symm, mul_one, mul_zero, zero_add]
          · have hz0 : z' i = 0 := hz'.2.2 i (by simp [hia, hib])
            simp [Pi.single_apply, hia, hib, hz0]
    obtain ⟨a, ha_mem, b, hb_mem, θ, hz'_eq⟩ := hex_comb
    refine ⟨a, ha_mem, b, hb_mem, θ, ?_⟩
    calc Φ z'
        = Φ ((1 - θ) • Pi.single a (1 : ℝ) + θ • Pi.single b (1 : ℝ)) := by rw [hz'_eq]
      _ = Φ (AffineMap.lineMap (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) θ) := by
            rw [AffineMap.lineMap_apply_module]
      _ = AffineMap.lineMap (Φ (Pi.single a (1 : ℝ))) (Φ (Pi.single b (1 : ℝ))) θ :=
            AffineMap.apply_lineMap Φ _ _ θ
      _ = (1 - θ) • Φ (Pi.single a (1 : ℝ)) + θ • Φ (Pi.single b (1 : ℝ)) :=
            AffineMap.lineMap_apply_module _ _ θ

  have hCarrRef : ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀_ref) = S_all := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro w ⟨z, ⟨f', hf', hz⟩, rfl⟩
      have hsub : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all := ((hTri_ref f').mp hf').2.2
      exact hsub ⟨z, hz, rfl⟩
    · intro w₀ hw₀_S
      obtain ⟨f_old, hf_old, hw₀⟩ := hw₀_S
      obtain ⟨hf_old_pow, hf_old_tet_dec⟩ := List.mem_filter.mp hf_old
      have hf_old_card : f_old.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_old_pow)).2
      obtain ⟨t_old, ht_old, hf_old_sub⟩ : ∃ t_old ∈ K₁.tets, f_old ⊆ zhTetFinset t_old :=
        of_decide_eq_true hf_old_tet_dec
      obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hf_old_eq⟩ := Finset.card_eq_three.mp hf_old_card
      let ψ_f : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
        (1 - p.1 - p.2) • Pi.single v₀ (1 : ℝ) +
        p.1 • Pi.single v₁ (1 : ℝ) +
        p.2 • Pi.single v₂ (1 : ℝ)
      let π_f : (Fin K₁.n → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun w => (w v₁, w v₂)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hπ_ψ : ∀ p : ℝ × ℝ, π_f (ψ_f p) = p := by
        intro p
        ext
        · change ψ_f p v₁ = p.1
          simp [ψ_f, Pi.single_apply, hv01.symm, hv12]
        · change ψ_f p v₂ = p.2
          simp [ψ_f, Pi.single_apply, hv02.symm, hv12.symm]
      let p₀ : ℝ × ℝ := (w₀ v₁, w₀ v₂)
      have hw₀_sum3 : w₀ v₀ + w₀ v₁ + w₀ v₂ = 1 := by
        have hsum : (∑ i : Fin K₁.n, w₀ i) = 1 := hw₀.2.1
        have hsub : (∑ i ∈ ({v₀, v₁, v₂} : Finset (Fin K₁.n)), w₀ i) = ∑ i : Fin K₁.n, w₀ i := by
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          apply hw₀.2.2 i
          rw [hf_old_eq]
          exact hi
        have h3 : (∑ i ∈ ({v₀, v₁, v₂} : Finset (Fin K₁.n)), w₀ i) = w₀ v₀ + w₀ v₁ + w₀ v₂ := by
          rw [Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_pair hv12]
          ring
        linarith only [hsum, hsub, h3]
      have hp₀_1 : 0 ≤ p₀.1 := hw₀.1 v₁
      have hp₀_2 : 0 ≤ p₀.2 := hw₀.1 v₂
      have hp₀_sum : p₀.1 + p₀.2 ≤ 1 := by
        have hv0_nn : 0 ≤ w₀ v₀ := hw₀.1 v₀
        dsimp only [p₀]
        linarith only [hw₀_sum3, hv0_nn]
      have hψ_p₀ : ψ_f p₀ = w₀ := by
        ext i
        dsimp only [ψ_f, p₀]
        by_cases hi0 : i = v₀
        · rw [hi0]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            ↓reduceIte, hv01, hv02, mul_one, mul_zero, add_zero]
          linarith only [hw₀_sum3]
        · by_cases hi1 : i = v₁
          · rw [hi1]
            simp [Pi.single_apply, hv01.symm, hv12]
          · by_cases hi2 : i = v₂
            · rw [hi2]
              simp [Pi.single_apply, hv02.symm, hv12.symm]
            · have hw0_i : w₀ i = 0 := by
                apply hw₀.2.2 i
                rw [hf_old_eq]
                simp [hi0, hi1, hi2]
              simp [Pi.single_apply, hi0, hi1, hi2, hw0_i]
      have hSingleSum1 : ∀ v : Fin K₁.n,
          (∑ i : Fin K₁.n, (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) i) = 1 := by
        intro v
        rw [Finset.sum_eq_single v
          (fun i _ h => by simp [Pi.single_apply, h])
          (fun h => absurd (Finset.mem_univ v) h)]
        simp
      have hψ_mem : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → p.1 + p.2 ≤ 1 →
          ψ_f p ∈ S_all ∧ ψ_f p ∈ K₁.carrier := by
        intro p hp1 hp2 hpsum
        have hp0 : 0 ≤ 1 - p.1 - p.2 := by linarith only [hpsum]
        have h_in_fold : ψ_f p ∈ simplexCarrier K₁.n f_old := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            have hs0 : (0 : ℝ) ≤ (Pi.single v₀ (1 : ℝ) : Fin K₁.n → ℝ) i := by
              by_cases h : i = v₀ <;> simp [Pi.single_apply, h]
            have hs1 : (0 : ℝ) ≤ (Pi.single v₁ (1 : ℝ) : Fin K₁.n → ℝ) i := by
              by_cases h : i = v₁ <;> simp [Pi.single_apply, h]
            have hs2 : (0 : ℝ) ≤ (Pi.single v₂ (1 : ℝ) : Fin K₁.n → ℝ) i := by
              by_cases h : i = v₂ <;> simp [Pi.single_apply, h]
            dsimp only [ψ_f]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg (add_nonneg (mul_nonneg hp0 hs0) (mul_nonneg hp1 hs1))
              (mul_nonneg hp2 hs2)
          · dsimp only [ψ_f]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSingleSum1]
            ring
          · intro i hi
            rw [hf_old_eq] at hi
            have hi0 : i ≠ v₀ := fun h => hi (by simp [h])
            have hi1 : i ≠ v₁ := fun h => hi (by simp [h])
            have hi2 : i ≠ v₂ := fun h => hi (by simp [h])
            dsimp only [ψ_f]
            simp [Pi.single_apply, hi0, hi1, hi2]
        exact ⟨⟨f_old, hf_old, h_in_fold⟩,
          ⟨t_old, ht_old, h_in_fold.1, h_in_fold.2.1,
            fun i hi => h_in_fold.2.2 i (fun hf => hi (hf_old_sub hf))⟩⟩
      by_contra hnot_ref
      obtain ⟨ε, hε, hball_ref⟩ :=
        Metric.isOpen_iff.mp (hClosedSurfImg (fc1SurfTris K' X₀_ref)).isOpen_compl w₀ hnot_ref
      let τ : ℝ := min (1 / 2) (ε / 16)
      have hτ_pos : 0 < τ := lt_min (by norm_num) (by linarith only [hε])
      have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
      have hτ_le_ε : τ ≤ ε / 16 := min_le_right _ _
      let p₁ : ℝ × ℝ := ((1 - τ) * p₀.1 + τ / 3, (1 - τ) * p₀.2 + τ / 3)
      let r : ℝ := min (τ / 9) (ε / 16)
      have hr_pos : 0 < r := lt_min (by linarith only [hτ_pos]) (by linarith only [hε])
      have hr_le_τ : r ≤ τ / 9 := min_le_left _ _
      have hr_le_ε : r ≤ ε / 16 := min_le_right _ _
      let lines_ref : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
        K'.tets.flatMap (fun t' =>
          (zhTetFinset t').toList.flatMap (fun a =>
            (zhTetFinset t').toList.map (fun b =>
              (π_f (ι_ref (Pi.single a 1)), π_f (ι_ref (Pi.single b 1))))))
      obtain ⟨p', hp'1, hp'2, hp'_avoid⟩ := hAvoid2D lines_ref p₁ r hr_pos
      have hp'1_lo : -r < p'.1 - p₁.1 := (abs_lt.mp hp'1).1
      have hp'1_hi : p'.1 - p₁.1 < r := (abs_lt.mp hp'1).2
      have hp'2_lo : -r < p'.2 - p₁.2 := (abs_lt.mp hp'2).1
      have hp'2_hi : p'.2 - p₁.2 < r := (abs_lt.mp hp'2).2
      have hp'1_nn : 0 ≤ p'.1 := by
        have hm : 0 ≤ (1 - τ) * p₀.1 :=
          mul_nonneg (by linarith only [hτ_le_half]) hp₀_1
        dsimp only [p₁] at hp'1_lo
        linarith only [hp'1_lo, hr_le_τ, hτ_pos, hm]
      have hp'2_nn : 0 ≤ p'.2 := by
        have hm : 0 ≤ (1 - τ) * p₀.2 :=
          mul_nonneg (by linarith only [hτ_le_half]) hp₀_2
        dsimp only [p₁] at hp'2_lo
        linarith only [hp'2_lo, hr_le_τ, hτ_pos, hm]
      have hp'_sum_le1 : p'.1 + p'.2 ≤ 1 := by
        have hm : (1 - τ) * (p₀.1 + p₀.2) ≤ 1 - τ := by
          nlinarith only [hτ_le_half, hp₀_sum]
        dsimp only [p₁] at hp'1_hi hp'2_hi
        linarith only [hp'1_hi, hp'2_hi, hr_le_τ, hτ_pos, hm]
      have hdp1 : |p'.1 - p₀.1| < ε / 8 := by
        dsimp only [p₁] at hp'1_lo hp'1_hi
        have hlo : -(ε / 8) < p'.1 - p₀.1 := by
          nlinarith only [hp'1_lo, hr_le_ε, hτ_le_ε, hτ_pos, hp₀_1, hp₀_2, hp₀_sum]
        have hhi : p'.1 - p₀.1 < ε / 8 := by
          nlinarith only [hp'1_hi, hr_le_ε, hτ_le_ε, hτ_pos, hp₀_1, hp₀_2, hp₀_sum]
        exact abs_lt.mpr ⟨hlo, hhi⟩
      have hdp2 : |p'.2 - p₀.2| < ε / 8 := by
        dsimp only [p₁] at hp'2_lo hp'2_hi
        have hlo : -(ε / 8) < p'.2 - p₀.2 := by
          nlinarith only [hp'2_lo, hr_le_ε, hτ_le_ε, hτ_pos, hp₀_1, hp₀_2, hp₀_sum]
        have hhi : p'.2 - p₀.2 < ε / 8 := by
          nlinarith only [hp'2_hi, hr_le_ε, hτ_le_ε, hτ_pos, hp₀_1, hp₀_2, hp₀_sum]
        exact abs_lt.mpr ⟨hlo, hhi⟩
      have hdist_ψ : dist (ψ_f p') w₀ < ε := by
        rw [dist_eq_norm, pi_norm_lt_iff hε]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs, ← hψ_p₀]
        have hdiff_i : ψ_f p' i - ψ_f p₀ i =
            (-(p'.1 - p₀.1) - (p'.2 - p₀.2)) * (Pi.single v₀ (1 : ℝ) : Fin K₁.n → ℝ) i +
            (p'.1 - p₀.1) * (Pi.single v₁ (1 : ℝ) : Fin K₁.n → ℝ) i +
            (p'.2 - p₀.2) * (Pi.single v₂ (1 : ℝ) : Fin K₁.n → ℝ) i := by
          dsimp only [ψ_f]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hb0 : |(Pi.single v₀ (1 : ℝ) : Fin K₁.n → ℝ) i| ≤ 1 := by
          by_cases h : i = v₀ <;> simp [Pi.single_apply, h]
        have hb1 : |(Pi.single v₁ (1 : ℝ) : Fin K₁.n → ℝ) i| ≤ 1 := by
          by_cases h : i = v₁ <;> simp [Pi.single_apply, h]
        have hb2 : |(Pi.single v₂ (1 : ℝ) : Fin K₁.n → ℝ) i| ≤ 1 := by
          by_cases h : i = v₂ <;> simp [Pi.single_apply, h]
        have htri1 : |(-(p'.1 - p₀.1) - (p'.2 - p₀.2)) * (Pi.single v₀ (1 : ℝ) : Fin K₁.n → ℝ) i| ≤
            |p'.1 - p₀.1| + |p'.2 - p₀.2| := by
          rw [abs_mul]
          have hsub_abs : |-(p'.1 - p₀.1) - (p'.2 - p₀.2)| ≤ |p'.1 - p₀.1| + |p'.2 - p₀.2| := by
            have h1 := le_abs_self (p'.1 - p₀.1)
            have h2 := neg_le_abs (p'.1 - p₀.1)
            have h3 := le_abs_self (p'.2 - p₀.2)
            have h4 := neg_le_abs (p'.2 - p₀.2)
            exact abs_le.mpr ⟨by linarith only [h1, h3], by linarith only [h2, h4]⟩
          nlinarith only [hsub_abs, hb0, abs_nonneg (-(p'.1 - p₀.1) - (p'.2 - p₀.2))]
        have htri2 : |(p'.1 - p₀.1) * (Pi.single v₁ (1 : ℝ) : Fin K₁.n → ℝ) i| ≤ |p'.1 - p₀.1| := by
          rw [abs_mul]
          nlinarith only [hb1, abs_nonneg (p'.1 - p₀.1)]
        have htri3 : |(p'.2 - p₀.2) * (Pi.single v₂ (1 : ℝ) : Fin K₁.n → ℝ) i| ≤ |p'.2 - p₀.2| := by
          rw [abs_mul]
          nlinarith only [hb2, abs_nonneg (p'.2 - p₀.2)]
        let a₁ : ℝ := (-(p'.1 - p₀.1) - (p'.2 - p₀.2)) * (Pi.single v₀ (1 : ℝ) : Fin K₁.n → ℝ) i
        let a₂ : ℝ := (p'.1 - p₀.1) * (Pi.single v₁ (1 : ℝ) : Fin K₁.n → ℝ) i
        let a₃ : ℝ := (p'.2 - p₀.2) * (Pi.single v₂ (1 : ℝ) : Fin K₁.n → ℝ) i
        have htri_a : |a₁ + a₂ + a₃| ≤ |a₁ + a₂| + |a₃| := abs_add_le (a₁ + a₂) a₃
        have htri_b : |a₁ + a₂| ≤ |a₁| + |a₂| := abs_add_le a₁ a₂
        rw [hdiff_i]
        change |a₁ + a₂ + a₃| < ε
        linarith only [htri_a, htri_b, htri1, htri2, htri3, hdp1, hdp2, hε]
      have hψ_not_ref : ψ_f p' ∉ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀_ref) :=
        hball_ref (Metric.mem_ball.mpr hdist_ψ)
      obtain ⟨hψ_Sall, hψ_carr⟩ := hψ_mem p' hp'1_nn hp'2_nn hp'_sum_le1
      rw [← hSurj_carr] at hψ_carr
      obtain ⟨z', ⟨t', ht', hz'⟩, hz'_eq⟩ := hψ_carr
      obtain ⟨hs'_sub, hs'_ne, hz'_s', hs'_pos⟩ := hPosSupp (zhTetFinset t') z' hz'
      let s' : Finset (Fin K'.n) := (zhTetFinset t').filter (fun v => 0 < z' v)
      obtain ⟨hs'_X, hs'_img⟩ := hRel_Sall t' ht' s' hs'_sub hs'_ne
        ⟨z', hz'_s', hs'_pos, by rw [hz'_eq]; exact hψ_Sall⟩
      have hs'_le4 : s'.card ≤ 4 := (Finset.card_le_card hs'_sub).trans_eq (hCard4' t' ht')
      have hs'_ne4 : s'.card ≠ 4 := by
        intro h4
        have heq_t' : s' = zhTetFinset t' :=
          Finset.eq_of_subset_of_card_le hs'_sub (by rw [hCard4' t' ht', h4])
        exact hNo4_ref t' ht' (heq_t' ▸ hs'_X)
      have hs'_not_le2 : ¬ (s'.card ≤ 2) := by
        intro hle2
        obtain ⟨a, ha, b, hb, θ, hΦ_eq⟩ :=
          hSuppCardLe2Line (zhTetFinset t') s' z' (π_f.comp ι_ref).toAffineMap
            hs'_sub hs'_ne hz'_s' hle2
        have hLHS : (π_f.comp ι_ref).toAffineMap z' = p' := by
          change π_f (ι_ref z') = p'
          rw [hz'_eq, hπ_ψ]
        have hMemLine : (π_f (ι_ref (Pi.single a 1)), π_f (ι_ref (Pi.single b 1))) ∈ lines_ref :=
          List.mem_flatMap.mpr ⟨t', ht', List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha,
            List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩⟩⟩
        rw [hLHS] at hΦ_eq
        exact hp'_avoid _ hMemLine θ hΦ_eq
      have hs'_card3 : s'.card = 3 := by omega
      have hs'_tri : s' ∈ fc1SurfTris K' X₀_ref :=
        (hTri_ref s').mpr ⟨hs'_card3, ⟨t', ht', hs'_sub⟩, hs'_img⟩
      exact hψ_not_ref ⟨z', ⟨s', hs'_tri, hz'_s'⟩, hz'_eq⟩

  
  have hCapSurj : ∀ (z_cap : ℝ),
      |z_cap| ≤ 1 →
      let D_cap := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z_cap}
      (∀ f' : Finset (Fin K'.n),
        f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_cap → f' ∈ fc1SurfTris K' X₀') →
      (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
        (∃ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) ∧ ι_ref z ∈ D_cap) →
        s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_cap ∧
        ∃ H ∈ cells_E, ∀ z ∈ zhSimplexCarrier K'.n s',
          fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z) ∈ polyCellSet H ∧
          E_safe (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z)) = ι_ref z) →
      D_cap ⊆ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀') := by
    intro z_cap hz_cap D_cap hTri_cap hRel_cap
    let projXY_lin : R3 →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun u => (u 0, u 1)
        map_add' := fun x y => by ext <;> simp [PiLp.add_apply]
        map_smul' := fun c x => by ext <;> simp [PiLp.smul_apply, smul_eq_mul] }
    let Φ_H : PolyCell3 → ((Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ)) := fun H =>
      projXY_lin.toAffineMap.comp
        ((fc1saCellInvAff E_safe (t_of_cell H) H).comp ι_ref.toAffineMap)
    let lines_cap : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      cells_E.flatMap (fun H =>
        K'.tets.flatMap (fun t' =>
          (zhTetFinset t').toList.flatMap (fun a =>
            (zhTetFinset t').toList.map (fun b =>
              (Φ_H H (Pi.single a 1), Φ_H H (Pi.single b 1))))))
    rintro w₀ ⟨q₀, ⟨hq₀_cube, hq₀_2⟩, rfl⟩
    by_contra hnot_post
    obtain ⟨ε, hε, hball_post⟩ :=
      Metric.isOpen_iff.mp (hClosedSurfImg (fc1SurfTris K' X₀')).isOpen_compl
        (E_safe q₀) hnot_post
    obtain ⟨δ_E, hδ_E, hCont_δ⟩ := Metric.continuousOn_iff.mp hContE q₀ hq₀_cube ε hε
    let τ : ℝ := min (1 / 2) (δ_E / 8)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (by linarith only [hδ_E])
    have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
    have hτ_le_δ : τ ≤ δ_E / 8 := min_le_right _ _
    let p₁ : ℝ × ℝ := ((1 - τ) * q₀ 0, (1 - τ) * q₀ 1)
    let r : ℝ := min (τ / 2) (δ_E / 8)
    have hr_pos : 0 < r := lt_min (by linarith only [hτ_pos]) (by linarith only [hδ_E])
    have hr_le_τ : r ≤ τ / 2 := min_le_left _ _
    have hr_le_δ : r ≤ δ_E / 8 := min_le_right _ _
    obtain ⟨p', hp'1, hp'2, hp'_avoid⟩ := hAvoid2D lines_cap p₁ r hr_pos
    let q' : R3 := BraidClosure.mkR3 p'.1 p'.2 z_cap
    have hq₀_0 : -1 ≤ q₀ 0 ∧ q₀ 0 ≤ 1 := abs_le.mp (hq₀_cube 0)
    have hq₀_1 : -1 ≤ q₀ 1 ∧ q₀ 1 ≤ 1 := abs_le.mp (hq₀_cube 1)
    have hp'1_bounds : -r < p'.1 - p₁.1 ∧ p'.1 - p₁.1 < r := abs_lt.mp hp'1
    have hp'2_bounds : -r < p'.2 - p₁.2 ∧ p'.2 - p₁.2 < r := abs_lt.mp hp'2
    have hq'_cube : q' ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · change |q' 0| ≤ 1
        have hq0_eq : q' 0 = p'.1 := by simp [q', BraidClosure.mkR3]
        rw [hq0_eq]
        dsimp only [p₁] at hp'1_bounds
        exact abs_le.mpr
          ⟨by nlinarith only [hp'1_bounds.1, hr_le_τ, hτ_pos, hτ_le_half, hq₀_0.1],
           by nlinarith only [hp'1_bounds.2, hr_le_τ, hτ_pos, hτ_le_half, hq₀_0.2]⟩
      · change |q' 1| ≤ 1
        have hq1_eq : q' 1 = p'.2 := by simp [q', BraidClosure.mkR3]
        rw [hq1_eq]
        dsimp only [p₁] at hp'2_bounds
        exact abs_le.mpr
          ⟨by nlinarith only [hp'2_bounds.1, hr_le_τ, hτ_pos, hτ_le_half, hq₀_1.1],
           by nlinarith only [hp'2_bounds.2, hr_le_τ, hτ_pos, hτ_le_half, hq₀_1.2]⟩
      · change |q' 2| ≤ 1
        have hq2_eq : q' 2 = z_cap := by simp [q', BraidClosure.mkR3]
        rw [hq2_eq]
        exact hz_cap
    have hq'_2 : q' 2 = z_cap := by simp [q', BraidClosure.mkR3]
    have hdist_q : dist q' q₀ < δ_E := by
      rw [dist_eq_norm]
      let u : R3 := q' - q₀
      have hu0_eq : u 0 = p'.1 - q₀ 0 := by simp [u, q', BraidClosure.mkR3]
      have hu1_eq : u 1 = p'.2 - q₀ 1 := by simp [u, q', BraidClosure.mkR3]
      have hu2_eq : u 2 = 0 := by simp [u, q', BraidClosure.mkR3, hq₀_2]
      have hu0_lt : |u 0| < δ_E / 4 := by
        rw [hu0_eq]
        dsimp only [p₁] at hp'1_bounds
        exact abs_lt.mpr
          ⟨by nlinarith only [hp'1_bounds.1, hr_le_δ, hτ_le_δ, hτ_pos, hq₀_0.1, hq₀_0.2],
           by nlinarith only [hp'1_bounds.2, hr_le_δ, hτ_le_δ, hτ_pos, hq₀_0.1, hq₀_0.2]⟩
      have hu1_lt : |u 1| < δ_E / 4 := by
        rw [hu1_eq]
        dsimp only [p₁] at hp'2_bounds
        exact abs_lt.mpr
          ⟨by nlinarith only [hp'2_bounds.1, hr_le_δ, hτ_le_δ, hτ_pos, hq₀_1.1, hq₀_1.2],
           by nlinarith only [hp'2_bounds.2, hr_le_δ, hτ_le_δ, hτ_pos, hq₀_1.1, hq₀_1.2]⟩
      have hsq0 : |u 0| ^ 2 ≤ (δ_E / 4) ^ 2 := by
        have hnn := abs_nonneg (u 0)
        nlinarith only [hu0_lt, hnn]
      have hsq1 : |u 1| ^ 2 ≤ (δ_E / 4) ^ 2 := by
        have hnn := abs_nonneg (u 1)
        nlinarith only [hu1_lt, hnn]
      have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖u.ofLp 2‖ ^ 2 = 0 := by
        have hc : u.ofLp 2 = u 2 := rfl
        rw [hc, hu2_eq]
        norm_num
      have hnn_u : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith only [hnorm_sq, h0', h1', h2', hsq0, hsq1, hnn_u, hδ_E]
    have hE_not_post : E_safe q' ∉ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀') :=
      hball_post (Metric.mem_ball.mpr (hCont_δ q' hq'_cube hdist_q))
    have hE_Dcap : E_safe q' ∈ D_cap := ⟨q', ⟨hq'_cube, hq'_2⟩, rfl⟩
    have hE_carr : E_safe q' ∈ K₁.carrier := hSubE ⟨q', hq'_cube, rfl⟩
    rw [← hSurj_carr] at hE_carr
    obtain ⟨z', ⟨t', ht', hz'⟩, hz'_eq⟩ := hE_carr
    obtain ⟨hs'_sub, hs'_ne, hz'_s', hs'_pos⟩ := hPosSupp (zhTetFinset t') z' hz'
    let s' : Finset (Fin K'.n) := (zhTetFinset t').filter (fun v => 0 < z' v)
    obtain ⟨hs'_X, hs'_img, H, hH_mem, hH_inv⟩ := hRel_cap t' ht' s' hs'_sub hs'_ne
      ⟨z', hz'_s', hs'_pos, by rw [hz'_eq]; exact hE_Dcap⟩
    let q_inv : R3 := fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z')
    obtain ⟨hq_inv_H, hq_inv_E⟩ := hH_inv z' hz'_s'
    have hq_inv_cube : q_inv ∈ closedCube3 1 := by
      rw [hPartE.2.2]
      exact ⟨H, hH_mem, hq_inv_H⟩
    have hq_inv_eq : q_inv = q' :=
      hInjE hq_inv_cube hq'_cube (hq_inv_E.trans hz'_eq)
    have hΦ_z' : Φ_H H z' = p' := by
      change projXY_lin q_inv = p'
      rw [hq_inv_eq]
      dsimp only [projXY_lin, q']
      ext <;> simp [BraidClosure.mkR3]
    have hs'_le4 : s'.card ≤ 4 := (Finset.card_le_card hs'_sub).trans_eq (hCard4' t' ht')
    have hs'_ne4 : s'.card ≠ 4 := by
      intro h4
      have heq_t' : s' = zhTetFinset t' :=
        Finset.eq_of_subset_of_card_le hs'_sub (by rw [hCard4' t' ht', h4])
      exact hNo4_post t' ht' (heq_t' ▸ hs'_X)
    have hs'_not_le2 : ¬ (s'.card ≤ 2) := by
      intro hle2
      obtain ⟨a, ha, b, hb, θ, hΦ_eq⟩ :=
        hSuppCardLe2Line (zhTetFinset t') s' z' (Φ_H H) hs'_sub hs'_ne hz'_s' hle2
      have hMemLine : (Φ_H H (Pi.single a 1), Φ_H H (Pi.single b 1)) ∈ lines_cap :=
        List.mem_flatMap.mpr ⟨H, hH_mem, List.mem_flatMap.mpr ⟨t', ht',
          List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha,
            List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩⟩⟩⟩
      rw [hΦ_z'] at hΦ_eq
      exact hp'_avoid _ hMemLine θ hΦ_eq
    have hs'_card3 : s'.card = 3 := by omega
    have hs'_tri : s' ∈ fc1SurfTris K' X₀' :=
      hTri_cap s' hs'_card3 ⟨t', ht', hs'_sub⟩ hs'_img
    exact hE_not_post ⟨z', ⟨s', hs'_tri, hz'_s'⟩, hz'_eq⟩

  have hDneg_sub : D_neg ⊆ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀') :=
    hCapSurj (-(1 / 2 : ℝ)) (by norm_num)
      (fun f' hf'3 hf'_tet hsub => (hTri_post f').mpr ⟨hf'3, hf'_tet, Or.inr (Or.inl hsub)⟩)
      hRel_Dneg
  have hDpos_sub : D_pos ⊆ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀') :=
    hCapSurj (1 / 2 : ℝ) (by norm_num)
      (fun f' hf'3 hf'_tet hsub => (hTri_post f').mpr ⟨hf'3, hf'_tet, Or.inr (Or.inr hsub)⟩)
      hRel_Dpos

  have hCarrPost : ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀') =
      (S_all \ A_open) ∪ D_neg ∪ D_pos := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro w ⟨z, ⟨f', hf', hz⟩, rfl⟩
      rcases ((hTri_post f').mp hf').2.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl (h1 ⟨z, hz, rfl⟩))
      · exact Or.inl (Or.inr (h2 ⟨z, hz, rfl⟩))
      · exact Or.inr (h3 ⟨z, hz, rfl⟩)
    · rintro w₀ ((hw₀_SA | hw₀_Dn) | hw₀_Dp)
      · by_cases hw₀_Dn : w₀ ∈ D_neg
        · exact hDneg_sub hw₀_Dn
        · by_cases hw₀_Dp : w₀ ∈ D_pos
          · exact hDpos_sub hw₀_Dp
          · have hw₀_ref : w₀ ∈ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀_ref) := by
              rw [hCarrRef]
              exact hw₀_SA.1
            obtain ⟨z₀, ⟨f', hf'_ref, hz₀⟩, hz₀_eq⟩ := hw₀_ref
            have hExhaust : ∀ q : R3,
                q ∈ closedCube3 1 → max (|q 0|) (|q 1|) = 1 → |q 2| ≤ 1 / 2 → E_safe q ≠ w₀ := by
              intro q hq_c hq_m hq_2 hEq
              rcases lt_or_eq_of_le hq_2 with hlt | heq
              · exact hw₀_SA.2 ⟨q, ⟨hq_c, hq_m, hlt⟩, hEq⟩
              · by_cases hq2_nn : 0 ≤ q 2
                · rw [abs_of_nonneg hq2_nn] at heq
                  exact hw₀_Dp ⟨q, ⟨hq_c, heq⟩, hEq⟩
                · rw [abs_of_neg (not_le.mp hq2_nn)] at heq
                  exact hw₀_Dn ⟨q, ⟨hq_c, by linarith only [heq]⟩, hEq⟩
            rcases hRef_split f' hf'_ref with hSub_SA | hSub_L | hSub_R
            · obtain ⟨hf'3, hf'_tet, _⟩ := (hTri_ref f').mp hf'_ref
              have hf'_post : f' ∈ fc1SurfTris K' X₀' :=
                (hTri_post f').mpr ⟨hf'3, hf'_tet, Or.inl hSub_SA⟩
              exact ⟨z₀, ⟨f', hf'_post, hz₀⟩, hz₀_eq⟩
            · obtain ⟨q, ⟨hq_c, hq_m, hq_2, _⟩, hEq⟩ := hSub_L ⟨z₀, hz₀, hz₀_eq⟩
              exact False.elim (hExhaust q hq_c hq_m hq_2 hEq)
            · obtain ⟨q, ⟨hq_c, hq_m, hq_2, _⟩, hEq⟩ := hSub_R ⟨z₀, hz₀, hz₀_eq⟩
              exact False.elim (hExhaust q hq_c hq_m hq_2 hEq)
      · exact hDneg_sub hw₀_Dn
      · exact hDpos_sub hw₀_Dp

  have hFullness : ∀ (X : Finset (Fin K'.n)) (M₂ : Set (Fin K₁.n → ℝ)),
      (∀ v : Fin K'.n, v ∈ X ↔ ι_ref (Pi.single v 1) ∈ M₂) →
      ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X) = M₂ →
      (∀ t' ∈ K'.tets, ∀ e ⊆ zhTetFinset t', e.card = 2 → e ⊆ X →
        ι_ref '' zhSimplexCarrier K'.n e ⊆ M₂) →
      surf2Verts K'.n (fc1SurfTris K' X) = X ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X →
        (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X)) := by
    intro X M₂ hMemX hCarrEq hEdgeMaps
    have hSurfSub : surf2Carrier K'.n (fc1SurfTris K' X) ⊆ K'.carrier := by
      rintro z ⟨f', hf', hz⟩
      obtain ⟨_, hdec⟩ := List.mem_filter.mp hf'
      obtain ⟨t', ht', hf'_sub⟩ := of_decide_eq_true hdec
      exact ⟨t', ht', hz.1, hz.2.1, fun i hi => hz.2.2 i (fun hf => hi (hf'_sub hf))⟩
    have hSingleSum : ∀ v : Fin K'.n,
        (∑ i : Fin K'.n, (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) i) = 1 := by
      intro v
      rw [Finset.sum_eq_single v
        (fun i _ h => by simp [Pi.single_apply, h])
        (fun h => absurd (Finset.mem_univ v) h)]
      simp
    refine ⟨?_, ?_⟩
    · ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f', hf', hvf'⟩
        have hf'_X : f' ⊆ X :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf').1)).1
        exact hf'_X hvf'
      · intro hvX
        obtain ⟨t', ht', hvt'⟩ := hVertInTet' v
        have hSingle_carr : (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier := by
          refine ⟨t', ht', ?_, hSingleSum v, ?_⟩
          · intro i
            by_cases h : i = v <;> simp [Pi.single_apply, h]
          · intro i hi
            have hne : i ≠ v := fun heq => hi (heq ▸ hvt')
            simp [Pi.single_apply, hne]
        have hImg_mem : ι_ref (Pi.single v 1) ∈ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X) := by
          rw [hCarrEq]
          exact (hMemX v).mp hvX
        obtain ⟨z, hz_surf, hz_eq⟩ := hImg_mem
        have hz_single : z = Pi.single v (1 : ℝ) :=
          hInj_ref (hSurfSub hz_surf) hSingle_carr hz_eq
        obtain ⟨f', hf', hz_f'⟩ := hz_surf
        refine ⟨f', hf', ?_⟩
        by_contra hvnf
        have hz0 : z v = 0 := hz_f'.2.2 v hvnf
        have hz1 : z v = 1 := by
          rw [hz_single]
          simp [Pi.single_apply]
        linarith only [hz0, hz1]
    · intro e he2 heX ⟨t', ht', het'⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
      let m_e : Fin K'.n → ℝ :=
        (1 / 2 : ℝ) • Pi.single a (1 : ℝ) + (1 / 2 : ℝ) • Pi.single b (1 : ℝ)
      have hm_mem : m_e ∈ zhSimplexCarrier K'.n {a, b} := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          have ha_nn : (0 : ℝ) ≤ (Pi.single a (1 : ℝ) : Fin K'.n → ℝ) i := by
            by_cases h : i = a <;> simp [Pi.single_apply, h]
          have hb_nn : (0 : ℝ) ≤ (Pi.single b (1 : ℝ) : Fin K'.n → ℝ) i := by
            by_cases h : i = b <;> simp [Pi.single_apply, h]
          dsimp only [m_e]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith only [ha_nn, hb_nn]
        · dsimp only [m_e]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingleSum]
          norm_num
        · intro i hi
          have hia : i ≠ a := fun h => hi (by simp [h])
          have hib : i ≠ b := fun h => hi (by simp [h])
          dsimp only [m_e]
          simp [Pi.single_apply, hia, hib]
      have hm_carr : m_e ∈ K'.carrier :=
        ⟨t', ht', hm_mem.1, hm_mem.2.1, fun i hi => hm_mem.2.2 i (fun he => hi (het' he))⟩
      have hm_img : ι_ref m_e ∈ ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X) := by
        rw [hCarrEq]
        exact hEdgeMaps t' ht' {a, b} het' he2 heX ⟨m_e, hm_mem, rfl⟩
      obtain ⟨z, hz_surf, hz_eq⟩ := hm_img
      have hz_me : z = m_e := hInj_ref (hSurfSub hz_surf) hm_carr hz_eq
      obtain ⟨f', hf', hz_f'⟩ := hz_surf
      have ha_in : a ∈ f' := by
        by_contra hanf
        have hz0 : z a = 0 := hz_f'.2.2 a hanf
        have hzhalf : z a = 1 / 2 := by
          rw [hz_me]
          dsimp only [m_e]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, hab]
          ring
        linarith only [hz0, hzhalf]
      have hb_in : b ∈ f' := by
        by_contra hbnf
        have hz0 : z b = 0 := hz_f'.2.2 b hbnf
        have hzhalf : z b = 1 / 2 := by
          rw [hz_me]
          dsimp only [m_e]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
            hab.symm]
          ring
        linarith only [hz0, hzhalf]
      have hab_sub : ({a, b} : Finset (Fin K'.n)) ⊆ f' := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hub
        · exact ha_in
        · rw [Finset.mem_singleton.mp hub]
          exact hb_in
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨he2, f', hf', hab_sub⟩⟩

  have hMemX_post : ∀ v : Fin K'.n,
      v ∈ X₀' ↔ ι_ref (Pi.single v 1) ∈ (S_all \ A_open) ∪ D_neg ∪ D_pos := by
    intro v
    change v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref ↔
      (ι_ref (Pi.single v 1) ∈ S_all \ A_open ∨ ι_ref (Pi.single v 1) ∈ D_neg) ∨
      ι_ref (Pi.single v 1) ∈ D_pos
    simp only [fc1saX0Prime, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hSA | ⟨q, ⟨hq_c, hq_neg | hq_pos⟩, hEq⟩)
      · exact Or.inl (Or.inl hSA)
      · exact Or.inl (Or.inr ⟨q, ⟨hq_c, hq_neg⟩, hEq⟩)
      · exact Or.inr ⟨q, ⟨hq_c, hq_pos⟩, hEq⟩
    · rintro ((hSA | ⟨q, ⟨hq_c, hq_neg⟩, hEq⟩) | ⟨q, ⟨hq_c, hq_pos⟩, hEq⟩)
      · exact Or.inl hSA
      · exact Or.inr ⟨q, ⟨hq_c, Or.inl hq_neg⟩, hEq⟩
      · exact Or.inr ⟨q, ⟨hq_c, Or.inr hq_pos⟩, hEq⟩

  have hEdgeMaps_post : ∀ t' ∈ K'.tets, ∀ e ⊆ zhTetFinset t', e.card = 2 → e ⊆ X₀' →
      ι_ref '' zhSimplexCarrier K'.n e ⊆ (S_all \ A_open) ∪ D_neg ∪ D_pos := by
    intro t' ht' e het' he2 heX
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSimp_post t' ht' e het' he_ne heX with h1 | h2 | h3
    · exact fun w hw => Or.inl (Or.inl (h1 hw))
    · exact fun w hw => Or.inl (Or.inr (h2 hw))
    · exact fun w hw => Or.inr (h3 hw)

  have hMemX_ref : ∀ v : Fin K'.n, v ∈ X₀_ref ↔ ι_ref (Pi.single v 1) ∈ S_all := by
    intro v
    change v ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref ↔ ι_ref (Pi.single v 1) ∈ S_all
    simp only [fc1saX0Ref, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl

  have hEdgeMaps_ref : ∀ t' ∈ K'.tets, ∀ e ⊆ zhTetFinset t', e.card = 2 → e ⊆ X₀_ref →
      ι_ref '' zhSimplexCarrier K'.n e ⊆ S_all := by
    intro t' ht' e het' he2 heX
    exact hSimp_ref t' ht' e het' (Finset.card_pos.mp (by omega)) heX

  obtain ⟨hVertsPost, hChordPost⟩ := hFullness X₀' ((S_all \ A_open) ∪ D_neg ∪ D_pos)
    hMemX_post hCarrPost hEdgeMaps_post
  obtain ⟨hVertsRef, hChordRef⟩ := hFullness X₀_ref S_all
    hMemX_ref hCarrRef hEdgeMaps_ref
  exact ⟨hCarrRef, hCarrPost, hVertsPost, hChordPost, hVertsRef, hChordRef⟩


theorem fc1sacf_presurgery_star_charts_and_surf2 : FC1SACFFlatLinkEngine →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
        E_safe cells_E t_of_cell δ_surg →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      surf2Verts K'.n (fc1SurfTris K' (fc1saX0Ref K₁ X₀₁ K' ι_ref)) =
        fc1saX0Ref K₁ X₀₁ K' ι_ref →
      (∀ f' : Finset (Fin K'.n),
        f' ∈ fc1SurfTris K' (fc1saX0Ref K₁ X₀₁ K' ι_ref) ↔
          (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
           ι_ref '' zhSimplexCarrier K'.n f' ⊆ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁))) →
      ι_ref '' surf2Carrier K'.n (fc1SurfTris K' (fc1saX0Ref K₁ X₀₁ K' ι_ref)) =
        surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) →
      IsClosedCombSurf2 K'.n (fc1SurfTris K' (fc1saX0Ref K₁ X₀₁ K' ι_ref)) :=
by
  have hPillar1 :
      ∀ (N : ℕ) (tris : List (Finset (Fin N))) (x₀ : Fin N),
        IsClosedCombSurf2 N tris →
        x₀ ∈ surf2Verts N tris →
        ∃ cyc : List (Fin N),
          3 ≤ cyc.length ∧
          cyc.Nodup ∧
          x₀ ∉ cyc ∧
          {w : Fin N → ℝ | ∃ f ∈ tris, x₀ ∈ f ∧ w ∈ zhSimplexCarrier N f} =
            {w : Fin N → ℝ | ∃ k : Fin cyc.length,
              w ∈ zhSimplexCarrier N
                {x₀, cyc[k.val]'k.isLt,
                 cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}} := by
    intro N tris x₀ hSurf hx₀
    rcases hSurf with ⟨_, hNodup_tris, hCard3, _, hLinks⟩
    have hLink := hLinks x₀ hx₀
    let lkEdges : List (Finset (Fin N)) :=
      (tris.filter (fun f => decide (x₀ ∈ f))).map (fun f => f \ {x₀})
    let lkVerts : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hConn : IsSimpleGraphConn lkVerts lkEdges := hLink.1
    have hDeg2 : ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := hLink.2
    have hInsert_sdiff : ∀ f : Finset (Fin N), x₀ ∈ f → insert x₀ (f \ {x₀}) = f := by
      intro f hxf
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hxf]
    have hNodup_lk : lkEdges.Nodup := by
      refine (hNodup_tris.filter _).map_on ?_
      intro f₁ hf₁ f₂ hf₂ hEq
      have hx₁ : x₀ ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hx₂ : x₀ ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      calc f₁ = insert x₀ (f₁ \ {x₀}) := (hInsert_sdiff f₁ hx₁).symm
        _ = insert x₀ (f₂ \ {x₀}) := by rw [hEq]
        _ = f₂ := hInsert_sdiff f₂ hx₂
    have hCard2 : ∀ s ∈ lkEdges, s.card = 2 := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
      rcases List.mem_filter.mp hf_filt with ⟨hf_tris, hxf_dec⟩
      have hxf : x₀ ∈ f := of_decide_eq_true hxf_dec
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxf, hCard3 f hf_tris]
    have hx₀_not_s : ∀ s ∈ lkEdges, x₀ ∉ s := by
      intro s hs hxs
      rcases List.mem_map.mp hs with ⟨f, _, rfl⟩
      exact (Finset.mem_sdiff.mp hxs).2 (Finset.mem_singleton_self x₀)
    have hTri_of_edge : ∀ s ∈ lkEdges, insert x₀ s ∈ tris ∧ x₀ ∈ insert x₀ s := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
      rcases List.mem_filter.mp hf_filt with ⟨hf_tris, hxf_dec⟩
      have hxf : x₀ ∈ f := of_decide_eq_true hxf_dec
      rw [hInsert_sdiff f hxf]
      exact ⟨hf_tris, hxf⟩
    let ValidPath : List (Fin N) → Prop := fun p =>
      2 ≤ p.length ∧ p.Nodup ∧
      ∀ (i : ℕ) (hi : i + 1 < p.length),
        ({p[i]'(Nat.lt_of_succ_lt hi), p[i + 1]'hi} : Finset (Fin N)) ∈ lkEdges
    have hLen_le_N : ∀ p : List (Fin N), p.Nodup → p.length ≤ N := by
      intro p hpN
      have h1 : p.toFinset.card = p.length := List.toFinset_card_of_nodup hpN
      have h2 : p.toFinset.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      simpa [h1] using h2
    have hFull_of_eq : ∀ p : List (Fin N), p.Nodup → p.length = N → ∀ w : Fin N, w ∈ p := by
      intro p hpN hEq w
      have hcard : p.toFinset.card = Fintype.card (Fin N) := by
        rw [List.toFinset_card_of_nodup hpN, hEq, Fintype.card_fin]
      have huniv : p.toFinset = Finset.univ := Finset.eq_univ_of_card p.toFinset hcard
      exact List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ w)
    have hExtend : ∀ (rem : ℕ) (p : List (Fin N)),
        ValidPath p → N - p.length ≤ rem →
        ∃ (q : List (Fin N)) (hq : ValidPath q),
          ∀ w : Fin N,
            ({q[q.length - 1]'(by have := hq.1; omega), w} : Finset (Fin N)) ∈ lkEdges →
            w ∈ q := by
      intro rem
      induction rem with
      | zero =>
        intro p hp hrem
        have hp_le : p.length ≤ N := hLen_le_N p hp.2.1
        have hp_eq : p.length = N := by omega
        exact ⟨p, hp, fun w _ => hFull_of_eq p hp.2.1 hp_eq w⟩
      | succ rem ih =>
        intro p hp hrem
        have hp2 : 2 ≤ p.length := hp.1
        let u_last : Fin N := p[p.length - 1]'(by omega)
        by_cases hExt : ∃ w : Fin N, ({u_last, w} : Finset (Fin N)) ∈ lkEdges ∧ w ∉ p
        · rcases hExt with ⟨w, hw_edge, hw_not⟩
          have hp_lt_N : p.length < N := by
            have hp_le : p.length ≤ N := hLen_le_N p hp.2.1
            rcases lt_or_eq_of_le hp_le with hlt | heq
            · exact hlt
            · exact False.elim (hw_not (hFull_of_eq p hp.2.1 heq w))
          let p' : List (Fin N) := p ++ [w]
          have hp'_len : p'.length = p.length + 1 := by simp [p']
          have hp'_nodup : p'.Nodup := by
            refine List.nodup_append.mpr ⟨hp.2.1, List.nodup_singleton w, ?_⟩
            intro x hx y hy hxy
            rw [List.mem_singleton.mp hy] at hxy
            exact hw_not (hxy ▸ hx)
          have hp'_valid : ValidPath p' := by
            refine ⟨by omega, hp'_nodup, ?_⟩
            intro i hi
            rw [hp'_len] at hi
            by_cases hi_lt : i + 1 < p.length
            · have h1 : p'[i]'(Nat.lt_of_succ_lt (by rw [hp'_len]; exact hi)) =
                  p[i]'(Nat.lt_of_succ_lt hi_lt) :=
                List.getElem_append_left (Nat.lt_of_succ_lt hi_lt)
              have h2 : p'[i + 1]'(by rw [hp'_len]; exact hi) = p[i + 1]'hi_lt :=
                List.getElem_append_left hi_lt
              rw [h1, h2]
              exact hp.2.2 i hi_lt
            · have hi_eq : i = p.length - 1 := by omega
              have h1 : p'[i]'(Nat.lt_of_succ_lt (by rw [hp'_len]; exact hi)) = u_last := by
                have hleft : p'[i]'(Nat.lt_of_succ_lt (by rw [hp'_len]; exact hi)) =
                    p[i]'(by omega) :=
                  List.getElem_append_left (by omega)
                rw [hleft]
                dsimp [u_last]
                congr 1
              have h2 : p'[i + 1]'(by rw [hp'_len]; exact hi) = w := by
                have hright : p'[i + 1]'(by rw [hp'_len]; exact hi) =
                    [w][i + 1 - p.length]'(by simp; omega) :=
                  List.getElem_append_right (by omega)
                have h0 : i + 1 - p.length = 0 := by omega
                simpa [h0] using hright
              rw [h1, h2]
              exact hw_edge
          exact ih p' hp'_valid (by omega)
        · refine ⟨p, hp, ?_⟩
          intro w hw_e
          by_contra hw_not
          exact hExt ⟨w, hw_e, hw_not⟩
    rcases hConn.1 with ⟨u₀, hu₀⟩
    rcases (Finset.mem_filter.mp hu₀).2 with ⟨s₀, hs₀, _⟩
    rcases Finset.card_eq_two.mp (hCard2 s₀ hs₀) with ⟨a₀, b₀, hab₀, rfl⟩
    let p₀ : List (Fin N) := [a₀, b₀]
    have hp₀ : ValidPath p₀ := by
      refine ⟨by simp [p₀], ?_, ?_⟩
      · simp [p₀, hab₀]
      · intro i hi
        have hi0 : i = 0 := by simp [p₀] at hi; omega
        subst hi0
        simpa [p₀] using hs₀
    obtain ⟨q, hq, hMax⟩ := hExtend N p₀ hp₀ (by omega)
    let m : ℕ := q.length
    have hm2 : 2 ≤ m := hq.1
    let u_last : Fin N := q[m - 1]'(by omega)
    let u_prev : Fin N := q[m - 2]'(by omega)
    have he_prev : ({u_prev, u_last} : Finset (Fin N)) ∈ lkEdges := by
      have hstep := hq.2.2 (m - 2) (by change (m - 2) + 1 < m; omega)
      have hul : q[(m - 2) + 1]'(by change (m - 2) + 1 < m; omega) = u_last := by
        dsimp [u_last]
        congr 1
        omega
      rwa [hul] at hstep
    have hu_last_lk : u_last ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u_prev, u_last}, he_prev, by simp⟩
    let inc_last := lkEdges.filter (fun s => decide (u_last ∈ s))
    have hInc_nodup : inc_last.Nodup := hNodup_lk.filter _
    have hInc_len : inc_last.length = 2 := hDeg2 u_last hu_last_lk
    rcases List.length_eq_two.mp hInc_len with ⟨s₁, s₂, hInc_eq⟩
    have hs12_ne : s₁ ≠ s₂ := by
      rw [hInc_eq] at hInc_nodup
      exact (List.nodup_cons.mp hInc_nodup).1 ∘ fun h => by simp [h]
    have he_prev_inc : ({u_prev, u_last} : Finset (Fin N)) ∈ inc_last :=
      List.mem_filter.mpr ⟨he_prev, decide_eq_true (by simp)⟩
    let s_other : Finset (Fin N) := if ({u_prev, u_last} : Finset (Fin N)) = s₁ then s₂ else s₁
    have hs_other_inc : s_other ∈ inc_last ∧ s_other ≠ {u_prev, u_last} := by
      rw [hInc_eq] at he_prev_inc ⊢
      rcases List.mem_cons.mp he_prev_inc with h_eq1 | h_rest
      · dsimp [s_other]
        rw [if_pos h_eq1, h_eq1]
        exact ⟨by simp, hs12_ne.symm⟩
      · have h_eq2 : ({u_prev, u_last} : Finset (Fin N)) = s₂ := by simpa using h_rest
        have h_ne1 : ({u_prev, u_last} : Finset (Fin N)) ≠ s₁ := by
          rw [h_eq2]; exact hs12_ne.symm
        dsimp [s_other]
        rw [if_neg h_ne1, h_eq2]
        exact ⟨by simp, hs12_ne⟩
    have hs_other_lk : s_other ∈ lkEdges := (List.mem_filter.mp hs_other_inc.1).1
    have hu_in_other : u_last ∈ s_other := of_decide_eq_true (List.mem_filter.mp hs_other_inc.1).2
    have hCard_erase : (s_other.erase u_last).card = 1 := by
      rw [Finset.card_erase_of_mem hu_in_other, hCard2 s_other hs_other_lk]
    rcases Finset.card_eq_one.mp hCard_erase with ⟨w_star, hw_erase⟩
    have hw_mem_erase : w_star ∈ s_other.erase u_last := by rw [hw_erase]; simp
    have hw_ne_last : w_star ≠ u_last := (Finset.mem_erase.mp hw_mem_erase).1
    have hs_other_pair : s_other = {u_last, w_star} := by
      calc s_other = insert u_last (s_other.erase u_last) := (Finset.insert_erase hu_in_other).symm
        _ = insert u_last {w_star} := by rw [hw_erase]
        _ = {u_last, w_star} := rfl
    have hw_ne_prev : w_star ≠ u_prev := by
      intro hEq
      apply hs_other_inc.2
      rw [hs_other_pair, hEq, Finset.pair_comm]
    have hw_in_q : w_star ∈ q := by
      apply hMax w_star
      rw [← hs_other_pair]
      exact hs_other_lk
    rcases List.mem_iff_getElem.mp hw_in_q with ⟨i₀, hi₀, hqi₀⟩
    have hi₀_ne_last : i₀ ≠ m - 1 := by
      intro hEq
      apply hw_ne_last
      rw [← hqi₀]
      dsimp [u_last]
      congr 1
    have hi₀_ne_prev : i₀ ≠ m - 2 := by
      intro hEq
      apply hw_ne_prev
      rw [← hqi₀]
      dsimp [u_prev]
      congr 1
    have hi₀_bound : i₀ + 3 ≤ m := by
      change i₀ < m at hi₀
      omega
    let cyc : List (Fin N) := q.drop i₀
    let K : ℕ := cyc.length
    have hK_eq : K = m - i₀ := by simp [K, cyc, m]
    have hK3 : 3 ≤ K := by omega
    have hNodup_cyc : cyc.Nodup := hq.2.1.sublist (List.drop_sublist i₀ q)
    have hCyc_edge : ∀ k : Fin K,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % K]'(Nat.mod_lt _ (by omega))} : Finset (Fin N)) ∈ lkEdges := by
      intro k
      by_cases hk1 : k.val + 1 < K
      · have hmod : (k.val + 1) % K = k.val + 1 := Nat.mod_eq_of_lt hk1
        have h0 : cyc[k.val]'k.isLt = q[i₀ + k.val]'(by omega) := by simp [cyc]
        have h1 : cyc[(k.val + 1) % K]'(Nat.mod_lt _ (by omega)) =
            q[i₀ + k.val + 1]'(by omega) := by
          simp [cyc, hmod, Nat.add_assoc]
        rw [h0, h1]
        exact hq.2.2 (i₀ + k.val) (by omega)
      · have hk_last : k.val + 1 = K := by have := k.isLt; omega
        have hmod : (k.val + 1) % K = 0 := by rw [hk_last, Nat.mod_self]
        have h0 : cyc[k.val]'k.isLt = u_last := by
          have hd : cyc[k.val]'k.isLt = q[i₀ + k.val]'(by omega) := by simp [cyc]
          rw [hd]
          dsimp [u_last]
          congr 1
          omega
        have h1 : cyc[(k.val + 1) % K]'(Nat.mod_lt _ (by omega)) = w_star := by
          have hd : cyc[(k.val + 1) % K]'(Nat.mod_lt _ (by omega)) = cyc[0]'(by omega) := by
            congr 1
          rw [hd]
          dsimp [cyc]
          simpa using hqi₀
        rw [h0, h1, ← hs_other_pair]
        exact hs_other_lk
    have hx₀_not_cyc : x₀ ∉ cyc := by
      intro hx_in
      rcases List.mem_iff_getElem.mp hx_in with ⟨r, hr, hcr⟩
      have he := hCyc_edge ⟨r, hr⟩
      exact hx₀_not_s _ he (Finset.mem_insert.mpr (Or.inl hcr.symm))
    have hCyc_sub_lk : ∀ v ∈ cyc, v ∈ lkVerts := by
      intro v hv
      rcases List.mem_iff_getElem.mp hv with ⟨r, hr, hcr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hCyc_edge ⟨r, hr⟩,
        Finset.mem_insert.mpr (Or.inl hcr.symm)⟩
    have hInc_at_cyc : ∀ (k : Fin K) (s : Finset (Fin N)),
        s ∈ lkEdges → cyc[k.val]'k.isLt ∈ s →
        ∃ j : Fin K, s = {cyc[j.val]'j.isLt, cyc[(j.val + 1) % K]'(Nat.mod_lt _ (by omega))} := by
      intro k s hs_lk hvk_s
      let kp_val : ℕ := (k.val + K - 1) % K
      have hkp_lt : kp_val < K := Nat.mod_lt _ (by omega)
      let kp : Fin K := ⟨kp_val, hkp_lt⟩
      have hkp_succ : (kp.val + 1) % K = k.val := by
        dsimp [kp, kp_val]
        by_cases hk0 : k.val = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K),
            show K - 1 + 1 = K by omega, Nat.mod_self]
        · have hrew : k.val + K - 1 = (k.val - 1) + K := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < K),
            show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      let kn_val : ℕ := (k.val + 1) % K
      have hkn_lt : kn_val < K := Nat.mod_lt _ (by omega)
      have hkp_ne_k : kp.val ≠ k.val := by
        dsimp [kp, kp_val]
        by_cases hk0 : k.val = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K)]; omega
        · rw [show k.val + K - 1 = (k.val - 1) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k.val - 1 < K)]; omega
      have hkp_ne_kn : kp.val ≠ kn_val := by
        dsimp [kp, kp_val, kn_val]
        by_cases hk0 : k.val = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K),
            Nat.mod_eq_of_lt (by omega : 1 < K)]; omega
        · rw [show k.val + K - 1 = (k.val - 1) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k.val - 1 < K)]
          by_cases hklast : k.val + 1 = K
          · rw [hklast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < K)]; omega
      let vk : Fin N := cyc[k.val]'k.isLt
      let e_p : Finset (Fin N) := {cyc[kp.val]'kp.isLt, cyc[(kp.val + 1) % K]'(Nat.mod_lt _ (by omega))}
      let e_n : Finset (Fin N) := {cyc[k.val]'k.isLt, cyc[kn_val]'hkn_lt}
      have hvk_eq : cyc[(kp.val + 1) % K]'(Nat.mod_lt _ (by omega)) = vk := by
        dsimp [vk]; congr 1
      have hep_ne_en : e_p ≠ e_n := by
        intro hEq
        have hmem : cyc[kp.val]'kp.isLt ∈ e_n := by
          rw [← hEq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hkp_ne_k ((hNodup_cyc.getElem_inj_iff).mp h1)
        · have h2' : cyc[kp.val]'kp.isLt = cyc[kn_val]'hkn_lt := Finset.mem_singleton.mp h2
          exact hkp_ne_kn ((hNodup_cyc.getElem_inj_iff).mp h2')
      let inc_k := lkEdges.filter (fun g => decide (vk ∈ g))
      have hInck_nodup : inc_k.Nodup := hNodup_lk.filter _
      have hInck_len : inc_k.length = 2 := hDeg2 vk (hCyc_sub_lk vk (List.getElem_mem k.isLt))
      rcases List.length_eq_two.mp hInck_len with ⟨a₁, a₂, hInck_eq⟩
      have hep_in : e_p ∈ inc_k :=
        List.mem_filter.mpr ⟨hCyc_edge kp, decide_eq_true (by dsimp [e_p]; rw [hvk_eq]; simp)⟩
      have hen_in : e_n ∈ inc_k :=
        List.mem_filter.mpr ⟨hCyc_edge k, decide_eq_true (by dsimp [e_n, vk]; simp)⟩
      have hs_in : s ∈ inc_k :=
        List.mem_filter.mpr ⟨hs_lk, decide_eq_true hvk_s⟩
      rw [hInck_eq] at hep_in hen_in hs_in
      have hs_or : s = e_p ∨ s = e_n := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hep_in hen_in hs_in
        rcases hs_in with hs1 | hs2
        · rcases hep_in with hp1 | hp2
          · exact Or.inl (hs1.trans hp1.symm)
          · rcases hen_in with hn1 | hn2
            · exact Or.inr (hs1.trans hn1.symm)
            · exact False.elim (hep_ne_en (hp2.trans hn2.symm))
        · rcases hep_in with hp1 | hp2
          · rcases hen_in with hn1 | hn2
            · exact False.elim (hep_ne_en (hp1.trans hn1.symm))
            · exact Or.inr (hs2.trans hn2.symm)
          · exact Or.inl (hs2.trans hp2.symm)
      rcases hs_or with rfl | rfl
      · exact ⟨kp, rfl⟩
      · exact ⟨k, rfl⟩
    have hAll_lk_in_cyc : ∀ v ∈ lkVerts, v ∈ cyc := by
      intro v hv
      let v₀ : Fin N := cyc[0]'(by omega)
      have hv₀_cyc : v₀ ∈ cyc := List.getElem_mem (by omega)
      have hv₀_lk : v₀ ∈ lkVerts := hCyc_sub_lk v₀ hv₀_cyc
      have hRT := hConn.2 v₀ hv₀_lk v hv
      clear hv
      induction hRT with
      | refl => exact hv₀_cyc
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs_lk, ha_s, hb_s⟩
        rcases List.mem_iff_getElem.mp ih with ⟨r, hr, hcr⟩
        obtain ⟨j, rfl⟩ := hInc_at_cyc ⟨r, hr⟩ s hs_lk (hcr ▸ ha_s)
        rcases Finset.mem_insert.mp hb_s with rfl | hb_sing
        · exact List.getElem_mem j.isLt
        · rw [Finset.mem_singleton.mp hb_sing]
          exact List.getElem_mem (Nat.mod_lt _ (by omega))
    refine ⟨cyc, hK3, hNodup_cyc, hx₀_not_cyc, ?_⟩
    ext w
    constructor
    · rintro ⟨f, hf_tris, hxf, hw_f⟩
      have hs_lk : f \ {x₀} ∈ lkEdges :=
        List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_tris, decide_eq_true hxf⟩, rfl⟩
      have hs_pos : 0 < (f \ {x₀}).card := by rw [hCard2 _ hs_lk]; omega
      rcases Finset.card_pos.mp hs_pos with ⟨u, hu_s⟩
      have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {x₀}, hs_lk, hu_s⟩
      rcases List.mem_iff_getElem.mp (hAll_lk_in_cyc u hu_lk) with ⟨r, hr, hcr⟩
      obtain ⟨j, hj_eq⟩ := hInc_at_cyc ⟨r, hr⟩ (f \ {x₀}) hs_lk (hcr ▸ hu_s)
      have hf_eq : f = {x₀, cyc[j.val]'j.isLt, cyc[(j.val + 1) % K]'(Nat.mod_lt _ (by omega))} := by
        calc f = insert x₀ (f \ {x₀}) := (hInsert_sdiff f hxf).symm
          _ = {x₀, cyc[j.val]'j.isLt, cyc[(j.val + 1) % K]'(Nat.mod_lt _ (by omega))} := by
              rw [hj_eq]
      exact ⟨j, hf_eq ▸ hw_f⟩
    · rintro ⟨k, hw_k⟩
      have he_lk := hCyc_edge k
      obtain ⟨hf_tris, hxf⟩ := hTri_of_edge _ he_lk
      exact ⟨_, hf_tris, hxf, hw_k⟩
  have hPillar2 :
      ∀ (N : ℕ) (x₀ : Fin N) (cyc : List (Fin N)),
        3 ≤ cyc.length →
        cyc.Nodup →
        x₀ ∉ cyc →
        let Star_cyc : Set (Fin N → ℝ) :=
          {w : Fin N → ℝ | ∃ k : Fin cyc.length,
            w ∈ zhSimplexCarrier N
              {x₀, cyc[k.val]'k.isLt,
               cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}}
        ∃ (L : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ)) (Φ : ℝ × ℝ → (Fin N → ℝ)),
          Continuous Φ ∧
          L (Pi.single x₀ 1) = (0, 0) ∧
          Φ (0, 0) = Pi.single x₀ 1 ∧
          (∀ w ∈ Star_cyc, Φ (L w) = w) ∧
          (∀ p : ℝ × ℝ, |p.1| < 1 / 4 → |p.2| < 1 / 4 → Φ p ∈ Star_cyc ∧ L (Φ p) = p) := by
    intro N x₀ cyc hLen hNodup hx₀_not Star_cyc
    let m : ℕ := cyc.length
    have hm3 : 3 ≤ m := hLen
    let M : ℕ := m - 2
    have hM_pos : 0 < M := by omega
    have hm_eq : m = M + 2 := by omega
    have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hMr_ne : (M : ℝ) ≠ 0 := ne_of_gt hMr_pos
    let Q_vert : Fin m → ℝ × ℝ := fun k =>
      if k.val = 0 then (0, -1)
      else (1 - 2 * ((k.val - 1 : ℕ) : ℝ) / (M : ℝ), 1)
    let L : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun w => ∑ k : Fin m, w (cyc[k.val]'k.isLt) • Q_vert k
        map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hCyc_ne_x₀ : ∀ k : Fin m, cyc[k.val]'k.isLt ≠ x₀ := by
      intro k hEq
      exact hx₀_not (hEq ▸ List.getElem_mem k.isLt)
    have hCyc_inj : Function.Injective (fun k : Fin m => cyc[k.val]'k.isLt) := by
      intro i j hEq
      exact Fin.ext ((hNodup.getElem_inj_iff).mp hEq)
    have hL_x₀ : L (Pi.single x₀ 1) = (0, 0) := by
      change (∑ k : Fin m, ((Pi.single x₀ (1 : ℝ) : Fin N → ℝ) (cyc[k.val]'k.isLt)) • Q_vert k) = (0, 0)
      have h0 : ∀ k : Fin m,
          ((Pi.single x₀ (1 : ℝ) : Fin N → ℝ) (cyc[k.val]'k.isLt)) • Q_vert k = 0 := by
        intro k
        rw [Pi.single_eq_of_ne (hCyc_ne_x₀ k), zero_smul]
      simp [h0]
      rfl
    have hL_cyc : ∀ j : Fin m, L (Pi.single (cyc[j.val]'j.isLt) 1) = Q_vert j := by
      intro j
      change (∑ k : Fin m,
        ((Pi.single (cyc[j.val]'j.isLt) (1 : ℝ) : Fin N → ℝ) (cyc[k.val]'k.isLt)) • Q_vert k) = Q_vert j
      rw [Fintype.sum_eq_single j]
      · simp
      · intro k hkj
        rw [Pi.single_eq_of_ne (fun hEq => hkj (hCyc_inj hEq)), zero_smul]
    let y_top : ℝ × ℝ → ℝ := fun p => max p.2 |p.1|
    let c_bot : ℝ × ℝ → ℝ := fun p => y_top p - p.2
    let S_val : ℝ × ℝ → ℝ := fun p => ((M : ℝ) / 2) * (y_top p - p.1)
    let w_cyc : Fin m → ℝ × ℝ → ℝ := fun k p =>
      if k.val = 0 then c_bot p
      else max 0 (y_top p - |S_val p - ((k.val - 1 : ℕ) : ℝ) * y_top p|)
    let c_ctr : ℝ × ℝ → ℝ := fun p => 1 - ∑ k : Fin m, w_cyc k p
    let Φ : ℝ × ℝ → (Fin N → ℝ) := fun p =>
      c_ctr p • Pi.single x₀ 1 + ∑ k : Fin m, w_cyc k p • Pi.single (cyc[k.val]'k.isLt) 1
    have hCont_ytop : Continuous y_top := continuous_snd.max continuous_fst.abs
    have hCont_cbot : Continuous c_bot := hCont_ytop.sub continuous_snd
    have hCont_Sval : Continuous S_val := continuous_const.mul (hCont_ytop.sub continuous_fst)
    have hCont_wcyc : ∀ k : Fin m, Continuous (w_cyc k) := by
      intro k
      dsimp [w_cyc]
      split_ifs
      · exact hCont_cbot
      · exact continuous_const.max
          (hCont_ytop.sub (hCont_Sval.sub (continuous_const.mul hCont_ytop)).abs)
    have hCont_cctr : Continuous c_ctr :=
      continuous_const.sub (continuous_finset_sum _ fun k _ => hCont_wcyc k)
    have hCont_Φ : Continuous Φ :=
      (hCont_cctr.smul continuous_const).add
        (continuous_finset_sum _ fun k _ => (hCont_wcyc k).smul continuous_const)
    have hΦ_0 : Φ (0, 0) = Pi.single x₀ 1 := by
      have hy0 : y_top (0, 0) = 0 := by simp [y_top]
      have hc0 : c_bot (0, 0) = 0 := by simp [c_bot, hy0]
      have hS0 : S_val (0, 0) = 0 := by simp [S_val, hy0]
      have hw0 : ∀ k : Fin m, w_cyc k (0, 0) = 0 := by
        intro k
        dsimp [w_cyc]
        split_ifs <;> simp [hy0, hc0, hS0]
      have hctr0 : c_ctr (0, 0) = 1 := by simp [c_ctr, hw0]
      dsimp [Φ]
      simp [hw0, hctr0]
    have hPhi_x₀ : ∀ p : ℝ × ℝ, Φ p x₀ = c_ctr p := by
      intro p
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hsum0 : ∑ k : Fin m,
          w_cyc k p * (Pi.single (cyc[k.val]'k.isLt) (1 : ℝ) : Fin N → ℝ) x₀ = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Pi.single_eq_of_ne (Ne.symm (hCyc_ne_x₀ k)), mul_zero]
      rw [hsum0, Pi.single_eq_same, mul_one, add_zero]
    have hPhi_cyc : ∀ (p : ℝ × ℝ) (i : Fin m), Φ p (cyc[i.val]'i.isLt) = w_cyc i p := by
      intro p i
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [Pi.single_eq_of_ne (hCyc_ne_x₀ i), mul_zero, zero_add]
      rw [Fintype.sum_eq_single i]
      · rw [Pi.single_eq_same, mul_one]
      · intro k hki
        rw [Pi.single_eq_of_ne (fun hEq => hki (hCyc_inj hEq.symm)), mul_zero]
    have hPhi_out : ∀ (p : ℝ × ℝ) (u : Fin N),
        u ≠ x₀ → (∀ i : Fin m, u ≠ cyc[i.val]'i.isLt) → Φ p u = 0 := by
      intro p u hux hu_cyc
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [Pi.single_eq_of_ne hux, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_eq_of_ne (hu_cyc k), mul_zero]
    have hLeft : ∀ w ∈ Star_cyc, Φ (L w) = w := by
      rintro w ⟨k₀, hw_nn, hw_sum1, hw_supp⟩
      let k₁ : Fin m := ⟨(k₀.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hk01 : k₀ ≠ k₁ := by
        intro hEq
        have hv : k₀.val = (k₀.val + 1) % m := congrArg Fin.val hEq
        by_cases hlt : k₀.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hlast : k₀.val + 1 = m := by have := k₀.isLt; omega
          rw [hlast, Nat.mod_self] at hv; omega
      have hw_other : ∀ i : Fin m, i ≠ k₀ → i ≠ k₁ → w (cyc[i.val]'i.isLt) = 0 := by
        intro i hi0 hi1
        apply hw_supp
        intro hmem
        rcases Finset.mem_insert.mp hmem with h_x | h_rest
        · exact hCyc_ne_x₀ i h_x
        · rcases Finset.mem_insert.mp h_rest with h_0 | h_1
          · exact hi0 (hCyc_inj h_0)
          · exact hi1 (hCyc_inj (Finset.mem_singleton.mp h_1))
      have hLw_eq : L w = w (cyc[k₀.val]'k₀.isLt) • Q_vert k₀ +
          w (cyc[k₁.val]'k₁.isLt) • Q_vert k₁ := by
        change (∑ i : Fin m, w (cyc[i.val]'i.isLt) • Q_vert i) = _
        rw [← Fintype.sum_subset (s := ({k₀, k₁} : Finset (Fin m))), Finset.sum_pair hk01]
        intro i hi_ne
        by_contra hi_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
        exact hi_ne (by rw [hw_other i hi_not.1 hi_not.2, zero_smul])
      have hw_match : ∀ i : Fin m, w_cyc i (L w) = w (cyc[i.val]'i.isLt) := by
        let a : ℝ := w (cyc[k₀.val]'k₀.isLt)
        let b : ℝ := w (cyc[k₁.val]'k₁.isLt)
        have ha0 : 0 ≤ a := hw_nn _
        have hb0 : 0 ≤ b := hw_nn _
        by_cases hk0_zero : k₀.val = 0
        · have hk1_val : k₁.val = 1 := by
            dsimp [k₁]; rw [hk0_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
          have hQ0 : Q_vert k₀ = (0, -1) := by dsimp [Q_vert]; rw [if_pos hk0_zero]
          have hQ1 : Q_vert k₁ = (1, 1) := by
            dsimp [Q_vert]; rw [if_neg (by omega : k₁.val ≠ 0), hk1_val]; norm_num
          have hLw_p : L w = (b, b - a) := by
            rw [hLw_eq, hQ0, hQ1]; change a • ((0 : ℝ), (-1 : ℝ)) + b • ((1 : ℝ), (1 : ℝ)) = _
            ext <;> dsimp <;> ring
          have hy_eq : y_top (L w) = b := by
            rw [hLw_p]; dsimp [y_top]; rw [abs_of_nonneg hb0]; exact max_eq_right (by linarith)
          have hc_eq : c_bot (L w) = a := by
            dsimp [c_bot]; rw [hy_eq, hLw_p]; dsimp; ring
          have hS_eq : S_val (L w) = 0 := by
            dsimp [S_val]; rw [hy_eq, hLw_p]; dsimp; ring
          intro i
          by_cases hi0 : i.val = 0
          · have hi_k0 : i = k₀ := Fin.ext (hi0.trans hk0_zero.symm)
            have hLHS : w_cyc i (L w) = a := by dsimp [w_cyc]; rw [if_pos hi0, hc_eq]
            rw [hLHS, hi_k0]
          · by_cases hi1 : i.val = 1
            · have hi_k1 : i = k₁ := Fin.ext (hi1.trans hk1_val.symm)
              have hLHS : w_cyc i (L w) = b := by
                dsimp [w_cyc]; rw [if_neg hi0, hy_eq, hS_eq, hi1]; simp [hb0]
              rw [hLHS, hi_k1]
            · have hi_ge2 : 2 ≤ i.val := by omega
              have hi_ne0 : i ≠ k₀ := fun h => hi0 (by rw [h, hk0_zero])
              have hi_ne1 : i ≠ k₁ := fun h => hi1 (by rw [h, hk1_val])
              rw [hw_other i hi_ne0 hi_ne1]
              dsimp [w_cyc]; rw [if_neg hi0, hy_eq, hS_eq]
              have hj1 : (1 : ℝ) ≤ ((i.val - 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ i.val - 1 by omega)
              have hprod : b ≤ ((i.val - 1 : ℕ) : ℝ) * b := by nlinarith
              have habs : |0 - ((i.val - 1 : ℕ) : ℝ) * b| = ((i.val - 1 : ℕ) : ℝ) * b := by
                rw [zero_sub, abs_neg, abs_of_nonneg (by nlinarith)]
              rw [habs]
              exact max_eq_left (by linarith)
        · by_cases hk0_last : k₀.val = m - 1
          · have hk0_sub : k₀.val - 1 = M := by omega
            have hk1_val : k₁.val = 0 := by
              dsimp [k₁]; rw [hk0_last, show m - 1 + 1 = m by omega, Nat.mod_self]
            have hQ0 : Q_vert k₀ = (-1, 1) := by
              dsimp [Q_vert]
              rw [if_neg hk0_zero, hk0_sub, mul_div_assoc, div_self hMr_ne]
              ext <;> dsimp <;> ring
            have hQ1 : Q_vert k₁ = (0, -1) := by dsimp [Q_vert]; rw [if_pos hk1_val]
            have hLw_p : L w = (-a, a - b) := by
              rw [hLw_eq, hQ0, hQ1]; change a • ((-1 : ℝ), (1 : ℝ)) + b • ((0 : ℝ), (-1 : ℝ)) = _
              ext <;> dsimp <;> ring
            have hy_eq : y_top (L w) = a := by
              rw [hLw_p]; dsimp [y_top]; rw [abs_neg, abs_of_nonneg ha0]
              exact max_eq_right (by linarith)
            have hc_eq : c_bot (L w) = b := by
              dsimp [c_bot]; rw [hy_eq, hLw_p]; dsimp; ring
            have hS_eq : S_val (L w) = (M : ℝ) * a := by
              dsimp [S_val]; rw [hy_eq, hLw_p]; dsimp; ring
            intro i
            by_cases hi0 : i.val = 0
            · have hi_k1 : i = k₁ := Fin.ext (hi0.trans hk1_val.symm)
              have hLHS : w_cyc i (L w) = b := by dsimp [w_cyc]; rw [if_pos hi0, hc_eq]
              rw [hLHS, hi_k1]
            · by_cases hilast : i.val = m - 1
              · have hi_k0 : i = k₀ := Fin.ext (hilast.trans hk0_last.symm)
                have hi_sub : i.val - 1 = M := by omega
                have hLHS : w_cyc i (L w) = a := by
                  dsimp [w_cyc]; rw [if_neg hi0, hy_eq, hS_eq, hi_sub]; simp [ha0]
                rw [hLHS, hi_k0]
              · have hi_lt : i.val - 1 < M := by have := i.isLt; omega
                have hi_ne0 : i ≠ k₀ := fun h => hilast (by rw [h, hk0_last])
                have hi_ne1 : i ≠ k₁ := fun h => hi0 (by rw [h, hk1_val])
                rw [hw_other i hi_ne0 hi_ne1]
                dsimp [w_cyc]; rw [if_neg hi0, hy_eq, hS_eq]
                have hj_le : ((i.val - 1 : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
                  exact_mod_cast (show (i.val - 1) + 1 ≤ M by omega)
                have hdiff_ge : a ≤ (M : ℝ) * a - ((i.val - 1 : ℕ) : ℝ) * a := by nlinarith
                have habs : |(M : ℝ) * a - ((i.val - 1 : ℕ) : ℝ) * a| =
                    (M : ℝ) * a - ((i.val - 1 : ℕ) : ℝ) * a :=
                  abs_of_nonneg (by linarith)
                rw [habs]
                exact max_eq_left (by linarith)
          · let r : ℕ := k₀.val - 1
            have hr_lt : r < M := by have := k₀.isLt; omega
            have hk0_r : k₀.val = r + 1 := by omega
            have hk1_r : k₁.val = r + 2 := by
              dsimp [k₁]; rw [hk0_r, show r + 1 + 1 = r + 2 by omega,
                Nat.mod_eq_of_lt (by omega : r + 2 < m)]
            have hk1_ne0 : k₁.val ≠ 0 := by omega
            let x₀_c : ℝ := 1 - 2 * (r : ℝ) / (M : ℝ)
            let x₁_c : ℝ := 1 - 2 * ((r + 1 : ℕ) : ℝ) / (M : ℝ)
            have hQ0 : Q_vert k₀ = (x₀_c, 1) := by
              dsimp [Q_vert, x₀_c]; rw [if_neg hk0_zero, show k₀.val - 1 = r from rfl]
            have hQ1 : Q_vert k₁ = (x₁_c, 1) := by
              dsimp [Q_vert, x₁_c]; rw [if_neg hk1_ne0, show k₁.val - 1 = r + 1 by omega]
            have hLw_p : L w = (a * x₀_c + b * x₁_c, a + b) := by
              rw [hLw_eq, hQ0, hQ1]; change a • (x₀_c, (1 : ℝ)) + b • (x₁_c, (1 : ℝ)) = _
              ext <;> dsimp <;> ring
            have hr_le_M : (r : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr_lt)
            have hx0_bnd : -1 ≤ x₀_c ∧ x₀_c ≤ 1 := by
              dsimp [x₀_c]
              have hd0 : 0 ≤ 2 * (r : ℝ) / (M : ℝ) :=
                div_nonneg (by positivity) (le_of_lt hMr_pos)
              have hd2 : 2 * (r : ℝ) / (M : ℝ) ≤ 2 :=
                (div_le_iff₀ hMr_pos).mpr (by linarith)
              exact ⟨by linarith, by linarith⟩
            have hx1_bnd : -1 ≤ x₁_c ∧ x₁_c ≤ 1 := by
              dsimp [x₁_c]
              have hd0 : 0 ≤ 2 * ((r + 1 : ℕ) : ℝ) / (M : ℝ) :=
                div_nonneg (by positivity) (le_of_lt hMr_pos)
              have hd2 : 2 * ((r + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 2 := by
                rw [div_le_iff₀ hMr_pos]
                push_cast
                linarith
              exact ⟨by linarith, by linarith⟩
            have habs_x : |a * x₀_c + b * x₁_c| ≤ a + b := by
              refine abs_le.mpr ⟨?_, ?_⟩
              · nlinarith [hx0_bnd.1, hx1_bnd.1]
              · nlinarith [hx0_bnd.2, hx1_bnd.2]
            have hy_eq : y_top (L w) = a + b := by
              rw [hLw_p]; dsimp [y_top]; exact max_eq_left habs_x
            have hc_eq : c_bot (L w) = 0 := by
              dsimp [c_bot]; rw [hy_eq, hLw_p]; dsimp; ring
            have hS_eq : S_val (L w) = (r : ℝ) * (a + b) + b := by
              dsimp [S_val, x₀_c, x₁_c] at *
              rw [hy_eq, hLw_p]
              dsimp [x₀_c, x₁_c]
              push_cast
              field_simp
              ring
            intro i
            by_cases hi0 : i.val = 0
            · have hi_ne0 : i ≠ k₀ := fun h => hk0_zero (by rw [← h, hi0])
              have hi_ne1 : i ≠ k₁ := fun h => hk1_ne0 (by rw [← h, hi0])
              rw [hw_other i hi_ne0 hi_ne1]
              dsimp [w_cyc]; rw [if_pos hi0, hc_eq]
            · let j : ℕ := i.val - 1
              have hi_j : i.val = j + 1 := by omega
              dsimp [w_cyc]
              rw [if_neg hi0, hy_eq, hS_eq, show i.val - 1 = j from rfl]
              by_cases hj_r : j = r
              · have hi_k0 : i = k₀ := Fin.ext (by omega)
                have hsub : (r : ℝ) * (a + b) + b - (j : ℝ) * (a + b) = b := by
                  rw [hj_r]; ring
                rw [hsub, abs_of_nonneg hb0, show a + b - b = a by ring, max_eq_right ha0, hi_k0]
              · by_cases hj_r1 : j = r + 1
                · have hi_k1 : i = k₁ := Fin.ext (by omega)
                  have hsub : (r : ℝ) * (a + b) + b - (j : ℝ) * (a + b) = -a := by
                    rw [hj_r1]; push_cast; ring
                  rw [hsub, abs_neg, abs_of_nonneg ha0, show a + b - a = b by ring,
                    max_eq_right hb0, hi_k1]
                · have hi_ne0 : i ≠ k₀ := fun h => hj_r (by have := congrArg Fin.val h; omega)
                  have hi_ne1 : i ≠ k₁ := fun h => hj_r1 (by have := congrArg Fin.val h; omega)
                  rw [hw_other i hi_ne0 hi_ne1]
                  by_cases hj_lt : j < r
                  · have hrj : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj_lt)
                    have hge : a + b ≤ (r : ℝ) * (a + b) + b - (j : ℝ) * (a + b) := by nlinarith
                    have habs : |(r : ℝ) * (a + b) + b - (j : ℝ) * (a + b)| =
                        (r : ℝ) * (a + b) + b - (j : ℝ) * (a + b) :=
                      abs_of_nonneg (by linarith)
                    rw [habs]
                    exact max_eq_left (by linarith)
                  · have hr2_le : (r : ℝ) + 2 ≤ (j : ℝ) := by
                      exact_mod_cast (show r + 2 ≤ j by omega)
                    have hle : (r : ℝ) * (a + b) + b - (j : ℝ) * (a + b) ≤ -(a + b) := by nlinarith
                    have habs : a + b ≤ |(r : ℝ) * (a + b) + b - (j : ℝ) * (a + b)| :=
                      le_abs.mpr (Or.inr (by linarith))
                    exact max_eq_left (by linarith)
      let V_star : Finset (Fin N) :=
        insert x₀ (Finset.univ.image (fun i : Fin m => cyc[i.val]'i.isLt))
      have hx₀_not_img : x₀ ∉ Finset.univ.image (fun i : Fin m => cyc[i.val]'i.isLt) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi_eq⟩
        exact hCyc_ne_x₀ i hi_eq
      have hsum_V : ∑ u ∈ V_star, w u = 1 := by
        rw [← hw_sum1]
        refine Fintype.sum_subset fun u hu_ne => ?_
        by_contra hu_not
        apply hu_ne
        apply hw_supp
        intro hu_tri
        apply hu_not
        rcases Finset.mem_insert.mp hu_tri with rfl | hu_rest
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          rcases Finset.mem_insert.mp hu_rest with rfl | hu_1
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ k₀)
          · rw [Finset.mem_singleton.mp hu_1]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ k₁)
      have hsum_split : w x₀ + ∑ i : Fin m, w (cyc[i.val]'i.isLt) = 1 := by
        rw [← hsum_V]
        dsimp [V_star]
        rw [Finset.sum_insert hx₀_not_img,
          Finset.sum_image (fun i _ j _ hEq => hCyc_inj hEq)]
      have hc_ctr_eq : c_ctr (L w) = w x₀ := by
        dsimp [c_ctr]
        simp_rw [hw_match]
        linarith
      funext u
      by_cases hux : u = x₀
      · subst hux; rw [hPhi_x₀, hc_ctr_eq]
      · by_cases hu_in : ∃ i : Fin m, u = cyc[i.val]'i.isLt
        · rcases hu_in with ⟨i, rfl⟩
          rw [hPhi_cyc, hw_match]
        · push_neg at hu_in
          rw [hPhi_out (L w) u hux hu_in]
          symm
          apply hw_supp
          intro hu_tri
          rcases Finset.mem_insert.mp hu_tri with rfl | hu_rest
          · exact hux rfl
          · rcases Finset.mem_insert.mp hu_rest with rfl | hu_1
            · exact hu_in k₀ rfl
            · exact hu_in k₁ (Finset.mem_singleton.mp hu_1)
    have hMkTri : ∀ (k₀ : Fin m) (a b : ℝ),
        0 ≤ a → 0 ≤ b → a + b ≤ 1 →
        ∃ w_p ∈ Star_cyc,
          L w_p = a • Q_vert k₀ + b • Q_vert ⟨(k₀.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      intro k₀ a b ha hb hab
      let k₁ : Fin m := ⟨(k₀.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let w_p : Fin N → ℝ :=
        (1 - a - b) • Pi.single x₀ 1 +
        a • Pi.single (cyc[k₀.val]'k₀.isLt) 1 +
        b • Pi.single (cyc[k₁.val]'k₁.isLt) 1
      have hw_star : w_p ∈ Star_cyc := by
        refine ⟨k₀, ?_, ?_, ?_⟩
        · intro i
          simp only [w_p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : 0 ≤ (1 - a - b) * (Pi.single x₀ (1 : ℝ) : Fin N → ℝ) i := by
            by_cases h : i = x₀
            · subst h; simp; linarith
            · rw [Pi.single_eq_of_ne h]; simp
          have h2 : 0 ≤ a * (Pi.single (cyc[k₀.val]'k₀.isLt) (1 : ℝ) : Fin N → ℝ) i := by
            by_cases h : i = cyc[k₀.val]'k₀.isLt
            · subst h; simp [ha]
            · rw [Pi.single_eq_of_ne h]; simp
          have h3 : 0 ≤ b * (Pi.single (cyc[k₁.val]'k₁.isLt) (1 : ℝ) : Fin N → ℝ) i := by
            by_cases h : i = cyc[k₁.val]'k₁.isLt
            · subst h; simp [hb]
            · rw [Pi.single_eq_of_ne h]; simp
          linarith
        · simp only [w_p, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
          ring
        · intro i hi_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
          simp only [w_p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Pi.single_eq_of_ne hi_not.1, Pi.single_eq_of_ne hi_not.2.1,
            Pi.single_eq_of_ne hi_not.2.2]
          ring
      have hL_wp : L w_p = a • Q_vert k₀ + b • Q_vert k₁ := by
        dsimp [w_p]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hL_x₀, hL_cyc k₀, hL_cyc k₁]
        simp
      exact ⟨w_p, hw_star, hL_wp⟩
    refine ⟨L, Φ, hCont_Φ, hL_x₀, hΦ_0, hLeft, ?_⟩
    intro p hx hy
    have hx_bnd := abs_lt.mp hx
    have hy_bnd := abs_lt.mp hy
    suffices hEx : ∃ w_p ∈ Star_cyc, L w_p = p by
      rcases hEx with ⟨w_p, hw_p, hLw_p⟩
      have hΦp : Φ p = w_p := by rw [← hLw_p, hLeft w_p hw_p]
      exact ⟨hΦp ▸ hw_p, by rw [hΦp, hLw_p]⟩
    by_cases hy_le : p.2 ≤ |p.1|
    · by_cases hx_nn : 0 ≤ p.1
      · have hyx : p.2 ≤ p.1 := by simpa [abs_of_nonneg hx_nn] using hy_le
        obtain ⟨w_p, hw_p, hLw_p⟩ :=
          hMkTri ⟨0, by omega⟩ (p.1 - p.2) p.1 (by linarith) hx_nn (by linarith)
        refine ⟨w_p, hw_p, hLw_p.trans ?_⟩
        have hQ0 : Q_vert ⟨0, by omega⟩ = (0, -1) := by simp [Q_vert]
        have hQ1 : Q_vert ⟨(0 + 1) % m, Nat.mod_lt _ (by omega)⟩ = (1, 1) := by
          dsimp [Q_vert]
          have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega : 1 < m)
          rw [if_neg (by omega), hm1]
          norm_num
        rw [hQ0, hQ1]
        ext <;> dsimp <;> ring
      · push_neg at hx_nn
        have hyx : p.2 ≤ -p.1 := by simpa [abs_of_neg hx_nn] using hy_le
        obtain ⟨w_p, hw_p, hLw_p⟩ :=
          hMkTri ⟨m - 1, by omega⟩ (-p.1) (-p.1 - p.2) (by linarith) (by linarith) (by linarith)
        refine ⟨w_p, hw_p, hLw_p.trans ?_⟩
        have hQ0 : Q_vert ⟨m - 1, by omega⟩ = (-1, 1) := by
          dsimp [Q_vert]
          rw [if_neg (by omega), show m - 1 - 1 = M by omega, mul_div_assoc, div_self hMr_ne]
          ext <;> dsimp <;> ring
        have hQ1 : Q_vert ⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = (0, -1) := by
          dsimp [Q_vert]
          rw [if_pos (by rw [show m - 1 + 1 = m by omega, Nat.mod_self])]
        rw [hQ0, hQ1]
        ext <;> dsimp <;> ring
    · push_neg at hy_le
      have hy_pos : 0 < p.2 := lt_of_le_of_lt (abs_nonneg p.1) hy_le
      have hy_ne : p.2 ≠ 0 := ne_of_gt hy_pos
      have hxy := abs_lt.mp hy_le
      let u : ℝ := (M : ℝ) * (p.2 - p.1) / (2 * p.2)
      have hu_nn : 0 ≤ u :=
        div_nonneg (mul_nonneg (le_of_lt hMr_pos) (by linarith)) (by linarith)
      have hu_lt_M : u < (M : ℝ) := by
        dsimp [u]
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      let r : ℕ := (Int.floor u).toNat
      have hfl_nn : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu_nn
      have hr_int : (r : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nn
      have hr_real : (r : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hr_int
      have hr_le_u : (r : ℝ) ≤ u := by rw [hr_real]; exact Int.floor_le u
      have hu_lt_r1 : u < (r : ℝ) + 1 := by rw [hr_real]; exact Int.lt_floor_add_one u
      have hr_lt_M : r < M := Nat.cast_lt.mp (lt_of_le_of_lt hr_le_u hu_lt_M)
      let θ : ℝ := u - (r : ℝ)
      have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
      have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
      obtain ⟨w_p, hw_p, hLw_p⟩ :=
        hMkTri ⟨r + 1, by omega⟩ ((1 - θ) * p.2) (θ * p.2)
          (mul_nonneg (by linarith) (le_of_lt hy_pos))
          (mul_nonneg hθ0 (le_of_lt hy_pos))
          (by linarith)
      refine ⟨w_p, hw_p, hLw_p.trans ?_⟩
      have hQ0 : Q_vert ⟨r + 1, by omega⟩ = (1 - 2 * (r : ℝ) / (M : ℝ), 1) := by
        dsimp [Q_vert]
      have hQ1 : Q_vert ⟨(r + 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ =
          (1 - 2 * ((r + 1 : ℕ) : ℝ) / (M : ℝ), 1) := by
        dsimp [Q_vert]
        have hmod : (r + 1 + 1) % m = r + 2 := Nat.mod_eq_of_lt (by omega)
        rw [if_neg (by omega)]
        simp only [hmod, show r + 2 - 1 = r + 1 by omega]
      rw [hQ0, hQ1]
      ext
      · dsimp [θ, u]
        push_cast
        field_simp
        ring
      · dsimp
        ring
  have hPillar3 :
      ∀ (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)) (w₀ : Fin K₁.n → ℝ),
        (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
        IsClosedCombSurf2 K₁.n (fc1SurfTris K₁ X₀₁) →
        surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) = X₀₁ →
        (∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀₁)) →
        (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀₁ →
          (∃ t ∈ K₁.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁)) →
        w₀ ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) →
        let tris₁ := fc1SurfTris K₁ X₀₁
        let S_all := surf2Carrier K₁.n tris₁
        (∃ x₀ ∈ surf2Verts K₁.n tris₁,
          w₀ = Pi.single x₀ 1 ∧
          ∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
            C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
            C ⊆ S_all →
            w₀ ∈ C →
            C ⊆ {w : Fin K₁.n → ℝ | ∃ f ∈ tris₁, x₀ ∈ f ∧ w ∈ zhSimplexCarrier K₁.n f}) ∨
        (∃ (U₀ : Set (Fin K₁.n → ℝ))
           (A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ))
           (Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ))
           (r₀ : ℝ),
          U₀ ⊆ S_all ∧
          (∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
            C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
            C ⊆ S_all →
            w₀ ∈ C →
            C ⊆ U₀) ∧
          0 < r₀ ∧
          Continuous Φ₀ ∧
          A₀ w₀ = (0, 0) ∧
          Φ₀ (0, 0) = w₀ ∧
          (∀ w ∈ U₀, Φ₀ (A₀ w) = w) ∧
          (∀ p : ℝ × ℝ, |p.1| < r₀ → |p.2| < r₀ → Φ₀ p ∈ U₀ ∧ A₀ (Φ₀ p) = p)) := by
    intro K₁ X₀₁ w₀ hCard4 hSurf₁ hVerts₁ hNo4 hNoChord hw₀ tris₁ S_all
    have hTri_sub : ∀ f ∈ tris₁, f ⊆ X₀₁ ∧ f.card = 3 := by
      intro f hf
      have hpow : f ∈ X₀₁.powersetCard 3 :=
        Finset.mem_toList.mp (List.mem_filter.mp hf).1
      exact Finset.mem_powersetCard.mp hpow
    have hSall_out : ∀ w ∈ S_all, ∀ j : Fin K₁.n, j ∉ X₀₁ → w j = 0 := by
      rintro w ⟨f, hf_mem, _, _, hw_supp⟩ j hj_not
      exact hw_supp j (fun hjf => hj_not ((hTri_sub f hf_mem).1 hjf))
    let S₀ : Finset (Fin K₁.n) :=
      @Finset.filter _ (fun j : Fin K₁.n => 0 < w₀ j) (Classical.decPred _) Finset.univ
    have hmem_S₀ : ∀ j : Fin K₁.n, j ∈ S₀ ↔ 0 < w₀ j := by
      intro j
      simpa [S₀] using @Finset.mem_filter _ (fun j => 0 < w₀ j) (Classical.decPred _) Finset.univ j
    let U₀ : Set (Fin K₁.n → ℝ) :=
      {w : Fin K₁.n → ℝ | ∃ f ∈ tris₁, S₀ ⊆ f ∧ w ∈ zhSimplexCarrier K₁.n f}
    have hU₀_sub : U₀ ⊆ S_all := by
      rintro w ⟨f, hf_mem, _, hw_f⟩
      exact ⟨f, hf_mem, hw_f⟩
    rcases hw₀ with ⟨f₀, hf₀_mem, hw₀_nn, hw₀_sum1, hw₀_supp⟩
    have hw₀_zero_of_not : ∀ j : Fin K₁.n, j ∉ S₀ → w₀ j = 0 := by
      intro j hj
      rw [hmem_S₀, not_lt] at hj
      exact le_antisymm hj (hw₀_nn j)
    have hS₀_sub_f₀ : S₀ ⊆ f₀ := by
      intro j hj
      have hpos : 0 < w₀ j := (hmem_S₀ j).mp hj
      by_contra hj_not
      exact (ne_of_gt hpos) (hw₀_supp j hj_not)
    have hS₀_sub_X₀₁ : S₀ ⊆ X₀₁ := hS₀_sub_f₀.trans (hTri_sub f₀ hf₀_mem).1
    have hS₀_sum1 : ∑ j ∈ S₀, w₀ j = 1 := by
      rw [← hw₀_sum1]
      refine Fintype.sum_subset fun j hj_ne => ?_
      by_contra hj_not
      exact hj_ne (hw₀_zero_of_not j hj_not)
    have hS₀_card_le : S₀.card ≤ 3 := by
      calc S₀.card ≤ f₀.card := Finset.card_le_card hS₀_sub_f₀
        _ = 3 := (hTri_sub f₀ hf₀_mem).2
    have hS₀_card_ge : 1 ≤ S₀.card := by
      refine Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr ?_)
      intro hEmp
      rw [hEmp, Finset.sum_empty] at hS₀_sum1
      norm_num at hS₀_sum1
    have hTrap : ∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
        C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
        C ⊆ S_all →
        w₀ ∈ C →
        C ⊆ U₀ := by
      intro t₁ ht₁ C hC_tet hC_surf hw₀_C
      let F₁ : Finset (Fin K₁.n) := zhTetFinset t₁ ∩ X₀₁
      have hC_F₁ : C ⊆ zhSimplexCarrier K₁.n F₁ := by
        intro w hw
        obtain ⟨hnn, hsum, hsupp_t⟩ := hC_tet hw
        refine ⟨hnn, hsum, ?_⟩
        intro j hj_not
        by_cases hjt : j ∈ zhTetFinset t₁
        · have hjX : j ∉ X₀₁ := fun hjX => hj_not (Finset.mem_inter.mpr ⟨hjt, hjX⟩)
          exact hSall_out w (hC_surf hw) j hjX
        · exact hsupp_t j hjt
      have hS₀_sub_F₁ : S₀ ⊆ F₁ := by
        intro j hj
        have hpos : 0 < w₀ j := (hmem_S₀ j).mp hj
        by_contra hj_not
        exact (ne_of_gt hpos) ((hC_F₁ hw₀_C).2.2 j hj_not)
      have hF₁_ge1 : 1 ≤ F₁.card := le_trans hS₀_card_ge (Finset.card_le_card hS₀_sub_F₁)
      have hF₁_le4 : F₁.card ≤ 4 := by
        calc F₁.card ≤ (zhTetFinset t₁).card := Finset.card_le_card Finset.inter_subset_left
          _ = 4 := hCard4 t₁ ht₁
      have hF₁_ne4 : F₁.card ≠ 4 := by
        intro hEq4
        have hEq_set : F₁ = zhTetFinset t₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard4 t₁ ht₁, hEq4])
        apply hNo4 t₁ ht₁
        rw [← hEq_set]
        exact Finset.inter_subset_right
      have hF₁_le3 : F₁.card ≤ 3 := by omega
      have hex_fold : ∃ f_old ∈ tris₁, F₁ ⊆ f_old := by
        have hcases : F₁.card = 1 ∨ F₁.card = 2 ∨ F₁.card = 3 := by omega
        rcases hcases with hc1 | hc2 | hc3
        · rcases Finset.card_eq_one.mp hc1 with ⟨x, hx_eq⟩
          have hx_F₁ : x ∈ F₁ := by rw [hx_eq]; simp
          have hx_X : x ∈ X₀₁ := (Finset.mem_inter.mp hx_F₁).2
          rw [← hVerts₁] at hx_X
          rcases (Finset.mem_filter.mp hx_X).2 with ⟨f_old, hf_old, hxf⟩
          exact ⟨f_old, hf_old, by rw [hx_eq]; exact Finset.singleton_subset_iff.mpr hxf⟩
        · have hEdge : F₁ ∈ surf2Edges K₁.n tris₁ :=
            hNoChord F₁ hc2 Finset.inter_subset_right ⟨t₁, ht₁, Finset.inter_subset_left⟩
          rcases (Finset.mem_filter.mp hEdge).2.2 with ⟨f_old, hf_old, hsub⟩
          exact ⟨f_old, hf_old, hsub⟩
        · have hmem_tris : F₁ ∈ tris₁ := by
            refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr ?_,
              decide_eq_true ⟨t₁, ht₁, Finset.inter_subset_left⟩⟩
            exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc3⟩
          exact ⟨F₁, hmem_tris, Finset.Subset.rfl⟩
      rcases hex_fold with ⟨f_old, hf_old, hF₁_sub_f⟩
      intro w hw
      obtain ⟨hnn, hsum, hsupp_F₁⟩ := hC_F₁ hw
      exact ⟨f_old, hf_old, hS₀_sub_F₁.trans hF₁_sub_f, hnn, hsum,
        fun j hj => hsupp_F₁ j (fun hjF => hj (hF₁_sub_f hjF))⟩
    have hStrata : S₀.card = 1 ∨ S₀.card = 2 ∨ S₀.card = 3 := by omega
    rcases hStrata with hC1 | hC2 | hC3
    · left
      rcases Finset.card_eq_one.mp hC1 with ⟨x₀, hx₀_eq⟩
      have hx₀_mem : x₀ ∈ S₀ := by rw [hx₀_eq]; simp
      have hx₀_verts : x₀ ∈ surf2Verts K₁.n tris₁ := by
        rw [hVerts₁]; exact hS₀_sub_X₀₁ hx₀_mem
      have hw₀_x₀ : w₀ x₀ = 1 := by
        simpa [hx₀_eq] using hS₀_sum1
      have hw₀_eq : w₀ = Pi.single x₀ 1 := by
        funext j
        by_cases hj : j = x₀
        · subst hj; simp [hw₀_x₀]
        · rw [Pi.single_eq_of_ne hj]
          exact hw₀_zero_of_not j (by rw [hx₀_eq]; simp [hj])
      refine ⟨x₀, hx₀_verts, hw₀_eq, ?_⟩
      intro t₁ ht₁ C hC_tet hC_surf hw₀_C w hw
      rcases hTrap t₁ ht₁ C hC_tet hC_surf hw₀_C hw with ⟨f, hf_mem, hS₀_f, hw_f⟩
      rw [hx₀_eq, Finset.singleton_subset_iff] at hS₀_f
      exact ⟨f, hf_mem, hS₀_f, hw_f⟩
    · right
      have hS₀_edge : S₀ ∈ surf2Edges K₁.n tris₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2, f₀, hf₀_mem, hS₀_sub_f₀⟩
      let inc_S₀ := tris₁.filter (fun f => decide (S₀ ⊆ f))
      have hInc_nodup : inc_S₀.Nodup := hSurf₁.2.1.filter _
      have hInc_len : inc_S₀.length = 2 := hSurf₁.2.2.2.1 S₀ hS₀_edge
      rcases List.length_eq_two.mp hInc_len with ⟨f₁, f₂, hInc_eq⟩
      have hf12_ne : f₁ ≠ f₂ := by
        rw [hInc_eq] at hInc_nodup
        exact (List.nodup_cons.mp hInc_nodup).1 ∘ fun h => by simp [h]
      have hf₁_inc : f₁ ∈ inc_S₀ := by rw [hInc_eq]; simp
      have hf₂_inc : f₂ ∈ inc_S₀ := by rw [hInc_eq]; simp
      have hf₁_tris : f₁ ∈ tris₁ := (List.mem_filter.mp hf₁_inc).1
      have hf₂_tris : f₂ ∈ tris₁ := (List.mem_filter.mp hf₂_inc).1
      have hS₀_f₁ : S₀ ⊆ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁_inc).2
      have hS₀_f₂ : S₀ ⊆ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂_inc).2
      have hU₀_union : ∀ w : Fin K₁.n → ℝ,
          w ∈ U₀ ↔ w ∈ zhSimplexCarrier K₁.n f₁ ∨ w ∈ zhSimplexCarrier K₁.n f₂ := by
        intro w
        constructor
        · rintro ⟨f, hf_t, hSf, hw_f⟩
          have hf_in : f ∈ inc_S₀ := List.mem_filter.mpr ⟨hf_t, decide_eq_true hSf⟩
          rw [hInc_eq] at hf_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_in
          rcases hf_in with rfl | rfl
          · exact Or.inl hw_f
          · exact Or.inr hw_f
        · rintro (hw₁ | hw₂)
          · exact ⟨f₁, hf₁_tris, hS₀_f₁, hw₁⟩
          · exact ⟨f₂, hf₂_tris, hS₀_f₂, hw₂⟩
      rcases Finset.card_eq_two.mp hC2 with ⟨a, b, hab, hS₀_ab⟩
      have ha_pos : 0 < w₀ a := (hmem_S₀ a).mp (by rw [hS₀_ab]; simp)
      have hb_pos : 0 < w₀ b := (hmem_S₀ b).mp (by rw [hS₀_ab]; simp)
      have hw₀_ab_sum : w₀ a + w₀ b = 1 := by
        simpa [hS₀_ab, Finset.sum_pair hab] using hS₀_sum1
      have hCard_diff1 : (f₁ \ S₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset hS₀_f₁, (hTri_sub f₁ hf₁_tris).2, hC2]
      have hCard_diff2 : (f₂ \ S₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset hS₀_f₂, (hTri_sub f₂ hf₂_tris).2, hC2]
      rcases Finset.card_eq_one.mp hCard_diff1 with ⟨c₁, hc₁_eq⟩
      rcases Finset.card_eq_one.mp hCard_diff2 with ⟨c₂, hc₂_eq⟩
      have hc₁_mem : c₁ ∈ f₁ \ S₀ := by rw [hc₁_eq]; simp
      have hc₂_mem : c₂ ∈ f₂ \ S₀ := by rw [hc₂_eq]; simp
      have hc₁_not_S₀ : c₁ ∉ S₀ := (Finset.mem_sdiff.mp hc₁_mem).2
      have hc₂_not_S₀ : c₂ ∉ S₀ := (Finset.mem_sdiff.mp hc₂_mem).2
      have hc₁_ne_a : c₁ ≠ a := fun h => hc₁_not_S₀ (by rw [h, hS₀_ab]; simp)
      have hc₁_ne_b : c₁ ≠ b := fun h => hc₁_not_S₀ (by rw [h, hS₀_ab]; simp)
      have hc₂_ne_a : c₂ ≠ a := fun h => hc₂_not_S₀ (by rw [h, hS₀_ab]; simp)
      have hc₂_ne_b : c₂ ≠ b := fun h => hc₂_not_S₀ (by rw [h, hS₀_ab]; simp)
      have hf₁_set : f₁ = {a, b, c₁} := by
        ext x
        constructor
        · intro hx
          by_cases hxS : x ∈ S₀
          · rw [hS₀_ab] at hxS
            rcases Finset.mem_insert.mp hxS with rfl | hx_b
            · simp
            · rw [Finset.mem_singleton.mp hx_b]; simp
          · have hx_d : x ∈ f₁ \ S₀ := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
            rw [hc₁_eq, Finset.mem_singleton] at hx_d
            subst hx_d; simp
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hx_rest
          · exact hS₀_f₁ (by rw [hS₀_ab]; simp)
          · rcases Finset.mem_insert.mp hx_rest with rfl | hx_c
            · exact hS₀_f₁ (by rw [hS₀_ab]; simp)
            · rw [Finset.mem_singleton.mp hx_c]
              exact (Finset.mem_sdiff.mp hc₁_mem).1
      have hf₂_set : f₂ = {a, b, c₂} := by
        ext x
        constructor
        · intro hx
          by_cases hxS : x ∈ S₀
          · rw [hS₀_ab] at hxS
            rcases Finset.mem_insert.mp hxS with rfl | hx_b
            · simp
            · rw [Finset.mem_singleton.mp hx_b]; simp
          · have hx_d : x ∈ f₂ \ S₀ := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
            rw [hc₂_eq, Finset.mem_singleton] at hx_d
            subst hx_d; simp
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hx_rest
          · exact hS₀_f₂ (by rw [hS₀_ab]; simp)
          · rcases Finset.mem_insert.mp hx_rest with rfl | hx_c
            · exact hS₀_f₂ (by rw [hS₀_ab]; simp)
            · rw [Finset.mem_singleton.mp hx_c]
              exact (Finset.mem_sdiff.mp hc₂_mem).1
      have hc12_ne : c₁ ≠ c₂ := fun h => hf12_ne (by rw [hf₁_set, hf₂_set, h])
      have hw₀_c1 : w₀ c₁ = 0 := hw₀_zero_of_not c₁ hc₁_not_S₀
      have hw₀_c2 : w₀ c₂ = 0 := hw₀_zero_of_not c₂ hc₂_not_S₀
      let L₀ : (Fin K₁.n → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun w => (w a, w c₁ - w c₂)
          map_add' := fun x y => by ext <;> dsimp <;> ring
          map_smul' := fun r x => by ext <;> dsimp <;> ring }
      let A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
        { toFun := fun w => (w a - w₀ a, w c₁ - w c₂)
          linear := L₀
          map_vadd' := fun p v => by ext <;> simp [L₀] <;> ring }
      let r₀ : ℝ := min (w₀ a) (w₀ b) / 3
      have hr₀_pos : 0 < r₀ := div_pos (lt_min ha_pos hb_pos) (by norm_num)
      let Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
        (w₀ a + p.1) • Pi.single a 1 +
        (w₀ b - p.1 - |p.2|) • Pi.single b 1 +
        max 0 p.2 • Pi.single c₁ 1 +
        max 0 (-p.2) • Pi.single c₂ 1
      have hCont₀ : Continuous Φ₀ :=
        ((((continuous_const.add continuous_fst).smul continuous_const).add
          (((continuous_const.sub continuous_fst).sub continuous_snd.abs).smul continuous_const)).add
          ((continuous_const.max continuous_snd).smul continuous_const)).add
          ((continuous_const.max continuous_snd.neg).smul continuous_const)
      have hA₀_0 : A₀ w₀ = (0, 0) := by
        change (w₀ a - w₀ a, w₀ c₁ - w₀ c₂) = (0, 0)
        simp [hw₀_c1, hw₀_c2]
      have hΦ₀_0 : Φ₀ (0, 0) = w₀ := by
        funext j
        simp only [Φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        norm_num
        by_cases hja : j = a
        · subst hja; rw [Pi.single_eq_same, Pi.single_eq_of_ne hab]; ring
        · by_cases hjb : j = b
          · subst hjb; rw [Pi.single_eq_of_ne hab.symm, Pi.single_eq_same]; ring
          · rw [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb]
            have hj_not : j ∉ S₀ := by rw [hS₀_ab]; simp [hja, hjb]
            rw [hw₀_zero_of_not j hj_not]; ring
      have hΦ₀_eval : ∀ p : ℝ × ℝ,
          Φ₀ p a = w₀ a + p.1 ∧
          Φ₀ p b = w₀ b - p.1 - |p.2| ∧
          Φ₀ p c₁ = max 0 p.2 ∧
          Φ₀ p c₂ = max 0 (-p.2) ∧
          (∀ j : Fin K₁.n, j ≠ a → j ≠ b → j ≠ c₁ → j ≠ c₂ → Φ₀ p j = 0) := by
        intro p
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [Φ₀, hab.symm, hc₁_ne_a.symm, hc₂_ne_a.symm]
        · simp [Φ₀, hab, hc₁_ne_b.symm, hc₂_ne_b.symm]
        · simp [Φ₀, hc₁_ne_a, hc₁_ne_b, hc12_ne.symm]
        · simp [Φ₀, hc₂_ne_a, hc₂_ne_b, hc12_ne]
        · intro j hja hjb hjc1 hjc2
          simp [Φ₀, hja, hjb, hjc1, hjc2]
      have hLeft₀ : ∀ w ∈ U₀, Φ₀ (A₀ w) = w := by
        intro w hw_U₀
        rcases (hU₀_union w).mp hw_U₀ with ⟨hnn, hsum, hsupp⟩ | ⟨hnn, hsum, hsupp⟩
        · have hwc2 : w c₂ = 0 := hsupp c₂ (by rw [hf₁_set]; simp [hc₂_ne_a, hc₂_ne_b, hc12_ne.symm])
          have hwc1_nn : 0 ≤ w c₁ := hnn c₁
          have hsum3 : w a + w b + w c₁ = 1 := by
            have hs : ∑ j ∈ ({a, b, c₁} : Finset (Fin K₁.n)), w j = 1 := by
              rw [← hsum]
              refine Fintype.sum_subset fun j hj_ne => ?_
              by_contra hj_not
              exact hj_ne (hsupp j (by rwa [hf₁_set]))
            rw [Finset.sum_insert (by simp [hab, hc₁_ne_a.symm]),
              Finset.sum_pair hc₁_ne_b.symm] at hs
            linarith
          obtain ⟨ea, eb, ec1, ec2, eout⟩ := hΦ₀_eval (w a - w₀ a, w c₁ - w c₂)
          change Φ₀ (w a - w₀ a, w c₁ - w c₂) = w
          funext j
          by_cases hja : j = a
          · rw [hja, ea]; ring
          · by_cases hjb : j = b
            · rw [hjb, eb]; dsimp; rw [hwc2, sub_zero, abs_of_nonneg hwc1_nn]; linarith
            · by_cases hjc1 : j = c₁
              · rw [hjc1, ec1]; dsimp; rw [hwc2, sub_zero, max_eq_right hwc1_nn]
              · by_cases hjc2 : j = c₂
                · rw [hjc2, ec2]; dsimp; rw [hwc2, sub_zero, max_eq_left (by linarith)]
                · rw [eout j hja hjb hjc1 hjc2]
                  symm
                  exact hsupp j (by rw [hf₁_set]; simp [hja, hjb, hjc1])
        · have hwc1 : w c₁ = 0 := hsupp c₁ (by rw [hf₂_set]; simp [hc₁_ne_a, hc₁_ne_b, hc12_ne])
          have hwc2_nn : 0 ≤ w c₂ := hnn c₂
          have hsum3 : w a + w b + w c₂ = 1 := by
            have hs : ∑ j ∈ ({a, b, c₂} : Finset (Fin K₁.n)), w j = 1 := by
              rw [← hsum]
              refine Fintype.sum_subset fun j hj_ne => ?_
              by_contra hj_not
              exact hj_ne (hsupp j (by rwa [hf₂_set]))
            rw [Finset.sum_insert (by simp [hab, hc₂_ne_a.symm]),
              Finset.sum_pair hc₂_ne_b.symm] at hs
            linarith
          obtain ⟨ea, eb, ec1, ec2, eout⟩ := hΦ₀_eval (w a - w₀ a, w c₁ - w c₂)
          change Φ₀ (w a - w₀ a, w c₁ - w c₂) = w
          funext j
          by_cases hja : j = a
          · rw [hja, ea]; ring
          · by_cases hjb : j = b
            · rw [hjb, eb]; dsimp; rw [hwc1, zero_sub, abs_neg, abs_of_nonneg hwc2_nn]; linarith
            · by_cases hjc1 : j = c₁
              · rw [hjc1, ec1]; dsimp; rw [hwc1, zero_sub, max_eq_left (by linarith)]
              · by_cases hjc2 : j = c₂
                · rw [hjc2, ec2]; dsimp; rw [hwc1, zero_sub, neg_neg, max_eq_right hwc2_nn]
                · rw [eout j hja hjb hjc1 hjc2]
                  symm
                  exact hsupp j (by rw [hf₂_set]; simp [hja, hjb, hjc2])
      refine ⟨U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap, hr₀_pos, hCont₀, hA₀_0, hΦ₀_0, hLeft₀, ?_⟩
      intro p hp1 hp2
      obtain ⟨ea, eb, ec1, ec2, eout⟩ := hΦ₀_eval p
      have hr_le_a : r₀ ≤ w₀ a / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hr_le_b : r₀ ≤ w₀ b / 3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have hp1_bnd := abs_lt.mp hp1
      have hp2_bnd := abs_lt.mp hp2
      have hwa_nn : 0 ≤ w₀ a + p.1 := by linarith
      have hwb_nn : 0 ≤ w₀ b - p.1 - |p.2| := by linarith
      have hnn_all : ∀ j : Fin K₁.n, 0 ≤ Φ₀ p j := by
        intro j
        by_cases hja : j = a
        · subst hja; rw [ea]; exact hwa_nn
        · by_cases hjb : j = b
          · subst hjb; rw [eb]; exact hwb_nn
          · by_cases hjc1 : j = c₁
            · subst hjc1; rw [ec1]; exact le_max_left 0 p.2
            · by_cases hjc2 : j = c₂
              · subst hjc2; rw [ec2]; exact le_max_left 0 (-p.2)
              · rw [eout j hja hjb hjc1 hjc2]
      have hmax_sum : max 0 p.2 + max 0 (-p.2) = |p.2| := by
        rcases le_total 0 p.2 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h, add_zero]
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h, zero_add]
      have hmax_sub : max 0 p.2 - max 0 (-p.2) = p.2 := by
        rcases le_total 0 p.2 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hsum_all : ∑ j : Fin K₁.n, Φ₀ p j = 1 := by
        simp only [Φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
        linarith
      have hRight_eq : A₀ (Φ₀ p) = p := by
        change (Φ₀ p a - w₀ a, Φ₀ p c₁ - Φ₀ p c₂) = p
        rw [ea, ec1, ec2, hmax_sub]
        ext <;> dsimp <;> ring
      refine ⟨?_, hRight_eq⟩
      rw [hU₀_union]
      rcases le_total 0 p.2 with hp2_nn | hp2_np
      · left
        refine ⟨hnn_all, hsum_all, ?_⟩
        intro j hj_not
        rw [hf₁_set] at hj_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
        by_cases hjc2 : j = c₂
        · subst hjc2; rw [ec2, max_eq_left (by linarith)]
        · exact eout j hj_not.1 hj_not.2.1 hj_not.2.2 hjc2
      · right
        refine ⟨hnn_all, hsum_all, ?_⟩
        intro j hj_not
        rw [hf₂_set] at hj_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
        by_cases hjc1 : j = c₁
        · subst hjc1; rw [ec1, max_eq_left hp2_np]
        · exact eout j hj_not.1 hj_not.2.1 hjc1 hj_not.2.2
    · right
      have hU₀_eq : U₀ = zhSimplexCarrier K₁.n S₀ := by
        ext w
        constructor
        · rintro ⟨f, hf_t, hSf, hw_f⟩
          have hEq : S₀ = f :=
            Finset.eq_of_subset_of_card_le hSf (by rw [(hTri_sub f hf_t).2, hC3])
          exact hEq ▸ hw_f
        · intro hw_S
          have hEq : S₀ = f₀ :=
            Finset.eq_of_subset_of_card_le hS₀_sub_f₀ (by rw [(hTri_sub f₀ hf₀_mem).2, hC3])
          exact ⟨S₀, hEq ▸ hf₀_mem, Finset.Subset.rfl, hw_S⟩
      rcases Finset.card_eq_three.mp hC3 with ⟨a, b, c, hab, hac, hbc, hS₀_abc⟩
      have ha_pos : 0 < w₀ a := (hmem_S₀ a).mp (by rw [hS₀_abc]; simp)
      have hb_pos : 0 < w₀ b := (hmem_S₀ b).mp (by rw [hS₀_abc]; simp)
      have hc_pos : 0 < w₀ c := (hmem_S₀ c).mp (by rw [hS₀_abc]; simp)
      have hw₀_abc_sum : w₀ a + w₀ b + w₀ c = 1 := by
        have hs := hS₀_sum1
        rw [hS₀_abc, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs
        linarith
      let L₀ : (Fin K₁.n → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun w => (w a, w b)
          map_add' := fun x y => by ext <;> dsimp
          map_smul' := fun r x => by ext <;> dsimp }
      let A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
        { toFun := fun w => (w a - w₀ a, w b - w₀ b)
          linear := L₀
          map_vadd' := fun p v => by ext <;> simp [L₀] <;> ring }
      let r₀ : ℝ := min (w₀ a) (min (w₀ b) (w₀ c)) / 3
      have hr₀_pos : 0 < r₀ :=
        div_pos (lt_min ha_pos (lt_min hb_pos hc_pos)) (by norm_num)
      let Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
        (w₀ a + p.1) • Pi.single a 1 +
        (w₀ b + p.2) • Pi.single b 1 +
        (w₀ c - p.1 - p.2) • Pi.single c 1
      have hCont₀ : Continuous Φ₀ :=
        (((continuous_const.add continuous_fst).smul continuous_const).add
          ((continuous_const.add continuous_snd).smul continuous_const)).add
          (((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const)
      have hA₀_0 : A₀ w₀ = (0, 0) := by
        change (w₀ a - w₀ a, w₀ b - w₀ b) = (0, 0); simp
      have hΦ₀_eval : ∀ p : ℝ × ℝ,
          Φ₀ p a = w₀ a + p.1 ∧
          Φ₀ p b = w₀ b + p.2 ∧
          Φ₀ p c = w₀ c - p.1 - p.2 ∧
          (∀ j : Fin K₁.n, j ≠ a → j ≠ b → j ≠ c → Φ₀ p j = 0) := by
        intro p
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [Φ₀, hab.symm, hac.symm]
        · simp [Φ₀, hab, hbc.symm]
        · simp [Φ₀, hac, hbc]
        · intro j hja hjb hjc; simp [Φ₀, hja, hjb, hjc]
      have hΦ₀_0 : Φ₀ (0, 0) = w₀ := by
        obtain ⟨ea, eb, ec, eout⟩ := hΦ₀_eval (0, 0)
        funext j
        by_cases hja : j = a
        · subst hja; linarith
        · by_cases hjb : j = b
          · subst hjb; linarith
          · by_cases hjc : j = c
            · subst hjc; linarith
            · rw [eout j hja hjb hjc, hw₀_zero_of_not j (by rw [hS₀_abc]; simp [hja, hjb, hjc])]
      have hLeft₀ : ∀ w ∈ U₀, Φ₀ (A₀ w) = w := by
        intro w hw_U₀
        rw [hU₀_eq] at hw_U₀
        rcases hw_U₀ with ⟨hnn, hsum, hsupp⟩
        have hsum3 : w a + w b + w c = 1 := by
          have hs : ∑ j ∈ ({a, b, c} : Finset (Fin K₁.n)), w j = 1 := by
            rw [← hsum]
            refine Fintype.sum_subset fun j hj_ne => ?_
            by_contra hj_not
            exact hj_ne (hsupp j (by rwa [hS₀_abc]))
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs
          linarith
        obtain ⟨ea, eb, ec, eout⟩ := hΦ₀_eval (w a - w₀ a, w b - w₀ b)
        change Φ₀ (w a - w₀ a, w b - w₀ b) = w
        funext j
        by_cases hja : j = a
        · rw [hja, ea]; ring
        · by_cases hjb : j = b
          · rw [hjb, eb]; ring
          · by_cases hjc : j = c
            · rw [hjc, ec]; dsimp; linarith
            · rw [eout j hja hjb hjc]
              symm
              exact hsupp j (by rw [hS₀_abc]; simp [hja, hjb, hjc])
      refine ⟨U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap, hr₀_pos, hCont₀, hA₀_0, hΦ₀_0, hLeft₀, ?_⟩
      intro p hp1 hp2
      obtain ⟨ea, eb, ec, eout⟩ := hΦ₀_eval p
      have hr_a : r₀ ≤ w₀ a / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hr_bc : r₀ ≤ min (w₀ b) (w₀ c) / 3 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have hr_b : r₀ ≤ w₀ b / 3 :=
        le_trans hr_bc (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hr_c : r₀ ≤ w₀ c / 3 :=
        le_trans hr_bc (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      have hp1_bnd := abs_lt.mp hp1
      have hp2_bnd := abs_lt.mp hp2
      refine ⟨?_, ?_⟩
      · rw [hU₀_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro j
          by_cases hja : j = a
          · subst hja; rw [ea]; linarith
          · by_cases hjb : j = b
            · subst hjb; rw [eb]; linarith
            · by_cases hjc : j = c
              · subst hjc; rw [ec]; linarith
              · rw [eout j hja hjb hjc]
        · simp only [Φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
          linarith
        · intro j hj_not
          rw [hS₀_abc] at hj_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
          exact eout j hj_not.1 hj_not.2.1 hj_not.2.2
      · change (Φ₀ p a - w₀ a, Φ₀ p b - w₀ b) = p
        rw [ea, eb]
        ext <;> dsimp <;> ring
  have hPillar4 :
      FC1SACFFlatLinkEngine →
      ∀ (N₁ : ℕ) (tris₁ : List (Finset (Fin N₁)))
        (K' : ZHCombMan3) (X₀_ref : Finset (Fin K'.n))
        (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
        tris₁ ≠ [] →
        (∀ f ∈ tris₁, f.card = 3) →
        Set.InjOn ι_ref K'.carrier →
        surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref →
        (∀ f' : Finset (Fin K'.n),
          f' ∈ fc1SurfTris K' X₀_ref ↔
            (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
             ι_ref '' zhSimplexCarrier K'.n f' ⊆ surf2Carrier N₁ tris₁)) →
        ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀_ref) = surf2Carrier N₁ tris₁ →
        (∀ v ∈ X₀_ref,
          ∃ (A_v : (Fin N₁ → ℝ) →ᵃ[ℝ] (ℝ × ℝ))
            (Φ_v : ℝ × ℝ → (Fin N₁ → ℝ))
            (r₀ : ℝ),
            0 < r₀ ∧
            Continuous Φ_v ∧
            A_v (ι_ref (Pi.single v 1)) = (0, 0) ∧
            Φ_v (0, 0) = ι_ref (Pi.single v 1) ∧
            Set.InjOn A_v
              (ι_ref '' {z : Fin K'.n → ℝ |
                ∃ f' ∈ fc1SurfTris K' X₀_ref, v ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'}) ∧
            (∀ p : ℝ × ℝ, |p.1| < r₀ → |p.2| < r₀ →
              Φ_v p ∈ surf2Carrier N₁ tris₁ ∧ A_v (Φ_v p) = p)) →
        IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) := by
    intro hFlatStar N₁ tris₁ K' X₀_ref ι_ref hNe₁ hCard₁ hInj_ref hVerts_ref hTri_iff hCarr_eq hCharts
    let tris_ref := fc1SurfTris K' X₀_ref
    have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
        v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
      intro n s v hvs
      refine ⟨fun i => ?_, Fintype.sum_pi_single' v 1, fun i his => ?_⟩
      · change 0 ≤ (Pi.single v (1 : ℝ) : Fin n → ℝ) i
        by_cases h : i = v
        · subst h; simp
        · rw [Pi.single_eq_of_ne h]
      · change (Pi.single v (1 : ℝ) : Fin n → ℝ) i = 0
        have hiv : i ≠ v := fun hEq => his (hEq ▸ hvs)
        rw [Pi.single_eq_of_ne hiv]
    have hNe_ref : tris_ref ≠ [] := by
      rcases List.exists_mem_of_ne_nil tris₁ hNe₁ with ⟨f₁, hf₁⟩
      have hf₁_pos : 0 < f₁.card := by rw [hCard₁ f₁ hf₁]; omega
      rcases Finset.card_pos.mp hf₁_pos with ⟨x₁, hx₁⟩
      have hx₁_S : Pi.single x₁ (1 : ℝ) ∈ surf2Carrier N₁ tris₁ :=
        ⟨f₁, hf₁, hSingle_mem hx₁⟩
      rw [← hCarr_eq] at hx₁_S
      rcases hx₁_S with ⟨z, ⟨f', hf'_mem, _⟩, _⟩
      exact List.ne_nil_of_mem hf'_mem
    have hNodup_ref : tris_ref.Nodup :=
      (X₀_ref.powersetCard 3).nodup_toList.filter _
    have hCard3_ref : ∀ f' ∈ tris_ref, f'.card = 3 :=
      fun f' hf' => ((hTri_iff f').mp hf').1
    have hCarr_sub : surf2Carrier K'.n tris_ref ⊆ K'.carrier := by
      rintro z ⟨f', hf'_mem, hnn, hsum, hsupp⟩
      rcases ((hTri_iff f').mp hf'_mem).2.1 with ⟨t', ht', hf'_sub⟩
      exact ⟨t', ht', hnn, hsum, fun i hi => hsupp i (fun hif => hi (hf'_sub hif))⟩
    have hCompact_simp : ∀ (s : Finset (Fin K'.n)), IsCompact (zhSimplexCarrier K'.n s) := by
      intro s
      have hCompBox : IsCompact (Set.univ.pi (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hEq : zhSimplexCarrier K'.n s =
          (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = 1} ∩
          (⋂ i : Fin K'.n, ⋂ (_ : i ∉ s), {w : Fin K'.n → ℝ | w i = 0}) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      have hClosed : IsClosed (zhSimplexCarrier K'.n s) := by
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hCompBox hClosed ?_
      intro w hw i _
      exact ⟨hw.1 i, (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2.1⟩
    have hLinks_ref : ∀ v ∈ surf2Verts K'.n tris_ref,
        let lkEdges := (tris_ref.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro v hv_verts
      have hv_X : v ∈ X₀_ref := hVerts_ref ▸ hv_verts
      rcases (Finset.mem_filter.mp hv_verts).2 with ⟨f'_v, hf'_v, hvf'_v⟩
      have hv_carr : Pi.single v (1 : ℝ) ∈ K'.carrier :=
        hCarr_sub ⟨f'_v, hf'_v, hSingle_mem hvf'_v⟩
      obtain ⟨A_v, Φ_v, r₀, hr₀, hCont_Φv, hAv_0, hΦv_0, hInj_Av, hRight_v⟩ := hCharts v hv_X
      let Star_v : Set (Fin K'.n → ℝ) :=
        {z : Fin K'.n → ℝ | ∃ f' ∈ tris_ref, v ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'}
      have hStar_sub_carr : Star_v ⊆ K'.carrier := by
        rintro z ⟨f', hf', _, hz⟩
        exact hCarr_sub ⟨f', hf', hz⟩
      let Ψ_v : (Fin K'.n → ℝ) → ℝ × ℝ := fun z => A_v (ι_ref z)
      have hΨ_0 : Ψ_v (Pi.single v 1) = (0, 0) := hAv_0
      have hInj_Ψ : Set.InjOn Ψ_v Star_v := by
        intro z₁ hz₁ z₂ hz₂ hEq
        have hι_eq : ι_ref z₁ = ι_ref z₂ :=
          hInj_Av (Set.mem_image_of_mem _ hz₁) (Set.mem_image_of_mem _ hz₂) hEq
        exact hInj_ref (hStar_sub_carr hz₁) (hStar_sub_carr hz₂) hι_eq
      have hAff_Ψ : ∀ f' ∈ tris_ref, v ∈ f' →
          ∃ A : (Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ_v A (zhSimplexCarrier K'.n f') := by
        intro f' _ _
        exact ⟨A_v.comp ι_ref.toAffineMap, fun _ _ => rfl⟩
      let F_opp : Finset (Finset (Fin K'.n)) :=
        (tris_ref.filter (fun f' => decide (v ∉ f'))).toFinset
      let K_opp : Set (Fin K'.n → ℝ) := ⋃ f' ∈ F_opp, zhSimplexCarrier K'.n f'
      have hComp_Kopp : IsCompact K_opp :=
        F_opp.isCompact_biUnion (fun f' _ => hCompact_simp f')
      have hClosed_img : IsClosed (ι_ref '' K_opp) :=
        (hComp_Kopp.image (LinearMap.continuous_of_finiteDimensional ι_ref)).isClosed
      have hwv_not_opp : ι_ref (Pi.single v 1) ∉ ι_ref '' K_opp := by
        rintro ⟨z, hz_opp, hz_eq⟩
        rcases Set.mem_iUnion₂.mp hz_opp with ⟨f', hf'_opp, hz_f'⟩
        have hf'_filt : f' ∈ tris_ref.filter (fun g => decide (v ∉ g)) :=
          List.mem_toFinset.mp hf'_opp
        have hf'_mem : f' ∈ tris_ref := (List.mem_filter.mp hf'_filt).1
        have hv_not_f' : v ∉ f' := of_decide_eq_true (List.mem_filter.mp hf'_filt).2
        have hz_carr : z ∈ K'.carrier := hCarr_sub ⟨f', hf'_mem, hz_f'⟩
        have hz_single : z = Pi.single v 1 := hInj_ref hz_carr hv_carr hz_eq
        have hzv0 : z v = 0 := hz_f'.2.2 v hv_not_f'
        rw [hz_single, Pi.single_eq_same] at hzv0
        norm_num at hzv0
      let O_good : Set (ℝ × ℝ) := Φ_v ⁻¹' ((ι_ref '' K_opp)ᶜ)
      have hOpen_Ogood : IsOpen O_good := hClosed_img.isOpen_compl.preimage hCont_Φv
      have h0_good : (0, 0) ∈ O_good := by
        change Φ_v (0, 0) ∉ ι_ref '' K_opp
        rw [hΦv_0]
        exact hwv_not_opp
      obtain ⟨δ, hδ_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_Ogood (0, 0) h0_good
      let r_v : ℝ := min r₀ δ
      have hrv_pos : 0 < r_v := lt_min hr₀ hδ_pos
      have hCover : {p : ℝ × ℝ | |p.1| < r_v ∧ |p.2| < r_v} ⊆ Ψ_v '' Star_v := by
        rintro p ⟨hp1, hp2⟩
        have hp1_r0 : |p.1| < r₀ := lt_of_lt_of_le hp1 (min_le_left _ _)
        have hp2_r0 : |p.2| < r₀ := lt_of_lt_of_le hp2 (min_le_left _ _)
        obtain ⟨hΦ_S, hAΦ⟩ := hRight_v p hp1_r0 hp2_r0
        have hp_ball : p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right,
            Real.norm_eq_abs, Real.norm_eq_abs]
          exact lt_of_lt_of_le (max_lt hp1 hp2) (min_le_right _ _)
        have hΦ_not_opp : Φ_v p ∉ ι_ref '' K_opp := hBall_sub hp_ball
        rw [← hCarr_eq] at hΦ_S
        rcases hΦ_S with ⟨z, ⟨f', hf'_mem, hz_f'⟩, hιz_eq⟩
        have hv_in_f' : v ∈ f' := by
          by_contra hv_not
          apply hΦ_not_opp
          rw [← hιz_eq]
          refine Set.mem_image_of_mem _ (Set.mem_iUnion₂.mpr ⟨f', ?_, hz_f'⟩)
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf'_mem, decide_eq_true hv_not⟩)
        exact ⟨z, ⟨f', hf'_mem, hv_in_f', hz_f'⟩, by dsimp [Ψ_v]; rw [hιz_eq, hAΦ]⟩
      exact hFlatStar K'.n tris_ref v Ψ_v r_v hNodup_ref hCard3_ref hv_verts hrv_pos
        hΨ_0 hInj_Ψ hAff_Ψ hCover
    refine ⟨hNe_ref, hNodup_ref, hCard3_ref, ?_, hLinks_ref⟩
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he_card2, f₀, hf₀_mem, he_sub_f₀⟩
    rcases Finset.card_eq_two.mp he_card2 with ⟨v, u, hvu, rfl⟩
    have hv_f₀ : v ∈ f₀ := he_sub_f₀ (by simp)
    have hu_f₀ : u ∈ f₀ := he_sub_f₀ (by simp)
    have hv_verts : v ∈ surf2Verts K'.n tris_ref :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_mem, hv_f₀⟩
    have hLink_v := hLinks_ref v hv_verts
    let lkEdges := (tris_ref.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
    have hu_lk : u ∈ lkVerts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀ \ {v}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true hv_f₀⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hu_f₀, by simp [hvu.symm]⟩
    have hLen2 : (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := hLink_v.2 u hu_lk
    rw [← hLen2]
    dsimp [lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    refine congrArg List.length (congrArg (fun p => List.filter p tris_ref) ?_)
    funext f
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hsub
      exact ⟨Finset.mem_sdiff.mpr ⟨hsub (by simp), by simp [hvu.symm]⟩, hsub (by simp)⟩
    · rintro ⟨hu_diff, hv_in⟩ x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_u
      · exact hv_in
      · rw [Finset.mem_singleton.mp hx_u]
        exact (Finset.mem_sdiff.mp hu_diff).1
  intro hFlatStar W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
    hState₁ _hScale hArrRef hVerts_ref hTri_iff hCarr_S
  rcases hState₁ with ⟨hMan₁, _, _, _, _, _, _, _, _, hSurf₁, hVerts₁, hNo4_₁, hNoChord₁, _⟩
  have hCard4_₁ : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hMan₁.2.2.1
  rcases hArrRef with ⟨_, _, _, _, _, hInj_ref, _, _, _, _, hTet_sub, _⟩
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let tris₁ := fc1SurfTris K₁ X₀₁
  let S_all := surf2Carrier K₁.n tris₁
  refine hPillar4 hFlatStar K₁.n tris₁ K' X₀_ref ι_ref
    hSurf₁.1 hSurf₁.2.2.1 hInj_ref hVerts_ref hTri_iff hCarr_S ?_
  intro v hv
  let w_v : Fin K₁.n → ℝ := ι_ref (Pi.single v 1)
  have hw_v_S : w_v ∈ S_all := by
    classical
    exact (Finset.mem_filter.mp hv).2
  have hSingle_v : ∀ {s : Finset (Fin K'.n)}, v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K'.n s := by
    intro s hvs
    refine ⟨fun i => ?_, Fintype.sum_pi_single' v 1, fun i his => ?_⟩
    · change 0 ≤ (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) i
      by_cases h : i = v
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · change (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) i = 0
      have hiv : i ≠ v := fun hEq => his (hEq ▸ hvs)
      rw [Pi.single_eq_of_ne hiv]
  have hImgTrap : ∀ (U : Set (Fin K₁.n → ℝ)),
      (∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
        C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
        C ⊆ S_all →
        w_v ∈ C →
        C ⊆ U) →
      ι_ref '' {z : Fin K'.n → ℝ |
        ∃ f' ∈ fc1SurfTris K' X₀_ref, v ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'} ⊆ U := by
    intro U hTrap
    rintro y ⟨z, ⟨f', hf'_mem, hvf', hz_f'⟩, rfl⟩
    obtain ⟨_, ⟨t', ht'_mem, hf'_sub_t'⟩, hf'_img_S⟩ := (hTri_iff f').mp hf'_mem
    obtain ⟨t₁, ht₁_mem, ht'_img_t1⟩ := hTet_sub t' ht'_mem
    let C : Set (Fin K₁.n → ℝ) := ι_ref '' zhSimplexCarrier K'.n f'
    have hC_tet : C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
      refine Set.Subset.trans (Set.image_mono ?_) ht'_img_t1
      intro u hu
      exact ⟨hu.1, hu.2.1, fun i hi => hu.2.2 i (fun hif => hi (hf'_sub_t' hif))⟩
    have hw_v_C : w_v ∈ C := Set.mem_image_of_mem _ (hSingle_v hvf')
    exact hTrap t₁ ht₁_mem C hC_tet hf'_img_S hw_v_C (Set.mem_image_of_mem _ hz_f')
  rcases hPillar3 K₁ X₀₁ w_v hCard4_₁ hSurf₁ hVerts₁ hNo4_₁ hNoChord₁ hw_v_S with
    ⟨x₀, hx₀_verts, hw_eq, hTrap₁⟩ |
    ⟨U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap₀, hr₀, hCont₀, hA₀_0, hΦ₀_0, hLeft₀, hRight₀⟩
  · obtain ⟨cyc, hLen, hNodup, hx₀_not, hStar_eq⟩ :=
      hPillar1 K₁.n tris₁ x₀ hSurf₁ hx₀_verts
    obtain ⟨L, Φ, hCont_Φ, hL_0, hΦ_0, hLeft_L, hRight_L⟩ :=
      hPillar2 K₁.n x₀ cyc hLen hNodup hx₀_not
    let Star_cyc : Set (Fin K₁.n → ℝ) :=
      {w : Fin K₁.n → ℝ | ∃ k : Fin cyc.length,
        w ∈ zhSimplexCarrier K₁.n
          {x₀, cyc[k.val]'k.isLt,
           cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}}
    have hStar_sub_S : Star_cyc ⊆ S_all := by
      intro w hw
      have hw' : w ∈ {w : Fin K₁.n → ℝ | ∃ f ∈ tris₁, x₀ ∈ f ∧ w ∈ zhSimplexCarrier K₁.n f} := by
        rwa [hStar_eq]
      rcases hw' with ⟨f, hf, _, hwf⟩
      exact ⟨f, hf, hwf⟩
    have hImg_sub : ι_ref '' {z : Fin K'.n → ℝ |
        ∃ f' ∈ fc1SurfTris K' X₀_ref, v ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'} ⊆ Star_cyc := by
      dsimp [Star_cyc]
      rw [← hStar_eq]
      exact hImgTrap _ hTrap₁
    refine ⟨L.toAffineMap, Φ, 1 / 4, by norm_num, hCont_Φ, ?_, ?_, ?_, ?_⟩
    · change L w_v = (0, 0)
      rw [hw_eq, hL_0]
    · exact hΦ_0.trans hw_eq.symm
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hEq' : L w₁ = L w₂ := hEq
      calc w₁ = Φ (L w₁) := (hLeft_L w₁ (hImg_sub hw₁)).symm
        _ = Φ (L w₂) := by rw [hEq']
        _ = w₂ := hLeft_L w₂ (hImg_sub hw₂)
    · intro p hp1 hp2
      obtain ⟨hΦ_in, hLΦ⟩ := hRight_L p hp1 hp2
      exact ⟨hStar_sub_S hΦ_in, hLΦ⟩
  · have hImg_sub : ι_ref '' {z : Fin K'.n → ℝ |
        ∃ f' ∈ fc1SurfTris K' X₀_ref, v ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'} ⊆ U₀ :=
      hImgTrap U₀ hTrap₀
    refine ⟨A₀, Φ₀, r₀, hr₀, hCont₀, hA₀_0, hΦ₀_0, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = Φ₀ (A₀ w₁) := (hLeft₀ w₁ (hImg_sub hw₁)).symm
        _ = Φ₀ (A₀ w₂) := by rw [hEq]
        _ = w₂ := hLeft₀ w₂ (hImg_sub hw₂)
    · intro p hp1 hp2
      obtain ⟨hΦ_in, hAΦ⟩ := hRight₀ p hp1 hp2
      exact ⟨hU₀_sub hΦ_in, hAΦ⟩


theorem fc1sacf_postsurgery_rim_unfolding_and_surf2 : FC1SACFFlatLinkEngine →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
        E_safe cells_E t_of_cell δ_surg →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SACFClosedFaceSimplexSpec W₁₁ t₀ K₁ X₀₁ E_safe cells_E t_of_cell
        δ_surg K' ι_K' ι_ref →
      surf2Verts K'.n (fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)) =
        fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref →
      ι_ref '' surf2Carrier K'.n (fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)) =
        (surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) \
          E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}) ∪
        (E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}) ∪
        (E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}) →
      surf2Verts K'.n (fc1SurfTris K' (fc1saX0Ref K₁ X₀₁ K' ι_ref)) =
        fc1saX0Ref K₁ X₀₁ K' ι_ref →
      IsClosedCombSurf2 K'.n (fc1SurfTris K' (fc1saX0Ref K₁ X₀₁ K' ι_ref)) →
      IsClosedCombSurf2 K'.n (fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)) :=
by
  classical
  intro hFlatStar W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
    _hState₁ hSafe hScale hArrRef hCF hVertsPost hCarrPost hVertsRef hSurfRef

  
  have hS3 : ∀ (q₀ : R3),
      q₀ ∈ closedCube3 1 →
      (q₀ 2 = -(1 / 2 : ℝ) ∨ q₀ 2 = (1 / 2 : ℝ)) →
      let ε_z : ℝ := if q₀ 2 = -(1 / 2 : ℝ) then 1 else -1
      let Ω : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧
        (∀ i : Fin 3, |q i - q₀ i| < 1 / 4) ∧
        (q 2 = q₀ 2 ∨ (max (|q 0|) (|q 1|) = 1 ∧ 0 ≤ -ε_z * (q 2 - q₀ 2)))}
      fc1sacfUnfoldAff q₀ q₀ = (0, 0) ∧
      Set.InjOn (fc1sacfUnfoldAff q₀) Ω ∧
      ∃ Φ_inv : ℝ × ℝ → R3,
        Continuous Φ_inv ∧
        Φ_inv (0, 0) = q₀ ∧
        ∀ p : ℝ × ℝ, |p.1| < 1 / 8 → |p.2| < 1 / 8 →
          Φ_inv p ∈ closedCube3 1 ∧
          ((Φ_inv p) 2 = -(1 / 2 : ℝ) ∨ (Φ_inv p) 2 = (1 / 2 : ℝ) ∨
            (max (|(Φ_inv p) 0|) (|(Φ_inv p) 1|) = 1 ∧ 1 / 2 < |(Φ_inv p) 2|)) ∧
          fc1sacfUnfoldAff q₀ (Φ_inv p) = p := by
    intro q₀ hq₀ hz₀ ε_z Ω
    let s₀ : ℝ := fc1sacfRimSign (q₀ 0)
    let s₁ : ℝ := fc1sacfRimSign (q₀ 1)
    have hRimSq : ∀ c : ℝ, fc1sacfRimSign c ^ 2 ≤ 1 := by
      intro c; unfold fc1sacfRimSign; split_ifs <;> norm_num
    have hRimMulLe : ∀ c t : ℝ, |t| ≤ 1 → fc1sacfRimSign c * t ≤ 1 := by
      intro c t ht
      rcases abs_le.mp ht with ⟨_, _⟩
      unfold fc1sacfRimSign; split_ifs <;> linarith
    have hRimMulLt : ∀ c d : ℝ, |c| ≤ 1 → |d| < 1 / 8 → fc1sacfRimSign c * (c + d) - 1 < 1 / 8 := by
      intro c d hc hd
      rcases abs_le.mp hc with ⟨_, _⟩
      rcases abs_lt.mp hd with ⟨_, _⟩
      unfold fc1sacfRimSign; split_ifs <;> linarith
    have hRimBox : ∀ c d u : ℝ, |c| ≤ 1 → |d| < 1 / 8 → 0 ≤ u → u < 1 / 8 →
        fc1sacfRimSign c * (c + d) - 1 ≤ u → |(c + d) - fc1sacfRimSign c * u| ≤ 1 := by
      intro c d u hc hd hu_nn hu_lt hle
      rcases abs_le.mp hc with ⟨_, _⟩
      rcases abs_lt.mp hd with ⟨_, _⟩
      unfold fc1sacfRimSign at hle ⊢
      split_ifs at hle ⊢
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hRimEqOne : ∀ c X u : ℝ, 0 < u → u = fc1sacfRimSign c * X - 1 →
        |X - fc1sacfRimSign c * u| = 1 := by
      intro c X u hu_pos hu_eq
      unfold fc1sacfRimSign at hu_eq ⊢
      split_ifs at hu_eq ⊢
      · have hval : X - 1 * u = 1 := by linarith
        rw [hval]; norm_num
      · have hval : X - (-1) * u = -1 := by linarith
        rw [hval]; norm_num
      · linarith
    have hWallHit : ∀ c t u₀ : ℝ, |t| = 1 → |t - c| < 1 / 4 →
        fc1sacfRimSign c * (t + fc1sacfRimSign c * u₀) - 1 = u₀ := by
      intro c t u₀ ht htc
      rcases abs_lt.mp htc with ⟨_, _⟩
      rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
      · have hc_ge : 1 / 2 ≤ c := by linarith
        unfold fc1sacfRimSign
        simp only [hc_ge, ↓reduceIte]; ring
      · have hc_le : c ≤ -(1 / 2 : ℝ) := by linarith
        have hc_not : ¬ (1 / 2 ≤ c) := by linarith
        unfold fc1sacfRimSign
        simp only [hc_not, hc_le, ↓reduceIte]; ring
    have hUnfEval : ∀ q : R3, fc1sacfUnfoldAff q₀ q =
        ((q 0 - q₀ 0) - ε_z * s₀ * (q 2 - q₀ 2),
         (q 1 - q₀ 1) - ε_z * s₁ * (q 2 - q₀ 2)) := by
      intro q
      dsimp only [ε_z, s₀, s₁]
      ext <;> simp [fc1sacfUnfoldAff, fc1sacfUnfoldLin] <;> split_ifs <;> ring
    have hUnf0 : fc1sacfUnfoldAff q₀ q₀ = (0, 0) := by
      rw [hUnfEval]; simp
    have hε_sq : ε_z * ε_z = 1 := by
      dsimp only [ε_z]; split_ifs <;> norm_num
    have hε_abs : |ε_z| = 1 := by
      dsimp only [ε_z]; split_ifs <;> norm_num
    have hz₀_eps : q₀ 2 = -(1 / 2 : ℝ) * ε_z := by
      dsimp only [ε_z]
      rcases hz₀ with hneg | hpos
      · simp only [hneg, ↓reduceIte]; ring
      · rw [hpos]; norm_num
    let uFn : ℝ × ℝ → ℝ := fun p =>
      max (0 : ℝ) (max (s₀ * (q₀ 0 + p.1) - 1) (s₁ * (q₀ 1 + p.2) - 1))
    let Φ_inv : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3 ((q₀ 0 + p.1) - s₀ * uFn p)
        ((q₀ 1 + p.2) - s₁ * uFn p) (q₀ 2 - ε_z * uFn p)
    have hCont_u : Continuous uFn := by
      dsimp only [uFn]
      exact continuous_const.max
        (((continuous_const.mul (continuous_const.add continuous_fst)).sub continuous_const).max
         ((continuous_const.mul (continuous_const.add continuous_snd)).sub continuous_const))
    have hCont_Φ : Continuous Φ_inv := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [Φ_inv, BraidClosure.mkR3]
      · exact (continuous_const.add continuous_fst).sub (continuous_const.mul hCont_u)
      · exact (continuous_const.add continuous_snd).sub (continuous_const.mul hCont_u)
      · exact continuous_const.sub (continuous_const.mul hCont_u)
    have hRecover : ∀ q ∈ Ω, Φ_inv (fc1sacfUnfoldAff q₀ q) = q := by
      intro q hq
      rcases hq with ⟨hq_cube, hq_close, hq_cases⟩
      let u₀ : ℝ := -ε_z * (q 2 - q₀ 2)
      have hX : q₀ 0 + (fc1sacfUnfoldAff q₀ q).1 = q 0 + s₀ * u₀ := by
        rw [hUnfEval q]; dsimp only [u₀]; ring
      have hY : q₀ 1 + (fc1sacfUnfoldAff q₀ q).2 = q 1 + s₁ * u₀ := by
        rw [hUnfEval q]; dsimp only [u₀]; ring
      have hu_eq : uFn (fc1sacfUnfoldAff q₀ q) = u₀ := by
        dsimp only [uFn]
        rw [hX, hY]
        rcases hq_cases with hq2 | ⟨hmax1, hu₀_nn⟩
        · have hu₀_zero : u₀ = 0 := by dsimp only [u₀]; rw [hq2]; ring
          rw [hu₀_zero, mul_zero, mul_zero, add_zero, add_zero]
          have hs0 : s₀ * q 0 - 1 ≤ 0 := by linarith [hRimMulLe (q₀ 0) (q 0) (hq_cube 0)]
          have hs1 : s₁ * q 1 - 1 ≤ 0 := by linarith [hRimMulLe (q₀ 1) (q 1) (hq_cube 1)]
          exact max_eq_left (max_le hs0 hs1)
        · apply le_antisymm
          · have hs0 : s₀ * (q 0 + s₀ * u₀) - 1 ≤ u₀ := by
              have h1 := hRimMulLe (q₀ 0) (q 0) (hq_cube 0)
              have h2 := hRimSq (q₀ 0)
              dsimp only [s₀]; nlinarith
            have hs1 : s₁ * (q 1 + s₁ * u₀) - 1 ≤ u₀ := by
              have h1 := hRimMulLe (q₀ 1) (q 1) (hq_cube 1)
              have h2 := hRimSq (q₀ 1)
              dsimp only [s₁]; nlinarith
            exact max_le hu₀_nn (max_le hs0 hs1)
          · rcases max_choice (|q 0|) (|q 1|) with h0 | h1
            · have h0_eq : |q 0| = 1 := h0.symm.trans hmax1
              have hhit : s₀ * (q 0 + s₀ * u₀) - 1 = u₀ :=
                hWallHit (q₀ 0) (q 0) u₀ h0_eq (hq_close 0)
              calc u₀ = s₀ * (q 0 + s₀ * u₀) - 1 := hhit.symm
                _ ≤ max (s₀ * (q 0 + s₀ * u₀) - 1) (s₁ * (q 1 + s₁ * u₀) - 1) := le_max_left _ _
                _ ≤ max 0 (max (s₀ * (q 0 + s₀ * u₀) - 1) (s₁ * (q 1 + s₁ * u₀) - 1)) :=
                    le_max_right _ _
            · have h1_eq : |q 1| = 1 := h1.symm.trans hmax1
              have hhit : s₁ * (q 1 + s₁ * u₀) - 1 = u₀ :=
                hWallHit (q₀ 1) (q 1) u₀ h1_eq (hq_close 1)
              calc u₀ = s₁ * (q 1 + s₁ * u₀) - 1 := hhit.symm
                _ ≤ max (s₀ * (q 0 + s₀ * u₀) - 1) (s₁ * (q 1 + s₁ * u₀) - 1) := le_max_right _ _
                _ ≤ max 0 (max (s₀ * (q 0 + s₀ * u₀) - 1) (s₁ * (q 1 + s₁ * u₀) - 1)) :=
                    le_max_right _ _
      ext i
      fin_cases i
      · change ((q₀ 0 + (fc1sacfUnfoldAff q₀ q).1) - s₀ * uFn (fc1sacfUnfoldAff q₀ q)) = q 0
        rw [hX, hu_eq]; ring
      · change ((q₀ 1 + (fc1sacfUnfoldAff q₀ q).2) - s₁ * uFn (fc1sacfUnfoldAff q₀ q)) = q 1
        rw [hY, hu_eq]; ring
      · change (q₀ 2 - ε_z * uFn (fc1sacfUnfoldAff q₀ q)) = q 2
        rw [hu_eq]
        dsimp only [u₀]
        calc q₀ 2 - ε_z * (-ε_z * (q 2 - q₀ 2))
            = q₀ 2 + (ε_z * ε_z) * (q 2 - q₀ 2) := by ring
          _ = q 2 := by rw [hε_sq]; ring
    have hq₀_mem : q₀ ∈ Ω := by
      refine ⟨hq₀, fun i => ?_, Or.inl rfl⟩
      rw [sub_self, abs_zero]; norm_num
    have hInj : Set.InjOn (fc1sacfUnfoldAff q₀) Ω := by
      intro q₁ hq₁ q₂ hq₂ hEq
      rw [← hRecover q₁ hq₁, ← hRecover q₂ hq₂, hEq]
    have hΦ0 : Φ_inv (0, 0) = q₀ := by
      rw [← hUnf0]
      exact hRecover q₀ hq₀_mem
    refine ⟨hUnf0, hInj, Φ_inv, hCont_Φ, hΦ0, ?_⟩
    intro p hp1 hp2
    have hu_nn : 0 ≤ uFn p := le_max_left _ _
    have hu_lt : uFn p < 1 / 8 := by
      dsimp only [uFn]
      exact max_lt (by norm_num)
        (max_lt (hRimMulLt (q₀ 0) p.1 (hq₀ 0) hp1) (hRimMulLt (q₀ 1) p.2 (hq₀ 1) hp2))
    have hc0 : (Φ_inv p) 0 = (q₀ 0 + p.1) - s₀ * uFn p := rfl
    have hc1 : (Φ_inv p) 1 = (q₀ 1 + p.2) - s₁ * uFn p := rfl
    have hc2 : (Φ_inv p) 2 = q₀ 2 - ε_z * uFn p := rfl
    have hb0 : |(Φ_inv p) 0| ≤ 1 := by
      rw [hc0]
      exact hRimBox (q₀ 0) p.1 (uFn p) (hq₀ 0) hp1 hu_nn hu_lt
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hb1 : |(Φ_inv p) 1| ≤ 1 := by
      rw [hc1]
      exact hRimBox (q₀ 1) p.2 (uFn p) (hq₀ 1) hp2 hu_nn hu_lt
        (le_trans (le_max_right _ _) (le_max_right _ _))
    have habs2 : |(Φ_inv p) 2| = 1 / 2 + uFn p := by
      rw [hc2, hz₀_eps, show -(1 / 2 : ℝ) * ε_z - ε_z * uFn p = (-ε_z) * (1 / 2 + uFn p) by ring,
        abs_mul, abs_neg, hε_abs, one_mul, abs_of_nonneg (by linarith)]
    have hCube : Φ_inv p ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · change |(Φ_inv p) 0| ≤ 1; exact hb0
      · change |(Φ_inv p) 1| ≤ 1; exact hb1
      · change |(Φ_inv p) 2| ≤ 1; rw [habs2]; linarith
    have hLand : (Φ_inv p) 2 = -(1 / 2 : ℝ) ∨ (Φ_inv p) 2 = (1 / 2 : ℝ) ∨
        (max (|(Φ_inv p) 0|) (|(Φ_inv p) 1|) = 1 ∧ 1 / 2 < |(Φ_inv p) 2|) := by
      rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
      · rw [hc2, ← hu0, mul_zero, sub_zero]
        rcases hz₀ with hneg | hpos
        · exact Or.inl hneg
        · exact Or.inr (Or.inl hpos)
      · right; right
        refine ⟨?_, by rw [habs2]; linarith⟩
        have hmax_u : max (s₀ * (q₀ 0 + p.1) - 1) (s₁ * (q₀ 1 + p.2) - 1) = uFn p := by
          dsimp only [uFn] at hu_pos ⊢
          exact (max_eq_right (by
            by_contra hle
            have hlt : max (s₀ * (q₀ 0 + p.1) - 1) (s₁ * (q₀ 1 + p.2) - 1) < 0 := not_le.mp hle
            linarith [max_eq_left (le_of_lt hlt)])).symm
        rcases max_choice (s₀ * (q₀ 0 + p.1) - 1) (s₁ * (q₀ 1 + p.2) - 1) with hm0 | hm1
        · have heq0 : |(Φ_inv p) 0| = 1 := by
            rw [hc0]
            exact hRimEqOne (q₀ 0) (q₀ 0 + p.1) (uFn p) hu_pos (hmax_u.symm.trans hm0)
          rw [heq0]
          exact max_eq_left hb1
        · have heq1 : |(Φ_inv p) 1| = 1 := by
            rw [hc1]
            exact hRimEqOne (q₀ 1) (q₀ 1 + p.2) (uFn p) hu_pos (hmax_u.symm.trans hm1)
          rw [heq1]
          exact max_eq_right hb0
    have hRightInv : fc1sacfUnfoldAff q₀ (Φ_inv p) = p := by
      rw [hUnfEval (Φ_inv p), hc0, hc1, hc2]
      ext
      · dsimp only
        calc ((q₀ 0 + p.1 - s₀ * uFn p) - q₀ 0) - ε_z * s₀ * ((q₀ 2 - ε_z * uFn p) - q₀ 2)
            = p.1 - s₀ * uFn p + (ε_z * ε_z) * s₀ * uFn p := by ring
          _ = p.1 := by rw [hε_sq]; ring
      · dsimp only
        calc ((q₀ 1 + p.2 - s₁ * uFn p) - q₀ 1) - ε_z * s₁ * ((q₀ 2 - ε_z * uFn p) - q₀ 2)
            = p.2 - s₁ * uFn p + (ε_z * ε_z) * s₁ * uFn p := by ring
          _ = p.2 := by rw [hε_sq]; ring
    exact ⟨hCube, hLand, hRightInv⟩

  
  have hS5_1 : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris ≠ [] → tris.Nodup → (∀ f ∈ tris, f.card = 3) →
      (∀ v ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
      IsClosedCombSurf2 N tris := by
    intro N tris hNe hNodup hCard3 hLinks
    refine ⟨hNe, hNodup, hCard3, ?_, hLinks⟩
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he_card, f₀, hf₀_mem, he_sub⟩
    rcases Finset.card_eq_two.mp he_card with ⟨v, u, hvu, rfl⟩
    have hv_f₀ : v ∈ f₀ := he_sub (Finset.mem_insert_self v {u})
    have hu_f₀ : u ∈ f₀ := he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    have hv_vert : v ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₀, hf₀_mem, hv_f₀⟩
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
    have hu_lk : u ∈ lkVerts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₀ \ {v}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true hv_f₀⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hu_f₀, Finset.notMem_singleton.mpr hvu.symm⟩
    have hdeg2 : (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 :=
      (hLinks v hv_vert).2 u hu_lk
    have hLenEq : ∀ L : List (Finset (Fin N)),
        (((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length =
        (L.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro L
      induction L with
      | nil => rfl
      | cons f fs ih =>
        by_cases hvf : v ∈ f
        · by_cases huf : u ∈ f
          · have hus : u ∈ f \ {v} :=
              Finset.mem_sdiff.mpr ⟨huf, Finset.notMem_singleton.mpr hvu.symm⟩
            have hsub : ({v, u} : Finset (Fin N)) ⊆ f :=
              Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr huf⟩
            simp [hvf, hus, hsub, ih]
          · have hnus : ¬ (u ∈ f \ {v}) := fun hm => huf (Finset.mem_sdiff.mp hm).1
            have hnsub : ¬ (({v, u} : Finset (Fin N)) ⊆ f) := fun hs =>
              huf (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))
            simp [hvf, hnus, hnsub, ih]
        · have hnsub : ¬ (({v, u} : Finset (Fin N)) ⊆ f) := fun hs =>
            hvf (hs (Finset.mem_insert_self v {u}))
          simp [hvf, hnsub, ih]
    rw [← hLenEq tris]
    exact hdeg2

  
  have hS5_2 : ∀ (N : ℕ) (tris₁ tris₂ : List (Finset (Fin N))) (v : Fin N),
      IsClosedCombSurf2 N tris₂ → tris₁.Nodup → v ∈ surf2Verts N tris₂ →
      (∀ f : Finset (Fin N), v ∈ f → (f ∈ tris₁ ↔ f ∈ tris₂)) →
      let lkEdges := (tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro N tris₁ tris₂ v hSurf₂ hNodup₁ hv₂ hEqInc
    let L₁ := tris₁.filter (fun f => decide (v ∈ f))
    let L₂ := tris₂.filter (fun f => decide (v ∈ f))
    have hPermL : L₁.Perm L₂ := by
      rw [List.perm_ext_iff_of_nodup (hNodup₁.filter _) (hSurf₂.2.1.filter _)]
      intro f
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hf, hvf⟩ => ⟨(hEqInc f hvf).mp hf, hvf⟩,
             fun ⟨hf, hvf⟩ => ⟨(hEqInc f hvf).mpr hf, hvf⟩⟩
    let lk₁ := L₁.map (fun f => f \ {v})
    let lk₂ := L₂.map (fun f => f \ {v})
    have hPerm_lk : lk₁.Perm lk₂ := hPermL.map _
    have hVertsEq : (Finset.univ.filter (fun u => ∃ s ∈ lk₁, u ∈ s)) =
        (Finset.univ.filter (fun u => ∃ s ∈ lk₂, u ∈ s)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPerm_lk.mem_iff]
    have hRelEq : (fun a b : Fin N => ∃ c ∈ lk₁, a ∈ c ∧ b ∈ c) =
        (fun a b : Fin N => ∃ c ∈ lk₂, a ∈ c ∧ b ∈ c) := by
      ext a b
      simp only [hPerm_lk.mem_iff]
    obtain ⟨hConn₂, hDeg₂⟩ := hSurf₂.2.2.2.2 v hv₂
    dsimp only at hConn₂ hDeg₂ ⊢
    change IsSimpleGraphConn (Finset.univ.filter (fun u => ∃ s ∈ lk₁, u ∈ s)) lk₁ ∧
      ∀ u ∈ Finset.univ.filter (fun u => ∃ s ∈ lk₁, u ∈ s),
        (lk₁.filter (fun s => decide (u ∈ s))).length = 2
    refine ⟨?_, ?_⟩
    · unfold IsSimpleGraphConn at hConn₂ ⊢
      rw [hVertsEq, hRelEq]
      exact hConn₂
    · intro u hu
      rw [(hPerm_lk.filter (fun s => decide (u ∈ s))).length_eq]
      exact hDeg₂ u (hVertsEq ▸ hu)

  
  have hS5_3 : ∀ (N M : ℕ) (tris : List (Finset (Fin N))) (ι : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)),
      Set.InjOn ι (surf2Carrier N tris) →
      ∀ v ∈ surf2Verts N tris, ∀ γ : ℝ × ℝ → (Fin M → ℝ),
        ContinuousOn γ {p : ℝ × ℝ | |p.1| < 1 / 8 ∧ |p.2| < 1 / 8} →
        γ (0, 0) = ι (Pi.single v 1) →
        (∀ p : ℝ × ℝ, |p.1| < 1 / 8 → |p.2| < 1 / 8 → γ p ∈ ι '' surf2Carrier N tris) →
        ∃ r_v : ℝ, 0 < r_v ∧ r_v ≤ 1 / 8 ∧
          ∀ p : ℝ × ℝ, |p.1| < r_v → |p.2| < r_v →
            ∃ z ∈ {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f},
              ι z = γ p := by
    intro N M tris ι hInj v hv γ hCont_γ hγ0 hMaps_γ
    have hCompSimp : ∀ f : Finset (Fin N), IsCompact (simplexCarrier N f) := by
      intro f
      let Box : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)
      have hCompBox : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl : IsClosed (simplexCarrier N f) := by
        have hEq : simplexCarrier N f =
            (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
            {w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
            (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ f → w i = 0}) := by
          ext w
          simp [simplexCarrier, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const)).inter (isClosed_iInter fun i => ?_)
        by_cases hif : i ∈ f
        · have hUniv : {w : Fin N → ℝ | i ∉ f → w i = 0} = Set.univ := by
            ext w; simp [hif]
          rw [hUniv]; exact isClosed_univ
        · have hZero : {w : Fin N → ℝ | i ∉ f → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
            ext w; simp [hif]
          rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hCompBox hCl ?_
      intro w hw i _
      exact ⟨hw.1 i, by
        have hle := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        linarith [hw.2.1]⟩
    let S_carr := surf2Carrier N tris
    let Y_carr := ι '' S_carr
    have hCompSurf : IsCompact S_carr := by
      have hEq : S_carr = ⋃ f ∈ tris.toFinset, simplexCarrier N f := by
        ext w; simp [S_carr, surf2Carrier]
      rw [hEq]
      exact tris.toFinset.isCompact_biUnion (fun f _ => hCompSimp f)
    have : CompactSpace ↥S_carr := isCompact_iff_compactSpace.mp hCompSurf
    have hCont_ι : Continuous ι := ι.continuous_of_finiteDimensional
    let f_sub : ↥S_carr → ↥Y_carr := fun x => ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
    have hBij_sub : Function.Bijective f_sub := by
      refine ⟨fun x₁ x₂ h => Subtype.ext (hInj x₁.2 x₂.2 (congrArg Subtype.val h)), ?_⟩
      rintro ⟨w, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    let e_carr : ↥S_carr ≃ ↥Y_carr := Equiv.ofBijective f_sub hBij_sub
    have hCont_e : Continuous ⇑e_carr :=
      (hCont_ι.comp continuous_subtype_val).subtype_mk _
    have hCont_symm : Continuous ⇑e_carr.symm :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 hCont_e
    let η_inv : (Fin M → ℝ) → (Fin N → ℝ) := fun w =>
      if hw : w ∈ Y_carr then (e_carr.symm ⟨w, hw⟩).1 else 0
    have hCont_η : ContinuousOn η_inv Y_carr := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Y_carr.domRestrict η_inv = Subtype.val ∘ e_carr.symm := by
        funext y
        change η_inv y.1 = (e_carr.symm y).1
        simp only [η_inv, y.2, ↓reduceDIte]
      rw [hEq]
      exact continuous_subtype_val.comp hCont_symm
    have hLeft_η : ∀ z ∈ S_carr, η_inv (ι z) = z := by
      intro z hz
      have hy : ι z ∈ Y_carr := ⟨z, hz, rfl⟩
      simp only [η_inv, hy, ↓reduceDIte]
      have heq : (⟨ι z, hy⟩ : ↥Y_carr) = e_carr ⟨z, hz⟩ := rfl
      rw [heq, e_carr.symm_apply_apply]
    have hRight_η : ∀ w ∈ Y_carr, η_inv w ∈ S_carr ∧ ι (η_inv w) = w := by
      intro w hw
      simp only [η_inv, hw, ↓reduceDIte]
      refine ⟨(e_carr.symm ⟨w, hw⟩).2, ?_⟩
      exact congrArg Subtype.val (e_carr.apply_symm_apply ⟨w, hw⟩)
    rcases (Finset.mem_filter.mp hv).2 with ⟨f₀, hf₀_mem, hv_f₀⟩
    have hSingle_mem : (Pi.single v (1 : ℝ) : Fin N → ℝ) ∈ S_carr := by
      refine ⟨f₀, hf₀_mem, ?_, ?_, ?_⟩
      · intro i
        by_cases hiv : i = v
        · subst hiv; simp
        · simp [Pi.single_eq_of_ne hiv]
      · simp
      · intro i hif
        have hiv : i ≠ v := fun h => hif (h ▸ hv_f₀)
        exact Pi.single_eq_of_ne hiv 1
    let Sq : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < 1 / 8 ∧ |p.2| < 1 / 8}
    have hOpen_Sq : IsOpen Sq :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    have h0_Sq : ((0 : ℝ), (0 : ℝ)) ∈ Sq := by simp [Sq]
    let g : ℝ × ℝ → ℝ := fun p => η_inv (γ p) v
    have hCont_g : ContinuousOn g Sq :=
      (continuous_apply v).comp_continuousOn
        (hCont_η.comp hCont_γ (fun p hp => hMaps_γ p hp.1 hp.2))
    have hContAt_g : ContinuousAt g (0, 0) :=
      hCont_g.continuousAt (hOpen_Sq.mem_nhds h0_Sq)
    have hg0 : g (0, 0) = 1 := by
      dsimp only [g]
      rw [hγ0, hLeft_η _ hSingle_mem, Pi.single_eq_same]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp hContAt_g (1 / 2) (by norm_num)
    refine ⟨min (1 / 8) δ, lt_min (by norm_num) hδ_pos, min_le_left _ _, ?_⟩
    intro p hp1 hp2
    have hp1_8 : |p.1| < 1 / 8 := lt_of_lt_of_le hp1 (min_le_left _ _)
    have hp2_8 : |p.2| < 1 / 8 := lt_of_lt_of_le hp2 (min_le_left _ _)
    obtain ⟨hz_carr, hιz⟩ := hRight_η (γ p) (hMaps_γ p hp1_8 hp2_8)
    have hdist_p : dist p (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact lt_of_lt_of_le (max_lt hp1 hp2) (min_le_right _ _)
    have hdist_g : dist (g p) (g (0, 0)) < 1 / 2 := hδ_ball hdist_p
    rw [hg0, Real.dist_eq] at hdist_g
    have hzv_pos : 0 < η_inv (γ p) v := by
      dsimp only [g] at hdist_g
      linarith [(abs_lt.mp hdist_g).1]
    rcases hz_carr with ⟨f, hf_mem, hz_f⟩
    have hv_f : v ∈ f := by
      by_contra hvnf
      have hzero : η_inv (γ p) v = 0 := hz_f.2.2 v hvnf
      linarith
    exact ⟨η_inv (γ p), ⟨f, hf_mem, hv_f, hz_f⟩, hιz⟩

  
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let tris_post := fc1SurfTris K' X₀'
  let tris_ref := fc1SurfTris K' X₀_ref

  dsimp only [FC1SSafe2HandleSpec] at hSafe
  rcases hSafe with ⟨_, _, _, _, _, _, hContE, hInjE, _, _, hPartE, _, hRimIff, _, _, _, hNeckSep⟩
  dsimp only [FC1SA1CellInvAndScaleSpec] at hScale
  rcases hScale with ⟨_, _, _, _, hδ_lt_sep, _, _, hUC⟩
  dsimp only [FC1SABdryPreservingArrSpec] at hArrRef
  rcases hArrRef with ⟨_, _, _, _, _, hInjRef, hCarrEq, _⟩
  dsimp only [FC1SACFClosedFaceSimplexSpec] at hCF
  rcases hCF with ⟨_, _, _, hCF_diam, hCF_ref, hCF_post, _, hCF_ref_tri, _, _, _, _, _, hCF_cell⟩

  have hNe_post : tris_post ≠ [] := by
    let q_bot : R3 := BraidClosure.mkR3 0 0 (-(1 / 2 : ℝ))
    have hq_bot_cube : q_bot ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · simp [q_bot, BraidClosure.mkR3]
      · simp [q_bot, BraidClosure.mkR3]
      · simp [q_bot, BraidClosure.mkR3]; norm_num
    have hq_bot_z : q_bot 2 = -(1 / 2 : ℝ) := by
      simp [q_bot, BraidClosure.mkR3]
    have hmem_img : E_safe q_bot ∈ ι_ref '' surf2Carrier K'.n tris_post := by
      rw [hCarrPost]
      exact Or.inl (Or.inr ⟨q_bot, ⟨hq_bot_cube, hq_bot_z⟩, rfl⟩)
    rcases hmem_img with ⟨z_bot, ⟨f_bot, hf_bot, _⟩, _⟩
    intro hNil
    rw [hNil] at hf_bot
    exact List.not_mem_nil hf_bot

  have hNodup_post : tris_post.Nodup := by
    dsimp only [tris_post, fc1SurfTris]
    exact (Finset.nodup_toList _).filter _

  have hCard3_post : ∀ f ∈ tris_post, f.card = 3 := by
    intro f hf
    dsimp only [tris_post, fc1SurfTris] at hf
    exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)).2

  have hSubK' : surf2Carrier K'.n tris_post ⊆ K'.carrier := by
    rintro z ⟨f, hf, hz⟩
    dsimp only [tris_post, fc1SurfTris] at hf
    obtain ⟨t', ht', hf_sub⟩ := of_decide_eq_true (List.mem_filter.mp hf).2
    exact ⟨t', ht', hz.1, hz.2.1, fun i hi => hz.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hInjSurf : Set.InjOn ι_ref (surf2Carrier K'.n tris_post) :=
    hInjRef.mono hSubK'

  let invE : (Fin K₁.n → ℝ) → R3 := fun w =>
    if h : ∃ q ∈ closedCube3 1, E_safe q = w then Classical.choose h else 0
  have hLeftE : ∀ q ∈ closedCube3 1, invE (E_safe q) = q := by
    intro q hq
    have hex : ∃ q' ∈ closedCube3 1, E_safe q' = E_safe q := ⟨q, hq, rfl⟩
    simp only [invE, hex, ↓reduceDIte]
    exact hInjE (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2

  have hSingleSimp : ∀ (v : Fin K'.n) (f : Finset (Fin K'.n)),
      v ∈ f → (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) ∈ zhSimplexCarrier K'.n f := by
    intro v f hvf
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiv : i = v
      · subst hiv; simp
      · simp [Pi.single_eq_of_ne hiv]
    · simp
    · intro i hif
      have hiv : i ≠ v := fun h => hif (h ▸ hvf)
      exact Pi.single_eq_of_ne hiv 1

  refine hS5_1 K'.n tris_post hNe_post hNodup_post hCard3_post ?_
  intro v hv_surf
  have hv_X0' : v ∈ X₀' := by
    dsimp only [X₀', tris_post] at hv_surf ⊢
    rwa [← hVertsPost]
  let w_v : Fin K₁.n → ℝ := ι_ref (Pi.single v 1)

  by_cases hInNeck : w_v ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}
  · 
    rcases hInNeck with ⟨q₀, ⟨hq₀_cube, hq₀_z_le⟩, hq₀_E⟩
    have hq₀_z : q₀ 2 = -(1 / 2 : ℝ) ∨ q₀ 2 = (1 / 2 : ℝ) := by
      have hv_mem := (Finset.mem_filter.mp hv_X0').2
      dsimp only [fc1saX0Prime] at hv_mem
      rcases hv_mem with ⟨hw_S, hw_not_A⟩ | ⟨q₁, ⟨hq₁_cube, hq₁_z⟩, hq₁_E⟩
      · have hq₀_rim : max (|q₀ 0|) (|q₀ 1|) = 1 :=
          (hRimIff q₀ hq₀_cube).mp (hq₀_E.symm ▸ hw_S)
        have hq₀_ge : 1 / 2 ≤ |q₀ 2| := by
          by_contra hlt
          exact hw_not_A ⟨q₀, ⟨hq₀_cube, hq₀_rim, not_le.mp hlt⟩, hq₀_E⟩
        have hq₀_abs : |q₀ 2| = 1 / 2 := le_antisymm hq₀_z_le hq₀_ge
        rcases eq_or_eq_neg_of_abs_eq hq₀_abs with hpos | hneg
        · exact Or.inr hpos
        · exact Or.inl hneg
      · have hq₀_eq : q₀ = q₁ := hInjE hq₀_cube hq₁_cube (hq₀_E.trans hq₁_E.symm)
        rwa [hq₀_eq]

    let ε_z : ℝ := if q₀ 2 = -(1 / 2 : ℝ) then 1 else -1
    let Ω : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧
      (∀ i : Fin 3, |q i - q₀ i| < 1 / 4) ∧
      (q 2 = q₀ 2 ∨ (max (|q 0|) (|q 1|) = 1 ∧ 0 ≤ -ε_z * (q 2 - q₀ 2)))}

    
    have hPull : ∀ f' ∈ tris_post, v ∈ f' →
        ∃ H ∈ cells_E, ∀ z ∈ zhSimplexCarrier K'.n f',
          let q := fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z)
          q ∈ Ω ∧ E_safe q = ι_ref z := by
      intro f' hf' hvf'
      obtain ⟨_, ⟨t', ht', hf'_sub⟩, hTri3⟩ := (hCF_post f').mp hf'
      have hAct : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨hf'_sub hvf', Finset.mem_union_right _ hv_X0'⟩⟩
      have hVertDist : ∀ u ∈ f', dist (ι_ref (Pi.single u 1)) w_v < δ_surg :=
        fun u hu => hCF_diam t' ht' hAct u (hf'_sub hu) v (hf'_sub hvf')
      have hBaryDist : ∀ z ∈ zhSimplexCarrier K'.n f', dist (ι_ref z) w_v < δ_surg := by
        intro z ⟨hz_nn, hz_sum, hz_supp⟩
        have hsum_f : ∑ u ∈ f', z u = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ f') (fun j _ hj => hz_supp j hj)]
          exact hz_sum
        have hz_decomp : z = ∑ u ∈ f', z u • (Pi.single u 1 : Fin K'.n → ℝ) := by
          ext k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq]
          by_cases hk : k ∈ f'
          · simp [hk]
          · simp [hk, hz_supp k hk]
        have hex_pos : ∃ u ∈ f', 0 < z u := by
          by_contra hAll
          have hle : ∑ u ∈ f', z u ≤ 0 :=
            Finset.sum_nonpos (fun u hu => not_lt.mp (fun hp => hAll ⟨u, hu, hp⟩))
          linarith
        have hdiff : ι_ref z - w_v =
            ∑ u ∈ f', z u • (ι_ref (Pi.single u 1) - w_v) := by
          conv_lhs => rw [hz_decomp]
          rw [map_sum]
          have hw : w_v = (∑ u ∈ f', z u) • w_v := by rw [hsum_f, one_smul]
          conv_lhs => rw [hw]
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_smul, smul_sub]
        rw [dist_eq_norm, hdiff]
        calc ‖∑ u ∈ f', z u • (ι_ref (Pi.single u 1) - w_v)‖
            ≤ ∑ u ∈ f', ‖z u • (ι_ref (Pi.single u 1) - w_v)‖ := norm_sum_le _ _
          _ < ∑ u ∈ f', z u * δ_surg := by
              refine Finset.sum_lt_sum ?_ ?_
              · intro u hu
                rw [norm_smul, Real.norm_of_nonneg (hz_nn u), ← dist_eq_norm]
                exact mul_le_mul_of_nonneg_left (le_of_lt (hVertDist u hu)) (hz_nn u)
              · obtain ⟨u₀, hu₀, hpos₀⟩ := hex_pos
                refine ⟨u₀, hu₀, ?_⟩
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hpos₀), ← dist_eq_norm]
                exact mul_lt_mul_of_pos_left (hVertDist u₀ hu₀) hpos₀
          _ = (∑ u ∈ f', z u) * δ_surg := (Finset.sum_mul _ _ _).symm
          _ = δ_surg := by rw [hsum_f, one_mul]
      have hSubCube : ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' closedCube3 1 := by
        rintro _ ⟨z, hz, rfl⟩
        rcases hTri3 with hSubS | hSubNeg | hSubPos
        · have hz_SA : ι_ref z ∈ S_all \ A_open := hSubS ⟨z, hz, rfl⟩
          have hz_K' : z ∈ K'.carrier :=
            ⟨t', ht', hz.1, hz.2.1, fun i hi => hz.2.2 i (fun hif => hi (hf'_sub hif))⟩
          have hz_K1 : ι_ref z ∈ K₁.carrier := by
            rw [← hCarrEq]; exact ⟨z, hz_K', rfl⟩
          have hw_neck : w_v ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2} :=
            ⟨q₀, ⟨hq₀_cube, hq₀_z_le⟩, hq₀_E⟩
          have hdist_sep : dist (ι_ref z) w_v < δ_sep :=
            lt_trans (hBaryDist z hz) hδ_lt_sep
          rcases hNeckSep w_v hw_neck (ι_ref z) hz_K1 hdist_sep with
            ⟨q, ⟨hq_cube, _⟩, hq_eq⟩ | ⟨hnot_S, _⟩
          · exact ⟨q, hq_cube, hq_eq⟩
          · exact False.elim (hnot_S hz_SA.1)
        · rcases hSubNeg ⟨z, hz, rfl⟩ with ⟨q, ⟨hq_cube, _⟩, hq_eq⟩
          exact ⟨q, hq_cube, hq_eq⟩
        · rcases hSubPos ⟨z, hz, rfl⟩ with ⟨q, ⟨hq_cube, _⟩, hq_eq⟩
          exact ⟨q, hq_cube, hq_eq⟩
      obtain ⟨H, hH_mem, hH_inv⟩ := hCF_cell t' ht' f' hf'_sub ⟨v, hvf'⟩ hAct hSubCube
      refine ⟨H, hH_mem, ?_⟩
      intro z hz
      let q := fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z)
      obtain ⟨hq_cell, hq_E⟩ := hH_inv z hz
      have hq_cube : q ∈ closedCube3 1 := by
        rw [hPartE.2.2]
        exact ⟨H, hH_mem, hq_cell⟩
      have hq_close : ∀ i : Fin 3, |q i - q₀ i| < 1 / 4 := by
        refine hUC q hq_cube q₀ hq₀_cube ?_
        rw [hq_E, hq₀_E]
        exact hBaryDist z hz
      have hw_v_img : w_v ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
        ⟨Pi.single v 1, hSingleSimp v f' hvf', rfl⟩
      have hz_img : ι_ref z ∈ ι_ref '' zhSimplexCarrier K'.n f' := ⟨z, hz, rfl⟩
      have hq_dich : q 2 = q₀ 2 ∨ (max (|q 0|) (|q 1|) = 1 ∧ 0 ≤ -ε_z * (q 2 - q₀ 2)) := by
        rcases hTri3 with hSubS | hSubNeg | hSubPos
        · right
          have hz_SA : E_safe q ∈ S_all \ A_open := hq_E.symm ▸ hSubS hz_img
          have hq_rim : max (|q 0|) (|q 1|) = 1 := (hRimIff q hq_cube).mp hz_SA.1
          have hq_ge : 1 / 2 ≤ |q 2| := by
            by_contra hlt
            exact hz_SA.2 ⟨q, ⟨hq_cube, hq_rim, not_le.mp hlt⟩, rfl⟩
          have hq2_cases : 1 / 2 ≤ q 2 ∨ q 2 ≤ -(1 / 2 : ℝ) := by
            by_contra h
            have h1 : q 2 < 1 / 2 := not_le.mp (fun hp => h (Or.inl hp))
            have h2 : -(1 / 2 : ℝ) < q 2 := not_le.mp (fun hn => h (Or.inr hn))
            exact not_lt_of_ge hq_ge (abs_lt.mpr ⟨h2, h1⟩)
          rcases abs_lt.mp (hq_close 2) with ⟨_, _⟩
          refine ⟨hq_rim, ?_⟩
          rcases hq₀_z with hq0_neg | hq0_pos
          · dsimp only [ε_z]
            simp only [hq0_neg, ↓reduceIte]
            rcases hq2_cases with hp | hn <;> linarith
          · have hne : ¬ (q₀ 2 = -(1 / 2 : ℝ)) := by linarith
            dsimp only [ε_z]
            simp only [hne, ↓reduceIte]
            rcases hq2_cases with hp | hn <;> linarith
        · left
          rcases hSubNeg hw_v_img with ⟨q_a, ⟨hqa_cube, hqa_z⟩, hqa_eq⟩
          rcases hSubNeg hz_img with ⟨q_b, ⟨hqb_cube, hqb_z⟩, hqb_eq⟩
          have hqa_q0 : q_a = q₀ := hInjE hqa_cube hq₀_cube (hqa_eq.trans hq₀_E.symm)
          have hqb_q : q_b = q := hInjE hqb_cube hq_cube (hqb_eq.trans hq_E.symm)
          rw [← hqb_q, hqb_z, ← hqa_q0, hqa_z]
        · left
          rcases hSubPos hw_v_img with ⟨q_a, ⟨hqa_cube, hqa_z⟩, hqa_eq⟩
          rcases hSubPos hz_img with ⟨q_b, ⟨hqb_cube, hqb_z⟩, hqb_eq⟩
          have hqa_q0 : q_a = q₀ := hInjE hqa_cube hq₀_cube (hqa_eq.trans hq₀_E.symm)
          have hqb_q : q_b = q := hInjE hqb_cube hq_cube (hqb_eq.trans hq_E.symm)
          rw [← hqb_q, hqb_z, ← hqa_q0, hqa_z]
      exact ⟨⟨hq_cube, hq_close, hq_dich⟩, hq_E⟩

    obtain ⟨hUnf0, hInjUnf, Φ_inv, hCont_Φinv, hΦinv0, hΦinv_props⟩ :=
      hS3 q₀ hq₀_cube hq₀_z
    let Ψ_v : (Fin K'.n → ℝ) → ℝ × ℝ := fun z => fc1sacfUnfoldAff q₀ (invE (ι_ref z))
    have hΨ0 : Ψ_v (Pi.single v 1) = (0, 0) := by
      dsimp only [Ψ_v]
      change fc1sacfUnfoldAff q₀ (invE w_v) = (0, 0)
      rw [← hq₀_E, hLeftE q₀ hq₀_cube, hUnf0]
    have hStarPull : ∀ z ∈ {z : Fin K'.n → ℝ | ∃ f ∈ tris_post, v ∈ f ∧ z ∈ zhSimplexCarrier K'.n f},
        invE (ι_ref z) ∈ Ω ∧ E_safe (invE (ι_ref z)) = ι_ref z := by
      rintro z ⟨f, hf, hvf, hz⟩
      obtain ⟨H, _, hHz⟩ := hPull f hf hvf
      obtain ⟨hq_Om, hq_E⟩ := hHz z hz
      have hinv_eq : invE (ι_ref z) = fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z) := by
        conv_lhs => rw [← hq_E]
        exact hLeftE _ hq_Om.1
      rw [hinv_eq]
      exact ⟨hq_Om, hq_E⟩
    have hInjΨ : Set.InjOn Ψ_v
        {z : Fin K'.n → ℝ | ∃ f ∈ tris_post, v ∈ f ∧ z ∈ zhSimplexCarrier K'.n f} := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨hOm₁, hE₁⟩ := hStarPull z₁ hz₁
      obtain ⟨hOm₂, hE₂⟩ := hStarPull z₂ hz₂
      have hq_eq : invE (ι_ref z₁) = invE (ι_ref z₂) := hInjUnf hOm₁ hOm₂ hEq
      have hι_eq : ι_ref z₁ = ι_ref z₂ := by rw [← hE₁, ← hE₂, hq_eq]
      have hz₁_carr : z₁ ∈ surf2Carrier K'.n tris_post := by
        rcases hz₁ with ⟨f₁, hf₁, _, hzf₁⟩; exact ⟨f₁, hf₁, hzf₁⟩
      have hz₂_carr : z₂ ∈ surf2Carrier K'.n tris_post := by
        rcases hz₂ with ⟨f₂, hf₂, _, hzf₂⟩; exact ⟨f₂, hf₂, hzf₂⟩
      exact hInjSurf hz₁_carr hz₂_carr hι_eq
    have hAffΨ : ∀ f ∈ tris_post, v ∈ f →
        ∃ A : (Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ_v A (zhSimplexCarrier K'.n f) := by
      intro f hf hvf
      obtain ⟨H, _, hHz⟩ := hPull f hf hvf
      refine ⟨(fc1sacfUnfoldAff q₀).comp
        ((fc1saCellInvAff E_safe (t_of_cell H) H).comp ι_ref.toAffineMap), ?_⟩
      intro z hz
      obtain ⟨hq_Om, hq_E⟩ := hHz z hz
      dsimp only [Ψ_v]
      change fc1sacfUnfoldAff q₀ (invE (ι_ref z)) =
        fc1sacfUnfoldAff q₀ (fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z))
      have hinv_eq : invE (ι_ref z) = fc1saCellInvAff E_safe (t_of_cell H) H (ι_ref z) := by
        conv_lhs => rw [← hq_E]
        exact hLeftE _ hq_Om.1
      rw [hinv_eq]
    let γ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p => E_safe (Φ_inv p)
    have hCont_γ : ContinuousOn γ {p : ℝ × ℝ | |p.1| < 1 / 8 ∧ |p.2| < 1 / 8} :=
      hContE.comp hCont_Φinv.continuousOn (fun p hp => (hΦinv_props p hp.1 hp.2).1)
    have hγ0 : γ (0, 0) = ι_ref (Pi.single v 1) := by
      dsimp only [γ]
      rw [hΦinv0, hq₀_E]
    have hMaps_γ : ∀ p : ℝ × ℝ, |p.1| < 1 / 8 → |p.2| < 1 / 8 →
        γ p ∈ ι_ref '' surf2Carrier K'.n tris_post := by
      intro p hp1 hp2
      rw [hCarrPost]
      obtain ⟨hq_cube, hq_land, _⟩ := hΦinv_props p hp1 hp2
      rcases hq_land with hneg | hpos | ⟨hq_rim, hq_gt⟩
      · exact Or.inl (Or.inr ⟨Φ_inv p, ⟨hq_cube, hneg⟩, rfl⟩)
      · exact Or.inr ⟨Φ_inv p, ⟨hq_cube, hpos⟩, rfl⟩
      · left; left
        refine ⟨(hRimIff (Φ_inv p) hq_cube).mpr hq_rim, ?_⟩
        rintro ⟨q', ⟨hq'_cube, _, hq'_lt⟩, hq'_eq⟩
        have hqq' : q' = Φ_inv p := hInjE hq'_cube hq_cube hq'_eq
        rw [hqq'] at hq'_lt
        linarith
    obtain ⟨r_v, hr_v_pos, hr_v_le, hr_v_cov⟩ :=
      hS5_3 K'.n K₁.n tris_post ι_ref hInjSurf v hv_surf γ hCont_γ hγ0 hMaps_γ
    have hCovΨ : {p : ℝ × ℝ | |p.1| < r_v ∧ |p.2| < r_v} ⊆
        Ψ_v '' {z : Fin K'.n → ℝ | ∃ f ∈ tris_post, v ∈ f ∧ z ∈ zhSimplexCarrier K'.n f} := by
      intro p hp
      have hp1_8 : |p.1| < 1 / 8 := lt_of_lt_of_le hp.1 hr_v_le
      have hp2_8 : |p.2| < 1 / 8 := lt_of_lt_of_le hp.2 hr_v_le
      obtain ⟨z, hz_star, hιz⟩ := hr_v_cov p hp.1 hp.2
      obtain ⟨hq_cube, _, hq_unf⟩ := hΦinv_props p hp1_8 hp2_8
      refine ⟨z, hz_star, ?_⟩
      dsimp only [Ψ_v]
      rw [hιz]
      change fc1sacfUnfoldAff q₀ (invE (E_safe (Φ_inv p))) = p
      rw [hLeftE (Φ_inv p) hq_cube, hq_unf]
    exact hFlatStar K'.n tris_post v Ψ_v r_v
      hNodup_post hCard3_post hv_surf hr_v_pos hΨ0 hInjΨ hAffΨ hCovΨ
  · 
    have hw_v_S : w_v ∈ S_all := by
      have hv_mem := (Finset.mem_filter.mp hv_X0').2
      dsimp only [fc1saX0Prime] at hv_mem
      rcases hv_mem with ⟨hw_S, _⟩ | ⟨q, ⟨hq_cube, hq_z⟩, hq_E⟩
      · exact hw_S
      · exfalso
        apply hInNeck
        refine ⟨q, ⟨hq_cube, ?_⟩, hq_E⟩
        rcases hq_z with hneg | hpos
        · rw [hneg]; norm_num
        · rw [hpos]; norm_num
    have hv_ref : v ∈ surf2Verts K'.n tris_ref := by
      rw [hVertsRef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hw_v_S⟩
    have hEqInc : ∀ f' : Finset (Fin K'.n), v ∈ f' → (f' ∈ tris_post ↔ f' ∈ tris_ref) := by
      intro f' hvf'
      have hw_img : w_v ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
        ⟨Pi.single v 1, hSingleSimp v f' hvf', rfl⟩
      constructor
      · intro hf_post
        obtain ⟨hf_c3, hf_tet, hTri3⟩ := (hCF_post f').mp hf_post
        rcases hTri3 with hSubS | hSubNeg | hSubPos
        · exact (hCF_ref f').mpr ⟨hf_c3, hf_tet, fun w hw => (hSubS hw).1⟩
        · exfalso
          rcases hSubNeg hw_img with ⟨q, ⟨hq_cube, hq_z⟩, hq_E⟩
          exact hInNeck ⟨q, ⟨hq_cube, by rw [hq_z]; norm_num⟩, hq_E⟩
        · exfalso
          rcases hSubPos hw_img with ⟨q, ⟨hq_cube, hq_z⟩, hq_E⟩
          exact hInNeck ⟨q, ⟨hq_cube, by rw [hq_z]; norm_num⟩, hq_E⟩
      · intro hf_ref
        obtain ⟨hf_c3, hf_tet, _⟩ := (hCF_ref f').mp hf_ref
        rcases hCF_ref_tri f' hf_ref with hSubS | hSubL | hSubR
        · exact (hCF_post f').mpr ⟨hf_c3, hf_tet, Or.inl hSubS⟩
        · exfalso
          rcases hSubL hw_img with ⟨q, ⟨hq_cube, _, hq_z, _⟩, hq_E⟩
          exact hInNeck ⟨q, ⟨hq_cube, hq_z⟩, hq_E⟩
        · exfalso
          rcases hSubR hw_img with ⟨q, ⟨hq_cube, _, hq_z, _⟩, hq_E⟩
          exact hInNeck ⟨q, ⟨hq_cube, hq_z⟩, hq_E⟩
    exact hS5_2 K'.n tris_post tris_ref v hSurfRef hNodup_post hv_ref hEqInc


theorem fc1sa_closed_face_containment_and_surfaces : (∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N) (Ψ : (Fin N → ℝ) → ℝ × ℝ) (r : ℝ),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      v ∈ surf2Verts N tris →
      0 < r →
      Ψ (Pi.single v 1) = (0, 0) →
      Set.InjOn Ψ {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f} →
      (∀ f ∈ tris, v ∈ f → ∃ A : (Fin N → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ A (zhSimplexCarrier N f)) →
      {p : ℝ × ℝ | |p.1| < r ∧ |p.2| < r} ⊆
        Ψ '' {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f} →
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
        E_safe cells_E t_of_cell δ_surg →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SA1SurfacesAndTrichotomySpec W₁₁ t₀ K₁ X₀₁ E_safe K' ι_K' ι_ref :=
by
  intro hFlatStar hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
    hState₁ hSafe hScale hArrRef
  have hCF : FC1SACFClosedFaceSimplexSpec W₁₁ t₀ K₁ X₀₁ E_safe cells_E t_of_cell
      δ_surg K' ι_K' ι_ref :=
    fc1sacf_closed_face_poset_and_trichotomy hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K'
      f_minus_K' ι_ref hState₁ hSafe hScale hArrRef
  rcases id hCF with ⟨hC3, _, hC5, _, hC9, hC11, hC12, hC13, _⟩
  obtain ⟨hC10, hCarrPost, hC2, hC4, hC7, hC8⟩ :=
    fc1sacf_carrier_surj_and_fullness W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K'
      f_minus_K' ι_ref hState₁ hSafe hScale hArrRef hCF
  have hC6 : IsClosedCombSurf2 K'.n (fc1SurfTris K' (fc1saX0Ref K₁ X₀₁ K' ι_ref)) :=
    fc1sacf_presurgery_star_charts_and_surf2 hFlatStar W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K'
      f_minus_K' ι_ref hState₁ hScale hArrRef hC7 hC9 hC10
  have hC1 : IsClosedCombSurf2 K'.n (fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)) :=
    fc1sacf_postsurgery_rim_unfolding_and_surf2 hFlatStar W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg M_grid ℒ K' ι_K'
      f_minus_K' ι_ref hState₁ hSafe hScale hArrRef hCF hC2 hCarrPost hC7 hC6
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13⟩

