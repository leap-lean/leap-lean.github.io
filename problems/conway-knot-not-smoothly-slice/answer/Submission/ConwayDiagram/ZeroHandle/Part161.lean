import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem mhe_ref_plane_sliced_chamber_dichotomy : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (r₂ r₃ r_mid α_gap d_buf δ_mesh : ℝ)
      (cells_E' : List PolyCell3)
      (T₀ : List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n))
      (φ_star : Fin M₂_ext.n → (Fin M₂_ext.n → ℝ) → R3)
      (cells'_vt : Fin M₂_ext.n → (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) → List PolyCell3),
      0 < δ_mesh →
      δ_mesh ≤ d_buf / 4 →
      IsZHOrientablePLMan3 M₂_ext →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      IsMHEPreparedHandleData W₁₁ M₂_ext t₀ ι₂_ext E_Δ r₂ r₃ α_gap d_buf cells_E' →
      ZHClopenStarChartSpec M₂_ext T₀ M₂_ext.carrier φ_star cells'_vt →
      ZHRefLocalGlueSpec M₂_ext T₀ φ_star cells'_vt δ_mesh →
      ZHRawStarRefinementSpec M₂_ext M₂_ext.carrier δ_mesh
        (zhRefBuildRaw M₂_ext T₀ φ_star cells'_vt δ_mesh) →
      (∀ t_M ∈ T₀, ∀ H' ∈ cells'_vt t_M.1 t_M, ∀ m : Fin 4,
        let v_m := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] m
        (∀ y ∈ polyCellSet H', (ι₂_ext (zhStdTetEmbed M₂_ext.n t_M y)) v_m ≤ (1 - r_mid) / 4) ∨
        (∀ y ∈ polyCellSet H', (1 - r_mid) / 4 ≤ (ι₂_ext (zhStdTetEmbed M₂_ext.n t_M y)) v_m)) →
      (∀ H ∈ cells_E',
        ∃ (t_H : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
          (M_H M_H_inv : R3 →ᵃ[ℝ] R3),
          t_H ∈ T₀ ∧
          (∀ x : R3, M_H_inv (M_H x) = x) ∧
          (∀ y : R3, M_H (M_H_inv y) = y) ∧
          M_H '' polyCellSet H ⊆ stdTetSet3 ∧
          (∀ u ∈ polyCellSet H, E_Δ u = zhStdTetEmbed M₂_ext.n t_H (M_H u)) ∧
          (∀ H' ∈ cells'_vt t_H.1 t_H, ∀ r_h ∈ H,
            (∀ y ∈ polyCellSet H', inner ℝ r_h.1 (M_H_inv y) ≤ r_h.2) ∨
            (∀ y ∈ polyCellSet H', r_h.2 ≤ inner ℝ r_h.1 (M_H_inv y)))) →
      IsMHERefinedOuterLoopData W₁₁ M₂_ext t₀ ι₂_ext E_Δ r_mid δ_mesh cells_E'
        (zhRefBuildRaw M₂_ext T₀ φ_star cells'_vt δ_mesh) :=
by
  classical
  intro hArrPoset W₁₁ M₂_ext t₀ ι₂_ext E_Δ r₂ r₃ r_mid α_gap d_buf δ_mesh
    cells_E' T₀ φ_star cells'_vt
    hδ_pos hδ_dbuf _hMan_M2ext hEΔ_inj _hEΔ_sub
    hPrep hClopenFull hGlue hRawSpec₀ hRmidPlanes_sign hCellPlanes_sign
  have hT₀_nodup_map : (T₀.map zhTetFinset).Nodup := hClopenFull.2.1
  have hT₀_mem_card : ∀ t ∈ T₀, t ∈ M₂_ext.tets ∧ (zhTetFinset t).card = 4 := hClopenFull.2.2.1
  have hCells_part : ∀ t ∈ T₀, ∀ v ∈ zhTetFinset t,
      IsPolyCellPartition stdTetSet3 (cells'_vt v t) :=
    fun t ht v hv => (hClopenFull.2.2.2.2.2.2.2.2.2.1 t ht v hv).1
  have hd_buf_pos : 0 < d_buf := hPrep.2.2.2.2.2.1
  have hSep_58_34 :
      ∀ w₁ ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8},
      ∀ w₂ ∈ M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 3 / 4}),
        d_buf ≤ ‖w₁ - w₂‖ := hPrep.2.2.2.2.2.2.1
  have hPart_E' : IsPolyCellPartition (closedCube3 1) cells_E' := hPrep.2.2.2.2.2.2.2.2.2.1
  have hCell_z_cuts :
      ∀ H ∈ cells_E',
      ∀ c ∈ ([-(3 / 4 : ℝ), -(5 / 8), -(1 / 2), 1 / 2, 5 / 8, 3 / 4] : List ℝ),
        (∀ u ∈ polyCellSet H, u 2 ≤ c) ∨ (∀ u ∈ polyCellSet H, c ≤ u 2) :=
    fun H hH => (hPrep.2.2.2.2.2.2.2.2.2.2 H hH).2.1
  let M_grid₀ : ℕ := zhRefGridM δ_mesh
  let ℒ₀ : List (Fin M₂_ext.n → ℝ) := zhRefFuncList M₂_ext.n M_grid₀ T₀ cells'_vt
  let K₀_raw : ZHLoopMan3 M₂_ext.n := zhRefBuildRaw M₂_ext T₀ φ_star cells'_vt δ_mesh
  let planes_of₀ := zhRefTetPlanes M_grid₀ ℒ₀
  let ch_of₀ := zhRefTetChambers M_grid₀ ℒ₀
  let K_t₀ := zhRefTetComb M_grid₀ ℒ₀
  let Φ_of₀ := fun t => arrVertOf (planes_of₀ t) 2 (ch_of₀ t)
  let idxOf₀ := fun t ht => zhRefVertIdx M_grid₀ ℒ₀ T₀ t ht
  have hM_pos₀ : 0 < M_grid₀ := by
    dsimp only [M_grid₀, zhRefGridM]
    omega
  have h6_lt_M₀ : 6 / δ_mesh < (M_grid₀ : ℝ) := by
    have hceil : 6 / δ_mesh ≤ (Nat.ceil (6 / δ_mesh) : ℝ) := Nat.le_ceil (6 / δ_mesh)
    have hcast : (M_grid₀ : ℝ) = (Nat.ceil (6 / δ_mesh) : ℝ) + 1 := by
      dsimp only [M_grid₀, zhRefGridM]
      push_cast
      rfl
    linarith
  obtain ⟨hG1₀, hG2₀, _, hG4₀, _, hG6₀⟩ := hGlue
  have hLocalComb₀ : ∀ t ∈ T₀,
      (∀ v : Fin (K_t₀ t).n, (K_t₀ t).pos v = arrBary (planes_of₀ t) 2 (Φ_of₀ t v)) ∧
      (∀ q_loc ∈ (K_t₀ t).tets,
        0 < det3Vec ((K_t₀ t).pos q_loc.2.1 - (K_t₀ t).pos q_loc.1)
          ((K_t₀ t).pos q_loc.2.2.1 - (K_t₀ t).pos q_loc.1)
          ((K_t₀ t).pos q_loc.2.2.2 - (K_t₀ t).pos q_loc.1)) ∧
      (∀ s : Finset (Fin (K_t₀ t).n),
        s ∈ (K_t₀ t).tets.map tetFinset ↔
          (s.card = 4 ∧ ∃ F ∈ arrFlags (planes_of₀ t) 2 (ch_of₀ t),
            s.image (Φ_of₀ t) = {F.1, F.2.1, F.2.2.1, F.2.2.2})) := by
    intro t ht
    rcases hArrPoset (planes_of₀ t) 2 (2 * M_grid₀) (hG1₀ t ht) with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCombSpec⟩
    have hch_spec : ∀ τ ∈ ch_of₀ t,
        τ ∈ arrRealizable (planes_of₀ t) 2 ∧ arrRank (planes_of₀ t) τ = 3 :=
      fun τ hτ => ⟨((hG2₀ t ht).2.1 τ hτ).1, ((hG2₀ t ht).2.1 τ hτ).2.1⟩
    rcases hCombSpec (ch_of₀ t) (hG2₀ t ht).1 hch_spec with
      ⟨_, _, _, hC4, _, _, _, hC8, _, _, _, _, hC13, _⟩
    exact ⟨fun v => (hC4 v).2, hC8, hC13⟩
  suffices hGen :
      ∀ (M_grid : ℕ)
        (planes_of : (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) → List (R3 × ℝ))
        (ch_of : ∀ t, Finset (ArrSign (planes_of t).length))
        (K_t : (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) → CombMan3)
        (Φ_of : ∀ t, Fin (K_t t).n → ArrSign (planes_of t).length)
        (K₀ : ZHLoopMan3 M₂_ext.n)
        (idxOf : ∀ t, t ∈ T₀ → Fin (K_t t).n → Fin K₀.n),
        0 < M_grid →
        6 / δ_mesh < (M_grid : ℝ) →
        ZHRawStarRefinementSpec M₂_ext M₂_ext.carrier δ_mesh K₀ →
        (∀ t ∈ T₀, HasCubeGridPlanes (planes_of t) 2 (2 * M_grid)) →
        (∀ t ∈ T₀,
          (ch_of t).Nonempty ∧
          (∀ τ ∈ ch_of t,
            τ ∈ arrRealizable (planes_of t) 2 ∧
            arrRank (planes_of t) τ = 3 ∧
            arrBary (planes_of t) 2 τ ∈ wtOpenTet3 ∧
            arrClosedFace (planes_of t) 2 τ ⊆ stdTetSet3) ∧
          (⋃ τ ∈ ch_of t, arrClosedFace (planes_of t) 2 τ) = stdTetSet3) →
        (∀ t (ht : t ∈ T₀),
          Function.Injective (idxOf t ht) ∧
          ∀ v : Fin (K_t t).n,
            K₀.baseVert (idxOf t ht v) = zhStdTetEmbed M₂_ext.n t ((K_t t).pos v)) →
        (∀ t ∈ T₀, ∀ v ∈ zhTetFinset t, ∀ H ∈ cells'_vt v t, ∀ p ∈ H,
          p.1 ≠ 0 → p ∈ planes_of t) →
        K₀.tets = T₀.attach.flatMap (fun ⟨t, ht⟩ => (K_t t).tets.map (zhRefMapTet4 (idxOf t ht))) →
        (∀ t ∈ T₀,
          (∀ v : Fin (K_t t).n, (K_t t).pos v = arrBary (planes_of t) 2 (Φ_of t v)) ∧
          (∀ q_loc ∈ (K_t t).tets,
            0 < det3Vec ((K_t t).pos q_loc.2.1 - (K_t t).pos q_loc.1)
              ((K_t t).pos q_loc.2.2.1 - (K_t t).pos q_loc.1)
              ((K_t t).pos q_loc.2.2.2 - (K_t t).pos q_loc.1)) ∧
          (∀ s : Finset (Fin (K_t t).n),
            s ∈ (K_t t).tets.map tetFinset ↔
              (s.card = 4 ∧ ∃ F ∈ arrFlags (planes_of t) 2 (ch_of t),
                s.image (Φ_of t) = {F.1, F.2.1, F.2.2.1, F.2.2.2}))) →
        IsMHERefinedOuterLoopData W₁₁ M₂_ext t₀ ι₂_ext E_Δ r_mid δ_mesh cells_E' K₀ from
    hGen M_grid₀ planes_of₀ ch_of₀ K_t₀ Φ_of₀ K₀_raw idxOf₀
      hM_pos₀ h6_lt_M₀ hRawSpec₀ hG1₀ hG2₀ hG4₀ hG6₀ rfl hLocalComb₀
  clear M_grid₀ ℒ₀ K₀_raw planes_of₀ ch_of₀ K_t₀ Φ_of₀ idxOf₀
    hM_pos₀ h6_lt_M₀ hRawSpec₀ hG1₀ hG2₀ hG4₀ hG6₀ hLocalComb₀
  intro M_grid planes_of ch_of K_t Φ_of K₀ idxOf
    hM_pos h6_lt_M hRawSpec hG1 hG2 hG4 hG6 hK_tets hLocalComb

  
  have hPiSingle_sum : ∀ {n : ℕ} (v : Fin n),
      ∑ i : Fin n, (Pi.single v (1 : ℝ) : Fin n → ℝ) i = 1 := by
    intro n v
    simp [Pi.single_apply]
  have hEmbed_apply :
      ∀ (t : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
        (u : R3) (j : Fin M₂_ext.n),
        zhStdTetEmbed M₂_ext.n t u j =
          (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) +
          (if j = t.2.1 then u 0 else 0) +
          (if j = t.2.2.1 then u 1 else 0) +
          (if j = t.2.2.2 then u 2 else 0) := by
    intro t u j
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, mul_ite]
  have hR3_sum_apply :
      ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → R3) (r : Fin 3),
        (∑ v ∈ s, f v) r = ∑ v ∈ s, f v r := by
    intro ι _ s f r
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  have hEmbed_aff :
      ∀ {m : ℕ} (t : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
        (w_loc : Fin m → ℝ) (g : Fin m → R3),
        (∑ v : Fin m, w_loc v = 1) →
        zhStdTetEmbed M₂_ext.n t (∑ v : Fin m, w_loc v • g v) =
          ∑ v : Fin m, w_loc v • zhStdTetEmbed M₂_ext.n t (g v) := by
    intro m t w_loc g hw_sum
    ext j
    have hc : ∀ r : Fin 3, (∑ v : Fin m, w_loc v • g v) r = ∑ v : Fin m, w_loc v * g v r := by
      intro r
      rw [hR3_sum_apply]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [hEmbed_apply, Finset.sum_apply, hc 0, hc 1, hc 2]
    simp only [Pi.smul_apply, smul_eq_mul, hEmbed_apply]
    split_ifs <;>
      simp only [add_zero, zero_add, mul_zero, mul_add, mul_sub, mul_one,
        Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw_sum]
  have hEmbed_aff4 :
      ∀ (t : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
        (c₀ c₁ c₂ c₃ : ℝ) (g₀ g₁ g₂ g₃ : R3),
        c₀ + c₁ + c₂ + c₃ = 1 →
        zhStdTetEmbed M₂_ext.n t (c₀ • g₀ + c₁ • g₁ + c₂ • g₂ + c₃ • g₃) =
          c₀ • zhStdTetEmbed M₂_ext.n t g₀ + c₁ • zhStdTetEmbed M₂_ext.n t g₁ +
          c₂ • zhStdTetEmbed M₂_ext.n t g₂ + c₃ • zhStdTetEmbed M₂_ext.n t g₃ := by
    intro t c₀ c₁ c₂ c₃ g₀ g₁ g₂ g₃ hc
    have hc0 : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEmbed_apply,
      PiLp.add_apply, PiLp.smul_apply]
    rw [hc0]
    split_ifs <;> ring
  have hEmbed_in_carr :
      ∀ t ∈ M₂_ext.tets, ∀ y ∈ stdTetSet3,
        zhStdTetEmbed M₂_ext.n t y ∈ M₂_ext.carrier := by
    intro t ht y hy
    rcases hy with ⟨hy0, hy1, hy2, hysum⟩
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · intro j
      rw [hEmbed_apply]
      have h0 : 0 ≤ 1 - y 0 - y 1 - y 2 := by linarith
      split_ifs <;> linarith
    · simp [zhStdTetEmbed, zhTetBaryComb, Finset.sum_add_distrib, ← Finset.mul_sum, hPiSingle_sum]
      ring
    · intro j hj
      rw [hEmbed_apply]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨hj1, hj2, hj3, hj4⟩
      simp [hj1, hj2, hj3, hj4]
  have hEmbed_supp_pos :
      ∀ (t : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n),
        (∀ b ∈ wtOpenTet3, ∀ j ∈ zhTetFinset t, 0 < zhStdTetEmbed M₂_ext.n t b j) ∧
        (∀ (y : R3) (j : Fin M₂_ext.n), 0 < zhStdTetEmbed M₂_ext.n t y j → j ∈ zhTetFinset t) := by
    intro t
    constructor
    · intro b hb j hj
      rcases hb with ⟨hb0, hb1, hb2, hbsum⟩
      have hb3 : 0 < 1 - b 0 - b 1 - b 2 := by linarith
      rw [hEmbed_apply]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> split_ifs <;> first | contradiction | linarith
    · intro y j hpos
      by_contra hj
      rw [hEmbed_apply] at hpos
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨hj1, hj2, hj3, hj4⟩
      simp [hj1, hj2, hj3, hj4] at hpos
  have hEmbed_lip :
      ∀ (t : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) (x y : R3),
        ‖zhStdTetEmbed M₂_ext.n t x - zhStdTetEmbed M₂_ext.n t y‖ ≤ 3 * ‖x - y‖ := by
    intro t x y
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Real.norm_eq_abs, Pi.sub_apply, hEmbed_apply, hEmbed_apply]
    have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have hc2 : |x 2 - y 2| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2
    rcases abs_le.mp hc0 with ⟨h0a, h0b⟩
    rcases abs_le.mp hc1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hc2 with ⟨h2a, h2b⟩
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hCard4_dist :
      ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n),
        ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)).card = 4 →
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro n q hcard
    have h3le : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
      intro a b c
      calc ({a, b, c} : Finset (Fin n)).card
          ≤ ({b, c} : Finset (Fin n)).card + 1 := Finset.card_insert_le a {b, c}
        _ ≤ ({c} : Finset (Fin n)).card + 1 + 1 := by
            linarith [Finset.card_insert_le b {c}]
        _ = 3 := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
    · have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)) = {q.2.1, q.2.2.1, q.2.2.2} := by
        ext x; simp [heq]
      linarith [h3le q.2.1 q.2.2.1 q.2.2.2, hcard ▸ congrArg Finset.card hsub]
    · have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)) = {q.2.1, q.2.2.1, q.2.2.2} := by
        ext x; simp [heq]
      linarith [h3le q.2.1 q.2.2.1 q.2.2.2, hcard ▸ congrArg Finset.card hsub]
    · have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)) = {q.2.1, q.2.2.1, q.2.2.2} := by
        ext x; simp [heq]
      linarith [h3le q.2.1 q.2.2.1 q.2.2.2, hcard ▸ congrArg Finset.card hsub]
    · have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)) = {q.1, q.2.2.1, q.2.2.2} := by
        ext x; simp [heq]
      linarith [h3le q.1 q.2.2.1 q.2.2.2, hcard ▸ congrArg Finset.card hsub]
    · have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)) = {q.1, q.2.2.1, q.2.2.2} := by
        ext x; simp [heq]
      linarith [h3le q.1 q.2.2.1 q.2.2.2, hcard ▸ congrArg Finset.card hsub]
    · have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)) = {q.1, q.2.1, q.2.2.2} := by
        ext x; simp [heq]
      linarith [h3le q.1 q.2.1 q.2.2.2, hcard ▸ congrArg Finset.card hsub]
  have hEmbed_readout :
      ∀ (t : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n),
        (zhTetFinset t).card = 4 →
        ∀ u : R3, mheTetReadout t (zhStdTetEmbed M₂_ext.n t u) = u := by
    intro t hcard u
    rcases hCard4_dist t hcard with ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩
    ext i
    fin_cases i
    · simp [mheTetReadout, BraidClosure.mkR3, hEmbed_apply, Ne.symm hne01, hne12, hne13]
    · simp [mheTetReadout, BraidClosure.mkR3, hEmbed_apply, Ne.symm hne02, Ne.symm hne12, hne23]
    · simp [mheTetReadout, BraidClosure.mkR3, hEmbed_apply, Ne.symm hne03, Ne.symm hne13, Ne.symm hne23]

  
  have hMapTet_finset :
      ∀ {m k : ℕ} (f : Fin m → Fin k) (q_loc : Fin m × Fin m × Fin m × Fin m),
        tetFinset (zhRefMapTet4 f q_loc) = (tetFinset q_loc).image f := by
    intro m k f q_loc
    ext x
    simp [tetFinset, zhRefMapTet4]
  have hSimplexToChamber :
      ∀ (t_M : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
        (ht_M : t_M ∈ T₀)
        (q_loc : Fin (K_t t_M).n × Fin (K_t t_M).n × Fin (K_t t_M).n × Fin (K_t t_M).n)
        (τ₃ : ArrSign (planes_of t_M).length),
        τ₃ ∈ arrRealizable (planes_of t_M) 2 →
        (∀ v ∈ tetFinset q_loc, (K_t t_M).pos v ∈ arrClosedFace (planes_of t_M) 2 τ₃) →
        ∀ z ∈ K₀.baseMap '' simplexCarrier K₀.n (tetFinset (zhRefMapTet4 (idxOf t_M ht_M) q_loc)),
          ∃ y ∈ arrClosedFace (planes_of t_M) 2 τ₃, z = zhStdTetEmbed M₂_ext.n t_M y := by
    intro t_M ht_M q_loc τ₃ hτ₃_real hVerts_in z hz
    rcases hz with ⟨w, hw, rfl⟩
    rcases hw with ⟨hw_nonneg, hw_sum, hw_out⟩
    let f := idxOf t_M ht_M
    have hf_inj : Function.Injective f := (hG4 t_M ht_M).1
    have hBase_f : ∀ v : Fin (K_t t_M).n,
        K₀.baseVert (f v) = zhStdTetEmbed M₂_ext.n t_M ((K_t t_M).pos v) := (hG4 t_M ht_M).2
    let w_loc : Fin (K_t t_M).n → ℝ := fun v => w (f v)
    have hw_loc_out : ∀ v : Fin (K_t t_M).n, v ∉ tetFinset q_loc → w_loc v = 0 := by
      intro v hv
      apply hw_out (f v)
      rw [hMapTet_finset]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v', hv', heq⟩
      exact hv (hf_inj heq ▸ hv')
    have hw_loc_sum_sub : ∑ v ∈ tetFinset q_loc, w_loc v = 1 := by
      have h1 : ∑ v ∈ tetFinset q_loc, w_loc v = ∑ u ∈ (tetFinset q_loc).image f, w u :=
        (Finset.sum_image (fun a _ b _ hab => hf_inj hab)).symm
      have h2 : ∑ u ∈ (tetFinset q_loc).image f, w u = ∑ u : Fin K₀.n, w u := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hu
        exact hw_out u (by rwa [hMapTet_finset])
      rw [h1, h2, hw_sum]
    have hw_loc_sum_univ : ∑ v : Fin (K_t t_M).n, w_loc v = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (tetFinset q_loc))
        (fun v _ hv => hw_loc_out v hv)]
      exact hw_loc_sum_sub
    have hBase_eq : K₀.baseMap w = zhStdTetEmbed M₂_ext.n t_M ((K_t t_M).geomMap w_loc) := by
      calc K₀.baseMap w
          = ∑ u : Fin K₀.n, w u • K₀.baseVert u := rfl
        _ = ∑ u ∈ (tetFinset q_loc).image f, w u • K₀.baseVert u := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro u _ hu
            have hwu : w u = 0 := hw_out u (by rwa [hMapTet_finset])
            rw [hwu, zero_smul]
        _ = ∑ v ∈ tetFinset q_loc, w_loc v • K₀.baseVert (f v) :=
            Finset.sum_image (fun a _ b _ hab => hf_inj hab)
        _ = ∑ v ∈ tetFinset q_loc, w_loc v • zhStdTetEmbed M₂_ext.n t_M ((K_t t_M).pos v) := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [hBase_f v]
        _ = ∑ v : Fin (K_t t_M).n, w_loc v • zhStdTetEmbed M₂_ext.n t_M ((K_t t_M).pos v) := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro v _ hv
            rw [hw_loc_out v hv, zero_smul]
        _ = zhStdTetEmbed M₂_ext.n t_M (∑ v : Fin (K_t t_M).n, w_loc v • (K_t t_M).pos v) :=
            (hEmbed_aff t_M w_loc (K_t t_M).pos hw_loc_sum_univ).symm
        _ = zhStdTetEmbed M₂_ext.n t_M ((K_t t_M).geomMap w_loc) := rfl
    have hConv : Convex ℝ (arrClosedFace (planes_of t_M) 2 τ₃) :=
      ((hArrPoset (planes_of t_M) 2 (2 * M_grid) (hG1 t_M ht_M)).2.2.2.2.2.2.1 τ₃ hτ₃_real).2.2.1
    have hGeom_eq : (K_t t_M).geomMap w_loc = ∑ v ∈ tetFinset q_loc, w_loc v • (K_t t_M).pos v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      rw [hw_loc_out v hv, zero_smul]
    have hGeom_in : (K_t t_M).geomMap w_loc ∈ arrClosedFace (planes_of t_M) 2 τ₃ := by
      rw [hGeom_eq]
      exact hConv.sum_mem (fun v _ => hw_nonneg (f v)) hw_loc_sum_sub hVerts_in
    exact ⟨(K_t t_M).geomMap w_loc, hGeom_in, hBase_eq⟩

  
  have hSimplexChamber :
      ∀ q ∈ K₀.tets,
        ∃ (t_M : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
          (ht_M : t_M ∈ T₀)
          (q_loc : Fin (K_t t_M).n × Fin (K_t t_M).n × Fin (K_t t_M).n × Fin (K_t t_M).n)
          (τ₃ : ArrSign (planes_of t_M).length)
          (H' : PolyCell3),
          q_loc ∈ (K_t t_M).tets ∧
          q = zhRefMapTet4 (idxOf t_M ht_M) q_loc ∧
          τ₃ ∈ ch_of t_M ∧
          H' ∈ cells'_vt t_M.1 t_M ∧
          (∀ v ∈ tetFinset q_loc, (K_t t_M).pos v ∈ arrClosedFace (planes_of t_M) 2 τ₃) ∧
          arrClosedFace (planes_of t_M) 2 τ₃ ⊆ polyCellSet H' ∧
          let y₀ := (K_t t_M).pos q_loc.1
          let y₁ := (K_t t_M).pos q_loc.2.1
          let y₂ := (K_t t_M).pos q_loc.2.2.1
          let y₃ := (K_t t_M).pos q_loc.2.2.2
          K₀.baseVert q.1 = zhStdTetEmbed M₂_ext.n t_M y₀ ∧
          K₀.baseVert q.2.1 = zhStdTetEmbed M₂_ext.n t_M y₁ ∧
          K₀.baseVert q.2.2.1 = zhStdTetEmbed M₂_ext.n t_M y₂ ∧
          K₀.baseVert q.2.2.2 = zhStdTetEmbed M₂_ext.n t_M y₃ ∧
          y₀ ∈ arrClosedFace (planes_of t_M) 2 τ₃ ∧
          y₁ ∈ arrClosedFace (planes_of t_M) 2 τ₃ ∧
          y₂ ∈ arrClosedFace (planes_of t_M) 2 τ₃ ∧
          y₃ ∈ arrClosedFace (planes_of t_M) 2 τ₃ ∧
          (1 / 4 : ℝ) • (y₀ + y₁ + y₂ + y₃) ∈ wtOpenTet3 ∧
          0 < det3Vec (y₁ - y₀) (y₂ - y₀) (y₃ - y₀) := by
    intro q hq
    have hq' : q ∈ T₀.attach.flatMap
        (fun ⟨t, ht⟩ => (K_t t).tets.map (zhRefMapTet4 (idxOf t ht))) := hK_tets ▸ hq
    rcases List.mem_flatMap.mp hq' with ⟨⟨t_M, ht_M⟩, _, hq_map⟩
    rcases List.mem_map.mp hq_map with ⟨q_loc, hq_loc, hq_eq_symm⟩
    have hq_eq : q = zhRefMapTet4 (idxOf t_M ht_M) q_loc := hq_eq_symm.symm
    rcases hArrPoset (planes_of t_M) 2 (2 * M_grid) (hG1 t_M ht_M) with
      ⟨hRefl_t, hTrans_t, _, _, hFaceIff_t, _, _, _, _, hBarySpec_t, _, hRank3_t,
       _, _, _, _, _, _, _, _, _⟩
    rcases hLocalComb t_M ht_M with ⟨hPosBary, hDetPos, hC13⟩
    have hs_mem : tetFinset q_loc ∈ (K_t t_M).tets.map tetFinset :=
      List.mem_map.mpr ⟨q_loc, hq_loc, rfl⟩
    rcases (hC13 (tetFinset q_loc)).mp hs_mem with ⟨_, F, hF_mem, hF_img⟩
    have hF : IsArrFlag4 (planes_of t_M) 2 (ch_of t_M) F := (Finset.mem_filter.mp hF_mem).2
    rcases hF with ⟨hF0_real, hF1_real, hF2_real, hF3_ch, _, _, _, _, hLe01, hLe12, hLe23⟩
    let τ₃ := F.2.2.2
    rcases (hG2 t_M ht_M).2.1 τ₃ hF3_ch with ⟨hτ₃_real, hτ₃_rk3, hb₃_open, hFace_sub_tet⟩
    let b₃ : R3 := arrBary (planes_of t_M) 2 τ₃
    have hb₃_rel : b₃ ∈ arrRelInt (planes_of t_M) 2 τ₃ := (hBarySpec_t τ₃ hτ₃_real).2.2.1
    have hb₃_cl : b₃ ∈ arrClosedFace (planes_of t_M) 2 τ₃ :=
      (hFaceIff_t τ₃ hτ₃_real b₃ hb₃_rel.1).mpr (hb₃_rel.2.symm ▸ hRefl_t τ₃)
    have hVerts_cl : ∀ v ∈ tetFinset q_loc,
        (K_t t_M).pos v ∈ arrClosedFace (planes_of t_M) 2 τ₃ := by
      intro v hv
      have hΦ_mem : Φ_of t_M v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
        rw [← hF_img]
        exact Finset.mem_image_of_mem (Φ_of t_M) hv
      have hσ_info : Φ_of t_M v ∈ arrRealizable (planes_of t_M) 2 ∧
          arrSignLe (Φ_of t_M v) τ₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hΦ_mem
        rcases hΦ_mem with heq | heq | heq | heq
        · exact ⟨heq ▸ hF0_real, heq ▸ hTrans_t _ _ _ hLe01 (hTrans_t _ _ _ hLe12 hLe23)⟩
        · exact ⟨heq ▸ hF1_real, heq ▸ hTrans_t _ _ _ hLe12 hLe23⟩
        · exact ⟨heq ▸ hF2_real, heq ▸ hLe23⟩
        · exact ⟨heq ▸ hτ₃_real, heq ▸ hRefl_t τ₃⟩
      have hp_rel : (K_t t_M).pos v ∈ arrRelInt (planes_of t_M) 2 (Φ_of t_M v) := by
        rw [hPosBary v]
        exact (hBarySpec_t (Φ_of t_M v) hσ_info.1).2.2.1
      exact (hFaceIff_t τ₃ hτ₃_real ((K_t t_M).pos v) hp_rel.1).mpr
        (hp_rel.2.symm ▸ hσ_info.2)
    let y₀ := (K_t t_M).pos q_loc.1
    let y₁ := (K_t t_M).pos q_loc.2.1
    let y₂ := (K_t t_M).pos q_loc.2.2.1
    let y₃ := (K_t t_M).pos q_loc.2.2.2
    have hy0_cl : y₀ ∈ arrClosedFace (planes_of t_M) 2 τ₃ :=
      hVerts_cl q_loc.1 (by simp [tetFinset])
    have hy1_cl : y₁ ∈ arrClosedFace (planes_of t_M) 2 τ₃ :=
      hVerts_cl q_loc.2.1 (by simp [tetFinset])
    have hy2_cl : y₂ ∈ arrClosedFace (planes_of t_M) 2 τ₃ :=
      hVerts_cl q_loc.2.2.1 (by simp [tetFinset])
    have hy3_cl : y₃ ∈ arrClosedFace (planes_of t_M) 2 τ₃ :=
      hVerts_cl q_loc.2.2.2 (by simp [tetFinset])
    have hBaryOpen : (1 / 4 : ℝ) • (y₀ + y₁ + y₂ + y₃) ∈ wtOpenTet3 := by
      have hτ₃_in_img : τ₃ ∈ (tetFinset q_loc).image (Φ_of t_M) := by
        rw [hF_img]; simp [τ₃]
      rcases Finset.mem_image.mp hτ₃_in_img with ⟨v₃, hv₃, hΦ_v₃⟩
      have hv₃_open : (K_t t_M).pos v₃ ∈ wtOpenTet3 := by
        rw [hPosBary v₃, hΦ_v₃]
        exact hb₃_open
      rcases hFace_sub_tet hy0_cl with ⟨hy00, hy01, hy02, hy0s⟩
      rcases hFace_sub_tet hy1_cl with ⟨hy10, hy11, hy12, hy1s⟩
      rcases hFace_sub_tet hy2_cl with ⟨hy20, hy21, hy22, hy2s⟩
      rcases hFace_sub_tet hy3_cl with ⟨hy30, hy31, hy32, hy3s⟩
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₃
      have hopen4 : y₀ ∈ wtOpenTet3 ∨ y₁ ∈ wtOpenTet3 ∨ y₂ ∈ wtOpenTet3 ∨ y₃ ∈ wtOpenTet3 := by
        rcases hv₃ with rfl | rfl | rfl | rfl
        · exact Or.inl hv₃_open
        · exact Or.inr (Or.inl hv₃_open)
        · exact Or.inr (Or.inr (Or.inl hv₃_open))
        · exact Or.inr (Or.inr (Or.inr hv₃_open))
      simp only [wtOpenTet3, Set.mem_ofPred_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hopen4 ⊢
      rcases hopen4 with ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hv_in : t_M.1 ∈ zhTetFinset t_M := by simp [zhTetFinset]
    have hb₃_part : b₃ ∈ {x : R3 | ∃ H' ∈ cells'_vt t_M.1 t_M, x ∈ polyCellSet H'} :=
      (hCells_part t_M ht_M t_M.1 hv_in).2.2 ▸ (hFace_sub_tet hb₃_cl)
    rcases hb₃_part with ⟨H', hH'_mem, hb₃_H'⟩
    have hFace_sub_H' : arrClosedFace (planes_of t_M) 2 τ₃ ⊆ polyCellSet H' := by
      intro y hy r_p hr_p
      have hb₃_rp : inner ℝ r_p.1 b₃ ≤ r_p.2 := hb₃_H' r_p hr_p
      by_cases hr_zero : r_p.1 = 0
      · rw [hr_zero, inner_zero_left] at hb₃_rp ⊢
        exact hb₃_rp
      · have hr_mem : r_p ∈ planes_of t_M :=
          hG6 t_M ht_M t_M.1 hv_in H' hH'_mem r_p hr_p hr_zero
        rcases List.mem_iff_getElem.mp hr_mem with ⟨k, hk, hget⟩
        let idx : Fin (planes_of t_M).length := ⟨k, hk⟩
        have hτ_ne1 : τ₃ idx ≠ 1 := (hRank3_t τ₃ hτ₃_real hτ₃_rk3).1 idx
        have hsgn_idx : arrPtSign (planes_of t_M) b₃ idx = τ₃ idx := congrFun hb₃_rel.2 idx
        dsimp only [arrPtSign, idx] at hsgn_idx
        rw [hget] at hsgn_idx
        have hlt_rp : inner ℝ r_p.1 b₃ < r_p.2 := by
          by_contra hnot_lt
          have heq_rp : inner ℝ r_p.1 b₃ = r_p.2 := le_antisymm hb₃_rp (not_lt.mp hnot_lt)
          rw [if_neg hnot_lt, if_pos heq_rp] at hsgn_idx
          exact hτ_ne1 hsgn_idx.symm
        rw [if_pos hlt_rp] at hsgn_idx
        have hτ_ne2 : τ₃ idx ≠ 2 := by rw [← hsgn_idx]; decide
        have hy_idx := (hy.2 idx).1 hτ_ne2
        dsimp only [idx] at hy_idx
        rwa [hget] at hy_idx
    have hb0 : K₀.baseVert q.1 = zhStdTetEmbed M₂_ext.n t_M y₀ := by
      rw [hq_eq]; exact (hG4 t_M ht_M).2 q_loc.1
    have hb1 : K₀.baseVert q.2.1 = zhStdTetEmbed M₂_ext.n t_M y₁ := by
      rw [hq_eq]; exact (hG4 t_M ht_M).2 q_loc.2.1
    have hb2 : K₀.baseVert q.2.2.1 = zhStdTetEmbed M₂_ext.n t_M y₂ := by
      rw [hq_eq]; exact (hG4 t_M ht_M).2 q_loc.2.2.1
    have hb3 : K₀.baseVert q.2.2.2 = zhStdTetEmbed M₂_ext.n t_M y₃ := by
      rw [hq_eq]; exact (hG4 t_M ht_M).2 q_loc.2.2.2
    exact ⟨t_M, ht_M, q_loc, τ₃, H', hq_loc, hq_eq, hF3_ch, hH'_mem, hVerts_cl, hFace_sub_H',
      hb0, hb1, hb2, hb3, hy0_cl, hy1_cl, hy2_cl, hy3_cl, hBaryOpen, hDetPos q_loc hq_loc⟩

  
  have hConj1 : ZHRawStarRefinementSpec M₂_ext M₂_ext.carrier δ_mesh K₀ := hRawSpec
  have hConj2 : ∀ q ∈ K₀.tets,
      ∃ (t_M : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
        (y₀ y₁ y₂ y₃ : R3),
        t_M ∈ M₂_ext.tets ∧
        K₀.baseVert q.1 = zhStdTetEmbed M₂_ext.n t_M y₀ ∧
        K₀.baseVert q.2.1 = zhStdTetEmbed M₂_ext.n t_M y₁ ∧
        K₀.baseVert q.2.2.1 = zhStdTetEmbed M₂_ext.n t_M y₂ ∧
        K₀.baseVert q.2.2.2 = zhStdTetEmbed M₂_ext.n t_M y₃ ∧
        y₀ ∈ stdTetSet3 ∧ y₁ ∈ stdTetSet3 ∧ y₂ ∈ stdTetSet3 ∧ y₃ ∈ stdTetSet3 ∧
        (1 / 4 : ℝ) • (y₀ + y₁ + y₂ + y₃) ∈ wtOpenTet3 ∧
        0 < det3Vec (y₁ - y₀) (y₂ - y₀) (y₃ - y₀) := by
    intro q hq
    obtain ⟨t_M, ht_M, q_loc, τ₃, _H', _hq_loc, _hq_eq, hτ₃_ch, _hH', _hV, _hSubH',
      hb0, hb1, hb2, hb3, hy0, hy1, hy2, hy3, hBaryOpen, hDet⟩ := hSimplexChamber q hq
    have hSubTet : arrClosedFace (planes_of t_M) 2 τ₃ ⊆ stdTetSet3 :=
      ((hG2 t_M ht_M).2.1 τ₃ hτ₃_ch).2.2.2
    exact ⟨t_M, (K_t t_M).pos q_loc.1, (K_t t_M).pos q_loc.2.1,
      (K_t t_M).pos q_loc.2.2.1, (K_t t_M).pos q_loc.2.2.2,
      (hT₀_mem_card t_M ht_M).1, hb0, hb1, hb2, hb3,
      hSubTet hy0, hSubTet hy1, hSubTet hy2, hSubTet hy3, hBaryOpen, hDet⟩
  have hConj3 : ∀ q ∈ K₀.tets, ∀ m : Fin 4,
      let v_m := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] m
      (∀ u ∈ tetFinset q, (ι₂_ext (K₀.baseVert u)) v_m ≤ (1 - r_mid) / 4) ∨
      (∀ u ∈ tetFinset q, (1 - r_mid) / 4 ≤ (ι₂_ext (K₀.baseVert u)) v_m) := by
    intro q hq m
    obtain ⟨t_M, ht_M, q_loc, τ₃, H', _hq_loc, hq_eq, _hτ₃_ch, hH', hVerts_cl, hSubH',
      _⟩ := hSimplexChamber q hq
    rcases hRmidPlanes_sign t_M ht_M H' hH' m with hle | hge
    · left
      intro u hu
      rw [hq_eq, hMapTet_finset] at hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rw [(hG4 t_M ht_M).2 v]
      exact hle ((K_t t_M).pos v) (hSubH' (hVerts_cl v hv))
    · right
      intro u hu
      rw [hq_eq, hMapTet_finset] at hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rw [(hG4 t_M ht_M).2 v]
      exact hge ((K_t t_M).pos v) (hSubH' (hVerts_cl v hv))

  
  have hAff_sub : ∀ (M : R3 →ᵃ[ℝ] R3) (z b : R3),
      M z - M b = M.linear (z - b) := by
    intro M z b
    have h := AffineMap.map_vadd M b (z - b)
    change M ((z - b) + b) = M.linear (z - b) + M b at h
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  have hAff_inner : ∀ (M : R3 →ᵃ[ℝ] R3) (n_v z b : R3),
      inner ℝ n_v (M z) = inner ℝ n_v (M b) + inner ℝ (LinearMap.adjoint M.linear n_v) (z - b) := by
    intro M n_v z b
    have h : M z = M b + M.linear (z - b) := by
      rw [← hAff_sub M z b, add_sub_cancel]
    rw [h, inner_add_right, LinearMap.adjoint_inner_left M.linear (z - b) n_v]

  
  have hDet3_lin : ∀ (L : R3 →ₗ[ℝ] R3) (u v w : R3),
      det3Vec (L u) (L v) (L w) =
        det3Vec (L (BraidClosure.mkR3 1 0 0)) (L (BraidClosure.mkR3 0 1 0))
          (L (BraidClosure.mkR3 0 0 1)) * det3Vec u v w := by
    intro L u v w
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have hexp : ∀ x : R3, x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
      intro x
      ext i
      fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
    have hL : ∀ (x : R3) (i : Fin 3),
        (L x) i = x 0 * (L e₀) i + x 1 * (L e₁) i + x 2 * (L e₂) i := by
      intro x i
      conv_lhs => rw [hexp x]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [det3Vec]
    rw [hL u 0, hL u 1, hL u 2, hL v 0, hL v 1, hL v 2, hL w 0, hL w 1, hL w 2]
    ring
  have hBase_lin4 : ∀ (u₀ u₁ u₂ u₃ : Fin K₀.n) (c₀ c₁ c₂ c₃ : ℝ),
      K₀.baseMap (c₀ • Pi.single u₀ 1 + c₁ • Pi.single u₁ 1 +
        c₂ • Pi.single u₂ 1 + c₃ • Pi.single u₃ 1) =
        c₀ • K₀.baseVert u₀ + c₁ • K₀.baseVert u₁ +
        c₂ • K₀.baseVert u₂ + c₃ • K₀.baseVert u₃ := by
    intro u₀ u₁ u₂ u₃ c₀ c₁ c₂ c₃
    have hsingle : ∀ u : Fin K₀.n,
        ∑ i : Fin K₀.n, (Pi.single u (1 : ℝ) : Fin K₀.n → ℝ) i • K₀.baseVert i = K₀.baseVert u := by
      intro u
      rw [Fintype.sum_eq_single u (fun i hi => by rw [Pi.single_eq_of_ne hi, zero_smul])]
      rw [Pi.single_eq_same, one_smul]
    dsimp only [ZHLoopMan3.baseMap]
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, mul_smul, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.smul_sum, hsingle]
  have hConj5 :
      ∀ q ∈ K₀.tets,
        ((K₀.baseMap '' simplexCarrier K₀.n (tetFinset q)) ∩
          (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8})).Nonempty →
        ∃ (H : PolyCell3) (p : Fin 4 → R3),
          H ∈ cells_E' ∧
          (∀ k : Fin 4, p k ∈ polyCellSet H) ∧
          det3Vec (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) ≠ 0 ∧
          K₀.baseVert q.1 = E_Δ (p 0) ∧
          K₀.baseVert q.2.1 = E_Δ (p 1) ∧
          K₀.baseVert q.2.2.1 = E_Δ (p 2) ∧
          K₀.baseVert q.2.2.2 = E_Δ (p 3) ∧
          (∀ c₀ c₁ c₂ c₃ : ℝ,
            0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
            K₀.baseMap (c₀ • Pi.single q.1 1 + c₁ • Pi.single q.2.1 1 +
              c₂ • Pi.single q.2.2.1 1 + c₃ • Pi.single q.2.2.2 1) =
              E_Δ (c₀ • p 0 + c₁ • p 1 + c₂ • p 2 + c₃ • p 3)) := by
    intro q hq hHit
    obtain ⟨t_M, ht_M, q_loc, τ₃, H', _hq_loc, hq_eq, hτ₃_ch, hH', hVerts_cl, hSubH',
      hb0, hb1, hb2, hb3, hy0, hy1, hy2, hy3, _hBaryOpen, hDet⟩ := hSimplexChamber q hq
    rcases hHit with ⟨w_hit, hw_in_q, hw_in_58⟩
    rcases (hG2 t_M ht_M).2.1 τ₃ hτ₃_ch with ⟨hτ₃_real, hτ₃_rk3, hb₃_open, hFace_sub_tet⟩
    rcases hSimplexToChamber t_M ht_M q_loc τ₃ hτ₃_real hVerts_cl w_hit (hq_eq ▸ hw_in_q) with
      ⟨y_hit, hy_hit_cl, hw_hit_eq⟩
    let b₃ : R3 := arrBary (planes_of t_M) 2 τ₃
    rcases hArrPoset (planes_of t_M) 2 (2 * M_grid) (hG1 t_M ht_M) with
      ⟨hRefl_t, _, _, _, hFaceIff_t, _, _, _, _, hBarySpec_t, _, hRank3_t,
       _, hMesh_t, _, _, _, _, _, _, _⟩
    have hb₃_rel : b₃ ∈ arrRelInt (planes_of t_M) 2 τ₃ := (hBarySpec_t τ₃ hτ₃_real).2.2.1
    have hb₃_cl : b₃ ∈ arrClosedFace (planes_of t_M) 2 τ₃ :=
      (hFaceIff_t τ₃ hτ₃_real b₃ hb₃_rel.1).mpr (hb₃_rel.2.symm ▸ hRefl_t τ₃)
    have hy_dist : ‖y_hit - b₃‖ < 2 * (2 / ((2 * M_grid : ℕ) : ℝ)) :=
      hMesh_t τ₃ hτ₃_real y_hit hy_hit_cl b₃ hb₃_cl
    have hM_rpos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hM_pos
    have hM_ne : (M_grid : ℝ) ≠ 0 := ne_of_gt hM_rpos
    have h2M_eq : 2 * (2 / ((2 * M_grid : ℕ) : ℝ)) = 2 / (M_grid : ℝ) := by
      push_cast
      field_simp
    have h6_div_lt : 6 / (M_grid : ℝ) < δ_mesh := by
      have h1 : 6 < δ_mesh * (M_grid : ℝ) := by
        linarith [(div_lt_iff₀ hδ_pos).mp h6_lt_M]
      exact (div_lt_iff₀ hM_rpos).mpr (by linarith)
    have hw_b₃_dist : ‖w_hit - zhStdTetEmbed M₂_ext.n t_M b₃‖ < d_buf := by
      have hlip : ‖w_hit - zhStdTetEmbed M₂_ext.n t_M b₃‖ ≤ 3 * ‖y_hit - b₃‖ := by
        rw [hw_hit_eq]
        exact hEmbed_lip t_M y_hit b₃
      have h3_lt : 3 * ‖y_hit - b₃‖ < 6 / (M_grid : ℝ) := by
        rw [h2M_eq] at hy_dist
        calc 3 * ‖y_hit - b₃‖ < 3 * (2 / (M_grid : ℝ)) := by linarith
          _ = 6 / (M_grid : ℝ) := by ring
      linarith
    have hb₃_carr : zhStdTetEmbed M₂_ext.n t_M b₃ ∈ M₂_ext.carrier :=
      hEmbed_in_carr t_M (hT₀_mem_card t_M ht_M).1 b₃ (hFace_sub_tet hb₃_cl)
    have hb₃_in_34 :
        zhStdTetEmbed M₂_ext.n t_M b₃ ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 3 / 4} := by
      by_contra hnot
      have hge := hSep_58_34 w_hit hw_in_58 (zhStdTetEmbed M₂_ext.n t_M b₃) ⟨hb₃_carr, hnot⟩
      linarith
    rcases hb₃_in_34 with ⟨u_star, ⟨hu_star_cube, _⟩, hu_star_eq⟩
    have hu_star_part : u_star ∈ {x : R3 | ∃ H ∈ cells_E', x ∈ polyCellSet H} :=
      hPart_E'.2.2 ▸ hu_star_cube
    rcases hu_star_part with ⟨H, hH_mem, hu_star_H⟩
    obtain ⟨t_H, M_H, M_H_inv, ht_H, hMinv_M, hM_Minv, _hMH_sub, hE_eq, hSign_H⟩ :=
      hCellPlanes_sign H hH_mem
    have hEmb_eq : zhStdTetEmbed M₂_ext.n t_M b₃ = zhStdTetEmbed M₂_ext.n t_H (M_H u_star) := by
      rw [← hu_star_eq, hE_eq u_star hu_star_H]
    have hSub_fin : zhTetFinset t_M ⊆ zhTetFinset t_H := by
      intro j hj
      have hpos : 0 < zhStdTetEmbed M₂_ext.n t_M b₃ j := (hEmbed_supp_pos t_M).1 b₃ hb₃_open j hj
      rw [hEmb_eq] at hpos
      exact (hEmbed_supp_pos t_H).2 (M_H u_star) j hpos
    have hFin_eq : zhTetFinset t_M = zhTetFinset t_H :=
      Finset.eq_of_subset_of_card_le hSub_fin
        (by rw [(hT₀_mem_card t_H ht_H).2, (hT₀_mem_card t_M ht_M).2])
    have ht_eq : t_H = t_M := List.inj_on_of_nodup_map hT₀_nodup_map ht_H ht_M hFin_eq.symm
    rw [ht_eq] at hE_eq hSign_H hEmb_eq
    have hb₃_eq_MH : b₃ = M_H u_star := by
      have h := congrArg (mheTetReadout t_M) hEmb_eq
      rwa [hEmbed_readout t_M (hT₀_mem_card t_M ht_M).2,
        hEmbed_readout t_M (hT₀_mem_card t_M ht_M).2] at h
    have hMinv_b₃ : M_H_inv b₃ = u_star := by
      rw [hb₃_eq_MH, hMinv_M u_star]
    have hInH : ∀ y ∈ arrClosedFace (planes_of t_M) 2 τ₃, M_H_inv y ∈ polyCellSet H := by
      intro y hy_cl r_h hr_h
      have hb₃_rh : inner ℝ r_h.1 (M_H_inv b₃) ≤ r_h.2 := by
        rw [hMinv_b₃]
        exact hu_star_H r_h hr_h
      rcases hSign_H H' hH' r_h hr_h with hle_all | hge_all
      · exact hle_all y (hSubH' hy_cl)
      · have hb₃_eq_rh : inner ℝ r_h.1 (M_H_inv b₃) = r_h.2 :=
          le_antisymm hb₃_rh (hge_all b₃ (hSubH' hb₃_cl))
        let g : R3 := LinearMap.adjoint M_H_inv.linear r_h.1
        by_cases hg : g = 0
        · rw [hAff_inner M_H_inv r_h.1 y b₃, hb₃_eq_rh]
          change r_h.2 + inner ℝ g (y - b₃) ≤ r_h.2
          rw [hg, inner_zero_left, add_zero]
        · exfalso
          have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
          have hOpen_rel : IsOpen (arrRelInt (planes_of t_M) 2 τ₃) :=
            (hRank3_t τ₃ hτ₃_real hτ₃_rk3).2.1
          rcases Metric.isOpen_iff.mp hOpen_rel b₃ hb₃_rel with ⟨ε, hε_pos, hBall⟩
          let s_step : ℝ := ε / (2 * ‖g‖)
          have hs_pos : 0 < s_step := by positivity
          let z_minus : R3 := b₃ - s_step • g
          have hz_ball : z_minus ∈ Metric.ball b₃ ε := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : z_minus - b₃ = -(s_step • g) := by dsimp only [z_minus]; abel
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            have hmul : s_step * ‖g‖ = ε / 2 := by
              dsimp only [s_step]
              have hg_ne : ‖g‖ ≠ 0 := ne_of_gt hg_pos
              field_simp
            linarith
          have hz_rel : z_minus ∈ arrRelInt (planes_of t_M) 2 τ₃ := hBall hz_ball
          have hz_cl : z_minus ∈ arrClosedFace (planes_of t_M) 2 τ₃ :=
            (hFaceIff_t τ₃ hτ₃_real z_minus hz_rel.1).mpr (hz_rel.2.symm ▸ hRefl_t τ₃)
          have hz_ge : r_h.2 ≤ inner ℝ r_h.1 (M_H_inv z_minus) := hge_all z_minus (hSubH' hz_cl)
          have hz_val : inner ℝ r_h.1 (M_H_inv z_minus) = r_h.2 - s_step * ‖g‖ ^ 2 := by
            have hdiff : z_minus - b₃ = (-s_step) • g := by
              dsimp only [z_minus]
              rw [neg_smul]
              abel
            calc inner ℝ r_h.1 (M_H_inv z_minus)
                = inner ℝ r_h.1 (M_H_inv b₃) + inner ℝ g (z_minus - b₃) :=
                  hAff_inner M_H_inv r_h.1 z_minus b₃
              _ = r_h.2 + inner ℝ g ((-s_step) • g) := by rw [hb₃_eq_rh, hdiff]
              _ = r_h.2 + (-s_step) * inner ℝ g g := by rw [real_inner_smul_right]
              _ = r_h.2 - s_step * ‖g‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
          have hprod_pos : 0 < s_step * ‖g‖ ^ 2 := by positivity
          linarith
    let y₀ := (K_t t_M).pos q_loc.1
    let y₁ := (K_t t_M).pos q_loc.2.1
    let y₂ := (K_t t_M).pos q_loc.2.2.1
    let y₃ := (K_t t_M).pos q_loc.2.2.2
    let p : Fin 4 → R3 := ![M_H_inv y₀, M_H_inv y₁, M_H_inv y₂, M_H_inv y₃]
    have hp_mem : ∀ k : Fin 4, p k ∈ polyCellSet H := by
      intro k
      fin_cases k
      · exact hInH y₀ hy0
      · exact hInH y₁ hy1
      · exact hInH y₂ hy2
      · exact hInH y₃ hy3
    have hDet_p : det3Vec (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) ≠ 0 := by
      intro hdet0
      have hd1 : y₁ - y₀ = M_H.linear (p 1 - p 0) := by
        calc y₁ - y₀ = M_H (M_H_inv y₁) - M_H (M_H_inv y₀) := by rw [hM_Minv, hM_Minv]
          _ = M_H.linear (p 1 - p 0) := hAff_sub M_H (p 1) (p 0)
      have hd2 : y₂ - y₀ = M_H.linear (p 2 - p 0) := by
        calc y₂ - y₀ = M_H (M_H_inv y₂) - M_H (M_H_inv y₀) := by rw [hM_Minv, hM_Minv]
          _ = M_H.linear (p 2 - p 0) := hAff_sub M_H (p 2) (p 0)
      have hd3 : y₃ - y₀ = M_H.linear (p 3 - p 0) := by
        calc y₃ - y₀ = M_H (M_H_inv y₃) - M_H (M_H_inv y₀) := by rw [hM_Minv, hM_Minv]
          _ = M_H.linear (p 3 - p 0) := hAff_sub M_H (p 3) (p 0)
      have hDet' : 0 < det3Vec (y₁ - y₀) (y₂ - y₀) (y₃ - y₀) := hDet
      rw [hd1, hd2, hd3, hDet3_lin M_H.linear (p 1 - p 0) (p 2 - p 0) (p 3 - p 0),
        hdet0, mul_zero] at hDet'
      linarith
    refine ⟨H, p, hH_mem, hp_mem, hDet_p, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hE_eq (p 0) (hp_mem 0), show p 0 = M_H_inv y₀ from rfl, hM_Minv y₀, hb0]
    · rw [hE_eq (p 1) (hp_mem 1), show p 1 = M_H_inv y₁ from rfl, hM_Minv y₁, hb1]
    · rw [hE_eq (p 2) (hp_mem 2), show p 2 = M_H_inv y₂ from rfl, hM_Minv y₂, hb2]
    · rw [hE_eq (p 3) (hp_mem 3), show p 3 = M_H_inv y₃ from rfl, hM_Minv y₃, hb3]
    · intro c₀ c₁ c₂ c₃ hc0 hc1 hc2 hc3 hcsum
      let u_comb : R3 := c₀ • p 0 + c₁ • p 1 + c₂ • p 2 + c₃ • p 3
      have hu_comb_H : u_comb ∈ polyCellSet H := by
        intro r_h hr_h
        have h0 := hp_mem 0 r_h hr_h
        have h1 := hp_mem 1 r_h hr_h
        have h2 := hp_mem 2 r_h hr_h
        have h3 := hp_mem 3 r_h hr_h
        dsimp only [u_comb]
        simp only [inner_add_right, real_inner_smul_right]
        calc c₀ * inner ℝ r_h.1 (p 0) + c₁ * inner ℝ r_h.1 (p 1) +
              c₂ * inner ℝ r_h.1 (p 2) + c₃ * inner ℝ r_h.1 (p 3)
            ≤ c₀ * r_h.2 + c₁ * r_h.2 + c₂ * r_h.2 + c₃ * r_h.2 := by
              linarith [mul_le_mul_of_nonneg_left h0 hc0, mul_le_mul_of_nonneg_left h1 hc1,
                mul_le_mul_of_nonneg_left h2 hc2, mul_le_mul_of_nonneg_left h3 hc3]
          _ = (c₀ + c₁ + c₂ + c₃) * r_h.2 := by ring
          _ = r_h.2 := by rw [hcsum, one_mul]
      have hMH_zero : ∀ z : R3, M_H z = M_H 0 + M_H.linear z := by
        intro z
        have h := hAff_sub M_H z 0
        rw [sub_zero] at h
        rw [← h, add_sub_cancel]
      have hMH_comb : M_H u_comb = c₀ • y₀ + c₁ • y₁ + c₂ • y₂ + c₃ • y₃ := by
        have hlin : M_H u_comb =
            c₀ • M_H (p 0) + c₁ • M_H (p 1) + c₂ • M_H (p 2) + c₃ • M_H (p 3) := by
          have hc0_eq : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
          rw [hMH_zero u_comb, hMH_zero (p 0), hMH_zero (p 1), hMH_zero (p 2), hMH_zero (p 3)]
          dsimp only [u_comb]
          simp only [map_add, map_smul]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0_eq]
          ring
        rw [hlin, show p 0 = M_H_inv y₀ from rfl, show p 1 = M_H_inv y₁ from rfl,
          show p 2 = M_H_inv y₂ from rfl, show p 3 = M_H_inv y₃ from rfl,
          hM_Minv, hM_Minv, hM_Minv, hM_Minv]
      change K₀.baseMap (c₀ • Pi.single q.1 1 + c₁ • Pi.single q.2.1 1 +
        c₂ • Pi.single q.2.2.1 1 + c₃ • Pi.single q.2.2.2 1) = E_Δ u_comb
      rw [hBase_lin4, hb0, hb1, hb2, hb3, ← hEmbed_aff4 t_M c₀ c₁ c₂ c₃ y₀ y₁ y₂ y₃ hcsum,
        ← hMH_comb, ← hE_eq u_comb hu_comb_H]

  
  let O_band3 : Set (Fin M₂_ext.n → ℝ) :=
    E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}
  have hConj4 :
      ∀ q ∈ K₀.tets,
        let b_q := K₀.baseMap (simpBarycenter K₀.n (tetFinset q))
        (b_q ∈ O_band3 →
          K₀.baseMap '' simplexCarrier K₀.n (tetFinset q) ⊆
            E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}) ∧
        (b_q ∉ O_band3 →
          K₀.baseMap '' simplexCarrier K₀.n (tetFinset q) ⊆ M₂_ext.carrier \ O_band3) := by
    intro q hq
    have hcard_q : (tetFinset q).card = 4 := hRawSpec.2.2.1 q hq
    rcases hCard4_dist q hcard_q with ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩
    have hComb4_in_simp : ∀ (c₀ c₁ c₂ c₃ : ℝ),
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
        c₀ • Pi.single q.1 1 + c₁ • Pi.single q.2.1 1 +
          c₂ • Pi.single q.2.2.1 1 + c₃ • Pi.single q.2.2.2 1 ∈
            simplexCarrier K₀.n (tetFinset q) := by
      intro c₀ c₁ c₂ c₃ hc0 hc1 hc2 hc3 hcsum
      refine ⟨?_, ?_, ?_⟩
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero]
        split_ifs <;> linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hPiSingle_sum, mul_one]
        exact hcsum
      · intro j hj
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rcases hj with ⟨hj0, hj1, hj2, hj3⟩
        simp [Pi.single_apply, hj0, hj1, hj2, hj3]
    have hBary_eq :
        simpBarycenter K₀.n (tetFinset q) =
          (1 / 4 : ℝ) • Pi.single q.1 1 + (1 / 4 : ℝ) • Pi.single q.2.1 1 +
          (1 / 4 : ℝ) • Pi.single q.2.2.1 1 + (1 / 4 : ℝ) • Pi.single q.2.2.2 1 := by
      ext j
      dsimp only [simpBarycenter]
      rw [hcard_q]
      push_cast
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hj0 : j = q.1
      · subst hj0; simp [hne01, hne02, hne03]
      · by_cases hj1 : j = q.2.1
        · subst hj1; simp [hj0, hne12, hne13]
        · by_cases hj2 : j = q.2.2.1
          · subst hj2; simp [hj0, hj1, hne23]
          · by_cases hj3 : j = q.2.2.2
            · subst hj3; simp [hj0, hj1, hj2]
            · simp [hj0, hj1, hj2, hj3]
    have hbary_mem : simpBarycenter K₀.n (tetFinset q) ∈ simplexCarrier K₀.n (tetFinset q) := by
      rw [hBary_eq]
      exact hComb4_in_simp (1 / 4) (1 / 4) (1 / 4) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hSimp4_decomp : ∀ w ∈ simplexCarrier K₀.n (tetFinset q),
        w = w q.1 • Pi.single q.1 1 + w q.2.1 • Pi.single q.2.1 1 +
            w q.2.2.1 • Pi.single q.2.2.1 1 + w q.2.2.2 • Pi.single q.2.2.2 1 ∧
        w q.1 + w q.2.1 + w q.2.2.1 + w q.2.2.2 = 1 := by
      intro w hw
      have hw_eq : w = w q.1 • Pi.single q.1 1 + w q.2.1 • Pi.single q.2.1 1 +
          w q.2.2.1 • Pi.single q.2.2.1 1 + w q.2.2.2 • Pi.single q.2.2.2 1 := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hj0 : j = q.1
        · subst hj0; simp [hne01, hne02, hne03]
        · by_cases hj1 : j = q.2.1
          · subst hj1; simp [hj0, hne12, hne13]
          · by_cases hj2 : j = q.2.2.1
            · subst hj2; simp [hj0, hj1, hne23]
            · by_cases hj3 : j = q.2.2.2
              · subst hj3; simp [hj0, hj1, hj2]
              · have hj_out : j ∉ tetFinset q := by
                  simp [tetFinset, hj0, hj1, hj2, hj3]
                simp [hj0, hj1, hj2, hj3, hw.2.2 j hj_out]
      have hw_sum4 : w q.1 + w q.2.1 + w q.2.2.1 + w q.2.2.2 = 1 := by
        have hs := hw.2.1
        conv_lhs at hs => rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hPiSingle_sum, mul_one] at hs
        exact hs
      exact ⟨hw_eq, hw_sum4⟩
    have hBandHit :
        ((K₀.baseMap '' simplexCarrier K₀.n (tetFinset q)) ∩ O_band3).Nonempty →
        (K₀.baseMap '' simplexCarrier K₀.n (tetFinset q) ⊆
          E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}) ∧
        K₀.baseMap (simpBarycenter K₀.n (tetFinset q)) ∈ O_band3 := by
      intro hHitO
      rcases hHitO with ⟨z₀, ⟨w₀, hw₀, hzw₀⟩, ⟨u₀, ⟨hu₀_cube, hu₀_lt⟩, hzu₀⟩⟩
      have hHit58 :
          ((K₀.baseMap '' simplexCarrier K₀.n (tetFinset q)) ∩
            (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8})).Nonempty :=
        ⟨z₀, ⟨w₀, hw₀, hzw₀⟩, ⟨u₀, ⟨hu₀_cube, by linarith⟩, hzu₀⟩⟩
      obtain ⟨H, p, hH_mem, hp_in_H, hDet_p, _, _, _, _, hBary_p⟩ := hConj5 q hq hHit58
      have hH_sub_cube : polyCellSet H ⊆ closedCube3 1 := by
        intro u hu
        rw [hPart_E'.2.2]
        exact ⟨H, hH_mem, hu⟩
      have hp_comb_H : ∀ (c₀ c₁ c₂ c₃ : ℝ),
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          c₀ • p 0 + c₁ • p 1 + c₂ • p 2 + c₃ • p 3 ∈ polyCellSet H := by
        intro c₀ c₁ c₂ c₃ hc0 hc1 hc2 hc3 hcsum r_h hr_h
        have h0 := hp_in_H 0 r_h hr_h
        have h1 := hp_in_H 1 r_h hr_h
        have h2 := hp_in_H 2 r_h hr_h
        have h3 := hp_in_H 3 r_h hr_h
        simp only [inner_add_right, real_inner_smul_right]
        calc c₀ * inner ℝ r_h.1 (p 0) + c₁ * inner ℝ r_h.1 (p 1) +
              c₂ * inner ℝ r_h.1 (p 2) + c₃ * inner ℝ r_h.1 (p 3)
            ≤ c₀ * r_h.2 + c₁ * r_h.2 + c₂ * r_h.2 + c₃ * r_h.2 := by
              linarith [mul_le_mul_of_nonneg_left h0 hc0, mul_le_mul_of_nonneg_left h1 hc1,
                mul_le_mul_of_nonneg_left h2 hc2, mul_le_mul_of_nonneg_left h3 hc3]
          _ = (c₀ + c₁ + c₂ + c₃) * r_h.2 := by ring
          _ = r_h.2 := by rw [hcsum, one_mul]
      rcases hSimp4_decomp w₀ hw₀ with ⟨hw₀_eq, hw₀_sum⟩
      let u_w0 : R3 := w₀ q.1 • p 0 + w₀ q.2.1 • p 1 + w₀ q.2.2.1 • p 2 + w₀ q.2.2.2 • p 3
      have hu_w0_H : u_w0 ∈ polyCellSet H :=
        hp_comb_H _ _ _ _ (hw₀.1 q.1) (hw₀.1 q.2.1) (hw₀.1 q.2.2.1) (hw₀.1 q.2.2.2) hw₀_sum
      have hEw0 : E_Δ u_w0 = E_Δ u₀ := by
        have hb : K₀.baseMap w₀ = E_Δ u_w0 := by
          conv_lhs => rw [hw₀_eq]
          exact hBary_p _ _ _ _ (hw₀.1 q.1) (hw₀.1 q.2.1) (hw₀.1 q.2.2.1) (hw₀.1 q.2.2.2) hw₀_sum
        rw [← hb, hzw₀, hzu₀]
      have hu₀_H : u₀ ∈ polyCellSet H := by
        have heq_u : u_w0 = u₀ := hEΔ_inj (hH_sub_cube hu_w0_H) hu₀_cube hEw0
        rwa [← heq_u]
      rcases abs_lt.mp hu₀_lt with ⟨hu₀_lo, hu₀_hi⟩
      have hH_hi : ∀ u ∈ polyCellSet H, u 2 ≤ 1 / 2 := by
        rcases hCell_z_cuts H hH_mem (1 / 2) (by simp) with hle | hge
        · exact hle
        · exfalso; linarith [hge u₀ hu₀_H]
      have hH_lo : ∀ u ∈ polyCellSet H, -(1 / 2 : ℝ) ≤ u 2 := by
        rcases hCell_z_cuts H hH_mem (-(1 / 2 : ℝ)) (by simp) with hle | hge
        · exfalso; linarith [hle u₀ hu₀_H]
        · exact hge
      constructor
      · intro z hz
        rcases hz with ⟨w, hw, rfl⟩
        rcases hSimp4_decomp w hw with ⟨hw_eq, hw_sum⟩
        let u_w : R3 := w q.1 • p 0 + w q.2.1 • p 1 + w q.2.2.1 • p 2 + w q.2.2.2 • p 3
        have hu_w_H : u_w ∈ polyCellSet H :=
          hp_comb_H _ _ _ _ (hw.1 q.1) (hw.1 q.2.1) (hw.1 q.2.2.1) (hw.1 q.2.2.2) hw_sum
        refine ⟨u_w, ⟨hH_sub_cube hu_w_H, abs_le.mpr ⟨hH_lo u_w hu_w_H, hH_hi u_w hu_w_H⟩⟩, ?_⟩
        symm
        conv_lhs => rw [hw_eq]
        exact hBary_p _ _ _ _ (hw.1 q.1) (hw.1 q.2.1) (hw.1 q.2.2.1) (hw.1 q.2.2.2) hw_sum
      · let u_bary : R3 :=
          (1 / 4 : ℝ) • p 0 + (1 / 4 : ℝ) • p 1 + (1 / 4 : ℝ) • p 2 + (1 / 4 : ℝ) • p 3
        have hu_bary_H : u_bary ∈ polyCellSet H :=
          hp_comb_H (1 / 4) (1 / 4) (1 / 4) (1 / 4)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hEbary : K₀.baseMap (simpBarycenter K₀.n (tetFinset q)) = E_Δ u_bary := by
          rw [hBary_eq]
          exact hBary_p (1 / 4) (1 / 4) (1 / 4) (1 / 4)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hu_bary_z : u_bary 2 = (1 / 4 : ℝ) * (p 0 2 + p 1 2 + p 2 2 + p 3 2) := by
          dsimp only [u_bary]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hp0_lo := hH_lo (p 0) (hp_in_H 0); have hp0_hi := hH_hi (p 0) (hp_in_H 0)
        have hp1_lo := hH_lo (p 1) (hp_in_H 1); have hp1_hi := hH_hi (p 1) (hp_in_H 1)
        have hp2_lo := hH_lo (p 2) (hp_in_H 2); have hp2_hi := hH_hi (p 2) (hp_in_H 2)
        have hp3_lo := hH_lo (p 3) (hp_in_H 3); have hp3_hi := hH_hi (p 3) (hp_in_H 3)
        have hu_bary_lt : |u_bary 2| < 1 / 2 := by
          rw [abs_lt]
          constructor
          · by_contra hnot_lo
            have hp0_eq : p 0 2 = -(1 / 2 : ℝ) := by linarith
            have hp1_eq : p 1 2 = -(1 / 2 : ℝ) := by linarith
            have hp2_eq : p 2 2 = -(1 / 2 : ℝ) := by linarith
            have hp3_eq : p 3 2 = -(1 / 2 : ℝ) := by linarith
            have hd1 : (p 1 - p 0) 2 = 0 := by rw [PiLp.sub_apply, hp1_eq, hp0_eq, sub_self]
            have hd2 : (p 2 - p 0) 2 = 0 := by rw [PiLp.sub_apply, hp2_eq, hp0_eq, sub_self]
            have hd3 : (p 3 - p 0) 2 = 0 := by rw [PiLp.sub_apply, hp3_eq, hp0_eq, sub_self]
            apply hDet_p
            dsimp only [det3Vec]
            rw [hd1, hd2, hd3]
            ring
          · by_contra hnot_hi
            have hp0_eq : p 0 2 = (1 / 2 : ℝ) := by linarith
            have hp1_eq : p 1 2 = (1 / 2 : ℝ) := by linarith
            have hp2_eq : p 2 2 = (1 / 2 : ℝ) := by linarith
            have hp3_eq : p 3 2 = (1 / 2 : ℝ) := by linarith
            have hd1 : (p 1 - p 0) 2 = 0 := by rw [PiLp.sub_apply, hp1_eq, hp0_eq, sub_self]
            have hd2 : (p 2 - p 0) 2 = 0 := by rw [PiLp.sub_apply, hp2_eq, hp0_eq, sub_self]
            have hd3 : (p 3 - p 0) 2 = 0 := by rw [PiLp.sub_apply, hp3_eq, hp0_eq, sub_self]
            apply hDet_p
            dsimp only [det3Vec]
            rw [hd1, hd2, hd3]
            ring
        exact ⟨u_bary, ⟨hH_sub_cube hu_bary_H, hu_bary_lt⟩, hEbary.symm⟩
    constructor
    · intro hb_in
      exact (hBandHit ⟨K₀.baseMap (simpBarycenter K₀.n (tetFinset q)),
        ⟨simpBarycenter K₀.n (tetFinset q), hbary_mem, rfl⟩, hb_in⟩).1
    · intro hb_out z hz
      rcases hz with ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hRawSpec.2.2.2.2.2.2.1]
        exact Set.mem_image_of_mem K₀.baseMap ⟨q, hq, hw⟩
      · intro hz_band
        exact hb_out (hBandHit ⟨K₀.baseMap w, ⟨w, hw, rfl⟩, hz_band⟩).2

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5⟩


theorem mhe_shell12_collar_det_and_top_tris : ∀ (W₁₁ M₂_ext K_keep : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_keep : (Fin K_keep.n → ℝ) →ₗ[ℝ] (Fin M₂_ext.n → ℝ))
      (S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (r₂ r₃ r_mid α_gap : ℝ),
      0 < r₂ →
      r₂ < r_mid →
      r_mid < α_gap →
      α_gap < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₂_ext →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      (∀ q ∈ K_keep.tets, (zhTetFinset q).card = 4) →
      (∀ v : Fin K_keep.n, ∃ q ∈ K_keep.tets, v ∈ zhTetFinset q) →
      Set.InjOn ι_keep K_keep.carrier →
      ι_keep '' K_keep.carrier ⊆ M₂_ext.carrier →
      zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid ⊆ ι₂_ext '' (ι_keep '' K_keep.carrier) →
      (∀ q ∈ K_keep.tets,
        ¬ (ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid)) →
      (∀ q ∈ K_keep.tets, ∀ m : Fin 4,
        let v_m := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] m
        (∀ u ∈ zhTetFinset q, (ι₂_ext (ι_keep (Pi.single u 1))) v_m ≤ (1 - r_mid) / 4) ∨
        (∀ u ∈ zhTetFinset q, (1 - r_mid) / 4 ≤ (ι₂_ext (ι_keep (Pi.single u 1))) v_m)) →
      (∀ q ∈ K_keep.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
        ‖ι₂_ext (ι_keep (Pi.single u 1)) - ι₂_ext (ι_keep (Pi.single v 1))‖ <
          (α_gap - r_mid) / 16) →
      (∀ q ∈ K_keep.tets,
        ∃ (t_M : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
          (y₀ y₁ y₂ y₃ : R3),
          t_M ∈ M₂_ext.tets ∧
          ι_keep (Pi.single q.1 1) = zhStdTetEmbed M₂_ext.n t_M y₀ ∧
          ι_keep (Pi.single q.2.1 1) = zhStdTetEmbed M₂_ext.n t_M y₁ ∧
          ι_keep (Pi.single q.2.2.1 1) = zhStdTetEmbed M₂_ext.n t_M y₂ ∧
          ι_keep (Pi.single q.2.2.2 1) = zhStdTetEmbed M₂_ext.n t_M y₃ ∧
          y₀ ∈ stdTetSet3 ∧ y₁ ∈ stdTetSet3 ∧ y₂ ∈ stdTetSet3 ∧ y₃ ∈ stdTetSet3 ∧
          (1 / 4 : ℝ) • (y₀ + y₁ + y₂ + y₃) ∈ wtOpenTet3 ∧
          0 < det3Vec (y₁ - y₀) (y₂ - y₀) (y₃ - y₀)) →
      ∃ (V_mid : Finset (Fin K_keep.n))
        (topTris : Fin 4 → List (Fin K_keep.n × Fin K_keep.n × Fin K_keep.n)),
        let pos_keep : Fin K_keep.n → R3 :=
          fun v => mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single v 1)))
        (∀ q ∈ K_keep.tets,
          ((ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q))) ∩
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid)).Nonempty →
          ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap ∧
          0 < det3Vec (pos_keep q.2.1 - pos_keep q.1)
                (pos_keep q.2.2.1 - pos_keep q.1) (pos_keep q.2.2.2 - pos_keep q.1)) ∧
        (∀ v : Fin K_keep.n,
          v ∈ V_mid ↔
            ι₂_ext (ι_keep (Pi.single v 1)) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid) ∧
        (∀ w ∈ K_keep.carrier,
          ι₂_ext (ι_keep w) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid →
          ∀ v : Fin K_keep.n, 0 < w v → v ∈ V_mid) ∧
        Set.InjOn pos_keep (V_mid : Set (Fin K_keep.n)) ∧
        (∀ v ∈ V_mid,
          pos_keep v ∈ wtBdryHomTet r_mid ∧
          ι₂_ext (ι_keep (Pi.single v 1)) = zhStdTetEmbed W₁₁.n t₀ (pos_keep v)) ∧
        Set.InjOn (fun w : Fin K_keep.n → ℝ => ∑ u : Fin K_keep.n, w u • pos_keep u)
          (⋃ i : Fin 4, ⋃ τ ∈ topTris i, zhSimplexCarrier K_keep.n {τ.1, τ.2.1, τ.2.2}) ∧
        (∀ i : Fin 4,
          (∀ τ ∈ topTris i,
            ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)).card = 3 ∧
            ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)) ⊆ V_mid ∧
            ∃ q ∈ K_keep.tets, ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)) ⊆ zhTetFinset q) ∧
          (⋃ τ ∈ topTris i, convexHull ℝ {pos_keep τ.1, pos_keep τ.2.1, pos_keep τ.2.2}) =
            {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4}) ∧
        (∀ (i lo hi : Fin 4), lo ≠ i → hi ≠ i → lo < hi →
          let E_seg := segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)
          let V_edge := @Finset.filter _ (fun v => pos_keep v ∈ E_seg) (Classical.decPred _) V_mid
          (∃ v_lo ∈ V_edge, pos_keep v_lo = wtHomTetVert r_mid lo) ∧
          (∃ v_hi ∈ V_edge, pos_keep v_hi = wtHomTetVert r_mid hi) ∧
          (∀ a ∈ V_edge, ∀ b ∈ V_edge,
            mheTetFaceCoord hi (pos_keep a) < mheTetFaceCoord hi (pos_keep b) →
            (∀ c ∈ V_edge,
              ¬ (mheTetFaceCoord hi (pos_keep a) < mheTetFaceCoord hi (pos_keep c) ∧
                 mheTetFaceCoord hi (pos_keep c) < mheTetFaceCoord hi (pos_keep b))) →
            ∃ τ ∈ topTris i, ({a, b} : Finset (Fin K_keep.n)) ⊆ {τ.1, τ.2.1, τ.2.2})) :=
by
  classical
  intro W₁₁ M₂_ext K_keep t₀ ι₂_ext ι_keep S_mid₂ v_r2₂ v_r3₂ r₂ r₃ r_mid α_gap
    hr2_pos hr2_lt_rmid hrmid_lt_α hα_lt_r3 hr3_lt_half
    hMan_W ht₀ hMan_M2 hInj_ι2 hM2_sub_W hDisj_M2_r2 hOuterShell
    hKeep_card4 hKeep_vcov hInj_ιkeep hSub_keep_M2
    hBdry_in_keep hKeep_not_sub_rmid hKeep_rmid_planes hKeep_mesh_W hKeep_parent

  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i; fin_cases i <;> assumption

  have hrmid_pos : 0 < r_mid := lt_trans hr2_pos hr2_lt_rmid
  have hα_pos : 0 < α_gap := lt_trans hrmid_pos hrmid_lt_α
  have hr2_lt_r3 : r₂ < r₃ := lt_trans (lt_trans hr2_lt_rmid hrmid_lt_α) hα_lt_r3
  have hr3_pos : 0 < r₃ := lt_trans hr2_pos hr2_lt_r3
  have hrmid_lt_1 : r_mid < 1 := by linarith
  have hα_lt_1 : α_gap < 1 := by linarith

  have ht₀_card : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
  have hCard3_W : ∀ (a b c : Fin W₁₁.n), ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hne10 : t₀.2.1 ≠ t₀.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne12 : t₀.2.1 ≠ t₀.2.2.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne13 : t₀.2.1 ≠ t₀.2.2.2 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne20 : t₀.2.2.1 ≠ t₀.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne30 : t₀.2.2.2 ≠ t₀.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.1} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega

  let v_t0 : Fin 4 → Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]

  have hEmb_eval_vt0 : ∀ (u : R3) (m : Fin 4),
      (zhStdTetEmbed W₁₁.n t₀ u) (v_t0 m) = mheTetFaceCoord m u := by
    intro u m
    fin_cases m
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb,
        Ne.symm hne10, Ne.symm hne20, Ne.symm hne30]
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb, hne10, hne12, hne13]
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb, hne20, Ne.symm hne12, hne23]
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb,
        hne30, Ne.symm hne13, Ne.symm hne23]

  have hRead_emb : ∀ u : R3, mheTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    ext i
    refine @hFin3 (fun j => (mheTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u)) j = u j) ?_ ?_ ?_ i
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb, hne10, hne12, hne13]
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
        hne20, Ne.symm hne12, hne23]
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
        hne30, Ne.symm hne13, Ne.symm hne23]

  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    intro u₁ u₂ hEq
    rw [← hRead_emb u₁, ← hRead_emb u₂, hEq]

  have hW_in_tet0 : ∀ z ∈ W₁₁.carrier, (∀ m : Fin 4, 0 < z (v_t0 m)) →
      z = zhStdTetEmbed W₁₁.n t₀ (mheTetReadout t₀ z) := by
    rintro z ⟨t_W, ht_W, hzt⟩ hpos
    have hSub : zhTetFinset t₀ ⊆ zhTetFinset t_W := by
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      have hx_pos : 0 < z x := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact hpos 0
        · exact hpos 1
        · exact hpos 2
        · exact hpos 3
      by_contra hnot
      linarith [hzt.2.2 x hnot]
    have hEq_set : zhTetFinset t₀ = zhTetFinset t_W :=
      Finset.eq_of_subset_of_card_le hSub (by rw [ht₀_card, hMan_W.2.2.1 t_W ht_W])
    have hZero_out : ∀ x : Fin W₁₁.n, x ∉ zhTetFinset t₀ → z x = 0 :=
      fun x hx => hzt.2.2 x (hEq_set ▸ hx)
    have hSum4 : z t₀.1 + z t₀.2.1 + z t₀.2.2.1 + z t₀.2.2.2 = 1 := by
      have hSum_eq : ∑ x ∈ zhTetFinset t₀, z x = ∑ x : Fin W₁₁.n, z x :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hZero_out x hx)
      have h1not : t₀.1 ∉ ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset _) := by
        simp [Ne.symm hne10, Ne.symm hne20, Ne.symm hne30]
      have h2not : t₀.2.1 ∉ ({t₀.2.2.1, t₀.2.2.2} : Finset _) := by
        simp [hne12, hne13]
      have h3not : t₀.2.2.1 ∉ ({t₀.2.2.2} : Finset _) := by
        simp [hne23]
      dsimp [zhTetFinset] at hSum_eq
      rw [Finset.sum_insert h1not, Finset.sum_insert h2not,
        Finset.sum_insert h3not, Finset.sum_singleton, hzt.2.1] at hSum_eq
      linarith
    ext x
    by_cases hx : x ∈ zhTetFinset t₀
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          Ne.symm hne10, Ne.symm hne20, Ne.symm hne30]
        linarith
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          hne10, hne12, hne13]
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          hne20, Ne.symm hne12, hne23]
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          hne30, Ne.symm hne13, Ne.symm hne23]
    · have hnot : x ≠ t₀.1 ∧ x ≠ t₀.2.1 ∧ x ≠ t₀.2.2.1 ∧ x ≠ t₀.2.2.2 := by
        simpa [zhTetFinset] using hx
      rw [hZero_out x hx]
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

  have hEmb_comb : ∀ {m : ℕ} (w : Fin m → ℝ) (p : Fin m → R3),
      (∑ i : Fin m, w i) = 1 →
      (∑ i : Fin m, w i • zhStdTetEmbed W₁₁.n t₀ (p i)) =
        zhStdTetEmbed W₁₁.n t₀ (∑ i : Fin m, w i • p i) := by
    intro m w p hw
    ext j
    simp only [zhStdTetEmbed, zhTetBaryComb, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h0 : (∑ i : Fin m, w i • p i) 0 = ∑ i : Fin m, w i * (p i 0) := by
      change (∑ i : Fin m, w i • p i).ofLp 0 = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    have h1 : (∑ i : Fin m, w i • p i) 1 = ∑ i : Fin m, w i * (p i 1) := by
      change (∑ i : Fin m, w i • p i).ofLp 1 = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    have h2 : (∑ i : Fin m, w i • p i) 2 = ∑ i : Fin m, w i * (p i 2) := by
      change (∑ i : Fin m, w i • p i).ofLp 2 = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]
    have hrew : (1 - (∑ i : Fin m, w i * p i 0) - (∑ i : Fin m, w i * p i 1) -
        (∑ i : Fin m, w i * p i 2)) =
        ∑ i : Fin m, w i * (1 - p i 0 - p i 1 - p i 2) := by
      calc 1 - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2)
          = (∑ i, w i) - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2) := by
              rw [hw]
        _ = ∑ i, (w i - w i * p i 0 - w i * p i 1 - w i * p i 2) := by
              simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ i, w i * (1 - p i 0 - p i 1 - p i 2) := by
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α ≤ 1
        rw [← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α < 1
        rw [← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenSubClosedHom : ∀ α : ℝ, wtOpenHomTet α ⊆ wtClosedHomTet α := by
    rintro α _ ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    exact ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hvs⟩, rfl⟩

  have hClosedMonoHom : ∀ {α β : ℝ}, 0 < α → α ≤ β →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hle u hu
    rw [hClosedHom_iff (by linarith)]
    intro m
    have hm := (hClosedHom_iff hα u).mp hu m
    linarith

  have hClosedHom_W_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α ↔
        ∀ m : Fin 4, (1 - α) / 4 ≤ z (v_t0 m) := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩ m
      rw [hEmb_eval_vt0]
      exact (hClosedHom_iff hα0 u).mp hu m
    · intro hm
      have hEq_z := hW_in_tet0 z hz (fun m => lt_of_lt_of_le (by linarith) (hm m))
      refine ⟨mheTetReadout t₀ z, (hClosedHom_iff hα0 _).mpr fun m => ?_, hEq_z.symm⟩
      rw [← hEmb_eval_vt0, ← hEq_z]
      exact hm m

  have hOpenHom_W_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α ↔
        ∀ m : Fin 4, (1 - α) / 4 < z (v_t0 m) := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩ m
      rw [hEmb_eval_vt0]
      exact (hOpenHom_iff hα0 u).mp hu m
    · intro hm
      have hEq_z := hW_in_tet0 z hz (fun m => lt_trans (by linarith) (hm m))
      refine ⟨mheTetReadout t₀ z, (hOpenHom_iff hα0 _).mpr fun m => ?_, hEq_z.symm⟩
      rw [← hEmb_eval_vt0, ← hEq_z]
      exact hm m

  
  have hEngine1 :
      (∀ pat ∈ wtShell12Pattern,
        let P0 := wtHomTetVert (if pat.2.2.2.2.1 then r₂ else r₃) pat.1
        let P1 := wtHomTetVert (if pat.2.2.2.2.2.1 then r₂ else r₃) pat.2.1
        let P2 := wtHomTetVert (if pat.2.2.2.2.2.2.1 then r₂ else r₃) pat.2.2.1
        let P3 := wtHomTetVert (if pat.2.2.2.2.2.2.2 then r₂ else r₃) pat.2.2.2.1
        0 < det3Vec (P1 - P0) (P2 - P0) (P3 - P0)) ∧
      (∀ u ∈ wtClosedHomTet r₃ \ wtOpenHomTet r₂,
        ∃ pat ∈ wtShell12Pattern, ∃ lam : Fin 4 → ℝ,
          (∀ k : Fin 4, 0 ≤ lam k) ∧
          (∑ k : Fin 4, lam k) = 1 ∧
          let P0 := wtHomTetVert (if pat.2.2.2.2.1 then r₂ else r₃) pat.1
          let P1 := wtHomTetVert (if pat.2.2.2.2.2.1 then r₂ else r₃) pat.2.1
          let P2 := wtHomTetVert (if pat.2.2.2.2.2.2.1 then r₂ else r₃) pat.2.2.1
          let P3 := wtHomTetVert (if pat.2.2.2.2.2.2.2 then r₂ else r₃) pat.2.2.2.1
          lam 0 • P0 + lam 1 • P1 + lam 2 • P2 + lam 3 • P3 = u) ∧
      (∀ (P0 P1 P2 P3 y0 y1 y2 y3 : R3),
        let Q : R3 → R3 := fun y =>
          (1 - y 0 - y 1 - y 2) • P0 + y 0 • P1 + y 1 • P2 + y 2 • P3
        det3Vec (Q y1 - Q y0) (Q y2 - Q y0) (Q y3 - Q y0) =
          det3Vec (P1 - P0) (P2 - P0) (P3 - P0) *
            det3Vec (y1 - y0) (y2 - y0) (y3 - y0)) := by
    have hdiff_pos : 0 < r₃ - r₂ := sub_pos.mpr hr2_lt_r3
    refine ⟨?_, ?_, ?_⟩
    · have hd1 : 0 < (1 / 4 : ℝ) * r₃ ^ 2 * (r₃ - r₂) := by positivity
      have hd2 : 0 < (1 / 4 : ℝ) * r₂ * r₃ * (r₃ - r₂) := by positivity
      have hd3 : 0 < (1 / 4 : ℝ) * r₂ ^ 2 * (r₃ - r₂) := by positivity
      intro pat hpat
      simp only [wtShell12Pattern, List.mem_cons, List.not_mem_nil, or_false] at hpat
      rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · convert hd1 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd2 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd3 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd1 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd2 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd3 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd1 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd2 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd3 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd1 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd2 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · convert hd3 using 1; simp [wtHomTetVert, wtBary3, BraidClosure.mkR3, det3Vec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rintro u ⟨hu_r3, hu_not_r2⟩
      have hge_r3 : ∀ m : Fin 4, (1 - r₃) / 4 ≤ mheTetFaceCoord m u :=
        (hClosedHom_iff hr3_pos u).mp hu_r3
      have hnot_all_r2 : ¬ ∀ m : Fin 4, (1 - r₂) / 4 < mheTetFaceCoord m u :=
        fun hall => hu_not_r2 ((hOpenHom_iff hr2_pos u).mpr hall)
      push_neg at hnot_all_r2
      obtain ⟨m_star, hm_star⟩ := hnot_all_r2
      let μ : ℝ := min (min (mheTetFaceCoord 0 u) (mheTetFaceCoord 1 u))
                       (min (mheTetFaceCoord 2 u) (mheTetFaceCoord 3 u))
      have hμ_le : ∀ m : Fin 4, μ ≤ mheTetFaceCoord m u := by
        intro m; fin_cases m
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hμ_lo : (1 - r₃) / 4 ≤ μ :=
        le_min (le_min (hge_r3 0) (hge_r3 1)) (le_min (hge_r3 2) (hge_r3 3))
      have hμ_hi : μ ≤ (1 - r₂) / 4 := le_trans (hμ_le m_star) hm_star
      have hex_j0 : ∃ j₀ : Fin 4, mheTetFaceCoord j₀ u = μ := by
        dsimp only [μ]
        rcases min_choice (min (mheTetFaceCoord 0 u) (mheTetFaceCoord 1 u))
                          (min (mheTetFaceCoord 2 u) (mheTetFaceCoord 3 u)) with h01 | h23
        · rw [h01]
          rcases min_choice (mheTetFaceCoord 0 u) (mheTetFaceCoord 1 u) with h0 | h1
          · exact ⟨0, h0.symm⟩
          · exact ⟨1, h1.symm⟩
        · rw [h23]
          rcases min_choice (mheTetFaceCoord 2 u) (mheTetFaceCoord 3 u) with h2 | h3
          · exact ⟨2, h2.symm⟩
          · exact ⟨3, h3.symm⟩
      obtain ⟨j₀, hj₀⟩ := hex_j0
      let d : Fin 4 → ℝ := fun k => mheTetFaceCoord k u - μ
      have hd_nn : ∀ k : Fin 4, 0 ≤ d k := fun k => sub_nonneg.mpr (hμ_le k)
      have hd_j0 : d j₀ = 0 := by simp [d, hj₀]
      have hd_sum : d 0 + d 1 + d 2 + d 3 = 1 - 4 * μ := by
        change (1 - u 0 - u 1 - u 2 - μ) + (u 0 - μ) + (u 1 - μ) + (u 2 - μ) = 1 - 4 * μ
        ring
      let P : Fin 5 → ℝ := ![0, d 0, d 0 + d 1, d 0 + d 1 + d 2, d 0 + d 1 + d 2 + d 3]
      let r : ℝ := P 4
      have hr_eq : r = 1 - 4 * μ := by change d 0 + d 1 + d 2 + d 3 = 1 - 4 * μ; exact hd_sum
      have hr_lo : r₂ ≤ r := by linarith
      have hr_hi : r ≤ r₃ := by linarith
      have hP_step : ∀ k : Fin 4, P k.succ - P k.castSucc = d k := by
        intro k; fin_cases k <;> (dsimp [P]; ring)
      have hP_le : ∀ k : Fin 4, P k.castSucc ≤ P k.succ :=
        fun k => by linarith [hP_step k, hd_nn k]
      have hP_bounds : ∀ m : Fin 5, 0 ≤ P m ∧ P m ≤ r := by
        intro m; fin_cases m <;>
          (dsimp [P, r]; constructor <;> linarith [hd_nn 0, hd_nn 1, hd_nn 2, hd_nn 3])
      let C : ℝ := r₃ * (r - r₂) / (r₃ - r₂)
      have hC_nn : 0 ≤ C :=
        div_nonneg (mul_nonneg (le_of_lt hr3_pos) (by linarith)) (le_of_lt hdiff_pos)
      have hr_sub_C : r - C = r₂ * (r₃ - r) / (r₃ - r₂) := by
        dsimp [C]; field_simp [ne_of_gt hdiff_pos]; ring
      have hC_le_r : C ≤ r := by
        have hnn : 0 ≤ r - C := by
          rw [hr_sub_C]
          exact div_nonneg (mul_nonneg (le_of_lt hr2_pos) (by linarith)) (le_of_lt hdiff_pos)
        linarith
      let clamp : ℝ → ℝ → ℝ → ℝ := fun a b x => min b (max a x)
      have hclamp_mono : ∀ a b x y : ℝ, x ≤ y → clamp a b x ≤ clamp a b y :=
        fun a b x y hxy => min_le_min_left b (max_le_max_left a hxy)
      have hclamp_le_lo : ∀ a b x : ℝ, a ≤ b → x ≤ a → clamp a b x = a :=
        fun a b x hab hxa => by dsimp [clamp]; rw [max_eq_left hxa, min_eq_right hab]
      have hclamp_ge_hi : ∀ a b x : ℝ, a ≤ b → b ≤ x → clamp a b x = b :=
        fun a b x hab hbx => by dsimp [clamp]; rw [max_eq_right (le_trans hab hbx), min_eq_left hbx]
      have hclamp_sum : ∀ x : ℝ, 0 ≤ x → x ≤ r → clamp 0 C x + clamp C r x = C + x := by
        intro x hx0 hxr
        dsimp [clamp]
        rw [max_eq_right hx0, min_eq_right (max_le hC_le_r hxr), min_add_max]
      let α_w : Fin 4 → ℝ := fun k => (clamp 0 C (P k.succ) - clamp 0 C (P k.castSucc)) / r₃
      let β_w : Fin 4 → ℝ := fun k => (clamp C r (P k.succ) - clamp C r (P k.castSucc)) / r₂
      have hα_nn : ∀ k : Fin 4, 0 ≤ α_w k :=
        fun k => div_nonneg (sub_nonneg.mpr (hclamp_mono 0 C _ _ (hP_le k))) (le_of_lt hr3_pos)
      have hβ_nn : ∀ k : Fin 4, 0 ≤ β_w k :=
        fun k => div_nonneg (sub_nonneg.mpr (hclamp_mono C r _ _ (hP_le k))) (le_of_lt hr2_pos)
      have hα_sum : α_w 0 + α_w 1 + α_w 2 + α_w 3 = (r - r₂) / (r₃ - r₂) := by
        have h0 : clamp 0 C (P 0) = 0 := hclamp_le_lo 0 C (P 0) hC_nn (by simp [P])
        have h4 : clamp 0 C (P 4) = C := hclamp_ge_hi 0 C (P 4) hC_nn hC_le_r
        have htel : α_w 0 + α_w 1 + α_w 2 + α_w 3 = (clamp 0 C (P 4) - clamp 0 C (P 0)) / r₃ := by
          dsimp [α_w]
          change ((clamp 0 C (P 1) - clamp 0 C (P 0)) / r₃ +
                  (clamp 0 C (P 2) - clamp 0 C (P 1)) / r₃ +
                  (clamp 0 C (P 3) - clamp 0 C (P 2)) / r₃ +
                  (clamp 0 C (P 4) - clamp 0 C (P 3)) / r₃) = _
          ring
        rw [htel, h0, h4, sub_zero]
        dsimp [C]
        field_simp [ne_of_gt hr3_pos, ne_of_gt hdiff_pos]
      have hβ_sum : β_w 0 + β_w 1 + β_w 2 + β_w 3 = (r₃ - r) / (r₃ - r₂) := by
        have h0 : clamp C r (P 0) = C := hclamp_le_lo C r (P 0) hC_le_r (by simpa [P] using hC_nn)
        have h4 : clamp C r (P 4) = r := hclamp_ge_hi C r (P 4) hC_le_r (le_refl r)
        have htel : β_w 0 + β_w 1 + β_w 2 + β_w 3 = (clamp C r (P 4) - clamp C r (P 0)) / r₂ := by
          dsimp [β_w]
          change ((clamp C r (P 1) - clamp C r (P 0)) / r₂ +
                  (clamp C r (P 2) - clamp C r (P 1)) / r₂ +
                  (clamp C r (P 3) - clamp C r (P 2)) / r₂ +
                  (clamp C r (P 4) - clamp C r (P 3)) / r₂) = _
          ring
        rw [htel, h0, h4, hr_sub_C]
        field_simp [ne_of_gt hr2_pos, ne_of_gt hdiff_pos]
      have hαβ_sum : (α_w 0 + α_w 1 + α_w 2 + α_w 3) + (β_w 0 + β_w 1 + β_w 2 + β_w 3) = 1 := by
        rw [hα_sum, hβ_sum]; field_simp [ne_of_gt hdiff_pos]; ring
      have hcomb_k : ∀ k : Fin 4, r₃ * α_w k + r₂ * β_w k = d k := by
        intro k
        have hm3 : r₃ * α_w k = clamp 0 C (P k.succ) - clamp 0 C (P k.castSucc) :=
          mul_div_cancel₀ _ (ne_of_gt hr3_pos)
        have hm2 : r₂ * β_w k = clamp C r (P k.succ) - clamp C r (P k.castSucc) :=
          mul_div_cancel₀ _ (ne_of_gt hr2_pos)
        have hs1 := hclamp_sum (P k.succ) (hP_bounds k.succ).1 (hP_bounds k.succ).2
        have hs0 := hclamp_sum (P k.castSucc) (hP_bounds k.castSucc).1 (hP_bounds k.castSucc).2
        linarith [hP_step k]
      have hRecon8 :
          (α_w 0 • wtHomTetVert r₃ 0 + α_w 1 • wtHomTetVert r₃ 1 +
           α_w 2 • wtHomTetVert r₃ 2 + α_w 3 • wtHomTetVert r₃ 3) +
          (β_w 0 • wtHomTetVert r₂ 0 + β_w 1 • wtHomTetVert r₂ 1 +
           β_w 2 • wtHomTetVert r₂ 2 + β_w 3 • wtHomTetVert r₂ 3) = u := by
        have hc0 : r₃ * α_w 0 + r₂ * β_w 0 = (1 - u.ofLp 0 - u.ofLp 1 - u.ofLp 2) - μ := hcomb_k 0
        have hc1 : r₃ * α_w 1 + r₂ * β_w 1 = u.ofLp 0 - μ := hcomb_k 1
        have hc2 : r₃ * α_w 2 + r₂ * β_w 2 = u.ofLp 1 - μ := hcomb_k 2
        have hc3 : r₃ * α_w 3 + r₂ * β_w 3 = u.ofLp 2 - μ := hcomb_k 3
        ext c
        fin_cases c
        · simp only [wtHomTetVert, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          dsimp
          calc α_w 0 * ((1 - r₃) * (1 / 4) + r₃ * 0) + α_w 1 * ((1 - r₃) * (1 / 4) + r₃ * 1) +
                 α_w 2 * ((1 - r₃) * (1 / 4) + r₃ * 0) + α_w 3 * ((1 - r₃) * (1 / 4) + r₃ * 0) +
                 (β_w 0 * ((1 - r₂) * (1 / 4) + r₂ * 0) + β_w 1 * ((1 - r₂) * (1 / 4) + r₂ * 1) +
                  β_w 2 * ((1 - r₂) * (1 / 4) + r₂ * 0) + β_w 3 * ((1 - r₂) * (1 / 4) + r₂ * 0))
              = (1 / 4) * ((α_w 0 + α_w 1 + α_w 2 + α_w 3) + (β_w 0 + β_w 1 + β_w 2 + β_w 3)) -
                (1 / 4) * ((r₃ * α_w 0 + r₂ * β_w 0) + (r₃ * α_w 1 + r₂ * β_w 1) +
                           (r₃ * α_w 2 + r₂ * β_w 2) + (r₃ * α_w 3 + r₂ * β_w 3)) +
                (r₃ * α_w 1 + r₂ * β_w 1) := by ring
            _ = u 0 := by rw [hαβ_sum, hc0, hc1, hc2, hc3]; change _ = (u.ofLp 0); ring
        · simp only [wtHomTetVert, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          dsimp
          calc α_w 0 * ((1 - r₃) * (1 / 4) + r₃ * 0) + α_w 1 * ((1 - r₃) * (1 / 4) + r₃ * 0) +
                 α_w 2 * ((1 - r₃) * (1 / 4) + r₃ * 1) + α_w 3 * ((1 - r₃) * (1 / 4) + r₃ * 0) +
                 (β_w 0 * ((1 - r₂) * (1 / 4) + r₂ * 0) + β_w 1 * ((1 - r₂) * (1 / 4) + r₂ * 0) +
                  β_w 2 * ((1 - r₂) * (1 / 4) + r₂ * 1) + β_w 3 * ((1 - r₂) * (1 / 4) + r₂ * 0))
              = (1 / 4) * ((α_w 0 + α_w 1 + α_w 2 + α_w 3) + (β_w 0 + β_w 1 + β_w 2 + β_w 3)) -
                (1 / 4) * ((r₃ * α_w 0 + r₂ * β_w 0) + (r₃ * α_w 1 + r₂ * β_w 1) +
                           (r₃ * α_w 2 + r₂ * β_w 2) + (r₃ * α_w 3 + r₂ * β_w 3)) +
                (r₃ * α_w 2 + r₂ * β_w 2) := by ring
            _ = u 1 := by rw [hαβ_sum, hc0, hc1, hc2, hc3]; change _ = (u.ofLp 1); ring
        · simp only [wtHomTetVert, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          dsimp
          calc α_w 0 * ((1 - r₃) * (1 / 4) + r₃ * 0) + α_w 1 * ((1 - r₃) * (1 / 4) + r₃ * 0) +
                 α_w 2 * ((1 - r₃) * (1 / 4) + r₃ * 0) + α_w 3 * ((1 - r₃) * (1 / 4) + r₃ * 1) +
                 (β_w 0 * ((1 - r₂) * (1 / 4) + r₂ * 0) + β_w 1 * ((1 - r₂) * (1 / 4) + r₂ * 0) +
                  β_w 2 * ((1 - r₂) * (1 / 4) + r₂ * 0) + β_w 3 * ((1 - r₂) * (1 / 4) + r₂ * 1))
              = (1 / 4) * ((α_w 0 + α_w 1 + α_w 2 + α_w 3) + (β_w 0 + β_w 1 + β_w 2 + β_w 3)) -
                (1 / 4) * ((r₃ * α_w 0 + r₂ * β_w 0) + (r₃ * α_w 1 + r₂ * β_w 1) +
                           (r₃ * α_w 2 + r₂ * β_w 2) + (r₃ * α_w 3 + r₂ * β_w 3)) +
                (r₃ * α_w 3 + r₂ * β_w 3) := by ring
            _ = u 2 := by rw [hαβ_sum, hc0, hc1, hc2, hc3]; change _ = (u.ofLp 2); ring
      have hα_zero_ge : ∀ k : Fin 4, C ≤ P k.castSucc → α_w k = 0 := by
        intro k hge
        dsimp [α_w]
        rw [hclamp_ge_hi 0 C (P k.castSucc) hC_nn hge,
            hclamp_ge_hi 0 C (P k.succ) hC_nn (le_trans hge (hP_le k)), sub_self, zero_div]
      have hβ_zero_le : ∀ k : Fin 4, P k.succ ≤ C → β_w k = 0 := by
        intro k hle
        dsimp [β_w]
        rw [hclamp_le_lo C r (P k.succ) hC_le_r hle,
            hclamp_le_lo C r (P k.castSucc) hC_le_r (le_trans (hP_le k) hle), sub_self, zero_div]
      have hPj0_eq : P j₀.succ = P j₀.castSucc := by linarith [hP_step j₀, hd_j0]
      have hα_j0 : α_w j₀ = 0 := by dsimp [α_w]; rw [hPj0_eq, sub_self, zero_div]
      have hβ_j0 : β_w j₀ = 0 := by dsimp [β_w]; rw [hPj0_eq, sub_self, zero_div]
      have hP12 : P 1 ≤ P 2 := hP_le 1
      have hP23 : P 2 ≤ P 3 := hP_le 2
      fin_cases j₀ <;> dsimp at hα_j0 hβ_j0 hPj0_eq
      · by_cases hC2 : C ≤ P 2
        · have hz1 : α_w 2 = 0 := hα_zero_ge 2 hC2
          have hz2 : α_w 3 = 0 := hα_zero_ge 3 (le_trans hC2 hP23)
          refine ⟨(1, 1, 3, 2, false, true, true, true), by decide, ![α_w 1, β_w 1, β_w 3, β_w 2],
            fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
          · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
          · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
        · push_neg at hC2
          by_cases hC3 : C ≤ P 3
          · have hz1 : β_w 1 = 0 := hβ_zero_le 1 (le_of_lt hC2)
            have hz2 : α_w 3 = 0 := hα_zero_ge 3 hC3
            refine ⟨(1, 2, 2, 3, false, false, true, true), by decide, ![α_w 1, α_w 2, β_w 2, β_w 3],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
          · push_neg at hC3
            have hz1 : β_w 1 = 0 := hβ_zero_le 1 (le_trans hP23 (le_of_lt hC3))
            have hz2 : β_w 2 = 0 := hβ_zero_le 2 (le_of_lt hC3)
            refine ⟨(1, 2, 3, 3, false, false, true, false), by decide, ![α_w 1, α_w 2, β_w 3, α_w 3],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
      · have hP2_eq : P 2 = P 1 := hPj0_eq
        by_cases hC1 : C ≤ P 1
        · have hz1 : α_w 2 = 0 := hα_zero_ge 2 (show C ≤ P 2 by linarith)
          have hz2 : α_w 3 = 0 := hα_zero_ge 3 (show C ≤ P 3 by linarith)
          refine ⟨(0, 0, 2, 3, false, true, true, true), by decide, ![α_w 0, β_w 0, β_w 2, β_w 3],
            fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
          · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
          · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
        · push_neg at hC1
          by_cases hC3 : C ≤ P 3
          · have hz1 : β_w 0 = 0 := hβ_zero_le 0 (le_of_lt hC1)
            have hz2 : α_w 3 = 0 := hα_zero_ge 3 hC3
            refine ⟨(0, 2, 3, 2, false, false, true, true), by decide, ![α_w 0, α_w 2, β_w 3, β_w 2],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
          · push_neg at hC3
            have hz1 : β_w 0 = 0 := hβ_zero_le 0 (le_of_lt hC1)
            have hz2 : β_w 2 = 0 := hβ_zero_le 2 (le_of_lt hC3)
            refine ⟨(0, 2, 3, 3, false, false, false, true), by decide, ![α_w 0, α_w 2, α_w 3, β_w 3],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]
      · have hP3_eq : P 3 = P 2 := hPj0_eq
        by_cases hC1 : C ≤ P 1
        · have hz1 : α_w 1 = 0 := hα_zero_ge 1 hC1
          have hz2 : α_w 3 = 0 := hα_zero_ge 3 (show C ≤ P 3 by linarith)
          refine ⟨(0, 0, 3, 1, false, true, true, true), by decide, ![α_w 0, β_w 0, β_w 3, β_w 1],
            fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
          · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
          · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
        · push_neg at hC1
          by_cases hC2 : C ≤ P 2
          · have hz1 : β_w 0 = 0 := hβ_zero_le 0 (le_of_lt hC1)
            have hz2 : α_w 3 = 0 := hα_zero_ge 3 (show C ≤ P 3 by linarith)
            refine ⟨(0, 1, 1, 3, false, false, true, true), by decide, ![α_w 0, α_w 1, β_w 1, β_w 3],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
          · push_neg at hC2
            have hz1 : β_w 0 = 0 := hβ_zero_le 0 (le_of_lt hC1)
            have hz2 : β_w 1 = 0 := hβ_zero_le 1 (le_of_lt hC2)
            refine ⟨(0, 1, 3, 3, false, false, true, false), by decide, ![α_w 0, α_w 1, β_w 3, α_w 3],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
      · by_cases hC1 : C ≤ P 1
        · have hz1 : α_w 1 = 0 := hα_zero_ge 1 hC1
          have hz2 : α_w 2 = 0 := hα_zero_ge 2 (le_trans hC1 hP12)
          refine ⟨(0, 0, 1, 2, false, true, true, true), by decide, ![α_w 0, β_w 0, β_w 1, β_w 2],
            fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
          · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
          · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
        · push_neg at hC1
          by_cases hC2 : C ≤ P 2
          · have hz1 : β_w 0 = 0 := hβ_zero_le 0 (le_of_lt hC1)
            have hz2 : α_w 2 = 0 := hα_zero_ge 2 hC2
            refine ⟨(0, 1, 2, 1, false, false, true, true), by decide, ![α_w 0, α_w 1, β_w 2, β_w 1],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]; try abel
          · push_neg at hC2
            have hz1 : β_w 0 = 0 := hβ_zero_le 0 (le_of_lt hC1)
            have hz2 : β_w 1 = 0 := hβ_zero_le 1 (le_of_lt hC2)
            refine ⟨(0, 1, 2, 2, false, false, false, true), by decide, ![α_w 0, α_w 1, α_w 2, β_w 2],
              fun k => by fin_cases k <;> simp [hα_nn, hβ_nn], ?_, ?_⟩
            · rw [Fin.sum_univ_four]; simp; linarith [hαβ_sum, hα_j0, hβ_j0, hz1, hz2]
            · rw [← hRecon8]; simp [hα_j0, hβ_j0, hz1, hz2]
    · intro P0 P1 P2 P3 y0 y1 y2 y3
      have hLin : ∀ (U V W : R3) (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ),
          det3Vec (a1 • U + b1 • V + c1 • W)
                  (a2 • U + b2 • V + c2 • W)
                  (a3 • U + b3 • V + c3 • W) =
            det3Vec U V W *
              (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) := by
        intro U V W a1 b1 c1 a2 b2 c2 a3 b3 c3
        simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      dsimp only
      have hQdiff : ∀ y : R3,
          ((1 - y 0 - y 1 - y 2) • P0 + y 0 • P1 + y 1 • P2 + y 2 • P3) -
          ((1 - y0 0 - y0 1 - y0 2) • P0 + y0 0 • P1 + y0 1 • P2 + y0 2 • P3) =
            (y 0 - y0 0) • (P1 - P0) + (y 1 - y0 1) • (P2 - P0) + (y 2 - y0 2) • (P3 - P0) := by
        intro y; ext i; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hQdiff y1, hQdiff y2, hQdiff y3, hLin]
      simp only [det3Vec, PiLp.sub_apply]

  obtain ⟨hShell_det, hShell_cov, hDet_mul⟩ := hEngine1

  
  let pos_keep : Fin K_keep.n → R3 :=
    fun v => mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single v 1)))
  let Z : Fin K_keep.n → (Fin W₁₁.n → ℝ) :=
    fun v => ι₂_ext (ι_keep (Pi.single v 1))

  have hKeep_in_W : ∀ w ∈ K_keep.carrier, ι₂_ext (ι_keep w) ∈ W₁₁.carrier :=
    fun w hw => hM2_sub_W ⟨ι_keep w, hSub_keep_M2 ⟨w, hw, rfl⟩, rfl⟩

  have hInj_ιW : Set.InjOn (fun w => ι₂_ext (ι_keep w)) K_keep.carrier :=
    fun w₁ hw₁ w₂ hw₂ hEq =>
      hInj_ιkeep hw₁ hw₂
        (hInj_ι2 (hSub_keep_M2 ⟨w₁, hw₁, rfl⟩) (hSub_keep_M2 ⟨w₂, hw₂, rfl⟩) hEq)

  have hSingle_simp : ∀ {n : ℕ} {s : Finset (Fin n)} (u : Fin n),
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hus
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = u <;> simp [h]
    · simp [Fintype.sum_pi_single']
    · have hne : i ≠ u := fun h => hi (h ▸ hus)
      simp [hne]

  have hSingle_keep : ∀ v : Fin K_keep.n, Pi.single v (1 : ℝ) ∈ K_keep.carrier := by
    intro v
    obtain ⟨q, hq, hv⟩ := hKeep_vcov v
    exact ⟨q, hq, hSingle_simp v hv⟩

  have hιW_exp : ∀ w : Fin K_keep.n → ℝ,
      ι₂_ext (ι_keep w) = ∑ u : Fin K_keep.n, w u • Z u := by
    intro w
    have hw : w = ∑ u : Fin K_keep.n, w u • Pi.single u (1 : ℝ) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, map_smul]

  have hSub_α : ∀ q ∈ K_keep.tets,
      ((ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q))) ∩
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid)).Nonempty →
      ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ⊆
        zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap := by
    intro q hq ⟨_, ⟨⟨_, ⟨w₀, hw₀_simp, rfl⟩, rfl⟩, hz₀_cl⟩⟩
    have hDist_q1 : ∀ w' ∈ zhSimplexCarrier K_keep.n (zhTetFinset q),
        ‖ι₂_ext (ι_keep w') - Z q.1‖ ≤ (α_gap - r_mid) / 16 := by
      intro w' hw'
      have hdiff : ι₂_ext (ι_keep w') - Z q.1 =
          ∑ u : Fin K_keep.n, w' u • (Z u - Z q.1) := by
        rw [hιW_exp w']
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw'.2.1, one_smul]
      rw [hdiff]
      calc ‖∑ u : Fin K_keep.n, w' u • (Z u - Z q.1)‖
          ≤ ∑ u : Fin K_keep.n, ‖w' u • (Z u - Z q.1)‖ := norm_sum_le _ _
        _ = ∑ u : Fin K_keep.n, w' u * ‖Z u - Z q.1‖ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw'.1 u)]
        _ ≤ ∑ u : Fin K_keep.n, w' u * ((α_gap - r_mid) / 16) := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hwu : w' u = 0
              · simp [hwu]
              · have huq : u ∈ zhTetFinset q := by
                  by_contra hn; exact hwu (hw'.2.2 u hn)
                exact mul_le_mul_of_nonneg_left
                  (le_of_lt (hKeep_mesh_W q hq u huq q.1 (by simp [zhTetFinset]))) (hw'.1 u)
        _ = (∑ u : Fin K_keep.n, w' u) * ((α_gap - r_mid) / 16) := (Finset.sum_mul _ _ _).symm
        _ = (α_gap - r_mid) / 16 := by rw [hw'.2.1, one_mul]
    have hz₀_W : ι₂_ext (ι_keep w₀) ∈ W₁₁.carrier := hKeep_in_W w₀ ⟨q, hq, hw₀_simp⟩
    have hge_z0 : ∀ m : Fin 4, (1 - r_mid) / 4 ≤ (ι₂_ext (ι_keep w₀)) (v_t0 m) :=
      (hClosedHom_W_iff hrmid_pos hrmid_lt_1 _ hz₀_W).mp hz₀_cl
    rintro _ ⟨_, ⟨w, hw_simp, rfl⟩, rfl⟩
    have hz_W : ι₂_ext (ι_keep w) ∈ W₁₁.carrier := hKeep_in_W w ⟨q, hq, hw_simp⟩
    refine (hOpenHom_W_iff hα_pos hα_lt_1 _ hz_W).mpr fun m => ?_
    have hd_w := hDist_q1 w hw_simp
    have hd_w0 := hDist_q1 w₀ hw₀_simp
    have hd_tot : ‖ι₂_ext (ι_keep w) - ι₂_ext (ι_keep w₀)‖ ≤ (α_gap - r_mid) / 8 := by
      have heq_sub : ι₂_ext (ι_keep w) - ι₂_ext (ι_keep w₀) =
          (ι₂_ext (ι_keep w) - Z q.1) - (ι₂_ext (ι_keep w₀) - Z q.1) := by abel
      have htri := norm_sub_le (ι₂_ext (ι_keep w) - Z q.1) (ι₂_ext (ι_keep w₀) - Z q.1)
      rw [← heq_sub] at htri
      linarith
    have hcoord : |(ι₂_ext (ι_keep w)) (v_t0 m) - (ι₂_ext (ι_keep w₀)) (v_t0 m)| ≤
        (α_gap - r_mid) / 8 := by
      refine le_trans ?_ hd_tot
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (ι₂_ext (ι_keep w) - ι₂_ext (ι_keep w₀)) (v_t0 m)
    linarith [(abs_le.mp hcoord).1, hge_z0 m]

  let V_mid : Finset (Fin K_keep.n) :=
    @Finset.filter _ (fun v => Z v ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid)
      (Classical.decPred _) Finset.univ

  have hVmid_iff : ∀ v : Fin K_keep.n,
      v ∈ V_mid ↔ Z v ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid := by
    intro v
    simpa [V_mid] using
      (@Finset.mem_filter _ (fun v => Z v ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid)
        (Classical.decPred _) Finset.univ v)

  have hPos_Vmid : ∀ v ∈ V_mid,
      pos_keep v ∈ wtBdryHomTet r_mid ∧
      Z v = zhStdTetEmbed W₁₁.n t₀ (pos_keep v) := by
    intro v hv
    rcases (hVmid_iff v).mp hv with ⟨u, hu_bdry, hEq⟩
    have hpos_eq : pos_keep v = u := by
      change mheTetReadout t₀ (Z v) = u
      rw [← hEq, hRead_emb]
    exact ⟨hpos_eq ▸ hu_bdry, hpos_eq ▸ hEq.symm⟩

  have hInj_pos_Vmid : Set.InjOn pos_keep (V_mid : Set (Fin K_keep.n)) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    have hZ_eq : Z v₁ = Z v₂ := by
      rw [(hPos_Vmid v₁ hv₁).2, (hPos_Vmid v₂ hv₂).2, hEq]
    have hSingle_eq := hInj_ιW (hSingle_keep v₁) (hSingle_keep v₂) hZ_eq
    by_contra hne
    have hev := congrArg (fun f : Fin K_keep.n → ℝ => f v₁) hSingle_eq
    simp [Pi.single_apply, hne] at hev

  have hNot_all_ge : ∀ q ∈ K_keep.tets,
      ¬ (∀ m : Fin 4, ∀ u ∈ zhTetFinset q, (1 - r_mid) / 4 ≤ Z u (v_t0 m)) := by
    intro q hq hall
    refine hKeep_not_sub_rmid q hq ?_
    rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
    have hz'_W : ι₂_ext (ι_keep w') ∈ W₁₁.carrier := hKeep_in_W w' ⟨q, hq, hw'⟩
    refine (hClosedHom_W_iff hrmid_pos hrmid_lt_1 _ hz'_W).mpr fun m => ?_
    have hval : (ι₂_ext (ι_keep w')) (v_t0 m) =
        ∑ u : Fin K_keep.n, w' u * Z u (v_t0 m) := by
      rw [hιW_exp w']
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hval]
    calc (1 - r_mid) / 4
        = (∑ u : Fin K_keep.n, w' u) * ((1 - r_mid) / 4) := by rw [hw'.2.1, one_mul]
      _ = ∑ u : Fin K_keep.n, w' u * ((1 - r_mid) / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ u : Fin K_keep.n, w' u * Z u (v_t0 m) := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases hwu : w' u = 0
            · simp [hwu]
            · have huq : u ∈ zhTetFinset q := by
                by_contra hn; exact hwu (hw'.2.2 u hn)
              exact mul_le_mul_of_nonneg_left (hall m u huq) (hw'.1 u)

  have hSat_Vmid : ∀ w ∈ K_keep.carrier,
      ι₂_ext (ι_keep w) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid →
      ∀ v : Fin K_keep.n, 0 < w v → v ∈ V_mid := by
    rintro w ⟨q, hq, hwq⟩ hz_cl v hv_pos
    have hv_q : v ∈ zhTetFinset q := by
      by_contra hn; linarith [hwq.2.2 v hn]
    have hz_W : ι₂_ext (ι_keep w) ∈ W₁₁.carrier := hKeep_in_W w ⟨q, hq, hwq⟩
    have hZv_W : Z v ∈ W₁₁.carrier := hKeep_in_W _ (hSingle_keep v)
    have hge_w := (hClosedHom_W_iff hrmid_pos hrmid_lt_1 _ hz_W).mp hz_cl
    have hZv_ge : ∀ m : Fin 4, (1 - r_mid) / 4 ≤ Z v (v_t0 m) := by
      intro m
      rcases hKeep_rmid_planes q hq m with hle_all | hge_all
      · by_contra hlt_v; push_neg at hlt_v
        have hval : (ι₂_ext (ι_keep w)) (v_t0 m) =
            ∑ u : Fin K_keep.n, w u * Z u (v_t0 m) := by
          rw [hιW_exp w]
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hlt_sum : ∑ u : Fin K_keep.n, w u * Z u (v_t0 m) <
            ∑ u : Fin K_keep.n, w u * ((1 - r_mid) / 4) := by
          refine Finset.sum_lt_sum (fun u _ => ?_) ⟨v, Finset.mem_univ v,
            mul_lt_mul_of_pos_left hlt_v hv_pos⟩
          by_cases hwu : w u = 0
          · simp [hwu]
          · have huq : u ∈ zhTetFinset q := by
              by_contra hn; exact hwu (hwq.2.2 u hn)
            exact mul_le_mul_of_nonneg_left (hle_all u huq) (hwq.1 u)
        rw [← Finset.sum_mul, hwq.2.1, one_mul, ← hval] at hlt_sum
        linarith [hge_w m]
      · exact hge_all v hv_q
    rcases (hClosedHom_W_iff hrmid_pos hrmid_lt_1 _ hZv_W).mpr hZv_ge with ⟨u_v, hu_v_cl, hu_v_eq⟩
    have hu_v_not_op : u_v ∉ wtOpenHomTet r_mid := by
      intro hop
      have hgt_all : ∀ m : Fin 4, (1 - r_mid) / 4 < Z v (v_t0 m) :=
        (hOpenHom_W_iff hrmid_pos hrmid_lt_1 _ hZv_W).mp (hu_v_eq ▸ ⟨u_v, hop, rfl⟩)
      refine hNot_all_ge q hq fun m => ?_
      rcases hKeep_rmid_planes q hq m with hle_all | hge_all
      · linarith [hle_all v hv_q, hgt_all m]
      · exact hge_all
    exact (hVmid_iff v).mpr ⟨u_v, ⟨hu_v_cl, hu_v_not_op⟩, hu_v_eq⟩

  have hNotSub_Vmid : ∀ q ∈ K_keep.tets, ¬ (zhTetFinset q ⊆ V_mid) := by
    intro q hq hsub
    refine hNot_all_ge q hq fun m u hu => ?_
    obtain ⟨hu_bdry, hu_eq⟩ := hPos_Vmid u (hsub hu)
    rw [hu_eq, hEmb_eval_vt0]
    exact (hClosedHom_iff hrmid_pos _).mp hu_bdry.1 m

  have hEmb_pos_Vmid : ∀ w : Fin K_keep.n → ℝ,
      (∀ u : Fin K_keep.n, 0 ≤ w u) →
      (∑ u : Fin K_keep.n, w u) = 1 →
      (∀ u : Fin K_keep.n, 0 < w u → u ∈ V_mid) →
      ι₂_ext (ι_keep w) = zhStdTetEmbed W₁₁.n t₀ (∑ u : Fin K_keep.n, w u • pos_keep u) := by
    intro w hw_nn hw_sum hw_Vmid
    rw [hιW_exp w]
    calc ∑ u : Fin K_keep.n, w u • Z u
        = ∑ u : Fin K_keep.n, w u • zhStdTetEmbed W₁₁.n t₀ (pos_keep u) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hwu : w u = 0
            · simp [hwu]
            · have hpos : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hwu)
              rw [(hPos_Vmid u (hw_Vmid u hpos)).2]
      _ = zhStdTetEmbed W₁₁.n t₀ (∑ u : Fin K_keep.n, w u • pos_keep u) :=
            hEmb_comb w pos_keep hw_sum

  have hInj_Vmid_carr : Set.InjOn (fun w : Fin K_keep.n → ℝ => ∑ u : Fin K_keep.n, w u • pos_keep u)
      {w : Fin K_keep.n → ℝ |
        (∃ q ∈ K_keep.tets, w ∈ zhSimplexCarrier K_keep.n (zhTetFinset q)) ∧
        (∀ u : Fin K_keep.n, 0 < w u → u ∈ V_mid)} := by
    rintro w₁ ⟨⟨q₁, hq₁, hw₁⟩, hV₁⟩ w₂ ⟨⟨q₂, hq₂, hw₂⟩, hV₂⟩ hEq
    dsimp only at hEq
    have hι_eq : ι₂_ext (ι_keep w₁) = ι₂_ext (ι_keep w₂) := by
      rw [hEmb_pos_Vmid w₁ hw₁.1 hw₁.2.1 hV₁, hEmb_pos_Vmid w₂ hw₂.1 hw₂.2.1 hV₂, hEq]
    exact hInj_ιW ⟨q₁, hq₁, hw₁⟩ ⟨q₂, hq₂, hw₂⟩ hι_eq

  have hLift_bdry : ∀ u ∈ wtBdryHomTet r_mid,
      ∃ q ∈ K_keep.tets, ∃ w ∈ zhSimplexCarrier K_keep.n (zhTetFinset q),
        (∀ v : Fin K_keep.n, 0 < w v → v ∈ V_mid) ∧
        (∑ v : Fin K_keep.n, w v • pos_keep v) = u := by
    intro u hu_bdry
    have hmem : zhStdTetEmbed W₁₁.n t₀ u ∈ ι₂_ext '' (ι_keep '' K_keep.carrier) :=
      hBdry_in_keep ⟨u, hu_bdry, rfl⟩
    rcases hmem with ⟨_, ⟨w, ⟨q, hq, hwq⟩, rfl⟩, hw_eq⟩
    have hw_Vmid : ∀ v : Fin K_keep.n, 0 < w v → v ∈ V_mid :=
      hSat_Vmid w ⟨q, hq, hwq⟩ (hw_eq ▸ ⟨u, hu_bdry.1, rfl⟩)
    refine ⟨q, hq, w, hwq, hw_Vmid, hInj_tetEmb ?_⟩
    rw [← hEmb_pos_Vmid w hwq.1 hwq.2.1 hw_Vmid, hw_eq]

  
  have hEngine3 :
      ∃ (topTris : Fin 4 → List (Fin K_keep.n × Fin K_keep.n × Fin K_keep.n)),
        Set.InjOn (fun w : Fin K_keep.n → ℝ => ∑ u : Fin K_keep.n, w u • pos_keep u)
          (⋃ i : Fin 4, ⋃ τ ∈ topTris i, zhSimplexCarrier K_keep.n {τ.1, τ.2.1, τ.2.2}) ∧
        (∀ i : Fin 4,
          (∀ τ ∈ topTris i,
            ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)).card = 3 ∧
            ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)) ⊆ V_mid ∧
            ∃ q ∈ K_keep.tets, ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K_keep.n)) ⊆ zhTetFinset q) ∧
          (⋃ τ ∈ topTris i, convexHull ℝ {pos_keep τ.1, pos_keep τ.2.1, pos_keep τ.2.2}) =
            {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4}) ∧
        (∀ (i lo hi : Fin 4), lo ≠ i → hi ≠ i → lo < hi →
          let E_seg := segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)
          let V_edge := @Finset.filter _ (fun v => pos_keep v ∈ E_seg) (Classical.decPred _) V_mid
          (∃ v_lo ∈ V_edge, pos_keep v_lo = wtHomTetVert r_mid lo) ∧
          (∃ v_hi ∈ V_edge, pos_keep v_hi = wtHomTetVert r_mid hi) ∧
          (∀ a ∈ V_edge, ∀ b ∈ V_edge,
            mheTetFaceCoord hi (pos_keep a) < mheTetFaceCoord hi (pos_keep b) →
            (∀ c ∈ V_edge,
              ¬ (mheTetFaceCoord hi (pos_keep a) < mheTetFaceCoord hi (pos_keep c) ∧
                 mheTetFaceCoord hi (pos_keep c) < mheTetFaceCoord hi (pos_keep b))) →
            ∃ τ ∈ topTris i, ({a, b} : Finset (Fin K_keep.n)) ⊆ {τ.1, τ.2.1, τ.2.2})) := by
    let N := K_keep.n
    let tets := K_keep.tets
    let pos_V := pos_keep
    have hClosed_iff : ∀ u : R3, u ∈ wtClosedHomTet r_mid ↔
        ∀ m : Fin 4, (1 - r_mid) / 4 ≤ mheTetFaceCoord m u := hClosedHom_iff hrmid_pos
    have hOpen_iff : ∀ u : R3, u ∈ wtOpenHomTet r_mid ↔
        ∀ m : Fin 4, (1 - r_mid) / 4 < mheTetFaceCoord m u := hOpenHom_iff hrmid_pos
    have hCard4 : ∀ q ∈ tets, (zhTetFinset q).card = 4 := hKeep_card4
    have hVcov : ∀ v ∈ V_mid, ∃ q ∈ tets, v ∈ zhTetFinset q := fun v _ => hKeep_vcov v
    have hNotSub : ∀ q ∈ tets, ¬ (zhTetFinset q ⊆ V_mid) := hNotSub_Vmid
    have hPos_bdry : ∀ v ∈ V_mid, pos_V v ∈ wtBdryHomTet r_mid := fun v hv => (hPos_Vmid v hv).1
    have hInj_carr := hInj_Vmid_carr
    have hrmid_ne : r_mid ≠ 0 := ne_of_gt hrmid_pos

    have hR3_eq_face : ∀ u v : R3,
        (∀ m : Fin 4, mheTetFaceCoord m u = mheTetFaceCoord m v) → u = v := by
      intro u v h; ext j
      refine @hFin3 (fun k => u k = v k) (h 1) (h 2) (h 3) j

    have hFace_sum4 : ∀ u : R3, ∑ m : Fin 4, mheTetFaceCoord m u = 1 := by
      intro u; rw [Fin.sum_univ_four]
      change (1 - u 0 - u 1 - u 2) + u 0 + u 1 + u 2 = 1
      ring

    have hFace_aff2 : ∀ (m : Fin 4) (a b : ℝ) (u v : R3), a + b = 1 →
        mheTetFaceCoord m (a • u + b • v) =
          a * mheTetFaceCoord m u + b * mheTetFaceCoord m v := by
      intro m a b u v hab
      have ha : a = 1 - b := by linarith
      fin_cases m
      · dsimp [mheTetFaceCoord]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha]
        ring
      · dsimp [mheTetFaceCoord]
      · dsimp [mheTetFaceCoord]
      · dsimp [mheTetFaceCoord]

    have hFace_comb : ∀ {k : ℕ} (m : Fin 4) (w : Fin k → ℝ) (p : Fin k → R3),
        (∑ j : Fin k, w j) = 1 →
        mheTetFaceCoord m (∑ j : Fin k, w j • p j) =
          ∑ j : Fin k, w j * mheTetFaceCoord m (p j) := by
      intro k m w p hw
      have hc : ∀ j : Fin 3, (∑ u : Fin k, w u • p u) j = ∑ u : Fin k, w u * (p u j) := by
        intro j; rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
      fin_cases m
      · dsimp [mheTetFaceCoord]
        rw [hc 0, hc 1, hc 2]
        calc 1 - (∑ u, w u * p u 0) - (∑ u, w u * p u 1) - (∑ u, w u * p u 2)
            = (∑ u, w u) - (∑ u, w u * p u 0) - (∑ u, w u * p u 1) - (∑ u, w u * p u 2) := by
                rw [hw]
          _ = ∑ u, (w u - w u * p u 0 - w u * p u 1 - w u * p u 2) := by
                simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          _ = ∑ u, w u * (1 - p u 0 - p u 1 - p u 2) :=
                Finset.sum_congr rfl fun u _ => by ring
      · dsimp [mheTetFaceCoord]; exact hc 0
      · dsimp [mheTetFaceCoord]; exact hc 1
      · dsimp [mheTetFaceCoord]; exact hc 2

    have hHomVert_face : ∀ (j m : Fin 4),
        mheTetFaceCoord m (wtHomTetVert r_mid j) =
          (1 - r_mid) / 4 + (if m = j then r_mid else 0) := by
      intro j m
      fin_cases j <;> fin_cases m <;>
        simp [mheTetFaceCoord, wtHomTetVert, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> ring

    have hConv3_iff : ∀ (P₀ P₁ P₂ u : R3),
        u ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) ↔
          ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
            c₀ • P₀ + c₁ • P₁ + c₂ • P₂ = u := by
      intro P₀ P₁ P₂ u
      constructor
      · intro hu
        let S : Set R3 := {x : R3 | ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
          c₀ + c₁ + c₂ = 1 ∧ c₀ • P₀ + c₁ • P₁ + c₂ • P₂ = x}
        have hSub : ({P₀, P₁, P₂} : Set R3) ⊆ S := by
          rintro x (rfl | rfl | rfl)
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        have hConvS : Convex ℝ S := by
          rintro x ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, rfl⟩
                 y ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂, hds, rfl⟩ a b ha hb hab
          refine ⟨a * c₀ + b * d₀, a * c₁ + b * d₁, a * c₂ + b * d₂,
            by positivity, by positivity, by positivity, by nlinarith, ?_⟩
          ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        exact convexHull_min hSub hConvS hu
      · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, rfl⟩
        have hP0 : P₀ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hP1 : P₁ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hP2 : P₂ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        by_cases hc01 : c₀ = 1
        · have hc10 : c₁ = 0 := by linarith
          have hc20 : c₂ = 0 := by linarith
          simpa [hc01, hc10, hc20] using hP0
        · have hc0_lt : c₀ < 1 := lt_of_le_of_ne (by linarith) hc01
          have h1c0 : 0 < 1 - c₀ := sub_pos.mpr hc0_lt
          let Q : R3 := (c₁ / (1 - c₀)) • P₁ + (c₂ / (1 - c₀)) • P₂
          have hQ : Q ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) :=
            (convex_convexHull ℝ _ ) hP1 hP2
              (div_nonneg hc₁ (le_of_lt h1c0)) (div_nonneg hc₂ (le_of_lt h1c0))
              (by rw [← add_div, div_eq_one_iff_eq (ne_of_gt h1c0)]; linarith)
          have hComb : c₀ • P₀ + (1 - c₀) • Q ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) :=
            (convex_convexHull ℝ _) hP0 hQ hc₀ (le_of_lt h1c0) (by ring)
          have hEq : c₀ • P₀ + (1 - c₀) • Q = c₀ • P₀ + c₁ • P₁ + c₂ • P₂ := by
            ext j
            simp only [Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [ne_of_gt h1c0]
            ring
          rwa [← hEq]

    have hList4_nodup : ∀ q : Fin N × Fin N × Fin N × Fin N,
        (zhTetFinset q).card = 4 → [q.1, q.2.1, q.2.2.1, q.2.2.2].Nodup := by
      intro q hcard
      have hCard3 : ∀ (a b c : Fin N), ({a, b, c} : Finset (Fin N)).card ≤ 3 :=
        fun a b c => le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro hEq
      · have hsub : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
          intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl <;> simp [hEq]
        have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
      · have hsub : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
          intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl <;> simp [hEq]
        have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
      · have hsub : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
          intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl <;> simp [hEq]
        have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
      · have hsub : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
          intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl <;> simp [hEq]
        have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
      · have hsub : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
          intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl <;> simp [hEq]
        have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
      · have hsub : zhTetFinset q ⊆ {q.1, q.2.1, q.2.2.2} := by
          intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl <;> simp [hEq]
        have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega

    let V_face : Fin 4 → Finset (Fin N) := fun i =>
      V_mid.filter (fun v => mheTetFaceCoord i (pos_V v) = (1 - r_mid) / 4)

    let topTris : Fin 4 → List (Fin N × Fin N × Fin N) := fun i =>
      tets.filterMap (fun q =>
        match [q.1, q.2.1, q.2.2.1, q.2.2.2].filter (fun v => decide (v ∈ V_face i)) with
        | [a, b, c] => some (a, b, c)
        | _ => none)

    have hTopTris_props : ∀ (i : Fin 4) (τ : Fin N × Fin N × Fin N), τ ∈ topTris i →
        ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)).card = 3 ∧
        ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) ⊆ V_face i ∧
        ∃ q ∈ tets, ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) ⊆ zhTetFinset q := by
      intro i τ hτ
      rcases List.mem_filterMap.mp hτ with ⟨q, hq, hmatch⟩
      set vs := [q.1, q.2.1, q.2.2.1, q.2.2.2].filter (fun v => decide (v ∈ V_face i)) with hvs_def
      have hnod : vs.Nodup := (hList4_nodup q (hCard4 q hq)).filter _
      have hmem_vs : ∀ x ∈ vs, x ∈ zhTetFinset q ∧ x ∈ V_face i := by
        intro x hx
        rw [hvs_def, List.mem_filter] at hx
        refine ⟨?_, of_decide_eq_true hx.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simpa [zhTetFinset] using hx.1
      rcases hvs_eq : vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
        simp [hvs_eq] at hmatch
      rcases hmatch with rfl
      rw [hvs_eq] at hnod
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnod
      have ha := hmem_vs a (by simp [hvs_eq])
      have hb := hmem_vs b (by simp [hvs_eq])
      have hc := hmem_vs c (by simp [hvs_eq])
      refine ⟨?_, ?_, q, hq, ?_⟩
      · have hEq_tf : ({a, b, c} : Finset (Fin N)) = [a, b, c].toFinset := by
          ext x; simp
        rw [hEq_tf, List.toFinset_card_of_nodup]
        · rfl
        · rw [← hvs_eq]; exact (hList4_nodup q (hCard4 q hq)).filter _
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha.2
        · exact hb.2
        · exact hc.2
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha.1
        · exact hb.1
        · exact hc.1

    have hFacet_cover : ∀ i : Fin 4,
        (⋃ τ ∈ topTris i, convexHull ℝ {pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2}) =
          {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4} := by
      intro i
      let F_i : Set R3 := {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4}
      let U_3 : Set R3 := ⋃ τ ∈ topTris i, convexHull ℝ {pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2}
      change U_3 = F_i
      have hConv_Fi : Convex ℝ F_i := by
        rintro x ⟨hx_cl, hx_i⟩ y ⟨hy_cl, hy_i⟩ a b ha hb hab
        refine ⟨(hClosed_iff _).mpr fun m => ?_, ?_⟩
        · rw [hFace_aff2 m a b x y hab]
          have hxm := (hClosed_iff x).mp hx_cl m
          have hym := (hClosed_iff y).mp hy_cl m
          calc (1 - r_mid) / 4 = (a + b) * ((1 - r_mid) / 4) := by rw [hab, one_mul]
            _ = a * ((1 - r_mid) / 4) + b * ((1 - r_mid) / 4) := by ring
            _ ≤ a * mheTetFaceCoord m x + b * mheTetFaceCoord m y :=
                add_le_add (mul_le_mul_of_nonneg_left hxm ha) (mul_le_mul_of_nonneg_left hym hb)
        · rw [hFace_aff2 i a b x y hab, hx_i, hy_i]
          calc a * ((1 - r_mid) / 4) + b * ((1 - r_mid) / 4)
              = (a + b) * ((1 - r_mid) / 4) := by ring
            _ = (1 - r_mid) / 4 := by rw [hab, one_mul]
      have hSub_U3_Fi : U_3 ⊆ F_i := by
        intro u hu
        rcases Set.mem_iUnion₂.mp hu with ⟨τ, hτ, hu_conv⟩
        obtain ⟨_, hsub_Vf, _⟩ := hTopTris_props i τ hτ
        refine convexHull_min ?_ hConv_Fi hu_conv
        rintro x (rfl | rfl | rfl)
        · have hm := Finset.mem_filter.mp (hsub_Vf (show τ.1 ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) by simp))
          exact ⟨(hPos_bdry τ.1 hm.1).1, hm.2⟩
        · have hm := Finset.mem_filter.mp (hsub_Vf (show τ.2.1 ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) by simp))
          exact ⟨(hPos_bdry τ.2.1 hm.1).1, hm.2⟩
        · have hm := Finset.mem_filter.mp (hsub_Vf (show τ.2.2 ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) by simp))
          exact ⟨(hPos_bdry τ.2.2 hm.1).1, hm.2⟩
      refine Set.Subset.antisymm hSub_U3_Fi ?_
      let degSegs : List (R3 × R3) :=
        tets.filterMap (fun q =>
          match [q.1, q.2.1, q.2.2.1, q.2.2.2].filter (fun v => decide (v ∈ V_face i)) with
          | [a] => some (pos_V a, pos_V a)
          | [a, b] => some (pos_V a, pos_V b)
          | _ => none)
      have hDecomp_Fi : ∀ u' ∈ F_i,
          u' ∈ U_3 ∨ ∃ seg ∈ degSegs, u' ∈ segment ℝ seg.1 seg.2 := by
        rintro u' ⟨hu'_cl, hu'_i⟩
        have hu'_bdry : u' ∈ wtBdryHomTet r_mid := by
          refine ⟨hu'_cl, fun hop => ?_⟩
          have hlt := (hOpen_iff u').mp hop i
          linarith
        obtain ⟨q, hq, w, hw_simp, hw_Vmid, hw_sum⟩ := hLift_bdry u' hu'_bdry
        set vs := [q.1, q.2.1, q.2.2.1, q.2.2.2].filter (fun v => decide (v ∈ V_face i)) with hvs_def
        have hnod : vs.Nodup := (hList4_nodup q (hCard4 q hq)).filter _
        have hw_in_Vf : ∀ v : Fin N, 0 < w v → v ∈ vs := by
          intro v hv_pos
          have hv_Vmid : v ∈ V_mid := hw_Vmid v hv_pos
          have hv_q : v ∈ zhTetFinset q := by
            by_contra hnot; linarith [hw_simp.2.2 v hnot]
          have hv_face : mheTetFaceCoord i (pos_V v) = (1 - r_mid) / 4 := by
            have hge_v : (1 - r_mid) / 4 ≤ mheTetFaceCoord i (pos_V v) :=
              (hClosed_iff (pos_V v)).mp (hPos_bdry v hv_Vmid).1 i
            by_contra hne
            have hgt_v : (1 - r_mid) / 4 < mheTetFaceCoord i (pos_V v) := lt_of_le_of_ne hge_v (Ne.symm hne)
            have hsum_i : mheTetFaceCoord i u' = ∑ u : Fin N, w u * mheTetFaceCoord i (pos_V u) := by
              rw [← hw_sum]; exact hFace_comb i w pos_V hw_simp.2.1
            have hlt_sum : ∑ u : Fin N, w u * ((1 - r_mid) / 4) <
                ∑ u : Fin N, w u * mheTetFaceCoord i (pos_V u) := by
              refine Finset.sum_lt_sum (fun u _ => ?_) ⟨v, Finset.mem_univ v,
                mul_lt_mul_of_pos_left hgt_v hv_pos⟩
              by_cases hwu : w u = 0
              · simp [hwu]
              · have hpos_u : 0 < w u := lt_of_le_of_ne (hw_simp.1 u) (Ne.symm hwu)
                exact mul_le_mul_of_nonneg_left
                  ((hClosed_iff (pos_V u)).mp (hPos_bdry u (hw_Vmid u hpos_u)).1 i) (hw_simp.1 u)
            rw [← Finset.sum_mul, hw_simp.2.1, one_mul, ← hsum_i, hu'_i] at hlt_sum
            exact lt_irrefl _ hlt_sum
          rw [hvs_def, List.mem_filter]
          refine ⟨?_, decide_eq_true (Finset.mem_filter.mpr ⟨hv_Vmid, hv_face⟩)⟩
          simpa [zhTetFinset] using hv_q
        have hw_zero_out : ∀ v : Fin N, v ∉ vs.toFinset → w v = 0 := by
          intro v hv_not
          by_contra hne
          exact hv_not (List.mem_toFinset.mpr (hw_in_Vf v (lt_of_le_of_ne (hw_simp.1 v) (Ne.symm hne))))
        have hsum_vs : ∑ v ∈ vs.toFinset, w v = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw_zero_out v hv)]
          exact hw_simp.2.1
        have hvec_vs : ∑ v ∈ vs.toFinset, w v • pos_V v = u' := by
          rw [Finset.sum_subset (Finset.subset_univ _)
            (fun v _ hv => by rw [hw_zero_out v hv, zero_smul])]
          exact hw_sum
        have hlen_le : vs.length ≤ 4 := by
          rw [hvs_def]
          exact le_trans (List.length_filter_le _ _) (by simp)
        rcases hvs_eq : vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
        · rw [hvs_eq] at hsum_vs; simp at hsum_vs
        · right
          have hseg_mem : (pos_V a, pos_V a) ∈ degSegs :=
            List.mem_filterMap.mpr ⟨q, hq, by simp [← hvs_def, hvs_eq]⟩
          rw [hvs_eq] at hsum_vs hvec_vs
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]
            at hsum_vs hvec_vs
          rw [hsum_vs, one_smul] at hvec_vs
          exact ⟨(pos_V a, pos_V a), hseg_mem, hvec_vs ▸ left_mem_segment ℝ _ _⟩
        · right
          have hseg_mem : (pos_V a, pos_V b) ∈ degSegs :=
            List.mem_filterMap.mpr ⟨q, hq, by simp [← hvs_def, hvs_eq]⟩
          rw [hvs_eq] at hnod hsum_vs hvec_vs
          have hab_ne : a ≠ b := by simpa using hnod
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hsum_vs hvec_vs
          rw [Finset.sum_insert (by simp [hab_ne]), Finset.sum_singleton] at hsum_vs hvec_vs
          refine ⟨(pos_V a, pos_V b), hseg_mem, ?_⟩
          rw [segment_eq_image]
          refine ⟨w b, ⟨hw_simp.1 b, by linarith [hw_simp.1 a]⟩, ?_⟩
          dsimp only
          rw [show 1 - w b = w a by linarith, hvec_vs]
        · left
          have htri_mem : (a, b, c) ∈ topTris i :=
            List.mem_filterMap.mpr ⟨q, hq, by simp [← hvs_def, hvs_eq]⟩
          rw [hvs_eq] at hnod hsum_vs hvec_vs
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnod
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hsum_vs hvec_vs
          rw [Finset.sum_insert (by simp [hnod.1.1, hnod.1.2]),
              Finset.sum_insert (by simp [hnod.2]), Finset.sum_singleton] at hsum_vs hvec_vs
          refine Set.mem_iUnion₂.mpr ⟨(a, b, c), htri_mem, (hConv3_iff _ _ _ u').mpr ?_⟩
          exact ⟨w a, w b, w c, hw_simp.1 a, hw_simp.1 b, hw_simp.1 c,
            by linarith, by simpa [add_assoc] using hvec_vs⟩
        · exfalso
          rw [hvs_eq] at hlen_le hnod
          cases rest with
          | cons e rest' => simp at hlen_le; omega
          | nil =>
            have hcard_vs : ([a, b, c, d].toFinset).card = 4 := by
              rw [List.toFinset_card_of_nodup hnod]; rfl
            have hsub_q : [a, b, c, d].toFinset ⊆ zhTetFinset q := by
              intro x hx
              have hx_vs : x ∈ vs := hvs_eq ▸ List.mem_toFinset.mp hx
              rw [hvs_def, List.mem_filter] at hx_vs
              simpa [zhTetFinset] using hx_vs.1
            have hEq_q : [a, b, c, d].toFinset = zhTetFinset q :=
              Finset.eq_of_subset_of_card_le hsub_q (by rw [hCard4 q hq, hcard_vs])
            refine hNotSub q hq ?_
            rw [← hEq_q]
            intro x hx
            have hx_vs : x ∈ vs := hvs_eq ▸ List.mem_toFinset.mp hx
            rw [hvs_def, List.mem_filter] at hx_vs
            exact (Finset.mem_filter.mp (of_decide_eq_true hx_vs.2)).1

      let o := egbOther3 i
      have ho_distinct : i ≠ o.1 ∧ i ≠ o.2.1 ∧ i ≠ o.2.2 ∧
          o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 ∧
          (∀ m : Fin 4, m = i ∨ m = o.1 ∨ m = o.2.1 ∨ m = o.2.2) := by
        fin_cases i <;> decide
      let A₀ : R3 := wtHomTetVert r_mid o.1
      let A₁ : R3 := wtHomTetVert r_mid o.2.1
      let A₂ : R3 := wtHomTetVert r_mid o.2.2
      let Φ : ℝ × ℝ → R3 := fun p => (1 - p.1 - p.2) • A₀ + p.1 • A₁ + p.2 • A₂
      let Ψ : R3 → ℝ × ℝ := fun u =>
        ((mheTetFaceCoord o.2.1 u - (1 - r_mid) / 4) / r_mid,
         (mheTetFaceCoord o.2.2 u - (1 - r_mid) / 4) / r_mid)
      have hΦ_face : ∀ p : ℝ × ℝ,
          mheTetFaceCoord i (Φ p) = (1 - r_mid) / 4 ∧
          mheTetFaceCoord o.1 (Φ p) = (1 - r_mid) / 4 + r_mid * (1 - p.1 - p.2) ∧
          mheTetFaceCoord o.2.1 (Φ p) = (1 - r_mid) / 4 + r_mid * p.1 ∧
          mheTetFaceCoord o.2.2 (Φ p) = (1 - r_mid) / 4 + r_mid * p.2 := by
        intro p
        let w3 : Fin 3 → ℝ := ![1 - p.1 - p.2, p.1, p.2]
        let pts3 : Fin 3 → R3 := ![A₀, A₁, A₂]
        have hw3_sum : ∑ r : Fin 3, w3 r = 1 := by
          rw [Fin.sum_univ_three]; dsimp [w3]; ring
        have hΦ_sum : Φ p = ∑ r : Fin 3, w3 r • pts3 r := by
          rw [Fin.sum_univ_three]; rfl
        have hEval : ∀ m : Fin 4, mheTetFaceCoord m (Φ p) =
            (1 - p.1 - p.2) * mheTetFaceCoord m A₀ +
            p.1 * mheTetFaceCoord m A₁ + p.2 * mheTetFaceCoord m A₂ := by
          intro m
          rw [hΦ_sum, hFace_comb m w3 pts3 hw3_sum, Fin.sum_univ_three]
          rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hEval i, hHomVert_face o.1 i, hHomVert_face o.2.1 i, hHomVert_face o.2.2 i,
              if_neg ho_distinct.1, if_neg ho_distinct.2.1, if_neg ho_distinct.2.2.1]; ring
        · rw [hEval o.1, hHomVert_face o.1 o.1, hHomVert_face o.2.1 o.1, hHomVert_face o.2.2 o.1,
              if_pos rfl, if_neg ho_distinct.2.2.2.1, if_neg ho_distinct.2.2.2.2.1]; ring
        · rw [hEval o.2.1, hHomVert_face o.1 o.2.1, hHomVert_face o.2.1 o.2.1, hHomVert_face o.2.2 o.2.1,
              if_neg (Ne.symm ho_distinct.2.2.2.1), if_pos rfl, if_neg ho_distinct.2.2.2.2.2.1]; ring
        · rw [hEval o.2.2, hHomVert_face o.1 o.2.2, hHomVert_face o.2.1 o.2.2, hHomVert_face o.2.2 o.2.2,
              if_neg (Ne.symm ho_distinct.2.2.2.2.1), if_neg (Ne.symm ho_distinct.2.2.2.2.2.1), if_pos rfl]; ring
      have hΨΦ : ∀ p : ℝ × ℝ, Ψ (Φ p) = p := by
        intro p
        obtain ⟨_, _, h1, h2⟩ := hΦ_face p
        ext <;> dsimp [Ψ]
        · rw [h1]; field_simp [hrmid_ne]; ring
        · rw [h2]; field_simp [hrmid_ne]; ring
      have hΦ_mem_Fi : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → p.1 + p.2 ≤ 1 → Φ p ∈ F_i := by
        intro p hp1 hp2 hp12
        obtain ⟨hi_f, ho0_f, ho1_f, ho2_f⟩ := hΦ_face p
        refine ⟨(hClosed_iff _).mpr fun m => ?_, hi_f⟩
        rcases ho_distinct.2.2.2.2.2.2 m with rfl | rfl | rfl | rfl
        · rw [hi_f]
        · rw [ho0_f]; nlinarith
        · rw [ho1_f]; nlinarith
        · rw [ho2_f]; nlinarith
      have hΦΨ : ∀ u ∈ F_i, Φ (Ψ u) = u ∧ 0 ≤ (Ψ u).1 ∧ 0 ≤ (Ψ u).2 ∧ (Ψ u).1 + (Ψ u).2 ≤ 1 := by
        rintro u ⟨hu_cl, hu_i⟩
        obtain ⟨hi_f, ho0_f, ho1_f, ho2_f⟩ := hΦ_face (Ψ u)
        have ho1_eq : mheTetFaceCoord o.2.1 (Φ (Ψ u)) = mheTetFaceCoord o.2.1 u := by
          rw [ho1_f]; dsimp [Ψ]; field_simp [hrmid_ne]; ring
        have ho2_eq : mheTetFaceCoord o.2.2 (Φ (Ψ u)) = mheTetFaceCoord o.2.2 u := by
          rw [ho2_f]; dsimp [Ψ]; field_simp [hrmid_ne]; ring
        have hsum_perm : ∀ x : R3,
            mheTetFaceCoord i x + mheTetFaceCoord o.1 x +
            mheTetFaceCoord o.2.1 x + mheTetFaceCoord o.2.2 x = 1 := by
          intro x
          have hs := hFace_sum4 x
          rw [Fin.sum_univ_four] at hs
          fin_cases i
          · change mheTetFaceCoord 0 x + mheTetFaceCoord 1 x + mheTetFaceCoord 2 x + mheTetFaceCoord 3 x = 1; linarith
          · change mheTetFaceCoord 1 x + mheTetFaceCoord 0 x + mheTetFaceCoord 2 x + mheTetFaceCoord 3 x = 1; linarith
          · change mheTetFaceCoord 2 x + mheTetFaceCoord 0 x + mheTetFaceCoord 1 x + mheTetFaceCoord 3 x = 1; linarith
          · change mheTetFaceCoord 3 x + mheTetFaceCoord 0 x + mheTetFaceCoord 1 x + mheTetFaceCoord 2 x = 1; linarith
        have ho0_eq : mheTetFaceCoord o.1 (Φ (Ψ u)) = mheTetFaceCoord o.1 u := by
          have hA := hsum_perm (Φ (Ψ u))
          have hB := hsum_perm u
          linarith [hi_f, hu_i, ho1_eq, ho2_eq]
        have hEq_u : Φ (Ψ u) = u := by
          refine hR3_eq_face _ _ fun m => ?_
          rcases ho_distinct.2.2.2.2.2.2 m with rfl | rfl | rfl | rfl
          · exact hi_f.trans hu_i.symm
          · exact ho0_eq
          · exact ho1_eq
          · exact ho2_eq
        refine ⟨hEq_u, ?_, ?_, ?_⟩
        · exact div_nonneg (sub_nonneg.mpr ((hClosed_iff u).mp hu_cl o.2.1)) (le_of_lt hrmid_pos)
        · exact div_nonneg (sub_nonneg.mpr ((hClosed_iff u).mp hu_cl o.2.2)) (le_of_lt hrmid_pos)
        · have hge0 := (hClosed_iff u).mp hu_cl o.1
          rw [← ho0_eq, ho0_f] at hge0
          have hmul_nn : 0 ≤ r_mid * (1 - (Ψ u).1 - (Ψ u).2) := by linarith
          have h1_nn : 0 ≤ 1 - (Ψ u).1 - (Ψ u).2 :=
            nonneg_of_mul_nonneg_right hmul_nn hrmid_pos
          linarith
      have hΨ_aff2 : ∀ (a b : ℝ) (u v : R3), a + b = 1 →
          Ψ (a • u + b • v) = (a * (Ψ u).1 + b * (Ψ v).1, a * (Ψ u).2 + b * (Ψ v).2) := by
        intro a b u v hab
        ext <;> dsimp [Ψ]
        · rw [hFace_aff2 o.2.1 a b u v hab]
          have ha : a = 1 - b := by linarith
          rw [ha]; field_simp [hrmid_ne]; ring
        · rw [hFace_aff2 o.2.2 a b u v hab]
          have ha : a = 1 - b := by linarith
          rw [ha]; field_simp [hrmid_ne]; ring

      have hClosed_U3 : IsClosed U_3 := by
        have hEq : U_3 = ⋃ τ ∈ (topTris i).toFinset,
            convexHull ℝ ({pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2} : Set R3) := by
          ext x; simp [U_3]
        rw [hEq]
        refine ((topTris i).toFinset.isCompact_biUnion fun τ _ => ?_).isClosed
        let box3 : Set (ℝ × ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        let S_bary : Set (ℝ × ℝ × ℝ) := {c | c ∈ box3 ∧ c.1 + c.2.1 + c.2.2 = 1}
        have hComp_S : IsCompact S_bary :=
          IsCompact.of_isClosed_subset
            (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
            ((isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).inter
              (isClosed_eq
                ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
                  (continuous_snd.comp continuous_snd))
                continuous_const))
            (fun _ hc => hc.1)
        let g_bary : ℝ × ℝ × ℝ → R3 :=
          fun c => c.1 • pos_V τ.1 + c.2.1 • pos_V τ.2.1 + c.2.2 • pos_V τ.2.2
        have hCont_g : Continuous g_bary :=
          ((continuous_fst.smul continuous_const).add
            ((continuous_fst.comp continuous_snd).smul continuous_const)).add
            ((continuous_snd.comp continuous_snd).smul continuous_const)
        have hImg_eq : g_bary '' S_bary = convexHull ℝ ({pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2} : Set R3) := by
          ext u; rw [hConv3_iff]; constructor
          · rintro ⟨⟨c₀, c₁, c₂⟩, ⟨⟨hc₀, hc₁, hc₂⟩, hcs⟩, rfl⟩
            exact ⟨c₀, c₁, c₂, hc₀.1, hc₁.1, hc₂.1, hcs, rfl⟩
          · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, rfl⟩
            exact ⟨(c₀, c₁, c₂), ⟨⟨⟨hc₀, by linarith⟩, ⟨hc₁, by linarith⟩, ⟨hc₂, by linarith⟩⟩, hcs⟩, rfl⟩
        rw [← hImg_eq]
        exact hComp_S.image hCont_g
      have hCont_Φ : Continuous Φ := by
        dsimp [Φ]
        exact ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
          (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
      have hOpen_compl : IsOpen ((Φ ⁻¹' U_3)ᶜ) := (hClosed_U3.preimage hCont_Φ).isOpen_compl

      intro u₀ hu₀_Fi
      by_contra hu₀_not
      obtain ⟨hΦΨ_u0, hs0_nn, ht0_nn, hst0_le⟩ := hΦΨ u₀ hu₀_Fi
      let s₀ : ℝ := (Ψ u₀).1
      let t₀ : ℝ := (Ψ u₀).2
      have hp0_compl : (s₀, t₀) ∈ (Φ ⁻¹' U_3)ᶜ := by
        change Φ (Ψ u₀) ∉ U_3; rwa [hΦΨ_u0]
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hOpen_compl (s₀, t₀) hp0_compl
      let η : ℝ := min (1 / 2) (ε / 2)
      have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hε_pos)
      have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
      have hη_le_ε : η ≤ ε / 2 := min_le_right _ _
      let s₁ : ℝ := (1 - η) * s₀ + η / 4
      let t₁ : ℝ := (1 - η) * t₀ + η / 4
      have hs1_pos : 0 < s₁ := by dsimp [s₁]; nlinarith
      have ht1_pos : 0 < t₁ := by dsimp [t₁]; nlinarith
      have hst1_le : s₁ + t₁ ≤ 1 - η / 2 := by
        dsimp [s₁, t₁]
        have : (1 - η) * (s₀ + t₀) ≤ (1 - η) * 1 :=
          mul_le_mul_of_nonneg_left hst0_le (by linarith)
        linarith
      have hs1_dist : |s₁ - s₀| ≤ ε / 2 := by
        have heq : s₁ - s₀ = η * (1 / 4 - s₀) := by dsimp [s₁]; ring
        rw [heq, abs_mul, abs_of_pos hη_pos]
        have habs : |1 / 4 - s₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact le_trans (mul_le_of_le_one_right (le_of_lt hη_pos) habs) hη_le_ε
      have ht1_dist : |t₁ - t₀| ≤ ε / 2 := by
        have heq : t₁ - t₀ = η * (1 / 4 - t₀) := by dsimp [t₁]; ring
        rw [heq, abs_mul, abs_of_pos hη_pos]
        have habs : |1 / 4 - t₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact le_trans (mul_le_of_le_one_right (le_of_lt hη_pos) habs) hη_le_ε
      let δ' : ℝ := min (1 / 2) (min (η / 8) (ε / 4))
      have hδ'_pos : 0 < δ' := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
      have hδ'_half : δ' ≤ 1 / 2 := min_le_left _ _
      have hδ'_η : δ' ≤ η / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ'_ε : δ' ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_right _ _)

      have hArc_hit : ∀ τ : ℝ, 0 < τ → τ < δ' →
          ∃ seg ∈ degSegs, Φ (s₁ + τ, t₁ + τ ^ 2) ∈ segment ℝ seg.1 seg.2 := by
        intro τ hτ0 hτ_lt
        have hτ_sq : τ ^ 2 < τ := by
          have hτ1 : τ < 1 := by linarith
          nlinarith
        have hIn_Fi : Φ (s₁ + τ, t₁ + τ ^ 2) ∈ F_i :=
          hΦ_mem_Fi (s₁ + τ, t₁ + τ ^ 2) (by linarith) (by positivity) (by linarith)
        have hDist_lt : dist (s₁ + τ, t₁ + τ ^ 2) (s₀, t₀) < ε := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          constructor
          · have htri : |s₁ + τ - s₀| ≤ |s₁ - s₀| + |τ| := by
              simpa [add_sub_right_comm] using abs_add_le (s₁ - s₀) τ
            rw [abs_of_pos hτ0] at htri
            linarith
          · have htri : |t₁ + τ ^ 2 - t₀| ≤ |t₁ - t₀| + |τ ^ 2| := by
              rw [show t₁ + τ ^ 2 - t₀ = (t₁ - t₀) + τ ^ 2 by ring]
              exact abs_add_le (t₁ - t₀) (τ ^ 2)
            rw [abs_of_pos (sq_pos_of_pos hτ0)] at htri
            linarith
        have hNot_U3 : Φ (s₁ + τ, t₁ + τ ^ 2) ∉ U_3 :=
          hε_ball (Metric.mem_ball.mpr hDist_lt)
        rcases hDecomp_Fi _ hIn_Fi with hU | hSeg
        · exact False.elim (hNot_U3 hU)
        · exact hSeg

      let lineOf : R3 × R3 → ℝ × ℝ × ℝ := fun seg =>
        let p0 := Ψ seg.1
        let p1 := Ψ seg.2
        if p0.1 = p1.1 ∧ p0.2 = p1.2 then (1, 0, p0.1)
        else (p1.2 - p0.2, -(p1.1 - p0.1), (p1.2 - p0.2) * p0.1 - (p1.1 - p0.1) * p0.2)
      have hLine_spec : ∀ (seg : R3 × R3),
          let L := lineOf seg
          ¬ (L.1 = 0 ∧ L.2.1 = 0) ∧
          ∀ u' ∈ segment ℝ seg.1 seg.2, L.1 * (Ψ u').1 + L.2.1 * (Ψ u').2 = L.2.2 := by
        intro seg
        dsimp only [lineOf]
        split_ifs with hEq
        · refine ⟨fun h => by norm_num at h, ?_⟩
          intro u' hu'
          rw [segment_eq_image] at hu'
          rcases hu' with ⟨θ, _, rfl⟩
          rw [hΨ_aff2 (1 - θ) θ seg.1 seg.2 (by ring)]
          dsimp only
          rw [hEq.1]; ring
        · refine ⟨fun ⟨h1, h2⟩ => hEq ⟨by linarith, by linarith⟩, ?_⟩
          intro u' hu'
          rw [segment_eq_image] at hu'
          rcases hu' with ⟨θ, _, rfl⟩
          rw [hΨ_aff2 (1 - θ) θ seg.1 seg.2 (by ring)]
          dsimp only; ring

      let M : ℕ := degSegs.length
      by_cases hM0 : M = 0
      · have hEmpty : degSegs = [] := List.eq_nil_of_length_eq_zero hM0
        obtain ⟨seg, hseg, _⟩ := hArc_hit (δ' / 2) (half_pos hδ'_pos) (half_lt_self hδ'_pos)
        rw [hEmpty] at hseg
        exact List.not_mem_nil hseg
      · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
        let K : ℕ := 2 * M + 1
        let τ_fn : Fin K → ℝ := fun m => ((m.val + 1 : ℝ) / (K + 1 : ℝ)) * δ'
        have hτ_in : ∀ m : Fin K, 0 < τ_fn m ∧ τ_fn m < δ' := by
          intro m
          have hm_lt : (m.val + 1 : ℝ) < (K + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ m.isLt
          have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
          have hdiv_pos : 0 < (m.val + 1 : ℝ) / (K + 1 : ℝ) := div_pos (by positivity) hK1_pos
          have hdiv_lt : (m.val + 1 : ℝ) / (K + 1 : ℝ) < 1 := (div_lt_one hK1_pos).mpr hm_lt
          exact ⟨mul_pos hdiv_pos hδ'_pos, mul_lt_of_lt_one_left hδ'_pos hdiv_lt⟩
        have hτ_inj : Function.Injective τ_fn := by
          intro m₁ m₂ hEq
          dsimp [τ_fn] at hEq
          have hK1_ne : (K + 1 : ℝ) ≠ 0 := by positivity
          have hδ'_ne : δ' ≠ 0 := ne_of_gt hδ'_pos
          have h1 : (m₁.val + 1 : ℝ) / (K + 1 : ℝ) = (m₂.val + 1 : ℝ) / (K + 1 : ℝ) :=
            mul_right_cancel₀ hδ'_ne hEq
          have h2 : (m₁.val + 1 : ℝ) = (m₂.val + 1 : ℝ) :=
            (div_left_inj' hK1_ne).mp h1
          have h3 : (m₁.val : ℝ) = (m₂.val : ℝ) := by linarith
          exact Fin.ext (Nat.cast_injective h3)
        have hHit_idx : ∀ m : Fin K, ∃ idx : Fin M,
            Φ (s₁ + τ_fn m, t₁ + (τ_fn m) ^ 2) ∈
              segment ℝ (degSegs[idx.val]'idx.isLt).1 (degSegs[idx.val]'idx.isLt).2 := by
          intro m
          obtain ⟨seg, hseg, hmem⟩ := hArc_hit (τ_fn m) (hτ_in m).1 (hτ_in m).2
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hseg
          exact ⟨⟨idx, hidx⟩, hmem⟩
        let f_idx : Fin K → Fin M := fun m => Classical.choose (hHit_idx m)
        have hf_spec : ∀ m : Fin K,
            Φ (s₁ + τ_fn m, t₁ + (τ_fn m) ^ 2) ∈
              segment ℝ (degSegs[(f_idx m).val]'(f_idx m).isLt).1
                        (degSegs[(f_idx m).val]'(f_idx m).isLt).2 :=
          fun m => Classical.choose_spec (hHit_idx m)
        have hCard_lt : Fintype.card (Fin M) * 2 < Fintype.card (Fin K) := by
          simp [Fintype.card_fin, K]; omega
        obtain ⟨idx₀, hCard_fib⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f_idx hCard_lt
        obtain ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, hne12, hne13, hne23⟩ :=
          Finset.two_lt_card.mp hCard_fib
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂ hm₃
        let L₀ := lineOf (degSegs[idx₀.val]'idx₀.isLt)
        obtain ⟨hL₀_nz, hL₀_eq⟩ := hLine_spec (degSegs[idx₀.val]'idx₀.isLt)
        have hRoot : ∀ m : Fin K, f_idx m = idx₀ →
            L₀.1 * (s₁ + τ_fn m) + L₀.2.1 * (t₁ + (τ_fn m) ^ 2) = L₀.2.2 := by
          intro m hm
          have hmem := hf_spec m
          rw [hm] at hmem
          have heq := hL₀_eq _ hmem
          rwa [hΨΦ] at heq
        have hr1 := hRoot m₁ hm₁
        have hr2 := hRoot m₂ hm₂
        have hr3 := hRoot m₃ hm₃
        have ht12 : τ_fn m₁ ≠ τ_fn m₂ := fun h => hne12 (hτ_inj h)
        have ht13 : τ_fn m₁ ≠ τ_fn m₃ := fun h => hne13 (hτ_inj h)
        have ht23 : τ_fn m₂ ≠ τ_fn m₃ := fun h => hne23 (hτ_inj h)
        have hsub12 : (τ_fn m₁ - τ_fn m₂) * (L₀.1 + L₀.2.1 * (τ_fn m₁ + τ_fn m₂)) = 0 := by
          linear_combination hr1 - hr2
        have hsub13 : (τ_fn m₁ - τ_fn m₃) * (L₀.1 + L₀.2.1 * (τ_fn m₁ + τ_fn m₃)) = 0 := by
          linear_combination hr1 - hr3
        have hlin12 : L₀.1 + L₀.2.1 * (τ_fn m₁ + τ_fn m₂) = 0 :=
          (mul_eq_zero.mp hsub12).resolve_left (sub_ne_zero.mpr ht12)
        have hlin13 : L₀.1 + L₀.2.1 * (τ_fn m₁ + τ_fn m₃) = 0 :=
          (mul_eq_zero.mp hsub13).resolve_left (sub_ne_zero.mpr ht13)
        have hβ_mul : (τ_fn m₂ - τ_fn m₃) * L₀.2.1 = 0 := by
          linear_combination hlin12 - hlin13
        have hβ0 : L₀.2.1 = 0 := (mul_eq_zero.mp hβ_mul).resolve_left (sub_ne_zero.mpr ht23)
        have hα0 : L₀.1 = 0 := by rw [hβ0] at hlin12; linarith
        exact hL₀_nz ⟨hα0, hβ0⟩

    refine ⟨topTris, ?_, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hInDom : ∀ w ∈ (⋃ i : Fin 4, ⋃ τ ∈ topTris i, zhSimplexCarrier N {τ.1, τ.2.1, τ.2.2}),
          (∃ q ∈ tets, w ∈ zhSimplexCarrier N (zhTetFinset q)) ∧
          (∀ u : Fin N, 0 < w u → u ∈ V_mid) := by
        intro w hw
        rcases Set.mem_iUnion.mp hw with ⟨i, hwi⟩
        rcases Set.mem_iUnion₂.mp hwi with ⟨τ, hτ, hw_simp⟩
        obtain ⟨_, hsub_Vf, q, hq, hsub_q⟩ := hTopTris_props i τ hτ
        refine ⟨⟨q, hq, hw_simp.1, hw_simp.2.1,
          fun u hu => hw_simp.2.2 u (fun hmem => hu (hsub_q hmem))⟩, fun u hu_pos => ?_⟩
        have hu_mem : u ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) := by
          by_contra hnot; linarith [hw_simp.2.2 u hnot]
        exact (Finset.mem_filter.mp (hsub_Vf hu_mem)).1
      exact hInj_carr (hInDom w₁ hw₁) (hInDom w₂ hw₂) hEq
    · intro i
      refine ⟨fun τ hτ => ?_, hFacet_cover i⟩
      obtain ⟨hc3, hsub_Vf, hq_ex⟩ := hTopTris_props i τ hτ
      exact ⟨hc3, fun x hx => (Finset.mem_filter.mp (hsub_Vf hx)).1, hq_ex⟩
    · intro i lo hi hlo_i hhi_i hlo_hi
      dsimp only
      let E_seg : Set R3 := segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)
      let V_edge : Finset (Fin N) := @Finset.filter _ (fun v => pos_V v ∈ E_seg) (Classical.decPred _) V_mid
      have hlo_ne_hi : lo ≠ hi := ne_of_lt hlo_hi
      have hex_o : ∃ o : Fin 4, o ≠ i ∧ o ≠ lo ∧ o ≠ hi ∧
          (∀ m : Fin 4, m = i ∨ m = o ∨ m = lo ∨ m = hi) := by
        revert i lo hi hlo_i hhi_i hlo_hi; decide
      obtain ⟨o, ho_i, ho_lo, ho_hi, ho_all⟩ := hex_o
      have hSum_perm4 : ∀ u : R3,
          mheTetFaceCoord i u + mheTetFaceCoord o u +
          mheTetFaceCoord lo u + mheTetFaceCoord hi u = 1 := by
        intro u
        have hs := hFace_sum4 u
        have hUniv : ({i, o, lo, hi} : Finset (Fin 4)) = Finset.univ := by
          ext m; simp [ho_all m]
        rw [← hUniv,
            Finset.sum_insert (by simp [ho_i.symm, hlo_i.symm, hhi_i.symm]),
            Finset.sum_insert (by simp [ho_lo, ho_hi]),
            Finset.sum_insert (by simp [hlo_ne_hi]),
            Finset.sum_singleton] at hs
        linarith

      have hEseg_char : ∀ u : R3,
          (u ∈ E_seg ↔ u ∈ wtClosedHomTet r_mid ∧
            mheTetFaceCoord i u = (1 - r_mid) / 4 ∧
            mheTetFaceCoord o u = (1 - r_mid) / 4) ∧
          (u ∈ E_seg →
            let θ := (mheTetFaceCoord hi u - (1 - r_mid) / 4) / r_mid
            (1 - θ) • wtHomTetVert r_mid lo + θ • wtHomTetVert r_mid hi = u) := by
        intro u
        have hFwd_formula : u ∈ wtClosedHomTet r_mid →
            mheTetFaceCoord i u = (1 - r_mid) / 4 →
            mheTetFaceCoord o u = (1 - r_mid) / 4 →
            let θ := (mheTetFaceCoord hi u - (1 - r_mid) / 4) / r_mid
            0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) • wtHomTetVert r_mid lo + θ • wtHomTetVert r_mid hi = u := by
          intro hu_cl hu_i hu_o
          dsimp only
          let θ : ℝ := (mheTetFaceCoord hi u - (1 - r_mid) / 4) / r_mid
          have hθ0 : 0 ≤ θ :=
            div_nonneg (sub_nonneg.mpr ((hClosed_iff u).mp hu_cl hi)) (le_of_lt hrmid_pos)
          have hlo_ge := (hClosed_iff u).mp hu_cl lo
          have hsum_u := hSum_perm4 u
          have hhi_ub : mheTetFaceCoord hi u - (1 - r_mid) / 4 ≤ r_mid := by linarith
          have hθ1 : θ ≤ 1 := (div_le_one hrmid_pos).mpr hhi_ub
          refine ⟨hθ0, hθ1, hR3_eq_face _ _ fun m => ?_⟩
          rw [hFace_aff2 m (1 - θ) θ _ _ (by ring),
              hHomVert_face lo m, hHomVert_face hi m]
          rcases ho_all m with hm | hm | hm | hm <;> rw [hm]
          · rw [if_neg hlo_i.symm, if_neg hhi_i.symm, hu_i]; ring
          · rw [if_neg ho_lo, if_neg ho_hi, hu_o]; ring
          · rw [if_pos rfl, if_neg hlo_ne_hi]
            have hhi_val : r_mid * θ = mheTetFaceCoord hi u - (1 - r_mid) / 4 :=
              mul_div_cancel₀ _ hrmid_ne
            linarith [hsum_u, hu_i, hu_o, hhi_val]
          · rw [if_neg hlo_ne_hi.symm, if_pos rfl]
            have hhi_val : r_mid * θ = mheTetFaceCoord hi u - (1 - r_mid) / 4 :=
              mul_div_cancel₀ _ hrmid_ne
            linarith
        have hMem_imp : u ∈ E_seg → u ∈ wtClosedHomTet r_mid ∧
            mheTetFaceCoord i u = (1 - r_mid) / 4 ∧
            mheTetFaceCoord o u = (1 - r_mid) / 4 := by
          intro hu_seg
          dsimp [E_seg] at hu_seg
          rw [segment_eq_image] at hu_seg
          rcases hu_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          refine ⟨(hClosed_iff _).mpr fun m => ?_, ?_, ?_⟩
          · rw [hFace_aff2 m (1 - θ) θ _ _ (by ring), hHomVert_face lo m, hHomVert_face hi m]
            have h1 : 0 ≤ (if m = lo then r_mid else 0) := by split_ifs <;> linarith
            have h2 : 0 ≤ (if m = hi then r_mid else 0) := by split_ifs <;> linarith
            nlinarith
          · rw [hFace_aff2 i (1 - θ) θ _ _ (by ring), hHomVert_face lo i, hHomVert_face hi i,
                if_neg hlo_i.symm, if_neg hhi_i.symm]; ring
          · rw [hFace_aff2 o (1 - θ) θ _ _ (by ring), hHomVert_face lo o, hHomVert_face hi o,
                if_neg ho_lo, if_neg ho_hi]; ring
        refine ⟨⟨hMem_imp, fun ⟨h1, h2, h3⟩ => ?_⟩, fun hu_seg => ?_⟩
        · obtain ⟨hθ0, hθ1, hEq⟩ := hFwd_formula h1 h2 h3
          dsimp [E_seg]
          rw [segment_eq_image]
          exact ⟨_, ⟨hθ0, hθ1⟩, hEq⟩
        · obtain ⟨h1, h2, h3⟩ := hMem_imp hu_seg
          exact (hFwd_formula h1 h2 h3).2.2

      have hEndpoint : ∀ k : Fin 4, (k = lo ∨ k = hi) →
          ∃ v_k ∈ V_edge, pos_V v_k = wtHomTetVert r_mid k := by
        intro k hk
        have hk_seg : wtHomTetVert r_mid k ∈ E_seg := by
          rcases hk with rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        have hk_Fi : wtHomTetVert r_mid k ∈
            {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4} := by
          have hm := (hEseg_char _).1.mp hk_seg
          exact ⟨hm.1, hm.2.1⟩
        rw [← hFacet_cover i] at hk_Fi
        rcases Set.mem_iUnion₂.mp hk_Fi with ⟨τ, hτ, hk_conv⟩
        obtain ⟨_, hsub_Vf, _⟩ := hTopTris_props i τ hτ
        obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, hcomb⟩ := (hConv3_iff _ _ _ _).mp hk_conv
        have hex_v : ∃ v_s ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)),
            ∀ m : Fin 4, m ≠ k → mheTetFaceCoord m (pos_V v_s) = (1 - r_mid) / 4 := by
          have hV0 : τ.1 ∈ V_mid :=
            (Finset.mem_filter.mp (hsub_Vf (show τ.1 ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) by simp))).1
          have hV1 : τ.2.1 ∈ V_mid :=
            (Finset.mem_filter.mp (hsub_Vf (show τ.2.1 ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) by simp))).1
          have hV2 : τ.2.2 ∈ V_mid :=
            (Finset.mem_filter.mp (hsub_Vf (show τ.2.2 ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N)) by simp))).1
          have hFace_comb3 : ∀ m : Fin 4,
              c₀ * mheTetFaceCoord m (pos_V τ.1) + c₁ * mheTetFaceCoord m (pos_V τ.2.1) +
              c₂ * mheTetFaceCoord m (pos_V τ.2.2) = mheTetFaceCoord m (wtHomTetVert r_mid k) := by
            intro m
            let w3 : Fin 3 → ℝ := ![c₀, c₁, c₂]
            let p3 : Fin 3 → R3 := ![pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2]
            have h1 : ∑ r : Fin 3, w3 r • p3 r = wtHomTetVert r_mid k := by
              rw [Fin.sum_univ_three]; simpa [w3, p3, add_assoc] using hcomb
            rw [← h1, hFace_comb m w3 p3 (by rw [Fin.sum_univ_three]; exact hcs), Fin.sum_univ_three]
            rfl
          by_cases hp0 : 0 < c₀
          · refine ⟨τ.1, by simp, fun m hmk => ?_⟩
            have hg0 := (hClosed_iff _).mp (hPos_bdry τ.1 hV0).1 m
            have hg1 := (hClosed_iff _).mp (hPos_bdry τ.2.1 hV1).1 m
            have hg2 := (hClosed_iff _).mp (hPos_bdry τ.2.2 hV2).1 m
            have hfk := hFace_comb3 m
            rw [hHomVert_face k m, if_neg hmk] at hfk
            nlinarith
          · by_cases hp1 : 0 < c₁
            · refine ⟨τ.2.1, by simp, fun m hmk => ?_⟩
              have hg0 := (hClosed_iff _).mp (hPos_bdry τ.1 hV0).1 m
              have hg1 := (hClosed_iff _).mp (hPos_bdry τ.2.1 hV1).1 m
              have hg2 := (hClosed_iff _).mp (hPos_bdry τ.2.2 hV2).1 m
              have hfk := hFace_comb3 m
              rw [hHomVert_face k m, if_neg hmk] at hfk
              nlinarith
            · have hp2 : 0 < c₂ := by linarith
              refine ⟨τ.2.2, by simp, fun m hmk => ?_⟩
              have hg0 := (hClosed_iff _).mp (hPos_bdry τ.1 hV0).1 m
              have hg1 := (hClosed_iff _).mp (hPos_bdry τ.2.1 hV1).1 m
              have hg2 := (hClosed_iff _).mp (hPos_bdry τ.2.2 hV2).1 m
              have hfk := hFace_comb3 m
              rw [hHomVert_face k m, if_neg hmk] at hfk
              nlinarith
        obtain ⟨v_s, hv_in, hv_oth⟩ := hex_v
        have hv_Vmid : v_s ∈ V_mid := (Finset.mem_filter.mp (hsub_Vf hv_in)).1
        have hpos_eq : pos_V v_s = wtHomTetVert r_mid k := by
          refine hR3_eq_face _ _ fun m => ?_
          by_cases hmk : m = k
          · rw [hmk]
            have hs1 := hFace_sum4 (pos_V v_s)
            have hs2 := hFace_sum4 (wtHomTetVert r_mid k)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hs1 hs2
            have hErase_eq : ∑ x ∈ Finset.univ.erase k, mheTetFaceCoord x (pos_V v_s) =
                ∑ x ∈ Finset.univ.erase k, mheTetFaceCoord x (wtHomTetVert r_mid k) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
              rw [hv_oth x hxk, hHomVert_face k x, if_neg hxk, add_zero]
            linarith
          · rw [hv_oth m hmk, hHomVert_face k m, if_neg hmk, add_zero]
        refine ⟨v_s, ?_, hpos_eq⟩
        exact @Finset.mem_filter _ _ (Classical.decPred _) V_mid v_s |>.mpr
          ⟨hv_Vmid, hpos_eq ▸ hk_seg⟩

      refine ⟨hEndpoint lo (Or.inl rfl), hEndpoint hi (Or.inr rfl), ?_⟩
      intro a ha_edge b hb_edge hab_lt hConsec
      have ha_Vmid : a ∈ V_mid :=
        (@Finset.mem_filter _ _ (Classical.decPred _) V_mid a).mp ha_edge |>.1
      have ha_seg : pos_V a ∈ E_seg :=
        (@Finset.mem_filter _ _ (Classical.decPred _) V_mid a).mp ha_edge |>.2
      have hb_Vmid : b ∈ V_mid :=
        (@Finset.mem_filter _ _ (Classical.decPred _) V_mid b).mp hb_edge |>.1
      have hb_seg : pos_V b ∈ E_seg :=
        (@Finset.mem_filter _ _ (Classical.decPred _) V_mid b).mp hb_edge |>.2
      let m_ab : R3 := (1 / 2 : ℝ) • pos_V a + (1 / 2 : ℝ) • pos_V b
      have hm_ab_seg : m_ab ∈ E_seg :=
        convex_segment (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi) ha_seg hb_seg
          (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hm_cl, hm_i, hm_o⟩ := (hEseg_char m_ab).1.mp hm_ab_seg
      have hm_hi : mheTetFaceCoord hi m_ab =
          (1 / 2 : ℝ) * mheTetFaceCoord hi (pos_V a) +
          (1 / 2 : ℝ) * mheTetFaceCoord hi (pos_V b) :=
        hFace_aff2 hi (1 / 2) (1 / 2) (pos_V a) (pos_V b) (by norm_num)
      have hm_Fi : m_ab ∈ {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4} :=
        ⟨hm_cl, hm_i⟩
      rw [← hFacet_cover i] at hm_Fi
      rcases Set.mem_iUnion₂.mp hm_Fi with ⟨τ, hτ, hm_conv⟩
      obtain ⟨hcard3, hsub_Vf, q, hq, hsub_q⟩ := hTopTris_props i τ hτ
      let T_τ : Finset (Fin N) := {τ.1, τ.2.1, τ.2.2}
      have hT_sub_Vmid : T_τ ⊆ V_mid := fun x hx => (Finset.mem_filter.mp (hsub_Vf hx)).1
      obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, hcomb⟩ := (hConv3_iff _ _ _ _).mp hm_conv
      let w_τ : Fin N → ℝ :=
        c₀ • Pi.single τ.1 1 + c₁ • Pi.single τ.2.1 1 + c₂ • Pi.single τ.2.2 1
      have hw_τ_simp : w_τ ∈ zhSimplexCarrier N T_τ := by
        refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
        · simp only [w_τ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine add_nonneg (add_nonneg ?_ ?_) ?_
          · by_cases h : u = τ.1 <;> simp [h, hc₀]
          · by_cases h : u = τ.2.1 <;> simp [h, hc₁]
          · by_cases h : u = τ.2.2 <;> simp [h, hc₂]
        · simp only [w_τ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
          exact hcs
        · simp only [T_τ, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          simp [w_τ, hu.1, hu.2.1, hu.2.2]
      have hw_τ_pos_sum : ∑ u : Fin N, w_τ u • pos_V u = m_ab := by
        simp only [w_τ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
          Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        have hsingle_sum : ∀ x : Fin N,
            ∑ u : Fin N, ((Pi.single x (1 : ℝ) : Fin N → ℝ) u) • pos_V u = pos_V x := by
          intro x
          rw [Finset.sum_eq_single x]
          · simp
          · intro u _ hne; simp [hne]
          · intro hx; exact False.elim (hx (Finset.mem_univ x))
        rw [hsingle_sum τ.1, hsingle_sum τ.2.1, hsingle_sum τ.2.2, hcomb]

      let S_pos : Finset (Fin N) := T_τ.filter (fun u => 0 < w_τ u)
      have hZero_not_S : ∀ u : Fin N, u ∉ S_pos → w_τ u = 0 := by
        intro u hu_not
        by_cases hu_T : u ∈ T_τ
        · have hnot_pos : ¬ 0 < w_τ u := fun hp => hu_not (Finset.mem_filter.mpr ⟨hu_T, hp⟩)
          exact le_antisymm (not_lt.mp hnot_pos) (hw_τ_simp.1 u)
        · exact hw_τ_simp.2.2 u hu_T
      have hSum_Spos : ∑ u ∈ S_pos, w_τ u = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hZero_not_S u hu)]
        exact hw_τ_simp.2.1
      have hSpos_ne : S_pos.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        rw [hEmpty, Finset.sum_empty] at hSum_Spos
        norm_num at hSum_Spos
      have hSpos_sub_edge : S_pos ⊆ V_edge := by
        intro u hu_S
        obtain ⟨hu_T, hu_pos⟩ := Finset.mem_filter.mp hu_S
        have hu_Vmid : u ∈ V_mid := hT_sub_Vmid hu_T
        have hu_cl : pos_V u ∈ wtClosedHomTet r_mid := (hPos_bdry u hu_Vmid).1
        have hu_i : mheTetFaceCoord i (pos_V u) = (1 - r_mid) / 4 :=
          (Finset.mem_filter.mp (hsub_Vf hu_T)).2
        have hu_o : mheTetFaceCoord o (pos_V u) = (1 - r_mid) / 4 := by
          have hge_u := (hClosed_iff _).mp hu_cl o
          by_contra hne
          have hgt_u : (1 - r_mid) / 4 < mheTetFaceCoord o (pos_V u) := lt_of_le_of_ne hge_u (Ne.symm hne)
          have hsum_o : mheTetFaceCoord o m_ab = ∑ v : Fin N, w_τ v * mheTetFaceCoord o (pos_V v) := by
            rw [← hw_τ_pos_sum]; exact hFace_comb o w_τ pos_V hw_τ_simp.2.1
          have hlt_sum : ∑ v : Fin N, w_τ v * ((1 - r_mid) / 4) <
              ∑ v : Fin N, w_τ v * mheTetFaceCoord o (pos_V v) := by
            refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, Finset.mem_univ u,
              mul_lt_mul_of_pos_left hgt_u hu_pos⟩
            by_cases hwv : w_τ v = 0
            · simp [hwv]
            · have hv_T : v ∈ T_τ := by by_contra hn; exact hwv (hw_τ_simp.2.2 v hn)
              exact mul_le_mul_of_nonneg_left
                ((hClosed_iff _).mp (hPos_bdry v (hT_sub_Vmid hv_T)).1 o) (hw_τ_simp.1 v)
          rw [← Finset.sum_mul, hw_τ_simp.2.1, one_mul, ← hsum_o, hm_o] at hlt_sum
          exact lt_irrefl _ hlt_sum
        exact (@Finset.mem_filter _ _ (Classical.decPred _) V_mid u).mpr
          ⟨hu_Vmid, (hEseg_char (pos_V u)).1.mpr ⟨hu_cl, hu_i, hu_o⟩⟩

      let f_hi : Fin N → ℝ := fun u => mheTetFaceCoord hi (pos_V u)
      obtain ⟨u_min, hu_min_S, hMin⟩ := Finset.exists_min_image S_pos f_hi hSpos_ne
      obtain ⟨u_max, hu_max_S, hMax⟩ := Finset.exists_max_image S_pos f_hi hSpos_ne
      have hm_hi_sum : mheTetFaceCoord hi m_ab = ∑ u ∈ S_pos, w_τ u * f_hi u := by
        rw [← hw_τ_pos_sum, hFace_comb hi w_τ pos_V hw_τ_simp.2.1]
        exact (Finset.sum_subset (Finset.subset_univ _)
          (fun u _ hu => by rw [hZero_not_S u hu, zero_mul])).symm
      have hf_min_le_m : f_hi u_min ≤ mheTetFaceCoord hi m_ab := by
        rw [hm_hi_sum]
        calc f_hi u_min = (∑ u ∈ S_pos, w_τ u) * f_hi u_min := by rw [hSum_Spos, one_mul]
          _ = ∑ u ∈ S_pos, w_τ u * f_hi u_min := Finset.sum_mul _ _ _
          _ ≤ ∑ u ∈ S_pos, w_τ u * f_hi u :=
              Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hMin u hu) (hw_τ_simp.1 u)
      have hm_le_f_max : mheTetFaceCoord hi m_ab ≤ f_hi u_max := by
        rw [hm_hi_sum]
        calc ∑ u ∈ S_pos, w_τ u * f_hi u
            ≤ ∑ u ∈ S_pos, w_τ u * f_hi u_max :=
              Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hMax u hu) (hw_τ_simp.1 u)
          _ = (∑ u ∈ S_pos, w_τ u) * f_hi u_max := (Finset.sum_mul _ _ _).symm
          _ = f_hi u_max := by rw [hSum_Spos, one_mul]
      have hf_min_lt_b : f_hi u_min < f_hi b := by dsimp [f_hi] at *; linarith [hm_hi, hab_lt]
      have ha_lt_f_max : f_hi a < f_hi u_max := by dsimp [f_hi] at *; linarith [hm_hi, hab_lt]
      have hf_min_le_a : f_hi u_min ≤ f_hi a := by
        by_contra hgt; push_neg at hgt
        exact hConsec u_min (hSpos_sub_edge hu_min_S) ⟨hgt, hf_min_lt_b⟩
      have hf_b_le_max : f_hi b ≤ f_hi u_max := by
        by_contra hlt; push_neg at hlt
        exact hConsec u_max (hSpos_sub_edge hu_max_S) ⟨ha_lt_f_max, hlt⟩
      have hf_min_lt_max : f_hi u_min < f_hi u_max :=
        lt_of_le_of_lt hf_min_le_a (lt_of_lt_of_le hab_lt hf_b_le_max)
      have hu_ne : u_min ≠ u_max := fun h => by rw [h] at hf_min_lt_max; exact lt_irrefl _ hf_min_lt_max

      have hCollin_eq : ∀ x ∈ V_edge, ∀ α : ℝ,
          f_hi x = (1 - α) * f_hi u_min + α * f_hi u_max →
          pos_V x = (1 - α) • pos_V u_min + α • pos_V u_max := by
        intro x hx_edge α hfx
        have hx_seg := (@Finset.mem_filter _ _ (Classical.decPred _) V_mid x).mp hx_edge |>.2
        have hmin_seg := (@Finset.mem_filter _ _ (Classical.decPred _) V_mid u_min).mp
          (hSpos_sub_edge hu_min_S) |>.2
        have hmax_seg := (@Finset.mem_filter _ _ (Classical.decPred _) V_mid u_max).mp
          (hSpos_sub_edge hu_max_S) |>.2
        have eq_x := (hEseg_char (pos_V x)).2 hx_seg
        have eq_min := (hEseg_char (pos_V u_min)).2 hmin_seg
        have eq_max := (hEseg_char (pos_V u_max)).2 hmax_seg
        dsimp only at eq_x eq_min eq_max
        rw [← eq_x, ← eq_min, ← eq_max]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (f_hi x - (1 - r_mid) / 4) / r_mid) * (wtHomTetVert r_mid lo) j +
               ((f_hi x - (1 - r_mid) / 4) / r_mid) * (wtHomTetVert r_mid hi) j =
               (1 - α) * ((1 - (f_hi u_min - (1 - r_mid) / 4) / r_mid) * (wtHomTetVert r_mid lo) j +
                          ((f_hi u_min - (1 - r_mid) / 4) / r_mid) * (wtHomTetVert r_mid hi) j) +
               α * ((1 - (f_hi u_max - (1 - r_mid) / 4) / r_mid) * (wtHomTetVert r_mid lo) j +
                    ((f_hi u_max - (1 - r_mid) / 4) / r_mid) * (wtHomTetVert r_mid hi) j)
        rw [hfx]
        field_simp [hrmid_ne]
        ring

      have hSingle_in_dom : ∀ x ∈ V_mid,
          (∃ q_x ∈ tets, Pi.single x (1 : ℝ) ∈ zhSimplexCarrier N (zhTetFinset q_x)) ∧
          (∀ u : Fin N, 0 < (Pi.single x (1 : ℝ) : Fin N → ℝ) u → u ∈ V_mid) := by
        intro x hxV
        obtain ⟨q_x, hq_x, hx_in⟩ := hVcov x hxV
        refine ⟨⟨q_x, hq_x, fun u => ?_, by simp, fun u hu => ?_⟩, fun u hu_pos => ?_⟩
        · by_cases h : u = x <;> simp [h]
        · have hne : u ≠ x := fun h => hu (h ▸ hx_in)
          simp [hne]
        · by_cases h : u = x
          · exact h ▸ hxV
          · simp [h] at hu_pos

      have hPair_in_dom : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
          let w2 : Fin N → ℝ := (1 - α) • Pi.single u_min 1 + α • Pi.single u_max 1
          (∃ q' ∈ tets, w2 ∈ zhSimplexCarrier N (zhTetFinset q')) ∧
          (∀ u : Fin N, 0 < w2 u → u ∈ V_mid) := by
        intro α hα0 hα1
        have hmin_T : u_min ∈ T_τ := (Finset.mem_filter.mp hu_min_S).1
        have hmax_T : u_max ∈ T_τ := (Finset.mem_filter.mp hu_max_S).1
        refine ⟨⟨q, hq, fun u => ?_, ?_, fun u hu => ?_⟩, fun u hu_pos => ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine add_nonneg ?_ ?_
          · by_cases h : u = u_min <;> simp [h]; linarith
          · by_cases h : u = u_max <;> simp [h, hα0]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
          ring
        · have hne1 : u ≠ u_min := fun h => hu (h ▸ hsub_q hmin_T)
          have hne2 : u ≠ u_max := fun h => hu (h ▸ hsub_q hmax_T)
          simp [hne1, hne2]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu_pos
          by_cases h1 : u = u_min
          · exact h1 ▸ hT_sub_Vmid hmin_T
          · by_cases h2 : u = u_max
            · exact h2 ▸ hT_sub_Vmid hmax_T
            · simp [h1, h2] at hu_pos

      have hsingle_sum_pos : ∀ x : Fin K_keep.n,
          ∑ u : Fin K_keep.n, ((Pi.single x (1 : ℝ) : Fin K_keep.n → ℝ) u) • pos_keep u = pos_keep x := by
        intro x
        rw [Finset.sum_eq_single x]
        · simp
        · intro u _ hne; simp [hne]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))

      let α_a : ℝ := (f_hi a - f_hi u_min) / (f_hi u_max - f_hi u_min)
      have hα_a0 : 0 ≤ α_a :=
        div_nonneg (by linarith) (le_of_lt (sub_pos.mpr hf_min_lt_max))
      have hα_a1 : α_a < 1 :=
        (div_lt_one (sub_pos.mpr hf_min_lt_max)).mpr (by linarith [hab_lt, hf_b_le_max])
      have hpos_a_eq : pos_V a = (1 - α_a) • pos_V u_min + α_a • pos_V u_max := by
        refine hCollin_eq a ha_edge α_a ?_
        dsimp [α_a]
        field_simp [ne_of_gt (sub_pos.mpr hf_min_lt_max)]
        ring
      have hw_a_eq : Pi.single a (1 : ℝ) =
          (1 - α_a) • Pi.single u_min 1 + α_a • Pi.single u_max 1 := by
        refine hInj_carr (hSingle_in_dom a ha_Vmid) (hPair_in_dom α_a hα_a0 (le_of_lt hα_a1)) ?_
        dsimp only
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
          mul_smul, ← Finset.smul_sum]
        rw [hsingle_sum_pos a, hsingle_sum_pos u_min, hsingle_sum_pos u_max]
        exact hpos_a_eq
      have ha_eq_min : a = u_min := by
        have heval := congrArg (fun w => w u_min) hw_a_eq
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, ↓reduceIte, hu_ne,
          smul_eq_mul, mul_one, mul_zero, add_zero] at heval
        by_contra hne
        rw [if_neg (Ne.symm hne)] at heval
        linarith

      let β_b : ℝ := (f_hi b - f_hi u_min) / (f_hi u_max - f_hi u_min)
      have hβ_b0 : 0 < β_b :=
        div_pos (by linarith [hf_min_le_a, hab_lt]) (sub_pos.mpr hf_min_lt_max)
      have hβ_b1 : β_b ≤ 1 :=
        (div_le_one (sub_pos.mpr hf_min_lt_max)).mpr (by linarith)
      have hpos_b_eq : pos_V b = (1 - β_b) • pos_V u_min + β_b • pos_V u_max := by
        refine hCollin_eq b hb_edge β_b ?_
        dsimp [β_b]
        field_simp [ne_of_gt (sub_pos.mpr hf_min_lt_max)]
        ring
      have hw_b_eq : Pi.single b (1 : ℝ) =
          (1 - β_b) • Pi.single u_min 1 + β_b • Pi.single u_max 1 := by
        refine hInj_carr (hSingle_in_dom b hb_Vmid) (hPair_in_dom β_b (le_of_lt hβ_b0) hβ_b1) ?_
        dsimp only
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
          mul_smul, ← Finset.smul_sum]
        rw [hsingle_sum_pos b, hsingle_sum_pos u_min, hsingle_sum_pos u_max]
        exact hpos_b_eq
      have hb_eq_max : b = u_max := by
        have heval := congrArg (fun w => w u_max) hw_b_eq
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, ↓reduceIte, hu_ne.symm,
          smul_eq_mul, mul_one, mul_zero, zero_add] at heval
        by_contra hne
        rw [if_neg (Ne.symm hne)] at heval
        linarith

      refine ⟨τ, hτ, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [ha_eq_min]; exact (Finset.mem_filter.mp hu_min_S).1
      · rw [hb_eq_max]; exact (Finset.mem_filter.mp hu_max_S).1

  obtain ⟨topTris, hInj_topTris, hTopTris_spec, hRidge_spec⟩ := hEngine3

  
  have hTetEmb_exp : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n) (y : R3),
      zhStdTetEmbed n t y =
        (1 - y 0 - y 1 - y 2) • Pi.single t.1 (1 : ℝ) +
        y 0 • Pi.single t.2.1 (1 : ℝ) +
        y 1 • Pi.single t.2.2.1 (1 : ℝ) +
        y 2 • Pi.single t.2.2.2 (1 : ℝ) :=
    fun _ _ _ => rfl

  have hSlot_img : ∀ (b : Bool) (j : Fin 4),
      ι₂_ext (Pi.single (if b then v_r2₂ j else v_r3₂ j) 1) =
        zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert (if b then r₂ else r₃) j) := by
    intro b j
    cases b
    · exact hOuterShell.2.2.2.2.1 j
    · exact hOuterShell.2.2.2.1 j

  refine ⟨V_mid, topTris, ?_, hVmid_iff, hSat_Vmid, hInj_pos_Vmid, hPos_Vmid,
    hInj_topTris, hTopTris_spec, hRidge_spec⟩
  intro q hq hMeet
  have hSub_q_α := hSub_α q hq hMeet
  refine ⟨hSub_q_α, ?_⟩
  obtain ⟨t_M, y₀, y₁, y₂, y₃, ht_M, hy0_eq, hy1_eq, hy2_eq, hy3_eq,
    _hy₀_tet, _hy₁_tet, _hy₂_tet, _hy₃_tet, hyq_open, hdet_y⟩ := hKeep_parent q hq
  let y_q : R3 := (1 / 4 : ℝ) • (y₀ + y₁ + y₂ + y₃)
  have hyq_open' : 0 < y_q 0 ∧ 0 < y_q 1 ∧ 0 < y_q 2 ∧ y_q 0 + y_q 1 + y_q 2 < 1 := hyq_open
  let w_b : Fin K_keep.n → ℝ :=
    (1 / 4 : ℝ) • (Pi.single q.1 1 + Pi.single q.2.1 1 + Pi.single q.2.2.1 1 + Pi.single q.2.2.2 1)
  have hw_b_simp : w_b ∈ zhSimplexCarrier K_keep.n (zhTetFinset q) := by
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [w_b, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)
      · by_cases h : i = q.1 <;> simp [h]
      · by_cases h : i = q.2.1 <;> simp [h]
      · by_cases h : i = q.2.2.1 <;> simp [h]
      · by_cases h : i = q.2.2.2 <;> simp [h]
    · simp only [w_b, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, Fintype.sum_pi_single']
      norm_num
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [w_b, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

  have hιkeep_wb : ι_keep w_b = zhStdTetEmbed M₂_ext.n t_M y_q := by
    dsimp only [w_b]
    rw [map_smul, map_add, map_add, map_add, hy0_eq, hy1_eq, hy2_eq, hy3_eq]
    simp only [hTetEmb_exp, y_q]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hEmb_yq_carr : zhStdTetEmbed M₂_ext.n t_M y_q ∈ M₂_ext.carrier := by
    refine ⟨t_M, ht_M, fun j => ?_, ?_, fun j hj => ?_⟩
    · rw [hTetEmb_exp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · refine mul_nonneg (by linarith [hyq_open'.2.2.2]) ?_
        by_cases h : j = t_M.1 <;> simp [h]
      · refine mul_nonneg (le_of_lt hyq_open'.1) ?_
        by_cases h : j = t_M.2.1 <;> simp [h]
      · refine mul_nonneg (le_of_lt hyq_open'.2.1) ?_
        by_cases h : j = t_M.2.2.1 <;> simp [h]
      · refine mul_nonneg (le_of_lt hyq_open'.2.2.1) ?_
        by_cases h : j = t_M.2.2.2 <;> simp [h]
    · rw [hTetEmb_exp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      ring
    · rw [hTetEmb_exp]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

  have hMem_ub : ι₂_ext (zhStdTetEmbed M₂_ext.n t_M y_q) ∈
      zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap := by
    rw [← hιkeep_wb]
    exact hSub_q_α ⟨ι_keep w_b, ⟨w_b, hw_b_simp, rfl⟩, rfl⟩
  rcases hMem_ub with ⟨u_b, hu_b_α, hu_b_eq⟩
  have hu_b_r3 : u_b ∈ wtClosedHomTet r₃ :=
    hClosedMonoHom hα_pos (le_of_lt hα_lt_r3) (hOpenSubClosedHom α_gap hu_b_α)
  have hu_b_not_r2 : u_b ∉ wtOpenHomTet r₂ := by
    intro hu_r2
    exact Set.disjoint_left.mp hDisj_M2_r2
      ⟨zhStdTetEmbed M₂_ext.n t_M y_q, hEmb_yq_carr, rfl⟩
      (hu_b_eq ▸ ⟨u_b, hu_r2, rfl⟩)

  obtain ⟨pat, hpat, lam, hlam_nn, hlam_sum, hlam_recon⟩ :=
    hShell_cov u_b ⟨hu_b_r3, hu_b_not_r2⟩
  let P0 := wtHomTetVert (if pat.2.2.2.2.1 then r₂ else r₃) pat.1
  let P1 := wtHomTetVert (if pat.2.2.2.2.2.1 then r₂ else r₃) pat.2.1
  let P2 := wtHomTetVert (if pat.2.2.2.2.2.2.1 then r₂ else r₃) pat.2.2.1
  let P3 := wtHomTetVert (if pat.2.2.2.2.2.2.2 then r₂ else r₃) pat.2.2.2.1
  let u0 := if pat.2.2.2.2.1 then v_r2₂ pat.1 else v_r3₂ pat.1
  let u1 := if pat.2.2.2.2.2.1 then v_r2₂ pat.2.1 else v_r3₂ pat.2.1
  let u2 := if pat.2.2.2.2.2.2.1 then v_r2₂ pat.2.2.1 else v_r3₂ pat.2.2.1
  let u3 := if pat.2.2.2.2.2.2.2 then v_r2₂ pat.2.2.2.1 else v_r3₂ pat.2.2.2.1
  let t_pat := (u0, u1, u2, u3)
  have ht_pat : t_pat ∈ M₂_ext.tets := hOuterShell.2.2.2.2.2.2.1 pat hpat
  let w_pat : Fin M₂_ext.n → ℝ :=
    lam 0 • Pi.single u0 1 + lam 1 • Pi.single u1 1 +
    lam 2 • Pi.single u2 1 + lam 3 • Pi.single u3 1
  have hw_pat_simp : w_pat ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t_pat) := by
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · simp only [w_pat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · by_cases h : j = u0 <;> simp [h, hlam_nn 0]
      · by_cases h : j = u1 <;> simp [h, hlam_nn 1]
      · by_cases h : j = u2 <;> simp [h, hlam_nn 2]
      · by_cases h : j = u3 <;> simp [h, hlam_nn 3]
    · simp only [w_pat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      rw [Fin.sum_univ_four] at hlam_sum
      exact hlam_sum
    · simp only [t_pat, zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [w_pat, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

  have hι2_wpat : ι₂_ext w_pat = zhStdTetEmbed W₁₁.n t₀ u_b := by
    dsimp only [w_pat, u0, u1, u2, u3]
    simp only [map_add, map_smul, hSlot_img]
    let Ps : Fin 4 → R3 := ![P0, P1, P2, P3]
    have hSum_eq :
        lam 0 • zhStdTetEmbed W₁₁.n t₀ P0 + lam 1 • zhStdTetEmbed W₁₁.n t₀ P1 +
        lam 2 • zhStdTetEmbed W₁₁.n t₀ P2 + lam 3 • zhStdTetEmbed W₁₁.n t₀ P3 =
          ∑ r : Fin 4, lam r • zhStdTetEmbed W₁₁.n t₀ (Ps r) := by
      rw [Fin.sum_univ_four]; simp [Ps, add_assoc]
    rw [hSum_eq, hEmb_comb lam Ps hlam_sum, Fin.sum_univ_four]
    exact congrArg (zhStdTetEmbed W₁₁.n t₀) (by simpa [Ps, add_assoc] using hlam_recon)

  have hw_pat_eq : w_pat = zhStdTetEmbed M₂_ext.n t_M y_q :=
    hInj_ι2 ⟨t_pat, ht_pat, hw_pat_simp⟩ hEmb_yq_carr (hι2_wpat.trans hu_b_eq)

  have hSub_tM_tpat : zhTetFinset t_M ⊆ zhTetFinset t_pat := by
    intro x hx
    have hb0 : 0 < 1 - y_q 0 - y_q 1 - y_q 2 := by linarith [hyq_open'.2.2.2]
    have hb1 : 0 < y_q 0 := hyq_open'.1
    have hb2 : 0 < y_q 1 := hyq_open'.2.1
    have hb3 : 0 < y_q 2 := hyq_open'.2.2.1
    have hx_pos : 0 < zhStdTetEmbed M₂_ext.n t_M y_q x := by
      rw [hTetEmb_exp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hn0 : 0 ≤ (Pi.single t_M.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
        by_cases h : x = t_M.1 <;> simp [h]
      have hn1 : 0 ≤ (Pi.single t_M.2.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
        by_cases h : x = t_M.2.1 <;> simp [h]
      have hn2 : 0 ≤ (Pi.single t_M.2.2.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
        by_cases h : x = t_M.2.2.1 <;> simp [h]
      have hn3 : 0 ≤ (Pi.single t_M.2.2.2 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
        by_cases h : x = t_M.2.2.2 <;> simp [h]
      have hp0 : 0 ≤ (1 - y_q 0 - y_q 1 - y_q 2) * (Pi.single t_M.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x :=
        mul_nonneg (le_of_lt hb0) hn0
      have hp1 : 0 ≤ y_q 0 * (Pi.single t_M.2.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x :=
        mul_nonneg (le_of_lt hb1) hn1
      have hp2 : 0 ≤ y_q 1 * (Pi.single t_M.2.2.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x :=
        mul_nonneg (le_of_lt hb2) hn2
      have hp3 : 0 ≤ y_q 2 * (Pi.single t_M.2.2.2 (1 : ℝ) : Fin M₂_ext.n → ℝ) x :=
        mul_nonneg (le_of_lt hb3) hn3
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx_eq | hx_eq | hx_eq | hx_eq
      · have hpos0 : 0 < (1 - y_q 0 - y_q 1 - y_q 2) * (Pi.single t_M.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
          simp [hx_eq, hb0]
        linarith
      · have hpos1 : 0 < y_q 0 * (Pi.single t_M.2.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
          simp [hx_eq, hb1]
        linarith
      · have hpos2 : 0 < y_q 1 * (Pi.single t_M.2.2.1 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
          simp [hx_eq, hb2]
        linarith
      · have hpos3 : 0 < y_q 2 * (Pi.single t_M.2.2.2 (1 : ℝ) : Fin M₂_ext.n → ℝ) x := by
          simp [hx_eq, hb3]
        linarith
    rw [← hw_pat_eq] at hx_pos
    by_contra hnot
    linarith [hw_pat_simp.2.2 x hnot]

  have hSet_eq : zhTetFinset t_M = zhTetFinset t_pat :=
    Finset.eq_of_subset_of_card_le hSub_tM_tpat
      (by rw [hMan_M2.2.2.1 t_M ht_M, hMan_M2.2.2.1 t_pat ht_pat])
  have ht_eq : t_M = t_pat :=
    List.inj_on_of_nodup_map hMan_M2.2.1 ht_M ht_pat hSet_eq

  have hMap_tpat : ∀ y : R3,
      mheTetReadout t₀ (ι₂_ext (zhStdTetEmbed M₂_ext.n t_pat y)) =
        (1 - y 0 - y 1 - y 2) • P0 + y 0 • P1 + y 1 • P2 + y 2 • P3 := by
    intro y
    rw [hTetEmb_exp]
    dsimp only [t_pat, u0, u1, u2, u3]
    simp only [map_add, map_smul, hSlot_img, hRead_emb] <;> rfl

  have hp0 : pos_keep q.1 = (1 - y₀ 0 - y₀ 1 - y₀ 2) • P0 + y₀ 0 • P1 + y₀ 1 • P2 + y₀ 2 • P3 := by
    change mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single q.1 1))) = _
    rw [hy0_eq, ht_eq]; exact hMap_tpat y₀
  have hp1 : pos_keep q.2.1 = (1 - y₁ 0 - y₁ 1 - y₁ 2) • P0 + y₁ 0 • P1 + y₁ 1 • P2 + y₁ 2 • P3 := by
    change mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single q.2.1 1))) = _
    rw [hy1_eq, ht_eq]; exact hMap_tpat y₁
  have hp2 : pos_keep q.2.2.1 = (1 - y₂ 0 - y₂ 1 - y₂ 2) • P0 + y₂ 0 • P1 + y₂ 1 • P2 + y₂ 2 • P3 := by
    change mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single q.2.2.1 1))) = _
    rw [hy2_eq, ht_eq]; exact hMap_tpat y₂
  have hp3 : pos_keep q.2.2.2 = (1 - y₃ 0 - y₃ 1 - y₃ 2) • P0 + y₃ 0 • P1 + y₃ 1 • P2 + y₃ 2 • P3 := by
    change mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single q.2.2.2 1))) = _
    rw [hy3_eq, ht_eq]; exact hMap_tpat y₃
  change 0 < det3Vec (pos_keep q.2.1 - pos_keep q.1)
    (pos_keep q.2.2.1 - pos_keep q.1) (pos_keep q.2.2.2 - pos_keep q.1)
  rw [hp0, hp1, hp2, hp3, hDet_mul P0 P1 P2 P3 y₀ y₁ y₂ y₃]
  exact mul_pos (hShell_det pat hpat) hdet_y


theorem mhe_cap_stars_and_lid_faces : ∀ (W₁₁ M₂_ext K_keep : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (r₂ r₃ r_mid α_gap d_buf δ_mesh : ℝ)
      (cells_E' : List PolyCell3)
      (K₀ : ZHLoopMan3 M₂_ext.n)
      (emb : Fin K_keep.n → Fin K₀.n)
      (ι_keep : (Fin K_keep.n → ℝ) →ₗ[ℝ] (Fin M₂_ext.n → ℝ))
      (V_mid : Finset (Fin K_keep.n)),
      0 < δ_mesh →
      δ_mesh ≤ d_buf / 4 →
      IsClosed T_mer →
      IsClosed S_mid₂ →
      Disjoint T_mer S_mid₂ →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      ContinuousOn E_Δ (closedCube3 1) →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      IsMHEPreparedHandleData W₁₁ M₂_ext t₀ ι₂_ext E_Δ r₂ r₃ α_gap d_buf cells_E' →
      IsMHERefinedOuterLoopData W₁₁ M₂_ext t₀ ι₂_ext E_Δ r_mid δ_mesh cells_E' K₀ →
      Function.Injective emb →
      (∀ v : Fin K_keep.n, ∃ q ∈ K_keep.tets, v ∈ zhTetFinset q) →
      (∀ q ∈ K_keep.tets, (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) ∈ K₀.tets) →
      (∀ x : Fin K_keep.n → ℝ, ι_keep x = K₀.baseMap (wtPushBaryLin emb x)) →
      Set.InjOn ι_keep K_keep.carrier →
      ι_keep '' K_keep.carrier ⊆
        M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}) →
      E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ |u 2|} ⊆ ι_keep '' K_keep.carrier →
      (∀ v : Fin K_keep.n, v ∉ V_mid →
        ι_keep (Pi.single v 1) ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8} →
        (∀ q₀ ∈ K₀.tets, emb v ∈ tetFinset q₀ →
          ∃ q ∈ K_keep.tets, q₀ = (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2)) ∧
        Disjoint (K₀.baseMap '' K₀.closedStar (emb v)) S_mid₂) →
      ∃ (L_keep : Fin K_keep.n → ((Fin K_keep.n → ℝ) →ₗ[ℝ] R3))
        (f_neg_keep f_pos_keep : Finset (Fin K_keep.n))
        (U_neg₀ U_neg₁ U_neg₂ U_pos₀ U_pos₁ U_pos₂ : R3)
        (A_fn_keep A_fp_keep : R3 →ᵃ[ℝ] (Fin K_keep.n → ℝ)),
        let S_out_target : Set (Fin M₂_ext.n → ℝ) :=
          (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2})) ∪
            (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})
        (∀ w ∈ K_keep.carrier, ι_keep w ∈ S_out_target →
          ∀ v : Fin K_keep.n, 0 < w v → ι_keep (Pi.single v 1) ∈ S_out_target) ∧
        (∀ v : Fin K_keep.n, v ∉ V_mid →
          L_keep v (Pi.single v 1) = 0 ∧
          Set.InjOn (L_keep v) (K_keep.closedStar v) ∧
          (ι_keep (Pi.single v 1) ∉ S_out_target →
            ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_keep v '' K_keep.closedStar v) ∧
          (ι_keep (Pi.single v 1) ∈ S_out_target →
            (∀ w ∈ K_keep.closedStar v,
              0 ≤ (L_keep v w) 2 ∧ ((L_keep v w) 2 = 0 ↔ ι_keep w ∈ S_out_target)) ∧
            ∃ r : ℝ, 0 < r ∧
              {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_keep v '' K_keep.closedStar v)) ∧
        f_neg_keep.card = 3 ∧
        (∃ q ∈ K_keep.tets, f_neg_keep ⊆ zhTetFinset q) ∧
        (∀ k : Fin 3, let U := ![U_neg₀, U_neg₁, U_neg₂] k;
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = -(1 / 2 : ℝ)) ∧
        det2D (U_neg₁ 0 - U_neg₀ 0, U_neg₁ 1 - U_neg₀ 1)
          (U_neg₂ 0 - U_neg₀ 0, U_neg₂ 1 - U_neg₀ 1) ≠ 0 ∧
        ι_keep '' zhSimplexCarrier K_keep.n f_neg_keep =
          E_Δ '' convexHull ℝ {U_neg₀, U_neg₁, U_neg₂} ∧
        (∀ u ∈ convexHull ℝ {U_neg₀, U_neg₁, U_neg₂},
          A_fn_keep u ∈ zhSimplexCarrier K_keep.n f_neg_keep ∧ ι_keep (A_fn_keep u) = E_Δ u) ∧
        f_pos_keep.card = 3 ∧
        (∃ q ∈ K_keep.tets, f_pos_keep ⊆ zhTetFinset q) ∧
        (∀ k : Fin 3, let U := ![U_pos₀, U_pos₁, U_pos₂] k;
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = (1 / 2 : ℝ)) ∧
        det2D (U_pos₁ 0 - U_pos₀ 0, U_pos₁ 1 - U_pos₀ 1)
          (U_pos₂ 0 - U_pos₀ 0, U_pos₂ 1 - U_pos₀ 1) ≠ 0 ∧
        ι_keep '' zhSimplexCarrier K_keep.n f_pos_keep =
          E_Δ '' convexHull ℝ {U_pos₀, U_pos₁, U_pos₂} ∧
        (∀ u ∈ convexHull ℝ {U_pos₀, U_pos₁, U_pos₂},
          A_fp_keep u ∈ zhSimplexCarrier K_keep.n f_pos_keep ∧ ι_keep (A_fp_keep u) = E_Δ u) :=
by
  classical
  intro W₁₁ M₂_ext K_keep t₀ ι₂_ext T_mer S_mid₂ E_Δ
    r₂ r₃ r_mid α_gap d_buf δ_mesh cells_E' K₀ emb ι_keep V_mid
    _hδ_pos hδ_dbuf hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext
    hEΔ_cont hEΔ_inj _hEΔ_sub hEΔ_bdry hEΔ_rim hPrep hRef
    hEmb_inj hKeep_vcov hKeepTet_in_K0 hιkeep_eq_push
    hInj_ιkeep hSub_ιkeep_Rexc hCap_in_keep hClass1_clear

  let S_out_target : Set (Fin M₂_ext.n → ℝ) :=
    (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2})) ∪
      (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})

  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i; fin_cases i <;> assumption

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ h0 h1 h2
    change Continuous ((WithLp.toLp 2) ∘ fun x : R3 => fun i : Fin 3 =>
      if i.val = 0 then f₀ x else if i.val = 1 then f₁ x else f₂ x)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> assumption

  have hd_buf_pos : 0 < d_buf := hPrep.2.2.2.2.2.1
  have hSep_58_12 := hPrep.2.2.2.2.2.2.2.1
  have hUnfold_all := hPrep.2.2.2.2.2.2.2.2.1
  have hPart_cells := hPrep.2.2.2.2.2.2.2.2.2.1
  have hPrep_cells := hPrep.2.2.2.2.2.2.2.2.2.2

  rcases hRef with ⟨hRaw, _hRef_parent, _hRef_rmid, _hRef_band, hRef_cell⟩
  rcases hRaw with ⟨_hK0_ne, _hK0_nodup, hK0_card4, _hK0_vcov, _hK0_ori,
    _hK0_inj, _hK0_img, hK0_mesh, hK0_stars⟩

  have hCell_sub_cube : ∀ H ∈ cells_E', polyCellSet H ⊆ closedCube3 1 := by
    intro H hH x hx
    rw [hPart_cells.2.2]
    exact ⟨H, hH, hx⟩

  have hCell_comb4 : ∀ {H : PolyCell3} {p : Fin 4 → R3} {d : Fin 4 → ℝ},
      (∀ k : Fin 4, p k ∈ polyCellSet H) →
      (∀ k : Fin 4, 0 ≤ d k) →
      (∑ k : Fin 4, d k) = 1 →
      (∑ k : Fin 4, d k • p k) ∈ polyCellSet H := by
    intro H p d hp hd_nn hd_sum r hr
    rw [inner_sum]
    calc ∑ k : Fin 4, inner ℝ r.1 (d k • p k)
        = ∑ k : Fin 4, d k * inner ℝ r.1 (p k) := by
          refine Finset.sum_congr rfl fun k _ => real_inner_smul_right r.1 (p k) (d k)
      _ ≤ ∑ k : Fin 4, d k * r.2 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hp k r hr) (hd_nn k)
      _ = (∑ k : Fin 4, d k) * r.2 := (Finset.sum_mul _ _ _).symm
      _ = r.2 := by rw [hd_sum, one_mul]

  have hPush_emb_apply : ∀ (x : Fin K_keep.n → ℝ) (u : Fin K_keep.n),
      wtPushBaryLin emb x (emb u) = x u := by
    intro x u
    change (∑ i ∈ Finset.univ.filter (fun i => emb i = emb u), x i) = x u
    have hFilt : Finset.univ.filter (fun i => emb i = emb u) = {u} := by
      ext i; simp [hEmb_inj.eq_iff]
    rw [hFilt, Finset.sum_singleton]

  have hPush_emb_inj : Function.Injective (wtPushBaryLin emb) := by
    intro x₁ x₂ hEq
    ext u
    rw [← hPush_emb_apply x₁ u, ← hPush_emb_apply x₂ u, hEq]

  have hPush_single : ∀ u : Fin K_keep.n,
      wtPushBaryLin emb (Pi.single u 1) = Pi.single (emb u) 1 := by
    intro u
    ext j
    change (∑ i ∈ Finset.univ.filter (fun i => emb i = j),
      (Pi.single u (1 : ℝ) : Fin K_keep.n → ℝ) i) =
      (Pi.single (emb u) (1 : ℝ) : Fin K₀.n → ℝ) j
    by_cases hj : emb u = j
    · subst hj
      have hFilt : Finset.univ.filter (fun i => emb i = emb u) = {u} := by
        ext i; simp [hEmb_inj.eq_iff]
      rw [hFilt, Finset.sum_singleton, Pi.single_eq_same, Pi.single_eq_same]
    · have hzero : ∑ i ∈ Finset.univ.filter (fun i => emb i = j),
          (Pi.single u (1 : ℝ) : Fin K_keep.n → ℝ) i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hiu : i ≠ u := fun h => hj (h ▸ (Finset.mem_filter.mp hi).2)
        simp [hiu]
      rw [hzero, Pi.single_eq_of_ne (Ne.symm hj)]

  have hBaseMap_single : ∀ w : Fin K₀.n, K₀.baseMap (Pi.single w 1) = K₀.baseVert w := by
    intro w
    dsimp [ZHLoopMan3.baseMap]
    simp [Pi.single_apply]

  have hιkeep_single : ∀ u : Fin K_keep.n, ι_keep (Pi.single u 1) = K₀.baseVert (emb u) := by
    intro u
    rw [hιkeep_eq_push, hPush_single, hBaseMap_single]

  have hSingle_mem_simp : ∀ {n : ℕ} {s : Finset (Fin n)} (u : Fin n),
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hus
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = u <;> simp [h]
    · simp
    · have hne : i ≠ u := fun h => hi (h ▸ hus)
      simp [hne]

  have hSingle_in_keep : ∀ v : Fin K_keep.n, Pi.single v (1 : ℝ) ∈ K_keep.carrier := by
    intro v
    obtain ⟨q, hq, hvq⟩ := hKeep_vcov v
    exact ⟨q, hq, hSingle_mem_simp v hvq⟩

  have hPushSimp_emb : ∀ f : Finset (Fin K_keep.n),
      wtPushBaryLin emb '' zhSimplexCarrier K_keep.n f = simplexCarrier K₀.n (f.image emb) := by
    intro f
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i
        exact Finset.sum_nonneg (fun i _ => hx.1 i)
      · change (∑ j : Fin K₀.n, ∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i) = 1
        rw [← Finset.sum_biUnion]
        · have hUniv : (Finset.univ : Finset (Fin K₀.n)).biUnion
              (fun j => Finset.univ.filter (fun i => emb i = j)) = Finset.univ := by
            ext i; simp
          rw [hUniv]; exact hx.2.1
        · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
          have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
          have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
          exact False.elim (hne (h1.symm.trans h2))
      · intro j hj
        change (∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i) = 0
        refine Finset.sum_eq_zero fun i hi => hx.2.2 i (fun hif => ?_)
        have hij := (Finset.mem_filter.mp hi).2
        exact hj (hij ▸ Finset.mem_image_of_mem emb hif)
    · intro hz
      let x : Fin K_keep.n → ℝ := fun i => z (emb i)
      have hx_mem : x ∈ zhSimplexCarrier K_keep.n f := by
        refine ⟨fun i => hz.1 (emb i), ?_, ?_⟩
        · have hSum : ∑ i : Fin K_keep.n, x i = ∑ j : Fin K₀.n, z j := by
            refine Fintype.sum_of_injective emb hEmb_inj x z (fun j hj => ?_) (fun _ => rfl)
            refine hz.2.2 j (fun hjf => ?_)
            rcases Finset.mem_image.mp hjf with ⟨i, _, rfl⟩
            exact hj ⟨i, rfl⟩
          exact hSum.trans hz.2.1
        · intro i hif
          exact hz.2.2 (emb i) (fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨i', hi'f, hEq⟩
            exact hif (hEmb_inj hEq ▸ hi'f))
      refine ⟨x, hx_mem, ?_⟩
      ext j
      change (∑ i ∈ Finset.univ.filter (fun i => emb i = j), z (emb i)) = z j
      by_cases hex : ∃ i₀ : Fin K_keep.n, emb i₀ = j
      · obtain ⟨i₀, rfl⟩ := hex
        have hFilt : Finset.univ.filter (fun i => emb i = emb i₀) = {i₀} := by
          ext i; simp [hEmb_inj.eq_iff]
        rw [hFilt, Finset.sum_singleton]
      · have hex' : ∀ i : Fin K_keep.n, emb i ≠ j := fun i h => hex ⟨i, h⟩
        have hFilt : Finset.univ.filter (fun i => emb i = j) = ∅ := by
          ext i; simp [hex' i]
        rw [hFilt, Finset.sum_empty]
        refine (hz.2.2 j (fun hjf => ?_)).symm
        rcases Finset.mem_image.mp hjf with ⟨i, _, hi_eq⟩
        exact hex' i hi_eq

  have hTetFinset_image_emb : ∀ q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n,
      (zhTetFinset q).image emb = tetFinset (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) := by
    intro q; ext u; simp [zhTetFinset, tetFinset]

  have hKeep_card4 : ∀ q ∈ K_keep.tets, (zhTetFinset q).card = 4 := by
    intro q hq
    rw [← Finset.card_image_of_injective _ hEmb_inj, hTetFinset_image_emb]
    exact hK0_card4 _ (hKeepTet_in_K0 q hq)

  let q_slot : (Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n) → Fin 4 → Fin K_keep.n :=
    fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2]

  have hSlot_img : ∀ q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n,
      (Finset.univ : Finset (Fin 4)).image (q_slot q) = zhTetFinset q := by
    intro q
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [q_slot]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

  have hSlot_inj : ∀ q ∈ K_keep.tets, Function.Injective (q_slot q) := by
    intro q hq k₁ k₂ hEq
    by_contra hne
    have hSub : zhTetFinset q ⊆ (Finset.univ.erase k₂).image (q_slot q) := by
      rw [← hSlot_img q]
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
      by_cases hk : k = k₂
      · subst hk
        rw [← hEq]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₁⟩)
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have hCard_le : (zhTetFinset q).card ≤ 3 :=
      le_trans (Finset.card_le_card hSub)
        (le_trans Finset.card_image_le (by simp))
    have hCard4 := hKeep_card4 q hq
    omega

  have hSimp_sum_slot : ∀ {q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n},
      q ∈ K_keep.tets → ∀ w ∈ zhSimplexCarrier K_keep.n (zhTetFinset q),
        (∑ k : Fin 4, w (q_slot q k)) = 1 ∧
        w = ∑ k : Fin 4, w (q_slot q k) • Pi.single (q_slot q k) (1 : ℝ) := by
    intro q hq w hw
    have hSum_sub : ∑ u ∈ zhTetFinset q, w u = ∑ u : Fin K_keep.n, w u :=
      Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw.2.2 u hu)
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_image (fun k₁ _ k₂ _ h => hSlot_inj q hq h), hSlot_img q, hSum_sub]
      exact hw.2.1
    · ext i
      let g : Fin K_keep.n → ℝ := fun u => (w u • (Pi.single u (1 : ℝ) : Fin K_keep.n → ℝ)) i
      have hRhs : (∑ k : Fin 4, w (q_slot q k) • (Pi.single (q_slot q k) (1 : ℝ) : Fin K_keep.n → ℝ)) i =
          ∑ k : Fin 4, g (q_slot q k) := by
        simp [g, Finset.sum_apply]
      rw [hRhs, ← Finset.sum_image (fun k₁ _ k₂ _ h => hSlot_inj q hq h), hSlot_img q]
      have hFull : ∑ u ∈ zhTetFinset q, g u = ∑ u : Fin K_keep.n, g u := by
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        simp [g, hw.2.2 u hu]
      rw [hFull]
      simp [g, Pi.single_apply]

  have hSlotComb_mem : ∀ (q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n)
      (d : Fin 4 → ℝ),
      (∀ k : Fin 4, 0 ≤ d k) → (∑ k : Fin 4, d k) = 1 →
      (∑ k : Fin 4, d k • Pi.single (q_slot q k) (1 : ℝ)) ∈
        zhSimplexCarrier K_keep.n (zhTetFinset q) := by
    intro q d hd_nn hd_sum
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun k _ => mul_nonneg (hd_nn k) ?_
      by_cases h : i = q_slot q k <;> simp [h]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ k : Fin 4,
          (∑ i : Fin K_keep.n, d k * (Pi.single (q_slot q k) (1 : ℝ) : Fin K_keep.n → ℝ) i) = d k := by
        intro k
        rw [← Finset.mul_sum]
        simp
      simp_rw [h1]
      exact hd_sum
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : i ≠ q_slot q k := by
        rintro rfl
        exact hi (hSlot_img q ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      simp [hne]

  
  have hCapTetLift : ∀ q ∈ K_keep.tets, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ((ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ∩
        (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2 ∧ σ * u 2 ≤ 5 / 8})).Nonempty →
      ∃ (H : PolyCell3) (p : Fin 4 → R3),
        H ∈ cells_E' ∧
        (∀ k : Fin 4, p k ∈ polyCellSet H) ∧
        (∀ u ∈ polyCellSet H, 1 / 2 ≤ σ * u 2) ∧
        det3Vec (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) ≠ 0 ∧
        (∀ k : Fin 4, ι_keep (Pi.single (q_slot q k) 1) = E_Δ (p k)) ∧
        (∀ d : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ d k) → (∑ k : Fin 4, d k) = 1 →
          ι_keep (∑ k : Fin 4, d k • Pi.single (q_slot q k) (1 : ℝ)) =
            E_Δ (∑ k : Fin 4, d k • p k)) := by
    intro q hq σ hσ hne_int
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    rcases hne_int with ⟨z_star, ⟨⟨w_star, hw_star, rfl⟩, ⟨u_star, ⟨hu_cube, hu_ge, hu_le⟩, hu_eq⟩⟩⟩
    let q₀ := (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2)
    have hq₀ : q₀ ∈ K₀.tets := hKeepTet_in_K0 q hq
    have hu_abs_le : |u_star 2| ≤ 5 / 8 := by
      rcases hσ with rfl | rfl
      · rw [one_mul] at hu_ge hu_le
        exact abs_le.mpr ⟨by linarith, hu_le⟩
      · rw [neg_one_mul] at hu_ge hu_le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hw0_mem : wtPushBaryLin emb w_star ∈ simplexCarrier K₀.n (tetFinset q₀) := by
      rw [← hTetFinset_image_emb, ← hPushSimp_emb]
      exact ⟨w_star, hw_star, rfl⟩
    have hne_K0 : ((K₀.baseMap '' simplexCarrier K₀.n (tetFinset q₀)) ∩
        (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8})).Nonempty := by
      refine ⟨ι_keep w_star, ⟨wtPushBaryLin emb w_star, hw0_mem, (hιkeep_eq_push w_star).symm⟩, ?_⟩
      exact ⟨u_star, ⟨hu_cube, hu_abs_le⟩, hu_eq⟩
    obtain ⟨H, p, hH_mem, hp_in_H, hDet_p, hp0, hp1, hp2, hp3, hBary_K0⟩ :=
      hRef_cell q₀ hq₀ hne_K0
    have hp_slot : ∀ k : Fin 4, ι_keep (Pi.single (q_slot q k) 1) = E_Δ (p k) := by
      intro k
      rw [hιkeep_single]
      fin_cases k
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
    have hBary_keep : ∀ d : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ d k) → (∑ k : Fin 4, d k) = 1 →
        ι_keep (∑ k : Fin 4, d k • Pi.single (q_slot q k) (1 : ℝ)) =
          E_Δ (∑ k : Fin 4, d k • p k) := by
      intro d hd_nn hd_sum
      rw [hιkeep_eq_push, map_sum]
      have hPush4 : ∑ k : Fin 4, wtPushBaryLin emb (d k • Pi.single (q_slot q k) (1 : ℝ)) =
          d 0 • Pi.single q₀.1 1 + d 1 • Pi.single q₀.2.1 1 +
          d 2 • Pi.single q₀.2.2.1 1 + d 3 • Pi.single q₀.2.2.2 1 := by
        rw [Fin.sum_univ_four]
        simp only [map_smul, hPush_single, q_slot, q₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
      rw [hPush4]
      have hd_sum4 : d 0 + d 1 + d 2 + d 3 = 1 := by rwa [← Fin.sum_univ_four]
      rw [hBary_K0 (d 0) (d 1) (d 2) (d 3) (hd_nn 0) (hd_nn 1) (hd_nn 2) (hd_nn 3) hd_sum4,
        Fin.sum_univ_four]
    have hAvoid_band : ∀ d : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ d k) → (∑ k : Fin 4, d k) = 1 →
        1 / 2 ≤ |(∑ k : Fin 4, d k • p k) 2| := by
      intro d hd_nn hd_sum
      by_contra hlt
      have hlt' : |(∑ k : Fin 4, d k • p k) 2| < 1 / 2 := lt_of_not_ge hlt
      let w_d := ∑ k : Fin 4, d k • Pi.single (q_slot q k) (1 : ℝ)
      have hw_d_carr : w_d ∈ K_keep.carrier := ⟨q, hq, hSlotComb_mem q d hd_nn hd_sum⟩
      have hNotIn := (hSub_ιkeep_Rexc ⟨w_d, hw_d_carr, rfl⟩).2
      rw [hBary_keep d hd_nn hd_sum] at hNotIn
      exact hNotIn ⟨∑ k : Fin 4, d k • p k,
        ⟨hCell_sub_cube H hH_mem (hCell_comb4 hp_in_H hd_nn hd_sum), hlt'⟩, rfl⟩
    obtain ⟨hw_star_sum, hw_star_exp⟩ := hSimp_sum_slot hq w_star hw_star
    let c_star : Fin 4 → ℝ := fun k => w_star (q_slot q k)
    have hc_star_nn : ∀ k : Fin 4, 0 ≤ c_star k := fun k => hw_star.1 (q_slot q k)
    have hu_star_eq_comb : u_star = ∑ k : Fin 4, c_star k • p k := by
      have hE_eq : E_Δ u_star = E_Δ (∑ k : Fin 4, c_star k • p k) := by
        rw [hu_eq]
        conv_lhs => rw [hw_star_exp]
        exact hBary_keep c_star hc_star_nn hw_star_sum
      exact hEΔ_inj hu_cube (hCell_sub_cube H hH_mem (hCell_comb4 hp_in_H hc_star_nn hw_star_sum)) hE_eq
    have hp_ge_half : ∀ k₀ : Fin 4, 1 / 2 ≤ σ * (p k₀) 2 := by
      intro k₀
      by_contra hlt
      have hlt' : σ * (p k₀) 2 < 1 / 2 := lt_of_not_ge hlt
      let d_k0 : Fin 4 → ℝ := Pi.single k₀ (1 : ℝ)
      have hd_k0_nn : ∀ k : Fin 4, 0 ≤ d_k0 k := by
        intro k; dsimp [d_k0]; by_cases h : k = k₀ <;> simp [h]
      have hd_k0_sum : (∑ k : Fin 4, d_k0 k) = 1 := by
        dsimp [d_k0]; simp
      have hpk0_abs : 1 / 2 ≤ |(p k₀) 2| := by
        have h1 := hAvoid_band d_k0 hd_k0_nn hd_k0_sum
        have hEq : (∑ k : Fin 4, d_k0 k • p k) = p k₀ := by
          dsimp [d_k0]; simp [Pi.single_apply]
        rwa [hEq] at h1
      have hσ_pk0_abs : 1 / 2 ≤ |σ * (p k₀) 2| := by
        rwa [abs_mul, hσ_abs, one_mul]
      have hpk0_le_neg : σ * (p k₀) 2 ≤ -(1 / 2) := by
        rcases le_abs.mp hσ_pk0_abs with h1 | h2
        · linarith
        · linarith
      let a : ℝ := σ * u_star 2
      let b : ℝ := σ * (p k₀) 2
      have ha : 1 / 2 ≤ a := hu_ge
      have hb : b ≤ -(1 / 2) := hpk0_le_neg
      have hab_pos : 0 < a - b := by linarith
      have hab_ne : a - b ≠ 0 := ne_of_gt hab_pos
      let θ : ℝ := a / (a - b)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hab_pos)
      have h1θ0 : 0 ≤ 1 - θ := by
        have hEq : 1 - θ = (-b) / (a - b) := by dsimp [θ]; field_simp [hab_ne]; ring
        rw [hEq]
        exact div_nonneg (by linarith) (le_of_lt hab_pos)
      let d_seg : Fin 4 → ℝ := fun k => (1 - θ) * c_star k + θ * d_k0 k
      have hd_seg_nn : ∀ k : Fin 4, 0 ≤ d_seg k := fun k =>
        add_nonneg (mul_nonneg h1θ0 (hc_star_nn k)) (mul_nonneg hθ0 (hd_k0_nn k))
      have hd_seg_sum : (∑ k : Fin 4, d_seg k) = 1 := by
        dsimp [d_seg]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw_star_sum, hd_k0_sum]
        ring
      have hComb_z : (∑ k : Fin 4, d_seg k • p k) 2 = 0 := by
        have hExpand : (∑ k : Fin 4, d_seg k • p k) = (1 - θ) • u_star + θ • p k₀ := by
          rw [hu_star_eq_comb]
          dsimp [d_seg]
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
          have hSingle : (∑ k : Fin 4, d_k0 k • p k) = p k₀ := by
            dsimp [d_k0]; simp [Pi.single_apply]
          rw [hSingle]
        have hσ_z : σ * ((∑ k : Fin 4, d_seg k • p k) 2) = 0 := by
          rw [hExpand]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc σ * ((1 - θ) * u_star 2 + θ * (p k₀) 2)
              = (1 - θ) * a + θ * b := by dsimp [a, b]; ring
            _ = 0 := by dsimp [θ]; field_simp [hab_ne]; ring
        exact (mul_eq_zero.mp hσ_z).resolve_left hσ_ne
      have hAbs_ge := hAvoid_band d_seg hd_seg_nn hd_seg_sum
      rw [hComb_z, abs_zero] at hAbs_ge
      linarith
    have hex_strict : ∃ k_s : Fin 4, 1 / 2 < σ * (p k_s) 2 := by
      by_contra hno
      have hall_eq : ∀ k : Fin 4, (p k) 2 = σ * (1 / 2) := by
        intro k
        have hle : σ * (p k) 2 ≤ 1 / 2 := le_of_not_gt (fun hgt => hno ⟨k, hgt⟩)
        have hEq_σ : σ * (p k) 2 = 1 / 2 := le_antisymm hle (hp_ge_half k)
        calc (p k) 2 = (σ * σ) * (p k) 2 := by rw [hσ_sq, one_mul]
          _ = σ * (σ * (p k) 2) := by ring
          _ = σ * (1 / 2) := by rw [hEq_σ]
      have hDet0 : det3Vec (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) = 0 := by
        dsimp [det3Vec]
        change ((p 1) 0 - (p 0) 0) * (((p 2) 1 - (p 0) 1) * ((p 3) 2 - (p 0) 2) -
            ((p 2) 2 - (p 0) 2) * ((p 3) 1 - (p 0) 1)) -
          ((p 1) 1 - (p 0) 1) * (((p 2) 0 - (p 0) 0) * ((p 3) 2 - (p 0) 2) -
            ((p 2) 2 - (p 0) 2) * ((p 3) 0 - (p 0) 0)) +
          ((p 1) 2 - (p 0) 2) * (((p 2) 0 - (p 0) 0) * ((p 3) 1 - (p 0) 1) -
            ((p 2) 1 - (p 0) 1) * ((p 3) 0 - (p 0) 0)) = 0
        rw [hall_eq 0, hall_eq 1, hall_eq 2, hall_eq 3]
        ring
      exact hDet_p hDet0
    obtain ⟨k_s, hk_s_gt⟩ := hex_strict
    have hCell_half : ∀ u ∈ polyCellSet H, 1 / 2 ≤ σ * u 2 := by
      have hSlab := (hPrep_cells H hH_mem).2.1
      rcases hσ with rfl | rfl
      · rcases hSlab (1 / 2) (by simp) with hle | hge
        · linarith [hle (p k_s) (hp_in_H k_s), hk_s_gt]
        · intro u hu; simpa using hge u hu
      · rcases hSlab (-(1 / 2)) (by simp) with hle | hge
        · intro u hu; have := hle u hu; linarith
        · have := hge (p k_s) (hp_in_H k_s); linarith [hk_s_gt]
    exact ⟨H, p, hH_mem, hp_in_H, hCell_half, hDet_p, hp_slot, hBary_keep⟩

  
  have hSat_Sout : ∀ w ∈ K_keep.carrier, ι_keep w ∈ S_out_target →
      ∀ v : Fin K_keep.n, 0 < w v → ι_keep (Pi.single v 1) ∈ S_out_target := by
    rintro w ⟨q, hq, hw_q⟩ hw_out v hwv_pos
    have hv_in_q : v ∈ zhTetFinset q := by
      by_contra hnot; linarith [hw_q.2.2 v hnot]
    rcases hw_out with hw_tmer | hw_lid
    · 
      have hw_bdry : ι_keep w ∈ M₂_ext.bdryCarrier :=
        hBdry_M2ext ▸ Or.inl hw_tmer.1
      rcases hw_bdry with ⟨f_b, hf_b, hwf_b⟩
      let y_of : Fin K_keep.n → (Fin M₂_ext.n → ℝ) := fun u => ι_keep (Pi.single u 1)
      have hy_carr : ∀ u : Fin K_keep.n,
          y_of u ∈ M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}) :=
        fun u => hSub_ιkeep_Rexc ⟨Pi.single u 1, hSingle_in_keep u, rfl⟩
      have hy_nonneg_sum : ∀ u : Fin K_keep.n,
          (∀ j : Fin M₂_ext.n, 0 ≤ y_of u j) ∧ (∑ j : Fin M₂_ext.n, y_of u j) = 1 := by
        intro u
        rcases (hy_carr u).1 with ⟨t_u, _, hy_tu⟩
        exact ⟨hy_tu.1, hy_tu.2.1⟩
      have hw_exp : w = ∑ u : Fin K_keep.n, w u • Pi.single u (1 : ℝ) := by
        ext u; simp [Finset.sum_apply, Pi.single_apply]
      have hyv_fb : y_of v ∈ zhSimplexCarrier M₂_ext.n f_b := by
        refine ⟨(hy_nonneg_sum v).1, (hy_nonneg_sum v).2, fun j hj => ?_⟩
        have hEval_j : (ι_keep w) j = ∑ u : Fin K_keep.n, w u * y_of u j := by
          conv_lhs => rw [hw_exp]
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y_of]
        have hZero_sum : ∑ u : Fin K_keep.n, w u * y_of u j = 0 := by
          rw [← hEval_j]; exact hwf_b.2.2 j hj
        have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun u _ => mul_nonneg (hw_q.1 u) ((hy_nonneg_sum u).1 j))).mp hZero_sum v (Finset.mem_univ v)
        exact (mul_eq_zero.mp hTerm0).resolve_left (ne_of_gt hwv_pos)
      have hConv_fb : Convex ℝ (zhSimplexCarrier M₂_ext.n f_b) := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        refine ⟨fun j => add_nonneg (mul_nonneg ha (hz₁.1 j)) (mul_nonneg hb (hz₂.1 j)), ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hz₁.2.1, hz₂.2.1]
          linarith
        · intro j hj
          simp [hz₁.2.2 j hj, hz₂.2.2 j hj]
      have hSeg_sub : segment ℝ (ι_keep w) (y_of v) ⊆ T_mer ∪ S_mid₂ := by
        rw [← hBdry_M2ext]
        refine Set.Subset.trans (hConv_fb.segment_subset hwf_b hyv_fb) ?_
        intro z hz
        exact ⟨f_b, hf_b, hz⟩
      have hyv_tmer : y_of v ∈ T_mer := by
        by_contra hnot_tmer
        have hPre := (convex_segment (𝕜 := ℝ) (ι_keep w) (y_of v)).isPreconnected
        have hSubUV : segment ℝ (ι_keep w) (y_of v) ⊆ S_mid₂ᶜ ∪ T_merᶜ := by
          intro z hz
          by_cases hzs : z ∈ S_mid₂
          · exact Or.inr (Set.disjoint_right.mp hDisj_TmerS2 hzs)
          · exact Or.inl hzs
        have hneU : (segment ℝ (ι_keep w) (y_of v) ∩ S_mid₂ᶜ).Nonempty :=
          ⟨ι_keep w, left_mem_segment ℝ _ _, Set.disjoint_left.mp hDisj_TmerS2 hw_tmer.1⟩
        have hneV : (segment ℝ (ι_keep w) (y_of v) ∩ T_merᶜ).Nonempty :=
          ⟨y_of v, right_mem_segment ℝ _ _, hnot_tmer⟩
        obtain ⟨z, hz_seg, hz_notS, hz_notT⟩ :=
          hPre (S_mid₂ᶜ) (T_merᶜ) hCl_Smid2.isOpen_compl hCl_Tmer.isOpen_compl hSubUV hneU hneV
        rcases hSeg_sub hz_seg with hzT | hzS
        · exact hz_notT hzT
        · exact hz_notS hzS
      refine Or.inl ⟨hyv_tmer, ?_⟩
      rintro ⟨u, ⟨hu_max, hu_lt⟩, hu_eq⟩
      have hu_cube : u ∈ closedCube3 1 := by
        refine hFin3 ?_ ?_ ?_
        · exact le_trans (le_max_left (|u 0|) (|u 1|)) (le_of_eq hu_max)
        · exact le_trans (le_max_right (|u 0|) (|u 1|)) (le_of_eq hu_max)
        · linarith
      exact (hy_carr v).2 ⟨u, ⟨hu_cube, hu_lt⟩, hu_eq⟩
    · 
      rcases hw_lid with ⟨u₀, ⟨hu₀_cube, hu₀_abs⟩, hu₀_eq⟩
      let σ : ℝ := if 0 ≤ u₀ 2 then 1 else -1
      have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
      have hσ_abs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      have hσ_u0 : σ * u₀ 2 = 1 / 2 := by
        dsimp [σ]; split_ifs with h0
        · have := abs_of_nonneg h0; linarith
        · have := abs_of_neg (lt_of_not_ge h0); linarith
      have hne_int : ((ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ∩
          (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2 ∧ σ * u 2 ≤ 5 / 8})).Nonempty :=
        ⟨ι_keep w, ⟨w, hw_q, rfl⟩, ⟨u₀, ⟨hu₀_cube, by linarith, by linarith⟩, hu₀_eq⟩⟩
      obtain ⟨H, p, hH_mem, hp_in_H, hCell_half, _, hp_slot, hBary_keep⟩ :=
        hCapTetLift q hq σ hσ hne_int
      obtain ⟨hw_sum, hw_exp⟩ := hSimp_sum_slot hq w hw_q
      let c : Fin 4 → ℝ := fun k => w (q_slot q k)
      have hc_nn : ∀ k : Fin 4, 0 ≤ c k := fun k => hw_q.1 (q_slot q k)
      have hu₀_comb : u₀ = ∑ k : Fin 4, c k • p k := by
        refine hEΔ_inj hu₀_cube (hCell_sub_cube H hH_mem (hCell_comb4 hp_in_H hc_nn hw_sum)) ?_
        rw [hu₀_eq]
        conv_lhs => rw [hw_exp]
        exact hBary_keep c hc_nn hw_sum
      have hSum_zero : ∑ k : Fin 4, c k * (σ * (p k) 2 - 1 / 2) = 0 := by
        have h1 : (∑ k : Fin 4, c k • p k) 2 = ∑ k : Fin 4, c k * (p k) 2 := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc ∑ k : Fin 4, c k * (σ * (p k) 2 - 1 / 2)
            = σ * (∑ k : Fin 4, c k * (p k) 2) - (∑ k : Fin 4, c k) * (1 / 2) := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
              refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ => by ring) rfl
          _ = σ * u₀ 2 - 1 * (1 / 2) := by rw [← h1, ← hu₀_comb, hw_sum]
          _ = 0 := by linarith [hσ_u0]
      have hkv_ex : ∃ k_v : Fin 4, q_slot q k_v = v := by
        rw [← hSlot_img q] at hv_in_q
        rcases Finset.mem_image.mp hv_in_q with ⟨k_v, _, rfl⟩
        exact ⟨k_v, rfl⟩
      obtain ⟨k_v, rfl⟩ := hkv_ex
      have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (hc_nn k) (by linarith [hCell_half (p k) (hp_in_H k)]))).mp
        hSum_zero k_v (Finset.mem_univ k_v)
      have hpkv_eq : σ * (p k_v) 2 = 1 / 2 := by
        have := (mul_eq_zero.mp hTerm0).resolve_left (ne_of_gt hwv_pos)
        linarith
      have hpkv_abs : |(p k_v) 2| = 1 / 2 := by
        calc |(p k_v) 2| = |σ| * |(p k_v) 2| := by rw [hσ_abs, one_mul]
          _ = |σ * (p k_v) 2| := (abs_mul σ _).symm
          _ = 1 / 2 := by rw [hpkv_eq]; norm_num
      exact Or.inr ⟨p k_v, ⟨hCell_sub_cube H hH_mem (hp_in_H k_v), hpkv_abs⟩, (hp_slot k_v).symm⟩

  
  have hStar_class1 : ∀ v : Fin K_keep.n, v ∉ V_mid →
      ι_keep (Pi.single v 1) ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8} →
      ∃ L_v : (Fin K_keep.n → ℝ) →ₗ[ℝ] R3,
        L_v (Pi.single v 1) = 0 ∧
        Set.InjOn L_v (K_keep.closedStar v) ∧
        (ι_keep (Pi.single v 1) ∉ S_out_target →
          ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_v '' K_keep.closedStar v) ∧
        (ι_keep (Pi.single v 1) ∈ S_out_target →
          (∀ w ∈ K_keep.closedStar v,
            0 ≤ (L_v w) 2 ∧ ((L_v w) 2 = 0 ↔ ι_keep w ∈ S_out_target)) ∧
          ∃ r : ℝ, 0 < r ∧
            {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_v '' K_keep.closedStar v) := by
    intro v hv_mid hv_not_58
    obtain ⟨hLift_star, hDisj_star_S2⟩ := hClass1_clear v hv_mid hv_not_58
    let p_v : R3 := K₀.starPos (emb v) (emb v)
    let L_v : (Fin K_keep.n → ℝ) →ₗ[ℝ] R3 :=
      Fintype.linearCombination ℝ (fun u => K₀.starPos (emb v) (emb u) - p_v)
    have hStar_eq : wtPushBaryLin emb '' K_keep.closedStar v = K₀.closedStar (emb v) := by
      ext w₀
      constructor
      · rintro ⟨w, ⟨q, hq, hvq, hwq⟩, rfl⟩
        refine ⟨(emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2), hKeepTet_in_K0 q hq, ?_, ?_⟩
        · rw [← hTetFinset_image_emb]; exact Finset.mem_image_of_mem emb hvq
        · rw [← hTetFinset_image_emb, ← hPushSimp_emb]; exact ⟨w, hwq, rfl⟩
      · rintro ⟨q₀, hq₀, hv_q₀, hw₀⟩
        obtain ⟨q, hq, rfl⟩ := hLift_star q₀ hq₀ hv_q₀
        rw [← hTetFinset_image_emb] at hv_q₀ hw₀
        rcases Finset.mem_image.mp hv_q₀ with ⟨v', hv'q, hv'_eq⟩
        have hvq : v ∈ zhTetFinset q := hEmb_inj hv'_eq ▸ hv'q
        rw [← hPushSimp_emb] at hw₀
        rcases hw₀ with ⟨w, hwq, rfl⟩
        exact ⟨w, ⟨q, hq, hvq, hwq⟩, rfl⟩
    have hLv_eval : ∀ w : Fin K_keep.n → ℝ, (∑ u : Fin K_keep.n, w u) = 1 →
        L_v w = K₀.starGeom (emb v) (wtPushBaryLin emb w) - p_v := by
      intro w hw_sum
      dsimp [L_v, ZHLoopMan3.starGeom]
      rw [Fintype.linearCombination_apply]
      have hPush_sum : ∑ j : Fin K₀.n, wtPushBaryLin emb w j • K₀.starPos (emb v) j =
          ∑ u : Fin K_keep.n, w u • K₀.starPos (emb v) (emb u) := by
        have hTerm : ∀ j : Fin K₀.n,
            wtPushBaryLin emb w j • K₀.starPos (emb v) j =
              ∑ u ∈ Finset.univ.filter (fun u => emb u = j),
                w u • K₀.starPos (emb v) (emb u) := by
          intro j
          change (∑ u ∈ Finset.univ.filter (fun u => emb u = j), w u) • K₀.starPos (emb v) j = _
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        simp_rw [hTerm]
        rw [← Finset.sum_biUnion]
        · have hUniv : (Finset.univ : Finset (Fin K₀.n)).biUnion
              (fun j => Finset.univ.filter (fun u => emb u = j)) = Finset.univ := by
            ext u; simp
          rw [hUniv]
        · intro j₁ _ j₂ _ hne s hs₁ hs₂ u hu
          exact False.elim (hne ((Finset.mem_filter.mp (hs₁ hu)).2.symm.trans
            (Finset.mem_filter.mp (hs₂ hu)).2))
      rw [hPush_sum]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    have hStar_not_12 : ∀ w₀ ∈ K₀.closedStar (emb v),
        K₀.baseMap w₀ ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2} := by
      rintro w₀ ⟨q₀, hq₀, hv_q₀, hw₀⟩ hIn12
      have hDist : ‖K₀.baseMap w₀ - K₀.baseVert (emb v)‖ ≤ δ_mesh := by
        have hDiff : K₀.baseMap w₀ - K₀.baseVert (emb v) =
            ∑ u : Fin K₀.n, w₀ u • (K₀.baseVert u - K₀.baseVert (emb v)) := by
          dsimp [ZHLoopMan3.baseMap]
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₀.2.1, one_smul]
        rw [hDiff]
        calc ‖∑ u : Fin K₀.n, w₀ u • (K₀.baseVert u - K₀.baseVert (emb v))‖
            ≤ ∑ u : Fin K₀.n, ‖w₀ u • (K₀.baseVert u - K₀.baseVert (emb v))‖ := norm_sum_le _ _
          _ = ∑ u : Fin K₀.n, w₀ u * ‖K₀.baseVert u - K₀.baseVert (emb v)‖ := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀.1 u)]
          _ ≤ ∑ u : Fin K₀.n, w₀ u * δ_mesh := by
                refine Finset.sum_le_sum fun u _ => ?_
                by_cases hwu : w₀ u = 0
                · simp [hwu]
                · have hu_q₀ : u ∈ tetFinset q₀ := by
                    by_contra hn; exact hwu (hw₀.2.2 u hn)
                  exact mul_le_mul_of_nonneg_left
                    (le_of_lt (hK0_mesh q₀ hq₀ u hu_q₀ (emb v) hv_q₀)) (hw₀.1 u)
          _ = (∑ u : Fin K₀.n, w₀ u) * δ_mesh := (Finset.sum_mul _ _ _).symm
          _ = δ_mesh := by rw [hw₀.2.1, one_mul]
      have hzv_M : ι_keep (Pi.single v 1) ∈ M₂_ext.carrier :=
        (hSub_ιkeep_Rexc ⟨Pi.single v 1, hSingle_in_keep v, rfl⟩).1
      have hzv_not_lt58 :
          ι_keep (Pi.single v 1) ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 5 / 8} := by
        rintro ⟨u, ⟨hu1, hu2⟩, hEq⟩
        exact hv_not_58 ⟨u, ⟨hu1, le_of_lt hu2⟩, hEq⟩
      have hSep := hSep_58_12 (ι_keep (Pi.single v 1)) ⟨hzv_M, hzv_not_lt58⟩ (K₀.baseMap w₀) hIn12
      rw [hιkeep_single, norm_sub_rev] at hSep
      linarith
    have hBdry_iff_star : ∀ w₀ ∈ K₀.closedStar (emb v),
        K₀.baseMap w₀ ∈ S_out_target ↔ K₀.baseMap w₀ ∈ M₂_ext.bdryCarrier := by
      intro w₀ hw₀
      constructor
      · rintro (hw_tmer | hw_lid)
        · exact hBdry_M2ext ▸ Or.inl hw_tmer.1
        · rcases hw_lid with ⟨u, ⟨hu1, hu2⟩, hu_eq⟩
          exact False.elim (hStar_not_12 w₀ hw₀ ⟨u, ⟨hu1, le_of_eq hu2⟩, hu_eq⟩)
      · intro hw_bdry
        rw [hBdry_M2ext] at hw_bdry
        rcases hw_bdry with hw_tmer | hw_s2
        · refine Or.inl ⟨hw_tmer, ?_⟩
          rintro ⟨u, ⟨hu_max, hu_lt⟩, hu_eq⟩
          have hu_cube : u ∈ closedCube3 1 := by
            refine hFin3 ?_ ?_ ?_
            · exact le_trans (le_max_left (|u 0|) (|u 1|)) (le_of_eq hu_max)
            · exact le_trans (le_max_right (|u 0|) (|u 1|)) (le_of_eq hu_max)
            · linarith
          exact hStar_not_12 w₀ hw₀ ⟨u, ⟨hu_cube, le_of_lt hu_lt⟩, hu_eq⟩
        · exact False.elim (Set.disjoint_left.mp hDisj_star_S2 ⟨w₀, hw₀, rfl⟩ hw_s2)
    have hSingle_star_K0 : Pi.single (emb v) (1 : ℝ) ∈ K₀.closedStar (emb v) := by
      rw [← hPush_single v, ← hStar_eq]
      obtain ⟨q_v, hq_v, hv_qv⟩ := hKeep_vcov v
      exact ⟨Pi.single v 1, ⟨q_v, hq_v, hv_qv, hSingle_mem_simp v hv_qv⟩, rfl⟩
    have hVert_bdry_iff :
        ι_keep (Pi.single v 1) ∈ S_out_target ↔ K₀.baseVert (emb v) ∈ M₂_ext.bdryCarrier := by
      rw [hιkeep_single, ← hBaseMap_single (emb v)]
      exact hBdry_iff_star _ hSingle_star_K0
    obtain ⟨hK0_star_inj, hK0_star_int, hK0_star_bdry⟩ := hK0_stars (emb v)
    refine ⟨L_v, ?_, ?_, ?_, ?_⟩
    · dsimp [L_v]
      rw [Fintype.linearCombination_apply_single, sub_self, smul_zero]
    · rintro w₁ ⟨q₁, hq₁, hvq₁, hw₁⟩ w₂ ⟨q₂, hq₂, hvq₂, hw₂⟩ hEq
      rw [hLv_eval w₁ hw₁.2.1, hLv_eval w₂ hw₂.2.1] at hEq
      have hGeom_eq : K₀.starGeom (emb v) (wtPushBaryLin emb w₁) =
          K₀.starGeom (emb v) (wtPushBaryLin emb w₂) := sub_left_inj.mp hEq
      have hw₁_0 : wtPushBaryLin emb w₁ ∈ K₀.closedStar (emb v) :=
        hStar_eq ▸ ⟨w₁, ⟨q₁, hq₁, hvq₁, hw₁⟩, rfl⟩
      have hw₂_0 : wtPushBaryLin emb w₂ ∈ K₀.closedStar (emb v) :=
        hStar_eq ▸ ⟨w₂, ⟨q₂, hq₂, hvq₂, hw₂⟩, rfl⟩
      exact hPush_emb_inj (hK0_star_inj hw₁_0 hw₂_0 hGeom_eq)
    · intro hnot_out
      obtain ⟨r, hr_pos, hr_ball⟩ := hK0_star_int (mt hVert_bdry_iff.mpr hnot_out)
      refine ⟨r, hr_pos, fun d hd => ?_⟩
      have hdp_ball : d + p_v ∈ Metric.ball p_v r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        simpa [Metric.mem_ball, dist_zero_right] using hd
      rcases hr_ball hdp_ball with ⟨w₀, hw₀_star, hw₀_eq⟩
      rw [← hStar_eq] at hw₀_star
      rcases hw₀_star with ⟨w, ⟨q, hq, hvq, hwq⟩, rfl⟩
      refine ⟨w, ⟨q, hq, hvq, hwq⟩, ?_⟩
      rw [hLv_eval w hwq.2.1, hw₀_eq, add_sub_cancel_right]
    · intro hin_out
      obtain ⟨hpv_z0, hK0_z_iff, r, hr_pos, hr_half⟩ :=
        hK0_star_bdry (hVert_bdry_iff.mp hin_out)
      refine ⟨fun w hw => ?_, r, hr_pos, fun d ⟨hd_ball, hd_nn⟩ => ?_⟩
      · rcases hw with ⟨q, hq, hvq, hwq⟩
        have hw₀_star : wtPushBaryLin emb w ∈ K₀.closedStar (emb v) :=
          hStar_eq ▸ ⟨w, ⟨q, hq, hvq, hwq⟩, rfl⟩
        rw [hLv_eval w hwq.2.1]
        have hz_eq : (K₀.starGeom (emb v) (wtPushBaryLin emb w) - p_v) 2 =
            (K₀.starGeom (emb v) (wtPushBaryLin emb w)) 2 := by
          dsimp [p_v]
          simp [hpv_z0]
        rw [hz_eq]
        obtain ⟨h_nn, h_zero⟩ := hK0_z_iff _ hw₀_star
        refine ⟨h_nn, h_zero.trans ?_⟩
        rw [← hBdry_iff_star _ hw₀_star, ← hιkeep_eq_push]
      · have hdp_half : d + p_v ∈ {x ∈ Metric.ball p_v r | 0 ≤ x 2} := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
            simpa [Metric.mem_ball, dist_zero_right] using hd_ball
          · dsimp [p_v]
            simp only [hpv_z0, add_zero]
            exact hd_nn
        rcases hr_half hdp_half with ⟨w₀, hw₀_star, hw₀_eq⟩
        rw [← hStar_eq] at hw₀_star
        rcases hw₀_star with ⟨w, ⟨q, hq, hvq, hwq⟩, rfl⟩
        refine ⟨w, ⟨q, hq, hvq, hwq⟩, ?_⟩
        rw [hLv_eval w hwq.2.1, hw₀_eq, add_sub_cancel_right]

  
  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let K_box : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl_simp : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  have hCont_ιkeep : Continuous ι_keep := ι_keep.continuous_of_finiteDimensional

  
  have hStar_class2 : ∀ v : Fin K_keep.n,
      ι_keep (Pi.single v 1) ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8} →
      ∃ L_v : (Fin K_keep.n → ℝ) →ₗ[ℝ] R3,
        L_v (Pi.single v 1) = 0 ∧
        Set.InjOn L_v (K_keep.closedStar v) ∧
        (ι_keep (Pi.single v 1) ∉ S_out_target →
          ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_v '' K_keep.closedStar v) ∧
        (ι_keep (Pi.single v 1) ∈ S_out_target →
          (∀ w ∈ K_keep.closedStar v,
            0 ≤ (L_v w) 2 ∧ ((L_v w) 2 = 0 ↔ ι_keep w ∈ S_out_target)) ∧
          ∃ r : ℝ, 0 < r ∧
            {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_v '' K_keep.closedStar v) := by
    intro v hv_58
    rcases hv_58 with ⟨u_v, ⟨hu_v_cube, hu_v_le58⟩, hu_v_eq⟩
    have hu_v_ge12 : 1 / 2 ≤ |u_v 2| := by
      by_contra hlt
      exact (hSub_ιkeep_Rexc ⟨Pi.single v 1, hSingle_in_keep v, rfl⟩).2
        ⟨u_v, ⟨hu_v_cube, lt_of_not_ge hlt⟩, hu_v_eq⟩
    let σ : ℝ := if 0 ≤ u_v 2 then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
    have hσ_abs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hu_v_ge : 1 / 2 ≤ σ * u_v 2 := by
      dsimp [σ]; split_ifs with h0
      · have := abs_of_nonneg h0; linarith
      · have := abs_of_neg (lt_of_not_ge h0); linarith
    have hu_v_le : σ * u_v 2 ≤ 5 / 8 := by
      dsimp [σ]; split_ifs with h0
      · have := abs_of_nonneg h0; linarith
      · have := abs_of_neg (lt_of_not_ge h0); linarith
    obtain ⟨hU_maps, hUinv_maps, hU_left_bdry, hU_right, hU_margin⟩ := hUnfold_all σ hσ
    let z₀ : R3 := mheCapUnfold σ u_v
    have hz₀_pyr : z₀ ∈ mheCapPyrSet := hU_maps ⟨hu_v_cube, hu_v_ge⟩
    have hz₀_z_nn : 0 ≤ z₀ 2 := hz₀_pyr.1
    let pos_cap : Fin K_keep.n → R3 := fun u =>
      if h : ι_keep (Pi.single u 1) ∈ E_Δ '' closedCube3 1 then
        mheCapUnfold σ (Classical.choose h)
      else 0
    have hpos_cap_eq : ∀ (u : Fin K_keep.n) (x : R3),
        x ∈ closedCube3 1 → E_Δ x = ι_keep (Pi.single u 1) →
        pos_cap u = mheCapUnfold σ x := by
      intro u x hx hEx
      have hex : ι_keep (Pi.single u 1) ∈ E_Δ '' closedCube3 1 := ⟨x, hx, hEx⟩
      dsimp [pos_cap]
      rw [dif_pos hex]
      obtain ⟨hx_ch, hEx_ch⟩ := Classical.choose_spec hex
      rw [hEΔ_inj hx_ch hx (hEx_ch.trans hEx.symm)]
    have hpos_v : pos_cap v = z₀ := hpos_cap_eq v u_v hu_v_cube hu_v_eq
    let L_v : (Fin K_keep.n → ℝ) →ₗ[ℝ] R3 :=
      Fintype.linearCombination ℝ (fun u => pos_cap u - z₀)

    have hLv_star : ∀ w ∈ K_keep.closedStar v,
        ∃ p_w : R3, p_w ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * p_w 2 ∧
          ι_keep w = E_Δ p_w ∧ L_v w = mheCapUnfold σ p_w - z₀ := by
      rintro w ⟨q, hq, hvq, hwq⟩
      have hne_cap : ((ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ∩
          (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2 ∧ σ * u 2 ≤ 5 / 8})).Nonempty :=
        ⟨ι_keep (Pi.single v 1), ⟨Pi.single v 1, hSingle_mem_simp v hvq, rfl⟩,
          ⟨u_v, ⟨hu_v_cube, hu_v_ge, hu_v_le⟩, hu_v_eq⟩⟩
      obtain ⟨H, p, hH_mem, hp_in_H, hCell_half, _, hp_slot, hBary_keep⟩ :=
        hCapTetLift q hq σ hσ hne_cap
      obtain ⟨B_H, hBH_eq⟩ := (hPrep_cells H hH_mem).2.2.1 σ hσ hCell_half
      obtain ⟨hw_sum, hw_exp⟩ := hSimp_sum_slot hq w hwq
      let c : Fin 4 → ℝ := fun k => w (q_slot q k)
      have hc_nn : ∀ k : Fin 4, 0 ≤ c k := fun k => hwq.1 (q_slot q k)
      let p_w : R3 := ∑ k : Fin 4, c k • p k
      have hpw_H : p_w ∈ polyCellSet H := hCell_comb4 hp_in_H hc_nn hw_sum
      have hpw_cube : p_w ∈ closedCube3 1 := hCell_sub_cube H hH_mem hpw_H
      have hpw_half : 1 / 2 ≤ σ * p_w 2 := hCell_half p_w hpw_H
      have hι_w : ι_keep w = E_Δ p_w := by
        conv_lhs => rw [hw_exp]
        exact hBary_keep c hc_nn hw_sum
      have hAff_eq : ∀ x : R3, B_H x = B_H.linear x + B_H 0 := by
        intro x
        calc B_H x = B_H (x +ᵥ (0 : R3)) := congrArg B_H (add_zero x).symm
          _ = B_H.linear x +ᵥ B_H 0 := AffineMap.map_vadd B_H (0 : R3) x
          _ = B_H.linear x + B_H 0 := rfl
      have hLv_eq : L_v w = mheCapUnfold σ p_w - z₀ := by
        dsimp [L_v]
        rw [Fintype.linearCombination_apply]
        have hSub_q : ∑ u ∈ zhTetFinset q, w u • (pos_cap u - z₀) =
            ∑ u : Fin K_keep.n, w u • (pos_cap u - z₀) :=
          Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [hwq.2.2 u hu]
        rw [← hSub_q, ← hSlot_img q, Finset.sum_image (fun k₁ _ k₂ _ h => hSlot_inj q hq h)]
        have hPos_slot : ∀ k : Fin 4, pos_cap (q_slot q k) = B_H (p k) := by
          intro k
          rw [hpos_cap_eq (q_slot q k) (p k) (hCell_sub_cube H hH_mem (hp_in_H k))
            (hp_slot k).symm]
          exact hBH_eq (hp_in_H k)
        simp only [hPos_slot, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        change (∑ k : Fin 4, c k • B_H (p k)) - (∑ k : Fin 4, c k) • z₀ = _
        have hComb_BH : (∑ k : Fin 4, c k • B_H (p k)) = B_H p_w := by
          calc ∑ k : Fin 4, c k • B_H (p k)
              = ∑ k : Fin 4, (c k • B_H.linear (p k) + c k • B_H 0) :=
                  Finset.sum_congr rfl fun k _ => by rw [hAff_eq (p k), smul_add]
            _ = (∑ k : Fin 4, B_H.linear (c k • p k)) + (∑ k : Fin 4, c k) • B_H 0 := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
                  exact congrArg₂ (· + ·)
                    (Finset.sum_congr rfl fun k _ => (B_H.linear.map_smul _ _).symm) rfl
            _ = B_H.linear p_w + B_H 0 := by rw [← map_sum, hw_sum, one_smul]
            _ = B_H p_w := (hAff_eq p_w).symm
        rw [hComb_BH, hw_sum, one_smul, ← hBH_eq hpw_H]
      exact ⟨p_w, hpw_cube, hpw_half, hι_w, hLv_eq⟩

    have hBdry_cap : ∀ u ∈ closedCube3 1, 1 / 2 ≤ σ * u 2 →
        (E_Δ u ∈ S_out_target ↔ (mheCapUnfold σ u) 2 = 0) := by
      intro u hu hge
      rw [(hU_left_bdry u hu hge).2]
      have hu_abs_eq : |u 2| = σ * u 2 := by
        rcases hσ with hσ_val | hσ_val
        · rw [hσ_val, one_mul] at hge ⊢; exact abs_of_nonneg (by linarith)
        · rw [hσ_val, neg_one_mul] at hge ⊢; exact abs_of_neg (by linarith)
      constructor
      · rintro (h_tmer | h_lid)
        · exact Or.inl ((hEΔ_bdry u hu).mp (hBdry_M2ext ▸ Or.inl h_tmer.1))
        · rcases h_lid with ⟨u', ⟨hu'_cube, hu'_abs⟩, hu'_eq⟩
          have hEq := hEΔ_inj hu'_cube hu hu'_eq
          rw [hEq, hu_abs_eq] at hu'_abs
          exact Or.inr hu'_abs
      · rintro (hmax | hhalf)
        · refine Or.inl ⟨hEΔ_rim u hu hmax, ?_⟩
          rintro ⟨u', ⟨hu'_max, hu'_lt⟩, hu'_eq⟩
          have hu'_cube : u' ∈ closedCube3 1 := by
            refine hFin3 ?_ ?_ ?_
            · exact le_trans (le_max_left (|u' 0|) (|u' 1|)) (le_of_eq hu'_max)
            · exact le_trans (le_max_right (|u' 0|) (|u' 1|)) (le_of_eq hu'_max)
            · linarith
          have hEq := hEΔ_inj hu'_cube hu hu'_eq
          rw [hEq, hu_abs_eq] at hu'_lt
          linarith
        · exact Or.inr ⟨u, ⟨hu, hu_abs_eq.trans hhalf⟩, rfl⟩

    have hCont_unfoldInv : Continuous (mheCapUnfoldInv σ) := by
      have hCont_thetaInv : ∀ {f g : R3 → ℝ},
          Continuous f → Continuous g → Continuous (fun x : R3 => pbtcHCP_ThetaInv (f x) (g x)) := by
        intro f g hf hg
        unfold pbtcHCP_ThetaInv
        exact (hf.sub (hg.div_const 2)).max ((continuous_const.mul hf).min (hf.add (hg.div_const 2)))
      let x2_fn : R3 → ℝ := fun y => min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))
      have hx2_cont : Continuous x2_fn :=
        (hCont_coord 2).min
          (continuous_const.mul ((hCont_coord 2).sub (((hCont_coord 0).abs).max ((hCont_coord 1).abs))))
      have hCont_pyr : Continuous fc1PyrToHalfCube :=
        hCont_mkR3 (hCont_thetaInv (hCont_coord 0) hx2_cont)
          (hCont_thetaInv (hCont_coord 1) hx2_cont) hx2_cont
      let g_in : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) (1 - z 2)
      have hg_in_cont : Continuous g_in :=
        hCont_mkR3 (hCont_coord 0) (hCont_coord 1) (continuous_const.sub (hCont_coord 2))
      let x_fn : R3 → R3 := fc1PyrToHalfCube ∘ g_in
      have hx_cont : Continuous x_fn := hCont_pyr.comp hg_in_cont
      exact hCont_mkR3 ((hCont_coord 0).comp hx_cont) ((hCont_coord 1).comp hx_cont)
        (continuous_const.mul (continuous_const.sub (((hCont_coord 2).comp hx_cont).div_const 2)))

    have hContOn_comp : ContinuousOn (E_Δ ∘ mheCapUnfoldInv σ) mheCapPyrSet :=
      hEΔ_cont.comp hCont_unfoldInv.continuousOn (fun z hz => (hUinv_maps hz).1)

    let nonInc := K_keep.tets.toFinset.filter (fun q => v ∉ zhTetFinset q)
    let K_non_v : Set (Fin M₂_ext.n → ℝ) :=
      ⋃ q ∈ nonInc, ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)
    have hCl_Knon : IsClosed K_non_v :=
      (nonInc.isCompact_biUnion fun q _ =>
        (hComp_simp K_keep.n (zhTetFinset q)).image hCont_ιkeep).isClosed
    have hzv_notin_Knon : ι_keep (Pi.single v 1) ∉ K_non_v := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨q', hq'_filt, w', hw'_simp, hw'_eq⟩
      have hq'_in : q' ∈ K_keep.tets := List.mem_toFinset.mp (Finset.mem_filter.mp hq'_filt).1
      have hv_notin : v ∉ zhTetFinset q' := (Finset.mem_filter.mp hq'_filt).2
      have hw'_eq_single : w' = Pi.single v 1 :=
        hInj_ιkeep ⟨q', hq'_in, hw'_simp⟩ (hSingle_in_keep v) hw'_eq
      have h0 : w' v = 0 := hw'_simp.2.2 v hv_notin
      rw [hw'_eq_single, Pi.single_eq_same] at h0
      norm_num at h0
    obtain ⟨ε_non, hε_non_pos, hε_non_ball⟩ :=
      Metric.isOpen_iff.mp hCl_Knon.isOpen_compl (ι_keep (Pi.single v 1)) hzv_notin_Knon
    have hz₀_eval : (E_Δ ∘ mheCapUnfoldInv σ) z₀ = ι_keep (Pi.single v 1) := by
      dsimp [z₀]
      rw [(hU_left_bdry u_v hu_v_cube hu_v_ge).1, hu_v_eq]
    obtain ⟨δ_z, hδ_z_pos, hδ_z_dist⟩ :=
      Metric.continuousOn_iff.mp hContOn_comp z₀ hz₀_pyr ε_non hε_non_pos
    let r₀ : ℝ := min (δ_z / 2) (1 / 16)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_z_pos) (by norm_num)
    have hr₀_lt_δ : r₀ < δ_z := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_z_pos)
    have hr₀_le_16 : r₀ ≤ 1 / 16 := min_le_right _ _

    have hLift_disp : ∀ d : R3, ‖d‖ < r₀ → 0 ≤ (z₀ + d) 2 →
        d ∈ L_v '' K_keep.closedStar v := by
      intro d hd_norm hzd_nn
      let z : R3 := z₀ + d
      have hz_diff : ‖z - mheCapUnfold σ u_v‖ < 1 / 16 := by
        have hEq : z - mheCapUnfold σ u_v = d := add_sub_cancel_left z₀ d
        rw [hEq]; linarith
      have hz_pyr : z ∈ mheCapPyrSet :=
        (hU_margin u_v hu_v_cube hu_v_ge hu_v_le z hz_diff hzd_nn).1
      let u_z : R3 := mheCapUnfoldInv σ z
      obtain ⟨hu_z_cube, hu_z_ge⟩ := hUinv_maps hz_pyr
      have hu_z_abs : 1 / 2 ≤ |u_z 2| := by
        calc (1 / 2 : ℝ) ≤ σ * u_z 2 := hu_z_ge
          _ ≤ |σ * u_z 2| := le_abs_self _
          _ = |u_z 2| := by rw [abs_mul, hσ_abs, one_mul]
      rcases hCap_in_keep ⟨u_z, ⟨hu_z_cube, hu_z_abs⟩, rfl⟩ with ⟨w, ⟨q, hq, hwq⟩, hw_eq⟩
      have hz_dist_δ : dist z z₀ < δ_z := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact lt_trans hd_norm hr₀_lt_δ
      have hEz_ball : E_Δ u_z ∈ Metric.ball (ι_keep (Pi.single v 1)) ε_non := by
        rw [← hz₀_eval]
        exact Metric.mem_ball.mpr (hδ_z_dist z hz_pyr hz_dist_δ)
      have hEz_notin : E_Δ u_z ∉ K_non_v := hε_non_ball hEz_ball
      have hv_in_q : v ∈ zhTetFinset q := by
        by_contra hv_not
        exact hEz_notin (Set.mem_iUnion₂.mpr
          ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hv_not⟩, w, hwq, hw_eq⟩)
      have hw_star : w ∈ K_keep.closedStar v := ⟨q, hq, hv_in_q, hwq⟩
      obtain ⟨p_w, hpw_cube, _, hpw_eq, hLv_w⟩ := hLv_star w hw_star
      have hpw_uz : p_w = u_z := hEΔ_inj hpw_cube hu_z_cube (hpw_eq.symm.trans hw_eq)
      refine ⟨w, hw_star, ?_⟩
      rw [hLv_w, hpw_uz, hU_right z hz_pyr]
      dsimp [z]
      exact add_sub_cancel_left z₀ d

    refine ⟨L_v, ?_, ?_, ?_, ?_⟩
    · dsimp [L_v]
      rw [Fintype.linearCombination_apply_single, hpos_v, sub_self, smul_zero]
    · intro w₁ hw₁ w₂ hw₂ hEq
      obtain ⟨p₁, hp₁_cube, hp₁_ge, hι₁, hL₁⟩ := hLv_star w₁ hw₁
      obtain ⟨p₂, hp₂_cube, hp₂_ge, hι₂, hL₂⟩ := hLv_star w₂ hw₂
      rw [hL₁, hL₂] at hEq
      have hU_eq : mheCapUnfold σ p₁ = mheCapUnfold σ p₂ := sub_left_inj.mp hEq
      have hp_eq : p₁ = p₂ := by
        calc p₁ = mheCapUnfoldInv σ (mheCapUnfold σ p₁) := (hU_left_bdry p₁ hp₁_cube hp₁_ge).1.symm
          _ = mheCapUnfoldInv σ (mheCapUnfold σ p₂) := congrArg _ hU_eq
          _ = p₂ := (hU_left_bdry p₂ hp₂_cube hp₂_ge).1
      rcases hw₁ with ⟨q₁, hq₁, _, hw₁_q⟩
      rcases hw₂ with ⟨q₂, hq₂, _, hw₂_q⟩
      exact hInj_ιkeep ⟨q₁, hq₁, hw₁_q⟩ ⟨q₂, hq₂, hw₂_q⟩ (by rw [hι₁, hι₂, hp_eq])
    · intro hnot_out
      have hz₀_ne0 : z₀ 2 ≠ 0 := by
        intro hz0
        exact hnot_out (hu_v_eq ▸ (hBdry_cap u_v hu_v_cube hu_v_ge).mpr hz0)
      have hz₀_pos : 0 < z₀ 2 := lt_of_le_of_ne hz₀_z_nn (Ne.symm hz₀_ne0)
      let r : ℝ := min r₀ (z₀ 2)
      refine ⟨r, lt_min hr₀_pos hz₀_pos, fun d hd => ?_⟩
      have hd_norm : ‖d‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hd
      have hd_lt_r0 : ‖d‖ < r₀ := lt_of_lt_of_le hd_norm (min_le_left _ _)
      have hd_lt_z0 : ‖d‖ < z₀ 2 := lt_of_lt_of_le hd_norm (min_le_right _ _)
      have hd2_abs : |d 2| ≤ ‖d‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d 2
      have hzd_nn : 0 ≤ (z₀ + d) 2 := by
        simp only [PiLp.add_apply]
        linarith [(abs_le.mp (le_trans hd2_abs (le_of_lt hd_lt_z0))).1]
      exact hLift_disp d hd_lt_r0 hzd_nn
    · intro hin_out
      have hz₀_eq0 : z₀ 2 = 0 :=
        (hBdry_cap u_v hu_v_cube hu_v_ge).mp (hu_v_eq.symm ▸ hin_out)
      refine ⟨fun w hw => ?_, r₀, hr₀_pos, fun d ⟨hd_ball, hd_nn⟩ => ?_⟩
      · obtain ⟨p_w, hpw_cube, hpw_ge, hι_w, hLv_w⟩ := hLv_star w hw
        rw [hLv_w]
        have hz_eq : (mheCapUnfold σ p_w - z₀) 2 = (mheCapUnfold σ p_w) 2 := by
          simp [PiLp.sub_apply, hz₀_eq0]
        rw [hz_eq]
        refine ⟨(hU_maps ⟨hpw_cube, hpw_ge⟩).1, ?_⟩
        rw [hι_w]
        exact (hBdry_cap p_w hpw_cube hpw_ge).symm
      · have hd_norm : ‖d‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hd_ball
        have hzd_nn : 0 ≤ (z₀ + d) 2 := by
          simp only [PiLp.add_apply, hz₀_eq0, zero_add]
          exact hd_nn
        exact hLift_disp d hd_norm hzd_nn

  
  have hLid : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∃ (f_lid : Finset (Fin K_keep.n)) (U₀ U₁ U₂ : R3)
        (A_f : R3 →ᵃ[ℝ] (Fin K_keep.n → ℝ)),
        f_lid.card = 3 ∧
        (∃ q ∈ K_keep.tets, f_lid ⊆ zhTetFinset q) ∧
        (∀ k : Fin 3, let U := ![U₀, U₁, U₂] k;
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = σ * (1 / 2 : ℝ)) ∧
        det2D (U₁ 0 - U₀ 0, U₁ 1 - U₀ 1) (U₂ 0 - U₀ 0, U₂ 1 - U₀ 1) ≠ 0 ∧
        ι_keep '' zhSimplexCarrier K_keep.n f_lid =
          E_Δ '' convexHull ℝ {U₀, U₁, U₂} ∧
        (∀ u ∈ convexHull ℝ {U₀, U₁, U₂},
          A_f u ∈ zhSimplexCarrier K_keep.n f_lid ∧ ι_keep (A_f u) = E_Δ u) := by
    intro σ hσ
    let c_σ : ℝ := σ * (1 / 2)
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hc_σ_abs : |c_σ| = 1 / 2 := by
      dsimp [c_σ]; rw [abs_mul, hσ_abs, one_mul]; norm_num
    have hσ_cσ : σ * c_σ = 1 / 2 := by
      dsimp [c_σ]; calc σ * (σ * (1 / 2)) = (σ * σ) * (1 / 2) := by ring
        _ = 1 / 2 := by rw [hσ_sq, one_mul]

    let Sq_quarter : Set R3 := {u : R3 | |u 0| < 1 / 4 ∧ |u 1| < 1 / 4 ∧ u 2 = c_σ}
    have hSq_sub_cap : Sq_quarter ⊆
        {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2 ∧ σ * u 2 ≤ 5 / 8} := by
      rintro u ⟨hu0, hu1, hu2⟩
      refine ⟨hFin3 (by linarith) (by linarith) (by rw [hu2, hc_σ_abs]; norm_num), ?_, ?_⟩
      · rw [hu2, hσ_cσ]
      · rw [hu2, hσ_cσ]; norm_num

    let Q_quarter : Finset (Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n) :=
      K_keep.tets.toFinset.filter (fun q =>
        ((ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ∩ (E_Δ '' Sq_quarter)).Nonempty)

    have hQq_mem : ∀ q : {q // q ∈ Q_quarter}, q.1 ∈ K_keep.tets :=
      fun q => List.mem_toFinset.mp (Finset.mem_filter.mp q.2).1

    have hQq_cap : ∀ q : {q // q ∈ Q_quarter},
        ((ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q.1)) ∩
          (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2 ∧ σ * u 2 ≤ 5 / 8})).Nonempty := by
      intro q
      rcases (Finset.mem_filter.mp q.2).2 with ⟨z, hz1, u, hu_sq, hz_eq⟩
      exact ⟨z, hz1, u, hSq_sub_cap hu_sq, hz_eq⟩

    let lift_of := fun (q : {q // q ∈ Q_quarter}) =>
      hCapTetLift q.1 (hQq_mem q) σ hσ (hQq_cap q)
    let H_of : {q // q ∈ Q_quarter} → PolyCell3 :=
      fun q => Classical.choose (lift_of q)
    let p_of : {q // q ∈ Q_quarter} → Fin 4 → R3 :=
      fun q => Classical.choose (Classical.choose_spec (lift_of q))
    have hSpec_of : ∀ q : {q // q ∈ Q_quarter},
        H_of q ∈ cells_E' ∧
        (∀ k : Fin 4, p_of q k ∈ polyCellSet (H_of q)) ∧
        (∀ u ∈ polyCellSet (H_of q), 1 / 2 ≤ σ * u 2) ∧
        det3Vec (p_of q 1 - p_of q 0) (p_of q 2 - p_of q 0) (p_of q 3 - p_of q 0) ≠ 0 ∧
        (∀ k : Fin 4, ι_keep (Pi.single (q_slot q.1 k) 1) = E_Δ (p_of q k)) ∧
        (∀ d : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ d k) → (∑ k : Fin 4, d k) = 1 →
          ι_keep (∑ k : Fin 4, d k • Pi.single (q_slot q.1 k) (1 : ℝ)) =
            E_Δ (∑ k : Fin 4, d k • p_of q k)) :=
      fun q => Classical.choose_spec (Classical.choose_spec (lift_of q))

    have hXY_half : ∀ (q : {q // q ∈ Q_quarter}), ∀ u ∈ polyCellSet (H_of q),
        |u 0| ≤ 1 / 2 ∧ |u 1| ≤ 1 / 2 := by
      intro q
      obtain ⟨hHq, hp_in_Hq, _, _, _, hBary_q⟩ := hSpec_of q
      rcases (Finset.mem_filter.mp q.2).2 with
        ⟨_, ⟨w_s, hw_s, rfl⟩, ⟨u_s, ⟨hu_s0, hu_s1, hu_s2⟩, hu_s_eq⟩⟩
      obtain ⟨hw_s_sum, hw_s_exp⟩ := hSimp_sum_slot (hQq_mem q) w_s hw_s
      let c_s : Fin 4 → ℝ := fun k => w_s (q_slot q.1 k)
      have hc_s_nn : ∀ k : Fin 4, 0 ≤ c_s k := fun k => hw_s.1 (q_slot q.1 k)
      have hu_s_H : u_s ∈ polyCellSet (H_of q) := by
        have hEq : u_s = ∑ k : Fin 4, c_s k • p_of q k := by
          refine hEΔ_inj (hSq_sub_cap ⟨hu_s0, hu_s1, hu_s2⟩).1
            (hCell_sub_cube (H_of q) hHq (hCell_comb4 hp_in_Hq hc_s_nn hw_s_sum)) ?_
          rw [hu_s_eq]
          conv_lhs => rw [hw_s_exp]
          exact hBary_q c_s hc_s_nn hw_s_sum
        rw [hEq]
        exact hCell_comb4 hp_in_Hq hc_s_nn hw_s_sum
      have hAxis := (hPrep_cells (H_of q) hHq).1
      have hCoord : ∀ j : Fin 2, |u_s j.castSucc| < 1 / 4 →
          ∀ u ∈ polyCellSet (H_of q), |u j.castSucc| ≤ 1 / 2 := by
        intro j hus_j u hu
        rcases abs_lt.mp hus_j with ⟨hus_lo, hus_hi⟩
        have hle_half : u j.castSucc ≤ 1 / 2 := by
          rcases hAxis (1 / 2) (by simp) j with hle | hge
          · exact hle u hu
          · linarith [hge u_s hu_s_H]
        have hge_neg : -(1 / 2 : ℝ) ≤ u j.castSucc := by
          rcases hAxis (-(1 / 2)) (by simp) j with hle | hge
          · linarith [hle u_s hu_s_H]
          · exact hge u hu
        exact abs_le.mpr ⟨hge_neg, hle_half⟩
      intro u hu
      exact ⟨hCoord 0 hu_s0 u hu, hCoord 1 hu_s1 u hu⟩

    let S_lid : {q // q ∈ Q_quarter} → Finset (Fin 4) :=
      fun q => Finset.univ.filter (fun k : Fin 4 => (p_of q k) 2 = c_σ)

    have hSlid_le3 : ∀ q : {q // q ∈ Q_quarter}, (S_lid q).card ≤ 3 := by
      intro q
      have hle4 : (S_lid q).card ≤ 4 :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      by_contra hgt
      have hcard4 : (S_lid q).card = 4 := by omega
      have hUniv : S_lid q = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard4])
      have hall_c : ∀ k : Fin 4, (p_of q k) 2 = c_σ := by
        intro k
        have hk : k ∈ S_lid q := by rw [hUniv]; exact Finset.mem_univ k
        exact (Finset.mem_filter.mp hk).2
      have hDet0 : det3Vec (p_of q 1 - p_of q 0) (p_of q 2 - p_of q 0) (p_of q 3 - p_of q 0) = 0 := by
        dsimp [det3Vec]
        change ((p_of q 1) 0 - (p_of q 0) 0) *
            (((p_of q 2) 1 - (p_of q 0) 1) * ((p_of q 3) 2 - (p_of q 0) 2) -
             ((p_of q 2) 2 - (p_of q 0) 2) * ((p_of q 3) 1 - (p_of q 0) 1)) -
          ((p_of q 1) 1 - (p_of q 0) 1) *
            (((p_of q 2) 0 - (p_of q 0) 0) * ((p_of q 3) 2 - (p_of q 0) 2) -
             ((p_of q 2) 2 - (p_of q 0) 2) * ((p_of q 3) 0 - (p_of q 0) 0)) +
          ((p_of q 1) 2 - (p_of q 0) 2) *
            (((p_of q 2) 0 - (p_of q 0) 0) * ((p_of q 3) 1 - (p_of q 0) 1) -
             ((p_of q 2) 1 - (p_of q 0) 1) * ((p_of q 3) 0 - (p_of q 0) 0)) = 0
        rw [hall_c 0, hall_c 1, hall_c 2, hall_c 3]
        ring
      exact (hSpec_of q).2.2.2.1 hDet0

    have hLid_supp : ∀ (q : {q // q ∈ Q_quarter}) (w : Fin K_keep.n → ℝ) (u : R3),
        w ∈ zhSimplexCarrier K_keep.n (zhTetFinset q.1) →
        u ∈ closedCube3 1 → u 2 = c_σ → ι_keep w = E_Δ u →
        u = ∑ k : Fin 4, w (q_slot q.1 k) • p_of q k ∧
          (∀ k : Fin 4, k ∉ S_lid q → w (q_slot q.1 k) = 0) := by
      intro q w u hw hu_cube hu_z hι_eq
      obtain ⟨hHq, hp_in_Hq, hCell_half, _, _, hBary_q⟩ := hSpec_of q
      obtain ⟨hw_sum, hw_exp⟩ := hSimp_sum_slot (hQq_mem q) w hw
      let c : Fin 4 → ℝ := fun k => w (q_slot q.1 k)
      have hc_nn : ∀ k : Fin 4, 0 ≤ c k := fun k => hw.1 (q_slot q.1 k)
      have hu_comb : u = ∑ k : Fin 4, c k • p_of q k := by
        refine hEΔ_inj hu_cube (hCell_sub_cube (H_of q) hHq (hCell_comb4 hp_in_Hq hc_nn hw_sum)) ?_
        rw [← hι_eq]
        conv_lhs => rw [hw_exp]
        exact hBary_q c hc_nn hw_sum
      have hSum_zero : ∑ k : Fin 4, c k * (σ * (p_of q k) 2 - 1 / 2) = 0 := by
        have h1 : (∑ k : Fin 4, c k • p_of q k) 2 = ∑ k : Fin 4, c k * (p_of q k) 2 := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc ∑ k : Fin 4, c k * (σ * (p_of q k) 2 - 1 / 2)
            = σ * (∑ k : Fin 4, c k * (p_of q k) 2) - (∑ k : Fin 4, c k) * (1 / 2) := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
              exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ => by ring) rfl
          _ = σ * u 2 - 1 * (1 / 2) := by rw [← h1, ← hu_comb, hw_sum]
          _ = 0 := by rw [hu_z, hσ_cσ]; ring
      refine ⟨hu_comb, fun k hk_not => ?_⟩
      by_contra hwk_ne
      have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hc_nn j) (by linarith [hCell_half (p_of q j) (hp_in_Hq j)]))).mp
        hSum_zero k (Finset.mem_univ k)
      have hσ_pk : σ * (p_of q k) 2 = 1 / 2 := by
        have := (mul_eq_zero.mp hTerm0).resolve_left hwk_ne
        linarith
      have hpk_c : (p_of q k) 2 = c_σ := by
        dsimp [c_σ]
        calc (p_of q k) 2 = (σ * σ) * (p_of q k) 2 := by rw [hσ_sq, one_mul]
          _ = σ * (σ * (p_of q k) 2) := by ring
          _ = σ * (1 / 2) := by rw [hσ_pk]
      exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpk_c⟩)

    let Q_bad : Finset {q // q ∈ Q_quarter} :=
      Finset.univ.filter (fun q => (S_lid q).card ≤ 2)

    have hLine_bad : ∀ q : {q // q ∈ Q_bad},
        ∃ L : ℝ × ℝ × ℝ, (L.1 ≠ 0 ∨ L.2.1 ≠ 0) ∧
          ∀ w ∈ zhSimplexCarrier K_keep.n (zhTetFinset q.1.1),
          ∀ u ∈ closedCube3 1, u 2 = c_σ → ι_keep w = E_Δ u →
            L.1 * u 0 + L.2.1 * u 1 = L.2.2 := by
      intro q
      have hle2 : (S_lid q.1).card ≤ 2 := (Finset.mem_filter.mp q.2).2
      have hcases : (S_lid q.1).card = 0 ∨ (S_lid q.1).card = 1 ∨ (S_lid q.1).card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · refine ⟨(1, 0, 0), Or.inl one_ne_zero, fun w hw u hu_c hu_z hι => ?_⟩
        exfalso
        have hEmpty : S_lid q.1 = ∅ := Finset.card_eq_zero.mp h0
        obtain ⟨_, hZero_out⟩ := hLid_supp q.1 w u hw hu_c hu_z hι
        obtain ⟨hw_sum, _⟩ := hSimp_sum_slot (hQq_mem q.1) w hw
        have hSum0 : (∑ k : Fin 4, w (q_slot q.1.1 k)) = 0 :=
          Finset.sum_eq_zero fun k _ => hZero_out k (by simp [hEmpty])
        linarith
      · obtain ⟨k₁, hk₁_eq⟩ := Finset.card_eq_one.mp h1
        refine ⟨(1, 0, (p_of q.1 k₁) 0), Or.inl one_ne_zero, fun w hw u hu_c hu_z hι => ?_⟩
        obtain ⟨hu_comb, hZero_out⟩ := hLid_supp q.1 w u hw hu_c hu_z hι
        obtain ⟨hw_sum, _⟩ := hSimp_sum_slot (hQq_mem q.1) w hw
        have hOut : ∀ k : Fin 4, k ≠ k₁ → w (q_slot q.1.1 k) = 0 :=
          fun k hk => hZero_out k (by simp [hk₁_eq, hk])
        have hwk1 : w (q_slot q.1.1 k₁) = 1 := by
          rw [← hw_sum]
          exact (Finset.sum_eq_single k₁ (fun k _ hk => hOut k hk) (by simp)).symm
        have hu_eq : u = p_of q.1 k₁ := by
          rw [hu_comb, Finset.sum_eq_single k₁
            (fun k _ hk => by simp [hOut k hk]) (by simp), hwk1, one_smul]
        rw [hu_eq]; ring
      · obtain ⟨k₁, k₂, hk₁₂_ne, hk₁₂_eq⟩ := Finset.card_eq_two.mp h2
        let A := p_of q.1 k₁
        let B := p_of q.1 k₂
        have hPair_comb : ∀ w ∈ zhSimplexCarrier K_keep.n (zhTetFinset q.1.1),
            ∀ u ∈ closedCube3 1, u 2 = c_σ → ι_keep w = E_Δ u →
            ∃ c₁ c₂ : ℝ, c₁ + c₂ = 1 ∧ u = c₁ • A + c₂ • B := by
          intro w hw u hu_c hu_z hι
          obtain ⟨hu_comb, hZero_out⟩ := hLid_supp q.1 w u hw hu_c hu_z hι
          obtain ⟨hw_sum, _⟩ := hSimp_sum_slot (hQq_mem q.1) w hw
          have hSub_pair : ({k₁, k₂} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
          have hSum_pair : ∑ k ∈ ({k₁, k₂} : Finset (Fin 4)), w (q_slot q.1.1 k) = 1 := by
            rw [← hw_sum]
            exact Finset.sum_subset hSub_pair fun k _ hk => hZero_out k (hk₁₂_eq ▸ hk)
          have hVec_pair : ∑ k ∈ ({k₁, k₂} : Finset (Fin 4)), w (q_slot q.1.1 k) • p_of q.1 k = u := by
            rw [hu_comb]
            exact Finset.sum_subset hSub_pair fun k _ hk => by simp [hZero_out k (hk₁₂_eq ▸ hk)]
          rw [Finset.sum_pair hk₁₂_ne] at hSum_pair hVec_pair
          exact ⟨w (q_slot q.1.1 k₁), w (q_slot q.1.1 k₂), hSum_pair, hVec_pair.symm⟩
        by_cases hEq_xy : A 0 = B 0 ∧ A 1 = B 1
        · refine ⟨(1, 0, A 0), Or.inl one_ne_zero, fun w hw u hu_c hu_z hι => ?_⟩
          obtain ⟨c₁, c₂, hc₁₂, rfl⟩ := hPair_comb w hw u hu_c hu_z hι
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change 1 * (c₁ * A 0 + c₂ * B 0) + 0 * (c₁ * A 1 + c₂ * B 1) = A 0
          rw [← hEq_xy.1]
          linear_combination A 0 * hc₁₂
        · refine ⟨(-(B 1 - A 1), B 0 - A 0, -(B 1 - A 1) * A 0 + (B 0 - A 0) * A 1), ?_, ?_⟩
          · by_contra hboth
            rcases not_or.mp hboth with ⟨h1, h2⟩
            have h1' : -(B 1 - A 1) = 0 := not_not.mp h1
            have h2' : B 0 - A 0 = 0 := not_not.mp h2
            exact hEq_xy ⟨by linarith, by linarith⟩
          · intro w hw u hu_c hu_z hι
            obtain ⟨c₁, c₂, hc₁₂, rfl⟩ := hPair_comb w hw u hu_c hu_z hι
            have hc₁_eq : c₁ = 1 - c₂ := by linarith
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change -(B 1 - A 1) * (c₁ * A 0 + c₂ * B 0) +
              (B 0 - A 0) * (c₁ * A 1 + c₂ * B 1) =
              -(B 1 - A 1) * A 0 + (B 0 - A 0) * A 1
            rw [hc₁_eq]
            ring

    let line_of : {q // q ∈ Q_bad} → ℝ × ℝ × ℝ := fun q => Classical.choose (hLine_bad q)
    have hLine_spec : ∀ q : {q // q ∈ Q_bad},
        ((line_of q).1 ≠ 0 ∨ (line_of q).2.1 ≠ 0) ∧
        ∀ w ∈ zhSimplexCarrier K_keep.n (zhTetFinset q.1.1),
        ∀ u ∈ closedCube3 1, u 2 = c_σ → ι_keep w = E_Δ u →
          (line_of q).1 * u 0 + (line_of q).2.1 * u 1 = (line_of q).2.2 :=
      fun q => Classical.choose_spec (hLine_bad q)

    let N_pts : ℕ := 2 * Q_bad.card + 1
    let τ_fn : Fin N_pts → ℝ := fun m => 1 / (8 * ((m.val : ℝ) + 1))

    have hτ_pos_le : ∀ m : Fin N_pts, 0 < τ_fn m ∧ τ_fn m ≤ 1 / 8 := by
      intro m
      have hm_ge : (8 : ℝ) ≤ 8 * ((m.val : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
        linarith
      refine ⟨div_pos one_pos (by linarith), ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith

    have hτ_inj : Function.Injective τ_fn := by
      intro m₁ m₂ hEq
      dsimp [τ_fn] at hEq
      have hd1 : (8 * ((m₁.val : ℝ) + 1)) ≠ 0 := by
        have : (0 : ℝ) ≤ (m₁.val : ℝ) := Nat.cast_nonneg m₁.val; linarith
      have hd2 : (8 * ((m₂.val : ℝ) + 1)) ≠ 0 := by
        have : (0 : ℝ) ≤ (m₂.val : ℝ) := Nat.cast_nonneg m₂.val; linarith
      have hCross : 8 * ((m₁.val : ℝ) + 1) = 8 * ((m₂.val : ℝ) + 1) := by
        field_simp [hd1, hd2] at hEq
        linarith
      have hCast : (m₁.val : ℝ) = (m₂.val : ℝ) := by linarith
      exact Fin.ext (Nat.cast_inj.mp hCast)

    let Bad_m : {q // q ∈ Q_bad} → Finset (Fin N_pts) := fun q =>
      Finset.univ.filter (fun m : Fin N_pts =>
        (line_of q).1 * τ_fn m + (line_of q).2.1 * (τ_fn m) ^ 2 = (line_of q).2.2)

    have hBad_m_le2 : ∀ q : {q // q ∈ Q_bad}, (Bad_m q).card ≤ 2 := by
      intro q
      by_contra hgt
      have hc0 : 0 < (Bad_m q).card := by omega
      obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp hc0
      let s₁ := (Bad_m q).erase m₁
      have hs₁_card : s₁.card = (Bad_m q).card - 1 := Finset.card_erase_of_mem hm₁
      have hc1 : 0 < s₁.card := by omega
      obtain ⟨m₂, hm₂_s1⟩ := Finset.card_pos.mp hc1
      obtain ⟨hm₂_ne1, hm₂⟩ := Finset.mem_erase.mp hm₂_s1
      let s₂ := s₁.erase m₂
      have hs₂_card : s₂.card = s₁.card - 1 := Finset.card_erase_of_mem hm₂_s1
      have hc2 : 0 < s₂.card := by omega
      obtain ⟨m₃, hm₃_s2⟩ := Finset.card_pos.mp hc2
      obtain ⟨hm₃_ne2, hm₃_s1⟩ := Finset.mem_erase.mp hm₃_s2
      obtain ⟨hm₃_ne1, hm₃⟩ := Finset.mem_erase.mp hm₃_s1
      have he1 : (line_of q).1 * τ_fn m₁ + (line_of q).2.1 * (τ_fn m₁) ^ 2 = (line_of q).2.2 :=
        (Finset.mem_filter.mp hm₁).2
      have he2 : (line_of q).1 * τ_fn m₂ + (line_of q).2.1 * (τ_fn m₂) ^ 2 = (line_of q).2.2 :=
        (Finset.mem_filter.mp hm₂).2
      have he3 : (line_of q).1 * τ_fn m₃ + (line_of q).2.1 * (τ_fn m₃) ^ 2 = (line_of q).2.2 :=
        (Finset.mem_filter.mp hm₃).2
      have ht21 : τ_fn m₂ - τ_fn m₁ ≠ 0 := sub_ne_zero.mpr (fun h => hm₂_ne1 (hτ_inj h))
      have ht31 : τ_fn m₃ - τ_fn m₁ ≠ 0 := sub_ne_zero.mpr (fun h => hm₃_ne1 (hτ_inj h))
      have ht32 : τ_fn m₃ - τ_fn m₂ ≠ 0 := sub_ne_zero.mpr (fun h => hm₃_ne2 (hτ_inj h))
      have hLin12 : (line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₂) = 0 := by
        have hmul : (τ_fn m₂ - τ_fn m₁) * ((line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₂)) = 0 := by
          calc (τ_fn m₂ - τ_fn m₁) * ((line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₂))
              = ((line_of q).1 * τ_fn m₂ + (line_of q).2.1 * (τ_fn m₂) ^ 2) -
                ((line_of q).1 * τ_fn m₁ + (line_of q).2.1 * (τ_fn m₁) ^ 2) := by ring
            _ = 0 := by rw [he2, he1, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left ht21
      have hLin13 : (line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₃) = 0 := by
        have hmul : (τ_fn m₃ - τ_fn m₁) * ((line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₃)) = 0 := by
          calc (τ_fn m₃ - τ_fn m₁) * ((line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₃))
              = ((line_of q).1 * τ_fn m₃ + (line_of q).2.1 * (τ_fn m₃) ^ 2) -
                ((line_of q).1 * τ_fn m₁ + (line_of q).2.1 * (τ_fn m₁) ^ 2) := by ring
            _ = 0 := by rw [he3, he1, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left ht31
      have hβ0 : (line_of q).2.1 = 0 := by
        have hmul : (τ_fn m₃ - τ_fn m₂) * (line_of q).2.1 = 0 := by
          calc (τ_fn m₃ - τ_fn m₂) * (line_of q).2.1
              = ((line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₃)) -
                ((line_of q).1 + (line_of q).2.1 * (τ_fn m₁ + τ_fn m₂)) := by ring
            _ = 0 := by rw [hLin13, hLin12, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left ht32
      have hα0 : (line_of q).1 = 0 := by linarith [hLin12, show (line_of q).2.1 * (τ_fn m₁ + τ_fn m₂) = 0 by rw [hβ0, zero_mul]]
      rcases (hLine_spec q).1 with hneα | hneβ
      · exact hneα hα0
      · exact hneβ hβ0

    have hUnion_lt : ((Finset.univ : Finset {q // q ∈ Q_bad}).biUnion Bad_m).card <
        (Finset.univ : Finset (Fin N_pts)).card := by
      have hCard_sub : (Finset.univ : Finset {q // q ∈ Q_bad}).card = Q_bad.card := by
        simp
      calc ((Finset.univ : Finset {q // q ∈ Q_bad}).biUnion Bad_m).card
          ≤ ∑ q : {q // q ∈ Q_bad}, (Bad_m q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q : {q // q ∈ Q_bad}, 2 := Finset.sum_le_sum fun q _ => hBad_m_le2 q
        _ = 2 * Q_bad.card := by rw [Finset.sum_const, hCard_sub, smul_eq_mul, mul_comm]
        _ < 2 * Q_bad.card + 1 := Nat.lt_succ_self _
        _ = (Finset.univ : Finset (Fin N_pts)).card := by simp [N_pts]

    obtain ⟨m_star, _, hm_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnion_lt
    let u_pt : R3 := BraidClosure.mkR3 (τ_fn m_star) ((τ_fn m_star) ^ 2) c_σ
    have hu_pt_sq : u_pt ∈ Sq_quarter := by
      obtain ⟨hpos, hle8⟩ := hτ_pos_le m_star
      refine ⟨?_, ?_, ?_⟩
      · simp only [u_pt, BraidClosure.mkR3]
        change |τ_fn m_star| < 1 / 4
        rw [abs_of_pos hpos]; linarith
      · simp only [u_pt, BraidClosure.mkR3]
        change |(τ_fn m_star) ^ 2| < 1 / 4
        rw [abs_of_pos (pow_pos hpos 2)]; nlinarith
      · simp [u_pt, BraidClosure.mkR3]
    have hu_pt_cube : u_pt ∈ closedCube3 1 := (hSq_sub_cap hu_pt_sq).1
    have hu_pt_z : u_pt 2 = c_σ := hu_pt_sq.2.2
    have hu_pt_abs : 1 / 2 ≤ |u_pt 2| := by rw [hu_pt_z, hc_σ_abs]

    rcases hCap_in_keep ⟨u_pt, ⟨hu_pt_cube, hu_pt_abs⟩, rfl⟩ with ⟨w_pt, ⟨q_star, hq_star, hw_pt⟩, hw_pt_eq⟩
    have hq_star_Q : q_star ∈ Q_quarter := by
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq_star, ?_⟩
      exact ⟨E_Δ u_pt, ⟨w_pt, hw_pt, hw_pt_eq⟩, ⟨u_pt, hu_pt_sq, rfl⟩⟩
    let q_sub : {q // q ∈ Q_quarter} := ⟨q_star, hq_star_Q⟩

    have hCard_lid3 : (S_lid q_sub).card = 3 := by
      have hle3 := hSlid_le3 q_sub
      by_contra hne3
      have hle2 : (S_lid q_sub).card ≤ 2 := by omega
      have hq_in_bad : q_sub ∈ Q_bad := Finset.mem_filter.mpr ⟨Finset.mem_univ q_sub, hle2⟩
      let q_b : {q // q ∈ Q_bad} := ⟨q_sub, hq_in_bad⟩
      have hEq_line := (hLine_spec q_b).2 w_pt hw_pt u_pt hu_pt_cube hu_pt_z hw_pt_eq
      have hu_pt_0 : u_pt 0 = τ_fn m_star := by simp [u_pt, BraidClosure.mkR3]
      have hu_pt_1 : u_pt 1 = (τ_fn m_star) ^ 2 := by simp [u_pt, BraidClosure.mkR3]
      rw [hu_pt_0, hu_pt_1] at hEq_line
      have hm_in : m_star ∈ Bad_m q_b := Finset.mem_filter.mpr ⟨Finset.mem_univ m_star, hEq_line⟩
      exact hm_not_bad (Finset.mem_biUnion.mpr ⟨q_b, Finset.mem_univ q_b, hm_in⟩)

    have hSdiff_card1 : ((Finset.univ : Finset (Fin 4)) \ S_lid q_sub).card = 1 := by
      have hAdd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S_lid q_sub))
      rw [hCard_lid3] at hAdd
      have hCard4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
      omega
    obtain ⟨k_3, hk_3_eq⟩ := Finset.card_eq_one.mp hSdiff_card1
    have hk_3_not : k_3 ∉ S_lid q_sub := by
      have hk_in : k_3 ∈ (Finset.univ : Finset (Fin 4)) \ S_lid q_sub := by rw [hk_3_eq]; simp
      exact (Finset.mem_sdiff.mp hk_in).2
    have hk_other_in : ∀ k : Fin 4, k ≠ k_3 → k ∈ S_lid q_sub := by
      intro k hk_ne
      by_contra hk_not
      have hk_in : k ∈ (Finset.univ : Finset (Fin 4)) \ S_lid q_sub :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_not⟩
      rw [hk_3_eq, Finset.mem_singleton] at hk_in
      exact hk_ne hk_in

    let o := egbOther3 k_3
    let k_0 : Fin 4 := o.1
    let k_1 : Fin 4 := o.2.1
    let k_2 : Fin 4 := o.2.2
    have ho_distinct :
        k_0 ≠ k_3 ∧ k_1 ≠ k_3 ∧ k_2 ≠ k_3 ∧ k_0 ≠ k_1 ∧ k_0 ≠ k_2 ∧ k_1 ≠ k_2 := by
      dsimp [k_0, k_1, k_2, o]
      fin_cases k_3 <;> decide

    let v_0 : Fin K_keep.n := q_slot q_star k_0
    let v_1 : Fin K_keep.n := q_slot q_star k_1
    let v_2 : Fin K_keep.n := q_slot q_star k_2
    let f_lid : Finset (Fin K_keep.n) := {v_0, v_1, v_2}

    have hv_distinct : v_0 ≠ v_1 ∧ v_0 ≠ v_2 ∧ v_1 ≠ v_2 := by
      have hInj := hSlot_inj q_star hq_star
      exact ⟨fun h => ho_distinct.2.2.2.1 (hInj h),
        fun h => ho_distinct.2.2.2.2.1 (hInj h),
        fun h => ho_distinct.2.2.2.2.2 (hInj h)⟩

    have hf_lid_card : f_lid.card = 3 := by
      dsimp [f_lid]
      rw [Finset.card_insert_of_notMem (by simp [hv_distinct.1, hv_distinct.2.1]),
          Finset.card_insert_of_notMem (by simp [hv_distinct.2.2]),
          Finset.card_singleton]

    have hf_lid_sub : f_lid ⊆ zhTetFinset q_star := by
      rw [← hSlot_img q_star]
      rintro x hx
      simp only [f_lid, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ k_0)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ k_1)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ k_2)

    obtain ⟨_hHq_sub, hp_in_Hq_sub, _hCell_half_sub, hDet_sub, hp_slot_sub, hBary_sub⟩ :=
      hSpec_of q_sub

    let U_0 : R3 := p_of q_sub k_0
    let U_1 : R3 := p_of q_sub k_1
    let U_2 : R3 := p_of q_sub k_2
    let U_3 : R3 := p_of q_sub k_3

    have hU0_z : U_0 2 = c_σ := (Finset.mem_filter.mp (hk_other_in k_0 ho_distinct.1)).2
    have hU1_z : U_1 2 = c_σ := (Finset.mem_filter.mp (hk_other_in k_1 ho_distinct.2.1)).2
    have hU2_z : U_2 2 = c_σ := (Finset.mem_filter.mp (hk_other_in k_2 ho_distinct.2.2.1)).2

    have hU_bounds : ∀ r : Fin 3,
        let U := ![U_0, U_1, U_2] r
        |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = c_σ := by
      intro r
      fin_cases r
      · obtain ⟨h0, h1⟩ := hXY_half q_sub U_0 (hp_in_Hq_sub k_0)
        exact ⟨by dsimp; linarith, by dsimp; linarith, hU0_z⟩
      · obtain ⟨h0, h1⟩ := hXY_half q_sub U_1 (hp_in_Hq_sub k_1)
        exact ⟨by dsimp; linarith, by dsimp; linarith, hU1_z⟩
      · obtain ⟨h0, h1⟩ := hXY_half q_sub U_2 (hp_in_Hq_sub k_2)
        exact ⟨by dsimp; linarith, by dsimp; linarith, hU2_z⟩

    have hDet3_perm_ne : det3Vec (U_1 - U_0) (U_2 - U_0) (U_3 - U_0) ≠ 0 := by
      intro hZero
      apply hDet_sub
      dsimp [U_0, U_1, U_2, U_3, k_0, k_1, k_2, o] at hZero
      fin_cases k_3
      · dsimp [egbOther3, det3Vec] at hZero ⊢
        simp only at hZero ⊢
        linarith
      · dsimp [egbOther3, det3Vec] at hZero ⊢
        simp only at hZero ⊢
        linarith
      · dsimp [egbOther3, det3Vec] at hZero ⊢
        simp only at hZero ⊢
        linarith
      · dsimp [egbOther3, det3Vec] at hZero ⊢
        simp only at hZero ⊢
        linarith

    let D : ℝ := det2D (U_1 0 - U_0 0, U_1 1 - U_0 1) (U_2 0 - U_0 0, U_2 1 - U_0 1)
    have hD_ne : D ≠ 0 := by
      intro hD0
      apply hDet3_perm_ne
      have hFact : det3Vec (U_1 - U_0) (U_2 - U_0) (U_3 - U_0) = (U_3 2 - c_σ) * D := by
        dsimp [det3Vec, D, det2D]
        change (U_1 0 - U_0 0) * ((U_2 1 - U_0 1) * (U_3 2 - U_0 2) -
            (U_2 2 - U_0 2) * (U_3 1 - U_0 1)) -
          (U_1 1 - U_0 1) * ((U_2 0 - U_0 0) * (U_3 2 - U_0 2) -
            (U_2 2 - U_0 2) * (U_3 0 - U_0 0)) +
          (U_1 2 - U_0 2) * ((U_2 0 - U_0 0) * (U_3 1 - U_0 1) -
            (U_2 1 - U_0 1) * (U_3 0 - U_0 0)) =
          (U_3 2 - c_σ) * ((U_1 0 - U_0 0) * (U_2 1 - U_0 1) - (U_1 1 - U_0 1) * (U_2 0 - U_0 0))
        rw [hU0_z, hU1_z, hU2_z]
        ring
      rw [hFact, hD0, mul_zero]

    have hConv3_eq : convexHull ℝ ({U_0, U_1, U_2} : Set R3) =
        {u : R3 | ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
          c₀ + c₁ + c₂ = 1 ∧ u = c₀ • U_0 + c₁ • U_1 + c₂ • U_2} := by
      ext u
      constructor
      · intro hu
        refine convexHull_min ?_ ?_ hu
        · rintro x (rfl | rfl | rfl)
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · rintro x ⟨c₀, c₁, c₂, hc0, hc1, hc2, hcs, rfl⟩
            y ⟨d₀, d₁, d₂, hd0, hd1, hd2, hds, rfl⟩ a b ha hb hab
          refine ⟨a * c₀ + b * d₀, a * c₁ + b * d₁, a * c₂ + b * d₂,
            add_nonneg (mul_nonneg ha hc0) (mul_nonneg hb hd0),
            add_nonneg (mul_nonneg ha hc1) (mul_nonneg hb hd1),
            add_nonneg (mul_nonneg ha hc2) (mul_nonneg hb hd2),
            by linear_combination a * hcs + b * hds + hab, ?_⟩
          simp only [smul_add, add_smul, mul_smul]
          abel
      · rintro ⟨c₀, c₁, c₂, hc0, hc1, hc2, hcs, rfl⟩
        have hConvH := convex_convexHull ℝ ({U_0, U_1, U_2} : Set R3)
        have hMem0 : U_0 ∈ convexHull ℝ ({U_0, U_1, U_2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hMem1 : U_1 ∈ convexHull ℝ ({U_0, U_1, U_2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hMem2 : U_2 ∈ convexHull ℝ ({U_0, U_1, U_2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        by_cases hc12 : c₁ + c₂ = 0
        · have hc1_0 : c₁ = 0 := by linarith
          have hc2_0 : c₂ = 0 := by linarith
          have hc0_1 : c₀ = 1 := by linarith
          rw [hc0_1, hc1_0, hc2_0]
          simpa using hMem0
        · have hc12_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm hc12)
          let w₁₂ : R3 := (c₁ / (c₁ + c₂)) • U_1 + (c₂ / (c₁ + c₂)) • U_2
          have hw₁₂_mem : w₁₂ ∈ convexHull ℝ ({U_0, U_1, U_2} : Set R3) :=
            hConvH hMem1 hMem2 (div_nonneg hc1 (le_of_lt hc12_pos))
              (div_nonneg hc2 (le_of_lt hc12_pos)) (by field_simp [hc12])
          have hComb_eq : c₀ • U_0 + c₁ • U_1 + c₂ • U_2 = c₀ • U_0 + (c₁ + c₂) • w₁₂ := by
            dsimp [w₁₂]
            rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ c₁ hc12, mul_div_cancel₀ c₂ hc12, add_assoc]
          rw [hComb_eq]
          exact hConvH hMem0 hw₁₂_mem hc0 (le_of_lt hc12_pos) (by linarith)

    have hBary3_keep : ∀ c₀ c₁ c₂ : ℝ,
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        ι_keep (c₀ • Pi.single v_0 (1 : ℝ) + c₁ • Pi.single v_1 (1 : ℝ) +
          c₂ • Pi.single v_2 (1 : ℝ)) = E_Δ (c₀ • U_0 + c₁ • U_1 + c₂ • U_2) := by
      intro c₀ c₁ c₂ hc0 hc1 hc2 hcs
      let d : Fin 4 → ℝ := fun k =>
        if k = k_0 then c₀ else if k = k_1 then c₁ else if k = k_2 then c₂ else 0
      have hd_nn : ∀ k : Fin 4, 0 ≤ d k := by
        intro k; dsimp [d]; split_ifs <;> linarith
      have hd_sum : (∑ k : Fin 4, d k) = 1 := by
        dsimp [d, k_0, k_1, k_2, o]
        fin_cases k_3 <;>
          simp only [egbOther3, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
            Fin.reduceEq] <;> linarith
      have hLhs : (∑ k : Fin 4, d k • Pi.single (q_slot q_star k) (1 : ℝ)) =
          c₀ • Pi.single v_0 (1 : ℝ) + c₁ • Pi.single v_1 (1 : ℝ) +
          c₂ • Pi.single v_2 (1 : ℝ) := by
        dsimp [d, v_0, v_1, v_2, k_0, k_1, k_2, o]
        fin_cases k_3 <;>
          simp only [egbOther3, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
            Fin.reduceEq, zero_smul, zero_add, add_zero] <;> abel
      have hRhs : (∑ k : Fin 4, d k • p_of q_sub k) = c₀ • U_0 + c₁ • U_1 + c₂ • U_2 := by
        dsimp [d, U_0, U_1, U_2, k_0, k_1, k_2, o]
        fin_cases k_3 <;>
          simp only [egbOther3, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
            Fin.reduceEq, zero_smul, zero_add, add_zero] <;> abel
      rw [← hLhs, ← hRhs]
      exact hBary_sub d hd_nn hd_sum

    have hComb3_mem_flid : ∀ c₀ c₁ c₂ : ℝ,
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        c₀ • Pi.single v_0 (1 : ℝ) + c₁ • Pi.single v_1 (1 : ℝ) +
          c₂ • Pi.single v_2 (1 : ℝ) ∈ zhSimplexCarrier K_keep.n f_lid := by
      intro c₀ c₁ c₂ hc0 hc1 hc2 hcs
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (add_nonneg (mul_nonneg hc0 ?_) (mul_nonneg hc1 ?_)) (mul_nonneg hc2 ?_)
        · by_cases h : i = v_0 <;> simp [h]
        · by_cases h : i = v_1 <;> simp [h]
        · by_cases h : i = v_2 <;> simp [h]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have hs0 : (∑ i : Fin K_keep.n, (Pi.single v_0 (1 : ℝ) : Fin K_keep.n → ℝ) i) = 1 := by simp
        have hs1 : (∑ i : Fin K_keep.n, (Pi.single v_1 (1 : ℝ) : Fin K_keep.n → ℝ) i) = 1 := by simp
        have hs2 : (∑ i : Fin K_keep.n, (Pi.single v_2 (1 : ℝ) : Fin K_keep.n → ℝ) i) = 1 := by simp
        rw [hs0, hs1, hs2]
        linarith
      · simp only [f_lid, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hi0, hi1, hi2⟩
        simp [hi0, hi1, hi2]

    have hf_lid_img : ι_keep '' zhSimplexCarrier K_keep.n f_lid =
        E_Δ '' convexHull ℝ {U_0, U_1, U_2} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hSub : ∑ u ∈ f_lid, w u = ∑ u : Fin K_keep.n, w u :=
          Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw.2.2 u hu)
        have hSum3 : w v_0 + w v_1 + w v_2 = 1 := by
          have hIns : ∑ u ∈ f_lid, w u = w v_0 + w v_1 + w v_2 := by
            dsimp [f_lid]
            rw [Finset.sum_insert (by simp [hv_distinct.1, hv_distinct.2.1]),
                Finset.sum_insert (by simp [hv_distinct.2.2]),
                Finset.sum_singleton, add_assoc]
          linarith [hw.2.1]
        have hw_exp3 : w = w v_0 • Pi.single v_0 (1 : ℝ) +
            w v_1 • Pi.single v_1 (1 : ℝ) + w v_2 • Pi.single v_2 (1 : ℝ) := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases h0 : i = v_0
          · subst h0; simp [hv_distinct.1, hv_distinct.2.1]
          · by_cases h1 : i = v_1
            · subst h1; simp [Ne.symm hv_distinct.1, hv_distinct.2.2]
            · by_cases h2 : i = v_2
              · subst h2; simp [Ne.symm hv_distinct.2.1, Ne.symm hv_distinct.2.2]
              · have hnot : i ∉ f_lid := by simp [f_lid, h0, h1, h2]
                simp [hw.2.2 i hnot, h0, h1, h2]
        refine ⟨w v_0 • U_0 + w v_1 • U_1 + w v_2 • U_2, ?_, ?_⟩
        · rw [hConv3_eq]
          exact ⟨w v_0, w v_1, w v_2, hw.1 v_0, hw.1 v_1, hw.1 v_2, hSum3, rfl⟩
        · conv_rhs => rw [hw_exp3]
          exact (hBary3_keep (w v_0) (w v_1) (w v_2)
            (hw.1 v_0) (hw.1 v_1) (hw.1 v_2) hSum3).symm
      · rintro ⟨u, hu_conv, rfl⟩
        rw [hConv3_eq] at hu_conv
        rcases hu_conv with ⟨c₀, c₁, c₂, hc0, hc1, hc2, hcs, rfl⟩
        exact ⟨c₀ • Pi.single v_0 (1 : ℝ) + c₁ • Pi.single v_1 (1 : ℝ) +
          c₂ • Pi.single v_2 (1 : ℝ),
          hComb3_mem_flid c₀ c₁ c₂ hc0 hc1 hc2 hcs,
          hBary3_keep c₀ c₁ c₂ hc0 hc1 hc2 hcs⟩

    
    let lam1_lin : R3 →ₗ[ℝ] ℝ :=
      { toFun := fun u => (u 0 * (U_2 1 - U_0 1) - u 1 * (U_2 0 - U_0 0)) / D
        map_add' := fun x y => by
          dsimp
          change ((x 0 + y 0) * (U_2 1 - U_0 1) - (x 1 + y 1) * (U_2 0 - U_0 0)) / D =
            (x 0 * (U_2 1 - U_0 1) - x 1 * (U_2 0 - U_0 0)) / D +
            (y 0 * (U_2 1 - U_0 1) - y 1 * (U_2 0 - U_0 0)) / D
          ring
        map_smul' := fun r x => by
          dsimp
          change ((r * x 0) * (U_2 1 - U_0 1) - (r * x 1) * (U_2 0 - U_0 0)) / D =
            r * ((x 0 * (U_2 1 - U_0 1) - x 1 * (U_2 0 - U_0 0)) / D)
          ring }
    let lam2_lin : R3 →ₗ[ℝ] ℝ :=
      { toFun := fun u => ((U_1 0 - U_0 0) * u 1 - (U_1 1 - U_0 1) * u 0) / D
        map_add' := fun x y => by
          dsimp
          change ((U_1 0 - U_0 0) * (x 1 + y 1) - (U_1 1 - U_0 1) * (x 0 + y 0)) / D =
            ((U_1 0 - U_0 0) * x 1 - (U_1 1 - U_0 1) * x 0) / D +
            ((U_1 0 - U_0 0) * y 1 - (U_1 1 - U_0 1) * y 0) / D
          ring
        map_smul' := fun r x => by
          dsimp
          change ((U_1 0 - U_0 0) * (r * x 1) - (U_1 1 - U_0 1) * (r * x 0)) / D =
            r * (((U_1 0 - U_0 0) * x 1 - (U_1 1 - U_0 1) * x 0) / D)
          ring }
    let A_lin : R3 →ₗ[ℝ] (Fin K_keep.n → ℝ) :=
      { toFun := fun u =>
          (-lam1_lin u - lam2_lin u) • Pi.single v_0 (1 : ℝ) +
          lam1_lin u • Pi.single v_1 (1 : ℝ) +
          lam2_lin u • Pi.single v_2 (1 : ℝ)
        map_add' := fun x y => by
          ext i
          simp only [map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun r x => by
          ext i
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, Pi.add_apply, Pi.smul_apply]
          ring }
    let A_f : R3 →ᵃ[ℝ] (Fin K_keep.n → ℝ) :=
      { toFun := fun u => Pi.single v_0 (1 : ℝ) + A_lin (u - U_0)
        linear := A_lin
        map_vadd' := fun p v => by
          dsimp
          have hv : v + p - U_0 = v + (p - U_0) := by abel
          rw [hv, map_add]
          abel }

    have hAf_eval : ∀ u : R3, A_f u = Pi.single v_0 (1 : ℝ) + A_lin (u - U_0) :=
      fun _ => rfl

    have hlam_U1 : lam1_lin (U_1 - U_0) = 1 ∧ lam2_lin (U_1 - U_0) = 0 := by
      refine ⟨?_, ?_⟩
      · change ((U_1 0 - U_0 0) * (U_2 1 - U_0 1) - (U_1 1 - U_0 1) * (U_2 0 - U_0 0)) / D = 1
        exact div_self hD_ne
      · change ((U_1 0 - U_0 0) * (U_1 1 - U_0 1) - (U_1 1 - U_0 1) * (U_1 0 - U_0 0)) / D = 0
        ring

    have hlam_U2 : lam1_lin (U_2 - U_0) = 0 ∧ lam2_lin (U_2 - U_0) = 1 := by
      refine ⟨?_, ?_⟩
      · change ((U_2 0 - U_0 0) * (U_2 1 - U_0 1) - (U_2 1 - U_0 1) * (U_2 0 - U_0 0)) / D = 0
        ring
      · change ((U_1 0 - U_0 0) * (U_2 1 - U_0 1) - (U_1 1 - U_0 1) * (U_2 0 - U_0 0)) / D = 1
        exact div_self hD_ne

    have hAlin_U1 : A_lin (U_1 - U_0) = Pi.single v_1 (1 : ℝ) - Pi.single v_0 (1 : ℝ) := by
      change (-lam1_lin (U_1 - U_0) - lam2_lin (U_1 - U_0)) • Pi.single v_0 (1 : ℝ) +
        lam1_lin (U_1 - U_0) • Pi.single v_1 (1 : ℝ) +
        lam2_lin (U_1 - U_0) • Pi.single v_2 (1 : ℝ) = _
      rw [hlam_U1.1, hlam_U1.2]
      ext i; simp; ring

    have hAlin_U2 : A_lin (U_2 - U_0) = Pi.single v_2 (1 : ℝ) - Pi.single v_0 (1 : ℝ) := by
      change (-lam1_lin (U_2 - U_0) - lam2_lin (U_2 - U_0)) • Pi.single v_0 (1 : ℝ) +
        lam1_lin (U_2 - U_0) • Pi.single v_1 (1 : ℝ) +
        lam2_lin (U_2 - U_0) • Pi.single v_2 (1 : ℝ) = _
      rw [hlam_U2.1, hlam_U2.2]
      ext i; simp; ring

    refine ⟨f_lid, U_0, U_1, U_2, A_f, hf_lid_card, ⟨q_star, hq_star, hf_lid_sub⟩,
      hU_bounds, hD_ne, hf_lid_img, fun u hu_conv => ?_⟩
    rw [hConv3_eq] at hu_conv
    rcases hu_conv with ⟨c₀, c₁, c₂, hc0, hc1, hc2, hcs, rfl⟩
    have hDiff_u : (c₀ • U_0 + c₁ • U_1 + c₂ • U_2) - U_0 =
        c₁ • (U_1 - U_0) + c₂ • (U_2 - U_0) := by
      have h1 : U_0 = (c₀ + c₁ + c₂) • U_0 := by rw [hcs, one_smul]
      conv_lhs => rhs; rw [h1]
      simp only [add_smul, smul_sub]
      abel
    have hAf_comb : A_f (c₀ • U_0 + c₁ • U_1 + c₂ • U_2) =
        c₀ • Pi.single v_0 (1 : ℝ) + c₁ • Pi.single v_1 (1 : ℝ) +
        c₂ • Pi.single v_2 (1 : ℝ) := by
      rw [hAf_eval, hDiff_u, map_add, map_smul, map_smul, hAlin_U1, hAlin_U2]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hc0_eq : c₀ = 1 - c₁ - c₂ := by linarith
      rw [hc0_eq]
      ring
    rw [hAf_comb]
    exact ⟨hComb3_mem_flid c₀ c₁ c₂ hc0 hc1 hc2 hcs,
      hBary3_keep c₀ c₁ c₂ hc0 hc1 hc2 hcs⟩

  
  let L_keep : Fin K_keep.n → ((Fin K_keep.n → ℝ) →ₗ[ℝ] R3) := fun v =>
    if hv_mid : v ∉ V_mid then
      if hv_58 : ι_keep (Pi.single v 1) ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8} then
        Classical.choose (hStar_class2 v hv_58)
      else
        Classical.choose (hStar_class1 v hv_mid hv_58)
    else 0

  have hLkeep_spec : ∀ v : Fin K_keep.n, v ∉ V_mid →
      L_keep v (Pi.single v 1) = 0 ∧
      Set.InjOn (L_keep v) (K_keep.closedStar v) ∧
      (ι_keep (Pi.single v 1) ∉ S_out_target →
        ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_keep v '' K_keep.closedStar v) ∧
      (ι_keep (Pi.single v 1) ∈ S_out_target →
        (∀ w ∈ K_keep.closedStar v,
          0 ≤ (L_keep v w) 2 ∧ ((L_keep v w) 2 = 0 ↔ ι_keep w ∈ S_out_target)) ∧
        ∃ r : ℝ, 0 < r ∧
          {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_keep v '' K_keep.closedStar v) := by
    intro v hv_mid
    dsimp [L_keep]
    rw [dif_pos hv_mid]
    by_cases hv_58 : ι_keep (Pi.single v 1) ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8}
    · rw [dif_pos hv_58]
      exact Classical.choose_spec (hStar_class2 v hv_58)
    · rw [dif_neg hv_58]
      exact Classical.choose_spec (hStar_class1 v hv_mid hv_58)

  obtain ⟨f_neg_keep, U_neg₀, U_neg₁, U_neg₂, A_fn_keep,
    hf_neg_card, hf_neg_tet, hU_neg_raw, hU_neg_det, hf_neg_img, hA_fn_keep⟩ :=
    hLid (-1) (Or.inr rfl)
  obtain ⟨f_pos_keep, U_pos₀, U_pos₁, U_pos₂, A_fp_keep,
    hf_pos_card, hf_pos_tet, hU_pos_raw, hU_pos_det, hf_pos_img, hA_fp_keep⟩ :=
    hLid 1 (Or.inl rfl)

  have hU_neg_mem : ∀ k : Fin 3, let U := ![U_neg₀, U_neg₁, U_neg₂] k;
      |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = -(1 / 2 : ℝ) := by
    intro k
    obtain ⟨h0, h1, h2⟩ := hU_neg_raw k
    exact ⟨h0, h1, by linarith⟩

  have hU_pos_mem : ∀ k : Fin 3, let U := ![U_pos₀, U_pos₁, U_pos₂] k;
      |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = (1 / 2 : ℝ) := by
    intro k
    obtain ⟨h0, h1, h2⟩ := hU_pos_raw k
    exact ⟨h0, h1, by linarith⟩

  exact ⟨L_keep, f_neg_keep, f_pos_keep,
    U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂, A_fn_keep, A_fp_keep,
    hSat_Sout, hLkeep_spec,
    hf_neg_card, hf_neg_tet, hU_neg_mem, hU_neg_det, hf_neg_img, hA_fn_keep,
    hf_pos_card, hf_pos_tet, hU_pos_mem, hU_pos_det, hf_pos_img, hA_fp_keep⟩

