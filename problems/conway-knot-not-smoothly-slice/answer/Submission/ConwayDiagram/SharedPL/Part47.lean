import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part09
import Submission.ConwayDiagram.SharedPL.Part10
import Submission.ConwayDiagram.SharedPL.Part46

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem double_cover_general_position_bicollar : ProperDiskBicollarProp →
    ∀ (M O_B : Set R3) (V V_tilde : CombMan3)
      (p_cov : Fin V_tilde.n → Fin V.n) (τ_cov : Fin V_tilde.n → Fin V_tilde.n),
      IsOpen O_B →
      IsValidCombMan3 M V →
      IsValidCombMan3 M V_tilde →
      IsZMod2DoubleCover V V_tilde p_cov τ_cov →
      ProperEmbeddedDisk M O_B V_tilde →
      ∃ (F₀ : R3 → (Fin V.n → ℝ))
        (cirPairs₀ arcPairs₀ : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        ImmersedDiskBicollar M O_B V F₀ cirPairs₀ arcPairs₀ :=
by
  classical
  intro hBic M O_B V V_tilde p_cov τ_cov hOpen hValid_V hValid_til hCov hEmb_til
  obtain ⟨cells_til, B_til, hCont_B, hInj_B, hMaps_B, hPart_B, hAff_B, hProp_B, hRim_B, hEss_B⟩ :=
    hBic M O_B V_tilde hValid_til hOpen hEmb_til
  obtain ⟨hMaps_p, _, hBaryId, hFiber2, hBdryRefl, hSimp_p,
      d₀, D_til, Θ, deckPieces, hDeck, hMem_D, hEq_Θ⟩ :=
    zmod2_cover_bary_and_bicollar_openness M V V_tilde p_cov τ_cov cells_til B_til
      hValid_V hValid_til hCov hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B
  obtain ⟨tris₀, Ψ, rawCirs, rawArcs, hPert⟩ :=
    equivariant_crossed_grid_general_position d₀ D_til Θ deckPieces cells_til.flatten hDeck

  let combToZH : CombMan3 → ZHLoopMan3 3 := fun K =>
    { n := K.n
      starPos := fun _ w => K.pos w
      baseVert := fun w => (K.pos w).ofLp
      tets := K.tets
      oldBdry := K.oldBdry }
  let M_carr : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ M}
  let M_bdry : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ M \ interior M}
  let O_B_zh : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ O_B}

  have hBaseMap : ∀ (K : CombMan3) (w : Fin K.n → ℝ),
      (combToZH K).baseMap w = (K.geomMap w).ofLp := by
    intro K w
    dsimp only [ZHLoopMan3.baseMap, CombMan3.geomMap, combToZH]
    rw [WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WithLp.ofLp_smul]

  have hLiftZH : ∀ K : CombMan3, IsValidCombMan3 M K →
      IsValidZHLoopMan3 M_carr M_bdry (combToZH K) := by
    intro K hVK
    rcases hVK with ⟨hTetsNe, hNodupMap, hVertMem, hDetPos, hInjStar,
      hFace3Card, hEdgeLk, hVertLk, hPreconn, hMapsGeom, hOldBdry⟩
    have hGeomAdd : ∀ x y : Fin K.n → ℝ,
        K.geomMap (x + y) = K.geomMap x + K.geomMap y := by
      intro x y
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hGeomSmul : ∀ (r : ℝ) (x : Fin K.n → ℝ),
        K.geomMap (r • x) = r • K.geomMap x := by
      intro r x
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    have hGeomSingle : ∀ x : Fin K.n,
        K.geomMap (simpBarycenter K.n {x}) = K.pos x := by
      intro x
      simp [CombMan3.geomMap, simpBarycenter]
    have hSingleSum : ∀ x : Fin K.n,
        ∑ i : Fin K.n, simpBarycenter K.n {x} i = 1 := by
      intro x
      simp [simpBarycenter]
    have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
      intro t ht
      have hdet := hDetPos t ht
      have h12 : t.1 ≠ t.2.1 := by
        intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
      have h13 : t.1 ≠ t.2.2.1 := by
        intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
      have h14 : t.1 ≠ t.2.2.2 := by
        intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
      have h23 : t.2.1 ≠ t.2.2.1 := by
        intro h; rw [h] at hdet
        have hz : det3Vec (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1)
            (K.pos t.2.2.2 - K.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      have h24 : t.2.1 ≠ t.2.2.2 := by
        intro h; rw [h] at hdet
        have hz : det3Vec (K.pos t.2.2.2 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1)
            (K.pos t.2.2.2 - K.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      have h34 : t.2.2.1 ≠ t.2.2.2 := by
        intro h; rw [h] at hdet
        have hz : det3Vec (K.pos t.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1)
            (K.pos t.2.2.2 - K.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      simp [tetFinset, h12, h13, h14, h23, h24, h34]
    have hTetSetInj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets,
        tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
      fun t₁ ht₁ t₂ ht₂ heq => List.inj_on_of_nodup_map hNodupMap ht₁ ht₂ heq
    have hCard4Distinct : ∀ (w a b c : Fin K.n),
        (insert w ({a, b, c} : Finset (Fin K.n))).card = 4 →
        w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      intro w a b c hc4
      have h1 : (insert w ({a, b, c} : Finset (Fin K.n))).card ≤
          ({a, b, c} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le _ _
      have h2 : ({a, b, c} : Finset (Fin K.n)).card ≤
          ({b, c} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le _ _
      have h3 : ({b, c} : Finset (Fin K.n)).card ≤
          ({c} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le _ _
      have h4 : ({c} : Finset (Fin K.n)).card = 1 := Finset.card_singleton c
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
          Finset.insert_eq_of_mem] at hc4 h1 h2 h3 <;> omega
    have hEvenCyc : ∀ (x y z a b c w : Fin K.n),
        zhEvenCycle3 x y z a b c = true →
        ({a, b, c} : Finset (Fin K.n)) = {x, y, z} ∧
        det3Vec (K.pos b - K.pos a) (K.pos c - K.pos a) (K.pos w - K.pos a) =
          det3Vec (K.pos y - K.pos x) (K.pos z - K.pos x) (K.pos w - K.pos x) := by
      intro x y z a b c w hcyc
      unfold zhEvenCycle3 at hcyc
      rw [decide_eq_true_eq] at hcyc
      rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · refine ⟨by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, ?_⟩
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
      · refine ⟨by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, ?_⟩
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
    have hOriFaceDetNeg : ∀ t ∈ K.tets, ∀ a b c : Fin K.n,
        zhTetHasOrientedFace t a b c = true →
        ∃ w : Fin K.n,
          tetFinset t = insert w ({a, b, c} : Finset (Fin K.n)) ∧
          det3Vec (K.pos b - K.pos a) (K.pos c - K.pos a) (K.pos w - K.pos a) < 0 := by
      intro t ht a b c hface
      have hdt := hDetPos t ht
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hface
      rcases hface with ((h1 | h2) | h3) | h4
      · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.2.1 t.2.2.1 t.2.2.2 a b c t.1 h1
        refine ⟨t.1, by rw [hset]; rfl, ?_⟩
        rw [hdet_eq]
        have hneg : det3Vec (K.pos t.2.2.1 - K.pos t.2.1) (K.pos t.2.2.2 - K.pos t.2.1)
            (K.pos t.1 - K.pos t.2.1) =
          - det3Vec (K.pos t.2.1 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1)
              (K.pos t.2.2.2 - K.pos t.1) := by
          unfold det3Vec; simp only [PiLp.sub_apply]; ring
        linarith
      · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.1 t.2.2.2 t.2.2.1 a b c t.2.1 h2
        refine ⟨t.2.1, ?_, ?_⟩
        · rw [hset]; ext q; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [hdet_eq]
          have hneg : det3Vec (K.pos t.2.2.2 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1)
              (K.pos t.2.1 - K.pos t.1) =
            - det3Vec (K.pos t.2.1 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1)
                (K.pos t.2.2.2 - K.pos t.1) := by
            unfold det3Vec; simp only [PiLp.sub_apply]; ring
          linarith
      · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.1 t.2.1 t.2.2.2 a b c t.2.2.1 h3
        refine ⟨t.2.2.1, ?_, ?_⟩
        · rw [hset]; ext q; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [hdet_eq]
          have hneg : det3Vec (K.pos t.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1)
              (K.pos t.2.2.1 - K.pos t.1) =
            - det3Vec (K.pos t.2.1 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1)
                (K.pos t.2.2.2 - K.pos t.1) := by
            unfold det3Vec; simp only [PiLp.sub_apply]; ring
          linarith
      · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.1 t.2.2.1 t.2.1 a b c t.2.2.2 h4
        refine ⟨t.2.2.2, ?_, ?_⟩
        · rw [hset]; ext q; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [hdet_eq]
          have hneg : det3Vec (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.1 - K.pos t.1)
              (K.pos t.2.2.2 - K.pos t.1) =
            - det3Vec (K.pos t.2.1 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1)
                (K.pos t.2.2.2 - K.pos t.1) := by
            unfold det3Vec; simp only [PiLp.sub_apply]; ring
          linarith
    have hNoDupOriFace : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, t₁ ≠ t₂ →
        ∀ a b c : Fin K.n,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
      rintro t₁ ht₁ t₂ ht₂ hne a b c ⟨hf₁, hf₂⟩
      obtain ⟨w₁, hset₁, hD₁⟩ := hOriFaceDetNeg t₁ ht₁ a b c hf₁
      obtain ⟨w₂, hset₂, hD₂⟩ := hOriFaceDetNeg t₂ ht₂ a b c hf₂
      have hw12_ne : w₁ ≠ w₂ := by
        intro hw_eq; apply hne; apply hTetSetInj t₁ ht₁ t₂ ht₂; rw [hset₁, hset₂, hw_eq]
      have hc4_1 : (insert w₁ ({a, b, c} : Finset (Fin K.n))).card = 4 := by
        rw [← hset₁, hTetCard4 t₁ ht₁]
      obtain ⟨hw₁_a, hw₁_b, hw₁_c, _, _, _⟩ := hCard4Distinct w₁ a b c hc4_1
      let U : R3 := K.pos b - K.pos a
      let Vv : R3 := K.pos c - K.pos a
      let W₁ : R3 := K.pos w₁ - K.pos a
      let W₂ : R3 := K.pos w₂ - K.pos a
      let D₁ : ℝ := det3Vec U Vv W₁
      let D₂ : ℝ := det3Vec U Vv W₂
      have hD₁_neg : D₁ < 0 := hD₁
      have hD₂_neg : D₂ < 0 := hD₂
      have hD₁_ne : D₁ ≠ 0 := ne_of_lt hD₁_neg
      let α : ℝ := det3Vec W₂ Vv W₁ / D₁
      let β : ℝ := det3Vec U W₂ W₁ / D₁
      let γ : ℝ := D₂ / D₁
      have hγ_pos : 0 < γ := div_pos_of_neg_of_neg hD₂_neg hD₁_neg
      have hCramer : W₂ = α • U + β • Vv + γ • W₁ := by
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
        have hPoly : D₁ * W₂ k =
            det3Vec W₂ Vv W₁ * U k + det3Vec U W₂ W₁ * Vv k + D₂ * W₁ k := by
          dsimp only [D₁, D₂, det3Vec]
          rcases hk with rfl | rfl | rfl <;> ring
        dsimp only [α, β, γ]
        field_simp [hD₁_ne]
        linarith [hPoly]
      let B : ℝ := 1 + |α| + |β| + γ
      have hα_abs : 0 ≤ |α| := abs_nonneg α
      have hβ_abs : 0 ≤ |β| := abs_nonneg β
      have hB_pos : 0 < B := by dsimp only [B]; linarith
      have h12B_pos : 0 < 12 * B := by linarith
      let ε : ℝ := min (1 / 6) (1 / (12 * B))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos one_pos h12B_pos)
      have hε_le6 : ε ≤ 1 / 6 := min_le_left _ _
      have hε_leB : ε ≤ 1 / (12 * B) := min_le_right _ _
      have hεB : ε * B ≤ 1 / 12 := by
        calc ε * B ≤ (1 / (12 * B)) * B := mul_le_mul_of_nonneg_right hε_leB (le_of_lt hB_pos)
          _ = 1 / 12 := by field_simp [ne_of_gt hB_pos]
      have hε_sum_lt : ε * (|α| + |β| + γ) < 1 / 12 := by
        have hlt : |α| + |β| + γ < B := by dsimp only [B]; linarith
        have h1 : ε * (|α| + |β| + γ) < ε * B := mul_lt_mul_of_pos_left hlt hε_pos
        linarith
      have hεα_lo : -(1 / 12 : ℝ) < ε * α := by
        have h1 : -|α| ≤ α := neg_abs_le α
        have h2 : -(ε * |α|) ≤ ε * α := by nlinarith
        have h3 : ε * |α| ≤ ε * (|α| + |β| + γ) := by nlinarith
        linarith
      have hεβ_lo : -(1 / 12 : ℝ) < ε * β := by
        have h1 : -|β| ≤ β := neg_abs_le β
        have h2 : -(ε * |β|) ≤ ε * β := by nlinarith
        have h3 : ε * |β| ≤ ε * (|α| + |β| + γ) := by nlinarith
        linarith
      have hε_tot_hi : ε * (α + β + γ) < 1 / 12 := by
        have h1 : α ≤ |α| := le_abs_self α
        have h2 : β ≤ |β| := le_abs_self β
        have h3 : ε * (α + β + γ) ≤ ε * (|α| + |β| + γ) := by nlinarith
        linarith
      let c_b : ℝ := 1 / 3 + ε * α
      let c_c : ℝ := 1 / 3 + ε * β
      let c_w1 : ℝ := ε * γ
      let c_a : ℝ := 1 - c_b - c_c - c_w1
      have hcb_pos : 0 < c_b := by dsimp only [c_b]; linarith
      have hcc_pos : 0 < c_c := by dsimp only [c_c]; linarith
      have hcw1_pos : 0 < c_w1 := mul_pos hε_pos hγ_pos
      have hca_pos : 0 < c_a := by
        have heq : c_a = 1 / 3 - ε * (α + β + γ) := by dsimp only [c_a, c_b, c_c, c_w1]; ring
        linarith
      let mkComb4 : Fin K.n → Fin K.n → Fin K.n → Fin K.n → ℝ → ℝ → ℝ → ℝ → (Fin K.n → ℝ) :=
        fun x₀ x₁ x₂ x₃ r₀ r₁ r₂ r₃ =>
          r₀ • simpBarycenter K.n {x₀} + r₁ • simpBarycenter K.n {x₁} +
          r₂ • simpBarycenter K.n {x₂} + r₃ • simpBarycenter K.n {x₃}
      have hCombInStar : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (w : Fin K.n)
          (r₀ r₁ r₂ r₃ : ℝ),
          t ∈ K.tets →
          tetFinset t = insert w ({a, b, c} : Finset (Fin K.n)) →
          0 ≤ r₀ → 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ r₃ → r₀ + r₁ + r₂ + r₃ = 1 →
          mkComb4 a b c w r₀ r₁ r₂ r₃ ∈ K.closedStar a := by
        intro t w r₀ r₁ r₂ r₃ ht hset hr₀ hr₁ hr₂ hr₃ hsum
        refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
        · rw [hset]; simp
        · intro i
          dsimp only [mkComb4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hb0 : 0 ≤ simpBarycenter K.n {a} i := by simp [simpBarycenter]; split_ifs <;> norm_num
          have hb1 : 0 ≤ simpBarycenter K.n {b} i := by simp [simpBarycenter]; split_ifs <;> norm_num
          have hb2 : 0 ≤ simpBarycenter K.n {c} i := by simp [simpBarycenter]; split_ifs <;> norm_num
          have hb3 : 0 ≤ simpBarycenter K.n {w} i := by simp [simpBarycenter]; split_ifs <;> norm_num
          nlinarith
        · dsimp only [mkComb4]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingleSum, mul_one]
          exact hsum
        · intro i hi
          rw [hset] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hiw, hia, hib, hic⟩
          dsimp only [mkComb4]
          simp [simpBarycenter, hia, hib, hic, hiw]
      let z₁ := mkComb4 a b c w₁ c_a c_b c_c c_w1
      let z₂ := mkComb4 a b c w₂ (1 / 3 - ε) (1 / 3) (1 / 3) ε
      have hz₁_star : z₁ ∈ K.closedStar a :=
        hCombInStar t₁ w₁ c_a c_b c_c c_w1 ht₁ hset₁
          (le_of_lt hca_pos) (le_of_lt hcb_pos) (le_of_lt hcc_pos) (le_of_lt hcw1_pos)
          (by dsimp only [c_a]; ring)
      have hz₂_star : z₂ ∈ K.closedStar a :=
        hCombInStar t₂ w₂ (1 / 3 - ε) (1 / 3) (1 / 3) ε ht₂ hset₂
          (by linarith) (by norm_num) (by norm_num) (le_of_lt hε_pos) (by ring)
      have hGeom_z₁ : K.geomMap z₁ =
          c_a • K.pos a + c_b • K.pos b + c_c • K.pos c + c_w1 • K.pos w₁ := by
        dsimp only [z₁, mkComb4]
        rw [hGeomAdd, hGeomAdd, hGeomAdd, hGeomSmul, hGeomSmul, hGeomSmul, hGeomSmul,
            hGeomSingle, hGeomSingle, hGeomSingle, hGeomSingle]
      have hGeom_z₂ : K.geomMap z₂ =
          (1 / 3 - ε) • K.pos a + (1 / 3 : ℝ) • K.pos b + (1 / 3 : ℝ) • K.pos c +
            ε • K.pos w₂ := by
        dsimp only [z₂, mkComb4]
        rw [hGeomAdd, hGeomAdd, hGeomAdd, hGeomSmul, hGeomSmul, hGeomSmul, hGeomSmul,
            hGeomSingle, hGeomSingle, hGeomSingle, hGeomSingle]
      have hGeom_eq : K.geomMap z₁ = K.geomMap z₂ := by
        rw [hGeom_z₁, hGeom_z₂]
        have hRewrite : c_a • K.pos a + c_b • K.pos b + c_c • K.pos c + c_w1 • K.pos w₁ =
            K.pos a + (1 / 3 : ℝ) • U + (1 / 3 : ℝ) • Vv + ε • (α • U + β • Vv + γ • W₁) := by
          dsimp only [c_a, c_b, c_c, c_w1, U, Vv, W₁]
          module
        rw [hRewrite, ← hCramer]
        dsimp only [U, Vv, W₂]
        module
      have hz_eq : z₁ = z₂ := hInjStar a hz₁_star hz₂_star hGeom_eq
      have heval := congrFun hz_eq w₁
      have hz₁_w₁ : z₁ w₁ = c_w1 := by
        dsimp only [z₁, mkComb4]
        simp [simpBarycenter, hw₁_a, hw₁_b, hw₁_c]
      have hz₂_w₁ : z₂ w₁ = 0 := by
        dsimp only [z₂, mkComb4]
        simp [simpBarycenter, hw₁_a, hw₁_b, hw₁_c, hw12_ne]
      rw [hz₁_w₁, hz₂_w₁] at heval
      linarith [hcw1_pos]
    refine ⟨hTetsNe, hNodupMap, hTetCard4, hVertMem, hNoDupOriFace,
      fun v => ⟨fun t ht _ => hDetPos t ht, hInjStar v⟩,
      hFace3Card, hEdgeLk, hVertLk, hPreconn, ?_, ?_⟩
    · intro w hw
      show WithLp.toLp 2 ((combToZH K).baseMap w) ∈ M
      rw [hBaseMap K w, WithLp.toLp_ofLp]
      exact hMapsGeom hw
    · intro f hf
      refine ⟨(hOldBdry f hf).1, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      show WithLp.toLp 2 ((combToZH K).baseMap w) ∈ M \ interior M
      rw [hBaseMap K w, WithLp.toLp_ofLp]
      exact (hOldBdry f hf).2 ⟨w, hw, rfl⟩

  have hZH_V : IsValidZHLoopMan3 M_carr M_bdry (combToZH V) := hLiftZH V hValid_V
  have hZH_til : IsValidZHLoopMan3 M_carr M_bdry (combToZH V_tilde) := hLiftZH V_tilde hValid_til

  have hSqRimEq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      zhSqRim t = mkCubePt (sqPerimParam 1 (8 * t)) 0 := by
    intro t ⟨ht0, ht1⟩
    rcases lt_or_eq_of_le ht1 with ht_lt1 | rfl
    · have hfl : Int.floor (8 * t / (8 * (1 : ℝ))) = 0 := by
        rw [show 8 * t / (8 * (1 : ℝ)) = t by ring]
        exact Int.floor_eq_iff.mpr ⟨by norm_num; exact ht0, by norm_num; exact ht_lt1⟩
      unfold zhSqRim mkCubePt sqPerimParam
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
      simp only [hfl, Int.cast_zero, mul_zero, sub_zero]
      by_cases h1 : t ≤ 1 / 4
      · rw [if_pos h1]
        rcases lt_or_eq_of_le h1 with h1_lt | rfl
        · rw [if_pos (by linarith : 8 * t < 2 * 1)]
          try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)
        · rw [if_neg (by norm_num : ¬ (8 * (1 / 4 : ℝ) < 2 * 1)),
              if_pos (by norm_num : 8 * (1 / 4 : ℝ) < 4 * 1)]
          try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)
      · rw [if_neg h1]
        by_cases h2 : t ≤ 1 / 2
        · rw [if_pos h2, if_neg (by linarith : ¬ (8 * t < 2 * 1))]
          rcases lt_or_eq_of_le h2 with h2_lt | rfl
          · rw [if_pos (by linarith : 8 * t < 4 * 1)]
            try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)
          · rw [if_neg (by norm_num : ¬ (8 * (1 / 2 : ℝ) < 4 * 1)),
                if_pos (by norm_num : 8 * (1 / 2 : ℝ) < 6 * 1)]
            try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)
        · rw [if_neg h2]
          by_cases h3 : t ≤ 3 / 4
          · rw [if_pos h3,
                if_neg (by linarith : ¬ (8 * t < 2 * 1)),
                if_neg (by linarith : ¬ (8 * t < 4 * 1))]
            rcases lt_or_eq_of_le h3 with h3_lt | rfl
            · rw [if_pos (by linarith : 8 * t < 6 * 1)]
              try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)
            · rw [if_neg (by norm_num : ¬ (8 * (3 / 4 : ℝ) < 6 * 1))]
              try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)
          · rw [if_neg h3,
                if_neg (by linarith : ¬ (8 * t < 2 * 1)),
                if_neg (by linarith : ¬ (8 * t < 4 * 1)),
                if_neg (by linarith : ¬ (8 * t < 6 * 1))]
            try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)
    · unfold zhSqRim mkCubePt sqPerimParam
      rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
      have hfl1 : Int.floor ((8 * (1 : ℝ)) / (8 * (1 : ℝ))) = 1 := by norm_num
      simp only [hfl1, Int.cast_one]
      norm_num
      try (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num)

  have hRim_B_zh : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      B_til x ∉ (combToZH V_tilde).newBdryCarrier ∧
      (combToZH V_tilde).baseMap (B_til x) ∈ O_B_zh := by
    intro x hx hmax
    refine ⟨(hRim_B x hx hmax).1, ?_⟩
    show WithLp.toLp 2 ((combToZH V_tilde).baseMap (B_til x)) ∈ O_B
    rw [hBaseMap V_tilde (B_til x), WithLp.toLp_ofLp]
    exact (hRim_B x hx hmax).2

  have hEss_B_zh : ¬ IsZHNullhomotopicLoopIn (O_B_zh ∩ M_bdry)
      (fun t => (combToZH V_tilde).baseMap (B_til (zhSqRim t))) := by
    rintro ⟨H, p₀, _, hContH, hMapsH, hPerH, hEndsH⟩
    apply hEss_B
    let Sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let S₁ : Set (ℝ × ℝ) := {st ∈ Sq | st.1 ≤ 1 / 2}
    let S₂ : Set (ℝ × ℝ) := {st ∈ Sq | 1 / 2 ≤ st.1}
    let f₁ : ℝ × ℝ → Fin 3 → ℝ := fun st => H (2 * st.1, st.2)
    let f₂ : ℝ × ℝ → Fin 3 → ℝ := fun st => H (2 - 2 * st.1, 0)
    let H_fin : ℝ × ℝ → Fin 3 → ℝ := fun st => if st.1 ≤ 1 / 2 then f₁ st else f₂ st
    have hClosedSq : IsClosed Sq := isClosed_Icc.prod isClosed_Icc
    have hClosedS₁ : IsClosed S₁ := hClosedSq.inter (isClosed_le continuous_fst continuous_const)
    have hClosedS₂ : IsClosed S₂ := hClosedSq.inter (isClosed_le continuous_const continuous_fst)
    have hCont1 : ContinuousOn f₁ S₁ := by
      refine hContH.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn ?_
      rintro ⟨s, t⟩ ⟨⟨⟨hs0, _⟩, ht⟩, hs_half⟩
      exact ⟨⟨by linarith, by linarith⟩, ht⟩
    have hCont2 : ContinuousOn f₂ S₂ := by
      refine hContH.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk
        continuous_const).continuousOn ?_
      rintro ⟨s, t⟩ ⟨⟨⟨_, hs1⟩, _⟩, hs_half⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
    have hContH_fin : ContinuousOn H_fin Sq := by
      have hSub : Sq ⊆ S₁ ∪ S₂ := fun st hst =>
        (le_total st.1 (1 / 2)).imp (fun h => ⟨hst, h⟩) (fun h => ⟨hst, h⟩)
      refine (ContinuousOn.union_of_isClosed ?_ ?_ hClosedS₁ hClosedS₂).mono hSub
      · exact hCont1.congr fun st hst => if_pos hst.2
      · refine hCont2.congr fun st hst => ?_
        dsimp only [H_fin]
        by_cases hle : st.1 ≤ 1 / 2
        · rw [if_pos hle]
          have hs_eq : st.1 = 1 / 2 := le_antisymm hle hst.2
          dsimp only [f₁, f₂]
          rw [hs_eq]
          norm_num
          rw [(hEndsH st.2 hst.1.2).2, (hEndsH 0 ⟨by norm_num, by norm_num⟩).2]
        · exact if_neg hle
    have hContToLp : Continuous (fun x : Fin 3 → ℝ => (WithLp.toLp 2 x : R3)) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
    refine ⟨fun st => WithLp.toLp 2 (H_fin st), hContToLp.comp_continuousOn hContH_fin, ?_, ?_, ?_⟩
    · intro s hs t ht
      dsimp only [H_fin, f₁, f₂]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle]
        exact hMapsH (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht
      · rw [if_neg hle]
        exact hMapsH (2 - 2 * s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ 0 ⟨by norm_num, by norm_num⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_fin, f₁]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
        rw [(hEndsH t ht).1]
        dsimp only
        rw [hSqRimEq t ht, hBaseMap, WithLp.toLp_ofLp]
        try rfl
      · dsimp only [H_fin, f₂]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
        rw [show (2 : ℝ) - 2 * 1 = 0 by ring]
        rw [(hEndsH 0 ⟨by norm_num, by norm_num⟩).1]
        dsimp only
        rw [hSqRimEq 0 ⟨by norm_num, by norm_num⟩, hBaseMap, WithLp.toLp_ofLp]
        try rfl
    · intro s hs
      dsimp only [H_fin, f₁, f₂]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle, if_pos hle, hPerH (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      · rw [if_neg hle, if_neg hle]

  have hBase_p : ∀ z : Fin V_tilde.n → ℝ,
      (combToZH V).baseMap (pushBary p_cov z) = (combToZH V_tilde).baseMap z := by
    intro z
    rw [hBaseMap V (pushBary p_cov z), hBaseMap V_tilde z, (hBaryId z).2.2]

  obtain ⟨F₀, cells_F₀, hCont_F₀, hMaps_F₀, hPart_F₀, hAff_F₀, hProp_F₀, hRim_F₀, hEss_F₀,
      hLoc_F₀, hNoTriple_F₀, hSingEq_F₀, hCirInt_F₀⟩ :=
    zh_perturbed_prism_partition_and_rim_homotopy 3 M_carr M_bdry O_B_zh
      (combToZH V) (combToZH V_tilde) p_cov τ_cov cells_til B_til
      d₀ D_til Θ deckPieces tris₀ Ψ rawCirs rawArcs
      hZH_til hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B hRim_B_zh hEss_B_zh
      hMaps_p hBase_p hFiber2 hBdryRefl hSimp_p hDeck hMem_D hEq_Θ hPert

  rcases hPert with ⟨_, _, _, _, _, _, _, hRawCirs, hRawArcs, hRawDisj, _, _⟩
  obtain ⟨cirPairs₀, arcPairs₀, hClause9⟩ :=
    zh_double_locus_star_partner_pairing 3 M_carr M_bdry (combToZH V) F₀ cells_F₀
      rawCirs rawArcs hZH_V hCont_F₀ hMaps_F₀ hPart_F₀ hAff_F₀ hProp_F₀
      hLoc_F₀ hNoTriple_F₀ hRawCirs hRawArcs hRawDisj hSingEq_F₀ hCirInt_F₀

  have hRim_F₀_R3 : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      F₀ x ∉ V.newBdryCarrier ∧ V.geomMap (F₀ x) ∈ O_B := by
    intro x hx hmax
    refine ⟨(hRim_F₀ x hx hmax).1, ?_⟩
    have hm := (hRim_F₀ x hx hmax).2
    change WithLp.toLp 2 ((combToZH V).baseMap (F₀ x)) ∈ O_B at hm
    rw [hBaseMap V (F₀ x), WithLp.toLp_ofLp] at hm
    exact hm

  have hEss_F₀_R3 : ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
      (fun t => V.geomMap (F₀ (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0))) := by
    rintro ⟨H, hContH, hMapsH, hEndsH, hPerH⟩
    apply hEss_F₀
    have hContOfLp : Continuous (fun x : R3 => (x.ofLp : Fin 3 → ℝ)) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.continuous
    have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨fun st => (H st).ofLp, (H (0, 0)).ofLp, ?_, hContOfLp.comp_continuousOn hContH, ?_, ?_, ?_⟩
    · have hm := hMapsH 0 h01 0 h01
      exact ⟨by show WithLp.toLp 2 (H (0, 0)).ofLp ∈ O_B; rw [WithLp.toLp_ofLp]; exact hm.1,
             by show WithLp.toLp 2 (H (0, 0)).ofLp ∈ M \ interior M; rw [WithLp.toLp_ofLp]; exact hm.2⟩
    · intro s hs t ht
      have hm := hMapsH s hs t ht
      exact ⟨by show WithLp.toLp 2 (H (s, t)).ofLp ∈ O_B; rw [WithLp.toLp_ofLp]; exact hm.1,
             by show WithLp.toLp 2 (H (s, t)).ofLp ∈ M \ interior M; rw [WithLp.toLp_ofLp]; exact hm.2⟩
    · intro s hs
      exact congrArg WithLp.ofLp (hPerH s hs)
    · intro t ht
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [congrArg WithLp.ofLp (hEndsH t ht).1]
        dsimp only
        rw [← hBaseMap V]
        try rfl
      · rw [congrArg WithLp.ofLp (hEndsH t ht).2, ← congrArg WithLp.ofLp (hEndsH 0 h01).1]

  rcases hLoc_F₀ with ⟨r_loc, hr_loc, hInj_loc, hSheet_loc⟩
  refine ⟨F₀, cirPairs₀, arcPairs₀,
    hCont_F₀, hMaps_F₀,
    ⟨cells_F₀, hPart_F₀, hAff_F₀⟩,
    hProp_F₀, hRim_F₀_R3, hEss_F₀_R3,
    ⟨r_loc, hr_loc, hInj_loc, fun p hp q hq hqp hEq =>
      ⟨(hSheet_loc p hp q hq hqp hEq).1, (hSheet_loc p hp q hq hqp hEq).2 r_loc hr_loc⟩⟩,
    hNoTriple_F₀, hClause9⟩


theorem comb_bicollar_star_local_surjectivity : ∀ (M : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ),
      IsValidCombMan3 M V →
      IsLocallyInjCombBicollar V F r_loc →
      ∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 →
      ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
      ∃ η_open : ℝ, 0 < η_open ∧
        ∀ w ∈ V.carrier, ‖w - F x₀‖ < η_open →
        ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F x₁ = w :=
by
  classical
  intro M V F r_loc hValid hBic x₀ hx₀ hx₀_z r₁ hr₁_pos hr₁_le
  rcases hValid with ⟨_hTets_ne, hNodup_map, _hVertCov, hDet_pos, hInj_star,
    _hFace12, hEdgeLk, hVertLk, _⟩
  rcases hBic with ⟨_hr_loc, hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hProp_F, hLocInj_F⟩

  
  
  
  have hMapNodupInj : ∀ {α β : Type} (L : List α) (f : α → β),
      (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
    intro α β L f
    induction L with
    | nil =>
      intro _ x hx
      cases hx
    | cons hd tl ih =>
      intro hnd x hx y hy hfeq
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hxtl <;>
        rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exact False.elim (hnd.1 (hfeq ▸ List.mem_map_of_mem hytl))
      · exact False.elim (hnd.1 (hfeq.symm ▸ List.mem_map_of_mem hxtl))
      · exact ih hnd.2 x hxtl y hytl hfeq

  have hTetEq : ∀ {t₁ t₂}, t₁ ∈ V.tets → t₂ ∈ V.tets →
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun ht₁ ht₂ h => hMapNodupInj V.tets tetFinset hNodup_map _ ht₁ _ ht₂ h

  have hTetDistinct : ∀ t ∈ V.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hd := hDet_pos t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h, sub_self] at hd; unfold det3Vec at hd; simp at hd
    · intro h; rw [h, sub_self] at hd; unfold det3Vec at hd; simp at hd
    · intro h; rw [h, sub_self] at hd; unfold det3Vec at hd; simp at hd
    · intro h; rw [h] at hd
      have hz : det3Vec (V.pos t.2.2.1 - V.pos t.1) (V.pos t.2.2.1 - V.pos t.1)
          (V.pos t.2.2.2 - V.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    · intro h; rw [h] at hd
      have hz : det3Vec (V.pos t.2.2.2 - V.pos t.1) (V.pos t.2.2.1 - V.pos t.1)
          (V.pos t.2.2.2 - V.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    · intro h; rw [h] at hd
      have hz : det3Vec (V.pos t.2.1 - V.pos t.1) (V.pos t.2.2.2 - V.pos t.1)
          (V.pos t.2.2.2 - V.pos t.1) = 0 := by unfold det3Vec; ring
      linarith

  have hTetCard4 : ∀ t ∈ V.tets, (tetFinset t).card = 4 := by
    intro t ht
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDistinct t ht
    unfold tetFinset
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]

  have hPosSuppSub : ∀ {s f : Finset (Fin V.n)} {w : Fin V.n → ℝ},
      w ∈ simplexCarrier V.n f → (∀ u ∈ s, 0 < w u) → s ⊆ f := by
    intro s f w hw hpos u hu
    by_contra hunf
    linarith [hpos u hu, hw.2.2 u hunf]

  have hNoBdry_4 : ∀ t ∈ V.tets, ∀ w ∈ simplexCarrier V.n (tetFinset t),
      (∀ u ∈ tetFinset t, 0 < w u) → w ∉ V.bdryCarrier := by
    rintro t ht w _ hpos ⟨f, ⟨hf_card, _⟩, hw_f⟩
    have hle : (tetFinset t).card ≤ f.card := Finset.card_le_card (hPosSuppSub hw_f hpos)
    rw [hTetCard4 t ht, hf_card] at hle
    omega

  have hNoBdry_3 : ∀ t_a ∈ V.tets, ∀ t_b ∈ V.tets, t_a ≠ t_b →
      (tetFinset t_a ∩ tetFinset t_b).card = 3 →
      ∀ w ∈ simplexCarrier V.n (tetFinset t_a ∩ tetFinset t_b),
      (∀ u ∈ tetFinset t_a ∩ tetFinset t_b, 0 < w u) → w ∉ V.bdryCarrier := by
    rintro t_a hta t_b htb hne hcard3 w _ hpos ⟨f', ⟨hf'_card, hf'_len⟩, hw_f'⟩
    have hsub : tetFinset t_a ∩ tetFinset t_b ⊆ f' := hPosSuppSub hw_f' hpos
    have hfeq : tetFinset t_a ∩ tetFinset t_b = f' :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← hfeq] at hf'_len
    let L := V.tets.filter (fun t => decide (tetFinset t_a ∩ tetFinset t_b ⊆ tetFinset t))
    have hL_len : L.length = 1 := hf'_len
    have hta_L : t_a ∈ L :=
      List.mem_filter.mpr ⟨hta, decide_eq_true Finset.inter_subset_left⟩
    have htb_L : t_b ∈ L :=
      List.mem_filter.mpr ⟨htb, decide_eq_true Finset.inter_subset_right⟩
    cases hL_eq : L with
    | nil => rw [hL_eq] at hL_len; simp at hL_len
    | cons t₀ tl =>
      cases tl with
      | nil =>
        rw [hL_eq] at hta_L htb_L
        simp only [List.mem_singleton] at hta_L htb_L
        exact hne (hta_L.trans htb_L.symm)
      | cons t₁ tl' =>
        rw [hL_eq] at hL_len; simp at hL_len

  let Adj : Finset (Fin V.n) →
      (Fin V.n × Fin V.n × Fin V.n × Fin V.n) →
      (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → Prop :=
    fun S t_a t_b =>
      t_a ∈ V.tets ∧ t_b ∈ V.tets ∧ S ⊆ tetFinset t_a ∧ S ⊆ tetFinset t_b ∧
      t_a ≠ t_b ∧ (tetFinset t_a ∩ tetFinset t_b).card = 3

  have hAdjMono : ∀ {S₁ S₂ : Finset (Fin V.n)} {t₁ t₂},
      S₁ ⊆ S₂ → Relation.ReflTransGen (Adj S₂) t₁ t₂ →
      Relation.ReflTransGen (Adj S₁) t₁ t₂ := by
    intro S₁ S₂ t₁ t₂ hSub hWalk
    induction hWalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      exact ih.tail ⟨hab.1, hab.2.1, hSub.trans hab.2.2.1, hSub.trans hab.2.2.2.1,
        hab.2.2.2.2.1, hab.2.2.2.2.2⟩

  have hConn4 : ∀ (S : Finset (Fin V.n)), S.card = 4 →
      ∀ t₁ ∈ V.tets, S ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S) t₁ t₂ := by
    intro S hcard t₁ ht₁ hs₁ t₂ ht₂ hs₂
    have heq₁ : S = tetFinset t₁ :=
      Finset.eq_of_subset_of_card_le hs₁ (by rw [hTetCard4 t₁ ht₁, hcard])
    have heq₂ : S = tetFinset t₂ :=
      Finset.eq_of_subset_of_card_le hs₂ (by rw [hTetCard4 t₂ ht₂, hcard])
    rw [hTetEq ht₁ ht₂ (heq₁.symm.trans heq₂)]

  have hConn3 : ∀ (S : Finset (Fin V.n)), S.card = 3 →
      ∀ t₁ ∈ V.tets, S ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S) t₁ t₂ := by
    intro S hcard t₁ ht₁ hs₁ t₂ ht₂ hs₂
    by_cases hEq : t₁ = t₂
    · subst hEq; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨ht₁, ht₂, hs₁, hs₂, hEq, ?_⟩
      have hsub_int : S ⊆ tetFinset t₁ ∩ tetFinset t₂ := Finset.subset_inter hs₁ hs₂
      have hge3 : 3 ≤ (tetFinset t₁ ∩ tetFinset t₂).card := by
        rw [← hcard]; exact Finset.card_le_card hsub_int
      have hle4 : (tetFinset t₁ ∩ tetFinset t₂).card ≤ 4 := by
        rw [← hTetCard4 t₁ ht₁]; exact Finset.card_le_card Finset.inter_subset_left
      have hne4 : (tetFinset t₁ ∩ tetFinset t₂).card ≠ 4 := by
        intro hc4
        have hi₁ : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hTetCard4 t₁ ht₁, hc4])
        have hi₂ : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hTetCard4 t₂ ht₂, hc4])
        exact hEq (hTetEq ht₁ ht₂ (hi₁.symm.trans hi₂))
      omega

  have hConn2 : ∀ (e : Finset (Fin V.n)), e.card = 2 →
      ∀ t₁ ∈ V.tets, e ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, e ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj e) t₁ t₂ := by
    intro e hcard t₁ ht₁ he₁ t₂ ht₂ he₂
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hGraph : IsSimpleGraphConn lkVerts lkEdges :=
      (hEdgeLk e hcard ⟨he_ne, t₁, ht₁, he₁⟩).1
    have hPick : ∀ t ∈ V.tets, e ⊆ tetFinset t →
        ∃ u ∈ tetFinset t \ e, u ∈ lkVerts := by
      intro t ht het
      have hsd_card : (tetFinset t \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset het, hTetCard4 t ht, hcard]
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t \ e).card)
      refine ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ u, tetFinset t \ e, ?_, hu⟩⟩
      exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true het⟩, rfl⟩
    obtain ⟨u₁, hu₁_sd, hu₁_lk⟩ := hPick t₁ ht₁ he₁
    obtain ⟨u₂, hu₂_sd, hu₂_lk⟩ := hPick t₂ ht₂ he₂
    have hWalk := hGraph.2 u₁ hu₁_lk u₂ hu₂_lk
    have hStepInd : ∀ {w : Fin V.n},
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) u₁ w →
        ∀ t_w ∈ V.tets, e ⊆ tetFinset t_w → w ∈ tetFinset t_w \ e →
        Relation.ReflTransGen (Adj e) t₁ t_w := by
      intro w hRel
      induction hRel with
      | refl =>
        intro t_w htw hetw hu₁_tw
        have hu₁_not : u₁ ∉ e := (Finset.mem_sdiff.mp hu₁_sd).2
        have hc3 : (insert u₁ e).card = 3 := by
          rw [Finset.card_insert_of_notMem hu₁_not, hcard]
        exact hAdjMono (Finset.subset_insert u₁ e)
          (hConn3 (insert u₁ e) hc3
            t₁ ht₁ (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₁_sd).1, he₁⟩)
            t_w htw (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₁_tw).1, hetw⟩))
      | @tail b c _ hbc ih =>
        intro t_c htc hetc hc_tc
        rcases hbc with ⟨s, hs_lk, hb_s, hc_s⟩
        rcases List.mem_map.mp hs_lk with ⟨t_mid, ht_mid_filt, rfl⟩
        rcases List.mem_filter.mp ht_mid_filt with ⟨ht_mid, he_mid_dec⟩
        have he_mid : e ⊆ tetFinset t_mid := of_decide_eq_true he_mid_dec
        have hc_not : c ∉ e := (Finset.mem_sdiff.mp hc_s).2
        have hc3 : (insert c e).card = 3 := by
          rw [Finset.card_insert_of_notMem hc_not, hcard]
        exact Relation.ReflTransGen.trans
          (ih t_mid ht_mid he_mid hb_s)
          (hAdjMono (Finset.subset_insert c e)
            (hConn3 (insert c e) hc3
              t_mid ht_mid (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hc_s).1, he_mid⟩)
              t_c htc (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hc_tc).1, hetc⟩)))
    exact hStepInd hWalk t₂ ht₂ he₂ hu₂_sd

  have hConn1 : ∀ (S : Finset (Fin V.n)), S.card = 1 →
      ∀ t₁ ∈ V.tets, S ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S) t₁ t₂ := by
    intro S hcard t₁ ht₁ hs₁ t₂ ht₂ hs₂
    obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hcard
    have hv₁ : v₀ ∈ tetFinset t₁ := hs₁ (Finset.mem_singleton_self v₀)
    have hv₂ : v₀ ∈ tetFinset t₂ := hs₂ (Finset.mem_singleton_self v₀)
    let lkTris := (V.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map
      (fun t => tetFinset t \ {v₀})
    let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
    have hGraph : IsSimpleGraphConn lkVerts lkTris := (hVertLk v₀).1
    have hPick : ∀ t ∈ V.tets, v₀ ∈ tetFinset t →
        ∃ u ∈ tetFinset t \ {v₀}, u ∈ lkVerts := by
      intro t ht hvt
      have hsub : ({v₀} : Finset (Fin V.n)) ⊆ tetFinset t :=
        Finset.singleton_subset_iff.mpr hvt
      have hsd_card : (tetFinset t \ {v₀}).card = 3 := by
        rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t ht, Finset.card_singleton]
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t \ {v₀}).card)
      refine ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ u, tetFinset t \ {v₀}, ?_, hu⟩⟩
      exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
    obtain ⟨u₁, hu₁_sd, hu₁_lk⟩ := hPick t₁ ht₁ hv₁
    obtain ⟨u₂, hu₂_sd, hu₂_lk⟩ := hPick t₂ ht₂ hv₂
    have hWalk := hGraph.2 u₁ hu₁_lk u₂ hu₂_lk
    have hStepInd : ∀ {w : Fin V.n},
        Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) u₁ w →
        ∀ t_w ∈ V.tets, v₀ ∈ tetFinset t_w → w ∈ tetFinset t_w \ {v₀} →
        Relation.ReflTransGen (Adj {v₀}) t₁ t_w := by
      intro w hRel
      induction hRel with
      | refl =>
        intro t_w htw hvtw hu₁_tw
        have hu₁_not : u₁ ∉ ({v₀} : Finset (Fin V.n)) := (Finset.mem_sdiff.mp hu₁_sd).2
        have hc2 : (insert u₁ ({v₀} : Finset (Fin V.n))).card = 2 := by
          rw [Finset.card_insert_of_notMem hu₁_not, Finset.card_singleton]
        exact hAdjMono (Finset.subset_insert u₁ {v₀})
          (hConn2 (insert u₁ {v₀}) hc2
            t₁ ht₁ (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₁_sd).1, hs₁⟩)
            t_w htw (Finset.insert_subset_iff.mpr
              ⟨(Finset.mem_sdiff.mp hu₁_tw).1, Finset.singleton_subset_iff.mpr hvtw⟩))
      | @tail b c _ hbc ih =>
        intro t_c htc hvtc hc_tc
        rcases hbc with ⟨f, hf_lk, hb_f, hc_f⟩
        rcases List.mem_map.mp hf_lk with ⟨t_mid, ht_mid_filt, rfl⟩
        rcases List.mem_filter.mp ht_mid_filt with ⟨ht_mid, hv_mid_dec⟩
        have hv_mid : v₀ ∈ tetFinset t_mid := of_decide_eq_true hv_mid_dec
        have hc_not : c ∉ ({v₀} : Finset (Fin V.n)) := (Finset.mem_sdiff.mp hc_f).2
        have hc2 : (insert c ({v₀} : Finset (Fin V.n))).card = 2 := by
          rw [Finset.card_insert_of_notMem hc_not, Finset.card_singleton]
        exact Relation.ReflTransGen.trans
          (ih t_mid ht_mid hv_mid hb_f)
          (hAdjMono (Finset.subset_insert c {v₀})
            (hConn2 (insert c {v₀}) hc2
              t_mid ht_mid (Finset.insert_subset_iff.mpr
                ⟨(Finset.mem_sdiff.mp hc_f).1, Finset.singleton_subset_iff.mpr hv_mid⟩)
              t_c htc (Finset.insert_subset_iff.mpr
                ⟨(Finset.mem_sdiff.mp hc_tc).1, Finset.singleton_subset_iff.mpr hvtc⟩)))
    exact hStepInd hWalk t₂ ht₂ hv₂ hu₂_sd

  have hStarConn : ∀ (S₀ : Finset (Fin V.n)), S₀.Nonempty →
      ∀ t₁ ∈ V.tets, S₀ ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S₀ ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S₀) t₁ t₂ := by
    intro S₀ hne t₁ ht₁ hs₁ t₂ ht₂ hs₂
    have hge1 : 1 ≤ S₀.card := Finset.one_le_card.mpr hne
    have hle4 : S₀.card ≤ 4 := by
      simpa [hTetCard4 t₁ ht₁] using Finset.card_le_card hs₁
    rcases (by omega : S₀.card = 1 ∨ S₀.card = 2 ∨ S₀.card = 3 ∨ S₀.card = 4) with
      hc1 | hc2 | hc3 | hc4
    · exact hConn1 S₀ hc1 t₁ ht₁ hs₁ t₂ ht₂ hs₂
    · exact hConn2 S₀ hc2 t₁ ht₁ hs₁ t₂ ht₂ hs₂
    · exact hConn3 S₀ hc3 t₁ ht₁ hs₁ t₂ ht₂ hs₂
    · exact hConn4 S₀ hc4 t₁ ht₁ hs₁ t₂ ht₂ hs₂

  
  
  
  let L_geom : (Fin V.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := V.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_geom : Continuous V.geomMap := L_geom.continuous_of_finiteDimensional

  have hSumFour : ∀ {M_add : Type} [AddCommMonoid M_add]
      (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      t ∈ V.tets →
      ∀ (g : Fin V.n → M_add),
      (∀ i : Fin V.n, i ∉ tetFinset t → g i = 0) →
      ∑ i : Fin V.n, g i = g t.1 + g t.2.1 + g t.2.2.1 + g t.2.2.2 := by
    intro M_add _ t ht g hg0
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDistinct t ht
    rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t)) (fun i _ hi => hg0 i hi)]
    unfold tetFinset
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    abel

  have hInnerCross : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec c a b := by
    intro a b c
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hCramer_bary : ∀ (T : Tet3), 0 < tetDet T →
      ∀ b₀ b₁ b₂ b₃ : ℝ, b₀ + b₁ + b₂ + b₃ = 1 →
      let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
      tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ := by
    intro T hD b₀ b₁ b₂ b₃ hsum x
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    let v₁ := T.2.1 - T.1
    let v₂ := T.2.2.1 - T.1
    let v₃ := T.2.2.2 - T.1
    have hx_sub : x - T.1 = b₁ • v₁ + b₂ • v₂ + b₃ • v₃ := by
      dsimp only [x, v₁, v₂, v₃]
      have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
      rw [hb₀]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hb1 : tetBary1 T x = b₁ := by
      unfold tetBary1 tetNormal1
      change inner ℝ (crossR3 v₂ v₃) (x - T.1) / tetDet T = b₁
      rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hz2 : det3Vec v₂ v₂ v₃ = 0 := by unfold det3Vec; ring
      have hz3 : det3Vec v₃ v₂ v₃ = 0 := by unfold det3Vec; ring
      have hd1 : det3Vec v₁ v₂ v₃ = tetDet T := rfl
      rw [hz2, hz3, hd1]
      field_simp [hD_ne]
      ring
    have hb2 : tetBary2 T x = b₂ := by
      unfold tetBary2 tetNormal2
      change inner ℝ (crossR3 v₃ v₁) (x - T.1) / tetDet T = b₂
      rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hz1 : det3Vec v₁ v₃ v₁ = 0 := by unfold det3Vec; ring
      have hz3 : det3Vec v₃ v₃ v₁ = 0 := by unfold det3Vec; ring
      have hd2 : det3Vec v₂ v₃ v₁ = tetDet T := by unfold tetDet det3Vec; ring
      rw [hz1, hz3, hd2]
      field_simp [hD_ne]
      ring
    have hb3 : tetBary3 T x = b₃ := by
      unfold tetBary3 tetNormal3
      change inner ℝ (crossR3 v₁ v₂) (x - T.1) / tetDet T = b₃
      rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hz1 : det3Vec v₁ v₁ v₂ = 0 := by unfold det3Vec; ring
      have hz2 : det3Vec v₂ v₁ v₂ = 0 := by unfold det3Vec; ring
      have hd3 : det3Vec v₃ v₁ v₂ = tetDet T := by unfold tetDet det3Vec; ring
      rw [hz1, hz2, hd3]
      field_simp [hD_ne]
      ring
    have hb0 : tetBary0 T x = b₀ := by
      unfold tetBary0
      rw [hb1, hb2, hb3]
      linarith
    exact ⟨hb0, hb1, hb2, hb3⟩

  have hCramer_rec : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
    intro T hD x
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    let v₁ := T.2.1 - T.1
    let v₂ := T.2.2.1 - T.1
    let v₃ := T.2.2.2 - T.1
    let u := x - T.1
    have hIdent : det3Vec u v₂ v₃ • v₁ + det3Vec u v₃ v₁ • v₂ + det3Vec u v₁ v₂ • v₃ =
        tetDet T • u := by
      ext i
      fin_cases i
      · change det3Vec u v₂ v₃ * v₁ 0 + det3Vec u v₃ v₁ * v₂ 0 + det3Vec u v₁ v₂ * v₃ 0 =
            det3Vec v₁ v₂ v₃ * u 0
        unfold det3Vec; ring
      · change det3Vec u v₂ v₃ * v₁ 1 + det3Vec u v₃ v₁ * v₂ 1 + det3Vec u v₁ v₂ * v₃ 1 =
            det3Vec v₁ v₂ v₃ * u 1
        unfold det3Vec; ring
      · change det3Vec u v₂ v₃ * v₁ 2 + det3Vec u v₃ v₁ * v₂ 2 + det3Vec u v₁ v₂ * v₃ 2 =
            det3Vec v₁ v₂ v₃ * u 2
        unfold det3Vec; ring
    have hLin : tetBary1 T x • v₁ + tetBary2 T x • v₂ + tetBary3 T x • v₃ = u := by
      unfold tetBary1 tetBary2 tetBary3 tetNormal1 tetNormal2 tetNormal3
      change (inner ℝ (crossR3 v₂ v₃) u / tetDet T) • v₁ +
             (inner ℝ (crossR3 v₃ v₁) u / tetDet T) • v₂ +
             (inner ℝ (crossR3 v₁ v₂) u / tetDet T) • v₃ = u
      rw [hInnerCross, hInnerCross, hInnerCross]
      ext i
      have hi := congrArg (fun z : R3 => z i) hIdent
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hD_ne]
      linarith
    calc tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
           tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2
        = T.1 + (tetBary1 T x • v₁ + tetBary2 T x • v₂ + tetBary3 T x • v₃) := by
          unfold tetBary0
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, v₃]
          ring
      _ = T.1 + u := by rw [hLin]
      _ = x := add_sub_cancel T.1 x

  let Δ_open : (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → Set R3 := fun t =>
    V.geomMap '' {w : Fin V.n → ℝ | w ∈ simplexCarrier V.n (tetFinset t) ∧
      ∀ u ∈ tetFinset t, 0 < w u}
  let Δ_closed : (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → Set R3 := fun t =>
    V.geomMap '' (simplexCarrier V.n (tetFinset t))

  have hTetOpenConv : ∀ t ∈ V.tets, IsOpen (Δ_open t) ∧ Convex ℝ (Δ_open t) := by
    intro t ht
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDistinct t ht
    let T : Tet3 := (V.pos t.1, V.pos t.2.1, V.pos t.2.2.1, V.pos t.2.2.2)
    have hD : 0 < tetDet T := hDet_pos t ht
    have hSetEq : Δ_open t =
        {x : R3 | 0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x} := by
      ext x
      constructor
      · rintro ⟨w, ⟨hw_carr, hw_pos⟩, rfl⟩
        have hw_sum : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
          rw [← hSumFour t ht w hw_carr.2.2, hw_carr.2.1]
        have hgeom_eq : V.geomMap w =
            w t.1 • T.1 + w t.2.1 • T.2.1 + w t.2.2.1 • T.2.2.1 + w t.2.2.2 • T.2.2.2 :=
          hSumFour t ht (fun i => w i • V.pos i)
            (fun i hi => by rw [hw_carr.2.2 i hi, zero_smul])
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hCramer_bary T hD (w t.1) (w t.2.1) (w t.2.2.1) (w t.2.2.2) hw_sum
        rw [hgeom_eq]
        exact ⟨hb0.symm ▸ hw_pos t.1 (by simp [tetFinset]),
               hb1.symm ▸ hw_pos t.2.1 (by simp [tetFinset]),
               hb2.symm ▸ hw_pos t.2.2.1 (by simp [tetFinset]),
               hb3.symm ▸ hw_pos t.2.2.2 (by simp [tetFinset])⟩
      · rintro ⟨hb0, hb1, hb2, hb3⟩
        let w : Fin V.n → ℝ := fun i =>
          if i = t.1 then tetBary0 T x
          else if i = t.2.1 then tetBary1 T x
          else if i = t.2.2.1 then tetBary2 T x
          else if i = t.2.2.2 then tetBary3 T x
          else 0
        have hw0 : w t.1 = tetBary0 T x := by simp [w]
        have hw1 : w t.2.1 = tetBary1 T x := by simp [w, h01.symm]
        have hw2 : w t.2.2.1 = tetBary2 T x := by simp [w, h02.symm, h12.symm]
        have hw3 : w t.2.2.2 = tetBary3 T x := by simp [w, h03.symm, h13.symm, h23.symm]
        have hw_out : ∀ i : Fin V.n, i ∉ tetFinset t → w i = 0 := by
          intro i hi
          unfold tetFinset at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [w, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
        have hw_carr : w ∈ simplexCarrier V.n (tetFinset t) := by
          refine ⟨?_, ?_, hw_out⟩
          · intro i
            dsimp only [w]
            split_ifs <;> linarith
          · rw [hSumFour t ht w hw_out, hw0, hw1, hw2, hw3]
            unfold tetBary0
            ring
        have hw_pos : ∀ u ∈ tetFinset t, 0 < w u := by
          intro u hu
          unfold tetFinset at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · rwa [hw0]
          · rwa [hw1]
          · rwa [hw2]
          · rwa [hw3]
        refine ⟨w, ⟨hw_carr, hw_pos⟩, ?_⟩
        rw [show V.geomMap w =
              w t.1 • T.1 + w t.2.1 • T.2.1 + w t.2.2.1 • T.2.2.1 + w t.2.2.2 • T.2.2.2 from
            hSumFour t ht (fun i => w i • V.pos i) (fun i hi => by rw [hw_out i hi, zero_smul]),
            hw0, hw1, hw2, hw3]
        exact hCramer_rec T hD x
    have hCont1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont0 : Continuous (tetBary0 T) :=
      (((continuous_const.sub hCont1).sub hCont2).sub hCont3)
    refine ⟨?_, ?_⟩
    · rw [hSetEq]
      exact (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter
          ((isOpen_lt continuous_const hCont2).inter (isOpen_lt continuous_const hCont3)))
    · have hConvDom : Convex ℝ {w : Fin V.n → ℝ | w ∈ simplexCarrier V.n (tetFinset t) ∧
          ∀ u ∈ tetFinset t, 0 < w u} := by
        rintro w₁ ⟨hw₁_c, hw₁_p⟩ w₂ ⟨hw₂_c, hw₂_p⟩ a b ha hb hab
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          exact add_nonneg (mul_nonneg ha (hw₁_c.1 i)) (mul_nonneg hb (hw₂_c.1 i))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hw₁_c.2.1, hw₂_c.2.1]
          linarith
        · intro i hi
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁_c.2.2 i hi, hw₂_c.2.2 i hi]
          ring
        · intro u hu
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rcases lt_or_eq_of_le ha with ha_pos | rfl
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hw₁_p u hu))
              (mul_nonneg hb (le_of_lt (hw₂_p u hu)))
          · have hb1 : b = 1 := by linarith
            rw [zero_mul, zero_add, hb1, one_mul]
            exact hw₂_p u hu
      exact hConvDom.linear_image L_geom

  have hBaryPush : ∀ (s : Finset (Fin V.n)), s.Nonempty →
      ∀ w₀ ∈ simplexCarrier V.n s,
      ∀ U : Set R3, IsOpen U → V.geomMap w₀ ∈ U →
      ∃ w' ∈ simplexCarrier V.n s, (∀ u ∈ s, 0 < w' u) ∧ V.geomMap w' ∈ U := by
    intro s hs w₀ hw₀ U hOpenU hw₀U
    let b_s := simpBarycenter V.n s
    have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hbs_carr : b_s ∈ simplexCarrier V.n s := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [b_s, simpBarycenter]
        split_ifs
        · positivity
        · exact le_rfl
      · rw [← Finset.sum_subset (Finset.subset_univ s)
          (fun i _ hi => by simp [b_s, simpBarycenter, hi])]
        have hcongr : ∑ i ∈ s, b_s i = ∑ _i ∈ s, (1 : ℝ) / (s.card : ℝ) :=
          Finset.sum_congr rfl (fun i hi => by simp [b_s, simpBarycenter, hi])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
      · intro i hi
        simp [b_s, simpBarycenter, hi]
    have hbs_pos : ∀ u ∈ s, 0 < b_s u := by
      intro u hu
      simp only [b_s, simpBarycenter, hu, ↓reduceIte]
      positivity
    obtain ⟨ε, hε_pos, hBallU⟩ := Metric.isOpen_iff.mp hOpenU (V.geomMap w₀) hw₀U
    let D_bs : ℝ := ‖V.geomMap b_s - V.geomMap w₀‖ + 1
    have hDbs_pos : 0 < D_bs := by dsimp [D_bs]; linarith [norm_nonneg (V.geomMap b_s - V.geomMap w₀)]
    let μ : ℝ := min (1 / 2) (ε / (2 * D_bs))
    have hμ_pos : 0 < μ := lt_min (by norm_num) (div_pos hε_pos (by linarith))
    have hμ_le1 : μ ≤ 1 / 2 := min_le_left _ _
    have hμ_le2 : μ ≤ ε / (2 * D_bs) := min_le_right _ _
    have h1μ_nonneg : 0 ≤ 1 - μ := by linarith
    let w' : Fin V.n → ℝ := (1 - μ) • w₀ + μ • b_s
    refine ⟨w', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg h1μ_nonneg (hw₀.1 i)) (mul_nonneg (le_of_lt hμ_pos) (hbs_carr.1 i))
    · simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₀.2.1, hbs_carr.2.1]
      ring
    · intro i hi
      simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₀.2.2 i hi, hbs_carr.2.2 i hi]
      ring
    · intro u hu
      simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1μ_nonneg (hw₀.1 u))
        (mul_pos hμ_pos (hbs_pos u hu))
    · refine hBallU ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hgeom_sub : V.geomMap w' - V.geomMap w₀ = μ • (V.geomMap b_s - V.geomMap w₀) := by
        change L_geom ((1 - μ) • w₀ + μ • b_s) - L_geom w₀ = μ • (L_geom b_s - L_geom w₀)
        rw [map_add, map_smul, map_smul]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hgeom_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hμ_pos)]
      have hmul_le : μ * (2 * D_bs) ≤ ε := (le_div_iff₀ (by linarith)).mp hμ_le2
      have hnorm_lt : ‖V.geomMap b_s - V.geomMap w₀‖ < D_bs := by dsimp [D_bs]; linarith
      nlinarith [norm_nonneg (V.geomMap b_s - V.geomMap w₀)]

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i; nlinarith [hx i, abs_nonneg (x i)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]

  have hLocalBox : ∀ (r₂ : ℝ), 0 < r₂ → r₂ ≤ (1 - |x₀ 2|) / 2 →
      let X_loc : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ ∀ i : Fin 3, |x i - x₀ i| ≤ r₂}
      let B_rad : Set R3 := {x : R3 | x ∈ X_loc ∧ ∃ i : Fin 3, |x i - x₀ i| = r₂}
      x₀ ∈ X_loc ∧
      (∀ x ∈ X_loc, ‖x - x₀‖ ≤ 2 * r₂) ∧
      IsCompact X_loc ∧
      (∃ cells_loc : List PolyCell3, IsPolyCellPartition X_loc cells_loc) ∧
      IsCompact B_rad ∧
      B_rad.Nonempty ∧
      x₀ ∉ B_rad ∧
      (∀ x ∈ X_loc, x ∉ B_rad → max (|x 0|) (|x 1|) ≠ 1 → x ∈ interior X_loc) ∧
      (∀ U : Set R3, IsOpen U → x₀ ∈ U → (U ∩ interior X_loc).Nonempty) := by
    intro r₂ hr₂_pos hr₂_z X_loc B_rad
    let a : R3 := BraidClosure.mkR3 (max (-1) (x₀ 0 - r₂)) (max (-1) (x₀ 1 - r₂)) (max (-1) (x₀ 2 - r₂))
    let b : R3 := BraidClosure.mkR3 (min 1 (x₀ 0 + r₂)) (min 1 (x₀ 1 + r₂)) (min 1 (x₀ 2 + r₂))
    have ha_i : ∀ i : Fin 3, a i = max (-1) (x₀ i - r₂) := by
      intro i; fin_cases i <;> rfl
    have hb_i : ∀ i : Fin 3, b i = min 1 (x₀ i + r₂) := by
      intro i; fin_cases i <;> rfl
    have hab_lt : ∀ i : Fin 3, a i < b i := by
      intro i
      rw [ha_i i, hb_i i]
      rcases abs_le.mp (hx₀ i) with ⟨hlo, hhi⟩
      exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    have hz_lo : -1 < x₀ 2 - r₂ := by
      linarith [(abs_lt.mp hx₀_z).1, neg_le_abs (x₀ 2)]
    have hz_hi : x₀ 2 + r₂ < 1 := by
      linarith [(abs_lt.mp hx₀_z).2, le_abs_self (x₀ 2)]
    have hXloc_box : X_loc = closedBox3 a b := by
      ext x
      simp only [X_loc, closedCube3, closedBox3, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hc, hr⟩ i
        rw [ha_i i, hb_i i]
        rcases abs_le.mp (hc i) with ⟨hc_lo, hc_hi⟩
        rcases abs_le.mp (hr i) with ⟨hr_lo, hr_hi⟩
        exact ⟨max_le_iff.mpr ⟨hc_lo, by linarith⟩, le_min_iff.mpr ⟨hc_hi, by linarith⟩⟩
      · intro h
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have hi := h i; rw [ha_i i, hb_i i] at hi
          exact abs_le.mpr ⟨le_trans (le_max_left _ _) hi.1, le_trans hi.2 (min_le_left _ _)⟩
        · have hi := h i; rw [ha_i i, hb_i i] at hi
          have h1 : x₀ i - r₂ ≤ x i := le_trans (le_max_right _ _) hi.1
          have h2 : x i ≤ x₀ i + r₂ := le_trans hi.2 (min_le_right _ _)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hPoly_box : polyCellSet (boxPolyCell a b) = closedBox3 a b := by
      ext x
      simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3, closedBox3]
      constructor
      · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
        fin_cases i
        · change a 0 ≤ x 0 ∧ x 0 ≤ b 0; exact ⟨by linarith, by linarith⟩
        · change a 1 ≤ x 1 ∧ x 1 ≤ b 1; exact ⟨by linarith, by linarith⟩
        · change a 2 ≤ x 2 ∧ x 2 ≤ b 2; exact ⟨by linarith, by linarith⟩
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        exact ⟨h0.2, by linarith [h0.1], h1.2, by linarith [h1.1], h2.2, by linarith [h2.1]⟩
    have hOpenBox_open : IsOpen (openBox3 a b) := by
      have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
        ext x; simp [openBox3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hCont_coord i)).inter
          (isOpen_lt (hCont_coord i) continuous_const)
    have hOpen_sub_int : openBox3 a b ⊆ interior X_loc := by
      refine interior_maximal ?_ hOpenBox_open
      rw [hXloc_box]
      exact fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    let c_box : R3 := (1 / 2 : ℝ) • (a + b)
    have hc_open : c_box ∈ openBox3 a b := by
      intro i
      have hlt := hab_lt i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
    have hx₀_mem : x₀ ∈ X_loc :=
      ⟨hx₀, fun i => by rw [sub_self, abs_zero]; exact le_of_lt hr₂_pos⟩
    have hClosed_Xloc : IsClosed X_loc := by
      rw [hXloc_box]
      have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
        ext x; simp [closedBox3]
      rw [hEq]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (hCont_coord i)).inter
          (isClosed_le (hCont_coord i) continuous_const)
    have hComp_Xloc : IsCompact X_loc :=
      IsCompact.of_isClosed_subset hCompCube1 hClosed_Xloc (fun _ hx => hx.1)
    have hClosed_Brad : IsClosed B_rad := by
      have hEq : B_rad = X_loc ∩ ⋃ i : Fin 3, {x : R3 | |x i - x₀ i| = r₂} := by
        ext x; simp [B_rad]
      rw [hEq]
      exact hClosed_Xloc.inter (isClosed_iUnion_of_finite fun i =>
        isClosed_eq ((hCont_coord i).sub continuous_const).abs continuous_const)
    refine ⟨hx₀_mem, ?_, hComp_Xloc, ⟨[boxPolyCell a b], ?_⟩,
      IsCompact.of_isClosed_subset hComp_Xloc hClosed_Brad (fun _ hx => hx.1),
      ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hsq : ∀ i : Fin 3, |x i - x₀ i| ^ 2 ≤ r₂ ^ 2 := by
        intro i; nlinarith [hx.2 i, abs_nonneg (x i - x₀ i)]
      have hnorm_sq : ‖x - x₀‖ ^ 2 = ∑ i : Fin 3, ‖(x - x₀).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - x₀)
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖(x - x₀).ofLp 0‖ ^ 2 = |x 0 - x₀ 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖(x - x₀).ofLp 1‖ ^ 2 = |x 1 - x₀ 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖(x - x₀).ofLp 2‖ ^ 2 = |x 2 - x₀ 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg (x - x₀)]
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        subst hH
        rw [hPoly_box, ← hXloc_box]
        exact ⟨c_box, hOpen_sub_int hc_open⟩
      · intro i j hij
        exfalso
        exact hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; dsimp at hi hj; omega))
      · ext x
        simp [hPoly_box, hXloc_box]
    · let x_rad : R3 := BraidClosure.mkR3 (x₀ 0) (x₀ 1) (x₀ 2 + r₂)
      refine ⟨x_rad, ⟨?_, ?_⟩, ⟨2, ?_⟩⟩
      · intro i
        fin_cases i
        · exact hx₀ 0
        · exact hx₀ 1
        · change |x₀ 2 + r₂| ≤ 1
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro i
        fin_cases i
        · change |x₀ 0 - x₀ 0| ≤ r₂; rw [sub_self, abs_zero]; exact le_of_lt hr₂_pos
        · change |x₀ 1 - x₀ 1| ≤ r₂; rw [sub_self, abs_zero]; exact le_of_lt hr₂_pos
        · change |x₀ 2 + r₂ - x₀ 2| ≤ r₂; rw [add_sub_cancel_left, abs_of_pos hr₂_pos]
      · change |x₀ 2 + r₂ - x₀ 2| = r₂
        rw [add_sub_cancel_left, abs_of_pos hr₂_pos]
    · rintro ⟨_, i, hi⟩
      rw [sub_self, abs_zero] at hi
      linarith
    · intro x hx hnotB hmax_ne
      have hlt_r : ∀ j : Fin 3, |x j - x₀ j| < r₂ :=
        fun j => lt_of_le_of_ne (hx.2 j) (fun heq => hnotB ⟨hx, j, heq⟩)
      have hmax_lt : max (|x 0|) (|x 1|) < 1 :=
        lt_of_le_of_ne (max_le (hx.1 0) (hx.1 1)) hmax_ne
      have hx_lt1 : ∀ j : Fin 3, |x j| < 1 := by
        intro j
        fin_cases j
        · exact lt_of_le_of_lt (le_max_left _ _) hmax_lt
        · exact lt_of_le_of_lt (le_max_right _ _) hmax_lt
        · change |x 2| < 1
          rcases abs_lt.mp (hlt_r 2) with ⟨hr2_lo, hr2_hi⟩
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      refine hOpen_sub_int (fun i => ?_)
      rw [ha_i i, hb_i i]
      rcases abs_lt.mp (hlt_r i) with ⟨hr_lo, hr_hi⟩
      rcases abs_lt.mp (hx_lt1 i) with ⟨hc_lo, hc_hi⟩
      exact ⟨max_lt hc_lo (by linarith), lt_min hc_hi (by linarith)⟩
    · intro U hOpenU hx₀U
      obtain ⟨ε, hε_pos, hBallU⟩ := Metric.isOpen_iff.mp hOpenU x₀ hx₀U
      let D_c : ℝ := ‖c_box - x₀‖ + 1
      have hDc_pos : 0 < D_c := by dsimp [D_c]; linarith [norm_nonneg (c_box - x₀)]
      let θ : ℝ := min (1 / 2) (ε / (2 * D_c))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε_pos (by linarith))
      have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le2 : θ ≤ ε / (2 * D_c) := min_le_right _ _
      let x_θ : R3 := (1 - θ) • x₀ + θ • c_box
      refine ⟨x_θ, hBallU ?_, hOpen_sub_int (fun i => ?_)⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x_θ - x₀ = θ • (c_box - x₀) := by
          dsimp only [x_θ]
          ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        have hmul_le : θ * (2 * D_c) ≤ ε := (le_div_iff₀ (by linarith)).mp hθ_le2
        nlinarith [norm_nonneg (c_box - x₀), show ‖c_box - x₀‖ < D_c by dsimp [D_c]; linarith]
      · have hx₀_box : a i ≤ x₀ i ∧ x₀ i ≤ b i := by
          have hmem := hx₀_mem; rw [hXloc_box] at hmem; exact hmem i
        have hc_i := hc_open i
        change a i < (1 - θ) * x₀ i + θ * c_box i ∧ (1 - θ) * x₀ i + θ * c_box i < b i
        exact ⟨by nlinarith, by nlinarith⟩

  
  
  
  let y₀ : Fin V.n → ℝ := F x₀
  have hy₀_carr : y₀ ∈ V.carrier := hMaps_F hx₀
  rcases hy₀_carr with ⟨t_init, _ht_init, hy₀_tinit⟩

  let S₀ : Finset (Fin V.n) := Finset.univ.filter (fun v => 0 < y₀ v)
  have hS₀_ne : S₀.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hzero : ∀ v : Fin V.n, y₀ v = 0 := by
      intro v
      have hnot : ¬ (0 < y₀ v) := by
        intro hp
        have hv : v ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩
        rw [hEmpty] at hv; exact Finset.notMem_empty v hv
      linarith [hy₀_tinit.1 v]
    have hsum1 := hy₀_tinit.2.1
    simp [hzero] at hsum1

  obtain ⟨v₀, hv₀_S₀⟩ := id hS₀_ne
  have hy₀_S₀ : y₀ ∈ simplexCarrier V.n S₀ := by
    refine ⟨hy₀_tinit.1, hy₀_tinit.2.1, ?_⟩
    intro i hi
    have hnot : ¬ (0 < y₀ i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    linarith [hy₀_tinit.1 i]

  let μ₀ : ℝ := S₀.inf' hS₀_ne (fun v => y₀ v)
  have hμ₀_pos : 0 < μ₀ :=
    (Finset.lt_inf'_iff hS₀_ne).mpr (fun v hv => (Finset.mem_filter.mp hv).2)

  have hGuard : ∀ {w : Fin V.n → ℝ}, ‖w - y₀‖ < μ₀ / 2 →
      ∀ t ∈ V.tets, w ∈ simplexCarrier V.n (tetFinset t) →
      S₀ ⊆ tetFinset t ∧ w ∈ V.closedStar v₀ := by
    intro w hdist t ht hw_t
    have hSub : S₀ ⊆ tetFinset t := by
      intro v hv
      have hle_pi : |w v - y₀ v| ≤ ‖w - y₀‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (w - y₀) v
      have hy₀_ge : μ₀ ≤ y₀ v := Finset.inf'_le (fun u => y₀ u) hv
      have hw_pos : 0 < w v := by linarith [(abs_le.mp hle_pi).1]
      by_contra hv_not
      linarith [hw_t.2.2 v hv_not]
    exact ⟨hSub, ⟨t, ht, hSub hv₀_S₀, hw_t⟩⟩

  let G : R3 → R3 := fun x => V.geomMap (F x)
  have hPA_G_cube : IsPiecewiseAffineMapOn (closedCube3 1) G := by
    refine ⟨hCont_geom.comp_continuousOn hCont_F, cells_F, hPart_F, ?_⟩
    intro H hH
    obtain ⟨⟨A_H, hEq_H⟩, _⟩ := hAff_F H hH
    refine ⟨L_geom.toAffineMap.comp A_H, ?_⟩
    intro x hx
    change V.geomMap (F x) = V.geomMap (A_H x)
    rw [hEq_H hx]

  obtain ⟨δ_F, hδ_F_pos, hCont_F_x₀⟩ :=
    Metric.continuousOn_iff.mp hCont_F x₀ hx₀ (μ₀ / 2) (by linarith)

  let r₂ : ℝ := min (min (r₁ / 6) (δ_F / 4)) ((1 - |x₀ 2|) / 2)
  have hr₂_pos : 0 < r₂ :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith [(abs_lt.mp hx₀_z).2])
  have hr₂_le_r1 : r₂ ≤ r₁ / 6 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr₂_le_δF : r₂ ≤ δ_F / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr₂_le_z : r₂ ≤ (1 - |x₀ 2|) / 2 := min_le_right _ _

  let X_loc : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ ∀ i : Fin 3, |x i - x₀ i| ≤ r₂}
  let B_rad : Set R3 := {x : R3 | x ∈ X_loc ∧ ∃ i : Fin 3, |x i - x₀ i| = r₂}
  obtain ⟨hx₀_Xloc, hNorm_Xloc, hComp_Xloc, ⟨cells_loc, hPart_Xloc⟩,
      hComp_Brad, hNe_Brad, hx₀_not_Brad, hInt_crit, hDense_x₀⟩ :=
    hLocalBox r₂ hr₂_pos hr₂_le_z

  have hFx_close : ∀ x ∈ X_loc, ‖F x - y₀‖ < μ₀ / 2 := by
    intro x hx
    have hdist_lt : dist x x₀ < δ_F := by
      rw [dist_eq_norm]
      linarith [hNorm_Xloc x hx]
    simpa only [dist_eq_norm] using hCont_F_x₀ x hx.1 hdist_lt

  have hFx_star : ∀ x ∈ X_loc, F x ∈ V.closedStar v₀ := by
    intro x hx
    rcases hMaps_F hx.1 with ⟨t, ht, hFx_t⟩
    exact (hGuard (hFx_close x hx) t ht hFx_t).2

  have hInj_G : Set.InjOn G X_loc := by
    intro x₁ hx₁ x₂ hx₂ hGeq
    have hFeq : F x₁ = F x₂ := hInj_star v₀ (hFx_star x₁ hx₁) (hFx_star x₂ hx₂) hGeq
    have hdist_lt : ‖x₁ - x₂‖ < r_loc := by
      have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - x₀‖ + ‖x₂ - x₀‖ := by
        calc ‖x₁ - x₂‖ = ‖(x₁ - x₀) - (x₂ - x₀)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖x₁ - x₀‖ + ‖x₂ - x₀‖ := norm_sub_le _ _
      linarith [hNorm_Xloc x₁ hx₁, hNorm_Xloc x₂ hx₂]
    exact hLocInj_F x₁ hx₁.1 x₂ hx₂.1 hdist_lt hFeq

  have hPA_G_loc : IsPiecewiseAffineMapOn X_loc G :=
    pa_open_image_and_sub_partition.2.2.1 (closedCube3 1) X_loc cells_loc G
      hPA_G_cube (fun _ hx => hx.1) hPart_Xloc
  have hOpen_Gint : IsOpen (G '' interior X_loc) :=
    (pa_open_image_and_sub_partition.1 X_loc G hComp_Xloc hPA_G_loc hInj_G).1
  have hClosed_Gimg : IsClosed (G '' X_loc) :=
    (hComp_Xloc.image_of_continuousOn hPA_G_loc.1).isClosed

  have hCont_grad : ContinuousOn (fun x : R3 => ‖G x - G x₀‖) B_rad :=
    ((hPA_G_loc.1.mono (fun _ hx => hx.1)).sub continuousOn_const).norm
  obtain ⟨x_min, hx_min_B, hMin_rad⟩ := hComp_Brad.exists_isMinOn hNe_Brad hCont_grad
  let m₀ : ℝ := ‖G x_min - G x₀‖
  have hm₀_pos : 0 < m₀ := by
    have hne : x_min ≠ x₀ := fun h => hx₀_not_Brad (h ▸ hx_min_B)
    exact norm_sub_pos_iff.mpr (fun hG => hne (hInj_G hx_min_B.1 hx₀_Xloc hG))
  have hm₀_le : ∀ x ∈ B_rad, m₀ ≤ ‖G x - G x₀‖ := isMinOn_iff.mp hMin_rad

  let B₀ : Set R3 := Metric.ball (G x₀) m₀
  have hLiftToInt : ∀ x ∈ X_loc, G x ∈ B₀ → F x ∉ V.bdryCarrier → x ∈ interior X_loc := by
    intro x hx hGx_B₀ hFx_nbdry
    have hlt_m₀ : ‖G x - G x₀‖ < m₀ := by
      simpa only [B₀, Metric.mem_ball, dist_eq_norm] using hGx_B₀
    have hnot_B : x ∉ B_rad := fun hxB => not_lt_of_ge (hm₀_le x hxB) hlt_m₀
    have hmax_ne : max (|x 0|) (|x 1|) ≠ 1 := fun hm1 => hFx_nbdry ((hProp_F x hx.1).mpr hm1)
    exact hInt_crit x hx hnot_B hmax_ne

  have hTetCover : ∀ t ∈ V.tets, S₀ ⊆ tetFinset t →
      ((Δ_open t ∩ B₀) ∩ (G '' interior X_loc)).Nonempty →
      Δ_closed t ∩ B₀ ⊆ G '' X_loc := by
    intro t ht hS₀_t hHit
    let U_t : Set R3 := Δ_open t ∩ B₀
    have hPreconn_Ut : IsPreconnected U_t :=
      ((hTetOpenConv t ht).2.inter (convex_ball (G x₀) m₀)).isPreconnected
    let O₁ : Set R3 := G '' interior X_loc
    let O₂ : Set R3 := (G '' X_loc)ᶜ
    have hDisj_O : Disjoint O₁ O₂ :=
      Set.disjoint_left.mpr (fun _ hy₁ hy₂ => hy₂ (Set.image_mono interior_subset hy₁))
    have hSub_Ut : U_t ⊆ O₁ ∪ O₂ := by
      intro y hy
      by_cases hy_img : y ∈ G '' X_loc
      · left
        rcases hy_img with ⟨x, hx_loc, hGx⟩
        rcases hy.1 with ⟨w_int, ⟨hw_carr, hw_pos⟩, hw_geom⟩
        have hw_star : w_int ∈ V.closedStar v₀ := ⟨t, ht, hS₀_t hv₀_S₀, hw_carr⟩
        have hFx_eq : F x = w_int :=
          hInj_star v₀ (hFx_star x hx_loc) hw_star (hGx.trans hw_geom.symm)
        have hFx_nbdry : F x ∉ V.bdryCarrier :=
          hFx_eq ▸ hNoBdry_4 t ht w_int hw_carr hw_pos
        exact ⟨x, hLiftToInt x hx_loc (hGx.symm ▸ hy.2) hFx_nbdry, hGx⟩
      · exact Or.inr hy_img
    have hOpenSub : U_t ⊆ G '' X_loc :=
      (hPreconn_Ut.subset_left_of_subset_union hOpen_Gint hClosed_Gimg.isOpen_compl
        hDisj_O hSub_Ut hHit).trans (Set.image_mono interior_subset)
    rintro y ⟨⟨w₀, hw₀_carr, rfl⟩, hy_B₀⟩
    rw [← hClosed_Gimg.closure_eq, mem_closure_iff]
    intro W hOpenW hyW
    obtain ⟨w', hw'_carr, hw'_pos, hw'_WB⟩ :=
      hBaryPush (tetFinset t) (⟨v₀, hS₀_t hv₀_S₀⟩) w₀ hw₀_carr (W ∩ B₀)
        (hOpenW.inter Metric.isOpen_ball) ⟨hyW, hy_B₀⟩
    exact ⟨V.geomMap w', hw'_WB.1, hOpenSub ⟨⟨w', ⟨hw'_carr, hw'_pos⟩, rfl⟩, hw'_WB.2⟩⟩

  obtain ⟨δ_G, hδ_G_pos, hCont_G_x₀⟩ :=
    Metric.continuousOn_iff.mp hPA_G_loc.1 x₀ hx₀_Xloc m₀ hm₀_pos
  obtain ⟨x_in, hx_in_ball, hx_in_int⟩ :=
    hDense_x₀ (Metric.ball x₀ δ_G) Metric.isOpen_ball (Metric.mem_ball_self hδ_G_pos)
  have hx_in_loc : x_in ∈ X_loc := interior_subset hx_in_int
  have hGx_in_B₀ : G x_in ∈ B₀ := hCont_G_x₀ x_in hx_in_loc hx_in_ball
  rcases hMaps_F hx_in_loc.1 with ⟨t₀, ht₀, hFx_in_t₀⟩
  have hS₀_t₀ : S₀ ⊆ tetFinset t₀ := (hGuard (hFx_close x_in hx_in_loc) t₀ ht₀ hFx_in_t₀).1
  obtain ⟨w_init, hw_init_carr, hw_init_pos, hw_init_mem⟩ :=
    hBaryPush (tetFinset t₀) ⟨v₀, hS₀_t₀ hv₀_S₀⟩ (F x_in) hFx_in_t₀
      (B₀ ∩ (G '' interior X_loc)) (Metric.isOpen_ball.inter hOpen_Gint)
      ⟨hGx_in_B₀, Set.mem_image_of_mem G hx_in_int⟩
  have hCover_t₀ : Δ_closed t₀ ∩ B₀ ⊆ G '' X_loc :=
    hTetCover t₀ ht₀ hS₀_t₀
      ⟨V.geomMap w_init, ⟨⟨w_init, ⟨hw_init_carr, hw_init_pos⟩, rfl⟩, hw_init_mem.1⟩, hw_init_mem.2⟩

  have hFaceStep : ∀ {t_a t_b}, Adj S₀ t_a t_b →
      Δ_closed t_a ∩ B₀ ⊆ G '' X_loc → Δ_closed t_b ∩ B₀ ⊆ G '' X_loc := by
    rintro t_a t_b ⟨hta, htb, hSa, hSb, hne_ab, hcard_f⟩ hCov_a
    let f := tetFinset t_a ∩ tetFinset t_b
    have hS₀_f : S₀ ⊆ f := Finset.subset_inter hSa hSb
    have hy₀_f : y₀ ∈ simplexCarrier V.n f :=
      ⟨hy₀_S₀.1, hy₀_S₀.2.1, fun i hi => hy₀_S₀.2.2 i (fun hS => hi (hS₀_f hS))⟩
    obtain ⟨w_f, hw_f_carr, hw_f_pos, hw_f_B₀⟩ :=
      hBaryPush f ⟨v₀, hS₀_f hv₀_S₀⟩ y₀ hy₀_f B₀
        Metric.isOpen_ball (Metric.mem_ball_self hm₀_pos)
    have hwf_ta : w_f ∈ simplexCarrier V.n (tetFinset t_a) :=
      ⟨hw_f_carr.1, hw_f_carr.2.1,
        fun i hi => hw_f_carr.2.2 i (fun hf => hi (Finset.inter_subset_left hf))⟩
    have hwf_tb : w_f ∈ simplexCarrier V.n (tetFinset t_b) :=
      ⟨hw_f_carr.1, hw_f_carr.2.1,
        fun i hi => hw_f_carr.2.2 i (fun hf => hi (Finset.inter_subset_right hf))⟩
    obtain ⟨x_f, hx_f_loc, hGx_f⟩ := hCov_a ⟨⟨w_f, hwf_ta, rfl⟩, hw_f_B₀⟩
    have hwf_star : w_f ∈ V.closedStar v₀ := ⟨t_a, hta, hSa hv₀_S₀, hwf_ta⟩
    have hFxf_eq : F x_f = w_f :=
      hInj_star v₀ (hFx_star x_f hx_f_loc) hwf_star hGx_f
    have hFxf_nbdry : F x_f ∉ V.bdryCarrier :=
      hFxf_eq ▸ hNoBdry_3 t_a hta t_b htb hne_ab hcard_f w_f hw_f_carr hw_f_pos
    have hx_f_int : x_f ∈ interior X_loc :=
      hLiftToInt x_f hx_f_loc (hGx_f.symm ▸ hw_f_B₀) hFxf_nbdry
    obtain ⟨w_b, hw_b_carr, hw_b_pos, hw_b_mem⟩ :=
      hBaryPush (tetFinset t_b) ⟨v₀, hSb hv₀_S₀⟩ w_f hwf_tb
        (B₀ ∩ (G '' interior X_loc)) (Metric.isOpen_ball.inter hOpen_Gint)
        ⟨hw_f_B₀, hGx_f ▸ Set.mem_image_of_mem G hx_f_int⟩
    exact hTetCover t_b htb hSb
      ⟨V.geomMap w_b, ⟨⟨w_b, ⟨hw_b_carr, hw_b_pos⟩, rfl⟩, hw_b_mem.1⟩, hw_b_mem.2⟩

  have hCoverAll : ∀ t ∈ V.tets, S₀ ⊆ tetFinset t → Δ_closed t ∩ B₀ ⊆ G '' X_loc := by
    intro t ht hS₀_t
    have hWalk := hStarConn S₀ ⟨v₀, hv₀_S₀⟩ t₀ ht₀ hS₀_t₀ t ht hS₀_t
    clear ht hS₀_t
    induction hWalk with
    | refl => exact hCover_t₀
    | tail _ hab ih => exact hFaceStep hab ih

  obtain ⟨δ_geom, hδ_geom_pos, hCont_geom_y₀⟩ :=
    Metric.continuousAt_iff.mp hCont_geom.continuousAt m₀ hm₀_pos

  refine ⟨min (μ₀ / 2) δ_geom, lt_min (by linarith) hδ_geom_pos, ?_⟩
  intro w hw_carr hw_dist
  have hw_lt_μ : ‖w - y₀‖ < μ₀ / 2 := lt_of_lt_of_le hw_dist (min_le_left _ _)
  have hw_lt_δ : dist w y₀ < δ_geom := by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le hw_dist (min_le_right _ _)
  rcases hw_carr with ⟨t, ht, hw_t⟩
  obtain ⟨hS₀_t, hw_star⟩ := hGuard hw_lt_μ t ht hw_t
  have hgeom_B₀ : V.geomMap w ∈ B₀ := hCont_geom_y₀ hw_lt_δ
  obtain ⟨x₁, hx₁_loc, hGx₁⟩ := hCoverAll t ht hS₀_t ⟨⟨w, hw_t, rfl⟩, hgeom_B₀⟩
  refine ⟨x₁, hx₁_loc.1, ?_, hInj_star v₀ (hFx_star x₁ hx₁_loc) hw_star hGx₁⟩
  linarith [hNorm_Xloc x₁ hx₁_loc]


theorem outer_collar_pa_pullback_and_sign : ∀ (M : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ),
      IsValidCombMan3 M V →
      IsLocallyInjCombBicollar V F r_loc →
      (∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
        ∃ η_open : ℝ, 0 < η_open ∧ ∀ w ∈ V.carrier, ‖w - F x₀‖ < η_open →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F x₁ = w) →
      ∀ (C₁ C₂ : List (ℝ × ℝ)) (d_sep : ℝ),
        IsSimplePoly2D C₁ → C₁.Nodup →
        IsSimplePoly2D C₂ → C₂.Nodup →
        jordanDisk2D C₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
        jordanDisk2D C₂ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
        IsCompact (jordanDisk2D C₁) →
        IsCompact (jordanDisk2D C₂) →
        IsOpen (jordanInt2D C₁) →
        IsOpen (jordanInt2D C₂) →
        (jordanInt2D C₁).Nonempty →
        (jordanInt2D C₂).Nonempty →
        (∀ p ∈ polyEdgeSet2D C₁, ∃ q ∈ polyEdgeSet2D C₂, F (mkCubePt p 0) = F (mkCubePt q 0)) →
        (∀ q ∈ polyEdgeSet2D C₂, ∃ p ∈ polyEdgeSet2D C₁, F (mkCubePt p 0) = F (mkCubePt q 0)) →
        Set.InjOn (fun p => F (mkCubePt p 0)) (jordanDisk2D C₁) →
        Set.InjOn (fun q => F (mkCubePt q 0)) (polyEdgeSet2D C₂) →
        (jordanDisk2D C₁ ⊆ jordanInt2D C₂ ∨ Disjoint (jordanDisk2D C₁) (jordanDisk2D C₂)) →
        (∀ q ∈ closedSquare2 1 \ polyEdgeSet2D C₂,
          ∀ p₁ ∈ jordanDisk2D C₁, F (mkCubePt q 0) = F (mkCubePt p₁ 0) → q = p₁) →
        0 < d_sep →
        (∀ q₂ ∈ jordanDisk2D C₂, |q₂.1| ≤ 1 - 2 * d_sep ∧ |q₂.2| ≤ 1 - 2 * d_sep) →
        (∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂,
          (∃ q₂ ∈ jordanDisk2D C₂, ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < 2 * d_sep) →
          q ∉ diskSingSet F) →
        ∃ (U₁_out U₁_in : Set (ℝ × ℝ)) (r_U1 η_out η_in ε₀ σ_side : ℝ)
          (C₂_rim : List (ℝ × ℝ)) (cells_col2 : List PolyCell3) (Φ₂₁ : R3 → R3),
          0 < r_U1 ∧ 0 < η_in ∧ η_in ≤ η_out ∧ η_out < 1 ∧
          0 < ε₀ ∧ ε₀ ≤ η_in / 4 ∧
          (σ_side = 1 ∨ σ_side = -1) ∧
          U₁_in ⊆ U₁_out ∧
          U₁_out ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
          (∀ p₀ ∈ jordanDisk2D C₁, ∀ p : ℝ × ℝ,
            ‖mkCubePt p 0 - mkCubePt p₀ 0‖ ≤ r_U1 → p ∈ U₁_in) ∧
          Set.InjOn F {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out} ∧
          IsSimplePoly2D C₂_rim ∧
          IsCompact (jordanDisk2D C₂_rim) ∧
          IsOpen (jordanInt2D C₂_rim) ∧
          jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim ∧
          (∀ q ∈ jordanDisk2D C₂_rim, ∃ q₂ ∈ jordanDisk2D C₂,
            ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < d_sep) ∧
          (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
           let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
           IsCompact B_col2 ∧
           IsPolyCellPartition W_col2 cells_col2 ∧
           IsPiecewiseAffineMapOn W_col2 Φ₂₁ ∧
           Set.InjOn Φ₂₁ W_col2 ∧
           Set.MapsTo Φ₂₁ W_col2 {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out} ∧
           (∀ y ∈ W_col2, F (Φ₂₁ y) = F y) ∧
           Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} = {mkCubePt p 0 | p ∈ polyEdgeSet2D C₁} ∧
           (∀ q ∈ B_col2 \ polyEdgeSet2D C₂, 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) ∧
           (∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂_rim,
             q ∉ U₁_out →
             F (mkCubePt q 0) ∉ F '' {x : R3 | (x 0, x 1) ∈ U₁_in ∧ |x 2| ≤ η_in})) :=
by
  classical
  have h_s4 : ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (ε₀ : ℝ),
      0 < ε₀ →
      (∀ T ∈ tris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ i j : Fin tris.length, i ≠ j →
        Disjoint (triInt2D (tris[i.val]'i.isLt)) (triInt2D (tris[j.val]'j.isLt))) →
      ∃ cells : List PolyCell3,
        IsPolyCellPartition
          {x : R3 | (x 0, x 1) ∈ (⋃ T ∈ tris, triHull2D T) ∧ |x 2| ≤ ε₀} cells := by
    intro tris ε₀ hε₀ hDet hDisj
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hInnerMk : ∀ (v : ℝ × ℝ) (z : ℝ) (x : R3),
        inner ℝ (mkCubePt v z) x = v.1 * x 0 + v.2 * x 1 + z * x 2 := by
      intro v z x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * v.1 + x 1 * v.2 + x 2 * z = v.1 * x 0 + v.2 * x 1 + z * x 2
      ring
    have hNormSqMk0 : ∀ (v : ℝ × ℝ), ‖mkCubePt v 0‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
      intro v
      have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt v 0)
      rw [Fin.sum_univ_three] at hsq
      have h0 : ‖(mkCubePt v 0).ofLp 0‖ ^ 2 = v.1 ^ 2 := by
        change |v.1| ^ 2 = v.1 ^ 2; exact sq_abs _
      have h1 : ‖(mkCubePt v 0).ofLp 1‖ ^ 2 = v.2 ^ 2 := by
        change |v.2| ^ 2 = v.2 ^ 2; exact sq_abs _
      have h2 : ‖(mkCubePt v 0).ofLp 2‖ ^ 2 = 0 := by
        change |(0 : ℝ)| ^ 2 = 0; norm_num
      linarith
    have hTriHullEq : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        let A := T.1; let B := T.2.1; let C := T.2.2
        let nAB : ℝ × ℝ := ((B - A).2, -(B - A).1)
        let nBC : ℝ × ℝ := ((C - B).2, -(C - B).1)
        let nCA : ℝ × ℝ := ((A - C).2, -(A - C).1)
        triHull2D T = {p : ℝ × ℝ |
          dot2D nAB p ≤ dot2D nAB A ∧
          dot2D nBC p ≤ dot2D nBC B ∧
          dot2D nCA p ≤ dot2D nCA C} := by
      intro T hD A B C nAB nBC nCA
      let S : Set (ℝ × ℝ) := {p : ℝ × ℝ |
        dot2D nAB p ≤ dot2D nAB A ∧ dot2D nBC p ≤ dot2D nBC B ∧ dot2D nCA p ≤ dot2D nCA C}
      refine Set.Subset.antisymm ?_ ?_
      · have hConvS : Convex ℝ S := by
          intro p₁ hp₁ p₂ hp₂ a b ha hb hab
          have hlin : ∀ (n : ℝ × ℝ) (c : ℝ),
              dot2D n p₁ ≤ c → dot2D n p₂ ≤ c → dot2D n (a • p₁ + b • p₂) ≤ c := by
            intro n c h1 h2
            have heq : dot2D n (a • p₁ + b • p₂) = a * dot2D n p₁ + b * dot2D n p₂ := by
              dsimp [dot2D]; ring
            rw [heq]
            calc a * dot2D n p₁ + b * dot2D n p₂
                ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
                    (mul_le_mul_of_nonneg_left h2 hb)
              _ = (a + b) * c := by ring
              _ = c := by rw [hab, one_mul]
          exact ⟨hlin _ _ hp₁.1 hp₂.1, hlin _ _ hp₁.2.1 hp₂.2.1, hlin _ _ hp₁.2.2 hp₂.2.2⟩
        refine convexHull_min ?_ hConvS
        intro p hp
        rcases hp with rfl | rfl | rfl
        · refine ⟨le_rfl, ?_, ?_⟩ <;> { dsimp [nAB, nBC, nCA, dot2D, det2D] at hD ⊢; linarith }
        · refine ⟨?_, le_rfl, ?_⟩ <;> { dsimp [nAB, nBC, nCA, dot2D, det2D] at hD ⊢; linarith }
        · refine ⟨?_, ?_, le_rfl⟩ <;> { dsimp [nAB, nBC, nCA, dot2D, det2D] at hD ⊢; linarith }
      · intro p ⟨h1, h2, h3⟩
        let D := det2D (B - A) (C - A)
        have hD_pos : 0 < D := hD
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        let lamA : ℝ := (dot2D nBC B - dot2D nBC p) / D
        let lamB : ℝ := (dot2D nCA C - dot2D nCA p) / D
        let lamC : ℝ := (dot2D nAB A - dot2D nAB p) / D
        have hlamA : 0 ≤ lamA := div_nonneg (by linarith) (le_of_lt hD_pos)
        have hlamB : 0 ≤ lamB := div_nonneg (by linarith) (le_of_lt hD_pos)
        have hlamC : 0 ≤ lamC := div_nonneg (by linarith) (le_of_lt hD_pos)
        have hsum : lamA + lamB + lamC = 1 := by
          dsimp only [lamA, lamB, lamC]
          field_simp [hD_ne]
          dsimp [D, nAB, nBC, nCA, dot2D, det2D]
          ring
        have hp_eq : lamA • A + lamB • B + lamC • C = p := by
          ext <;> {
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            dsimp only [lamA, lamB, lamC]
            field_simp [hD_ne]
            dsimp [D, nAB, nBC, nCA, dot2D, det2D]
            ring
          }
        have hConvT : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
        have hA_mem : A ∈ triHull2D T := subset_convexHull ℝ _ (by dsimp [A]; simp)
        have hB_mem : B ∈ triHull2D T := subset_convexHull ℝ _ (by dsimp [B]; simp)
        have hC_mem : C ∈ triHull2D T := subset_convexHull ℝ _ (by dsimp [C]; simp)
        rw [← hp_eq]
        rcases eq_or_lt_of_le (add_nonneg hlamB hlamC) with hBC0 | hBC_pos
        · have hb0 : lamB = 0 := by linarith
          have hc0 : lamC = 0 := by linarith
          have ha1 : lamA = 1 := by linarith
          rw [ha1, hb0, hc0]
          simpa using hA_mem
        · have hBC_ne : lamB + lamC ≠ 0 := ne_of_gt hBC_pos
          let q : ℝ × ℝ := (lamB / (lamB + lamC)) • B + (lamC / (lamB + lamC)) • C
          have hq_mem : q ∈ triHull2D T := by
            refine hConvT hB_mem hC_mem (div_nonneg hlamB (le_of_lt hBC_pos))
              (div_nonneg hlamC (le_of_lt hBC_pos)) ?_
            field_simp [hBC_ne]
          have hcomb : lamA • A + (lamB + lamC) • q = lamA • A + lamB • B + lamC • C := by
            dsimp [q]
            ext <;> { simp; field_simp [hBC_ne]; ring }
          rw [← hcomb]
          exact hConvT hA_mem hq_mem hlamA (le_of_lt hBC_pos) (by linarith)
    have hCellEq : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        polyCellSet (ocTriPrismCell3 ε₀ T) = {x : R3 | (x 0, x 1) ∈ triHull2D T ∧ |x 2| ≤ ε₀} := by
      intro T hD
      rw [hTriHullEq T hD]
      ext x
      simp only [polyCellSet, ocTriPrismCell3, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMk, dot2D]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨⟨by linarith, by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1, h2, h3⟩, hz⟩
        rcases abs_le.mp hz with ⟨hz1, hz2⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hIntSub : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        (interior (polyCellSet (ocTriPrismCell3 ε₀ T))).Nonempty ∧
        ∀ x ∈ interior (polyCellSet (ocTriPrismCell3 ε₀ T)), (x 0, x 1) ∈ triInt2D T := by
      intro T hD
      let A := T.1; let B := T.2.1; let C := T.2.2
      let nAB : ℝ × ℝ := ((B - A).2, -(B - A).1)
      let nBC : ℝ × ℝ := ((C - B).2, -(C - B).1)
      let nCA : ℝ × ℝ := ((A - C).2, -(A - C).1)
      refine ⟨?_, ?_⟩
      · let O_T : Set R3 := {x : R3 |
          dot2D nAB (x 0, x 1) < dot2D nAB A ∧
          dot2D nBC (x 0, x 1) < dot2D nBC B ∧
          dot2D nCA (x 0, x 1) < dot2D nCA C ∧
          |x 2| < ε₀}
        have hContDot : ∀ n : ℝ × ℝ, Continuous (fun x : R3 => dot2D n (x 0, x 1)) := by
          intro n
          dsimp [dot2D]
          exact (continuous_const.mul (hCont_coord 0)).add (continuous_const.mul (hCont_coord 1))
        have hOpenO : IsOpen O_T :=
          (isOpen_lt (hContDot nAB) continuous_const).inter
            ((isOpen_lt (hContDot nBC) continuous_const).inter
              ((isOpen_lt (hContDot nCA) continuous_const).inter
                (isOpen_lt (hCont_coord 2).abs continuous_const)))
        have hSubO : O_T ⊆ polyCellSet (ocTriPrismCell3 ε₀ T) := by
          rw [hCellEq T hD, hTriHullEq T hD]
          intro x ⟨h1, h2, h3, h4⟩
          exact ⟨⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩, le_of_lt h4⟩
        let c2 : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        have hc_mem : mkCubePt c2 0 ∈ O_T := by
          have h0 : (mkCubePt c2 0) 0 = c2.1 := rfl
          have h1 : (mkCubePt c2 0) 1 = c2.2 := rfl
          have h2 : (mkCubePt c2 0) 2 = 0 := rfl
          change dot2D nAB ((mkCubePt c2 0) 0, (mkCubePt c2 0) 1) < dot2D nAB A ∧
            dot2D nBC ((mkCubePt c2 0) 0, (mkCubePt c2 0) 1) < dot2D nBC B ∧
            dot2D nCA ((mkCubePt c2 0) 0, (mkCubePt c2 0) 1) < dot2D nCA C ∧
            |(mkCubePt c2 0) 2| < ε₀
          rw [h0, h1, h2, abs_zero]
          refine ⟨?_, ?_, ?_, hε₀⟩ <;> {
            dsimp [c2, A, B, C, nAB, nBC, nCA, dot2D, det2D] at hD ⊢
            linarith
          }
        exact ⟨mkCubePt c2 0, mem_interior.mpr ⟨O_T, hSubO, hOpenO, hc_mem⟩⟩
      · intro x hx
        have hx_cell : x ∈ polyCellSet (ocTriPrismCell3 ε₀ T) := interior_subset hx
        have hx_hull : (x 0, x 1) ∈ triHull2D T := by
          rw [hCellEq T hD] at hx_cell
          exact hx_cell.1
        refine ⟨hx_hull, ?_⟩
        obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hStrictHalf : ∀ (n : ℝ × ℝ) (c : ℝ),
            (mkCubePt n 0, c) ∈ ocTriPrismCell3 ε₀ T →
            0 < n.1 ^ 2 + n.2 ^ 2 →
            dot2D n (x 0, x 1) < c := by
          intro n c hmem hnsq
          have hnorm_sq : ‖mkCubePt n 0‖ ^ 2 = n.1 ^ 2 + n.2 ^ 2 := hNormSqMk0 n
          have hnorm_pos : 0 < ‖mkCubePt n 0‖ := by
            by_contra hle
            have h0 : ‖mkCubePt n 0‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
            rw [h0] at hnorm_sq
            linarith
          let δ : ℝ := r / (2 * ‖mkCubePt n 0‖)
          have hδ_pos : 0 < δ := div_pos hr (by linarith)
          have hy_ball : x + δ • mkCubePt n 0 ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ_pos)]
            have : δ * ‖mkCubePt n 0‖ = r / 2 := by
              dsimp [δ]; field_simp [ne_of_gt hnorm_pos]
            linarith
          have hy_in := (interior_subset (hBall hy_ball)) (mkCubePt n 0, c) hmem
          have hinner_y : inner ℝ (mkCubePt n 0) (x + δ • mkCubePt n 0) =
              dot2D n (x 0, x 1) + δ * (n.1 ^ 2 + n.2 ^ 2) := by
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm_sq,
              hInnerMk n 0 x]
            dsimp [dot2D]
            ring
          rw [hinner_y] at hy_in
          nlinarith
        have hnAB_pos : 0 < nAB.1 ^ 2 + nAB.2 ^ 2 := by
          by_contra hle
          have h1 : nAB.1 = 0 := by nlinarith [sq_nonneg nAB.1, sq_nonneg nAB.2]
          have h2 : nAB.2 = 0 := by nlinarith [sq_nonneg nAB.1, sq_nonneg nAB.2]
          dsimp [nAB, A, B] at h1 h2
          have heq2 : T.2.1.2 = T.1.2 := by linarith
          have heq1 : T.2.1.1 = T.1.1 := by linarith
          dsimp [det2D] at hD
          rw [heq1, heq2] at hD
          linarith
        have hnBC_pos : 0 < nBC.1 ^ 2 + nBC.2 ^ 2 := by
          by_contra hle
          have h1 : nBC.1 = 0 := by nlinarith [sq_nonneg nBC.1, sq_nonneg nBC.2]
          have h2 : nBC.2 = 0 := by nlinarith [sq_nonneg nBC.1, sq_nonneg nBC.2]
          dsimp [nBC, B, C] at h1 h2
          have heq2 : T.2.2.2 = T.2.1.2 := by linarith
          have heq1 : T.2.2.1 = T.2.1.1 := by linarith
          dsimp [det2D] at hD
          rw [heq1, heq2] at hD
          linarith
        have hnCA_pos : 0 < nCA.1 ^ 2 + nCA.2 ^ 2 := by
          by_contra hle
          have h1 : nCA.1 = 0 := by nlinarith [sq_nonneg nCA.1, sq_nonneg nBC.2, sq_nonneg nCA.2]
          have h2 : nCA.2 = 0 := by nlinarith [sq_nonneg nCA.1, sq_nonneg nCA.2]
          dsimp [nCA, C, A] at h1 h2
          have heq2 : T.2.2.2 = T.1.2 := by linarith
          have heq1 : T.2.2.1 = T.1.1 := by linarith
          dsimp [det2D] at hD
          rw [heq1, heq2] at hD
          linarith
        have hltAB : dot2D nAB (x 0, x 1) < dot2D nAB A :=
          hStrictHalf nAB (dot2D nAB A) (by simp [ocTriPrismCell3, A, B, nAB]) hnAB_pos
        have hltBC : dot2D nBC (x 0, x 1) < dot2D nBC B :=
          hStrictHalf nBC (dot2D nBC B) (by simp [ocTriPrismCell3, B, C, nBC]) hnBC_pos
        have hltCA : dot2D nCA (x 0, x 1) < dot2D nCA C :=
          hStrictHalf nCA (dot2D nCA C) (by simp [ocTriPrismCell3, C, A, nCA]) hnCA_pos
        have hSegEq : ∀ (U V q : ℝ × ℝ), q ∈ segment ℝ U V →
            dot2D ((V - U).2, -(V - U).1) q = dot2D ((V - U).2, -(V - U).1) U := by
          rintro U V q ⟨a, b, _, _, hab, rfl⟩
          dsimp [dot2D]
          linear_combination ((V.2 - U.2) * U.1 - (V.1 - U.1) * U.2) * hab
        rintro ((hAB | hBC) | hCA)
        · linarith [hSegEq A B (x 0, x 1) hAB]
        · linarith [hSegEq B C (x 0, x 1) hBC]
        · linarith [hSegEq C A (x 0, x 1) hCA]
    refine ⟨tris.map (ocTriPrismCell3 ε₀), ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hIntSub T (hDet T hT)).1
    · intro i j hij
      have hi : i.val < tris.length := by simpa using i.isLt
      have hj : j.val < tris.length := by simpa using j.isLt
      rw [Set.disjoint_left]
      intro x hx_i hx_j
      have hx_i' : x ∈ interior (polyCellSet (ocTriPrismCell3 ε₀ (tris[i.val]'hi))) := by
        simpa using hx_i
      have hx_j' : x ∈ interior (polyCellSet (ocTriPrismCell3 ε₀ (tris[j.val]'hj))) := by
        simpa using hx_j
      have hp_i := (hIntSub _ (hDet _ (List.getElem_mem hi))).2 x hx_i'
      have hp_j := (hIntSub _ (hDet _ (List.getElem_mem hj))).2 x hx_j'
      have hij' : (⟨i.val, hi⟩ : Fin tris.length) ≠ ⟨j.val, hj⟩ := by
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      exact Set.disjoint_left.mp (hDisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij') hp_i hp_j
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨⟨T, hT, hxT⟩, hxz⟩
        refine ⟨ocTriPrismCell3 ε₀ T, ⟨T, hT, rfl⟩, ?_⟩
        rw [hCellEq T (hDet T hT)]
        exact ⟨hxT, hxz⟩
      · rintro ⟨_, ⟨T, hT, rfl⟩, hxH⟩
        rw [hCellEq T (hDet T hT)] at hxH
        exact ⟨⟨T, hT, hxH.1⟩, hxH.2⟩

  have h_s5 : ∀ {n : ℕ} (W_carr : Set (Fin n → ℝ)) (F : R3 → (Fin n → ℝ)) (r_loc : ℝ)
      (D₁ D₂ I₂ E₂ : Set (ℝ × ℝ)),
      0 < r_loc →
      ContinuousOn F (closedCube3 1) →
      Set.MapsTo F (closedCube3 1) W_carr →
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F x₁ = F x₂ → x₁ = x₂) →
      (∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
        ∃ η_open : ℝ, 0 < η_open ∧ ∀ w ∈ W_carr, ‖w - F x₀‖ < η_open →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F x₁ = w) →
      D₁.Nonempty → IsCompact D₁ → D₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      D₂.Nonempty → IsCompact D₂ → IsOpen I₂ → I₂ ⊆ D₂ →
      E₂.Nonempty → IsCompact E₂ → E₂ ⊆ D₂ →
      D₂ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      (∀ q ∈ E₂, ∃ p ∈ D₁, F (mkCubePt p 0) = F (mkCubePt q 0)) →
      Set.InjOn (fun p => F (mkCubePt p 0)) D₁ →
      Set.InjOn (fun q => F (mkCubePt q 0)) E₂ →
      (D₁ ⊆ I₂ ∨ Disjoint D₁ D₂) →
      (∀ q ∈ closedSquare2 1 \ E₂, ∀ p₁ ∈ D₁, F (mkCubePt q 0) = F (mkCubePt p₁ 0) → q = p₁) →
      ∃ (r_out η_out r_pull d_12 : ℝ),
        0 < r_out ∧ 0 < η_out ∧ η_out < 1 ∧ 0 < r_pull ∧ 0 < d_12 ∧
        (let U₁_out := ocNhdDisk2D D₁ r_out
         let P₁_out := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
         U₁_out ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
         IsCompact P₁_out ∧
         P₁_out ⊆ closedCube3 1 ∧
         Set.InjOn F P₁_out ∧
         (D₁ ⊆ I₂ → U₁_out ⊆ I₂) ∧
         (Disjoint D₁ D₂ → ∀ p ∈ U₁_out, ∀ q₂ ∈ D₂, d_12 ≤ ‖mkCubePt p 0 - mkCubePt q₂ 0‖) ∧
         Set.InjOn F {y : R3 | y ∈ closedCube3 1 ∧ ∃ q ∈ E₂, ‖y - mkCubePt q 0‖ ≤ r_pull} ∧
         (∀ y ∈ closedCube3 1, (∃ q ∈ E₂, ‖y - mkCubePt q 0‖ ≤ r_pull) → F y ∈ F '' P₁_out) ∧
         (∀ J_rim : Set (ℝ × ℝ), IsOpen J_rim → E₂ ⊆ J_rim →
           ∃ (r_U1 η_in : ℝ), 0 < r_U1 ∧ r_U1 ≤ r_out ∧ 0 < η_in ∧ η_in ≤ η_out ∧
             ∀ q ∈ closedSquare2 1 \ J_rim, q ∉ U₁_out →
               F (mkCubePt q 0) ∉ F '' {x : R3 | (x 0, x 1) ∈ ocNhdDisk2D D₁ r_U1 ∧ |x 2| ≤ η_in})) := by
    intro n W_carr F r_loc D₁ D₂ I₂ E₂ hr_loc hContF hMapsF hLocInj hSurj
      hNeD1 hCompD1 hSubD1 hNeD2 hCompD2 hOpenI2 hSubI2D2 hNeE2 hCompE2 _hSubE2D2 hSubD2
      hMatch21 hInjD1 hInjE2 hDichot hUnique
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
    have hCoordLeNorm : ∀ (p q : ℝ × ℝ),
        |p.1 - q.1| ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
        |p.2 - q.2| ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ := by
      intro p q
      have h0 := PiLp.norm_apply_le (mkCubePt p 0 - mkCubePt q 0) 0
      have h1 := PiLp.norm_apply_le (mkCubePt p 0 - mkCubePt q 0) 1
      rw [Real.norm_eq_abs] at h0 h1
      exact ⟨h0, h1⟩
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
    have hCompSq : ∀ R : ℝ, IsCompact (closedSquare2 R) := by
      intro R
      have hEq : closedSquare2 R = Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
        ext p
        simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
      rw [hEq]
      exact isCompact_Icc.prod isCompact_Icc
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
    let g_F : R3 × R3 → ℝ := fun z => ‖F z.1 - F z.2‖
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
    have hTubeInj : ∀ K : Set R3, K.Nonempty → IsCompact K → K ⊆ closedCube3 1 → Set.InjOn F K →
        ∃ δ : ℝ, 0 < δ ∧ Set.InjOn F {x : R3 | x ∈ closedCube3 1 ∧ ∃ k ∈ K, ‖x - k‖ ≤ δ} := by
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
            have hFn0 : ‖F z₀.1 - F z₀.2‖ ≤ 0 := hz₀.1.2
            have hFeq : F z₀.1 = F z₀.2 :=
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
            change ‖F x₁ - F x₂‖ ≤ 0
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
            change ‖F x₁ - F x₂‖ ≤ 0
            rw [hFeq, sub_self, norm_zero]
          rw [hBne] at hx_far
          exact hx_far
        exact hLocInj x₁ hx₁_c x₂ hx₂_c hlt_loc hFeq
    have hMkInCube : ∀ {p : ℝ × ℝ}, p ∈ {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1} →
        mkCubePt p 0 ∈ closedCube3 1 := by
      intro p hp i
      fin_cases i
      · exact le_of_lt hp.1
      · exact le_of_lt hp.2
      · change |(0 : ℝ)| ≤ 1; norm_num
    let K₁ : Set R3 := (fun p => mkCubePt p 0) '' D₁
    let K₂ : Set R3 := (fun q => mkCubePt q 0) '' E₂
    have hInjK1 : Set.InjOn F K₁ := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      rw [hInjD1 hp₁ hp₂ hEq]
    have hInjK2 : Set.InjOn F K₂ := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hEq
      rw [hInjE2 hq₁ hq₂ hEq]
    obtain ⟨δ₁, hδ₁, hInjTube1⟩ := hTubeInj K₁ (hNeD1.image _) (hCompD1.image hContMk0)
      (by rintro _ ⟨p, hp, rfl⟩; exact hMkInCube (hSubD1 hp)) hInjK1
    obtain ⟨δ₂, hδ₂, hInjTube2⟩ := hTubeInj K₂ (hNeE2.image _) (hCompE2.image hContMk0)
      (by rintro _ ⟨q, hq, rfl⟩; exact hMkInCube (hSubD2 (_hSubE2D2 hq))) hInjK2
    obtain ⟨p_max, hp_max_mem, hp_max⟩ :=
      hCompD1.exists_isMaxOn hNeD1 ((continuous_fst.abs).max (continuous_snd.abs)).continuousOn
    have hp_max' : ∀ p ∈ D₁, max (|p.1|) (|p.2|) ≤ max (|p_max.1|) (|p_max.2|) :=
      isMaxOn_iff.mp hp_max
    let M₁ : ℝ := max (|p_max.1|) (|p_max.2|)
    have hM₁_lt : M₁ < 1 := max_lt (hSubD1 hp_max_mem).1 (hSubD1 hp_max_mem).2
    let r_wall : ℝ := (1 - M₁) / 2
    have hr_wall : 0 < r_wall := by dsimp [r_wall]; linarith
    have hDichotChoice : ∃ (r_out d_12 : ℝ),
        0 < r_out ∧ r_out ≤ δ₁ / 2 ∧ r_out ≤ r_wall ∧ 0 < d_12 ∧
        (D₁ ⊆ I₂ → ocNhdDisk2D D₁ r_out ⊆ I₂) ∧
        (Disjoint D₁ D₂ → ∀ p ∈ ocNhdDisk2D D₁ r_out, ∀ q₂ ∈ D₂,
          d_12 ≤ ‖mkCubePt p 0 - mkCubePt q₂ 0‖) := by
      rcases hDichot with hSub12 | hDisj12
      · let K_out2 : Set (ℝ × ℝ) := closedSquare2 1 \ I₂
        have hCompKout2 : IsCompact K_out2 := (hCompSq 1).diff hOpenI2
        have hNeKout2 : K_out2.Nonempty := by
          refine ⟨(1, 1), ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
          intro hmem
          have hlt := (hSubD2 (hSubI2D2 hmem)).1
          norm_num at hlt
        let d2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => ‖mkCubePt z.1 0 - mkCubePt z.2 0‖
        have hCont_d2 : Continuous d2 :=
          continuous_norm.comp ((hContMk0.comp continuous_fst).sub (hContMk0.comp continuous_snd))
        obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin⟩ :=
          (hCompD1.prod hCompKout2).exists_isMinOn (hNeD1.prod hNeKout2) hCont_d2.continuousOn
        have hMin' : ∀ z ∈ D₁ ×ˢ K_out2, d2 (p₀, q₀) ≤ d2 z := isMinOn_iff.mp hMin
        have hd_pos : 0 < d2 (p₀, q₀) := by
          rcases lt_or_eq_of_le (norm_nonneg (mkCubePt p₀ 0 - mkCubePt q₀ 0)) with hlt | heq
          · exact hlt
          · exfalso
            have hpq : p₀ = q₀ := hMk_inj (sub_eq_zero.mp (norm_eq_zero.mp heq.symm))
            exact hq₀.2 (hpq ▸ hSub12 hp₀)
        let r_out : ℝ := min (δ₁ / 2) (min r_wall (d2 (p₀, q₀) / 2))
        have hr_out : 0 < r_out := lt_min (by linarith) (lt_min hr_wall (by linarith))
        refine ⟨r_out, 1, hr_out, min_le_left _ _,
          le_trans (min_le_right _ _) (min_le_left _ _), by norm_num, ?_, ?_⟩
        · rintro _ p ⟨p₁, hp₁, hp_le⟩
          have hp_wall : ‖mkCubePt p 0 - mkCubePt p₁ 0‖ ≤ r_wall :=
            le_trans hp_le (le_trans (min_le_right _ _) (min_le_left _ _))
          have hp₁_M : max (|p₁.1|) (|p₁.2|) ≤ M₁ := hp_max' p₁ hp₁
          have hp_sq : p ∈ closedSquare2 1 := by
            obtain ⟨hc1, hc2⟩ := hCoordLeNorm p p₁
            have h1 : |p₁.1| ≤ M₁ := le_trans (le_max_left _ _) hp₁_M
            have h2 : |p₁.2| ≤ M₁ := le_trans (le_max_right _ _) hp₁_M
            rcases abs_le.mp (le_trans hc1 hp_wall) with ⟨a1, b1⟩
            rcases abs_le.mp (le_trans hc2 hp_wall) with ⟨a2, b2⟩
            rcases abs_le.mp h1 with ⟨c1, d1⟩
            rcases abs_le.mp h2 with ⟨c2, d2'⟩
            exact ⟨abs_le.mpr ⟨by dsimp [r_wall] at a1; linarith, by dsimp [r_wall] at b1; linarith⟩,
              abs_le.mpr ⟨by dsimp [r_wall] at a2; linarith, by dsimp [r_wall] at b2; linarith⟩⟩
          by_contra hp_notI
          have hle := hMin' (p₁, p) ⟨hp₁, ⟨hp_sq, hp_notI⟩⟩
          have hlt : ‖mkCubePt p₁ 0 - mkCubePt p 0‖ ≤ d2 (p₀, q₀) / 2 := by
            rw [norm_sub_rev]
            exact le_trans hp_le (le_trans (min_le_right _ _) (min_le_right _ _))
          dsimp [d2] at hle
          linarith
        · intro hDisj'
          exfalso
          obtain ⟨p₁, hp₁⟩ := hNeD1
          exact Set.disjoint_left.mp hDisj' hp₁ (hSubI2D2 (hSub12 hp₁))
      · let d2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => ‖mkCubePt z.1 0 - mkCubePt z.2 0‖
        have hCont_d2 : Continuous d2 :=
          continuous_norm.comp ((hContMk0.comp continuous_fst).sub (hContMk0.comp continuous_snd))
        obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin⟩ :=
          (hCompD1.prod hCompD2).exists_isMinOn (hNeD1.prod hNeD2) hCont_d2.continuousOn
        have hMin' : ∀ z ∈ D₁ ×ˢ D₂, d2 (p₀, q₀) ≤ d2 z := isMinOn_iff.mp hMin
        have hm_pos : 0 < d2 (p₀, q₀) := by
          rcases lt_or_eq_of_le (norm_nonneg (mkCubePt p₀ 0 - mkCubePt q₀ 0)) with hlt | heq
          · exact hlt
          · exfalso
            have hpq : p₀ = q₀ := hMk_inj (sub_eq_zero.mp (norm_eq_zero.mp heq.symm))
            exact Set.disjoint_left.mp hDisj12 hp₀ (hpq ▸ hq₀)
        let d_12 : ℝ := d2 (p₀, q₀) / 2
        let r_out : ℝ := min (δ₁ / 2) (min r_wall d_12)
        have hr_out : 0 < r_out := lt_min (by linarith) (lt_min hr_wall (by dsimp [d_12]; linarith))
        refine ⟨r_out, d_12, hr_out, min_le_left _ _,
          le_trans (min_le_right _ _) (min_le_left _ _), by dsimp [d_12]; linarith, ?_, ?_⟩
        · intro hSub'
          exfalso
          obtain ⟨p₁, hp₁⟩ := hNeD1
          exact Set.disjoint_left.mp hDisj12 hp₁ (hSubI2D2 (hSub' hp₁))
        · rintro _ p ⟨p₁, hp₁, hp_le⟩ q₂ hq₂
          have hle_m : d2 (p₀, q₀) ≤ ‖mkCubePt p₁ 0 - mkCubePt q₂ 0‖ := hMin' (p₁, q₂) ⟨hp₁, hq₂⟩
          have hp_d12 : ‖mkCubePt p 0 - mkCubePt p₁ 0‖ ≤ d_12 :=
            le_trans hp_le (le_trans (min_le_right _ _) (min_le_right _ _))
          have htri : ‖mkCubePt p₁ 0 - mkCubePt q₂ 0‖ ≤
              ‖mkCubePt p₁ 0 - mkCubePt p 0‖ + ‖mkCubePt p 0 - mkCubePt q₂ 0‖ := by
            simpa using norm_add_le (mkCubePt p₁ 0 - mkCubePt p 0) (mkCubePt p 0 - mkCubePt q₂ 0)
          rw [norm_sub_rev (mkCubePt p₁ 0) (mkCubePt p 0)] at htri
          dsimp [d2, d_12] at hle_m hp_d12 ⊢
          linarith
    obtain ⟨r_out, d_12, hr_out, hr_out_δ, hr_out_wall, hd_12, hOutSubI2, hOutSepD2⟩ := hDichotChoice
    let η_out : ℝ := min (1 / 2) (δ₁ / 2)
    have hη_out_pos : 0 < η_out := lt_min (by norm_num) (by linarith)
    have hη_out_lt1 : η_out < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_out_δ : η_out ≤ δ₁ / 2 := min_le_right _ _
    let U₁_out : Set (ℝ × ℝ) := ocNhdDisk2D D₁ r_out
    let P₁_out : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
    have hU1_in_open : U₁_out ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
      rintro p ⟨p₁, hp₁, hp_le⟩
      have hp_wall : ‖mkCubePt p 0 - mkCubePt p₁ 0‖ ≤ r_wall := le_trans hp_le hr_out_wall
      have hp₁_M : max (|p₁.1|) (|p₁.2|) ≤ M₁ := hp_max' p₁ hp₁
      have h1 : |p₁.1| ≤ M₁ := le_trans (le_max_left _ _) hp₁_M
      have h2 : |p₁.2| ≤ M₁ := le_trans (le_max_right _ _) hp₁_M
      obtain ⟨hc1, hc2⟩ := hCoordLeNorm p p₁
      rcases abs_le.mp (le_trans hc1 hp_wall) with ⟨a1, b1⟩
      rcases abs_le.mp (le_trans hc2 hp_wall) with ⟨a2, b2⟩
      rcases abs_le.mp h1 with ⟨c1, d1⟩
      rcases abs_le.mp h2 with ⟨c2, d2'⟩
      exact ⟨abs_lt.mpr ⟨by dsimp [r_wall] at a1; linarith, by dsimp [r_wall] at b1; linarith⟩,
        abs_lt.mpr ⟨by dsimp [r_wall] at a2; linarith, by dsimp [r_wall] at b2; linarith⟩⟩
    have hCompU1out : IsCompact U₁_out := by
      let B2 : Set (ℝ × ℝ) := {d : ℝ × ℝ | ‖mkCubePt d 0‖ ≤ r_out}
      have hCompB2 : IsCompact B2 := by
        refine IsCompact.of_isClosed_subset (hCompSq r_out)
          (isClosed_le (continuous_norm.comp hContMk0) continuous_const) ?_
        intro d hd
        obtain ⟨hc1, hc2⟩ := hCoordLeNorm d (0, 0)
        have h0 : mkCubePt (0, 0) 0 = 0 := by
          ext i; fin_cases i <;> rfl
        rw [h0, sub_zero] at hc1 hc2
        simp only [sub_zero] at hc1 hc2
        exact ⟨le_trans hc1 hd, le_trans hc2 hd⟩
      have hEqU : U₁_out = (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) '' (D₁ ×ˢ B2) := by
        ext p
        constructor
        · rintro ⟨p₀, hp₀, hd⟩
          refine ⟨(p₀, p - p₀), ⟨hp₀, ?_⟩, add_sub_cancel p₀ p⟩
          change ‖mkCubePt (p - p₀) 0‖ ≤ r_out
          have hsub : mkCubePt (p - p₀) 0 = mkCubePt p 0 - mkCubePt p₀ 0 := by
            ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
          rwa [hsub]
        · rintro ⟨⟨p₀, d⟩, ⟨hp₀, hd⟩, rfl⟩
          refine ⟨p₀, hp₀, ?_⟩
          have hsub : mkCubePt (p₀ + d) 0 - mkCubePt p₀ 0 = mkCubePt d 0 := by
            ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
          rwa [hsub]
      rw [hEqU]
      exact (hCompD1.prod hCompB2).image (continuous_fst.add continuous_snd)
    have hCompP1out : IsCompact P₁_out := by
      have hEqP : P₁_out = (fun z : (ℝ × ℝ) × ℝ => mkCubePt z.1 z.2) ''
          (U₁_out ×ˢ Set.Icc (-η_out) η_out) := by
        ext x
        constructor
        · rintro ⟨hxU, hxz⟩
          refine ⟨((x 0, x 1), x 2), ⟨hxU, abs_le.mp hxz⟩, ?_⟩
          ext i; fin_cases i <;> rfl
        · rintro ⟨⟨p, z⟩, ⟨hpU, hz⟩, rfl⟩
          exact ⟨hpU, abs_le.mpr hz⟩
      rw [hEqP]
      exact (hCompU1out.prod isCompact_Icc).image hContMk
    have hP1outSubCube : P₁_out ⊆ closedCube3 1 := by
      intro x ⟨hxU, hxz⟩ i
      obtain ⟨hx0, hx1⟩ := hU1_in_open hxU
      fin_cases i
      · exact le_of_lt hx0
      · exact le_of_lt hx1
      · exact le_trans hxz (le_of_lt hη_out_lt1)
    have hInjP1out : Set.InjOn F P₁_out := by
      refine hInjTube1.mono ?_
      rintro x ⟨⟨p₀, hp₀, hp_le⟩, hxz⟩
      refine ⟨hP1outSubCube ⟨⟨p₀, hp₀, hp_le⟩, hxz⟩, mkCubePt p₀ 0, Set.mem_image_of_mem _ hp₀, ?_⟩
      have hsp := (hSplitNorm x p₀).2.2
      linarith
    let r₁ : ℝ := min r_loc (min r_out η_out)
    have hr₁_pos : 0 < r₁ := lt_min hr_loc (lt_min hr_out hη_out_pos)
    have hr₁_le_loc : r₁ ≤ r_loc := min_le_left _ _
    have hr₁_le_out : r₁ ≤ r_out := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr₁_le_η : r₁ ≤ η_out := le_trans (min_le_right _ _) (min_le_right _ _)
    have hLocalPull : ∀ q ∈ E₂, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ y ∈ closedCube3 1, ‖y - mkCubePt q 0‖ < ρ → F y ∈ F '' P₁_out := by
      intro q hq
      obtain ⟨p₀, hp₀, hFeq⟩ := hMatch21 q hq
      have hp₀_cube : mkCubePt p₀ 0 ∈ closedCube3 1 := hMkInCube (hSubD1 hp₀)
      have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMkInCube (hSubD2 (_hSubE2D2 hq))
      have hp₀_z : |(mkCubePt p₀ 0) 2| < 1 := by change |(0 : ℝ)| < 1; norm_num
      obtain ⟨η_open, hη_open, hSurj_p⟩ := hSurj (mkCubePt p₀ 0) hp₀_cube hp₀_z r₁ hr₁_pos hr₁_le_loc
      obtain ⟨ρ, hρ_pos, hCont_q⟩ :=
        Metric.continuousOn_iff.mp hContF (mkCubePt q 0) hq_cube η_open hη_open
      refine ⟨ρ, hρ_pos, ?_⟩
      intro y hy hdist_y
      have hdist_F : ‖F y - F (mkCubePt p₀ 0)‖ < η_open := by
        rw [hFeq, ← dist_eq_norm]
        exact hCont_q y hy (by rwa [dist_eq_norm])
      obtain ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq⟩ := hSurj_p (F y) (hMapsF hy) hdist_F
      refine ⟨x₁, ?_, hx₁_eq⟩
      obtain ⟨hxy_le, hz_le, _⟩ := hSplitNorm x₁ p₀
      exact ⟨⟨p₀, hp₀, le_trans hxy_le (le_trans (le_of_lt hx₁_lt) hr₁_le_out)⟩,
        le_trans hz_le (le_trans (le_of_lt hx₁_lt) hr₁_le_η)⟩
    let ρ_fn : ℝ × ℝ → ℝ := fun q => if hq : q ∈ E₂ then Classical.choose (hLocalPull q hq) else 1
    have hρ_props : ∀ q ∈ E₂, 0 < ρ_fn q ∧
        ∀ y ∈ closedCube3 1, ‖y - mkCubePt q 0‖ < ρ_fn q → F y ∈ F '' P₁_out := by
      intro q hq
      dsimp only [ρ_fn]
      simp only [hq, ↓reduceDIte]
      exact Classical.choose_spec (hLocalPull q hq)
    obtain ⟨b', hb'_sub, hb'_fin, hCovE2⟩ :=
      hCompE2.elim_finite_subcover_image
        (c := fun q => (fun p => mkCubePt p 0) ⁻¹' Metric.ball (mkCubePt q 0) (ρ_fn q / 2))
        (fun q _ => Metric.isOpen_ball.preimage hContMk0)
        (by
          intro q hq
          refine Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩
          rw [Set.mem_preimage, Metric.mem_ball, dist_self]
          linarith [(hρ_props q hq).1])
    let Fb := hb'_fin.toFinset
    have hFb_ne : Fb.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := hNeE2
      obtain ⟨q_i, hq_i, _⟩ := Set.mem_iUnion₂.mp (hCovE2 hq₀)
      exact ⟨q_i, hb'_fin.mem_toFinset.mpr hq_i⟩
    let r_cov : ℝ := Fb.inf' hFb_ne (fun q => ρ_fn q / 2)
    have hr_cov_pos : 0 < r_cov :=
      (Finset.lt_inf'_iff hFb_ne).mpr fun q hq => by
        linarith [(hρ_props q (hb'_sub (hb'_fin.mem_toFinset.mp hq))).1]
    let r_pull : ℝ := min δ₂ (r_cov / 2)
    have hr_pull_pos : 0 < r_pull := lt_min hδ₂ (by linarith)
    have hInjPull : Set.InjOn F {y : R3 | y ∈ closedCube3 1 ∧ ∃ q ∈ E₂, ‖y - mkCubePt q 0‖ ≤ r_pull} := by
      refine hInjTube2.mono ?_
      rintro y ⟨hy_c, q, hq, hd⟩
      exact ⟨hy_c, mkCubePt q 0, Set.mem_image_of_mem _ hq, le_trans hd (min_le_left _ _)⟩
    have hImgPull : ∀ y ∈ closedCube3 1, (∃ q ∈ E₂, ‖y - mkCubePt q 0‖ ≤ r_pull) → F y ∈ F '' P₁_out := by
      rintro y hy_c ⟨q, hq, hd⟩
      obtain ⟨q_i, hq_i_b, hq_ball⟩ := Set.mem_iUnion₂.mp (hCovE2 hq)
      have hq_i_Fb : q_i ∈ Fb := hb'_fin.mem_toFinset.mpr hq_i_b
      have hq_i_E2 : q_i ∈ E₂ := hb'_sub hq_i_b
      have hrcov_le : r_cov ≤ ρ_fn q_i / 2 := Finset.inf'_le (fun q => ρ_fn q / 2) hq_i_Fb
      have hrpull_le : r_pull ≤ r_cov / 2 := min_le_right _ _
      have hqq_lt : ‖mkCubePt q 0 - mkCubePt q_i 0‖ < ρ_fn q_i / 2 := by
        simpa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hq_ball
      have hy_lt : ‖y - mkCubePt q_i 0‖ < ρ_fn q_i := by
        have htri : ‖y - mkCubePt q_i 0‖ ≤
            ‖y - mkCubePt q 0‖ + ‖mkCubePt q 0 - mkCubePt q_i 0‖ := by
          simpa using norm_add_le (y - mkCubePt q 0) (mkCubePt q 0 - mkCubePt q_i 0)
        linarith [(hρ_props q_i hq_i_E2).1]
      exact (hρ_props q_i hq_i_E2).2 y hy_c hy_lt
    refine ⟨r_out, η_out, r_pull, d_12, hr_out, hη_out_pos, hη_out_lt1, hr_pull_pos, hd_12,
      hU1_in_open, hCompP1out, hP1outSubCube, hInjP1out, hOutSubI2, hOutSepD2,
      hInjPull, hImgPull, ?_⟩
    intro J_rim hOpenJ hSubE2J
    let O₁ : Set (ℝ × ℝ) := ⋃ p₀ ∈ D₁, (fun p => mkCubePt p 0) ⁻¹' Metric.ball (mkCubePt p₀ 0) r_out
    have hOpenO1 : IsOpen O₁ :=
      isOpen_biUnion fun p₀ _ => Metric.isOpen_ball.preimage hContMk0
    have hD1SubO1 : D₁ ⊆ O₁ := by
      intro p₀ hp₀
      refine Set.mem_iUnion₂.mpr ⟨p₀, hp₀, ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_self]
      exact hr_out
    let K_far : Set (ℝ × ℝ) := closedSquare2 1 \ (J_rim ∪ O₁)
    have hCompKfar : IsCompact K_far := (hCompSq 1).diff (hOpenJ.union hOpenO1)
    let S_col : Set ((ℝ × ℝ) × R3) := K_far ×ˢ P₁_out
    have hCompScol : IsCompact S_col := hCompKfar.prod hCompP1out
    have hClosedScol : IsClosed S_col := hCompScol.isClosed
    have hKfarSubCube : ∀ q ∈ K_far, mkCubePt q 0 ∈ closedCube3 1 := by
      intro q hq i
      fin_cases i
      · exact hq.1.1
      · exact hq.1.2
      · change |(0 : ℝ)| ≤ 1; norm_num
    let g_col : (ℝ × ℝ) × R3 → ℝ := fun z => ‖F (mkCubePt z.1 0) - F z.2‖
    have hCont_gcol : ContinuousOn g_col S_col :=
      continuous_norm.comp_continuousOn
        ((hContF.comp (hContMk0.comp continuous_fst).continuousOn
            (fun z hz => hKfarSubCube z.1 hz.1)).sub
          (hContF.comp continuous_snd.continuousOn (fun z hz => hP1outSubCube hz.2)))
    let B_col : Set ((ℝ × ℝ) × R3) := S_col ∩ g_col ⁻¹' Set.Iic 0
    have hClosedBcol : IsClosed B_col :=
      hCont_gcol.preimage_isClosed_of_isClosed hClosedScol isClosed_Iic
    have hCompBcol : IsCompact B_col :=
      IsCompact.of_isClosed_subset hCompScol hClosedBcol Set.inter_subset_left
    by_cases hBcol_ne : B_col.Nonempty
    · let ψ : ((ℝ × ℝ) × R3) × (ℝ × ℝ) → ℝ := fun w =>
        max ‖mkCubePt (w.1.2 0, w.1.2 1) 0 - mkCubePt w.2 0‖ (|w.1.2 2|)
      have hContψ : Continuous ψ := by
        have h1 : Continuous (fun w : ((ℝ × ℝ) × R3) × (ℝ × ℝ) =>
            mkCubePt (w.1.2 0, w.1.2 1) 0) :=
          hContMk0.comp (((hCont_coord 0).comp (continuous_snd.comp continuous_fst)).prodMk
            ((hCont_coord 1).comp (continuous_snd.comp continuous_fst)))
        have h2 : Continuous (fun w : ((ℝ × ℝ) × R3) × (ℝ × ℝ) => mkCubePt w.2 0) :=
          hContMk0.comp continuous_snd
        have h3 : Continuous (fun w : ((ℝ × ℝ) × R3) × (ℝ × ℝ) => |w.1.2 2|) :=
          ((hCont_coord 2).comp (continuous_snd.comp continuous_fst)).abs
        exact (continuous_norm.comp (h1.sub h2)).max h3
      obtain ⟨⟨z₀, p₀⟩, ⟨hz₀, hp₀⟩, hMin⟩ :=
        (hCompBcol.prod hCompD1).exists_isMinOn (hBcol_ne.prod hNeD1) hContψ.continuousOn
      have hMin' : ∀ w ∈ B_col ×ˢ D₁, ψ (z₀, p₀) ≤ ψ w := isMinOn_iff.mp hMin
      have hμ_pos : 0 < ψ (z₀, p₀) := by
        have hnonneg : 0 ≤ ψ (z₀, p₀) := le_trans (abs_nonneg _) (le_max_right _ _)
        rcases lt_or_eq_of_le hnonneg with hlt | heq
        · exact hlt
        · exfalso
          have hxy0 : ‖mkCubePt (z₀.2 0, z₀.2 1) 0 - mkCubePt p₀ 0‖ ≤ 0 := by
            have := le_max_left ‖mkCubePt (z₀.2 0, z₀.2 1) 0 - mkCubePt p₀ 0‖ (|z₀.2 2|)
            dsimp [ψ] at heq; linarith
          have hz20 : |z₀.2 2| ≤ 0 := by
            have := le_max_right ‖mkCubePt (z₀.2 0, z₀.2 1) 0 - mkCubePt p₀ 0‖ (|z₀.2 2|)
            dsimp [ψ] at heq; linarith
          have hp_eq : (z₀.2 0, z₀.2 1) = p₀ :=
            hMk_inj (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hxy0 (norm_nonneg _))))
          have hz2_eq : z₀.2 2 = 0 := abs_eq_zero.mp (le_antisymm hz20 (abs_nonneg _))
          have hz_eq_mk : z₀.2 = mkCubePt p₀ 0 := by
            ext i
            fin_cases i
            · exact congrArg Prod.fst hp_eq
            · exact congrArg Prod.snd hp_eq
            · exact hz2_eq
          have hF_le : ‖F (mkCubePt z₀.1 0) - F z₀.2‖ ≤ 0 := hz₀.2
          have hFeq : F (mkCubePt z₀.1 0) = F (mkCubePt p₀ 0) := by
            rw [← hz_eq_mk]
            exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hF_le (norm_nonneg _)))
          have hz1_notE2 : z₀.1 ∈ closedSquare2 1 \ E₂ :=
            ⟨hz₀.1.1.1, fun hE2 => hz₀.1.1.2 (Or.inl (hSubE2J hE2))⟩
          have hq_eq_p : z₀.1 = p₀ := hUnique z₀.1 hz1_notE2 p₀ hp₀ hFeq
          have hp₀_D1 : p₀ ∈ D₁ := hp₀
          have hz1_notJO : z₀.1 ∉ J_rim ∪ O₁ := hz₀.1.1.2
          rw [hq_eq_p] at hz1_notJO
          exact hz1_notJO (Or.inr (hD1SubO1 hp₀_D1))
      let r_U1 : ℝ := min r_out (ψ (z₀, p₀) / 2)
      let η_in : ℝ := min η_out (ψ (z₀, p₀) / 2)
      refine ⟨r_U1, η_in, lt_min hr_out (by linarith), min_le_left _ _,
        lt_min hη_out_pos (by linarith), min_le_left _ _, ?_⟩
      rintro q ⟨hq_sq, hq_notJ⟩ hq_notU ⟨x, ⟨⟨p₁, hp₁, hp₁_le⟩, hxz⟩, hFeq⟩
      have hq_notO1 : q ∉ O₁ := by
        intro hO
        obtain ⟨p₂, hp₂, hp₂_lt⟩ := Set.mem_iUnion₂.mp hO
        exact hq_notU ⟨p₂, hp₂, le_of_lt (by simpa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hp₂_lt)⟩
      have hx_P1out : x ∈ P₁_out :=
        ⟨⟨p₁, hp₁, le_trans hp₁_le (min_le_left _ _)⟩, le_trans hxz (min_le_left _ _)⟩
      have hzx_Bcol : (q, x) ∈ B_col := by
        refine ⟨⟨⟨hq_sq, fun h => h.elim hq_notJ hq_notO1⟩, hx_P1out⟩, ?_⟩
        change ‖F (mkCubePt q 0) - F x‖ ≤ 0
        rw [hFeq, sub_self, norm_zero]
      have hle := hMin' ((q, x), p₁) ⟨hzx_Bcol, hp₁⟩
      have hmax : ψ ((q, x), p₁) ≤ ψ (z₀, p₀) / 2 :=
        max_le (le_trans hp₁_le (min_le_right _ _)) (le_trans hxz (min_le_right _ _))
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hBcol_ne
      refine ⟨r_out, η_out, hr_out, le_rfl, hη_out_pos, le_rfl, ?_⟩
      rintro q ⟨hq_sq, hq_notJ⟩ hq_notU ⟨x, hx_P1, hFeq⟩
      have hq_notO1 : q ∉ O₁ := by
        intro hO
        obtain ⟨p₂, hp₂, hp₂_lt⟩ := Set.mem_iUnion₂.mp hO
        exact hq_notU ⟨p₂, hp₂, le_of_lt (by simpa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hp₂_lt)⟩
      have hzx_Bcol : (q, x) ∈ B_col := by
        refine ⟨⟨⟨hq_sq, fun h => h.elim hq_notJ hq_notO1⟩, hx_P1⟩, ?_⟩
        change ‖F (mkCubePt q 0) - F x‖ ≤ 0
        rw [hFeq, sub_self, norm_zero]
      rw [hBcol_ne] at hzx_Bcol
      exact hzx_Bcol

  have h_s6 : ∀ (M : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ)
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
  have h_s3 : ∀ (C₂ : List (ℝ × ℝ)) (r_rim : ℝ),
      IsSimplePoly2D C₂ → C₂.Nodup →
      IsCompact (jordanDisk2D C₂) → IsOpen (jordanInt2D C₂) →
      0 < r_rim →
      ∃ (C₂_rim : List (ℝ × ℝ)) (collarTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        IsSimplePoly2D C₂_rim ∧
        IsCompact (jordanDisk2D C₂_rim) ∧
        IsOpen (jordanInt2D C₂_rim) ∧
        jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim ∧
        (∀ q ∈ jordanDisk2D C₂_rim, ∃ q₂ ∈ jordanDisk2D C₂,
          ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < r_rim) ∧
        (∀ q ∈ jordanDisk2D C₂_rim \ jordanInt2D C₂, ∃ q₂ ∈ polyEdgeSet2D C₂,
          ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < r_rim) ∧
        ((jordanDisk2D C₂_rim \ jordanInt2D C₂) \ polyEdgeSet2D C₂).Nonempty ∧
        IsPreconnected ((jordanDisk2D C₂_rim \ jordanInt2D C₂) \ polyEdgeSet2D C₂) ∧
        jordanDisk2D C₂_rim \ jordanInt2D C₂ = (⋃ T ∈ collarTris, triHull2D T) ∧
        (∀ T ∈ collarTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        (∀ i j : Fin collarTris.length, i ≠ j →
          Disjoint (triInt2D (collarTris[i.val]'i.isLt)) (triInt2D (collarTris[j.val]'j.isLt))) := by
    intro C₂ r_rim hSimpC2 _hNodupC2 hCompC2 _hOpenC2 hr_rim
    have hWind := w_ray_engine_and_triangle
    have hContMk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp only [mkCubePt, BraidClosure.mkR3]
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    have hNormSqMk0 : ∀ p q : ℝ × ℝ,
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
    have hMk_inj : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
      intro p q hEq
      exact Prod.ext (congrArg (fun x : R3 => x 0) hEq) (congrArg (fun x : R3 => x 1) hEq)
    have hMk_linear : ∀ (a b : ℝ) (p q : ℝ × ℝ),
        mkCubePt (a • p + b • q) 0 = a • mkCubePt p 0 + b • mkCubePt q 0 := by
      intro a b p q
      ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
    have hMk_sub : ∀ p q : ℝ × ℝ, mkCubePt (p - q) 0 = mkCubePt p 0 - mkCubePt q 0 := by
      intro p q
      ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
    have hCompSeg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
      intro a b
      rw [← convexHull_pair]
      exact (Set.toFinite ({a, b} : Set (ℝ × ℝ))).isCompact_convexHull ℝ
    have hCompTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D T) := by
      intro T
      exact (Set.toFinite ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))).isCompact_convexHull ℝ
    have hGetEq : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      rintro L a _ ha hb rfl; rfl
    have hTriBary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ p : ℝ × ℝ,
          (p ∈ triHull2D T ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
            p = a • T.1 + b • T.2.1 + c • T.2.2) ∧
          (p ∈ triInt2D T → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
            p = a • T.1 + b • T.2.1 + c • T.2.2) := by
      intro T hD p
      let A := T.1; let B := T.2.1; let C := T.2.2
      let nAB : ℝ × ℝ := ((B - A).2, -(B - A).1)
      let nBC : ℝ × ℝ := ((C - B).2, -(C - B).1)
      let nCA : ℝ × ℝ := ((A - C).2, -(A - C).1)
      let D := det2D (B - A) (C - A)
      have hD_ne : D ≠ 0 := ne_of_gt hD
      have hHullIff : p ∈ triHull2D T ↔
          dot2D nAB p ≤ dot2D nAB A ∧ dot2D nBC p ≤ dot2D nBC B ∧ dot2D nCA p ≤ dot2D nCA C := by
        let S : Set (ℝ × ℝ) := {q : ℝ × ℝ |
          dot2D nAB q ≤ dot2D nAB A ∧ dot2D nBC q ≤ dot2D nBC B ∧ dot2D nCA q ≤ dot2D nCA C}
        have hEq : triHull2D T = S := by
          refine Set.Subset.antisymm ?_ ?_
          · have hConvS : Convex ℝ S := by
              intro p₁ hp₁ p₂ hp₂ a b ha hb hab
              have hlin : ∀ (n : ℝ × ℝ) (c : ℝ),
                  dot2D n p₁ ≤ c → dot2D n p₂ ≤ c → dot2D n (a • p₁ + b • p₂) ≤ c := by
                intro n c h1 h2
                have heq : dot2D n (a • p₁ + b • p₂) = a * dot2D n p₁ + b * dot2D n p₂ := by
                  dsimp only [dot2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                    smul_eq_mul]
                  ring
                rw [heq]
                calc a * dot2D n p₁ + b * dot2D n p₂
                    ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
                        (mul_le_mul_of_nonneg_left h2 hb)
                  _ = (a + b) * c := by ring
                  _ = c := by rw [hab, one_mul]
              exact ⟨hlin _ _ hp₁.1 hp₂.1, hlin _ _ hp₁.2.1 hp₂.2.1, hlin _ _ hp₁.2.2 hp₂.2.2⟩
            refine convexHull_min ?_ hConvS
            intro q hq
            rcases hq with rfl | rfl | rfl
            · refine ⟨le_rfl, ?_, ?_⟩ <;>
                { dsimp only [A, B, C, nAB, nBC, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub] at hD ⊢
                  linarith }
            · refine ⟨?_, le_rfl, ?_⟩ <;>
                { dsimp only [A, B, C, nAB, nBC, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub] at hD ⊢
                  linarith }
            · refine ⟨?_, ?_, le_rfl⟩ <;>
                { dsimp only [A, B, C, nAB, nBC, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub] at hD ⊢
                  linarith }
          · intro q ⟨h1, h2, h3⟩
            let a := (dot2D nBC B - dot2D nBC q) / D
            let b := (dot2D nCA C - dot2D nCA q) / D
            let c := (dot2D nAB A - dot2D nAB q) / D
            have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hD)
            have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hD)
            have hc : 0 ≤ c := div_nonneg (by linarith) (le_of_lt hD)
            have hsum : a + b + c = 1 := by
              dsimp only [a, b, c]; field_simp [hD_ne]
              dsimp only [A, B, C, D, nAB, nBC, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            have hq_eq : a • A + b • B + c • C = q := by
              ext <;> {
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
                dsimp only [a, b, c]; field_simp [hD_ne]
                dsimp only [A, B, C, D, nAB, nBC, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              }
            have hConvT : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
            have hA_m : A ∈ triHull2D T := subset_convexHull ℝ _ (by dsimp only [A]; simp)
            have hB_m : B ∈ triHull2D T := subset_convexHull ℝ _ (by dsimp only [B]; simp)
            have hC_m : C ∈ triHull2D T := subset_convexHull ℝ _ (by dsimp only [C]; simp)
            rw [← hq_eq]
            rcases eq_or_lt_of_le (add_nonneg hb hc) with hbc0 | hbc_pos
            · have hb0 : b = 0 := by linarith
              have hc0 : c = 0 := by linarith
              have ha1 : a = 1 := by linarith
              rw [ha1, hb0, hc0]; simpa using hA_m
            · have hbc_ne : b + c ≠ 0 := ne_of_gt hbc_pos
              let r := (b / (b + c)) • B + (c / (b + c)) • C
              have hr_m : r ∈ triHull2D T := hConvT hB_m hC_m
                (div_nonneg hb (le_of_lt hbc_pos)) (div_nonneg hc (le_of_lt hbc_pos))
                (by field_simp [hbc_ne])
              have hcomb : a • A + (b + c) • r = a • A + b • B + c • C := by
                dsimp only [r]; ext <;> { simp; field_simp [hbc_ne]; ring }
              rw [← hcomb]
              exact hConvT hA_m hr_m ha (le_of_lt hbc_pos) (by linarith)
        rw [hEq]; rfl
      let a := (dot2D nBC B - dot2D nBC p) / D
      let b := (dot2D nCA C - dot2D nCA p) / D
      let c := (dot2D nAB A - dot2D nAB p) / D
      have hsum : a + b + c = 1 := by
        dsimp only [a, b, c]; field_simp [hD_ne]
        dsimp only [A, B, C, D, nAB, nBC, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hp_eq : p = a • A + b • B + c • C := by
        symm
        ext <;> {
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          dsimp only [a, b, c]; field_simp [hD_ne]
          dsimp only [A, B, C, D, nAB, nBC, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        }
      refine ⟨?_, ?_⟩
      · constructor
        · intro hpH
          rw [hHullIff] at hpH
          exact ⟨a, b, c, div_nonneg (by linarith [hpH.2.1]) (le_of_lt hD),
            div_nonneg (by linarith [hpH.2.2]) (le_of_lt hD),
            div_nonneg (by linarith [hpH.1]) (le_of_lt hD), hsum, hp_eq⟩
        · rintro ⟨a', b', c', ha', hb', hc', hsum', rfl⟩
          rw [hHullIff]
          have ha'_eq : a' = 1 - b' - c' := by linarith
          have h1 : dot2D nAB (a' • A + b' • B + c' • C) = dot2D nAB A - c' * D := by
            rw [ha'_eq]
            dsimp only [A, B, C, D, nAB, dot2D, det2D, Prod.fst_sub, Prod.snd_sub,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have h2 : dot2D nBC (a' • A + b' • B + c' • C) = dot2D nBC B - a' * D := by
            have hc'_eq : c' = 1 - a' - b' := by linarith
            rw [hc'_eq]
            dsimp only [A, B, C, D, nBC, dot2D, det2D, Prod.fst_sub, Prod.snd_sub,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have h3 : dot2D nCA (a' • A + b' • B + c' • C) = dot2D nCA C - b' * D := by
            rw [ha'_eq]
            dsimp only [A, B, C, D, nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · rintro ⟨hpH, hpNotE⟩
        rw [hHullIff] at hpH
        have ha0 : 0 ≤ a := div_nonneg (by linarith [hpH.2.1]) (le_of_lt hD)
        have hb0 : 0 ≤ b := div_nonneg (by linarith [hpH.2.2]) (le_of_lt hD)
        have hc0 : 0 ≤ c := div_nonneg (by linarith [hpH.1]) (le_of_lt hD)
        have ha_pos : 0 < a := by
          rcases lt_or_eq_of_le ha0 with hlt | heq
          · exact hlt
          · exfalso; apply hpNotE; left; right
            refine ⟨b, c, hb0, hc0, by linarith, ?_⟩
            rw [hp_eq, ← heq, zero_smul, zero_add]
        have hb_pos : 0 < b := by
          rcases lt_or_eq_of_le hb0 with hlt | heq
          · exact hlt
          · exfalso; apply hpNotE; right
            refine ⟨c, a, hc0, ha0, by linarith, ?_⟩
            rw [hp_eq, ← heq, zero_smul, add_zero, add_comm]
        have hc_pos : 0 < c := by
          rcases lt_or_eq_of_le hc0 with hlt | heq
          · exact hlt
          · exfalso; apply hpNotE; left; left
            refine ⟨a, b, ha0, hb0, by linarith, ?_⟩
            rw [hp_eq, ← heq, zero_smul, add_zero]
        exact ⟨a, b, c, ha_pos, hb_pos, hc_pos, hsum, hp_eq⟩

    obtain ⟨Q, hSimpQ, hEdgeQ, hwRayQ_iff⟩ :
        ∃ Q : List (ℝ × ℝ),
          IsSimplePoly2D Q ∧
          polyEdgeSet2D Q = polyEdgeSet2D C₂ ∧
          ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q →
            (x ∈ jordanInt2D C₂ ↔ wRay Q x = 1) ∧ (wRay Q x = 0 ∨ wRay Q x = 1) := by
      obtain ⟨ε₀_ori, tris₀, hTriC2, _⟩ :=
        meisters_polygon_triangulation_and_parabola_homeo hWind C₂ hSimpC2
      have hn3 : 3 ≤ C₂.length := hSimpC2.1
      have hn_pos : 0 < C₂.length := by omega
      have hRevProps : IsSimplePoly2D C₂.reverse ∧
          polyEdgeSet2D C₂.reverse = polyEdgeSet2D C₂ ∧
          ∀ x : ℝ × ℝ, wRay C₂.reverse x = -wRay C₂ x := by
        have hlenR : C₂.reverse.length = C₂.length := List.length_reverse
        let revNat : ℕ → ℕ := fun m => (2 * C₂.length - 2 - m) % C₂.length
        have hRevNatSpec : ∀ m < C₂.length,
            revNat m < C₂.length ∧
            (revNat m + 1) % C₂.length = C₂.length - 1 - m ∧
            revNat m = C₂.length - 1 - (m + 1) % C₂.length ∧
            revNat (revNat m) = m := by
          intro m hm
          have hlt : revNat m < C₂.length := Nat.mod_lt _ hn_pos
          by_cases hm1 : m + 1 < C₂.length
          · have hmod1 : (m + 1) % C₂.length = m + 1 := Nat.mod_eq_of_lt hm1
            have hval : revNat m = C₂.length - 2 - m := by
              dsimp only [revNat]
              rw [show 2 * C₂.length - 2 - m = (C₂.length - 2 - m) + C₂.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (revNat m + 1) % C₂.length = C₂.length - 1 - m := by
              rw [hval, show C₂.length - 2 - m + 1 = C₂.length - 1 - m by omega,
                Nat.mod_eq_of_lt (by omega)]
            have hinv : revNat (revNat m) = m := by
              rw [hval]; dsimp only [revNat]
              rw [show 2 * C₂.length - 2 - (C₂.length - 2 - m) = m + C₂.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hm]
            exact ⟨hlt, hmod2, by omega, hinv⟩
          · have hmeq : m = C₂.length - 1 := by omega
            have hmod1 : (m + 1) % C₂.length = 0 := by
              rw [show m + 1 = C₂.length by omega, Nat.mod_self]
            have hval : revNat m = C₂.length - 1 := by
              dsimp only [revNat]
              rw [show 2 * C₂.length - 2 - m = C₂.length - 1 by omega,
                Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (revNat m + 1) % C₂.length = 0 := by
              rw [hval, show C₂.length - 1 + 1 = C₂.length by omega, Nat.mod_self]
            have hinv : revNat (revNat m) = m := by
              rw [hval]; dsimp only [revNat]
              rw [show 2 * C₂.length - 2 - (C₂.length - 1) = C₂.length - 1 by omega,
                Nat.mod_eq_of_lt (by omega)]
              omega
            exact ⟨hlt, by omega, by omega, hinv⟩
        have hModLenR : ∀ a : ℕ, a % C₂.reverse.length = a % C₂.length :=
          fun a => congrArg (fun L => a % L) hlenR
        have hVertR : ∀ k : Fin C₂.reverse.length,
            let r : Fin C₂.length := ⟨revNat k.val, (hRevNatSpec k.val (hlenR ▸ k.isLt)).1⟩
            C₂.reverse[k.val]'k.isLt =
              C₂[(r.val + 1) % C₂.length]'(Nat.mod_lt _ hn_pos) ∧
            C₂.reverse[(k.val + 1) % C₂.reverse.length]'(Nat.mod_lt _ (hlenR ▸ hn_pos)) =
              C₂[r.val]'r.isLt := by
          intro k r
          have hk_lt : k.val < C₂.length := hlenR ▸ k.isLt
          obtain ⟨_, hr1, hr0, _⟩ := hRevNatSpec k.val hk_lt
          have hm1 : (k.val + 1) % C₂.reverse.length = (k.val + 1) % C₂.length := hModLenR _
          refine ⟨?_, ?_⟩
          · rw [List.getElem_reverse k.isLt]
            congr 1; dsimp only [r]; omega
          · rw [List.getElem_reverse]
            congr 1; dsimp only [r]; omega
        have hEdgeR : ∀ k : Fin C₂.reverse.length,
            let r : Fin C₂.length := ⟨revNat k.val, (hRevNatSpec k.val (hlenR ▸ k.isLt)).1⟩
            segment ℝ (C₂.reverse[k.val]'k.isLt)
              (C₂.reverse[(k.val + 1) % C₂.reverse.length]'(Nat.mod_lt _ (hlenR ▸ hn_pos))) =
            segment ℝ (C₂[r.val]'r.isLt)
              (C₂[(r.val + 1) % C₂.length]'(Nat.mod_lt _ hn_pos)) := by
          intro k r
          obtain ⟨hv1, hv2⟩ := hVertR k
          rw [hv1, hv2, segment_symm ℝ]
        have hPolyEq : polyEdgeSet2D C₂.reverse = polyEdgeSet2D C₂ := by
          ext p
          simp only [polyEdgeSet2D, Set.mem_iUnion]
          constructor
          · rintro ⟨k, hp⟩
            rw [hEdgeR k] at hp
            exact ⟨⟨revNat k.val, (hRevNatSpec k.val (hlenR ▸ k.isLt)).1⟩, hp⟩
          · rintro ⟨i, hp⟩
            have hr_lt : revNat i.val < C₂.reverse.length :=
              hlenR.symm ▸ (hRevNatSpec i.val i.isLt).1
            let k : Fin C₂.reverse.length := ⟨revNat i.val, hr_lt⟩
            refine ⟨k, ?_⟩
            rw [hEdgeR k]
            have hinv : (⟨revNat k.val, (hRevNatSpec k.val (hlenR ▸ k.isLt)).1⟩ : Fin C₂.length) = i :=
              Fin.ext (hRevNatSpec i.val i.isLt).2.2.2
            rwa [hinv]
        have hSimpR : IsSimplePoly2D C₂.reverse := by
          refine ⟨by omega, ?_, ?_, ?_⟩
          · intro k hEq
            obtain ⟨hv1, hv2⟩ := hVertR k
            rw [hv1, hv2] at hEq
            exact hSimpC2.2.1 _ hEq.symm
          · intro k
            let k1 : Fin C₂.reverse.length :=
              ⟨(k.val + 1) % C₂.reverse.length, Nat.mod_lt _ (hlenR ▸ hn_pos)⟩
            have hk2_eq : (k.val + 2) % C₂.reverse.length = (k1.val + 1) % C₂.reverse.length := by
              dsimp only [k1]; rw [show k.val + 2 = k.val + 1 + 1 by omega, Nat.mod_add_mod]
            have hSeg2 : segment ℝ (C₂.reverse[k1.val]'k1.isLt)
                (C₂.reverse[(k.val + 2) % C₂.reverse.length]'(Nat.mod_lt _ (hlenR ▸ hn_pos))) =
                segment ℝ (C₂.reverse[k1.val]'k1.isLt)
                (C₂.reverse[(k1.val + 1) % C₂.reverse.length]'(Nat.mod_lt _ (hlenR ▸ hn_pos))) := by
              congr 2
            rw [hSeg2, hEdgeR k, hEdgeR k1, Set.inter_comm]
            have hk_lt : k.val < C₂.length := hlenR ▸ k.isLt
            have hk1_lt : k1.val < C₂.length := hlenR ▸ k1.isLt
            have hk1_val : k1.val = (k.val + 1) % C₂.length := hModLenR (k.val + 1)
            obtain ⟨hr_lt, hr1, hr0, _⟩ := hRevNatSpec k.val hk_lt
            obtain ⟨hj_lt, hj1, _, _⟩ := hRevNatSpec k1.val hk1_lt
            let j : Fin C₂.length := ⟨revNat k1.val, hj_lt⟩
            have hj_next : (j.val + 1) % C₂.length = revNat k.val := by
              dsimp only [j]; omega
            have hj2 : (j.val + 2) % C₂.length = (revNat k.val + 1) % C₂.length := by
              rw [show j.val + 2 = j.val + 1 + 1 by omega, ← Nat.mod_add_mod, hj_next]
            intro p hp
            obtain ⟨_, hv2⟩ := hVertR k
            have hp2' : p ∈ segment ℝ (C₂[(j.val + 1) % C₂.length]'(Nat.mod_lt _ hn_pos))
                (C₂[(j.val + 2) % C₂.length]'(Nat.mod_lt _ hn_pos)) := by
              rw [hGetEq C₂ _ hr_lt hj_next, hGetEq C₂ _ _ hj2]
              exact hp.2
            have hp_eq := Set.mem_singleton_iff.mp (hSimpC2.2.2.1 j ⟨hp.1, hp2'⟩)
            rw [Set.mem_singleton_iff, hp_eq, hv2]
            exact hGetEq C₂ _ _ hj_next
          · intro k₁ k₂ hne hnot12 hnot21
            rw [hEdgeR k₁, hEdgeR k₂]
            have hk1_lt : k₁.val < C₂.length := hlenR ▸ k₁.isLt
            have hk2_lt : k₂.val < C₂.length := hlenR ▸ k₂.isLt
            obtain ⟨_, hr1_1, hr1_0, hr1_inv⟩ := hRevNatSpec k₁.val hk1_lt
            obtain ⟨_, hr2_1, hr2_0, hr2_inv⟩ := hRevNatSpec k₂.val hk2_lt
            have hm1 : (k₁.val + 1) % C₂.reverse.length = (k₁.val + 1) % C₂.length := hModLenR _
            have hm2 : (k₂.val + 1) % C₂.reverse.length = (k₂.val + 1) % C₂.length := hModLenR _
            have hbd1 := Nat.mod_lt (k₁.val + 1) hn_pos
            have hbd2 := Nat.mod_lt (k₂.val + 1) hn_pos
            refine hSimpC2.2.2.2 _ _ ?_ ?_ ?_
            · intro heq
              have : k₁.val = k₂.val := by
                rw [← hr1_inv, ← hr2_inv, show revNat k₁.val = revNat k₂.val from heq]
              exact hne this
            · intro heq
              have : (k₂.val + 1) % C₂.reverse.length = k₁.val := by
                change (revNat k₁.val + 1) % C₂.length = revNat k₂.val at heq
                omega
              exact hnot21 this
            · intro heq
              have : (k₁.val + 1) % C₂.reverse.length = k₂.val := by
                change (revNat k₂.val + 1) % C₂.length = revNat k₁.val at heq
                omega
              exact hnot12 this
        have hwRayR : ∀ x : ℝ × ℝ, wRay C₂.reverse x = -wRay C₂ x := by
          intro x
          dsimp only [wRay]
          rw [← Fin.sum_univ_def, ← Fin.sum_univ_def, ← Finset.sum_neg_distrib]
          let ePerm : Fin C₂.reverse.length ≃ Fin C₂.length := {
            toFun := fun k => ⟨revNat k.val, (hRevNatSpec k.val (hlenR ▸ k.isLt)).1⟩
            invFun := fun i => ⟨revNat i.val, hlenR.symm ▸ (hRevNatSpec i.val i.isLt).1⟩
            left_inv := fun k => Fin.ext (hRevNatSpec k.val (hlenR ▸ k.isLt)).2.2.2
            right_inv := fun i => Fin.ext (hRevNatSpec i.val i.isLt).2.2.2
          }
          refine Finset.sum_equiv ePerm (fun _ => by simp) ?_
          intro k _
          obtain ⟨hv1, hv2⟩ := hVertR k
          rw [hv1, hv2]
          exact hWind.1 _ _ x
        exact ⟨hSimpR, hPolyEq, hwRayR⟩
      rcases hTriC2.1 with hε1 | hεm1
      · refine ⟨C₂, hSimpC2, rfl, ?_⟩
        intro x hxNotE
        have hTriX := (hTriC2.2.2.2.2.1 x hxNotE).2
        rw [hε1] at hTriX
        refine ⟨⟨fun hxI => ?_, fun hw1 => ⟨hxNotE, by rw [hw1]; decide⟩⟩, hTriX⟩
        rcases hTriX with hw0 | hw1
        · exact absurd hw0 hxI.2
        · exact hw1
      · refine ⟨C₂.reverse, hRevProps.1, hRevProps.2.1, ?_⟩
        intro x hxNotE
        have hxNotEC2 : x ∉ polyEdgeSet2D C₂ := by rwa [← hRevProps.2.1]
        have hTriX := (hTriC2.2.2.2.2.1 x hxNotEC2).2
        rw [hεm1] at hTriX
        rw [hRevProps.2.2 x]
        have h01 : -wRay C₂ x = 0 ∨ -wRay C₂ x = 1 := by
          rcases hTriX with hw0 | hwm1 <;> [left; right] <;> omega
        refine ⟨⟨fun hxI => ?_, fun hw1 => ⟨hxNotEC2, by omega⟩⟩, h01⟩
        rcases hTriX with hw0 | hwm1
        · exact absurd hw0 hxI.2
        · omega

    have hnQ3 : 3 ≤ Q.length := hSimpQ.1
    have hnQ_pos : 0 < Q.length := by omega
    obtain ⟨nxt, prv, q, L, u, nrm, b,
        hNxtVal, hPrvNxt, hNxtPrv, hNxtNe, hq_def,
        hL_pos, hq_step, hu_unit, hn_unit, hun_orth,
        hdet_u_eq_dot_n, horth_decomp,
        hbn_prv, hbn_cur, hbn_nxt, hdet_bu_cur, hdet_bu_nxt⟩ :
        ∃ (nxt prv : Fin Q.length → Fin Q.length)
          (q : Fin Q.length → ℝ × ℝ)
          (L : Fin Q.length → ℝ)
          (u nrm b : Fin Q.length → ℝ × ℝ),
          (∀ i : Fin Q.length, (nxt i).val = (i.val + 1) % Q.length) ∧
          (∀ i : Fin Q.length, prv (nxt i) = i) ∧
          (∀ i : Fin Q.length, nxt (prv i) = i) ∧
          (∀ i : Fin Q.length, nxt i ≠ i) ∧
          (∀ i : Fin Q.length, q i = Q[i.val]'i.isLt) ∧
          (∀ i : Fin Q.length, 0 < L i) ∧
          (∀ i : Fin Q.length, q (nxt i) = q i + (L i) • u i) ∧
          (∀ i : Fin Q.length, dot2D (u i) (u i) = 1) ∧
          (∀ i : Fin Q.length, dot2D (nrm i) (nrm i) = 1) ∧
          (∀ i : Fin Q.length, dot2D (u i) (nrm i) = 0) ∧
          (∀ (i : Fin Q.length) (v : ℝ × ℝ), det2D v (u i) = dot2D v (nrm i)) ∧
          (∀ (i : Fin Q.length) (v : ℝ × ℝ),
            (dot2D v (u i)) • u i + (dot2D v (nrm i)) • nrm i = v) ∧
          (∀ i : Fin Q.length, dot2D (b i) (nrm (prv i)) = 1) ∧
          (∀ i : Fin Q.length, dot2D (b i) (nrm i) = 1) ∧
          (∀ i : Fin Q.length, dot2D (b (nxt i)) (nrm i) = 1) ∧
          (∀ i : Fin Q.length, det2D (b i) (u i) = 1) ∧
          (∀ i : Fin Q.length, det2D (b (nxt i)) (u i) = 1) := by
      let nxt : Fin Q.length → Fin Q.length :=
        fun i => ⟨(i.val + 1) % Q.length, Nat.mod_lt _ hnQ_pos⟩
      let prv : Fin Q.length → Fin Q.length :=
        fun i => ⟨(i.val + Q.length - 1) % Q.length, Nat.mod_lt _ hnQ_pos⟩
      have hPrvNxt : ∀ i : Fin Q.length, prv (nxt i) = i := by
        intro i; ext; dsimp only [nxt, prv]
        by_cases h : i.val + 1 < Q.length
        · have h1 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt h
          rw [h1, show i.val + 1 + Q.length - 1 = i.val + Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have h1 : (i.val + 1) % Q.length = 0 := by
            rw [show i.val + 1 = Q.length by omega, Nat.mod_self]
          rw [h1, show 0 + Q.length - 1 = Q.length - 1 by omega,
            Nat.mod_eq_of_lt (by omega)]
          omega
      have hNxtPrv : ∀ i : Fin Q.length, nxt (prv i) = i := by
        intro i; ext; dsimp only [nxt, prv]
        by_cases h : i.val = 0
        · have h1 : (i.val + Q.length - 1) % Q.length = Q.length - 1 := by
            rw [h, show 0 + Q.length - 1 = Q.length - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self, h]
        · have h1 : (i.val + Q.length - 1) % Q.length = i.val - 1 := by
            rw [show i.val + Q.length - 1 = (i.val - 1) + Q.length by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      have hNxtNe : ∀ i : Fin Q.length, nxt i ≠ i := by
        intro i h
        have hv : (i.val + 1) % Q.length = i.val := congrArg Fin.val h
        by_cases hlt : i.val + 1 < Q.length
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = Q.length by omega, Nat.mod_self] at hv; omega
      let q : Fin Q.length → ℝ × ℝ := fun i => Q[i.val]'i.isLt
      let d_vec : Fin Q.length → ℝ × ℝ := fun i => q (nxt i) - q i
      have hd_pos_sq : ∀ i : Fin Q.length, 0 < (d_vec i).1 ^ 2 + (d_vec i).2 ^ 2 := by
        intro i
        by_contra hle
        have h1 : (d_vec i).1 = 0 := by nlinarith [sq_nonneg (d_vec i).1, sq_nonneg (d_vec i).2]
        have h2 : (d_vec i).2 = 0 := by nlinarith [sq_nonneg (d_vec i).1, sq_nonneg (d_vec i).2]
        have heq : q i = q (nxt i) := by
          ext <;> { dsimp only [d_vec, Prod.fst_sub, Prod.snd_sub] at h1 h2; linarith }
        exact hSimpQ.2.1 i heq
      let L : Fin Q.length → ℝ := fun i => Real.sqrt ((d_vec i).1 ^ 2 + (d_vec i).2 ^ 2)
      have hL_pos : ∀ i : Fin Q.length, 0 < L i := fun i => Real.sqrt_pos.mpr (hd_pos_sq i)
      have hL_sq : ∀ i : Fin Q.length, (L i) ^ 2 = (d_vec i).1 ^ 2 + (d_vec i).2 ^ 2 :=
        fun i => Real.sq_sqrt (le_of_lt (hd_pos_sq i))
      let u : Fin Q.length → ℝ × ℝ := fun i => (L i)⁻¹ • d_vec i
      let nrm : Fin Q.length → ℝ × ℝ := fun i => ((u i).2, -(u i).1)
      have hq_step : ∀ i : Fin Q.length, q (nxt i) = q i + (L i) • u i := by
        intro i
        dsimp only [u, d_vec]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hL_pos i)), one_smul, add_sub_cancel]
      have hu_unit : ∀ i : Fin Q.length, dot2D (u i) (u i) = 1 := by
        intro i
        have hne : L i ≠ 0 := ne_of_gt (hL_pos i)
        have hsq := hL_sq i
        dsimp only [u, dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hne]
        linarith
      have hn_unit : ∀ i : Fin Q.length, dot2D (nrm i) (nrm i) = 1 := by
        intro i; have := hu_unit i; dsimp only [nrm, dot2D] at this ⊢; linarith
      have hun_orth : ∀ i : Fin Q.length, dot2D (u i) (nrm i) = 0 := by
        intro i; dsimp only [nrm, dot2D]; ring
      have hdet_u_eq_dot_n : ∀ (i : Fin Q.length) (v : ℝ × ℝ), det2D v (u i) = dot2D v (nrm i) := by
        intro i v; dsimp only [nrm, det2D, dot2D]; ring
      have horth_decomp : ∀ (i : Fin Q.length) (v : ℝ × ℝ),
          (dot2D v (u i)) • u i + (dot2D v (nrm i)) • nrm i = v := by
        intro i v
        have hu1 := hu_unit i
        dsimp only [dot2D] at hu1
        ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, nrm, dot2D]
          linear_combination v.1 * hu1
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, nrm, dot2D]
          linear_combination v.2 * hu1
      let denom : Fin Q.length → ℝ := fun i => 1 + dot2D (nrm (prv i)) (nrm i)
      have hDenom_pos : ∀ i : Fin Q.length, 0 < denom i := by
        intro i
        have h1 := hn_unit (prv i)
        have h2 := hn_unit i
        have hsq : 2 * denom i =
            ((nrm (prv i)).1 + (nrm i).1) ^ 2 + ((nrm (prv i)).2 + (nrm i).2) ^ 2 := by
          dsimp only [denom, dot2D] at h1 h2 ⊢
          linear_combination -h1 - h2
        have hnonneg : 0 ≤ denom i := by
          nlinarith [sq_nonneg ((nrm (prv i)).1 + (nrm i).1), sq_nonneg ((nrm (prv i)).2 + (nrm i).2)]
        rcases lt_or_eq_of_le hnonneg with hlt | heq
        · exact hlt
        · exfalso
          have hn1 : (nrm (prv i)).1 + (nrm i).1 = 0 := by
            nlinarith [sq_nonneg ((nrm (prv i)).1 + (nrm i).1), sq_nonneg ((nrm (prv i)).2 + (nrm i).2)]
          have hn2 : (nrm (prv i)).2 + (nrm i).2 = 0 := by
            nlinarith [sq_nonneg ((nrm (prv i)).1 + (nrm i).1), sq_nonneg ((nrm (prv i)).2 + (nrm i).2)]
          have hu_opp : u i = -u (prv i) := by
            dsimp only [nrm] at hn1 hn2
            ext
            · change (u i).1 = -(u (prv i)).1; linarith
            · change (u i).2 = -(u (prv i)).2; linarith
          let s : ℝ := min (L (prv i)) (L i) / 2
          have hs_pos : 0 < s := div_pos (lt_min (hL_pos (prv i)) (hL_pos i)) (by norm_num)
          have hs_le1 : s ≤ L (prv i) := by
            dsimp only [s]; linarith [min_le_left (L (prv i)) (L i), hL_pos (prv i)]
          have hs_le2 : s ≤ L i := by
            dsimp only [s]; linarith [min_le_right (L (prv i)) (L i), hL_pos i]
          let p : ℝ × ℝ := q i + s • u i
          have hp_seg2 : p ∈ segment ℝ (q i) (q (nxt i)) := by
            refine ⟨1 - s / L i, s / L i,
              sub_nonneg.mpr ((div_le_one (hL_pos i)).mpr hs_le2),
              div_nonneg (le_of_lt hs_pos) (le_of_lt (hL_pos i)), by ring, ?_⟩
            rw [hq_step i]
            have hne : L i ≠ 0 := ne_of_gt (hL_pos i)
            dsimp only [p]; ext <;> { simp; field_simp [hne]; ring }
          have hp_seg1 : p ∈ segment ℝ (q (prv i)) (q i) := by
            refine ⟨s / L (prv i), 1 - s / L (prv i),
              div_nonneg (le_of_lt hs_pos) (le_of_lt (hL_pos (prv i))),
              sub_nonneg.mpr ((div_le_one (hL_pos (prv i))).mpr hs_le1), by ring, ?_⟩
            have hqp : q i = q (prv i) + (L (prv i)) • u (prv i) := by
              simpa [hNxtPrv i] using hq_step (prv i)
            have hne : L (prv i) ≠ 0 := ne_of_gt (hL_pos (prv i))
            dsimp only [p]
            rw [hu_opp, hqp]
            ext <;> { simp; field_simp [hne]; ring }
          let j := prv i
          have hj1 : (j.val + 1) % Q.length = i.val := congrArg Fin.val (hNxtPrv i)
          have hj2 : (j.val + 2) % Q.length = (nxt i).val := by
            rw [show j.val + 2 = j.val + 1 + 1 by omega, ← Nat.mod_add_mod, hj1]
          have hp_inter : p ∈ segment ℝ (Q[j.val]'j.isLt)
                (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos)) ∩
              segment ℝ (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos))
                (Q[(j.val + 2) % Q.length]'(Nat.mod_lt _ hnQ_pos)) := by
            refine ⟨?_, ?_⟩
            · rw [hGetEq Q _ i.isLt hj1]; exact hp_seg1
            · rw [hGetEq Q _ i.isLt hj1, hGetEq Q _ (nxt i).isLt hj2]; exact hp_seg2
          have hp_eq : p = q i := by
            have := Set.mem_singleton_iff.mp (hSimpQ.2.2.1 j hp_inter)
            rw [this]; dsimp only [q]; exact hGetEq Q _ i.isLt hj1
          have hsu0 : s • u i = 0 := by
            dsimp only [p] at hp_eq
            simpa using congrArg (fun z : ℝ × ℝ => z - q i) hp_eq
          rcases smul_eq_zero.mp hsu0 with hs0 | hu0
          · linarith
          · have := hu_unit i; rw [hu0] at this; dsimp only [dot2D] at this; norm_num at this
      let b : Fin Q.length → ℝ × ℝ := fun i => (denom i)⁻¹ • (nrm (prv i) + nrm i)
      have hbn_prv : ∀ i : Fin Q.length, dot2D (b i) (nrm (prv i)) = 1 := by
        intro i
        have h1 := hn_unit (prv i)
        have hnum : dot2D (nrm (prv i) + nrm i) (nrm (prv i)) = denom i := by
          dsimp only [denom, dot2D, Prod.fst_add, Prod.snd_add] at h1 ⊢
          linarith
        have hlin : dot2D (b i) (nrm (prv i)) =
            (denom i)⁻¹ * dot2D (nrm (prv i) + nrm i) (nrm (prv i)) := by
          dsimp only [b, dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin, hnum, inv_mul_cancel₀ (ne_of_gt (hDenom_pos i))]
      have hbn_cur : ∀ i : Fin Q.length, dot2D (b i) (nrm i) = 1 := by
        intro i
        have h2 := hn_unit i
        have hnum : dot2D (nrm (prv i) + nrm i) (nrm i) = denom i := by
          dsimp only [denom, dot2D, Prod.fst_add, Prod.snd_add] at h2 ⊢
          linarith
        have hlin : dot2D (b i) (nrm i) =
            (denom i)⁻¹ * dot2D (nrm (prv i) + nrm i) (nrm i) := by
          dsimp only [b, dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin, hnum, inv_mul_cancel₀ (ne_of_gt (hDenom_pos i))]
      have hbn_nxt : ∀ i : Fin Q.length, dot2D (b (nxt i)) (nrm i) = 1 := by
        intro i; simpa [hPrvNxt i] using hbn_prv (nxt i)
      refine ⟨nxt, prv, q, L, u, nrm, b,
        fun _ => rfl, hPrvNxt, hNxtPrv, hNxtNe, fun _ => rfl,
        hL_pos, hq_step, hu_unit, hn_unit, hun_orth, hdet_u_eq_dot_n, horth_decomp,
        hbn_prv, hbn_cur, hbn_nxt,
        fun i => (hdet_u_eq_dot_n i (b i)).trans (hbn_cur i),
        fun i => (hdet_u_eq_dot_n i (b (nxt i))).trans (hbn_nxt i)⟩

    let rotPerm : Equiv.Perm (Fin Q.length) := {
      toFun := nxt, invFun := prv, left_inv := hPrvNxt, right_inv := hNxtPrv
    }
    have hEdgeQ_seg : ∀ i : Fin Q.length, segment ℝ (q i) (q (nxt i)) ⊆ polyEdgeSet2D Q := by
      intro i p hp
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      convert hp using 2
      · exact (hq_def i).symm
      · rw [hq_def (nxt i)]; congr 1; exact (hNxtVal i).symm

    obtain ⟨d_na, r_st, B_max, τ,
        hd_na_pos, hd_na_sep, hr_st_pos, hr_st_sep,
        hBmax_pos, hB_le, hτ_pos, hτ_rim, hτ_dna, hτ_rst,
        hτ_tang, hτ_det_nxt, hτ_det_cur⟩ :
        ∃ (d_na r_st B_max τ : ℝ),
          0 < d_na ∧
          (∀ i j : Fin Q.length,
            i.val ≠ j.val → (i.val + 1) % Q.length ≠ j.val → (j.val + 1) % Q.length ≠ i.val →
            ∀ x ∈ segment ℝ (q i) (q (nxt i)), ∀ y ∈ segment ℝ (q j) (q (nxt j)),
              d_na ≤ ‖mkCubePt x 0 - mkCubePt y 0‖) ∧
          0 < r_st ∧
          (∀ i : Fin Q.length, ∀ α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
            ∀ j : Fin Q.length, j ≠ i → ∀ y ∈ segment ℝ (q j) (q (nxt j)),
              r_st ≤ ‖mkCubePt ((1 - α) • q i + α • q (nxt i)) 0 - mkCubePt y 0‖) ∧
          0 < B_max ∧
          (∀ i : Fin Q.length, ‖mkCubePt (b i) 0‖ ≤ B_max - 1) ∧
          0 < τ ∧
          τ * B_max ≤ r_rim / 2 ∧
          τ * B_max ≤ d_na / 4 ∧
          τ ≤ r_st / 2 ∧
          (∀ i : Fin Q.length,
            τ * (|dot2D (b i) (u i)| + |dot2D (b (nxt i)) (u i)|) < L i / 8) ∧
          (∀ i : Fin Q.length, τ * |det2D (b (nxt i)) (b i)| < L i / 4) ∧
          (∀ i : Fin Q.length, τ * |det2D (b i) (b (nxt i))| < L i / 4) := by
      have hSegEqQ : ∀ i : Fin Q.length,
          segment ℝ (q i) (q (nxt i)) =
            segment ℝ (Q[i.val]'i.isLt) (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos)) := by
        intro i
        rw [hq_def i, hq_def (nxt i), hGetEq Q _ _ (hNxtVal i)]
      have hNonAdjSep : ∃ d_na : ℝ, 0 < d_na ∧
          ∀ i j : Fin Q.length,
            i.val ≠ j.val → (i.val + 1) % Q.length ≠ j.val → (j.val + 1) % Q.length ≠ i.val →
            ∀ x ∈ segment ℝ (q i) (q (nxt i)), ∀ y ∈ segment ℝ (q j) (q (nxt j)),
              d_na ≤ ‖mkCubePt x 0 - mkCubePt y 0‖ := by
        let S_na : Finset (Fin Q.length × Fin Q.length) :=
          Finset.univ.filter (fun p =>
            p.1.val ≠ p.2.val ∧ (p.1.val + 1) % Q.length ≠ p.2.val ∧
            (p.2.val + 1) % Q.length ≠ p.1.val)
        have hPairSep : ∀ p ∈ S_na, ∃ d : ℝ, 0 < d ∧
            ∀ x ∈ segment ℝ (q p.1) (q (nxt p.1)), ∀ y ∈ segment ℝ (q p.2) (q (nxt p.2)),
              d ≤ ‖mkCubePt x 0 - mkCubePt y 0‖ := by
          intro p hp
          obtain ⟨_, hne, h12, h21⟩ := Finset.mem_filter.mp hp
          have hDisj : Disjoint (segment ℝ (q p.1) (q (nxt p.1))) (segment ℝ (q p.2) (q (nxt p.2))) := by
            rw [hSegEqQ p.1, hSegEqQ p.2]
            exact hSimpQ.2.2.2 p.1 p.2 hne h12 h21
          let fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => ‖mkCubePt z.1 0 - mkCubePt z.2 0‖
          have hCont : Continuous fn :=
            continuous_norm.comp ((hContMk0.comp continuous_fst).sub (hContMk0.comp continuous_snd))
          have hNeProd : (segment ℝ (q p.1) (q (nxt p.1)) ×ˢ segment ℝ (q p.2) (q (nxt p.2))).Nonempty :=
            ⟨(q p.1, q p.2), left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
          obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ :=
            ((hCompSeg _ _).prod (hCompSeg _ _)).exists_isMinOn hNeProd hCont.continuousOn
          have hMin' := isMinOn_iff.mp hMin
          have hd_pos : 0 < fn (x₀, y₀) := by
            rcases lt_or_eq_of_le (norm_nonneg (mkCubePt x₀ 0 - mkCubePt y₀ 0)) with hlt | heq
            · exact hlt
            · exfalso
              have hx₀' : x₀ ∈ segment ℝ (q p.1) (q (nxt p.1)) := hx₀
              have hy₀' : y₀ ∈ segment ℝ (q p.2) (q (nxt p.2)) := hy₀
              have hxy : x₀ = y₀ := hMk_inj (sub_eq_zero.mp (norm_eq_zero.mp heq.symm))
              rw [← hxy] at hy₀'
              exact Set.disjoint_left.mp hDisj hx₀' hy₀'
          exact ⟨fn (x₀, y₀), hd_pos, fun x hx y hy => hMin' (x, y) ⟨hx, hy⟩⟩
        by_cases hSne : S_na.Nonempty
        · let d_fn : Fin Q.length × Fin Q.length → ℝ :=
            fun p => if hp : p ∈ S_na then Classical.choose (hPairSep p hp) else 1
          let d_na : ℝ := S_na.inf' hSne d_fn
          have hd_pos : 0 < d_na := (Finset.lt_inf'_iff hSne).mpr fun p hp => by
            dsimp only [d_fn]; simp only [hp, ↓reduceDIte]; exact (Classical.choose_spec (hPairSep p hp)).1
          refine ⟨d_na, hd_pos, ?_⟩
          intro i j hne h12 h21 x hx y hy
          have hp : (i, j) ∈ S_na := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h12, h21⟩
          have hle1 : d_na ≤ d_fn (i, j) := Finset.inf'_le d_fn hp
          have hle2 : d_fn (i, j) ≤ ‖mkCubePt x 0 - mkCubePt y 0‖ := by
            dsimp only [d_fn]; simp only [hp, ↓reduceDIte]
            exact (Classical.choose_spec (hPairSep (i, j) hp)).2 x hx y hy
          exact le_trans hle1 hle2
        · refine ⟨1, by norm_num, ?_⟩
          intro i j hne h12 h21
          exfalso
          exact hSne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h12, h21⟩⟩
      obtain ⟨d_na, hd_na_pos, hd_na_sep⟩ := hNonAdjSep
      have hStripSep : ∃ r_st : ℝ, 0 < r_st ∧
          ∀ i : Fin Q.length, ∀ α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
            ∀ j : Fin Q.length, j ≠ i → ∀ y ∈ segment ℝ (q j) (q (nxt j)),
              r_st ≤ ‖mkCubePt ((1 - α) • q i + α • q (nxt i)) 0 - mkCubePt y 0‖ := by
        have hPerEdge : ∀ i : Fin Q.length, ∃ r : ℝ, 0 < r ∧
            ∀ α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∀ j : Fin Q.length, j ≠ i →
              ∀ y ∈ segment ℝ (q j) (q (nxt j)),
                r ≤ ‖mkCubePt ((1 - α) • q i + α • q (nxt i)) 0 - mkCubePt y 0‖ := by
          intro i
          let E_mid : Set (ℝ × ℝ) :=
            (fun α : ℝ => (1 - α) • q i + α • q (nxt i)) '' Set.Icc (1 / 4 : ℝ) (3 / 4)
          let O_oth : Set (ℝ × ℝ) :=
            ⋃ j ∈ (Finset.univ.erase i : Finset (Fin Q.length)), segment ℝ (q j) (q (nxt j))
          have hCompEmid : IsCompact E_mid :=
            isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
          have hNeEmid : E_mid.Nonempty :=
            ⟨_, Set.mem_image_of_mem _ ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1 / 2), by norm_num⟩⟩
          have hCompOoth : IsCompact O_oth :=
            (Finset.univ.erase i).isCompact_biUnion fun j _ => hCompSeg _ _
          have hNeOoth : O_oth.Nonempty :=
            ⟨q (nxt i), Set.mem_iUnion₂.mpr ⟨nxt i,
              Finset.mem_erase.mpr ⟨hNxtNe i, Finset.mem_univ _⟩, left_mem_segment ℝ _ _⟩⟩
          have hDisjEO : Disjoint E_mid O_oth := by
            rw [Set.disjoint_left]
            rintro x ⟨α, ⟨hα1, hα2⟩, rfl⟩ hxO
            obtain ⟨j, hj_er, hxj⟩ := Set.mem_iUnion₂.mp hxO
            have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
            let pt := (1 - α) • q i + α • q (nxt i)
            have hpt_seg : pt ∈ segment ℝ (q i) (q (nxt i)) :=
              ⟨1 - α, α, by linarith, by linarith, by ring, rfl⟩
            have hpt_ne_i : pt ≠ q i := by
              intro heq
              have hsub : pt - q i = (α * L i) • u i := by
                dsimp only [pt]; rw [hq_step i]; ext <;> { simp; ring }
              rw [heq, sub_self] at hsub
              rcases smul_eq_zero.mp hsub.symm with h0 | hu0
              · nlinarith [hL_pos i]
              · have := hu_unit i; rw [hu0] at this; dsimp only [dot2D] at this; norm_num at this
            have hpt_ne_nxt : pt ≠ q (nxt i) := by
              intro heq
              have hsub : q (nxt i) - pt = ((1 - α) * L i) • u i := by
                dsimp only [pt]; rw [hq_step i]; ext <;> { simp; ring }
              rw [heq, sub_self] at hsub
              rcases smul_eq_zero.mp hsub.symm with h0 | hu0
              · nlinarith [hL_pos i]
              · have := hu_unit i; rw [hu0] at this; dsimp only [dot2D] at this; norm_num at this
            by_cases hj_nxt : (i.val + 1) % Q.length = j.val
            · have hj_eq : j = nxt i := Fin.ext ((hNxtVal i).trans hj_nxt).symm
              rw [hj_eq] at hxj
              have hi2 : (i.val + 2) % Q.length = (nxt (nxt i)).val := by
                rw [hNxtVal (nxt i), hNxtVal i, show i.val + 2 = i.val + 1 + 1 by omega, Nat.mod_add_mod]
              have hmem : pt ∈ segment ℝ (Q[i.val]'i.isLt)
                    (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos)) ∩
                  segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos))
                    (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hnQ_pos)) := by
                refine ⟨by rwa [← hSegEqQ i], ?_⟩
                rw [hSegEqQ (nxt i)] at hxj
                rwa [hGetEq Q _ _ (hNxtVal i).symm,
                  hGetEq Q _ _ (hi2.trans (hNxtVal (nxt i)))]
              have hEq := Set.mem_singleton_iff.mp (hSimpQ.2.2.1 i hmem)
              exact hpt_ne_nxt (hEq.trans ((hGetEq Q _ (nxt i).isLt (hNxtVal i).symm).trans (hq_def (nxt i)).symm))
            · by_cases hi_nxt : (j.val + 1) % Q.length = i.val
              · have hj2 : (j.val + 2) % Q.length = (nxt i).val := by
                  rw [hNxtVal i, ← hi_nxt, show j.val + 2 = j.val + 1 + 1 by omega, Nat.mod_add_mod]
                have hmem : pt ∈ segment ℝ (Q[j.val]'j.isLt)
                      (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos)) ∩
                    segment ℝ (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos))
                      (Q[(j.val + 2) % Q.length]'(Nat.mod_lt _ hnQ_pos)) := by
                  refine ⟨by rwa [← hSegEqQ j], ?_⟩
                  rw [hSegEqQ i] at hpt_seg
                  rwa [hGetEq Q _ i.isLt hi_nxt, hGetEq Q _ _ (hj2.trans (hNxtVal i))]
                have hEq := Set.mem_singleton_iff.mp (hSimpQ.2.2.1 j hmem)
                exact hpt_ne_i (hEq.trans ((hGetEq Q _ i.isLt hi_nxt).trans (hq_def i).symm))
              · rw [hSegEqQ i] at hpt_seg
                rw [hSegEqQ j] at hxj
                exact Set.disjoint_left.mp
                  (hSimpQ.2.2.2 i j (fun h => hji (Fin.ext h).symm) hj_nxt hi_nxt) hpt_seg hxj
          let fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => ‖mkCubePt z.1 0 - mkCubePt z.2 0‖
          have hCont : Continuous fn :=
            continuous_norm.comp ((hContMk0.comp continuous_fst).sub (hContMk0.comp continuous_snd))
          obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ :=
            (hCompEmid.prod hCompOoth).exists_isMinOn (hNeEmid.prod hNeOoth) hCont.continuousOn
          have hMin' := isMinOn_iff.mp hMin
          have hr_pos : 0 < fn (x₀, y₀) := by
            rcases lt_or_eq_of_le (norm_nonneg (mkCubePt x₀ 0 - mkCubePt y₀ 0)) with hlt | heq
            · exact hlt
            · exfalso
              have hx₀' : x₀ ∈ E_mid := hx₀
              have hy₀' : y₀ ∈ O_oth := hy₀
              have hxy : x₀ = y₀ := hMk_inj (sub_eq_zero.mp (norm_eq_zero.mp heq.symm))
              rw [← hxy] at hy₀'
              exact Set.disjoint_left.mp hDisjEO hx₀' hy₀'
          refine ⟨fn (x₀, y₀), hr_pos, ?_⟩
          intro α hα j hji y hy
          exact hMin' (_, y) ⟨Set.mem_image_of_mem _ hα,
            Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hy⟩⟩
        let r_fn : Fin Q.length → ℝ := fun i => Classical.choose (hPerEdge i)
        have hi0_ne : (Finset.univ : Finset (Fin Q.length)).Nonempty := ⟨⟨0, hnQ_pos⟩, Finset.mem_univ _⟩
        let r_st : ℝ := Finset.univ.inf' hi0_ne r_fn
        have hr_st_pos : 0 < r_st :=
          (Finset.lt_inf'_iff hi0_ne).mpr fun i _ => (Classical.choose_spec (hPerEdge i)).1
        refine ⟨r_st, hr_st_pos, ?_⟩
        intro i α hα j hji y hy
        exact le_trans (Finset.inf'_le r_fn (Finset.mem_univ i))
          ((Classical.choose_spec (hPerEdge i)).2 α hα j hji y hy)
      obtain ⟨r_st, hr_st_pos, hr_st_sep⟩ := hStripSep
      let B_max : ℝ := 1 + ∑ i : Fin Q.length, ‖mkCubePt (b i) 0‖
      have hSum_nonneg : 0 ≤ ∑ i : Fin Q.length, ‖mkCubePt (b i) 0‖ :=
        Finset.sum_nonneg fun i _ => norm_nonneg _
      have hBmax_pos : 0 < B_max := by dsimp only [B_max]; linarith
      have hB_le : ∀ i : Fin Q.length, ‖mkCubePt (b i) 0‖ ≤ B_max - 1 := by
        intro i
        have hle := Finset.single_le_sum (fun j _ => norm_nonneg (mkCubePt (b j) 0)) (Finset.mem_univ i)
        dsimp only [B_max]; linarith
      let τ_loc : Fin Q.length → ℝ := fun i =>
        min (L i / (8 * (1 + |dot2D (b i) (u i)| + |dot2D (b (nxt i)) (u i)|)))
            (L i / (4 * (1 + |det2D (b i) (b (nxt i))| + |det2D (b (nxt i)) (b i)|)))
      have hτ_loc_pos : ∀ i : Fin Q.length, 0 < τ_loc i := by
        intro i
        dsimp only [τ_loc]
        refine lt_min (div_pos (hL_pos i) ?_) (div_pos (hL_pos i) ?_)
        · linarith [abs_nonneg (dot2D (b i) (u i)), abs_nonneg (dot2D (b (nxt i)) (u i))]
        · linarith [abs_nonneg (det2D (b i) (b (nxt i))), abs_nonneg (det2D (b (nxt i)) (b i))]
      have hi0_ne : (Finset.univ : Finset (Fin Q.length)).Nonempty := ⟨⟨0, hnQ_pos⟩, Finset.mem_univ _⟩
      let τ : ℝ :=
        min (min (r_rim / (2 * B_max)) (d_na / (4 * B_max)))
            (min (r_st / 2) (Finset.univ.inf' hi0_ne τ_loc))
      have hτ_pos : 0 < τ := lt_min
        (lt_min (div_pos hr_rim (by linarith)) (div_pos hd_na_pos (by linarith)))
        (lt_min (by linarith) ((Finset.lt_inf'_iff hi0_ne).mpr fun i _ => hτ_loc_pos i))
      have hτ_rim : τ * B_max ≤ r_rim / 2 := by
        have hle : τ ≤ r_rim / (2 * B_max) := le_trans (min_le_left _ _) (min_le_left _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hBmax_pos)
        have hsim : r_rim / (2 * B_max) * B_max = r_rim / 2 := by field_simp [ne_of_gt hBmax_pos]
        linarith
      have hτ_dna : τ * B_max ≤ d_na / 4 := by
        have hle : τ ≤ d_na / (4 * B_max) := le_trans (min_le_left _ _) (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hBmax_pos)
        have hsim : d_na / (4 * B_max) * B_max = d_na / 4 := by field_simp [ne_of_gt hBmax_pos]
        linarith
      have hτ_rst : τ ≤ r_st / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hτ_le_loc : ∀ i : Fin Q.length, τ ≤ τ_loc i := fun i =>
        le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (Finset.inf'_le τ_loc (Finset.mem_univ i))
      have hτ_tang : ∀ i : Fin Q.length,
          τ * (|dot2D (b i) (u i)| + |dot2D (b (nxt i)) (u i)|) < L i / 8 := by
        intro i
        let D_t := 8 * (1 + |dot2D (b i) (u i)| + |dot2D (b (nxt i)) (u i)|)
        have hDt_pos : 0 < D_t := by
          dsimp only [D_t]; linarith [abs_nonneg (dot2D (b i) (u i)), abs_nonneg (dot2D (b (nxt i)) (u i))]
        have hle : τ ≤ L i / D_t := le_trans (hτ_le_loc i) (min_le_left _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hDt_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hDt_pos)] at hmul
        dsimp only [D_t] at hmul
        nlinarith [hτ_pos]
      have hτ_det_nxt : ∀ i : Fin Q.length, τ * |det2D (b (nxt i)) (b i)| < L i / 4 := by
        intro i
        let D_d := 4 * (1 + |det2D (b i) (b (nxt i))| + |det2D (b (nxt i)) (b i)|)
        have hDd_pos : 0 < D_d := by
          dsimp only [D_d]; linarith [abs_nonneg (det2D (b i) (b (nxt i))), abs_nonneg (det2D (b (nxt i)) (b i))]
        have hle : τ ≤ L i / D_d := le_trans (hτ_le_loc i) (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hDd_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hDd_pos)] at hmul
        dsimp only [D_d] at hmul
        nlinarith [hτ_pos, abs_nonneg (det2D (b i) (b (nxt i)))]
      have hτ_det_cur : ∀ i : Fin Q.length, τ * |det2D (b i) (b (nxt i))| < L i / 4 := by
        intro i
        let D_d := 4 * (1 + |det2D (b i) (b (nxt i))| + |det2D (b (nxt i)) (b i)|)
        have hDd_pos : 0 < D_d := by
          dsimp only [D_d]; linarith [abs_nonneg (det2D (b i) (b (nxt i))), abs_nonneg (det2D (b (nxt i)) (b i))]
        have hle : τ ≤ L i / D_d := le_trans (hτ_le_loc i) (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hDd_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hDd_pos)] at hmul
        dsimp only [D_d] at hmul
        nlinarith [hτ_pos, abs_nonneg (det2D (b (nxt i)) (b i))]
      exact ⟨d_na, r_st, B_max, τ, hd_na_pos, hd_na_sep, hr_st_pos, hr_st_sep,
        hBmax_pos, hB_le, hτ_pos, hτ_rim, hτ_dna, hτ_rst, hτ_tang, hτ_det_nxt, hτ_det_cur⟩

    let q' : Fin Q.length → ℝ × ℝ := fun i => q i + τ • b i
    let C₂_rim : List (ℝ × ℝ) := List.ofFn q'
    have hLenRim : C₂_rim.length = Q.length := List.length_ofFn
    have hModRim : ∀ m : ℕ, m % C₂_rim.length = m % Q.length :=
      fun m => congrArg (fun L => m % L) hLenRim
    let T1 : Fin Q.length → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun i => (q i, q' i, q' (nxt i))
    let T2 : Fin Q.length → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun i => (q i, q' (nxt i), q (nxt i))
    let collarTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      List.ofFn (fun k : Fin (2 * Q.length) =>
        if k.val % 2 = 0 then T1 ⟨k.val / 2, by omega⟩ else T2 ⟨k.val / 2, by omega⟩)
    have hMemCollar : ∀ T, T ∈ collarTris ↔ ∃ i : Fin Q.length, T = T1 i ∨ T = T2 i := by
      intro T
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨⟨k.val / 2, by omega⟩, ?_⟩
        by_cases hk : k.val % 2 = 0 <;> simp [hk]
      · rintro ⟨i, rfl | rfl⟩
        · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
          simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
        · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
          have hmod : (2 * i.val + 1) % 2 = 1 := by omega
          have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
          simp [hmod, hdiv]

    let L' : Fin Q.length → ℝ := fun i => L i + τ * (dot2D (b (nxt i)) (u i) - dot2D (b i) (u i))
    have hL'_gt : ∀ i : Fin Q.length, (3 / 4 : ℝ) * L i < L' i := by
      intro i
      have ht := hτ_tang i
      have habs1 := neg_abs_le (dot2D (b (nxt i)) (u i))
      have habs2 := le_abs_self (dot2D (b i) (u i))
      dsimp only [L']
      nlinarith [hτ_pos, hL_pos i]
    have hL'_pos : ∀ i : Fin Q.length, 0 < L' i :=
      fun i => lt_trans (by linarith [hL_pos i]) (hL'_gt i)
    have hq'_step : ∀ i : Fin Q.length, q' (nxt i) - q' i = (L' i) • u i := by
      intro i
      have hdiff : q' (nxt i) - q' i = (L i) • u i + τ • (b (nxt i) - b i) := by
        dsimp only [q']; rw [hq_step i]; ext <;> { simp; ring }
      have hdot_n : dot2D (q' (nxt i) - q' i) (nrm i) = 0 := by
        rw [hdiff]
        have hlin : dot2D ((L i) • u i + τ • (b (nxt i) - b i)) (nrm i) =
            L i * dot2D (u i) (nrm i) + τ * (dot2D (b (nxt i)) (nrm i) - dot2D (b i) (nrm i)) := by
          dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
        rw [hlin, hun_orth i, hbn_nxt i, hbn_cur i]; ring
      have hdot_u : dot2D (q' (nxt i) - q' i) (u i) = L' i := by
        rw [hdiff]
        have hlin : dot2D ((L i) • u i + τ • (b (nxt i) - b i)) (u i) =
            L i * dot2D (u i) (u i) + τ * (dot2D (b (nxt i)) (u i) - dot2D (b i) (u i)) := by
          dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
        rw [hlin, hu_unit i]; dsimp only [L']; ring
      rw [← horth_decomp i (q' (nxt i) - q' i), hdot_u, hdot_n, zero_smul, add_zero]
    have hDetT1 : ∀ i : Fin Q.length, det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) =
        τ * L' i := by
      intro i
      have h1 : (T1 i).2.1 - (T1 i).1 = τ • b i := by dsimp only [T1, q']; abel
      have h2 : (T1 i).2.2 - (T1 i).1 = τ • b i + (L' i) • u i := by
        have hs := hq'_step i
        dsimp only [T1]
        calc q' (nxt i) - q i = (q' i - q i) + (q' (nxt i) - q' i) := by abel
          _ = τ • b i + (L' i) • u i := by rw [hs]; dsimp only [q']; abel
      rw [h1, h2]
      have hdet_eq : det2D (τ • b i) (τ • b i + (L' i) • u i) = τ * L' i * det2D (b i) (u i) := by
        dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
      rw [hdet_eq, hdet_bu_cur i, mul_one]
    have hDetT2 : ∀ i : Fin Q.length, det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) =
        τ * L i := by
      intro i
      have h1 : (T2 i).2.1 - (T2 i).1 = (L i) • u i + τ • b (nxt i) := by
        dsimp only [T2, q']; rw [hq_step i]; abel
      have h2 : (T2 i).2.2 - (T2 i).1 = (L i) • u i := by
        dsimp only [T2]; rw [hq_step i]; abel
      rw [h1, h2]
      have hdet_eq : det2D ((L i) • u i + τ • b (nxt i)) ((L i) • u i) =
          τ * L i * det2D (b (nxt i)) (u i) := by
        dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
      rw [hdet_eq, hdet_bu_nxt i, mul_one]
    have hDetCollar : ∀ T ∈ collarTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
      intro T hT
      rcases (hMemCollar T).mp hT with ⟨i, rfl | rfl⟩
      · rw [hDetT1 i]; exact mul_pos hτ_pos (hL'_pos i)
      · rw [hDetT2 i]; exact mul_pos hτ_pos (hL_pos i)

    let Trap : Fin Q.length → Set (ℝ × ℝ) := fun i => triHull2D (T1 i) ∪ triHull2D (T2 i)
    have hSegQ_in_Trap : ∀ i : Fin Q.length, segment ℝ (q i) (q (nxt i)) ⊆ Trap i := by
      rintro i p ⟨a, c, ha, hc, hac, rfl⟩
      exact Or.inr ((convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by dsimp only [T2]; simp))
        (subset_convexHull ℝ _ (by dsimp only [T2]; simp)) ha hc hac)
    have hSegRim_in_Trap : ∀ i : Fin Q.length, segment ℝ (q' i) (q' (nxt i)) ⊆ Trap i := by
      rintro i p ⟨a, c, ha, hc, hac, rfl⟩
      exact Or.inl ((convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by dsimp only [T1]; simp))
        (subset_convexHull ℝ _ (by dsimp only [T1]; simp)) ha hc hac)
    have hSegMiterR_in_Trap : ∀ i : Fin Q.length, segment ℝ (q (nxt i)) (q' (nxt i)) ⊆ Trap i := by
      rintro i p ⟨a, c, ha, hc, hac, rfl⟩
      exact Or.inr ((convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by dsimp only [T2]; simp))
        (subset_convexHull ℝ _ (by dsimp only [T2]; simp)) ha hc hac)
    have hSegMiterL_in_Trap : ∀ i : Fin Q.length, segment ℝ (q i) (q' i) ⊆ Trap i := by
      rintro i p ⟨a, c, ha, hc, hac, rfl⟩
      exact Or.inl ((convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by dsimp only [T1]; simp))
        (subset_convexHull ℝ _ (by dsimp only [T1]; simp)) ha hc hac)

    have hTrapProj : ∀ (i : Fin Q.length) (p : ℝ × ℝ), p ∈ Trap i →
        (∃ q₂ ∈ segment ℝ (q i) (q (nxt i)), ‖mkCubePt p 0 - mkCubePt q₂ 0‖ < τ * B_max) ∧
        0 ≤ dot2D (p - q i) (nrm i) ∧
        dot2D (p - q i) (nrm i) ≤ τ ∧
        (dot2D (p - q i) (nrm i) = 0 ↔ p ∈ segment ℝ (q i) (q (nxt i))) := by
      intro i p hp
      have hD1 : 0 < det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) := by
        rw [hDetT1 i]; exact mul_pos hτ_pos (hL'_pos i)
      have hD2 : 0 < det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
        rw [hDetT2 i]; exact mul_pos hτ_pos (hL_pos i)
      have hSegZero : ∀ z ∈ segment ℝ (q i) (q (nxt i)), dot2D (z - q i) (nrm i) = 0 := by
        rintro z ⟨a, c, _, _, hac, rfl⟩
        rw [hq_step i]
        have heq : (a • q i + c • (q i + (L i) • u i)) - q i =
            (a + c - 1) • q i + (c * L i) • u i := by ext <;> { simp; ring }
        rw [heq, show a + c - 1 = 0 by linarith, zero_smul, zero_add]
        have hlin : dot2D ((c * L i) • u i) (nrm i) = c * L i * dot2D (u i) (nrm i) := by
          dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin, hun_orth i, mul_zero]
      rcases hp with hp1 | hp2
      · obtain ⟨a, β, c, ha, hβ, hc, hsum, rfl⟩ := ((hTriBary (T1 i) hD1 p).1).mp hp1
        let q₂ : ℝ × ℝ := (a + β) • q i + c • q (nxt i)
        have hq₂_seg : q₂ ∈ segment ℝ (q i) (q (nxt i)) :=
          ⟨a + β, c, by linarith, hc, by linarith, rfl⟩
        have hdiff : (a • (T1 i).1 + β • (T1 i).2.1 + c • (T1 i).2.2) - q₂ =
            (β * τ) • b i + (c * τ) • b (nxt i) := by
          dsimp only [T1, q', q₂]; ext <;> { simp; ring }
        have hnorm_strict :
            ‖mkCubePt (a • (T1 i).1 + β • (T1 i).2.1 + c • (T1 i).2.2) 0 - mkCubePt q₂ 0‖ <
            τ * B_max := by
          rw [← hMk_sub, hdiff, hMk_linear]
          have htri : ‖(β * τ) • mkCubePt (b i) 0 + (c * τ) • mkCubePt (b (nxt i)) 0‖ ≤
              (β * τ) * ‖mkCubePt (b i) 0‖ + (c * τ) * ‖mkCubePt (b (nxt i)) 0‖ := by
            calc ‖(β * τ) • mkCubePt (b i) 0 + (c * τ) • mkCubePt (b (nxt i)) 0‖
                ≤ ‖(β * τ) • mkCubePt (b i) 0‖ + ‖(c * τ) • mkCubePt (b (nxt i)) 0‖ := norm_add_le _ _
              _ = (β * τ) * ‖mkCubePt (b i) 0‖ + (c * τ) * ‖mkCubePt (b (nxt i)) 0‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hβ (le_of_lt hτ_pos)),
                    Real.norm_of_nonneg (mul_nonneg hc (le_of_lt hτ_pos))]
          have hle1 : (β * τ) * ‖mkCubePt (b i) 0‖ ≤ (β * τ) * (B_max - 1) :=
            mul_le_mul_of_nonneg_left (hB_le i) (mul_nonneg hβ (le_of_lt hτ_pos))
          have hle2 : (c * τ) * ‖mkCubePt (b (nxt i)) 0‖ ≤ (c * τ) * (B_max - 1) :=
            mul_le_mul_of_nonneg_left (hB_le (nxt i)) (mul_nonneg hc (le_of_lt hτ_pos))
          rcases eq_or_lt_of_le (add_nonneg hβ hc) with hbc0 | hbc_pos
          · have hb0 : β = 0 := by linarith
            have hc0 : c = 0 := by linarith
            rw [hb0, hc0]; simp; exact mul_pos hτ_pos hBmax_pos
          · have hbc_le1 : β + c ≤ 1 := by linarith
            have hbcB : (β + c) * (τ * B_max) ≤ 1 * (τ * B_max) :=
              mul_le_mul_of_nonneg_right hbc_le1 (le_of_lt (mul_pos hτ_pos hBmax_pos))
            have hbcτ : 0 < (β + c) * τ := mul_pos hbc_pos hτ_pos
            linarith
        have hdot_eq : dot2D ((a • (T1 i).1 + β • (T1 i).2.1 + c • (T1 i).2.2) - q i) (nrm i) =
            (β + c) * τ := by
          have hsub2 : (a • (T1 i).1 + β • (T1 i).2.1 + c • (T1 i).2.2) - q i =
              (a + β + c - 1) • q i + (c * L i) • u i + (β * τ) • b i + (c * τ) • b (nxt i) := by
            dsimp only [T1, q']; rw [hq_step i]; ext <;> { simp; ring }
          rw [hsub2, show a + β + c - 1 = 0 by linarith, zero_smul, zero_add]
          have hlin : dot2D ((c * L i) • u i + (β * τ) • b i + (c * τ) • b (nxt i)) (nrm i) =
              c * L i * dot2D (u i) (nrm i) + β * τ * dot2D (b i) (nrm i) +
              c * τ * dot2D (b (nxt i)) (nrm i) := by
            dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          rw [hlin, hun_orth i, hbn_cur i, hbn_nxt i]; ring
        refine ⟨⟨q₂, hq₂_seg, hnorm_strict⟩, ?_, ?_, ?_⟩
        · rw [hdot_eq]; nlinarith [hτ_pos]
        · rw [hdot_eq]; nlinarith [hτ_pos]
        · constructor
          · intro h0
            rw [hdot_eq] at h0
            have hb0 : β = 0 := by nlinarith [hτ_pos]
            have hc0 : c = 0 := by nlinarith [hτ_pos]
            have ha1 : a = 1 := by linarith
            rw [ha1, hb0, hc0]; simpa [T1] using left_mem_segment ℝ (q i) (q (nxt i))
          · exact hSegZero _
      · obtain ⟨a, β, c, ha, hβ, hc, hsum, rfl⟩ := ((hTriBary (T2 i) hD2 p).1).mp hp2
        let q₂ : ℝ × ℝ := a • q i + (β + c) • q (nxt i)
        have hq₂_seg : q₂ ∈ segment ℝ (q i) (q (nxt i)) :=
          ⟨a, β + c, ha, by linarith, by linarith, rfl⟩
        have hdiff : (a • (T2 i).1 + β • (T2 i).2.1 + c • (T2 i).2.2) - q₂ =
            (β * τ) • b (nxt i) := by
          dsimp only [T2, q', q₂]; ext <;> { simp; ring }
        have hnorm_strict :
            ‖mkCubePt (a • (T2 i).1 + β • (T2 i).2.1 + c • (T2 i).2.2) 0 - mkCubePt q₂ 0‖ <
            τ * B_max := by
          rw [← hMk_sub, hdiff]
          have hsm : mkCubePt ((β * τ) • b (nxt i)) 0 = (β * τ) • mkCubePt (b (nxt i)) 0 := by
            ext k; fin_cases k <;> simp [mkCubePt, BraidClosure.mkR3]
          rw [hsm, norm_smul, Real.norm_of_nonneg (mul_nonneg hβ (le_of_lt hτ_pos))]
          have hle1 : (β * τ) * ‖mkCubePt (b (nxt i)) 0‖ ≤ (β * τ) * (B_max - 1) :=
            mul_le_mul_of_nonneg_left (hB_le (nxt i)) (mul_nonneg hβ (le_of_lt hτ_pos))
          rcases eq_or_lt_of_le hβ with rfl | hb_pos
          · simp; exact mul_pos hτ_pos hBmax_pos
          · have hb_le1 : β ≤ 1 := by linarith
            have hbB : β * (τ * B_max) ≤ 1 * (τ * B_max) :=
              mul_le_mul_of_nonneg_right hb_le1 (le_of_lt (mul_pos hτ_pos hBmax_pos))
            have hbτ : 0 < β * τ := mul_pos hb_pos hτ_pos
            linarith
        have hdot_eq : dot2D ((a • (T2 i).1 + β • (T2 i).2.1 + c • (T2 i).2.2) - q i) (nrm i) =
            β * τ := by
          have hsub2 : (a • (T2 i).1 + β • (T2 i).2.1 + c • (T2 i).2.2) - q i =
              (a + β + c - 1) • q i + ((β + c) * L i) • u i + (β * τ) • b (nxt i) := by
            dsimp only [T2, q']; rw [hq_step i]; ext <;> { simp; ring }
          rw [hsub2, show a + β + c - 1 = 0 by linarith, zero_smul, zero_add]
          have hlin : dot2D (((β + c) * L i) • u i + (β * τ) • b (nxt i)) (nrm i) =
              (β + c) * L i * dot2D (u i) (nrm i) + β * τ * dot2D (b (nxt i)) (nrm i) := by
            dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          rw [hlin, hun_orth i, hbn_nxt i]; ring
        refine ⟨⟨q₂, hq₂_seg, hnorm_strict⟩, ?_, ?_, ?_⟩
        · rw [hdot_eq]; exact mul_nonneg hβ (le_of_lt hτ_pos)
        · rw [hdot_eq]; nlinarith [hτ_pos]
        · constructor
          · intro h0
            rw [hdot_eq] at h0
            have hb0 : β = 0 := by nlinarith [hτ_pos]
            rw [hb0]; dsimp only [T2]; simp only [zero_smul, add_zero]
            exact ⟨a, c, ha, hc, by linarith, rfl⟩
          · exact hSegZero _

    have hTrapDisjNonAdj : ∀ i j : Fin Q.length,
        i.val ≠ j.val → (i.val + 1) % Q.length ≠ j.val → (j.val + 1) % Q.length ≠ i.val →
        Disjoint (Trap i) (Trap j) := by
      intro i j hne h12 h21
      rw [Set.disjoint_left]
      intro p hpi hpj
      obtain ⟨q_i, hq_i, hd_i⟩ := (hTrapProj i p hpi).1
      obtain ⟨q_j, hq_j, hd_j⟩ := (hTrapProj j p hpj).1
      have hge := hd_na_sep i j hne h12 h21 q_i hq_i q_j hq_j
      have htri : ‖mkCubePt q_i 0 - mkCubePt q_j 0‖ ≤
          ‖mkCubePt q_i 0 - mkCubePt p 0‖ + ‖mkCubePt p 0 - mkCubePt q_j 0‖ := by
        simpa using norm_add_le (mkCubePt q_i 0 - mkCubePt p 0) (mkCubePt p 0 - mkCubePt q_j 0)
      rw [norm_sub_rev (mkCubePt q_i 0) (mkCubePt p 0)] at htri
      linarith [hτ_dna, hd_na_pos]

    let ell : Fin Q.length → (ℝ × ℝ) → ℝ := fun i p => det2D (b i) (p - q i)
    have hEllComb2 : ∀ (j : Fin Q.length) (a β : ℝ) (x y : ℝ × ℝ), a + β = 1 →
        ell j (a • x + β • y) = a * ell j x + β * ell j y := by
      intro j a β x y hab
      have ha_eq : a = 1 - β := by linarith
      rw [ha_eq]
      dsimp only [ell, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hEllComb3 : ∀ (j : Fin Q.length) (a β c : ℝ) (V1 V2 V3 : ℝ × ℝ), a + β + c = 1 →
        ell j (a • V1 + β • V2 + c • V3) = a * ell j V1 + β * ell j V2 + c * ell j V3 := by
      intro j a β c V1 V2 V3 hsum
      have ha_eq : a = 1 - β - c := by linarith
      rw [ha_eq]
      dsimp only [ell, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring

    have hEllLeft : ∀ (i : Fin Q.length) (p : ℝ × ℝ),
        (p ∈ Trap i → ell (nxt i) p ≤ 0 ∧
          (ell (nxt i) p = 0 ↔ p ∈ segment ℝ (q (nxt i)) (q' (nxt i)))) ∧
        (p ∈ triInt2D (T1 i) ∪ triInt2D (T2 i) → ell (nxt i) p < 0) := by
      intro i p
      have hD1 : 0 < det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) := by
        rw [hDetT1 i]; exact mul_pos hτ_pos (hL'_pos i)
      have hD2 : 0 < det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
        rw [hDetT2 i]; exact mul_pos hτ_pos (hL_pos i)
      have hOnMiter : ∀ z ∈ segment ℝ (q (nxt i)) (q' (nxt i)), ell (nxt i) z = 0 := by
        rintro z ⟨a, c, _, _, hac, rfl⟩
        rw [hEllComb2 (nxt i) a c _ _ hac]
        have h0 : ell (nxt i) (q (nxt i)) = 0 := by
          dsimp only [ell, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        have h1 : ell (nxt i) (q' (nxt i)) = 0 := by
          dsimp only [ell, q', det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [h0, h1]; ring
      have hv_qi : ell (nxt i) (q i) = -L i := by
        dsimp only [ell]; rw [hq_step i]
        have hsub : q i - (q i + (L i) • u i) = (-L i) • u i := by
          ext <;> { dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
        rw [hsub]
        have hlin : det2D (b (nxt i)) ((-L i) • u i) = -L i * det2D (b (nxt i)) (u i) := by
          dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin, hdet_bu_nxt i]; ring
      have hv_q'i : ell (nxt i) (q' i) < -(L i / 2) := by
        have heq : ell (nxt i) (q' i) = -L i + τ * det2D (b (nxt i)) (b i) := by
          have hlin : ell (nxt i) (q i + τ • b i) =
              ell (nxt i) (q i) + τ * det2D (b (nxt i)) (b i) := by
            dsimp only [ell, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
          dsimp only [q']; rw [hlin, hv_qi]
        have hbd := hτ_det_nxt i
        have habs := le_abs_self (det2D (b (nxt i)) (b i))
        nlinarith [hτ_pos, hL_pos i]
      have hv_qn : ell (nxt i) (q (nxt i)) = 0 := hOnMiter _ (left_mem_segment ℝ _ _)
      have hv_q'n : ell (nxt i) (q' (nxt i)) = 0 := hOnMiter _ (right_mem_segment ℝ _ _)
      refine ⟨?_, ?_⟩
      · rintro (hp1 | hp2)
        · obtain ⟨a, β, c, ha, hβ, hc, hsum, rfl⟩ := ((hTriBary (T1 i) hD1 p).1).mp hp1
          have heval : ell (nxt i) (a • (T1 i).1 + β • (T1 i).2.1 + c • (T1 i).2.2) =
              a * (-L i) + β * ell (nxt i) (q' i) := by
            dsimp only [T1]
            rw [hEllComb3 (nxt i) a β c _ _ _ hsum, hv_qi, hv_q'n]
            ring
          refine ⟨by rw [heval]; nlinarith [hL_pos i], ⟨?_, hOnMiter _⟩⟩
          intro h0
          rw [heval] at h0
          have ha0 : a = 0 := by nlinarith [hL_pos i]
          have hb0 : β = 0 := by nlinarith [hL_pos i]
          have hc1 : c = 1 := by linarith
          dsimp only [T1]
          rw [ha0, hb0, hc1]; simpa using right_mem_segment ℝ (q (nxt i)) (q' (nxt i))
        · obtain ⟨a, β, c, ha, hβ, hc, hsum, rfl⟩ := ((hTriBary (T2 i) hD2 p).1).mp hp2
          have heval : ell (nxt i) (a • (T2 i).1 + β • (T2 i).2.1 + c • (T2 i).2.2) =
              a * (-L i) := by
            dsimp only [T2]
            rw [hEllComb3 (nxt i) a β c _ _ _ hsum, hv_qi, hv_q'n, hv_qn]
            ring
          refine ⟨by rw [heval]; nlinarith [hL_pos i], ⟨?_, hOnMiter _⟩⟩
          intro h0
          rw [heval] at h0
          have ha0 : a = 0 := by nlinarith [hL_pos i]
          dsimp only [T2]
          rw [ha0, zero_smul, zero_add, add_comm]
          exact ⟨c, β, hc, hβ, by linarith, rfl⟩
      · rintro (hp1 | hp2)
        · obtain ⟨a, β, c, ha, hβ, _, hsum, rfl⟩ := (hTriBary (T1 i) hD1 p).2 hp1
          dsimp only [T1]
          rw [hEllComb3 (nxt i) a β c _ _ _ hsum, hv_qi, hv_q'n]; nlinarith [hL_pos i]
        · obtain ⟨a, β, c, ha, _, _, hsum, rfl⟩ := (hTriBary (T2 i) hD2 p).2 hp2
          dsimp only [T2]
          rw [hEllComb3 (nxt i) a β c _ _ _ hsum, hv_qi, hv_q'n, hv_qn]; nlinarith [hL_pos i]

    have hEllRight : ∀ (j : Fin Q.length) (p : ℝ × ℝ),
        (p ∈ Trap j → 0 ≤ ell j p ∧
          (ell j p = 0 ↔ p ∈ segment ℝ (q j) (q' j))) ∧
        (p ∈ triInt2D (T1 j) ∪ triInt2D (T2 j) → 0 < ell j p) := by
      intro j p
      have hD1 : 0 < det2D ((T1 j).2.1 - (T1 j).1) ((T1 j).2.2 - (T1 j).1) := by
        rw [hDetT1 j]; exact mul_pos hτ_pos (hL'_pos j)
      have hD2 : 0 < det2D ((T2 j).2.1 - (T2 j).1) ((T2 j).2.2 - (T2 j).1) := by
        rw [hDetT2 j]; exact mul_pos hτ_pos (hL_pos j)
      have hOnMiter : ∀ z ∈ segment ℝ (q j) (q' j), ell j z = 0 := by
        rintro z ⟨a, c, _, _, hac, rfl⟩
        rw [hEllComb2 j a c _ _ hac]
        have h0 : ell j (q j) = 0 := by
          dsimp only [ell, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        have h1 : ell j (q' j) = 0 := by
          dsimp only [ell, q', det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [h0, h1]; ring
      have hv_qj : ell j (q j) = 0 := hOnMiter _ (left_mem_segment ℝ _ _)
      have hv_q'j : ell j (q' j) = 0 := hOnMiter _ (right_mem_segment ℝ _ _)
      have hv_qn : ell j (q (nxt j)) = L j := by
        dsimp only [ell]; rw [hq_step j, add_sub_cancel_left]
        have hlin : det2D (b j) ((L j) • u j) = L j * det2D (b j) (u j) := by
          dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin, hdet_bu_cur j, mul_one]
      have hv_q'n : L j / 2 < ell j (q' (nxt j)) := by
        have heq : ell j (q' (nxt j)) = L j + τ * det2D (b j) (b (nxt j)) := by
          have hlin : ell j (q (nxt j) + τ • b (nxt j)) =
              ell j (q (nxt j)) + τ * det2D (b j) (b (nxt j)) := by
            dsimp only [ell, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
          dsimp only [q']; rw [hlin, hv_qn]
        have hbd := hτ_det_cur j
        have habs := neg_abs_le (det2D (b j) (b (nxt j)))
        nlinarith [hτ_pos, hL_pos j]
      refine ⟨?_, ?_⟩
      · rintro (hp1 | hp2)
        · obtain ⟨a, β, c, ha, hβ, hc, hsum, rfl⟩ := ((hTriBary (T1 j) hD1 p).1).mp hp1
          have heval : ell j (a • (T1 j).1 + β • (T1 j).2.1 + c • (T1 j).2.2) =
              c * ell j (q' (nxt j)) := by
            dsimp only [T1]
            rw [hEllComb3 j a β c _ _ _ hsum, hv_qj, hv_q'j]
            ring
          refine ⟨by rw [heval]; nlinarith [hL_pos j], ⟨?_, hOnMiter _⟩⟩
          intro h0
          rw [heval] at h0
          have hc0 : c = 0 := by nlinarith [hL_pos j]
          dsimp only [T1]
          rw [hc0, zero_smul, add_zero]
          exact ⟨a, β, ha, hβ, by linarith, rfl⟩
        · obtain ⟨a, β, c, ha, hβ, hc, hsum, rfl⟩ := ((hTriBary (T2 j) hD2 p).1).mp hp2
          have heval : ell j (a • (T2 j).1 + β • (T2 j).2.1 + c • (T2 j).2.2) =
              β * ell j (q' (nxt j)) + c * L j := by
            dsimp only [T2]
            rw [hEllComb3 j a β c _ _ _ hsum, hv_qj, hv_qn]
            ring
          refine ⟨by rw [heval]; nlinarith [hL_pos j], ⟨?_, hOnMiter _⟩⟩
          intro h0
          rw [heval] at h0
          have hb0 : β = 0 := by nlinarith [hL_pos j]
          have hc0 : c = 0 := by nlinarith [hL_pos j]
          have ha1 : a = 1 := by linarith
          dsimp only [T2]
          rw [ha1, hb0, hc0]; simpa using left_mem_segment ℝ (q j) (q' j)
      · rintro (hp1 | hp2)
        · obtain ⟨a, β, c, _, _, hc, hsum, rfl⟩ := (hTriBary (T1 j) hD1 p).2 hp1
          dsimp only [T1]
          rw [hEllComb3 j a β c _ _ _ hsum, hv_qj, hv_q'j]; nlinarith [hL_pos j]
        · obtain ⟨a, β, c, _, hβ, hc, hsum, rfl⟩ := (hTriBary (T2 j) hD2 p).2 hp2
          dsimp only [T2]
          rw [hEllComb3 j a β c _ _ _ hsum, hv_qj, hv_qn]; nlinarith [hL_pos j]

    have hTrapInterAdj : ∀ i : Fin Q.length,
        Trap i ∩ Trap (nxt i) = segment ℝ (q (nxt i)) (q' (nxt i)) := by
      intro i
      ext p
      constructor
      · rintro ⟨hpi, hpn⟩
        exact ((hEllLeft i p).1 hpi).2.mp
          (le_antisymm (((hEllLeft i p).1 hpi).1) (((hEllRight (nxt i) p).1 hpn).1))
      · intro hp_seg
        exact ⟨hSegMiterR_in_Trap i hp_seg, hSegMiterL_in_Trap (nxt i) hp_seg⟩

    have hRimEdgeEq : ∀ k : Fin C₂_rim.length,
        let i : Fin Q.length := ⟨k.val, hLenRim ▸ k.isLt⟩
        segment ℝ (C₂_rim[k.val]'k.isLt)
          (C₂_rim[(k.val + 1) % C₂_rim.length]'(Nat.mod_lt _ (hLenRim ▸ hnQ_pos))) =
        segment ℝ (q' i) (q' (nxt i)) := by
      intro k i
      have h1 : C₂_rim[k.val]'k.isLt = q' i := by simp [C₂_rim, i]
      have h2 : C₂_rim[(k.val + 1) % C₂_rim.length]'(Nat.mod_lt _ (hLenRim ▸ hnQ_pos)) =
          q' (nxt i) := by
        rw [List.getElem_ofFn]; congr 1
        ext; dsimp only [i]; rw [hModRim (k.val + 1), hNxtVal i]
      rw [h1, h2]
    have hRimEdgeHeight : ∀ (i : Fin Q.length) (p : ℝ × ℝ),
        p ∈ segment ℝ (q' i) (q' (nxt i)) → dot2D (p - q i) (nrm i) = τ := by
      rintro i p ⟨a, c, _, _, hac, rfl⟩
      have heq : (a • q' i + c • q' (nxt i)) - q i =
          (a + c - 1) • q i + (c * L i) • u i + (a * τ) • b i + (c * τ) • b (nxt i) := by
        dsimp only [q']; rw [hq_step i]; ext <;> { simp; ring }
      rw [heq, show a + c - 1 = 0 by linarith, zero_smul, zero_add]
      have hlin : dot2D ((c * L i) • u i + (a * τ) • b i + (c * τ) • b (nxt i)) (nrm i) =
          c * L i * dot2D (u i) (nrm i) + a * τ * dot2D (b i) (nrm i) +
          c * τ * dot2D (b (nxt i)) (nrm i) := by
        dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [hlin, hun_orth i, hbn_cur i, hbn_nxt i]
      linear_combination τ * hac
    have hSimpRim : IsSimplePoly2D C₂_rim := by
      refine ⟨by rw [hLenRim]; exact hnQ3, ?_, ?_, ?_⟩
      · intro k
        let i : Fin Q.length := ⟨k.val, hLenRim ▸ k.isLt⟩
        have h1 : C₂_rim[k.val]'k.isLt = q' i := by simp [C₂_rim, i]
        have h2 : C₂_rim[(k.val + 1) % C₂_rim.length]'(Nat.mod_lt _ (hLenRim ▸ hnQ_pos)) =
            q' (nxt i) := by
          rw [List.getElem_ofFn]; congr 1; ext; dsimp only [i]; rw [hModRim (k.val + 1), hNxtVal i]
        rw [h1, h2]
        intro heq
        have hdiff0 : q' (nxt i) - q' i = 0 := sub_eq_zero.mpr heq.symm
        rw [hq'_step i] at hdiff0
        rcases smul_eq_zero.mp hdiff0 with hL'0 | hu0
        · linarith [hL'_pos i]
        · have := hu_unit i; rw [hu0] at this; dsimp only [dot2D] at this; norm_num at this
      · intro k
        let i : Fin Q.length := ⟨k.val, hLenRim ▸ k.isLt⟩
        let k1 : Fin C₂_rim.length :=
          ⟨(k.val + 1) % C₂_rim.length, Nat.mod_lt _ (hLenRim ▸ hnQ_pos)⟩
        have hk2 : (k.val + 2) % C₂_rim.length = (k1.val + 1) % C₂_rim.length := by
          dsimp only [k1]; rw [show k.val + 2 = k.val + 1 + 1 by omega, Nat.mod_add_mod]
        have hSeg2 : segment ℝ (C₂_rim[k1.val]'k1.isLt)
            (C₂_rim[(k.val + 2) % C₂_rim.length]'(Nat.mod_lt _ (hLenRim ▸ hnQ_pos))) =
            segment ℝ (C₂_rim[k1.val]'k1.isLt)
            (C₂_rim[(k1.val + 1) % C₂_rim.length]'(Nat.mod_lt _ (hLenRim ▸ hnQ_pos))) := by
          congr 2
        have hk1_i : (⟨k1.val, hLenRim ▸ k1.isLt⟩ : Fin Q.length) = nxt i := by
          ext; dsimp only [k1, i]; rw [hModRim (k.val + 1), hNxtVal i]
        rw [hSeg2, hRimEdgeEq k, hRimEdgeEq k1, hk1_i]
        intro p ⟨hp1, hp2⟩
        have hp_miter : p ∈ segment ℝ (q (nxt i)) (q' (nxt i)) := by
          rw [← hTrapInterAdj i]
          exact ⟨hSegRim_in_Trap i hp1, hSegRim_in_Trap (nxt i) hp2⟩
        have hht_τ : dot2D (p - q i) (nrm i) = τ := hRimEdgeHeight i p hp1
        rcases hp_miter with ⟨a, c, ha, hc, hac, rfl⟩
        have hm_ht : dot2D ((a • q (nxt i) + c • q' (nxt i)) - q i) (nrm i) = c * τ := by
          have heq : (a • q (nxt i) + c • q' (nxt i)) - q i =
              (a + c - 1) • q i + ((a + c) * L i) • u i + (c * τ) • b (nxt i) := by
            dsimp only [q']; rw [hq_step i]; ext <;> { simp; ring }
          rw [heq, show a + c - 1 = 0 by linarith, zero_smul, zero_add]
          have hlin : dot2D (((a + c) * L i) • u i + (c * τ) • b (nxt i)) (nrm i) =
              (a + c) * L i * dot2D (u i) (nrm i) + c * τ * dot2D (b (nxt i)) (nrm i) := by
            dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          rw [hlin, hun_orth i, hbn_nxt i]; ring
        rw [hm_ht] at hht_τ
        have hc1 : c = 1 := by nlinarith [hτ_pos]
        have ha0 : a = 0 := by linarith
        rw [Set.mem_singleton_iff, ha0, hc1, zero_smul, one_smul, zero_add, List.getElem_ofFn]
        congr 1; ext; dsimp only [i]; rw [hModRim (k.val + 1), hNxtVal i]
      · intro k₁ k₂ hne h12 h21
        rw [hRimEdgeEq k₁, hRimEdgeEq k₂]
        let i₁ : Fin Q.length := ⟨k₁.val, hLenRim ▸ k₁.isLt⟩
        let i₂ : Fin Q.length := ⟨k₂.val, hLenRim ▸ k₂.isLt⟩
        exact (hTrapDisjNonAdj i₁ i₂ hne
          (by simpa [i₁, i₂, hLenRim] using h12)
          (by simpa [i₁, i₂, hLenRim] using h21)).mono (hSegRim_in_Trap i₁) (hSegRim_in_Trap i₂)

    let d_diag : Fin Q.length → (ℝ × ℝ) → ℝ := fun i p => det2D (q' (nxt i) - q i) (p - q i)
    have hDiagSep : ∀ (i : Fin Q.length) (p : ℝ × ℝ),
        (p ∈ triHull2D (T1 i) → d_diag i p ≤ 0) ∧
        (p ∈ triInt2D (T1 i) → d_diag i p < 0) ∧
        (p ∈ triHull2D (T2 i) → 0 ≤ d_diag i p) ∧
        (p ∈ triInt2D (T2 i) → 0 < d_diag i p) := by
      intro i p
      have hD1 : 0 < τ * L' i := mul_pos hτ_pos (hL'_pos i)
      have hD2 : 0 < τ * L i := mul_pos hτ_pos (hL_pos i)
      have hD1' : 0 < det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) := by
        rwa [hDetT1 i]
      have hD2' : 0 < det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
        rwa [hDetT2 i]
      have hv1 : d_diag i (q' i) = -(τ * L' i) := by
        have hd1 := hDetT1 i
        dsimp only [d_diag, T1, det2D] at hd1 ⊢
        linarith
      have hv2 : d_diag i (q (nxt i)) = τ * L i := by
        have hd2 := hDetT2 i
        dsimp only [d_diag, T2, det2D] at hd2 ⊢
        linarith
      have hBaryD : ∀ (a β c : ℝ) (V1 V2 V3 : ℝ × ℝ), a + β + c = 1 →
          d_diag i (a • V1 + β • V2 + c • V3) =
            a * d_diag i V1 + β * d_diag i V2 + c * d_diag i V3 := by
        intro a β c V1 V2 V3 hsum
        have ha_eq : a = 1 - β - c := by linarith
        rw [ha_eq]
        dsimp only [d_diag, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      have hv0 : d_diag i (q i) = 0 := by dsimp only [d_diag, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hv3 : d_diag i (q' (nxt i)) = 0 := by
        dsimp only [d_diag, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hp1
        obtain ⟨a, β, c, _, hβ, _, hsum, rfl⟩ := ((hTriBary (T1 i) hD1' p).1).mp hp1
        dsimp only [T1]; rw [hBaryD a β c _ _ _ hsum, hv0, hv1, hv3]; nlinarith
      · intro hp1
        obtain ⟨a, β, c, _, hβ, _, hsum, rfl⟩ := (hTriBary (T1 i) hD1' p).2 hp1
        dsimp only [T1]; rw [hBaryD a β c _ _ _ hsum, hv0, hv1, hv3]; nlinarith
      · intro hp2
        obtain ⟨a, β, c, _, _, hc, hsum, rfl⟩ := ((hTriBary (T2 i) hD2' p).1).mp hp2
        dsimp only [T2]; rw [hBaryD a β c _ _ _ hsum, hv0, hv3, hv2]; nlinarith
      · intro hp2
        obtain ⟨a, β, c, _, _, hc, hsum, rfl⟩ := (hTriBary (T2 i) hD2' p).2 hp2
        dsimp only [T2]; rw [hBaryD a β c _ _ _ hsum, hv0, hv3, hv2]; nlinarith

    have hDisjCollarTris : ∀ a_idx b_idx : Fin collarTris.length, a_idx ≠ b_idx →
        Disjoint (triInt2D (collarTris[a_idx.val]'a_idx.isLt))
                 (triInt2D (collarTris[b_idx.val]'b_idx.isLt)) := by
      intro a_idx b_idx hab
      have ha_lt : a_idx.val < 2 * Q.length := by simpa [collarTris] using a_idx.isLt
      have hb_lt : b_idx.val < 2 * Q.length := by simpa [collarTris] using b_idx.isLt
      let i : Fin Q.length := ⟨a_idx.val / 2, by omega⟩
      let j : Fin Q.length := ⟨b_idx.val / 2, by omega⟩
      have hTa : collarTris[a_idx.val]'a_idx.isLt = if a_idx.val % 2 = 0 then T1 i else T2 i := by
        simp [collarTris, i]
      have hTb : collarTris[b_idx.val]'b_idx.isLt = if b_idx.val % 2 = 0 then T1 j else T2 j := by
        simp [collarTris, j]
      rw [Set.disjoint_left]
      intro p hpa hpb
      rw [hTa] at hpa; rw [hTb] at hpb
      have hpa_int : p ∈ triInt2D (T1 i) ∪ triInt2D (T2 i) := by
        split_ifs at hpa <;> [exact Or.inl hpa; exact Or.inr hpa]
      have hpb_int : p ∈ triInt2D (T1 j) ∪ triInt2D (T2 j) := by
        split_ifs at hpb <;> [exact Or.inl hpb; exact Or.inr hpb]
      have hpa_trap : p ∈ Trap i := by
        rcases hpa_int with h | h <;> [exact Or.inl h.1; exact Or.inr h.1]
      have hpb_trap : p ∈ Trap j := by
        rcases hpb_int with h | h <;> [exact Or.inl h.1; exact Or.inr h.1]
      by_cases hij_eq : i = j
      · have hij_div : a_idx.val / 2 = b_idx.val / 2 := congrArg Fin.val hij_eq
        rw [← hij_eq] at hpb
        by_cases ha0 : a_idx.val % 2 = 0 <;> by_cases hb0 : b_idx.val % 2 = 0
        · exact hab (Fin.ext (by omega))
        · simp only [ha0, hb0, ↓reduceIte] at hpa hpb
          linarith [(hDiagSep i p).2.1 hpa, (hDiagSep i p).2.2.2 hpb]
        · simp only [ha0, hb0, ↓reduceIte] at hpa hpb
          linarith [(hDiagSep i p).2.2.2 hpa, (hDiagSep i p).2.1 hpb]
        · exact hab (Fin.ext (by omega))
      · by_cases h12 : (i.val + 1) % Q.length = j.val
        · have hj_eq : j = nxt i := Fin.ext ((hNxtVal i).trans h12).symm
          rw [hj_eq] at hpb_int
          linarith [(hEllLeft i p).2 hpa_int, (hEllRight (nxt i) p).2 hpb_int]
        · by_cases h21 : (j.val + 1) % Q.length = i.val
          · have hi_eq : i = nxt j := Fin.ext ((hNxtVal j).trans h21).symm
            rw [hi_eq] at hpa_int
            linarith [(hEllRight (nxt j) p).2 hpa_int, (hEllLeft j p).2 hpb_int]
          · exact Set.disjoint_left.mp
              (hTrapDisjNonAdj i j (fun h => hij_eq (Fin.ext h)) h12 h21) hpa_trap hpb_trap

    have hTrapInterEdgeQ : ∀ i : Fin Q.length,
        Trap i ∩ polyEdgeSet2D Q = segment ℝ (q i) (q (nxt i)) := by
      intro i
      ext p
      constructor
      · rintro ⟨hpi, hpE⟩
        obtain ⟨j, hpj_raw⟩ := Set.mem_iUnion.mp hpE
        have hpj_seg : p ∈ segment ℝ (q j) (q (nxt j)) := by
          convert hpj_raw using 2
          · exact hq_def j
          · rw [hq_def (nxt j)]; congr 1; exact hNxtVal j
        have hpj_trap : p ∈ Trap j := hSegQ_in_Trap j hpj_seg
        by_cases hij : i = j
        · rwa [hij]
        · by_cases h12 : (i.val + 1) % Q.length = j.val
          · have hj_eq : j = nxt i := Fin.ext ((hNxtVal i).trans h12).symm
            have hp_mit : p ∈ segment ℝ (q (nxt i)) (q' (nxt i)) := by
              rw [← hTrapInterAdj i, ← hj_eq]; exact ⟨hpi, hpj_trap⟩
            have h0 : dot2D (p - q j) (nrm j) = 0 :=
              ((hTrapProj j p hpj_trap).2.2.2).mpr hpj_seg
            rw [hj_eq] at h0
            rcases hp_mit with ⟨a, c, ha, hc, hac, rfl⟩
            have hm : dot2D ((a • q (nxt i) + c • q' (nxt i)) - q (nxt i)) (nrm (nxt i)) = c * τ := by
              have heq : (a • q (nxt i) + c • q' (nxt i)) - q (nxt i) =
                  (a + c - 1) • q (nxt i) + (c * τ) • b (nxt i) := by
                dsimp only [q']; ext <;> { simp; ring }
              rw [heq, show a + c - 1 = 0 by linarith, zero_smul, zero_add]
              have hlin : dot2D ((c * τ) • b (nxt i)) (nrm (nxt i)) =
                  c * τ * dot2D (b (nxt i)) (nrm (nxt i)) := by
                dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [hlin, hbn_cur (nxt i), mul_one]
            rw [hm] at h0
            have hc0 : c = 0 := by nlinarith [hτ_pos]
            have ha1 : a = 1 := by linarith
            rw [ha1, hc0, one_smul, zero_smul, add_zero]
            exact right_mem_segment ℝ (q i) (q (nxt i))
          · by_cases h21 : (j.val + 1) % Q.length = i.val
            · have hi_eq : i = nxt j := Fin.ext ((hNxtVal j).trans h21).symm
              have hp_mit : p ∈ segment ℝ (q i) (q' i) := by
                have : p ∈ Trap j ∩ Trap (nxt j) := ⟨hpj_trap, hi_eq ▸ hpi⟩
                rw [hTrapInterAdj j, ← hi_eq] at this
                exact this
              have h0 : dot2D (p - q j) (nrm j) = 0 :=
                ((hTrapProj j p hpj_trap).2.2.2).mpr hpj_seg
              rcases hp_mit with ⟨a, c, ha, hc, hac, rfl⟩
              have hm : dot2D ((a • q i + c • q' i) - q j) (nrm j) = c * τ := by
                have heq : (a • q i + c • q' i) - q j =
                    (a + c - 1) • q j + ((a + c) * L j) • u j + (c * τ) • b i := by
                  dsimp only [q']; rw [hi_eq, hq_step j]; ext <;> { simp; ring }
                rw [heq, show a + c - 1 = 0 by linarith, zero_smul, zero_add]
                have hlin : dot2D (((a + c) * L j) • u j + (c * τ) • b i) (nrm j) =
                    (a + c) * L j * dot2D (u j) (nrm j) + c * τ * dot2D (b i) (nrm j) := by
                  dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
                  ring
                rw [hlin, hun_orth j, hi_eq, hbn_nxt j]; ring
              rw [hm] at h0
              have hc0 : c = 0 := by nlinarith [hτ_pos]
              have ha1 : a = 1 := by linarith
              rw [ha1, hc0, one_smul, zero_smul, add_zero]
              exact left_mem_segment ℝ (q i) (q (nxt i))
            · exfalso
              exact Set.disjoint_left.mp
                (hTrapDisjNonAdj i j (fun h => hij (Fin.ext h)) h12 h21) hpi hpj_trap
      · intro hp_seg
        exact ⟨hSegQ_in_Trap i hp_seg, hEdgeQ_seg i hp_seg⟩

    let P_strip : Fin Q.length → Set (ℝ × ℝ) := fun i => Trap i \ polyEdgeSet2D Q
    have hDotComb2 : ∀ (w v₀ : ℝ × ℝ) (a c : ℝ) (x y : ℝ × ℝ), a + c = 1 →
        dot2D ((a • x + c • y) - v₀) w = a * dot2D (x - v₀) w + c * dot2D (y - v₀) w := by
      intro w v₀ a c x y hac
      have ha_eq : a = 1 - c := by linarith
      rw [ha_eq]
      dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hP_eq_pos : ∀ i : Fin Q.length,
        P_strip i = {p ∈ Trap i | 0 < dot2D (p - q i) (nrm i)} := by
      intro i
      ext p
      simp only [P_strip, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hpi, hpNotE⟩
        refine ⟨hpi, ?_⟩
        rcases lt_or_eq_of_le (hTrapProj i p hpi).2.1 with hlt | heq
        · exact hlt
        · exfalso
          have hp_seg := ((hTrapProj i p hpi).2.2.2).mp heq.symm
          exact hpNotE (hEdgeQ_seg i hp_seg)
      · rintro ⟨hpi, hpos⟩
        refine ⟨hpi, fun hpE => ?_⟩
        have hp_seg : p ∈ segment ℝ (q i) (q (nxt i)) := by
          rw [← hTrapInterEdgeQ i]; exact ⟨hpi, hpE⟩
        linarith [((hTrapProj i p hpi).2.2.2).mpr hp_seg]

    have hq'_in_P : ∀ i : Fin Q.length, q' i ∈ P_strip i ∧ q' (nxt i) ∈ P_strip i := by
      intro i
      rw [hP_eq_pos i]
      have h1_ht := hRimEdgeHeight i (q' i) (left_mem_segment ℝ _ _)
      have h2_ht := hRimEdgeHeight i (q' (nxt i)) (right_mem_segment ℝ _ _)
      exact ⟨⟨hSegRim_in_Trap i (left_mem_segment ℝ _ _), by linarith⟩,
        ⟨hSegRim_in_Trap i (right_mem_segment ℝ _ _), by linarith⟩⟩
    have hPreconnP : ∀ i : Fin Q.length, IsPreconnected (P_strip i) := by
      intro i
      let P1 : Set (ℝ × ℝ) := {p ∈ triHull2D (T1 i) | 0 < dot2D (p - q i) (nrm i)}
      let P2 : Set (ℝ × ℝ) := {p ∈ triHull2D (T2 i) | 0 < dot2D (p - q i) (nrm i)}
      have hConvHalf : Convex ℝ {p : ℝ × ℝ | 0 < dot2D (p - q i) (nrm i)} := by
        intro x hx y hy a c ha hc hac
        have hx' : 0 < dot2D (x - q i) (nrm i) := hx
        have hy' : 0 < dot2D (y - q i) (nrm i) := hy
        change 0 < dot2D ((a • x + c • y) - q i) (nrm i)
        rw [hDotComb2 (nrm i) (q i) a c x y hac]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hc1 : c = 1 := by linarith
          rw [hc1]; linarith
        · nlinarith
      have hP1_pre : IsPreconnected P1 :=
        ((convex_convexHull ℝ _).inter hConvHalf).isPreconnected
      have hP2_pre : IsPreconnected P2 :=
        ((convex_convexHull ℝ _).inter hConvHalf).isPreconnected
      have hEqP : P_strip i = P1 ∪ P2 := by
        rw [hP_eq_pos i]
        ext p; simp [Trap, P1, P2, or_and_right]
      rw [hEqP]
      have h2_ht : 0 < dot2D (q' (nxt i) - q i) (nrm i) := by
        rw [hRimEdgeHeight i (q' (nxt i)) (right_mem_segment ℝ _ _)]; exact hτ_pos
      exact hP1_pre.union (q' (nxt i))
        ⟨subset_convexHull ℝ _ (by dsimp only [T1]; simp), h2_ht⟩
        ⟨subset_convexHull ℝ _ (by dsimp only [T2]; simp), h2_ht⟩
        hP2_pre
    have hPreconnUnionP : IsPreconnected (⋃ i : Fin Q.length, P_strip i) := by
      let U_pre : (k : ℕ) → k < Q.length → Set (ℝ × ℝ) :=
        fun k _ => ⋃ (j : Fin Q.length) (_ : j.val ≤ k), P_strip j
      have hInd : ∀ (k : ℕ) (hk : k < Q.length), IsPreconnected (U_pre k hk) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hEq0 : U_pre 0 hk = P_strip ⟨0, hk⟩ := by
            ext p
            simp only [U_pre, Set.mem_iUnion, Nat.le_zero]
            exact ⟨fun ⟨j, hj0, hp⟩ => by rwa [show j = ⟨0, hk⟩ from Fin.ext hj0] at hp,
              fun hp => ⟨⟨0, hk⟩, rfl, hp⟩⟩
          rw [hEq0]; exact hPreconnP ⟨0, hk⟩
        | succ m ih =>
          intro hm1
          have hm : m < Q.length := Nat.lt_of_succ_lt hm1
          have hEqSucc : U_pre (m + 1) hm1 = U_pre m hm ∪ P_strip ⟨m + 1, hm1⟩ := by
            ext p
            simp only [U_pre, Set.mem_union, Set.mem_iUnion]
            constructor
            · rintro ⟨j, hj, hp⟩
              rcases Nat.of_le_succ hj with hle | heq
              · exact Or.inl ⟨j, hle, hp⟩
              · exact Or.inr (by rwa [show j = ⟨m + 1, hm1⟩ from Fin.ext heq] at hp)
            · rintro (⟨j, hle, hp⟩ | hp)
              · exact ⟨j, Nat.le_succ_of_le hle, hp⟩
              · exact ⟨⟨m + 1, hm1⟩, le_rfl, hp⟩
          rw [hEqSucc]
          have hnxt_m : nxt ⟨m, hm⟩ = ⟨m + 1, hm1⟩ := by
            ext; rw [hNxtVal ⟨m, hm⟩]; exact Nat.mod_eq_of_lt hm1
          refine (ih hm).union (q' ⟨m + 1, hm1⟩) ?_ (hq'_in_P ⟨m + 1, hm1⟩).1 (hPreconnP ⟨m + 1, hm1⟩)
          refine Set.mem_iUnion₂.mpr ⟨⟨m, hm⟩, le_rfl, ?_⟩
          rw [← hnxt_m]; exact (hq'_in_P ⟨m, hm⟩).2
      have hLastLt : Q.length - 1 < Q.length := by omega
      have hEqAll : (⋃ i : Fin Q.length, P_strip i) = U_pre (Q.length - 1) hLastLt := by
        ext p
        simp only [U_pre, Set.mem_iUnion]
        exact ⟨fun ⟨i, hp⟩ => ⟨i, by omega, hp⟩, fun ⟨i, _, hp⟩ => ⟨i, hp⟩⟩
      rw [hEqAll]
      exact hInd (Q.length - 1) hLastLt

    have hwRayQ_zero_on_P : ∀ (i : Fin Q.length) (p : ℝ × ℝ), p ∈ P_strip i → wRay Q p = 0 := by
      intro i p hp
      let R_i : Set (ℝ × ℝ) := {z : ℝ × ℝ |
        L i / 4 < dot2D (z - q i) (u i) ∧ dot2D (z - q i) (u i) < 3 * L i / 4 ∧
        0 < dot2D (z - q i) (nrm i) ∧ dot2D (z - q i) (nrm i) < r_st}
      have hConvR : Convex ℝ R_i := by
        intro x hx y hy a c ha hc hac
        rcases hx with ⟨hx1, hx2, hx3, hx4⟩
        rcases hy with ⟨hy1, hy2, hy3, hy4⟩
        change L i / 4 < _ ∧ _ < 3 * L i / 4 ∧ 0 < _ ∧ _ < r_st
        rw [hDotComb2 (u i) (q i) a c x y hac, hDotComb2 (nrm i) (q i) a c x y hac]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hc1 : c = 1 := by linarith
          rw [hc1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      have hDisjR : Disjoint R_i (polyEdgeSet2D Q) := by
        rw [Set.disjoint_left]
        intro z ⟨hz1, hz2, hz3, hz4⟩ hzE
        obtain ⟨j, hzj_raw⟩ := Set.mem_iUnion.mp hzE
        have hzj : z ∈ segment ℝ (q j) (q (nxt j)) := by
          convert hzj_raw using 2
          · exact hq_def j
          · rw [hq_def (nxt j)]; congr 1; exact hNxtVal j
        by_cases hji : j = i
        · subst hji
          have h0 := ((hTrapProj j z (hSegQ_in_Trap j hzj)).2.2.2).mpr hzj
          linarith
        · let ξ := dot2D (z - q i) (u i)
          let ζ := dot2D (z - q i) (nrm i)
          let α := ξ / L i
          have hα_Icc : α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
            dsimp only [α]
            exact ⟨(div_le_div_iff₀ (by norm_num) (hL_pos i)).mpr (by linarith),
              (div_le_div_iff₀ (hL_pos i) (by norm_num)).mpr (by linarith)⟩
          let p_proj : ℝ × ℝ := (1 - α) • q i + α • q (nxt i)
          have hp_proj_eq : p_proj = q i + ξ • u i := by
            dsimp only [p_proj, α]; rw [hq_step i]
            have hne : L i ≠ 0 := ne_of_gt (hL_pos i)
            ext <;> { simp; field_simp [hne]; ring }
          have hz_decomp : z - p_proj = ζ • nrm i := by
            rw [hp_proj_eq]
            have hd := horth_decomp i (z - q i)
            dsimp only [ξ, ζ]
            ext <;> [have := congrArg Prod.fst hd; have := congrArg Prod.snd hd] <;>
              { simp at this ⊢; linarith }
          have hdist_z : ‖mkCubePt z 0 - mkCubePt p_proj 0‖ = ζ := by
            have hsq := hNormSqMk0 z p_proj
            have h1 : z.1 - p_proj.1 = ζ * (nrm i).1 := congrArg Prod.fst hz_decomp
            have h2 : z.2 - p_proj.2 = ζ * (nrm i).2 := congrArg Prod.snd hz_decomp
            have hn1 := hn_unit i
            dsimp only [dot2D] at hn1
            have hsq' : ‖mkCubePt z 0 - mkCubePt p_proj 0‖ ^ 2 = ζ ^ 2 := by
              rw [hsq, h1, h2]
              linear_combination ζ ^ 2 * hn1
            nlinarith [norm_nonneg (mkCubePt z 0 - mkCubePt p_proj 0)]
          have hge := hr_st_sep i α hα_Icc j hji z hzj
          rw [norm_sub_rev] at hge
          linarith
      obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 Q hSimpQ i
      have hqi_eq : Q[i.val]'i.isLt = q i := (hq_def i).symm
      have hqn_eq : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos) = q (nxt i) := by
        rw [hq_def (nxt i)]; congr 1; exact (hNxtVal i).symm
      let mid_i : ℝ × ℝ := (1 / 2 : ℝ) • q i + (1 / 2 : ℝ) • q (nxt i)
      let nL_i : ℝ × ℝ := (-((q (nxt i)).2 - (q i).2), (q (nxt i)).1 - (q i).1)
      have hnL_eq : nL_i = (-L i) • nrm i := by
        have hqs := hq_step i
        have hdx : (q (nxt i)).1 - (q i).1 = L i * (u i).1 := by
          have := congrArg Prod.fst hqs; simp at this; linarith
        have hdy : (q (nxt i)).2 - (q i).2 = L i * (u i).2 := by
          have := congrArg Prod.snd hqs; simp at this; linarith
        have hnr : nrm i = ((u i).2, -(u i).1) := by
          have h1 := hdet_u_eq_dot_n i (1, 0)
          have h2 := hdet_u_eq_dot_n i (0, 1)
          dsimp only [det2D, dot2D] at h1 h2
          ext <;> dsimp only <;> linarith
        dsimp only [nL_i]; rw [hdx, hdy, hnr]; ext <;> simp
      let δ₁ : ℝ := min (δ₀ / 2) (r_st / (2 * L i))
      have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (div_pos hr_st_pos (by linarith [hL_pos i]))
      have hδ₁_lt : δ₁ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨hPlusNotE, hMinusNotE, hJumpEq⟩ := hJump δ₁ hδ₁_pos hδ₁_lt
      simp only [hqi_eq, hqn_eq] at hPlusNotE hMinusNotE hJumpEq
      change mid_i + δ₁ • nL_i ∉ polyEdgeSet2D Q at hPlusNotE
      change mid_i - δ₁ • nL_i ∉ polyEdgeSet2D Q at hMinusNotE
      change wRay Q (mid_i + δ₁ • nL_i) - wRay Q (mid_i - δ₁ • nL_i) = 1 at hJumpEq
      have hw_plus01 : wRay Q (mid_i + δ₁ • nL_i) = 0 ∨ wRay Q (mid_i + δ₁ • nL_i) = 1 :=
        (hwRayQ_iff _ hPlusNotE).2
      have hw_minus01 : wRay Q (mid_i - δ₁ • nL_i) = 0 ∨ wRay Q (mid_i - δ₁ • nL_i) = 1 :=
        (hwRayQ_iff _ hMinusNotE).2
      have hw_minus_zero : wRay Q (mid_i - δ₁ • nL_i) = 0 := by
        rcases hw_plus01 with hp0 | hp1 <;> rcases hw_minus01 with hm0 | hm1 <;> omega
      have hMinus_in_R : mid_i - δ₁ • nL_i ∈ R_i := by
        have hexpr : mid_i - δ₁ • nL_i - q i = (L i / 2) • u i + (δ₁ * L i) • nrm i := by
          dsimp only [mid_i]; rw [hq_step i, hnL_eq]; ext <;> { simp; ring }
        have hdu : dot2D (mid_i - δ₁ • nL_i - q i) (u i) = L i / 2 := by
          rw [hexpr]
          have : dot2D ((L i / 2) • u i + (δ₁ * L i) • nrm i) (u i) =
              (L i / 2) * dot2D (u i) (u i) + (δ₁ * L i) * dot2D (nrm i) (u i) := by
            dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          have hnu : dot2D (nrm i) (u i) = 0 := by
            have := hun_orth i; dsimp only [dot2D] at this ⊢; linarith
          rw [this, hu_unit i, hnu]; ring
        have hdn : dot2D (mid_i - δ₁ • nL_i - q i) (nrm i) = δ₁ * L i := by
          rw [hexpr]
          have : dot2D ((L i / 2) • u i + (δ₁ * L i) • nrm i) (nrm i) =
              (L i / 2) * dot2D (u i) (nrm i) + (δ₁ * L i) * dot2D (nrm i) (nrm i) := by
            dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          rw [this, hun_orth i, hn_unit i]; ring
        have hδL_lt : δ₁ * L i < r_st := by
          have hle : δ₁ ≤ r_st / (2 * L i) := min_le_right _ _
          have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (hL_pos i))
          have hsim : r_st / (2 * L i) * L i = r_st / 2 := by field_simp [ne_of_gt (hL_pos i)]
          linarith [hr_st_pos]
        change L i / 4 < _ ∧ _ < 3 * L i / 4 ∧ 0 < _ ∧ _ < r_st
        rw [hdu, hdn]
        exact ⟨by linarith [hL_pos i], by linarith [hL_pos i],
          mul_pos hδ₁_pos (hL_pos i), hδL_lt⟩
      let c2 : ℝ × ℝ := (1 / 3 : ℝ) • q i + (1 / 3 : ℝ) • q' (nxt i) + (1 / 3 : ℝ) • q (nxt i)
      have hc2_sub : c2 - q i = ((2 / 3 : ℝ) * L i) • u i + (τ / 3) • b (nxt i) := by
        dsimp only [c2, q']; rw [hq_step i]; ext <;> { simp; ring }
      have hc2_dn : dot2D (c2 - q i) (nrm i) = τ / 3 := by
        rw [hc2_sub]
        have : dot2D (((2 / 3 : ℝ) * L i) • u i + (τ / 3) • b (nxt i)) (nrm i) =
            (2 / 3 * L i) * dot2D (u i) (nrm i) + (τ / 3) * dot2D (b (nxt i)) (nrm i) := by
          dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          ring
        rw [this, hun_orth i, hbn_nxt i]; ring
      have hc2_du : dot2D (c2 - q i) (u i) = (2 / 3 : ℝ) * L i + (τ / 3) * dot2D (b (nxt i)) (u i) := by
        rw [hc2_sub]
        have : dot2D (((2 / 3 : ℝ) * L i) • u i + (τ / 3) • b (nxt i)) (u i) =
            (2 / 3 * L i) * dot2D (u i) (u i) + (τ / 3) * dot2D (b (nxt i)) (u i) := by
          dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          ring
        rw [this, hu_unit i]; ring
      have hc2_in_R : c2 ∈ R_i := by
        have ht := hτ_tang i
        have habs1 := neg_abs_le (dot2D (b (nxt i)) (u i))
        have habs2 := le_abs_self (dot2D (b (nxt i)) (u i))
        have habs0 := abs_nonneg (dot2D (b i) (u i))
        change L i / 4 < _ ∧ _ < 3 * L i / 4 ∧ 0 < _ ∧ _ < r_st
        rw [hc2_du, hc2_dn]
        exact ⟨by nlinarith [hτ_pos, hL_pos i], by nlinarith [hτ_pos, hL_pos i],
          by linarith, by linarith [hτ_rst, hr_st_pos]⟩
      have hc2_in_P : c2 ∈ P_strip i := by
        rw [hP_eq_pos i]
        have hD2 : 0 < det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
          rw [hDetT2 i]; exact mul_pos hτ_pos (hL_pos i)
        have hc2_hull : c2 ∈ triHull2D (T2 i) :=
          ((hTriBary (T2 i) hD2 c2).1).mpr ⟨1 / 3, 1 / 3, 1 / 3,
            by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
        exact ⟨Or.inr hc2_hull, by rw [hc2_dn]; linarith⟩
      have hw_c2 : wRay Q c2 = 0 := by
        rw [hWind.2.2.1 Q hnQ3 R_i hConvR.isPreconnected hDisjR c2 hc2_in_R _ hMinus_in_R]
        exact hw_minus_zero
      rw [hWind.2.2.1 Q hnQ3 (P_strip i) (hPreconnP i) Set.disjoint_sdiff_left p hp c2 hc2_in_P]
      exact hw_c2

    have hwRayTriExpand : ∀ (a β c x : ℝ × ℝ),
        wRay [a, β, c] x = edgeCrossInt a β x + edgeCrossInt β c x + edgeCrossInt c a x := by
      intro a β c x; simp [wRay, List.finRange_succ]; ring
    have hwRayTelescope : ∀ x : ℝ × ℝ,
        wRay C₂_rim x = wRay Q x +
          ∑ i : Fin Q.length, (wRay [q i, q' i, q' (nxt i)] x + wRay [q i, q' (nxt i), q (nxt i)] x) := by
      intro x
      have hwRim : wRay C₂_rim x = ∑ i : Fin Q.length, edgeCrossInt (q' i) (q' (nxt i)) x := by
        dsimp only [wRay]; rw [← Fin.sum_univ_def]
        let eLen : Fin C₂_rim.length ≃ Fin Q.length := finCongr hLenRim
        refine Finset.sum_equiv eLen (fun _ => by simp) ?_
        intro k _
        have h1 : C₂_rim[k.val]'k.isLt = q' (eLen k) := by
          rw [List.getElem_ofFn]; congr 1
        have h2 : C₂_rim[(k.val + 1) % C₂_rim.length]'(Nat.mod_lt _ (hLenRim ▸ hnQ_pos)) =
            q' (nxt (eLen k)) := by
          rw [List.getElem_ofFn]; congr 1; ext; dsimp only; rw [hModRim (k.val + 1), hNxtVal (eLen k)]; rfl
        rw [h1, h2]
      have hwQ : wRay Q x = ∑ i : Fin Q.length, edgeCrossInt (q i) (q (nxt i)) x := by
        dsimp only [wRay]; rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : Q[i.val]'i.isLt = q i := (hq_def i).symm
        have h2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hnQ_pos) = q (nxt i) := by
          rw [hq_def (nxt i)]; congr 1; exact (hNxtVal i).symm
        rw [h1, h2]
      have hTerm : ∀ i : Fin Q.length,
          wRay [q i, q' i, q' (nxt i)] x + wRay [q i, q' (nxt i), q (nxt i)] x =
            (edgeCrossInt (q' i) (q' (nxt i)) x - edgeCrossInt (q i) (q (nxt i)) x) +
            (edgeCrossInt (q i) (q' i) x - edgeCrossInt (q (nxt i)) (q' (nxt i)) x) := by
        intro i
        rw [hwRayTriExpand, hwRayTriExpand,
          hWind.1 (q' (nxt i)) (q i) x,
          hWind.1 (q' (nxt i)) (q (nxt i)) x,
          hWind.1 (q (nxt i)) (q i) x]
        ring
      have hSumRot : (∑ i : Fin Q.length, edgeCrossInt (q (nxt i)) (q' (nxt i)) x) =
          ∑ i : Fin Q.length, edgeCrossInt (q i) (q' i) x :=
        Finset.sum_equiv rotPerm (fun _ => by simp) (fun _ _ => rfl)
      rw [hwRim, hwQ]
      simp_rw [hTerm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hSumRot]
      abel

    let U_col : Set (ℝ × ℝ) := ⋃ i : Fin Q.length, Trap i
    have hUcolEqCollar : U_col = ⋃ T ∈ collarTris, triHull2D T := by
      ext p
      simp only [U_col, Trap, Set.mem_iUnion, Set.mem_union, hMemCollar]
      constructor
      · rintro ⟨i, hp1 | hp2⟩
        · exact ⟨T1 i, ⟨i, Or.inl rfl⟩, hp1⟩
        · exact ⟨T2 i, ⟨i, Or.inr rfl⟩, hp2⟩
      · rintro ⟨_, ⟨i, rfl | rfl⟩, hp⟩
        · exact ⟨i, Or.inl hp⟩
        · exact ⟨i, Or.inr hp⟩
    have hRimSubP : polyEdgeSet2D C₂_rim ⊆ ⋃ i : Fin Q.length, P_strip i := by
      intro p hp
      obtain ⟨k, hpk⟩ := Set.mem_iUnion.mp hp
      rw [hRimEdgeEq k] at hpk
      let i : Fin Q.length := ⟨k.val, hLenRim ▸ k.isLt⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [hP_eq_pos i]
      exact ⟨hSegRim_in_Trap i hpk, by rw [hRimEdgeHeight i p hpk]; exact hτ_pos⟩
    have hDisjP_DiskC2 : ∀ i : Fin Q.length, Disjoint (P_strip i) (jordanDisk2D C₂) := by
      intro i
      rw [Set.disjoint_left]
      intro p hpP hpD
      have hpNotEQ : p ∉ polyEdgeSet2D Q := hpP.2
      rcases hpD with hpEC2 | hpIC2
      · exact hpNotEQ (hEdgeQ.symm ▸ hpEC2)
      · have hw1 : wRay Q p = 1 := ((hwRayQ_iff p hpNotEQ).1).mp hpIC2
        have hw0 : wRay Q p = 0 := hwRayQ_zero_on_P i p hpP
        omega
    have hDisjRim_DiskC2 : Disjoint (polyEdgeSet2D C₂_rim) (jordanDisk2D C₂) := by
      rw [Set.disjoint_left]
      intro p hpR hpD
      obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp (hRimSubP hpR)
      exact Set.disjoint_left.mp (hDisjP_DiskC2 i) hpi hpD
    have hDisjUcol_IntC2 : Disjoint U_col (jordanInt2D C₂) := by
      rw [Set.disjoint_left]
      intro p hpU hpI
      obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
      have hpNotEQ : p ∉ polyEdgeSet2D Q := by rw [hEdgeQ]; exact hpI.1
      exact Set.disjoint_left.mp (hDisjP_DiskC2 i) ⟨hpi, hpNotEQ⟩ (Or.inr hpI)
    have hEdgeQ_sub_Ucol : polyEdgeSet2D C₂ ⊆ U_col := by
      rw [← hEdgeQ]
      intro p hpE
      obtain ⟨i, hpi_raw⟩ := Set.mem_iUnion.mp hpE
      have hpi : p ∈ segment ℝ (q i) (q (nxt i)) := by
        convert hpi_raw using 2
        · exact hq_def i
        · rw [hq_def (nxt i)]; congr 1; exact hNxtVal i
      exact Set.mem_iUnion.mpr ⟨i, hSegQ_in_Trap i hpi⟩
    have hRimSubUcol : polyEdgeSet2D C₂_rim ⊆ U_col :=
      Set.Subset.trans hRimSubP (Set.iUnion_mono fun _ => Set.sdiff_subset)

    have hOutZero : ∀ x : ℝ × ℝ, x ∉ jordanDisk2D C₂ ∪ U_col → wRay C₂_rim x = 0 := by
      intro x hxOut
      have hxNotD2 : x ∉ jordanDisk2D C₂ := fun h => hxOut (Or.inl h)
      have hxNotU : x ∉ U_col := fun h => hxOut (Or.inr h)
      have hxNotEQ : x ∉ polyEdgeSet2D Q := fun h => hxNotD2 (Or.inl (hEdgeQ ▸ h))
      have hxNotI2 : x ∉ jordanInt2D C₂ := fun h => hxNotD2 (Or.inr h)
      have hwQ0 : wRay Q x = 0 := by
        rcases (hwRayQ_iff x hxNotEQ).2 with h0 | h1
        · exact h0
        · exfalso; exact hxNotI2 (((hwRayQ_iff x hxNotEQ).1).mpr h1)
      have hTri0 : ∀ i : Fin Q.length,
          wRay [q i, q' i, q' (nxt i)] x + wRay [q i, q' (nxt i), q (nxt i)] x = 0 := by
        intro i
        have hx1 : x ∉ triHull2D (T1 i) := fun h => hxNotU (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩)
        have hx2 : x ∉ triHull2D (T2 i) := fun h => hxNotU (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)
        have hD1 : 0 < ((1 : ℤ) : ℝ) * det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) := by
          rw [Int.cast_one, one_mul, hDetT1 i]; exact mul_pos hτ_pos (hL'_pos i)
        have hD2 : 0 < ((1 : ℤ) : ℝ) * det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
          rw [Int.cast_one, one_mul, hDetT2 i]; exact mul_pos hτ_pos (hL_pos i)
        have hw1 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD1).1 x hx1
        have hw2 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD2).1 x hx2
        dsimp only [T1, T2] at hw1 hw2
        omega
      rw [hwRayTelescope x, hwQ0, Finset.sum_eq_zero (fun i _ => hTri0 i), add_zero]

    have hIntC2SubRim : jordanInt2D C₂ ⊆ jordanInt2D C₂_rim := by
      intro x hxI
      have hxNotRim : x ∉ polyEdgeSet2D C₂_rim :=
        fun hR => Set.disjoint_left.mp hDisjRim_DiskC2 hR (Or.inr hxI)
      have hxNotU : x ∉ U_col := fun hU => Set.disjoint_left.mp hDisjUcol_IntC2 hU hxI
      have hxNotEQ : x ∉ polyEdgeSet2D Q := by rw [hEdgeQ]; exact hxI.1
      have hwQ1 : wRay Q x = 1 := ((hwRayQ_iff x hxNotEQ).1).mp hxI
      have hTri0 : ∀ i : Fin Q.length,
          wRay [q i, q' i, q' (nxt i)] x + wRay [q i, q' (nxt i), q (nxt i)] x = 0 := by
        intro i
        have hx1 : x ∉ triHull2D (T1 i) := fun h => hxNotU (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩)
        have hx2 : x ∉ triHull2D (T2 i) := fun h => hxNotU (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)
        have hD1 : 0 < ((1 : ℤ) : ℝ) * det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) := by
          rw [Int.cast_one, one_mul, hDetT1 i]; exact mul_pos hτ_pos (hL'_pos i)
        have hD2 : 0 < ((1 : ℤ) : ℝ) * det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
          rw [Int.cast_one, one_mul, hDetT2 i]; exact mul_pos hτ_pos (hL_pos i)
        have hw1 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD1).1 x hx1
        have hw2 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD2).1 x hx2
        dsimp only [T1, T2] at hw1 hw2
        omega
      refine ⟨hxNotRim, ?_⟩
      rw [hwRayTelescope x, hwQ1, Finset.sum_eq_zero (fun i _ => hTri0 i)]
      decide

    have hTriCentroidInt : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ((1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2) ∈ triInt2D T := by
      intro T hD
      let A := T.1; let B := T.2.1; let C := T.2.2
      let c := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      have hc_hull : c ∈ triHull2D T :=
        ((hTriBary T hD c).1).mpr ⟨1 / 3, 1 / 3, 1 / 3,
          by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      refine ⟨hc_hull, ?_⟩
      have hSegZero : ∀ (U V z : ℝ × ℝ), z ∈ segment ℝ U V →
          dot2D ((V - U).2, -(V - U).1) z = dot2D ((V - U).2, -(V - U).1) U := by
        rintro U V z ⟨a, β, _, _, hab, rfl⟩
        have ha_eq : a = 1 - β := by linarith
        rw [ha_eq]; dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
      rintro ((hAB | hBC) | hCA)
      · have := hSegZero A B c hAB
        dsimp only [c, A, B, C, dot2D, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hD this
        linarith
      · have := hSegZero B C c hBC
        dsimp only [c, A, B, C, dot2D, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hD this
        linarith
      · have := hSegZero C A c hCA
        dsimp only [c, A, B, C, dot2D, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hD this
        linarith

    have hUcolDiffSubRim : U_col \ polyEdgeSet2D C₂_rim ⊆ jordanInt2D C₂_rim := by
      rintro x ⟨hxU, hxNotRim⟩
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
      have hD1 : 0 < det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) := by
        rw [hDetT1 i]; exact mul_pos hτ_pos (hL'_pos i)
      have hD2 : 0 < det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
        rw [hDetT2 i]; exact mul_pos hτ_pos (hL_pos i)
      have hCentOtherTrap : ∀ (c : ℝ × ℝ),
          c ∈ triInt2D (T1 i) ∪ triInt2D (T2 i) →
          ∀ j : Fin Q.length, j ≠ i → c ∉ Trap j := by
        intro c hc_int j hji hcj
        have hci_trap : c ∈ Trap i := by
          rcases hc_int with h | h <;> [exact Or.inl h.1; exact Or.inr h.1]
        by_cases h12 : (i.val + 1) % Q.length = j.val
        · have hj_eq : j = nxt i := Fin.ext ((hNxtVal i).trans h12).symm
          rw [hj_eq] at hcj
          linarith [(hEllLeft i c).2 hc_int, ((hEllRight (nxt i) c).1 hcj).1]
        · by_cases h21 : (j.val + 1) % Q.length = i.val
          · have hi_eq : i = nxt j := Fin.ext ((hNxtVal j).trans h21).symm
            rw [hi_eq] at hc_int
            linarith [(hEllRight (nxt j) c).2 hc_int, ((hEllLeft j c).1 hcj).1]
          · exact Set.disjoint_left.mp
              (hTrapDisjNonAdj i j (fun hv => hji (Fin.ext hv).symm) h12 h21) hci_trap hcj
      have hSegAvoidRim : ∀ (c : ℝ × ℝ),
          c ∈ triInt2D (T1 i) ∪ triInt2D (T2 i) →
          dot2D (c - q i) (nrm i) < τ →
          segment ℝ x c ⊆ Trap i →
          Disjoint (segment ℝ x c) (polyEdgeSet2D C₂_rim) := by
        intro c hc_int hc_ht hSegInTrap
        rw [Set.disjoint_left]
        rintro y ⟨a, β, ha, hβ, hab, rfl⟩ hyRim
        have hy_seg : a • x + β • c ∈ segment ℝ x c := ⟨a, β, ha, hβ, hab, rfl⟩
        have hyi_trap : a • x + β • c ∈ Trap i := hSegInTrap hy_seg
        rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have ha1 : a = 1 := by linarith
          rw [ha1, one_smul, zero_smul, add_zero] at hyRim
          exact hxNotRim hyRim
        · obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hyRim
          rw [hRimEdgeEq k] at hyk
          let j : Fin Q.length := ⟨k.val, hLenRim ▸ k.isLt⟩
          have hyj_trap : a • x + β • c ∈ Trap j := hSegRim_in_Trap j hyk
          by_cases hji : j = i
          · subst hji
            have hht_eq : dot2D ((a • x + β • c) - q j) (nrm j) = τ := hRimEdgeHeight j _ hyk
            have hx_le := (hTrapProj j x hxi).2.2.1
            rw [hDotComb2 (nrm j) (q j) a β x c hab] at hht_eq
            nlinarith
          · by_cases h12 : (i.val + 1) % Q.length = j.val
            · have hj_eq : j = nxt i := Fin.ext ((hNxtVal i).trans h12).symm
              rw [hj_eq] at hyj_trap
              have hge := ((hEllRight (nxt i) _).1 hyj_trap).1
              have hx_le := ((hEllLeft i x).1 hxi).1
              have hc_lt := (hEllLeft i c).2 hc_int
              rw [hEllComb2 (nxt i) a β x c hab] at hge
              nlinarith
            · by_cases h21 : (j.val + 1) % Q.length = i.val
              · have hi_eq : i = nxt j := Fin.ext ((hNxtVal j).trans h21).symm
                have hle := ((hEllLeft j _).1 hyj_trap).1
                have hx_ge := ((hEllRight i x).1 hxi).1
                have hc_gt := (hEllRight i c).2 hc_int
                rw [hi_eq] at hx_ge hc_gt
                rw [hEllComb2 (nxt j) a β x c hab] at hle
                nlinarith
              · exact Set.disjoint_left.mp
                  (hTrapDisjNonAdj i j (fun hv => hji (Fin.ext hv).symm) h12 h21) hyi_trap hyj_trap
      have hD1' : 0 < ((1 : ℤ) : ℝ) * det2D ((T1 i).2.1 - (T1 i).1) ((T1 i).2.2 - (T1 i).1) := by
        rw [Int.cast_one, one_mul]; exact hD1
      have hD2' : 0 < ((1 : ℤ) : ℝ) * det2D ((T2 i).2.1 - (T2 i).1) ((T2 i).2.2 - (T2 i).1) := by
        rw [Int.cast_one, one_mul]; exact hD2
      have hLenRim3 : 3 ≤ C₂_rim.length := by rw [hLenRim]; exact hnQ3
      rcases hxi with hx1 | hx2
      · let c1 : ℝ × ℝ := (1 / 3 : ℝ) • (T1 i).1 + (1 / 3 : ℝ) • (T1 i).2.1 + (1 / 3 : ℝ) • (T1 i).2.2
        have hc1_int : c1 ∈ triInt2D (T1 i) := hTriCentroidInt (T1 i) hD1
        have hc1_ht : dot2D (c1 - q i) (nrm i) = 2 * τ / 3 := by
          have hsub : c1 - q i = ((1 / 3 : ℝ) * L i) • u i + (τ / 3) • b i + (τ / 3) • b (nxt i) := by
            dsimp only [c1, T1, q']; rw [hq_step i]; ext <;> { simp; ring }
          rw [hsub]
          have hlin : dot2D (((1 / 3 : ℝ) * L i) • u i + (τ / 3) • b i + (τ / 3) • b (nxt i)) (nrm i) =
              (1 / 3 * L i) * dot2D (u i) (nrm i) + (τ / 3) * dot2D (b i) (nrm i) +
              (τ / 3) * dot2D (b (nxt i)) (nrm i) := by
            dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          rw [hlin, hun_orth i, hbn_cur i, hbn_nxt i]; ring
        have hc1_P : c1 ∈ P_strip i := by
          rw [hP_eq_pos i]; exact ⟨Or.inl hc1_int.1, by rw [hc1_ht]; linarith⟩
        have hc1_notT2 : c1 ∉ triHull2D (T2 i) := by
          intro h2
          linarith [(hDiagSep i c1).2.1 hc1_int, (hDiagSep i c1).2.2.1 h2]
        have hw_c1 : wRay C₂_rim c1 = 1 := by
          have hwQ0 : wRay Q c1 = 0 := hwRayQ_zero_on_P i c1 hc1_P
          have hwT1 : wRay [q i, q' i, q' (nxt i)] c1 = 1 :=
            (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD1').2.1 c1 hc1_int
          have hwT2 : wRay [q i, q' (nxt i), q (nxt i)] c1 = 0 :=
            (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD2').1 c1 hc1_notT2
          have hOth0 : ∀ j ∈ Finset.univ.erase i,
              wRay [q j, q' j, q' (nxt j)] c1 + wRay [q j, q' (nxt j), q (nxt j)] c1 = 0 := by
            intro j hj
            have hnotJ := hCentOtherTrap c1 (Or.inl hc1_int) j (Finset.mem_erase.mp hj).1
            have hDj1 : 0 < ((1 : ℤ) : ℝ) * det2D ((T1 j).2.1 - (T1 j).1) ((T1 j).2.2 - (T1 j).1) := by
              rw [Int.cast_one, one_mul, hDetT1 j]; exact mul_pos hτ_pos (hL'_pos j)
            have hDj2 : 0 < ((1 : ℤ) : ℝ) * det2D ((T2 j).2.1 - (T2 j).1) ((T2 j).2.2 - (T2 j).1) := by
              rw [Int.cast_one, one_mul, hDetT2 j]; exact mul_pos hτ_pos (hL_pos j)
            have hwj1 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hDj1).1 c1 (fun h => hnotJ (Or.inl h))
            have hwj2 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hDj2).1 c1 (fun h => hnotJ (Or.inr h))
            dsimp only [T1, T2] at hwj1 hwj2; omega
          rw [hwRayTelescope c1, hwQ0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Finset.sum_eq_zero hOth0, hwT1, hwT2]
          decide
        have hSegSub : segment ℝ x c1 ⊆ Trap i := by
          rintro y ⟨a, β, ha, hβ, hab, rfl⟩
          exact Or.inl ((convex_convexHull ℝ _) hx1 hc1_int.1 ha hβ hab)
        have hDisjSeg := hSegAvoidRim c1 (Or.inl hc1_int) (by rw [hc1_ht]; linarith) hSegSub
        have hw_eq := hWind.2.2.1 C₂_rim hLenRim3 (segment ℝ x c1) (convex_segment x c1).isPreconnected
          hDisjSeg x (left_mem_segment ℝ x c1) c1 (right_mem_segment ℝ x c1)
        exact ⟨hxNotRim, by rw [hw_eq, hw_c1]; decide⟩
      · let c2 : ℝ × ℝ := (1 / 3 : ℝ) • (T2 i).1 + (1 / 3 : ℝ) • (T2 i).2.1 + (1 / 3 : ℝ) • (T2 i).2.2
        have hc2_int : c2 ∈ triInt2D (T2 i) := hTriCentroidInt (T2 i) hD2
        have hc2_ht : dot2D (c2 - q i) (nrm i) = τ / 3 := by
          have hsub : c2 - q i = ((2 / 3 : ℝ) * L i) • u i + (τ / 3) • b (nxt i) := by
            dsimp only [c2, T2, q']; rw [hq_step i]; ext <;> { simp; ring }
          rw [hsub]
          have hlin : dot2D (((2 / 3 : ℝ) * L i) • u i + (τ / 3) • b (nxt i)) (nrm i) =
              (2 / 3 * L i) * dot2D (u i) (nrm i) + (τ / 3) * dot2D (b (nxt i)) (nrm i) := by
            dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
            ring
          rw [hlin, hun_orth i, hbn_nxt i]; ring
        have hc2_P : c2 ∈ P_strip i := by
          rw [hP_eq_pos i]; exact ⟨Or.inr hc2_int.1, by rw [hc2_ht]; linarith⟩
        have hc2_notT1 : c2 ∉ triHull2D (T1 i) := by
          intro h1
          linarith [(hDiagSep i c2).2.2.2 hc2_int, (hDiagSep i c2).1 h1]
        have hw_c2 : wRay C₂_rim c2 = 1 := by
          have hwQ0 : wRay Q c2 = 0 := hwRayQ_zero_on_P i c2 hc2_P
          have hwT1 : wRay [q i, q' i, q' (nxt i)] c2 = 0 :=
            (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD1').1 c2 hc2_notT1
          have hwT2 : wRay [q i, q' (nxt i), q (nxt i)] c2 = 1 :=
            (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hD2').2.1 c2 hc2_int
          have hOth0 : ∀ j ∈ Finset.univ.erase i,
              wRay [q j, q' j, q' (nxt j)] c2 + wRay [q j, q' (nxt j), q (nxt j)] c2 = 0 := by
            intro j hj
            have hnotJ := hCentOtherTrap c2 (Or.inr hc2_int) j (Finset.mem_erase.mp hj).1
            have hDj1 : 0 < ((1 : ℤ) : ℝ) * det2D ((T1 j).2.1 - (T1 j).1) ((T1 j).2.2 - (T1 j).1) := by
              rw [Int.cast_one, one_mul, hDetT1 j]; exact mul_pos hτ_pos (hL'_pos j)
            have hDj2 : 0 < ((1 : ℤ) : ℝ) * det2D ((T2 j).2.1 - (T2 j).1) ((T2 j).2.2 - (T2 j).1) := by
              rw [Int.cast_one, one_mul, hDetT2 j]; exact mul_pos hτ_pos (hL_pos j)
            have hwj1 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hDj1).1 c2 (fun h => hnotJ (Or.inl h))
            have hwj2 := (hWind.2.2.2.2.1 _ _ _ 1 (Or.inl rfl) hDj2).1 c2 (fun h => hnotJ (Or.inr h))
            dsimp only [T1, T2] at hwj1 hwj2; omega
          rw [hwRayTelescope c2, hwQ0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Finset.sum_eq_zero hOth0, hwT1, hwT2]
          decide
        have hSegSub : segment ℝ x c2 ⊆ Trap i := by
          rintro y ⟨a, β, ha, hβ, hab, rfl⟩
          exact Or.inr ((convex_convexHull ℝ _) hx2 hc2_int.1 ha hβ hab)
        have hDisjSeg := hSegAvoidRim c2 (Or.inr hc2_int) (by rw [hc2_ht]; linarith) hSegSub
        have hw_eq := hWind.2.2.1 C₂_rim hLenRim3 (segment ℝ x c2) (convex_segment x c2).isPreconnected
          hDisjSeg x (left_mem_segment ℝ x c2) c2 (right_mem_segment ℝ x c2)
        exact ⟨hxNotRim, by rw [hw_eq, hw_c2]; decide⟩

    have hJordanIntRimEq :
        jordanInt2D C₂_rim = jordanInt2D C₂ ∪ (U_col \ polyEdgeSet2D C₂_rim) := by
      refine Set.Subset.antisymm ?_ (Set.union_subset hIntC2SubRim hUcolDiffSubRim)
      rintro x ⟨hxNotRim, hwNe0⟩
      have hxIn : x ∈ jordanDisk2D C₂ ∪ U_col := by
        by_contra hxOut
        exact hwNe0 (hOutZero x hxOut)
      rcases hxIn with (hxEC2 | hxIC2) | hxU
      · exact Or.inr ⟨hEdgeQ_sub_Ucol hxEC2, hxNotRim⟩
      · exact Or.inl hxIC2
      · exact Or.inr ⟨hxU, hxNotRim⟩
    have hJordanDiskRimEq : jordanDisk2D C₂_rim = jordanDisk2D C₂ ∪ U_col := by
      dsimp only [jordanDisk2D]
      rw [hJordanIntRimEq]
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro (hxR | hxIC2 | ⟨hxU, _⟩)
        · exact Or.inr (hRimSubUcol hxR)
        · exact Or.inl (Or.inr hxIC2)
        · exact Or.inr hxU
      · rintro ((hxEC2 | hxIC2) | hxU)
        · exact Or.inr (Or.inr ⟨hEdgeQ_sub_Ucol hxEC2,
            fun hxR => Set.disjoint_left.mp hDisjRim_DiskC2 hxR (Or.inl hxEC2)⟩)
        · exact Or.inr (Or.inl hxIC2)
        · by_cases hxR : x ∈ polyEdgeSet2D C₂_rim
          · exact Or.inl hxR
          · exact Or.inr (Or.inr ⟨hxU, hxR⟩)
    have hCompRimDisk : IsCompact (jordanDisk2D C₂_rim) := by
      rw [hJordanDiskRimEq, hUcolEqCollar]
      exact hCompC2.union ((List.finite_toSet collarTris).isCompact_biUnion fun T _ => hCompTri T)
    have hOpenRimInt : IsOpen (jordanInt2D C₂_rim) := by
      have hCompRimEdge : IsCompact (polyEdgeSet2D C₂_rim) :=
        isCompact_iUnion fun k => hCompSeg _ _
      have hOpenCompl : IsOpen (polyEdgeSet2D C₂_rim)ᶜ := hCompRimEdge.isClosed.isOpen_compl
      rw [Metric.isOpen_iff]
      rintro x ⟨hxNotRim, hwNe0⟩
      obtain ⟨r, hr, hBallCompl⟩ := Metric.isOpen_iff.mp hOpenCompl x hxNotRim
      refine ⟨r, hr, ?_⟩
      intro y hy
      have hyNotRim : y ∉ polyEdgeSet2D C₂_rim := hBallCompl hy
      have hDisjBall : Disjoint (Metric.ball x r) (polyEdgeSet2D C₂_rim) :=
        Set.disjoint_left.mpr fun z hz hzR => (hBallCompl hz) hzR
      have hLenRim3 : 3 ≤ C₂_rim.length := by rw [hLenRim]; exact hnQ3
      have hw_eq := hWind.2.2.1 C₂_rim hLenRim3 (Metric.ball x r) (convex_ball x r).isPreconnected
        hDisjBall y hy x (Metric.mem_ball_self hr)
      exact ⟨hyNotRim, by rw [hw_eq]; exact hwNe0⟩
    have hDiskC2SubIntRim : jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim := by
      rintro x (hxEC2 | hxIC2)
      · exact hUcolDiffSubRim ⟨hEdgeQ_sub_Ucol hxEC2,
          fun hxR => Set.disjoint_left.mp hDisjRim_DiskC2 hxR (Or.inl hxEC2)⟩
      · exact hIntC2SubRim hxIC2
    have hCollarEqUcol : jordanDisk2D C₂_rim \ jordanInt2D C₂ = U_col := by
      rw [hJordanDiskRimEq]
      ext x
      simp only [jordanDisk2D, Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨(hxEC2 | hxIC2) | hxU, hxNotIC2⟩
        · exact hEdgeQ_sub_Ucol hxEC2
        · exact absurd hxIC2 hxNotIC2
        · exact hxU
      · intro hxU
        exact ⟨Or.inr hxU, fun hxIC2 => Set.disjoint_left.mp hDisjUcol_IntC2 hxU hxIC2⟩
    have hPuncCollarEq :
        (jordanDisk2D C₂_rim \ jordanInt2D C₂) \ polyEdgeSet2D C₂ =
          ⋃ i : Fin Q.length, P_strip i := by
      rw [hCollarEqUcol, ← hEdgeQ]
      ext x
      simp [U_col, P_strip]
    have hCollarCloseEdge : ∀ p ∈ U_col, ∃ q₂ ∈ polyEdgeSet2D C₂,
        ‖mkCubePt p 0 - mkCubePt q₂ 0‖ < r_rim := by
      intro p hpU
      obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
      obtain ⟨q₂, hq₂_seg, hd_lt⟩ := (hTrapProj i p hpi).1
      refine ⟨q₂, ?_, by linarith [hτ_rim, hr_rim]⟩
      rw [← hEdgeQ]
      exact hEdgeQ_seg i hq₂_seg

    refine ⟨C₂_rim, collarTris, hSimpRim, hCompRimDisk, hOpenRimInt, hDiskC2SubIntRim,
      ?_, ?_, ?_, ?_, ?_, hDetCollar, hDisjCollarTris⟩
    · intro p hp
      rw [hJordanDiskRimEq] at hp
      rcases hp with hpD2 | hpU
      · exact ⟨p, hpD2, by rw [sub_self, norm_zero]; exact hr_rim⟩
      · obtain ⟨q₂, hq₂, hd⟩ := hCollarCloseEdge p hpU
        exact ⟨q₂, Or.inl hq₂, hd⟩
    · intro p hp
      rw [hCollarEqUcol] at hp
      exact hCollarCloseEdge p hp
    · rw [hPuncCollarEq]
      exact ⟨q' ⟨0, hnQ_pos⟩, Set.mem_iUnion.mpr ⟨⟨0, hnQ_pos⟩, (hq'_in_P ⟨0, hnQ_pos⟩).1⟩⟩
    · rw [hPuncCollarEq]
      exact hPreconnUnionP
    · rw [hCollarEqUcol, hUcolEqCollar]
  intro M V F r_loc hValidV hBic hSurj C₁ C₂ d_sep
    _hSimpC1 _hNodupC1 hSimpC2 hNodupC2
    hSubC1 hSubC2 hCompC1 hCompC2 _hOpenC1 hOpenC2 hNeIntC1 hNeIntC2
    hMatch12 hMatch21 hInjC1 hInjE2 hDichot12 hUniqueOutsideE2
    hd_sep hC2_margin hNoSing_near_C2
  have ⟨hr_loc, hContF, hMapsF, _, _, hLocInj⟩ := hBic
  have hContMk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp only [mkCubePt, BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hNeD1 : (jordanDisk2D C₁).Nonempty := hNeIntC1.mono Set.subset_union_right
  have hNeD2 : (jordanDisk2D C₂).Nonempty := hNeIntC2.mono Set.subset_union_right
  have hNeE2 : (polyEdgeSet2D C₂).Nonempty := by
    let i0 : Fin C₂.length := ⟨0, by linarith [hSimpC2.1]⟩
    exact ⟨C₂[i0.val]'i0.isLt, Set.mem_iUnion.mpr ⟨i0, left_mem_segment ℝ _ _⟩⟩
  have hCompE2 : IsCompact (polyEdgeSet2D C₂) := by
    have hEq : polyEdgeSet2D C₂ = ⋃ i ∈ (Finset.univ : Finset (Fin C₂.length)),
        segment ℝ (C₂[i.val]'i.isLt)
          (C₂[(i.val + 1) % C₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      ext p; simp [polyEdgeSet2D]
    rw [hEq]
    refine Finset.univ.isCompact_biUnion fun i _ => ?_
    rw [← convexHull_pair]
    exact (Set.toFinite _).isCompact_convexHull ℝ
  have hMatch21_D1 : ∀ q ∈ polyEdgeSet2D C₂, ∃ p ∈ jordanDisk2D C₁,
      F (mkCubePt p 0) = F (mkCubePt q 0) :=
    fun q hq => let ⟨p, hp, hEq⟩ := hMatch21 q hq; ⟨p, Or.inl hp, hEq⟩
  obtain ⟨r_out, η_out, r_pull, d_12,
      hr_out, hη_out_pos, hη_out_lt1, hr_pull, hd_12,
      hU1_in_open, hCompP1out, hP1outSubCube, hInjP1out,
      hOutSubI2, hOutSepD2, hInjPull, hImgPull, hPostCollar⟩ :=
    h_s5 V.carrier F r_loc
      (jordanDisk2D C₁) (jordanDisk2D C₂) (jordanInt2D C₂) (polyEdgeSet2D C₂)
      hr_loc hContF hMapsF hLocInj hSurj
      hNeD1 hCompC1 hSubC1
      hNeD2 hCompC2 hOpenC2 Set.subset_union_right
      hNeE2 hCompE2 Set.subset_union_left hSubC2
      hMatch21_D1 hInjC1 hInjE2 hDichot12 hUniqueOutsideE2
  let U₁_out : Set (ℝ × ℝ) := ocNhdDisk2D (jordanDisk2D C₁) r_out
  let P₁_out : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
  let r_rim : ℝ := min d_sep (min (r_pull / 2) d_12)
  have hr_rim : 0 < r_rim := lt_min hd_sep (lt_min (by linarith) hd_12)
  have hr_rim_le_sep : r_rim ≤ d_sep := min_le_left _ _
  have hr_rim_le_pull : r_rim ≤ r_pull / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_rim_le_d12 : r_rim ≤ d_12 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨C₂_rim, collarTris,
      hSimpRim, hCompRim, hOpenRim, hSubDiskInRim,
      hDistRimDisk, hDistColEdge, hNeColStrict, hPreconnColStrict,
      hColEqTris, hDetTris, hDisjTris⟩ :=
    h_s3 C₂ r_rim hSimpC2 hNodupC2 hCompC2 hOpenC2 hr_rim
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  have hCompBcol2 : IsCompact B_col2 := hCompRim.diff hOpenC2
  have hRimNearD2 : ∀ q ∈ jordanDisk2D C₂_rim, ∃ q₂ ∈ jordanDisk2D C₂,
      ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < d_sep := by
    intro q hq
    obtain ⟨q₂, hq₂, hlt⟩ := hDistRimDisk q hq
    exact ⟨q₂, hq₂, lt_of_lt_of_le hlt hr_rim_le_sep⟩
  have hDisjU1Bcol : Disjoint U₁_out B_col2 := by
    rw [Set.disjoint_left]
    intro p hpU hpB
    rcases hDichot12 with hSub12 | hDisj12
    · exact hpB.2 (hOutSubI2 hSub12 hpU)
    · obtain ⟨q₂, hq₂, hlt⟩ := hDistColEdge p hpB
      have hge := hOutSepD2 hDisj12 p hpU q₂ (Or.inl hq₂)
      linarith
  obtain ⟨r_U1, η_in, hr_U1, hr_U1_le_out, hη_in, hη_in_le_out, hFarNoHit⟩ :=
    hPostCollar (jordanInt2D C₂_rim) hOpenRim (Set.Subset.trans Set.subset_union_left hSubDiskInRim)
  let U₁_in : Set (ℝ × ℝ) := ocNhdDisk2D (jordanDisk2D C₁) r_U1
  have hU1_in_sub_out : U₁_in ⊆ U₁_out :=
    fun _ ⟨p₀, hp₀, hd⟩ => ⟨p₀, hp₀, le_trans hd hr_U1_le_out⟩
  let ε₀ : ℝ := min (η_in / 4) (r_pull / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hε₀_le_η : ε₀ ≤ η_in / 4 := min_le_left _ _
  have hε₀_le_pull : ε₀ ≤ r_pull / 2 := min_le_right _ _
  let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
  obtain ⟨cells_col2, hPartTris⟩ :=
    h_s4 collarTris ε₀ hε₀_pos hDetTris hDisjTris
  have hPartCol2 : IsPolyCellPartition W_col2 cells_col2 := by
    rwa [← hColEqTris] at hPartTris
  have hCoordLeNorm : ∀ (p q : ℝ × ℝ),
      |p.1 - q.1| ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      |p.2 - q.2| ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ := by
    intro p q
    have h0 := PiLp.norm_apply_le (mkCubePt p 0 - mkCubePt q 0) 0
    have h1 := PiLp.norm_apply_le (mkCubePt p 0 - mkCubePt q 0) 1
    rw [Real.norm_eq_abs] at h0 h1
    exact ⟨h0, h1⟩
  have hBcol2InSq : ∀ q ∈ B_col2, q ∈ closedSquare2 1 := by
    intro q hq
    obtain ⟨q₂, hq₂, hlt⟩ := hDistColEdge q hq
    obtain ⟨hm1, hm2⟩ := hC2_margin q₂ (Or.inl hq₂)
    obtain ⟨hc1, hc2⟩ := hCoordLeNorm q q₂
    have hlt1 : |q.1 - q₂.1| < d_sep := lt_of_le_of_lt hc1 (lt_of_lt_of_le hlt hr_rim_le_sep)
    have hlt2 : |q.2 - q₂.2| < d_sep := lt_of_le_of_lt hc2 (lt_of_lt_of_le hlt hr_rim_le_sep)
    rcases abs_lt.mp hlt1 with ⟨a1, b1⟩
    rcases abs_lt.mp hlt2 with ⟨a2, b2⟩
    rcases abs_le.mp hm1 with ⟨c1, d1⟩
    rcases abs_le.mp hm2 with ⟨c2, d2⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hW_in_Pull : ∀ y ∈ W_col2,
      y ∈ closedCube3 1 ∧ ∃ q₂ ∈ polyEdgeSet2D C₂, ‖y - mkCubePt q₂ 0‖ ≤ r_pull := by
    intro y ⟨hyB, hyz⟩
    have hsq := hBcol2InSq (y 0, y 1) hyB
    have hy_cube : y ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · exact hsq.1
      · exact hsq.2
      · change |y 2| ≤ 1; linarith
    obtain ⟨q₂, hq₂, hlt⟩ := hDistColEdge (y 0, y 1) hyB
    have hsplit : y - mkCubePt q₂ 0 =
        (mkCubePt (y 0, y 1) 0 - mkCubePt q₂ 0) + BraidClosure.mkR3 0 0 (y 2) := by
      ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
    have hnorm_z : ‖BraidClosure.mkR3 0 0 (y 2)‖ = |y 2| := by
      have hsqz := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (BraidClosure.mkR3 0 0 (y 2))
      rw [Fin.sum_univ_three] at hsqz
      have h0 : ‖(BraidClosure.mkR3 0 0 (y 2)).ofLp 0‖ ^ 2 = 0 := by
        change |(0 : ℝ)| ^ 2 = 0; norm_num
      have h1 : ‖(BraidClosure.mkR3 0 0 (y 2)).ofLp 1‖ ^ 2 = 0 := by
        change |(0 : ℝ)| ^ 2 = 0; norm_num
      have h2 : ‖(BraidClosure.mkR3 0 0 (y 2)).ofLp 2‖ ^ 2 = |y 2| ^ 2 := rfl
      rw [h0, h1, h2] at hsqz
      nlinarith [norm_nonneg (BraidClosure.mkR3 0 0 (y 2)), abs_nonneg (y 2)]
    have htri : ‖y - mkCubePt q₂ 0‖ ≤
        ‖mkCubePt (y 0, y 1) 0 - mkCubePt q₂ 0‖ + |y 2| := by
      rw [hsplit, ← hnorm_z]
      exact norm_add_le _ _
    exact ⟨hy_cube, q₂, hq₂, by linarith⟩
  have hWSubCube : W_col2 ⊆ closedCube3 1 := fun y hy => (hW_in_Pull y hy).1
  have hInjFW : Set.InjOn F W_col2 := hInjPull.mono hW_in_Pull
  have hImgWSub : F '' W_col2 ⊆ F '' P₁_out := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyc, hex⟩ := hW_in_Pull y hy
    exact hImgPull y hyc hex
  obtain ⟨Φ₂₁, hPA_Φ, hInj_Φ, hMaps_Φ, hFEq_Φ⟩ :=
    h_s6 M V F r_loc P₁_out W_col2 cells_col2
      hValidV hBic hCompP1out hP1outSubCube hInjP1out hWSubCube hPartCol2 hInjFW hImgWSub
  have hE2_in_Bcol2 : polyEdgeSet2D C₂ ⊆ B_col2 :=
    fun q hq => ⟨Or.inr (hSubDiskInRim (Or.inl hq)), fun hInt => hInt.1 hq⟩
  have hMkE2_in_W : ∀ q ∈ polyEdgeSet2D C₂, mkCubePt q 0 ∈ W_col2 := by
    intro q hq
    refine ⟨hE2_in_Bcol2 hq, ?_⟩
    change |(0 : ℝ)| ≤ ε₀
    rw [abs_zero]
    exact le_of_lt hε₀_pos
  have hMkD1_in_P1 : ∀ p ∈ jordanDisk2D C₁, mkCubePt p 0 ∈ P₁_out := by
    intro p hp
    refine ⟨⟨p, hp, ?_⟩, ?_⟩
    · change ‖mkCubePt p 0 - mkCubePt p 0‖ ≤ r_out
      rw [sub_self, norm_zero]; exact le_of_lt hr_out
    · change |(0 : ℝ)| ≤ η_out; rw [abs_zero]; exact le_of_lt hη_out_pos
  have hImgCircles :
      Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} =
      {mkCubePt p 0 | p ∈ polyEdgeSet2D C₁} := by
    ext x
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨p, hp, hFp⟩ := hMatch21 q hq
      have hyW : mkCubePt q 0 ∈ W_col2 := hMkE2_in_W q hq
      have hΦP1 : Φ₂₁ (mkCubePt q 0) ∈ P₁_out := hMaps_Φ hyW
      have hpP1 : mkCubePt p 0 ∈ P₁_out := hMkD1_in_P1 p (Or.inl hp)
      have hFeq : F (Φ₂₁ (mkCubePt q 0)) = F (mkCubePt p 0) :=
        (hFEq_Φ (mkCubePt q 0) hyW).trans hFp.symm
      exact ⟨p, hp, (hInjP1out hΦP1 hpP1 hFeq).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hFq⟩ := hMatch12 p hp
      have hyW : mkCubePt q 0 ∈ W_col2 := hMkE2_in_W q hq
      have hΦP1 : Φ₂₁ (mkCubePt q 0) ∈ P₁_out := hMaps_Φ hyW
      have hpP1 : mkCubePt p 0 ∈ P₁_out := hMkD1_in_P1 p (Or.inl hp)
      have hFeq : F (Φ₂₁ (mkCubePt q 0)) = F (mkCubePt p 0) :=
        (hFEq_Φ (mkCubePt q 0) hyW).trans hFq.symm
      exact ⟨mkCubePt q 0, ⟨q, hq, rfl⟩, hInjP1out hΦP1 hpP1 hFeq⟩
  let S_strict : Set (ℝ × ℝ) := B_col2 \ polyEdgeSet2D C₂
  let h_z : ℝ × ℝ → ℝ := fun q => (Φ₂₁ (mkCubePt q 0)) 2
  have hz_ne_zero : ∀ q ∈ S_strict, h_z q ≠ 0 := by
    intro q ⟨hqB, hqNotE2⟩ hz0
    have hyW : mkCubePt q 0 ∈ W_col2 := by
      refine ⟨hqB, ?_⟩
      change |(0 : ℝ)| ≤ ε₀; rw [abs_zero]; exact le_of_lt hε₀_pos
    have hΦP1 : Φ₂₁ (mkCubePt q 0) ∈ P₁_out := hMaps_Φ hyW
    let p₁ : ℝ × ℝ := ((Φ₂₁ (mkCubePt q 0)) 0, (Φ₂₁ (mkCubePt q 0)) 1)
    have hp₁U : p₁ ∈ U₁_out := hΦP1.1
    have hp₁_sq : p₁ ∈ closedSquare2 1 := by
      obtain ⟨h0, h1⟩ := hU1_in_open hp₁U
      exact ⟨le_of_lt h0, le_of_lt h1⟩
    have hΦ_eq_mk : Φ₂₁ (mkCubePt q 0) = mkCubePt p₁ 0 := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hz0
    have hp₁_ne_q : p₁ ≠ q := fun heq => Set.disjoint_left.mp hDisjU1Bcol hp₁U (heq ▸ hqB)
    have hFeq : F (mkCubePt q 0) = F (mkCubePt p₁ 0) := by
      rw [← hΦ_eq_mk, hFEq_Φ (mkCubePt q 0) hyW]
    have hq_sq : q ∈ closedSquare2 1 := hBcol2InSq q hqB
    have hq_not_D2 : q ∉ jordanDisk2D C₂ := by
      rintro (hE | hI)
      · exact hqNotE2 hE
      · exact hqB.2 hI
    obtain ⟨q₂, hq₂, hlt⟩ := hDistColEdge q hqB
    have hq_near : ∃ q₂ ∈ jordanDisk2D C₂, ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < 2 * d_sep :=
      ⟨q₂, Or.inl hq₂, by linarith⟩
    exact hNoSing_near_C2 q ⟨hq_sq, hq_not_D2⟩ hq_near ⟨hq_sq, p₁, hp₁_sq, hp₁_ne_q, hFeq⟩
  have hCont_hz : ContinuousOn h_z S_strict := by
    have hMaps_mk : Set.MapsTo (fun q : ℝ × ℝ => mkCubePt q 0) S_strict W_col2 := by
      intro q hq
      refine ⟨hq.1, ?_⟩
      change |(0 : ℝ)| ≤ ε₀; rw [abs_zero]; exact le_of_lt hε₀_pos
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
      (hPA_Φ.1.comp hContMk0.continuousOn hMaps_mk)
  have hImgHz : h_z '' S_strict ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
    rintro _ ⟨q, hq, rfl⟩
    rcases lt_or_gt_of_ne (hz_ne_zero q hq) with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hPreImg : IsPreconnected (h_z '' S_strict) :=
    hPreconnColStrict.image h_z hCont_hz
  have hDisjIoiIio : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Iio.mp h2) (Set.mem_Ioi.mp h1)
  obtain ⟨q₀, hq₀⟩ := hNeColStrict
  have hSignChoice : ∃ σ_side : ℝ, (σ_side = 1 ∨ σ_side = -1) ∧
      ∀ q ∈ S_strict, 0 < σ_side * h_z q := by
    rcases lt_or_gt_of_ne (hz_ne_zero q₀ hq₀) with hneg | hpos
    · have hSub : h_z '' S_strict ⊆ Set.Iio (0 : ℝ) :=
        hPreImg.subset_right_of_subset_union isOpen_Ioi isOpen_Iio hDisjIoiIio hImgHz
          ⟨h_z q₀, Set.mem_image_of_mem h_z hq₀, hneg⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      intro q hq
      have hlt : h_z q < 0 := hSub (Set.mem_image_of_mem h_z hq)
      linarith
    · have hSub : h_z '' S_strict ⊆ Set.Ioi (0 : ℝ) :=
        hPreImg.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hDisjIoiIio hImgHz
          ⟨h_z q₀, Set.mem_image_of_mem h_z hq₀, hpos⟩
      refine ⟨1, Or.inl rfl, ?_⟩
      intro q hq
      have hgt : 0 < h_z q := hSub (Set.mem_image_of_mem h_z hq)
      linarith
  obtain ⟨σ_side, hσ_val, hσ_pos⟩ := hSignChoice
  refine ⟨U₁_out, U₁_in, r_U1, η_out, η_in, ε₀, σ_side, C₂_rim, cells_col2, Φ₂₁,
    hr_U1, hη_in, hη_in_le_out, hη_out_lt1, hε₀_pos, hε₀_le_η, hσ_val,
    hU1_in_sub_out, hU1_in_open,
    fun p₀ hp₀ p hd => ⟨p₀, hp₀, hd⟩,
    hInjP1out, hSimpRim, hCompRim, hOpenRim, hSubDiskInRim, hRimNearD2,
    hCompBcol2, hPartCol2, hPA_Φ, hInj_Φ, hMaps_Φ, hFEq_Φ,
    hImgCircles, hσ_pos,
    fun q hq hq_notU => hFarNoHit q ⟨hq.1, fun hJ => hq.2 (Or.inr hJ)⟩ hq_notU⟩

