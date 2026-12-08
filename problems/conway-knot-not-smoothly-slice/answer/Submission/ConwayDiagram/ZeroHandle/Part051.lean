import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_coarse_prism_slab_carrier_bijection : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_g c_b : ℝ),
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      c_g ≠ c_b →
      (∀ v : Fin M.n, u v < min c_g c_b ∨ max c_g c_b < u v) →
      let edges := kstCutEdges M u c_b
      let E := edges.length
      let sec := pfgsSecTris M u c_b
      let M_col : ZHCombMan3 := {
        n := E + E
        tets := sec.flatMap (fun tp =>
          let g₀ : Fin (E + E) := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right E E)⟩
          let g₁ : Fin (E + E) := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right E E)⟩
          let g₂ : Fin (E + E) := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right E E)⟩
          let b₀ : Fin (E + E) := ⟨E + tp.1.1.val, Nat.add_lt_add_left tp.1.1.isLt E⟩
          let b₁ : Fin (E + E) := ⟨E + tp.1.2.1.val, Nat.add_lt_add_left tp.1.2.1.isLt E⟩
          let b₂ : Fin (E + E) := ⟨E + tp.1.2.2.val, Nat.add_lt_add_left tp.1.2.2.isLt E⟩
          [(g₀, g₁, g₂, b₂), (g₀, g₁, b₁, b₂), (g₀, b₀, b₁, b₂)])
      }
      let π_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) :=
        Fintype.linearCombination ℝ (fun z : Fin (E + E) =>
          if h : z.val < E then
            pfgsEdgeCutVec u c_g (edges[z.val]'h)
          else
            pfgsEdgeCutVec u c_b (edges[z.val - E]'(by have := z.isLt; omega)))
      Set.InjOn π_col M_col.carrier ∧
      π_col '' M_col.carrier =
        {y ∈ M.carrier | min c_g c_b ≤ pecsLinEval u y ∧ pecsLinEval u y ≤ max c_g c_b} :=
by
  
  
  
  have hPartB :
      (∀ (γ_g γ_b α_g α_b m₀ m₁ m₂ : ℝ),
        0 < γ_g → 0 < γ_b →
        0 ≤ α_g → 0 ≤ α_b → α_g + α_b = 1 →
        0 ≤ m₀ → 0 ≤ m₁ → 0 ≤ m₂ →
        m₀ + m₁ + m₂ = γ_g * α_g + γ_b * α_b →
        ∃ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ,
          0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
          0 ≤ d₀ ∧ 0 ≤ d₁ ∧ 0 ≤ d₂ ∧
          γ_g * c₀ + γ_b * d₀ = m₀ ∧
          γ_g * c₁ + γ_b * d₁ = m₁ ∧
          γ_g * c₂ + γ_b * d₂ = m₂ ∧
          c₀ + c₁ + c₂ = α_g ∧
          d₀ + d₁ + d₂ = α_b ∧
          ((d₀ = 0 ∧ d₁ = 0) ∨ (d₀ = 0 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = 0))) ∧
      (∀ (E : ℕ) (γ_g γ_b : ℝ) (c₁ d₁ c₂ d₂ : Fin E → ℝ),
        0 < γ_g → 0 < γ_b →
        (∀ e : Fin E, 0 ≤ c₁ e ∧ 0 ≤ d₁ e ∧ 0 ≤ c₂ e ∧ 0 ≤ d₂ e) →
        (∀ e : Fin E, γ_g * c₁ e + γ_b * d₁ e = γ_g * c₂ e + γ_b * d₂ e) →
        (∑ e : Fin E, c₁ e = ∑ e : Fin E, c₂ e) →
        (∀ p q : Fin E, p < q → d₁ p = 0 ∨ c₁ q = 0) →
        (∀ p q : Fin E, p < q → d₂ p = 0 ∨ c₂ q = 0) →
        (∀ e : Fin E, c₁ e = c₂ e) ∧ (∀ e : Fin E, d₁ e = d₂ e)) := by
    constructor
    · intro γ_g γ_b α_g α_b m₀ m₁ m₂ hγg hγb hαg hαb _hα1 hm₀ hm₁ hm₂ hm_sum
      have hγg_ne : γ_g ≠ 0 := ne_of_gt hγg
      have hγb_ne : γ_b ≠ 0 := ne_of_gt hγb
      let T : ℝ := γ_g * α_g
      have hT_nn : 0 ≤ T := mul_nonneg (le_of_lt hγg) hαg
      have hRem : m₀ + m₁ + m₂ - T = γ_b * α_b := by dsimp [T]; linarith
      have hRem_nn : 0 ≤ m₀ + m₁ + m₂ - T := by rw [hRem]; exact mul_nonneg (le_of_lt hγb) hαb
      by_cases h1 : T ≤ m₀
      · refine ⟨α_g, 0, 0, (m₀ - T) / γ_b, m₁ / γ_b, m₂ / γ_b,
          hαg, le_rfl, le_rfl,
          div_nonneg (by linarith) (le_of_lt hγb),
          div_nonneg hm₁ (le_of_lt hγb),
          div_nonneg hm₂ (le_of_lt hγb),
          ?_, ?_, ?_, by ring, ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · dsimp [T]; field_simp [hγb_ne]; ring
        · field_simp [hγb_ne]; ring
        · field_simp [hγb_ne]; ring
        · field_simp [hγb_ne]; linarith
      · push_neg at h1
        by_cases h2 : T ≤ m₀ + m₁
        · refine ⟨m₀ / γ_g, (T - m₀) / γ_g, 0, 0, (m₀ + m₁ - T) / γ_b, m₂ / γ_b,
            div_nonneg hm₀ (le_of_lt hγg),
            div_nonneg (by linarith) (le_of_lt hγg),
            le_rfl, le_rfl,
            div_nonneg (by linarith) (le_of_lt hγb),
            div_nonneg hm₂ (le_of_lt hγb),
            ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · field_simp [hγg_ne]; ring
          · field_simp [hγg_ne, hγb_ne]; ring
          · field_simp [hγb_ne]; ring
          · dsimp [T]; field_simp [hγg_ne]; ring
          · field_simp [hγb_ne]; linarith
        · push_neg at h2
          refine ⟨m₀ / γ_g, m₁ / γ_g, (T - m₀ - m₁) / γ_g, 0, 0, (m₀ + m₁ + m₂ - T) / γ_b,
            div_nonneg hm₀ (le_of_lt hγg),
            div_nonneg hm₁ (le_of_lt hγg),
            div_nonneg (by linarith) (le_of_lt hγg),
            le_rfl, le_rfl,
            div_nonneg hRem_nn (le_of_lt hγb),
            ?_, ?_, ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
          · field_simp [hγg_ne]; ring
          · field_simp [hγg_ne]; ring
          · field_simp [hγg_ne, hγb_ne]; ring
          · dsimp [T]; field_simp [hγg_ne]; ring
          · field_simp [hγb_ne]; linarith
    · have hNoLt : ∀ (E : ℕ) (γ_g γ_b : ℝ) (c₁ d₁ c₂ d₂ : Fin E → ℝ),
          0 < γ_g → 0 < γ_b →
          (∀ e : Fin E, 0 ≤ c₁ e ∧ 0 ≤ d₁ e ∧ 0 ≤ c₂ e ∧ 0 ≤ d₂ e) →
          (∀ e : Fin E, γ_g * c₁ e + γ_b * d₁ e = γ_g * c₂ e + γ_b * d₂ e) →
          (∑ e : Fin E, c₂ e ≤ ∑ e : Fin E, c₁ e) →
          (∀ p q : Fin E, p < q → d₁ p = 0 ∨ c₁ q = 0) →
          (∀ p q : Fin E, p < q → d₂ p = 0 ∨ c₂ q = 0) →
          ∀ e₀ : Fin E, ¬ (c₁ e₀ < c₂ e₀) := by
        intro E γ_g γ_b c₁ d₁ c₂ d₂ hγg hγb hnn hbin hsum hst₁ hst₂ e₀ hlt
        have hc₂_pos : 0 < c₂ e₀ := lt_of_le_of_lt (hnn e₀).1 hlt
        have hc₂_ne : c₂ e₀ ≠ 0 := ne_of_gt hc₂_pos
        have hd₁_pos : 0 < d₁ e₀ := by
          have hb := hbin e₀
          have hd₂_nn := (hnn e₀).2.2.2
          nlinarith
        have hd₁_ne : d₁ e₀ ≠ 0 := ne_of_gt hd₁_pos
        have hall_le : ∀ e : Fin E, c₁ e ≤ c₂ e := by
          intro e
          rcases lt_trichotomy e e₀ with h_lt | rfl | h_gt
          · rcases hst₂ e e₀ h_lt with hd₂0 | hc₂0
            · have hb := hbin e
              rw [hd₂0, mul_zero, add_zero] at hb
              have hd₁_nn := (hnn e).2.1
              nlinarith
            · exact absurd hc₂0 hc₂_ne
          · exact le_of_lt hlt
          · rcases hst₁ e₀ e h_gt with hd₁0 | hc₁0
            · exact absurd hd₁0 hd₁_ne
            · rw [hc₁0]; exact (hnn e).2.2.1
        have hsum_lt : ∑ e : Fin E, c₁ e < ∑ e : Fin E, c₂ e :=
          Finset.sum_lt_sum (fun e _ => hall_le e) ⟨e₀, Finset.mem_univ e₀, hlt⟩
        linarith
      intro E γ_g γ_b c₁ d₁ c₂ d₂ hγg hγb hnn hbin hsum hst₁ hst₂
      have hc_eq : ∀ e : Fin E, c₁ e = c₂ e := by
        intro e
        have h1 := hNoLt E γ_g γ_b c₁ d₁ c₂ d₂ hγg hγb hnn hbin (le_of_eq hsum.symm) hst₁ hst₂ e
        have h2 := hNoLt E γ_g γ_b c₂ d₂ c₁ d₁ hγg hγb
          (fun i => ⟨(hnn i).2.2.1, (hnn i).2.2.2, (hnn i).1, (hnn i).2.1⟩)
          (fun i => (hbin i).symm) (le_of_eq hsum) hst₂ hst₁ e
        linarith
      refine ⟨hc_eq, fun e => ?_⟩
      have hb := hbin e
      rw [hc_eq e] at hb
      nlinarith

  
  
  
  have hPartC :
      ∀ (u : Fin 4 → ℝ) (c_g c_b : ℝ),
        c_g ≠ c_b →
        u 0 < min c_g c_b →
        u 1 < min c_g c_b →
        max c_g c_b < u 2 →
        max c_g c_b < u 3 →
        let pairs : Fin 4 → Fin 4 × Fin 4 := ![(0, 2), (0, 3), (1, 2), (1, 3)]
        let v22 : Fin 8 → (Fin 4 → ℝ) := fun z =>
          if h : z.val < 4 then
            pfgsEdgeCutVec u c_g (pairs ⟨z.val, h⟩)
          else
            pfgsEdgeCutVec u c_b (pairs ⟨z.val - 4, by have := z.isLt; omega⟩)
        let L22 : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Fintype.linearCombination ℝ v22
        let tets22 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
          [(0, 2, 3, 7), (0, 2, 6, 7), (0, 4, 6, 7),
           (0, 1, 3, 7), (0, 1, 5, 7), (0, 4, 5, 7)]
        let C22 : Set (Fin 8 → ℝ) :=
          {w : Fin 8 → ℝ | ∃ τ ∈ tets22, w ∈ zhSimplexCarrier 8 (zhTetFinset τ)}
        Set.InjOn L22 C22 ∧
        ∀ y ∈ zhSimplexCarrier 4 Finset.univ,
          min c_g c_b ≤ pecsLinEval u y →
          pecsLinEval u y ≤ max c_g c_b →
          ∃ w ∈ C22, L22 w = y := by
    intro u c_g c_b hc_ne hu0 hu1 hu2 hu3 pairs v22 L22 tets22 C22
    have hmin_cg : min c_g c_b ≤ c_g := min_le_left c_g c_b
    have hmin_cb : min c_g c_b ≤ c_b := min_le_right c_g c_b
    have hmax_cg : c_g ≤ max c_g c_b := le_max_left c_g c_b
    have hmax_cb : c_b ≤ max c_g c_b := le_max_right c_g c_b
    let Δ00 : ℝ := u 2 - u 0
    let Δ01 : ℝ := u 3 - u 0
    let Δ10 : ℝ := u 2 - u 1
    let Δ11 : ℝ := u 3 - u 1
    let g00 : ℝ := u 2 - c_g
    let b00 : ℝ := u 2 - c_b
    let g'00 : ℝ := c_g - u 0
    let b'00 : ℝ := c_b - u 0
    let g11 : ℝ := c_g - u 1
    let b11 : ℝ := c_b - u 1
    let g'11 : ℝ := u 3 - c_g
    let b'11 : ℝ := u 3 - c_b
    have hΔ00 : 0 < Δ00 := by dsimp [Δ00]; linarith
    have hΔ01 : 0 < Δ01 := by dsimp [Δ01]; linarith
    have hΔ10 : 0 < Δ10 := by dsimp [Δ10]; linarith
    have hΔ11 : 0 < Δ11 := by dsimp [Δ11]; linarith
    have hg00 : 0 < g00 := by dsimp [g00]; linarith
    have hb00 : 0 < b00 := by dsimp [b00]; linarith
    have hg'00 : 0 < g'00 := by dsimp [g'00]; linarith
    have hb'00 : 0 < b'00 := by dsimp [b'00]; linarith
    have hg11 : 0 < g11 := by dsimp [g11]; linarith
    have hb11 : 0 < b11 := by dsimp [b11]; linarith
    have hg'11 : 0 < g'11 := by dsimp [g'11]; linarith
    have hb'11 : 0 < b'11 := by dsimp [b'11]; linarith
    have hΔ00_ne : Δ00 ≠ 0 := ne_of_gt hΔ00
    have hΔ01_ne : Δ01 ≠ 0 := ne_of_gt hΔ01
    have hΔ10_ne : Δ10 ≠ 0 := ne_of_gt hΔ10
    have hΔ11_ne : Δ11 ≠ 0 := ne_of_gt hΔ11
    have hg00_ne : g00 ≠ 0 := ne_of_gt hg00
    have hb00_ne : b00 ≠ 0 := ne_of_gt hb00
    have hg'00_ne : g'00 ≠ 0 := ne_of_gt hg'00
    have hb'00_ne : b'00 ≠ 0 := ne_of_gt hb'00
    have hg11_ne : g11 ≠ 0 := ne_of_gt hg11
    have hb11_ne : b11 ≠ 0 := ne_of_gt hb11
    have hg'11_ne : g'11 ≠ 0 := ne_of_gt hg'11
    have hb'11_ne : b'11 ≠ 0 := ne_of_gt hb'11
    have hcb_cg_ne : c_b - c_g ≠ 0 := sub_ne_zero.mpr hc_ne.symm

    
    have hv22_vals :
        v22 0 = pfgsEdgeCutVec u c_g (0, 2) ∧
        v22 1 = pfgsEdgeCutVec u c_g (0, 3) ∧
        v22 2 = pfgsEdgeCutVec u c_g (1, 2) ∧
        v22 3 = pfgsEdgeCutVec u c_g (1, 3) ∧
        v22 4 = pfgsEdgeCutVec u c_b (0, 2) ∧
        v22 5 = pfgsEdgeCutVec u c_b (0, 3) ∧
        v22 6 = pfgsEdgeCutVec u c_b (1, 2) ∧
        v22 7 = pfgsEdgeCutVec u c_b (1, 3) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [v22, pairs]

    have hL22_coords : ∀ w : Fin 8 → ℝ,
        L22 w 0 = (g00 * w 0 + b00 * w 4) / Δ00 + (g'11 * w 1 + b'11 * w 5) / Δ01 ∧
        L22 w 1 = (g00 * w 2 + b00 * w 6) / Δ10 + (g'11 * w 3 + b'11 * w 7) / Δ11 ∧
        L22 w 2 = (g'00 * w 0 + b'00 * w 4) / Δ00 + (g11 * w 2 + b11 * w 6) / Δ10 ∧
        L22 w 3 = (g'00 * w 1 + b'00 * w 5) / Δ01 + (g11 * w 3 + b11 * w 7) / Δ11 := by
      intro w
      have hLin : L22 w = ∑ z : Fin 8, w z • v22 z := Fintype.linearCombination_apply ℝ v22 w
      rw [hLin, Fin.sum_univ_eight,
          hv22_vals.1, hv22_vals.2.1, hv22_vals.2.2.1, hv22_vals.2.2.2.1,
          hv22_vals.2.2.2.2.1, hv22_vals.2.2.2.2.2.1, hv22_vals.2.2.2.2.2.2.1,
          hv22_vals.2.2.2.2.2.2.2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [pfgsEdgeCutVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, Fin.isValue]
         norm_num
         dsimp [Δ00, Δ01, Δ10, Δ11, g00, b00, g'00, b'00, g11, b11, g'11, b'11]
         ring)

    have hL22_sum : ∀ w : Fin 8 → ℝ,
        L22 w 0 + L22 w 1 + L22 w 2 + L22 w 3 =
          w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 := by
      intro w
      rcases hL22_coords w with ⟨h0, h1, h2, h3⟩
      rw [h0, h1, h2, h3]
      field_simp [hΔ00_ne, hΔ01_ne, hΔ10_ne, hΔ11_ne]
      dsimp [Δ00, Δ01, Δ10, Δ11, g00, b00, g'00, b'00, g11, b11, g'11, b'11]
      ring

    have hL22_eval : ∀ w : Fin 8 → ℝ,
        pecsLinEval u (L22 w) =
          c_g * (w 0 + w 1 + w 2 + w 3) + c_b * (w 4 + w 5 + w 6 + w 7) := by
      intro w
      unfold pecsLinEval
      rw [Fin.sum_univ_four]
      rcases hL22_coords w with ⟨h0, h1, h2, h3⟩
      rw [h0, h1, h2, h3]
      field_simp [hΔ00_ne, hΔ01_ne, hΔ10_ne, hΔ11_ne]
      dsimp [Δ00, Δ01, Δ10, Δ11, g00, b00, g'00, b'00, g11, b11, g'11, b'11]
      ring

    
    have hClamp1D : ∀ (A X g b c d : ℝ),
        c = min A (X / g) → d = max 0 ((X - g * A) / b) →
        0 ≤ A → 0 ≤ X → 0 < g → 0 < b →
        0 ≤ c ∧ 0 ≤ d ∧ c ≤ A ∧ g * c + b * d = X ∧
        (X ≤ g * A → c = X / g ∧ d = 0) ∧
        (g * A < X → c = A ∧ d = (X - g * A) / b ∧ 0 < d) := by
      rintro A X g b _ _ rfl rfl hA hX hg hb
      have hg_ne : g ≠ 0 := ne_of_gt hg
      have hb_ne : b ≠ 0 := ne_of_gt hb
      have hc_nn : 0 ≤ min A (X / g) := le_min hA (div_nonneg hX (le_of_lt hg))
      have hd_nn : 0 ≤ max 0 ((X - g * A) / b) := le_max_left 0 _
      have hc_le : min A (X / g) ≤ A := min_le_left A _
      by_cases hle : X ≤ g * A
      · have hdiv_le : X / g ≤ A := (div_le_iff₀ hg).mpr (by linarith)
        have hc_eq : min A (X / g) = X / g := min_eq_right hdiv_le
        have hd_le0 : (X - g * A) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hb)
        have hd_eq : max 0 ((X - g * A) / b) = 0 := max_eq_left hd_le0
        refine ⟨hc_nn, hd_nn, hc_le, ?_, fun _ => ⟨hc_eq, hd_eq⟩, fun hgt => absurd hle (not_le_of_gt hgt)⟩
        rw [hc_eq, hd_eq]; field_simp [hg_ne]; ring
      · have hgt : g * A < X := lt_of_not_ge hle
        have hdiv_ge : A ≤ X / g := (le_div_iff₀ hg).mpr (by linarith)
        have hc_eq : min A (X / g) = A := min_eq_left hdiv_ge
        have hd_pos : 0 < (X - g * A) / b := div_pos (by linarith) hb
        have hd_eq : max 0 ((X - g * A) / b) = (X - g * A) / b := max_eq_right (le_of_lt hd_pos)
        refine ⟨hc_nn, hd_nn, hc_le, ?_, fun hle' => absurd hle' hle,
          fun _ => ⟨hc_eq, hd_eq, by rw [hd_eq]; exact hd_pos⟩⟩
        rw [hc_eq, hd_eq]; field_simp [hb_ne]; ring

    have hMulLt : ∀ {a x y : ℝ}, 0 < a → (a * x < a * y ↔ x < y) := by
      intro a x y ha
      constructor
      · intro hlt; by_contra hge
        have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hge) (le_of_lt ha)
        linarith
      · intro hlt
        have hpos : 0 < a * (y - x) := mul_pos ha (by linarith)
        have hdiff : a * y - a * x = a * (y - x) := by ring
        linarith

    
    have hIds : ∀ (y : Fin 4 → ℝ) (α_g α_b X0 Y0 X1 Y1 H1 H2 : ℝ),
        X0 = Δ00 * y 0 → Y0 = Δ00 * y 2 → X1 = Δ11 * y 1 → Y1 = Δ11 * y 3 →
        H1 = g'00 * y 0 - g00 * y 2 → H2 = b'11 * y 3 - b11 * y 1 →
        y 0 + y 1 + y 2 + y 3 = α_g + α_b →
        u 0 * y 0 + u 1 * y 1 + u 2 * y 2 + u 3 * y 3 = c_g * α_g + c_b * α_b →
        (g00 * g11 * α_g - g11 * X0 - g00 * (Y1 - b11 * α_b) = -Δ10 * H1) ∧
        (b00 * b11 * α_b - b11 * (X0 - g00 * α_g) - b00 * Y1 = -Δ10 * H2) ∧
        (g'00 * g'11 * α_g - g'11 * Y0 - g'00 * (X1 - b'11 * α_b) = Δ01 * H1) ∧
        (b'00 * b'11 * α_b - b'11 * (Y0 - g'00 * α_g) - b'00 * X1 = Δ01 * H2) ∧
        (Δ00 * H1 = g'00 * X0 - g00 * Y0) ∧
        (Δ11 * H2 = b'11 * Y1 - b11 * X1) := by
      rintro y α_g α_b _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hSum hEval
      dsimp only [Δ00, Δ01, Δ10, Δ11, g00, b00, g'00, b'00, g11, b11, g'11, b'11]
      refine ⟨?_, ?_, ?_, ?_, by ring, by ring⟩
      · linear_combination -((u 2 - c_g) * hEval) + u 1 * (u 2 - c_g) * hSum
      · linear_combination (c_b - u 1) * hEval - u 2 * (c_b - u 1) * hSum
      · linear_combination (c_g - u 0) * hEval - u 3 * (c_g - u 0) * hSum
      · linear_combination -((u 3 - c_b) * hEval) + u 0 * (u 3 - c_b) * hSum

    
    have hMkC22 : ∀ (w : Fin 8 → ℝ) (τ : Fin 8 × Fin 8 × Fin 8 × Fin 8),
        τ ∈ tets22 →
        (∀ z : Fin 8, 0 ≤ w z) →
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 = 1 →
        (∀ z : Fin 8, z ≠ τ.1 → z ≠ τ.2.1 → z ≠ τ.2.2.1 → z ≠ τ.2.2.2 → w z = 0) →
        w ∈ C22 := by
      intro w τ hτ hnn hsum hsupp
      refine ⟨τ, hτ, hnn, ?_, ?_⟩
      · rw [Fin.sum_univ_eight]; exact hsum
      · intro z hz
        apply hsupp z <;> (intro heq; subst heq; exact hz (by simp [zhTetFinset]))

    
    let σ22 : (Fin 4 → ℝ) → (Fin 8 → ℝ) := fun y =>
      let c_y := pecsLinEval u y
      let α_g := (c_b - c_y) / (c_b - c_g)
      let α_b := (c_y - c_g) / (c_b - c_g)
      let X0 := Δ00 * y 0
      let Y0 := Δ00 * y 2
      let X1 := Δ11 * y 1
      let Y1 := Δ11 * y 3
      let c00 := min α_g (X0 / g00)
      let d00 := max 0 ((X0 - g00 * α_g) / b00)
      let d11 := min α_b (Y1 / b11)
      let c11 := max 0 ((Y1 - b11 * α_b) / g11)
      let c'00 := min α_g (Y0 / g'00)
      let d'00 := max 0 ((Y0 - g'00 * α_g) / b'00)
      let d'11 := min α_b (X1 / b'11)
      let c'11 := max 0 ((X1 - b'11 * α_b) / g'11)
      if c00 + c11 ≤ α_g ∧ d00 + d11 ≤ α_b then
        ![c00, 0, α_g - c00 - c11, c11, d00, 0, α_b - d00 - d11, d11]
      else
        ![c'00, α_g - c'00 - c'11, 0, c'11, d'00, α_b - d'00 - d'11, 0, d'11]

    
    have hRightInv : ∀ y ∈ zhSimplexCarrier 4 Finset.univ,
        min c_g c_b ≤ pecsLinEval u y →
        pecsLinEval u y ≤ max c_g c_b →
        σ22 y ∈ C22 ∧ L22 (σ22 y) = y := by
      intro y ⟨hy_nn, hy_sum_raw, _⟩ hcy_lo hcy_hi
      have hy_sum : y 0 + y 1 + y 2 + y 3 = 1 := by
        rw [← hy_sum_raw, Fin.sum_univ_four]
      let c_y := pecsLinEval u y
      have hcy_eq : u 0 * y 0 + u 1 * y 1 + u 2 * y 2 + u 3 * y 3 = c_y := by
        dsimp [c_y, pecsLinEval]; rw [Fin.sum_univ_four]
      let α_g := (c_b - c_y) / (c_b - c_g)
      let α_b := (c_y - c_g) / (c_b - c_g)
      have hα_nn : 0 ≤ α_g ∧ 0 ≤ α_b := by
        dsimp [α_g, α_b]
        rcases lt_or_gt_of_ne hc_ne with hlt | hgt
        · have hlo : c_g ≤ c_y := by rwa [min_eq_left (le_of_lt hlt)] at hcy_lo
          have hhi : c_y ≤ c_b := by rwa [max_eq_right (le_of_lt hlt)] at hcy_hi
          exact ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith)⟩
        · have hlo : c_b ≤ c_y := by rwa [min_eq_right (le_of_lt hgt)] at hcy_lo
          have hhi : c_y ≤ c_g := by rwa [max_eq_left (le_of_lt hgt)] at hcy_hi
          exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
                 div_nonneg_of_nonpos (by linarith) (by linarith)⟩
      have hαg_nn : 0 ≤ α_g := hα_nn.1
      have hαb_nn : 0 ≤ α_b := hα_nn.2
      have hα_sum : α_g + α_b = 1 := by
        dsimp [α_g, α_b]; field_simp [hcb_cg_ne]; ring
      have hα_eval : c_g * α_g + c_b * α_b = c_y := by
        dsimp [α_g, α_b]; field_simp [hcb_cg_ne]; ring
      let X0 := Δ00 * y 0
      let Y0 := Δ00 * y 2
      let X1 := Δ11 * y 1
      let Y1 := Δ11 * y 3
      let H1 := g'00 * y 0 - g00 * y 2
      let H2 := b'11 * y 3 - b11 * y 1
      have hX0_nn : 0 ≤ X0 := mul_nonneg (le_of_lt hΔ00) (hy_nn 0)
      have hY0_nn : 0 ≤ Y0 := mul_nonneg (le_of_lt hΔ00) (hy_nn 2)
      have hX1_nn : 0 ≤ X1 := mul_nonneg (le_of_lt hΔ11) (hy_nn 1)
      have hY1_nn : 0 ≤ Y1 := mul_nonneg (le_of_lt hΔ11) (hy_nn 3)
      rcases hIds y α_g α_b X0 Y0 X1 Y1 H1 H2 rfl rfl rfl rfl rfl rfl
        (hy_sum.trans hα_sum.symm) (hcy_eq.trans hα_eval.symm) with
        ⟨hId1, hId2, hId3, hId4, hId5, hId6⟩
      let c00 := min α_g (X0 / g00)
      let d00 := max 0 ((X0 - g00 * α_g) / b00)
      let d11 := min α_b (Y1 / b11)
      let c11 := max 0 ((Y1 - b11 * α_b) / g11)
      let c'00 := min α_g (Y0 / g'00)
      let d'00 := max 0 ((Y0 - g'00 * α_g) / b'00)
      let d'11 := min α_b (X1 / b'11)
      let c'11 := max 0 ((X1 - b'11 * α_b) / g'11)
      rcases hClamp1D α_g X0 g00 b00 c00 d00 rfl rfl hαg_nn hX0_nn hg00 hb00 with
        ⟨hc00_nn, hd00_nn, hc00_le, hEq_X0, hX0_le_case, hX0_gt_case⟩
      rcases hClamp1D α_b Y1 b11 g11 d11 c11 rfl rfl hαb_nn hY1_nn hb11 hg11 with
        ⟨hd11_nn, hc11_nn, hd11_le, hEq_Y1, hY1_le_case, hY1_gt_case⟩
      rcases hClamp1D α_g Y0 g'00 b'00 c'00 d'00 rfl rfl hαg_nn hY0_nn hg'00 hb'00 with
        ⟨hc'00_nn, hd'00_nn, hc'00_le, hEq_Y0, hY0_le_case, hY0_gt_case⟩
      rcases hClamp1D α_b X1 b'11 g'11 d'11 c'11 rfl rfl hαb_nn hX1_nn hb'11 hg'11 with
        ⟨hd'11_nn, hc'11_nn, hd'11_le, hEq_X1, hX1_le_case, hX1_gt_case⟩

      by_cases hB1 : c00 + c11 ≤ α_g ∧ d00 + d11 ≤ α_b
      · have hσ : σ22 y = ![c00, 0, α_g - c00 - c11, c11, d00, 0, α_b - d00 - d11, d11] := by
          dsimp [σ22, c_y, α_g, α_b, X0, Y0, X1, Y1, c00, d00, d11, c11, c'00, d'00, d'11, c'11]
          exact if_pos hB1
        rw [hσ]
        set w : Fin 8 → ℝ := ![c00, 0, α_g - c00 - c11, c11, d00, 0, α_b - d00 - d11, d11]
        have hw_vals :
            w 0 = c00 ∧ w 1 = 0 ∧ w 2 = α_g - c00 - c11 ∧ w 3 = c11 ∧
            w 4 = d00 ∧ w 5 = 0 ∧ w 6 = α_b - d00 - d11 ∧ w 7 = d11 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rcases hw_vals with ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
        have hw_nn : ∀ z : Fin 8, 0 ≤ w z := by
          intro z; fin_cases z <;> simp [w] <;> linarith [hc00_nn, hc11_nn, hd00_nn, hd11_nn, hB1.1, hB1.2]
        have hw_sum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 = 1 := by
          rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]; linarith [hα_sum]
        have hw_C22 : w ∈ C22 := by
          by_cases hX0_le : X0 ≤ g00 * α_g
          · have hd00_0 : d00 = 0 := (hX0_le_case hX0_le).2
            by_cases hY1_le : Y1 ≤ b11 * α_b
            · have hc11_0 : c11 = 0 := (hY1_le_case hY1_le).2
              refine hMkC22 w (0, 2, 6, 7) (by simp [tets22]) hw_nn hw_sum ?_
              intro z h0 h2 h6 h7; fin_cases z <;> simp [w, hd00_0, hc11_0] at h0 h2 h6 h7 ⊢
            · have hY1_gt : b11 * α_b < Y1 := lt_of_not_ge hY1_le
              have hd11_eq : d11 = α_b := (hY1_gt_case hY1_gt).1
              refine hMkC22 w (0, 2, 3, 7) (by simp [tets22]) hw_nn hw_sum ?_
              intro z h0 h2 h3 h7; fin_cases z <;> simp [w, hd00_0, hd11_eq] at h0 h2 h3 h7 ⊢
          · have hX0_gt : g00 * α_g < X0 := lt_of_not_ge hX0_le
            rcases hX0_gt_case hX0_gt with ⟨hc00_eq, _, _⟩
            by_cases hY1_le : Y1 ≤ b11 * α_b
            · have hc11_0 : c11 = 0 := (hY1_le_case hY1_le).2
              refine hMkC22 w (0, 4, 6, 7) (by simp [tets22]) hw_nn hw_sum ?_
              intro z h0 h4 h6 h7; fin_cases z <;> simp [w, hc00_eq, hc11_0] at h0 h4 h6 h7 ⊢
            · have hY1_gt : b11 * α_b < Y1 := lt_of_not_ge hY1_le
              have hc11_pos : 0 < c11 := (hY1_gt_case hY1_gt).2.2
              exfalso; linarith [hB1.1]
        refine ⟨hw_C22, ?_⟩
        rcases hL22_coords w with ⟨hL0, hL1, hL2, hL3⟩
        have hLw0 : L22 w 0 = y 0 := by
          rw [hL0, hw0, hw4, hw1, hw5]
          have h1 : g00 * c00 + b00 * d00 = Δ00 * y 0 := hEq_X0
          have h00 : (g'11 * 0 + b'11 * 0) / Δ01 = 0 := by ring
          rw [h1, h00, add_zero, mul_div_cancel_left₀ _ hΔ00_ne]
        have hLw3 : L22 w 3 = y 3 := by
          rw [hL3, hw1, hw5, hw3, hw7]
          have h1 : g11 * c11 + b11 * d11 = Δ11 * y 3 := by linarith [hEq_Y1]
          have h00 : (g'00 * 0 + b'00 * 0) / Δ01 = 0 := by ring
          rw [h1, h00, zero_add, mul_div_cancel_left₀ _ hΔ11_ne]
        have hTot := (hL22_sum w).trans hw_sum
        have hEv : u 0 * L22 w 0 + u 1 * L22 w 1 + u 2 * L22 w 2 + u 3 * L22 w 3 = c_y := by
          have he := hL22_eval w
          unfold pecsLinEval at he; rw [Fin.sum_univ_four] at he
          have hwg : w 0 + w 1 + w 2 + w 3 = α_g := by rw [hw0, hw1, hw2, hw3]; ring
          have hwb : w 4 + w 5 + w 6 + w 7 = α_b := by rw [hw4, hw5, hw6, hw7]; ring
          rw [he, hwg, hwb, hα_eval]
        have h12_sum : L22 w 1 + L22 w 2 = y 1 + y 2 := by linarith [hTot, hy_sum, hLw0, hLw3]
        have h12_ev : u 1 * L22 w 1 + u 2 * L22 w 2 = u 1 * y 1 + u 2 * y 2 := by
          rw [hLw0, hLw3] at hEv; linarith [hEv, hcy_eq]
        have hLw1_mul : Δ10 * (L22 w 1 - y 1) = 0 := by
          dsimp [Δ10]; linear_combination u 2 * h12_sum - h12_ev
        have hLw1 : L22 w 1 = y 1 := by
          rcases mul_eq_zero.mp hLw1_mul with h0 | h0
          · exact absurd h0 hΔ10_ne
          · linarith
        have hLw2 : L22 w 2 = y 2 := by linarith
        ext i; fin_cases i <;> assumption
      · 
        have hσ : σ22 y = ![c'00, α_g - c'00 - c'11, 0, c'11, d'00, α_b - d'00 - d'11, 0, d'11] := by
          dsimp [σ22, c_y, α_g, α_b, X0, Y0, X1, Y1, c00, d00, d11, c11, c'00, d'00, d'11, c'11]
          exact if_neg hB1
        rw [hσ]
        have hC'_of_Y0_le_H1 : Y0 ≤ g'00 * α_g → 0 < H1 →
            c'00 + c'11 ≤ α_g ∧ d'00 + d'11 ≤ α_b := by
          intro hY0_le hH1_pos
          rcases hY0_le_case hY0_le with ⟨hc'00_eq, hd'00_0⟩
          refine ⟨?_, by linarith [hd'11_le]⟩
          by_cases hX1_le : X1 ≤ b'11 * α_b
          · have hc'11_0 : c'11 = 0 := (hX1_le_case hX1_le).2
            linarith [hc'00_le]
          · have hX1_gt : b'11 * α_b < X1 := lt_of_not_ge hX1_le
            have hc'11_eq : c'11 = (X1 - b'11 * α_b) / g'11 := (hX1_gt_case hX1_gt).2.1
            rw [hc'00_eq, hc'11_eq]
            have hpos : 0 < g'00 * g'11 * α_g - g'11 * Y0 - g'00 * (X1 - b'11 * α_b) := by
              rw [hId3]; exact mul_pos hΔ01 hH1_pos
            have hmul : g'00 * g'11 * (Y0 / g'00 + (X1 - b'11 * α_b) / g'11) =
                g'11 * Y0 + g'00 * (X1 - b'11 * α_b) := by
              field_simp [hg'00_ne, hg'11_ne]
            have hgg_pos : 0 < g'00 * g'11 := mul_pos hg'00 hg'11
            exact le_of_lt ((hMulLt hgg_pos).mp (by linarith))
        have hD'_of_X1_le_H2 : X1 ≤ b'11 * α_b → 0 < H2 →
            c'00 + c'11 ≤ α_g ∧ d'00 + d'11 ≤ α_b := by
          intro hX1_le hH2_pos
          rcases hX1_le_case hX1_le with ⟨hd'11_eq, hc'11_0⟩
          refine ⟨by linarith [hc'00_le], ?_⟩
          by_cases hY0_le : Y0 ≤ g'00 * α_g
          · have hd'00_0 : d'00 = 0 := (hY0_le_case hY0_le).2
            linarith [hd'11_le]
          · have hY0_gt : g'00 * α_g < Y0 := lt_of_not_ge hY0_le
            have hd'00_eq : d'00 = (Y0 - g'00 * α_g) / b'00 := (hY0_gt_case hY0_gt).2.1
            rw [hd'00_eq, hd'11_eq]
            have hpos : 0 < b'00 * b'11 * α_b - b'11 * (Y0 - g'00 * α_g) - b'00 * X1 := by
              rw [hId4]; exact mul_pos hΔ01 hH2_pos
            have hmul : b'00 * b'11 * ((Y0 - g'00 * α_g) / b'00 + X1 / b'11) =
                b'11 * (Y0 - g'00 * α_g) + b'00 * X1 := by
              field_simp [hb'00_ne, hb'11_ne]
            have hbb_pos : 0 < b'00 * b'11 := mul_pos hb'00 hb'11
            exact le_of_lt ((hMulLt hbb_pos).mp (by linarith))
        have hB2 : c'00 + c'11 ≤ α_g ∧ d'00 + d'11 ≤ α_b := by
          by_cases hX0_le : X0 ≤ g00 * α_g
          · rcases hX0_le_case hX0_le with ⟨hc00_eq, hd00_0⟩
            by_cases hY1_le : Y1 ≤ b11 * α_b
            · have hc11_0 : c11 = 0 := (hY1_le_case hY1_le).2
              exfalso; exact hB1 ⟨by linarith [hc00_le], by linarith [hd11_le]⟩
            · have hY1_gt : b11 * α_b < Y1 := lt_of_not_ge hY1_le
              rcases hY1_gt_case hY1_gt with ⟨hd11_eq, hc11_eq, _⟩
              have hc_gt : α_g < c00 + c11 := by
                by_contra hle
                exact hB1 ⟨le_of_not_gt hle, by linarith⟩
              rw [hc00_eq, hc11_eq] at hc_gt
              have hmul : g00 * g11 * (X0 / g00 + (Y1 - b11 * α_b) / g11) =
                  g11 * X0 + g00 * (Y1 - b11 * α_b) := by
                field_simp [hg00_ne, hg11_ne]
              have hgg_pos : 0 < g00 * g11 := mul_pos hg00 hg11
              have hmul_gt := (hMulLt hgg_pos).mpr hc_gt
              have hneg : g00 * g11 * α_g - g11 * X0 - g00 * (Y1 - b11 * α_b) < 0 := by linarith
              rw [hId1] at hneg
              have hH1_pos : 0 < H1 := (mul_pos_iff_of_pos_left hΔ10).mp (by linarith)
              have hX0_mul : g'00 * X0 ≤ g'00 * (g00 * α_g) :=
                mul_le_mul_of_nonneg_left hX0_le (le_of_lt hg'00)
              have hH1_Δ00 : 0 < Δ00 * H1 := mul_pos hΔ00 hH1_pos
              have hY0_mul : g00 * Y0 < g00 * (g'00 * α_g) := by
                have : g'00 * (g00 * α_g) = g00 * (g'00 * α_g) := by ring
                linarith [hId5]
              have hY0_lt : Y0 < g'00 * α_g := (hMulLt hg00).mp hY0_mul
              exact hC'_of_Y0_le_H1 (le_of_lt hY0_lt) hH1_pos
          · have hX0_gt : g00 * α_g < X0 := lt_of_not_ge hX0_le
            rcases hX0_gt_case hX0_gt with ⟨hc00_eq, hd00_eq, _⟩
            by_cases hY1_le : Y1 ≤ b11 * α_b
            · rcases hY1_le_case hY1_le with ⟨hd11_eq, hc11_0⟩
              have hd_gt : α_b < d00 + d11 := by
                by_contra hle
                exact hB1 ⟨by linarith, le_of_not_gt hle⟩
              rw [hd00_eq, hd11_eq] at hd_gt
              have hmul : b00 * b11 * ((X0 - g00 * α_g) / b00 + Y1 / b11) =
                  b11 * (X0 - g00 * α_g) + b00 * Y1 := by
                field_simp [hb00_ne, hb11_ne]
              have hbb_pos : 0 < b00 * b11 := mul_pos hb00 hb11
              have hmul_gt := (hMulLt hbb_pos).mpr hd_gt
              have hneg : b00 * b11 * α_b - b11 * (X0 - g00 * α_g) - b00 * Y1 < 0 := by linarith
              rw [hId2] at hneg
              have hH2_pos : 0 < H2 := (mul_pos_iff_of_pos_left hΔ10).mp (by linarith)
              have hY1_mul : b'11 * Y1 ≤ b'11 * (b11 * α_b) :=
                mul_le_mul_of_nonneg_left hY1_le (le_of_lt hb'11)
              have hH2_Δ11 : 0 < Δ11 * H2 := mul_pos hΔ11 hH2_pos
              have hX1_mul : b11 * X1 < b11 * (b'11 * α_b) := by
                have : b'11 * (b11 * α_b) = b11 * (b'11 * α_b) := by ring
                linarith [hId6]
              have hX1_lt : X1 < b'11 * α_b := (hMulLt hb11).mp hX1_mul
              exact hD'_of_X1_le_H2 (le_of_lt hX1_lt) hH2_pos
            · have hY1_gt : b11 * α_b < Y1 := lt_of_not_ge hY1_le
              have hH1_pos : 0 < H1 := by
                have h1 : g11 * (g00 * α_g) < g11 * X0 := (hMulLt hg11).mpr hX0_gt
                have h2 : 0 < g00 * (Y1 - b11 * α_b) := mul_pos hg00 (by linarith)
                have h3 : g00 * g11 * α_g = g11 * (g00 * α_g) := by ring
                have hneg : g00 * g11 * α_g - g11 * X0 - g00 * (Y1 - b11 * α_b) < 0 := by linarith
                rw [hId1] at hneg
                exact (mul_pos_iff_of_pos_left hΔ10).mp (by linarith)
              have hH2_pos : 0 < H2 := by
                have h1 : b00 * (b11 * α_b) < b00 * Y1 := (hMulLt hb00).mpr hY1_gt
                have h2 : 0 < b11 * (X0 - g00 * α_g) := mul_pos hb11 (by linarith)
                have h3 : b00 * b11 * α_b = b00 * (b11 * α_b) := by ring
                have hneg : b00 * b11 * α_b - b11 * (X0 - g00 * α_g) - b00 * Y1 < 0 := by linarith
                rw [hId2] at hneg
                exact (mul_pos_iff_of_pos_left hΔ10).mp (by linarith)
              by_cases hY0_le : Y0 ≤ g'00 * α_g
              · exact hC'_of_Y0_le_H1 hY0_le hH1_pos
              · have hY0_gt : g'00 * α_g < Y0 := lt_of_not_ge hY0_le
                have hX1_le : X1 ≤ b'11 * α_b := by
                  by_contra hX1_not_le
                  have hX1_gt : b'11 * α_b < X1 := lt_of_not_ge hX1_not_le
                  have h02 : Δ00 * α_g < Δ00 * (y 0 + y 2) := by
                    calc Δ00 * α_g = g00 * α_g + g'00 * α_g := by dsimp [Δ00, g00, g'00]; ring
                      _ < X0 + Y0 := add_lt_add hX0_gt hY0_gt
                      _ = Δ00 * (y 0 + y 2) := by dsimp [X0, Y0]; ring
                  have hy02 : α_g < y 0 + y 2 := (hMulLt hΔ00).mp h02
                  have h13 : Δ11 * α_b < Δ11 * (y 1 + y 3) := by
                    calc Δ11 * α_b = b11 * α_b + b'11 * α_b := by dsimp [Δ11, b11, b'11]; ring
                      _ < Y1 + X1 := add_lt_add hY1_gt hX1_gt
                      _ = Δ11 * (y 1 + y 3) := by dsimp [X1, Y1]; ring
                  have hy13 : α_b < y 1 + y 3 := (hMulLt hΔ11).mp h13
                  linarith [hy_sum, hα_sum]
                exact hD'_of_X1_le_H2 hX1_le hH2_pos

        set w : Fin 8 → ℝ := ![c'00, α_g - c'00 - c'11, 0, c'11, d'00, α_b - d'00 - d'11, 0, d'11]
        have hw_vals :
            w 0 = c'00 ∧ w 1 = α_g - c'00 - c'11 ∧ w 2 = 0 ∧ w 3 = c'11 ∧
            w 4 = d'00 ∧ w 5 = α_b - d'00 - d'11 ∧ w 6 = 0 ∧ w 7 = d'11 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rcases hw_vals with ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
        have hw_nn : ∀ z : Fin 8, 0 ≤ w z := by
          intro z; fin_cases z <;> simp [w] <;>
            linarith [hc'00_nn, hc'11_nn, hd'00_nn, hd'11_nn, hB2.1, hB2.2]
        have hw_sum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 = 1 := by
          rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]; linarith [hα_sum]
        have hw_C22 : w ∈ C22 := by
          by_cases hY0_le : Y0 ≤ g'00 * α_g
          · have hd'00_0 : d'00 = 0 := (hY0_le_case hY0_le).2
            by_cases hX1_le : X1 ≤ b'11 * α_b
            · have hc'11_0 : c'11 = 0 := (hX1_le_case hX1_le).2
              refine hMkC22 w (0, 1, 5, 7) (by simp [tets22]) hw_nn hw_sum ?_
              intro z h0 h1 h5 h7; fin_cases z <;> simp [w, hd'00_0, hc'11_0] at h0 h1 h5 h7 ⊢
            · have hX1_gt : b'11 * α_b < X1 := lt_of_not_ge hX1_le
              have hd'11_eq : d'11 = α_b := (hX1_gt_case hX1_gt).1
              refine hMkC22 w (0, 1, 3, 7) (by simp [tets22]) hw_nn hw_sum ?_
              intro z h0 h1 h3 h7; fin_cases z <;> simp [w, hd'00_0, hd'11_eq] at h0 h1 h3 h7 ⊢
          · have hY0_gt : g'00 * α_g < Y0 := lt_of_not_ge hY0_le
            rcases hY0_gt_case hY0_gt with ⟨hc'00_eq, _, _⟩
            by_cases hX1_le : X1 ≤ b'11 * α_b
            · have hc'11_0 : c'11 = 0 := (hX1_le_case hX1_le).2
              refine hMkC22 w (0, 4, 5, 7) (by simp [tets22]) hw_nn hw_sum ?_
              intro z h0 h4 h5 h7; fin_cases z <;> simp [w, hc'00_eq, hc'11_0] at h0 h4 h5 h7 ⊢
            · have hX1_gt : b'11 * α_b < X1 := lt_of_not_ge hX1_le
              have hc'11_pos : 0 < c'11 := (hX1_gt_case hX1_gt).2.2
              exfalso; linarith [hB2.1]
        refine ⟨hw_C22, ?_⟩
        rcases hL22_coords w with ⟨hL0, hL1, hL2, hL3⟩
        have hLw1 : L22 w 1 = y 1 := by
          rw [hL1, hw2, hw6, hw3, hw7]
          have h1 : g'11 * c'11 + b'11 * d'11 = Δ11 * y 1 := by linarith [hEq_X1]
          have h00 : (g00 * 0 + b00 * 0) / Δ10 = 0 := by ring
          rw [h1, h00, zero_add, mul_div_cancel_left₀ _ hΔ11_ne]
        have hLw2 : L22 w 2 = y 2 := by
          rw [hL2, hw0, hw4, hw2, hw6]
          have h1 : g'00 * c'00 + b'00 * d'00 = Δ00 * y 2 := hEq_Y0
          have h00 : (g11 * 0 + b11 * 0) / Δ10 = 0 := by ring
          rw [h1, h00, add_zero, mul_div_cancel_left₀ _ hΔ00_ne]
        have hTot := (hL22_sum w).trans hw_sum
        have hEv : u 0 * L22 w 0 + u 1 * L22 w 1 + u 2 * L22 w 2 + u 3 * L22 w 3 = c_y := by
          have he := hL22_eval w
          unfold pecsLinEval at he; rw [Fin.sum_univ_four] at he
          have hwg : w 0 + w 1 + w 2 + w 3 = α_g := by rw [hw0, hw1, hw2, hw3]; ring
          have hwb : w 4 + w 5 + w 6 + w 7 = α_b := by rw [hw4, hw5, hw6, hw7]; ring
          rw [he, hwg, hwb, hα_eval]
        have h03_sum : L22 w 0 + L22 w 3 = y 0 + y 3 := by linarith [hTot, hy_sum, hLw1, hLw2]
        have h03_ev : u 0 * L22 w 0 + u 3 * L22 w 3 = u 0 * y 0 + u 3 * y 3 := by
          rw [hLw1, hLw2] at hEv; linarith [hEv, hcy_eq]
        have hLw0_mul : Δ01 * (L22 w 0 - y 0) = 0 := by
          dsimp [Δ01]; linear_combination u 3 * h03_sum - h03_ev
        have hLw0 : L22 w 0 = y 0 := by
          rcases mul_eq_zero.mp hLw0_mul with h0 | h0
          · exact absurd h0 hΔ01_ne
          · linarith
        have hLw3 : L22 w 3 = y 3 := by linarith
        ext i; fin_cases i <;> assumption

    
    have hClampRecover : ∀ (A c d g b : ℝ),
        0 ≤ c → 0 ≤ d → c ≤ A → 0 < g → 0 < b →
        (d = 0 ∨ c = A) →
        min A ((g * c + b * d) / g) = c ∧ max 0 (((g * c + b * d) - g * A) / b) = d := by
      intro A c d g b _hc hd hcA hg hb hcompl
      have hg_ne : g ≠ 0 := ne_of_gt hg
      have hb_ne : b ≠ 0 := ne_of_gt hb
      rcases hcompl with rfl | rfl
      · have h1 : (g * c + b * 0) / g = c := by field_simp [hg_ne]; ring
        have hgc_le : g * c ≤ g * A := mul_le_mul_of_nonneg_left hcA (le_of_lt hg)
        have h2 : ((g * c + b * 0) - g * A) / b ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hb)
        exact ⟨by rw [h1]; exact min_eq_right hcA, max_eq_left h2⟩
      · have hbd_nn : 0 ≤ b * d := mul_nonneg (le_of_lt hb) hd
        have h1 : c ≤ (g * c + b * d) / g := (le_div_iff₀ hg).mpr (by linarith)
        have h2 : ((g * c + b * d) - g * c) / b = d := by field_simp [hb_ne]; ring
        exact ⟨min_eq_left h1, by rw [h2]; exact max_eq_right hd⟩

    have hLeftInv : ∀ w ∈ C22, σ22 (L22 w) = w := by
      rintro w ⟨τ, hτ, hw_nn, hw_sum_raw, hw_supp⟩
      have hw_sum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 = 1 := by
        rw [← hw_sum_raw, Fin.sum_univ_eight]
      let y := L22 w
      let wg := w 0 + w 1 + w 2 + w 3
      let wb := w 4 + w 5 + w 6 + w 7
      have hwg_nn : 0 ≤ wg := by dsimp [wg]; linarith [hw_nn 0, hw_nn 1, hw_nn 2, hw_nn 3]
      have hwb_nn : 0 ≤ wb := by dsimp [wb]; linarith [hw_nn 4, hw_nn 5, hw_nn 6, hw_nn 7]
      have hwgb_sum : wg + wb = 1 := by dsimp [wg, wb]; linarith [hw_sum]
      have hcy_eq : pecsLinEval u y = c_g * wg + c_b * wb := hL22_eval w
      have hαg_eq : (c_b - pecsLinEval u y) / (c_b - c_g) = wg := by
        rw [hcy_eq]
        calc (c_b - (c_g * wg + c_b * wb)) / (c_b - c_g)
            = (c_b * (wg + wb) - (c_g * wg + c_b * wb)) / (c_b - c_g) := by rw [hwgb_sum, mul_one]
          _ = wg := by field_simp [hcb_cg_ne]; ring
      have hαb_eq : (pecsLinEval u y - c_g) / (c_b - c_g) = wb := by
        rw [hcy_eq]
        calc (c_g * wg + c_b * wb - c_g) / (c_b - c_g)
            = (c_g * wg + c_b * wb - c_g * (wg + wb)) / (c_b - c_g) := by rw [hwgb_sum, mul_one]
          _ = wb := by field_simp [hcb_cg_ne]; ring
      rcases hL22_coords w with ⟨hy0, hy1, hy2, hy3⟩
      have hy_sum : y 0 + y 1 + y 2 + y 3 = wg + wb := by
        dsimp [y, wg, wb]; linarith [hL22_sum w]
      have hy_ev : u 0 * y 0 + u 1 * y 1 + u 2 * y 2 + u 3 * y 3 = c_g * wg + c_b * wb := by
        have := hcy_eq; unfold pecsLinEval at this; rwa [Fin.sum_univ_four] at this
      let X0 := Δ00 * y 0
      let Y0 := Δ00 * y 2
      let X1 := Δ11 * y 1
      let Y1 := Δ11 * y 3
      let H1 := g'00 * y 0 - g00 * y 2
      let H2 := b'11 * y 3 - b11 * y 1
      rcases hIds y wg wb X0 Y0 X1 Y1 H1 H2 rfl rfl rfl rfl rfl rfl hy_sum hy_ev with
        ⟨hId1, hId2, _, _, _, _⟩

      by_cases hw15 : w 1 = 0 ∧ w 5 = 0
      · rcases hw15 with ⟨hw1, hw5⟩
        have hCompl : (w 4 = 0 ∨ w 0 = wg) ∧ (w 3 = 0 ∨ w 7 = wb) := by
          simp only [tets22, List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨Or.inl (hw_supp 4 (by decide)),
                   Or.inr (by have h4 := hw_supp 4 (by decide); have h6 := hw_supp 6 (by decide); dsimp [wb]; linarith)⟩
          · exact ⟨Or.inl (hw_supp 4 (by decide)), Or.inl (hw_supp 3 (by decide))⟩
          · exact ⟨Or.inr (by have h2 := hw_supp 2 (by decide); have h3 := hw_supp 3 (by decide); dsimp [wg]; linarith),
                   Or.inl (hw_supp 3 (by decide))⟩
          · exact ⟨Or.inl (hw_supp 4 (by decide)),
                   Or.inr (by have h4 := hw_supp 4 (by decide); have h6 := hw_supp 6 (by decide); dsimp [wb]; linarith)⟩
          · exact ⟨Or.inl (hw_supp 4 (by decide)), Or.inl (hw_supp 3 (by decide))⟩
          · exact ⟨Or.inr (by have h2 := hw_supp 2 (by decide); have h3 := hw_supp 3 (by decide); dsimp [wg]; linarith),
                   Or.inl (hw_supp 3 (by decide))⟩
        have hX0 : X0 = g00 * w 0 + b00 * w 4 := by
          change Δ00 * L22 w 0 = _; rw [hy0, hw1, hw5]
          field_simp [hΔ00_ne, hΔ01_ne]; ring
        have hY1 : Y1 = b11 * w 7 + g11 * w 3 := by
          change Δ11 * L22 w 3 = _; rw [hy3, hw1, hw5]
          field_simp [hΔ11_ne, hΔ01_ne]; ring
        rcases hClampRecover wg (w 0) (w 4) g00 b00 (hw_nn 0) (hw_nn 4)
          (by dsimp [wg]; linarith [hw_nn 1, hw_nn 2, hw_nn 3]) hg00 hb00 hCompl.1 with ⟨hc00, hd00⟩
        rcases hClampRecover wb (w 7) (w 3) b11 g11 (hw_nn 7) (hw_nn 3)
          (by dsimp [wb]; linarith [hw_nn 4, hw_nn 5, hw_nn 6]) hb11 hg11 hCompl.2 with ⟨hd11, hc11⟩
        rw [← hX0] at hc00 hd00
        rw [← hY1] at hd11 hc11
        have hB1_ok : min wg (X0 / g00) + max 0 ((Y1 - b11 * wb) / g11) ≤ wg ∧
            max 0 ((X0 - g00 * wg) / b00) + min wb (Y1 / b11) ≤ wb := by
          rw [hc00, hc11, hd00, hd11]
          exact ⟨by dsimp [wg]; linarith [hw_nn 2], by dsimp [wb]; linarith [hw_nn 6]⟩
        dsimp only [σ22]
        change (let α_g := (c_b - pecsLinEval u y) / (c_b - c_g)
                let α_b := (pecsLinEval u y - c_g) / (c_b - c_g)
                let c00 := min α_g (X0 / g00)
                let d00 := max 0 ((X0 - g00 * α_g) / b00)
                let d11 := min α_b (Y1 / b11)
                let c11 := max 0 ((Y1 - b11 * α_b) / g11)
                let c'00 := min α_g (Y0 / g'00)
                let d'00 := max 0 ((Y0 - g'00 * α_g) / b'00)
                let d'11 := min α_b (X1 / b'11)
                let c'11 := max 0 ((X1 - b'11 * α_b) / g'11)
                if c00 + c11 ≤ α_g ∧ d00 + d11 ≤ α_b then
                  ![c00, 0, α_g - c00 - c11, c11, d00, 0, α_b - d00 - d11, d11]
                else
                  ![c'00, α_g - c'00 - c'11, 0, c'11, d'00, α_b - d'00 - d'11, 0, d'11]) = w
        rw [hαg_eq, hαb_eq, if_pos hB1_ok, hc00, hc11, hd00, hd11]
        ext z; fin_cases z <;> simp [wg, wb, hw1, hw5] <;> ring
      · 
        have hw15_pos : 0 < w 1 + w 5 := by
          by_contra hle
          exact hw15 ⟨le_antisymm (by linarith [hw_nn 5]) (hw_nn 1),
                      le_antisymm (by linarith [hw_nn 1]) (hw_nn 5)⟩
        have hτ3 : τ = (0, 1, 3, 7) ∨ τ = (0, 1, 5, 7) ∨ τ = (0, 4, 5, 7) := by
          simp only [tets22, List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso; exact hw15 ⟨hw_supp 1 (by decide), hw_supp 5 (by decide)⟩
          · exfalso; exact hw15 ⟨hw_supp 1 (by decide), hw_supp 5 (by decide)⟩
          · exfalso; exact hw15 ⟨hw_supp 1 (by decide), hw_supp 5 (by decide)⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hw2 : w 2 = 0 := by rcases hτ3 with rfl | rfl | rfl <;> exact hw_supp 2 (by decide)
        have hw6 : w 6 = 0 := by rcases hτ3 with rfl | rfl | rfl <;> exact hw_supp 6 (by decide)
        have hCompl' : (w 4 = 0 ∨ w 0 = wg) ∧ (w 3 = 0 ∨ w 7 = wb) := by
          rcases hτ3 with rfl | rfl | rfl
          · exact ⟨Or.inl (hw_supp 4 (by decide)),
                   Or.inr (by have h4 := hw_supp 4 (by decide); have h5 := hw_supp 5 (by decide); dsimp [wb]; linarith)⟩
          · exact ⟨Or.inl (hw_supp 4 (by decide)), Or.inl (hw_supp 3 (by decide))⟩
          · exact ⟨Or.inr (by have h1 := hw_supp 1 (by decide); have h3 := hw_supp 3 (by decide); dsimp [wg]; linarith),
                   Or.inl (hw_supp 3 (by decide))⟩
        have hY0 : Y0 = g'00 * w 0 + b'00 * w 4 := by
          change Δ00 * L22 w 2 = _; rw [hy2, hw2, hw6]
          field_simp [hΔ00_ne, hΔ10_ne]; ring
        have hX1 : X1 = b'11 * w 7 + g'11 * w 3 := by
          change Δ11 * L22 w 1 = _; rw [hy1, hw2, hw6]
          field_simp [hΔ11_ne, hΔ10_ne]; ring
        rcases hClampRecover wg (w 0) (w 4) g'00 b'00 (hw_nn 0) (hw_nn 4)
          (by dsimp [wg]; linarith [hw_nn 1, hw_nn 2, hw_nn 3]) hg'00 hb'00 hCompl'.1 with ⟨hc'00, hd'00⟩
        rcases hClampRecover wb (w 7) (w 3) b'11 g'11 (hw_nn 7) (hw_nn 3)
          (by dsimp [wb]; linarith [hw_nn 4, hw_nn 5, hw_nn 6]) hb'11 hg'11 hCompl'.2 with ⟨hd'11, hc'11⟩
        rw [← hY0] at hc'00 hd'00
        rw [← hX1] at hd'11 hc'11

        
        have hFail1 : 0 < H1 → b11 * wb < Y1 →
            wg < min wg (X0 / g00) + max 0 ((Y1 - b11 * wb) / g11) := by
          intro hH1 hY1_gt
          have hc11_pos : 0 < (Y1 - b11 * wb) / g11 := div_pos (by linarith) hg11
          have hc11_eq : max 0 ((Y1 - b11 * wb) / g11) = (Y1 - b11 * wb) / g11 :=
            max_eq_right (le_of_lt hc11_pos)
          rw [hc11_eq]
          by_cases hX0_le : X0 ≤ g00 * wg
          · have hc00_eq : min wg (X0 / g00) = X0 / g00 :=
              min_eq_right ((div_le_iff₀ hg00).mpr (by linarith))
            rw [hc00_eq]
            have hpos_rhs : 0 < Δ10 * H1 := mul_pos hΔ10 hH1
            have hneg : g00 * g11 * wg - g11 * X0 - g00 * (Y1 - b11 * wb) < 0 := by
              rw [hId1]; linarith
            have hmul : g00 * g11 * (X0 / g00 + (Y1 - b11 * wb) / g11) =
                g11 * X0 + g00 * (Y1 - b11 * wb) := by
              field_simp [hg00_ne, hg11_ne]
            have hgg_pos : 0 < g00 * g11 := mul_pos hg00 hg11
            exact (hMulLt hgg_pos).mp (by linarith)
          · have hX0_gt : g00 * wg < X0 := lt_of_not_ge hX0_le
            have hc00_eq : min wg (X0 / g00) = wg :=
              min_eq_left ((le_div_iff₀ hg00).mpr (by linarith))
            rw [hc00_eq]; linarith
        have hFail2 : 0 < H2 → g00 * wg < X0 →
            wb < max 0 ((X0 - g00 * wg) / b00) + min wb (Y1 / b11) := by
          intro hH2 hX0_gt
          have hd00_pos : 0 < (X0 - g00 * wg) / b00 := div_pos (by linarith) hb00
          have hd00_eq : max 0 ((X0 - g00 * wg) / b00) = (X0 - g00 * wg) / b00 :=
            max_eq_right (le_of_lt hd00_pos)
          rw [hd00_eq]
          by_cases hY1_le : Y1 ≤ b11 * wb
          · have hd11_eq : min wb (Y1 / b11) = Y1 / b11 :=
              min_eq_right ((div_le_iff₀ hb11).mpr (by linarith))
            rw [hd11_eq]
            have hpos_rhs : 0 < Δ10 * H2 := mul_pos hΔ10 hH2
            have hneg : b00 * b11 * wb - b11 * (X0 - g00 * wg) - b00 * Y1 < 0 := by
              rw [hId2]; linarith
            have hmul : b00 * b11 * ((X0 - g00 * wg) / b00 + Y1 / b11) =
                b11 * (X0 - g00 * wg) + b00 * Y1 := by
              field_simp [hb00_ne, hb11_ne]
            have hbb_pos : 0 < b00 * b11 := mul_pos hb00 hb11
            exact (hMulLt hbb_pos).mp (by linarith)
          · have hY1_gt : b11 * wb < Y1 := lt_of_not_ge hY1_le
            have hd11_eq : min wb (Y1 / b11) = wb :=
              min_eq_left ((le_div_iff₀ hb11).mpr (by linarith))
            rw [hd11_eq]; linarith

        have hB1_fail : ¬ (min wg (X0 / g00) + max 0 ((Y1 - b11 * wb) / g11) ≤ wg ∧
            max 0 ((X0 - g00 * wg) / b00) + min wb (Y1 / b11) ≤ wb) := by
          rcases hτ3 with rfl | rfl | rfl
          · 
            have hw4 : w 4 = 0 := hw_supp 4 (by decide)
            have hw5 : w 5 = 0 := hw_supp 5 (by decide)
            have hw1_pos : 0 < w 1 := by linarith
            have hw7_eq : w 7 = wb := by dsimp [wb]; linarith
            have hH1_val : H1 = (g'00 * g'11 * w 1) / Δ01 := by
              dsimp [H1, y]; rw [hy0, hy2, hw2, hw4, hw5, hw6]
              field_simp [hΔ00_ne, hΔ01_ne, hΔ10_ne]; ring
            have hH1_pos : 0 < H1 := by
              rw [hH1_val]; exact div_pos (mul_pos (mul_pos hg'00 hg'11) hw1_pos) hΔ01
            have hY1_diff : Y1 - b11 * wb = g11 * w 3 + (Δ11 * g'00 * w 1) / Δ01 := by
              dsimp [Y1, y]; rw [hy3, hw5, ← hw7_eq]
              field_simp [hΔ01_ne, hΔ11_ne]; ring
            have hY1_gt : b11 * wb < Y1 := by
              have h1 : 0 ≤ g11 * w 3 := mul_nonneg (le_of_lt hg11) (hw_nn 3)
              have h2 : 0 < (Δ11 * g'00 * w 1) / Δ01 :=
                div_pos (mul_pos (mul_pos hΔ11 hg'00) hw1_pos) hΔ01
              linarith
            have hgt := hFail1 hH1_pos hY1_gt
            exact fun h => not_lt_of_ge h.1 hgt
          · 
            have hw3 : w 3 = 0 := hw_supp 3 (by decide)
            have hw4 : w 4 = 0 := hw_supp 4 (by decide)
            have hw0_eq : w 0 = wg - w 1 := by dsimp [wg]; linarith
            have hw7_eq : w 7 = wb - w 5 := by dsimp [wb]; linarith
            have hH1_val : H1 = (g'00 * (g'11 * w 1 + b'11 * w 5)) / Δ01 := by
              dsimp [H1, y]; rw [hy0, hy2, hw2, hw4, hw6]
              field_simp [hΔ00_ne, hΔ01_ne, hΔ10_ne]; ring
            have hH2_val : H2 = (b'11 * (g'00 * w 1 + b'00 * w 5)) / Δ01 := by
              dsimp [H2, y]; rw [hy3, hy1, hw2, hw3, hw6]
              field_simp [hΔ01_ne, hΔ10_ne, hΔ11_ne]; ring
            have hH1_pos : 0 < H1 := by
              rw [hH1_val]
              have : 0 < g'11 * w 1 + b'11 * w 5 := by
                by_cases hw1_gt : 0 < w 1
                · have := mul_pos hg'11 hw1_gt
                  have := mul_nonneg (le_of_lt hb'11) (hw_nn 5)
                  linarith
                · have hw5_gt : 0 < w 5 := by linarith
                  have := mul_nonneg (le_of_lt hg'11) (hw_nn 1)
                  have := mul_pos hb'11 hw5_gt
                  linarith
              exact div_pos (mul_pos hg'00 this) hΔ01
            have hH2_pos : 0 < H2 := by
              rw [hH2_val]
              have : 0 < g'00 * w 1 + b'00 * w 5 := by
                by_cases hw1_gt : 0 < w 1
                · have := mul_pos hg'00 hw1_gt
                  have := mul_nonneg (le_of_lt hb'00) (hw_nn 5)
                  linarith
                · have hw5_gt : 0 < w 5 := by linarith
                  have := mul_nonneg (le_of_lt hg'00) (hw_nn 1)
                  have := mul_pos hb'00 hw5_gt
                  linarith
              exact div_pos (mul_pos hb'11 this) hΔ01
            have hSumExc : (X0 - g00 * wg) / Δ00 + (Y1 - b11 * wb) / Δ11 =
                (g'00 / Δ00) * w 1 + (b'11 / Δ11) * w 5 := by
              dsimp [X0, Y1, y]
              rw [hy0, hy3, hw3, hw4, hw0_eq, hw7_eq]
              field_simp [hΔ00_ne, hΔ01_ne, hΔ11_ne]
              dsimp [Δ00, Δ01, Δ11, g00, b00, g'00, b'00, g11, b11, g'11, b'11]
              ring
            have hSumExc_pos : 0 < (X0 - g00 * wg) / Δ00 + (Y1 - b11 * wb) / Δ11 := by
              rw [hSumExc]
              by_cases hw1_gt : 0 < w 1
              · have := mul_pos (div_pos hg'00 hΔ00) hw1_gt
                have := mul_nonneg (le_of_lt (div_pos hb'11 hΔ11)) (hw_nn 5)
                linarith
              · have hw5_gt : 0 < w 5 := by linarith
                have := mul_nonneg (le_of_lt (div_pos hg'00 hΔ00)) (hw_nn 1)
                have := mul_pos (div_pos hb'11 hΔ11) hw5_gt
                linarith
            by_cases hY1_gt : b11 * wb < Y1
            · have hgt := hFail1 hH1_pos hY1_gt
              exact fun h => not_lt_of_ge h.1 hgt
            · have hY1_le0 : (Y1 - b11 * wb) / Δ11 ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hΔ11)
              have hX0_div_pos : 0 < (X0 - g00 * wg) / Δ00 := by linarith
              have hX0_gt : g00 * wg < X0 := by
                by_contra hle
                have : (X0 - g00 * wg) / Δ00 ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hΔ00)
                linarith
              have hgt := hFail2 hH2_pos hX0_gt
              exact fun h => not_lt_of_ge h.2 hgt
          · 
            have hw1 : w 1 = 0 := hw_supp 1 (by decide)
            have hw3 : w 3 = 0 := hw_supp 3 (by decide)
            have hw5_pos : 0 < w 5 := by linarith
            have hw0_eq : w 0 = wg := by dsimp [wg]; linarith
            have hH2_val : H2 = (b'00 * b'11 * w 5) / Δ01 := by
              dsimp [H2, y]; rw [hy3, hy1, hw1, hw2, hw3, hw6]
              field_simp [hΔ01_ne, hΔ10_ne, hΔ11_ne]; ring
            have hH2_pos : 0 < H2 := by
              rw [hH2_val]; exact div_pos (mul_pos (mul_pos hb'00 hb'11) hw5_pos) hΔ01
            have hX0_diff : X0 - g00 * wg = b00 * w 4 + (Δ00 * b'11 * w 5) / Δ01 := by
              dsimp [X0, y]; rw [hy0, hw1, ← hw0_eq]
              field_simp [hΔ00_ne, hΔ01_ne]; ring
            have hX0_gt : g00 * wg < X0 := by
              have h1 : 0 ≤ b00 * w 4 := mul_nonneg (le_of_lt hb00) (hw_nn 4)
              have h2 : 0 < (Δ00 * b'11 * w 5) / Δ01 :=
                div_pos (mul_pos (mul_pos hΔ00 hb'11) hw5_pos) hΔ01
              linarith
            have hgt := hFail2 hH2_pos hX0_gt
            exact fun h => not_lt_of_ge h.2 hgt

        dsimp only [σ22]
        change (let α_g := (c_b - pecsLinEval u y) / (c_b - c_g)
                let α_b := (pecsLinEval u y - c_g) / (c_b - c_g)
                let c00 := min α_g (X0 / g00)
                let d00 := max 0 ((X0 - g00 * α_g) / b00)
                let d11 := min α_b (Y1 / b11)
                let c11 := max 0 ((Y1 - b11 * α_b) / g11)
                let c'00 := min α_g (Y0 / g'00)
                let d'00 := max 0 ((Y0 - g'00 * α_g) / b'00)
                let d'11 := min α_b (X1 / b'11)
                let c'11 := max 0 ((X1 - b'11 * α_b) / g'11)
                if c00 + c11 ≤ α_g ∧ d00 + d11 ≤ α_b then
                  ![c00, 0, α_g - c00 - c11, c11, d00, 0, α_b - d00 - d11, d11]
                else
                  ![c'00, α_g - c'00 - c'11, 0, c'11, d'00, α_b - d'00 - d'11, 0, d'11]) = w
        rw [hαg_eq, hαb_eq, if_neg hB1_fail, hc'00, hc'11, hd'00, hd'11]
        ext z; fin_cases z <;> simp [wg, wb, hw2, hw6] <;> ring

    refine ⟨?_, fun y hy hlo hhi => ⟨σ22 y, (hRightInv y hy hlo hhi).1, (hRightInv y hy hlo hhi).2⟩⟩
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = σ22 (L22 w₁) := (hLeftInv w₁ hw₁).symm
      _ = σ22 (L22 w₂) := by rw [hEq]
      _ = w₂ := hLeftInv w₂ hw₂

  
  
  
  have hList_get_eq : ∀ {α : Type} (l : List α) {i j : ℕ}
      (hi : i < l.length) (hj : j < l.length), i = j → l[i]'hi = l[j]'hj := by
    rintro α l i _ hi hj rfl; rfl

  have hPairGet : ∀ {α : Type} {R : α → α → Prop} (l : List α),
      List.Pairwise R l →
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → R (l[i]'hi) (l[j]'hj) := by
    intro α R l hpw
    induction l with
    | nil => intro i _ hi; exact absurd hi (Nat.not_lt_zero i)
    | cons hd tl ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hhd, htl⟩
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          exact hhd (tl[j']'hj') (List.getElem_mem hj')
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih htl i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

  have hNodupMapInj : ∀ {α β : Type} {f : α → β} (l : List α),
      (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
    intro α β f l hnod
    induction l with
    | nil => intro _ hx; cases hx
    | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnod
      rcases hnod with ⟨ha_not, htl_nod⟩
      intro x hx y hy hfxy
      rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exfalso; exact ha_not ⟨y, hytl, hfxy.symm⟩
      · exfalso; exact ha_not ⟨x, hxtl, hfxy⟩
      · exact ih htl_nod x hxtl y hytl hfxy

  have hKstFindFin : ∀ {α : Type} [DecidableEq α] (l : List α), l.Nodup →
      (∀ (x : α) (i : Fin l.length), kstFindFin l x = some i ↔ l[i.val]'i.isLt = x) ∧
      (∀ x : α, x ∈ l ↔ ∃ i : Fin l.length, kstFindFin l x = some i) := by
    intro α _ l hl
    have hSome : ∀ (x : α) (i : Fin l.length), kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
      intro x i
      constructor
      · intro hfind
        have hp := @List.find?_some (Fin l.length)
          (fun k => l[k.val]'k.isLt == x) i (List.finRange l.length) hfind
        exact beq_iff_eq.mp hp
      · intro hget
        cases hopt : kstFindFin l x with
        | none =>
          exfalso
          dsimp [kstFindFin] at hopt
          have hnone := List.find?_eq_none.mp hopt i (List.mem_finRange i)
          exact hnone (beq_iff_eq.mpr hget)
        | some j =>
          have hp := @List.find?_some (Fin l.length)
            (fun k => l[k.val]'k.isLt == x) j (List.finRange l.length) hopt
          have hj : l[j.val]'j.isLt = x := beq_iff_eq.mp hp
          have hij : j.val = i.val := (hl.getElem_inj_iff).mp (hj.trans hget.symm)
          exact congrArg some (Fin.ext hij)
    refine ⟨hSome, fun x => ⟨fun hx => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
      exact ⟨⟨k, hk⟩, (hSome x ⟨k, hk⟩).mpr hget⟩
    · rw [← (hSome x i).mp hi]
      exact List.getElem_mem _

  have hListLenSum4 : ∀ {α : Type} (l₁ l₂ : List α), l₁.length + l₂.length = 4 →
      (∃ b₀ b₁ b₂ b₃, l₁ = [] ∧ l₂ = [b₀, b₁, b₂, b₃]) ∨
      (∃ a₀ b₀ b₁ b₂, l₁ = [a₀] ∧ l₂ = [b₀, b₁, b₂]) ∨
      (∃ a₀ a₁ b₀ b₁, l₁ = [a₀, a₁] ∧ l₂ = [b₀, b₁]) ∨
      (∃ a₀ a₁ a₂ b₀, l₁ = [a₀, a₁, a₂] ∧ l₂ = [b₀]) ∨
      (∃ a₀ a₁ a₂ a₃, l₁ = [a₀, a₁, a₂, a₃] ∧ l₂ = []) := by
    intro α l₁ l₂
    rcases l₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
      rcases l₂ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩ <;>
      intro h <;> simp only [List.length_cons, List.length_nil] at h <;> try omega
    · exact Or.inl ⟨b₀, b₁, b₂, b₃, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₀, b₁, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, a₂, a₃, rfl, rfl⟩)))

  have hSumSingle : ∀ {n : ℕ} (v : Fin n), ∑ i : Fin n, (Pi.single v (1 : ℝ)) i = 1 := by
    intro n v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; exact Pi.single_eq_of_ne hne 1
    · intro hm; exact absurd (Finset.mem_univ v) hm

  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hvs
    refine ⟨fun i => ?_, hSumSingle v, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · by_cases h : i = v
      · exact absurd (h ▸ hvs) hi
      · simp [h]

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i (fun h => hi (hsub h))⟩

  have hPush_single : ∀ {a b : ℕ} (f : Fin a → Fin b) (i : Fin a),
      pbtcPushLinear f (Pi.single i 1) = Pi.single (f i) 1 := by
    intro a b f i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h

  have hPush_apply_of_inj : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → ∀ (w : Fin a → ℝ) (i : Fin a),
        pbtcPushLinear f w (f i) = w i := by
    intro a b f hinj w i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : f i ≠ f j := fun h => hne (hinj h).symm
      simp [Pi.single_eq_of_ne hne']
    · intro h; exact absurd (Finset.mem_univ i) h

  have hPush_inj : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → Function.Injective (pbtcPushLinear f) := by
    intro a b f hinj w₁ w₂ hEq
    ext i
    rw [← hPush_apply_of_inj hinj w₁ i, ← hPush_apply_of_inj hinj w₂ i, hEq]

  have hLin_comp_push : ∀ {a b d : ℕ}
      (L : (Fin b → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (f : Fin a → Fin b)
      (K : (Fin a → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
      (∀ i : Fin a, L (Pi.single (f i) 1) = K (Pi.single i 1)) →
      ∀ w : Fin a → ℝ, L (pbtcPushLinear f w) = K w := by
    intro a b d L f K hV w
    have hw : w = ∑ i : Fin a, w i • Pi.single i (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    change L (∑ i : Fin a, w i • Pi.single (f i) (1 : ℝ)) = K w
    conv_rhs => rw [hw, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hV i]

  have hLin_maps_simplex : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (s : Finset (Fin a)) (s' : Finset (Fin b)) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ i ∈ s, L (Pi.single i 1) ∈ zhSimplexCarrier b s') →
      L w ∈ zhSimplexCarrier b s' := by
    intro a b L s s' w ⟨hw_nn, hw_sum, hw_supp⟩ hVerts
    have hw_eq : w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases his : i ∈ s
      · simp [his]
      · simp [his, hw_supp i his]
    have hLw : L w = ∑ i ∈ s, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul L (w i) (Pi.single i 1)
    have hw_sum_s : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hLw]
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i his =>
        mul_nonneg (hw_nn i) ((hVerts i his).1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ i ∈ s, ∑ j : Fin b, w i * L (Pi.single i 1) j
          = ∑ i ∈ s, w i * ∑ j : Fin b, L (Pi.single i 1) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i * 1 :=
            Finset.sum_congr rfl fun i his => by rw [(hVerts i his).2.1]
        _ = 1 := by simp [hw_sum_s]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i his => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hVerts i his).2.2 j hj, mul_zero]

  have hTetFinset_map : ∀ {a b : ℕ} (f : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (pbtcMapTet f t) = (zhTetFinset t).image f := by
    intro a b f t
    ext j; simp [zhTetFinset, pbtcMapTet]

  have hPush_simplex_eq : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → ∀ (s : Finset (Fin a)),
        pbtcPushLinear f '' zhSimplexCarrier a s = zhSimplexCarrier b (s.image f) := by
    intro a b f hinj s
    ext w
    constructor
    · rintro ⟨w₀, hw₀, rfl⟩
      refine hLin_maps_simplex (pbtcPushLinear f) s (s.image f) w₀ hw₀ fun i hi => ?_
      rw [hPush_single]
      exact hSingle_mem (Finset.mem_image_of_mem f hi)
    · rintro ⟨hw_nn, hw_sum, hw_supp⟩
      let w₀ : Fin a → ℝ := fun i => w (f i)
      have hw₀_nn : ∀ i : Fin a, 0 ≤ w₀ i := fun i => hw_nn (f i)
      have hw₀_supp : ∀ i : Fin a, i ∉ s → w₀ i = 0 := by
        intro i his
        apply hw_supp (f i)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i', hi's, hfi⟩
        exact his (hinj hfi ▸ hi's)
      have hw₀_sum : ∑ i : Fin a, w₀ i = 1 := by
        have h1 : ∑ i : Fin a, w (f i) = ∑ j ∈ Finset.univ.image f, w j :=
          (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
        rw [show (∑ i : Fin a, w₀ i) = ∑ i : Fin a, w (f i) from rfl, h1, ← hw_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        apply hw_supp j
        intro hjs
        rcases Finset.mem_image.mp hjs with ⟨i, _, rfl⟩
        exact hj (Finset.mem_image_of_mem f (Finset.mem_univ i))
      refine ⟨w₀, ⟨hw₀_nn, hw₀_sum, hw₀_supp⟩, ?_⟩
      ext j
      by_cases hj : ∃ i : Fin a, f i = j
      · obtain ⟨i, rfl⟩ := hj
        exact hPush_apply_of_inj hinj w₀ i
      · push_neg at hj
        have hpush0 : pbtcPushLinear f w₀ j = 0 := by
          unfold pbtcPushLinear
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : j ≠ f i := (hj i).symm
          simp [Pi.single_eq_of_ne hne]
        have hw0 : w j = 0 := by
          apply hw_supp j
          intro hjs
          rcases Finset.mem_image.mp hjs with ⟨i, _, hfi⟩
          exact hj i hfi
        rw [hpush0, hw0]

  have hLinEval_neg : ∀ {n : ℕ} (u w : Fin n → ℝ),
      pecsLinEval (-u) w = - pecsLinEval u w := by
    intro n u w
    unfold pecsLinEval
    simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

  have hLinEval_le_of_verts : ∀ {a b : ℕ}
      (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (u : Fin b → ℝ)
      (s : Finset (Fin a)) (B : ℝ) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ z ∈ s, pecsLinEval u (L (Pi.single z 1)) ≤ B) →
      pecsLinEval u (L w) ≤ B := by
    intro a b L u s B w ⟨hw_nn, hw_sum, hw_supp⟩ hB
    have hw_eq : w = ∑ z ∈ s, w z • Pi.single z (1 : ℝ) := by
      ext z
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hzs : z ∈ s
      · simp [hzs]
      · simp [hzs, hw_supp z hzs]
    have hw_sum_s : ∑ z ∈ s, w z = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun z _ hzs => hw_supp z hzs
    have hLw : L w = ∑ z ∈ s, w z • L (Pi.single z 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => map_smul L (w z) (Pi.single z 1)
    have hEval_Lw : pecsLinEval u (L w) = ∑ z ∈ s, w z * pecsLinEval u (L (Pi.single z 1)) := by
      rw [hLw]
      unfold pecsLinEval
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin b, u i * ∑ z ∈ s, w z * L (Pi.single z 1) i
          = ∑ i : Fin b, ∑ z ∈ s, u i * (w z * L (Pi.single z 1) i) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ z ∈ s, ∑ i : Fin b, w z * (u i * L (Pi.single z 1) i) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ z ∈ s, w z * ∑ i : Fin b, u i * L (Pi.single z 1) i :=
              Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hEval_Lw]
    calc ∑ z ∈ s, w z * pecsLinEval u (L (Pi.single z 1))
        ≤ ∑ z ∈ s, w z * B :=
          Finset.sum_le_sum fun z hzs => mul_le_mul_of_nonneg_left (hB z hzs) (hw_nn z)
      _ = (∑ z ∈ s, w z) * B := (Finset.sum_mul s w B).symm
      _ = B := by rw [hw_sum_s, one_mul]

  have hLinEval_ge_of_verts : ∀ {a b : ℕ}
      (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (u : Fin b → ℝ)
      (s : Finset (Fin a)) (A : ℝ) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ z ∈ s, A ≤ pecsLinEval u (L (Pi.single z 1))) →
      A ≤ pecsLinEval u (L w) := by
    intro a b L u s A w hw hA
    have h := hLinEval_le_of_verts L (-u) s (-A) w hw fun z hz => by
      rw [hLinEval_neg]; linarith [hA z hz]
    rw [hLinEval_neg] at h
    linarith

  have hNegEval : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (s : Finset (Fin n)) (w : Fin n → ℝ),
      w ∈ zhSimplexCarrier n s →
      (∀ x ∈ s, u x < c) →
      pecsLinEval u w < c := by
    intro n u c s w ⟨hw_nn, hw_sum, hw_out⟩ hAllLt
    have hs_sum : ∑ x ∈ s, w x = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => hw_out x hx)]
      exact hw_sum
    have hex_pos : ∃ x₁ ∈ s, 0 < w x₁ := by
      by_contra hnot; push_neg at hnot
      have h0 : ∑ x ∈ s, w x = 0 :=
        Finset.sum_eq_zero (fun x hx => le_antisymm (hnot x hx) (hw_nn x))
      linarith
    rcases hex_pos with ⟨x₁, hx₁_s, hx₁_pos⟩
    have hDiff : pecsLinEval u w - c = ∑ x ∈ s, (u x - c) * w x := by
      dsimp [pecsLinEval]
      have hEval_s : (∑ i : Fin n, u i * w i) = ∑ x ∈ s, u x * w x :=
        (Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => by rw [hw_out x hx, mul_zero])).symm
      rw [hEval_s]
      calc (∑ x ∈ s, u x * w x) - c
          = (∑ x ∈ s, u x * w x) - c * (∑ x ∈ s, w x) := by rw [hs_sum, mul_one]
        _ = (∑ x ∈ s, u x * w x) - ∑ x ∈ s, c * w x := by rw [Finset.mul_sum]
        _ = ∑ x ∈ s, (u x - c) * w x := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun x _ => by ring)
    have hRestNonpos : ∑ x ∈ s.erase x₁, (u x - c) * w x ≤ 0 :=
      Finset.sum_nonpos fun x hx =>
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hAllLt x (Finset.mem_of_mem_erase hx)]) (hw_nn x)
    have hTermNeg : (u x₁ - c) * w x₁ < 0 :=
      mul_neg_of_neg_of_pos (by linarith [hAllLt x₁ hx₁_s]) hx₁_pos
    have hSplit := Finset.add_sum_erase s (fun x => (u x - c) * w x) hx₁_s
    linarith

  have hPosEval : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (s : Finset (Fin n)) (w : Fin n → ℝ),
      w ∈ zhSimplexCarrier n s →
      (∀ x ∈ s, c < u x) →
      c < pecsLinEval u w := by
    intro n u c s w hw hAllGt
    have h := hNegEval (-u) (-c) s w hw (fun x hx => by simp; linarith [hAllGt x hx])
    rw [hLinEval_neg] at h
    linarith

  have hVec_eq_of_sum_and_erase : ∀ {n : ℕ} (x y : Fin n → ℝ) (v₀ : Fin n),
      (∑ i : Fin n, x i) = (∑ i : Fin n, y i) →
      (∀ i : Fin n, i ≠ v₀ → x i = y i) →
      x = y := by
    intro n x y v₀ hsum hne
    have hEraseEq : ∑ i ∈ Finset.univ.erase v₀, x i = ∑ i ∈ Finset.univ.erase v₀, y i :=
      Finset.sum_congr rfl (fun i hi => hne i (Finset.ne_of_mem_erase hi))
    have hx_split := (Finset.add_sum_erase Finset.univ x (Finset.mem_univ v₀)).symm
    have hy_split := (Finset.add_sum_erase Finset.univ y (Finset.mem_univ v₀)).symm
    have hv₀_eq : x v₀ = y v₀ := by linarith
    ext i
    by_cases h : i = v₀
    · subst h; exact hv₀_eq
    · exact hne i h

  have hPrism6_mem : ∀ {N : ℕ} (g₀ g₁ g₂ b₀ b₁ b₂ : Fin N) (c₀ c₁ c₂ d₀ d₁ d₂ : ℝ),
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ d₀ → 0 ≤ d₁ → 0 ≤ d₂ →
      c₀ + c₁ + c₂ + d₀ + d₁ + d₂ = 1 →
      ((d₀ = 0 ∧ d₁ = 0) ∨ (d₀ = 0 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = 0)) →
      ∃ τ ∈ ([(g₀, g₁, g₂, b₂), (g₀, g₁, b₁, b₂), (g₀, b₀, b₁, b₂)] :
        List (Fin N × Fin N × Fin N × Fin N)),
        (c₀ • Pi.single g₀ (1 : ℝ) + c₁ • Pi.single g₁ 1 + c₂ • Pi.single g₂ 1 +
         d₀ • Pi.single b₀ 1 + d₁ • Pi.single b₁ 1 + d₂ • Pi.single b₂ 1) ∈
          zhSimplexCarrier N (zhTetFinset τ) := by
    intro N g₀ g₁ g₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ hc₀ hc₁ hc₂ hd₀ hd₁ hd₂ hsum hbr
    let z : Fin N → ℝ :=
      c₀ • Pi.single g₀ (1 : ℝ) + c₁ • Pi.single g₁ 1 + c₂ • Pi.single g₂ 1 +
      d₀ • Pi.single b₀ 1 + d₁ • Pi.single b₁ 1 + d₂ • Pi.single b₂ 1
    have hz_nn : ∀ w : Fin N, 0 ≤ z w := by
      intro w
      dsimp [z]
      have hp : ∀ v : Fin N, 0 ≤ (Pi.single v (1 : ℝ) : Fin N → ℝ) w := by
        intro v; by_cases h : w = v <;> simp [h]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hc₀ (hp g₀)) (mul_nonneg hc₁ (hp g₁))) (mul_nonneg hc₂ (hp g₂)))
        (mul_nonneg hd₀ (hp b₀))) (mul_nonneg hd₁ (hp b₁))) (mul_nonneg hd₂ (hp b₂))
    have hz_sum : ∑ w : Fin N, z w = 1 := by
      dsimp [z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
      exact hsum
    rcases hbr with ⟨hd0, hd1⟩ | ⟨hd0, hc2⟩ | ⟨hc1, hc2⟩
    · refine ⟨(g₀, g₁, g₂, b₂), by simp, ⟨hz_nn, hz_sum, ?_⟩⟩
      intro w hw
      have hne0 : w ≠ g₀ := fun h => hw (by simp [zhTetFinset, h])
      have hne1 : w ≠ g₁ := fun h => hw (by simp [zhTetFinset, h])
      have hne2 : w ≠ g₂ := fun h => hw (by simp [zhTetFinset, h])
      have hne3 : w ≠ b₂ := fun h => hw (by simp [zhTetFinset, h])
      dsimp [z]; simp [hd0, hd1, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
        Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3]
    · refine ⟨(g₀, g₁, b₁, b₂), by simp, ⟨hz_nn, hz_sum, ?_⟩⟩
      intro w hw
      have hne0 : w ≠ g₀ := fun h => hw (by simp [zhTetFinset, h])
      have hne1 : w ≠ g₁ := fun h => hw (by simp [zhTetFinset, h])
      have hne2 : w ≠ b₁ := fun h => hw (by simp [zhTetFinset, h])
      have hne3 : w ≠ b₂ := fun h => hw (by simp [zhTetFinset, h])
      dsimp [z]; simp [hd0, hc2, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
        Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3]
    · refine ⟨(g₀, b₀, b₁, b₂), by simp, ⟨hz_nn, hz_sum, ?_⟩⟩
      intro w hw
      have hne0 : w ≠ g₀ := fun h => hw (by simp [zhTetFinset, h])
      have hne1 : w ≠ b₀ := fun h => hw (by simp [zhTetFinset, h])
      have hne2 : w ≠ b₁ := fun h => hw (by simp [zhTetFinset, h])
      have hne3 : w ≠ b₂ := fun h => hw (by simp [zhTetFinset, h])
      dsimp [z]; simp [hc1, hc2, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
        Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3]

  
  have hEdgeCutProps : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (ab : Fin n × Fin n),
      u ab.1 < c → c < u ab.2 →
      pfgsEdgeCutVec u c ab ∈ zhSimplexCarrier n {ab.1, ab.2} ∧
      pecsLinEval u (pfgsEdgeCutVec u c ab) = c ∧
      pfgsEdgeCutVec u c ab ab.1 = (u ab.2 - c) / (u ab.2 - u ab.1) ∧
      pfgsEdgeCutVec u c ab ab.2 = (c - u ab.1) / (u ab.2 - u ab.1) ∧
      0 < pfgsEdgeCutVec u c ab ab.1 ∧
      0 < pfgsEdgeCutVec u c ab ab.2 := by
    intro n u c ab ha hb
    have hΔ : 0 < u ab.2 - u ab.1 := by linarith
    have hΔ_ne : u ab.2 - u ab.1 ≠ 0 := ne_of_gt hΔ
    have hab_ne : ab.1 ≠ ab.2 := fun h => by rw [h] at ha; linarith
    have hw1 : 0 < (u ab.2 - c) / (u ab.2 - u ab.1) := div_pos (by linarith) hΔ
    have hw2 : 0 < (c - u ab.1) / (u ab.2 - u ab.1) := div_pos (by linarith) hΔ
    have hval1 : pfgsEdgeCutVec u c ab ab.1 = (u ab.2 - c) / (u ab.2 - u ab.1) := by
      unfold pfgsEdgeCutVec
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne]
    have hval2 : pfgsEdgeCutVec u c ab ab.2 = (c - u ab.1) / (u ab.2 - u ab.1) := by
      unfold pfgsEdgeCutVec
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne.symm]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, hval1, hval2, hval1 ▸ hw1, hval2 ▸ hw2⟩
    · intro i
      unfold pfgsEdgeCutVec
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hp1 : 0 ≤ (Pi.single ab.1 (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = ab.1 <;> simp [h]
      have hp2 : 0 ≤ (Pi.single ab.2 (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = ab.2 <;> simp [h]
      exact add_nonneg (mul_nonneg (le_of_lt hw1) hp1) (mul_nonneg (le_of_lt hw2) hp2)
    · unfold pfgsEdgeCutVec
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
      field_simp [hΔ_ne]; ring
    · intro i hi
      have hne1 : i ≠ ab.1 := fun h => hi (by simp [h])
      have hne2 : i ≠ ab.2 := fun h => hi (by simp [h])
      unfold pfgsEdgeCutVec
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · unfold pecsLinEval pfgsEdgeCutVec
      have hEvSingle : ∀ v : Fin n, ∑ i : Fin n, u i * (Pi.single v (1 : ℝ) : Fin n → ℝ) i = u v := by
        intro v; rw [Finset.sum_eq_single v]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hm; exact absurd (Finset.mem_univ v) hm
      have hSplit : (∑ i : Fin n, u i *
            (((u ab.2 - c) / (u ab.2 - u ab.1)) * (Pi.single ab.1 (1 : ℝ) : Fin n → ℝ) i +
             ((c - u ab.1) / (u ab.2 - u ab.1)) * (Pi.single ab.2 (1 : ℝ) : Fin n → ℝ) i)) =
          ((u ab.2 - c) / (u ab.2 - u ab.1)) * (∑ i : Fin n, u i * (Pi.single ab.1 (1 : ℝ) : Fin n → ℝ) i) +
          ((c - u ab.1) / (u ab.2 - u ab.1)) * (∑ i : Fin n, u i * (Pi.single ab.2 (1 : ℝ) : Fin n → ℝ) i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hSplit, hEvSingle, hEvSingle]
      field_simp [hΔ_ne]; ring

  
  
  
  intro M u c_g c_b hNodup hCard4 hc_ne huv edges E sec M_col π_col
  have hE_len : (kstCutEdges M u c_b).length = E := rfl
  have hE_edges : edges.length = E := rfl
  have hMcol_n : M_col.n = E + E := rfl
  have hmin_cg : min c_g c_b ≤ c_g := min_le_left c_g c_b
  have hmin_cb : min c_g c_b ≤ c_b := min_le_right c_g c_b
  have hmax_cg : c_g ≤ max c_g c_b := le_max_left c_g c_b
  have hmax_cb : c_b ≤ max c_g c_b := le_max_right c_g c_b
  have hcb_cg_ne : c_b - c_g ≠ 0 := sub_ne_zero.mpr hc_ne.symm

  have huv_lt_iff : ∀ v : Fin M.n, u v < c_b ↔ u v < min c_g c_b := by
    intro v
    rcases huv v with hlo | hhi
    · exact ⟨fun _ => hlo, fun _ => lt_of_lt_of_le hlo hmin_cb⟩
    · exact ⟨fun h => absurd h (not_lt_of_ge (le_trans hmax_cb (le_of_lt hhi))),
             fun h => lt_of_lt_of_le h hmin_cb⟩
  have huv_gt_iff : ∀ v : Fin M.n, c_b < u v ↔ max c_g c_b < u v := by
    intro v
    rcases huv v with hlo | hhi
    · exact ⟨fun h => absurd h (not_lt_of_ge (le_trans (le_of_lt hlo) hmin_cb)),
             fun h => lt_of_le_of_lt hmax_cb h⟩
    · exact ⟨fun _ => hhi, fun _ => lt_of_le_of_lt hmax_cb hhi⟩
  have huv_dich : ∀ v : Fin M.n, u v < c_b ∨ c_b < u v := by
    intro v
    rcases huv v with hlo | hhi
    · exact Or.inl ((huv_lt_iff v).mpr hlo)
    · exact Or.inr ((huv_gt_iff v).mpr hhi)

  
  have hCut_mem : ∀ ab : Fin M.n × Fin M.n, ab ∈ edges ↔
      u ab.1 < c_b ∧ c_b < u ab.2 ∧ ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
    intro ⟨a, b⟩
    simp [edges, kstCutEdges, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange]

  have hEdgesNodup : edges.Nodup := by
    dsimp [edges, kstCutEdges]
    refine (List.nodup_flatMap.mpr ⟨?_, ?_⟩).filter _
    · intro a _
      exact (List.nodup_finRange M.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2)
    · refine (List.nodup_finRange M.n).pairwise_of_forall_ne (fun a₁ _ a₂ _ hne => ?_)
      intro p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨b₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

  let lexLt : (Fin M.n × Fin M.n) → (Fin M.n × Fin M.n) → Prop :=
    fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  have hLex_irrefl : ∀ p, ¬ lexLt p p := by
    rintro ⟨a, b⟩ (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have hLex_asymm : ∀ p q, lexLt p q → ¬ lexLt q p := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (h1 | ⟨rfl, h1⟩) (h2 | ⟨heq, h2⟩)
    · exact lt_asymm h1 h2
    · subst heq; exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
    · exact lt_asymm h1 h2
  have hProd_lex : ∀ l : List (Fin M.n), List.Pairwise (· < ·) l →
      List.Pairwise lexLt (l.flatMap fun a => (List.finRange M.n).map fun b => (a, b)) := by
    intro l hpw
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a tl ih =>
      rcases List.pairwise_cons.mp hpw with ⟨ha_lt, htl_pw⟩
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih htl_pw, ?_⟩
      · rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange M.n).imp (fun hb => Or.inr ⟨rfl, hb⟩)
      · intro p hp q hq
        rcases List.mem_map.mp hp with ⟨b₁, _, rfl⟩
        rcases List.mem_flatMap.mp hq with ⟨a₂, ha₂, hq'⟩
        rcases List.mem_map.mp hq' with ⟨b₂, _, rfl⟩
        exact Or.inl (ha_lt a₂ ha₂)
  have hEdges_lex : List.Pairwise lexLt edges := by
    dsimp [edges, kstCutEdges]
    exact (hProd_lex (List.finRange M.n) (List.pairwise_lt_finRange M.n)).filter _
  have hIdxLt_of_lex : ∀ (e₁ e₂ : Fin E),
      lexLt (edges[e₁.val]'e₁.isLt) (edges[e₂.val]'e₂.isLt) → e₁ < e₂ := by
    intro e₁ e₂ hlex
    rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · exact hlt
    · exact absurd hlex (hLex_irrefl _)
    · have hrev := hPairGet edges hEdges_lex e₂.val e₁.val e₂.isLt e₁.isLt hgt
      exact absurd hrev (hLex_asymm _ _ hlex)

  
  have hEdgeProps : ∀ e : Fin E,
      u (edges[e.val]'e.isLt).1 < min c_g c_b ∧
      max c_g c_b < u (edges[e.val]'e.isLt).2 ∧
      pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) ∈
        zhSimplexCarrier M.n {(edges[e.val]'e.isLt).1, (edges[e.val]'e.isLt).2} ∧
      pecsLinEval u (pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt)) = c_g ∧
      pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).1 =
        (u (edges[e.val]'e.isLt).2 - c_g) / (u (edges[e.val]'e.isLt).2 - u (edges[e.val]'e.isLt).1) ∧
      pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).2 =
        (c_g - u (edges[e.val]'e.isLt).1) / (u (edges[e.val]'e.isLt).2 - u (edges[e.val]'e.isLt).1) ∧
      0 < pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).1 ∧
      0 < pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).2 ∧
      pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) ∈
        zhSimplexCarrier M.n {(edges[e.val]'e.isLt).1, (edges[e.val]'e.isLt).2} ∧
      pecsLinEval u (pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt)) = c_b ∧
      pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).1 =
        (u (edges[e.val]'e.isLt).2 - c_b) / (u (edges[e.val]'e.isLt).2 - u (edges[e.val]'e.isLt).1) ∧
      pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).2 =
        (c_b - u (edges[e.val]'e.isLt).1) / (u (edges[e.val]'e.isLt).2 - u (edges[e.val]'e.isLt).1) ∧
      0 < pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).1 ∧
      0 < pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) (edges[e.val]'e.isLt).2 := by
    intro e
    let ab := edges[e.val]'e.isLt
    rcases (hCut_mem ab).mp (List.getElem_mem e.isLt) with ⟨ha_cb, hb_cb, _⟩
    have ha_min : u ab.1 < min c_g c_b := (huv_lt_iff ab.1).mp ha_cb
    have hb_max : max c_g c_b < u ab.2 := (huv_gt_iff ab.2).mp hb_cb
    rcases hEdgeCutProps u c_g ab (lt_of_lt_of_le ha_min hmin_cg)
      (lt_of_le_of_lt hmax_cg hb_max) with ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩
    rcases hEdgeCutProps u c_b ab ha_cb hb_cb with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
    exact ⟨ha_min, hb_max, hg1, hg2, hg3, hg4, hg5, hg6, hb1, hb2, hb3, hb4, hb5, hb6⟩

  
  rcases hKstFindFin edges hEdgesNodup with ⟨hFindSome, hMemFind⟩
  have hTet5Regimes : ∀ t ∈ M.tets,
      ((∀ v ∈ zhTetFinset t, u v < min c_g c_b) ∧ pfgsEmitSecTris M u c_b t = []) ∨
      ((∀ v ∈ zhTetFinset t, max c_g c_b < u v) ∧ pfgsEmitSecTris M u c_b t = []) ∨
      (∃ (a₀ a₁ a₂ b : Fin M.n) (e₀ e₁ e₂ : Fin E) (par : Bool),
        a₀ < a₁ ∧ a₁ < a₂ ∧ zhTetFinset t = {a₀, a₁, a₂, b} ∧
        u a₀ < min c_g c_b ∧ u a₁ < min c_g c_b ∧ u a₂ < min c_g c_b ∧ max c_g c_b < u b ∧
        edges[e₀.val]'e₀.isLt = (a₀, b) ∧
        edges[e₁.val]'e₁.isLt = (a₁, b) ∧
        edges[e₂.val]'e₂.isLt = (a₂, b) ∧
        pfgsEmitSecTris M u c_b t = [((e₀, e₁, e₂), par)]) ∨
      (∃ (a b₀ b₁ b₂ : Fin M.n) (e₀ e₁ e₂ : Fin E) (par : Bool),
        b₀ < b₁ ∧ b₁ < b₂ ∧ zhTetFinset t = {a, b₀, b₁, b₂} ∧
        u a < min c_g c_b ∧ max c_g c_b < u b₀ ∧ max c_g c_b < u b₁ ∧ max c_g c_b < u b₂ ∧
        edges[e₀.val]'e₀.isLt = (a, b₀) ∧
        edges[e₁.val]'e₁.isLt = (a, b₁) ∧
        edges[e₂.val]'e₂.isLt = (a, b₂) ∧
        pfgsEmitSecTris M u c_b t = [((e₀, e₁, e₂), par)]) ∨
      (∃ (a₀ a₁ b₀ b₁ : Fin M.n) (i₀₀ i₀₁ i₁₀ i₁₁ : Fin E) (par : Bool),
        a₀ < a₁ ∧ b₀ < b₁ ∧ zhTetFinset t = {a₀, a₁, b₀, b₁} ∧
        u a₀ < min c_g c_b ∧ u a₁ < min c_g c_b ∧ max c_g c_b < u b₀ ∧ max c_g c_b < u b₁ ∧
        edges[i₀₀.val]'i₀₀.isLt = (a₀, b₀) ∧
        edges[i₀₁.val]'i₀₁.isLt = (a₀, b₁) ∧
        edges[i₁₀.val]'i₁₀.isLt = (a₁, b₀) ∧
        edges[i₁₁.val]'i₁₁.isLt = (a₁, b₁) ∧
        pfgsEmitSecTris M u c_b t = [((i₀₀, i₁₀, i₁₁), !par), ((i₀₀, i₀₁, i₁₁), par)]) := by
    intro t ht
    let s := zhTetFinset t
    let A := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ u v < c_b) (Classical.propDecidable _))
    let Bp := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ c_b < u v) (Classical.propDecidable _))
    have hA_unfold :
        List.filter (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c_b) (Classical.propDecidable _))
          (List.finRange M.n) = A := rfl
    have hBp_unfold :
        List.filter (fun v => @decide (v ∈ zhTetFinset t ∧ c_b < u v) (Classical.propDecidable _))
          (List.finRange M.n) = Bp := rfl
    have hA_mem : ∀ v : Fin M.n, v ∈ A ↔ v ∈ s ∧ u v < c_b := by
      intro v; simp [A, List.mem_filter, List.mem_finRange]
    have hBp_mem : ∀ v : Fin M.n, v ∈ Bp ↔ v ∈ s ∧ c_b < u v := by
      intro v; simp [Bp, List.mem_filter, List.mem_finRange]
    have hA_nodup : A.Nodup := (List.nodup_finRange M.n).filter _
    have hBp_nodup : Bp.Nodup := (List.nodup_finRange M.n).filter _
    have hA_pw : List.Pairwise (· < ·) A := (List.pairwise_lt_finRange M.n).filter _
    have hBp_pw : List.Pairwise (· < ·) Bp := (List.pairwise_lt_finRange M.n).filter _
    have hDisj_AB : Disjoint A.toFinset Bp.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 := (hA_mem v).mp (List.mem_toFinset.mp hvA)
      have h2 := (hBp_mem v).mp (List.mem_toFinset.mp hvB)
      linarith
    have hUnion_AB : A.toFinset ∪ Bp.toFinset = s := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hA_mem, hBp_mem]
      constructor
      · rintro (⟨hvs, _⟩ | ⟨hvs, _⟩) <;> exact hvs
      · intro hvs
        rcases huv_dich v with hlt | hgt
        · exact Or.inl ⟨hvs, hlt⟩
        · exact Or.inr ⟨hvs, hgt⟩
    have hLen4 : A.length + Bp.length = 4 := by
      have hc := Finset.card_union_of_disjoint hDisj_AB
      rw [hUnion_AB, List.toFinset_card_of_nodup hA_nodup,
          List.toFinset_card_of_nodup hBp_nodup, hCard4 t ht] at hc
      exact hc.symm
    have hEdgeLookup : ∀ a ∈ A, ∀ b ∈ Bp, ∃ e : Fin E,
        kstFindFin (kstCutEdges M u c_b) (a, b) = some e ∧ edges[e.val]'e.isLt = (a, b) := by
      intro a ha b hb
      rcases (hA_mem a).mp ha with ⟨ha_s, ha_lt⟩
      rcases (hBp_mem b).mp hb with ⟨hb_s, hb_gt⟩
      have hm : (a, b) ∈ edges := (hCut_mem (a, b)).mpr ⟨ha_lt, hb_gt, t, ht, ha_s, hb_s⟩
      rcases (hMemFind (a, b)).mp hm with ⟨e, he⟩
      exact ⟨e, he, (hFindSome (a, b) e).mp he⟩
    rcases hListLenSum4 A Bp hLen4 with
      ⟨b₀, b₁, b₂, b₃, hA_eq, hBp_eq⟩ |
      ⟨a, b₀, b₁, b₂, hA_eq, hBp_eq⟩ |
      ⟨a₀, a₁, b₀, b₁, hA_eq, hBp_eq⟩ |
      ⟨a₀, a₁, a₂, b, hA_eq, hBp_eq⟩ |
      ⟨a₀, a₁, a₂, a₃, hA_eq, hBp_eq⟩
    · 
      right; left
      refine ⟨fun v hvs => ?_, ?_⟩
      · rcases huv_dich v with hlt | hgt
        · have hvA : v ∈ A := (hA_mem v).mpr ⟨hvs, hlt⟩
          rw [hA_eq] at hvA; cases hvA
        · exact (huv_gt_iff v).mp hgt
      · dsimp only [pfgsEmitSecTris]
        rw [hA_unfold, hBp_unfold, hA_eq, hBp_eq]
    · 
      right; right; right; left
      have hb_pw := hBp_pw; rw [hBp_eq] at hb_pw
      rcases List.pairwise_cons.mp hb_pw with ⟨hb0_lt, hb_pw1⟩
      rcases List.pairwise_cons.mp hb_pw1 with ⟨hb1_lt, _⟩
      have hb01 : b₀ < b₁ := hb0_lt b₁ (by simp)
      have hb12 : b₁ < b₂ := hb1_lt b₂ (by simp)
      have hs_eq : zhTetFinset t = {a, b₀, b₁, b₂} := by
        change s = _; rw [← hUnion_AB, hA_eq, hBp_eq]
        ext x; simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
      have ha_in : a ∈ A := by rw [hA_eq]; simp
      have hb0_in : b₀ ∈ Bp := by rw [hBp_eq]; simp
      have hb1_in : b₁ ∈ Bp := by rw [hBp_eq]; simp
      have hb2_in : b₂ ∈ Bp := by rw [hBp_eq]; simp
      rcases hEdgeLookup a ha_in b₀ hb0_in with ⟨e₀, he₀_f, he₀_g⟩
      rcases hEdgeLookup a ha_in b₁ hb1_in with ⟨e₁, he₁_f, he₁_g⟩
      rcases hEdgeLookup a ha_in b₂ hb2_in with ⟨e₂, he₂_f, he₂_g⟩
      let par := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
      refine ⟨a, b₀, b₁, b₂, e₀, e₁, e₂, par, hb01, hb12, hs_eq,
        (huv_lt_iff a).mp ((hA_mem a).mp ha_in).2,
        (huv_gt_iff b₀).mp ((hBp_mem b₀).mp hb0_in).2,
        (huv_gt_iff b₁).mp ((hBp_mem b₁).mp hb1_in).2,
        (huv_gt_iff b₂).mp ((hBp_mem b₂).mp hb2_in).2,
        he₀_g, he₁_g, he₂_g, ?_⟩
      dsimp only [pfgsEmitSecTris]
      rw [hA_unfold, hBp_unfold, hA_eq, hBp_eq]
      dsimp only
      rw [he₀_f, he₁_f, he₂_f]
    · 
      right; right; right; right
      have ha_pw := hA_pw; rw [hA_eq] at ha_pw
      have hb_pw := hBp_pw; rw [hBp_eq] at hb_pw
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp ha_pw).1 a₁ (by simp)
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hb_pw).1 b₁ (by simp)
      have hs_eq : zhTetFinset t = {a₀, a₁, b₀, b₁} := by
        change s = _; rw [← hUnion_AB, hA_eq, hBp_eq]
        ext x; simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]; tauto
      have ha0_in : a₀ ∈ A := by rw [hA_eq]; simp
      have ha1_in : a₁ ∈ A := by rw [hA_eq]; simp
      have hb0_in : b₀ ∈ Bp := by rw [hBp_eq]; simp
      have hb1_in : b₁ ∈ Bp := by rw [hBp_eq]; simp
      rcases hEdgeLookup a₀ ha0_in b₀ hb0_in with ⟨i₀₀, hi00_f, hi00_g⟩
      rcases hEdgeLookup a₀ ha0_in b₁ hb1_in with ⟨i₀₁, hi01_f, hi01_g⟩
      rcases hEdgeLookup a₁ ha1_in b₀ hb0_in with ⟨i₁₀, hi10_f, hi10_g⟩
      rcases hEdgeLookup a₁ ha1_in b₁ hb1_in with ⟨i₁₁, hi11_f, hi11_g⟩
      let par := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      refine ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, par, ha01, hb01, hs_eq,
        (huv_lt_iff a₀).mp ((hA_mem a₀).mp ha0_in).2,
        (huv_lt_iff a₁).mp ((hA_mem a₁).mp ha1_in).2,
        (huv_gt_iff b₀).mp ((hBp_mem b₀).mp hb0_in).2,
        (huv_gt_iff b₁).mp ((hBp_mem b₁).mp hb1_in).2,
        hi00_g, hi01_g, hi10_g, hi11_g, ?_⟩
      dsimp only [pfgsEmitSecTris]
      rw [hA_unfold, hBp_unfold, hA_eq, hBp_eq]
      dsimp only
      rw [hi00_f, hi01_f, hi10_f, hi11_f]
    · 
      right; right; left
      have ha_pw := hA_pw; rw [hA_eq] at ha_pw
      rcases List.pairwise_cons.mp ha_pw with ⟨ha0_lt, ha_pw1⟩
      rcases List.pairwise_cons.mp ha_pw1 with ⟨ha1_lt, _⟩
      have ha01 : a₀ < a₁ := ha0_lt a₁ (by simp)
      have ha12 : a₁ < a₂ := ha1_lt a₂ (by simp)
      have hs_eq : zhTetFinset t = {a₀, a₁, a₂, b} := by
        change s = _; rw [← hUnion_AB, hA_eq, hBp_eq]
        ext x; simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]; tauto
      have ha0_in : a₀ ∈ A := by rw [hA_eq]; simp
      have ha1_in : a₁ ∈ A := by rw [hA_eq]; simp
      have ha2_in : a₂ ∈ A := by rw [hA_eq]; simp
      have hb_in : b ∈ Bp := by rw [hBp_eq]; simp
      rcases hEdgeLookup a₀ ha0_in b hb_in with ⟨e₀, he₀_f, he₀_g⟩
      rcases hEdgeLookup a₁ ha1_in b hb_in with ⟨e₁, he₁_f, he₁_g⟩
      rcases hEdgeLookup a₂ ha2_in b hb_in with ⟨e₂, he₂_f, he₂_g⟩
      let par := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
      refine ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, par, ha01, ha12, hs_eq,
        (huv_lt_iff a₀).mp ((hA_mem a₀).mp ha0_in).2,
        (huv_lt_iff a₁).mp ((hA_mem a₁).mp ha1_in).2,
        (huv_lt_iff a₂).mp ((hA_mem a₂).mp ha2_in).2,
        (huv_gt_iff b).mp ((hBp_mem b).mp hb_in).2,
        he₀_g, he₁_g, he₂_g, ?_⟩
      dsimp only [pfgsEmitSecTris]
      rw [hA_unfold, hBp_unfold, hA_eq, hBp_eq]
      dsimp only
      rw [he₀_f, he₁_f, he₂_f]
    · 
      left
      refine ⟨fun v hvs => ?_, ?_⟩
      · rcases huv_dich v with hlt | hgt
        · exact (huv_lt_iff v).mp hlt
        · have hvB : v ∈ Bp := (hBp_mem v).mpr ⟨hvs, hgt⟩
          rw [hBp_eq] at hvB; cases hvB
      · dsimp only [pfgsEmitSecTris]
        rw [hA_unfold, hBp_unfold, hA_eq, hBp_eq]

  
  have hSecProps : ∀ tp ∈ sec,
      tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2 ∧
      ∃ t ∈ M.tets,
        tp ∈ pfgsEmitSecTris M u c_b t ∧
        (edges[tp.1.1.val]'tp.1.1.isLt).1 ∈ zhTetFinset t ∧
        (edges[tp.1.1.val]'tp.1.1.isLt).2 ∈ zhTetFinset t ∧
        (edges[tp.1.2.1.val]'tp.1.2.1.isLt).1 ∈ zhTetFinset t ∧
        (edges[tp.1.2.1.val]'tp.1.2.1.isLt).2 ∈ zhTetFinset t ∧
        (edges[tp.1.2.2.val]'tp.1.2.2.isLt).1 ∈ zhTetFinset t ∧
        (edges[tp.1.2.2.val]'tp.1.2.2.isLt).2 ∈ zhTetFinset t := by
    intro tp htp
    rcases List.mem_flatMap.mp htp with ⟨t, ht, htp_emit⟩
    rcases hTet5Regimes t ht with
      ⟨_, hEmpty⟩ | ⟨_, hEmpty⟩ |
      ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, par, ha01, ha12, hs_eq, _, _, _, _, he0, he1, he2, hEmit⟩ |
      ⟨a, b₀, b₁, b₂, e₀, e₁, e₂, par, hb01, hb12, hs_eq, _, _, _, _, he0, he1, he2, hEmit⟩ |
      ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, par, ha01, hb01, hs_eq, _, _, _, _,
        hi00, hi01, hi10, hi11, hEmit⟩
    · rw [hEmpty] at htp_emit; cases htp_emit
    · rw [hEmpty] at htp_emit; cases htp_emit
    · have htp_eq : tp = ((e₀, e₁, e₂), par) := by
        rw [hEmit] at htp_emit; exact List.mem_singleton.mp htp_emit
      subst htp_eq
      refine ⟨hIdxLt_of_lex e₀ e₁ (by rw [he0, he1]; exact Or.inl ha01),
              hIdxLt_of_lex e₁ e₂ (by rw [he1, he2]; exact Or.inl ha12),
              t, ht, htp_emit, ?_⟩
      dsimp only; rw [he0, he1, he2, hs_eq]; simp
    · have htp_eq : tp = ((e₀, e₁, e₂), par) := by
        rw [hEmit] at htp_emit; exact List.mem_singleton.mp htp_emit
      subst htp_eq
      refine ⟨hIdxLt_of_lex e₀ e₁ (by rw [he0, he1]; exact Or.inr ⟨rfl, hb01⟩),
              hIdxLt_of_lex e₁ e₂ (by rw [he1, he2]; exact Or.inr ⟨rfl, hb12⟩),
              t, ht, htp_emit, ?_⟩
      dsimp only; rw [he0, he1, he2, hs_eq]; simp
    · have htp_cases : tp = ((i₀₀, i₁₀, i₁₁), !par) ∨ tp = ((i₀₀, i₀₁, i₁₁), par) := by
        rw [hEmit] at htp_emit; simpa using htp_emit
      rcases htp_cases with rfl | rfl
      · refine ⟨hIdxLt_of_lex i₀₀ i₁₀ (by rw [hi00, hi10]; exact Or.inl ha01),
                hIdxLt_of_lex i₁₀ i₁₁ (by rw [hi10, hi11]; exact Or.inr ⟨rfl, hb01⟩),
                t, ht, htp_emit, ?_⟩
        dsimp only; rw [hi00, hi10, hi11, hs_eq]; simp
      · refine ⟨hIdxLt_of_lex i₀₀ i₀₁ (by rw [hi00, hi01]; exact Or.inr ⟨rfl, hb01⟩),
                hIdxLt_of_lex i₀₁ i₁₁ (by rw [hi01, hi11]; exact Or.inl ha01),
                t, ht, htp_emit, ?_⟩
        dsimp only; rw [hi00, hi01, hi11, hs_eq]; simp

  
  
  
  let gIdx : Fin E → Fin (E + E) := fun e =>
    ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right E E)⟩
  let bIdx : Fin E → Fin (E + E) := fun e =>
    ⟨E + e.val, Nat.add_lt_add_left e.isLt E⟩
  have hgIdx_inj : Function.Injective gIdx := fun e₁ e₂ h => by
    have hv := congrArg Fin.val h; exact Fin.ext hv
  have hbIdx_inj : Function.Injective bIdx := fun e₁ e₂ h => by
    have hv := congrArg Fin.val h; dsimp [bIdx] at hv; exact Fin.ext (by omega)
  have hgb_ne : ∀ e₁ e₂ : Fin E, gIdx e₁ ≠ bIdx e₂ := by
    intro e₁ e₂ h
    have hv := congrArg Fin.val h
    have hlt := e₁.isLt
    dsimp [gIdx, bIdx] at hv
    omega

  have hSumEE : ∀ f : Fin (E + E) → ℝ,
      (∑ z : Fin (E + E), f z) = (∑ e : Fin E, f (gIdx e)) + (∑ e : Fin E, f (bIdx e)) := by
    intro f
    have hDisj : Disjoint (Finset.univ.image gIdx) (Finset.univ.image bIdx) := by
      rw [Finset.disjoint_left]
      intro z hzg hzb
      rcases Finset.mem_image.mp hzg with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hzb with ⟨e₂, _, heq⟩
      exact hgb_ne e₁ e₂ heq.symm
    have hUnion : Finset.univ.image gIdx ∪ Finset.univ.image bIdx = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases hz : z.val < E
      · exact Or.inl ⟨⟨z.val, hz⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨z.val - E, by have := z.isLt; omega⟩, Fin.ext (by dsimp [bIdx]; omega)⟩
    rw [← hUnion, Finset.sum_union hDisj,
        Finset.sum_image (fun x _ y _ h => hgIdx_inj h),
        Finset.sum_image (fun x _ y _ h => hbIdx_inj h)]

  have hπ_g : ∀ e : Fin E,
      π_col (Pi.single (gIdx e) 1) = pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) := by
    intro e
    change (Fintype.linearCombination ℝ _) (Pi.single (gIdx e) 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    have hlt : (gIdx e).val < E := e.isLt
    simp only [hlt, ↓reduceDIte]
    rfl

  have hπ_b : ∀ e : Fin E,
      π_col (Pi.single (bIdx e) 1) = pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) := by
    intro e
    change (Fintype.linearCombination ℝ _) (Pi.single (bIdx e) 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    have hnot : ¬ (bIdx e).val < E := by dsimp [bIdx]; omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    exact hList_get_eq edges _ e.isLt (by dsimp [bIdx]; omega)

  have hπ_apply : ∀ (z : Fin (E + E) → ℝ) (v : Fin M.n),
      π_col z v = ∑ e : Fin E,
        (z (gIdx e) * pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) v +
         z (bIdx e) * pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) v) := by
    intro z v
    have hz_eq : z = ∑ w : Fin (E + E), z w • Pi.single w (1 : ℝ) := by
      ext w; simp [Finset.sum_apply, Pi.single_apply]
    change π_col z v = _
    conv_lhs => rw [hz_eq, map_sum]
    simp only [map_smul]
    rw [Finset.sum_apply, hSumEE (fun w => (z w • π_col (Pi.single w 1)) v),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, hπ_g e, hπ_b e]

  have hπ_eval : ∀ z : Fin (E + E) → ℝ,
      pecsLinEval u (π_col z) =
        c_g * (∑ e : Fin E, z (gIdx e)) + c_b * (∑ e : Fin E, z (bIdx e)) := by
    intro z
    have hz_eq : z = ∑ w : Fin (E + E), z w • Pi.single w (1 : ℝ) := by
      ext w; simp [Finset.sum_apply, Pi.single_apply]
    change pecsLinEval u (π_col z) = _
    conv_lhs => rw [hz_eq, map_sum]
    simp only [map_smul]
    unfold pecsLinEval
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hSwap : (∑ i : Fin M.n, u i * ∑ w : Fin (E + E), z w * π_col (Pi.single w 1) i) =
        ∑ w : Fin (E + E), z w * ∑ i : Fin M.n, u i * π_col (Pi.single w 1) i := by
      calc ∑ i : Fin M.n, u i * ∑ w : Fin (E + E), z w * π_col (Pi.single w 1) i
          = ∑ i : Fin M.n, ∑ w : Fin (E + E), u i * (z w * π_col (Pi.single w 1) i) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ w : Fin (E + E), ∑ i : Fin M.n, z w * (u i * π_col (Pi.single w 1) i) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ w : Fin (E + E), z w * ∑ i : Fin M.n, u i * π_col (Pi.single w 1) i :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hSwap, hSumEE]
    have hSg : (∑ e : Fin E, z (gIdx e) * ∑ i : Fin M.n, u i * π_col (Pi.single (gIdx e) 1) i) =
        c_g * ∑ e : Fin E, z (gIdx e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hπ_g e]
      have hev : (∑ i : Fin M.n, u i * pfgsEdgeCutVec u c_g (edges[e.val]'e.isLt) i) = c_g :=
        (hEdgeProps e).2.2.2.1
      rw [hev]; ring
    have hSb : (∑ e : Fin E, z (bIdx e) * ∑ i : Fin M.n, u i * π_col (Pi.single (bIdx e) 1) i) =
        c_b * ∑ e : Fin E, z (bIdx e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hπ_b e]
      have hev : (∑ i : Fin M.n, u i * pfgsEdgeCutVec u c_b (edges[e.val]'e.isLt) i) = c_b :=
        (hEdgeProps e).2.2.2.2.2.2.2.2.2.1
      rw [hev]; ring
    rw [hSg, hSb]

  
  have hPrismTet_maps : ∀ τ ∈ M_col.tets,
      (∃ tp ∈ sec,
        τ ∈ ([ (gIdx tp.1.1, gIdx tp.1.2.1, gIdx tp.1.2.2, bIdx tp.1.2.2),
               (gIdx tp.1.1, gIdx tp.1.2.1, bIdx tp.1.2.1, bIdx tp.1.2.2),
               (gIdx tp.1.1, bIdx tp.1.1, bIdx tp.1.2.1, bIdx tp.1.2.2) ] :
             List (Fin (E + E) × Fin (E + E) × Fin (E + E) × Fin (E + E)))) ∧
      (∀ tp ∈ sec,
        τ ∈ ([ (gIdx tp.1.1, gIdx tp.1.2.1, gIdx tp.1.2.2, bIdx tp.1.2.2),
               (gIdx tp.1.1, gIdx tp.1.2.1, bIdx tp.1.2.1, bIdx tp.1.2.2),
               (gIdx tp.1.1, bIdx tp.1.1, bIdx tp.1.2.1, bIdx tp.1.2.2) ] :
             List (Fin (E + E) × Fin (E + E) × Fin (E + E) × Fin (E + E))) →
        ∀ t ∈ M.tets,
          (edges[tp.1.1.val]'tp.1.1.isLt).1 ∈ zhTetFinset t →
          (edges[tp.1.1.val]'tp.1.1.isLt).2 ∈ zhTetFinset t →
          (edges[tp.1.2.1.val]'tp.1.2.1.isLt).1 ∈ zhTetFinset t →
          (edges[tp.1.2.1.val]'tp.1.2.1.isLt).2 ∈ zhTetFinset t →
          (edges[tp.1.2.2.val]'tp.1.2.2.isLt).1 ∈ zhTetFinset t →
          (edges[tp.1.2.2.val]'tp.1.2.2.isLt).2 ∈ zhTetFinset t →
          ∀ w ∈ zhTetFinset τ,
            π_col (Pi.single w 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
            min c_g c_b ≤ pecsLinEval u (π_col (Pi.single w 1)) ∧
            pecsLinEval u (π_col (Pi.single w 1)) ≤ max c_g c_b) := by
    intro τ hτ
    refine ⟨List.mem_flatMap.mp hτ, ?_⟩
    intro tp _ hτ_tp t _ h0a h0b h1a h1b h2a h2b w hw
    have hg_ok : ∀ e : Fin E, (edges[e.val]'e.isLt).1 ∈ zhTetFinset t →
        (edges[e.val]'e.isLt).2 ∈ zhTetFinset t →
        π_col (Pi.single (gIdx e) 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
        min c_g c_b ≤ pecsLinEval u (π_col (Pi.single (gIdx e) 1)) ∧
        pecsLinEval u (π_col (Pi.single (gIdx e) 1)) ≤ max c_g c_b := by
      intro e hea heb
      have hsub : ({(edges[e.val]'e.isLt).1, (edges[e.val]'e.isLt).2} : Finset (Fin M.n)) ⊆
          zhTetFinset t := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [hπ_g e]
      exact ⟨hSimp_mono hsub (hEdgeProps e).2.2.1,
             (hEdgeProps e).2.2.2.1.symm ▸ hmin_cg,
             (hEdgeProps e).2.2.2.1.symm ▸ hmax_cg⟩
    have hb_ok : ∀ e : Fin E, (edges[e.val]'e.isLt).1 ∈ zhTetFinset t →
        (edges[e.val]'e.isLt).2 ∈ zhTetFinset t →
        π_col (Pi.single (bIdx e) 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
        min c_g c_b ≤ pecsLinEval u (π_col (Pi.single (bIdx e) 1)) ∧
        pecsLinEval u (π_col (Pi.single (bIdx e) 1)) ≤ max c_g c_b := by
      intro e hea heb
      have hsub : ({(edges[e.val]'e.isLt).1, (edges[e.val]'e.isLt).2} : Finset (Fin M.n)) ⊆
          zhTetFinset t := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [hπ_b e]
      exact ⟨hSimp_mono hsub (hEdgeProps e).2.2.2.2.2.2.2.2.1,
             (hEdgeProps e).2.2.2.2.2.2.2.2.2.1.symm ▸ hmin_cb,
             (hEdgeProps e).2.2.2.2.2.2.2.2.2.1.symm ▸ hmax_cb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_tp
    rcases hτ_tp with rfl | rfl | rfl <;>
      (simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw;
       rcases hw with rfl | rfl | rfl | rfl)
    · exact hg_ok tp.1.1 h0a h0b
    · exact hg_ok tp.1.2.1 h1a h1b
    · exact hg_ok tp.1.2.2 h2a h2b
    · exact hb_ok tp.1.2.2 h2a h2b
    · exact hg_ok tp.1.1 h0a h0b
    · exact hg_ok tp.1.2.1 h1a h1b
    · exact hb_ok tp.1.2.1 h1a h1b
    · exact hb_ok tp.1.2.2 h2a h2b
    · exact hg_ok tp.1.1 h0a h0b
    · exact hb_ok tp.1.1 h0a h0b
    · exact hb_ok tp.1.2.1 h1a h1b
    · exact hb_ok tp.1.2.2 h2a h2b

  
  have hC2 : π_col '' M_col.carrier =
      {y ∈ M.carrier | min c_g c_b ≤ pecsLinEval u y ∧ pecsLinEval u y ≤ max c_g c_b} := by
    ext y
    constructor
    · 
      rintro ⟨z, ⟨τ, hτ, hz⟩, rfl⟩
      rcases hPrismTet_maps τ hτ with ⟨⟨tp, htp, hτ_tp⟩, hMap⟩
      rcases hSecProps tp htp with ⟨_, _, t, ht, _, h0a, h0b, h1a, h1b, h2a, h2b⟩
      have hVerts := hMap tp htp hτ_tp t ht h0a h0b h1a h1b h2a h2b
      refine ⟨⟨t, ht, hLin_maps_simplex π_col (zhTetFinset τ) (zhTetFinset t) z hz
        (fun w hw => (hVerts w hw).1)⟩,
        hLinEval_ge_of_verts π_col u (zhTetFinset τ) (min c_g c_b) z hz
          (fun w hw => (hVerts w hw).2.1),
        hLinEval_le_of_verts π_col u (zhTetFinset τ) (max c_g c_b) z hz
          (fun w hw => (hVerts w hw).2.2)⟩
    · 
      rintro ⟨⟨t, ht, hy_t⟩, hcy_lo, hcy_hi⟩
      let c_y := pecsLinEval u y
      let α_g := (c_b - c_y) / (c_b - c_g)
      let α_b := (c_y - c_g) / (c_b - c_g)
      have hα_nn : 0 ≤ α_g ∧ 0 ≤ α_b := by
        dsimp [α_g, α_b, c_y]
        rcases lt_or_gt_of_ne hc_ne with hlt | hgt
        · have hlo : c_g ≤ pecsLinEval u y := by rwa [min_eq_left (le_of_lt hlt)] at hcy_lo
          have hhi : pecsLinEval u y ≤ c_b := by rwa [max_eq_right (le_of_lt hlt)] at hcy_hi
          exact ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith)⟩
        · have hlo : c_b ≤ pecsLinEval u y := by rwa [min_eq_right (le_of_lt hgt)] at hcy_lo
          have hhi : pecsLinEval u y ≤ c_g := by rwa [max_eq_left (le_of_lt hgt)] at hcy_hi
          exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
                 div_nonneg_of_nonpos (by linarith) (by linarith)⟩
      have hα_sum : α_g + α_b = 1 := by dsimp [α_g, α_b]; field_simp [hcb_cg_ne]; ring
      have hα_eval : c_g * α_g + c_b * α_b = c_y := by dsimp [α_g, α_b]; field_simp [hcb_cg_ne]; ring

      rcases hTet5Regimes t ht with
        ⟨hAllLt, _⟩ | ⟨hAllGt, _⟩ |
        ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, par, ha01, ha12, hs_eq,
          hua0, hua1, hua2, hub, he0, he1, he2, hEmit⟩ |
        ⟨a, b₀, b₁, b₂, e₀, e₁, e₂, par, hb01, hb12, hs_eq,
          hua, hub0, hub1, hub2, he0, he1, he2, hEmit⟩ |
        ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, par, ha01, hb01, hs_eq,
          hua0, hua1, hub0, hub1, hi00, hi01, hi10, hi11, hEmit⟩
      · 
        exfalso; linarith [hNegEval u (min c_g c_b) (zhTetFinset t) y hy_t hAllLt]
      · 
        exfalso; linarith [hPosEval u (max c_g c_b) (zhTetFinset t) y hy_t hAllGt]
      · 
        have ha02 : a₀ < a₂ := lt_trans ha01 ha12
        have ha0b : a₀ ≠ b := fun h => by rw [h] at hua0; linarith [hmin_cg, hmax_cg]
        have ha1b : a₁ ≠ b := fun h => by rw [h] at hua1; linarith [hmin_cg, hmax_cg]
        have ha2b : a₂ ≠ b := fun h => by rw [h] at hua2; linarith [hmin_cg, hmax_cg]
        have hy_4sum : y a₀ + y a₁ + y a₂ + y b = 1 := by
          have hs_sum : ∑ v ∈ zhTetFinset t, y v = 1 := by
            rw [← hy_t.2.1]
            exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hy_t.2.2 v hv
          rw [hs_eq] at hs_sum
          rw [Finset.sum_insert (by simp [Fin.ne_of_lt ha01, Fin.ne_of_lt ha02, ha0b]),
              Finset.sum_insert (by simp [Fin.ne_of_lt ha12, ha1b]),
              Finset.sum_insert (by simp [ha2b]), Finset.sum_singleton] at hs_sum
          linarith
        have hy_4ev : u a₀ * y a₀ + u a₁ * y a₁ + u a₂ * y a₂ + u b * y b = c_y := by
          have hs_ev : ∑ v ∈ zhTetFinset t, u v * y v = c_y := by
            change ∑ v ∈ zhTetFinset t, u v * y v = ∑ v : Fin M.n, u v * y v
            exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
              rw [hy_t.2.2 v hv, mul_zero]
          rw [hs_eq] at hs_ev
          rw [Finset.sum_insert (by simp [Fin.ne_of_lt ha01, Fin.ne_of_lt ha02, ha0b]),
              Finset.sum_insert (by simp [Fin.ne_of_lt ha12, ha1b]),
              Finset.sum_insert (by simp [ha2b]), Finset.sum_singleton] at hs_ev
          linarith
        let γ_g := u b - c_g
        let γ_b := u b - c_b
        have hγg : 0 < γ_g := by dsimp [γ_g]; linarith
        have hγb : 0 < γ_b := by dsimp [γ_b]; linarith
        let m₀ := (u b - u a₀) * y a₀
        let m₁ := (u b - u a₁) * y a₁
        let m₂ := (u b - u a₂) * y a₂
        have hm₀_nn : 0 ≤ m₀ := mul_nonneg (by linarith) (hy_t.1 a₀)
        have hm₁_nn : 0 ≤ m₁ := mul_nonneg (by linarith) (hy_t.1 a₁)
        have hm₂_nn : 0 ≤ m₂ := mul_nonneg (by linarith) (hy_t.1 a₂)
        have hm_sum : m₀ + m₁ + m₂ = γ_g * α_g + γ_b * α_b := by
          dsimp [m₀, m₁, m₂, γ_g, γ_b]
          linear_combination u b * hy_4sum - hy_4ev + hα_eval - u b * hα_sum
        rcases hPartB.1 γ_g γ_b α_g α_b m₀ m₁ m₂ hγg hγb hα_nn.1 hα_nn.2 hα_sum
          hm₀_nn hm₁_nn hm₂_nn hm_sum with
          ⟨c₀, c₁, c₂, d₀, d₁, d₂, hc₀, hc₁, hc₂, hd₀, hd₁, hd₂,
            hbin0, hbin1, hbin2, hc_sum, hd_sum, hbr⟩
        let z : Fin (E + E) → ℝ :=
          c₀ • Pi.single (gIdx e₀) (1 : ℝ) + c₁ • Pi.single (gIdx e₁) 1 +
          c₂ • Pi.single (gIdx e₂) 1 + d₀ • Pi.single (bIdx e₀) 1 +
          d₁ • Pi.single (bIdx e₁) 1 + d₂ • Pi.single (bIdx e₂) 1
        have htp_sec : ((e₀, e₁, e₂), par) ∈ sec :=
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEmit]; simp⟩
        rcases hPrism6_mem (gIdx e₀) (gIdx e₁) (gIdx e₂) (bIdx e₀) (bIdx e₁) (bIdx e₂)
          c₀ c₁ c₂ d₀ d₁ d₂ hc₀ hc₁ hc₂ hd₀ hd₁ hd₂ (by linarith) hbr with ⟨τ, hτ_loc, hz_τ⟩
        have hτ_Mcol : τ ∈ M_col.tets :=
          List.mem_flatMap.mpr ⟨((e₀, e₁, e₂), par), htp_sec, hτ_loc⟩
        have hz_carr : z ∈ M_col.carrier := ⟨τ, hτ_Mcol, hz_τ⟩
        have hπz_eq : π_col z =
            c₀ • pfgsEdgeCutVec u c_g (a₀, b) + c₁ • pfgsEdgeCutVec u c_g (a₁, b) +
            c₂ • pfgsEdgeCutVec u c_g (a₂, b) + d₀ • pfgsEdgeCutVec u c_b (a₀, b) +
            d₁ • pfgsEdgeCutVec u c_b (a₁, b) + d₂ • pfgsEdgeCutVec u c_b (a₂, b) := by
          dsimp [z]
          simp only [map_add, map_smul, hπ_g, hπ_b, he0, he1, he2]
        have hπz_in_t : π_col z ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
          rcases hPrismTet_maps τ hτ_Mcol with ⟨_, hMap⟩
          exact hLin_maps_simplex π_col (zhTetFinset τ) (zhTetFinset t) z hz_τ fun w hw =>
            (hMap ((e₀, e₁, e₂), par) htp_sec hτ_loc t ht
              (by rw [he0, hs_eq]; simp) (by rw [he0, hs_eq]; simp)
              (by rw [he1, hs_eq]; simp) (by rw [he1, hs_eq]; simp)
              (by rw [he2, hs_eq]; simp) (by rw [he2, hs_eq]; simp) w hw).1
        refine ⟨z, hz_carr, hVec_eq_of_sum_and_erase (π_col z) y b
          (hπz_in_t.2.1.trans hy_t.2.1.symm) ?_⟩
        intro i hi_ne_b
        by_cases his : i ∈ zhTetFinset t
        · rw [hs_eq] at his
          simp only [Finset.mem_insert, Finset.mem_singleton] at his
          rcases his with rfl | rfl | rfl | rfl
          · rw [hπz_eq]
            simp only [pfgsEdgeCutVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne ha0b,
              Pi.single_eq_of_ne (Fin.ne_of_lt ha01), Pi.single_eq_of_ne ha1b,
              Pi.single_eq_of_ne (Fin.ne_of_lt ha02), Pi.single_eq_of_ne ha2b]
            have hΔ_ne : u b - u i ≠ 0 := by linarith
            calc c₀ * ((u b - c_g) / (u b - u i) * 1 + (c_g - u i) / (u b - u i) * 0) +
                 c₁ * ((u b - c_g) / (u b - u a₁) * 0 + (c_g - u a₁) / (u b - u a₁) * 0) +
                 c₂ * ((u b - c_g) / (u b - u a₂) * 0 + (c_g - u a₂) / (u b - u a₂) * 0) +
                 d₀ * ((u b - c_b) / (u b - u i) * 1 + (c_b - u i) / (u b - u i) * 0) +
                 d₁ * ((u b - c_b) / (u b - u a₁) * 0 + (c_b - u a₁) / (u b - u a₁) * 0) +
                 d₂ * ((u b - c_b) / (u b - u a₂) * 0 + (c_b - u a₂) / (u b - u a₂) * 0)
                = (γ_g * c₀ + γ_b * d₀) / (u b - u i) := by dsimp [γ_g, γ_b]; ring
              _ = m₀ / (u b - u i) := by rw [hbin0]
              _ = y i := by dsimp [m₀]; field_simp [hΔ_ne]
          · rw [hπz_eq]
            simp only [pfgsEdgeCutVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne (Fin.ne_of_gt ha01), Pi.single_eq_of_ne ha0b,
              Pi.single_eq_of_ne ha1b, Pi.single_eq_of_ne (Fin.ne_of_lt ha12), Pi.single_eq_of_ne ha2b]
            have hΔ_ne : u b - u i ≠ 0 := by linarith
            calc c₀ * ((u b - c_g) / (u b - u a₀) * 0 + (c_g - u a₀) / (u b - u a₀) * 0) +
                 c₁ * ((u b - c_g) / (u b - u i) * 1 + (c_g - u i) / (u b - u i) * 0) +
                 c₂ * ((u b - c_g) / (u b - u a₂) * 0 + (c_g - u a₂) / (u b - u a₂) * 0) +
                 d₀ * ((u b - c_b) / (u b - u a₀) * 0 + (c_b - u a₀) / (u b - u a₀) * 0) +
                 d₁ * ((u b - c_b) / (u b - u i) * 1 + (c_b - u i) / (u b - u i) * 0) +
                 d₂ * ((u b - c_b) / (u b - u a₂) * 0 + (c_b - u a₂) / (u b - u a₂) * 0)
                = (γ_g * c₁ + γ_b * d₁) / (u b - u i) := by dsimp [γ_g, γ_b]; ring
              _ = m₁ / (u b - u i) := by rw [hbin1]
              _ = y i := by dsimp [m₁]; field_simp [hΔ_ne]
          · rw [hπz_eq]
            simp only [pfgsEdgeCutVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne (Fin.ne_of_gt ha02), Pi.single_eq_of_ne ha0b,
              Pi.single_eq_of_ne (Fin.ne_of_gt ha12), Pi.single_eq_of_ne ha1b, Pi.single_eq_of_ne ha2b]
            have hΔ_ne : u b - u i ≠ 0 := by linarith
            calc c₀ * ((u b - c_g) / (u b - u a₀) * 0 + (c_g - u a₀) / (u b - u a₀) * 0) +
                 c₁ * ((u b - c_g) / (u b - u a₁) * 0 + (c_g - u a₁) / (u b - u a₁) * 0) +
                 c₂ * ((u b - c_g) / (u b - u i) * 1 + (c_g - u i) / (u b - u i) * 0) +
                 d₀ * ((u b - c_b) / (u b - u a₀) * 0 + (c_b - u a₀) / (u b - u a₀) * 0) +
                 d₁ * ((u b - c_b) / (u b - u a₁) * 0 + (c_b - u a₁) / (u b - u a₁) * 0) +
                 d₂ * ((u b - c_b) / (u b - u i) * 1 + (c_b - u i) / (u b - u i) * 0)
                = (γ_g * c₂ + γ_b * d₂) / (u b - u i) := by dsimp [γ_g, γ_b]; ring
              _ = m₂ / (u b - u i) := by rw [hbin2]
              _ = y i := by dsimp [m₂]; field_simp [hΔ_ne]
          · exact absurd rfl hi_ne_b
        · rw [hπz_in_t.2.2 i his, hy_t.2.2 i his]
      · 
        have hb02 : b₀ < b₂ := lt_trans hb01 hb12
        have hab0 : a ≠ b₀ := fun h => by rw [h] at hua; linarith [hmin_cg, hmax_cg]
        have hab1 : a ≠ b₁ := fun h => by rw [h] at hua; linarith [hmin_cg, hmax_cg]
        have hab2 : a ≠ b₂ := fun h => by rw [h] at hua; linarith [hmin_cg, hmax_cg]
        have hy_4sum : y a + y b₀ + y b₁ + y b₂ = 1 := by
          have hs_sum : ∑ v ∈ zhTetFinset t, y v = 1 := by
            rw [← hy_t.2.1]
            exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hy_t.2.2 v hv
          rw [hs_eq] at hs_sum
          rw [Finset.sum_insert (by simp [hab0, hab1, hab2]),
              Finset.sum_insert (by simp [Fin.ne_of_lt hb01, Fin.ne_of_lt hb02]),
              Finset.sum_insert (by simp [Fin.ne_of_lt hb12]), Finset.sum_singleton] at hs_sum
          linarith
        have hy_4ev : u a * y a + u b₀ * y b₀ + u b₁ * y b₁ + u b₂ * y b₂ = c_y := by
          have hs_ev : ∑ v ∈ zhTetFinset t, u v * y v = c_y := by
            change ∑ v ∈ zhTetFinset t, u v * y v = ∑ v : Fin M.n, u v * y v
            exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
              rw [hy_t.2.2 v hv, mul_zero]
          rw [hs_eq] at hs_ev
          rw [Finset.sum_insert (by simp [hab0, hab1, hab2]),
              Finset.sum_insert (by simp [Fin.ne_of_lt hb01, Fin.ne_of_lt hb02]),
              Finset.sum_insert (by simp [Fin.ne_of_lt hb12]), Finset.sum_singleton] at hs_ev
          linarith
        let γ_g := c_g - u a
        let γ_b := c_b - u a
        have hγg : 0 < γ_g := by dsimp [γ_g]; linarith
        have hγb : 0 < γ_b := by dsimp [γ_b]; linarith
        let m₀ := (u b₀ - u a) * y b₀
        let m₁ := (u b₁ - u a) * y b₁
        let m₂ := (u b₂ - u a) * y b₂
        have hm₀_nn : 0 ≤ m₀ := mul_nonneg (by linarith) (hy_t.1 b₀)
        have hm₁_nn : 0 ≤ m₁ := mul_nonneg (by linarith) (hy_t.1 b₁)
        have hm₂_nn : 0 ≤ m₂ := mul_nonneg (by linarith) (hy_t.1 b₂)
        have hm_sum : m₀ + m₁ + m₂ = γ_g * α_g + γ_b * α_b := by
          dsimp [m₀, m₁, m₂, γ_g, γ_b]
          linear_combination hy_4ev - u a * hy_4sum - hα_eval + u a * hα_sum
        rcases hPartB.1 γ_g γ_b α_g α_b m₀ m₁ m₂ hγg hγb hα_nn.1 hα_nn.2 hα_sum
          hm₀_nn hm₁_nn hm₂_nn hm_sum with
          ⟨c₀, c₁, c₂, d₀, d₁, d₂, hc₀, hc₁, hc₂, hd₀, hd₁, hd₂,
            hbin0, hbin1, hbin2, hc_sum, hd_sum, hbr⟩
        let z : Fin (E + E) → ℝ :=
          c₀ • Pi.single (gIdx e₀) (1 : ℝ) + c₁ • Pi.single (gIdx e₁) 1 +
          c₂ • Pi.single (gIdx e₂) 1 + d₀ • Pi.single (bIdx e₀) 1 +
          d₁ • Pi.single (bIdx e₁) 1 + d₂ • Pi.single (bIdx e₂) 1
        have htp_sec : ((e₀, e₁, e₂), par) ∈ sec :=
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEmit]; simp⟩
        rcases hPrism6_mem (gIdx e₀) (gIdx e₁) (gIdx e₂) (bIdx e₀) (bIdx e₁) (bIdx e₂)
          c₀ c₁ c₂ d₀ d₁ d₂ hc₀ hc₁ hc₂ hd₀ hd₁ hd₂ (by linarith) hbr with ⟨τ, hτ_loc, hz_τ⟩
        have hτ_Mcol : τ ∈ M_col.tets :=
          List.mem_flatMap.mpr ⟨((e₀, e₁, e₂), par), htp_sec, hτ_loc⟩
        have hz_carr : z ∈ M_col.carrier := ⟨τ, hτ_Mcol, hz_τ⟩
        have hπz_eq : π_col z =
            c₀ • pfgsEdgeCutVec u c_g (a, b₀) + c₁ • pfgsEdgeCutVec u c_g (a, b₁) +
            c₂ • pfgsEdgeCutVec u c_g (a, b₂) + d₀ • pfgsEdgeCutVec u c_b (a, b₀) +
            d₁ • pfgsEdgeCutVec u c_b (a, b₁) + d₂ • pfgsEdgeCutVec u c_b (a, b₂) := by
          dsimp [z]
          simp only [map_add, map_smul, hπ_g, hπ_b, he0, he1, he2]
        have hπz_in_t : π_col z ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
          rcases hPrismTet_maps τ hτ_Mcol with ⟨_, hMap⟩
          exact hLin_maps_simplex π_col (zhTetFinset τ) (zhTetFinset t) z hz_τ fun w hw =>
            (hMap ((e₀, e₁, e₂), par) htp_sec hτ_loc t ht
              (by rw [he0, hs_eq]; simp) (by rw [he0, hs_eq]; simp)
              (by rw [he1, hs_eq]; simp) (by rw [he1, hs_eq]; simp)
              (by rw [he2, hs_eq]; simp) (by rw [he2, hs_eq]; simp) w hw).1
        refine ⟨z, hz_carr, hVec_eq_of_sum_and_erase (π_col z) y a
          (hπz_in_t.2.1.trans hy_t.2.1.symm) ?_⟩
        intro i hi_ne_a
        by_cases his : i ∈ zhTetFinset t
        · rw [hs_eq] at his
          simp only [Finset.mem_insert, Finset.mem_singleton] at his
          rcases his with rfl | rfl | rfl | rfl
          · exact absurd rfl hi_ne_a
          · rw [hπz_eq]
            simp only [pfgsEdgeCutVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hab0.symm,
              Pi.single_eq_of_ne (Fin.ne_of_lt hb01), Pi.single_eq_of_ne (Fin.ne_of_lt hb02)]
            have hΔ_ne : u i - u a ≠ 0 := by linarith
            calc c₀ * ((u i - c_g) / (u i - u a) * 0 + (c_g - u a) / (u i - u a) * 1) +
                 c₁ * ((u b₁ - c_g) / (u b₁ - u a) * 0 + (c_g - u a) / (u b₁ - u a) * 0) +
                 c₂ * ((u b₂ - c_g) / (u b₂ - u a) * 0 + (c_g - u a) / (u b₂ - u a) * 0) +
                 d₀ * ((u i - c_b) / (u i - u a) * 0 + (c_b - u a) / (u i - u a) * 1) +
                 d₁ * ((u b₁ - c_b) / (u b₁ - u a) * 0 + (c_b - u a) / (u b₁ - u a) * 0) +
                 d₂ * ((u b₂ - c_b) / (u b₂ - u a) * 0 + (c_b - u a) / (u b₂ - u a) * 0)
                = (γ_g * c₀ + γ_b * d₀) / (u i - u a) := by dsimp [γ_g, γ_b]; ring
              _ = m₀ / (u i - u a) := by rw [hbin0]
              _ = y i := by dsimp [m₀]; field_simp [hΔ_ne]
          · rw [hπz_eq]
            simp only [pfgsEdgeCutVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hab1.symm,
              Pi.single_eq_of_ne (Fin.ne_of_gt hb01), Pi.single_eq_of_ne (Fin.ne_of_lt hb12)]
            have hΔ_ne : u i - u a ≠ 0 := by linarith
            calc c₀ * ((u b₀ - c_g) / (u b₀ - u a) * 0 + (c_g - u a) / (u b₀ - u a) * 0) +
                 c₁ * ((u i - c_g) / (u i - u a) * 0 + (c_g - u a) / (u i - u a) * 1) +
                 c₂ * ((u b₂ - c_g) / (u b₂ - u a) * 0 + (c_g - u a) / (u b₂ - u a) * 0) +
                 d₀ * ((u b₀ - c_b) / (u b₀ - u a) * 0 + (c_b - u a) / (u b₀ - u a) * 0) +
                 d₁ * ((u i - c_b) / (u i - u a) * 0 + (c_b - u a) / (u i - u a) * 1) +
                 d₂ * ((u b₂ - c_b) / (u b₂ - u a) * 0 + (c_b - u a) / (u b₂ - u a) * 0)
                = (γ_g * c₁ + γ_b * d₁) / (u i - u a) := by dsimp [γ_g, γ_b]; ring
              _ = m₁ / (u i - u a) := by rw [hbin1]
              _ = y i := by dsimp [m₁]; field_simp [hΔ_ne]
          · rw [hπz_eq]
            simp only [pfgsEdgeCutVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hab2.symm,
              Pi.single_eq_of_ne (Fin.ne_of_gt hb02), Pi.single_eq_of_ne (Fin.ne_of_gt hb12)]
            have hΔ_ne : u i - u a ≠ 0 := by linarith
            calc c₀ * ((u b₀ - c_g) / (u b₀ - u a) * 0 + (c_g - u a) / (u b₀ - u a) * 0) +
                 c₁ * ((u b₁ - c_g) / (u b₁ - u a) * 0 + (c_g - u a) / (u b₁ - u a) * 0) +
                 c₂ * ((u i - c_g) / (u i - u a) * 0 + (c_g - u a) / (u i - u a) * 1) +
                 d₀ * ((u b₀ - c_b) / (u b₀ - u a) * 0 + (c_b - u a) / (u b₀ - u a) * 0) +
                 d₁ * ((u b₁ - c_b) / (u b₁ - u a) * 0 + (c_b - u a) / (u b₁ - u a) * 0) +
                 d₂ * ((u i - c_b) / (u i - u a) * 0 + (c_b - u a) / (u i - u a) * 1)
                = (γ_g * c₂ + γ_b * d₂) / (u i - u a) := by dsimp [γ_g, γ_b]; ring
              _ = m₂ / (u i - u a) := by rw [hbin2]
              _ = y i := by dsimp [m₂]; field_simp [hΔ_ne]
        · rw [hπz_in_t.2.2 i his, hy_t.2.2 i his]
      · 
        let ι₄ : Fin 4 → Fin M.n := ![a₀, a₁, b₀, b₁]
        have hInj_ι₄ : Function.Injective ι₄ := by
          have ha0b0 : a₀ ≠ b₀ := fun h => by rw [h] at hua0; linarith [hmin_cg, hmax_cg]
          have ha0b1 : a₀ ≠ b₁ := fun h => by rw [h] at hua0; linarith [hmin_cg, hmax_cg]
          have ha1b0 : a₁ ≠ b₀ := fun h => by rw [h] at hua1; linarith [hmin_cg, hmax_cg]
          have ha1b1 : a₁ ≠ b₁ := fun h => by rw [h] at hua1; linarith [hmin_cg, hmax_cg]
          intro j₁ j₂ hEq
          fin_cases j₁ <;> fin_cases j₂ <;> simp [ι₄] at hEq ⊢
          · exact absurd hEq (Fin.ne_of_lt ha01)
          · exact absurd hEq ha0b0
          · exact absurd hEq ha0b1
          · exact absurd hEq.symm (Fin.ne_of_lt ha01)
          · exact absurd hEq ha1b0
          · exact absurd hEq ha1b1
          · exact absurd hEq.symm ha0b0
          · exact absurd hEq.symm ha1b0
          · exact absurd hEq (Fin.ne_of_lt hb01)
          · exact absurd hEq.symm ha0b1
          · exact absurd hEq.symm ha1b1
          · exact absurd hEq.symm (Fin.ne_of_lt hb01)
        have hImg_ι₄ : (Finset.univ : Finset (Fin 4)).image ι₄ = zhTetFinset t := by
          rw [hs_eq]; ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl⟩; fin_cases j <;> simp [ι₄]
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
        have hy_push : y ∈ pbtcPushLinear ι₄ '' zhSimplexCarrier 4 Finset.univ := by
          rw [hPush_simplex_eq hInj_ι₄, hImg_ι₄]; exact hy_t
        rcases hy_push with ⟨y₀, hy₀, rfl⟩
        let u₄ : Fin 4 → ℝ := fun j => u (ι₄ j)
        have hEval_push : pecsLinEval u (pbtcPushLinear ι₄ y₀) = pecsLinEval u₄ y₀ := by
          unfold pecsLinEval pbtcPushLinear
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc ∑ i : Fin M.n, u i * ∑ j : Fin 4, y₀ j * (Pi.single (ι₄ j) (1 : ℝ) : Fin M.n → ℝ) i
              = ∑ i : Fin M.n, ∑ j : Fin 4, u i * (y₀ j * (Pi.single (ι₄ j) (1 : ℝ) : Fin M.n → ℝ) i) :=
                  Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            _ = ∑ j : Fin 4, y₀ j * ∑ i : Fin M.n, u i * (Pi.single (ι₄ j) (1 : ℝ) : Fin M.n → ℝ) i := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ j : Fin 4, u₄ j * y₀ j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hs1 : (∑ i : Fin M.n, u i * (Pi.single (ι₄ j) (1 : ℝ) : Fin M.n → ℝ) i) = u (ι₄ j) := by
                    rw [Finset.sum_eq_single (ι₄ j)]
                    · simp
                    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  rw [hs1]; dsimp [u₄]; ring
        rw [hEval_push] at hcy_lo hcy_hi
        rcases hPartC u₄ c_g c_b hc_ne hua0 hua1 hub0 hub1 with ⟨_, hSurj22⟩
        rcases hSurj22 y₀ hy₀ hcy_lo hcy_hi with ⟨w₀, hw₀_C22, hw₀_eq⟩
        let ι₈ : Fin 8 → Fin (E + E) :=
          ![gIdx i₀₀, gIdx i₀₁, gIdx i₁₀, gIdx i₁₁, bIdx i₀₀, bIdx i₀₁, bIdx i₁₀, bIdx i₁₁]
        have hι₈_vals :
            ι₈ 0 = gIdx i₀₀ ∧ ι₈ 1 = gIdx i₀₁ ∧ ι₈ 2 = gIdx i₁₀ ∧ ι₈ 3 = gIdx i₁₁ ∧
            ι₈ 4 = bIdx i₀₀ ∧ ι₈ 5 = bIdx i₀₁ ∧ ι₈ 6 = bIdx i₁₀ ∧ ι₈ 7 = bIdx i₁₁ :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rcases hι₈_vals with ⟨hι8_0, hι8_1, hι8_2, hι8_3, hι8_4, hι8_5, hι8_6, hι8_7⟩
        let pairs4 : Fin 4 → Fin 4 × Fin 4 := ![(0, 2), (0, 3), (1, 2), (1, 3)]
        have hpairs4 :
            pairs4 0 = (0, 2) ∧ pairs4 1 = (0, 3) ∧ pairs4 2 = (1, 2) ∧ pairs4 3 = (1, 3) :=
          ⟨rfl, rfl, rfl, rfl⟩
        have hι4_vals : ι₄ 0 = a₀ ∧ ι₄ 1 = a₁ ∧ ι₄ 2 = b₀ ∧ ι₄ 3 = b₁ := ⟨rfl, rfl, rfl, rfl⟩
        have hPush_edge : ∀ (c : ℝ) (j₁ j₂ : Fin 4),
            pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c (j₁, j₂)) =
              pfgsEdgeCutVec u c (ι₄ j₁, ι₄ j₂) := by
          intro c j₁ j₂
          unfold pfgsEdgeCutVec
          dsimp only [u₄]
          rw [map_add, map_smul, map_smul, hPush_single, hPush_single]
        have hComm22 : ∀ w : Fin 8 → ℝ,
            π_col (pbtcPushLinear ι₈ w) =
              pbtcPushLinear ι₄ ((Fintype.linearCombination ℝ (fun z : Fin 8 =>
                if h : z.val < 4 then
                  pfgsEdgeCutVec u₄ c_g (pairs4 ⟨z.val, h⟩)
                else
                  pfgsEdgeCutVec u₄ c_b (pairs4 ⟨z.val - 4, by have := z.isLt; omega⟩))) w) := by
          refine hLin_comp_push π_col ι₈ (pbtcPushLinear ι₄ ∘ₗ _) (fun z => ?_)
          simp only [LinearMap.coe_comp, Function.comp_apply,
            Fintype.linearCombination_apply_single, one_smul]
          fin_cases z
          · change π_col (Pi.single (ι₈ 0) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 0))
            rw [hι8_0, hπ_g, hi00, hpairs4.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.1]
          · change π_col (Pi.single (ι₈ 1) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 1))
            rw [hι8_1, hπ_g, hi01, hpairs4.2.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.2]
          · change π_col (Pi.single (ι₈ 2) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 2))
            rw [hι8_2, hπ_g, hi10, hpairs4.2.2.1, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.1]
          · change π_col (Pi.single (ι₈ 3) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 3))
            rw [hι8_3, hπ_g, hi11, hpairs4.2.2.2, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.2]
          · change π_col (Pi.single (ι₈ 4) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 0))
            rw [hι8_4, hπ_b, hi00, hpairs4.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.1]
          · change π_col (Pi.single (ι₈ 5) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 1))
            rw [hι8_5, hπ_b, hi01, hpairs4.2.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.2]
          · change π_col (Pi.single (ι₈ 6) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 2))
            rw [hι8_6, hπ_b, hi10, hpairs4.2.2.1, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.1]
          · change π_col (Pi.single (ι₈ 7) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 3))
            rw [hι8_7, hπ_b, hi11, hpairs4.2.2.2, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.2]
        have htp1_sec : ((i₀₀, i₁₀, i₁₁), !par) ∈ sec :=
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEmit]; simp⟩
        have htp2_sec : ((i₀₀, i₀₁, i₁₁), par) ∈ sec :=
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEmit]; simp⟩
        rcases hw₀_C22 with ⟨τ₀, hτ₀, hw₀_τ₀⟩
        have hτ_map_mem : pbtcMapTet ι₈ τ₀ ∈ M_col.tets := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ₀
          rcases hτ₀ with rfl | rfl | rfl | rfl | rfl | rfl
          · have : pbtcMapTet ι₈ (0, 2, 3, 7) = (gIdx i₀₀, gIdx i₁₀, gIdx i₁₁, bIdx i₁₁) := rfl
            rw [this]; exact List.mem_flatMap.mpr ⟨((i₀₀, i₁₀, i₁₁), !par), htp1_sec, by simp [gIdx, bIdx]⟩
          · have : pbtcMapTet ι₈ (0, 2, 6, 7) = (gIdx i₀₀, gIdx i₁₀, bIdx i₁₀, bIdx i₁₁) := rfl
            rw [this]; exact List.mem_flatMap.mpr ⟨((i₀₀, i₁₀, i₁₁), !par), htp1_sec, by simp [gIdx, bIdx]⟩
          · have : pbtcMapTet ι₈ (0, 4, 6, 7) = (gIdx i₀₀, bIdx i₀₀, bIdx i₁₀, bIdx i₁₁) := rfl
            rw [this]; exact List.mem_flatMap.mpr ⟨((i₀₀, i₁₀, i₁₁), !par), htp1_sec, by simp [gIdx, bIdx]⟩
          · have : pbtcMapTet ι₈ (0, 1, 3, 7) = (gIdx i₀₀, gIdx i₀₁, gIdx i₁₁, bIdx i₁₁) := rfl
            rw [this]; exact List.mem_flatMap.mpr ⟨((i₀₀, i₀₁, i₁₁), par), htp2_sec, by simp [gIdx, bIdx]⟩
          · have : pbtcMapTet ι₈ (0, 1, 5, 7) = (gIdx i₀₀, gIdx i₀₁, bIdx i₀₁, bIdx i₁₁) := rfl
            rw [this]; exact List.mem_flatMap.mpr ⟨((i₀₀, i₀₁, i₁₁), par), htp2_sec, by simp [gIdx, bIdx]⟩
          · have : pbtcMapTet ι₈ (0, 4, 5, 7) = (gIdx i₀₀, bIdx i₀₀, bIdx i₀₁, bIdx i₁₁) := rfl
            rw [this]; exact List.mem_flatMap.mpr ⟨((i₀₀, i₀₁, i₁₁), par), htp2_sec, by simp [gIdx, bIdx]⟩
        have hz_mem_τ : pbtcPushLinear ι₈ w₀ ∈
            zhSimplexCarrier (E + E) (zhTetFinset (pbtcMapTet ι₈ τ₀)) := by
          rw [hTetFinset_map]
          refine hLin_maps_simplex (pbtcPushLinear ι₈) (zhTetFinset τ₀) _ w₀ hw₀_τ₀ fun j hj => ?_
          rw [hPush_single]
          exact hSingle_mem (Finset.mem_image_of_mem ι₈ hj)
        refine ⟨pbtcPushLinear ι₈ w₀, ⟨pbtcMapTet ι₈ τ₀, hτ_map_mem, hz_mem_τ⟩, ?_⟩
        rw [hComm22 w₀, hw₀_eq]

  
  have hStair_global : ∀ z ∈ M_col.carrier,
      ∀ p q : Fin E, p < q → z (bIdx p) = 0 ∨ z (gIdx q) = 0 := by
    rintro z ⟨τ, hτ, _, _, hz_supp⟩ p q hpq
    rcases (hPrismTet_maps τ hτ).1 with ⟨tp, htp, hτ_tp⟩
    rcases hSecProps tp htp with ⟨he01, he12, _⟩
    have h01 : tp.1.1.val < tp.1.2.1.val := he01
    have h12 : tp.1.2.1.val < tp.1.2.2.val := he12
    have h2_lt : tp.1.2.2.val < E := by have := tp.1.2.2.isLt; omega
    have hpq_val : p.val < q.val := hpq
    have hp_lt : p.val < E := p.isLt
    have hq_lt : q.val < E := q.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_tp
    rcases hτ_tp with rfl | rfl | rfl
    · 
      by_cases hp2 : p.val = tp.1.2.2.val
      · right; apply hz_supp (gIdx q); intro hm
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;>
          (have hv := congrArg Fin.val h; dsimp [gIdx, bIdx] at hv; omega)
      · left; apply hz_supp (bIdx p); intro hm
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;>
          (have hv := congrArg Fin.val h; dsimp [gIdx, bIdx] at hv; omega)
    · 
      by_cases hq1 : tp.1.2.1.val < q.val
      · right; apply hz_supp (gIdx q); intro hm
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;>
          (have hv := congrArg Fin.val h; dsimp [gIdx, bIdx] at hv; omega)
      · left; apply hz_supp (bIdx p); intro hm
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;>
          (have hv := congrArg Fin.val h; dsimp [gIdx, bIdx] at hv; omega)
    · 
      by_cases hq0 : tp.1.1.val < q.val
      · right; apply hz_supp (gIdx q); intro hm
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;>
          (have hv := congrArg Fin.val h; dsimp [gIdx, bIdx] at hv; omega)
      · left; apply hz_supp (bIdx p); intro hm
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h <;>
          (have hv := congrArg Fin.val h; dsimp [gIdx, bIdx] at hv; omega)

  have hActive_pos : ∀ z : Fin (E + E) → ℝ, (∀ w : Fin (E + E), 0 ≤ z w) →
      ∀ e : Fin E, 0 < z (gIdx e) + z (bIdx e) →
        0 < π_col z (edges[e.val]'e.isLt).1 ∧ 0 < π_col z (edges[e.val]'e.isLt).2 := by
    intro z hz_nn e hpos
    let ab := edges[e.val]'e.isLt
    have hTerm_nn : ∀ (v : Fin M.n) (e' : Fin E),
        0 ≤ z (gIdx e') * pfgsEdgeCutVec u c_g (edges[e'.val]'e'.isLt) v +
            z (bIdx e') * pfgsEdgeCutVec u c_b (edges[e'.val]'e'.isLt) v := by
      intro v e'
      exact add_nonneg
        (mul_nonneg (hz_nn _) ((hEdgeProps e').2.2.1.1 v))
        (mul_nonneg (hz_nn _) ((hEdgeProps e').2.2.2.2.2.2.2.2.1.1 v))
    have hPos1 : 0 < z (gIdx e) * pfgsEdgeCutVec u c_g ab ab.1 +
        z (bIdx e) * pfgsEdgeCutVec u c_b ab ab.1 := by
      have hp_g := (hEdgeProps e).2.2.2.2.2.2.1
      have hp_b := (hEdgeProps e).2.2.2.2.2.2.2.2.2.2.2.2.1
      by_cases hg : 0 < z (gIdx e)
      · exact add_pos_of_pos_of_nonneg (mul_pos hg hp_g) (mul_nonneg (hz_nn _) (le_of_lt hp_b))
      · have hb : 0 < z (bIdx e) := by linarith [hz_nn (gIdx e)]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (hz_nn _) (le_of_lt hp_g)) (mul_pos hb hp_b)
    have hPos2 : 0 < z (gIdx e) * pfgsEdgeCutVec u c_g ab ab.2 +
        z (bIdx e) * pfgsEdgeCutVec u c_b ab ab.2 := by
      have hp_g := (hEdgeProps e).2.2.2.2.2.2.2.1
      have hp_b := (hEdgeProps e).2.2.2.2.2.2.2.2.2.2.2.2.2
      by_cases hg : 0 < z (gIdx e)
      · exact add_pos_of_pos_of_nonneg (mul_pos hg hp_g) (mul_nonneg (hz_nn _) (le_of_lt hp_b))
      · have hb : 0 < z (bIdx e) := by linarith [hz_nn (gIdx e)]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (hz_nn _) (le_of_lt hp_g)) (mul_pos hb hp_b)
    refine ⟨?_, ?_⟩
    · rw [hπ_apply z ab.1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
      have hRest := Finset.sum_nonneg fun e' (_ : e' ∈ Finset.univ.erase e) => hTerm_nn ab.1 e'
      linarith
    · rw [hπ_apply z ab.2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
      have hRest := Finset.sum_nonneg fun e' (_ : e' ∈ Finset.univ.erase e) => hTerm_nn ab.2 e'
      linarith

  have hC1 : Set.InjOn π_col M_col.carrier := by
    intro z₁ hz₁ z₂ hz₂ hEq
    let y := π_col z₁
    have hy₂ : π_col z₂ = y := hEq.symm
    rcases hz₁ with ⟨τ₁, hτ₁, hz₁_nn, hz₁_sum, hz₁_supp⟩
    rcases hz₂ with ⟨τ₂, hτ₂, hz₂_nn, hz₂_sum, hz₂_supp⟩
    have hz₁_carr : z₁ ∈ M_col.carrier := ⟨τ₁, hτ₁, hz₁_nn, hz₁_sum, hz₁_supp⟩
    have hz₂_carr : z₂ ∈ M_col.carrier := ⟨τ₂, hτ₂, hz₂_nn, hz₂_sum, hz₂_supp⟩

    
    have hSum1 := (hSumEE z₁).symm.trans hz₁_sum
    have hSum2 := (hSumEE z₂).symm.trans hz₂_sum
    have hEv12 : c_g * (∑ e : Fin E, z₁ (gIdx e)) + c_b * (∑ e : Fin E, z₁ (bIdx e)) =
        c_g * (∑ e : Fin E, z₂ (gIdx e)) + c_b * (∑ e : Fin E, z₂ (bIdx e)) := by
      rw [← hπ_eval z₁, ← hπ_eval z₂, hEq]
    have hDiff_mul : (c_g - c_b) * ((∑ e : Fin E, z₁ (gIdx e)) - (∑ e : Fin E, z₂ (gIdx e))) = 0 := by
      linear_combination hEv12 - c_b * hSum1 + c_b * hSum2
    have hSum_g_eq : (∑ e : Fin E, z₁ (gIdx e)) = ∑ e : Fin E, z₂ (gIdx e) := by
      rcases mul_eq_zero.mp hDiff_mul with h0 | h0
      · exact absurd (sub_eq_zero.mp h0) hc_ne
      · linarith

    
    rcases hPrismTet_maps τ₁ hτ₁ with ⟨⟨tp₁, htp₁, hτ₁_tp⟩, hMap₁⟩
    rcases hPrismTet_maps τ₂ hτ₂ with ⟨⟨tp₂, htp₂, hτ₂_tp⟩, hMap₂⟩
    rcases hSecProps tp₁ htp₁ with ⟨_, _, t₁, ht₁, htp₁_emit, h1_0a, h1_0b, h1_1a, h1_1b, h1_2a, h1_2b⟩
    rcases hSecProps tp₂ htp₂ with ⟨_, _, t₂, ht₂, htp₂_emit, h2_0a, h2_0b, h2_1a, h2_1b, h2_2a, h2_2b⟩
    have hy_in_t₁ : y ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
      hLin_maps_simplex π_col (zhTetFinset τ₁) (zhTetFinset t₁) z₁ ⟨hz₁_nn, hz₁_sum, hz₁_supp⟩
        (fun w hw => (hMap₁ tp₁ htp₁ hτ₁_tp t₁ ht₁ h1_0a h1_0b h1_1a h1_1b h1_2a h1_2b w hw).1)
    have hy_in_t₂ : y ∈ zhSimplexCarrier M.n (zhTetFinset t₂) := by
      rw [← hy₂]
      exact hLin_maps_simplex π_col (zhTetFinset τ₂) (zhTetFinset t₂) z₂ ⟨hz₂_nn, hz₂_sum, hz₂_supp⟩
        (fun w hw => (hMap₂ tp₂ htp₂ hτ₂_tp t₂ ht₂ h2_0a h2_0b h2_1a h2_1b h2_2a h2_2b w hw).1)

    let S : Finset (Fin M.n) := zhTetFinset t₁ ∩ zhTetFinset t₂
    have hy_out_S : ∀ v : Fin M.n, v ∉ S → y v = 0 := by
      intro v hv
      by_cases hv1 : v ∈ zhTetFinset t₁
      · have hv2 : v ∉ zhTetFinset t₂ := fun h => hv (Finset.mem_inter.mpr ⟨hv1, h⟩)
        exact hy_in_t₂.2.2 v hv2
      · exact hy_in_t₁.2.2 v hv1

    let A_S : Finset (Fin M.n) := S.filter (fun v => @decide (u v < c_b) (Classical.propDecidable _))
    let B_S : Finset (Fin M.n) := S.filter (fun v => @decide (c_b < u v) (Classical.propDecidable _))
    have hAct_in_AB : ∀ z : Fin (E + E) → ℝ, (∀ w, 0 ≤ z w) → π_col z = y →
        ∀ e : Fin E, 0 < z (gIdx e) + z (bIdx e) →
          (edges[e.val]'e.isLt).1 ∈ A_S ∧ (edges[e.val]'e.isLt).2 ∈ B_S := by
      intro z hznn hzy e hpos
      rcases hActive_pos z hznn e hpos with ⟨hp1, hp2⟩
      rw [hzy] at hp1 hp2
      have h1_S : (edges[e.val]'e.isLt).1 ∈ S := by
        by_contra hnot; linarith [hy_out_S _ hnot]
      have h2_S : (edges[e.val]'e.isLt).2 ∈ S := by
        by_contra hnot; linarith [hy_out_S _ hnot]
      have ha_lt : u (edges[e.val]'e.isLt).1 < c_b :=
        lt_of_lt_of_le (hEdgeProps e).1 hmin_cb
      have hb_gt : c_b < u (edges[e.val]'e.isLt).2 :=
        lt_of_le_of_lt hmax_cb (hEdgeProps e).2.1
      exact ⟨Finset.mem_filter.mpr ⟨h1_S, decide_eq_true ha_lt⟩,
             Finset.mem_filter.mpr ⟨h2_S, decide_eq_true hb_gt⟩⟩

    have hInact_zero : ∀ z : Fin (E + E) → ℝ, (∀ w, 0 ≤ z w) → π_col z = y →
        ∀ e : Fin E, ((edges[e.val]'e.isLt).1 ∉ A_S ∨ (edges[e.val]'e.isLt).2 ∉ B_S) →
          z (gIdx e) = 0 ∧ z (bIdx e) = 0 := by
      intro z hznn hzy e hnot
      have hle0 : z (gIdx e) + z (bIdx e) ≤ 0 := by
        by_contra hgt; push_neg at hgt
        rcases hAct_in_AB z hznn hzy e hgt with ⟨h1, h2⟩
        rcases hnot with hn1 | hn2
        · exact hn1 h1
        · exact hn2 h2
      exact ⟨le_antisymm (by linarith [hznn (bIdx e)]) (hznn (gIdx e)),
             le_antisymm (by linarith [hznn (gIdx e)]) (hznn (bIdx e))⟩

    
    have hExAct : ∃ e₀ : Fin E, 0 < z₁ (gIdx e₀) + z₁ (bIdx e₀) := by
      by_contra hnone; push_neg at hnone
      have h0g : ∑ e : Fin E, z₁ (gIdx e) = 0 :=
        Finset.sum_eq_zero fun e _ => le_antisymm (by linarith [hnone e, hz₁_nn (bIdx e)]) (hz₁_nn _)
      have h0b : ∑ e : Fin E, z₁ (bIdx e) = 0 :=
        Finset.sum_eq_zero fun e _ => le_antisymm (by linarith [hnone e, hz₁_nn (gIdx e)]) (hz₁_nn _)
      linarith [hSum1]
    rcases hExAct with ⟨e_act, he_act⟩
    rcases hAct_in_AB z₁ hz₁_nn rfl e_act he_act with ⟨ha_act, hb_act⟩
    have hAS_pos : 1 ≤ A_S.card := Finset.card_pos.mpr ⟨_, ha_act⟩
    have hBS_pos : 1 ≤ B_S.card := Finset.card_pos.mpr ⟨_, hb_act⟩

    have hExt_gb : (∀ e : Fin E, z₁ (gIdx e) = z₂ (gIdx e)) →
        (∀ e : Fin E, z₁ (bIdx e) = z₂ (bIdx e)) → z₁ = z₂ := by
      intro hgeq hbeq
      ext w
      have hw_lt : w.val < E + E := by have := w.isLt; omega
      by_cases hw : w.val < E
      · exact hgeq ⟨w.val, hw⟩
      · have hwb : w = bIdx ⟨w.val - E, by omega⟩ :=
          Fin.ext (by dsimp [bIdx]; omega)
        rw [hwb]; exact hbeq _

    by_cases hBS_le1 : B_S.card ≤ 1
    · 
      have hBS_c1 : B_S.card = 1 := le_antisymm hBS_le1 hBS_pos
      rcases Finset.card_eq_one.mp hBS_c1 with ⟨b_star, hb_star_eq⟩
      have hb_star_mem : b_star ∈ B_S := by rw [hb_star_eq]; exact Finset.mem_singleton_self _
      have hb_star_gt : max c_g c_b < u b_star := by
        have hcb_lt : c_b < u b_star := of_decide_eq_true (Finset.mem_filter.mp hb_star_mem).2
        rcases huv b_star with hlo | hhi
        · exfalso; linarith [hmin_cb]
        · exact hhi
      let γ_g := u b_star - c_g
      let γ_b := u b_star - c_b
      have hγg : 0 < γ_g := by dsimp [γ_g]; linarith
      have hγb : 0 < γ_b := by dsimp [γ_b]; linarith
      have hBin_b : ∀ (z : Fin (E + E) → ℝ), (∀ w, 0 ≤ z w) → π_col z = y →
          ∀ e : Fin E,
            γ_g * z (gIdx e) + γ_b * z (bIdx e) =
              if (edges[e.val]'e.isLt).2 = b_star then
                (u b_star - u (edges[e.val]'e.isLt).1) * y (edges[e.val]'e.isLt).1
              else 0 := by
        intro z hznn hzy e
        let ab := edges[e.val]'e.isLt
        change γ_g * z (gIdx e) + γ_b * z (bIdx e) =
          if ab.2 = b_star then (u b_star - u ab.1) * y ab.1 else 0
        by_cases hab2 : ab.2 = b_star
        · rw [if_pos hab2]
          have hIso : y ab.1 = z (gIdx e) * pfgsEdgeCutVec u c_g ab ab.1 +
              z (bIdx e) * pfgsEdgeCutVec u c_b ab ab.1 := by
            rw [← hzy, hπ_apply z ab.1]
            rw [Finset.sum_eq_single e]
            · intro e' _ hne
              let ab' := edges[e'.val]'e'.isLt
              by_cases hact' : 0 < z (gIdx e') + z (bIdx e')
              · rcases hAct_in_AB z hznn hzy e' hact' with ⟨_, hb'⟩
                rw [hb_star_eq, Finset.mem_singleton] at hb'
                have ha'_ne : ab.1 ≠ ab'.1 := by
                  intro ha_eq
                  have hab_eq : ab' = ab := Prod.ext ha_eq.symm (hb'.trans hab2.symm)
                  exact hne (Fin.ext ((hEdgesNodup.getElem_inj_iff).mp hab_eq))
                have hb'_ne : ab.1 ≠ ab'.2 := by
                  intro h; have h1 := (hEdgeProps e).1; have h2 := (hEdgeProps e').2.1
                  change u ab.1 < _ at h1; change _ < u ab'.2 at h2
                  rw [h] at h1; linarith [hmin_cb, hmax_cb]
                have hg0 : pfgsEdgeCutVec u c_g ab' ab.1 = 0 := by
                  unfold pfgsEdgeCutVec
                  simp [Pi.single_eq_of_ne ha'_ne, Pi.single_eq_of_ne hb'_ne]
                have hb0 : pfgsEdgeCutVec u c_b ab' ab.1 = 0 := by
                  unfold pfgsEdgeCutVec
                  simp [Pi.single_eq_of_ne ha'_ne, Pi.single_eq_of_ne hb'_ne]
                rw [hg0, hb0]; ring
              · have hz0g : z (gIdx e') = 0 :=
                  le_antisymm (by linarith [hznn (bIdx e')]) (hznn (gIdx e'))
                have hz0b : z (bIdx e') = 0 :=
                  le_antisymm (by linarith [hznn (gIdx e')]) (hznn (bIdx e'))
                rw [hz0g, hz0b]; ring
            · intro hm; exact absurd (Finset.mem_univ e) hm
          have hw_g : pfgsEdgeCutVec u c_g ab ab.1 = (u ab.2 - c_g) / (u ab.2 - u ab.1) :=
            (hEdgeProps e).2.2.2.2.1
          have hw_b : pfgsEdgeCutVec u c_b ab ab.1 = (u ab.2 - c_b) / (u ab.2 - u ab.1) :=
            (hEdgeProps e).2.2.2.2.2.2.2.2.2.2.1
          rw [hw_g, hw_b, hab2] at hIso
          have hΔ_ne : u b_star - u ab.1 ≠ 0 := by
            have ha : u ab.1 < min c_g c_b := (hEdgeProps e).1
            linarith [hmin_cg, hmax_cg]
          rw [hIso]; field_simp [hΔ_ne]; dsimp [γ_g, γ_b]; ring
        · rw [if_neg hab2]
          have hnotB : ab.2 ∉ B_S := by rw [hb_star_eq, Finset.mem_singleton]; exact hab2
          rcases hInact_zero z hznn hzy e (Or.inr hnotB) with ⟨hz0g, hz0b⟩
          rw [hz0g, hz0b]; ring
      rcases hPartB.2 E γ_g γ_b (fun e => z₁ (gIdx e)) (fun e => z₁ (bIdx e))
        (fun e => z₂ (gIdx e)) (fun e => z₂ (bIdx e)) hγg hγb
        (fun e => ⟨hz₁_nn _, hz₁_nn _, hz₂_nn _, hz₂_nn _⟩)
        (fun e => (hBin_b z₁ hz₁_nn rfl e).trans (hBin_b z₂ hz₂_nn hy₂ e).symm)
        hSum_g_eq (hStair_global z₁ hz₁_carr) (hStair_global z₂ hz₂_carr) with ⟨hgeq, hbeq⟩
      exact hExt_gb hgeq hbeq
    · 
      by_cases hAS_le1 : A_S.card ≤ 1
      · 
        have hAS_c1 : A_S.card = 1 := le_antisymm hAS_le1 hAS_pos
        rcases Finset.card_eq_one.mp hAS_c1 with ⟨a_star, ha_star_eq⟩
        have ha_star_mem : a_star ∈ A_S := by rw [ha_star_eq]; exact Finset.mem_singleton_self _
        have ha_star_lt : u a_star < min c_g c_b := by
          have hcb_gt : u a_star < c_b := of_decide_eq_true (Finset.mem_filter.mp ha_star_mem).2
          rcases huv a_star with hlo | hhi
          · exact hlo
          · exfalso; linarith [hmax_cb]
        let γ_g := c_g - u a_star
        let γ_b := c_b - u a_star
        have hγg : 0 < γ_g := by dsimp [γ_g]; linarith
        have hγb : 0 < γ_b := by dsimp [γ_b]; linarith
        have hBin_a : ∀ (z : Fin (E + E) → ℝ), (∀ w, 0 ≤ z w) → π_col z = y →
            ∀ e : Fin E,
              γ_g * z (gIdx e) + γ_b * z (bIdx e) =
                if (edges[e.val]'e.isLt).1 = a_star then
                  (u (edges[e.val]'e.isLt).2 - u a_star) * y (edges[e.val]'e.isLt).2
                else 0 := by
          intro z hznn hzy e
          let ab := edges[e.val]'e.isLt
          change γ_g * z (gIdx e) + γ_b * z (bIdx e) =
            if ab.1 = a_star then (u ab.2 - u a_star) * y ab.2 else 0
          by_cases hab1 : ab.1 = a_star
          · rw [if_pos hab1]
            have hIso : y ab.2 = z (gIdx e) * pfgsEdgeCutVec u c_g ab ab.2 +
                z (bIdx e) * pfgsEdgeCutVec u c_b ab ab.2 := by
              rw [← hzy, hπ_apply z ab.2]
              rw [Finset.sum_eq_single e]
              · intro e' _ hne
                let ab' := edges[e'.val]'e'.isLt
                by_cases hact' : 0 < z (gIdx e') + z (bIdx e')
                · rcases hAct_in_AB z hznn hzy e' hact' with ⟨ha', _⟩
                  rw [ha_star_eq, Finset.mem_singleton] at ha'
                  have hb'_ne : ab.2 ≠ ab'.2 := by
                    intro hb_eq
                    have hab_eq : ab' = ab := Prod.ext (ha'.trans hab1.symm) hb_eq.symm
                    exact hne (Fin.ext ((hEdgesNodup.getElem_inj_iff).mp hab_eq))
                  have ha'_ne : ab.2 ≠ ab'.1 := by
                    intro h; have h1 := (hEdgeProps e').1; have h2 := (hEdgeProps e).2.1
                    change u ab'.1 < _ at h1; change _ < u ab.2 at h2
                    rw [← h] at h1; linarith [hmin_cb, hmax_cb]
                  have hg0 : pfgsEdgeCutVec u c_g ab' ab.2 = 0 := by
                    unfold pfgsEdgeCutVec
                    simp [Pi.single_eq_of_ne ha'_ne, Pi.single_eq_of_ne hb'_ne]
                  have hb0 : pfgsEdgeCutVec u c_b ab' ab.2 = 0 := by
                    unfold pfgsEdgeCutVec
                    simp [Pi.single_eq_of_ne ha'_ne, Pi.single_eq_of_ne hb'_ne]
                  rw [hg0, hb0]; ring
                · have hz0g : z (gIdx e') = 0 :=
                    le_antisymm (by linarith [hznn (bIdx e')]) (hznn (gIdx e'))
                  have hz0b : z (bIdx e') = 0 :=
                    le_antisymm (by linarith [hznn (gIdx e')]) (hznn (bIdx e'))
                  rw [hz0g, hz0b]; ring
              · intro hm; exact absurd (Finset.mem_univ e) hm
            have hw_g : pfgsEdgeCutVec u c_g ab ab.2 = (c_g - u ab.1) / (u ab.2 - u ab.1) :=
              (hEdgeProps e).2.2.2.2.2.1
            have hw_b : pfgsEdgeCutVec u c_b ab ab.2 = (c_b - u ab.1) / (u ab.2 - u ab.1) :=
              (hEdgeProps e).2.2.2.2.2.2.2.2.2.2.2.1
            rw [hw_g, hw_b, hab1] at hIso
            have hΔ_ne : u ab.2 - u a_star ≠ 0 := by
              have hb : max c_g c_b < u ab.2 := (hEdgeProps e).2.1
              linarith [hmin_cg, hmax_cg]
            rw [hIso]; field_simp [hΔ_ne]; dsimp [γ_g, γ_b]; ring
          · rw [if_neg hab1]
            have hnotA : ab.1 ∉ A_S := by rw [ha_star_eq, Finset.mem_singleton]; exact hab1
            rcases hInact_zero z hznn hzy e (Or.inl hnotA) with ⟨hz0g, hz0b⟩
            rw [hz0g, hz0b]; ring
        rcases hPartB.2 E γ_g γ_b (fun e => z₁ (gIdx e)) (fun e => z₁ (bIdx e))
          (fun e => z₂ (gIdx e)) (fun e => z₂ (bIdx e)) hγg hγb
          (fun e => ⟨hz₁_nn _, hz₁_nn _, hz₂_nn _, hz₂_nn _⟩)
          (fun e => (hBin_a z₁ hz₁_nn rfl e).trans (hBin_a z₂ hz₂_nn hy₂ e).symm)
          hSum_g_eq (hStair_global z₁ hz₁_carr) (hStair_global z₂ hz₂_carr) with ⟨hgeq, hbeq⟩
        exact hExt_gb hgeq hbeq
      · 
        have hAS_ge2 : 2 ≤ A_S.card := by omega
        have hBS_ge2 : 2 ≤ B_S.card := by omega
        have hDisj_ABS : Disjoint A_S B_S := by
          rw [Finset.disjoint_left]
          intro v hvA hvB
          have h1 : u v < c_b := of_decide_eq_true (Finset.mem_filter.mp hvA).2
          have h2 : c_b < u v := of_decide_eq_true (Finset.mem_filter.mp hvB).2
          linarith
        have hSub_ABS : A_S ∪ B_S ⊆ S :=
          Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S)
        have hS_ge4 : 4 ≤ S.card := by
          have hc := Finset.card_union_of_disjoint hDisj_ABS
          have hle := Finset.card_le_card hSub_ABS
          omega
        have hS_eq_t₁ : S = zhTetFinset t₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard4 t₁ ht₁]; exact hS_ge4)
        have hS_eq_t₂ : S = zhTetFinset t₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCard4 t₂ ht₂]; exact hS_ge4)
        have ht₁₂_eq : t₁ = t₂ :=
          hNodupMapInj M.tets hNodup t₁ ht₁ t₂ ht₂ (hS_eq_t₁.symm.trans hS_eq_t₂)
        subst ht₁₂_eq

        
        rcases hTet5Regimes t₁ ht₁ with
          ⟨hAllLt, _⟩ | ⟨hAllGt, _⟩ |
          ⟨a₀, a₁, a₂, b, _, _, _, _, _, _, hs_eq, hua0, hua1, hua2, _, _, _, _, _⟩ |
          ⟨a, b₀, b₁, b₂, _, _, _, _, _, _, hs_eq, _, hub0, hub1, hub2, _, _, _, _⟩ |
          ⟨a₀, a₁, b₀, b₁, i₀₀, i₀₁, i₁₀, i₁₁, par, ha01, hb01, hs_eq,
            hua0, hua1, hub0, hub1, hi00, hi01, hi10, hi11, hEmit⟩
        · exfalso
          have hmem : (edges[e_act.val]'e_act.isLt).2 ∈ zhTetFinset t₁ :=
            hS_eq_t₁ ▸ (Finset.mem_filter.mp hb_act).1
          have h1 := hAllLt _ hmem
          have h2 := (hEdgeProps e_act).2.1
          linarith [hmin_cb, hmax_cb]
        · exfalso
          have hmem : (edges[e_act.val]'e_act.isLt).1 ∈ zhTetFinset t₁ :=
            hS_eq_t₁ ▸ (Finset.mem_filter.mp ha_act).1
          have h1 := hAllGt _ hmem
          have h2 := (hEdgeProps e_act).1
          linarith [hmin_cb, hmax_cb]
        · exfalso
          have hBS_sub : B_S ⊆ {b} := by
            intro v hv
            have hvs : v ∈ zhTetFinset t₁ := hS_eq_t₁ ▸ (Finset.mem_filter.mp hv).1
            have hvgt : c_b < u v := of_decide_eq_true (Finset.mem_filter.mp hv).2
            rw [hs_eq] at hvs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvs ⊢
            rcases hvs with rfl | rfl | rfl | rfl
            · exfalso; linarith [hmin_cb]
            · exfalso; linarith [hmin_cb]
            · exfalso; linarith [hmin_cb]
            · rfl
          have hc_le1 : B_S.card ≤ 1 := le_trans (Finset.card_le_card hBS_sub) (by simp)
          omega
        · exfalso
          have hAS_sub : A_S ⊆ {a} := by
            intro v hv
            have hvs : v ∈ zhTetFinset t₁ := hS_eq_t₁ ▸ (Finset.mem_filter.mp hv).1
            have hvlt : u v < c_b := of_decide_eq_true (Finset.mem_filter.mp hv).2
            rw [hs_eq] at hvs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvs ⊢
            rcases hvs with rfl | rfl | rfl | rfl
            · rfl
            · exfalso; linarith [hmax_cb]
            · exfalso; linarith [hmax_cb]
            · exfalso; linarith [hmax_cb]
          have hc_le1 : A_S.card ≤ 1 := le_trans (Finset.card_le_card hAS_sub) (by simp)
          omega
        · 
          let ι₄ : Fin 4 → Fin M.n := ![a₀, a₁, b₀, b₁]
          have hInj_ι₄ : Function.Injective ι₄ := by
            have ha0b0 : a₀ ≠ b₀ := fun h => by rw [h] at hua0; linarith [hmin_cg, hmax_cg]
            have ha0b1 : a₀ ≠ b₁ := fun h => by rw [h] at hua0; linarith [hmin_cg, hmax_cg]
            have ha1b0 : a₁ ≠ b₀ := fun h => by rw [h] at hua1; linarith [hmin_cg, hmax_cg]
            have ha1b1 : a₁ ≠ b₁ := fun h => by rw [h] at hua1; linarith [hmin_cg, hmax_cg]
            intro j₁ j₂ hEq
            fin_cases j₁ <;> fin_cases j₂ <;> simp [ι₄] at hEq ⊢
            · exact absurd hEq (Fin.ne_of_lt ha01)
            · exact absurd hEq ha0b0
            · exact absurd hEq ha0b1
            · exact absurd hEq.symm (Fin.ne_of_lt ha01)
            · exact absurd hEq ha1b0
            · exact absurd hEq ha1b1
            · exact absurd hEq.symm ha0b0
            · exact absurd hEq.symm ha1b0
            · exact absurd hEq (Fin.ne_of_lt hb01)
            · exact absurd hEq.symm ha0b1
            · exact absurd hEq.symm ha1b1
            · exact absurd hEq.symm (Fin.ne_of_lt hb01)
          let e₄ : Fin 4 → Fin E := ![i₀₀, i₀₁, i₁₀, i₁₁]
          let getE : Fin E → Fin M.n × Fin M.n := fun idx => edges[idx.val]'idx.isLt
          have hInj_4edges : i₀₀ ≠ i₀₁ ∧ i₀₀ ≠ i₁₀ ∧ i₀₀ ≠ i₁₁ ∧ i₀₁ ≠ i₁₀ ∧ i₀₁ ≠ i₁₁ ∧ i₁₀ ≠ i₁₁ := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (intro h; have hget := congrArg getE h; dsimp only [getE] at hget)
            · rw [hi00, hi01] at hget; exact Fin.ne_of_lt hb01 (Prod.mk.inj hget).2
            · rw [hi00, hi10] at hget; exact Fin.ne_of_lt ha01 (Prod.mk.inj hget).1
            · rw [hi00, hi11] at hget; exact Fin.ne_of_lt ha01 (Prod.mk.inj hget).1
            · rw [hi01, hi10] at hget; exact Fin.ne_of_lt ha01 (Prod.mk.inj hget).1
            · rw [hi01, hi11] at hget; exact Fin.ne_of_lt ha01 (Prod.mk.inj hget).1
            · rw [hi10, hi11] at hget; exact Fin.ne_of_lt hb01 (Prod.mk.inj hget).2
          rcases hInj_4edges with ⟨h00_01, h00_10, h00_11, h01_10, h01_11, h10_11⟩
          have hInj_e₄ : Function.Injective e₄ := by
            intro j₁ j₂ hEq
            fin_cases j₁ <;> fin_cases j₂ <;> simp [e₄] at hEq ⊢
            · exact absurd hEq h00_01
            · exact absurd hEq h00_10
            · exact absurd hEq h00_11
            · exact absurd hEq.symm h00_01
            · exact absurd hEq h01_10
            · exact absurd hEq h01_11
            · exact absurd hEq.symm h00_10
            · exact absurd hEq.symm h01_10
            · exact absurd hEq h10_11
            · exact absurd hEq.symm h00_11
            · exact absurd hEq.symm h01_11
            · exact absurd hEq.symm h10_11
          let ι₈ : Fin 8 → Fin (E + E) := fun z =>
            if h : z.val < 4 then gIdx (e₄ ⟨z.val, h⟩)
            else bIdx (e₄ ⟨z.val - 4, by have := z.isLt; omega⟩)
          have hι₈_vals :
              ι₈ 0 = gIdx i₀₀ ∧ ι₈ 1 = gIdx i₀₁ ∧ ι₈ 2 = gIdx i₁₀ ∧ ι₈ 3 = gIdx i₁₁ ∧
              ι₈ 4 = bIdx i₀₀ ∧ ι₈ 5 = bIdx i₀₁ ∧ ι₈ 6 = bIdx i₁₀ ∧ ι₈ 7 = bIdx i₁₁ :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rcases hι₈_vals with ⟨hι8_0, hι8_1, hι8_2, hι8_3, hι8_4, hι8_5, hι8_6, hι8_7⟩
          have hInj_ι₈ : Function.Injective ι₈ := by
            intro j₁ j₂ hEq
            dsimp only [ι₈] at hEq
            by_cases h1 : j₁.val < 4 <;> by_cases h2 : j₂.val < 4 <;> simp only [h1, h2, ↓reduceDIte] at hEq
            · have he := congrArg Fin.val (hInj_e₄ (hgIdx_inj hEq))
              exact Fin.ext he
            · exact absurd hEq (hgb_ne _ _)
            · exact absurd hEq.symm (hgb_ne _ _)
            · have he := congrArg Fin.val (hInj_e₄ (hbIdx_inj hEq))
              dsimp only at he
              exact Fin.ext (by omega)

          let tets22 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
            [(0, 2, 3, 7), (0, 2, 6, 7), (0, 4, 6, 7),
             (0, 1, 3, 7), (0, 1, 5, 7), (0, 4, 5, 7)]
          have hPull_C22 : ∀ (τ : Fin (E + E) × Fin (E + E) × Fin (E + E) × Fin (E + E))
              (tp : (Fin E × Fin E × Fin E) × Bool) (z : Fin (E + E) → ℝ),
              tp ∈ pfgsEmitSecTris M u c_b t₁ →
              τ ∈ ([ (gIdx tp.1.1, gIdx tp.1.2.1, gIdx tp.1.2.2, bIdx tp.1.2.2),
                     (gIdx tp.1.1, gIdx tp.1.2.1, bIdx tp.1.2.1, bIdx tp.1.2.2),
                     (gIdx tp.1.1, bIdx tp.1.1, bIdx tp.1.2.1, bIdx tp.1.2.2) ] :
                   List (Fin (E + E) × Fin (E + E) × Fin (E + E) × Fin (E + E))) →
              z ∈ zhSimplexCarrier (E + E) (zhTetFinset τ) →
              ∃ w ∈ ({w : Fin 8 → ℝ | ∃ τ₀ ∈ tets22, w ∈ zhSimplexCarrier 8 (zhTetFinset τ₀)}),
                pbtcPushLinear ι₈ w = z := by
            intro τ tp z htp_in hτ_in hz_in
            rw [hEmit] at htp_in
            simp only [List.mem_cons, List.not_mem_nil, or_false] at htp_in hτ_in
            have hex_τ₀ : ∃ τ₀ ∈ tets22, τ = pbtcMapTet ι₈ τ₀ := by
              rcases htp_in with rfl | rfl <;> rcases hτ_in with rfl | rfl | rfl
              · exact ⟨(0, 2, 3, 7), by simp [tets22], rfl⟩
              · exact ⟨(0, 2, 6, 7), by simp [tets22], rfl⟩
              · exact ⟨(0, 4, 6, 7), by simp [tets22], rfl⟩
              · exact ⟨(0, 1, 3, 7), by simp [tets22], rfl⟩
              · exact ⟨(0, 1, 5, 7), by simp [tets22], rfl⟩
              · exact ⟨(0, 4, 5, 7), by simp [tets22], rfl⟩
            rcases hex_τ₀ with ⟨τ₀, hτ₀, rfl⟩
            rw [hTetFinset_map, ← hPush_simplex_eq hInj_ι₈] at hz_in
            rcases hz_in with ⟨w, hw, rfl⟩
            exact ⟨w, ⟨τ₀, hτ₀, hw⟩, rfl⟩

          rcases hPull_C22 τ₁ tp₁ z₁ htp₁_emit hτ₁_tp ⟨hz₁_nn, hz₁_sum, hz₁_supp⟩ with ⟨w₁, hw₁, rfl⟩
          rcases hPull_C22 τ₂ tp₂ z₂ htp₂_emit hτ₂_tp ⟨hz₂_nn, hz₂_sum, hz₂_supp⟩ with ⟨w₂, hw₂, rfl⟩
          let u₄ : Fin 4 → ℝ := fun j => u (ι₄ j)
          let pairs4 : Fin 4 → Fin 4 × Fin 4 := ![(0, 2), (0, 3), (1, 2), (1, 3)]
          have hpairs4 :
              pairs4 0 = (0, 2) ∧ pairs4 1 = (0, 3) ∧ pairs4 2 = (1, 2) ∧ pairs4 3 = (1, 3) :=
            ⟨rfl, rfl, rfl, rfl⟩
          have hι4_vals : ι₄ 0 = a₀ ∧ ι₄ 1 = a₁ ∧ ι₄ 2 = b₀ ∧ ι₄ 3 = b₁ := ⟨rfl, rfl, rfl, rfl⟩
          let L22 : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
            Fintype.linearCombination ℝ (fun z : Fin 8 =>
              if h : z.val < 4 then
                pfgsEdgeCutVec u₄ c_g (pairs4 ⟨z.val, h⟩)
              else
                pfgsEdgeCutVec u₄ c_b (pairs4 ⟨z.val - 4, by have := z.isLt; omega⟩))
          have hPush_edge : ∀ (c : ℝ) (j₁ j₂ : Fin 4),
              pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c (j₁, j₂)) =
                pfgsEdgeCutVec u c (ι₄ j₁, ι₄ j₂) := by
            intro c j₁ j₂
            unfold pfgsEdgeCutVec
            dsimp only [u₄]
            rw [map_add, map_smul, map_smul, hPush_single, hPush_single]
          have hComm22 : ∀ w : Fin 8 → ℝ,
              π_col (pbtcPushLinear ι₈ w) = pbtcPushLinear ι₄ (L22 w) := by
            refine hLin_comp_push π_col ι₈ (pbtcPushLinear ι₄ ∘ₗ L22) (fun z => ?_)
            simp only [LinearMap.coe_comp, Function.comp_apply, L22,
              Fintype.linearCombination_apply_single, one_smul]
            fin_cases z
            · change π_col (Pi.single (ι₈ 0) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 0))
              rw [hι8_0, hπ_g, hi00, hpairs4.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.1]
            · change π_col (Pi.single (ι₈ 1) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 1))
              rw [hι8_1, hπ_g, hi01, hpairs4.2.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.2]
            · change π_col (Pi.single (ι₈ 2) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 2))
              rw [hι8_2, hπ_g, hi10, hpairs4.2.2.1, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.1]
            · change π_col (Pi.single (ι₈ 3) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_g (pairs4 3))
              rw [hι8_3, hπ_g, hi11, hpairs4.2.2.2, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.2]
            · change π_col (Pi.single (ι₈ 4) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 0))
              rw [hι8_4, hπ_b, hi00, hpairs4.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.1]
            · change π_col (Pi.single (ι₈ 5) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 1))
              rw [hι8_5, hπ_b, hi01, hpairs4.2.1, hPush_edge, hι4_vals.1, hι4_vals.2.2.2]
            · change π_col (Pi.single (ι₈ 6) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 2))
              rw [hι8_6, hπ_b, hi10, hpairs4.2.2.1, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.1]
            · change π_col (Pi.single (ι₈ 7) 1) = pbtcPushLinear ι₄ (pfgsEdgeCutVec u₄ c_b (pairs4 3))
              rw [hι8_7, hπ_b, hi11, hpairs4.2.2.2, hPush_edge, hι4_vals.2.1, hι4_vals.2.2.2]
          rw [hComm22 w₁, hComm22 w₂] at hEq
          have hL_eq : L22 w₁ = L22 w₂ := hPush_inj hInj_ι₄ hEq
          have hInj22 := (hPartC u₄ c_g c_b hc_ne hua0 hua1 hub0 hub1).1
          rw [hInj22 hw₁ hw₂ hL_eq]

  exact ⟨hC1, hC2⟩


theorem pecs_collar_join_subdiv_carrier_bijection : ∀ (K_f N_raw N_pos : ZHCombMan3)
      (u_f : Fin K_f.n → ℝ) (c_g c_b : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (N_tot : ℕ)
      (inGuard : Fin (kstCutEdges K_f u_f c_b).length → Fin N_tot)
      (inNpos : Fin N_pos.n → Fin N_tot)
      (π₁ : (Fin N_tot → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (isInner : Bool),
      let edges := kstCutEdges K_f u_f c_b
      let E := edges.length
      let sec := pfgsSecTris K_f u_f c_b
      let M_col : ZHCombMan3 := {
        n := E + E
        tets := sec.flatMap (fun tp =>
          let g₀ : Fin (E + E) := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right E E)⟩
          let g₁ : Fin (E + E) := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right E E)⟩
          let g₂ : Fin (E + E) := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right E E)⟩
          let b₀ : Fin (E + E) := ⟨E + tp.1.1.val, Nat.add_lt_add_left tp.1.1.isLt E⟩
          let b₁ : Fin (E + E) := ⟨E + tp.1.2.1.val, Nat.add_lt_add_left tp.1.2.1.isLt E⟩
          let b₂ : Fin (E + E) := ⟨E + tp.1.2.2.val, Nat.add_lt_add_left tp.1.2.2.isLt E⟩
          [(g₀, g₁, g₂, b₂), (g₀, g₁, b₁, b₂), (g₀, b₀, b₁, b₂)])
      }
      let π_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ) :=
        Fintype.linearCombination ℝ (fun z : Fin (E + E) =>
          if h : z.val < E then
            pfgsEdgeCutVec u_f c_g (edges[z.val]'h)
          else
            pfgsEdgeCutVec u_f c_b (edges[z.val - E]'(by have := z.isLt; omega)))
      let colTets := @pfgsCollarTets N_tot E K_f N_raw N_pos u_f c_b π_raw π_pos
        edges rfl sec inGuard inNpos isInner
      let C_col : Set (Fin N_tot → ℝ) :=
        {w : Fin N_tot → ℝ | ∃ τ ∈ colTets, w ∈ zhSimplexCarrier N_tot (zhTetFinset τ)}
      c_g ≠ c_b →
      (∀ v : Fin K_f.n, u_f v < min c_g c_b ∨ max c_g c_b < u_f v) →
      IsFC1CombMan3 N_raw →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_raw N_raw.carrier →
      Set.InjOn π_pos N_pos.carrier →
      π_pos '' N_pos.carrier = N_raw.carrier →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      Function.Injective inGuard →
      Function.Injective inNpos →
      (∀ (e : Fin E) (u : Fin N_pos.n), inGuard e ≠ inNpos u) →
      (∀ e : Fin E, π₁ (Pi.single (inGuard e) 1) = pfgsEdgeCutVec u_f c_g (edges[e.val]'e.isLt)) →
      (∀ u : Fin N_pos.n, π₁ (Pi.single (inNpos u) 1) = π_raw (π_pos (Pi.single u 1))) →
      (∀ tp ∈ sec, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) →
      (∀ tp ∈ sec, ∃ r₀ r₁ r₂ : Fin N_raw.n,
        π_raw (Pi.single r₀ 1) = pfgsEdgeCutVec u_f c_b (edges[tp.1.1.val]'tp.1.1.isLt) ∧
        π_raw (Pi.single r₁ 1) = pfgsEdgeCutVec u_f c_b (edges[tp.1.2.1.val]'tp.1.2.1.isLt) ∧
        π_raw (Pi.single r₂ 1) = pfgsEdgeCutVec u_f c_b (edges[tp.1.2.2.val]'tp.1.2.2.isLt) ∧
        N_raw.isBdryFace {r₀, r₁, r₂}) →
      Set.InjOn π_col M_col.carrier →
      Set.InjOn π₁ C_col ∧
      π₁ '' C_col = π_col '' M_col.carrier ∧
      (∀ τ ∈ colTets, ∀ z ∈ zhTetFinset τ,
        (∃ e : Fin E, z = inGuard e ∧ pecsLinEval u_f (π₁ (Pi.single z 1)) = c_g) ∨
        (∃ x : Fin N_pos.n, z = inNpos x ∧ Pi.single x (1 : ℝ) ∈ N_pos.bdryCarrier ∧
          pecsLinEval u_f (π₁ (Pi.single z 1)) = c_b)) ∧
      (∀ w ∈ C_col, pecsLinEval u_f (π₁ w) = c_g →
        ∃ tp ∈ sec, w ∈ zhSimplexCarrier N_tot
          {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2}) ∧
      (∀ w ∈ C_col, pecsLinEval u_f (π₁ w) = c_b →
        w ∈ pbtcPushLinear inNpos '' N_pos.carrier) :=
by
  classical

  
  
  
  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hvs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · simp
    · by_cases h : i = v
      · exact absurd (h ▸ hvs) hi
      · simp [h]

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i (fun h => hi (hsub h))⟩

  have hVert_in_carrier : ∀ (K : ZHCombMan3), IsFC1CombMan3 K →
      ∀ v : Fin K.n, Pi.single v (1 : ℝ) ∈ K.carrier := by
    intro K hFC1 v
    obtain ⟨t, ht, hv⟩ := hFC1.2.2.2.1 v
    exact ⟨t, ht, hSingle_mem hv⟩

  have hSingle_inj : ∀ {n : ℕ} {u v : Fin n},
      (Pi.single u (1 : ℝ) : Fin n → ℝ) = Pi.single v 1 → u = v := by
    intro n u v hEq
    by_cases huv : u = v
    · exact huv
    · have h1 : (Pi.single u (1 : ℝ) : Fin n → ℝ) u =
          (Pi.single v (1 : ℝ) : Fin n → ℝ) u := congrFun hEq u
      simp [huv] at h1

  have hLin_maps_simplex : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (s : Finset (Fin a)) (s' : Finset (Fin b)) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ i ∈ s, L (Pi.single i 1) ∈ zhSimplexCarrier b s') →
      L w ∈ zhSimplexCarrier b s' := by
    intro a b L s s' w ⟨hw_nn, hw_sum, hw_supp⟩ hVerts
    have hw_eq : w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases his : i ∈ s
      · simp [his]
      · simp [his, hw_supp i his]
    have hLw : L w = ∑ i ∈ s, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul L (w i) (Pi.single i 1)
    have hw_sum_s : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hLw]
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i his =>
        mul_nonneg (hw_nn i) ((hVerts i his).1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ i ∈ s, ∑ j : Fin b, w i * L (Pi.single i 1) j
          = ∑ i ∈ s, w i * ∑ j : Fin b, L (Pi.single i 1) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i * 1 :=
            Finset.sum_congr rfl fun i his => by rw [(hVerts i his).2.1]
        _ = 1 := by simp [hw_sum_s]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i his => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hVerts i his).2.2 j hj, mul_zero]

  have hCard3_distinct : ∀ {α : Type} [DecidableEq α] {a b c : α},
      ({a, b, c} : Finset α).card = 3 → a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro α _ a b c hcard
    refine ⟨fun hab => ?_, fun hac => ?_, fun hbc => ?_⟩
    · subst hab
      have hEq : ({a, a, c} : Finset α) = {a, c} := by ext x; simp
      rw [hEq] at hcard
      have hle : ({a, c} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    · subst hac
      have hEq : ({a, b, a} : Finset α) = {a, b} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
      rw [hEq] at hcard
      have hle : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    · subst hbc
      have hEq : ({a, b, b} : Finset α) = {a, b} := by ext x; simp
      rw [hEq] at hcard
      have hle : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
      omega

  have hTetHasOriFace_dichotomy : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n)
      (r₀ r₁ r₂ : Fin n),
      r₀ ≠ r₁ → r₀ ≠ r₂ → r₁ ≠ r₂ →
      ({r₀, r₁, r₂} : Finset (Fin n)) ⊆ zhTetFinset t →
      zhTetHasOrientedFace t r₀ r₁ r₂ = true ∨ zhTetHasOrientedFace t r₀ r₂ r₁ = true := by
    intro n t r₀ r₁ r₂ hne01 hne02 hne12 hsub
    have hr₀ : r₀ = t.1 ∨ r₀ = t.2.1 ∨ r₀ = t.2.2.1 ∨ r₀ = t.2.2.2 := by
      simpa [zhTetFinset] using hsub (by simp)
    have hr₁ : r₁ = t.1 ∨ r₁ = t.2.1 ∨ r₁ = t.2.2.1 ∨ r₁ = t.2.2.2 := by
      simpa [zhTetFinset] using hsub (by simp)
    have hr₂ : r₂ = t.1 ∨ r₂ = t.2.1 ∨ r₂ = t.2.2.1 ∨ r₂ = t.2.2.2 := by
      simpa [zhTetFinset] using hsub (by simp)
    rcases hr₀ with rfl | rfl | rfl | rfl <;>
    rcases hr₁ with rfl | rfl | rfl | rfl <;>
    rcases hr₂ with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne01
    | exact absurd rfl hne02
    | exact absurd rfl hne12
    | (left; simp [zhTetHasOrientedFace, zhEvenCycle3]; done)
    | (right; simp [zhTetHasOrientedFace, zhEvenCycle3]; done)

  have hAnchor_eq_some : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (target : Fin b → ℝ) (u : Fin a),
      π (Pi.single u 1) = target →
      (∀ y : Fin a, π (Pi.single y 1) = target → y = u) →
      pfgsAnchorVert π target = some u := by
    intro a b π target u hu huniq
    unfold pfgsAnchorVert
    let p : Fin a → Bool := fun x => @decide (π (Pi.single x 1) = target) (Classical.propDecidable _)
    have his : ((List.finRange a).find? p).isSome = true :=
      List.find?_isSome.mpr ⟨u, List.mem_finRange u,
        @decide_eq_true (π (Pi.single u 1) = target) (Classical.propDecidable _) hu⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp his
    have hpy : p y = true := List.find?_some hy
    have hPy : π (Pi.single y 1) = target :=
      @of_decide_eq_true (π (Pi.single y 1) = target) (Classical.propDecidable _) hpy
    rw [huniq y hPy] at hy
    exact hy

  have hOrientFix_finset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (b : Bool),
      zhTetFinset (kstOrientFix q b) = zhTetFinset q := by
    intro N q b
    cases b <;> {
      ext x
      simp only [kstOrientFix, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
             by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    }

  have hFinset31 : ∀ {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (f : α → γ) (g : β → γ) (e₀ e₁ e₂ : α) (u₂ : β),
      ({f e₀, f e₁, f e₂, g u₂} : Finset γ) =
        ({e₀, e₁, e₂} : Finset α).image f ∪ ({u₂} : Finset β).image g := by
    intro α β γ _ _ _ f g e₀ e₁ e₂ u₂
    ext z; simp

  have hFinset22 : ∀ {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (f : α → γ) (g : β → γ) (e₀ e₁ : α) (u₀ u₁ : β),
      ({f e₀, f e₁, g u₁, g u₀} : Finset γ) =
        ({e₀, e₁} : Finset α).image f ∪ ({u₀, u₁} : Finset β).image g := by
    intro α β γ _ _ _ f g e₀ e₁ u₀ u₁
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.image_insert,
      Finset.image_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
           by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp⟩

  have hFinset13 : ∀ {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (f : α → γ) (g : β → γ) (e₀ : α) (x₀ x₁ x₂ : β),
      ({f e₀, g x₀, g x₂, g x₁} : Finset γ) =
        ({e₀} : Finset α).image f ∪ ({x₀, x₁, x₂} : Finset β).image g := by
    intro α β γ _ _ _ f g e₀ x₀ x₁ x₂
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.image_insert,
      Finset.image_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
           by rintro (rfl | (rfl | rfl | rfl)) <;> simp⟩

  have hList_get_eq : ∀ {α : Type} (l : List α) {i j : ℕ}
      (hi : i < l.length) (hj : j < l.length), i = j → l[i]'hi = l[j]'hj := by
    rintro α l i _ hi hj rfl; rfl

  have hget_rev : ∀ {α : Type} {l₁ l₂ : List α} (_ : l₁ = l₂.reverse)
      (i j : ℕ) (hi₁ : i < l₁.length) (hj : j < l₂.length),
      l₂.length - 1 - i = j → l₁[i]'hi₁ = l₂[j]'hj := by
    rintro α _ l₂ rfl i _ hi₁ hj rfl
    simp [List.getElem_reverse]

  have hPush_single : ∀ {a b : ℕ} (f : Fin a → Fin b) (i : Fin a),
      pbtcPushLinear f (Pi.single i 1) = Pi.single (f i) 1 := by
    intro a b f i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h

  have hPush_apply_of_inj : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → ∀ (w : Fin a → ℝ) (i : Fin a),
        pbtcPushLinear f w (f i) = w i := by
    intro a b f hinj w i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : f i ≠ f j := fun h => hne (hinj h).symm
      simp [Pi.single_eq_of_ne hne']
    · intro h; exact absurd (Finset.mem_univ i) h

  have hPush_apply_of_ne : ∀ {a b : ℕ} (f : Fin a → Fin b) (w : Fin a → ℝ) (j : Fin b),
      (∀ i : Fin a, j ≠ f i) → pbtcPushLinear f w j = 0 := by
    intro a b f w j hne
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Pi.single_eq_of_ne (hne i)]

  have hPush_sum : ∀ {a b : ℕ} (f : Fin a → Fin b) (w : Fin a → ℝ),
      ∑ j : Fin b, pbtcPushLinear f w j = ∑ i : Fin a, w i := by
    intro a b f w
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ j : Fin b, (Pi.single (f i) (1 : ℝ) : Fin b → ℝ) j = 1 := by simp
    rw [h1, mul_one]

  have hPush_nonneg : ∀ {a b : ℕ} (f : Fin a → Fin b) (w : Fin a → ℝ),
      (∀ i : Fin a, 0 ≤ w i) → ∀ j : Fin b, 0 ≤ pbtcPushLinear f w j := by
    intro a b f w hnn j
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hnn i) ?_
    by_cases h : j = f i <;> simp [h]

  have hLin_push : ∀ {a b d : ℕ} (L : (Fin b → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (f : Fin a → Fin b) (w : Fin a → ℝ),
      L (pbtcPushLinear f w) = ∑ i : Fin a, w i • L (Pi.single (f i) 1) := by
    intro a b d L f w
    change L (∑ i : Fin a, w i • Pi.single (f i) (1 : ℝ)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul L (w i) (Pi.single (f i) 1)

  have hJoin_mem : ∀ {a b c : ℕ} (f₁ : Fin a → Fin c) (f₂ : Fin b → Fin c)
      (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)) (w₁ : Fin a → ℝ) (w₂ : Fin b → ℝ),
      (∀ i : Fin a, 0 ≤ w₁ i) →
      (∀ i : Fin a, i ∉ S₁ → w₁ i = 0) →
      (∀ u : Fin b, 0 ≤ w₂ u) →
      (∀ u : Fin b, u ∉ S₂ → w₂ u = 0) →
      (∑ i : Fin a, w₁ i) + (∑ u : Fin b, w₂ u) = 1 →
      pbtcPushLinear f₁ w₁ + pbtcPushLinear f₂ w₂ ∈
        zhSimplexCarrier c (S₁.image f₁ ∪ S₂.image f₂) := by
    intro a b c f₁ f₂ S₁ S₂ w₁ w₂ hw₁_nn hw₁_supp hw₂_nn hw₂_supp hsum
    refine ⟨fun j => add_nonneg (hPush_nonneg f₁ w₁ hw₁_nn j) (hPush_nonneg f₂ w₂ hw₂_nn j),
            ?_, fun j hj => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [hPush_sum, hPush_sum, hsum]
    · simp only [Pi.add_apply]
      have h1 : pbtcPushLinear f₁ w₁ j = 0 := by
        unfold pbtcPushLinear
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hij : j = f₁ i
        · have hi : i ∉ S₁ := fun hiS =>
            hj (Finset.mem_union_left _ ( hij ▸ Finset.mem_image_of_mem f₁ hiS))
          simp [hw₁_supp i hi]
        · simp [Pi.single_eq_of_ne hij]
      have h2 : pbtcPushLinear f₂ w₂ j = 0 := by
        unfold pbtcPushLinear
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases huj : j = f₂ u
        · have hu : u ∉ S₂ := fun huS =>
            hj (Finset.mem_union_right _ (huj ▸ Finset.mem_image_of_mem f₂ huS))
          simp [hw₂_supp u hu]
        · simp [Pi.single_eq_of_ne huj]
      rw [h1, h2, add_zero]

  have hSum_smul_single : ∀ {n : ℕ} (c : ℝ) (v : Fin n),
      ∑ j : Fin n, (c • (Pi.single v (1 : ℝ) : Fin n → ℝ)) j = c := by
    intro n c v
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have h1 : ∑ j : Fin n, (Pi.single v (1 : ℝ) : Fin n → ℝ) j = 1 := by simp
    rw [h1, mul_one]

  have hSupp2_expand : ∀ {m : ℕ} {x₀ x₁ : Fin m} (y : Fin m → ℝ),
      x₀ ≠ x₁ →
      (∀ j : Fin m, j ∉ ({x₀, x₁} : Finset (Fin m)) → y j = 0) →
      y = y x₀ • Pi.single x₀ 1 + y x₁ • Pi.single x₁ 1 ∧
      ∑ j : Fin m, y j = y x₀ + y x₁ := by
    intro m x₀ x₁ y h01 hsupp
    have hEq : y = y x₀ • Pi.single x₀ 1 + y x₁ • Pi.single x₁ 1 := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hj0 : j = x₀
      · subst hj0; simp [h01]
      · by_cases hj1 : j = x₁
        · subst hj1; simp [hj0]
        · rw [hsupp j (by simp [hj0, hj1])]; simp [hj0, hj1]
    refine ⟨hEq, ?_⟩
    conv_lhs => rw [hEq]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hSum_smul_single]

  have hSupp3_expand : ∀ {m : ℕ} {x₀ x₁ x₂ : Fin m} (y : Fin m → ℝ),
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
      (∀ j : Fin m, j ∉ ({x₀, x₁, x₂} : Finset (Fin m)) → y j = 0) →
      y = y x₀ • Pi.single x₀ 1 + y x₁ • Pi.single x₁ 1 + y x₂ • Pi.single x₂ 1 ∧
      ∑ j : Fin m, y j = y x₀ + y x₁ + y x₂ := by
    intro m x₀ x₁ x₂ y h01 h02 h12 hsupp
    have hEq : y = y x₀ • Pi.single x₀ 1 + y x₁ • Pi.single x₁ 1 + y x₂ • Pi.single x₂ 1 := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hj0 : j = x₀
      · subst hj0; simp [h01, h02]
      · by_cases hj1 : j = x₁
        · subst hj1; simp [hj0, h12]
        · by_cases hj2 : j = x₂
          · subst hj2; simp [hj0, hj1]
          · rw [hsupp j (by simp [hj0, hj1, hj2])]; simp [hj0, hj1, hj2]
    refine ⟨hEq, ?_⟩
    conv_lhs => rw [hEq]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hSum_smul_single]

  have hSupp4_expand : ∀ {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m} (y : Fin m → ℝ),
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      (∀ j : Fin m, j ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin m)) → y j = 0) →
      y = y x₀ • Pi.single x₀ 1 + y x₁ • Pi.single x₁ 1 +
          y x₂ • Pi.single x₂ 1 + y x₃ • Pi.single x₃ 1 ∧
      ∑ j : Fin m, y j = y x₀ + y x₁ + y x₂ + y x₃ := by
    intro m x₀ x₁ x₂ x₃ y h01 h02 h03 h12 h13 h23 hsupp
    have hEq : y = y x₀ • Pi.single x₀ 1 + y x₁ • Pi.single x₁ 1 +
        y x₂ • Pi.single x₂ 1 + y x₃ • Pi.single x₃ 1 := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hj0 : j = x₀
      · subst hj0; simp [h01, h02, h03]
      · by_cases hj1 : j = x₁
        · subst hj1; simp [hj0, h12, h13]
        · by_cases hj2 : j = x₂
          · subst hj2; simp [hj0, hj1, h23]
          · by_cases hj3 : j = x₃
            · subst hj3; simp [hj0, hj1, hj2]
            · rw [hsupp j (by simp [hj0, hj1, hj2, hj3])]; simp [hj0, hj1, hj2, hj3]
    refine ⟨hEq, ?_⟩
    conv_lhs => rw [hEq]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hSum_smul_single]

  have hConv2_mem : ∀ {n : ℕ} {r₁ r₂ : Fin n} {a₁ a₂ : ℝ},
      0 ≤ a₁ → 0 ≤ a₂ → a₁ + a₂ = 1 →
      a₁ • Pi.single r₁ (1 : ℝ) + a₂ • Pi.single r₂ (1 : ℝ) ∈ zhSimplexCarrier n {r₁, r₂} := by
    intro n r₁ r₂ a₁ a₂ ha₁ ha₂ hsum
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (mul_nonneg ha₁ ?_) (mul_nonneg ha₂ ?_)
      · by_cases h : i = r₁ <;> simp [h]
      · by_cases h : i = r₂ <;> simp [h]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hSum_smul_single, hsum]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2]

  have hConv3_mem : ∀ {n : ℕ} {r₀ r₁ r₂ : Fin n} {a₀ a₁ a₂ : ℝ},
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
      a₀ • Pi.single r₀ (1 : ℝ) + a₁ • Pi.single r₁ (1 : ℝ) + a₂ • Pi.single r₂ (1 : ℝ) ∈
        zhSimplexCarrier n {r₀, r₁, r₂} := by
    intro n r₀ r₁ r₂ a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (add_nonneg (mul_nonneg ha₀ ?_) (mul_nonneg ha₁ ?_)) (mul_nonneg ha₂ ?_)
      · by_cases h : i = r₀ <;> simp [h]
      · by_cases h : i = r₁ <;> simp [h]
      · by_cases h : i = r₂ <;> simp [h]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hSum_smul_single, hsum]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2.1, Pi.single_eq_of_ne hi.2.2]

  have hEval_single : ∀ {n : ℕ} (u : Fin n → ℝ) (v : Fin n),
      pecsLinEval u (Pi.single v 1) = u v := by
    intro n u v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hEval_add : ∀ {n : ℕ} (u w₁ w₂ : Fin n → ℝ),
      pecsLinEval u (w₁ + w₂) = pecsLinEval u w₁ + pecsLinEval u w₂ := by
    intro n u w₁ w₂
    unfold pecsLinEval
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

  have hEval_smul : ∀ {n : ℕ} (u : Fin n → ℝ) (r : ℝ) (w : Fin n → ℝ),
      pecsLinEval u (r • w) = r * pecsLinEval u w := by
    intro n u r w
    unfold pecsLinEval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

  have hEval_sum : ∀ {n : ℕ} {ι : Type} (s : Finset ι) (u : Fin n → ℝ) (f : ι → (Fin n → ℝ)),
      pecsLinEval u (∑ i ∈ s, f i) = ∑ i ∈ s, pecsLinEval u (f i) := by
    intro n ι s u f
    unfold pecsLinEval
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm

  
  
  
  have hBdryFace_sub_carrier : ∀ (K : ZHCombMan3) (f : Finset (Fin K.n)),
      K.isBdryFace f → zhSimplexCarrier K.n f ⊆ K.carrier := by
    intro K f hf
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      have hlen := hf.2; rw [hL] at hlen; simp at hlen
    | cons t tl =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by simp [hL]
      rw [List.mem_filter] at ht_mem
      exact fun w hw => ⟨t, ht_mem.1, hSimp_mono (of_decide_eq_true ht_mem.2) hw⟩

  have hBdrySubdiv : ∀ (N_raw N_pos : ZHCombMan3)
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
      (r₀ r₁ r₂ : Fin N_raw.n),
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      N_raw.isBdryFace {r₀, r₁, r₂} →
      let subTris := (pfgsOrientedBdryFaces N_pos).filter (fun f =>
        @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                 π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                 π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
          (Classical.propDecidable _))
      let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
      (r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂) ∧
      (∃ u₂ : Fin N_pos.n,
        pfgsAnchorVert π_pos (Pi.single r₂ (1 : ℝ)) = some u₂ ∧
        π_pos (Pi.single u₂ 1) = Pi.single r₂ 1 ∧
        zhSimplexCarrier N_pos.n {u₂} ⊆ N_pos.carrier ∧
        π_pos '' zhSimplexCarrier N_pos.n {u₂} ⊆ zhSimplexCarrier N_raw.n {r₂}) ∧
      (2 ≤ ev.length ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          zhSimplexCarrier N_pos.n {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} ⊆ N_pos.carrier ∧
          π_pos '' zhSimplexCarrier N_pos.n {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} ⊆
            zhSimplexCarrier N_raw.n {r₁, r₂}) ∧
        (∀ y ∈ zhSimplexCarrier N_raw.n {r₁, r₂},
          ∃ (k : ℕ) (hk : k + 1 < ev.length) (q : Fin N_pos.n → ℝ),
            q ∈ zhSimplexCarrier N_pos.n {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} ∧
            π_pos q = y)) ∧
      (subTris ≠ [] ∧
        (∀ f' ∈ subTris,
          zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆ N_pos.carrier ∧
          π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
            zhSimplexCarrier N_raw.n {r₀, r₁, r₂}) ∧
        (∀ y ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂},
          ∃ f' ∈ subTris, ∃ q ∈ zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2},
            π_pos q = y)) := by
    intro N_raw N_pos π_pos r₀ r₁ r₂ hFC1_pos hInj_pos hSubdiv hBdry subTris ev
    obtain ⟨hr01, hr02, hr12⟩ := hCard3_distinct hBdry.1
    
    obtain ⟨u₂, hu₂_eq, hu₂_uniq⟩ := hSubdiv.1 r₂
    have hu₂_some : pfgsAnchorVert π_pos (Pi.single r₂ (1 : ℝ)) = some u₂ :=
      hAnchor_eq_some π_pos (Pi.single r₂ 1) u₂ hu₂_eq hu₂_uniq
    have hu₂_carr : zhSimplexCarrier N_pos.n {u₂} ⊆ N_pos.carrier := by
      obtain ⟨t', ht', hu₂_t'⟩ := hFC1_pos.2.2.2.1 u₂
      exact fun w hw => ⟨t', ht', hSimp_mono (Finset.singleton_subset_iff.mpr hu₂_t') hw⟩
    have hu₂_img : π_pos '' zhSimplexCarrier N_pos.n {u₂} ⊆ zhSimplexCarrier N_raw.n {r₂} := by
      rintro _ ⟨w, hw, rfl⟩
      refine hLin_maps_simplex π_pos {u₂} {r₂} w hw fun i hi => ?_
      rw [Finset.mem_singleton.mp hi, hu₂_eq]
      exact hSingle_mem (Finset.mem_singleton_self r₂)
    
    have hex_tr : ∃ t_r ∈ N_raw.tets, ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ⊆ zhTetFinset t_r := by
      cases hL : N_raw.tets.filter (fun t => decide (({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ⊆ zhTetFinset t)) with
      | nil => have hlen := hBdry.2; rw [hL] at hlen; simp at hlen
      | cons t_r tl =>
        have hm : t_r ∈ N_raw.tets.filter (fun t => decide (({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ⊆ zhTetFinset t)) := by
          simp [hL]
        rw [List.mem_filter] at hm
        exact ⟨t_r, hm.1, of_decide_eq_true hm.2⟩
    obtain ⟨t_r, ht_r, hsub_tr⟩ := hex_tr
    have hOri := hTetHasOriFace_dichotomy t_r r₀ r₁ r₂ hr01 hr02 hr12 hsub_tr
    
    have hOriFace_carr : ∀ f' ∈ pfgsOrientedBdryFaces N_pos,
        zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆ N_pos.carrier := by
      intro f' hf'
      unfold pfgsOrientedBdryFaces at hf'
      rw [List.mem_filter] at hf'
      exact hBdryFace_sub_carrier N_pos {f'.1, f'.2.1, f'.2.2}
        (@of_decide_eq_true _ (Classical.propDecidable _) hf'.2)
    have hDirEdge_sub : ∀ (f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) (x y : Fin N_pos.n),
        pbtcTriHasDirEdge f' x y = true →
        ({x, y} : Finset (Fin N_pos.n)) ⊆ {f'.1, f'.2.1, f'.2.2} := by
      intro f' x y hdir z hz
      unfold pbtcTriHasDirEdge at hdir
      rw [decide_eq_true_eq] at hdir
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hz with rfl | rfl <;> simp
    
    have hSubTris_eq : ∀ (a₀ a₁ a₂ : Fin N_raw.n),
        ({a₀, a₁, a₂} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} →
        (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {a₀, a₁, a₂})
            (Classical.propDecidable _)) = subTris := by
      intro a₀ a₁ a₂ hset
      refine List.filter_congr fun f _ => ?_
      rw [Bool.eq_iff_iff,
          @decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _), hset]
      simp
    have hPair_swap : ({r₂, r₁} : Finset (Fin N_raw.n)) = {r₁, r₂} := Finset.pair_comm r₂ r₁
    have hTriple_swap : ({r₀, r₂, r₁} : Finset (Fin N_raw.n)) = {r₀, r₁, r₂} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hBdry_swap : N_raw.isBdryFace {r₀, r₂, r₁} := hTriple_swap.symm ▸ hBdry
    
    have hSubTris_union : zhSimplexCarrier N_raw.n {r₀, r₁, r₂} =
        ⋃ f' ∈ subTris, π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} := by
      rcases hOri with hOri1 | hOri2
      · have hU := (hSubdiv.2.2.2.1 r₀ r₁ r₂ t_r hBdry ht_r hOri1).1
        rwa [hSubTris_eq r₀ r₁ r₂ rfl] at hU
      · have hU := (hSubdiv.2.2.2.1 r₀ r₂ r₁ t_r hBdry_swap ht_r hOri2).1
        rwa [hTriple_swap, hSubTris_eq r₀ r₁ r₂ rfl] at hU
    have hSubTris_ne : subTris ≠ [] := by
      intro hnil
      have hr0_mem : Pi.single r₀ (1 : ℝ) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
        hSingle_mem (by simp)
      rw [hSubTris_union, hnil] at hr0_mem
      simp at hr0_mem
    have hSubTris_props : ∀ f' ∈ subTris,
        zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆ N_pos.carrier ∧
        π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
          zhSimplexCarrier N_raw.n {r₀, r₁, r₂} := by
      intro f' hf'
      have hf'_mem := List.mem_filter.mp hf'
      have hf'_verts := @of_decide_eq_true _ (Classical.propDecidable _) hf'_mem.2
      refine ⟨hOriFace_carr f' hf'_mem.1, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      refine hLin_maps_simplex π_pos {f'.1, f'.2.1, f'.2.2} {r₀, r₁, r₂} w hw fun i hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hf'_verts.1
      · exact hf'_verts.2.1
      · exact hf'_verts.2.2
    have hSubTris_cover : ∀ y ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂},
        ∃ f' ∈ subTris, ∃ q ∈ zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2}, π_pos q = y := by
      intro y hy
      rw [hSubTris_union] at hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨f', hf', q, hq, hqy⟩ := hy
      exact ⟨f', hf', q, hq, hqy⟩
    
    let L₁ := (List.finRange N_pos.n).filter (fun x =>
      @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂})
        (Classical.propDecidable _))
    have hEv_perm_L1 : ev.Perm L₁ := List.mergeSort_perm L₁ _
    have hEv_vert_in_seg : ∀ x ∈ ev,
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
      intro x hx
      have hxL : x ∈ L₁ := hEv_perm_L1.subset hx
      have hdec := (List.mem_filter.mp hxL).2
      exact (@of_decide_eq_true _ (Classical.propDecidable _) hdec).2
    have hSeg_img : ∀ k : ℕ, ∀ hk : k + 1 < ev.length,
        π_pos '' zhSimplexCarrier N_pos.n {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} ⊆
          zhSimplexCarrier N_raw.n {r₁, r₂} := by
      rintro k hk _ ⟨w, hw, rfl⟩
      refine hLin_maps_simplex π_pos {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} {r₁, r₂} w hw
        fun i hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact hEv_vert_in_seg _ (List.getElem_mem _)
    
    have hEv_bundle : 2 ≤ ev.length ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
          zhSimplexCarrier N_pos.n {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} ⊆ N_pos.carrier ∧
          π_pos '' zhSimplexCarrier N_pos.n {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} ⊆
            zhSimplexCarrier N_raw.n {r₁, r₂}) ∧
        (∀ y ∈ zhSimplexCarrier N_raw.n {r₁, r₂},
          ∃ (k : ℕ) (hk : k + 1 < ev.length) (q : Fin N_pos.n → ℝ),
            q ∈ zhSimplexCarrier N_pos.n {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} ∧
            π_pos q = y) := by
      rcases hOri with hOri1 | hOri2
      · 
        have hCh := hSubdiv.2.2.2.2 r₀ r₁ r₂ t_r hBdry ht_r hOri1
        refine ⟨hCh.1, fun k hk => ⟨?_, hSeg_img k hk⟩, fun y hy => ?_⟩
        · obtain ⟨f', ⟨hf'_filt, hdir⟩, _⟩ := hCh.2.2.2.2.2.2.1 k hk
          exact Set.Subset.trans (hSimp_mono (hDirEdge_sub f' _ _ hdir))
            (hOriFace_carr f' (List.mem_filter.mp hf'_filt).1)
        · rw [hCh.2.2.2.2.2.1] at hy
          simp only [Set.mem_iUnion] at hy
          obtain ⟨k, _, hyk⟩ := hy
          split_ifs at hyk with hk
          · obtain ⟨q, hq, hqy⟩ := hyk
            exact ⟨k, hk, q, hq, hqy⟩
          · exact False.elim hyk
      · 
        have hCh' := hSubdiv.2.2.2.2 r₀ r₂ r₁ t_r hBdry_swap ht_r hOri2
        let ev' := pfgsEdgeChain N_raw N_pos π_pos r₂ r₁
        let L₂ := (List.finRange N_pos.n).filter (fun x =>
          @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₂, r₁})
            (Classical.propDecidable _))
        have hL12 : L₁ = L₂ := by
          refine List.filter_congr fun x _ => ?_
          rw [Bool.eq_iff_iff,
              @decide_eq_true_eq _ (Classical.propDecidable _),
              @decide_eq_true_eq _ (Classical.propDecidable _), hPair_swap]
        have hL1_props : ∀ x ∈ L₁,
            (π_pos (Pi.single x 1)) r₁ + (π_pos (Pi.single x 1)) r₂ = 1 ∧
            ∀ y ∈ L₁, (π_pos (Pi.single x 1)) r₂ = (π_pos (Pi.single y 1)) r₂ → x = y := by
          intro x hx
          have hqx : π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
            (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hx).2).2
          obtain ⟨hqx_eq, hqx_sum⟩ := hSupp2_expand (π_pos (Pi.single x 1)) hr12 hqx.2.2
          have hsum_x : (π_pos (Pi.single x 1)) r₁ + (π_pos (Pi.single x 1)) r₂ = 1 := by
            rw [← hqx_sum, hqx.2.1]
          refine ⟨hsum_x, fun y hy heq_r2 => ?_⟩
          have hqy : π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
            (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hy).2).2
          obtain ⟨hqy_eq, hqy_sum⟩ := hSupp2_expand (π_pos (Pi.single y 1)) hr12 hqy.2.2
          have hsum_y : (π_pos (Pi.single y 1)) r₁ + (π_pos (Pi.single y 1)) r₂ = 1 := by
            rw [← hqy_sum, hqy.2.1]
          have heq_r1 : (π_pos (Pi.single x 1)) r₁ = (π_pos (Pi.single y 1)) r₁ := by linarith
          have hπ_eq : π_pos (Pi.single x 1) = π_pos (Pi.single y 1) := by
            rw [hqx_eq, hqy_eq, heq_r1, heq_r2]
          exact hSingle_inj (hInj_pos (hVert_in_carrier N_pos hFC1_pos x)
            (hVert_in_carrier N_pos hFC1_pos y) hπ_eq)
        let le₂ : Fin N_pos.n → Fin N_pos.n → Bool :=
          fun x y => @decide ((π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂)
            (Classical.propDecidable _)
        let le₁ : Fin N_pos.n → Fin N_pos.n → Bool :=
          fun x y => @decide ((π_pos (Pi.single x 1)) r₁ ≤ (π_pos (Pi.single y 1)) r₁)
            (Classical.propDecidable _)
        have htr₂ : ∀ a b c : Fin N_pos.n, le₂ a b = true → le₂ b c = true → le₂ a c = true := by
          intro a b c hab hbc
          dsimp [le₂] at hab hbc ⊢; rw [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
        have htot₂ : ∀ a b : Fin N_pos.n, (le₂ a b || le₂ b a) = true := by
          intro a b
          dsimp [le₂]; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact le_total _ _
        have htr₁ : ∀ a b c : Fin N_pos.n, le₁ a b = true → le₁ b c = true → le₁ a c = true := by
          intro a b c hab hbc
          dsimp [le₁] at hab hbc ⊢; rw [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
        have htot₁ : ∀ a b : Fin N_pos.n, (le₁ a b || le₁ b a) = true := by
          intro a b
          dsimp [le₁]; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact le_total _ _
        have hpw_ev : List.Pairwise (fun x y =>
            (π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂) ev :=
          (List.pairwise_mergeSort htr₂ htot₂ L₁).imp
            (fun h => by dsimp [le₂] at h; rwa [decide_eq_true_eq] at h)
        have hperm_ev' : ev'.Perm L₁ := hL12 ▸ List.mergeSort_perm L₂ le₁
        have hpw_ev'_rev : List.Pairwise (fun x y =>
            (π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂) ev'.reverse := by
          rw [List.pairwise_reverse]
          refine List.Pairwise.imp_of_mem ?_ (List.pairwise_mergeSort htr₁ htot₁ L₂)
          intro x y hx hy hle1
          dsimp [le₁] at hle1; rw [decide_eq_true_eq] at hle1
          linarith [(hL1_props x (hperm_ev'.subset hx)).1, (hL1_props y (hperm_ev'.subset hy)).1]
        have hperm_both : ev.Perm ev'.reverse :=
          hEv_perm_L1.trans (hperm_ev'.symm.trans (List.reverse_perm ev').symm)
        have hev_rev : ev = ev'.reverse :=
          List.Perm.eq_of_pairwise
            (fun x y hx hy hxy hyx =>
              (hL1_props x (hEv_perm_L1.subset hx)).2 y
                (hperm_ev'.subset (List.mem_reverse.mp hy)) (le_antisymm hxy hyx))
            hpw_ev hpw_ev'_rev hperm_both
        have hlen_eq : ev.length = ev'.length := by rw [hev_rev, List.length_reverse]
        have hSeg_pair_rev : ∀ (k k' : ℕ) (hk : k + 1 < ev.length) (hk' : k' + 1 < ev'.length),
            ev'.length - 2 - k = k' →
            ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)) =
              {ev'[k']'(Nat.lt_of_succ_lt hk'), ev'[k' + 1]'hk'} := by
          intro k k' hk hk' hk_eq
          have h0 : ev[k]'(Nat.lt_of_succ_lt hk) = ev'[k' + 1]'hk' :=
            hget_rev hev_rev k (k' + 1) (Nat.lt_of_succ_lt hk) hk' (by omega)
          have h1 : ev[k + 1]'hk = ev'[k']'(Nat.lt_of_succ_lt hk') :=
            hget_rev hev_rev (k + 1) k' hk (Nat.lt_of_succ_lt hk') (by omega)
          rw [h0, h1, Finset.pair_comm]
        refine ⟨hlen_eq ▸ hCh'.1, fun k hk => ⟨?_, hSeg_img k hk⟩, fun y hy => ?_⟩
        · let k' : ℕ := ev'.length - 2 - k
          have hk' : k' + 1 < ev'.length := by dsimp [k']; omega
          rw [hSeg_pair_rev k k' hk hk' rfl]
          obtain ⟨f', ⟨hf'_filt, hdir⟩, _⟩ := hCh'.2.2.2.2.2.2.1 k' hk'
          exact Set.Subset.trans (hSimp_mono (hDirEdge_sub f' _ _ hdir))
            (hOriFace_carr f' (List.mem_filter.mp hf'_filt).1)
        · rw [← hPair_swap, hCh'.2.2.2.2.2.1] at hy
          simp only [Set.mem_iUnion] at hy
          obtain ⟨k', _, hyk'⟩ := hy
          split_ifs at hyk' with hk'
          · change k' + 1 < ev'.length at hk'
            obtain ⟨q, hq, hqy⟩ := hyk'
            let k : ℕ := ev'.length - 2 - k'
            have hk : k + 1 < ev.length := by dsimp [k]; omega
            rw [← hSeg_pair_rev k k' hk hk' (by dsimp [k]; omega)] at hq
            exact ⟨k, hk, q, hq, hqy⟩
          · exact False.elim hyk'
    exact ⟨⟨hr01, hr02, hr12⟩,
           ⟨u₂, hu₂_some, hu₂_eq, hu₂_carr, hu₂_img⟩,
           hEv_bundle,
           ⟨hSubTris_ne, hSubTris_props, hSubTris_cover⟩⟩

  
  
  
  intro K_f N_raw N_pos u_f c_g c_b π_raw π_pos N_tot inGuard inNpos π₁ isInner
  intro edges E sec M_col π_col colTets C_col
  intro hc_gb _huv hFC1_raw hFC1_pos hInj_raw hInj_pos hImg_pos hSubdiv
  intro hinj_G hinj_B hdisj_GB hπ₁_G hπ₁_B hSec_ord hAnch hInj_col

  
  
  
  let v_g : Fin E → (Fin K_f.n → ℝ) :=
    fun e => pfgsEdgeCutVec u_f c_g (edges[e.val]'e.isLt)
  let v_b : Fin E → (Fin K_f.n → ℝ) :=
    fun e => pfgsEdgeCutVec u_f c_b (edges[e.val]'e.isLt)
  let ι_G : Fin E → Fin (E + E) :=
    fun e => ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right E E)⟩
  let ι_B : Fin E → Fin (E + E) :=
    fun e => ⟨E + e.val, Nat.add_lt_add_left e.isLt E⟩

  have hinj_ιG : Function.Injective ι_G := by
    intro e₁ e₂ hEq
    have hv : (ι_G e₁).val = (ι_G e₂).val := congrArg Fin.val hEq
    exact Fin.ext hv

  have hdisj_ιGB : ∀ e₁ e₂ : Fin E, ι_G e₁ ≠ ι_B e₂ := by
    intro e₁ e₂ hEq
    have hv : (ι_G e₁).val = (ι_B e₂).val := congrArg Fin.val hEq
    have he₁ := e₁.isLt
    dsimp [ι_G, ι_B] at hv
    omega

  have hπcol_G : ∀ e : Fin E, π_col (Pi.single (ι_G e) 1) = v_g e := by
    intro e
    change (Fintype.linearCombination ℝ _) (Pi.single (ι_G e) 1) = v_g e
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [ι_G, v_g]
    simp only [e.isLt, ↓reduceDIte]

  have hπcol_B : ∀ e : Fin E, π_col (Pi.single (ι_B e) 1) = v_b e := by
    intro e
    change (Fintype.linearCombination ℝ _) (Pi.single (ι_B e) 1) = v_b e
    rw [Fintype.linearCombination_apply_single, one_smul]
    have hnot : ¬ (ι_B e).val < E := by dsimp [ι_B]; omega
    simp only [hnot, ↓reduceDIte]
    dsimp only [ι_B, v_b]
    congr 1
    exact @hList_get_eq (Fin K_f.n × Fin K_f.n) edges (E + e.val - E) e.val
      _ e.isLt (Nat.add_sub_cancel_left E e.val)

  have hCutEval : ∀ (e : Fin E) (c : ℝ),
      pecsLinEval u_f (pfgsEdgeCutVec u_f c (edges[e.val]'e.isLt)) = c := by
    intro e c
    let ab := edges[e.val]'e.isLt
    have hab_mem : ab ∈ kstCutEdges K_f u_f c_b := List.getElem_mem e.isLt
    unfold kstCutEdges at hab_mem
    rw [List.mem_filter] at hab_mem
    have hab_prop := @of_decide_eq_true _ (Classical.propDecidable _) hab_mem.2
    have hden : u_f ab.2 - u_f ab.1 ≠ 0 := by linarith [hab_prop.1, hab_prop.2.1]
    change pecsLinEval u_f (pfgsEdgeCutVec u_f c ab) = c
    unfold pfgsEdgeCutVec
    rw [hEval_add, hEval_smul, hEval_smul, hEval_single, hEval_single]
    simp only [div_eq_mul_inv]
    calc _ = c * ((u_f ab.2 - u_f ab.1) * (u_f ab.2 - u_f ab.1)⁻¹) := by ring
      _ = c * 1 := by rw [mul_inv_cancel₀ hden]
      _ = c := mul_one c

  have hπ₁_pushB : ∀ w_B : Fin N_pos.n → ℝ,
      π₁ (pbtcPushLinear inNpos w_B) = π_raw (π_pos w_B) := by
    intro w_B
    rw [hLin_push π₁ inNpos w_B]
    have hw_eq : w_B = ∑ u : Fin N_pos.n, w_B u • Pi.single u (1 : ℝ) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, map_smul, hπ₁_B u]

  
  
  
  have hRaw_anchor : ∀ (r : Fin N_raw.n) (target : Fin K_f.n → ℝ),
      π_raw (Pi.single r 1) = target →
      pfgsAnchorVert π_raw target = some r := by
    intro r target hr
    refine hAnchor_eq_some π_raw target r hr fun y hy => ?_
    exact hSingle_inj (hInj_raw (hVert_in_carrier N_raw hFC1_raw y)
      (hVert_in_carrier N_raw hFC1_raw r) (hy.trans hr.symm))

  have hUnpackCol : ∀ τ ∈ colTets,
      ∃ tp ∈ sec, ∃ r₀ r₁ r₂ : Fin N_raw.n,
        π_raw (Pi.single r₀ 1) = v_b tp.1.1 ∧
        π_raw (Pi.single r₁ 1) = v_b tp.1.2.1 ∧
        π_raw (Pi.single r₂ 1) = v_b tp.1.2.2 ∧
        N_raw.isBdryFace {r₀, r₁, r₂} ∧
        ∃ (S_G : Finset (Fin E)) (S_B : Finset (Fin N_pos.n)) (R_B : Finset (Fin N_raw.n))
          (τ_c : Fin (E + E) × Fin (E + E) × Fin (E + E) × Fin (E + E)),
          zhTetFinset τ = S_G.image inGuard ∪ S_B.image inNpos ∧
          zhSimplexCarrier N_pos.n S_B ⊆ N_pos.carrier ∧
          π_pos '' zhSimplexCarrier N_pos.n S_B ⊆ zhSimplexCarrier N_raw.n R_B ∧
          ((S_G = {tp.1.1, tp.1.2.1, tp.1.2.2} ∧ R_B = {r₂} ∧
              τ_c = (ι_G tp.1.1, ι_G tp.1.2.1, ι_G tp.1.2.2, ι_B tp.1.2.2)) ∨
           (S_G = {tp.1.1, tp.1.2.1} ∧ R_B = {r₁, r₂} ∧
              τ_c = (ι_G tp.1.1, ι_G tp.1.2.1, ι_B tp.1.2.1, ι_B tp.1.2.2)) ∨
           (S_G = {tp.1.1} ∧ R_B = {r₀, r₁, r₂} ∧
              τ_c = (ι_G tp.1.1, ι_B tp.1.1, ι_B tp.1.2.1, ι_B tp.1.2.2))) := by
    intro τ hτ
    dsimp only [colTets, pfgsCollarTets] at hτ
    obtain ⟨tp, htp, hτ_tp⟩ := List.mem_flatMap.mp hτ
    rcases tp with ⟨⟨e₀, e₁, e₂⟩, posPar⟩
    obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, hBdry⟩ := hAnch ((e₀, e₁, e₂), posPar) htp
    have ha₀ : pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b (edges[e₀.val]'e₀.isLt)) = some r₀ :=
      hRaw_anchor r₀ _ hr₀
    have ha₁ : pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b (edges[e₁.val]'e₁.isLt)) = some r₁ :=
      hRaw_anchor r₁ _ hr₁
    have ha₂ : pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b (edges[e₂.val]'e₂.isLt)) = some r₂ :=
      hRaw_anchor r₂ _ hr₂
    dsimp only at hτ_tp
    rw [ha₀, ha₁, ha₂] at hτ_tp
    dsimp only at hτ_tp
    obtain ⟨_, ⟨u₂_wit, hu₂_some, _, hu₂_carr, hu₂_img⟩,
            ⟨_, hEv_segs, _⟩, ⟨_, hSub_tris, _⟩⟩ :=
      hBdrySubdiv N_raw N_pos π_pos r₀ r₁ r₂ hFC1_pos hInj_pos hSubdiv hBdry
    refine ⟨((e₀, e₁, e₂), posPar), htp, r₀, r₁, r₂, hr₀, hr₁, hr₂, hBdry, ?_⟩
    rcases List.mem_append.mp hτ_tp with h31_22 | h13
    · rcases List.mem_append.mp h31_22 with h31 | h22
      · rw [hu₂_some] at h31
        rw [List.mem_singleton.mp h31]
        refine ⟨{e₀, e₁, e₂}, {u₂_wit}, {r₂}, (ι_G e₀, ι_G e₁, ι_G e₂, ι_B e₂),
          ?_, hu₂_carr, hu₂_img, Or.inl ⟨rfl, rfl, rfl⟩⟩
        rw [hOrientFix_finset]
        exact hFinset31 inGuard inNpos e₀ e₁ e₂ u₂_wit
      · obtain ⟨k, _, hk_opt⟩ := List.mem_filterMap.mp h22
        by_cases hk : k + 1 < (pfgsEdgeChain N_raw N_pos π_pos r₁ r₂).length
        · simp only [hk, ↓reduceDIte] at hk_opt
          injection hk_opt with hτ_eq
          rw [← hτ_eq]
          let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
          obtain ⟨hseg_carr, hseg_img⟩ := hEv_segs k hk
          refine ⟨{e₀, e₁}, {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}, {r₁, r₂},
            (ι_G e₀, ι_G e₁, ι_B e₁, ι_B e₂),
            ?_, hseg_carr, hseg_img, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
          rw [hOrientFix_finset]
          exact hFinset22 inGuard inNpos e₀ e₁ (ev[k]'(Nat.lt_of_succ_lt hk)) (ev[k + 1]'hk)
        · simp only [hk, ↓reduceDIte] at hk_opt
          simp at hk_opt
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp h13
      obtain ⟨htri_carr, htri_img⟩ := hSub_tris f' hf'
      refine ⟨{e₀}, {f'.1, f'.2.1, f'.2.2}, {r₀, r₁, r₂},
        (ι_G e₀, ι_B e₀, ι_B e₁, ι_B e₂),
        by rw [zhTetFinset]; exact hFinset13 inGuard inNpos e₀ f'.1 f'.2.1 f'.2.2,
        htri_carr, htri_img, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

  have hMakeCol : ∀ (tp : (Fin E × Fin E × Fin E) × Bool), tp ∈ sec →
      ∀ (r₀ r₁ r₂ : Fin N_raw.n),
        π_raw (Pi.single r₀ 1) = v_b tp.1.1 →
        π_raw (Pi.single r₁ 1) = v_b tp.1.2.1 →
        π_raw (Pi.single r₂ 1) = v_b tp.1.2.2 →
        (∀ u₂ : Fin N_pos.n,
          pfgsAnchorVert π_pos (Pi.single r₂ (1 : ℝ)) = some u₂ →
          ∃ τ ∈ colTets,
            zhTetFinset τ =
              ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)).image inGuard ∪
              ({u₂} : Finset (Fin N_pos.n)).image inNpos) ∧
        (∀ (k : ℕ) (hk : k + 1 < (pfgsEdgeChain N_raw N_pos π_pos r₁ r₂).length),
          let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
          ∃ τ ∈ colTets,
            zhTetFinset τ =
              ({tp.1.1, tp.1.2.1} : Finset (Fin E)).image inGuard ∪
              ({ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk} : Finset (Fin N_pos.n)).image inNpos) ∧
        (∀ f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
            @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                     π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                     π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
              (Classical.propDecidable _)),
          ∃ τ ∈ colTets,
            zhTetFinset τ =
              ({tp.1.1} : Finset (Fin E)).image inGuard ∪
              ({f'.1, f'.2.1, f'.2.2} : Finset (Fin N_pos.n)).image inNpos) := by
    intro ⟨⟨e₀, e₁, e₂⟩, posPar⟩ htp r₀ r₁ r₂ hr₀ hr₁ hr₂
    have ha₀ : pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b (edges[e₀.val]'e₀.isLt)) = some r₀ :=
      hRaw_anchor r₀ _ hr₀
    have ha₁ : pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b (edges[e₁.val]'e₁.isLt)) = some r₁ :=
      hRaw_anchor r₁ _ hr₁
    have ha₂ : pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b (edges[e₂.val]'e₂.isLt)) = some r₂ :=
      hRaw_anchor r₂ _ hr₂
    let effPar := if isInner then posPar else !posPar
    refine ⟨fun u₂ hu₂ => ?_, fun k hk => ?_, fun f' hf' => ?_⟩
    · refine ⟨kstOrientFix (inGuard e₀, inGuard e₁, inGuard e₂, inNpos u₂) effPar, ?_, ?_⟩
      · dsimp only [colTets, pfgsCollarTets]
        refine List.mem_flatMap.mpr ⟨((e₀, e₁, e₂), posPar), htp, ?_⟩
        dsimp only
        rw [ha₀, ha₁, ha₂]
        dsimp only
        rw [hu₂]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
      · rw [hOrientFix_finset]
        exact hFinset31 inGuard inNpos e₀ e₁ e₂ u₂
    · let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
      refine ⟨kstOrientFix (inGuard e₀, inGuard e₁,
          inNpos (ev[k + 1]'hk), inNpos (ev[k]'(Nat.lt_of_succ_lt hk))) effPar, ?_, ?_⟩
      · dsimp only [colTets, pfgsCollarTets]
        refine List.mem_flatMap.mpr ⟨((e₀, e₁, e₂), posPar), htp, ?_⟩
        dsimp only
        rw [ha₀, ha₁, ha₂]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_filterMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
        simp only [hk, ↓reduceDIte]
        rfl
      · rw [hOrientFix_finset]
        exact hFinset22 inGuard inNpos e₀ e₁ (ev[k]'(Nat.lt_of_succ_lt hk)) (ev[k + 1]'hk)
    · refine ⟨(inGuard e₀, inNpos f'.1, inNpos f'.2.2, inNpos f'.2.1), ?_, ?_⟩
      · dsimp only [colTets, pfgsCollarTets]
        refine List.mem_flatMap.mpr ⟨((e₀, e₁, e₂), posPar), htp, ?_⟩
        dsimp only
        rw [ha₀, ha₁, ha₂]
        exact List.mem_append_right _ (List.mem_map_of_mem hf')
      · rw [zhTetFinset]
        exact hFinset13 inGuard inNpos e₀ f'.1 f'.2.1 f'.2.2

  
  
  
  have hDecomp : ∀ w ∈ C_col,
      ∃ (tp : (Fin E × Fin E × Fin E) × Bool)
        (w_G : Fin E → ℝ) (w_B : Fin N_pos.n → ℝ) (z : Fin (E + E) → ℝ),
        tp ∈ sec ∧
        w = pbtcPushLinear inGuard w_G + pbtcPushLinear inNpos w_B ∧
        (∀ e : Fin E, 0 ≤ w_G e) ∧
        (∀ e : Fin E, e ∉ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) → w_G e = 0) ∧
        (∀ u : Fin N_pos.n, 0 ≤ w_B u) ∧
        (∑ e : Fin E, w_G e) + (∑ u : Fin N_pos.n, w_B u) = 1 ∧
        (0 < ∑ u : Fin N_pos.n, w_B u →
          (∑ u : Fin N_pos.n, w_B u)⁻¹ • w_B ∈ N_pos.carrier) ∧
        π₁ w = (∑ e : Fin E, w_G e • v_g e) + π_raw (π_pos w_B) ∧
        pecsLinEval u_f (π₁ w) =
          (∑ e : Fin E, w_G e) * c_g + (∑ u : Fin N_pos.n, w_B u) * c_b ∧
        (∀ e : Fin E, z (ι_G e) = w_G e) ∧
        z ∈ M_col.carrier ∧
        π_col z = π₁ w := by
    rintro w ⟨τ, hτ, hw_nn, hw_sum, hw_supp⟩
    obtain ⟨tp, htp, r₀, r₁, r₂, hr₀, hr₁, hr₂, hBdry,
            S_G, S_B, R_B, τ_c, hτ_fin, hSB_carr, hSB_img, hCases⟩ := hUnpackCol τ hτ
    obtain ⟨hr01, hr02, hr12⟩ := hCard3_distinct hBdry.1
    rw [hτ_fin] at hw_supp
    let w_G : Fin E → ℝ := fun e => w (inGuard e)
    let w_B : Fin N_pos.n → ℝ := fun u => w (inNpos u)
    have hwG_nn : ∀ e : Fin E, 0 ≤ w_G e := fun e => hw_nn (inGuard e)
    have hwB_nn : ∀ u : Fin N_pos.n, 0 ≤ w_B u := fun u => hw_nn (inNpos u)
    have hwG_supp_SG : ∀ e : Fin E, e ∉ S_G → w_G e = 0 := by
      intro e he
      apply hw_supp (inGuard e)
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun e' he' hEq => he (hinj_G hEq ▸ he'),
             fun u _ hEq => hdisj_GB e u hEq.symm⟩
    have hwG_supp_tp : ∀ e : Fin E,
        e ∉ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)) → w_G e = 0 := by
      intro e he
      refine hwG_supp_SG e fun heS => he ?_
      rcases hCases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact heS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at heS ⊢
        rcases heS with rfl | rfl <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at heS ⊢
        rw [heS]; simp
    have hwB_supp_SB : ∀ u : Fin N_pos.n, u ∉ S_B → w_B u = 0 := by
      intro u hu
      apply hw_supp (inNpos u)
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun e _ hEq => hdisj_GB e u hEq,
             fun u' hu' hEq => hu (hinj_B hEq ▸ hu')⟩
    have hw_split : w = pbtcPushLinear inGuard w_G + pbtcPushLinear inNpos w_B := by
      ext j
      simp only [Pi.add_apply]
      by_cases hjG : ∃ e : Fin E, inGuard e = j
      · obtain ⟨e, rfl⟩ := hjG
        rw [hPush_apply_of_inj hinj_G w_G e,
            hPush_apply_of_ne inNpos w_B (inGuard e) (fun u => hdisj_GB e u), add_zero]
      · by_cases hjB : ∃ u : Fin N_pos.n, inNpos u = j
        · obtain ⟨u, rfl⟩ := hjB
          rw [hPush_apply_of_ne inGuard w_G (inNpos u) (fun e => (hdisj_GB e u).symm),
              hPush_apply_of_inj hinj_B w_B u, zero_add]
        · simp only [not_exists] at hjG hjB
          have hw0 : w j = 0 := by
            apply hw_supp j
            simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
            exact ⟨fun e _ hEq => hjG e hEq, fun u _ hEq => hjB u hEq⟩
          rw [hw0, hPush_apply_of_ne inGuard w_G j (fun e h => hjG e h.symm),
              hPush_apply_of_ne inNpos w_B j (fun u h => hjB u h.symm), add_zero]
    let s_G : ℝ := ∑ e : Fin E, w_G e
    let s_B : ℝ := ∑ u : Fin N_pos.n, w_B u
    have hsGB : s_G + s_B = 1 := by
      rw [← hw_sum, hw_split]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [hPush_sum, hPush_sum]
    have hsB_nonneg : 0 ≤ s_B := Finset.sum_nonneg fun u _ => hwB_nn u
    have hq_SB : 0 < s_B → s_B⁻¹ • w_B ∈ zhSimplexCarrier N_pos.n S_B := by
      intro hsB_pos
      refine ⟨fun u => mul_nonneg (inv_nonneg.mpr (le_of_lt hsB_pos)) (hwB_nn u), ?_,
              fun u hu => by simp [hwB_supp_SB u hu]⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt hsB_pos)
    have hq_carr : 0 < s_B → s_B⁻¹ • w_B ∈ N_pos.carrier :=
      fun hsB_pos => hSB_carr (hq_SB hsB_pos)
    
    let y_B : Fin N_raw.n → ℝ := π_pos w_B
    have hyB_props : (∀ r : Fin N_raw.n, 0 ≤ y_B r) ∧
        (∀ r : Fin N_raw.n, r ∉ R_B → y_B r = 0) ∧
        ∑ r : Fin N_raw.n, y_B r = s_B := by
      rcases eq_or_lt_of_le hsB_nonneg with hsB_zero | hsB_pos
      · have hwB_zero : w_B = 0 := by
          ext u
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwB_nn i)).mp hsB_zero.symm u
            (Finset.mem_univ u)
        have hyB_zero : y_B = 0 := by dsimp [y_B]; rw [hwB_zero, map_zero]
        rw [hyB_zero, ← hsB_zero]
        exact ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩
      · have hπq_RB : π_pos (s_B⁻¹ • w_B) ∈ zhSimplexCarrier N_raw.n R_B :=
          hSB_img ⟨s_B⁻¹ • w_B, hq_SB hsB_pos, rfl⟩
        have hyB_eq : y_B = s_B • π_pos (s_B⁻¹ • w_B) := by
          dsimp [y_B]; rw [map_smul, smul_inv_smul₀ (ne_of_gt hsB_pos)]
        rw [hyB_eq]
        refine ⟨fun r => mul_nonneg (le_of_lt hsB_pos) (hπq_RB.1 r),
                fun r hr => by simp only [Pi.smul_apply, smul_eq_mul, hπq_RB.2.2 r hr, mul_zero],
                ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπq_RB.2.1, mul_one]
    have hyB_supp3 : ∀ r : Fin N_raw.n, r ∉ ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) → y_B r = 0 := by
      intro r hr
      refine hyB_props.2.1 r fun hrR => hr ?_
      rcases hCases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · simp only [Finset.mem_singleton] at hrR; subst hrR; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hrR ⊢
        rcases hrR with rfl | rfl <;> simp
      · exact hrR
    obtain ⟨hyB_exp, hyB_sum3⟩ := hSupp3_expand y_B hr01 hr02 hr12 hyB_supp3
    have hyB_sum_sB : y_B r₀ + y_B r₁ + y_B r₂ = s_B := by
      rw [← hyB_sum3, hyB_props.2.2]
    have hπraw_yB : π_raw (π_pos w_B) =
        y_B r₀ • v_b tp.1.1 + y_B r₁ • v_b tp.1.2.1 + y_B r₂ • v_b tp.1.2.2 := by
      change π_raw y_B = _
      conv_lhs => rw [hyB_exp]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hr₀, hr₁, hr₂]
    have hπ₁_w : π₁ w = (∑ e : Fin E, w_G e • v_g e) + π_raw (π_pos w_B) := by
      conv_lhs => rw [hw_split]
      rw [map_add, hLin_push π₁ inGuard w_G, hπ₁_pushB w_B]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by rw [hπ₁_G e]
    have hEval_π₁w : pecsLinEval u_f (π₁ w) = s_G * c_g + s_B * c_b := by
      rw [hπ₁_w, hπraw_yB, hEval_add, hEval_sum, hEval_add, hEval_add,
          hEval_smul, hEval_smul, hEval_smul,
          hCutEval tp.1.1 c_b, hCutEval tp.1.2.1 c_b, hCutEval tp.1.2.2 c_b]
      have hG_eval : ∑ e : Fin E, pecsLinEval u_f (w_G e • v_g e) = s_G * c_g := by
        calc ∑ e : Fin E, pecsLinEval u_f (w_G e • v_g e)
            = ∑ e : Fin E, w_G e * c_g :=
              Finset.sum_congr rfl fun e _ => by rw [hEval_smul, hCutEval e c_g]
          _ = s_G * c_g := (Finset.sum_mul Finset.univ w_G c_g).symm
      rw [hG_eval, ← hyB_sum_sB]
      ring
    
    let b₀ := ι_B tp.1.1
    let b₁ := ι_B tp.1.2.1
    let b₂ := ι_B tp.1.2.2
    let z : Fin (E + E) → ℝ :=
      pbtcPushLinear ι_G w_G +
      y_B r₀ • Pi.single b₀ 1 + y_B r₁ • Pi.single b₁ 1 + y_B r₂ • Pi.single b₂ 1
    have hz_G : ∀ e : Fin E, z (ι_G e) = w_G e := by
      intro e
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hPush_apply_of_inj hinj_ιG w_G e,
          Pi.single_eq_of_ne (hdisj_ιGB e tp.1.1),
          Pi.single_eq_of_ne (hdisj_ιGB e tp.1.2.1),
          Pi.single_eq_of_ne (hdisj_ιGB e tp.1.2.2)]
      ring
    have hz_simp : z ∈ zhSimplexCarrier (E + E) (zhTetFinset τ_c) := by
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (add_nonneg (add_nonneg (hPush_nonneg ι_G w_G hwG_nn j) ?_) ?_) ?_
        · refine mul_nonneg (hyB_props.1 r₀) ?_; by_cases h : j = b₀ <;> simp [h]
        · refine mul_nonneg (hyB_props.1 r₁) ?_; by_cases h : j = b₁ <;> simp [h]
        · refine mul_nonneg (hyB_props.1 r₂) ?_; by_cases h : j = b₂ <;> simp [h]
      · simp only [z, Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum]
        rw [hPush_sum]
        have hs0 : ∑ j : Fin (E + E), (Pi.single b₀ (1 : ℝ) : Fin (E + E) → ℝ) j = 1 := by simp
        have hs1 : ∑ j : Fin (E + E), (Pi.single b₁ (1 : ℝ) : Fin (E + E) → ℝ) j = 1 := by simp
        have hs2 : ∑ j : Fin (E + E), (Pi.single b₂ (1 : ℝ) : Fin (E + E) → ℝ) j = 1 := by simp
        rw [hs0, hs1, hs2, mul_one, mul_one, mul_one]
        linarith [hyB_sum_sB, hsGB]
      · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp0 : pbtcPushLinear ι_G w_G j = 0 := by
          unfold pbtcPushLinear
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hje : j = ι_G e
          · subst hje
            have he_not : e ∉ S_G := by
              intro heS
              apply hj
              rcases hCases with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton] at heS
                rcases heS with rfl | rfl | rfl <;> simp [zhTetFinset]
              · simp only [Finset.mem_insert, Finset.mem_singleton] at heS
                rcases heS with rfl | rfl <;> simp [zhTetFinset]
              · simp only [Finset.mem_singleton] at heS
                subst heS; simp [zhTetFinset]
            simp [hwG_supp_SG e he_not]
          · simp [Pi.single_eq_of_ne hje]
        have hb0_z : y_B r₀ * (Pi.single b₀ (1 : ℝ) : Fin (E + E) → ℝ) j = 0 := by
          by_cases hjb : j = b₀
          · subst hjb
            rcases hCases with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
            · simp [hyB_props.2.1 r₀ (by simp [hr02])]
            · simp [hyB_props.2.1 r₀ (by simp [hr01, hr02])]
            · exact absurd (by simp [zhTetFinset, b₀]) hj
          · simp [Pi.single_eq_of_ne hjb]
        have hb1_z : y_B r₁ * (Pi.single b₁ (1 : ℝ) : Fin (E + E) → ℝ) j = 0 := by
          by_cases hjb : j = b₁
          · subst hjb
            rcases hCases with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · simp [hyB_props.2.1 r₁ (by simp [hr12])]
            · exact absurd (by simp [zhTetFinset, b₁]) hj
            · exact absurd (by simp [zhTetFinset, b₁]) hj
          · simp [Pi.single_eq_of_ne hjb]
        have hb2_z : y_B r₂ * (Pi.single b₂ (1 : ℝ) : Fin (E + E) → ℝ) j = 0 := by
          by_cases hjb : j = b₂
          · subst hjb
            rcases hCases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              exact absurd (by simp [zhTetFinset, b₂]) hj
          · simp [Pi.single_eq_of_ne hjb]
        rw [hp0, hb0_z, hb1_z, hb2_z]; ring
    have hz_carr : z ∈ M_col.carrier := by
      refine ⟨τ_c, ?_, hz_simp⟩
      dsimp only [M_col]
      refine List.mem_flatMap.mpr ⟨tp, htp, ?_⟩
      rcases hCases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [ι_G, ι_B]
    have hπcol_z : π_col z = π₁ w := by
      have hlin_z : π_col z =
          π_col (pbtcPushLinear ι_G w_G) +
          y_B r₀ • π_col (Pi.single b₀ 1) +
          y_B r₁ • π_col (Pi.single b₁ 1) +
          y_B r₂ • π_col (Pi.single b₂ 1) := by
        dsimp only [z]
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul]
      have hsum_G : ∑ e : Fin E, w_G e • π_col (Pi.single (ι_G e) 1) =
          ∑ e : Fin E, w_G e • v_g e :=
        Finset.sum_congr rfl fun e _ => by rw [hπcol_G e]
      rw [hlin_z, hLin_push π_col ι_G w_G, hsum_G,
          hπcol_B tp.1.1, hπcol_B tp.1.2.1, hπcol_B tp.1.2.2,
          hπ₁_w, hπraw_yB]
      abel
    exact ⟨tp, w_G, w_B, z, htp, hw_split, hwG_nn, hwG_supp_tp, hwB_nn,
           hsGB, hq_carr, hπ₁_w, hEval_π₁w, hz_G, hz_carr, hπcol_z⟩

  
  
  
  have hG1 : Set.InjOn π₁ C_col := by
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨_, wG₁, wB₁, z₁, _, hw₁_eq, _, _, hwB₁_nn, hs₁, hq₁_carr, hπw₁, _, hzG₁, hz₁_carr, hπz₁⟩ :=
      hDecomp w₁ hw₁
    obtain ⟨_, wG₂, wB₂, z₂, _, hw₂_eq, _, _, hwB₂_nn, hs₂, hq₂_carr, hπw₂, _, hzG₂, hz₂_carr, hπz₂⟩ :=
      hDecomp w₂ hw₂
    have hz_eq : z₁ = z₂ := hInj_col hz₁_carr hz₂_carr (by rw [hπz₁, hEq, hπz₂])
    have hwG_eq : wG₁ = wG₂ := by
      ext e; rw [← hzG₁ e, ← hzG₂ e, hz_eq]
    let sB₁ : ℝ := ∑ u : Fin N_pos.n, wB₁ u
    have hsB_eq : (∑ u : Fin N_pos.n, wB₂ u) = sB₁ := by
      have hsG_eq : (∑ e : Fin E, wG₁ e) = ∑ e : Fin E, wG₂ e := by rw [hwG_eq]
      dsimp [sB₁]; linarith [hs₁, hs₂, hsG_eq]
    have hRawEq : π_raw (π_pos wB₁) = π_raw (π_pos wB₂) := by
      have h1 : (∑ e : Fin E, wG₁ e • v_g e) + π_raw (π_pos wB₁) =
                (∑ e : Fin E, wG₁ e • v_g e) + π_raw (π_pos wB₂) := by
        calc (∑ e : Fin E, wG₁ e • v_g e) + π_raw (π_pos wB₁)
            = π₁ w₁ := hπw₁.symm
          _ = π₁ w₂ := hEq
          _ = (∑ e : Fin E, wG₂ e • v_g e) + π_raw (π_pos wB₂) := hπw₂
          _ = (∑ e : Fin E, wG₁ e • v_g e) + π_raw (π_pos wB₂) := by rw [hwG_eq]
      exact add_left_cancel h1
    have hwB_eq : wB₁ = wB₂ := by
      have hsB₁_nn : 0 ≤ sB₁ := Finset.sum_nonneg fun u _ => hwB₁_nn u
      rcases eq_or_lt_of_le hsB₁_nn with hsB0 | hsB_pos
      · have h1 : wB₁ = 0 := by
          ext u
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwB₁_nn i)).mp hsB0.symm u
            (Finset.mem_univ u)
        have h2 : wB₂ = 0 := by
          ext u
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwB₂_nn i)).mp
            (hsB_eq.trans hsB0.symm) u (Finset.mem_univ u)
        rw [h1, h2]
      · have hq₁ : sB₁⁻¹ • wB₁ ∈ N_pos.carrier := hq₁_carr hsB_pos
        have hq₂ : sB₁⁻¹ • wB₂ ∈ N_pos.carrier := by
          rw [← hsB_eq]; exact hq₂_carr (hsB_eq ▸ hsB_pos)
        have hp₁ : π_pos (sB₁⁻¹ • wB₁) ∈ N_raw.carrier := by
          rw [← hImg_pos]; exact ⟨sB₁⁻¹ • wB₁, hq₁, rfl⟩
        have hp₂ : π_pos (sB₁⁻¹ • wB₂) ∈ N_raw.carrier := by
          rw [← hImg_pos]; exact ⟨sB₁⁻¹ • wB₂, hq₂, rfl⟩
        have hraw_q : π_raw (π_pos (sB₁⁻¹ • wB₁)) = π_raw (π_pos (sB₁⁻¹ • wB₂)) := by
          rw [map_smul, map_smul, map_smul, map_smul, hRawEq]
        have hq_eq : sB₁⁻¹ • wB₁ = sB₁⁻¹ • wB₂ :=
          hInj_pos hq₁ hq₂ (hInj_raw hp₁ hp₂ hraw_q)
        calc wB₁ = sB₁ • (sB₁⁻¹ • wB₁) := (smul_inv_smul₀ (ne_of_gt hsB_pos) wB₁).symm
          _ = sB₁ • (sB₁⁻¹ • wB₂) := by rw [hq_eq]
          _ = wB₂ := smul_inv_smul₀ (ne_of_gt hsB_pos) wB₂
    rw [hw₁_eq, hw₂_eq, hwG_eq, hwB_eq]

  
  
  
  have hG2 : π₁ '' C_col = π_col '' M_col.carrier := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨_, _, _, z, _, _, _, _, _, _, _, _, _, _, hz_carr, hπz⟩ := hDecomp w hw
      exact ⟨z, hz_carr, hπz⟩
    · rintro ⟨z, ⟨τ_c, hτ_c, hz_nn, hz_sum, hz_supp⟩, rfl⟩
      dsimp only [M_col] at hτ_c
      obtain ⟨tp, htp, hτ_mem⟩ := List.mem_flatMap.mp hτ_c
      obtain ⟨he01, he12⟩ := hSec_ord tp htp
      have he02 : tp.1.1 < tp.1.2.2 := lt_trans he01 he12
      have hne_e01 : tp.1.1 ≠ tp.1.2.1 := ne_of_lt he01
      have hne_e02 : tp.1.1 ≠ tp.1.2.2 := ne_of_lt he02
      have hne_e12 : tp.1.2.1 ≠ tp.1.2.2 := ne_of_lt he12
      let e₀ := tp.1.1; let e₁ := tp.1.2.1; let e₂ := tp.1.2.2
      let g₀ := ι_G e₀; let g₁ := ι_G e₁; let g₂ := ι_G e₂
      let b₀ := ι_B e₀; let b₁ := ι_B e₁; let b₂ := ι_B e₂
      have hg01 : g₀ ≠ g₁ := fun h => hne_e01 (hinj_ιG h)
      have hg02 : g₀ ≠ g₂ := fun h => hne_e02 (hinj_ιG h)
      have hg12 : g₁ ≠ g₂ := fun h => hne_e12 (hinj_ιG h)
      have hb01 : b₀ ≠ b₁ := fun h => by
        have hv := congrArg Fin.val h; dsimp [b₀, b₁, ι_B] at hv; exact hne_e01 (Fin.ext (by omega))
      have hb02 : b₀ ≠ b₂ := fun h => by
        have hv := congrArg Fin.val h; dsimp [b₀, b₂, ι_B] at hv; exact hne_e02 (Fin.ext (by omega))
      have hb12 : b₁ ≠ b₂ := fun h => by
        have hv := congrArg Fin.val h; dsimp [b₁, b₂, ι_B] at hv; exact hne_e12 (Fin.ext (by omega))
      obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, hBdry⟩ := hAnch tp htp
      obtain ⟨_, ⟨u₂, hu₂_some, hu₂_eq, _, _⟩,
              ⟨hEv_len, _, hEv_cover⟩, ⟨hSub_ne, _, hSub_cover⟩⟩ :=
        hBdrySubdiv N_raw N_pos π_pos r₀ r₁ r₂ hFC1_pos hInj_pos hSubdiv hBdry
      obtain ⟨hMk31, hMk22, hMk13⟩ := hMakeCol tp htp r₀ r₁ r₂ hr₀ hr₁ hr₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_mem
      rcases hτ_mem with rfl | rfl | rfl
      · 
        obtain ⟨hz_exp, hz_s4⟩ := hSupp4_expand z hg01 hg02 (hdisj_ιGB e₀ e₂)
          hg12 (hdisj_ιGB e₁ e₂) (hdisj_ιGB e₂ e₂) hz_supp
        have hz_4eq1 : z g₀ + z g₁ + z g₂ + z b₂ = 1 := by rw [← hz_s4, hz_sum]
        let w_G : Fin E → ℝ :=
          z g₀ • Pi.single e₀ 1 + z g₁ • Pi.single e₁ 1 + z g₂ • Pi.single e₂ 1
        let w_B : Fin N_pos.n → ℝ := z b₂ • Pi.single u₂ 1
        let w := pbtcPushLinear inGuard w_G + pbtcPushLinear inNpos w_B
        obtain ⟨τ, hτ_col, hτ_fin⟩ := hMk31 u₂ hu₂_some
        have hw_simp : w ∈ zhSimplexCarrier N_tot (zhTetFinset τ) := by
          rw [hτ_fin]
          refine hJoin_mem inGuard inNpos {e₀, e₁, e₂} {u₂} w_G w_B
            (fun e => ?_) (fun e he => ?_) (fun u => ?_) (fun u hu => ?_) ?_
          · simp only [w_G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            refine add_nonneg (add_nonneg (mul_nonneg (hz_nn g₀) ?_) (mul_nonneg (hz_nn g₁) ?_))
              (mul_nonneg (hz_nn g₂) ?_)
            · by_cases h : e = e₀ <;> simp [h]
            · by_cases h : e = e₁ <;> simp [h]
            · by_cases h : e = e₂ <;> simp [h]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
            simp [w_G, Pi.single_eq_of_ne he.1, Pi.single_eq_of_ne he.2.1, Pi.single_eq_of_ne he.2.2]
          · simp only [w_B, Pi.smul_apply, smul_eq_mul]
            refine mul_nonneg (hz_nn b₂) ?_; by_cases h : u = u₂ <;> simp [h]
          · simp only [Finset.mem_singleton] at hu
            simp [w_B, Pi.single_eq_of_ne hu]
          · have hsG : ∑ e : Fin E, w_G e = z g₀ + z g₁ + z g₂ := by
              simp only [w_G, Pi.add_apply, Finset.sum_add_distrib, hSum_smul_single]
            have hsB : ∑ u : Fin N_pos.n, w_B u = z b₂ := hSum_smul_single (z b₂) u₂
            rw [hsG, hsB, hz_4eq1]
        have hwG_push : pbtcPushLinear inGuard w_G =
            z g₀ • Pi.single (inGuard e₀) 1 + z g₁ • Pi.single (inGuard e₁) 1 +
            z g₂ • Pi.single (inGuard e₂) 1 := by
          dsimp [w_G]
          rw [map_add, map_add, map_smul, map_smul, map_smul,
              hPush_single, hPush_single, hPush_single]
        have hπ_eq : π₁ w = π_col z := by
          dsimp [w, w_B]
          rw [map_add, hwG_push, map_add, map_add, map_smul, map_smul, map_smul,
              hπ₁_G e₀, hπ₁_G e₁, hπ₁_G e₂,
              map_smul, hPush_single, map_smul, hπ₁_B u₂, hu₂_eq, hr₂]
          conv_rhs => rw [hz_exp]
          rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
              hπcol_G e₀, hπcol_G e₁, hπcol_G e₂, hπcol_B e₂]
        exact ⟨w, ⟨τ, hτ_col, hw_simp⟩, hπ_eq⟩
      · 
        obtain ⟨hz_exp, hz_s4⟩ := hSupp4_expand z hg01 (hdisj_ιGB e₀ e₁) (hdisj_ιGB e₀ e₂)
          (hdisj_ιGB e₁ e₁) (hdisj_ιGB e₁ e₂) hb12 hz_supp
        have hz_4eq1 : z g₀ + z g₁ + z b₁ + z b₂ = 1 := by rw [← hz_s4, hz_sum]
        let w_G : Fin E → ℝ := z g₀ • Pi.single e₀ 1 + z g₁ • Pi.single e₁ 1
        have hwG_nn : ∀ e : Fin E, 0 ≤ w_G e := fun e => by
          simp only [w_G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine add_nonneg (mul_nonneg (hz_nn g₀) ?_) (mul_nonneg (hz_nn g₁) ?_)
          · by_cases h : e = e₀ <;> simp [h]
          · by_cases h : e = e₁ <;> simp [h]
        have hwG_supp : ∀ e : Fin E, e ∉ ({e₀, e₁} : Finset (Fin E)) → w_G e = 0 := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
          simp [w_G, Pi.single_eq_of_ne he.1, Pi.single_eq_of_ne he.2]
        have hsG : ∑ e : Fin E, w_G e = z g₀ + z g₁ := by
          simp only [w_G, Pi.add_apply, Finset.sum_add_distrib, hSum_smul_single]
        have hwG_π₁ : π₁ (pbtcPushLinear inGuard w_G) = z g₀ • v_g e₀ + z g₁ • v_g e₁ := by
          dsimp [w_G]
          rw [map_add, map_smul, map_smul, hPush_single, hPush_single,
              map_add, map_smul, map_smul, hπ₁_G e₀, hπ₁_G e₁]
        have hπcol_z : π_col z =
            z g₀ • v_g e₀ + z g₁ • v_g e₁ + z b₁ • v_b e₁ + z b₂ • v_b e₂ := by
          conv_lhs => rw [hz_exp]
          rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
              hπcol_G e₀, hπcol_G e₁, hπcol_B e₁, hπcol_B e₂]
        let s_B : ℝ := z b₁ + z b₂
        have hsB_nn : 0 ≤ s_B := add_nonneg (hz_nn b₁) (hz_nn b₂)
        rcases eq_or_lt_of_le hsB_nn with hsB0 | hsB_pos
        · have hzb1 : z b₁ = 0 := by linarith [hz_nn b₁, hz_nn b₂, hsB0]
          have hzb2 : z b₂ = 0 := by linarith [hz_nn b₁, hz_nn b₂, hsB0]
          have hk0 : 0 + 1 < (pfgsEdgeChain N_raw N_pos π_pos r₁ r₂).length := by omega
          obtain ⟨τ, hτ_col, hτ_fin⟩ := hMk22 0 hk0
          let w := pbtcPushLinear inGuard w_G + pbtcPushLinear inNpos 0
          have hw_simp : w ∈ zhSimplexCarrier N_tot (zhTetFinset τ) := by
            rw [hτ_fin]
            refine hJoin_mem inGuard inNpos {e₀, e₁} _ w_G 0 hwG_nn hwG_supp
              (fun _ => le_rfl) (fun _ _ => rfl) ?_
            simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
            linarith [hsG, hz_4eq1, hzb1, hzb2]
          refine ⟨w, ⟨τ, hτ_col, hw_simp⟩, ?_⟩
          dsimp [w]
          rw [map_zero, add_zero, hwG_π₁, hπcol_z, hzb1, hzb2, zero_smul, zero_smul,
              add_zero, add_zero]
        · let y_raw : Fin N_raw.n → ℝ :=
            (s_B⁻¹ * z b₁) • Pi.single r₁ 1 + (s_B⁻¹ * z b₂) • Pi.single r₂ 1
          have hy_mem : y_raw ∈ zhSimplexCarrier N_raw.n {r₁, r₂} :=
            hConv2_mem (mul_nonneg (inv_nonneg.mpr (le_of_lt hsB_pos)) (hz_nn b₁))
              (mul_nonneg (inv_nonneg.mpr (le_of_lt hsB_pos)) (hz_nn b₂))
              (by dsimp [s_B]; rw [← mul_add, inv_mul_cancel₀ (ne_of_gt hsB_pos)])
          obtain ⟨k, hk, q, hq, hπq⟩ := hEv_cover y_raw hy_mem
          obtain ⟨τ, hτ_col, hτ_fin⟩ := hMk22 k hk
          let w_B : Fin N_pos.n → ℝ := s_B • q
          let w := pbtcPushLinear inGuard w_G + pbtcPushLinear inNpos w_B
          have hw_simp : w ∈ zhSimplexCarrier N_tot (zhTetFinset τ) := by
            rw [hτ_fin]
            refine hJoin_mem inGuard inNpos {e₀, e₁} _ w_G w_B hwG_nn hwG_supp
              (fun u => mul_nonneg (le_of_lt hsB_pos) (hq.1 u))
              (fun u hu => by simp [w_B, hq.2.2 u hu]) ?_
            have hsB_sum : ∑ u : Fin N_pos.n, w_B u = s_B := by
              simp only [w_B, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq.2.1, mul_one]
            rw [hsG, hsB_sum]; dsimp [s_B]; linarith [hz_4eq1]
          have hπ_wB : π_raw (π_pos w_B) = z b₁ • v_b e₁ + z b₂ • v_b e₂ := by
            dsimp [w_B]
            rw [map_smul, hπq]
            dsimp [y_raw]
            rw [smul_add, smul_smul, smul_smul,
                mul_inv_cancel_left₀ (ne_of_gt hsB_pos),
                mul_inv_cancel_left₀ (ne_of_gt hsB_pos),
                map_add, map_smul, map_smul, hr₁, hr₂]
          refine ⟨w, ⟨τ, hτ_col, hw_simp⟩, ?_⟩
          dsimp [w]
          rw [map_add, hwG_π₁, hπ₁_pushB w_B, hπ_wB, hπcol_z]
          abel
      · 
        obtain ⟨hz_exp, hz_s4⟩ := hSupp4_expand z (hdisj_ιGB e₀ e₀) (hdisj_ιGB e₀ e₁)
          (hdisj_ιGB e₀ e₂) hb01 hb02 hb12 hz_supp
        have hz_4eq1 : z g₀ + z b₀ + z b₁ + z b₂ = 1 := by rw [← hz_s4, hz_sum]
        let w_G : Fin E → ℝ := z g₀ • Pi.single e₀ 1
        have hwG_nn : ∀ e : Fin E, 0 ≤ w_G e := fun e => by
          simp only [w_G, Pi.smul_apply, smul_eq_mul]
          refine mul_nonneg (hz_nn g₀) ?_; by_cases h : e = e₀ <;> simp [h]
        have hwG_supp : ∀ e : Fin E, e ∉ ({e₀} : Finset (Fin E)) → w_G e = 0 := by
          intro e he
          simp only [Finset.mem_singleton] at he
          simp [w_G, Pi.single_eq_of_ne he]
        have hsG : ∑ e : Fin E, w_G e = z g₀ := hSum_smul_single (z g₀) e₀
        have hwG_π₁ : π₁ (pbtcPushLinear inGuard w_G) = z g₀ • v_g e₀ := by
          dsimp [w_G]; rw [map_smul, hPush_single, map_smul, hπ₁_G e₀]
        have hπcol_z : π_col z =
            z g₀ • v_g e₀ + z b₀ • v_b e₀ + z b₁ • v_b e₁ + z b₂ • v_b e₂ := by
          conv_lhs => rw [hz_exp]
          rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
              hπcol_G e₀, hπcol_B e₀, hπcol_B e₁, hπcol_B e₂]
        let s_B : ℝ := z b₀ + z b₁ + z b₂
        have hsB_nn : 0 ≤ s_B := add_nonneg (add_nonneg (hz_nn b₀) (hz_nn b₁)) (hz_nn b₂)
        rcases eq_or_lt_of_le hsB_nn with hsB0 | hsB_pos
        · have hzb0 : z b₀ = 0 := by linarith [hz_nn b₀, hz_nn b₁, hz_nn b₂, hsB0]
          have hzb1 : z b₁ = 0 := by linarith [hz_nn b₀, hz_nn b₁, hz_nn b₂, hsB0]
          have hzb2 : z b₂ = 0 := by linarith [hz_nn b₀, hz_nn b₁, hz_nn b₂, hsB0]
          let f₀ := ((pfgsOrientedBdryFaces N_pos).filter (fun f =>
            @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                     π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                     π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
              (Classical.propDecidable _))).head hSub_ne
          obtain ⟨τ, hτ_col, hτ_fin⟩ := hMk13 f₀ (List.head_mem hSub_ne)
          let w := pbtcPushLinear inGuard w_G + pbtcPushLinear inNpos 0
          have hw_simp : w ∈ zhSimplexCarrier N_tot (zhTetFinset τ) := by
            rw [hτ_fin]
            refine hJoin_mem inGuard inNpos {e₀} _ w_G 0 hwG_nn hwG_supp
              (fun _ => le_rfl) (fun _ _ => rfl) ?_
            simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
            linarith [hsG, hz_4eq1, hzb0, hzb1, hzb2]
          refine ⟨w, ⟨τ, hτ_col, hw_simp⟩, ?_⟩
          dsimp [w]
          rw [map_zero, add_zero, hwG_π₁, hπcol_z, hzb0, hzb1, hzb2,
              zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
        · let y_raw : Fin N_raw.n → ℝ :=
            (s_B⁻¹ * z b₀) • Pi.single r₀ 1 +
            (s_B⁻¹ * z b₁) • Pi.single r₁ 1 +
            (s_B⁻¹ * z b₂) • Pi.single r₂ 1
          have hy_mem : y_raw ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
            hConv3_mem (mul_nonneg (inv_nonneg.mpr (le_of_lt hsB_pos)) (hz_nn b₀))
              (mul_nonneg (inv_nonneg.mpr (le_of_lt hsB_pos)) (hz_nn b₁))
              (mul_nonneg (inv_nonneg.mpr (le_of_lt hsB_pos)) (hz_nn b₂))
              (by dsimp [s_B]; rw [← mul_add, ← mul_add, inv_mul_cancel₀ (ne_of_gt hsB_pos)])
          obtain ⟨f', hf', q, hq, hπq⟩ := hSub_cover y_raw hy_mem
          obtain ⟨τ, hτ_col, hτ_fin⟩ := hMk13 f' hf'
          let w_B : Fin N_pos.n → ℝ := s_B • q
          let w := pbtcPushLinear inGuard w_G + pbtcPushLinear inNpos w_B
          have hw_simp : w ∈ zhSimplexCarrier N_tot (zhTetFinset τ) := by
            rw [hτ_fin]
            refine hJoin_mem inGuard inNpos {e₀} _ w_G w_B hwG_nn hwG_supp
              (fun u => mul_nonneg (le_of_lt hsB_pos) (hq.1 u))
              (fun u hu => by simp [w_B, hq.2.2 u hu]) ?_
            have hsB_sum : ∑ u : Fin N_pos.n, w_B u = s_B := by
              simp only [w_B, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq.2.1, mul_one]
            rw [hsG, hsB_sum]; dsimp [s_B]; linarith [hz_4eq1]
          have hπ_wB : π_raw (π_pos w_B) =
              z b₀ • v_b e₀ + z b₁ • v_b e₁ + z b₂ • v_b e₂ := by
            dsimp [w_B]
            rw [map_smul, hπq]
            dsimp [y_raw]
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                mul_inv_cancel_left₀ (ne_of_gt hsB_pos),
                mul_inv_cancel_left₀ (ne_of_gt hsB_pos),
                mul_inv_cancel_left₀ (ne_of_gt hsB_pos),
                map_add, map_add, map_smul, map_smul, map_smul, hr₀, hr₁, hr₂]
          refine ⟨w, ⟨τ, hτ_col, hw_simp⟩, ?_⟩
          dsimp [w]
          rw [map_add, hwG_π₁, hπ₁_pushB w_B, hπ_wB, hπcol_z]
          abel

  
  
  
  have hG3 : ∀ τ ∈ colTets, ∀ z ∈ zhTetFinset τ,
      (∃ e : Fin E, z = inGuard e ∧ pecsLinEval u_f (π₁ (Pi.single z 1)) = c_g) ∨
      (∃ x : Fin N_pos.n, z = inNpos x ∧ Pi.single x (1 : ℝ) ∈ N_pos.bdryCarrier ∧
        pecsLinEval u_f (π₁ (Pi.single z 1)) = c_b) := by
    intro τ hτ z hz
    obtain ⟨tp, _, r₀, r₁, r₂, hr₀, hr₁, hr₂, hBdry,
            S_G, S_B, R_B, _, hτ_fin, _, hSB_img, hCases⟩ := hUnpackCol τ hτ
    obtain ⟨hr01, hr02, hr12⟩ := hCard3_distinct hBdry.1
    rw [hτ_fin] at hz
    rcases Finset.mem_union.mp hz with hzG | hzB
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hzG
      exact Or.inl ⟨e, rfl, by rw [hπ₁_G e]; exact hCutEval e c_g⟩
    · obtain ⟨x, hx_SB, rfl⟩ := Finset.mem_image.mp hzB
      have hqx_RB : π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n R_B :=
        hSB_img ⟨Pi.single x 1, hSingle_mem hx_SB, rfl⟩
      have hRB_sub : R_B ⊆ {r₀, r₁, r₂} := by
        rcases hCases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · intro r hr; rw [Finset.mem_singleton.mp hr]; simp
        · intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
          rcases hr with rfl | rfl <;> simp
        · exact Finset.Subset.refl _
      have hqx_tri : π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} :=
        hSimp_mono hRB_sub hqx_RB
      have hx_bdry : Pi.single x (1 : ℝ) ∈ N_pos.bdryCarrier :=
        (hSubdiv.2.1 x).mpr ⟨{r₀, r₁, r₂}, hBdry, hqx_tri⟩
      obtain ⟨hqx_exp, hqx_s3⟩ := hSupp3_expand (π_pos (Pi.single x 1)) hr01 hr02 hr12 hqx_tri.2.2
      have hqx_sum1 : (π_pos (Pi.single x 1)) r₀ + (π_pos (Pi.single x 1)) r₁ +
          (π_pos (Pi.single x 1)) r₂ = 1 := by
        rw [← hqx_s3, hqx_tri.2.1]
      have hx_eval : pecsLinEval u_f (π₁ (Pi.single (inNpos x) 1)) = c_b := by
        rw [hπ₁_B x]
        conv_lhs => rw [hqx_exp]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hr₀, hr₁, hr₂,
            hEval_add, hEval_add, hEval_smul, hEval_smul, hEval_smul,
            hCutEval tp.1.1 c_b, hCutEval tp.1.2.1 c_b, hCutEval tp.1.2.2 c_b]
        calc _ = ((π_pos (Pi.single x 1)) r₀ + (π_pos (Pi.single x 1)) r₁ +
                    (π_pos (Pi.single x 1)) r₂) * c_b := by ring
          _ = 1 * c_b := by rw [hqx_sum1]
          _ = c_b := one_mul c_b
      exact Or.inr ⟨x, rfl, hx_bdry, hx_eval⟩

  
  
  
  have hG4 : ∀ w ∈ C_col, pecsLinEval u_f (π₁ w) = c_g →
      ∃ tp ∈ sec, w ∈ zhSimplexCarrier N_tot
        {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2} := by
    intro w hw hEval_cg
    obtain ⟨tp, w_G, w_B, _, htp, hw_eq, hwG_nn, hwG_supp, hwB_nn,
            hsGB, _, _, hEval_lin, _, _, _⟩ := hDecomp w hw
    let s_G : ℝ := ∑ e : Fin E, w_G e
    let s_B : ℝ := ∑ u : Fin N_pos.n, w_B u
    have hsB_mul : s_B * (c_b - c_g) = 0 := by
      calc s_B * (c_b - c_g)
          = (s_G * c_g + s_B * c_b) - (s_G + s_B) * c_g := by ring
        _ = c_g - 1 * c_g := by rw [← hEval_lin, hEval_cg, hsGB]
        _ = 0 := by ring
    have hsB0 : s_B = 0 :=
      (mul_eq_zero.mp hsB_mul).resolve_right (sub_ne_zero.mpr hc_gb.symm)
    have hsG1 : s_G = 1 := by linarith [hsGB, hsB0]
    have hwB_zero : w_B = 0 := by
      ext u
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwB_nn i)).mp hsB0 u (Finset.mem_univ u)
    have hw_onlyG : w = pbtcPushLinear inGuard w_G := by
      rw [hw_eq, hwB_zero, map_zero, add_zero]
    have hwG_mem : w_G ∈ zhSimplexCarrier E {tp.1.1, tp.1.2.1, tp.1.2.2} :=
      ⟨hwG_nn, hsG1, hwG_supp⟩
    refine ⟨tp, htp, ?_⟩
    rw [hw_onlyG]
    refine hLin_maps_simplex (pbtcPushLinear inGuard)
      {tp.1.1, tp.1.2.1, tp.1.2.2} {inGuard tp.1.1, inGuard tp.1.2.1, inGuard tp.1.2.2}
      w_G hwG_mem fun e he => ?_
    rw [hPush_single]
    refine hSingle_mem ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl <;> simp

  
  
  
  have hG5 : ∀ w ∈ C_col, pecsLinEval u_f (π₁ w) = c_b →
      w ∈ pbtcPushLinear inNpos '' N_pos.carrier := by
    intro w hw hEval_cb
    obtain ⟨_, w_G, w_B, _, _, hw_eq, hwG_nn, _, _,
            hsGB, hq_carr, _, hEval_lin, _, _, _⟩ := hDecomp w hw
    let s_G : ℝ := ∑ e : Fin E, w_G e
    let s_B : ℝ := ∑ u : Fin N_pos.n, w_B u
    have hsG_mul : s_G * (c_g - c_b) = 0 := by
      calc s_G * (c_g - c_b)
          = (s_G * c_g + s_B * c_b) - (s_G + s_B) * c_b := by ring
        _ = c_b - 1 * c_b := by rw [← hEval_lin, hEval_cb, hsGB]
        _ = 0 := by ring
    have hsG0 : s_G = 0 :=
      (mul_eq_zero.mp hsG_mul).resolve_right (sub_ne_zero.mpr hc_gb)
    have hsB1 : s_B = 1 := by linarith [hsGB, hsG0]
    have hwG_zero : w_G = 0 := by
      ext e
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwG_nn i)).mp hsG0 e (Finset.mem_univ e)
    have hwB_carr : w_B ∈ N_pos.carrier := by
      have h1 : s_B⁻¹ • w_B ∈ N_pos.carrier := hq_carr (by linarith [hsB1])
      rwa [hsB1, inv_one, one_smul] at h1
    refine ⟨w_B, hwB_carr, ?_⟩
    rw [hw_eq, hwG_zero, map_zero, zero_add]

  exact ⟨hG1, hG2, hG3, hG4, hG5⟩


theorem pecs_resplice_end_lifts_and_raw_anchors : ∀ (K_f N_raw N_pos : ZHCombMan3)
      (u_f : Fin K_f.n → ℝ)
      (c_in_g c_in_b c_out_b c_out_g : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      PFGSValidFourLevelData K_f N_raw u_f c_in_g c_in_b c_out_b c_out_g
        π_raw B_in_raw B_out_raw →
      let K₁ := pfgsSpliceMan3 K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      let π₁_f := pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      let R_in := kstCutMan K_f (-u_f) (-c_in_g)
      let R_out := kstCutMan K_f u_f c_out_g
      let inGuardIn := pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      let inGuardOut := pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      (∃ f_in : Fin R_in.n → Fin K₁.n,
        Function.Injective f_in ∧
        (∀ z : Fin R_in.n,
          pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_in z)) ∧
        (∀ z : Fin R_in.n,
          π₁_f (Pi.single (f_in z) 1) = kstIotaCarr K_f (-u_f) (-c_in_g) (Pi.single z 1)) ∧
        (∀ z : Fin R_in.n, pecsLinEval u_f (π₁_f (Pi.single (f_in z) 1)) ≤ c_in_g) ∧
        (∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∃ t_in ∈ R_in.tets,
          {inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} ⊆
            zhTetFinset (pbtcMapTet f_in t_in))) ∧
      (∃ f_out : Fin R_out.n → Fin K₁.n,
        Function.Injective f_out ∧
        (∀ z : Fin R_out.n,
          pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_out z)) ∧
        (∀ z : Fin R_out.n,
          π₁_f (Pi.single (f_out z) 1) = kstIotaCarr K_f u_f c_out_g (Pi.single z 1)) ∧
        (∀ z : Fin R_out.n, c_out_g ≤ pecsLinEval u_f (π₁_f (Pi.single (f_out z) 1))) ∧
        (∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∃ t_out ∈ R_out.tets,
          {inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} ⊆
            zhTetFinset (pbtcMapTet f_out t_out))) ∧
      (∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∃ r₀ r₁ r₂ : Fin N_raw.n,
        π_raw (Pi.single r₀ 1) =
          pfgsEdgeCutVec u_f c_in_b ((kstCutEdges K_f u_f c_in_b)[tp.1.1.val]'tp.1.1.isLt) ∧
        π_raw (Pi.single r₁ 1) =
          pfgsEdgeCutVec u_f c_in_b ((kstCutEdges K_f u_f c_in_b)[tp.1.2.1.val]'tp.1.2.1.isLt) ∧
        π_raw (Pi.single r₂ 1) =
          pfgsEdgeCutVec u_f c_in_b ((kstCutEdges K_f u_f c_in_b)[tp.1.2.2.val]'tp.1.2.2.isLt) ∧
        N_raw.isBdryFace {r₀, r₁, r₂}) ∧
      (∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∃ r₀ r₁ r₂ : Fin N_raw.n,
        π_raw (Pi.single r₀ 1) =
          pfgsEdgeCutVec u_f c_out_b ((kstCutEdges K_f u_f c_out_b)[tp.1.1.val]'tp.1.1.isLt) ∧
        π_raw (Pi.single r₁ 1) =
          pfgsEdgeCutVec u_f c_out_b ((kstCutEdges K_f u_f c_out_b)[tp.1.2.1.val]'tp.1.2.1.isLt) ∧
        π_raw (Pi.single r₂ 1) =
          pfgsEdgeCutVec u_f c_out_b ((kstCutEdges K_f u_f c_out_b)[tp.1.2.2.val]'tp.1.2.2.isLt) ∧
        N_raw.isBdryFace {r₀, r₁, r₂}) :=
by
  
  
  
  have hDecideTrue : ∀ {P : Prop} {inst : Decidable P}, @decide P inst = true ↔ P :=
    fun {P} {inst} => of_eq (@decide_eq_true_eq P inst)

  have hList_get_eq : ∀ {α : Type} {l₁ l₂ : List α} (heq : l₁ = l₂) {i j : ℕ}
      (hi : i < l₁.length) (hj : j < l₂.length), i = j → l₁[i]'hi = l₂[j]'hj := by
    rintro α l _ rfl i _ hi hj rfl; rfl

  have hFindFin_iff : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
      (x : α) (i : Fin l.length),
      kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
    intro α _ l hl x i
    unfold kstFindFin
    constructor
    · intro h
      exact beq_iff_eq.mp
        (@List.find?_some _ (fun j : Fin l.length => l[j.val]'j.isLt == x) _ _ h)
    · intro hi
      have hisSome :
          ((List.finRange l.length).find? (fun j => l[j.val]'j.isLt == x)).isSome = true :=
        List.find?_isSome.mpr ⟨i, List.mem_finRange i, beq_iff_eq.mpr hi⟩
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hisSome
      have hkx : l[k.val]'k.isLt = x :=
        beq_iff_eq.mp (@List.find?_some _ (fun j : Fin l.length => l[j.val]'j.isLt == x) _ _ hk)
      have hki : k = i := Fin.ext ((hl.getElem_inj_iff).mp (hkx.trans hi.symm))
      rw [← hki, hk]

  have hFindFin_of_mem : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
      {x : α} (hx : x ∈ l),
      ∃ i : Fin l.length, kstFindFin l x = some i ∧ l[i.val]'i.isLt = x := by
    intro α _ l hl x hx
    obtain ⟨n, hn, hnx⟩ := List.getElem_of_mem hx
    exact ⟨⟨n, hn⟩, (hFindFin_iff hl x ⟨n, hn⟩).mpr hnx, hnx⟩

  have hOrig_nodup : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ),
      (kstOrigVerts M u₀ c).Nodup :=
    fun M _ _ => (List.nodup_finRange M.n).filter _

  have hOrig_pairwise : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ),
      List.Pairwise (· < ·) (kstOrigVerts M u₀ c) :=
    fun M _ _ => (List.pairwise_lt_finRange M.n).filter _

  have hMem_orig : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ) (v : Fin M.n),
      v ∈ kstOrigVerts M u₀ c ↔ c < u₀ v := by
    intro M u₀ c v
    unfold kstOrigVerts
    rw [List.mem_filter]
    exact ⟨fun h => hDecideTrue.mp h.2, fun h => ⟨List.mem_finRange v, hDecideTrue.mpr h⟩⟩

  have hCut_nodup : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ),
      (kstCutEdges M u₀ c).Nodup := by
    intro M u₀ c
    unfold kstCutEdges
    refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨?_, ?_⟩)
    · intro a _
      exact (List.nodup_finRange M.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2)
    · refine (List.nodup_finRange M.n).imp ?_
      intro a₁ a₂ hne p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

  have hMem_cut : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ) (ab : Fin M.n × Fin M.n),
      ab ∈ kstCutEdges M u₀ c ↔
        (u₀ ab.1 < c ∧ c < u₀ ab.2 ∧
          ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t) := by
    intro M u₀ c ab
    unfold kstCutEdges
    rw [List.mem_filter]
    refine ⟨fun h => hDecideTrue.mp h.2, fun h => ⟨?_, hDecideTrue.mpr h⟩⟩
    exact List.mem_flatMap.mpr ⟨ab.1, List.mem_finRange ab.1,
      List.mem_map.mpr ⟨ab.2, List.mem_finRange ab.2, by cases ab; rfl⟩⟩

  have hKstIota_single : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ)
      (z : Fin (kstCutMan M u₀ c).n),
      kstIotaCarr M u₀ c (Pi.single z 1) = kstVertCarrier M u₀ c z := by
    intro M u₀ c
    unfold kstIotaCarr kstCutMan
    dsimp only
    intro z
    rw [Fintype.linearCombination_apply_single, one_smul]

  have hTetFinset_map : ∀ {a b : ℕ} (f : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (pbtcMapTet f t) = (zhTetFinset t).image f := by
    intro a b f t
    ext j
    simp [zhTetFinset, pbtcMapTet]

  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hvs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · simp
    · by_cases h : i = v
      · exact absurd (h ▸ hvs) hi
      · simp [h]

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i (fun h => hi (hsub h))⟩

  have hEval_single : ∀ {n : ℕ} (u : Fin n → ℝ) (v : Fin n),
      pecsLinEval u (Pi.single v (1 : ℝ)) = u v := by
    intro n u v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ v) h

  have hEval_edgeCutVec : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (ab : Fin n × Fin n),
      u ab.2 - u ab.1 ≠ 0 →
      pecsLinEval u (pfgsEdgeCutVec u c ab) = c := by
    intro n u c ab hne
    have hlin : ∀ (α β : ℝ) (x y : Fin n → ℝ),
        pecsLinEval u (α • x + β • y) = α * pecsLinEval u x + β * pecsLinEval u y := by
      intro α β x y
      unfold pecsLinEval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    unfold pfgsEdgeCutVec
    rw [hlin, hEval_single, hEval_single]
    calc ((u ab.2 - c) / (u ab.2 - u ab.1)) * u ab.1 +
          ((c - u ab.1) / (u ab.2 - u ab.1)) * u ab.2
        = (c * (u ab.2 - u ab.1)) / (u ab.2 - u ab.1) := by ring
      _ = c := mul_div_cancel_right₀ c hne

  have hNegEdgeCutVec : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (a b : Fin n),
      ((-(u a) - -c) / (-(u a) - -(u b))) • Pi.single b (1 : ℝ) +
      ((-c - -(u b)) / (-(u a) - -(u b))) • Pi.single a (1 : ℝ) =
        pfgsEdgeCutVec u c (a, b) := by
    intro n u c a b
    unfold pfgsEdgeCutVec
    dsimp only
    have hs1 : -(u a) - -c = c - u a := by ring
    have hs2 : -(u a) - -(u b) = u b - u a := by ring
    have hs3 : -c - -(u b) = u b - c := by ring
    rw [hs1, hs2, hs3, add_comm]

  
  
  
  have hOrientSub_pos : ∀ {N : ℕ} (a b d w : Fin N) (p : Bool),
      ({a, b, d} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (a, b, d, w) p) ∧
      (if p then zhTetHasOrientedFace (kstOrientFix (a, b, d, w) p) a d b = true
       else zhTetHasOrientedFace (kstOrientFix (a, b, d, w) p) a b d = true) := by
    intro N a b d w p
    cases p <;> refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset]
    · simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset]
    · simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]

  have hOrientSub_neg : ∀ {N : ℕ} (a b d w : Fin N) (p : Bool),
      ({a, b, d} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (a, b, w, d) p) ∧
      (if !p then zhTetHasOrientedFace (kstOrientFix (a, b, w, d) p) a d b = true
       else zhTetHasOrientedFace (kstOrientFix (a, b, w, d) p) a b d = true) := by
    intro N a b d w p
    cases p <;> refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset]
    · simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset]
    · simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]

  have hSecTriToBdryAndTet : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      PFGSKstCutSpec M u c →
      ∀ tp ∈ pfgsSecTris M u c,
        let z₀ : Fin (kstCutMan M u c).n :=
          ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
        let z₁ : Fin (kstCutMan M u c).n :=
          ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
        let z₂ : Fin (kstCutMan M u c).n :=
          ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
        (kstCutMan M u c).isBdryFace ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ∧
        ∃ t' ∈ (kstCutMan M u c).tets,
          ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ⊆ zhTetFinset t' := by
    intro M u c hSpec tp htp
    dsimp only
    let z₀ : Fin (kstNumVerts M u c) :=
      ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
    let z₁ : Fin (kstNumVerts M u c) :=
      ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
    let z₂ : Fin (kstNumVerts M u c) :=
      ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
    have hExTet : ∃ t' ∈ (kstCutMan M u c).tets,
        ({z₀, z₁, z₂} : Finset (Fin (kstNumVerts M u c))) ⊆ zhTetFinset t' ∧
        (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
         else zhTetHasOrientedFace t' z₀ z₁ z₂ = true) := by
      obtain ⟨t, ht, htp_emit⟩ := List.mem_flatMap.mp htp
      set A := (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _)) with hA_def
      set Bp := (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) with hBp_def
      have hOrigSome : ∀ b ∈ Bp, ∃ zb, kstOrigIdx M u c b = some zb := by
        intro b hb
        rw [hBp_def, List.mem_filter] at hb
        have hb' := hDecideTrue.mp hb.2
        obtain ⟨j, hj, _⟩ := hFindFin_of_mem (hOrig_nodup M u c) ((hMem_orig M u c b).mpr hb'.2)
        exact ⟨⟨(kstCutEdges M u c).length + j.val, Nat.add_lt_add_left j.isLt _⟩,
          by unfold kstOrigIdx; rw [hj]⟩
      have hCutSome : ∀ (ab : Fin M.n × Fin M.n) (e : Fin (kstCutEdges M u c).length),
          kstFindFin (kstCutEdges M u c) ab = some e →
          kstCutIdx M u c ab =
            some ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩ := by
        intro ab e he
        unfold kstCutIdx
        rw [he]
      unfold pfgsEmitSecTris at htp_emit
      dsimp only at htp_emit
      rw [← hA_def, ← hBp_def] at htp_emit
      rcases hA : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tlA⟩⟩⟩⟩ <;>
      rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
      all_goals rw [hA, hBp] at htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · 
        dsimp only at htp_emit
        rcases he₀ : kstFindFin (kstCutEdges M u c) (a₀, b₀) with _ | e₀ <;> rw [he₀] at htp_emit
        · nomatch htp_emit
        rcases he₁ : kstFindFin (kstCutEdges M u c) (a₀, b₁) with _ | e₁ <;> rw [he₁] at htp_emit
        · nomatch htp_emit
        rcases he₂ : kstFindFin (kstCutEdges M u c) (a₀, b₂) with _ | e₂ <;> rw [he₂] at htp_emit
        · nomatch htp_emit
        rw [List.mem_singleton] at htp_emit
        obtain ⟨T₀, hT₀⟩ := hOrigSome b₀ (by rw [hBp]; simp)
        obtain ⟨T₁, hT₁⟩ := hOrigSome b₁ (by rw [hBp]; simp)
        obtain ⟨T₂, hT₂⟩ := hOrigSome b₂ (by rw [hBp]; simp)
        let posPar := decide
          (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
        refine ⟨kstOrientFix (z₀, z₁, z₂, T₂) posPar, ?_, ?_⟩
        · change _ ∈ M.tets.flatMap (kstEmitTets M u c)
          refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          unfold kstEmitTets
          dsimp only
          rw [← hA_def, ← hBp_def, hA, hBp]
          dsimp only
          rw [hCutSome _ _ he₀, hCutSome _ _ he₁, hCutSome _ _ he₂, hT₀, hT₁, hT₂]
          subst htp_emit
          exact List.mem_cons_self
        · subst htp_emit
          exact hOrientSub_pos z₀ z₁ z₂ T₂ posPar
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · 
        dsimp only at htp_emit
        rcases hi₀₀ : kstFindFin (kstCutEdges M u c) (a₀, b₀) with _ | i₀₀ <;> rw [hi₀₀] at htp_emit
        · nomatch htp_emit
        rcases hi₀₁ : kstFindFin (kstCutEdges M u c) (a₀, b₁) with _ | i₀₁ <;> rw [hi₀₁] at htp_emit
        · nomatch htp_emit
        rcases hi₁₀ : kstFindFin (kstCutEdges M u c) (a₁, b₀) with _ | i₁₀ <;> rw [hi₁₀] at htp_emit
        · nomatch htp_emit
        rcases hi₁₁ : kstFindFin (kstCutEdges M u c) (a₁, b₁) with _ | i₁₁ <;> rw [hi₁₁] at htp_emit
        · nomatch htp_emit
        obtain ⟨ob₀, hob₀⟩ := hOrigSome b₀ (by rw [hBp]; simp)
        obtain ⟨ob₁, hob₁⟩ := hOrigSome b₁ (by rw [hBp]; simp)
        let posPar := decide
          (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
        let z₀₀ : Fin (kstNumVerts M u c) :=
          ⟨i₀₀.val, Nat.lt_of_lt_of_le i₀₀.isLt (Nat.le_add_right _ _)⟩
        let z₀₁ : Fin (kstNumVerts M u c) :=
          ⟨i₀₁.val, Nat.lt_of_lt_of_le i₀₁.isLt (Nat.le_add_right _ _)⟩
        let z₁₀ : Fin (kstNumVerts M u c) :=
          ⟨i₁₀.val, Nat.lt_of_lt_of_le i₁₀.isLt (Nat.le_add_right _ _)⟩
        let z₁₁ : Fin (kstNumVerts M u c) :=
          ⟨i₁₁.val, Nat.lt_of_lt_of_le i₁₁.isLt (Nat.le_add_right _ _)⟩
        have hEmit22 : kstEmitTets M u c t =
            kstPrism3 (z₀₀, z₁₀, ob₀) (z₀₁, z₁₁, ob₁) posPar := by
          unfold kstEmitTets
          dsimp only
          rw [← hA_def, ← hBp_def, hA, hBp]
          dsimp only
          rw [hCutSome _ _ hi₀₀, hCutSome _ _ hi₁₀, hob₀,
              hCutSome _ _ hi₀₁, hCutSome _ _ hi₁₁, hob₁]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htp_emit
        rcases htp_emit with htp_eq | htp_eq
        · refine ⟨kstOrientFix (z₀₀, z₁₀, ob₁, z₁₁) posPar, ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨t, ht,
              by rw [hEmit22]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
          · subst htp_eq
            exact hOrientSub_neg z₀₀ z₁₀ z₁₁ ob₁ posPar
        · refine ⟨kstOrientFix (z₀₀, z₀₁, z₁₁, ob₁) posPar, ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨t, ht,
              by rw [hEmit22]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          · subst htp_eq
            exact hOrientSub_pos z₀₀ z₀₁ z₁₁ ob₁ posPar
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · 
        dsimp only at htp_emit
        rcases he₀ : kstFindFin (kstCutEdges M u c) (a₀, b₀) with _ | e₀ <;> rw [he₀] at htp_emit
        · nomatch htp_emit
        rcases he₁ : kstFindFin (kstCutEdges M u c) (a₁, b₀) with _ | e₁ <;> rw [he₁] at htp_emit
        · nomatch htp_emit
        rcases he₂ : kstFindFin (kstCutEdges M u c) (a₂, b₀) with _ | e₂ <;> rw [he₂] at htp_emit
        · nomatch htp_emit
        rw [List.mem_singleton] at htp_emit
        obtain ⟨zb, hzb⟩ := hOrigSome b₀ (by rw [hBp]; simp)
        let posPar := decide
          (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)
        refine ⟨kstOrientFix (z₀, z₁, z₂, zb) posPar, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          unfold kstEmitTets
          dsimp only
          rw [← hA_def, ← hBp_def, hA, hBp]
          dsimp only
          rw [hCutSome _ _ he₀, hCutSome _ _ he₁, hCutSome _ _ he₂, hzb]
          subst htp_emit
          exact List.mem_singleton_self _
        · subst htp_emit
          exact hOrientSub_pos z₀ z₁ z₂ zb posPar
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
      · nomatch htp_emit
    obtain ⟨t', ht'_mem, ht'_sub, ht'_ori⟩ := hExTet
    rcases hSpec with ⟨⟨_, _, _, _, _, hNoClash, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, hPureCutIff⟩
    have hUniq : ∀ t'' : Fin (kstCutMan M u c).n × Fin (kstCutMan M u c).n ×
        Fin (kstCutMan M u c).n × Fin (kstCutMan M u c).n,
        (t'' ∈ (kstCutMan M u c).tets ∧
          ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ⊆ zhTetFinset t'' ∧
          (if tp.2 then zhTetHasOrientedFace t'' z₀ z₂ z₁ = true
           else zhTetHasOrientedFace t'' z₀ z₁ z₂ = true)) → t'' = t' := by
      rintro t'' ⟨ht''_mem, _, ht''_ori⟩
      by_contra hne
      cases hpar : tp.2
      · rw [hpar] at ht'_ori ht''_ori
        exact hNoClash t'' ht''_mem t' ht'_mem hne z₀ z₁ z₂ ⟨ht''_ori, ht'_ori⟩
      · rw [hpar] at ht'_ori ht''_ori
        exact hNoClash t'' ht''_mem t' ht'_mem hne z₀ z₂ z₁ ⟨ht''_ori, ht'_ori⟩
    have hBdry : (kstCutMan M u c).isBdryFace ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) :=
      ((hPureCutIff {z₀, z₁, z₂}).mpr
        ⟨tp, htp, rfl, t', ⟨ht'_mem, ht'_sub, ht'_ori⟩, hUniq⟩).1
    exact ⟨hBdry, t', ht'_mem, ht'_sub⟩

  
  
  
  have hDualEmitSecTris : ∀ (M₁ M₂ : ZHCombMan3)
      (u₁ : Fin M₁.n → ℝ) (c₁ : ℝ)
      (u₂ : Fin M₂.n → ℝ) (c₂ : ℝ)
      (t₁ : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n)
      (φ : Fin M₁.n → Fin M₂.n),
      pbtcMapTet φ t₁ ∈ M₂.tets →
      (∀ x ∈ zhTetFinset t₁, ∀ y ∈ zhTetFinset t₁, x < y → φ x < φ y) →
      (∀ v ∈ zhTetFinset t₁, u₁ v < c₁ ↔ c₂ < u₂ (φ v)) →
      (∀ v ∈ zhTetFinset t₁, c₁ < u₁ v ↔ u₂ (φ v) < c₂) →
      ∀ tp ∈ pfgsEmitSecTris M₁ u₁ c₁ t₁,
        let edges₁ := kstCutEdges M₁ u₁ c₁
        let edges₂ := kstCutEdges M₂ u₂ c₂
        let ab₀ := edges₁[tp.1.1.val]'tp.1.1.isLt
        let ab₁ := edges₁[tp.1.2.1.val]'tp.1.2.1.isLt
        let ab₂ := edges₁[tp.1.2.2.val]'tp.1.2.2.isLt
        (ab₀.1 ∈ zhTetFinset t₁ ∧ ab₀.2 ∈ zhTetFinset t₁) ∧
        (ab₁.1 ∈ zhTetFinset t₁ ∧ ab₁.2 ∈ zhTetFinset t₁) ∧
        (ab₂.1 ∈ zhTetFinset t₁ ∧ ab₂.2 ∈ zhTetFinset t₁) ∧
        ∃ tp' ∈ pfgsSecTris M₂ u₂ c₂,
          edges₂[tp'.1.1.val]'tp'.1.1.isLt = (φ ab₀.2, φ ab₀.1) ∧
          edges₂[tp'.1.2.1.val]'tp'.1.2.1.isLt = (φ ab₁.2, φ ab₁.1) ∧
          edges₂[tp'.1.2.2.val]'tp'.1.2.2.isLt = (φ ab₂.2, φ ab₂.1) := by
    intro M₁ M₂ u₁ c₁ u₂ c₂ t₁ φ ht₂ hMono hLt₁ hGt₁ tp htp
    dsimp only
    let t₂ := pbtcMapTet φ t₁
    let s₁ := zhTetFinset t₁
    let s₂ := zhTetFinset t₂
    have hs₂_eq : s₂ = s₁.image φ := hTetFinset_map φ t₁
    have hSortedMapEq : ∀ (P₁ : Fin M₁.n → Prop) (P₂ : Fin M₂.n → Prop),
        (∀ v ∈ s₁, P₁ v ↔ P₂ (φ v)) →
        (List.finRange M₂.n).filter
          (fun z => @decide (z ∈ s₂ ∧ P₂ z) (Classical.propDecidable _)) =
        ((List.finRange M₁.n).filter
          (fun v => @decide (v ∈ s₁ ∧ P₁ v) (Classical.propDecidable _))).map φ := by
      intro P₁ P₂ hIff
      set L₁ := (List.finRange M₁.n).filter
        (fun v => @decide (v ∈ s₁ ∧ P₁ v) (Classical.propDecidable _)) with hL₁_def
      set L₂ := (List.finRange M₂.n).filter
        (fun z => @decide (z ∈ s₂ ∧ P₂ z) (Classical.propDecidable _)) with hL₂_def
      have hPair₁ : List.Pairwise (· < ·) L₁ := (List.pairwise_lt_finRange M₁.n).filter _
      have hPair₂ : List.Pairwise (· < ·) L₂ := (List.pairwise_lt_finRange M₂.n).filter _
      have hSub₁ : ∀ v ∈ L₁, v ∈ s₁ := by
        intro v hv
        rw [hL₁_def, List.mem_filter] at hv
        exact (hDecideTrue.mp hv.2).1
      have hPair_map : List.Pairwise (· < ·) (L₁.map φ) :=
        List.pairwise_map.mpr (hPair₁.imp_of_mem fun {x y} hx hy hlt =>
          hMono x (hSub₁ x hx) y (hSub₁ y hy) hlt)
      have hNodup₂ : L₂.Nodup := (List.nodup_finRange M₂.n).filter _
      have hNodup_map : (L₁.map φ).Nodup := hPair_map.imp ne_of_lt
      have hPerm : L₂.Perm (L₁.map φ) := by
        refine (List.perm_ext_iff_of_nodup hNodup₂ hNodup_map).mpr fun z => ?_
        constructor
        · intro hz
          rw [hL₂_def, List.mem_filter] at hz
          have hz' := hDecideTrue.mp hz.2
          have hs₂z : z ∈ s₂ := hz'.1
          rw [hs₂_eq] at hs₂z
          rcases Finset.mem_image.mp hs₂z with ⟨v, hvs₁, rfl⟩
          refine List.mem_map.mpr ⟨v, ?_, rfl⟩
          rw [hL₁_def, List.mem_filter]
          exact ⟨List.mem_finRange v, hDecideTrue.mpr ⟨hvs₁, (hIff v hvs₁).mpr hz'.2⟩⟩
        · intro hz
          rcases List.mem_map.mp hz with ⟨v, hvL₁, rfl⟩
          rw [hL₁_def, List.mem_filter] at hvL₁
          have hv' := hDecideTrue.mp hvL₁.2
          rw [hL₂_def, List.mem_filter]
          refine ⟨List.mem_finRange (φ v), hDecideTrue.mpr ⟨?_, (hIff v hv'.1).mp hv'.2⟩⟩
          rw [hs₂_eq]
          exact Finset.mem_image_of_mem φ hv'.1
      exact List.Perm.eq_of_pairwise
        (fun _ _ _ _ h1 h2 => le_antisymm (le_of_lt h1) (le_of_lt h2))
        hPair₂ hPair_map hPerm
    set A₁ := (List.finRange M₁.n).filter
      (fun v => @decide (v ∈ s₁ ∧ u₁ v < c₁) (Classical.propDecidable _)) with hA₁_def
    set Bp₁ := (List.finRange M₁.n).filter
      (fun v => @decide (v ∈ s₁ ∧ c₁ < u₁ v) (Classical.propDecidable _)) with hBp₁_def
    have hA₂_eq : (List.finRange M₂.n).filter
        (fun z => @decide (z ∈ s₂ ∧ u₂ z < c₂) (Classical.propDecidable _)) = Bp₁.map φ :=
      hSortedMapEq (fun v => c₁ < u₁ v) (fun z => u₂ z < c₂) hGt₁
    have hBp₂_eq : (List.finRange M₂.n).filter
        (fun z => @decide (z ∈ s₂ ∧ c₂ < u₂ z) (Classical.propDecidable _)) = A₁.map φ :=
      hSortedMapEq (fun v => u₁ v < c₁) (fun z => c₂ < u₂ z) hLt₁
    have hMemA₁ : ∀ a ∈ A₁, a ∈ s₁ ∧ u₁ a < c₁ := by
      intro a ha
      rw [hA₁_def, List.mem_filter] at ha
      exact hDecideTrue.mp ha.2
    have hMemBp₁ : ∀ b ∈ Bp₁, b ∈ s₁ ∧ c₁ < u₁ b := by
      intro b hb
      rw [hBp₁_def, List.mem_filter] at hb
      exact hDecideTrue.mp hb.2
    let edges₁ := kstCutEdges M₁ u₁ c₁
    let edges₂ := kstCutEdges M₂ u₂ c₂
    have hEdgeRev : ∀ (a b : Fin M₁.n) (e : Fin edges₁.length),
        a ∈ A₁ → b ∈ Bp₁ → kstFindFin edges₁ (a, b) = some e →
        edges₁[e.val]'e.isLt = (a, b) ∧ (a ∈ s₁ ∧ b ∈ s₁) ∧
        ∃ j : Fin edges₂.length,
          kstFindFin edges₂ (φ b, φ a) = some j ∧ edges₂[j.val]'j.isLt = (φ b, φ a) := by
      intro a b e ha hb he
      obtain ⟨has₁, hau⟩ := hMemA₁ a ha
      obtain ⟨hbs₁, hbu⟩ := hMemBp₁ b hb
      have he_eq : edges₁[e.val]'e.isLt = (a, b) :=
        (hFindFin_iff (hCut_nodup M₁ u₁ c₁) (a, b) e).mp he
      have hmem₂ : (φ b, φ a) ∈ edges₂ := by
        refine (hMem_cut M₂ u₂ c₂ (φ b, φ a)).mpr ⟨(hGt₁ b hbs₁).mp hbu, (hLt₁ a has₁).mp hau,
          t₂, ht₂, ?_, ?_⟩
        · change φ b ∈ s₂; rw [hs₂_eq]; exact Finset.mem_image_of_mem φ hbs₁
        · change φ a ∈ s₂; rw [hs₂_eq]; exact Finset.mem_image_of_mem φ has₁
      exact ⟨he_eq, ⟨has₁, hbs₁⟩, hFindFin_of_mem (hCut_nodup M₂ u₂ c₂) hmem₂⟩
    unfold pfgsEmitSecTris at htp
    dsimp only at htp
    rw [show (List.finRange M₁.n).filter
          (fun v => @decide (v ∈ zhTetFinset t₁ ∧ u₁ v < c₁) (Classical.propDecidable _)) = A₁ from
          hA₁_def.symm,
        show (List.finRange M₁.n).filter
          (fun v => @decide (v ∈ zhTetFinset t₁ ∧ c₁ < u₁ v) (Classical.propDecidable _)) = Bp₁ from
          hBp₁_def.symm] at htp
    rcases hA : A₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tlA⟩⟩⟩⟩ <;>
    rcases hBp : Bp₁ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
    all_goals rw [hA, hBp] at htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · 
      dsimp only at htp
      rcases he₀ : kstFindFin edges₁ (a₀, b₀) with _ | e₀ <;> rw [he₀] at htp
      · nomatch htp
      rcases he₁ : kstFindFin edges₁ (a₀, b₁) with _ | e₁ <;> rw [he₁] at htp
      · nomatch htp
      rcases he₂ : kstFindFin edges₁ (a₀, b₂) with _ | e₂ <;> rw [he₂] at htp
      · nomatch htp
      rw [List.mem_singleton] at htp
      obtain ⟨he₀_eq, hs₀, j₀, hj₀, hj₀_eq⟩ :=
        hEdgeRev a₀ b₀ e₀ (by rw [hA]; simp) (by rw [hBp]; simp) he₀
      obtain ⟨he₁_eq, hs₁, j₁, hj₁, hj₁_eq⟩ :=
        hEdgeRev a₀ b₁ e₁ (by rw [hA]; simp) (by rw [hBp]; simp) he₁
      obtain ⟨he₂_eq, hs₂_p, j₂, hj₂, hj₂_eq⟩ :=
        hEdgeRev a₀ b₂ e₂ (by rw [hA]; simp) (by rw [hBp]; simp) he₂
      subst htp
      dsimp only
      rw [he₀_eq, he₁_eq, he₂_eq]
      refine ⟨hs₀, hs₁, hs₂_p, ((j₀, j₁, j₂), decide
        (kstInvCount4 t₂.1.val t₂.2.1.val t₂.2.2.1.val t₂.2.2.2.val % 2 =
          kstInvCount4 (φ b₀).val (φ b₁).val (φ b₂).val (φ a₀).val % 2)), ?_,
        hj₀_eq, hj₁_eq, hj₂_eq⟩
      refine List.mem_flatMap.mpr ⟨t₂, ht₂, ?_⟩
      unfold pfgsEmitSecTris
      dsimp only
      rw [show (List.finRange M₂.n).filter
            (fun z => @decide (z ∈ zhTetFinset t₂ ∧ u₂ z < c₂) (Classical.propDecidable _)) =
            Bp₁.map φ from hA₂_eq,
          show (List.finRange M₂.n).filter
            (fun z => @decide (z ∈ zhTetFinset t₂ ∧ c₂ < u₂ z) (Classical.propDecidable _)) =
            A₁.map φ from hBp₂_eq,
          hA, hBp]
      dsimp only [List.map]
      rw [hj₀, hj₁, hj₂]
      exact List.mem_singleton_self _
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · 
      dsimp only at htp
      rcases hi₀₀ : kstFindFin edges₁ (a₀, b₀) with _ | i₀₀ <;> rw [hi₀₀] at htp
      · nomatch htp
      rcases hi₀₁ : kstFindFin edges₁ (a₀, b₁) with _ | i₀₁ <;> rw [hi₀₁] at htp
      · nomatch htp
      rcases hi₁₀ : kstFindFin edges₁ (a₁, b₀) with _ | i₁₀ <;> rw [hi₁₀] at htp
      · nomatch htp
      rcases hi₁₁ : kstFindFin edges₁ (a₁, b₁) with _ | i₁₁ <;> rw [hi₁₁] at htp
      · nomatch htp
      obtain ⟨hi₀₀_eq, hs₀₀, j₀₀, hj₀₀, hj₀₀_eq⟩ :=
        hEdgeRev a₀ b₀ i₀₀ (by rw [hA]; simp) (by rw [hBp]; simp) hi₀₀
      obtain ⟨hi₀₁_eq, hs₀₁, j₀₁, hj₀₁, hj₀₁_eq⟩ :=
        hEdgeRev a₀ b₁ i₀₁ (by rw [hA]; simp) (by rw [hBp]; simp) hi₀₁
      obtain ⟨hi₁₀_eq, hs₁₀, j₁₀, hj₁₀, hj₁₀_eq⟩ :=
        hEdgeRev a₁ b₀ i₁₀ (by rw [hA]; simp) (by rw [hBp]; simp) hi₁₀
      obtain ⟨hi₁₁_eq, hs₁₁, j₁₁, hj₁₁, hj₁₁_eq⟩ :=
        hEdgeRev a₁ b₁ i₁₁ (by rw [hA]; simp) (by rw [hBp]; simp) hi₁₁
      let posPar₂ := decide
        (kstInvCount4 t₂.1.val t₂.2.1.val t₂.2.2.1.val t₂.2.2.2.val % 2 =
          kstInvCount4 (φ b₀).val (φ b₁).val (φ a₀).val (φ a₁).val % 2)
      have hEmit₂ : pfgsEmitSecTris M₂ u₂ c₂ t₂ =
          [((j₀₀, j₀₁, j₁₁), !posPar₂), ((j₀₀, j₁₀, j₁₁), posPar₂)] := by
        unfold pfgsEmitSecTris
        dsimp only
        rw [show (List.finRange M₂.n).filter
              (fun z => @decide (z ∈ zhTetFinset t₂ ∧ u₂ z < c₂) (Classical.propDecidable _)) =
              Bp₁.map φ from hA₂_eq,
            show (List.finRange M₂.n).filter
              (fun z => @decide (z ∈ zhTetFinset t₂ ∧ c₂ < u₂ z) (Classical.propDecidable _)) =
              A₁.map φ from hBp₂_eq,
            hA, hBp]
        dsimp only [List.map]
        rw [hj₀₀, hj₁₀, hj₀₁, hj₁₁]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htp
      rcases htp with htp_eq | htp_eq
      · 
        subst htp_eq
        dsimp only
        rw [hi₀₀_eq, hi₁₀_eq, hi₁₁_eq]
        exact ⟨hs₀₀, hs₁₀, hs₁₁, ((j₀₀, j₁₀, j₁₁), posPar₂),
          List.mem_flatMap.mpr ⟨t₂, ht₂, by rw [hEmit₂]; simp⟩,
          hj₀₀_eq, hj₁₀_eq, hj₁₁_eq⟩
      · 
        subst htp_eq
        dsimp only
        rw [hi₀₀_eq, hi₀₁_eq, hi₁₁_eq]
        exact ⟨hs₀₀, hs₀₁, hs₁₁, ((j₀₀, j₀₁, j₁₁), !posPar₂),
          List.mem_flatMap.mpr ⟨t₂, ht₂, by rw [hEmit₂]; simp⟩,
          hj₀₀_eq, hj₀₁_eq, hj₁₁_eq⟩
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · 
      dsimp only at htp
      rcases he₀ : kstFindFin edges₁ (a₀, b₀) with _ | e₀ <;> rw [he₀] at htp
      · nomatch htp
      rcases he₁ : kstFindFin edges₁ (a₁, b₀) with _ | e₁ <;> rw [he₁] at htp
      · nomatch htp
      rcases he₂ : kstFindFin edges₁ (a₂, b₀) with _ | e₂ <;> rw [he₂] at htp
      · nomatch htp
      rw [List.mem_singleton] at htp
      obtain ⟨he₀_eq, hs₀, j₀, hj₀, hj₀_eq⟩ :=
        hEdgeRev a₀ b₀ e₀ (by rw [hA]; simp) (by rw [hBp]; simp) he₀
      obtain ⟨he₁_eq, hs₁, j₁, hj₁, hj₁_eq⟩ :=
        hEdgeRev a₁ b₀ e₁ (by rw [hA]; simp) (by rw [hBp]; simp) he₁
      obtain ⟨he₂_eq, hs₂_p, j₂, hj₂, hj₂_eq⟩ :=
        hEdgeRev a₂ b₀ e₂ (by rw [hA]; simp) (by rw [hBp]; simp) he₂
      subst htp
      dsimp only
      rw [he₀_eq, he₁_eq, he₂_eq]
      refine ⟨hs₀, hs₁, hs₂_p, ((j₀, j₁, j₂), decide
        (kstInvCount4 t₂.1.val t₂.2.1.val t₂.2.2.1.val t₂.2.2.2.val % 2 =
          kstInvCount4 (φ b₀).val (φ a₀).val (φ a₁).val (φ a₂).val % 2)), ?_,
        hj₀_eq, hj₁_eq, hj₂_eq⟩
      refine List.mem_flatMap.mpr ⟨t₂, ht₂, ?_⟩
      unfold pfgsEmitSecTris
      dsimp only
      rw [show (List.finRange M₂.n).filter
            (fun z => @decide (z ∈ zhTetFinset t₂ ∧ u₂ z < c₂) (Classical.propDecidable _)) =
            Bp₁.map φ from hA₂_eq,
          show (List.finRange M₂.n).filter
            (fun z => @decide (z ∈ zhTetFinset t₂ ∧ c₂ < u₂ z) (Classical.propDecidable _)) =
            A₁.map φ from hBp₂_eq,
          hA, hBp]
      dsimp only [List.map]
      rw [hj₀, hj₁, hj₂]
      exact List.mem_singleton_self _
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp
    · nomatch htp

  
  
  
  intro K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos hValid
  rcases hValid with
    ⟨hFC1_f, hFC1_raw, hc_in_gb, hc_in_out, hc_out_bg, huv_in, huv_out,
     hNoCross_in_out, _, _, _, _, hCut_ing, hCut_inb, _hCut_outb, hCut_outg,
     ⟨hCut_raw, hN_raw, hπ_raw_single⟩, _⟩

  let N_tot : ℕ := pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let V_in : ℕ := (kstOrigVerts K_f (-u_f) (-c_in_g)).length
  let E_in : ℕ := (kstCutEdges K_f u_f c_in_b).length
  let E_out : ℕ := (kstCutEdges K_f u_f c_out_b).length
  let inOrigIn := pfgsInOrigIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let inGuardIn := pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let inGuardOut := pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let inOrigOut := pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let π₁_f := pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos

  
  
  
  have hC1 : ∃ f_in : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n → Fin N_tot,
      Function.Injective f_in ∧
      (∀ z : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n,
        pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_in z)) ∧
      (∀ z : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n,
        π₁_f (Pi.single (f_in z) 1) = kstIotaCarr K_f (-u_f) (-c_in_g) (Pi.single z 1)) ∧
      (∀ z : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n,
        pecsLinEval u_f (π₁_f (Pi.single (f_in z) 1)) ≤ c_in_g) ∧
      (∀ tp ∈ pfgsSecTris K_f u_f c_in_b,
        ∃ t_in ∈ (kstCutMan K_f (-u_f) (-c_in_g)).tets,
          {inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} ⊆
            zhTetFinset (pbtcMapTet f_in t_in)) := by
    let cutRin := kstCutEdges K_f (-u_f) (-c_in_g)
    let origRin := kstOrigVerts K_f (-u_f) (-c_in_g)
    let cutInb := kstCutEdges K_f u_f c_in_b
    have hu_in_lt : ∀ v : Fin K_f.n, u_f v < c_in_b ↔ -c_in_g < (-u_f) v := by
      intro v
      simp only [Pi.neg_apply]
      rcases huv_in v with hv | hv
      · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
    have hu_in_gt : ∀ v : Fin K_f.n, c_in_b < u_f v ↔ (-u_f) v < -c_in_g := by
      intro v
      simp only [Pi.neg_apply]
      rcases huv_in v with hv | hv
      · exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
      · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    have hRev_mem : ∀ ba ∈ cutRin, (ba.2, ba.1) ∈ cutInb := by
      intro ba hba
      rcases (hMem_cut K_f (-u_f) (-c_in_g) ba).mp hba with ⟨h1, h2, t, ht, hb_t, ha_t⟩
      exact (hMem_cut K_f u_f c_in_b (ba.2, ba.1)).mpr
        ⟨(hu_in_lt ba.2).mpr h2, (hu_in_gt ba.1).mpr h1, t, ht, ha_t, hb_t⟩
    have hf_in_ex : ∀ z : Fin (kstNumVerts K_f (-u_f) (-c_in_g)),
        ∃ y : Fin N_tot,
          pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some y := by
      intro z
      unfold pfgsMapRinVert
      dsimp only
      split_ifs with hz
      · obtain ⟨e, he, _⟩ := hFindFin_of_mem (hCut_nodup K_f u_f c_in_b)
          (hRev_mem (cutRin[z.val]'hz) (List.getElem_mem hz))
        exact ⟨inGuardIn e, by rw [he]; rfl⟩
      · exact ⟨_, rfl⟩
    let f_in : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n → Fin N_tot :=
      fun z => Classical.choose (hf_in_ex z)
    have hf_in_some : ∀ z : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n,
        pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_in z) :=
      fun z => Classical.choose_spec (hf_in_ex z)
    have hf_in_cut : ∀ (z : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n) (hz : z.val < cutRin.length),
        ∃ e : Fin E_in,
          f_in z = inGuardIn e ∧
          cutInb[e.val]'e.isLt = ((cutRin[z.val]'hz).2, (cutRin[z.val]'hz).1) := by
      intro z hz
      have hs := hf_in_some z
      unfold pfgsMapRinVert at hs
      simp only [show z.val < (kstCutEdges K_f (-u_f) (-c_in_g)).length from hz, ↓reduceDIte] at hs
      rcases hfind : kstFindFin cutInb ((cutRin[z.val]'hz).2, (cutRin[z.val]'hz).1) with _ | e
      · change Option.map _ (kstFindFin cutInb ((cutRin[z.val]'hz).2, (cutRin[z.val]'hz).1)) = _ at hs
        rw [hfind] at hs
        nomatch hs
      · change Option.map _ (kstFindFin cutInb ((cutRin[z.val]'hz).2, (cutRin[z.val]'hz).1)) = _ at hs
        rw [hfind, Option.map_some, Option.some.injEq] at hs
        exact ⟨e, hs.symm, (hFindFin_iff (hCut_nodup K_f u_f c_in_b) _ e).mp hfind⟩
    have hf_in_orig : ∀ (z : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n)
        (hz : ¬ z.val < cutRin.length),
        f_in z = inOrigIn ⟨z.val - cutRin.length, by
          have hge : cutRin.length ≤ z.val := Nat.le_of_not_lt hz
          have hlt : z.val < cutRin.length + origRin.length := z.isLt
          exact Nat.sub_lt_left_of_lt_add hge hlt⟩ := by
      intro z hz
      have hs := hf_in_some z
      unfold pfgsMapRinVert at hs
      simp only [show ¬ z.val < (kstCutEdges K_f (-u_f) (-c_in_g)).length from hz,
        ↓reduceDIte, Option.some.injEq] at hs
      exact hs.symm
    have hInj_fin : Function.Injective f_in := by
      intro z₁ z₂ hEq
      by_cases hz₁ : z₁.val < cutRin.length <;> by_cases hz₂ : z₂.val < cutRin.length
      · obtain ⟨e₁, he₁, hcut₁⟩ := hf_in_cut z₁ hz₁
        obtain ⟨e₂, he₂, hcut₂⟩ := hf_in_cut z₂ hz₂
        have hval : (inGuardIn e₁).val = (inGuardIn e₂).val :=
          congrArg Fin.val (he₁.symm.trans (hEq.trans he₂))
        dsimp only [inGuardIn, pfgsInGuardIn] at hval
        have he_eq : e₁ = e₂ := Fin.ext (by omega)
        subst he_eq
        have hpair : ((cutRin[z₁.val]'hz₁).2, (cutRin[z₁.val]'hz₁).1) =
            ((cutRin[z₂.val]'hz₂).2, (cutRin[z₂.val]'hz₂).1) := hcut₁.symm.trans hcut₂
        have hba : cutRin[z₁.val]'hz₁ = cutRin[z₂.val]'hz₂ :=
          Prod.ext (Prod.mk.inj hpair).2 (Prod.mk.inj hpair).1
        exact Fin.ext (((hCut_nodup K_f (-u_f) (-c_in_g)).getElem_inj_iff).mp hba)
      · obtain ⟨e₁, he₁, _⟩ := hf_in_cut z₁ hz₁
        have ho₂ := hf_in_orig z₂ hz₂
        have hval : (f_in z₁).val = (f_in z₂).val := congrArg Fin.val hEq
        rw [he₁, ho₂] at hval
        have hz₂_ge : cutRin.length ≤ z₂.val := Nat.le_of_not_lt hz₂
        have hz₂_lt : z₂.val < cutRin.length + origRin.length := z₂.isLt
        change origRin.length + e₁.val = z₂.val - cutRin.length at hval
        omega
      · have ho₁ := hf_in_orig z₁ hz₁
        obtain ⟨e₂, he₂, _⟩ := hf_in_cut z₂ hz₂
        have hval : (f_in z₁).val = (f_in z₂).val := congrArg Fin.val hEq
        rw [ho₁, he₂] at hval
        have hz₁_ge : cutRin.length ≤ z₁.val := Nat.le_of_not_lt hz₁
        have hz₁_lt : z₁.val < cutRin.length + origRin.length := z₁.isLt
        change z₁.val - cutRin.length = origRin.length + e₂.val at hval
        omega
      · have ho₁ := hf_in_orig z₁ hz₁
        have ho₂ := hf_in_orig z₂ hz₂
        have hval : (f_in z₁).val = (f_in z₂).val := congrArg Fin.val hEq
        rw [ho₁, ho₂] at hval
        have hz₁_ge : cutRin.length ≤ z₁.val := Nat.le_of_not_lt hz₁
        have hz₂_ge : cutRin.length ≤ z₂.val := Nat.le_of_not_lt hz₂
        change z₁.val - cutRin.length = z₂.val - cutRin.length at hval
        exact Fin.ext (by omega)
    have hCarr_and_Bound : ∀ z : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n,
        π₁_f (Pi.single (f_in z) 1) = kstIotaCarr K_f (-u_f) (-c_in_g) (Pi.single z 1) ∧
        pecsLinEval u_f (π₁_f (Pi.single (f_in z) 1)) ≤ c_in_g := by
      intro z
      have hL : π₁_f (Pi.single (f_in z) 1) =
          pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos (f_in z) := by
        change (Fintype.linearCombination ℝ _) (Pi.single (f_in z) 1) = _
        rw [Fintype.linearCombination_apply_single, one_smul]
      have hR : kstIotaCarr K_f (-u_f) (-c_in_g) (Pi.single z 1) =
          kstVertCarrier K_f (-u_f) (-c_in_g) z :=
        hKstIota_single K_f (-u_f) (-c_in_g) z
      by_cases hz : z.val < cutRin.length
      · obtain ⟨e, he, hcut⟩ := hf_in_cut z hz
        have h1 : ¬ (f_in z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
          rw [he]; dsimp only [inGuardIn, pfgsInGuardIn]; omega
        have h2 : (f_in z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
            (kstCutEdges K_f u_f c_in_b).length := by
          rw [he]; have := e.isLt; dsimp only [inGuardIn, pfgsInGuardIn, E_in] at this ⊢; omega
        have hCarrL : pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g
            π_raw π_pos (f_in z) =
            pfgsEdgeCutVec u_f c_in_g ((cutRin[z.val]'hz).2, (cutRin[z.val]'hz).1) := by
          unfold pfgsVertCarr
          simp only [h1, h2, ↓reduceDIte]
          rw [← hcut]
          congr 1
          exact hList_get_eq rfl _ e.isLt (by rw [he]; dsimp [inGuardIn, pfgsInGuardIn]; omega)
        have hCarrR : kstVertCarrier K_f (-u_f) (-c_in_g) z =
            pfgsEdgeCutVec u_f c_in_g ((cutRin[z.val]'hz).2, (cutRin[z.val]'hz).1) := by
          unfold kstVertCarrier
          simp only [show z.val < (kstCutEdges K_f (-u_f) (-c_in_g)).length from hz,
            ↓reduceDIte, Pi.neg_apply]
          exact hNegEdgeCutVec u_f c_in_g (cutRin[z.val]'hz).2 (cutRin[z.val]'hz).1
        refine ⟨by rw [hL, hR, hCarrL, hCarrR], ?_⟩
        rw [hL, hCarrL]
        rcases (hMem_cut K_f (-u_f) (-c_in_g) (cutRin[z.val]'hz)).mp (List.getElem_mem hz) with
          ⟨hba1, hba2, _⟩
        simp only [Pi.neg_apply] at hba1 hba2
        rw [hEval_edgeCutVec u_f c_in_g _ (by dsimp; linarith)]
      · have ho := hf_in_orig z hz
        have hsub_lt : z.val - cutRin.length < origRin.length :=
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hz) z.isLt
        have h1 : (f_in z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
          rw [ho]
          exact hsub_lt
        have hCarrL : pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g
            π_raw π_pos (f_in z) =
            Pi.single (origRin[z.val - cutRin.length]'hsub_lt) (1 : ℝ) := by
          unfold pfgsVertCarr
          simp only [h1, ↓reduceDIte]
          congr 1
          exact hList_get_eq rfl _ hsub_lt (by rw [ho]; rfl)
        have hCarrR : kstVertCarrier K_f (-u_f) (-c_in_g) z =
            Pi.single (origRin[z.val - cutRin.length]'hsub_lt) (1 : ℝ) := by
          unfold kstVertCarrier
          simp only [show ¬ z.val < (kstCutEdges K_f (-u_f) (-c_in_g)).length from hz, ↓reduceDIte]
          rfl
        refine ⟨by rw [hL, hR, hCarrL, hCarrR], ?_⟩
        rw [hL, hCarrL, hEval_single]
        have hv_mem : origRin[z.val - cutRin.length]'hsub_lt ∈ origRin :=
          List.getElem_mem hsub_lt
        have hv_lt := (hMem_orig K_f (-u_f) (-c_in_g) _).mp hv_mem
        simp only [Pi.neg_apply] at hv_lt
        linarith
    have hGuard_sub : ∀ tp ∈ pfgsSecTris K_f u_f c_in_b,
        ∃ t_in ∈ (kstCutMan K_f (-u_f) (-c_in_g)).tets,
          {inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} ⊆
            zhTetFinset (pbtcMapTet f_in t_in) := by
      intro tp htp
      obtain ⟨t, ht, htp_emit⟩ := List.mem_flatMap.mp htp
      have hMapId : pbtcMapTet (id : Fin K_f.n → Fin K_f.n) t = t := by
        cases t; rfl
      obtain ⟨_, _, _, tp', htp', hj₀, hj₁, hj₂⟩ :=
        hDualEmitSecTris K_f K_f u_f c_in_b (-u_f) (-c_in_g) t id
          (by rw [hMapId]; exact ht)
          (fun _ _ _ _ hlt => hlt)
          (fun v _ => hu_in_lt v)
          (fun v _ => hu_in_gt v)
          tp htp_emit
      obtain ⟨_, t_in, ht_in, hsub_in⟩ :=
        hSecTriToBdryAndTet K_f (-u_f) (-c_in_g) hCut_ing tp' htp'
      let z₀ : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n :=
        ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩
      let z₁ : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n :=
        ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩
      let z₂ : Fin (kstCutMan K_f (-u_f) (-c_in_g)).n :=
        ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩
      have hf_zk : ∀ (j : Fin cutRin.length) (e : Fin E_in),
          cutRin[j.val]'j.isLt =
            ((cutInb[e.val]'e.isLt).2, (cutInb[e.val]'e.isLt).1) →
          f_in ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = inGuardIn e := by
        intro j e hje
        obtain ⟨e', he', hcut'⟩ :=
          hf_in_cut ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ j.isLt
        have hpair : cutInb[e'.val]'e'.isLt = cutInb[e.val]'e.isLt := by
          change cutInb[e'.val]'e'.isLt =
            ((cutRin[j.val]'j.isLt).2, (cutRin[j.val]'j.isLt).1) at hcut'
          rw [hcut', hje]
        have he_eq : e' = e :=
          Fin.ext (((hCut_nodup K_f u_f c_in_b).getElem_inj_iff).mp hpair)
        rw [he', he_eq]
      refine ⟨t_in, ht_in, ?_⟩
      rw [hTetFinset_map]
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · rw [← hf_zk tp'.1.1 tp.1.1 hj₀]
        exact Finset.mem_image_of_mem f_in (hsub_in (by simp))
      · rw [← hf_zk tp'.1.2.1 tp.1.2.1 hj₁]
        exact Finset.mem_image_of_mem f_in (hsub_in (by simp))
      · rw [← hf_zk tp'.1.2.2 tp.1.2.2 hj₂]
        exact Finset.mem_image_of_mem f_in (hsub_in (by simp))
    exact ⟨f_in, hInj_fin, hf_in_some, fun z => (hCarr_and_Bound z).1,
      fun z => (hCarr_and_Bound z).2, hGuard_sub⟩

  
  
  
  have hC2 : ∃ f_out : Fin (kstCutMan K_f u_f c_out_g).n → Fin N_tot,
      Function.Injective f_out ∧
      (∀ z : Fin (kstCutMan K_f u_f c_out_g).n,
        pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_out z)) ∧
      (∀ z : Fin (kstCutMan K_f u_f c_out_g).n,
        π₁_f (Pi.single (f_out z) 1) = kstIotaCarr K_f u_f c_out_g (Pi.single z 1)) ∧
      (∀ z : Fin (kstCutMan K_f u_f c_out_g).n,
        c_out_g ≤ pecsLinEval u_f (π₁_f (Pi.single (f_out z) 1))) ∧
      (∀ tp ∈ pfgsSecTris K_f u_f c_out_b,
        ∃ t_out ∈ (kstCutMan K_f u_f c_out_g).tets,
          {inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} ⊆
            zhTetFinset (pbtcMapTet f_out t_out)) := by
    let cutRout := kstCutEdges K_f u_f c_out_g
    let origRout := kstOrigVerts K_f u_f c_out_g
    let cutOutb := kstCutEdges K_f u_f c_out_b
    have hu_out_lt : ∀ v : Fin K_f.n, u_f v < c_out_g ↔ u_f v < c_out_b := by
      intro v
      rcases huv_out v with hv | hv
      · exact ⟨fun _ => hv, fun _ => by linarith⟩
      · exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
    have hu_out_gt : ∀ v : Fin K_f.n, c_out_g < u_f v ↔ c_out_b < u_f v := by
      intro v
      rcases huv_out v with hv | hv
      · exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
      · exact ⟨fun _ => by linarith, fun _ => hv⟩
    have hEdges_out : cutRout = cutOutb := by
      change kstCutEdges K_f u_f c_out_g = kstCutEdges K_f u_f c_out_b
      unfold kstCutEdges
      refine List.filter_congr fun ab _ => decide_eq_decide.mpr ?_
      rw [hu_out_lt ab.1, hu_out_gt ab.2]
    have hLen_out : cutRout.length = cutOutb.length := congrArg List.length hEdges_out
    let f_out : Fin (kstCutMan K_f u_f c_out_g).n → Fin N_tot := fun z =>
      if hz : z.val < cutRout.length then
        inGuardOut ⟨z.val, Nat.lt_of_lt_of_eq hz hLen_out⟩
      else
        inOrigOut ⟨z.val - cutRout.length, by
          have hge : cutRout.length ≤ z.val := Nat.le_of_not_lt hz
          have hlt : z.val < cutRout.length + origRout.length := z.isLt
          exact Nat.sub_lt_left_of_lt_add hge hlt⟩
    have hf_out_val : ∀ z : Fin (kstCutMan K_f u_f c_out_g).n,
        (f_out z).val = V_in + E_in + N_pos.n + z.val := by
      intro z
      dsimp only [f_out]
      split_ifs with hz
      · rfl
      · have hge : cutRout.length ≤ z.val := Nat.le_of_not_lt hz
        dsimp only [inOrigOut, pfgsInOrigOut]
        change V_in + E_in + N_pos.n + cutOutb.length + (z.val - cutRout.length) = _
        omega
    have hInj_fout : Function.Injective f_out := by
      intro z₁ z₂ hEq
      have hv : (f_out z₁).val = (f_out z₂).val := congrArg Fin.val hEq
      rw [hf_out_val, hf_out_val] at hv
      exact Fin.ext (by omega)
    have hf_out_some : ∀ z : Fin (kstCutMan K_f u_f c_out_g).n,
        pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_out z) := by
      intro z
      unfold pfgsMapRoutVert
      dsimp only [f_out]
      split_ifs with hz
      · have hz_b : z.val < cutOutb.length := Nat.lt_of_lt_of_eq hz hLen_out
        have hfind : kstFindFin cutOutb (cutRout[z.val]'hz) = some ⟨z.val, hz_b⟩ :=
          (hFindFin_iff (hCut_nodup K_f u_f c_out_b) _ ⟨z.val, hz_b⟩).mpr
            (hList_get_eq hEdges_out.symm hz_b hz rfl)
        change (kstFindFin cutOutb (cutRout[z.val]'hz)).map inGuardOut = _
        rw [hfind]
        rfl
      · rfl
    have hCarr_and_Bound_out : ∀ z : Fin (kstCutMan K_f u_f c_out_g).n,
        π₁_f (Pi.single (f_out z) 1) = kstIotaCarr K_f u_f c_out_g (Pi.single z 1) ∧
        c_out_g ≤ pecsLinEval u_f (π₁_f (Pi.single (f_out z) 1)) := by
      intro z
      have hL : π₁_f (Pi.single (f_out z) 1) =
          pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos (f_out z) := by
        change (Fintype.linearCombination ℝ _) (Pi.single (f_out z) 1) = _
        rw [Fintype.linearCombination_apply_single, one_smul]
      have hR : kstIotaCarr K_f u_f c_out_g (Pi.single z 1) =
          kstVertCarrier K_f u_f c_out_g z :=
        hKstIota_single K_f u_f c_out_g z
      have hv_z := hf_out_val z
      have h1 : ¬ (f_out z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
        change ¬ (f_out z).val < V_in; omega
      have h2 : ¬ (f_out z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
          (kstCutEdges K_f u_f c_in_b).length := by
        change ¬ (f_out z).val < V_in + E_in; omega
      have h3 : ¬ (f_out z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
          (kstCutEdges K_f u_f c_in_b).length + N_pos.n := by
        change ¬ (f_out z).val < V_in + E_in + N_pos.n; omega
      by_cases hz : z.val < cutRout.length
      · have h4 : (f_out z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
            (kstCutEdges K_f u_f c_in_b).length + N_pos.n +
            (kstCutEdges K_f u_f c_out_b).length := by
          change (f_out z).val < V_in + E_in + N_pos.n + cutOutb.length; omega
        have hCarrL : pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g
            π_raw π_pos (f_out z) = pfgsEdgeCutVec u_f c_out_g (cutRout[z.val]'hz) := by
          unfold pfgsVertCarr
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          congr 1
          exact hList_get_eq hEdges_out.symm _ hz
            (by change (f_out z).val - (V_in + E_in + N_pos.n) = z.val; omega)
        have hCarrR : kstVertCarrier K_f u_f c_out_g z =
            pfgsEdgeCutVec u_f c_out_g (cutRout[z.val]'hz) := by
          unfold kstVertCarrier pfgsEdgeCutVec
          simp only [show z.val < (kstCutEdges K_f u_f c_out_g).length from hz, ↓reduceDIte]
          rfl
        refine ⟨by rw [hL, hR, hCarrL, hCarrR], ?_⟩
        rw [hL, hCarrL]
        rcases (hMem_cut K_f u_f c_out_g (cutRout[z.val]'hz)).mp (List.getElem_mem hz) with
          ⟨hab1, hab2, _⟩
        rw [hEval_edgeCutVec u_f c_out_g _ (by linarith)]
      · have hge : cutRout.length ≤ z.val := Nat.le_of_not_lt hz
        have h4 : ¬ (f_out z).val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
            (kstCutEdges K_f u_f c_in_b).length + N_pos.n +
            (kstCutEdges K_f u_f c_out_b).length := by
          change ¬ (f_out z).val < V_in + E_in + N_pos.n + cutOutb.length; omega
        have hsub_lt : z.val - cutRout.length < origRout.length :=
          Nat.sub_lt_left_of_lt_add hge z.isLt
        have hCarrL : pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g
            π_raw π_pos (f_out z) =
            Pi.single (origRout[z.val - cutRout.length]'hsub_lt) (1 : ℝ) := by
          unfold pfgsVertCarr
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          congr 1
          exact hList_get_eq rfl _ hsub_lt
            (by change (f_out z).val - (V_in + E_in + N_pos.n + cutOutb.length) =
              z.val - cutRout.length; omega)
        have hCarrR : kstVertCarrier K_f u_f c_out_g z =
            Pi.single (origRout[z.val - cutRout.length]'hsub_lt) (1 : ℝ) := by
          unfold kstVertCarrier
          simp only [show ¬ z.val < (kstCutEdges K_f u_f c_out_g).length from hz, ↓reduceDIte]
          rfl
        refine ⟨by rw [hL, hR, hCarrL, hCarrR], ?_⟩
        rw [hL, hCarrL, hEval_single]
        exact le_of_lt ((hMem_orig K_f u_f c_out_g _).mp (List.getElem_mem hsub_lt))
    have hGuard_out_sub : ∀ tp ∈ pfgsSecTris K_f u_f c_out_b,
        ∃ t_out ∈ (kstCutMan K_f u_f c_out_g).tets,
          {inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} ⊆
            zhTetFinset (pbtcMapTet f_out t_out) := by
      intro tp htp
      obtain ⟨t, ht, htp_emit⟩ := List.mem_flatMap.mp htp
      have hSameVal : ∃ tp' ∈ pfgsSecTris K_f u_f c_out_g,
          tp'.1.1.val = tp.1.1.val ∧
          tp'.1.2.1.val = tp.1.2.1.val ∧
          tp'.1.2.2.val = tp.1.2.2.val := by
        set A_b := (List.finRange K_f.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ u_f v < c_out_b) (Classical.propDecidable _))
          with hAb_def
        set Bp_b := (List.finRange K_f.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ c_out_b < u_f v) (Classical.propDecidable _))
          with hBpb_def
        have hAg_eq : (List.finRange K_f.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ u_f v < c_out_g) (Classical.propDecidable _)) =
            A_b := by
          rw [hAb_def]
          refine List.filter_congr fun v _ => decide_eq_decide.mpr ?_
          rw [hu_out_lt v]
        have hBpg_eq : (List.finRange K_f.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c_out_g < u_f v) (Classical.propDecidable _)) =
            Bp_b := by
          rw [hBpb_def]
          refine List.filter_congr fun v _ => decide_eq_decide.mpr ?_
          rw [hu_out_gt v]
        have hFindSame : ∀ (ab : Fin K_f.n × Fin K_f.n) (e : Fin cutOutb.length),
            kstFindFin cutOutb ab = some e →
            kstFindFin cutRout ab = some ⟨e.val, hLen_out.symm ▸ e.isLt⟩ := by
          intro ab e he
          have hab : cutOutb[e.val]'e.isLt = ab :=
            (hFindFin_iff (hCut_nodup K_f u_f c_out_b) ab e).mp he
          exact (hFindFin_iff (hCut_nodup K_f u_f c_out_g) ab ⟨e.val, hLen_out.symm ▸ e.isLt⟩).mpr
            ((hList_get_eq hEdges_out (hLen_out.symm ▸ e.isLt) e.isLt rfl).trans hab)
        unfold pfgsEmitSecTris at htp_emit
        dsimp only at htp_emit
        rw [← hAb_def, ← hBpb_def] at htp_emit
        rcases hA : A_b with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tlA⟩⟩⟩⟩ <;>
        rcases hBp : Bp_b with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
        all_goals rw [hA, hBp] at htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · 
          dsimp only at htp_emit
          rcases he₀ : kstFindFin cutOutb (a₀, b₀) with _ | e₀ <;> rw [he₀] at htp_emit
          · nomatch htp_emit
          rcases he₁ : kstFindFin cutOutb (a₀, b₁) with _ | e₁ <;> rw [he₁] at htp_emit
          · nomatch htp_emit
          rcases he₂ : kstFindFin cutOutb (a₀, b₂) with _ | e₂ <;> rw [he₂] at htp_emit
          · nomatch htp_emit
          rw [List.mem_singleton] at htp_emit
          subst htp_emit
          refine ⟨((⟨e₀.val, hLen_out.symm ▸ e₀.isLt⟩,
                    ⟨e₁.val, hLen_out.symm ▸ e₁.isLt⟩,
                    ⟨e₂.val, hLen_out.symm ▸ e₂.isLt⟩),
                    decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                      kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)),
            List.mem_flatMap.mpr ⟨t, ht, ?_⟩, rfl, rfl, rfl⟩
          unfold pfgsEmitSecTris
          dsimp only
          rw [hAg_eq, hBpg_eq, hA, hBp]
          dsimp only
          rw [hFindSame _ _ he₀, hFindSame _ _ he₁, hFindSame _ _ he₂]
          exact List.mem_singleton_self _
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · 
          dsimp only at htp_emit
          rcases hi₀₀ : kstFindFin cutOutb (a₀, b₀) with _ | i₀₀ <;> rw [hi₀₀] at htp_emit
          · nomatch htp_emit
          rcases hi₀₁ : kstFindFin cutOutb (a₀, b₁) with _ | i₀₁ <;> rw [hi₀₁] at htp_emit
          · nomatch htp_emit
          rcases hi₁₀ : kstFindFin cutOutb (a₁, b₀) with _ | i₁₀ <;> rw [hi₁₀] at htp_emit
          · nomatch htp_emit
          rcases hi₁₁ : kstFindFin cutOutb (a₁, b₁) with _ | i₁₁ <;> rw [hi₁₁] at htp_emit
          · nomatch htp_emit
          let posPar := decide
            (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
              kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
          have hEmit_g : pfgsEmitSecTris K_f u_f c_out_g t =
              [((⟨i₀₀.val, hLen_out.symm ▸ i₀₀.isLt⟩,
                 ⟨i₁₀.val, hLen_out.symm ▸ i₁₀.isLt⟩,
                 ⟨i₁₁.val, hLen_out.symm ▸ i₁₁.isLt⟩), !posPar),
               ((⟨i₀₀.val, hLen_out.symm ▸ i₀₀.isLt⟩,
                 ⟨i₀₁.val, hLen_out.symm ▸ i₀₁.isLt⟩,
                 ⟨i₁₁.val, hLen_out.symm ▸ i₁₁.isLt⟩), posPar)] := by
            unfold pfgsEmitSecTris
            dsimp only
            rw [hAg_eq, hBpg_eq, hA, hBp]
            dsimp only
            rw [hFindSame _ _ hi₀₀, hFindSame _ _ hi₀₁,
                hFindSame _ _ hi₁₀, hFindSame _ _ hi₁₁]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at htp_emit
          rcases htp_emit with htp_eq | htp_eq
          · subst htp_eq
            exact ⟨((⟨i₀₀.val, hLen_out.symm ▸ i₀₀.isLt⟩,
                     ⟨i₁₀.val, hLen_out.symm ▸ i₁₀.isLt⟩,
                     ⟨i₁₁.val, hLen_out.symm ▸ i₁₁.isLt⟩), !posPar),
              List.mem_flatMap.mpr ⟨t, ht, by rw [hEmit_g]; simp⟩, rfl, rfl, rfl⟩
          · subst htp_eq
            exact ⟨((⟨i₀₀.val, hLen_out.symm ▸ i₀₀.isLt⟩,
                     ⟨i₀₁.val, hLen_out.symm ▸ i₀₁.isLt⟩,
                     ⟨i₁₁.val, hLen_out.symm ▸ i₁₁.isLt⟩), posPar),
              List.mem_flatMap.mpr ⟨t, ht, by rw [hEmit_g]; simp⟩, rfl, rfl, rfl⟩
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · 
          dsimp only at htp_emit
          rcases he₀ : kstFindFin cutOutb (a₀, b₀) with _ | e₀ <;> rw [he₀] at htp_emit
          · nomatch htp_emit
          rcases he₁ : kstFindFin cutOutb (a₁, b₀) with _ | e₁ <;> rw [he₁] at htp_emit
          · nomatch htp_emit
          rcases he₂ : kstFindFin cutOutb (a₂, b₀) with _ | e₂ <;> rw [he₂] at htp_emit
          · nomatch htp_emit
          rw [List.mem_singleton] at htp_emit
          subst htp_emit
          refine ⟨((⟨e₀.val, hLen_out.symm ▸ e₀.isLt⟩,
                    ⟨e₁.val, hLen_out.symm ▸ e₁.isLt⟩,
                    ⟨e₂.val, hLen_out.symm ▸ e₂.isLt⟩),
                    decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                      kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)),
            List.mem_flatMap.mpr ⟨t, ht, ?_⟩, rfl, rfl, rfl⟩
          unfold pfgsEmitSecTris
          dsimp only
          rw [hAg_eq, hBpg_eq, hA, hBp]
          dsimp only
          rw [hFindSame _ _ he₀, hFindSame _ _ he₁, hFindSame _ _ he₂]
          exact List.mem_singleton_self _
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
        · nomatch htp_emit
      obtain ⟨tp', htp', hv₀, hv₁, hv₂⟩ := hSameVal
      obtain ⟨_, t_out, ht_out, hsub_out⟩ :=
        hSecTriToBdryAndTet K_f u_f c_out_g hCut_outg tp' htp'
      let z₀ : Fin (kstCutMan K_f u_f c_out_g).n :=
        ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩
      let z₁ : Fin (kstCutMan K_f u_f c_out_g).n :=
        ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩
      let z₂ : Fin (kstCutMan K_f u_f c_out_g).n :=
        ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩
      have hf_zk : ∀ (z : Fin (kstCutMan K_f u_f c_out_g).n) (e : Fin E_out),
          z.val = e.val → f_out z = inGuardOut e := by
        intro z e hze
        exact Fin.ext (by rw [hf_out_val, hze]; rfl)
      refine ⟨t_out, ht_out, ?_⟩
      rw [hTetFinset_map]
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · rw [← hf_zk z₀ tp.1.1 hv₀]
        exact Finset.mem_image_of_mem f_out (hsub_out (Finset.mem_insert_self _ _))
      · rw [← hf_zk z₁ tp.1.2.1 hv₁]
        exact Finset.mem_image_of_mem f_out
          (hsub_out (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · rw [← hf_zk z₂ tp.1.2.2 hv₂]
        exact Finset.mem_image_of_mem f_out
          (hsub_out (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    exact ⟨f_out, hInj_fout, hf_out_some, fun z => (hCarr_and_Bound_out z).1,
      fun z => (hCarr_and_Bound_out z).2, hGuard_out_sub⟩

  
  
  
  let M_inb := kstCutMan K_f u_f c_in_b
  let π_inb := kstIotaCarr K_f u_f c_in_b
  let u_inb : Fin M_inb.n → ℝ := fun z => pecsLinEval u_f (π_inb (Pi.single z 1))

  have hC3_gen : ∀ (N_raw' : ZHCombMan3)
      (π_raw' : (Fin N_raw'.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ)),
      IsFC1CombMan3 N_raw' →
      ∀ (hN' : N_raw' = kstCutMan M_inb (-u_inb) (-c_out_b)),
      (∀ z : Fin N_raw'.n,
        π_raw' (Pi.single z 1) =
          π_inb (kstIotaCarr M_inb (-u_inb) (-c_out_b)
            (Pi.single (Fin.cast (congrArg ZHCombMan3.n hN') z) 1))) →
      ∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∃ r₀ r₁ r₂ : Fin N_raw'.n,
        π_raw' (Pi.single r₀ 1) =
          pfgsEdgeCutVec u_f c_in_b ((kstCutEdges K_f u_f c_in_b)[tp.1.1.val]'tp.1.1.isLt) ∧
        π_raw' (Pi.single r₁ 1) =
          pfgsEdgeCutVec u_f c_in_b ((kstCutEdges K_f u_f c_in_b)[tp.1.2.1.val]'tp.1.2.1.isLt) ∧
        π_raw' (Pi.single r₂ 1) =
          pfgsEdgeCutVec u_f c_in_b ((kstCutEdges K_f u_f c_in_b)[tp.1.2.2.val]'tp.1.2.2.isLt) ∧
        N_raw'.isBdryFace {r₀, r₁, r₂} := by
    intro N_raw' π_raw' hFC1_raw' hN' hπ_raw'
    subst hN'
    intro tp htp
    let M_raw := kstCutMan M_inb (-u_inb) (-c_out_b)
    let π_outb := kstIotaCarr M_inb (-u_inb) (-c_out_b)
    let cutInb := kstCutEdges K_f u_f c_in_b
    let E_raw := (kstCutEdges M_inb (-u_inb) (-c_out_b)).length
    let z₀ : Fin M_inb.n :=
      ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
    let z₁ : Fin M_inb.n :=
      ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
    let z₂ : Fin M_inb.n :=
      ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
    let f_inb : Finset (Fin M_inb.n) := {z₀, z₁, z₂}
    obtain ⟨hBdry_inb, _⟩ := hSecTriToBdryAndTet K_f u_f c_in_b hCut_inb tp htp
    have hz_ord : tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2 :=
      hCut_inb.2.2.2.2.2.1 tp htp
    have hCutVertEval : ∀ (e : Fin cutInb.length),
        let z : Fin M_inb.n :=
          ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩
        π_inb (Pi.single z 1) = pfgsEdgeCutVec u_f c_in_b (cutInb[e.val]'e.isLt) ∧
        -c_out_b < (-u_inb) z := by
      intro e
      let z : Fin M_inb.n := ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩
      have hπ : π_inb (Pi.single z 1) = pfgsEdgeCutVec u_f c_in_b (cutInb[e.val]'e.isLt) := by
        change kstIotaCarr K_f u_f c_in_b (Pi.single z 1) = _
        rw [hKstIota_single]
        unfold kstVertCarrier pfgsEdgeCutVec
        simp only [show z.val < (kstCutEdges K_f u_f c_in_b).length from e.isLt, ↓reduceDIte]
        rfl
      refine ⟨hπ, ?_⟩
      rcases (hMem_cut K_f u_f c_in_b (cutInb[e.val]'e.isLt)).mp (List.getElem_mem e.isLt) with
        ⟨h1, h2, _⟩
      have hu : u_inb z = c_in_b := by
        dsimp only [u_inb]
        rw [hπ, hEval_edgeCutVec u_f c_in_b _ (by linarith)]
      rw [Pi.neg_apply, hu]
      linarith
    obtain ⟨hπ_z₀, hu_z₀⟩ := hCutVertEval tp.1.1
    obtain ⟨hπ_z₁, hu_z₁⟩ := hCutVertEval tp.1.2.1
    obtain ⟨hπ_z₂, hu_z₂⟩ := hCutVertEval tp.1.2.2
    have hOrigLift : ∀ (z : Fin M_inb.n), -c_out_b < (-u_inb) z →
        ∃ r : Fin M_raw.n, π_outb (Pi.single r 1) = Pi.single z 1 := by
      intro z hz_gt
      obtain ⟨j, _, hj_eq⟩ :=
        hFindFin_of_mem (hOrig_nodup M_inb (-u_inb) (-c_out_b))
          ((hMem_orig M_inb (-u_inb) (-c_out_b) z).mpr hz_gt)
      let r : Fin M_raw.n := ⟨E_raw + j.val, Nat.add_lt_add_left j.isLt E_raw⟩
      refine ⟨r, ?_⟩
      change kstIotaCarr M_inb (-u_inb) (-c_out_b) (Pi.single r 1) = _
      rw [hKstIota_single]
      unfold kstVertCarrier
      have hnot : ¬ r.val < (kstCutEdges M_inb (-u_inb) (-c_out_b)).length := by
        change ¬ E_raw + j.val < E_raw; omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      exact (hList_get_eq rfl _ j.isLt
        (by change (E_raw + j.val) - E_raw = j.val; omega)).trans hj_eq
    obtain ⟨r₀, hr₀⟩ := hOrigLift z₀ hu_z₀
    obtain ⟨r₁, hr₁⟩ := hOrigLift z₁ hu_z₁
    obtain ⟨r₂, hr₂⟩ := hOrigLift z₂ hu_z₂
    have hf_inb_gt : ∀ z ∈ f_inb, -c_out_b < (-u_inb) z := by
      intro z hz
      simp only [f_inb, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact hu_z₀
      · exact hu_z₁
      · exact hu_z₂
    rcases hCut_raw with
      ⟨_, hInj_outb, _, _, _, _, _, _, _, _, _, _, hLiftBdry_raw, _⟩
    obtain ⟨f, hf_bdry, _, hf_img⟩ := hLiftBdry_raw f_inb hBdry_inb hf_inb_gt
    have hf_in_carr : ∀ w ∈ zhSimplexCarrier M_raw.n f, w ∈ M_raw.carrier := by
      intro w hw
      have hpos : 0 < (M_raw.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
        rw [hf_bdry.2]; exact Nat.zero_lt_one
      obtain ⟨t_f, ht_f⟩ := List.length_pos_iff_exists_mem.mp hpos
      rw [List.mem_filter, decide_eq_true_eq] at ht_f
      exact ⟨t_f, ht_f.1, hSimp_mono ht_f.2 hw⟩
    have hr_in_f : ∀ (r : Fin M_raw.n) (z : Fin M_inb.n),
        z ∈ f_inb → π_outb (Pi.single r 1) = Pi.single z 1 → r ∈ f := by
      intro r z hzf hr_eq
      have hz_mem : Pi.single z (1 : ℝ) ∈ π_outb '' zhSimplexCarrier M_raw.n f := by
        rw [hf_img]; exact hSingle_mem hzf
      rcases hz_mem with ⟨w, hw_f, hw_eq⟩
      obtain ⟨t_r, ht_r, hr_tr⟩ := hFC1_raw'.2.2.2.1 r
      have hr_carr : Pi.single r (1 : ℝ) ∈ M_raw.carrier :=
        ⟨t_r, ht_r, hSingle_mem hr_tr⟩
      have hw_r : w = Pi.single r (1 : ℝ) :=
        hInj_outb (hf_in_carr w hw_f) hr_carr (hw_eq.trans hr_eq.symm)
      rw [hw_r] at hw_f
      by_contra hrf
      have h0 : (Pi.single r (1 : ℝ) : Fin M_raw.n → ℝ) r = 0 := hw_f.2.2 r hrf
      simp at h0
    have hsub_rf : ({r₀, r₁, r₂} : Finset (Fin M_raw.n)) ⊆ f := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h <;> rw [h]
      · exact hr_in_f r₀ z₀ (by simp [f_inb]) hr₀
      · exact hr_in_f r₁ z₁ (by simp [f_inb]) hr₁
      · exact hr_in_f r₂ z₂ (by simp [f_inb]) hr₂
    have hSingle_inj : ∀ (a b : Fin M_inb.n),
        (Pi.single a (1 : ℝ) : Fin M_inb.n → ℝ) = Pi.single b (1 : ℝ) → a = b := by
      intro a b h
      by_contra hab
      have h1 : (Pi.single a (1 : ℝ) : Fin M_inb.n → ℝ) a =
          (Pi.single b (1 : ℝ) : Fin M_inb.n → ℝ) a := congrFun h a
      simp [Pi.single_eq_of_ne hab] at h1
    have hr01 : r₀ ≠ r₁ := fun h => by
      have hz : z₀ = z₁ :=
        hSingle_inj z₀ z₁ (hr₀.symm.trans ((congrArg (fun r => π_outb (Pi.single r 1)) h).trans hr₁))
      have hv : z₀.val = z₁.val := congrArg Fin.val hz
      exact absurd (Fin.ext hv) (ne_of_lt hz_ord.1)
    have hr02 : r₀ ≠ r₂ := fun h => by
      have hz : z₀ = z₂ :=
        hSingle_inj z₀ z₂ (hr₀.symm.trans ((congrArg (fun r => π_outb (Pi.single r 1)) h).trans hr₂))
      have hv : z₀.val = z₂.val := congrArg Fin.val hz
      change tp.1.1.val = tp.1.2.2.val at hv
      have hlt02 : tp.1.1.val < tp.1.2.2.val := lt_trans hz_ord.1 hz_ord.2
      omega
    have hr12 : r₁ ≠ r₂ := fun h => by
      have hz : z₁ = z₂ :=
        hSingle_inj z₁ z₂ (hr₁.symm.trans ((congrArg (fun r => π_outb (Pi.single r 1)) h).trans hr₂))
      have hv : z₁.val = z₂.val := congrArg Fin.val hz
      exact absurd (Fin.ext hv) (ne_of_lt hz_ord.2)
    have hcard_r : ({r₀, r₁, r₂} : Finset (Fin M_raw.n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨r₀, r₁, r₂, hr01, hr02, hr12, rfl⟩
    have hrf_eq : ({r₀, r₁, r₂} : Finset (Fin M_raw.n)) = f :=
      Finset.eq_of_subset_of_card_le hsub_rf (by rw [hf_bdry.1, hcard_r])
    refine ⟨r₀, r₁, r₂, ?_, ?_, ?_, hrf_eq ▸ hf_bdry⟩
    · rw [hπ_raw' r₀]; change π_inb (π_outb (Pi.single r₀ 1)) = _; rw [hr₀, hπ_z₀]
    · rw [hπ_raw' r₁]; change π_inb (π_outb (Pi.single r₁ 1)) = _; rw [hr₁, hπ_z₁]
    · rw [hπ_raw' r₂]; change π_inb (π_outb (Pi.single r₂ 1)) = _; rw [hr₂, hπ_z₂]

  
  
  
  have hC4_gen : ∀ (N_raw' : ZHCombMan3)
      (π_raw' : (Fin N_raw'.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (hN' : N_raw' = kstCutMan M_inb (-u_inb) (-c_out_b)),
      (∀ z : Fin N_raw'.n,
        π_raw' (Pi.single z 1) =
          π_inb (kstIotaCarr M_inb (-u_inb) (-c_out_b)
            (Pi.single (Fin.cast (congrArg ZHCombMan3.n hN') z) 1))) →
      ∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∃ r₀ r₁ r₂ : Fin N_raw'.n,
        π_raw' (Pi.single r₀ 1) =
          pfgsEdgeCutVec u_f c_out_b ((kstCutEdges K_f u_f c_out_b)[tp.1.1.val]'tp.1.1.isLt) ∧
        π_raw' (Pi.single r₁ 1) =
          pfgsEdgeCutVec u_f c_out_b ((kstCutEdges K_f u_f c_out_b)[tp.1.2.1.val]'tp.1.2.1.isLt) ∧
        π_raw' (Pi.single r₂ 1) =
          pfgsEdgeCutVec u_f c_out_b ((kstCutEdges K_f u_f c_out_b)[tp.1.2.2.val]'tp.1.2.2.isLt) ∧
        N_raw'.isBdryFace {r₀, r₁, r₂} := by
    intro N_raw' π_raw' hN' hπ_raw'
    subst hN'
    intro tp htp
    let M_raw := kstCutMan M_inb (-u_inb) (-c_out_b)
    let cutRaw := kstCutEdges M_inb (-u_inb) (-c_out_b)
    let origInb := kstOrigVerts K_f u_f c_in_b
    obtain ⟨t, ht, htp_emit⟩ := List.mem_flatMap.mp htp
    let s := zhTetFinset t
    
    have hex_gt_out : ∃ v₂ ∈ s, c_out_b < u_f v₂ := by
      set A_o := (List.finRange K_f.n).filter
        (fun v => @decide (v ∈ s ∧ u_f v < c_out_b) (Classical.propDecidable _)) with hAo_def
      set Bp_o := (List.finRange K_f.n).filter
        (fun v => @decide (v ∈ s ∧ c_out_b < u_f v) (Classical.propDecidable _)) with hBpo_def
      rcases hBpo : Bp_o with _ | ⟨v₂, tl⟩
      · exfalso
        have htp' := htp_emit
        unfold pfgsEmitSecTris at htp'
        dsimp only at htp'
        rw [show (List.finRange K_f.n).filter
              (fun v => @decide (v ∈ zhTetFinset t ∧ u_f v < c_out_b) (Classical.propDecidable _)) =
              A_o from hAo_def.symm,
            show (List.finRange K_f.n).filter
              (fun v => @decide (v ∈ zhTetFinset t ∧ c_out_b < u_f v) (Classical.propDecidable _)) =
              Bp_o from hBpo_def.symm,
            hBpo] at htp'
        rcases A_o with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> nomatch htp'
      · have hv₂_mem : v₂ ∈ Bp_o := by rw [hBpo]; simp
        rw [hBpo_def, List.mem_filter] at hv₂_mem
        have hv₂' := hDecideTrue.mp hv₂_mem.2
        exact ⟨v₂, hv₂'.1, hv₂'.2⟩
    have hs_gt_inb : ∀ v ∈ s, c_in_b < u_f v := by
      intro v hvs
      rcases huv_in v with hlt | hgt
      · exfalso
        exact hNoCross_in_out t ht ⟨⟨v, hvs, lt_trans hlt hc_in_gb⟩, hex_gt_out⟩
      · exact hgt
    
    have ht1_mem : t.1 ∈ origInb :=
      (hMem_orig K_f u_f c_in_b t.1).mpr (hs_gt_inb t.1 (by simp [s, zhTetFinset]))
    obtain ⟨j_def, _, _⟩ := hFindFin_of_mem (hOrig_nodup K_f u_f c_in_b) ht1_mem
    let z_def : Fin M_inb.n := ⟨E_in + j_def.val, Nat.add_lt_add_left j_def.isLt E_in⟩
    let φ : Fin K_f.n → Fin M_inb.n := fun v =>
      match kstOrigIdx K_f u_f c_in_b v with
      | some z => z
      | none => z_def
    have hφ_spec : ∀ v ∈ s, ∃ j : Fin origInb.length,
        kstOrigIdx K_f u_f c_in_b v = some (φ v) ∧
        (φ v).val = E_in + j.val ∧
        origInb[j.val]'j.isLt = v ∧
        π_inb (Pi.single (φ v) 1) = Pi.single v 1 ∧
        u_inb (φ v) = u_f v := by
      intro v hvs
      obtain ⟨j, hj_find, hj_eq⟩ :=
        hFindFin_of_mem (hOrig_nodup K_f u_f c_in_b) ((hMem_orig K_f u_f c_in_b v).mpr (hs_gt_inb v hvs))
      have hOrig_v : kstOrigIdx K_f u_f c_in_b v =
          some ⟨E_in + j.val, Nat.add_lt_add_left j.isLt E_in⟩ := by
        unfold kstOrigIdx; rw [hj_find]
      have hφ_eq : φ v = ⟨E_in + j.val, Nat.add_lt_add_left j.isLt E_in⟩ := by
        dsimp only [φ]; rw [hOrig_v]; rfl
      have hπ_v : π_inb (Pi.single (φ v) 1) = Pi.single v 1 := by
        change kstIotaCarr K_f u_f c_in_b (Pi.single (φ v) 1) = _
        rw [hKstIota_single]
        unfold kstVertCarrier
        have hnot : ¬ (φ v).val < (kstCutEdges K_f u_f c_in_b).length := by
          rw [hφ_eq]; change ¬ E_in + j.val < E_in; omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        exact (hList_get_eq rfl _ j.isLt
          (by rw [hφ_eq]; change (E_in + j.val) - E_in = j.val; omega)).trans hj_eq
      have hu_v : u_inb (φ v) = u_f v := by
        dsimp only [u_inb]; rw [hπ_v, hEval_single]
      exact ⟨j, by rw [hOrig_v, hφ_eq]; rfl, by rw [hφ_eq], hj_eq, hπ_v, hu_v⟩
    have hφ_mono : ∀ x ∈ s, ∀ y ∈ s, x < y → φ x < φ y := by
      intro x hxs y hys hxy
      obtain ⟨jx, _, hvx, hjx_eq, _, _⟩ := hφ_spec x hxs
      obtain ⟨jy, _, hvy, hjy_eq, _, _⟩ := hφ_spec y hys
      have hPair := List.pairwise_iff_getElem.mp (hOrig_pairwise K_f u_f c_in_b)
      rcases lt_trichotomy jx.val jy.val with hlt | heq | hgt
      · change (φ x).val < (φ y).val; omega
      · exfalso
        have hxy_eq : x = y := hjx_eq.symm.trans ((hList_get_eq rfl jx.isLt jy.isLt heq).trans hjy_eq)
        exact absurd hxy_eq (ne_of_lt hxy)
      · exfalso
        have hyx : y < x := hjy_eq ▸ hjx_eq ▸ hPair jy.val jx.val jy.isLt jx.isLt hgt
        exact lt_asymm hxy hyx
    have ht_inb : pbtcMapTet φ t ∈ M_inb.tets := by
      have hA_nil : (List.finRange K_f.n).filter
          (fun v => @decide (v ∈ s ∧ u_f v < c_in_b) (Classical.propDecidable _)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun v _ => ?_
        rw [hDecideTrue]
        rintro ⟨hvs, hlt⟩
        exact absurd hlt (not_lt_of_gt (hs_gt_inb v hvs))
      set Bp_inb := (List.finRange K_f.n).filter
        (fun v => @decide (v ∈ s ∧ c_in_b < u_f v) (Classical.propDecidable _)) with hBpinb_def
      have hBp_nodup : Bp_inb.Nodup := (List.nodup_finRange K_f.n).filter _
      have hBp_toFin : Bp_inb.toFinset = s := by
        ext v
        rw [List.mem_toFinset, hBpinb_def, List.mem_filter]
        exact ⟨fun h => (hDecideTrue.mp h.2).1,
          fun hv => ⟨List.mem_finRange v, hDecideTrue.mpr ⟨hv, hs_gt_inb v hv⟩⟩⟩
      have hBp_len : Bp_inb.length = 4 := by
        rw [← List.toFinset_card_of_nodup hBp_nodup, hBp_toFin, hFC1_f.2.2.1 t ht]
      rcases hBp4 : Bp_inb with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | _⟩⟩⟩⟩
      all_goals rw [hBp4] at hBp_len
      · simp at hBp_len
      · simp at hBp_len
      · simp at hBp_len
      · simp at hBp_len
      · obtain ⟨_, hO0, _, _, _, _⟩ := hφ_spec t.1 (by simp [s, zhTetFinset])
        obtain ⟨_, hO1, _, _, _, _⟩ := hφ_spec t.2.1 (by simp [s, zhTetFinset])
        obtain ⟨_, hO2, _, _, _, _⟩ := hφ_spec t.2.2.1 (by simp [s, zhTetFinset])
        obtain ⟨_, hO3, _, _, _, _⟩ := hφ_spec t.2.2.2 (by simp [s, zhTetFinset])
        refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
        unfold kstEmitTets
        dsimp only
        rw [show (List.finRange K_f.n).filter
              (fun v => @decide (v ∈ zhTetFinset t ∧ u_f v < c_in_b) (Classical.propDecidable _)) =
              [] from hA_nil,
            show (List.finRange K_f.n).filter
              (fun v => @decide (v ∈ zhTetFinset t ∧ c_in_b < u_f v) (Classical.propDecidable _)) =
              Bp_inb from hBpinb_def.symm,
            hBp4]
        dsimp only
        rw [hO0, hO1, hO2, hO3]
        exact List.mem_singleton_self _
      · simp at hBp_len
    
    obtain ⟨hs₀, hs₁, hs₂, tp', htp', hj₀, hj₁, hj₂⟩ :=
      hDualEmitSecTris K_f M_inb u_f c_out_b (-u_inb) (-c_out_b) t φ ht_inb hφ_mono
        (fun v hvs => by
          obtain ⟨_, _, _, _, _, hu_v⟩ := hφ_spec v hvs
          simp only [Pi.neg_apply, hu_v]
          exact ⟨fun h => by linarith, fun h => by linarith⟩)
        (fun v hvs => by
          obtain ⟨_, _, _, _, _, hu_v⟩ := hφ_spec v hvs
          simp only [Pi.neg_apply, hu_v]
          exact ⟨fun h => by linarith, fun h => by linarith⟩)
        tp htp_emit
    obtain ⟨hBdry_raw, _⟩ := hSecTriToBdryAndTet M_inb (-u_inb) (-c_out_b) hCut_raw tp' htp'
    let r₀ : Fin M_raw.n :=
      ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩
    let r₁ : Fin M_raw.n :=
      ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩
    let r₂ : Fin M_raw.n :=
      ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩
    have hEvalAnchor : ∀ (j : Fin cutRaw.length) (ab : Fin K_f.n × Fin K_f.n),
        ab.1 ∈ s → ab.2 ∈ s →
        cutRaw[j.val]'j.isLt = (φ ab.2, φ ab.1) →
        π_raw' (Pi.single ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ 1) =
          pfgsEdgeCutVec u_f c_out_b ab := by
      intro j ab hab1 hab2 hj_eq
      let r : Fin M_raw.n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
      obtain ⟨_, _, _, _, hπ1, hu1⟩ := hφ_spec ab.1 hab1
      obtain ⟨_, _, _, _, hπ2, hu2⟩ := hφ_spec ab.2 hab2
      rw [hπ_raw' r]
      change π_inb (kstIotaCarr M_inb (-u_inb) (-c_out_b) (Pi.single r 1)) = _
      rw [hKstIota_single]
      unfold kstVertCarrier
      simp only [show r.val < (kstCutEdges M_inb (-u_inb) (-c_out_b)).length from j.isLt,
        ↓reduceDIte]
      change π_inb ((((-u_inb) (cutRaw[j.val]'j.isLt).2 - -c_out_b) /
          ((-u_inb) (cutRaw[j.val]'j.isLt).2 - (-u_inb) (cutRaw[j.val]'j.isLt).1)) •
            Pi.single (cutRaw[j.val]'j.isLt).1 (1 : ℝ) +
          ((-c_out_b - (-u_inb) (cutRaw[j.val]'j.isLt).1) /
          ((-u_inb) (cutRaw[j.val]'j.isLt).2 - (-u_inb) (cutRaw[j.val]'j.isLt).1)) •
            Pi.single (cutRaw[j.val]'j.isLt).2 (1 : ℝ)) = _
      rw [hj_eq]
      dsimp only [Pi.neg_apply]
      rw [map_add, map_smul, map_smul, hπ2, hπ1, hu1, hu2]
      exact (hNegEdgeCutVec u_f c_out_b ab.1 ab.2).trans (by cases ab; rfl)
    exact ⟨r₀, r₁, r₂,
      hEvalAnchor tp'.1.1 _ hs₀.1 hs₀.2 hj₀,
      hEvalAnchor tp'.1.2.1 _ hs₁.1 hs₁.2 hj₁,
      hEvalAnchor tp'.1.2.2 _ hs₂.1 hs₂.2 hj₂,
      hBdry_raw⟩

  exact ⟨hC1, hC2,
    hC3_gen N_raw π_raw hFC1_raw hN_raw hπ_raw_single,
    hC4_gen N_raw π_raw hN_raw hπ_raw_single⟩

