import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part77

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem simplex_five_slab_two_edge_subdiv : ∀ (p₀ p₁ p₂ : R3) (α₁ β₁ α₂ β₂ : ℝ) (diag : Bool),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      0 < α₁ → α₁ < β₁ → β₁ < 1 →
      0 < α₂ → α₂ < β₂ → β₂ < 1 →
      let a₁ := (1 - α₁) • p₀ + α₁ • p₁
      let b₁ := (1 - β₁) • p₀ + β₁ • p₁
      let a₂ := (1 - α₂) • p₀ + α₂ • p₂
      let b₂ := (1 - β₂) • p₀ + β₂ • p₂
      let T_apex := (p₀, a₁, a₂)
      let S₁ := if diag then (a₁, b₁, b₂) else (a₂, b₂, b₁)
      let S₂ := if diag then (a₁, b₂, a₂) else (a₂, b₁, a₁)
      let B₁ := (b₁, p₁, p₂)
      let B₂ := (b₁, p₂, b₂)
      let L₅ := [T_apex, S₁, S₂, B₁, B₂]
      IsConformingTriList L₅ ∧
      surfTriHull (p₀, p₁, p₂) = surfCarrier L₅ ∧
      surfTriHull T_apex ∪ (surfTriHull S₁ ∪ surfTriHull S₂) = surfTriHull (p₀, b₁, b₂) ∧
      (surfTriHull B₁ ∪ surfTriHull B₂) ∪ (surfTriHull S₁ ∪ surfTriHull S₂) =
        surfTriHull (a₁, p₁, p₂) ∪ surfTriHull (a₁, p₂, a₂) ∧
      ∀ A ∈ L₅,
        surfTriHull A ⊆ surfTriHull (p₀, p₁, p₂) ∧
        surfTriHull A ∩ segment ℝ p₁ p₂ = convexHull ℝ (surfTriVerts A ∩ {p₁, p₂}) ∧
        surfTriHull A ∩ segment ℝ p₀ p₁ = convexHull ℝ (surfTriVerts A ∩ {p₀, a₁, b₁, p₁}) ∧
        (surfTriVerts A ∩ {p₀, a₁, b₁, p₁} ⊆ {p₀, a₁} ∨
         surfTriVerts A ∩ {p₀, a₁, b₁, p₁} ⊆ {a₁, b₁} ∨
         surfTriVerts A ∩ {p₀, a₁, b₁, p₁} ⊆ {b₁, p₁}) ∧
        surfTriHull A ∩ segment ℝ p₀ p₂ = convexHull ℝ (surfTriVerts A ∩ {p₀, a₂, b₂, p₂}) ∧
        (surfTriVerts A ∩ {p₀, a₂, b₂, p₂} ⊆ {p₀, a₂} ∨
         surfTriVerts A ∩ {p₀, a₂, b₂, p₂} ⊆ {a₂, b₂} ∨
         surfTriVerts A ∩ {p₀, a₂, b₂, p₂} ⊆ {b₂, p₂}) ∧
        surfTriHull A ∩ segment ℝ a₁ a₂ = convexHull ℝ (surfTriVerts A ∩ {a₁, a₂}) ∧
        surfTriHull A ∩ segment ℝ b₁ b₂ = convexHull ℝ (surfTriVerts A ∩ {b₁, b₂}) :=
by
  
  
  
  have hMemSeg : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) (θ : ℝ),
      0 ≤ θ → θ ≤ 1 → (1 - θ) • x + θ • y ∈ segment ℝ x y := by
    intro E _ _ x y θ hθ0 hθ1
    rw [segment_eq_image₂]
    exact ⟨(1 - θ, θ), ⟨by linarith, hθ0, by ring⟩, rfl⟩

  have hHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (u₀ u₁ u₂ : E),
      convexHull ℝ ({u₀, u₁, u₂} : Set E) =
        {z : E | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
          w₀ + w₁ + w₂ = 1 ∧ z = w₀ • u₀ + w₁ • u₁ + w₂ • u₂} := by
    intro E _ _ u₀ u₁ u₂
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, rfl⟩
          y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb_sum, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        module
    · rintro z ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩
      have hConv : Convex ℝ (convexHull ℝ ({u₀, u₁, u₂} : Set E)) := convex_convexHull ℝ _
      have hu₀ : u₀ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hu₁ : u₁ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hu₂ : u₂ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      by_cases h01 : w₀ + w₁ = 0
      · have hw0_eq : w₀ = 0 := by linarith
        have hw1_eq : w₁ = 0 := by linarith
        have hw2_eq : w₂ = 1 := by linarith
        rw [hw0_eq, hw1_eq, hw2_eq]
        simpa using hu₂
      · have h01_pos : 0 < w₀ + w₁ := lt_of_le_of_ne (by linarith) (Ne.symm h01)
        let m : E := (w₀ / (w₀ + w₁)) • u₀ + (w₁ / (w₀ + w₁)) • u₁
        have hm : m ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) :=
          hConv hu₀ hu₁ (div_nonneg hw₀ (le_of_lt h01_pos))
            (div_nonneg hw₁ (le_of_lt h01_pos))
            (by rw [← add_div, div_self h01])
        have hz_eq : w₀ • u₀ + w₁ • u₁ + w₂ • u₂ = (w₀ + w₁) • m + w₂ • u₂ := by
          dsimp only [m]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ w₀ h01, mul_div_cancel₀ w₁ h01]
        rw [hz_eq]
        exact hConv hm hu₂ (le_of_lt h01_pos) hw₂ (by linarith)

  have hDivNonneg : ∀ {a b : ℝ}, 0 < b → (0 ≤ a / b ↔ 0 ≤ a) := by
    intro a b hb
    constructor
    · intro h
      have hmul := mul_nonneg h (le_of_lt hb)
      rwa [div_mul_cancel₀ _ (ne_of_gt hb)] at hmul
    · intro h
      exact div_nonneg h (le_of_lt hb)

  have hDivPos : ∀ {a b : ℝ}, 0 < b → (0 < a / b ↔ 0 < a) := by
    intro a b hb
    constructor
    · intro h
      have hmul := mul_pos h hb
      rwa [div_mul_cancel₀ _ (ne_of_gt hb)] at hmul
    · intro h
      exact div_pos h hb

  have hMulNonnegLeft : ∀ {k a : ℝ}, 0 < k → (0 ≤ k * a ↔ 0 ≤ a) := by
    intro k a hk
    constructor
    · intro h
      by_contra hneg
      have hneg' : a < 0 := not_le.mp hneg
      have hlt := mul_neg_of_pos_of_neg hk hneg'
      linarith
    · intro h
      exact mul_nonneg (le_of_lt hk) h

  have hMulPosLeft : ∀ {k a : ℝ}, 0 < k → (0 < k * a ↔ 0 < a) := by
    intro k a hk
    constructor
    · intro h
      by_contra hle
      have hle' : a ≤ 0 := not_lt.mp hle
      have hle'' := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk) hle'
      linarith
    · intro h
      exact mul_pos hk h

  
  
  
  have hBary2D : ∀ (a b c : ℝ × ℝ) (w₀ w₁ w₂ : (ℝ × ℝ) → ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      (∀ q : ℝ × ℝ, w₀ q + w₁ q + w₂ q = 1 ∧ w₀ q • a + w₁ q • b + w₂ q • c = q) →
      (∀ q : ℝ × ℝ, q ∈ triHull2D (a, b, c) ↔ 0 ≤ w₀ q ∧ 0 ≤ w₁ q ∧ 0 ≤ w₂ q) ∧
      (∀ q : ℝ × ℝ, q ∈ triInt2D (a, b, c) → 0 < w₀ q ∧ 0 < w₁ q ∧ 0 < w₂ q) := by
    intro a b c w₀ w₁ w₂ hDet hw
    have hUniq : ∀ (q : ℝ × ℝ) (c₀ c₁ c₂ : ℝ),
        c₀ + c₁ + c₂ = 1 → q = c₀ • a + c₁ • b + c₂ • c →
        c₀ = w₀ q ∧ c₁ = w₁ q ∧ c₂ = w₂ q := by
      intro q c₀ c₁ c₂ hsum hq
      have hq1 : q.1 = c₀ * a.1 + c₁ * b.1 + c₂ * c.1 := by
        have := congrArg Prod.fst hq; simpa using this
      have hq2 : q.2 = c₀ * a.2 + c₁ * b.2 + c₂ * c.2 := by
        have := congrArg Prod.snd hq; simpa using this
      have hwq1 : q.1 = w₀ q * a.1 + w₁ q * b.1 + w₂ q * c.1 := by
        have := congrArg Prod.fst (hw q).2.symm; simpa using this
      have hwq2 : q.2 = w₀ q * a.2 + w₁ q * b.2 + w₂ q * c.2 := by
        have := congrArg Prod.snd (hw q).2.symm; simpa using this
      have hc0 : c₀ = 1 - c₁ - c₂ := by linarith
      have hw0 : w₀ q = 1 - w₁ q - w₂ q := by linarith [(hw q).1]
      have hDet1 : c₁ * det2D (b - a) (c - a) = w₁ q * det2D (b - a) (c - a) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        calc c₁ * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
            = (q.1 - a.1) * (c.2 - a.2) - (q.2 - a.2) * (c.1 - a.1) := by
              rw [hq1, hq2, hc0]; ring
          _ = w₁ q * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by
              rw [hwq1, hwq2, hw0]; ring
      have hDet2 : c₂ * det2D (b - a) (c - a) = w₂ q * det2D (b - a) (c - a) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        calc c₂ * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
            = (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) := by
              rw [hq1, hq2, hc0]; ring
          _ = w₂ q * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by
              rw [hwq1, hwq2, hw0]; ring
      have hc1 : c₁ = w₁ q := mul_right_cancel₀ hDet hDet1
      have hc2 : c₂ = w₂ q := mul_right_cancel₀ hDet hDet2
      exact ⟨by linarith, hc1, hc2⟩
    have hHullIff : ∀ q : ℝ × ℝ, q ∈ triHull2D (a, b, c) ↔ 0 ≤ w₀ q ∧ 0 ≤ w₁ q ∧ 0 ≤ w₂ q := by
      intro q
      rw [triHull2D, hHull3]
      constructor
      · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, hq⟩
        obtain ⟨rfl, rfl, rfl⟩ := hUniq q c₀ c₁ c₂ hsum hq
        exact ⟨hc₀, hc₁, hc₂⟩
      · rintro ⟨hw₀, hw₁, hw₂⟩
        exact ⟨w₀ q, w₁ q, w₂ q, hw₀, hw₁, hw₂, (hw q).1, (hw q).2.symm⟩
    refine ⟨hHullIff, ?_⟩
    intro q ⟨hqHull, hqNotEdge⟩
    obtain ⟨hw₀, hw₁, hw₂⟩ := (hHullIff q).mp hqHull
    have hsum := (hw q).1
    have hcomb := (hw q).2.symm
    have hw₂_pos : 0 < w₂ q := by
      rcases eq_or_lt_of_le hw₂ with heq | hlt
      · exfalso; apply hqNotEdge; left; left
        have hq_seg : q = (1 - w₁ q) • a + w₁ q • b := by
          have hw01 : w₀ q = 1 - w₁ q := by linarith
          calc q = w₀ q • a + w₁ q • b + w₂ q • c := hcomb
            _ = (1 - w₁ q) • a + w₁ q • b := by rw [hw01, ← heq, zero_smul, add_zero]
        rw [hq_seg]
        exact hMemSeg a b (w₁ q) hw₁ (by linarith)
      · exact hlt
    have hw₀_pos : 0 < w₀ q := by
      rcases eq_or_lt_of_le hw₀ with heq | hlt
      · exfalso; apply hqNotEdge; left; right
        have hq_seg : q = (1 - w₂ q) • b + w₂ q • c := by
          have hw12 : w₁ q = 1 - w₂ q := by linarith
          calc q = w₀ q • a + w₁ q • b + w₂ q • c := hcomb
            _ = (1 - w₂ q) • b + w₂ q • c := by rw [← heq, zero_smul, zero_add, hw12]
        rw [hq_seg]
        exact hMemSeg b c (w₂ q) hw₂ (by linarith)
      · exact hlt
    have hw₁_pos : 0 < w₁ q := by
      rcases eq_or_lt_of_le hw₁ with heq | hlt
      · exfalso; apply hqNotEdge; right
        have hq_seg : q = (1 - w₀ q) • c + w₀ q • a := by
          have hw20 : w₂ q = 1 - w₀ q := by linarith
          calc q = w₀ q • a + w₁ q • b + w₂ q • c := hcomb
            _ = (1 - w₀ q) • c + w₀ q • a := by rw [← heq, zero_smul, add_zero, hw20, add_comm]
        rw [hq_seg]
        exact hMemSeg c a (w₀ q) hw₀ (by linarith)
      · exact hlt
    exact ⟨hw₀_pos, hw₁_pos, hw₂_pos⟩

  
  
  
  let linF : ℝ → ℝ → (ℝ × ℝ) → ℝ := fun c₁ c₂ q => q.1 / c₁ + q.2 / c₂
  let Qplus : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}

  have hLinF_anti : ∀ {c₁ d₁ c₂ d₂ : ℝ} {q : ℝ × ℝ},
      0 < c₁ → c₁ ≤ d₁ → 0 < c₂ → c₂ ≤ d₂ → q ∈ Qplus →
      linF d₁ d₂ q ≤ linF c₁ c₂ q := by
    intro c₁ d₁ c₂ d₂ q hc₁ hc₁d₁ hc₂ hc₂d₂ hq
    exact add_le_add
      (div_le_div_of_nonneg_left hq.1 hc₁ hc₁d₁)
      (div_le_div_of_nonneg_left hq.2 hc₂ hc₂d₂)

  have hSegOnLinF : ∀ {c₁ c₂ : ℝ} {q : ℝ × ℝ},
      0 < c₁ → 0 < c₂ → q ∈ segment ℝ (c₁, (0 : ℝ)) ((0 : ℝ), c₂) →
      q ∈ Qplus ∧ linF c₁ c₂ q = 1 := by
    intro c₁ c₂ q hc₁ hc₂ hq
    rw [segment_eq_image₂] at hq
    rcases hq with ⟨⟨u, v⟩, ⟨hu0, hv0, huv⟩, hq_eq⟩
    have hq1 : q.1 = u * c₁ := by
      have := congrArg Prod.fst hq_eq; simp at this; linarith
    have hq2 : q.2 = v * c₂ := by
      have := congrArg Prod.snd hq_eq; simp at this; linarith
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    refine ⟨⟨by rw [hq1]; positivity, by rw [hq2]; positivity⟩, ?_⟩
    dsimp only [linF]
    rw [hq1, hq2, mul_div_cancel_right₀ _ hc₁0, mul_div_cancel_right₀ _ hc₂0, huv]

  have hLinF_eq_one_mem_seg : ∀ {c₁ c₂ : ℝ} {q : ℝ × ℝ},
      0 < c₁ → 0 < c₂ → q ∈ Qplus → linF c₁ c₂ q = 1 →
      q ∈ segment ℝ (c₁, (0 : ℝ)) ((0 : ℝ), c₂) := by
    intro c₁ c₂ q hc₁ hc₂ hq hF1
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    let θ : ℝ := q.2 / c₂
    have hθ0 : 0 ≤ θ := div_nonneg hq.2 (le_of_lt hc₂)
    have h1θ : 1 - θ = q.1 / c₁ := by dsimp only [θ]; dsimp only [linF] at hF1; linarith
    have hθ1 : θ ≤ 1 := by
      have h0 : 0 ≤ q.1 / c₁ := div_nonneg hq.1 (le_of_lt hc₁)
      linarith
    have hq_eq : q = (1 - θ) • (c₁, (0 : ℝ)) + θ • ((0 : ℝ), c₂) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, h1θ]
        exact (div_mul_cancel₀ q.1 hc₁0).symm
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
        dsimp only [θ]
        exact (div_mul_cancel₀ q.2 hc₂0).symm
    rw [hq_eq]
    exact hMemSeg (c₁, 0) (0, c₂) θ hθ0 hθ1

  have hLinF_same1 : ∀ {c₁ c₂ d₂ : ℝ} {q : ℝ × ℝ},
      0 < c₁ → 0 < c₂ → 0 < d₂ → c₂ ≠ d₂ →
      linF c₁ c₂ q = 1 → linF c₁ d₂ q = 1 → q = (c₁, 0) := by
    intro c₁ c₂ d₂ q hc₁ hc₂ hd₂ hc₂d₂ h1 h2
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    have hd₂0 : d₂ ≠ 0 := ne_of_gt hd₂
    have hsub0 : d₂ - c₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hc₂d₂)
    have hdiff : q.2 / c₂ - q.2 / d₂ = 0 := by dsimp only [linF] at h1 h2; linarith
    have hfrac : q.2 * (d₂ - c₂) / (c₂ * d₂) = 0 := by
      rw [← hdiff]; field_simp
    have hmul : q.2 * (d₂ - c₂) = 0 :=
      (div_eq_zero_iff.mp hfrac).resolve_right (mul_ne_zero hc₂0 hd₂0)
    have hq2 : q.2 = 0 := (mul_eq_zero.mp hmul).resolve_right hsub0
    have hq1_div : q.1 / c₁ = 1 := by
      dsimp only [linF] at h1
      rw [hq2, zero_div, add_zero] at h1
      exact h1
    have hq1 : q.1 = c₁ := by
      calc q.1 = (q.1 / c₁) * c₁ := (div_mul_cancel₀ q.1 hc₁0).symm
        _ = c₁ := by rw [hq1_div, one_mul]
    exact Prod.ext hq1 hq2

  have hLinF_same2 : ∀ {c₁ d₁ c₂ : ℝ} {q : ℝ × ℝ},
      0 < c₁ → 0 < d₁ → c₁ ≠ d₁ → 0 < c₂ →
      linF c₁ c₂ q = 1 → linF d₁ c₂ q = 1 → q = (0, c₂) := by
    intro c₁ d₁ c₂ q hc₁ hd₁ hc₁d₁ hc₂ h1 h2
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hd₁0 : d₁ ≠ 0 := ne_of_gt hd₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    have hsub0 : d₁ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hc₁d₁)
    have hdiff : q.1 / c₁ - q.1 / d₁ = 0 := by dsimp only [linF] at h1 h2; linarith
    have hfrac : q.1 * (d₁ - c₁) / (c₁ * d₁) = 0 := by
      rw [← hdiff]; field_simp
    have hmul : q.1 * (d₁ - c₁) = 0 :=
      (div_eq_zero_iff.mp hfrac).resolve_right (mul_ne_zero hc₁0 hd₁0)
    have hq1 : q.1 = 0 := (mul_eq_zero.mp hmul).resolve_right hsub0
    have hq2_div : q.2 / c₂ = 1 := by
      dsimp only [linF] at h1
      rw [hq1, zero_div, zero_add] at h1
      exact h1
    have hq2 : q.2 = c₂ := by
      calc q.2 = (q.2 / c₂) * c₂ := (div_mul_cancel₀ q.2 hc₂0).symm
        _ = c₂ := by rw [hq2_div, one_mul]
    exact Prod.ext hq1 hq2

  have hLinF_both_lt : ∀ {c₁ d₁ c₂ d₂ : ℝ} {q : ℝ × ℝ},
      0 < c₁ → c₁ < d₁ → 0 < c₂ → c₂ < d₂ →
      q ∈ Qplus → linF c₁ c₂ q ≤ 1 → 1 ≤ linF d₁ d₂ q → False := by
    intro c₁ d₁ c₂ d₂ q hc₁ hc₁d₁ hc₂ hc₂d₂ hq hle1 hge1
    have h1 : q.1 / d₁ ≤ q.1 / c₁ := div_le_div_of_nonneg_left hq.1 hc₁ (le_of_lt hc₁d₁)
    have h2 : q.2 / d₂ ≤ q.2 / c₂ := div_le_div_of_nonneg_left hq.2 hc₂ (le_of_lt hc₂d₂)
    rcases eq_or_lt_of_le hq.1 with hq1_0 | hq1_pos
    · rcases eq_or_lt_of_le hq.2 with hq2_0 | hq2_pos
      · dsimp only [linF] at hge1
        rw [← hq1_0, ← hq2_0, zero_div, zero_div, add_zero] at hge1
        linarith
      · have hlt2 : q.2 / d₂ < q.2 / c₂ := div_lt_div_of_pos_left hq2_pos hc₂ hc₂d₂
        dsimp only [linF] at hle1 hge1
        linarith
    · have hlt1 : q.1 / d₁ < q.1 / c₁ := div_lt_div_of_pos_left hq1_pos hc₁ hc₁d₁
      dsimp only [linF] at hle1 hge1
      linarith

  
  have hFamApex : ∀ (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (c₁, 0), (0, c₂))
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 ∧
      triHull2D t = {q : ℝ × ℝ | q ∈ Qplus ∧ linF c₁ c₂ q ≤ 1} ∧
      triInt2D t ⊆ {q : ℝ × ℝ | q ∈ Qplus ∧ linF c₁ c₂ q < 1} := by
    intro c₁ c₂ hc₁ hc₂ t
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    have hDet : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
      have hEq : det2D (t.2.1 - t.1) (t.2.2 - t.1) = c₁ * c₂ := by
        simp [t, det2D]
      rw [hEq]
      exact mul_ne_zero hc₁0 hc₂0
    let w₀ : (ℝ × ℝ) → ℝ := fun q => 1 - linF c₁ c₂ q
    let w₁ : (ℝ × ℝ) → ℝ := fun q => q.1 / c₁
    let w₂ : (ℝ × ℝ) → ℝ := fun q => q.2 / c₂
    have hw : ∀ q : ℝ × ℝ, w₀ q + w₁ q + w₂ q = 1 ∧ w₀ q • t.1 + w₁ q • t.2.1 + w₂ q • t.2.2 = q := by
      intro q
      refine ⟨by dsimp only [w₀, w₁, w₂, linF]; ring, ?_⟩
      ext <;> simp [t, w₀, w₁, w₂] <;> field_simp
    obtain ⟨hHull, hInt⟩ := hBary2D t.1 t.2.1 t.2.2 w₀ w₁ w₂ hDet hw
    refine ⟨hDet, ?_, ?_⟩
    · ext q
      rw [hHull q]
      simp only [Set.mem_ofPred_eq, Qplus, w₀, w₁, w₂, hDivNonneg hc₁, hDivNonneg hc₂]
      exact ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h1, h2⟩, by linarith⟩,
             fun ⟨⟨h1, h2⟩, h0⟩ => ⟨by linarith, h1, h2⟩⟩
    · intro q hq
      obtain ⟨h0, h1, h2⟩ := hInt q hq
      simp only [w₀, w₁, w₂, hDivPos hc₁, hDivPos hc₂] at h0 h1 h2
      exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, by linarith⟩

  
  have hFamUL : ∀ (c₁ c₂ d₂ : ℝ), 0 < c₁ → 0 < c₂ → c₂ < d₂ →
      let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((c₁, 0), (0, d₂), (0, c₂))
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 ∧
      triHull2D t = {q : ℝ × ℝ | q ∈ Qplus ∧ 1 ≤ linF c₁ c₂ q ∧ linF c₁ d₂ q ≤ 1} ∧
      triInt2D t ⊆ {q : ℝ × ℝ | q ∈ Qplus ∧ 1 < linF c₁ c₂ q ∧ linF c₁ d₂ q < 1} := by
    intro c₁ c₂ d₂ hc₁ hc₂ hc₂d₂ t
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    have hd₂ : 0 < d₂ := lt_trans hc₂ hc₂d₂
    have hd₂0 : d₂ ≠ 0 := ne_of_gt hd₂
    have hsub : 0 < d₂ - c₂ := sub_pos.mpr hc₂d₂
    have hsub0 : d₂ - c₂ ≠ 0 := ne_of_gt hsub
    have hDet : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
      have hEq : det2D (t.2.1 - t.1) (t.2.2 - t.1) = c₁ * (d₂ - c₂) := by
        simp only [t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hEq]
      exact mul_ne_zero hc₁0 hsub0
    let w₀ : (ℝ × ℝ) → ℝ := fun q => q.1 / c₁
    let w₁ : (ℝ × ℝ) → ℝ := fun q => (c₂ / (d₂ - c₂)) * (linF c₁ c₂ q - 1)
    let w₂ : (ℝ × ℝ) → ℝ := fun q => (d₂ / (d₂ - c₂)) * (1 - linF c₁ d₂ q)
    have hw : ∀ q : ℝ × ℝ, w₀ q + w₁ q + w₂ q = 1 ∧ w₀ q • t.1 + w₁ q • t.2.1 + w₂ q • t.2.2 = q := by
      intro q
      refine ⟨by dsimp only [w₀, w₁, w₂, linF]; field_simp; ring, ?_⟩
      ext
      · simp only [t, w₀, w₁, w₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
        exact div_mul_cancel₀ q.1 hc₁0
      · simp only [t, w₀, w₁, w₂, linF, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
        field_simp; ring
    obtain ⟨hHull, hInt⟩ := hBary2D t.1 t.2.1 t.2.2 w₀ w₁ w₂ hDet hw
    have hk₁ : 0 < c₂ / (d₂ - c₂) := div_pos hc₂ hsub
    have hk₂ : 0 < d₂ / (d₂ - c₂) := div_pos hd₂ hsub
    refine ⟨hDet, ?_, ?_⟩
    · ext q
      rw [hHull q]
      simp only [Set.mem_ofPred_eq, Qplus]
      constructor
      · rintro ⟨hw₀, hw₁, hw₂⟩
        have hq2_eq : q.2 = w₁ q * d₂ + w₂ q * c₂ := by
          have := congrArg Prod.snd (hw q).2.symm; simpa [t] using this
        have hq2_nn : 0 ≤ q.2 := by rw [hq2_eq]; positivity
        have hq1_nn : 0 ≤ q.1 := (hDivNonneg hc₁).mp hw₀
        have hf1 : 0 ≤ linF c₁ c₂ q - 1 := (hMulNonnegLeft hk₁).mp hw₁
        have hf2 : 0 ≤ 1 - linF c₁ d₂ q := (hMulNonnegLeft hk₂).mp hw₂
        exact ⟨⟨hq1_nn, hq2_nn⟩, by linarith, by linarith⟩
      · rintro ⟨⟨hq1, _⟩, hf1, hf2⟩
        exact ⟨(hDivNonneg hc₁).mpr hq1,
               (hMulNonnegLeft hk₁).mpr (by linarith),
               (hMulNonnegLeft hk₂).mpr (by linarith)⟩
    · intro q hq
      obtain ⟨hw₀, hw₁, hw₂⟩ := hInt q hq
      have hq2_eq : q.2 = w₁ q * d₂ + w₂ q * c₂ := by
        have := congrArg Prod.snd (hw q).2.symm; simpa [t] using this
      have hq2_nn : 0 ≤ q.2 := by rw [hq2_eq]; positivity
      have hq1_pos : 0 < q.1 := (hDivPos hc₁).mp hw₀
      have hf1 : 0 < linF c₁ c₂ q - 1 := (hMulPosLeft hk₁).mp hw₁
      have hf2 : 0 < 1 - linF c₁ d₂ q := (hMulPosLeft hk₂).mp hw₂
      exact ⟨⟨le_of_lt hq1_pos, hq2_nn⟩, by linarith, by linarith⟩

  
  have hFamLR : ∀ (c₁ d₁ d₂ : ℝ), 0 < c₁ → c₁ < d₁ → 0 < d₂ →
      let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((c₁, 0), (d₁, 0), (0, d₂))
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 ∧
      triHull2D t = {q : ℝ × ℝ | q ∈ Qplus ∧ 1 ≤ linF c₁ d₂ q ∧ linF d₁ d₂ q ≤ 1} ∧
      triInt2D t ⊆ {q : ℝ × ℝ | q ∈ Qplus ∧ 1 < linF c₁ d₂ q ∧ linF d₁ d₂ q < 1} := by
    intro c₁ d₁ d₂ hc₁ hc₁d₁ hd₂ t
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hd₁ : 0 < d₁ := lt_trans hc₁ hc₁d₁
    have hd₁0 : d₁ ≠ 0 := ne_of_gt hd₁
    have hd₂0 : d₂ ≠ 0 := ne_of_gt hd₂
    have hsub : 0 < d₁ - c₁ := sub_pos.mpr hc₁d₁
    have hsub0 : d₁ - c₁ ≠ 0 := ne_of_gt hsub
    have hDet : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
      have hEq : det2D (t.2.1 - t.1) (t.2.2 - t.1) = (d₁ - c₁) * d₂ := by
        simp only [t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hEq]
      exact mul_ne_zero hsub0 hd₂0
    let w₀ : (ℝ × ℝ) → ℝ := fun q => (d₁ / (d₁ - c₁)) * (1 - linF d₁ d₂ q)
    let w₁ : (ℝ × ℝ) → ℝ := fun q => (c₁ / (d₁ - c₁)) * (linF c₁ d₂ q - 1)
    let w₂ : (ℝ × ℝ) → ℝ := fun q => q.2 / d₂
    have hw : ∀ q : ℝ × ℝ, w₀ q + w₁ q + w₂ q = 1 ∧ w₀ q • t.1 + w₁ q • t.2.1 + w₂ q • t.2.2 = q := by
      intro q
      refine ⟨by dsimp only [w₀, w₁, w₂, linF]; field_simp; ring, ?_⟩
      ext
      · simp only [t, w₀, w₁, w₂, linF, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
        field_simp; ring
      · simp only [t, w₀, w₁, w₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ q.2 hd₂0
    obtain ⟨hHull, hInt⟩ := hBary2D t.1 t.2.1 t.2.2 w₀ w₁ w₂ hDet hw
    have hk₀ : 0 < d₁ / (d₁ - c₁) := div_pos hd₁ hsub
    have hk₁ : 0 < c₁ / (d₁ - c₁) := div_pos hc₁ hsub
    refine ⟨hDet, ?_, ?_⟩
    · ext q
      rw [hHull q]
      simp only [Set.mem_ofPred_eq, Qplus]
      constructor
      · rintro ⟨hw₀, hw₁, hw₂⟩
        have hq1_eq : q.1 = w₀ q * c₁ + w₁ q * d₁ := by
          have := congrArg Prod.fst (hw q).2.symm; simpa [t] using this
        have hq1_nn : 0 ≤ q.1 := by rw [hq1_eq]; positivity
        have hq2_nn : 0 ≤ q.2 := (hDivNonneg hd₂).mp hw₂
        have hf0 : 0 ≤ 1 - linF d₁ d₂ q := (hMulNonnegLeft hk₀).mp hw₀
        have hf1 : 0 ≤ linF c₁ d₂ q - 1 := (hMulNonnegLeft hk₁).mp hw₁
        exact ⟨⟨hq1_nn, hq2_nn⟩, by linarith, by linarith⟩
      · rintro ⟨⟨_, hq2⟩, hf1, hf0⟩
        exact ⟨(hMulNonnegLeft hk₀).mpr (by linarith),
               (hMulNonnegLeft hk₁).mpr (by linarith),
               (hDivNonneg hd₂).mpr hq2⟩
    · intro q hq
      obtain ⟨hw₀, hw₁, hw₂⟩ := hInt q hq
      have hq1_eq : q.1 = w₀ q * c₁ + w₁ q * d₁ := by
        have := congrArg Prod.fst (hw q).2.symm; simpa [t] using this
      have hq1_nn : 0 ≤ q.1 := by rw [hq1_eq]; positivity
      have hq2_pos : 0 < q.2 := (hDivPos hd₂).mp hw₂
      have hf0 : 0 < 1 - linF d₁ d₂ q := (hMulPosLeft hk₀).mp hw₀
      have hf1 : 0 < linF c₁ d₂ q - 1 := (hMulPosLeft hk₁).mp hw₁
      exact ⟨⟨hq1_nn, le_of_lt hq2_pos⟩, by linarith, by linarith⟩

  
  have hFamMirUL : ∀ (c₁ d₁ c₂ : ℝ), 0 < c₁ → c₁ < d₁ → 0 < c₂ →
      let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((0, c₂), (d₁, 0), (c₁, 0))
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 ∧
      triHull2D t = {q : ℝ × ℝ | q ∈ Qplus ∧ 1 ≤ linF c₁ c₂ q ∧ linF d₁ c₂ q ≤ 1} ∧
      triInt2D t ⊆ {q : ℝ × ℝ | q ∈ Qplus ∧ 1 < linF c₁ c₂ q ∧ linF d₁ c₂ q < 1} := by
    intro c₁ d₁ c₂ hc₁ hc₁d₁ hc₂ t
    have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
    have hd₁ : 0 < d₁ := lt_trans hc₁ hc₁d₁
    have hd₁0 : d₁ ≠ 0 := ne_of_gt hd₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    have hsub : 0 < d₁ - c₁ := sub_pos.mpr hc₁d₁
    have hsub0 : d₁ - c₁ ≠ 0 := ne_of_gt hsub
    have hDet : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
      have hEq : det2D (t.2.1 - t.1) (t.2.2 - t.1) = -((d₁ - c₁) * c₂) := by
        simp only [t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hEq]
      exact neg_ne_zero.mpr (mul_ne_zero hsub0 hc₂0)
    let w₀ : (ℝ × ℝ) → ℝ := fun q => q.2 / c₂
    let w₁ : (ℝ × ℝ) → ℝ := fun q => (c₁ / (d₁ - c₁)) * (linF c₁ c₂ q - 1)
    let w₂ : (ℝ × ℝ) → ℝ := fun q => (d₁ / (d₁ - c₁)) * (1 - linF d₁ c₂ q)
    have hw : ∀ q : ℝ × ℝ, w₀ q + w₁ q + w₂ q = 1 ∧ w₀ q • t.1 + w₁ q • t.2.1 + w₂ q • t.2.2 = q := by
      intro q
      refine ⟨by dsimp only [w₀, w₁, w₂, linF]; field_simp; ring, ?_⟩
      ext
      · simp only [t, w₀, w₁, w₂, linF, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add]
        field_simp; ring
      · simp only [t, w₀, w₁, w₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
        exact div_mul_cancel₀ q.2 hc₂0
    obtain ⟨hHull, hInt⟩ := hBary2D t.1 t.2.1 t.2.2 w₀ w₁ w₂ hDet hw
    have hk₁ : 0 < c₁ / (d₁ - c₁) := div_pos hc₁ hsub
    have hk₂ : 0 < d₁ / (d₁ - c₁) := div_pos hd₁ hsub
    refine ⟨hDet, ?_, ?_⟩
    · ext q
      rw [hHull q]
      simp only [Set.mem_ofPred_eq, Qplus]
      constructor
      · rintro ⟨hw₀, hw₁, hw₂⟩
        have hq1_eq : q.1 = w₁ q * d₁ + w₂ q * c₁ := by
          have := congrArg Prod.fst (hw q).2.symm; simpa [t] using this
        have hq1_nn : 0 ≤ q.1 := by rw [hq1_eq]; positivity
        have hq2_nn : 0 ≤ q.2 := (hDivNonneg hc₂).mp hw₀
        have hf1 : 0 ≤ linF c₁ c₂ q - 1 := (hMulNonnegLeft hk₁).mp hw₁
        have hf2 : 0 ≤ 1 - linF d₁ c₂ q := (hMulNonnegLeft hk₂).mp hw₂
        exact ⟨⟨hq1_nn, hq2_nn⟩, by linarith, by linarith⟩
      · rintro ⟨⟨_, hq2⟩, hf1, hf2⟩
        exact ⟨(hDivNonneg hc₂).mpr hq2,
               (hMulNonnegLeft hk₁).mpr (by linarith),
               (hMulNonnegLeft hk₂).mpr (by linarith)⟩
    · intro q hq
      obtain ⟨hw₀, hw₁, hw₂⟩ := hInt q hq
      have hq1_eq : q.1 = w₁ q * d₁ + w₂ q * c₁ := by
        have := congrArg Prod.fst (hw q).2.symm; simpa [t] using this
      have hq1_nn : 0 ≤ q.1 := by rw [hq1_eq]; positivity
      have hq2_pos : 0 < q.2 := (hDivPos hc₂).mp hw₀
      have hf1 : 0 < linF c₁ c₂ q - 1 := (hMulPosLeft hk₁).mp hw₁
      have hf2 : 0 < 1 - linF d₁ c₂ q := (hMulPosLeft hk₂).mp hw₂
      exact ⟨⟨hq1_nn, le_of_lt hq2_pos⟩, by linarith, by linarith⟩

  
  have hFamMirLR : ∀ (d₁ c₂ d₂ : ℝ), 0 < d₁ → 0 < c₂ → c₂ < d₂ →
      let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((0, c₂), (0, d₂), (d₁, 0))
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 ∧
      triHull2D t = {q : ℝ × ℝ | q ∈ Qplus ∧ 1 ≤ linF d₁ c₂ q ∧ linF d₁ d₂ q ≤ 1} ∧
      triInt2D t ⊆ {q : ℝ × ℝ | q ∈ Qplus ∧ 1 < linF d₁ c₂ q ∧ linF d₁ d₂ q < 1} := by
    intro d₁ c₂ d₂ hd₁ hc₂ hc₂d₂ t
    have hd₁0 : d₁ ≠ 0 := ne_of_gt hd₁
    have hc₂0 : c₂ ≠ 0 := ne_of_gt hc₂
    have hd₂ : 0 < d₂ := lt_trans hc₂ hc₂d₂
    have hd₂0 : d₂ ≠ 0 := ne_of_gt hd₂
    have hsub : 0 < d₂ - c₂ := sub_pos.mpr hc₂d₂
    have hsub0 : d₂ - c₂ ≠ 0 := ne_of_gt hsub
    have hDet : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
      have hEq : det2D (t.2.1 - t.1) (t.2.2 - t.1) = -(d₁ * (d₂ - c₂)) := by
        simp only [t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hEq]
      exact neg_ne_zero.mpr (mul_ne_zero hd₁0 hsub0)
    let w₀ : (ℝ × ℝ) → ℝ := fun q => (d₂ / (d₂ - c₂)) * (1 - linF d₁ d₂ q)
    let w₁ : (ℝ × ℝ) → ℝ := fun q => (c₂ / (d₂ - c₂)) * (linF d₁ c₂ q - 1)
    let w₂ : (ℝ × ℝ) → ℝ := fun q => q.1 / d₁
    have hw : ∀ q : ℝ × ℝ, w₀ q + w₁ q + w₂ q = 1 ∧ w₀ q • t.1 + w₁ q • t.2.1 + w₂ q • t.2.2 = q := by
      intro q
      refine ⟨by dsimp only [w₀, w₁, w₂, linF]; field_simp; ring, ?_⟩
      ext
      · simp only [t, w₀, w₁, w₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ q.1 hd₁0
      · simp only [t, w₀, w₁, w₂, linF, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
        field_simp; ring
    obtain ⟨hHull, hInt⟩ := hBary2D t.1 t.2.1 t.2.2 w₀ w₁ w₂ hDet hw
    have hk₀ : 0 < d₂ / (d₂ - c₂) := div_pos hd₂ hsub
    have hk₁ : 0 < c₂ / (d₂ - c₂) := div_pos hc₂ hsub
    refine ⟨hDet, ?_, ?_⟩
    · ext q
      rw [hHull q]
      simp only [Set.mem_ofPred_eq, Qplus]
      constructor
      · rintro ⟨hw₀, hw₁, hw₂⟩
        have hq2_eq : q.2 = w₀ q * c₂ + w₁ q * d₂ := by
          have := congrArg Prod.snd (hw q).2.symm; simpa [t] using this
        have hq2_nn : 0 ≤ q.2 := by rw [hq2_eq]; positivity
        have hq1_nn : 0 ≤ q.1 := (hDivNonneg hd₁).mp hw₂
        have hf0 : 0 ≤ 1 - linF d₁ d₂ q := (hMulNonnegLeft hk₀).mp hw₀
        have hf1 : 0 ≤ linF d₁ c₂ q - 1 := (hMulNonnegLeft hk₁).mp hw₁
        exact ⟨⟨hq1_nn, hq2_nn⟩, by linarith, by linarith⟩
      · rintro ⟨⟨hq1, _⟩, hf1, hf0⟩
        exact ⟨(hMulNonnegLeft hk₀).mpr (by linarith),
               (hMulNonnegLeft hk₁).mpr (by linarith),
               (hDivNonneg hd₁).mpr hq1⟩
    · intro q hq
      obtain ⟨hw₀, hw₁, hw₂⟩ := hInt q hq
      have hq2_eq : q.2 = w₀ q * c₂ + w₁ q * d₂ := by
        have := congrArg Prod.snd (hw q).2.symm; simpa [t] using this
      have hq2_nn : 0 ≤ q.2 := by rw [hq2_eq]; positivity
      have hq1_pos : 0 < q.1 := (hDivPos hd₁).mp hw₂
      have hf0 : 0 < 1 - linF d₁ d₂ q := (hMulPosLeft hk₀).mp hw₀
      have hf1 : 0 < linF d₁ c₂ q - 1 := (hMulPosLeft hk₁).mp hw₁
      exact ⟨⟨le_of_lt hq1_pos, hq2_nn⟩, by linarith, by linarith⟩

  
  have hSegX : ∀ {r s : ℝ} {q : ℝ × ℝ}, 0 ≤ r → r < s →
      q.2 = 0 → r ≤ q.1 → q.1 ≤ s → q ∈ segment ℝ (r, (0 : ℝ)) (s, (0 : ℝ)) := by
    intro r s q _ hrs hq2 hrq hqs
    have hsr : s - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrs)
    let θ : ℝ := (q.1 - r) / (s - r)
    have hq_eq : q = (1 - θ) • (r, (0 : ℝ)) + θ • (s, (0 : ℝ)) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, θ]
        field_simp; ring
      · simp [hq2]
    rw [hq_eq]
    exact hMemSeg (r, 0) (s, 0) θ
      (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))

  have hSegY : ∀ {r s : ℝ} {q : ℝ × ℝ}, 0 ≤ r → r < s →
      q.1 = 0 → r ≤ q.2 → q.2 ≤ s → q ∈ segment ℝ ((0 : ℝ), r) ((0 : ℝ), s) := by
    intro r s q _ hrs hq1 hrq hqs
    have hsr : s - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrs)
    let θ : ℝ := (q.2 - r) / (s - r)
    have hq_eq : q = (1 - θ) • ((0 : ℝ), r) + θ • ((0 : ℝ), s) := by
      ext
      · simp [hq1]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, θ]
        field_simp; ring
    rw [hq_eq]
    exact hMemSeg (0, r) (0, s) θ
      (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))

  
  
  
  let mkAff : R3 → R3 → R3 → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun p₀ p₁ p₂ =>
    { toFun := fun q => q.1 • (p₁ - p₀) + q.2 • (p₂ - p₀) + p₀
      linear := (LinearMap.fst ℝ ℝ ℝ).smulRight (p₁ - p₀) +
                (LinearMap.snd ℝ ℝ ℝ).smulRight (p₂ - p₀)
      map_vadd' := fun q v => by
        simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smulRight_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, add_smul]
        abel }

  have hAffApply : ∀ (p₀ p₁ p₂ : R3) (q : ℝ × ℝ),
      mkAff p₀ p₁ p₂ q = q.1 • (p₁ - p₀) + q.2 • (p₂ - p₀) + p₀ :=
    fun _ _ _ _ => rfl

  have hAffInj : ∀ (p₀ p₁ p₂ : R3), ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      Function.Injective (mkAff p₀ p₁ p₂) := by
    intro p₀ p₁ p₂ hNC q₁ q₂ hEq
    have hSub : mkAff p₀ p₁ p₂ q₁ - mkAff p₀ p₁ p₂ q₂ = 0 := sub_eq_zero.mpr hEq
    have hLin : (q₁.1 - q₂.1) • (p₁ - p₀) + (q₁.2 - q₂.2) • (p₂ - p₀) = 0 := by
      rw [← hSub, hAffApply, hAffApply]; module
    have hy : q₁.2 = q₂.2 := by
      by_contra hne
      have hdy : q₁.2 - q₂.2 ≠ 0 := sub_ne_zero.mpr hne
      let r : ℝ := -(q₁.1 - q₂.1) / (q₁.2 - q₂.2)
      have hp₂_sub : p₂ - p₀ = r • (p₁ - p₀) := by
        have h1 : (q₁.2 - q₂.2) • (p₂ - p₀) = (-(q₁.1 - q₂.1)) • (p₁ - p₀) := by
          calc (q₁.2 - q₂.2) • (p₂ - p₀)
              = ((q₁.1 - q₂.1) • (p₁ - p₀) + (q₁.2 - q₂.2) • (p₂ - p₀)) -
                  (q₁.1 - q₂.1) • (p₁ - p₀) := by abel
            _ = 0 - (q₁.1 - q₂.1) • (p₁ - p₀) := by rw [hLin]
            _ = (-(q₁.1 - q₂.1)) • (p₁ - p₀) := by module
        calc p₂ - p₀
            = (q₁.2 - q₂.2)⁻¹ • ((q₁.2 - q₂.2) • (p₂ - p₀)) := (inv_smul_smul₀ hdy _).symm
          _ = (q₁.2 - q₂.2)⁻¹ • ((-(q₁.1 - q₂.1)) • (p₁ - p₀)) := by rw [h1]
          _ = r • (p₁ - p₀) := by rw [smul_smul]; dsimp only [r]; rw [div_eq_inv_mul]
      have hp₂ : p₂ = r • (p₁ - p₀) + p₀ := eq_add_of_sub_eq hp₂_sub
      apply hNC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, p₁ - p₀, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r, by simp [vadd_eq_add, hp₂]⟩
    have hx : q₁.1 = q₂.1 := by
      by_contra hne
      rw [hy, sub_self, zero_smul, add_zero] at hLin
      rcases smul_eq_zero.mp hLin with hdx | hp10
      · exact hne (sub_eq_zero.mp hdx)
      · have hp₁ : p₁ = p₀ := sub_eq_zero.mp hp10
        have hSet : ({p₀, p₁, p₂} : Set R3) = {p₀, p₂} := by ext z; simp [hp₁]
        exact hNC (hSet ▸ collinear_pair ℝ p₀ p₂)
    exact Prod.ext hx hy

  let mapTri : ((ℝ × ℝ) →ᵃ[ℝ] R3) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 × R3 × R3 :=
    fun ι t => (ι t.1, ι t.2.1, ι t.2.2)

  have hMapVerts : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      surfTriVerts (mapTri ι t) = ι '' ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by
    intro ι t
    simp only [surfTriVerts, mapTri, Set.image_insert_eq, Set.image_singleton]

  have hMapSeg : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (u v : ℝ × ℝ),
      segment ℝ (ι u) (ι v) = ι '' segment ℝ u v := by
    intro ι u v
    rw [← convexHull_pair, ← convexHull_pair, AffineMap.image_convexHull, Set.image_pair]

  have hMapHull : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      surfTriHull (mapTri ι t) = ι '' triHull2D t := by
    intro ι t
    rw [surfTriHull, hMapVerts, ← AffineMap.image_convexHull, triHull2D]

  have hMapEdges : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      surfTriEdges (mapTri ι t) = ι '' triEdges2D t := by
    intro ι t
    simp only [surfTriEdges, triEdges2D, mapTri, Set.image_union, hMapSeg]

  have hMapOpen : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3), Function.Injective ι →
      ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        surfTriOpen (mapTri ι t) = ι '' triInt2D t := by
    intro ι hInj t
    rw [surfTriOpen, triInt2D, Set.image_sdiff hInj, hMapHull, hMapEdges]

  have hDetNeZeroNonCollinear : ∀ (p₀ p₁ p₂ : R3), ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
        ¬ Collinear ℝ (surfTriVerts (mapTri (mkAff p₀ p₁ p₂) t)) := by
    intro p₀ p₁ p₂ hNC t hDet hCol
    let ι := mkAff p₀ p₁ p₂
    have hInj : Function.Injective ι := hAffInj p₀ p₁ p₂ hNC
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
    rcases hCol with ⟨z₀, w, hCol⟩
    obtain ⟨r₀, hr₀⟩ := hCol (ι t.1) (by simp [surfTriVerts, mapTri, ι])
    obtain ⟨r₁, hr₁⟩ := hCol (ι t.2.1) (by simp [surfTriVerts, mapTri, ι])
    obtain ⟨r₂, hr₂⟩ := hCol (ι t.2.2) (by simp [surfTriVerts, mapTri, ι])
    simp only [vadd_eq_add] at hr₀ hr₁ hr₂
    by_cases hr10 : r₁ = r₀
    · have ht : t.2.1 = t.1 := hInj (by rw [hr₁, hr₀, hr10])
      exact hDet (by rw [ht, sub_self]; simp [det2D])
    · have hdr : r₁ - r₀ ≠ 0 := sub_ne_zero.mpr hr10
      let lam : ℝ := (r₂ - r₀) / (r₁ - r₀)
      have hComb : ι ((1 - lam) • t.1 + lam • t.2.1) = ι t.2.2 := by
        have hAffComb : ι ((1 - lam) • t.1 + lam • t.2.1) =
            (1 - lam) • ι t.1 + lam • ι t.2.1 := by
          dsimp only [ι]
          rw [hAffApply, hAffApply, hAffApply]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          module
        rw [hAffComb, hr₀, hr₁, hr₂]
        have hCoeff1 : (1 - lam) * r₀ + lam * r₁ = r₂ := by
          dsimp only [lam]; field_simp; ring
        have hCoeff2 : (1 - lam) + lam = 1 := by ring
        calc (1 - lam) • (r₀ • w + z₀) + lam • (r₁ • w + z₀)
            = ((1 - lam) * r₀ + lam * r₁) • w + ((1 - lam) + lam) • z₀ := by module
          _ = r₂ • w + z₀ := by rw [hCoeff1, hCoeff2, one_smul]
      have ht22 : t.2.2 = (1 - lam) • t.1 + lam • t.2.1 := (hInj hComb).symm
      have hDetZero : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        rw [ht22]
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      exact hDet hDetZero

  
  
  
  intro p₀ p₁ p₂ α₁ β₁ α₂ β₂ diag hNC hα₁ hα₁β₁ hβ₁ hα₂ hα₂β₂ hβ₂
    a₁ b₁ a₂ b₂ T_apex S₁ S₂ B₁ B₂ L₅

  have hβ₁_pos : 0 < β₁ := lt_trans hα₁ hα₁β₁
  have hβ₂_pos : 0 < β₂ := lt_trans hα₂ hα₂β₂
  have hα₁_lt1 : α₁ < 1 := lt_trans hα₁β₁ hβ₁
  have hα₂_lt1 : α₂ < 1 := lt_trans hα₂β₂ hβ₂

  let q₀ : ℝ × ℝ := (0, 0)
  let q₁ : ℝ × ℝ := (1, 0)
  let q₂ : ℝ × ℝ := (0, 1)
  let u₁ : ℝ × ℝ := (α₁, 0)
  let v₁ : ℝ × ℝ := (β₁, 0)
  let u₂ : ℝ × ℝ := (0, α₂)
  let v₂ : ℝ × ℝ := (0, β₂)

  let T2_apex : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q₀, u₁, u₂)
  let S2_1 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := if diag then (u₁, v₁, v₂) else (u₂, v₂, v₁)
  let S2_2 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := if diag then (u₁, v₂, u₂) else (u₂, v₁, u₁)
  let B2_1 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (v₁, q₁, q₂)
  let B2_2 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (v₁, q₂, v₂)

  let F₁ : (ℝ × ℝ) → ℝ := linF α₁ α₂
  let F₂ : (ℝ × ℝ) → ℝ := if diag then linF α₁ β₂ else linF β₁ α₂
  let F₃ : (ℝ × ℝ) → ℝ := linF β₁ β₂
  let F₄ : (ℝ × ℝ) → ℝ := linF β₁ 1
  let F₅ : (ℝ × ℝ) → ℝ := linF 1 1

  have hF₂_false : diag = false → F₂ = linF β₁ α₂ := fun hd => by simp [F₂, hd]
  have hF₂_true : diag = true → F₂ = linF α₁ β₂ := fun hd => by simp [F₂, hd]
  have hS21_false : diag = false → S2_1 = (u₂, v₂, v₁) := fun hd => by simp [S2_1, hd]
  have hS21_true : diag = true → S2_1 = (u₁, v₁, v₂) := fun hd => by simp [S2_1, hd]
  have hS22_false : diag = false → S2_2 = (u₂, v₁, u₁) := fun hd => by simp [S2_2, hd]
  have hS22_true : diag = true → S2_2 = (u₁, v₂, u₂) := fun hd => by simp [S2_2, hd]

  have hChain : ∀ q ∈ Qplus,
      F₅ q ≤ F₄ q ∧ F₄ q ≤ F₃ q ∧ F₃ q ≤ F₂ q ∧ F₂ q ≤ F₁ q := by
    intro q hq
    refine ⟨hLinF_anti hβ₁_pos (le_of_lt hβ₁) zero_lt_one le_rfl hq,
            hLinF_anti hβ₁_pos le_rfl hβ₂_pos (le_of_lt hβ₂) hq, ?_, ?_⟩
    · cases hd : diag
      · rw [hF₂_false hd]; exact hLinF_anti hβ₁_pos le_rfl hα₂ (le_of_lt hα₂β₂) hq
      · rw [hF₂_true hd]; exact hLinF_anti hα₁ (le_of_lt hα₁β₁) hβ₂_pos le_rfl hq
    · cases hd : diag
      · rw [hF₂_false hd]; exact hLinF_anti hα₁ (le_of_lt hα₁β₁) hα₂ le_rfl hq
      · rw [hF₂_true hd]; exact hLinF_anti hα₁ le_rfl hα₂ (le_of_lt hα₂β₂) hq

  
  obtain ⟨_, hHull_parent, _⟩ := hFamApex 1 1 zero_lt_one zero_lt_one
  obtain ⟨hDet_T, hHull_T, hInt_T⟩ := hFamApex α₁ α₂ hα₁ hα₂
  obtain ⟨_, hHull_qv, _⟩ := hFamApex β₁ β₂ hβ₁_pos hβ₂_pos
  obtain ⟨hDet_B2, hHull_B2, hInt_B2⟩ := hFamUL β₁ β₂ 1 hβ₁_pos hβ₂_pos hβ₂
  obtain ⟨hDet_B1, hHull_B1, hInt_B1⟩ := hFamLR β₁ 1 1 hβ₁_pos hβ₁ zero_lt_one
  obtain ⟨_, hHull_uqu, _⟩ := hFamUL α₁ α₂ 1 hα₁ hα₂ hα₂_lt1
  obtain ⟨_, hHull_uqq, _⟩ := hFamLR α₁ 1 1 hα₁ hα₁_lt1 zero_lt_one

  have hSpec_S2 : det2D (S2_2.2.1 - S2_2.1) (S2_2.2.2 - S2_2.1) ≠ 0 ∧
      triHull2D S2_2 = {q : ℝ × ℝ | q ∈ Qplus ∧ 1 ≤ F₁ q ∧ F₂ q ≤ 1} ∧
      triInt2D S2_2 ⊆ {q : ℝ × ℝ | q ∈ Qplus ∧ 1 < F₁ q ∧ F₂ q < 1} := by
    cases hd : diag
    · rw [hS22_false hd, hF₂_false hd]
      exact hFamMirUL α₁ β₁ α₂ hα₁ hα₁β₁ hα₂
    · rw [hS22_true hd, hF₂_true hd]
      exact hFamUL α₁ α₂ β₂ hα₁ hα₂ hα₂β₂
  obtain ⟨hDet_S2, hHull_S2, hInt_S2⟩ := hSpec_S2

  have hSpec_S1 : det2D (S2_1.2.1 - S2_1.1) (S2_1.2.2 - S2_1.1) ≠ 0 ∧
      triHull2D S2_1 = {q : ℝ × ℝ | q ∈ Qplus ∧ 1 ≤ F₂ q ∧ F₃ q ≤ 1} ∧
      triInt2D S2_1 ⊆ {q : ℝ × ℝ | q ∈ Qplus ∧ 1 < F₂ q ∧ F₃ q < 1} := by
    cases hd : diag
    · rw [hS21_false hd, hF₂_false hd]
      exact hFamMirLR β₁ α₂ β₂ hβ₁_pos hα₂ hα₂β₂
    · rw [hS21_true hd, hF₂_true hd]
      exact hFamLR α₁ β₁ β₂ hα₁ hα₁β₁ hβ₂_pos
  obtain ⟨hDet_S1, hHull_S1, hInt_S1⟩ := hSpec_S1

  
  have hDisj2D : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂))
      [T2_apex, S2_1, S2_2, B2_1, B2_2] := by
    rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, List.pairwise_singleton _ _⟩⟩⟩⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> rw [Set.disjoint_left] <;> intro q hq1 hq2
      · obtain ⟨hq, hf1⟩ := hInt_T hq1; obtain ⟨_, hf2, _⟩ := hInt_S1 hq2
        linarith [(hChain q hq).2.2.2]
      · obtain ⟨hq, hf1⟩ := hInt_T hq1; obtain ⟨_, hf1', _⟩ := hInt_S2 hq2
        linarith
      · obtain ⟨hq, hf1⟩ := hInt_T hq1; obtain ⟨_, hf4, _⟩ := hInt_B1 hq2
        have hc := hChain q hq; linarith [hc.2.1, hc.2.2.1, hc.2.2.2]
      · obtain ⟨hq, hf1⟩ := hInt_T hq1; obtain ⟨_, hf3, _⟩ := hInt_B2 hq2
        have hc := hChain q hq; linarith [hc.2.2.1, hc.2.2.2]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> rw [Set.disjoint_left] <;> intro q hq1 hq2
      · obtain ⟨_, hf2, _⟩ := hInt_S1 hq1; obtain ⟨_, _, hf2'⟩ := hInt_S2 hq2
        linarith
      · obtain ⟨hq, _, hf3⟩ := hInt_S1 hq1; obtain ⟨_, hf4, _⟩ := hInt_B1 hq2
        linarith [(hChain q hq).2.1]
      · obtain ⟨_, _, hf3⟩ := hInt_S1 hq1; obtain ⟨_, hf3', _⟩ := hInt_B2 hq2
        linarith
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rw [Set.disjoint_left] <;> intro q hq1 hq2
      · obtain ⟨hq, _, hf2⟩ := hInt_S2 hq1; obtain ⟨_, hf4, _⟩ := hInt_B1 hq2
        have hc := hChain q hq; linarith [hc.2.1, hc.2.2.1]
      · obtain ⟨hq, _, hf2⟩ := hInt_S2 hq1; obtain ⟨_, hf3, _⟩ := hInt_B2 hq2
        linarith [(hChain q hq).2.2.1]
    · intro t ht
      simp only [List.mem_singleton] at ht; subst ht
      rw [Set.disjoint_left]; intro q hq1 hq2
      obtain ⟨_, hf4, _⟩ := hInt_B1 hq1; obtain ⟨_, _, hf4'⟩ := hInt_B2 hq2
      linarith

  
  have hUnionFull2D : triHull2D (q₀, q₁, q₂) =
      triHull2D T2_apex ∪ (triHull2D S2_1 ∪ (triHull2D S2_2 ∪
        (triHull2D B2_1 ∪ triHull2D B2_2))) := by
    change triHull2D ((0, 0), (1, 0), (0, 1)) = _
    rw [hHull_parent, hHull_T, hHull_S1, hHull_S2, hHull_B1, hHull_B2]
    ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hq, hf5⟩
      rcases le_total (F₁ q) 1 with h1 | h1
      · exact Or.inl ⟨hq, h1⟩
      · rcases le_total (F₂ q) 1 with h2 | h2
        · exact Or.inr (Or.inr (Or.inl ⟨hq, h1, h2⟩))
        · rcases le_total (F₃ q) 1 with h3 | h3
          · exact Or.inr (Or.inl ⟨hq, h2, h3⟩)
          · rcases le_total (F₄ q) 1 with h4 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, h3, h4⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, h4, hf5⟩)))
    · rintro (⟨hq, h1⟩ | ⟨hq, _, h3⟩ | ⟨hq, _, h2⟩ | ⟨hq, _, h5⟩ | ⟨hq, _, h4⟩)
      · have hc := hChain q hq; exact ⟨hq, by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]⟩
      · have hc := hChain q hq; exact ⟨hq, by linarith [hc.1, hc.2.1]⟩
      · have hc := hChain q hq; exact ⟨hq, by linarith [hc.1, hc.2.1, hc.2.2.1]⟩
      · exact ⟨hq, h5⟩
      · have hc := hChain q hq; exact ⟨hq, by linarith [hc.1]⟩

  have hUnionApex2D : triHull2D T2_apex ∪ (triHull2D S2_1 ∪ triHull2D S2_2) =
      triHull2D (q₀, v₁, v₂) := by
    change _ = triHull2D ((0, 0), (β₁, 0), (0, β₂))
    rw [hHull_T, hHull_S1, hHull_S2, hHull_qv]
    ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hq, h1⟩ | ⟨hq, _, h3⟩ | ⟨hq, _, h2⟩)
      · have hc := hChain q hq; exact ⟨hq, by linarith [hc.2.2.1, hc.2.2.2]⟩
      · exact ⟨hq, h3⟩
      · have hc := hChain q hq; exact ⟨hq, by linarith [hc.2.2.1]⟩
    · rintro ⟨hq, h3⟩
      rcases le_total (F₁ q) 1 with h1 | h1
      · exact Or.inl ⟨hq, h1⟩
      · rcases le_total (F₂ q) 1 with h2 | h2
        · exact Or.inr (Or.inr ⟨hq, h1, h2⟩)
        · exact Or.inr (Or.inl ⟨hq, h2, h3⟩)

  have hUnionBase2D : (triHull2D B2_1 ∪ triHull2D B2_2) ∪ (triHull2D S2_1 ∪ triHull2D S2_2) =
      triHull2D (u₁, q₁, q₂) ∪ triHull2D (u₁, q₂, u₂) := by
    change _ = triHull2D ((α₁, 0), (1, 0), (0, 1)) ∪ triHull2D ((α₁, 0), (0, 1), (0, α₂))
    rw [hHull_B1, hHull_B2, hHull_S1, hHull_S2, hHull_uqq, hHull_uqu]
    ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    have hBand : ((q ∈ Qplus ∧ 1 ≤ F₄ q ∧ F₅ q ≤ 1) ∨ (q ∈ Qplus ∧ 1 ≤ F₃ q ∧ F₄ q ≤ 1)) ∨
        ((q ∈ Qplus ∧ 1 ≤ F₂ q ∧ F₃ q ≤ 1) ∨ (q ∈ Qplus ∧ 1 ≤ F₁ q ∧ F₂ q ≤ 1)) ↔
        (q ∈ Qplus ∧ 1 ≤ F₁ q ∧ F₅ q ≤ 1) := by
      constructor
      · rintro ((⟨hq, h4, h5⟩ | ⟨hq, h3, h4⟩) | (⟨hq, h2, h3⟩ | ⟨hq, h1, h2⟩))
        · have hc := hChain q hq; exact ⟨hq, by linarith [hc.2.1, hc.2.2.1, hc.2.2.2], h5⟩
        · have hc := hChain q hq; exact ⟨hq, by linarith [hc.2.2.1, hc.2.2.2], by linarith [hc.1]⟩
        · have hc := hChain q hq; exact ⟨hq, by linarith [hc.2.2.2], by linarith [hc.1, hc.2.1]⟩
        · have hc := hChain q hq; exact ⟨hq, h1, by linarith [hc.1, hc.2.1, hc.2.2.1]⟩
      · rintro ⟨hq, h1, h5⟩
        rcases le_total (F₂ q) 1 with h2 | h2
        · exact Or.inr (Or.inr ⟨hq, h1, h2⟩)
        · rcases le_total (F₃ q) 1 with h3 | h3
          · exact Or.inr (Or.inl ⟨hq, h2, h3⟩)
          · rcases le_total (F₄ q) 1 with h4 | h4
            · exact Or.inl (Or.inr ⟨hq, h3, h4⟩)
            · exact Or.inl (Or.inl ⟨hq, h4, h5⟩)
    rw [hBand]
    constructor
    · rintro ⟨hq, h1, h5⟩
      rcases le_total (linF α₁ 1 q) 1 with hg | hg
      · exact Or.inr ⟨hq, h1, hg⟩
      · exact Or.inl ⟨hq, hg, h5⟩
    · rintro (⟨hq, hg, h5⟩ | ⟨hq, h1, hg⟩)
      · have hg1 : linF α₁ 1 q ≤ F₁ q := hLinF_anti hα₁ le_rfl hα₂ (le_of_lt hα₂_lt1) hq
        exact ⟨hq, by linarith, h5⟩
      · have h5g : F₅ q ≤ linF α₁ 1 q := hLinF_anti hα₁ (le_of_lt hα₁_lt1) zero_lt_one le_rfl hq
        exact ⟨hq, h1, by linarith⟩

  
  let verts2D : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Set (ℝ × ℝ) :=
    fun t => {t.1, t.2.1, t.2.2}

  have hRevInter2D : ∀ t₁ t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      convexHull ℝ (verts2D t₁ ∩ verts2D t₂) ⊆ triHull2D t₁ ∩ triHull2D t₂ :=
    fun _ _ => Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right)

  have hPair_T_S2 : triHull2D T2_apex ∩ triHull2D S2_2 =
      convexHull ℝ (verts2D T2_apex ∩ verts2D S2_2) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_T] at hq1; rw [hHull_S2] at hq2
    have hEq1 : linF α₁ α₂ q = 1 := by dsimp only [F₁] at hq1 hq2; linarith [hq1.2, hq2.2.1]
    have hseg := hLinF_eq_one_mem_seg hα₁ hα₂ hq1.1 hEq1
    rw [← convexHull_pair] at hseg
    refine convexHull_mono ?_ hseg
    rintro z (hz | hz) <;> rw [hz] <;> cases hd : diag <;>
      simp [verts2D, T2_apex, S2_2, hd, u₁, u₂]

  have hPair_T_S1 : triHull2D T2_apex ∩ triHull2D S2_1 =
      convexHull ℝ (verts2D T2_apex ∩ verts2D S2_1) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_T] at hq1; rw [hHull_S1] at hq2
    have hc := hChain q hq1.1
    have hEq1 : linF α₁ α₂ q = 1 := by dsimp only [F₁] at hc; linarith [hq1.2, hq2.2.1, hc.2.2.2]
    have hEq2 : F₂ q = 1 := by linarith [hq1.2, hq2.2.1, hc.2.2.2]
    cases hd : diag
    · rw [hF₂_false hd] at hEq2
      have hq_eq : q = u₂ :=
        hLinF_same2 hα₁ hβ₁_pos (ne_of_lt hα₁β₁) hα₂ hEq1 hEq2
      rw [hq_eq, hS21_false hd]
      exact subset_convexHull ℝ _ (by simp [verts2D, T2_apex])
    · rw [hF₂_true hd] at hEq2
      have hq_eq : q = u₁ :=
        hLinF_same1 hα₁ hα₂ hβ₂_pos (ne_of_lt hα₂β₂) hEq1 hEq2
      rw [hq_eq, hS21_true hd]
      exact subset_convexHull ℝ _ (by simp [verts2D, T2_apex])

  have hPair_T_B2 : triHull2D T2_apex ∩ triHull2D B2_2 =
      convexHull ℝ (verts2D T2_apex ∩ verts2D B2_2) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_T] at hq1; rw [hHull_B2] at hq2
    exact False.elim (hLinF_both_lt hα₁ hα₁β₁ hα₂ hα₂β₂ hq1.1 hq1.2 hq2.2.1)

  have hPair_T_B1 : triHull2D T2_apex ∩ triHull2D B2_1 =
      convexHull ℝ (verts2D T2_apex ∩ verts2D B2_1) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_T] at hq1; rw [hHull_B1] at hq2
    have hc := hChain q hq1.1
    exact False.elim (hLinF_both_lt hα₁ hα₁β₁ hα₂ hα₂β₂ hq1.1 hq1.2 (le_trans hq2.2.1 hc.2.1))

  have hPair_S2_S1 : triHull2D S2_2 ∩ triHull2D S2_1 =
      convexHull ℝ (verts2D S2_2 ∩ verts2D S2_1) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_S2] at hq1; rw [hHull_S1] at hq2
    have hEq2 : F₂ q = 1 := by linarith [hq1.2.2, hq2.2.1]
    cases hd : diag
    · rw [hF₂_false hd] at hEq2
      have hseg := hLinF_eq_one_mem_seg hβ₁_pos hα₂ hq1.1 hEq2
      rw [← convexHull_pair] at hseg
      rw [hS22_false hd, hS21_false hd]
      refine convexHull_mono ?_ hseg
      rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, v₁, u₂]
    · rw [hF₂_true hd] at hEq2
      have hseg := hLinF_eq_one_mem_seg hα₁ hβ₂_pos hq1.1 hEq2
      rw [← convexHull_pair] at hseg
      rw [hS22_true hd, hS21_true hd]
      refine convexHull_mono ?_ hseg
      rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, u₁, v₂]

  have hPair_S1_B2 : triHull2D S2_1 ∩ triHull2D B2_2 =
      convexHull ℝ (verts2D S2_1 ∩ verts2D B2_2) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_S1] at hq1; rw [hHull_B2] at hq2
    have hEq3 : linF β₁ β₂ q = 1 := by dsimp only [F₃] at hq1; linarith [hq1.2.2, hq2.2.1]
    have hseg := hLinF_eq_one_mem_seg hβ₁_pos hβ₂_pos hq1.1 hEq3
    rw [← convexHull_pair] at hseg
    refine convexHull_mono ?_ hseg
    rintro z (hz | hz) <;> rw [hz] <;> cases hd : diag <;>
      simp [verts2D, S2_1, B2_2, hd, v₁, v₂]

  have hPair_S1_B1 : triHull2D S2_1 ∩ triHull2D B2_1 =
      convexHull ℝ (verts2D S2_1 ∩ verts2D B2_1) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_S1] at hq1; rw [hHull_B1] at hq2
    have hc := hChain q hq1.1
    have hEq3 : linF β₁ β₂ q = 1 := by
      dsimp only [F₃, F₄] at hq1 hq2 hc; linarith [hq1.2.2, hq2.2.1, hc.2.1]
    have hEq4 : linF β₁ 1 q = 1 := by
      dsimp only [F₃, F₄] at hq1 hq2 hc; linarith [hq1.2.2, hq2.2.1, hc.2.1]
    have hq_eq : q = v₁ :=
      hLinF_same1 hβ₁_pos hβ₂_pos zero_lt_one (ne_of_lt hβ₂) hEq3 hEq4
    rw [hq_eq]
    exact subset_convexHull ℝ _ (by cases hd : diag <;> simp [verts2D, S2_1, B2_1, hd, v₁])

  have hPair_S2_B2 : triHull2D S2_2 ∩ triHull2D B2_2 =
      convexHull ℝ (verts2D S2_2 ∩ verts2D B2_2) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_S2] at hq1; rw [hHull_B2] at hq2
    have hc := hChain q hq1.1
    have hEq2 : F₂ q = 1 := by linarith [hq1.2.2, hq2.2.1, hc.2.2.1]
    have hEq3 : linF β₁ β₂ q = 1 := by
      dsimp only [F₃] at hc; linarith [hq1.2.2, hq2.2.1, hc.2.2.1]
    cases hd : diag
    · rw [hF₂_false hd] at hEq2
      have hq_eq : q = v₁ :=
        hLinF_same1 hβ₁_pos hα₂ hβ₂_pos (ne_of_lt hα₂β₂) hEq2 hEq3
      rw [hq_eq, hS22_false hd]
      exact subset_convexHull ℝ _ (by simp [verts2D, B2_2])
    · rw [hF₂_true hd] at hEq2
      have hq_eq : q = v₂ :=
        hLinF_same2 hα₁ hβ₁_pos (ne_of_lt hα₁β₁) hβ₂_pos hEq2 hEq3
      rw [hq_eq, hS22_true hd]
      exact subset_convexHull ℝ _ (by simp [verts2D, B2_2])

  have hPair_S2_B1 : triHull2D S2_2 ∩ triHull2D B2_1 =
      convexHull ℝ (verts2D S2_2 ∩ verts2D B2_1) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_S2] at hq1; rw [hHull_B1] at hq2
    have hc := hChain q hq1.1
    have hEq2 : F₂ q = 1 := by linarith [hq1.2.2, hq2.2.1, hc.2.1, hc.2.2.1]
    have hEq3 : linF β₁ β₂ q = 1 := by
      dsimp only [F₃, F₄] at hq2 hc; linarith [hq1.2.2, hq2.2.1, hc.2.1, hc.2.2.1]
    have hEq4 : linF β₁ 1 q = 1 := by
      dsimp only [F₃, F₄] at hq2 hc; linarith [hq1.2.2, hq2.2.1, hc.2.1, hc.2.2.1]
    have hq_eq : q = v₁ :=
      hLinF_same1 hβ₁_pos hβ₂_pos zero_lt_one (ne_of_lt hβ₂) hEq3 hEq4
    cases hd : diag
    · rw [hq_eq, hS22_false hd]
      exact subset_convexHull ℝ _ (by simp [verts2D, B2_1])
    · exfalso
      rw [hq_eq, hF₂_true hd] at hEq2
      dsimp only [linF, v₁] at hEq2
      rw [zero_div, add_zero] at hEq2
      have hβ₁_eq : β₁ = α₁ := by
        calc β₁ = (β₁ / α₁) * α₁ := (div_mul_cancel₀ β₁ (ne_of_gt hα₁)).symm
          _ = α₁ := by rw [hEq2, one_mul]
      linarith

  have hPair_B2_B1 : triHull2D B2_2 ∩ triHull2D B2_1 =
      convexHull ℝ (verts2D B2_2 ∩ verts2D B2_1) := by
    apply Set.Subset.antisymm _ (hRevInter2D _ _)
    intro q ⟨hq1, hq2⟩
    rw [hHull_B2] at hq1; rw [hHull_B1] at hq2
    have hEq4 : linF β₁ 1 q = 1 := by linarith [hq1.2.2, hq2.2.1]
    have hseg := hLinF_eq_one_mem_seg hβ₁_pos zero_lt_one hq1.1 hEq4
    rw [← convexHull_pair] at hseg
    refine convexHull_mono ?_ hseg
    rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, B2_2, B2_1, v₁, q₂]

  have hPairAll2D : ∀ t₁ ∈ ([T2_apex, S2_1, S2_2, B2_1, B2_2] : List _),
      ∀ t₂ ∈ ([T2_apex, S2_1, S2_2, B2_1, B2_2] : List _),
        triHull2D t₁ ∩ triHull2D t₂ = convexHull ℝ (verts2D t₁ ∩ verts2D t₂) := by
    intro t₁ ht₁ t₂ ht₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
    rcases ht₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases ht₂ with rfl | rfl | rfl | rfl | rfl
    · rw [Set.inter_self, Set.inter_self]; rfl
    · exact hPair_T_S1
    · exact hPair_T_S2
    · exact hPair_T_B1
    · exact hPair_T_B2
    · rw [Set.inter_comm (triHull2D S2_1), Set.inter_comm (verts2D S2_1)]; exact hPair_T_S1
    · rw [Set.inter_self, Set.inter_self]; rfl
    · rw [Set.inter_comm (triHull2D S2_1), Set.inter_comm (verts2D S2_1)]; exact hPair_S2_S1
    · exact hPair_S1_B1
    · exact hPair_S1_B2
    · rw [Set.inter_comm (triHull2D S2_2), Set.inter_comm (verts2D S2_2)]; exact hPair_T_S2
    · exact hPair_S2_S1
    · rw [Set.inter_self, Set.inter_self]; rfl
    · exact hPair_S2_B1
    · exact hPair_S2_B2
    · rw [Set.inter_comm (triHull2D B2_1), Set.inter_comm (verts2D B2_1)]; exact hPair_T_B1
    · rw [Set.inter_comm (triHull2D B2_1), Set.inter_comm (verts2D B2_1)]; exact hPair_S1_B1
    · rw [Set.inter_comm (triHull2D B2_1), Set.inter_comm (verts2D B2_1)]; exact hPair_S2_B1
    · rw [Set.inter_self, Set.inter_self]; rfl
    · rw [Set.inter_comm (triHull2D B2_1), Set.inter_comm (verts2D B2_1)]; exact hPair_B2_B1
    · rw [Set.inter_comm (triHull2D B2_2), Set.inter_comm (verts2D B2_2)]; exact hPair_T_B2
    · rw [Set.inter_comm (triHull2D B2_2), Set.inter_comm (verts2D B2_2)]; exact hPair_S1_B2
    · rw [Set.inter_comm (triHull2D B2_2), Set.inter_comm (verts2D B2_2)]; exact hPair_S2_B2
    · exact hPair_B2_B1
    · rw [Set.inter_self, Set.inter_self]; rfl

  
  have hNotMemX : ∀ z : ℝ × ℝ, 0 < z.2 → z ∉ ({q₀, u₁, v₁, q₁} : Set (ℝ × ℝ)) := by
    rintro z hz (rfl | rfl | rfl | rfl) <;> simp [q₀, u₁, v₁, q₁] at hz

  have hNotMemY : ∀ z : ℝ × ℝ, 0 < z.1 → z ∉ ({q₀, u₂, v₂, q₂} : Set (ℝ × ℝ)) := by
    rintro z hz (rfl | rfl | rfl | rfl) <;> simp [q₀, u₂, v₂, q₂] at hz

  have hChainX_in_seg : ({q₀, u₁, v₁, q₁} : Set (ℝ × ℝ)) ⊆ segment ℝ q₀ q₁ := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact left_mem_segment ℝ q₀ q₁
    · exact hSegX le_rfl zero_lt_one rfl (le_of_lt hα₁) (le_of_lt hα₁_lt1)
    · exact hSegX le_rfl zero_lt_one rfl (le_of_lt hβ₁_pos) (le_of_lt hβ₁)
    · exact right_mem_segment ℝ q₀ q₁

  have hChainY_in_seg : ({q₀, u₂, v₂, q₂} : Set (ℝ × ℝ)) ⊆ segment ℝ q₀ q₂ := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact left_mem_segment ℝ q₀ q₂
    · exact hSegY le_rfl zero_lt_one rfl (le_of_lt hα₂) (le_of_lt hα₂_lt1)
    · exact hSegY le_rfl zero_lt_one rfl (le_of_lt hβ₂_pos) (le_of_lt hβ₂)
    · exact right_mem_segment ℝ q₀ q₂

  have hRevSeg2D : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ × ℝ) (C : Set (ℝ × ℝ)),
      C ⊆ segment ℝ u v →
      convexHull ℝ (verts2D t ∩ C) ⊆ triHull2D t ∩ segment ℝ u v := by
    intro t u v C hC
    refine Set.subset_inter (convexHull_mono Set.inter_subset_left) ?_
    exact convexHull_min (Set.inter_subset_right.trans hC) (convex_segment u v)

  have hPair_in_seg : ∀ u v : ℝ × ℝ, ({u, v} : Set (ℝ × ℝ)) ⊆ segment ℝ u v := by
    rintro u v z (hz | hz) <;> rw [hz]
    · exact left_mem_segment ℝ u v
    · exact right_mem_segment ℝ u v

  have hMemSegX_coords : ∀ {q : ℝ × ℝ}, q ∈ segment ℝ q₀ q₁ →
      q.2 = 0 ∧ 0 ≤ q.1 ∧ q.1 ≤ 1 := by
    intro q hq
    rw [segment_eq_image₂] at hq
    rcases hq with ⟨⟨u, v⟩, ⟨hu0, hv0, huv⟩, hq_eq⟩
    have h1 := congrArg Prod.fst hq_eq
    have h2 := congrArg Prod.snd hq_eq
    simp [q₀, q₁] at h1 h2
    exact ⟨h2.symm, by linarith, by linarith⟩

  have hMemSegY_coords : ∀ {q : ℝ × ℝ}, q ∈ segment ℝ q₀ q₂ →
      q.1 = 0 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := by
    intro q hq
    rw [segment_eq_image₂] at hq
    rcases hq with ⟨⟨u, v⟩, ⟨hu0, hv0, huv⟩, hq_eq⟩
    have h1 := congrArg Prod.fst hq_eq
    have h2 := congrArg Prod.snd hq_eq
    simp [q₀, q₂] at h1 h2
    exact ⟨h1.symm, by linarith, by linarith⟩

  have hSub2D : ∀ t ∈ ([T2_apex, S2_1, S2_2, B2_1, B2_2] : List _),
      triHull2D t ⊆ triHull2D (q₀, q₁, q₂) ∧
      triHull2D t ∩ segment ℝ q₁ q₂ = convexHull ℝ (verts2D t ∩ {q₁, q₂}) ∧
      triHull2D t ∩ segment ℝ q₀ q₁ = convexHull ℝ (verts2D t ∩ {q₀, u₁, v₁, q₁}) ∧
      (verts2D t ∩ {q₀, u₁, v₁, q₁} ⊆ {q₀, u₁} ∨
       verts2D t ∩ {q₀, u₁, v₁, q₁} ⊆ {u₁, v₁} ∨
       verts2D t ∩ {q₀, u₁, v₁, q₁} ⊆ {v₁, q₁}) ∧
      triHull2D t ∩ segment ℝ q₀ q₂ = convexHull ℝ (verts2D t ∩ {q₀, u₂, v₂, q₂}) ∧
      (verts2D t ∩ {q₀, u₂, v₂, q₂} ⊆ {q₀, u₂} ∨
       verts2D t ∩ {q₀, u₂, v₂, q₂} ⊆ {u₂, v₂} ∨
       verts2D t ∩ {q₀, u₂, v₂, q₂} ⊆ {v₂, q₂}) ∧
      triHull2D t ∩ segment ℝ u₁ u₂ = convexHull ℝ (verts2D t ∩ {u₁, u₂}) ∧
      triHull2D t ∩ segment ℝ v₁ v₂ = convexHull ℝ (verts2D t ∩ {v₁, v₂}) := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · 
      refine ⟨by rw [hUnionFull2D]; exact fun q hq => Or.inl hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_T] at hqT
        obtain ⟨_, hF5⟩ := hSegOnLinF zero_lt_one zero_lt_one hqS
        have hc := hChain q hqT.1
        exact False.elim (hLinF_both_lt hβ₁_pos hβ₁ hβ₂_pos hβ₂ hqT.1
          (by linarith [hqT.2, hc.2.2.1, hc.2.2.2]) (by dsimp only [F₅] at hc; linarith))
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainX_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_T] at hqT
        obtain ⟨hq2_0, hq1_0, _⟩ := hMemSegX_coords hqS
        have hq1_le : q.1 ≤ α₁ := (div_le_one hα₁).mp (by
          have h := hqT.2; dsimp only [F₁, linF] at h; rwa [hq2_0, zero_div, add_zero] at h)
        have hseg := hSegX le_rfl hα₁ hq2_0 hq1_0 hq1_le
        rw [← convexHull_pair] at hseg
        refine convexHull_mono ?_ hseg
        rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, T2_apex, q₀, u₁]
      · left
        rintro z ⟨hzV, hz4⟩
        dsimp only [verts2D, T2_apex] at hzV
        rcases hzV with rfl | rfl | rfl
        · simp
        · simp
        · exact False.elim (hNotMemX u₂ hα₂ hz4)
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainY_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_T] at hqT
        obtain ⟨hq1_0, hq2_0, _⟩ := hMemSegY_coords hqS
        have hq2_le : q.2 ≤ α₂ := (div_le_one hα₂).mp (by
          have h := hqT.2; dsimp only [F₁, linF] at h; rwa [hq1_0, zero_div, zero_add] at h)
        have hseg := hSegY le_rfl hα₂ hq1_0 hq2_0 hq2_le
        rw [← convexHull_pair] at hseg
        refine convexHull_mono ?_ hseg
        rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, T2_apex, q₀, u₂]
      · left
        rintro z ⟨hzV, hz4⟩
        dsimp only [verts2D, T2_apex] at hzV
        rcases hzV with rfl | rfl | rfl
        · simp
        · exact False.elim (hNotMemY u₁ hα₁ hz4)
        · simp
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨_, hqS⟩
        rw [← convexHull_pair] at hqS
        refine convexHull_mono ?_ hqS
        rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, T2_apex]
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_T] at hqT
        obtain ⟨_, hF3⟩ := hSegOnLinF hβ₁_pos hβ₂_pos hqS
        exact False.elim (hLinF_both_lt hα₁ hα₁β₁ hα₂ hα₂β₂ hqT.1 hqT.2 (le_of_eq hF3.symm))
    · 
      refine ⟨by rw [hUnionFull2D]; exact fun q hq => Or.inr (Or.inl hq),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_S1] at hqT
        obtain ⟨_, hF5⟩ := hSegOnLinF zero_lt_one zero_lt_one hqS
        exact False.elim (hLinF_both_lt hβ₁_pos hβ₁ hβ₂_pos hβ₂ hqT.1 hqT.2.2 (le_of_eq hF5.symm))
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainX_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_S1] at hqT
        obtain ⟨hq2_0, _, _⟩ := hMemSegX_coords hqS
        have hq1_le : q.1 ≤ β₁ := (div_le_one hβ₁_pos).mp (by
          have h := hqT.2.2; dsimp only [F₃, linF] at h; rwa [hq2_0, zero_div, add_zero] at h)
        cases hd : diag
        · have hq1_ge : β₁ ≤ q.1 := (one_le_div hβ₁_pos).mp (by
            have h := hqT.2.1; rw [hF₂_false hd] at h; dsimp only [linF] at h
            rwa [hq2_0, zero_div, add_zero] at h)
          have hq_eq : q = v₁ := Prod.ext (by linarith) hq2_0
          rw [hq_eq, hS21_false hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
        · have hq1_ge : α₁ ≤ q.1 := (one_le_div hα₁).mp (by
            have h := hqT.2.1; rw [hF₂_true hd] at h; dsimp only [linF] at h
            rwa [hq2_0, zero_div, add_zero] at h)
          have hseg := hSegX (le_of_lt hα₁) hα₁β₁ hq2_0 hq1_ge hq1_le
          rw [← convexHull_pair] at hseg
          rw [hS21_true hd]
          refine convexHull_mono ?_ hseg
          rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, u₁, v₁]
      · right; left
        cases hd : diag
        · rw [hS21_false hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact False.elim (hNotMemX u₂ hα₂ hz4)
          · exact False.elim (hNotMemX v₂ hβ₂_pos hz4)
          · simp
        · rw [hS21_true hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (hNotMemX v₂ hβ₂_pos hz4)
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainY_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_S1] at hqT
        obtain ⟨hq1_0, _, _⟩ := hMemSegY_coords hqS
        have hq2_le : q.2 ≤ β₂ := (div_le_one hβ₂_pos).mp (by
          have h := hqT.2.2; dsimp only [F₃, linF] at h; rwa [hq1_0, zero_div, zero_add] at h)
        cases hd : diag
        · have hq2_ge : α₂ ≤ q.2 := (one_le_div hα₂).mp (by
            have h := hqT.2.1; rw [hF₂_false hd] at h; dsimp only [linF] at h
            rwa [hq1_0, zero_div, zero_add] at h)
          have hseg := hSegY (le_of_lt hα₂) hα₂β₂ hq1_0 hq2_ge hq2_le
          rw [← convexHull_pair] at hseg
          rw [hS21_false hd]
          refine convexHull_mono ?_ hseg
          rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, u₂, v₂]
        · have hq2_ge : β₂ ≤ q.2 := (one_le_div hβ₂_pos).mp (by
            have h := hqT.2.1; rw [hF₂_true hd] at h; dsimp only [linF] at h
            rwa [hq1_0, zero_div, zero_add] at h)
          have hq_eq : q = v₂ := Prod.ext hq1_0 (by linarith)
          rw [hq_eq, hS21_true hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
      · right; left
        cases hd : diag
        · rw [hS21_false hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (hNotMemY v₁ hβ₁_pos hz4)
        · rw [hS21_true hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact False.elim (hNotMemY u₁ hα₁ hz4)
          · exact False.elim (hNotMemY v₁ hβ₁_pos hz4)
          · simp
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_S1] at hqT
        obtain ⟨hqP, hF1⟩ := hSegOnLinF hα₁ hα₂ hqS
        have hc := hChain q hqP
        have hEq2 : F₂ q = 1 := by dsimp only [F₁] at hc; linarith [hqT.2.1, hc.2.2.2]
        cases hd : diag
        · rw [hF₂_false hd] at hEq2
          have hq_eq : q = u₂ := hLinF_same2 hα₁ hβ₁_pos (ne_of_lt hα₁β₁) hα₂ hF1 hEq2
          rw [hq_eq, hS21_false hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
        · rw [hF₂_true hd] at hEq2
          have hq_eq : q = u₁ := hLinF_same1 hα₁ hα₂ hβ₂_pos (ne_of_lt hα₂β₂) hF1 hEq2
          rw [hq_eq, hS21_true hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨_, hqS⟩
        rw [← convexHull_pair] at hqS
        refine convexHull_mono ?_ hqS
        rintro z (hz | hz) <;> rw [hz] <;> cases hd : diag <;>
          simp [verts2D, S2_1, hd]
    · 
      refine ⟨by rw [hUnionFull2D]; exact fun q hq => Or.inr (Or.inr (Or.inl hq)),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_S2] at hqT
        obtain ⟨_, hF5⟩ := hSegOnLinF zero_lt_one zero_lt_one hqS
        have hc := hChain q hqT.1
        exact False.elim (hLinF_both_lt hβ₁_pos hβ₁ hβ₂_pos hβ₂ hqT.1
          (by linarith [hqT.2.2, hc.2.2.1]) (le_of_eq hF5.symm))
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainX_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_S2] at hqT
        obtain ⟨hq2_0, _, _⟩ := hMemSegX_coords hqS
        have hq1_ge : α₁ ≤ q.1 := (one_le_div hα₁).mp (by
          have h := hqT.2.1; dsimp only [F₁, linF] at h; rwa [hq2_0, zero_div, add_zero] at h)
        cases hd : diag
        · have hq1_le : q.1 ≤ β₁ := (div_le_one hβ₁_pos).mp (by
            have h := hqT.2.2; rw [hF₂_false hd] at h; dsimp only [linF] at h
            rwa [hq2_0, zero_div, add_zero] at h)
          have hseg := hSegX (le_of_lt hα₁) hα₁β₁ hq2_0 hq1_ge hq1_le
          rw [← convexHull_pair] at hseg
          rw [hS22_false hd]
          refine convexHull_mono ?_ hseg
          rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, u₁, v₁]
        · have hq1_le : q.1 ≤ α₁ := (div_le_one hα₁).mp (by
            have h := hqT.2.2; rw [hF₂_true hd] at h; dsimp only [linF] at h
            rwa [hq2_0, zero_div, add_zero] at h)
          have hq_eq : q = u₁ := Prod.ext (by linarith) hq2_0
          rw [hq_eq, hS22_true hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
      · cases hd : diag
        · right; left
          rw [hS22_false hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact False.elim (hNotMemX u₂ hα₂ hz4)
          · simp
          · simp
        · left
          rw [hS22_true hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · simp
          · exact False.elim (hNotMemX v₂ hβ₂_pos hz4)
          · exact False.elim (hNotMemX u₂ hα₂ hz4)
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainY_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_S2] at hqT
        obtain ⟨hq1_0, _, _⟩ := hMemSegY_coords hqS
        have hq2_ge : α₂ ≤ q.2 := (one_le_div hα₂).mp (by
          have h := hqT.2.1; dsimp only [F₁, linF] at h; rwa [hq1_0, zero_div, zero_add] at h)
        cases hd : diag
        · have hq2_le : q.2 ≤ α₂ := (div_le_one hα₂).mp (by
            have h := hqT.2.2; rw [hF₂_false hd] at h; dsimp only [linF] at h
            rwa [hq1_0, zero_div, zero_add] at h)
          have hq_eq : q = u₂ := Prod.ext hq1_0 (by linarith)
          rw [hq_eq, hS22_false hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
        · have hq2_le : q.2 ≤ β₂ := (div_le_one hβ₂_pos).mp (by
            have h := hqT.2.2; rw [hF₂_true hd] at h; dsimp only [linF] at h
            rwa [hq1_0, zero_div, zero_add] at h)
          have hseg := hSegY (le_of_lt hα₂) hα₂β₂ hq1_0 hq2_ge hq2_le
          rw [← convexHull_pair] at hseg
          rw [hS22_true hd]
          refine convexHull_mono ?_ hseg
          rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, u₂, v₂]
      · cases hd : diag
        · left
          rw [hS22_false hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · simp
          · exact False.elim (hNotMemY v₁ hβ₁_pos hz4)
          · exact False.elim (hNotMemY u₁ hα₁ hz4)
        · right; left
          rw [hS22_true hd]
          rintro z ⟨hzV, hz4⟩
          dsimp only [verts2D] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact False.elim (hNotMemY u₁ hα₁ hz4)
          · simp
          · simp
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨_, hqS⟩
        rw [← convexHull_pair] at hqS
        refine convexHull_mono ?_ hqS
        rintro z (hz | hz) <;> rw [hz] <;> cases hd : diag <;>
          simp [verts2D, S2_2, hd]
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_S2] at hqT
        obtain ⟨hqP, hF3⟩ := hSegOnLinF hβ₁_pos hβ₂_pos hqS
        have hc := hChain q hqP
        have hEq2 : F₂ q = 1 := by dsimp only [F₃] at hc; linarith [hqT.2.2, hc.2.2.1]
        cases hd : diag
        · rw [hF₂_false hd] at hEq2
          have hq_eq : q = v₁ := hLinF_same1 hβ₁_pos hα₂ hβ₂_pos (ne_of_lt hα₂β₂) hEq2 hF3
          rw [hq_eq, hS22_false hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
        · rw [hF₂_true hd] at hEq2
          have hq_eq : q = v₂ := hLinF_same2 hα₁ hβ₁_pos (ne_of_lt hα₁β₁) hβ₂_pos hEq2 hF3
          rw [hq_eq, hS22_true hd]
          exact subset_convexHull ℝ _ (by simp [verts2D])
    · 
      refine ⟨by rw [hUnionFull2D]; exact fun q hq => Or.inr (Or.inr (Or.inr (Or.inl hq))),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨_, hqS⟩
        rw [← convexHull_pair] at hqS
        refine convexHull_mono ?_ hqS
        rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, B2_1]
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainX_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_B1] at hqT
        obtain ⟨hq2_0, _, hq1_le⟩ := hMemSegX_coords hqS
        have hq1_ge : β₁ ≤ q.1 := (one_le_div hβ₁_pos).mp (by
          have h := hqT.2.1; dsimp only [F₄, linF] at h; rwa [hq2_0, zero_div, add_zero] at h)
        have hseg := hSegX (le_of_lt hβ₁_pos) hβ₁ hq2_0 hq1_ge hq1_le
        rw [← convexHull_pair] at hseg
        refine convexHull_mono ?_ hseg
        rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, B2_1, v₁, q₁]
      · right; right
        rintro z ⟨hzV, hz4⟩
        dsimp only [verts2D, B2_1] at hzV
        rcases hzV with rfl | rfl | rfl
        · simp
        · simp
        · exact False.elim (hNotMemX q₂ zero_lt_one hz4)
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainY_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_B1] at hqT
        obtain ⟨hq1_0, _, hq2_le⟩ := hMemSegY_coords hqS
        have hq2_ge : 1 ≤ q.2 := by
          have h := hqT.2.1; dsimp only [F₄, linF] at h; rw [hq1_0, zero_div, zero_add, div_one] at h
          exact h
        have hq_eq : q = q₂ := Prod.ext hq1_0 (by linarith)
        rw [hq_eq]
        exact subset_convexHull ℝ _ (by simp [verts2D, B2_1])
      · right; right
        rintro z ⟨hzV, hz4⟩
        dsimp only [verts2D, B2_1] at hzV
        rcases hzV with rfl | rfl | rfl
        · exact False.elim (hNotMemY v₁ hβ₁_pos hz4)
        · exact False.elim (hNotMemY q₁ zero_lt_one hz4)
        · simp
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_B1] at hqT
        obtain ⟨hqP, hF1⟩ := hSegOnLinF hα₁ hα₂ hqS
        have hc := hChain q hqP
        exact False.elim (hLinF_both_lt hα₁ hα₁β₁ hα₂ hα₂β₂ hqP
          (le_of_eq hF1) (le_trans hqT.2.1 hc.2.1))
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_B1] at hqT
        obtain ⟨hqP, hF3⟩ := hSegOnLinF hβ₁_pos hβ₂_pos hqS
        have hc := hChain q hqP
        have hEq4 : linF β₁ 1 q = 1 := by
          dsimp only [F₃, F₄] at hqT hc; linarith [hqT.2.1, hc.2.1]
        have hq_eq : q = v₁ :=
          hLinF_same1 hβ₁_pos hβ₂_pos zero_lt_one (ne_of_lt hβ₂) hF3 hEq4
        rw [hq_eq]
        exact subset_convexHull ℝ _ (by simp [verts2D, B2_1])
    · 
      refine ⟨by rw [hUnionFull2D]; exact fun q hq => Or.inr (Or.inr (Or.inr (Or.inr hq))),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_B2] at hqT
        obtain ⟨hqP, hF5⟩ := hSegOnLinF zero_lt_one zero_lt_one hqS
        have hc := hChain q hqP
        have hEq4 : linF β₁ 1 q = 1 := by
          dsimp only [F₄, F₅] at hqT hc; linarith [hqT.2.2, hc.1]
        have hq_eq : q = q₂ :=
          hLinF_same2 hβ₁_pos zero_lt_one (ne_of_lt hβ₁) zero_lt_one hEq4 hF5
        rw [hq_eq]
        exact subset_convexHull ℝ _ (by simp [verts2D, B2_2])
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainX_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_B2] at hqT
        obtain ⟨hq2_0, _, _⟩ := hMemSegX_coords hqS
        have hq1_ge : β₁ ≤ q.1 := (one_le_div hβ₁_pos).mp (by
          have h := hqT.2.1; dsimp only [F₃, linF] at h; rwa [hq2_0, zero_div, add_zero] at h)
        have hq1_le : q.1 ≤ β₁ := (div_le_one hβ₁_pos).mp (by
          have h := hqT.2.2; dsimp only [F₄, linF] at h; rwa [hq2_0, zero_div, add_zero] at h)
        have hq_eq : q = v₁ := Prod.ext (by linarith) hq2_0
        rw [hq_eq]
        exact subset_convexHull ℝ _ (by simp [verts2D, B2_2])
      · right; right
        rintro z ⟨hzV, hz4⟩
        dsimp only [verts2D, B2_2] at hzV
        rcases hzV with rfl | rfl | rfl
        · simp
        · exact False.elim (hNotMemX q₂ zero_lt_one hz4)
        · exact False.elim (hNotMemX v₂ hβ₂_pos hz4)
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ hChainY_in_seg)
        intro q ⟨hqT, hqS⟩
        rw [hHull_B2] at hqT
        obtain ⟨hq1_0, _, hq2_le⟩ := hMemSegY_coords hqS
        have hq2_ge : β₂ ≤ q.2 := (one_le_div hβ₂_pos).mp (by
          have h := hqT.2.1; dsimp only [F₃, linF] at h; rwa [hq1_0, zero_div, zero_add] at h)
        have hseg := hSegY (le_of_lt hβ₂_pos) hβ₂ hq1_0 hq2_ge hq2_le
        rw [← convexHull_pair] at hseg
        refine convexHull_mono ?_ hseg
        rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, B2_2, v₂, q₂]
      · right; right
        rintro z ⟨hzV, hz4⟩
        dsimp only [verts2D, B2_2] at hzV
        rcases hzV with rfl | rfl | rfl
        · exact False.elim (hNotMemY v₁ hβ₁_pos hz4)
        · simp
        · simp
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨hqT, hqS⟩
        rw [hHull_B2] at hqT
        obtain ⟨hqP, hF1⟩ := hSegOnLinF hα₁ hα₂ hqS
        exact False.elim (hLinF_both_lt hα₁ hα₁β₁ hα₂ hα₂β₂ hqP (le_of_eq hF1) hqT.2.1)
      · apply Set.Subset.antisymm _ (hRevSeg2D _ _ _ _ (hPair_in_seg _ _))
        intro q ⟨_, hqS⟩
        rw [← convexHull_pair] at hqS
        refine convexHull_mono ?_ hqS
        rintro z (hz | hz) <;> rw [hz] <;> simp [verts2D, B2_2]

  
  
  
  let ι := mkAff p₀ p₁ p₂
  have hInj : Function.Injective ι := hAffInj p₀ p₁ p₂ hNC

  have hι_q0 : ι q₀ = p₀ := by dsimp only [ι, q₀]; rw [hAffApply]; simp
  have hι_q1 : ι q₁ = p₁ := by dsimp only [ι, q₁]; rw [hAffApply]; simp
  have hι_q2 : ι q₂ = p₂ := by dsimp only [ι, q₂]; rw [hAffApply]; simp
  have hι_u1 : ι u₁ = a₁ := by dsimp only [ι, u₁, a₁]; rw [hAffApply]; dsimp only; module
  have hι_v1 : ι v₁ = b₁ := by dsimp only [ι, v₁, b₁]; rw [hAffApply]; dsimp only; module
  have hι_u2 : ι u₂ = a₂ := by dsimp only [ι, u₂, a₂]; rw [hAffApply]; dsimp only; module
  have hι_v2 : ι v₂ = b₂ := by dsimp only [ι, v₂, b₂]; rw [hAffApply]; dsimp only; module

  have hMap_parent : mapTri ι (q₀, q₁, q₂) = (p₀, p₁, p₂) := by
    simp only [mapTri, hι_q0, hι_q1, hι_q2]
  have hMap_T : mapTri ι T2_apex = T_apex := by
    simp only [mapTri, T2_apex, T_apex, hι_q0, hι_u1, hι_u2]
  have hMap_S1 : mapTri ι S2_1 = S₁ := by
    cases diag <;> simp [mapTri, S2_1, S₁, hι_u1, hι_v1, hι_u2, hι_v2]
  have hMap_S2 : mapTri ι S2_2 = S₂ := by
    cases diag <;> simp [mapTri, S2_2, S₂, hι_u1, hι_v1, hι_u2, hι_v2]
  have hMap_B1 : mapTri ι B2_1 = B₁ := by
    simp only [mapTri, B2_1, B₁, hι_v1, hι_q1, hι_q2]
  have hMap_B2 : mapTri ι B2_2 = B₂ := by
    simp only [mapTri, B2_2, B₂, hι_v1, hι_q2, hι_v2]
  have hMap_qv : mapTri ι (q₀, v₁, v₂) = (p₀, b₁, b₂) := by
    simp only [mapTri, hι_q0, hι_v1, hι_v2]
  have hMap_uqq : mapTri ι (u₁, q₁, q₂) = (a₁, p₁, p₂) := by
    simp only [mapTri, hι_u1, hι_q1, hι_q2]
  have hMap_uqu : mapTri ι (u₁, q₂, u₂) = (a₁, p₂, a₂) := by
    simp only [mapTri, hι_u1, hι_q2, hι_u2]

  have hPushDisj : ∀ (t₁ t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      Disjoint (triInt2D t₁) (triInt2D t₂) →
      Disjoint (surfTriOpen (mapTri ι t₁)) (surfTriOpen (mapTri ι t₂)) := by
    intro t₁ t₂ hDisj
    rw [hMapOpen ι hInj t₁, hMapOpen ι hInj t₂, Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    exact Set.disjoint_left.mp hDisj hz₁ ((hInj hEq) ▸ hz₂)

  have hPushPairInter : ∀ (t₁ t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      triHull2D t₁ ∩ triHull2D t₂ = convexHull ℝ (verts2D t₁ ∩ verts2D t₂) →
      surfTriHull (mapTri ι t₁) ∩ surfTriHull (mapTri ι t₂) =
        convexHull ℝ (surfTriVerts (mapTri ι t₁) ∩ surfTriVerts (mapTri ι t₂)) := by
    intro t₁ t₂ h2D
    calc surfTriHull (mapTri ι t₁) ∩ surfTriHull (mapTri ι t₂)
        = (ι '' triHull2D t₁) ∩ (ι '' triHull2D t₂) := by rw [hMapHull, hMapHull]
      _ = ι '' (triHull2D t₁ ∩ triHull2D t₂) := (Set.image_inter hInj).symm
      _ = ι '' convexHull ℝ (verts2D t₁ ∩ verts2D t₂) := by rw [h2D]
      _ = convexHull ℝ (ι '' (verts2D t₁ ∩ verts2D t₂)) := AffineMap.image_convexHull ι _
      _ = convexHull ℝ (surfTriVerts (mapTri ι t₁) ∩ surfTriVerts (mapTri ι t₂)) := by
          rw [Set.image_inter hInj, hMapVerts, hMapVerts]

  have hPushSegInter : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ × ℝ) (C : Set (ℝ × ℝ)),
      triHull2D t ∩ segment ℝ u v = convexHull ℝ (verts2D t ∩ C) →
      surfTriHull (mapTri ι t) ∩ segment ℝ (ι u) (ι v) =
        convexHull ℝ (surfTriVerts (mapTri ι t) ∩ (ι '' C)) := by
    intro t u v C h2D
    calc surfTriHull (mapTri ι t) ∩ segment ℝ (ι u) (ι v)
        = (ι '' triHull2D t) ∩ (ι '' segment ℝ u v) := by rw [hMapHull, hMapSeg]
      _ = ι '' (triHull2D t ∩ segment ℝ u v) := (Set.image_inter hInj).symm
      _ = ι '' convexHull ℝ (verts2D t ∩ C) := by rw [h2D]
      _ = convexHull ℝ (ι '' (verts2D t ∩ C)) := AffineMap.image_convexHull ι _
      _ = convexHull ℝ (surfTriVerts (mapTri ι t) ∩ (ι '' C)) := by
          rw [Set.image_inter hInj, hMapVerts]

  have hL5_map : ([T2_apex, S2_1, S2_2, B2_1, B2_2] : List _).map (mapTri ι) = L₅ := by
    simp only [L₅, List.map_cons, List.map_nil, hMap_T, hMap_S1, hMap_S2, hMap_B1, hMap_B2]

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    rw [← hL5_map]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro A hA
      rcases List.mem_map.mp hA with ⟨t, ht, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hDetNeZeroNonCollinear p₀ p₁ p₂ hNC T2_apex hDet_T
      · exact hDetNeZeroNonCollinear p₀ p₁ p₂ hNC S2_1 hDet_S1
      · exact hDetNeZeroNonCollinear p₀ p₁ p₂ hNC S2_2 hDet_S2
      · exact hDetNeZeroNonCollinear p₀ p₁ p₂ hNC B2_1 hDet_B1
      · exact hDetNeZeroNonCollinear p₀ p₁ p₂ hNC B2_2 hDet_B2
    · rw [List.pairwise_map]
      exact hDisj2D.imp fun {t₁ t₂} h => hPushDisj t₁ t₂ h
    · intro A₁ hA₁ A₂ hA₂
      rcases List.mem_map.mp hA₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hA₂ with ⟨t₂, ht₂, rfl⟩
      exact hPushPairInter t₁ t₂ (hPairAll2D t₁ ht₁ t₂ ht₂)
  · 
    have hCarrier5 : surfCarrier L₅ =
        surfTriHull T_apex ∪ (surfTriHull S₁ ∪ (surfTriHull S₂ ∪
          (surfTriHull B₁ ∪ surfTriHull B₂))) := by
      ext x
      simp only [surfCarrier, L₅, Set.mem_iUnion, Set.mem_union,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨A, rfl | rfl | rfl | rfl | rfl, hx⟩
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
      · rintro (hx | hx | hx | hx | hx)
        · exact ⟨T_apex, Or.inl rfl, hx⟩
        · exact ⟨S₁, Or.inr (Or.inl rfl), hx⟩
        · exact ⟨S₂, Or.inr (Or.inr (Or.inl rfl)), hx⟩
        · exact ⟨B₁, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hx⟩
        · exact ⟨B₂, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hx⟩
    rw [hCarrier5, ← hMap_parent, ← hMap_T, ← hMap_S1, ← hMap_S2, ← hMap_B1, ← hMap_B2,
        hMapHull, hMapHull, hMapHull, hMapHull, hMapHull, hMapHull,
        ← Set.image_union, ← Set.image_union, ← Set.image_union, ← Set.image_union,
        hUnionFull2D]
  · 
    rw [← hMap_T, ← hMap_S1, ← hMap_S2, ← hMap_qv,
        hMapHull, hMapHull, hMapHull, hMapHull,
        ← Set.image_union, ← Set.image_union, hUnionApex2D]
  · 
    rw [← hMap_B1, ← hMap_B2, ← hMap_S1, ← hMap_S2, ← hMap_uqq, ← hMap_uqu,
        hMapHull, hMapHull, hMapHull, hMapHull, hMapHull, hMapHull,
        ← Set.image_union, ← Set.image_union, ← Set.image_union, ← Set.image_union,
        hUnionBase2D]
  · 
    intro A hA
    rw [← hL5_map] at hA
    rcases List.mem_map.mp hA with ⟨t, ht, rfl⟩
    obtain ⟨ht_sub, ht_p12, ht_p01, ht_subX, ht_p02, ht_subY, ht_a12, ht_b12⟩ := hSub2D t ht
    have hImg_p12 : ι '' ({q₁, q₂} : Set (ℝ × ℝ)) = {p₁, p₂} := by
      simp only [Set.image_pair, hι_q1, hι_q2]
    have hImg_X : ι '' ({q₀, u₁, v₁, q₁} : Set (ℝ × ℝ)) = {p₀, a₁, b₁, p₁} := by
      simp only [Set.image_insert_eq, Set.image_singleton, hι_q0, hι_u1, hι_v1, hι_q1]
    have hImg_Y : ι '' ({q₀, u₂, v₂, q₂} : Set (ℝ × ℝ)) = {p₀, a₂, b₂, p₂} := by
      simp only [Set.image_insert_eq, Set.image_singleton, hι_q0, hι_u2, hι_v2, hι_q2]
    have hImg_a12 : ι '' ({u₁, u₂} : Set (ℝ × ℝ)) = {a₁, a₂} := by
      simp only [Set.image_pair, hι_u1, hι_u2]
    have hImg_b12 : ι '' ({v₁, v₂} : Set (ℝ × ℝ)) = {b₁, b₂} := by
      simp only [Set.image_pair, hι_v1, hι_v2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hMap_parent, hMapHull, hMapHull]
      exact Set.image_mono ht_sub
    · simpa only [hι_q1, hι_q2, hImg_p12] using hPushSegInter t q₁ q₂ {q₁, q₂} ht_p12
    · simpa only [hι_q0, hι_q1, hImg_X] using hPushSegInter t q₀ q₁ {q₀, u₁, v₁, q₁} ht_p01
    · rw [hMapVerts, ← hImg_X, ← Set.image_inter hInj]
      rcases ht_subX with h | h | h
      · left
        simpa only [Set.image_pair, hι_q0, hι_u1] using Set.image_mono (f := ι) h
      · right; left
        simpa only [Set.image_pair, hι_u1, hι_v1] using Set.image_mono (f := ι) h
      · right; right
        simpa only [Set.image_pair, hι_v1, hι_q1] using Set.image_mono (f := ι) h
    · simpa only [hι_q0, hι_q2, hImg_Y] using hPushSegInter t q₀ q₂ {q₀, u₂, v₂, q₂} ht_p02
    · rw [hMapVerts, ← hImg_Y, ← Set.image_inter hInj]
      rcases ht_subY with h | h | h
      · left
        simpa only [Set.image_pair, hι_q0, hι_u2] using Set.image_mono (f := ι) h
      · right; left
        simpa only [Set.image_pair, hι_u2, hι_v2] using Set.image_mono (f := ι) h
      · right; right
        simpa only [Set.image_pair, hι_v2, hι_q2] using Set.image_mono (f := ι) h
    · simpa only [hι_u1, hι_u2, hImg_a12] using hPushSegInter t u₁ u₂ {u₁, u₂} ht_a12
    · simpa only [hι_v1, hι_v2, hImg_b12] using hPushSegInter t v₁ v₂ {v₁, v₂} ht_b12


theorem saddle_slice_tri_partition_and_vert_types : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3),
      IsConformingTriList K →
      IsGenericHeightDir K eVertical →
      SaddleSliceSpec K Q W_γ S₁_open S₂_open →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        u_lo k ∈ surfVertFinset K ∧
        u_hi k ∈ surfVertFinset K ∧
        (u_lo k) 2 < Q 2 ∧
        Q 2 < (u_hi k) 2 ∧
        W_γ[k.val]'k.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) ∧
        (∀ t ∈ K, W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
          u_lo k ∈ surfTriVerts t ∧ u_hi k ∈ surfTriVerts t)) →
      ∃ τ : Fin W_γ.length → R3 × R3 × R3,
        Function.Injective τ ∧
        (∀ k : Fin W_γ.length,
          let kn : Fin W_γ.length :=
            ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          τ k ∈ K ∧
          τ k ∉ nonSliceTris K W_γ ∧
          W_γ[k.val]'k.isLt ≠ W_γ[kn.val]'kn.isLt ∧
          segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull (τ k) ∧
          (W_γ[k.val]'k.isLt = Q →
            W_γ[kn.val]'kn.isLt ≠ Q ∧ surfTriVerts (τ k) = {Q, u_lo kn, u_hi kn}) ∧
          (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt = Q →
            surfTriVerts (τ k) = {Q, u_lo k, u_hi k}) ∧
          (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k = u_lo kn →
            u_hi k ≠ u_hi kn ∧ surfTriVerts (τ k) = {u_lo k, u_hi k, u_hi kn}) ∧
          (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k ≠ u_lo kn →
            u_hi k = u_hi kn ∧ surfTriVerts (τ k) = {u_lo k, u_lo kn, u_hi k})) ∧
        (∀ t ∈ K,
          t ∈ nonSliceTris1 K W_γ S₁_open ∨
          t ∈ nonSliceTris2 K W_γ S₁_open ∨
          ∃ k : Fin W_γ.length, t = τ k) ∧
        (∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ → surfTriVerts t₁ ≠ surfTriVerts t₂) ∧
        (∀ k : Fin W_γ.length, ∀ t ∈ K,
          ∀ u ∈ surfTriVerts (τ k) ∩ surfTriVerts t,
          ∀ w ∈ surfTriVerts (τ k) ∩ surfTriVerts t,
          u ≠ w →
            (u 2 ≠ w 2 ∧
             (u 2 < Q 2 → Q 2 < w 2 →
               ∃ j k₂ : Fin W_γ.length,
                 let kn : Fin W_γ.length :=
                   ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
                 let kn₂ : Fin W_γ.length :=
                   ⟨(k₂.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
                 W_γ[j.val]'j.isLt ≠ Q ∧
                 u = u_lo j ∧
                 w = u_hi j ∧
                 t = τ k₂ ∧
                 (j = k ∨ j = kn) ∧
                 (j = k₂ ∨ j = kn₂)))) :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi hConfK hGenK hSlice hStrad_u
  have hNonCol : ∀ t ∈ K, ¬ Collinear ℝ (surfTriVerts t) := hConfK.2.1
  have hPairOpen : List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) K :=
    hConfK.2.2.1
  have hInterK : ∀ t₁ ∈ K, ∀ t₂ ∈ K,
      surfTriHull t₁ ∩ surfTriHull t₂ = convexHull ℝ (surfTriVerts t₁ ∩ surfTriVerts t₂) :=
    hConfK.2.2.2
  have hGenInj : ∀ u ∈ K.flatMap surfTriVertList, ∀ v ∈ K.flatMap surfTriVertList,
      inner ℝ eVertical u = inner ℝ eVertical v → u = v := hGenK.2
  obtain ⟨hQ_sad, _, hm3, hSimpP, _, _, _, hW_verts, hW_strad, hW_nonSlice, _⟩ := hSlice
  have h0_lt_W : 0 < W_γ.length := by omega

  have hQ_vert : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
  have hQ_flat : Q ∈ K.flatMap surfTriVertList := by
    simpa only [surfVertFinset, List.mem_toFinset] using hQ_vert
  have hQ_in_verts : ∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t := by
    intro t ht hQhull
    obtain ⟨t_Q, ht_Q, hQ_vlist⟩ := List.mem_flatMap.mp hQ_flat
    have hQ_vtQ : Q ∈ surfTriVerts t_Q := by
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hQ_vlist
      simpa only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] using hQ_vlist
    have hQ_hullQ : Q ∈ surfTriHull t_Q := subset_convexHull ℝ (surfTriVerts t_Q) hQ_vtQ
    have hQ_inter : Q ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts t_Q) := by
      rw [← hInterK t ht t_Q ht_Q]
      exact ⟨hQhull, hQ_hullQ⟩
    by_contra hNot
    have hCol_tQ : Collinear ℝ (surfTriVerts t_Q) := by
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ_vtQ
      rcases hQ_vtQ with hQ1 | hQ2 | hQ3
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.2.1, t_Q.2.2} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · exfalso; exact hNot (hQ1 ▸ hx1 ▸ hxt)
          · simp [hx2]
          · simp [hx3]
        have hAff : Q ∈ affineSpan ℝ ({t_Q.2.1, t_Q.2.2} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        simpa only [surfTriVerts, ← hQ1] using collinear_insert_of_mem_affineSpan_pair hAff
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.2} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · simp [hx1]
          · exfalso; exact hNot (hQ2 ▸ hx2 ▸ hxt)
          · simp [hx3]
        have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.2} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        have hCol := collinear_insert_of_mem_affineSpan_pair hAff
        have hSetEq : ({Q, t_Q.1, t_Q.2.2} : Set R3) = surfTriVerts t_Q := by
          ext z; simp [surfTriVerts, hQ2]; tauto
        rwa [hSetEq] at hCol
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.1} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · simp [hx1]
          · simp [hx2]
          · exfalso; exact hNot (hQ3 ▸ hx3 ▸ hxt)
        have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.1} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        have hCol := collinear_insert_of_mem_affineSpan_pair hAff
        have hSetEq : ({Q, t_Q.1, t_Q.2.1} : Set R3) = surfTriVerts t_Q := by
          ext z; simp [surfTriVerts, hQ3]; tauto
        rwa [hSetEq] at hCol
    exact hNonCol t_Q ht_Q hCol_tQ

  have hEz_inner : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [eVertical, BraidClosure.mkR3]
  have hVertZNe : ∀ t ∈ K, ∀ u ∈ surfTriVerts t, ∀ w ∈ surfTriVerts t,
      u ≠ w → u 2 ≠ w 2 := by
    intro t ht u hu w hw huw hEqZ
    have hu_flat : u ∈ K.flatMap surfTriVertList := by
      refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
      exact hu
    have hw_flat : w ∈ K.flatMap surfTriVertList := by
      refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false]
      exact hw
    apply huw
    exact hGenInj u hu_flat w hw_flat (by rw [hEz_inner, hEz_inner, hEqZ])

  have hEdgesEq : ∀ t : R3 × R3 × R3,
      surfTriEdges t = {x : R3 | ∃ u ∈ surfTriVerts t, ∃ v ∈ surfTriVerts t, x ∈ segment ℝ u v} := by
    intro ⟨a, b, c⟩
    apply Set.Subset.antisymm
    · intro x hx
      simp only [surfTriEdges, Set.mem_union] at hx
      rcases hx with (hxab | hxbc) | hxca
      · exact ⟨a, by simp [surfTriVerts], b, by simp [surfTriVerts], hxab⟩
      · exact ⟨b, by simp [surfTriVerts], c, by simp [surfTriVerts], hxbc⟩
      · exact ⟨c, by simp [surfTriVerts], a, by simp [surfTriVerts], hxca⟩
    · rintro x ⟨u, hu, v, hv, hxuv⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      simp only [surfTriEdges, Set.mem_union]
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at hxuv
      · rw [segment_same ℝ a, Set.mem_singleton_iff] at hxuv
        rw [hxuv]; exact Or.inl (Or.inl (left_mem_segment ℝ a b))
      · exact Or.inl (Or.inl hxuv)
      · rw [segment_symm ℝ a c] at hxuv; exact Or.inr hxuv
      · rw [segment_symm ℝ b a] at hxuv; exact Or.inl (Or.inl hxuv)
      · rw [segment_same ℝ b, Set.mem_singleton_iff] at hxuv
        rw [hxuv]; exact Or.inl (Or.inr (left_mem_segment ℝ b c))
      · exact Or.inl (Or.inr hxuv)
      · exact Or.inr hxuv
      · rw [segment_symm ℝ c b] at hxuv; exact Or.inl (Or.inr hxuv)
      · rw [segment_same ℝ c, Set.mem_singleton_iff] at hxuv
        rw [hxuv]; exact Or.inr (left_mem_segment ℝ c a)
  have hOpenOfVerts : ∀ {t₁ t₂ : R3 × R3 × R3},
      surfTriVerts t₁ = surfTriVerts t₂ → surfTriOpen t₁ = surfTriOpen t₂ := by
    intro t₁ t₂ hEqV
    dsimp only [surfTriOpen, surfTriHull]
    rw [hEdgesEq t₁, hEdgesEq t₂, hEqV]
  have hCentNotSeg : ∀ (v₀ v₁ v₂ : R3),
      (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ ∈ segment ℝ v₁ v₂ →
      Collinear ℝ ({v₀, v₁, v₂} : Set R3) := by
    intro v₀ v₁ v₂ hMem
    rw [segment_eq_image₂] at hMem
    rcases hMem with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hComb⟩
    dsimp only at hαβ hComb
    let r : ℝ := 3 * β - 1
    have hv₀_eq : v₀ = r • (v₂ - v₁) + v₁ := by
      ext i
      have hi := congrArg (fun p : R3 => p i) hComb
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
      rw [show α = 1 - β by linarith] at hi
      dsimp only [r]
      linear_combination -3 * hi
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v₁, v₂ - v₁, ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨r, by rw [vadd_eq_add]; exact hv₀_eq⟩
    · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
    · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
  have hOpenNonempty : ∀ t ∈ K, (surfTriOpen t).Nonempty := by
    rintro ⟨p₀, p₁, p₂⟩ ht
    let c_t : R3 := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
    refine ⟨c_t, ?_, ?_⟩
    · have hp₀ : p₀ ∈ surfTriHull (p₀, p₁, p₂) :=
        subset_convexHull ℝ (surfTriVerts (p₀, p₁, p₂)) (by simp [surfTriVerts])
      have hp₁ : p₁ ∈ surfTriHull (p₀, p₁, p₂) :=
        subset_convexHull ℝ (surfTriVerts (p₀, p₁, p₂)) (by simp [surfTriVerts])
      have hp₂ : p₂ ∈ surfTriHull (p₀, p₁, p₂) :=
        subset_convexHull ℝ (surfTriVerts (p₀, p₁, p₂)) (by simp [surfTriVerts])
      let m₁₂ : R3 := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
      have hm₁₂ : m₁₂ ∈ surfTriHull (p₀, p₁, p₂) :=
        (convex_convexHull ℝ _) hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
      have hc_comb : c_t = (1 / 3 : ℝ) • p₀ + (2 / 3 : ℝ) • m₁₂ := by
        dsimp only [c_t, m₁₂]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hc_comb]
      exact (convex_convexHull ℝ _) hp₀ hm₁₂ (by norm_num) (by norm_num) (by norm_num)
    · intro hEdge
      simp only [surfTriEdges, Set.mem_union] at hEdge
      rcases hEdge with (h01 | h12) | h20
      · have hc_perm : (1 / 3 : ℝ) • p₂ + (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ = c_t := by
          dsimp only [c_t]; abel
        rw [← hc_perm] at h01
        have hCol := hCentNotSeg p₂ p₀ p₁ h01
        have hSet : ({p₂, p₀, p₁} : Set R3) = surfTriVerts (p₀, p₁, p₂) := by
          ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        exact hNonCol (p₀, p₁, p₂) ht (hSet ▸ hCol)
      · exact hNonCol (p₀, p₁, p₂) ht (hCentNotSeg p₀ p₁ p₂ h12)
      · have hc_perm : (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂ + (1 / 3 : ℝ) • p₀ = c_t := by
          dsimp only [c_t]; abel
        rw [← hc_perm] at h20
        have hCol := hCentNotSeg p₁ p₂ p₀ h20
        have hSet : ({p₁, p₂, p₀} : Set R3) = surfTriVerts (p₀, p₁, p₂) := by
          ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        exact hNonCol (p₀, p₁, p₂) ht (hSet ▸ hCol)

  haveI : Std.Symm (fun t₁ t₂ : R3 × R3 × R3 => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) :=
    ⟨fun _ _ h => h.symm⟩
  have hNeVertsK : ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ → surfTriVerts t₁ ≠ surfTriVerts t₂ := by
    intro t₁ ht₁ t₂ ht₂ hne hEqV
    have hDisj : Disjoint (surfTriOpen t₁) (surfTriOpen t₂) :=
      List.Pairwise.forall hPairOpen ht₁ ht₂ hne
    rw [← hOpenOfVerts hEqV] at hDisj
    obtain ⟨c, hc⟩ := hOpenNonempty t₁ ht₁
    exact Set.disjoint_left.mp hDisj hc hc

  let P : List (ℝ × ℝ) := W_γ.map projXY
  have hPW_len : P.length = W_γ.length := List.length_map _
  have h0_lt_P : 0 < P.length := hPW_len ▸ h0_lt_W
  have hW_ne_next : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      W_γ[k.val]'k.isLt ≠ W_γ[kn.val]'kn.isLt := by
    intro k kn hEq
    let kP : Fin P.length := ⟨k.val, by rw [hPW_len]; exact k.isLt⟩
    have hk1 : P[kP.val]'kP.isLt = projXY (W_γ[k.val]'k.isLt) := by simp [P, kP]
    have hk2 : P[(kP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kP.isLt)) =
        projXY (W_γ[kn.val]'kn.isLt) := by simp [P, kP, kn, hPW_len]
    exact hSimpP.2.1 kP (by rw [hk1, hk2, hEq])
  have hProjSegMem : ∀ {a b x : R3}, x ∈ segment ℝ a b →
      projXY x ∈ segment ℝ (projXY a) (projXY b) := by
    intro a b x hx
    rw [segment_eq_image₂] at hx ⊢
    rcases hx with ⟨⟨α, β⟩, hαβ, rfl⟩
    refine ⟨(α, β), hαβ, ?_⟩
    dsimp only
    ext <;> simp [projXY]
  have hVertEdgeInc : ∀ (j k : Fin W_γ.length),
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      W_γ[j.val]'j.isLt ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) →
      j = k ∨ j = kn := by
    intro j k kn hWj_seg
    by_contra hjk
    push_neg at hjk
    obtain ⟨hj_ne_k, hj_ne_kn⟩ := hjk
    let jP : Fin P.length := ⟨j.val, by rw [hPW_len]; exact j.isLt⟩
    let kP : Fin P.length := ⟨k.val, by rw [hPW_len]; exact k.isLt⟩
    let jnP : Fin P.length := ⟨(jP.val + 1) % P.length, Nat.mod_lt _ h0_lt_P⟩
    let j2P : Fin P.length := ⟨(jP.val + 2) % P.length, Nat.mod_lt _ h0_lt_P⟩
    let knP : Fin P.length := ⟨(kP.val + 1) % P.length, Nat.mod_lt _ h0_lt_P⟩
    have hjP_get : P[jP.val]'jP.isLt = projXY (W_γ[j.val]'j.isLt) := by simp [P, jP]
    have hkP_get : P[kP.val]'kP.isLt = projXY (W_γ[k.val]'k.isLt) := by simp [P, kP]
    have hknP_get : P[knP.val]'knP.isLt = projXY (W_γ[kn.val]'kn.isLt) := by
      simp [P, knP, kP, kn, hPW_len]
    have hjP_in_k : P[jP.val]'jP.isLt ∈
        segment ℝ (P[kP.val]'kP.isLt) (P[knP.val]'knP.isLt) := by
      rw [hjP_get, hkP_get, hknP_get]
      exact hProjSegMem hWj_seg
    have hjP_in_j : P[jP.val]'jP.isLt ∈
        segment ℝ (P[jP.val]'jP.isLt) (P[jnP.val]'jnP.isLt) :=
      left_mem_segment ℝ _ _
    have hjk_val : jP.val ≠ kP.val := fun h => hj_ne_k (Fin.ext h)
    have hknj_val : (kP.val + 1) % P.length ≠ jP.val := by
      intro h
      have h' : (k.val + 1) % P.length = j.val := h
      rw [hPW_len] at h'
      exact hj_ne_kn (Fin.ext h'.symm)
    by_cases h_jnext : (jP.val + 1) % P.length = kP.val
    · have hjn_eq : jnP = kP := Fin.ext h_jnext
      have hj2_val : (jP.val + 2) % P.length = (kP.val + 1) % P.length := by
        have h1lt : 1 < P.length := by omega
        calc (jP.val + 2) % P.length
            = ((jP.val + 1) + 1) % P.length := rfl
          _ = ((jP.val + 1) % P.length + 1 % P.length) % P.length :=
              Nat.add_mod (jP.val + 1) 1 P.length
          _ = (kP.val + 1) % P.length := by
              rw [h_jnext, Nat.mod_eq_of_lt h1lt]
      have hj2_eq : j2P = knP := Fin.ext hj2_val
      have hSubAdj := hSimpP.2.2.1 jP
      have hjP_in_j2 : P[jP.val]'jP.isLt ∈
          segment ℝ (P[(jP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jP.isLt)))
            (P[(jP.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jP.isLt))) := by
        change P[jP.val]'jP.isLt ∈ segment ℝ (P[jnP.val]'jnP.isLt) (P[j2P.val]'j2P.isLt)
        rwa [hjn_eq, hj2_eq]
      have hEqAdj : P[jP.val]'jP.isLt =
          P[(jP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jP.isLt)) :=
        Set.mem_singleton_iff.mp (hSubAdj ⟨hjP_in_j, hjP_in_j2⟩)
      exact hSimpP.2.1 jP hEqAdj
    · have hDisj := hSimpP.2.2.2 jP kP hjk_val h_jnext hknj_val
      exact Set.disjoint_left.mp hDisj hjP_in_j hjP_in_k

  let τ : Fin W_γ.length → R3 × R3 × R3 := fun k => Classical.choose (hW_strad k)
  have hτ_spec : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      τ k ∈ K ∧
      (∀ t' ∈ K, segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t' → t' = τ k) ∧
      surfTriHull (τ k) ∩ {y : R3 | y 2 = Q 2} =
        segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
    intro k kn
    obtain ⟨h1, h2, h3, _⟩ := Classical.choose_spec (hW_strad k)
    exact ⟨h1, h2, h3⟩
  have hτ_seg : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull (τ k) := by
    intro k kn z hz
    have hz' : z ∈ surfTriHull (τ k) ∩ {y : R3 | y 2 = Q 2} := by
      rw [(hτ_spec k).2.2]
      exact hz
    exact hz'.1
  have hτ_not_ns : ∀ k : Fin W_γ.length, τ k ∉ nonSliceTris K W_γ := by
    intro k hns
    have hdec := (List.mem_filter.mp hns).2
    have hAll := @of_decide_eq_true _ (Classical.propDecidable _) hdec
    exact hAll k (hτ_seg k)
  have hInj_τ : Function.Injective τ := by
    intro j k hEq
    let jn : Fin W_γ.length :=
      ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    let kn : Fin W_γ.length :=
      ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    have hSegEq : segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) =
        segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
      rw [← (hτ_spec j).2.2, ← (hτ_spec k).2.2, hEq]
    have hj_mem : W_γ[j.val]'j.isLt ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
      rw [← hSegEq]; exact left_mem_segment ℝ _ _
    have hjn_mem : W_γ[jn.val]'jn.isLt ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
      rw [← hSegEq]; exact right_mem_segment ℝ _ _
    rcases hVertEdgeInc j k hj_mem with hjk | hj_kn
    · exact hjk
    · exfalso
      rcases hVertEdgeInc jn k hjn_mem with hjn_k | hjn_kn
      · have h1 : j.val = (k.val + 1) % W_γ.length := congrArg Fin.val hj_kn
        have h2 : (j.val + 1) % W_γ.length = k.val := congrArg Fin.val hjn_k
        have hj_lt : j.val < W_γ.length := j.isLt
        have hk_lt : k.val < W_γ.length := k.isLt
        by_cases hk1 : k.val + 1 < W_γ.length
        · rw [Nat.mod_eq_of_lt hk1] at h1
          by_cases hj1 : j.val + 1 < W_γ.length
          · rw [Nat.mod_eq_of_lt hj1] at h2
            omega
          · have hj_eq : j.val + 1 = W_γ.length := by omega
            rw [hj_eq, Nat.mod_self] at h2
            omega
        · have hk_eq : k.val + 1 = W_γ.length := by omega
          rw [hk_eq, Nat.mod_self] at h1
          have hj1 : j.val + 1 < W_γ.length := by omega
          rw [Nat.mod_eq_of_lt hj1] at h2
          omega
      · have hj_eq_jn : j = jn := hj_kn.trans hjn_kn.symm
        exact hW_ne_next j (congrArg (fun i : Fin W_γ.length => W_γ[i.val]'i.isLt) hj_eq_jn)

  have hPartK : ∀ t ∈ K,
      t ∈ nonSliceTris1 K W_γ S₁_open ∨
      t ∈ nonSliceTris2 K W_γ S₁_open ∨
      ∃ k : Fin W_γ.length, t = τ k := by
    intro t ht
    by_cases hAll : ∀ k : Fin W_γ.length,
        let next := (k.val + 1) % W_γ.length
        have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
        ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t)
    · have ht_ns : t ∈ nonSliceTris K W_γ :=
        List.mem_filter.mpr ⟨ht, @decide_eq_true _ (Classical.propDecidable _) hAll⟩
      let b : Bool :=
        @decide (((1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2) ∈ S₁_open)
          (Classical.propDecidable _)
      cases hb : b
      · right; left
        exact List.mem_filter.mpr ⟨ht_ns, by change (!b) = true; simp [hb]⟩
      · left
        exact List.mem_filter.mpr ⟨ht_ns, hb⟩
    · right; right
      push_neg at hAll
      rcases hAll with ⟨k, hk_seg⟩
      have hk_seg' : segment ℝ (W_γ[k.val]'k.isLt)
          (W_γ[(k.val + 1) % W_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ⊆
            surfTriHull t := by
        by_contra hNotSeg
        exact hk_seg hNotSeg
      exact ⟨k, (hτ_spec k).2.1 t ht hk_seg'⟩

  have hThreeEq : ∀ (t : R3 × R3 × R3) (a b c : R3),
      a ∈ surfTriVerts t → b ∈ surfTriVerts t → c ∈ surfTriVerts t →
      a ≠ b → a ≠ c → b ≠ c →
      surfTriVerts t = {a, b, c} := by
    intro t a b c ha hb hc hab hac hbc
    apply Set.Subset.antisymm
    · intro x hx
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hx ⊢
      rcases ha with rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> tauto
    · rintro x (rfl | rfl | rfl) <;> assumption
  have hOpenSegUniqueZ : ∀ (a b w₁ w₂ : R3),
      a 2 < Q 2 → Q 2 < b 2 →
      w₁ ∈ openSegment ℝ a b → w₂ ∈ openSegment ℝ a b →
      w₁ 2 = Q 2 → w₂ 2 = Q 2 → w₁ = w₂ := by
    intro a b w₁ w₂ ha_lt hb_gt hw₁ hw₂ hw₁z hw₂z
    have hd_ne : b 2 - a 2 ≠ 0 := by linarith
    have hEval : ∀ w : R3, w ∈ openSegment ℝ a b → w 2 = Q 2 →
        w = ((b 2 - Q 2) / (b 2 - a 2)) • a + ((Q 2 - a 2) / (b 2 - a 2)) • b := by
      intro w hw hwz
      rw [openSegment_eq_image₂] at hw
      rcases hw with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, rfl⟩
      dsimp only at hαβ hwz ⊢
      have hwz' : α * a 2 + β * b 2 = Q 2 := hwz
      have hα_eq : α = (b 2 - Q 2) / (b 2 - a 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination (b 2) * hαβ - hwz'
      have hβ_eq : β = (Q 2 - a 2) / (b 2 - a 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination hwz' - (a 2) * hαβ
      rw [hα_eq, hβ_eq]
    rw [hEval w₁ hw₁ hw₁z, hEval w₂ hw₂ hw₂z]

  have hSlice_τ : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      τ k ∈ K ∧
      τ k ∉ nonSliceTris K W_γ ∧
      W_γ[k.val]'k.isLt ≠ W_γ[kn.val]'kn.isLt ∧
      segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull (τ k) ∧
      (W_γ[k.val]'k.isLt = Q →
        W_γ[kn.val]'kn.isLt ≠ Q ∧ surfTriVerts (τ k) = {Q, u_lo kn, u_hi kn}) ∧
      (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt = Q →
        surfTriVerts (τ k) = {Q, u_lo k, u_hi k}) ∧
      (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k = u_lo kn →
        u_hi k ≠ u_hi kn ∧ surfTriVerts (τ k) = {u_lo k, u_hi k, u_hi kn}) ∧
      (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k ≠ u_lo kn →
        u_hi k = u_hi kn ∧ surfTriVerts (τ k) = {u_lo k, u_lo kn, u_hi k}) := by
    intro k kn
    have hτ_K : τ k ∈ K := (hτ_spec k).1
    have hWk_in : W_γ[k.val]'k.isLt ∈ surfTriHull (τ k) :=
      hτ_seg k (left_mem_segment ℝ _ _)
    have hWkn_in : W_γ[kn.val]'kn.isLt ∈ surfTriHull (τ k) :=
      hτ_seg k (right_mem_segment ℝ _ _)
    refine ⟨hτ_K, hτ_not_ns k, hW_ne_next k, hτ_seg k, ?_, ?_, ?_, ?_⟩
    · intro hkQ
      have hknQ : W_γ[kn.val]'kn.isLt ≠ Q := by
        intro hEq
        exact hW_ne_next k (hkQ.trans hEq.symm)
      have hQ_v : Q ∈ surfTriVerts (τ k) := hQ_in_verts (τ k) hτ_K (hkQ ▸ hWk_in)
      obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff_kn⟩ := hStrad_u kn hknQ
      obtain ⟨hlo_v, hhi_v⟩ := (hiff_kn (τ k) hτ_K).mp hWkn_in
      have hne1 : Q ≠ u_lo kn := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      have hne2 : Q ≠ u_hi kn := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      have hne3 : u_lo kn ≠ u_hi kn := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      exact ⟨hknQ, hThreeEq (τ k) Q (u_lo kn) (u_hi kn) hQ_v hlo_v hhi_v hne1 hne2 hne3⟩
    · intro hkQ hknQ
      have hQ_v : Q ∈ surfTriVerts (τ k) := hQ_in_verts (τ k) hτ_K (hknQ ▸ hWkn_in)
      obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff_k⟩ := hStrad_u k hkQ
      obtain ⟨hlo_v, hhi_v⟩ := (hiff_k (τ k) hτ_K).mp hWk_in
      have hne1 : Q ≠ u_lo k := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      have hne2 : Q ≠ u_hi k := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      have hne3 : u_lo k ≠ u_hi k := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      exact hThreeEq (τ k) Q (u_lo k) (u_hi k) hQ_v hlo_v hhi_v hne1 hne2 hne3
    · intro hkQ hknQ hulo
      obtain ⟨_, _, hlo_k_lt, hhi_k_gt, hopen_k, hiff_k⟩ := hStrad_u k hkQ
      obtain ⟨_, _, _, hhi_kn_gt, hopen_kn, hiff_kn⟩ := hStrad_u kn hknQ
      obtain ⟨hlo_k_v, hhi_k_v⟩ := (hiff_k (τ k) hτ_K).mp hWk_in
      obtain ⟨_, hhi_kn_v⟩ := (hiff_kn (τ k) hτ_K).mp hWkn_in
      have huhi_ne : u_hi k ≠ u_hi kn := by
        intro huhi
        have hopen_kn' : W_γ[kn.val]'kn.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) := by
          rwa [hulo, huhi]
        exact hW_ne_next k (hOpenSegUniqueZ (u_lo k) (u_hi k) _ _
          hlo_k_lt hhi_k_gt hopen_k hopen_kn' (hW_verts k).1 (hW_verts kn).1)
      have hne1 : u_lo k ≠ u_hi k := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      have hne2 : u_lo k ≠ u_hi kn := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      exact ⟨huhi_ne, hThreeEq (τ k) (u_lo k) (u_hi k) (u_hi kn)
        hlo_k_v hhi_k_v hhi_kn_v hne1 hne2 huhi_ne⟩
    · intro hkQ hknQ hulo_ne
      obtain ⟨_, _, hlo_k_lt, hhi_k_gt, _, hiff_k⟩ := hStrad_u k hkQ
      obtain ⟨_, _, hlo_kn_lt, hhi_kn_gt, _, hiff_kn⟩ := hStrad_u kn hknQ
      obtain ⟨hlo_k_v, hhi_k_v⟩ := (hiff_k (τ k) hτ_K).mp hWk_in
      obtain ⟨hlo_kn_v, hhi_kn_v⟩ := (hiff_kn (τ k) hτ_K).mp hWkn_in
      have hne2 : u_lo k ≠ u_hi k := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      have hne3 : u_lo kn ≠ u_hi k := fun h => by have := congrArg (fun x : R3 => x 2) h; linarith
      have hVertsEq : surfTriVerts (τ k) = {u_lo k, u_lo kn, u_hi k} :=
        hThreeEq (τ k) (u_lo k) (u_lo kn) (u_hi k)
          hlo_k_v hlo_kn_v hhi_k_v hulo_ne hne2 hne3
      have huhi_eq : u_hi k = u_hi kn := by
        rw [hVertsEq] at hhi_kn_v
        rcases hhi_kn_v with h1 | h2 | h3
        · exfalso; have := congrArg (fun x : R3 => x 2) h1; linarith
        · exfalso; have := congrArg (fun x : R3 => x 2) h2; linarith
        · exact h3.symm
      exact ⟨huhi_eq, hVertsEq⟩

  have hStradShared : ∀ k : Fin W_γ.length, ∀ t ∈ K,
      ∀ u ∈ surfTriVerts (τ k) ∩ surfTriVerts t,
      ∀ w ∈ surfTriVerts (τ k) ∩ surfTriVerts t,
      u ≠ w →
        (u 2 ≠ w 2 ∧
         (u 2 < Q 2 → Q 2 < w 2 →
           ∃ j k₂ : Fin W_γ.length,
             let kn : Fin W_γ.length :=
               ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
             let kn₂ : Fin W_γ.length :=
               ⟨(k₂.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
             W_γ[j.val]'j.isLt ≠ Q ∧
             u = u_lo j ∧
             w = u_hi j ∧
             t = τ k₂ ∧
             (j = k ∨ j = kn) ∧
             (j = k₂ ∨ j = kn₂))) := by
    intro k t ht u ⟨hu_τ, hu_t⟩ w ⟨hw_τ, hw_t⟩ huw
    refine ⟨hVertZNe t ht u hu_t w hw_t huw, ?_⟩
    intro hu_lt hw_gt
    let kn : Fin W_γ.length :=
      ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨_, _, _, _, hA1, hA2, hB2, hB1⟩ := hSlice_τ k
    have hFindJ : ∃ j : Fin W_γ.length,
        W_γ[j.val]'j.isLt ≠ Q ∧ u = u_lo j ∧ w = u_hi j ∧ (j = k ∨ j = kn) := by
      by_cases hkQ : W_γ[k.val]'k.isLt = Q
      · obtain ⟨hknQ, hV⟩ := hA1 hkQ
        obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u kn hknQ
        rw [hV] at hu_τ hw_τ
        have hu_eq : u = u_lo kn := by
          rcases hu_τ with rfl | rfl | rfl
          · exfalso; linarith
          · rfl
          · exfalso; linarith
        have hw_eq : w = u_hi kn := by
          rcases hw_τ with rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        exact ⟨kn, hknQ, hu_eq, hw_eq, Or.inr rfl⟩
      · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · have hV := hA2 hkQ hknQ
          obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hkQ
          rw [hV] at hu_τ hw_τ
          have hu_eq : u = u_lo k := by
            rcases hu_τ with rfl | rfl | rfl
            · exfalso; linarith
            · rfl
            · exfalso; linarith
          have hw_eq : w = u_hi k := by
            rcases hw_τ with rfl | rfl | rfl
            · exfalso; linarith
            · exfalso; linarith
            · rfl
          exact ⟨k, hkQ, hu_eq, hw_eq, Or.inl rfl⟩
        · by_cases hulo : u_lo k = u_lo kn
          · obtain ⟨_, hV⟩ := hB2 hkQ hknQ hulo
            obtain ⟨_, _, _, hhi_k_gt, _, _⟩ := hStrad_u k hkQ
            obtain ⟨_, _, _, hhi_kn_gt, _, _⟩ := hStrad_u kn hknQ
            rw [hV] at hu_τ hw_τ
            have hu_eq : u = u_lo k := by
              rcases hu_τ with rfl | rfl | rfl
              · rfl
              · exfalso; linarith
              · exfalso; linarith
            rcases hw_τ with rfl | rfl | rfl
            · exfalso; linarith [hu_lt, hw_gt, congrArg (fun x : R3 => x 2) hu_eq]
            · exact ⟨k, hkQ, hu_eq, rfl, Or.inl rfl⟩
            · exact ⟨kn, hknQ, hu_eq.trans hulo, rfl, Or.inr rfl⟩
          · obtain ⟨huhi, hV⟩ := hB1 hkQ hknQ hulo
            obtain ⟨_, _, hlo_k_lt, _, _, _⟩ := hStrad_u k hkQ
            obtain ⟨_, _, hlo_kn_lt, _, _, _⟩ := hStrad_u kn hknQ
            rw [hV] at hu_τ hw_τ
            have hw_eq : w = u_hi k := by
              rcases hw_τ with rfl | rfl | rfl
              · exfalso; linarith
              · exfalso; linarith
              · rfl
            rcases hu_τ with rfl | rfl | rfl
            · exact ⟨k, hkQ, rfl, hw_eq, Or.inl rfl⟩
            · exact ⟨kn, hknQ, rfl, hw_eq.trans huhi, Or.inr rfl⟩
            · exfalso; linarith [hu_lt, hw_gt, congrArg (fun x : R3 => x 2) hw_eq]
    obtain ⟨j, hj_ne, rfl, rfl, hj_or⟩ := hFindJ
    have hWj_hull : W_γ[j.val]'j.isLt ∈ surfTriHull t :=
      (((hStrad_u j hj_ne).2.2.2.2.2 t ht).mpr ⟨hu_t, hw_t⟩)
    have hWj_pl : W_γ[j.val]'j.isLt ∈ plEdgeUnion W_γ := by
      simp only [plEdgeUnion, Set.mem_iUnion]
      exact ⟨j, left_mem_segment ℝ _ _⟩
    have hex_k2 : ∃ k₂ : Fin W_γ.length,
        let next := (k₂.val + 1) % W_γ.length
        have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)
        segment ℝ (W_γ[k₂.val]'k₂.isLt) (W_γ[next]'hn) ⊆ surfTriHull t := by
      by_contra hNoSlice
      push_neg at hNoSlice
      have hSubQ := hW_nonSlice t ht hNoSlice
      exact hj_ne (Set.mem_singleton_iff.mp (hSubQ ⟨hWj_hull, hWj_pl⟩))
    obtain ⟨k₂, hk₂_seg⟩ := hex_k2
    have ht_eq : t = τ k₂ := (hτ_spec k₂).2.1 t ht hk₂_seg
    let kn₂ : Fin W_γ.length :=
      ⟨(k₂.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
    have hWj_seg₂ : W_γ[j.val]'j.isLt ∈
        segment ℝ (W_γ[k₂.val]'k₂.isLt) (W_γ[kn₂.val]'kn₂.isLt) := by
      rw [← (hτ_spec k₂).2.2]
      exact ⟨ht_eq ▸ hWj_hull, (hW_verts j).1⟩
    exact ⟨j, k₂, hj_ne, rfl, rfl, ht_eq, hj_or, hVertEdgeInc j k₂ hWj_seg₂⟩

  exact ⟨τ, hInj_τ, hSlice_τ, hPartK, hNeVertsK, hStradShared⟩


theorem hemisphere_seam_vertex_separation : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3) (δ : ℝ) (z_dep z_elev : Fin W_γ.length → ℝ),
      IsConformingTriList K →
      IsGenericHeightDir K eVertical →
      SaddleSliceSpec K Q W_γ S₁_open S₂_open →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        u_lo k ∈ surfVertFinset K ∧
        u_hi k ∈ surfVertFinset K ∧
        (u_lo k) 2 < Q 2 ∧
        Q 2 < (u_hi k) 2 ∧
        W_γ[k.val]'k.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) ∧
        (∀ t ∈ K, W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
          u_lo k ∈ surfTriVerts t ∧ u_hi k ∈ surfTriVerts t)) →
      0 < δ →
      (∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2|) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_dep k = Q 2 ∧ z_elev k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧ z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ)) →
      let wL := wLiftAtZ Q W_γ u_lo u_hi
      let V_γ_lo := List.ofFn (fun k : Fin W_γ.length => wL k (z_dep k))
      let V_γ_hi := List.ofFn (fun k : Fin W_γ.length => wL k (z_elev k))
      let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
      let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
      let U₁_plus := collarU1Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
      let U₂_plus := collarU2Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
      plEdgeUnion V_γ_lo ⊆ surfCarrier U₁_plus ∩ surfCarrier U₂_trim ∧
      plEdgeUnion V_γ_hi ⊆ surfCarrier U₂_plus ∩ surfCarrier U₁_trim ∧
      (∀ A₁ ∈ U₁_plus, ∀ A₂ ∈ U₂_trim,
        convexHull ℝ (surfTriVerts A₁ ∩ surfTriVerts A₂) ⊆ plEdgeUnion V_γ_lo) ∧
      (∀ A₁ ∈ U₂_plus, ∀ A₂ ∈ U₁_trim,
        convexHull ℝ (surfTriVerts A₁ ∩ surfTriVerts A₂) ⊆ plEdgeUnion V_γ_hi) :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
    hConfK _hGenK hSlice hStrad_u hδ_pos hVertSep4 _hZ_root hZ_act
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  let V_γ_lo := List.ofFn (fun k : Fin W_γ.length => wL k (z_dep k))
  let V_γ_hi := List.ofFn (fun k : Fin W_γ.length => wL k (z_elev k))
  let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
  let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
  let U₁_plus := collarU1Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
  let U₂_plus := collarU2Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev

  have hDecT : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have hDecF : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h

  rcases hSlice with ⟨hQ_sad, _, hm3, hSimpleP, _, _, hRootCases, hW_verts,
    hSliceTri, hNonSliceQ, hDisjS, hComplEq, _, _, _, _, hClosed1, hClosed2⟩
  have hm_pos : 0 < W_γ.length := by omega
  let nextIdx : Fin W_γ.length → Fin W_γ.length :=
    fun k => ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

  have hMemVertFinset : ∀ {t : R3 × R3 × R3}, t ∈ K → ∀ {v : R3}, v ∈ surfTriVerts t →
      v ∈ surfVertFinset K := by
    intro t ht v hv
    simp only [surfVertFinset, List.mem_toFinset]
    refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp [surfTriVertList]

  have hNeOfZ : ∀ {x y : R3}, x 2 < y 2 → x ≠ y := by
    intro x y hlt hEq
    rw [hEq] at hlt
    exact lt_irrefl _ hlt

  
  have hQ_vertK : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
  have hQ_flat : Q ∈ K.flatMap surfTriVertList := by
    simpa only [surfVertFinset, List.mem_toFinset] using hQ_vertK

  have hQ_in_verts : ∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t := by
    intro t ht hQhull
    obtain ⟨t_Q, ht_Q, hQ_vlist⟩ := List.mem_flatMap.mp hQ_flat
    have hQ_vtQ : Q ∈ surfTriVerts t_Q := by
      simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hQ_vlist
      simpa only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] using hQ_vlist
    have hQ_hullQ : Q ∈ surfTriHull t_Q := subset_convexHull ℝ (surfTriVerts t_Q) hQ_vtQ
    have hQ_inter : Q ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts t_Q) := by
      rw [← hConfK.2.2.2 t ht t_Q ht_Q]
      exact ⟨hQhull, hQ_hullQ⟩
    by_contra hNot
    have hCol_tQ : Collinear ℝ (surfTriVerts t_Q) := by
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ_vtQ
      rcases hQ_vtQ with hQ1 | hQ2 | hQ3
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.2.1, t_Q.2.2} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · exfalso; exact hNot (hQ1 ▸ hx1 ▸ hxt)
          · simp [hx2]
          · simp [hx3]
        have hAff : Q ∈ affineSpan ℝ ({t_Q.2.1, t_Q.2.2} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        simpa only [surfTriVerts, ← hQ1] using collinear_insert_of_mem_affineSpan_pair hAff
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.2} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · simp [hx1]
          · exfalso; exact hNot (hQ2 ▸ hx2 ▸ hxt)
          · simp [hx3]
        have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.2} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        have hCol := collinear_insert_of_mem_affineSpan_pair hAff
        have hSetEq : ({Q, t_Q.1, t_Q.2.2} : Set R3) = surfTriVerts t_Q := by
          ext z; simp [surfTriVerts, hQ2]; tauto
        rwa [hSetEq] at hCol
      · have hSub : surfTriVerts t ∩ surfTriVerts t_Q ⊆ ({t_Q.1, t_Q.2.1} : Set R3) := by
          rintro x ⟨hxt, hxtQ⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxtQ
          rcases hxtQ with hx1 | hx2 | hx3
          · simp [hx1]
          · simp [hx2]
          · exfalso; exact hNot (hQ3 ▸ hx3 ▸ hxt)
        have hAff : Q ∈ affineSpan ℝ ({t_Q.1, t_Q.2.1} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub hQ_inter)
        have hCol := collinear_insert_of_mem_affineSpan_pair hAff
        have hSetEq : ({Q, t_Q.1, t_Q.2.1} : Set R3) = surfTriVerts t_Q := by
          ext z; simp [surfTriVerts, hQ3]; tauto
        rwa [hSetEq] at hCol
    exact hConfK.2.1 t_Q ht_Q hCol_tQ

  
  have hAdjNe : ∀ k : Fin W_γ.length,
      W_γ[k.val]'k.isLt ≠ W_γ[(nextIdx k).val]'(nextIdx k).isLt := by
    intro k hEq
    have hkP : k.val < (W_γ.map projXY).length := by simp [k.isLt]
    have hNe2D := hSimpleP.2.1 ⟨k.val, hkP⟩
    apply hNe2D
    simp only [List.length_map, List.getElem_map]
    exact congrArg projXY hEq

  
  have hPig4in3 : ∀ {t : R3 × R3 × R3} {a b c d : R3},
      a ∈ surfTriVerts t → b ∈ surfTriVerts t → c ∈ surfTriVerts t → d ∈ surfTriVerts t →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c = d := by
    rintro ⟨v₁, v₂, v₃⟩ a b c d ha hb hc hd hab hac had hbc hbd
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      simp_all

  have hNoQ_not_pl : (∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q) →
      Q ∉ plEdgeUnion W_γ := by
    intro hNoQ hQ_pl
    simp only [plEdgeUnion, Set.mem_iUnion] at hQ_pl
    rcases hQ_pl with ⟨k, hQ_seg⟩
    let kn := nextIdx k
    obtain ⟨t, htK, _, hSliceEq, _, _, _, _⟩ := hSliceTri k
    have hQ_hull : Q ∈ surfTriHull t := by
      have hMem : Q ∈ surfTriHull t ∩ {y : R3 | y 2 = Q 2} := by
        rw [hSliceEq]; exact hQ_seg
      exact hMem.1
    have hWk_hull : W_γ[k.val]'k.isLt ∈ surfTriHull t := by
      have hMem : W_γ[k.val]'k.isLt ∈ surfTriHull t ∩ {y : R3 | y 2 = Q 2} := by
        rw [hSliceEq]; exact left_mem_segment ℝ _ _
      exact hMem.1
    have hWkn_hull : W_γ[kn.val]'kn.isLt ∈ surfTriHull t := by
      have hMem : W_γ[kn.val]'kn.isLt ∈ surfTriHull t ∩ {y : R3 | y 2 = Q 2} := by
        rw [hSliceEq]; exact right_mem_segment ℝ _ _
      exact hMem.1
    have hQ_vt : Q ∈ surfTriVerts t := hQ_in_verts t htK hQ_hull
    obtain ⟨_, _, hlo_k_lt, hhi_k_gt, hWk_open, hWk_iff⟩ := hStrad_u k (hNoQ k)
    obtain ⟨_, _, hlo_kn_lt, hhi_kn_gt, hWkn_open, hWkn_iff⟩ := hStrad_u kn (hNoQ kn)
    obtain ⟨hlo_k_vt, hhi_k_vt⟩ := (hWk_iff t htK).mp hWk_hull
    obtain ⟨hlo_kn_vt, hhi_kn_vt⟩ := (hWkn_iff t htK).mp hWkn_hull
    have hulo_eq : u_lo k = u_lo kn :=
      hPig4in3 hQ_vt hhi_k_vt hlo_k_vt hlo_kn_vt
        (hNeOfZ hhi_k_gt) (hNeOfZ hlo_k_lt).symm (hNeOfZ hlo_kn_lt).symm
        (hNeOfZ (lt_trans hlo_k_lt hhi_k_gt)).symm
        (hNeOfZ (lt_trans hlo_kn_lt hhi_k_gt)).symm
    have huhi_eq : u_hi k = u_hi kn :=
      hPig4in3 hQ_vt hlo_k_vt hhi_k_vt hhi_kn_vt
        (hNeOfZ hlo_k_lt).symm (hNeOfZ hhi_k_gt) (hNeOfZ hhi_kn_gt)
        (hNeOfZ (lt_trans hlo_k_lt hhi_k_gt))
        (hNeOfZ (lt_trans hlo_k_lt hhi_kn_gt))
    rw [← hulo_eq, ← huhi_eq] at hWkn_open
    rw [openSegment_eq_image₂] at hWk_open hWkn_open
    rcases hWk_open with ⟨⟨a₁, b₁⟩, ⟨_, _, hab₁⟩, hEq₁⟩
    rcases hWkn_open with ⟨⟨a₂, b₂⟩, ⟨_, _, hab₂⟩, hEq₂⟩
    dsimp only at hab₁ hEq₁ hab₂ hEq₂
    have hz₁ : a₁ * (u_lo k) 2 + b₁ * (u_hi k) 2 = Q 2 := by
      calc a₁ * (u_lo k) 2 + b₁ * (u_hi k) 2
          = (a₁ • u_lo k + b₁ • u_hi k) 2 := rfl
        _ = (W_γ[k.val]'k.isLt) 2 := by rw [hEq₁]
        _ = Q 2 := (hW_verts k).1
    have hz₂ : a₂ * (u_lo k) 2 + b₂ * (u_hi k) 2 = Q 2 := by
      calc a₂ * (u_lo k) 2 + b₂ * (u_hi k) 2
          = (a₂ • u_lo k + b₂ • u_hi k) 2 := rfl
        _ = (W_γ[kn.val]'kn.isLt) 2 := by rw [hEq₂]
        _ = Q 2 := (hW_verts kn).1
    have hd_pos : 0 < (u_hi k) 2 - (u_lo k) 2 := by linarith
    have hb_prod : (b₁ - b₂) * ((u_hi k) 2 - (u_lo k) 2) = 0 := by
      linear_combination (hz₁ - hz₂) - (u_lo k) 2 * (hab₁ - hab₂)
    have hb_eq : b₁ = b₂ := by
      rcases mul_eq_zero.mp hb_prod with h0 | h0
      · linarith
      · linarith
    have ha_eq : a₁ = a₂ := by linarith
    apply hAdjNe k
    rw [← hEq₁, ← hEq₂, ha_eq, hb_eq]

  
  have hwL_Q : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt = Q → wL j z = Q := by
    intro j z hjQ
    dsimp only [wL, wLiftAtZ]
    rw [hDecT hjQ]
    simp

  have hwL_z_eq : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt ≠ Q →
      (wL j z) 2 = z := by
    intro j z hj_ne
    obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u j hj_ne
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := by linarith
    dsimp only [wL, wLiftAtZ]
    rw [hDecF hj_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (((u_hi j) 2 - z) / ((u_hi j) 2 - (u_lo j) 2)) * (u_lo j) 2 +
      ((z - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2)) * (u_hi j) 2 = z
    field_simp [hd_ne]
    ring

  have hwL_dep_sep : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
      wL j (z_dep j) ≠ Q ∧ |(wL j (z_dep j)) 2 - Q 2| < δ := by
    intro j hj_ne
    obtain ⟨hz_lo, hz_hi⟩ := (hZ_act j hj_ne).1
    have hz_eq := hwL_z_eq j (z_dep j) hj_ne
    refine ⟨?_, ?_⟩
    · intro hEq
      rw [hEq] at hz_eq
      linarith
    · rw [hz_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

  have hwL_elev_sep : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
      wL j (z_elev j) ≠ Q ∧ |(wL j (z_elev j)) 2 - Q 2| < δ := by
    intro j hj_ne
    obtain ⟨hz_lo, hz_hi⟩ := (hZ_act j hj_ne).2
    have hz_eq := hwL_z_eq j (z_elev j) hj_ne
    refine ⟨?_, ?_⟩
    · intro hEq
      rw [hEq] at hz_eq
      linarith
    · rw [hz_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

  
  have hSeamSegInStrip : ∀ k : Fin W_γ.length,
      let kn := nextIdx k
      segment ℝ (wL k (z_elev k)) (wL kn (z_elev kn)) ⊆
        surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) ∧
      segment ℝ (wL k (z_dep k)) (wL kn (z_dep kn)) ⊆
        surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) := by
    intro k kn
    have hInStrip : ∀ T ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k,
        surfTriHull T ⊆ surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) := by
      intro T hT x hx
      simp only [surfCarrier, Set.mem_iUnion, collarStripTris]
      exact ⟨T, List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hT⟩, hx⟩
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · have hw1 : wL k (z_elev k) = Q := hwL_Q k (z_elev k) hkQ
      have hw2 : wL k (z_dep k) = Q := hwL_Q k (z_dep k) hkQ
      let T0 : R3 × R3 × R3 := (Q, wL kn (z_dep kn), wL kn (z_elev kn))
      have hT0 : T0 ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
        unfold stripSliceTrisAt; dsimp only; rw [hDecT hkQ]; simp [T0, wL, kn, nextIdx]
      constructor
      · rw [hw1]
        exact Set.Subset.trans
          (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
          (hInStrip T0 hT0)
      · rw [hw2]
        exact Set.Subset.trans
          (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
          (hInStrip T0 hT0)
    · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
      · have hw1 : wL kn (z_elev kn) = Q := hwL_Q kn (z_elev kn) hknQ
        have hw2 : wL kn (z_dep kn) = Q := hwL_Q kn (z_dep kn) hknQ
        let T0 : R3 × R3 × R3 := (Q, wL k (z_dep k), wL k (z_elev k))
        have hT0 : T0 ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
          unfold stripSliceTrisAt; dsimp only
          rw [hDecF hkQ, hDecT hknQ]; simp [T0, wL]
        constructor
        · rw [hw1]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInStrip T0 hT0)
        · rw [hw2]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInStrip T0 hT0)
      · let i₀ := if k.val < kn.val then k else kn
        let i₁ := if k.val < kn.val then kn else k
        let T_lo : R3 × R3 × R3 := (wL i₀ (z_dep i₀), wL i₁ (z_dep i₁), wL i₁ (z_elev i₁))
        let T_hi : R3 × R3 × R3 := (wL i₀ (z_dep i₀), wL i₁ (z_elev i₁), wL i₀ (z_elev i₀))
        have hT_lo : T_lo ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
          unfold stripSliceTrisAt; dsimp only
          rw [hDecF hkQ, hDecF hknQ]
          by_cases hlt : k.val < kn.val <;> simp [T_lo, i₀, i₁, wL, kn, nextIdx, hlt]
        have hT_hi : T_hi ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
          unfold stripSliceTrisAt; dsimp only
          rw [hDecF hkQ, hDecF hknQ]
          by_cases hlt : k.val < kn.val <;> simp [T_hi, i₀, i₁, wL, kn, nextIdx, hlt]
        constructor
        · refine Set.Subset.trans (segment_subset_convexHull ?_ ?_) (hInStrip T_hi hT_hi)
          · by_cases hlt : k.val < kn.val <;> simp [T_hi, surfTriVerts, i₀, i₁, hlt]
          · by_cases hlt : k.val < kn.val <;> simp [T_hi, surfTriVerts, i₀, i₁, hlt]
        · refine Set.Subset.trans (segment_subset_convexHull ?_ ?_) (hInStrip T_lo hT_lo)
          · by_cases hlt : k.val < kn.val <;> simp [T_lo, surfTriVerts, i₀, i₁, hlt]
          · by_cases hlt : k.val < kn.val <;> simp [T_lo, surfTriVerts, i₀, i₁, hlt]

  have hSeamSegInLo : ∀ k : Fin W_γ.length,
      let kn := nextIdx k
      segment ℝ (wL k (z_dep k)) (wL kn (z_dep kn)) ⊆ surfCarrier U₂_trim := by
    intro k kn
    have hInLo : ∀ T ∈ lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k,
        surfTriHull T ⊆ surfCarrier U₂_trim := by
      intro T hT x hx
      simp only [surfCarrier, Set.mem_iUnion, U₂_trim, collarU2Trim]
      exact ⟨T, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hT⟩), hx⟩
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · rw [hwL_Q k (z_dep k) hkQ]
      let T0 : R3 × R3 × R3 := (Q, u_lo kn, wL kn (z_dep kn))
      have hT0 : T0 ∈ lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k := by
        unfold lowerSliceTrisAt; dsimp only; rw [hDecT hkQ]; simp [T0, wL, kn, nextIdx]
      exact Set.Subset.trans
        (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
        (hInLo T0 hT0)
    · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
      · rw [hwL_Q kn (z_dep kn) hknQ]
        let T0 : R3 × R3 × R3 := (Q, u_lo k, wL k (z_dep k))
        have hT0 : T0 ∈ lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k := by
          unfold lowerSliceTrisAt; dsimp only; rw [hDecF hkQ, hDecT hknQ]; simp [T0, wL]
        exact Set.Subset.trans
          (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
          (hInLo T0 hT0)
      · by_cases hulo : u_lo k = u_lo kn
        · let T0 : R3 × R3 × R3 := (u_lo k, wL k (z_dep k), wL kn (z_dep kn))
          have hT0 : T0 ∈ lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k := by
            unfold lowerSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo]; simp [T0, wL, kn, nextIdx]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInLo T0 hT0)
        · let T0 : R3 × R3 × R3 := (u_lo k, wL kn (z_dep kn), wL k (z_dep k))
          have hT0 : T0 ∈ lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k := by
            unfold lowerSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo]; simp [T0, wL, kn, nextIdx]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInLo T0 hT0)

  have hSeamSegInHi : ∀ k : Fin W_γ.length,
      let kn := nextIdx k
      segment ℝ (wL k (z_elev k)) (wL kn (z_elev kn)) ⊆ surfCarrier U₁_trim := by
    intro k kn
    have hInHi : ∀ T ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k,
        surfTriHull T ⊆ surfCarrier U₁_trim := by
      intro T hT x hx
      simp only [surfCarrier, Set.mem_iUnion, U₁_trim, collarU1Trim]
      exact ⟨T, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hT⟩), hx⟩
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · rw [hwL_Q k (z_elev k) hkQ]
      let T0 : R3 × R3 × R3 := (Q, wL kn (z_elev kn), u_hi kn)
      have hT0 : T0 ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k := by
        unfold upperSliceTrisAt; dsimp only; rw [hDecT hkQ]; simp [T0, wL, kn, nextIdx]
      exact Set.Subset.trans
        (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
        (hInHi T0 hT0)
    · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
      · rw [hwL_Q kn (z_elev kn) hknQ]
        let T0 : R3 × R3 × R3 := (Q, wL k (z_elev k), u_hi k)
        have hT0 : T0 ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k := by
          unfold upperSliceTrisAt; dsimp only; rw [hDecF hkQ, hDecT hknQ]; simp [T0, wL]
        exact Set.Subset.trans
          (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
          (hInHi T0 hT0)
      · by_cases hulo : u_lo k = u_lo kn
        · let T0 : R3 × R3 × R3 := (wL k (z_elev k), u_hi kn, wL kn (z_elev kn))
          have hT0 : T0 ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k := by
            unfold upperSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo]; simp [T0, wL, kn, nextIdx]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInHi T0 hT0)
        · let T0 : R3 × R3 × R3 := (wL k (z_elev k), wL kn (z_elev kn), u_hi k)
          have hT0 : T0 ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k := by
            unfold upperSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo]; simp [T0, wL, kn, nextIdx]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInHi T0 hT0)

  have hOut1 : plEdgeUnion V_γ_lo ⊆ surfCarrier U₁_plus ∩ surfCarrier U₂_trim := by
    intro x hx
    simp only [plEdgeUnion, Set.mem_iUnion] at hx
    rcases hx with ⟨j, hxj⟩
    have hjW : j.val < W_γ.length := by simpa [V_γ_lo] using j.isLt
    let kw : Fin W_γ.length := ⟨j.val, hjW⟩
    let knw : Fin W_γ.length := nextIdx kw
    have h1 : V_γ_lo[j.val]'j.isLt = wL kw (z_dep kw) := by simp [V_γ_lo, kw]
    have h2 : V_γ_lo[(j.val + 1) % V_γ_lo.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        wL knw (z_dep knw) := by simp [V_γ_lo, kw, knw, nextIdx]
    rw [h1, h2] at hxj
    refine ⟨?_, hSeamSegInLo kw hxj⟩
    have hxStr := (hSeamSegInStrip kw).2 hxj
    simp only [surfCarrier, Set.mem_iUnion, U₁_plus, collarU1Plus] at hxStr ⊢
    rcases hxStr with ⟨T, hT, hxT⟩
    exact ⟨T, List.mem_append_right _ hT, hxT⟩

  have hOut2 : plEdgeUnion V_γ_hi ⊆ surfCarrier U₂_plus ∩ surfCarrier U₁_trim := by
    intro x hx
    simp only [plEdgeUnion, Set.mem_iUnion] at hx
    rcases hx with ⟨j, hxj⟩
    have hjW : j.val < W_γ.length := by simpa [V_γ_hi] using j.isLt
    let kw : Fin W_γ.length := ⟨j.val, hjW⟩
    let knw : Fin W_γ.length := nextIdx kw
    have h1 : V_γ_hi[j.val]'j.isLt = wL kw (z_elev kw) := by simp [V_γ_hi, kw]
    have h2 : V_γ_hi[(j.val + 1) % V_γ_hi.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        wL knw (z_elev knw) := by simp [V_γ_hi, kw, knw, nextIdx]
    rw [h1, h2] at hxj
    refine ⟨?_, hSeamSegInHi kw hxj⟩
    have hxStr := (hSeamSegInStrip kw).1 hxj
    simp only [surfCarrier, Set.mem_iUnion, U₂_plus, collarU2Plus] at hxStr ⊢
    rcases hxStr with ⟨T, hT, hxT⟩
    exact ⟨T, List.mem_append_right _ hT, hxT⟩

  have hSegInPlEdge : ∀ (z_fn : Fin W_γ.length → ℝ) (k : Fin W_γ.length),
      segment ℝ (wL k (z_fn k)) (wL (nextIdx k) (z_fn (nextIdx k))) ⊆
        plEdgeUnion (List.ofFn (fun r : Fin W_γ.length => wL r (z_fn r))) := by
    intro z_fn k x hx
    let L := List.ofFn (fun r : Fin W_γ.length => wL r (z_fn r))
    have hkL : k.val < L.length := by simp [L, k.isLt]
    simp only [plEdgeUnion, Set.mem_iUnion]
    refine ⟨⟨k.val, hkL⟩, ?_⟩
    have h1 : L[k.val]'hkL = wL k (z_fn k) := by simp [L]
    have h2 : L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkL)) =
        wL (nextIdx k) (z_fn (nextIdx k)) := by simp [L, nextIdx]
    rwa [h1, h2]

  
  have hNonSliceSegSide : ∀ {t : R3 × R3 × R3}, t ∈ nonSliceTris K W_γ →
      ∀ {v : R3}, v ∈ surfTriVerts t → (v ≠ Q ∨ Q ∉ plEdgeUnion W_γ) →
      let c_t : R3 := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
      segment ℝ v c_t ⊆ S₁_open ∨ segment ℝ v c_t ⊆ S₂_open := by
    intro t ht_ns v hv hv_cond c_t
    obtain ⟨htK, ht_dec⟩ := List.mem_filter.mp ht_ns
    have hNotSub : ∀ k : Fin W_γ.length,
        let next := (k.val + 1) % W_γ.length
        have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
        ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t) :=
      @of_decide_eq_true _ (Classical.propDecidable _) ht_dec
    have hInterQ : surfTriHull t ∩ plEdgeUnion W_γ ⊆ {Q} := hNonSliceQ t htK hNotSub
    have hct_hull : c_t ∈ surfTriHull t := by
      let m23 : R3 := (1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2
      have hm23 : m23 ∈ surfTriHull t :=
        convex_convexHull ℝ (surfTriVerts t)
          (subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts]))
          (subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts]))
          (by norm_num) (by norm_num) (by norm_num)
      have hcomb : (1 / 3 : ℝ) • t.1 + (2 / 3 : ℝ) • m23 ∈ surfTriHull t :=
        convex_convexHull ℝ (surfTriVerts t)
          (subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts]))
          hm23 (by norm_num) (by norm_num) (by norm_num)
      have hEq : (1 / 3 : ℝ) • t.1 + (2 / 3 : ℝ) • m23 = c_t := by
        ext i
        simp only [c_t, m23, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rwa [hEq] at hcomb
    have hv_hull : v ∈ surfTriHull t := subset_convexHull ℝ (surfTriVerts t) hv
    have hSeg_hull : segment ℝ v c_t ⊆ surfTriHull t :=
      (convex_convexHull ℝ (surfTriVerts t)).segment_subset hv_hull hct_hull
    have hSeg_disj_pl : ∀ x ∈ segment ℝ v c_t, x ∉ plEdgeUnion W_γ := by
      intro x hx_seg hx_pl
      have hxQ : x = Q :=
        Set.mem_singleton_iff.mp (hInterQ ⟨hSeg_hull hx_seg, hx_pl⟩)
      rw [hxQ] at hx_seg hx_pl
      rcases hv_cond with hv_ne | hQ_not_pl
      · have hQ_hull : Q ∈ surfTriHull t := hSeg_hull hx_seg
        have hQ_vt : Q ∈ surfTriVerts t := hQ_in_verts t htK hQ_hull
        rw [segment_eq_image₂] at hx_seg
        rcases hx_seg with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hComb⟩
        dsimp only at hab hComb
        have hb_ne : b ≠ 0 := by
          intro hb0
          have ha1 : a = 1 := by linarith
          rw [hb0, ha1, one_smul, zero_smul, add_zero] at hComb
          exact hv_ne hComb
        let w_rem : R3 := t.1 + t.2.1 + t.2.2 - v - Q
        have hw_aff : w_rem = ((3 - b) / b) • (Q - v) +ᵥ v := by
          ext i
          have hComb_i : a * v i + b * ((1 / 3 : ℝ) * t.1 i + (1 / 3 : ℝ) * t.2.1 i +
              (1 / 3 : ℝ) * t.2.2 i) = Q i := by
            simpa only [c_t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
              congrArg (fun z : R3 => z i) hComb
          have hCancel : ((3 - b) / b) * b = 3 - b := div_mul_cancel₀ (3 - b) hb_ne
          simp only [w_rem, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          have hDiff0 : (t.1 i + t.2.1 i + t.2.2 i - v i - Q i -
              (((3 - b) / b) * (Q i - v i) + v i)) * b = 0 := by
            linear_combination 3 * hComb_i - 3 * (v i) * hab - (Q i - v i) * hCancel
          rcases mul_eq_zero.mp hDiff0 with h0 | h0
          · linarith
          · exact absurd h0 hb_ne
        have hCol3 : Collinear ℝ ({v, Q, w_rem} : Set R3) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨v, Q - v, ?_⟩
          rintro p (rfl | rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp [vadd_eq_add]⟩
          · exact ⟨(3 - b) / b, hw_aff⟩
        have hSubCol : surfTriVerts t ⊆ ({v, Q, w_rem} : Set R3) := by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hQ_vt
          rcases hv with hv1 | hv2 | hv3 <;> rcases hQ_vt with hQ1 | hQ2 | hQ3
          · exact absurd (hv1.trans hQ1.symm) hv_ne
          · rintro z (rfl | rfl | rfl)
            · exact Set.mem_insert_iff.mpr (Or.inl hv1.symm)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hQ2.symm))
            · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
              dsimp only [w_rem]; rw [hv1, hQ2]; abel
          · rintro z (rfl | rfl | rfl)
            · exact Set.mem_insert_iff.mpr (Or.inl hv1.symm)
            · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
              dsimp only [w_rem]; rw [hv1, hQ3]; abel
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hQ3.symm))
          · rintro z (rfl | rfl | rfl)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hQ1.symm))
            · exact Set.mem_insert_iff.mpr (Or.inl hv2.symm)
            · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
              dsimp only [w_rem]; rw [hv2, hQ1]; abel
          · exact absurd (hv2.trans hQ2.symm) hv_ne
          · rintro z (rfl | rfl | rfl)
            · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
              dsimp only [w_rem]; rw [hv2, hQ3]; abel
            · exact Set.mem_insert_iff.mpr (Or.inl hv2.symm)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hQ3.symm))
          · rintro z (rfl | rfl | rfl)
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hQ1.symm))
            · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
              dsimp only [w_rem]; rw [hv3, hQ1]; abel
            · exact Set.mem_insert_iff.mpr (Or.inl hv3.symm)
          · rintro z (rfl | rfl | rfl)
            · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_))
              dsimp only [w_rem]; rw [hv3, hQ2]; abel
            · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hQ2.symm))
            · exact Set.mem_insert_iff.mpr (Or.inl hv3.symm)
          · exact absurd (hv3.trans hQ3.symm) hv_ne
        exact hConfK.2.1 t htK (Collinear.subset hSubCol hCol3)
      · exact hQ_not_pl hx_pl
    let F₁ : Set R3 := S₁_open ∪ plEdgeUnion W_γ
    let F₂ : Set R3 := S₂_open ∪ plEdgeUnion W_γ
    have hSeg_sub_U : segment ℝ v c_t ⊆ F₁ ∪ F₂ := by
      intro x hx
      have hxK : x ∈ surfCarrier K := by
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨t, htK, hSeg_hull hx⟩
      have hxDiff : x ∈ surfCarrier K \ plEdgeUnion W_γ := ⟨hxK, hSeg_disj_pl x hx⟩
      rw [hComplEq] at hxDiff
      rcases hxDiff with hx1 | hx2
      · exact Or.inl (Or.inl hx1)
      · exact Or.inr (Or.inl hx2)
    have hSeg_inter_empty : segment ℝ v c_t ∩ (F₁ ∩ F₂) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx_seg, hx1 | hx_pl, hx2 | hx_pl⟩
      · exact Set.disjoint_left.mp hDisjS hx1 hx2
      · exact hSeg_disj_pl x hx_seg hx_pl
      · exact hSeg_disj_pl x hx_seg hx_pl
      · exact hSeg_disj_pl x hx_seg hx_pl
    have hPreSeg : IsPreconnected (segment ℝ v c_t) := (convex_segment v c_t).isPreconnected
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPreSeg F₁ F₂
        hClosed1 hClosed2 hSeg_sub_U hSeg_inter_empty with hSub1 | hSub2
    · left
      intro x hx
      rcases hSub1 hx with hx1 | hx_pl
      · exact hx1
      · exact False.elim (hSeg_disj_pl x hx hx_pl)
    · right
      intro x hx
      rcases hSub2 hx with hx2 | hx_pl
      · exact hx2
      · exact False.elim (hSeg_disj_pl x hx hx_pl)

  have hVertNS1 : ∀ {t : R3 × R3 × R3}, t ∈ nonSliceTris1 K W_γ S₁_open →
      ∀ {v : R3}, v ∈ surfTriVerts t → (v ≠ Q ∨ Q ∉ plEdgeUnion W_γ) → v ∈ S₁_open := by
    intro t ht1 v hv hv_cond
    obtain ⟨ht_ns, hc_dec⟩ := List.mem_filter.mp ht1
    have hc_in : (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 ∈ S₁_open :=
      @of_decide_eq_true _ (Classical.propDecidable _) hc_dec
    rcases hNonSliceSegSide ht_ns hv hv_cond with hSub1 | hSub2
    · exact hSub1 (left_mem_segment ℝ _ _)
    · exfalso
      exact Set.disjoint_left.mp hDisjS hc_in (hSub2 (right_mem_segment ℝ _ _))

  have hVertNS2 : ∀ {t : R3 × R3 × R3}, t ∈ nonSliceTris2 K W_γ S₁_open →
      ∀ {v : R3}, v ∈ surfTriVerts t → (v ≠ Q ∨ Q ∉ plEdgeUnion W_γ) → v ∈ S₂_open := by
    intro t ht2 v hv hv_cond
    obtain ⟨ht_ns, hc_dec⟩ := List.mem_filter.mp ht2
    have hc_not : (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 ∉ S₁_open := by
      intro hc_in
      rw [hDecT hc_in] at hc_dec
      cases hc_dec
    rcases hNonSliceSegSide ht_ns hv hv_cond with hSub1 | hSub2
    · exfalso
      exact hc_not (hSub1 (right_mem_segment ℝ _ _))
    · exact hSub2 (left_mem_segment ℝ _ _)

  have hStradSide : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
      u_hi j ∈ S₁_open ∧ u_lo j ∈ S₂_open := by
    intro j hj_ne
    obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff⟩ := hStrad_u j hj_ne
    obtain ⟨t, htK, _, hSliceEq, _, _, hUpSub, hLoSub⟩ := hSliceTri j
    have hWj_hull : W_γ[j.val]'j.isLt ∈ surfTriHull t := by
      have hMem : W_γ[j.val]'j.isLt ∈ surfTriHull t ∩ {y : R3 | y 2 = Q 2} := by
        rw [hSliceEq]; exact left_mem_segment ℝ _ _
      exact hMem.1
    obtain ⟨hlo_vt, hhi_vt⟩ := (hiff t htK).mp hWj_hull
    refine ⟨?_, ?_⟩
    · apply hUpSub
      refine ⟨⟨subset_convexHull ℝ (surfTriVerts t) hhi_vt, ?_⟩, hhi_gt⟩
      intro hMemSeg
      rw [← hSliceEq] at hMemSeg
      exact ne_of_gt hhi_gt hMemSeg.2
    · apply hLoSub
      refine ⟨⟨subset_convexHull ℝ (surfTriVerts t) hlo_vt, ?_⟩, hlo_lt⟩
      intro hMemSeg
      rw [← hSliceEq] at hMemSeg
      exact ne_of_lt hlo_lt hMemSeg.2

  
  have hVertU1Plus : ∀ A₁ ∈ U₁_plus, ∀ u ∈ surfTriVerts A₁,
      (u = Q ∧ (A₁ ∈ nonSliceTris1 K W_γ S₁_open ∨
        ∃ j : Fin W_γ.length, W_γ[j.val]'j.isLt = Q)) ∨
      (u ≠ Q ∧ |u 2 - Q 2| < δ) ∨
      (u ≠ Q ∧ u ∈ S₁_open) := by
    intro A₁ hA₁ u hu
    have hHiVert : ∀ r : Fin W_γ.length, W_γ[r.val]'r.isLt ≠ Q →
        u_hi r ≠ Q ∧ u_hi r ∈ S₁_open := by
      intro r hr
      exact ⟨hNeOfZ (hStrad_u r hr).2.2.2.1 |>.symm, (hStradSide r hr).1⟩
    dsimp only [U₁_plus, collarU1Plus, collarU1Trim, collarStripTris] at hA₁
    rcases List.mem_append.mp hA₁ with hTrim | hStr
    · rcases List.mem_append.mp hTrim with hNS1 | hUp
      · by_cases huQ : u = Q
        · exact Or.inl ⟨huQ, Or.inl hNS1⟩
        · exact Or.inr (Or.inr ⟨huQ, hVertNS1 hNS1 hu (Or.inl huQ)⟩)
      · obtain ⟨k, _, hAk⟩ := List.mem_flatMap.mp hUp
        let kn := nextIdx k
        unfold upperSliceTrisAt at hAk
        dsimp only at hAk
        by_cases hkQ : W_γ[k.val]'k.isLt = Q
        · have hknQ : W_γ[kn.val]'kn.isLt ≠ Q := by
            intro hEq; exact hAdjNe k (hkQ.trans hEq.symm)
          rw [hDecT hkQ] at hAk
          simp only [↓reduceIte, List.mem_singleton] at hAk
          rw [hAk] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, Or.inr ⟨k, hkQ⟩⟩
          · exact Or.inr (Or.inl (hwL_elev_sep kn hknQ))
          · exact Or.inr (Or.inr (hHiVert kn hknQ))
        · rw [hDecF hkQ] at hAk
          simp only [Bool.false_eq_true, ↓reduceIte] at hAk
          by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
          · rw [hDecT hknQ] at hAk
            simp only [↓reduceIte, List.mem_singleton] at hAk
            rw [hAk] at hu
            rcases hu with rfl | rfl | rfl
            · exact Or.inl ⟨rfl, Or.inr ⟨kn, hknQ⟩⟩
            · exact Or.inr (Or.inl (hwL_elev_sep k hkQ))
            · exact Or.inr (Or.inr (hHiVert k hkQ))
          · rw [hDecF hknQ] at hAk
            simp only [Bool.false_eq_true, ↓reduceIte] at hAk
            by_cases hulo : u_lo k = u_lo kn
            · rw [hDecT hulo] at hAk
              simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hAk
              rcases hAk with rfl | rfl
              · rcases hu with rfl | rfl | rfl
                · exact Or.inr (Or.inl (hwL_elev_sep k hkQ))
                · exact Or.inr (Or.inr (hHiVert k hkQ))
                · exact Or.inr (Or.inr (hHiVert kn hknQ))
              · rcases hu with rfl | rfl | rfl
                · exact Or.inr (Or.inl (hwL_elev_sep k hkQ))
                · exact Or.inr (Or.inr (hHiVert kn hknQ))
                · exact Or.inr (Or.inl (hwL_elev_sep kn hknQ))
            · rw [hDecF hulo] at hAk
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hAk
              rw [hAk] at hu
              rcases hu with rfl | rfl | rfl
              · exact Or.inr (Or.inl (hwL_elev_sep k hkQ))
              · exact Or.inr (Or.inl (hwL_elev_sep kn hknQ))
              · exact Or.inr (Or.inr (hHiVert k hkQ))
    · obtain ⟨k, _, hAk⟩ := List.mem_flatMap.mp hStr
      let kn := nextIdx k
      unfold stripSliceTrisAt at hAk
      dsimp only at hAk
      by_cases hkQ : W_γ[k.val]'k.isLt = Q
      · have hknQ : W_γ[kn.val]'kn.isLt ≠ Q := by
          intro hEq; exact hAdjNe k (hkQ.trans hEq.symm)
        rw [hDecT hkQ] at hAk
        simp only [↓reduceIte, List.mem_singleton] at hAk
        rw [hAk] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, Or.inr ⟨k, hkQ⟩⟩
        · exact Or.inr (Or.inl (hwL_dep_sep kn hknQ))
        · exact Or.inr (Or.inl (hwL_elev_sep kn hknQ))
      · rw [hDecF hkQ] at hAk
        simp only [Bool.false_eq_true, ↓reduceIte] at hAk
        by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · rw [hDecT hknQ] at hAk
          simp only [↓reduceIte, List.mem_singleton] at hAk
          rw [hAk] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, Or.inr ⟨kn, hknQ⟩⟩
          · exact Or.inr (Or.inl (hwL_dep_sep k hkQ))
          · exact Or.inr (Or.inl (hwL_elev_sep k hkQ))
        · rw [hDecF hknQ] at hAk
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hAk
          let i₀ := if k.val < kn.val then k else kn
          let i₁ := if k.val < kn.val then kn else k
          have hi₀Q : W_γ[i₀.val]'i₀.isLt ≠ Q := by
            dsimp only [i₀]; split_ifs <;> assumption
          have hi₁Q : W_γ[i₁.val]'i₁.isLt ≠ Q := by
            dsimp only [i₁]; split_ifs <;> assumption
          rcases hAk with rfl | rfl
          · rcases hu with rfl | rfl | rfl
            · exact Or.inr (Or.inl (hwL_dep_sep i₀ hi₀Q))
            · exact Or.inr (Or.inl (hwL_dep_sep i₁ hi₁Q))
            · exact Or.inr (Or.inl (hwL_elev_sep i₁ hi₁Q))
          · rcases hu with rfl | rfl | rfl
            · exact Or.inr (Or.inl (hwL_dep_sep i₀ hi₀Q))
            · exact Or.inr (Or.inl (hwL_elev_sep i₁ hi₁Q))
            · exact Or.inr (Or.inl (hwL_elev_sep i₀ hi₀Q))

  have hVertU2Plus : ∀ A₁ ∈ U₂_plus, ∀ u ∈ surfTriVerts A₁,
      (u = Q ∧ (A₁ ∈ nonSliceTris2 K W_γ S₁_open ∨
        ∃ j : Fin W_γ.length, W_γ[j.val]'j.isLt = Q)) ∨
      (u ≠ Q ∧ |u 2 - Q 2| < δ) ∨
      (u ≠ Q ∧ u ∈ S₂_open) := by
    intro A₁ hA₁ u hu
    have hLoVert : ∀ r : Fin W_γ.length, W_γ[r.val]'r.isLt ≠ Q →
        u_lo r ≠ Q ∧ u_lo r ∈ S₂_open := by
      intro r hr
      exact ⟨hNeOfZ (hStrad_u r hr).2.2.1, (hStradSide r hr).2⟩
    dsimp only [U₂_plus, collarU2Plus, collarU2Trim, collarStripTris] at hA₁
    rcases List.mem_append.mp hA₁ with hTrim | hStr
    · rcases List.mem_append.mp hTrim with hNS2 | hLo
      · by_cases huQ : u = Q
        · exact Or.inl ⟨huQ, Or.inl hNS2⟩
        · exact Or.inr (Or.inr ⟨huQ, hVertNS2 hNS2 hu (Or.inl huQ)⟩)
      · obtain ⟨k, _, hAk⟩ := List.mem_flatMap.mp hLo
        let kn := nextIdx k
        unfold lowerSliceTrisAt at hAk
        dsimp only at hAk
        by_cases hkQ : W_γ[k.val]'k.isLt = Q
        · have hknQ : W_γ[kn.val]'kn.isLt ≠ Q := by
            intro hEq; exact hAdjNe k (hkQ.trans hEq.symm)
          rw [hDecT hkQ] at hAk
          simp only [↓reduceIte, List.mem_singleton] at hAk
          rw [hAk] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, Or.inr ⟨k, hkQ⟩⟩
          · exact Or.inr (Or.inr (hLoVert kn hknQ))
          · exact Or.inr (Or.inl (hwL_dep_sep kn hknQ))
        · rw [hDecF hkQ] at hAk
          simp only [Bool.false_eq_true, ↓reduceIte] at hAk
          by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
          · rw [hDecT hknQ] at hAk
            simp only [↓reduceIte, List.mem_singleton] at hAk
            rw [hAk] at hu
            rcases hu with rfl | rfl | rfl
            · exact Or.inl ⟨rfl, Or.inr ⟨kn, hknQ⟩⟩
            · exact Or.inr (Or.inr (hLoVert k hkQ))
            · exact Or.inr (Or.inl (hwL_dep_sep k hkQ))
          · rw [hDecF hknQ] at hAk
            simp only [Bool.false_eq_true, ↓reduceIte] at hAk
            by_cases hulo : u_lo k = u_lo kn
            · rw [hDecT hulo] at hAk
              simp only [↓reduceIte, List.mem_singleton] at hAk
              rw [hAk] at hu
              rcases hu with rfl | rfl | rfl
              · exact Or.inr (Or.inr (hLoVert k hkQ))
              · exact Or.inr (Or.inl (hwL_dep_sep k hkQ))
              · exact Or.inr (Or.inl (hwL_dep_sep kn hknQ))
            · rw [hDecF hulo] at hAk
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hAk
              rcases hAk with rfl | rfl
              · rcases hu with rfl | rfl | rfl
                · exact Or.inr (Or.inr (hLoVert k hkQ))
                · exact Or.inr (Or.inr (hLoVert kn hknQ))
                · exact Or.inr (Or.inl (hwL_dep_sep kn hknQ))
              · rcases hu with rfl | rfl | rfl
                · exact Or.inr (Or.inr (hLoVert k hkQ))
                · exact Or.inr (Or.inl (hwL_dep_sep kn hknQ))
                · exact Or.inr (Or.inl (hwL_dep_sep k hkQ))
    · obtain ⟨k, _, hAk⟩ := List.mem_flatMap.mp hStr
      let kn := nextIdx k
      unfold stripSliceTrisAt at hAk
      dsimp only at hAk
      by_cases hkQ : W_γ[k.val]'k.isLt = Q
      · have hknQ : W_γ[kn.val]'kn.isLt ≠ Q := by
          intro hEq; exact hAdjNe k (hkQ.trans hEq.symm)
        rw [hDecT hkQ] at hAk
        simp only [↓reduceIte, List.mem_singleton] at hAk
        rw [hAk] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, Or.inr ⟨k, hkQ⟩⟩
        · exact Or.inr (Or.inl (hwL_dep_sep kn hknQ))
        · exact Or.inr (Or.inl (hwL_elev_sep kn hknQ))
      · rw [hDecF hkQ] at hAk
        simp only [Bool.false_eq_true, ↓reduceIte] at hAk
        by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · rw [hDecT hknQ] at hAk
          simp only [↓reduceIte, List.mem_singleton] at hAk
          rw [hAk] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, Or.inr ⟨kn, hknQ⟩⟩
          · exact Or.inr (Or.inl (hwL_dep_sep k hkQ))
          · exact Or.inr (Or.inl (hwL_elev_sep k hkQ))
        · rw [hDecF hknQ] at hAk
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hAk
          let i₀ := if k.val < kn.val then k else kn
          let i₁ := if k.val < kn.val then kn else k
          have hi₀Q : W_γ[i₀.val]'i₀.isLt ≠ Q := by
            dsimp only [i₀]; split_ifs <;> assumption
          have hi₁Q : W_γ[i₁.val]'i₁.isLt ≠ Q := by
            dsimp only [i₁]; split_ifs <;> assumption
          rcases hAk with rfl | rfl
          · rcases hu with rfl | rfl | rfl
            · exact Or.inr (Or.inl (hwL_dep_sep i₀ hi₀Q))
            · exact Or.inr (Or.inl (hwL_dep_sep i₁ hi₁Q))
            · exact Or.inr (Or.inl (hwL_elev_sep i₁ hi₁Q))
          · rcases hu with rfl | rfl | rfl
            · exact Or.inr (Or.inl (hwL_dep_sep i₀ hi₀Q))
            · exact Or.inr (Or.inl (hwL_elev_sep i₁ hi₁Q))
            · exact Or.inr (Or.inl (hwL_elev_sep i₀ hi₀Q))

  have hNotInU1Plus : ∀ {v : R3}, v ∈ surfVertFinset K → v ≠ Q → v ∈ S₂_open →
      ∀ A₁ ∈ U₁_plus, v ∉ surfTriVerts A₁ := by
    intro v hvK hvQ hvS2 A₁ hA₁ hvA₁
    have h4 : 4 * δ ≤ |v 2 - Q 2| := hVertSep4 v hvK hvQ
    rcases hVertU1Plus A₁ hA₁ v hvA₁ with ⟨hEq, _⟩ | ⟨_, hlt⟩ | ⟨_, hvS1⟩
    · exact hvQ hEq
    · linarith
    · exact Set.disjoint_left.mp hDisjS hvS1 hvS2

  have hNotInU2Plus : ∀ {v : R3}, v ∈ surfVertFinset K → v ≠ Q → v ∈ S₁_open →
      ∀ A₁ ∈ U₂_plus, v ∉ surfTriVerts A₁ := by
    intro v hvK hvQ hvS1 A₁ hA₁ hvA₁
    have h4 : 4 * δ ≤ |v 2 - Q 2| := hVertSep4 v hvK hvQ
    rcases hVertU2Plus A₁ hA₁ v hvA₁ with ⟨hEq, _⟩ | ⟨_, hlt⟩ | ⟨_, hvS2⟩
    · exact hvQ hEq
    · linarith
    · exact Set.disjoint_left.mp hDisjS hvS1 hvS2

  
  have hOut3 : ∀ A₁ ∈ U₁_plus, ∀ A₂ ∈ U₂_trim,
      convexHull ℝ (surfTriVerts A₁ ∩ surfTriVerts A₂) ⊆ plEdgeUnion V_γ_lo := by
    intro A₁ hA₁ A₂ hA₂
    dsimp only [U₂_trim, collarU2Trim] at hA₂
    rcases List.mem_append.mp hA₂ with hNS2 | hLo
    · have hSubQ : surfTriVerts A₁ ∩ surfTriVerts A₂ ⊆ ({Q} : Set R3) := by
        rintro v ⟨hv1, hv2⟩
        by_cases hvQ : v = Q
        · exact Set.mem_singleton_iff.mpr hvQ
        · exfalso
          have htK : A₂ ∈ K := (List.mem_filter.mp (List.mem_filter.mp hNS2).1).1
          exact hNotInU1Plus (hMemVertFinset htK hv2) hvQ (hVertNS2 hNS2 hv2 (Or.inl hvQ)) A₁ hA₁ hv1
      rcases hRootCases with ⟨h0Q, _⟩ | hNoQ
      · let k₀ : Fin W_γ.length := ⟨0, hm_pos⟩
        have hk₀Q : W_γ[k₀.val]'k₀.isLt = Q := by
          rw [List.getElem?_eq_getElem hm_pos] at h0Q
          exact Option.some.inj h0Q
        have hQ_mem : Q ∈ plEdgeUnion V_γ_lo := by
          have hSeg := hSegInPlEdge z_dep k₀
          apply hSeg
          rw [hwL_Q k₀ (z_dep k₀) hk₀Q]
          exact left_mem_segment ℝ _ _
        refine Set.Subset.trans (convexHull_mono hSubQ) ?_
        rw [convexHull_singleton]
        rintro x rfl
        exact hQ_mem
      · have hEmpty : surfTriVerts A₁ ∩ surfTriVerts A₂ = ∅ := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hv1, hv2⟩
          have hvQ : v = Q := Set.mem_singleton_iff.mp (hSubQ ⟨hv1, hv2⟩)
          rw [hvQ] at hv1 hv2
          have hA₁_ns1 : A₁ ∈ nonSliceTris1 K W_γ S₁_open := by
            rcases hVertU1Plus A₁ hA₁ Q hv1 with ⟨_, hNS1 | ⟨j, hjQ⟩⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
            · exact hNS1
            · exact False.elim (hNoQ j hjQ)
            · exact False.elim (hne rfl)
            · exact False.elim (hne rfl)
          have hQ_not_pl : Q ∉ plEdgeUnion W_γ := hNoQ_not_pl hNoQ
          exact Set.disjoint_left.mp hDisjS
            (hVertNS1 hA₁_ns1 hv1 (Or.inr hQ_not_pl))
            (hVertNS2 hNS2 hv2 (Or.inr hQ_not_pl))
        rw [hEmpty, convexHull_empty]
        exact Set.empty_subset _
    · obtain ⟨k, _, hAk⟩ := List.mem_flatMap.mp hLo
      let kn := nextIdx k
      have hUloExcl : ∀ r : Fin W_γ.length, W_γ[r.val]'r.isLt ≠ Q → u_lo r ∉ surfTriVerts A₁ := by
        intro r hr
        obtain ⟨hlo_mem, _, hlo_lt, _, _, _⟩ := hStrad_u r hr
        exact hNotInU1Plus hlo_mem (hNeOfZ hlo_lt) (hStradSide r hr).2 A₁ hA₁
      have hSubPair : surfTriVerts A₁ ∩ surfTriVerts A₂ ⊆
          ({wL k (z_dep k), wL kn (z_dep kn)} : Set R3) := by
        rintro v ⟨hv1, hv2⟩
        unfold lowerSliceTrisAt at hAk
        dsimp only at hAk
        by_cases hkQ : W_γ[k.val]'k.isLt = Q
        · have hknQ : W_γ[kn.val]'kn.isLt ≠ Q := by
            intro hEq; exact hAdjNe k (hkQ.trans hEq.symm)
          rw [hDecT hkQ] at hAk
          simp only [↓reduceIte, List.mem_singleton] at hAk
          rw [hAk] at hv2
          rcases hv2 with rfl | rfl | rfl
          · exact Set.mem_insert_iff.mpr (Or.inl (hwL_Q k (z_dep k) hkQ).symm)
          · exact False.elim (hUloExcl kn hknQ hv1)
          · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
        · rw [hDecF hkQ] at hAk
          simp only [Bool.false_eq_true, ↓reduceIte] at hAk
          by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
          · rw [hDecT hknQ] at hAk
            simp only [↓reduceIte, List.mem_singleton] at hAk
            rw [hAk] at hv2
            rcases hv2 with rfl | rfl | rfl
            · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (hwL_Q kn (z_dep kn) hknQ).symm)
            · exact False.elim (hUloExcl k hkQ hv1)
            · exact Set.mem_insert_iff.mpr (Or.inl rfl)
          · rw [hDecF hknQ] at hAk
            simp only [Bool.false_eq_true, ↓reduceIte] at hAk
            by_cases hulo : u_lo k = u_lo kn
            · rw [hDecT hulo] at hAk
              simp only [↓reduceIte, List.mem_singleton] at hAk
              rw [hAk] at hv2
              rcases hv2 with rfl | rfl | rfl
              · exact False.elim (hUloExcl k hkQ hv1)
              · exact Set.mem_insert_iff.mpr (Or.inl rfl)
              · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
            · rw [hDecF hulo] at hAk
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hAk
              rcases hAk with rfl | rfl
              · rcases hv2 with rfl | rfl | rfl
                · exact False.elim (hUloExcl k hkQ hv1)
                · exact False.elim (hUloExcl kn hknQ hv1)
                · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
              · rcases hv2 with rfl | rfl | rfl
                · exact False.elim (hUloExcl k hkQ hv1)
                · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
                · exact Set.mem_insert_iff.mpr (Or.inl rfl)
      refine Set.Subset.trans (convexHull_mono hSubPair) ?_
      rw [convexHull_pair]
      exact hSegInPlEdge z_dep k

  have hOut4 : ∀ A₁ ∈ U₂_plus, ∀ A₂ ∈ U₁_trim,
      convexHull ℝ (surfTriVerts A₁ ∩ surfTriVerts A₂) ⊆ plEdgeUnion V_γ_hi := by
    intro A₁ hA₁ A₂ hA₂
    dsimp only [U₁_trim, collarU1Trim] at hA₂
    rcases List.mem_append.mp hA₂ with hNS1 | hUp
    · have hSubQ : surfTriVerts A₁ ∩ surfTriVerts A₂ ⊆ ({Q} : Set R3) := by
        rintro v ⟨hv1, hv2⟩
        by_cases hvQ : v = Q
        · exact Set.mem_singleton_iff.mpr hvQ
        · exfalso
          have htK : A₂ ∈ K := (List.mem_filter.mp (List.mem_filter.mp hNS1).1).1
          exact hNotInU2Plus (hMemVertFinset htK hv2) hvQ (hVertNS1 hNS1 hv2 (Or.inl hvQ)) A₁ hA₁ hv1
      rcases hRootCases with ⟨h0Q, _⟩ | hNoQ
      · let k₀ : Fin W_γ.length := ⟨0, hm_pos⟩
        have hk₀Q : W_γ[k₀.val]'k₀.isLt = Q := by
          rw [List.getElem?_eq_getElem hm_pos] at h0Q
          exact Option.some.inj h0Q
        have hQ_mem : Q ∈ plEdgeUnion V_γ_hi := by
          have hSeg := hSegInPlEdge z_elev k₀
          apply hSeg
          rw [hwL_Q k₀ (z_elev k₀) hk₀Q]
          exact left_mem_segment ℝ _ _
        refine Set.Subset.trans (convexHull_mono hSubQ) ?_
        rw [convexHull_singleton]
        rintro x rfl
        exact hQ_mem
      · have hEmpty : surfTriVerts A₁ ∩ surfTriVerts A₂ = ∅ := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hv1, hv2⟩
          have hvQ : v = Q := Set.mem_singleton_iff.mp (hSubQ ⟨hv1, hv2⟩)
          rw [hvQ] at hv1 hv2
          have hA₁_ns2 : A₁ ∈ nonSliceTris2 K W_γ S₁_open := by
            rcases hVertU2Plus A₁ hA₁ Q hv1 with ⟨_, hNS2 | ⟨j, hjQ⟩⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
            · exact hNS2
            · exact False.elim (hNoQ j hjQ)
            · exact False.elim (hne rfl)
            · exact False.elim (hne rfl)
          have hQ_not_pl : Q ∉ plEdgeUnion W_γ := hNoQ_not_pl hNoQ
          exact Set.disjoint_left.mp hDisjS
            (hVertNS1 hNS1 hv2 (Or.inr hQ_not_pl))
            (hVertNS2 hA₁_ns2 hv1 (Or.inr hQ_not_pl))
        rw [hEmpty, convexHull_empty]
        exact Set.empty_subset _
    · obtain ⟨k, _, hAk⟩ := List.mem_flatMap.mp hUp
      let kn := nextIdx k
      have hUhiExcl : ∀ r : Fin W_γ.length, W_γ[r.val]'r.isLt ≠ Q → u_hi r ∉ surfTriVerts A₁ := by
        intro r hr
        obtain ⟨_, hhi_mem, _, hhi_gt, _, _⟩ := hStrad_u r hr
        exact hNotInU2Plus hhi_mem (hNeOfZ hhi_gt).symm (hStradSide r hr).1 A₁ hA₁
      have hSubPair : surfTriVerts A₁ ∩ surfTriVerts A₂ ⊆
          ({wL k (z_elev k), wL kn (z_elev kn)} : Set R3) := by
        rintro v ⟨hv1, hv2⟩
        unfold upperSliceTrisAt at hAk
        dsimp only at hAk
        by_cases hkQ : W_γ[k.val]'k.isLt = Q
        · have hknQ : W_γ[kn.val]'kn.isLt ≠ Q := by
            intro hEq; exact hAdjNe k (hkQ.trans hEq.symm)
          rw [hDecT hkQ] at hAk
          simp only [↓reduceIte, List.mem_singleton] at hAk
          rw [hAk] at hv2
          rcases hv2 with rfl | rfl | rfl
          · exact Set.mem_insert_iff.mpr (Or.inl (hwL_Q k (z_elev k) hkQ).symm)
          · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
          · exact False.elim (hUhiExcl kn hknQ hv1)
        · rw [hDecF hkQ] at hAk
          simp only [Bool.false_eq_true, ↓reduceIte] at hAk
          by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
          · rw [hDecT hknQ] at hAk
            simp only [↓reduceIte, List.mem_singleton] at hAk
            rw [hAk] at hv2
            rcases hv2 with rfl | rfl | rfl
            · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (hwL_Q kn (z_elev kn) hknQ).symm)
            · exact Set.mem_insert_iff.mpr (Or.inl rfl)
            · exact False.elim (hUhiExcl k hkQ hv1)
          · rw [hDecF hknQ] at hAk
            simp only [Bool.false_eq_true, ↓reduceIte] at hAk
            by_cases hulo : u_lo k = u_lo kn
            · rw [hDecT hulo] at hAk
              simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hAk
              rcases hAk with rfl | rfl
              · rcases hv2 with rfl | rfl | rfl
                · exact Set.mem_insert_iff.mpr (Or.inl rfl)
                · exact False.elim (hUhiExcl k hkQ hv1)
                · exact False.elim (hUhiExcl kn hknQ hv1)
              · rcases hv2 with rfl | rfl | rfl
                · exact Set.mem_insert_iff.mpr (Or.inl rfl)
                · exact False.elim (hUhiExcl kn hknQ hv1)
                · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
            · rw [hDecF hulo] at hAk
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hAk
              rw [hAk] at hv2
              rcases hv2 with rfl | rfl | rfl
              · exact Set.mem_insert_iff.mpr (Or.inl rfl)
              · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
              · exact False.elim (hUhiExcl k hkQ hv1)
      refine Set.Subset.trans (convexHull_mono hSubPair) ?_
      rw [convexHull_pair]
      exact hSegInPlEdge z_elev k

  exact ⟨hOut1, hOut2, hOut3, hOut4⟩


theorem slice_subdiv_conforming_and_seam_intersections : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3) (δ : ℝ) (z_dep z_elev : Fin W_γ.length → ℝ),
      IsConformingTriList K →
      IsGenericHeightDir K eVertical →
      SaddleSliceSpec K Q W_γ S₁_open S₂_open →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        u_lo k ∈ surfVertFinset K ∧
        u_hi k ∈ surfVertFinset K ∧
        (u_lo k) 2 < Q 2 ∧
        Q 2 < (u_hi k) 2 ∧
        W_γ[k.val]'k.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) ∧
        (∀ t ∈ K, W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
          u_lo k ∈ surfTriVerts t ∧ u_hi k ∈ surfTriVerts t)) →
      0 < δ →
      (∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2|) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_dep k = Q 2 ∧ z_elev k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧ z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ)) →
      let wL := wLiftAtZ Q W_γ u_lo u_hi
      let V_γ_lo := List.ofFn (fun k : Fin W_γ.length => wL k (z_dep k))
      let V_γ_hi := List.ofFn (fun k : Fin W_γ.length => wL k (z_elev k))
      let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
      let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
      let U₁_plus := collarU1Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
      let U₂_plus := collarU2Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
      surfCarrier U₁_plus = surfCarrier (collarU1Trim K Q W_γ S₁_open u_lo u_hi z_dep) ∧
      surfCarrier U₂_plus = surfCarrier (collarU2Trim K Q W_γ S₁_open u_lo u_hi z_elev) ∧
      surfCarrier K = surfCarrier U₁_plus ∪ surfCarrier U₂_trim ∧
      surfCarrier K = surfCarrier U₂_plus ∪ surfCarrier U₁_trim ∧
      IsConformingTriList (U₁_plus ++ U₂_trim) ∧
      IsConformingTriList (U₂_plus ++ U₁_trim) ∧
      surfCarrier U₁_plus ∩ surfCarrier U₂_trim = plEdgeUnion V_γ_lo ∧
      surfCarrier U₂_plus ∩ surfCarrier U₁_trim = plEdgeUnion V_γ_hi ∧
      (∀ k : Fin W_γ.length,
        let kn : Fin W_γ.length :=
          ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        ∀ A ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k ++
            stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k ++
            lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k,
          (∃ t ∈ K, segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t ∧
            surfTriHull A ⊆ surfTriHull t) ∧
          surfTriHull A ∩ segment ℝ (wL k (z_elev k)) (wL kn (z_elev kn)) =
            convexHull ℝ (surfTriVerts A ∩ {wL k (z_elev k), wL kn (z_elev kn)}) ∧
          surfTriHull A ∩ segment ℝ (wL k (z_dep k)) (wL kn (z_dep kn)) =
            convexHull ℝ (surfTriVerts A ∩ {wL k (z_dep k), wL kn (z_dep kn)})) :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
    hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 hZ_root hZ_act
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  let V_γ_lo := List.ofFn (fun k : Fin W_γ.length => wL k (z_dep k))
  let V_γ_hi := List.ofFn (fun k : Fin W_γ.length => wL k (z_elev k))
  let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
  let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
  let U₁_plus := collarU1Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
  let U₂_plus := collarU2Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev

  have hDecT : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have hDecF : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h

  have hm3 : 3 ≤ W_γ.length := hSlice.2.2.1
  have hm_pos : 0 < W_γ.length := by omega

  obtain ⟨hTriUniv, hHull2, hHull4, hFan3⟩ := simplex_fan3_subdiv_and_collinear_chain_inter
  have hSlab5 := simplex_five_slab_two_edge_subdiv
  obtain ⟨τ, hInj_τ, hSlice_τ, hPartK, hNeVertsK, hStradShared⟩ :=
    saddle_slice_tri_partition_and_vert_types K Q W_γ S₁_open S₂_open u_lo u_hi
      hConfK hGenK hSlice hStrad_u
  obtain ⟨hSeamLo_sub, hSeamHi_sub, hVertLo, hVertHi⟩ :=
    hemisphere_seam_vertex_separation K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
      hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 hZ_root hZ_act

  let nextIdx : Fin W_γ.length → Fin W_γ.length :=
    fun k => ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  let subAt : Fin W_γ.length → List (R3 × R3 × R3) :=
    fun k =>
      upperSliceTrisAt Q W_γ u_lo u_hi z_elev k ++
      stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k ++
      lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k

  let sLo : Fin W_γ.length → ℝ :=
    fun j => (z_dep j - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2)
  let sHi : Fin W_γ.length → ℝ :=
    fun j => (z_elev j - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2)

  have hwL_Q : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt = Q → wL j z = Q := by
    intro j z hjQ
    dsimp only [wL, wLiftAtZ]
    rw [hDecT hjQ]
    simp

  have hActParam : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
      u_lo j ≠ u_hi j ∧
      0 < sLo j ∧ sLo j < sHi j ∧ sHi j < 1 ∧
      wL j (z_dep j) = (1 - sLo j) • u_lo j + sLo j • u_hi j ∧
      wL j (z_elev j) = (1 - sHi j) • u_lo j + sHi j • u_hi j ∧
      wL j (z_dep j) = (1 - (1 - sLo j)) • u_hi j + (1 - sLo j) • u_lo j ∧
      wL j (z_elev j) = (1 - (1 - sHi j)) • u_hi j + (1 - sHi j) • u_lo j := by
    intro j hj
    obtain ⟨hlo_mem, hhi_mem, hlo_lt, hhi_gt, _, _⟩ := hStrad_u j hj
    have hlo_ne_hi : u_lo j ≠ u_hi j := by
      intro hEq; rw [hEq] at hlo_lt; exact lt_irrefl _ (lt_trans hlo_lt hhi_gt)
    have hlo_sep : 4 * δ ≤ |(u_lo j) 2 - Q 2| :=
      hVertSep4 (u_lo j) hlo_mem (fun hEq => by rw [hEq] at hlo_lt; exact lt_irrefl _ hlo_lt)
    have hhi_sep : 4 * δ ≤ |(u_hi j) 2 - Q 2| :=
      hVertSep4 (u_hi j) hhi_mem (fun hEq => by rw [hEq] at hhi_gt; exact lt_irrefl _ hhi_gt)
    have hlo_abs : |(u_lo j) 2 - Q 2| = Q 2 - (u_lo j) 2 := by
      rw [abs_of_neg (sub_neg.mpr hlo_lt)]; ring
    have hhi_abs : |(u_hi j) 2 - Q 2| = (u_hi j) 2 - Q 2 :=
      abs_of_pos (sub_pos.mpr hhi_gt)
    obtain ⟨⟨hz_dep_lo, hz_dep_hi⟩, ⟨hz_elev_lo, hz_elev_hi⟩⟩ := hZ_act j hj
    let d : ℝ := (u_hi j) 2 - (u_lo j) 2
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have hsLo_pos : 0 < sLo j := div_pos (by linarith) hd_pos
    have hsLo_lt_sHi : sLo j < sHi j := div_lt_div_of_pos_right (by linarith) hd_pos
    have hsHi_lt_one : sHi j < 1 := (div_lt_one hd_pos).mpr (by dsimp only [d]; linarith)
    have hwL_eval : ∀ z : ℝ,
        wL j z = (1 - (z - (u_lo j) 2) / d) • u_lo j + ((z - (u_lo j) 2) / d) • u_hi j := by
      intro z
      dsimp only [wL, wLiftAtZ, d]
      rw [hDecF hj]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : ((u_hi j) 2 - z) / ((u_hi j) 2 - (u_lo j) 2) =
          1 - (z - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2) := by
        rw [eq_sub_iff_add_eq, ← add_div,
            show ((u_hi j) 2 - z) + (z - (u_lo j) 2) = d by dsimp only [d]; ring]
        exact div_self hd_ne
      rw [h1]
    have hwL_dep1 : wL j (z_dep j) = (1 - sLo j) • u_lo j + sLo j • u_hi j := hwL_eval (z_dep j)
    have hwL_elev1 : wL j (z_elev j) = (1 - sHi j) • u_lo j + sHi j • u_hi j := hwL_eval (z_elev j)
    refine ⟨hlo_ne_hi, hsLo_pos, hsLo_lt_sHi, hsHi_lt_one, hwL_dep1, hwL_elev1, ?_, ?_⟩
    · rw [hwL_dep1, sub_sub_cancel, add_comm]
    · rw [hwL_elev1, sub_sub_cancel, add_comm]

  
  let R_v : (R3 × R3 × R3) → (R3 × R3 × R3) → Prop := fun t t' => surfTriVerts t' = surfTriVerts t

  have hHullOfVerts : ∀ {t t' : R3 × R3 × R3}, surfTriVerts t' = surfTriVerts t →
      surfTriHull t' = surfTriHull t := by
    intro t t' hv; dsimp only [surfTriHull]; rw [hv]

  have hForall2MemR : ∀ {L L' : List (R3 × R3 × R3)},
      List.Forall₂ R_v L L' → ∀ {t'}, t' ∈ L' → ∃ t ∈ L, surfTriVerts t' = surfTriVerts t := by
    intro L L' hF
    induction hF with
    | nil => intro t' ht'; cases ht'
    | @cons a a' as as' ha _ ih =>
        intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | hmem
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨t, ht, hv⟩ := ih hmem
          exact ⟨t, List.mem_cons_of_mem _ ht, hv⟩

  have hForall2MemL : ∀ {L L' : List (R3 × R3 × R3)},
      List.Forall₂ R_v L L' → ∀ {t}, t ∈ L → ∃ t' ∈ L', surfTriVerts t' = surfTriVerts t := by
    intro L L' hF
    induction hF with
    | nil => intro t ht; cases ht
    | @cons a a' as as' ha _ ih =>
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact ⟨a', List.mem_cons_self, ha⟩
        · obtain ⟨t', ht', hv⟩ := ih hmem
          exact ⟨t', List.mem_cons_of_mem _ ht', hv⟩

  have hForall2Carrier : ∀ {L L' : List (R3 × R3 × R3)},
      List.Forall₂ R_v L L' → surfCarrier L' = surfCarrier L := by
    intro L L' hF
    ext x
    simp only [surfCarrier, Set.mem_iUnion]
    constructor
    · rintro ⟨t', ht', hx⟩
      obtain ⟨t, ht, hv⟩ := hForall2MemR hF ht'
      exact ⟨t, ht, (hHullOfVerts hv) ▸ hx⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨t', ht', hv⟩ := hForall2MemL hF ht
      exact ⟨t', ht', (hHullOfVerts hv).symm ▸ hx⟩

  have hForall2Pairwise : ∀ {L L' : List (R3 × R3 × R3)},
      List.Forall₂ R_v L L' →
      (∀ t ∈ L, ¬ Collinear ℝ (surfTriVerts t)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) L →
      List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) L' := by
    intro L L' hF
    induction hF with
    | nil => intros; exact List.Pairwise.nil
    | @cons a a' as as' ha htl ih =>
        intro hNC hPair
        obtain ⟨hHd, hTl⟩ := List.pairwise_cons.mp hPair
        refine List.pairwise_cons.mpr ⟨?_, ih (fun t ht => hNC t (List.mem_cons_of_mem _ ht)) hTl⟩
        intro b' hb'
        obtain ⟨b, hb, hbv⟩ := hForall2MemR htl hb'
        have hOpenA : surfTriOpen a' = surfTriOpen a :=
          ((hTriUniv a (hNC a List.mem_cons_self)).2.1 a' ha).2.2.2
        have hOpenB : surfTriOpen b' = surfTriOpen b :=
          ((hTriUniv b (hNC b (List.mem_cons_of_mem _ hb))).2.1 b' hbv).2.2.2
        rw [hOpenA, hOpenB]
        exact hHd b hb

  have hForall2Conf : ∀ {L L' : List (R3 × R3 × R3)},
      List.Forall₂ R_v L L' → IsConformingTriList L → IsConformingTriList L' := by
    intro L L' hF hConfL
    refine ⟨?_, ?_, hForall2Pairwise hF hConfL.2.1 hConfL.2.2.1, ?_⟩
    · intro hNil
      rw [hNil] at hF
      cases hF
      exact hConfL.1 rfl
    · intro t' ht'
      obtain ⟨t, ht, hv⟩ := hForall2MemR hF ht'
      rw [hv]
      exact hConfL.2.1 t ht
    · intro t₁' ht₁' t₂' ht₂'
      obtain ⟨t₁, ht₁, hv₁⟩ := hForall2MemR hF ht₁'
      obtain ⟨t₂, ht₂, hv₂⟩ := hForall2MemR hF ht₂'
      rw [hHullOfVerts hv₁, hHullOfVerts hv₂, hv₁, hv₂]
      exact hConfL.2.2.2 t₁ ht₁ t₂ ht₂

  have hPermCarrier : ∀ {L M : List (R3 × R3 × R3)},
      L.Perm M → surfCarrier M = surfCarrier L := by
    intro L M hP
    ext x
    simp only [surfCarrier, Set.mem_iUnion, hP.mem_iff]

  have hPermConf : ∀ {L M : List (R3 × R3 × R3)},
      L.Perm M → IsConformingTriList L → IsConformingTriList M := by
    intro L M hP hConfL
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact hConfL.1 hP.symm.nil_eq.symm
    · intro t ht
      exact hConfL.2.1 t (hP.mem_iff.mpr ht)
    · exact (List.Perm.pairwise_iff (fun h => h.symm) hP).mp hConfL.2.2.1
    · intro t₁ ht₁ t₂ ht₂
      exact hConfL.2.2.2 t₁ (hP.mem_iff.mpr ht₁) t₂ (hP.mem_iff.mpr ht₂)

  have hCarrierAppend : ∀ L₁ L₂ : List (R3 × R3 × R3),
      surfCarrier (L₁ ++ L₂) = surfCarrier L₁ ∪ surfCarrier L₂ := by
    intro L₁ L₂
    ext x
    simp only [surfCarrier, Set.mem_iUnion, List.mem_append, Set.mem_union]
    constructor
    · rintro ⟨t, h1 | h2, hx⟩
      · exact Or.inl ⟨t, h1, hx⟩
      · exact Or.inr ⟨t, h2, hx⟩
    · rintro (⟨t, h1, hx⟩ | ⟨t, h2, hx⟩)
      · exact ⟨t, Or.inl h1, hx⟩
      · exact ⟨t, Or.inr h2, hx⟩

  have hCarrierThree : ∀ t₁ t₂ t₃ : R3 × R3 × R3,
      surfCarrier [t₁, t₂, t₃] = surfTriHull t₁ ∪ surfTriHull t₂ ∪ surfTriHull t₃ := by
    intro t₁ t₂ t₃
    ext x
    simp only [surfCarrier, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
    constructor
    · rintro ⟨t, rfl | rfl | rfl, hx⟩
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · rintro ((hx | hx) | hx)
      · exact ⟨t₁, Or.inl rfl, hx⟩
      · exact ⟨t₂, Or.inr (Or.inl rfl), hx⟩
      · exact ⟨t₃, Or.inr (Or.inr rfl), hx⟩

  have hCarrierTwo : ∀ t₁ t₂ : R3 × R3 × R3,
      surfCarrier [t₁, t₂] = surfTriHull t₁ ∪ surfTriHull t₂ := by
    intro t₁ t₂
    ext x
    simp only [surfCarrier, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
    constructor
    · rintro ⟨t, rfl | rfl, hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨t₁, Or.inl rfl, hx⟩
      · exact ⟨t₂, Or.inr rfl, hx⟩

  have hCarrierOne : ∀ t₁ : R3 × R3 × R3,
      surfCarrier [t₁] = surfTriHull t₁ := by
    intro t₁
    ext x
    simp [surfCarrier]

  have hVertACB : ∀ a b c : R3, surfTriVerts (a, c, b) = surfTriVerts (a, b, c) := by
    intro a b c; ext x; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hVertBAC : ∀ a b c : R3, surfTriVerts (b, a, c) = surfTriVerts (a, b, c) := by
    intro a b c; ext x; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hVertCBA : ∀ a b c : R3, surfTriVerts (c, b, a) = surfTriVerts (a, b, c) := by
    intro a b c; ext x; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hSet3CBA : ∀ a b c : R3, ({c, b, a} : Set R3) = {a, b, c} := by
    intro a b c; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hSet4Rev : ∀ a b c d : R3, ({a, b, c, d} : Set R3) = {d, c, b, a} := by
    intro a b c d; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  
  have hPerSlice : ∀ k : Fin W_γ.length,
      let kn := nextIdx k
      IsConformingTriList (subAt k) ∧
      surfTriHull (τ k) = surfCarrier (subAt k) ∧
      surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_elev k) ∪
        surfCarrier (stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k) =
        surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_dep k) ∧
      surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k) ∪
        surfCarrier (stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k) =
        surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_elev k) ∧
      (∀ A ∈ subAt k,
        surfTriHull A ⊆ surfTriHull (τ k) ∧
        surfTriHull A ∩ segment ℝ (wL k (z_elev k)) (wL kn (z_elev kn)) =
          convexHull ℝ (surfTriVerts A ∩ {wL k (z_elev k), wL kn (z_elev kn)}) ∧
        surfTriHull A ∩ segment ℝ (wL k (z_dep k)) (wL kn (z_dep kn)) =
          convexHull ℝ (surfTriVerts A ∩ {wL k (z_dep k), wL kn (z_dep kn)})) ∧
      (∀ A ∈ subAt k, ∀ u ∈ surfTriVerts (τ k), ∀ w ∈ surfTriVerts (τ k),
        u 2 < w 2 → ¬ (u 2 < Q 2 ∧ Q 2 < w 2) →
        surfTriHull A ∩ segment ℝ u w = convexHull ℝ (surfTriVerts A ∩ {u, w})) ∧
      (∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q → (j = k ∨ j = kn) →
        ∀ A ∈ subAt k,
          let q₀ := u_lo j
          let q₁ := wL j (z_dep j)
          let q₂ := wL j (z_elev j)
          let q₃ := u_hi j
          let G := surfTriVerts A ∩ {q₀, q₁, q₂, q₃}
          surfTriHull A ∩ segment ℝ (u_lo j) (u_hi j) = convexHull ℝ G ∧
          (G ⊆ ({q₀, q₁} : Set R3) ∨ G ⊆ ({q₁, q₂} : Set R3) ∨ G ⊆ ({q₂, q₃} : Set R3))) := by
    intro k kn
    obtain ⟨hτ_mem, _, hWk_ne_Wkn, _, hTypeA1, hTypeA2, hTypeB2, hTypeB1⟩ := hSlice_τ k
    have hNC_τ : ¬ Collinear ℝ (surfTriVerts (τ k)) := hConfK.2.1 (τ k) hτ_mem

    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · 
      obtain ⟨hknQ, hVerts_τ⟩ := hTypeA1 hkQ
      obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u kn hknQ
      obtain ⟨_, hsLo_pos, hsLo_lt_sHi, hsHi_lt_1, hw_dep, hw_elev, _, _⟩ := hActParam kn hknQ
      have hVertsEq : surfTriVerts (Q, u_lo kn, u_hi kn) = surfTriVerts (τ k) := hVerts_τ.symm
      have hNC_fan : ¬ Collinear ℝ ({Q, u_lo kn, u_hi kn} : Set R3) := by
        change ¬ Collinear ℝ (surfTriVerts (Q, u_lo kn, u_hi kn))
        rwa [hVertsEq]
      have hHull_τ : surfTriHull (τ k) = surfTriHull (Q, u_lo kn, u_hi kn) :=
        (hHullOfVerts hVertsEq).symm
      obtain ⟨hConfF, hUnionF, hUpRegF, hLoRegF, hMemF⟩ :=
        hFan3 Q (u_lo kn) (u_hi kn) (sLo kn) (sHi kn) hNC_fan hsLo_pos hsLo_lt_sHi hsHi_lt_1
      rw [← hw_dep, ← hw_elev] at hConfF hUnionF hUpRegF hLoRegF hMemF
      have hUp_elev : upperSliceTrisAt Q W_γ u_lo u_hi z_elev k =
          [(Q, wL kn (z_elev kn), u_hi kn)] := by
        unfold upperSliceTrisAt; dsimp only; rw [hDecT hkQ]; rfl
      have hUp_dep : upperSliceTrisAt Q W_γ u_lo u_hi z_dep k =
          [(Q, wL kn (z_dep kn), u_hi kn)] := by
        unfold upperSliceTrisAt; dsimp only; rw [hDecT hkQ]; rfl
      have hStr : stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k =
          [(Q, wL kn (z_dep kn), wL kn (z_elev kn))] := by
        unfold stripSliceTrisAt; dsimp only; rw [hDecT hkQ]; rfl
      have hLo_dep : lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k =
          [(Q, u_lo kn, wL kn (z_dep kn))] := by
        unfold lowerSliceTrisAt; dsimp only; rw [hDecT hkQ]; rfl
      have hLo_elev : lowerSliceTrisAt Q W_γ u_lo u_hi z_elev k =
          [(Q, u_lo kn, wL kn (z_elev kn))] := by
        unfold lowerSliceTrisAt; dsimp only; rw [hDecT hkQ]; rfl
      have hSubEq : subAt k =
          [(Q, wL kn (z_elev kn), u_hi kn),
           (Q, wL kn (z_dep kn), wL kn (z_elev kn)),
           (Q, u_lo kn, wL kn (z_dep kn))] := by
        dsimp only [subAt]; rw [hUp_elev, hStr, hLo_dep]; rfl
      refine ⟨hSubEq ▸ hConfF, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hHull_τ, hSubEq, hCarrierThree, hUnionF]
      · rw [hUp_elev, hStr, hUp_dep, hCarrierOne, hCarrierOne, hCarrierOne, hUpRegF]
      · rw [hLo_dep, hStr, hLo_elev, hCarrierOne, hCarrierOne, hCarrierOne, hLoRegF]
      · intro A hA
        rw [hSubEq] at hA
        obtain ⟨hSubA, _, _, _, _, hSeg_elev, hSeg_dep⟩ := hMemF A hA
        rw [hwL_Q k (z_elev k) hkQ, hwL_Q k (z_dep k) hkQ, hHull_τ]
        exact ⟨hSubA, hSeg_elev, hSeg_dep⟩
      · intro A hA u hu w hw huw hNotStrad
        rw [hSubEq] at hA
        obtain ⟨_, hSeg01, hSeg02, _, _, _, _⟩ := hMemF A hA
        rw [hVerts_τ] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw] at huw hNotStrad ⊢
        · exact absurd huw (lt_irrefl _)
        · exfalso; linarith
        · exact hSeg02
        · rw [segment_symm ℝ (u_lo kn) Q, Set.pair_comm (u_lo kn) Q]; exact hSeg01
        · exact absurd huw (lt_irrefl _)
        · exfalso; exact hNotStrad ⟨hlo_lt, hhi_gt⟩
        · exfalso; linarith
        · exfalso; linarith
        · exact absurd huw (lt_irrefl _)
      · intro j hj_ne hj_or A hA
        rcases hj_or with hj_eq | hj_eq <;> rw [hj_eq] at hj_ne ⊢
        · exact absurd hkQ hj_ne
        · rw [hSubEq] at hA
          obtain ⟨_, _, _, hSeg12, hSub12, _, _⟩ := hMemF A hA
          exact ⟨hSeg12, hSub12⟩

    · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
      · 
        have hVerts_τ : surfTriVerts (τ k) = {Q, u_lo k, u_hi k} := hTypeA2 hkQ hknQ
        obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hkQ
        obtain ⟨_, hsLo_pos, hsLo_lt_sHi, hsHi_lt_1, hw_dep, hw_elev, _, _⟩ := hActParam k hkQ
        have hVertsEq : surfTriVerts (Q, u_lo k, u_hi k) = surfTriVerts (τ k) := hVerts_τ.symm
        have hNC_fan : ¬ Collinear ℝ ({Q, u_lo k, u_hi k} : Set R3) := by
          change ¬ Collinear ℝ (surfTriVerts (Q, u_lo k, u_hi k))
          rwa [hVertsEq]
        have hHull_τ : surfTriHull (τ k) = surfTriHull (Q, u_lo k, u_hi k) :=
          (hHullOfVerts hVertsEq).symm
        obtain ⟨hConfF, hUnionF, hUpRegF, hLoRegF, hMemF⟩ :=
          hFan3 Q (u_lo k) (u_hi k) (sLo k) (sHi k) hNC_fan hsLo_pos hsLo_lt_sHi hsHi_lt_1
        rw [← hw_dep, ← hw_elev] at hConfF hUnionF hUpRegF hLoRegF hMemF
        have hUp_elev : upperSliceTrisAt Q W_γ u_lo u_hi z_elev k =
            [(Q, wL k (z_elev k), u_hi k)] := by
          unfold upperSliceTrisAt; dsimp only; rw [hDecF hkQ, hDecT hknQ]; rfl
        have hUp_dep : upperSliceTrisAt Q W_γ u_lo u_hi z_dep k =
            [(Q, wL k (z_dep k), u_hi k)] := by
          unfold upperSliceTrisAt; dsimp only; rw [hDecF hkQ, hDecT hknQ]; rfl
        have hStr : stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k =
            [(Q, wL k (z_dep k), wL k (z_elev k))] := by
          unfold stripSliceTrisAt; dsimp only; rw [hDecF hkQ, hDecT hknQ]; rfl
        have hLo_dep : lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k =
            [(Q, u_lo k, wL k (z_dep k))] := by
          unfold lowerSliceTrisAt; dsimp only; rw [hDecF hkQ, hDecT hknQ]; rfl
        have hLo_elev : lowerSliceTrisAt Q W_γ u_lo u_hi z_elev k =
            [(Q, u_lo k, wL k (z_elev k))] := by
          unfold lowerSliceTrisAt; dsimp only; rw [hDecF hkQ, hDecT hknQ]; rfl
        have hSubEq : subAt k =
            [(Q, wL k (z_elev k), u_hi k),
             (Q, wL k (z_dep k), wL k (z_elev k)),
             (Q, u_lo k, wL k (z_dep k))] := by
          dsimp only [subAt]; rw [hUp_elev, hStr, hLo_dep]; rfl
        refine ⟨hSubEq ▸ hConfF, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hHull_τ, hSubEq, hCarrierThree, hUnionF]
        · rw [hUp_elev, hStr, hUp_dep, hCarrierOne, hCarrierOne, hCarrierOne, hUpRegF]
        · rw [hLo_dep, hStr, hLo_elev, hCarrierOne, hCarrierOne, hCarrierOne, hLoRegF]
        · intro A hA
          rw [hSubEq] at hA
          obtain ⟨hSubA, _, _, _, _, hSeg_elev, hSeg_dep⟩ := hMemF A hA
          rw [hwL_Q kn (z_elev kn) hknQ, hwL_Q kn (z_dep kn) hknQ, hHull_τ,
              segment_symm ℝ (wL k (z_elev k)) Q, Set.pair_comm (wL k (z_elev k)) Q,
              segment_symm ℝ (wL k (z_dep k)) Q, Set.pair_comm (wL k (z_dep k)) Q]
          exact ⟨hSubA, hSeg_elev, hSeg_dep⟩
        · intro A hA u hu w hw huw hNotStrad
          rw [hSubEq] at hA
          obtain ⟨_, hSeg01, hSeg02, _, _, _, _⟩ := hMemF A hA
          rw [hVerts_τ] at hu hw
          rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw] at huw hNotStrad ⊢
          · exact absurd huw (lt_irrefl _)
          · exfalso; linarith
          · exact hSeg02
          · rw [segment_symm ℝ (u_lo k) Q, Set.pair_comm (u_lo k) Q]; exact hSeg01
          · exact absurd huw (lt_irrefl _)
          · exfalso; exact hNotStrad ⟨hlo_lt, hhi_gt⟩
          · exfalso; linarith
          · exfalso; linarith
          · exact absurd huw (lt_irrefl _)
        · intro j hj_ne hj_or A hA
          rcases hj_or with hj_eq | hj_eq <;> rw [hj_eq] at hj_ne ⊢
          · rw [hSubEq] at hA
            obtain ⟨_, _, _, hSeg12, hSub12, _, _⟩ := hMemF A hA
            exact ⟨hSeg12, hSub12⟩
          · exact absurd hknQ hj_ne

      · by_cases hulo : u_lo k = u_lo kn
        · 
          obtain ⟨_, hVerts_τ⟩ := hTypeB2 hkQ hknQ hulo
          obtain ⟨_, _, hlo_k_lt, hhi_k_gt, _, _⟩ := hStrad_u k hkQ
          obtain ⟨_, _, _, hhi_kn_gt, _, _⟩ := hStrad_u kn hknQ
          obtain ⟨_, hsLo_k_pos, hsLo_k_lt, hsHi_k_lt1, hw_k_dep, hw_k_elev, _, _⟩ :=
            hActParam k hkQ
          obtain ⟨_, hsLo_kn_pos, hsLo_kn_lt, hsHi_kn_lt1, hw_kn_dep, hw_kn_elev, _, _⟩ :=
            hActParam kn hknQ
          rw [← hulo] at hw_kn_dep hw_kn_elev
          have hVertsEq : surfTriVerts (u_lo k, u_hi k, u_hi kn) = surfTriVerts (τ k) :=
            hVerts_τ.symm
          have hNC_5 : ¬ Collinear ℝ ({u_lo k, u_hi k, u_hi kn} : Set R3) := by
            change ¬ Collinear ℝ (surfTriVerts (u_lo k, u_hi k, u_hi kn))
            rwa [hVertsEq]
          have hHull_τ : surfTriHull (τ k) = surfTriHull (u_lo k, u_hi k, u_hi kn) :=
            (hHullOfVerts hVertsEq).symm
          let diag : Bool := decide (k.val < kn.val)
          obtain ⟨hConf5, hCar5, hLoReg5, hUpReg5, hMem5⟩ :=
            hSlab5 (u_lo k) (u_hi k) (u_hi kn) (sLo k) (sHi k) (sLo kn) (sHi kn) diag
              hNC_5 hsLo_k_pos hsLo_k_lt hsHi_k_lt1 hsLo_kn_pos hsLo_kn_lt hsHi_kn_lt1
          rw [← hw_k_dep, ← hw_k_elev, ← hw_kn_dep, ← hw_kn_elev] at hConf5 hCar5 hLoReg5 hUpReg5 hMem5

          let T_apex := (u_lo k, wL k (z_dep k), wL kn (z_dep kn))
          let S₁ := if diag then (wL k (z_dep k), wL k (z_elev k), wL kn (z_elev kn))
                    else (wL kn (z_dep kn), wL kn (z_elev kn), wL k (z_elev k))
          let S₂ := if diag then (wL k (z_dep k), wL kn (z_elev kn), wL kn (z_dep kn))
                    else (wL kn (z_dep kn), wL k (z_elev k), wL k (z_dep k))
          let B₁ := (wL k (z_elev k), u_hi k, u_hi kn)
          let B₂ := (wL k (z_elev k), u_hi kn, wL kn (z_elev kn))
          let i₀ := if k.val < kn.val then k else kn
          let i₁ := if k.val < kn.val then kn else k
          let M₀ := (wL i₀ (z_dep i₀), wL i₁ (z_dep i₁), wL i₁ (z_elev i₁))
          let M₁ := (wL i₀ (z_dep i₀), wL i₁ (z_elev i₁), wL i₀ (z_elev i₀))

          have hUp_elev : upperSliceTrisAt Q W_γ u_lo u_hi z_elev k = [B₁, B₂] := by
            unfold upperSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo]; rfl
          have hUp_dep : upperSliceTrisAt Q W_γ u_lo u_hi z_dep k =
              [(wL k (z_dep k), u_hi k, u_hi kn), (wL k (z_dep k), u_hi kn, wL kn (z_dep kn))] := by
            unfold upperSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo]; rfl
          have hStr : stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k = [M₀, M₁] := by
            unfold stripSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ]; rfl
          have hLo_dep : lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k = [T_apex] := by
            unfold lowerSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo]; rfl
          have hLo_elev : lowerSliceTrisAt Q W_γ u_lo u_hi z_elev k =
              [(u_lo k, wL k (z_elev k), wL kn (z_elev kn))] := by
            unfold lowerSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo]; rfl
          have hSubEq : subAt k = [B₁, B₂, M₀, M₁, T_apex] := by
            dsimp only [subAt]; rw [hUp_elev, hStr, hLo_dep]; rfl

          have hVertM0 : surfTriVerts M₀ = surfTriVerts S₂ := by
            dsimp only [M₀, S₂, i₀, i₁, diag]
            by_cases hlt : k.val < kn.val
            · rw [if_pos hlt, if_pos hlt, if_pos (decide_eq_true hlt)]
              exact hVertACB _ _ _
            · rw [if_neg hlt, if_neg hlt, if_neg (fun h => hlt (of_decide_eq_true h))]
              exact hVertACB _ _ _
          have hVertM1 : surfTriVerts M₁ = surfTriVerts S₁ := by
            dsimp only [M₁, S₁, i₀, i₁, diag]
            by_cases hlt : k.val < kn.val
            · rw [if_pos hlt, if_pos hlt, if_pos (decide_eq_true hlt)]
              exact hVertACB _ _ _
            · rw [if_neg hlt, if_neg hlt, if_neg (fun h => hlt (of_decide_eq_true h))]
              exact hVertACB _ _ _

          have hP3 : [T_apex, S₁, S₂].Perm [S₂, S₁, T_apex] :=
            (List.perm_append_comm (l₁ := [T_apex]) (l₂ := [S₁, S₂])).trans
              (List.Perm.append_right [T_apex] (List.perm_append_comm (l₁ := [S₁]) (l₂ := [S₂])))
          have hP5 : ([T_apex, S₁, S₂, B₁, B₂] : List (R3 × R3 × R3)).Perm
              [B₁, B₂, S₂, S₁, T_apex] :=
            (List.perm_append_comm (l₁ := [T_apex, S₁, S₂]) (l₂ := [B₁, B₂])).trans
              (List.Perm.append_left [B₁, B₂] hP3)
          have hF5 : List.Forall₂ R_v [B₁, B₂, S₂, S₁, T_apex] [B₁, B₂, M₀, M₁, T_apex] :=
            List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons hVertM0
              (List.Forall₂.cons hVertM1 (List.Forall₂.cons rfl List.Forall₂.nil))))

          have hConfSub : IsConformingTriList (subAt k) := by
            rw [hSubEq]
            exact hForall2Conf hF5 (hPermConf hP5 hConf5)
          have hCarSub : surfTriHull (τ k) = surfCarrier (subAt k) := by
            rw [hHull_τ, hSubEq, hForall2Carrier hF5, hPermCarrier hP5, hCar5]
          have hMatchA : ∀ A' ∈ subAt k,
              ∃ A ∈ ([T_apex, S₁, S₂, B₁, B₂] : List (R3 × R3 × R3)),
                surfTriVerts A' = surfTriVerts A := by
            intro A' hA'
            rw [hSubEq] at hA'
            obtain ⟨A, hA_rev, hv⟩ := hForall2MemR hF5 hA'
            exact ⟨A, hP5.mem_iff.mpr hA_rev, hv⟩

          refine ⟨hConfSub, hCarSub, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hUp_elev, hStr, hUp_dep, hCarrierTwo, hCarrierTwo, hCarrierTwo,
                hHullOfVerts hVertM0, hHullOfVerts hVertM1, Set.union_comm (surfTriHull S₂)]
            exact hUpReg5
          · rw [hLo_dep, hStr, hLo_elev, hCarrierOne, hCarrierTwo, hCarrierOne,
                hHullOfVerts hVertM0, hHullOfVerts hVertM1, Set.union_comm (surfTriHull S₂)]
            exact hLoReg5
          · intro A' hA'
            obtain ⟨A, hA5, hvA⟩ := hMatchA A' hA'
            obtain ⟨hSubA, _, _, _, _, _, hSeg_dep, hSeg_elev⟩ := hMem5 A hA5
            rw [hHullOfVerts hvA, hvA, hHull_τ]
            exact ⟨hSubA, hSeg_elev, hSeg_dep⟩
          · intro A' hA' u hu w hw huw hNotStrad
            obtain ⟨A, hA5, hvA⟩ := hMatchA A' hA'
            obtain ⟨_, hSeg12, _, _, _, _, _, _⟩ := hMem5 A hA5
            rw [hHullOfVerts hvA, hvA]
            rw [hVerts_τ] at hu hw
            rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw] at huw hNotStrad ⊢
            · exact absurd huw (lt_irrefl _)
            · exfalso; exact hNotStrad ⟨hlo_k_lt, hhi_k_gt⟩
            · exfalso; exact hNotStrad ⟨hlo_k_lt, hhi_kn_gt⟩
            · exfalso; linarith
            · exact absurd huw (lt_irrefl _)
            · exact hSeg12
            · exfalso; linarith
            · rw [segment_symm ℝ (u_hi kn) (u_hi k), Set.pair_comm (u_hi kn) (u_hi k)]
              exact hSeg12
            · exact absurd huw (lt_irrefl _)
          · intro j hj_ne hj_or A' hA'
            obtain ⟨A, hA5, hvA⟩ := hMatchA A' hA'
            obtain ⟨_, _, hSeg01, hSub01, hSeg02, hSub02, _, _⟩ := hMem5 A hA5
            rcases hj_or with hj_eq | hj_eq <;> rw [hj_eq]
            · dsimp only
              rw [hHullOfVerts hvA, hvA]
              exact ⟨hSeg01, hSub01⟩
            · dsimp only
              rw [hHullOfVerts hvA, hvA, ← hulo]
              exact ⟨hSeg02, hSub02⟩

        · 
          obtain ⟨huhi, hVerts_τ⟩ := hTypeB1 hkQ hknQ hulo
          obtain ⟨_, _, hlo_k_lt, hhi_k_gt, _, _⟩ := hStrad_u k hkQ
          obtain ⟨_, _, hlo_kn_lt, _, _, _⟩ := hStrad_u kn hknQ
          obtain ⟨_, hsLo_k_pos, hsLo_k_lt, hsHi_k_lt1, _, _, hw_k_dep_r, hw_k_elev_r⟩ :=
            hActParam k hkQ
          obtain ⟨_, hsLo_kn_pos, hsLo_kn_lt, hsHi_kn_lt1, _, _, hw_kn_dep_r, hw_kn_elev_r⟩ :=
            hActParam kn hknQ
          rw [← huhi] at hw_kn_dep_r hw_kn_elev_r
          have hVertsEq : surfTriVerts (u_hi k, u_lo kn, u_lo k) = surfTriVerts (τ k) := by
            rw [hVerts_τ]
            exact hSet3CBA (u_lo k) (u_lo kn) (u_hi k)
          have hNC_5 : ¬ Collinear ℝ ({u_hi k, u_lo kn, u_lo k} : Set R3) := by
            change ¬ Collinear ℝ (surfTriVerts (u_hi k, u_lo kn, u_lo k))
            rwa [hVertsEq]
          have hHull_τ : surfTriHull (τ k) = surfTriHull (u_hi k, u_lo kn, u_lo k) :=
            (hHullOfVerts hVertsEq).symm
          let diag : Bool := decide (k.val < kn.val)
          have hα1_pos : 0 < 1 - sHi kn := by linarith
          have hα1_lt : 1 - sHi kn < 1 - sLo kn := by linarith
          have hβ1_lt : 1 - sLo kn < 1 := by linarith
          have hα2_pos : 0 < 1 - sHi k := by linarith
          have hα2_lt : 1 - sHi k < 1 - sLo k := by linarith
          have hβ2_lt : 1 - sLo k < 1 := by linarith
          obtain ⟨hConf5, hCar5, hUpReg5, hLoReg5, hMem5⟩ :=
            hSlab5 (u_hi k) (u_lo kn) (u_lo k)
              (1 - sHi kn) (1 - sLo kn) (1 - sHi k) (1 - sLo k) diag
              hNC_5 hα1_pos hα1_lt hβ1_lt hα2_pos hα2_lt hβ2_lt
          rw [← hw_kn_elev_r, ← hw_kn_dep_r, ← hw_k_elev_r, ← hw_k_dep_r] at hConf5 hCar5 hUpReg5 hLoReg5 hMem5

          let T_apex := (u_hi k, wL kn (z_elev kn), wL k (z_elev k))
          let S₁ := if diag then (wL kn (z_elev kn), wL kn (z_dep kn), wL k (z_dep k))
                    else (wL k (z_elev k), wL k (z_dep k), wL kn (z_dep kn))
          let S₂ := if diag then (wL kn (z_elev kn), wL k (z_dep k), wL k (z_elev k))
                    else (wL k (z_elev k), wL kn (z_dep kn), wL kn (z_elev kn))
          let B₁ := (wL kn (z_dep kn), u_lo kn, u_lo k)
          let B₂ := (wL kn (z_dep kn), u_lo k, wL k (z_dep k))

          let U₀ := (wL k (z_elev k), wL kn (z_elev kn), u_hi k)
          let i₀ := if k.val < kn.val then k else kn
          let i₁ := if k.val < kn.val then kn else k
          let M₀ := (wL i₀ (z_dep i₀), wL i₁ (z_dep i₁), wL i₁ (z_elev i₁))
          let M₁ := (wL i₀ (z_dep i₀), wL i₁ (z_elev i₁), wL i₀ (z_elev i₀))
          let D₀ := (u_lo k, u_lo kn, wL kn (z_dep kn))
          let D₁ := (u_lo k, wL kn (z_dep kn), wL k (z_dep k))

          have hUp_elev : upperSliceTrisAt Q W_γ u_lo u_hi z_elev k = [U₀] := by
            unfold upperSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo]; rfl
          have hUp_dep : upperSliceTrisAt Q W_γ u_lo u_hi z_dep k =
              [(wL k (z_dep k), wL kn (z_dep kn), u_hi k)] := by
            unfold upperSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo]; rfl
          have hStr : stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k = [M₀, M₁] := by
            unfold stripSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ]; rfl
          have hLo_dep : lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k = [D₀, D₁] := by
            unfold lowerSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo]; rfl
          have hLo_elev : lowerSliceTrisAt Q W_γ u_lo u_hi z_elev k =
              [(u_lo k, u_lo kn, wL kn (z_elev kn)), (u_lo k, wL kn (z_elev kn), wL k (z_elev k))] := by
            unfold lowerSliceTrisAt; dsimp only
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo]; rfl
          have hSubEq : subAt k = [U₀, M₀, M₁, D₀, D₁] := by
            dsimp only [subAt]; rw [hUp_elev, hStr, hLo_dep]; rfl

          have hVertU0 : surfTriVerts U₀ = surfTriVerts T_apex :=
            hVertCBA (u_hi k) (wL kn (z_elev kn)) (wL k (z_elev k))
          have hVertM0 : surfTriVerts M₀ = surfTriVerts S₁ := by
            dsimp only [M₀, S₁, i₀, i₁, diag]
            by_cases hlt : k.val < kn.val
            · rw [if_pos hlt, if_pos hlt, if_pos (decide_eq_true hlt)]
              exact hVertCBA _ _ _
            · rw [if_neg hlt, if_neg hlt, if_neg (fun h => hlt (of_decide_eq_true h))]
              exact hVertCBA _ _ _
          have hVertM1 : surfTriVerts M₁ = surfTriVerts S₂ := by
            dsimp only [M₁, S₂, i₀, i₁, diag]
            by_cases hlt : k.val < kn.val
            · rw [if_pos hlt, if_pos hlt, if_pos (decide_eq_true hlt)]
              exact hVertBAC _ _ _
            · rw [if_neg hlt, if_neg hlt, if_neg (fun h => hlt (of_decide_eq_true h))]
              exact hVertBAC _ _ _
          have hVertD0 : surfTriVerts D₀ = surfTriVerts B₁ :=
            hVertCBA (wL kn (z_dep kn)) (u_lo kn) (u_lo k)
          have hVertD1 : surfTriVerts D₁ = surfTriVerts B₂ :=
            hVertBAC (wL kn (z_dep kn)) (u_lo k) (wL k (z_dep k))

          have hF5 : List.Forall₂ R_v [T_apex, S₁, S₂, B₁, B₂] [U₀, M₀, M₁, D₀, D₁] :=
            List.Forall₂.cons hVertU0 (List.Forall₂.cons hVertM0 (List.Forall₂.cons hVertM1
              (List.Forall₂.cons hVertD0 (List.Forall₂.cons hVertD1 List.Forall₂.nil))))

          have hConfSub : IsConformingTriList (subAt k) := by
            rw [hSubEq]
            exact hForall2Conf hF5 hConf5
          have hCarSub : surfTriHull (τ k) = surfCarrier (subAt k) := by
            rw [hHull_τ, hSubEq, hForall2Carrier hF5, hCar5]
          have hMatchA : ∀ A' ∈ subAt k,
              ∃ A ∈ ([T_apex, S₁, S₂, B₁, B₂] : List (R3 × R3 × R3)),
                surfTriVerts A' = surfTriVerts A := by
            intro A' hA'
            rw [hSubEq] at hA'
            exact hForall2MemR hF5 hA'

          have hUpDepVerts : surfTriVerts (wL k (z_dep k), wL kn (z_dep kn), u_hi k) =
              surfTriVerts (u_hi k, wL kn (z_dep kn), wL k (z_dep k)) :=
            hVertCBA (u_hi k) (wL kn (z_dep kn)) (wL k (z_dep k))
          have hLoElevVerts1 : surfTriVerts (u_lo k, u_lo kn, wL kn (z_elev kn)) =
              surfTriVerts (wL kn (z_elev kn), u_lo kn, u_lo k) :=
            hVertCBA (wL kn (z_elev kn)) (u_lo kn) (u_lo k)
          have hLoElevVerts2 : surfTriVerts (u_lo k, wL kn (z_elev kn), wL k (z_elev k)) =
              surfTriVerts (wL kn (z_elev kn), u_lo k, wL k (z_elev k)) :=
            hVertBAC (wL kn (z_elev kn)) (u_lo k) (wL k (z_elev k))

          refine ⟨hConfSub, hCarSub, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hUp_elev, hStr, hUp_dep, hCarrierOne, hCarrierTwo, hCarrierOne,
                hHullOfVerts hVertU0, hHullOfVerts hVertM0, hHullOfVerts hVertM1,
                hHullOfVerts hUpDepVerts]
            exact hUpReg5
          · rw [hLo_dep, hStr, hLo_elev, hCarrierTwo, hCarrierTwo, hCarrierTwo,
                hHullOfVerts hVertD0, hHullOfVerts hVertD1,
                hHullOfVerts hVertM0, hHullOfVerts hVertM1,
                hHullOfVerts hLoElevVerts1, hHullOfVerts hLoElevVerts2]
            exact hLoReg5
          · intro A' hA'
            obtain ⟨A, hA5, hvA⟩ := hMatchA A' hA'
            obtain ⟨hSubA, _, _, _, _, _, hSeg_elev, hSeg_dep⟩ := hMem5 A hA5
            rw [hHullOfVerts hvA, hvA, hHull_τ,
                segment_symm ℝ (wL k (z_elev k)) (wL kn (z_elev kn)),
                Set.pair_comm (wL k (z_elev k)) (wL kn (z_elev kn)),
                segment_symm ℝ (wL k (z_dep k)) (wL kn (z_dep kn)),
                Set.pair_comm (wL k (z_dep k)) (wL kn (z_dep kn))]
            exact ⟨hSubA, hSeg_elev, hSeg_dep⟩
          · intro A' hA' u hu w hw huw hNotStrad
            obtain ⟨A, hA5, hvA⟩ := hMatchA A' hA'
            obtain ⟨_, hSeg12, _, _, _, _, _, _⟩ := hMem5 A hA5
            rw [hHullOfVerts hvA, hvA]
            rw [hVerts_τ] at hu hw
            rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw] at huw hNotStrad ⊢
            · exact absurd huw (lt_irrefl _)
            · rw [segment_symm ℝ (u_lo k) (u_lo kn), Set.pair_comm (u_lo k) (u_lo kn)]
              exact hSeg12
            · exfalso; exact hNotStrad ⟨hlo_k_lt, hhi_k_gt⟩
            · exact hSeg12
            · exact absurd huw (lt_irrefl _)
            · exfalso; exact hNotStrad ⟨hlo_kn_lt, hhi_k_gt⟩
            · exfalso; linarith
            · exfalso; linarith
            · exact absurd huw (lt_irrefl _)
          · intro j hj_ne hj_or A' hA'
            obtain ⟨A, hA5, hvA⟩ := hMatchA A' hA'
            obtain ⟨_, _, hSeg01, hSub01, hSeg02, hSub02, _, _⟩ := hMem5 A hA5
            rcases hj_or with hj_eq | hj_eq <;> rw [hj_eq]
            · dsimp only
              have hSet4 : ({u_lo k, wL k (z_dep k), wL k (z_elev k), u_hi k} : Set R3) =
                  {u_hi k, wL k (z_elev k), wL k (z_dep k), u_lo k} :=
                hSet4Rev (u_lo k) (wL k (z_dep k)) (wL k (z_elev k)) (u_hi k)
              rw [hHullOfVerts hvA, hvA, segment_symm ℝ (u_lo k) (u_hi k), hSet4]
              refine ⟨hSeg02, ?_⟩
              rcases hSub02 with h1 | h2 | h3
              · right; right; rwa [Set.pair_comm (wL k (z_elev k)) (u_hi k)]
              · right; left; rwa [Set.pair_comm (wL k (z_dep k)) (wL k (z_elev k))]
              · left; rwa [Set.pair_comm (u_lo k) (wL k (z_dep k))]
            · dsimp only
              have hSet4 : ({u_lo kn, wL kn (z_dep kn), wL kn (z_elev kn), u_hi k} : Set R3) =
                  {u_hi k, wL kn (z_elev kn), wL kn (z_dep kn), u_lo kn} :=
                hSet4Rev (u_lo kn) (wL kn (z_dep kn)) (wL kn (z_elev kn)) (u_hi k)
              rw [hHullOfVerts hvA, hvA, ← huhi, segment_symm ℝ (u_lo kn) (u_hi k), hSet4]
              refine ⟨hSeg01, ?_⟩
              rcases hSub01 with h1 | h2 | h3
              · right; right; rwa [Set.pair_comm (wL kn (z_elev kn)) (u_hi k)]
              · right; left; rwa [Set.pair_comm (wL kn (z_dep kn)) (wL kn (z_elev kn))]
              · left; rwa [Set.pair_comm (u_lo kn) (wL kn (z_dep kn))]

  
  have hOut9 : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      ∀ A ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k ++
          stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k ++
          lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k,
        (∃ t ∈ K, segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t ∧
          surfTriHull A ⊆ surfTriHull t) ∧
        surfTriHull A ∩ segment ℝ (wL k (z_elev k)) (wL kn (z_elev kn)) =
          convexHull ℝ (surfTriVerts A ∩ {wL k (z_elev k), wL kn (z_elev kn)}) ∧
        surfTriHull A ∩ segment ℝ (wL k (z_dep k)) (wL kn (z_dep kn)) =
          convexHull ℝ (surfTriVerts A ∩ {wL k (z_dep k), wL kn (z_dep kn)}) := by
    intro k kn A hA
    obtain ⟨hSubA, hElevA, hDepA⟩ := (hPerSlice k).2.2.2.2.1 A hA
    exact ⟨⟨τ k, (hSlice_τ k).1, (hSlice_τ k).2.2.2.1, hSubA⟩, hElevA, hDepA⟩

  
  have hCarrierFlatMap : ∀ (f : Fin W_γ.length → List (R3 × R3 × R3)),
      surfCarrier ((List.finRange W_γ.length).flatMap f) =
        ⋃ k : Fin W_γ.length, surfCarrier (f k) := by
    intro f
    ext x
    simp only [surfCarrier, Set.mem_iUnion, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨t, ⟨k, ht⟩, hx⟩
      exact ⟨k, t, ht, hx⟩
    · rintro ⟨k, t, ht, hx⟩
      exact ⟨t, ⟨k, ht⟩, hx⟩

  
  have hOut1 : surfCarrier U₁_plus =
      surfCarrier (collarU1Trim K Q W_γ S₁_open u_lo u_hi z_dep) := by
    dsimp only [U₁_plus, collarU1Plus, U₁_trim, collarU1Trim, collarStripTris]
    rw [hCarrierAppend, hCarrierAppend, hCarrierAppend,
        hCarrierFlatMap, hCarrierFlatMap, hCarrierFlatMap, Set.union_assoc]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨k, hx⟩ | ⟨k, hx⟩)
      · exact ⟨k, ((hPerSlice k).2.2.1 ▸ Or.inl hx)⟩
      · exact ⟨k, ((hPerSlice k).2.2.1 ▸ Or.inr hx)⟩
    · rintro ⟨k, hx⟩
      rw [← (hPerSlice k).2.2.1] at hx
      rcases hx with hx1 | hx2
      · exact Or.inl ⟨k, hx1⟩
      · exact Or.inr ⟨k, hx2⟩

  have hOut2 : surfCarrier U₂_plus =
      surfCarrier (collarU2Trim K Q W_γ S₁_open u_lo u_hi z_elev) := by
    dsimp only [U₂_plus, collarU2Plus, U₂_trim, collarU2Trim, collarStripTris]
    rw [hCarrierAppend, hCarrierAppend, hCarrierAppend,
        hCarrierFlatMap, hCarrierFlatMap, hCarrierFlatMap, Set.union_assoc]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨k, hx⟩ | ⟨k, hx⟩)
      · exact ⟨k, ((hPerSlice k).2.2.2.1 ▸ Or.inl hx)⟩
      · exact ⟨k, ((hPerSlice k).2.2.2.1 ▸ Or.inr hx)⟩
    · rintro ⟨k, hx⟩
      rw [← (hPerSlice k).2.2.2.1] at hx
      rcases hx with hx1 | hx2
      · exact Or.inl ⟨k, hx1⟩
      · exact Or.inr ⟨k, hx2⟩

  
  have hOut3 : surfCarrier K = surfCarrier U₁_plus ∪ surfCarrier U₂_trim := by
    dsimp only [U₁_plus, collarU1Plus, U₁_trim, collarU1Trim, U₂_trim, collarU2Trim, collarStripTris]
    rw [hCarrierAppend, hCarrierAppend, hCarrierAppend,
        hCarrierFlatMap, hCarrierFlatMap, hCarrierFlatMap]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · intro hxK
      simp only [surfCarrier, Set.mem_iUnion] at hxK
      rcases hxK with ⟨t, htK, hxt⟩
      rcases hPartK t htK with hns1 | hns2 | ⟨k, rfl⟩
      · left; left; left
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨t, hns1, hxt⟩
      · right; left
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨t, hns2, hxt⟩
      · rw [(hPerSlice k).2.1] at hxt
        dsimp only [subAt] at hxt
        rw [hCarrierAppend, hCarrierAppend] at hxt
        rcases hxt with (hUp | hStr) | hLo
        · exact Or.inl (Or.inl (Or.inr ⟨k, hUp⟩))
        · exact Or.inl (Or.inr ⟨k, hStr⟩)
        · exact Or.inr (Or.inr ⟨k, hLo⟩)
    · rintro (((hx1 | ⟨k, hxUp⟩) | ⟨k, hxStr⟩) | (hx2 | ⟨k, hxLo⟩))
      · simp only [surfCarrier, Set.mem_iUnion] at hx1 ⊢
        rcases hx1 with ⟨t, ht1, hxt⟩
        exact ⟨t, (List.mem_filter.mp (List.mem_filter.mp ht1).1).1, hxt⟩
      · have hsub : x ∈ surfCarrier (subAt k) := by
          dsimp only [subAt]; rw [hCarrierAppend, hCarrierAppend]
          exact Or.inl (Or.inl hxUp)
        rw [← (hPerSlice k).2.1] at hsub
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨τ k, (hSlice_τ k).1, hsub⟩
      · have hsub : x ∈ surfCarrier (subAt k) := by
          dsimp only [subAt]; rw [hCarrierAppend, hCarrierAppend]
          exact Or.inl (Or.inr hxStr)
        rw [← (hPerSlice k).2.1] at hsub
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨τ k, (hSlice_τ k).1, hsub⟩
      · simp only [surfCarrier, Set.mem_iUnion] at hx2 ⊢
        rcases hx2 with ⟨t, ht2, hxt⟩
        exact ⟨t, (List.mem_filter.mp (List.mem_filter.mp ht2).1).1, hxt⟩
      · have hsub : x ∈ surfCarrier (subAt k) := by
          dsimp only [subAt]; rw [hCarrierAppend, hCarrierAppend]
          exact Or.inr hxLo
        rw [← (hPerSlice k).2.1] at hsub
        simp only [surfCarrier, Set.mem_iUnion]
        exact ⟨τ k, (hSlice_τ k).1, hsub⟩

  
  have hPermU12 : (U₁_plus ++ U₂_trim).Perm (U₂_plus ++ U₁_trim) := by
    dsimp only [U₁_plus, U₂_plus, collarU1Plus, collarU2Plus]
    let A := U₁_trim
    let B := collarStripTris Q W_γ u_lo u_hi z_dep z_elev
    let C := U₂_trim
    have h1 : ((A ++ B) ++ C).Perm (C ++ (A ++ B)) := List.perm_append_comm
    have h2 : (C ++ (A ++ B)).Perm (C ++ (B ++ A)) :=
      List.Perm.append_left C List.perm_append_comm
    simpa only [List.append_assoc] using h1.trans h2

  have hOut4 : surfCarrier K = surfCarrier U₂_plus ∪ surfCarrier U₁_trim := by
    rw [← hCarrierAppend, hPermCarrier hPermU12, hCarrierAppend]
    exact hOut3

  
  have hFlatMapPerm3 : ∀ {α β : Type} (l : List α) (f g h : α → List β),
      (l.flatMap f ++ l.flatMap g ++ l.flatMap h).Perm
        (l.flatMap (fun a => f a ++ g a ++ h a)) := by
    intro α β l f g h
    induction l with
    | nil => exact List.Perm.refl []
    | cons a as ih =>
        simp only [List.flatMap_cons]
        have hMid : ∀ (u v w x y : List β),
            (u ++ v ++ (w ++ x) ++ y).Perm ((u ++ w ++ y) ++ (v ++ x)) := by
          intro u v w x y
          have h1 : (v ++ (w ++ x)).Perm (w ++ (v ++ x)) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right x List.perm_append_comm
          have h2 : (u ++ (v ++ (w ++ x)) ++ y).Perm (u ++ w ++ ((v ++ x) ++ y)) := by
            have h2a := List.Perm.append_left u h1
            have h2b := List.Perm.append_right y h2a
            simpa only [List.append_assoc] using h2b
          have h3 : ((v ++ x) ++ y).Perm (y ++ (v ++ x)) := List.perm_append_comm
          have h4 := List.Perm.append_left (u ++ w) h3
          simpa only [List.append_assoc] using h2.trans h4
        have hStep := hMid (f a) (as.flatMap f) (g a) (as.flatMap g) (h a ++ as.flatMap h)
        have hTail : ((h a ++ as.flatMap h) ++ (as.flatMap f ++ as.flatMap g)).Perm
            (h a ++ (as.flatMap f ++ as.flatMap g ++ as.flatMap h)) := by
          rw [List.append_assoc]
          refine List.Perm.append_left (h a) ?_
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁ := as.flatMap h) (l₂ := as.flatMap f ++ as.flatMap g))
        have hComb : (f a ++ as.flatMap f ++ (g a ++ as.flatMap g) ++ (h a ++ as.flatMap h)).Perm
            ((f a ++ g a ++ h a) ++ (as.flatMap f ++ as.flatMap g ++ as.flatMap h)) := by
          have hA : (((f a ++ g a) ++ (h a ++ as.flatMap h)) ++ (as.flatMap f ++ as.flatMap g)) =
              (f a ++ g a) ++ ((h a ++ as.flatMap h) ++ (as.flatMap f ++ as.flatMap g)) :=
            List.append_assoc _ _ _
          have hB : (f a ++ g a) ++ (h a ++ (as.flatMap f ++ as.flatMap g ++ as.flatMap h)) =
              (f a ++ g a ++ h a) ++ (as.flatMap f ++ as.flatMap g ++ as.flatMap h) :=
            (List.append_assoc (f a ++ g a) (h a) _).symm
          exact (hStep.trans (hA ▸ List.Perm.append_left (f a ++ g a) hTail)).trans
            (hB ▸ List.Perm.refl _)
        exact hComb.trans (List.Perm.append_left (f a ++ g a ++ h a) ih)

  let NS := nonSliceTris1 K W_γ S₁_open ++ nonSliceTris2 K W_γ S₁_open
  let L_grouped := NS ++ (List.finRange W_γ.length).flatMap subAt

  have hPermGrouped : (U₁_plus ++ U₂_trim).Perm L_grouped := by
    dsimp only [U₁_plus, U₁_trim, U₂_trim, collarU1Plus, collarU1Trim, collarU2Trim,
      collarStripTris, L_grouped, NS]
    let ns1 := nonSliceTris1 K W_γ S₁_open
    let ns2 := nonSliceTris2 K W_γ S₁_open
    let fU := (List.finRange W_γ.length).flatMap (upperSliceTrisAt Q W_γ u_lo u_hi z_elev)
    let fS := (List.finRange W_γ.length).flatMap (stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev)
    let fL := (List.finRange W_γ.length).flatMap (lowerSliceTrisAt Q W_γ u_lo u_hi z_dep)
    have hMoveNs2 : ((ns1 ++ fU ++ fS) ++ (ns2 ++ fL)).Perm ((ns1 ++ ns2) ++ (fU ++ fS ++ fL)) := by
      have h1 : ((fU ++ fS) ++ ns2).Perm (ns2 ++ (fU ++ fS)) := List.perm_append_comm
      have h2 := List.Perm.append_left ns1 (List.Perm.append_right fL h1)
      simpa only [List.append_assoc] using h2
    exact hMoveNs2.trans (List.Perm.append_left (ns1 ++ ns2)
      (hFlatMapPerm3 (List.finRange W_γ.length) _ _ _))

  have : Std.Symm (fun t₁ t₂ : R3 × R3 × R3 => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) :=
    ⟨fun _ _ h => h.symm⟩

  have hPairwiseK : ∀ ⦃t₁ : R3 × R3 × R3⦄, t₁ ∈ K → ∀ ⦃t₂ : R3 × R3 × R3⦄, t₂ ∈ K →
      t₁ ≠ t₂ → Disjoint (surfTriOpen t₁) (surfTriOpen t₂) :=
    List.Pairwise.forall hConfK.2.2.1

  have hMemNS : ∀ t ∈ NS, t ∈ nonSliceTris K W_γ ∧ t ∈ K := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · have hns := (List.mem_filter.mp h1).1
      exact ⟨hns, (List.mem_filter.mp hns).1⟩
    · have hns := (List.mem_filter.mp h2).1
      exact ⟨hns, (List.mem_filter.mp hns).1⟩

  have hSubOpenInParent : ∀ (k : Fin W_γ.length), ∀ A ∈ subAt k,
      surfTriOpen A ⊆ surfTriOpen (τ k) := by
    intro k A hA
    have hNC_τ : ¬ Collinear ℝ (surfTriVerts (τ k)) := hConfK.2.1 (τ k) (hSlice_τ k).1
    have hNC_A : ¬ Collinear ℝ (surfTriVerts A) := (hPerSlice k).1.2.1 A hA
    have hSub_A : surfTriHull A ⊆ surfTriHull (τ k) := ((hPerSlice k).2.2.2.2.1 A hA).1
    exact ((hTriUniv (τ k) hNC_τ).2.2 A hSub_A).2 hNC_A

  have hPairwiseFlatMap : ∀ (l : List (Fin W_γ.length)),
      l.Nodup →
      List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂))
        (l.flatMap subAt) := by
    intro l hl
    induction l with
    | nil => exact List.Pairwise.nil
    | cons k ks ih =>
        obtain ⟨hk_not_mem, hks_nodup⟩ := List.nodup_cons.mp hl
        simp only [List.flatMap_cons]
        rw [List.pairwise_append]
        refine ⟨(hPerSlice k).1.2.2.1, ih hks_nodup, ?_⟩
        intro A₁ hA₁ A₂ hA₂
        rcases List.mem_flatMap.mp hA₂ with ⟨k₂, hk₂_mem, hA₂_sub⟩
        have hk_ne : k ≠ k₂ := fun hEq => hk_not_mem (hEq ▸ hk₂_mem)
        have hτ_ne : τ k ≠ τ k₂ := fun hEq => hk_ne (hInj_τ hEq)
        exact Disjoint.mono (hSubOpenInParent k A₁ hA₁) (hSubOpenInParent k₂ A₂ hA₂_sub)
          (hPairwiseK (hSlice_τ k).1 (hSlice_τ k₂).1 hτ_ne)

  
  have hCrossParent : ∀ (k : Fin W_γ.length) (A₁ : R3 × R3 × R3),
      A₁ ∈ subAt k →
      ∀ (t₂ : R3 × R3 × R3), t₂ ∈ K → τ k ≠ t₂ →
      ∀ (A₂ : R3 × R3 × R3),
        surfTriHull A₂ ⊆ surfTriHull t₂ →
        ((t₂ ∈ nonSliceTris K W_γ ∧ A₂ = t₂) ∨
         (∃ k₂ : Fin W_γ.length, t₂ = τ k₂ ∧ A₂ ∈ subAt k₂)) →
        surfTriHull A₁ ∩ surfTriHull A₂ ⊆
          convexHull ℝ (surfTriVerts A₁ ∩ surfTriVerts A₂) := by
    intro k A₁ hA₁ t₂ ht₂K hτ_ne A₂ hSubA₂ hCaseA₂ x ⟨hxA₁, hxA₂⟩
    have hτkK : τ k ∈ K := (hSlice_τ k).1
    have hSubA₁ : surfTriHull A₁ ⊆ surfTriHull (τ k) := ((hPerSlice k).2.2.2.2.1 A₁ hA₁).1
    let S₁₂ : Set R3 := surfTriVerts (τ k) ∩ surfTriVerts t₂
    have hxParent : x ∈ convexHull ℝ S₁₂ := by
      dsimp only [S₁₂]
      rw [← hConfK.2.2.2 (τ k) hτkK t₂ ht₂K]
      exact ⟨hSubA₁ hxA₁, hSubA₂ hxA₂⟩
    have hNotAll3 : ¬ ((τ k).1 ∈ S₁₂ ∧ (τ k).2.1 ∈ S₁₂ ∧ (τ k).2.2 ∈ S₁₂) := by
      rintro ⟨h1, h2, h3⟩
      apply hNeVertsK (τ k) hτkK t₂ ht₂K hτ_ne
      apply Set.Subset.antisymm
      · rintro y (rfl | rfl | rfl)
        · exact h1.2
        · exact h2.2
        · exact h3.2
      · rintro y hy₂
        have hy_hull : y ∈ surfTriHull t₂ := subset_convexHull ℝ (surfTriVerts t₂) hy₂
        have hy_sub_τ : surfTriHull (τ k) ⊆ surfTriHull t₂ :=
          convexHull_min (by rintro z (rfl | rfl | rfl); exacts [
            subset_convexHull ℝ _ h1.2,
            subset_convexHull ℝ _ h2.2,
            subset_convexHull ℝ _ h3.2]) (convex_convexHull ℝ _)
        exfalso
        obtain ⟨y₀, hy₀⟩ := (hTriUniv (τ k) (hConfK.2.1 (τ k) hτkK)).1
        have hy₀_t₂ : y₀ ∈ surfTriOpen t₂ :=
          ((hTriUniv t₂ (hConfK.2.1 t₂ ht₂K)).2.2 (τ k) hy_sub_τ).2
            (hConfK.2.1 (τ k) hτkK) hy₀
        exact Set.disjoint_left.mp (hPairwiseK hτkK ht₂K hτ_ne) hy₀ hy₀_t₂
    have hSubTwo : ∃ a b : R3, S₁₂ ⊆ ({a, b} : Set R3) := by
      by_cases h1 : (τ k).1 ∈ S₁₂
      · by_cases h2 : (τ k).2.1 ∈ S₁₂
        · have h3 : (τ k).2.2 ∉ S₁₂ := fun h3 => hNotAll3 ⟨h1, h2, h3⟩
          refine ⟨(τ k).1, (τ k).2.1, ?_⟩
          rintro y ⟨hyτ, hyt⟩
          rcases hyτ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd ⟨by simp [surfTriVerts], hyt⟩ h3
        · refine ⟨(τ k).1, (τ k).2.2, ?_⟩
          rintro y ⟨hyτ, hyt⟩
          rcases hyτ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd ⟨by simp [surfTriVerts], hyt⟩ h2
          · exact Or.inr rfl
      · refine ⟨(τ k).2.1, (τ k).2.2, ?_⟩
        rintro y ⟨hyτ, hyt⟩
        rcases hyτ with rfl | rfl | rfl
        · exact absurd ⟨by simp [surfTriVerts], hyt⟩ h1
        · exact Or.inl rfl
        · exact Or.inr rfl
    obtain ⟨a, b, hS_ab⟩ := hSubTwo
    have hS_cases : S₁₂ = ∅ ∨ (∃ v : R3, S₁₂ = {v}) ∨
        (∃ u w : R3, u ≠ w ∧ S₁₂ = {u, w}) := by
      by_cases ha : a ∈ S₁₂ <;> by_cases hb : b ∈ S₁₂
      · by_cases hab : a = b
        · right; left; refine ⟨a, Set.Subset.antisymm ?_ (by rintro y rfl; exact ha)⟩
          intro y hy; rcases hS_ab hy with rfl | rfl <;> simp [hab]
        · right; right; refine ⟨a, b, hab, Set.Subset.antisymm hS_ab ?_⟩
          rintro y (rfl | rfl) <;> assumption
      · right; left; refine ⟨a, Set.Subset.antisymm ?_ (by rintro y rfl; exact ha)⟩
        intro y hy
        rcases hS_ab hy with rfl | rfl
        · rfl
        · exact absurd hy hb
      · right; left; refine ⟨b, Set.Subset.antisymm ?_ (by rintro y rfl; exact hb)⟩
        intro y hy
        rcases hS_ab hy with rfl | rfl
        · exact absurd hy ha
        · rfl
      · left
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        rcases hS_ab hy with rfl | rfl
        · exact ha hy
        · exact hb hy
    rcases hS_cases with hEmpty | ⟨v, hSingle⟩ | ⟨u₀, w₀, huw_ne, hPairS⟩
    · rw [hEmpty, convexHull_empty] at hxParent
      exact False.elim hxParent
    · rw [hSingle, convexHull_singleton, Set.mem_singleton_iff] at hxParent
      rw [hxParent] at hxA₁ hxA₂ ⊢
      have hvS : v ∈ S₁₂ := by rw [hSingle]; exact Set.mem_singleton v
      have hvA₁ : v ∈ surfTriVerts A₁ :=
        ((hTriUniv (τ k) (hConfK.2.1 (τ k) hτkK)).2.2 A₁ hSubA₁).1 v hvS.1 hxA₁
      have hvA₂ : v ∈ surfTriVerts A₂ :=
        ((hTriUniv t₂ (hConfK.2.1 t₂ ht₂K)).2.2 A₂ hSubA₂).1 v hvS.2 hxA₂
      exact subset_convexHull ℝ _ ⟨hvA₁, hvA₂⟩
    · have hu₀S : u₀ ∈ S₁₂ := by rw [hPairS]; simp
      have hw₀S : w₀ ∈ S₁₂ := by rw [hPairS]; simp
      have hz_ne : u₀ 2 ≠ w₀ 2 := (hStradShared k t₂ ht₂K u₀ hu₀S w₀ hw₀S huw_ne).1
      have hOrdered : ∃ u w : R3, u ≠ w ∧ u ∈ S₁₂ ∧ w ∈ S₁₂ ∧ u 2 < w 2 ∧
          S₁₂ = {u, w} := by
        rcases lt_or_gt_of_ne hz_ne with hlt | hgt
        · exact ⟨u₀, w₀, huw_ne, hu₀S, hw₀S, hlt, hPairS⟩
        · exact ⟨w₀, u₀, huw_ne.symm, hw₀S, hu₀S, hgt, hPairS.trans (Set.pair_comm u₀ w₀)⟩
      obtain ⟨u, w, huw, huS, hwS, huw_lt, hPairUW⟩ := hOrdered
      have hxSeg : x ∈ segment ℝ u w := by
        rwa [hPairUW, convexHull_pair] at hxParent
      by_cases hStrad : u 2 < Q 2 ∧ Q 2 < w 2
      · 
        obtain ⟨j, k₂, hj_ne, rfl, rfl, ht₂_eq, hj_k, hj_k₂⟩ :=
          (hStradShared k t₂ ht₂K u huS w hwS huw).2 hStrad.1 hStrad.2
        rcases hCaseA₂ with ⟨hns₂, _⟩ | ⟨k₂', ht₂_eq', hA₂_sub'⟩
        · exfalso
          exact (hSlice_τ k₂).2.1 (ht₂_eq ▸ hns₂)
        · have hk₂_eq : k₂' = k₂ := hInj_τ (ht₂_eq'.symm.trans ht₂_eq)
          rw [hk₂_eq] at hA₂_sub'
          obtain ⟨hEq₁, hSubG₁⟩ := (hPerSlice k).2.2.2.2.2.2 j hj_ne hj_k A₁ hA₁
          obtain ⟨hEq₂, hSubG₂⟩ := (hPerSlice k₂).2.2.2.2.2.2 j hj_ne hj_k₂ A₂ hA₂_sub'
          have hxG₁ : x ∈ convexHull ℝ
              (surfTriVerts A₁ ∩ {u_lo j, wL j (z_dep j), wL j (z_elev j), u_hi j}) := by
            rw [← hEq₁]; exact ⟨hxA₁, hxSeg⟩
          have hxG₂ : x ∈ convexHull ℝ
              (surfTriVerts A₂ ∩ {u_lo j, wL j (z_dep j), wL j (z_elev j), u_hi j}) := by
            rw [← hEq₂]; exact ⟨hxA₂, hxSeg⟩
          obtain ⟨hlo_ne_hi, hsLo_pos, hsLo_lt, hsHi_lt1, hw_dep_j, hw_elev_j, _, _⟩ :=
            hActParam j hj_ne
          have hChain4 := hHull4 (u_lo j) (u_hi j) (sLo j) (sHi j)
            hlo_ne_hi hsLo_pos hsLo_lt hsHi_lt1
          rw [← hw_dep_j, ← hw_elev_j] at hChain4
          have hxG12 : x ∈ convexHull ℝ
              ((surfTriVerts A₁ ∩ {u_lo j, wL j (z_dep j), wL j (z_elev j), u_hi j}) ∩
               (surfTriVerts A₂ ∩ {u_lo j, wL j (z_dep j), wL j (z_elev j), u_hi j})) := by
            rw [← hChain4 _ _ hSubG₁ hSubG₂]
            exact ⟨hxG₁, hxG₂⟩
          have hSubV :
              (surfTriVerts A₁ ∩ {u_lo j, wL j (z_dep j), wL j (z_elev j), u_hi j}) ∩
                (surfTriVerts A₂ ∩ {u_lo j, wL j (z_dep j), wL j (z_elev j), u_hi j}) ⊆
              surfTriVerts A₁ ∩ surfTriVerts A₂ :=
            fun y hy => ⟨hy.1.1, hy.2.1⟩
          exact convexHull_mono hSubV hxG12
      · 
        have hx₁ : x ∈ convexHull ℝ (surfTriVerts A₁ ∩ {u, w}) := by
          rw [← (hPerSlice k).2.2.2.2.2.1 A₁ hA₁ u huS.1 w hwS.1 huw_lt hStrad]
          exact ⟨hxA₁, hxSeg⟩
        have hx₂ : x ∈ convexHull ℝ (surfTriVerts A₂ ∩ {u, w}) := by
          rcases hCaseA₂ with ⟨_, hA₂_eq⟩ | ⟨k₂, ht₂_eq, hA₂_sub⟩
          · rw [hA₂_eq]
            have hInterEq : surfTriVerts t₂ ∩ {u, w} = {u, w} := by
              apply Set.Subset.antisymm Set.inter_subset_right
              rintro y (rfl | rfl)
              · exact ⟨huS.2, Or.inl rfl⟩
              · exact ⟨hwS.2, Or.inr rfl⟩
            rwa [hInterEq, convexHull_pair]
          · have hu_k₂ : u ∈ surfTriVerts (τ k₂) := ht₂_eq ▸ huS.2
            have hw_k₂ : w ∈ surfTriVerts (τ k₂) := ht₂_eq ▸ hwS.2
            rw [← (hPerSlice k₂).2.2.2.2.2.1 A₂ hA₂_sub u hu_k₂ w hw_k₂ huw_lt hStrad]
            exact ⟨hxA₂, hxSeg⟩
        have hx12 : x ∈ convexHull ℝ
            ((surfTriVerts A₁ ∩ {u, w}) ∩ (surfTriVerts A₂ ∩ {u, w})) := by
          rw [← hHull2 u w _ _ Set.inter_subset_right Set.inter_subset_right]
          exact ⟨hx₁, hx₂⟩
        have hSubV :
            (surfTriVerts A₁ ∩ {u, w}) ∩ (surfTriVerts A₂ ∩ {u, w}) ⊆
            surfTriVerts A₁ ∩ surfTriVerts A₂ :=
          fun y hy => ⟨hy.1.1, hy.2.1⟩
        exact convexHull_mono hSubV hx12

  have hConfGrouped : IsConformingTriList L_grouped := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hNil
      have hSubNil : (List.finRange W_γ.length).flatMap subAt = [] :=
        (List.append_eq_nil_iff.mp hNil).2
      let k₀ : Fin W_γ.length := ⟨0, hm_pos⟩
      have hSub0Nil : subAt k₀ = [] :=
        (List.flatMap_eq_nil_iff.mp hSubNil) k₀ (List.mem_finRange k₀)
      exact (hPerSlice k₀).1.1 hSub0Nil
    · intro A hA
      rcases List.mem_append.mp hA with hANS | hASub
      · exact hConfK.2.1 A (hMemNS A hANS).2
      · rcases List.mem_flatMap.mp hASub with ⟨k, _, hkA⟩
        exact (hPerSlice k).1.2.1 A hkA
    · dsimp only [L_grouped, NS]
      rw [List.pairwise_append]
      refine ⟨?_, hPairwiseFlatMap _ (List.nodup_finRange W_γ.length), ?_⟩
      · rw [List.pairwise_append]
        refine ⟨(hConfK.2.2.1.filter _).filter _, (hConfK.2.2.1.filter _).filter _, ?_⟩
        intro t₁ ht₁ t₂ ht₂
        have ht₁K : t₁ ∈ K := (List.mem_filter.mp (List.mem_filter.mp ht₁).1).1
        have ht₂K : t₂ ∈ K := (List.mem_filter.mp (List.mem_filter.mp ht₂).1).1
        have hne : t₁ ≠ t₂ := by
          intro hEq
          rw [hEq] at ht₁
          have hb1 := (List.mem_filter.mp ht₁).2
          have hb2 := (List.mem_filter.mp ht₂).2
          rw [hb1] at hb2
          exact Bool.noConfusion hb2
        exact hPairwiseK ht₁K ht₂K hne
      · intro t₁ ht₁ A₂ hA₂
        obtain ⟨hns₁, ht₁K⟩ := hMemNS t₁ ht₁
        rcases List.mem_flatMap.mp hA₂ with ⟨k, _, hA₂_sub⟩
        have hne : t₁ ≠ τ k := fun hEq => (hSlice_τ k).2.1 (hEq ▸ hns₁)
        exact Disjoint.mono Set.Subset.rfl (hSubOpenInParent k A₂ hA₂_sub)
          (hPairwiseK ht₁K (hSlice_τ k).1 hne)
    · intro A₁ hA₁ A₂ hA₂
      apply Set.Subset.antisymm
      · rcases List.mem_append.mp hA₁ with hA₁NS | hA₁Sub <;>
          rcases List.mem_append.mp hA₂ with hA₂NS | hA₂Sub
        · exact (hConfK.2.2.2 A₁ (hMemNS A₁ hA₁NS).2 A₂ (hMemNS A₂ hA₂NS).2).subset
        · rcases List.mem_flatMap.mp hA₂Sub with ⟨k, _, hkA₂⟩
          obtain ⟨hns₁, hA₁K⟩ := hMemNS A₁ hA₁NS
          have hτ_ne : τ k ≠ A₁ := fun hEq => (hSlice_τ k).2.1 (hEq ▸ hns₁)
          rw [Set.inter_comm (surfTriHull A₁), Set.inter_comm (surfTriVerts A₁)]
          exact hCrossParent k A₂ hkA₂ A₁ hA₁K hτ_ne A₁ Set.Subset.rfl (Or.inl ⟨hns₁, rfl⟩)
        · rcases List.mem_flatMap.mp hA₁Sub with ⟨k, _, hkA₁⟩
          obtain ⟨hns₂, hA₂K⟩ := hMemNS A₂ hA₂NS
          have hτ_ne : τ k ≠ A₂ := fun hEq => (hSlice_τ k).2.1 (hEq ▸ hns₂)
          exact hCrossParent k A₁ hkA₁ A₂ hA₂K hτ_ne A₂ Set.Subset.rfl (Or.inl ⟨hns₂, rfl⟩)
        · rcases List.mem_flatMap.mp hA₁Sub with ⟨k₁, _, hkA₁⟩
          rcases List.mem_flatMap.mp hA₂Sub with ⟨k₂, _, hkA₂⟩
          by_cases hk_eq : k₁ = k₂
          · rw [hk_eq] at hkA₁
            exact ((hPerSlice k₂).1.2.2.2 A₁ hkA₁ A₂ hkA₂).subset
          · have hτ_ne : τ k₁ ≠ τ k₂ := fun hEq => hk_eq (hInj_τ hEq)
            exact hCrossParent k₁ A₁ hkA₁ (τ k₂) (hSlice_τ k₂).1 hτ_ne A₂
              ((hPerSlice k₂).2.2.2.2.1 A₂ hkA₂).1 (Or.inr ⟨k₂, rfl, hkA₂⟩)
      · exact convexHull_min
          (fun y hy => ⟨subset_convexHull ℝ _ hy.1, subset_convexHull ℝ _ hy.2⟩)
          ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  have hOut5 : IsConformingTriList (U₁_plus ++ U₂_trim) :=
    hPermConf hPermGrouped.symm hConfGrouped

  have hOut6 : IsConformingTriList (U₂_plus ++ U₁_trim) :=
    hPermConf hPermU12 hOut5

  
  have hOut7 : surfCarrier U₁_plus ∩ surfCarrier U₂_trim = plEdgeUnion V_γ_lo := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx₁, hx₂⟩
      simp only [surfCarrier, Set.mem_iUnion] at hx₁ hx₂
      rcases hx₁ with ⟨A₁, hA₁, hxA₁⟩
      rcases hx₂ with ⟨A₂, hA₂, hxA₂⟩
      have hxInter : x ∈ convexHull ℝ (surfTriVerts A₁ ∩ surfTriVerts A₂) := by
        rw [← hOut5.2.2.2 A₁ (List.mem_append_left _ hA₁) A₂ (List.mem_append_right _ hA₂)]
        exact ⟨hxA₁, hxA₂⟩
      exact hVertLo A₁ hA₁ A₂ hA₂ hxInter
    · exact hSeamLo_sub

  have hOut8 : surfCarrier U₂_plus ∩ surfCarrier U₁_trim = plEdgeUnion V_γ_hi := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx₁, hx₂⟩
      simp only [surfCarrier, Set.mem_iUnion] at hx₁ hx₂
      rcases hx₁ with ⟨A₁, hA₁, hxA₁⟩
      rcases hx₂ with ⟨A₂, hA₂, hxA₂⟩
      have hxInter : x ∈ convexHull ℝ (surfTriVerts A₁ ∩ surfTriVerts A₂) := by
        rw [← hOut6.2.2.2 A₁ (List.mem_append_left _ hA₁) A₂ (List.mem_append_right _ hA₂)]
        exact ⟨hxA₁, hxA₂⟩
      exact hVertHi A₁ hA₁ A₂ hA₂ hxInter
    · exact hSeamHi_sub

  exact ⟨hOut1, hOut2, hOut3, hOut4, hOut5, hOut6, hOut7, hOut8, hOut9⟩

